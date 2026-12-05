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

public import Papers.arxiv_2603_12438.EllipticLiouville
import Papers.arxiv_2603_12438.LaurentVandermonde

/-!
# Rosengren--Schlosser Elliptic Vandermonde Determinant for Type $D_n$

Proposition 2.11(d) (`rosengren_schlosser_D`) of Taro Kimura, *Determinantal formulas for
Sklyanin--Whittaker integrals* (`arXiv:2603.12438v1`, eq. 2.31d).
-/

public section

namespace Papers.arxiv_2603_12438

open Complex Filter Set Topology
open scoped BigOperators Real

private noncomputable def rowEntryD (n : ℕ) (q : ℂ) (j : Fin n) (w : ℂ) : ℂ :=
  w ^ (-((n - 1 - j.1 : ℕ) : ℤ)) *
    thetaQ (q ^ (2 * n - 2)) (-q ^ j.1 * w ^ (2 * n - 2)) +
  w ^ ((n - 1 - j.1 : ℕ) : ℤ) *
    thetaQ (q ^ (2 * n - 2)) (-q ^ j.1 * w ^ (-((2 * n - 2 : ℕ) : ℤ)))

private noncomputable def lhsD (n : ℕ) (q : ℂ) (y : Fin n → ℂ) : ℂ :=
  (Matrix.of fun i j : Fin n ↦ rowEntryD n q j (y i)).det

private noncomputable def rhsD (n : ℕ) (q : ℂ) (y : Fin n → ℂ) : ℂ :=
  4 * (TauCeti.qPochhammerInf q q /
    TauCeti.qPochhammerInf (q ^ (2 * n - 2)) (q ^ (2 * n - 2))) ^ n *
    ellipticVandermondeD q y

private noncomputable def zetaD (n : ℕ) : ℂ :=
  cexp (π * I / ((n - 1 : ℕ) : ℂ))

private noncomputable def baseXD (n : ℕ) (i : Fin n) : ℂ :=
  zetaD n ^ i.1

private lemma zetaD_pow (n r : ℕ) :
    zetaD n ^ r = cexp (π * I * r / ((n - 1 : ℕ) : ℂ)) := by
  dsimp only [zetaD]; rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma zetaD_pow_nm1 {n : ℕ} (hn : 2 ≤ n) : zetaD n ^ (n - 1) = -1 := by
  have hnm1_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zetaD_pow, show π * I * ((n - 1 : ℕ) : ℂ) / ((n - 1 : ℕ) : ℂ) = π * I by
    field_simp [hnm1_ne], Complex.exp_pi_mul_I]

private lemma zetaD_pow_two_nm1 {n : ℕ} (hn : 2 ≤ n) :
    zetaD n ^ (2 * n - 2) = 1 := by
  have hM_eq : 2 * n - 2 = (n - 1) * 2 := by omega
  rw [hM_eq, pow_mul, zetaD_pow_nm1 hn, neg_one_sq]

private lemma baseXD_ne_zero (n : ℕ) (i : Fin n) : baseXD n i ≠ 0 :=
  pow_ne_zero _ (exp_ne_zero _)

private lemma norm_baseXD (n : ℕ) (i : Fin n) : ‖baseXD n i‖ = 1 := by
  simp only [baseXD, norm_pow, zetaD,
    show π * I / ((n - 1 : ℕ) : ℂ) = (((Real.pi / (n - 1 : ℕ) : ℝ) : ℂ)) * I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma baseXD_pow_two_nm1 {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    baseXD n i ^ (2 * n - 2) = 1 := by
  dsimp only [baseXD]
  rw [← pow_mul, mul_comm i.1 (2 * n - 2), pow_mul, zetaD_pow_two_nm1 hn, one_pow]

private lemma baseXD_zero {n : ℕ} (hn : 2 ≤ n) :
    baseXD n ⟨0, by omega⟩ = 1 := by
  simp only [baseXD, pow_zero]

private lemma baseXD_last {n : ℕ} (hn : 2 ≤ n) :
    baseXD n ⟨n - 1, by omega⟩ = -1 :=
  zetaD_pow_nm1 hn

private lemma exp_pi_I_div_eq_zpow_imp {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) {d : ℤ} {c : ℂ} (hc : ‖c‖ = 1)
    (hce : c = cexp (π * I * d / ((n - 1 : ℕ) : ℂ))) {r : ℤ} (hr : c = q ^ r) :
    ∃ k : ℤ, d = 2 * (k * ((n - 1 : ℕ) : ℤ)) := by
  have hnorm := congrArg norm hr
  rw [hc, norm_zpow] at hnorm
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hr0; linarith
  · rw [zpow_zero, hce] at hr
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hr.trans Complex.exp_zero.symm)
    have hnm1_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpiI : π * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
    have h1 : (d : ℂ) / ((n - 1 : ℕ) : ℂ) = 2 * k := by
      apply mul_left_cancel₀ hpiI; linear_combination hk
    have h2 := congrArg (· * ((n - 1 : ℕ) : ℂ)) h1
    rw [div_mul_cancel₀ _ hnm1_ne] at h2
    have h3 : d = 2 * k * ((n - 1 : ℕ) : ℤ) := by exact_mod_cast h2
    exact ⟨k, by rw [h3, mul_assoc]⟩
  · have : ‖q‖ ^ r < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hr0; linarith

private lemma baseXD_div_ne {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ∀ a b : Fin n, a ≠ b → ∀ r : ℤ, baseXD n a / baseXD n b ≠ q ^ r := by
  intro a b hab r hr
  have hc : ‖baseXD n a / baseXD n b‖ = 1 := by
    rw [norm_div, norm_baseXD, norm_baseXD, div_one]
  have hce : baseXD n a / baseXD n b =
      cexp (π * I * (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) / ((n - 1 : ℕ) : ℂ)) := by
    simp only [baseXD, zetaD_pow, ← Complex.exp_sub]; congr 1; push_cast; ring
  obtain ⟨k, hk⟩ := exp_pi_I_div_eq_zpow_imp hn hq hq₀ hc hce hr
  have ha := a.2; have hb := b.2
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have : k * ((n - 1 : ℕ) : ℤ) ≤ -((n - 1 : ℕ) : ℤ) := by nlinarith
    omega
  · exact hab (Fin.ext (by omega))
  · have : ((n - 1 : ℕ) : ℤ) ≤ k * ((n - 1 : ℕ) : ℤ) := by nlinarith
    omega

private lemma baseXD_mul_ne {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ∀ a b : Fin n, a ≠ b → ∀ r : ℤ, baseXD n a * baseXD n b ≠ q ^ r := by
  intro a b hab r hr
  have hc : ‖baseXD n a * baseXD n b‖ = 1 := by
    rw [norm_mul, norm_baseXD, norm_baseXD, mul_one]
  have hce : baseXD n a * baseXD n b =
      cexp (π * I * (((a.1 + b.1 : ℕ) : ℤ) : ℂ) / ((n - 1 : ℕ) : ℂ)) := by
    dsimp only [baseXD]; rw [← pow_add, zetaD_pow]; push_cast; rfl
  obtain ⟨k, hk⟩ := exp_pi_I_div_eq_zpow_imp hn hq hq₀ hc hce hr
  have ha := a.2; have hb := b.2
  have hne_ab : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have : k * ((n - 1 : ℕ) : ℤ) ≤ -((n - 1 : ℕ) : ℤ) := by nlinarith
    omega
  · omega
  · have : ((n - 1 : ℕ) : ℤ) ≤ k * ((n - 1 : ℕ) : ℤ) := by nlinarith
    omega

private lemma baseXD_sq_ne {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ n - 1 → ∀ r : ℤ, baseXD n i ^ 2 ≠ q ^ r := by
  intro i hi0 hilast r hr
  have hc : ‖baseXD n i ^ 2‖ = 1 := by rw [norm_pow, norm_baseXD, one_pow]
  have hce : baseXD n i ^ 2 =
      cexp (π * I * (((i.1 * 2 : ℕ) : ℤ) : ℂ) / ((n - 1 : ℕ) : ℂ)) := by
    dsimp only [baseXD]; rw [← pow_mul, zetaD_pow]; push_cast; rfl
  obtain ⟨k, hk⟩ := exp_pi_I_div_eq_zpow_imp hn hq hq₀ hc hce hr
  have hi := i.2
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have : k * ((n - 1 : ℕ) : ℤ) ≤ -((n - 1 : ℕ) : ℤ) := by nlinarith
    omega
  · omega
  · have : ((n - 1 : ℕ) : ℤ) ≤ k * ((n - 1 : ℕ) : ℤ) := by nlinarith
    omega

private lemma baseXD_ne_zpow {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ n - 1 → ∀ r : ℤ, baseXD n i ≠ q ^ r := by
  intro i hi0 hilast r hr
  have hnorm := congrArg norm hr
  rw [norm_baseXD, norm_zpow] at hnorm
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hr0; linarith
  · rw [zpow_zero] at hr
    have hsq := congrArg (· ^ 2) hr
    rw [one_pow] at hsq
    exact baseXD_sq_ne hn hq hq₀ i hi0 hilast 0 (hsq.trans (zpow_zero q).symm)
  · have : ‖q‖ ^ r < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hr0; linarith

private lemma thetaQ_prod_baseD {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    (∏ j : Fin n, thetaQ (q ^ (2 * n - 2)) (-q ^ j.1)) =
      2 * TauCeti.qPochhammerInf (-q) q *
        TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ (n - 1)) := by
  set M : ℕ := 2 * n - 2
  have hqM : ‖q ^ M‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hfac (j : Fin n) : thetaQ (q ^ M) (-q ^ j.1) =
      TauCeti.qPochhammerInf (-q ^ j.1) (q ^ M) *
        TauCeti.qPochhammerInf (-q ^ (M - j.1)) (q ^ M) := by
    rw [thetaQ_def, TauCeti.qTheta_eq_qPochhammerInf_mul hqM]
    congr 1; congr 1
    have hj : j.1 ≤ M := by omega
    have hinv : (-q ^ j.1)⁻¹ = -(q ^ j.1)⁻¹ := by field_simp
    rw [hinv, mul_neg]
    congr 1
    apply mul_right_cancel₀ (pow_ne_zero j.1 hq₀)
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq₀), mul_one, ← pow_add,
      Nat.sub_add_cancel hj]
  simp_rw [hfac, Finset.prod_mul_distrib]
  have h0_split : TauCeti.qPochhammerInf (-1) (q ^ M) =
      2 * TauCeti.qPochhammerInf (-q ^ M) (q ^ M) := by
    rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def,
      TauCeti.tprod_one_sub_pow_mul_eq hqM (-1)]
    have h1 : q ^ M * (-1 : ℂ) = -q ^ M := by ring
    rw [h1]; ring
  have hnm1_split : TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ (n - 1)) =
      TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ M) *
        TauCeti.qPochhammerInf (-q ^ M) (q ^ M) := by
    have hqnm1 : ‖q ^ (n - 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [← tprod_qPochhammerInf_mul_pow hqnm1 (by omega : 1 ≤ 2) (-q ^ (n - 1)),
      Fin.prod_univ_two]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
      show (q ^ (n - 1)) ^ 2 = q ^ M by rw [← pow_mul]; congr 1; omega,
      show -q ^ (n - 1) * q ^ (n - 1) = -q ^ M by
        rw [neg_mul, ← pow_add]; congr 2; omega]
  have hp1 : (∏ j : Fin n, TauCeti.qPochhammerInf (-q ^ j.1) (q ^ M)) =
      (2 * TauCeti.qPochhammerInf (-q ^ M) (q ^ M)) *
      (∏ m ∈ Finset.Ico 1 (n - 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
      TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ M) := by
    have hico : (∏ x ∈ Finset.range (n - 2), TauCeti.qPochhammerInf (-q ^ (x + 1)) (q ^ M)) =
        ∏ m ∈ Finset.Ico 1 (n - 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M) := by
      rw [Finset.prod_Ico_eq_prod_range, show n - 1 - 1 = n - 2 by omega]
      exact Finset.prod_congr rfl fun k _ ↦
        congrArg (TauCeti.qPochhammerInf · (q ^ M)) (by congr 2; ring)
    calc (∏ j : Fin n, TauCeti.qPochhammerInf (-q ^ j.1) (q ^ M))
      _ = ∏ k ∈ Finset.range (((n - 2) + 1) + 1),
            TauCeti.qPochhammerInf (-q ^ k) (q ^ M) := by
          rw [Fin.prod_univ_eq_prod_range (fun k ↦ TauCeti.qPochhammerInf (-q ^ k) (q ^ M))]
          exact congrArg (Finset.prod · _) (congrArg Finset.range (by omega))
      _ = (∏ x ∈ Finset.range (n - 2), TauCeti.qPochhammerInf (-q ^ (x + 1)) (q ^ M)) *
            TauCeti.qPochhammerInf (-1) (q ^ M) *
            TauCeti.qPochhammerInf (-q ^ ((n - 2) + 1)) (q ^ M) := by
          rw [Finset.prod_range_succ, Finset.prod_range_succ', pow_zero]
      _ = _ := by
          rw [hico, h0_split, show (n - 2) + 1 = n - 1 by omega]; ring
  have hp2 : (∏ j : Fin n, TauCeti.qPochhammerInf (-q ^ (M - j.1)) (q ^ M)) =
      TauCeti.qPochhammerInf (-q ^ M) (q ^ M) *
      (∏ m ∈ Finset.Ico n M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
      TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ M) := by
    have hico : (∏ x ∈ Finset.range (n - 2),
          TauCeti.qPochhammerInf (-q ^ (M - (x + 1))) (q ^ M)) =
        ∏ m ∈ Finset.Ico n M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M) := by
      rw [Finset.prod_Ico_eq_prod_range, show M - n = n - 2 by omega]
      refine Finset.prod_bij (fun k _ ↦ n - 3 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb _; simp only [Finset.mem_range] at ha hb; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨n - 3 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; simp only [Finset.mem_range] at hk
        exact congrArg (TauCeti.qPochhammerInf · (q ^ M)) (by congr 2; omega)
    calc (∏ j : Fin n, TauCeti.qPochhammerInf (-q ^ (M - j.1)) (q ^ M))
      _ = ∏ k ∈ Finset.range (((n - 2) + 1) + 1),
            TauCeti.qPochhammerInf (-q ^ (M - k)) (q ^ M) := by
          rw [Fin.prod_univ_eq_prod_range
            (fun k ↦ TauCeti.qPochhammerInf (-q ^ (M - k)) (q ^ M))]
          exact congrArg (Finset.prod · _) (congrArg Finset.range (by omega))
      _ = (∏ x ∈ Finset.range (n - 2),
            TauCeti.qPochhammerInf (-q ^ (M - (x + 1))) (q ^ M)) *
            TauCeti.qPochhammerInf (-q ^ M) (q ^ M) *
            TauCeti.qPochhammerInf (-q ^ (M - ((n - 2) + 1))) (q ^ M) := by
          rw [Finset.prod_range_succ, Finset.prod_range_succ', Nat.sub_zero]
      _ = _ := by
          rw [hico, show M - ((n - 2) + 1) = n - 1 by omega]; ring
  have hIco : Finset.Ico 1 M =
      (Finset.Ico 1 (n - 1) ∪ Finset.Ico n M) ∪ {n - 1} := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj1 : Disjoint (Finset.Ico 1 (n - 1)) (Finset.Ico n M) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  have hdisj2 : Disjoint (Finset.Ico 1 (n - 1) ∪ Finset.Ico n M) {n - 1} :=
    Finset.disjoint_singleton_right.mpr fun h ↦ by
      simp only [Finset.mem_union, Finset.mem_Ico] at h; omega
  have hall_Ico :
      (∏ m ∈ Finset.Ico 1 (n - 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
        (∏ m ∈ Finset.Ico n M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
        TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ M) =
      ∏ m ∈ Finset.Ico 1 M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M) := by
    rw [hIco, Finset.prod_union hdisj2, Finset.prod_union hdisj1, Finset.prod_singleton]
  have hq_neg :
      (∏ m ∈ Finset.Ico 1 M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
        TauCeti.qPochhammerInf (-q ^ M) (q ^ M) =
      TauCeti.qPochhammerInf (-q) q := by
    rw [← tprod_qPochhammerInf_mul_pow hq (by omega : 1 ≤ M) (-q),
      Fin.prod_univ_eq_prod_range (fun j ↦ TauCeti.qPochhammerInf (-q * q ^ j) (q ^ M)),
      show Finset.range M = Finset.range ((M - 1) + 1) by congr 1; omega,
      Finset.prod_range_succ]
    congr 1
    · rw [Finset.prod_Ico_eq_prod_range]
      refine Finset.prod_congr rfl fun k _ ↦
        congrArg (TauCeti.qPochhammerInf · (q ^ M))
          (by rw [neg_mul, ← pow_succ']; congr 2; omega)
    · exact congrArg (TauCeti.qPochhammerInf · (q ^ M))
        (by rw [neg_mul, ← pow_succ', show M - 1 + 1 = M by omega])
  rw [hp1, hp2]
  calc ((2 * TauCeti.qPochhammerInf (-q ^ M) (q ^ M)) *
          (∏ m ∈ Finset.Ico 1 (n - 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ M)) *
        (TauCeti.qPochhammerInf (-q ^ M) (q ^ M) *
          (∏ m ∈ Finset.Ico n M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ M))
    _ = 2 * ((∏ m ∈ Finset.Ico 1 (n - 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          (∏ m ∈ Finset.Ico n M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ M) *
          TauCeti.qPochhammerInf (-q ^ M) (q ^ M)) *
        (TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ M) *
          TauCeti.qPochhammerInf (-q ^ M) (q ^ M)) := by ring
    _ = 2 * TauCeti.qPochhammerInf (-q) q *
          TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ (n - 1)) := by
        rw [hall_Ico, hq_neg, ← hnm1_split]

private lemma pair_prod_baseD {n : ℕ} (hn : 2 ≤ n) (q : ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)) q *
        TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)⁻¹) q *
        TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)) q *
        TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)⁻¹) q) =
      (∏ s ∈ Finset.Ico 1 (2 * n - 2),
        TauCeti.qPochhammerInf (q * zetaD n ^ s) q ^ n) *
      (∏ k ∈ Finset.range (n - 1),
        TauCeti.qPochhammerInf (q * zetaD n ^ (2 * k + 1)) q) *
      TauCeti.qPochhammerInf (q * zetaD n ^ (n - 1)) q := by
  set M : ℕ := 2 * n - 2
  let fTerm : ℕ → ℂ := fun a ↦ TauCeti.qPochhammerInf (q * zetaD n ^ a) q
  have hζM : zetaD n ^ M = 1 := zetaD_pow_two_nm1 hn
  have harg_pair (i j : Fin n) (hij : i < j) :
      (baseXD n i / baseXD n j = zetaD n ^ (M + i.1 - j.1)) ∧
      ((baseXD n i / baseXD n j)⁻¹ = zetaD n ^ (j.1 - i.1)) ∧
      (baseXD n i * baseXD n j = zetaD n ^ (i.1 + j.1)) ∧
      ((baseXD n i * baseXD n j)⁻¹ = zetaD n ^ (M - i.1 - j.1)) := by
    have hij' : i.1 < j.1 := hij
    have hj : j.1 < n := j.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_eq_iff (baseXD_ne_zero n j)]
      calc baseXD n i = 1 * zetaD n ^ i.1 := (one_mul _).symm
        _ = zetaD n ^ M * zetaD n ^ i.1 := by rw [hζM]
        _ = zetaD n ^ (M + i.1) := (pow_add _ _ _).symm
        _ = zetaD n ^ (M + i.1 - j.1) * zetaD n ^ j.1 := by rw [← pow_add]; congr 1; omega
    · rw [inv_div, div_eq_iff (baseXD_ne_zero n i)]
      calc baseXD n j = zetaD n ^ j.1 := rfl
        _ = zetaD n ^ (j.1 - i.1) * zetaD n ^ i.1 := by rw [← pow_add]; congr 1; omega
    · calc baseXD n i * baseXD n j = zetaD n ^ i.1 * zetaD n ^ j.1 := rfl
        _ = zetaD n ^ (i.1 + j.1) := by rw [← pow_add]
    · apply inv_eq_of_mul_eq_one_right
      calc baseXD n i * baseXD n j * zetaD n ^ (M - i.1 - j.1)
        _ = zetaD n ^ (i.1 + j.1) * zetaD n ^ (M - i.1 - j.1) := by
            rw [show baseXD n i * baseXD n j = zetaD n ^ (i.1 + j.1) by
              simp only [baseXD, ← pow_add]]
        _ = zetaD n ^ M := by rw [← pow_add]; congr 1; omega
        _ = 1 := hζM
  let P := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hrew : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)) q *
          TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)⁻¹) q *
          TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)) q *
          TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)⁻¹) q) =
      (∏ p ∈ P, fTerm (M + p.1.1 - p.2.1)) *
      (∏ p ∈ P, fTerm (p.2.1 - p.1.1)) *
      (∏ p ∈ P, fTerm (p.1.1 + p.2.1) * fTerm (M - p.1.1 - p.2.1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_filter,
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.Ioi i))
      (fun j _ hj ↦ by simp only [Finset.mem_Ioi.not.mp hj, ↓reduceIte])]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hij := Finset.mem_Ioi.mp hj
    obtain ⟨h1, h2, h3, h4⟩ := harg_pair i j hij
    simp only [hij, ↓reduceIte]; dsimp only [fTerm]; rw [h2, h4, h1, h3]; ring
  have hfiber_card (g : Fin n × Fin n → ℕ) (s : ℕ) :
      (∏ p ∈ P.filter (fun p ↦ g p = s), fTerm (g p)) =
        fTerm s ^ (P.filter (fun p ↦ g p = s)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have hA : (∏ p ∈ P, fTerm (M + p.1.1 - p.2.1)) =
      ∏ s ∈ Finset.Ico (n - 1) M, fTerm s ^ (s - (n - 2)) := by
    have hfiber := Finset.prod_fiberwise_of_maps_to (s := P)
      (g := fun p : Fin n × Fin n ↦ M + p.1.1 - p.2.1) (t := Finset.Ico (n - 1) M)
      (fun p hp ↦ by
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
        have hi := p.1.2; have hj := p.2.2; simp only [Finset.mem_Ico]; omega)
      (fun p ↦ fTerm (M + p.1.1 - p.2.1))
    rw [← hfiber]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Ico] at hs
    rw [hfiber_card (fun p ↦ M + p.1.1 - p.2.1) s]; congr 1
    have hbij : (P.filter (fun p ↦ M + p.1.1 - p.2.1 = s)).card =
        (Finset.range (s - (n - 2))).card := by
      refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
      · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hi := p.1.2; have hj := p.2.2; rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ _; simp only [P, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp₁ hp₂; ext <;> omega
      · intro a ha; rw [Finset.mem_range] at ha
        refine ⟨(⟨a, by omega⟩, ⟨M + a - s, by omega⟩), ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        change a < M + a - s ∧ M + a - (M + a - s) = s; omega
    rw [hbij, Finset.card_range]
  have hB : (∏ p ∈ P, fTerm (p.2.1 - p.1.1)) =
      ∏ s ∈ Finset.Ico 1 n, fTerm s ^ (n - s) := by
    have hfiber := Finset.prod_fiberwise_of_maps_to (s := P)
      (g := fun p : Fin n × Fin n ↦ p.2.1 - p.1.1) (t := Finset.Ico 1 n)
      (fun p hp ↦ by
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
        have hi := p.1.2; have hj := p.2.2; simp only [Finset.mem_Ico]; omega)
      (fun p ↦ fTerm (p.2.1 - p.1.1))
    rw [← hfiber]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Ico] at hs
    rw [hfiber_card (fun p ↦ p.2.1 - p.1.1) s]; congr 1
    have hbij : (P.filter (fun p ↦ p.2.1 - p.1.1 = s)).card =
        (Finset.range (n - s)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
      · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hi := p.1.2; have hj := p.2.2; rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ _; simp only [P, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp₁ hp₂; ext <;> omega
      · intro a ha; rw [Finset.mem_range] at ha
        refine ⟨(⟨a, by omega⟩, ⟨a + s, by omega⟩), ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        change a < a + s ∧ a + s - a = s; omega
    rw [hbij, Finset.card_range]
  have hC : (∏ p ∈ P, fTerm (p.1.1 + p.2.1)) =
      (∏ s ∈ Finset.Ico 1 n, fTerm s ^ ((s + 1) / 2)) *
      (∏ s ∈ Finset.Ico n M, fTerm s ^ ((M - s + 1) / 2)) := by
    have hfiber := Finset.prod_fiberwise_of_maps_to (s := P)
      (g := fun p : Fin n × Fin n ↦ p.1.1 + p.2.1) (t := Finset.Ico 1 M)
      (fun p hp ↦ by
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
        have hi := p.1.2; have hj := p.2.2; simp only [Finset.mem_Ico]; omega)
      (fun p ↦ fTerm (p.1.1 + p.2.1))
    rw [← hfiber]
    have hunion : Finset.Ico 1 M = Finset.Ico 1 n ∪ Finset.Ico n M := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 n) (Finset.Ico n M) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      simp only [Finset.mem_Ico] at hs
      rw [hfiber_card (fun p ↦ p.1.1 + p.2.1) s]; congr 1
      have hbij : (P.filter (fun p ↦ p.1.1 + p.2.1 = s)).card =
          (Finset.range ((s + 1) / 2)).card := by
        refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
        · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_range]; omega
        · intro p₁ hp₁ p₂ hp₂ _; simp only [P, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp₁ hp₂; ext <;> omega
        · intro a ha; rw [Finset.mem_range] at ha
          refine ⟨(⟨a, by omega⟩, ⟨s - a, by omega⟩), ?_, rfl⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          change a < s - a ∧ a + (s - a) = s; omega
      rw [hbij, Finset.card_range]
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      simp only [Finset.mem_Ico] at hs
      rw [hfiber_card (fun p ↦ p.1.1 + p.2.1) s]; congr 1
      have hbij : (P.filter (fun p ↦ p.1.1 + p.2.1 = s)).card =
          (Finset.range ((M - s + 1) / 2)).card := by
        refine Finset.card_bij (fun p _ ↦ n - 1 - p.2.1) ?_ ?_ ?_
        · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hj := p.2.2; rw [Finset.mem_range]; omega
        · intro p₁ hp₁ p₂ hp₂ _
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have hj1 := p₁.2.2; have hj2 := p₂.2.2; ext <;> omega
        · intro a ha; rw [Finset.mem_range] at ha
          refine ⟨(⟨s - (n - 1 - a), by omega⟩, ⟨n - 1 - a, by omega⟩), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            change s - (n - 1 - a) < n - 1 - a ∧ s - (n - 1 - a) + (n - 1 - a) = s; omega
          · dsimp only; omega
      rw [hbij, Finset.card_range]
  have hD_prod : (∏ p ∈ P, fTerm (M - p.1.1 - p.2.1)) = ∏ p ∈ P, fTerm (p.1.1 + p.2.1) := by
    refine Finset.prod_bij (fun p _ ↦ (⟨n - 1 - p.2.1, by omega⟩, ⟨n - 1 - p.1.1, by omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hi := p.1.2; have hj := p.2.2; change n - 1 - p.2.1 < n - 1 - p.1.1; omega
    · intro p₁ hp₁ p₂ hp₂ h12
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 := congrArg (fun q : Fin n × Fin n ↦ q.1.1) h12
      have h2 := congrArg (fun q : Fin n × Fin n ↦ q.2.1) h12
      dsimp only at h1 h2
      have hi1 := p₁.1.2; have hj1 := p₁.2.2; have hi2 := p₂.1.2; have hj2 := p₂.2.2
      ext <;> omega
    · intro q hq'; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      have hi := q.1.2; have hj := q.2.2
      refine ⟨(⟨n - 1 - q.2.1, by omega⟩, ⟨n - 1 - q.1.1, by omega⟩), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        change n - 1 - q.2.1 < n - 1 - q.1.1; omega
      · ext <;> dsimp only <;> omega
    · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hi := p.1.2; have hj := p.2.2; dsimp only; congr 1; omega
  change _ = (∏ s ∈ Finset.Ico 1 M, fTerm s ^ n) *
    (∏ k ∈ Finset.range (n - 1), fTerm (2 * k + 1)) * fTerm (n - 1)
  rw [hrew, Finset.prod_mul_distrib, hD_prod, hA, hB, hC]
  let eL : ℕ → ℕ := fun s ↦
    (if n - 1 ≤ s ∧ s < M then s - (n - 2) else 0) +
    (if 1 ≤ s ∧ s < n then n - s else 0) +
    (((if 1 ≤ s ∧ s < n then (s + 1) / 2 else 0) +
      (if n ≤ s ∧ s < M then (M - s + 1) / 2 else 0)) +
     ((if 1 ≤ s ∧ s < n then (s + 1) / 2 else 0) +
      (if n ≤ s ∧ s < M then (M - s + 1) / 2 else 0)))
  let eR : ℕ → ℕ := fun s ↦
    n + (if s % 2 = 1 then 1 else 0) + (if s = n - 1 then 1 else 0)
  have hexp_s : ∀ s ∈ Finset.Ico 1 M, eL s = eR s := by
    intro s hs; simp only [Finset.mem_Ico] at hs; simp only [eL, eR]; split_ifs <;> omega
  have rewrite_sub (B : Finset ℕ) (hBsub : B ⊆ Finset.Ico 1 M) (g : ℕ → ℕ) :
      (∏ s ∈ B, fTerm s ^ g s) =
        ∏ s ∈ Finset.Ico 1 M, fTerm s ^ (if s ∈ B then g s else 0) := by
    rw [← Finset.prod_subset hBsub (fun s _ hs ↦ by simp only [hs, ↓reduceIte, pow_zero])]
    exact Finset.prod_congr rfl fun s hs ↦ by simp only [hs, ↓reduceIte]
  rw [rewrite_sub (Finset.Ico (n - 1) M)
      (fun s hs ↦ by simp only [Finset.mem_Ico] at hs ⊢; omega) _,
    rewrite_sub (Finset.Ico 1 n)
      (fun s hs ↦ by simp only [Finset.mem_Ico] at hs ⊢; omega) _,
    rewrite_sub (Finset.Ico 1 n)
      (fun s hs ↦ by simp only [Finset.mem_Ico] at hs ⊢; omega) _,
    rewrite_sub (Finset.Ico n M)
      (fun s hs ↦ by simp only [Finset.mem_Ico] at hs ⊢; omega) _]
  simp_rw [Finset.mem_Ico, ← Finset.prod_mul_distrib, ← pow_add]
  have hcongr_e :
      (∏ s ∈ Finset.Ico 1 M, fTerm s ^ eL s) =
        ∏ s ∈ Finset.Ico 1 M, fTerm s ^ eR s :=
    Finset.prod_congr rfl fun s hs ↦ by rw [hexp_s s hs]
  dsimp only [eL, eR] at hcongr_e
  rw [hcongr_e]
  simp_rw [pow_add, Finset.prod_mul_distrib]
  congr 1
  · congr 1
    · have hf1 : (∏ s ∈ Finset.Ico 1 M, fTerm s ^ (if s % 2 = 1 then 1 else 0)) =
          ∏ s ∈ (Finset.Ico 1 M).filter (fun s ↦ s % 2 = 1), fTerm s := by
        rw [Finset.prod_filter]
        exact Finset.prod_congr rfl fun s _ ↦ by split_ifs <;> simp only [pow_one, pow_zero]
      rw [hf1]
      refine (Finset.prod_bij (fun k _ ↦ 2 * k + 1) ?_ ?_ ?_ ?_).symm
      · intro k hk; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega
      · intro a _ b _ hab; omega
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_Ico] at hs
        exact ⟨s / 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
  · have hf2 : (∏ s ∈ Finset.Ico 1 M, fTerm s ^ (if s = n - 1 then 1 else 0)) =
        ∏ s ∈ (Finset.Ico 1 M).filter (fun s ↦ s = n - 1), fTerm s := by
      rw [Finset.prod_filter]
      exact Finset.prod_congr rfl fun s _ ↦ by split_ifs <;> simp only [pow_one, pow_zero]
    have hfilt : (Finset.Ico 1 M).filter (fun s ↦ s = n - 1) = {n - 1} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hf2, hfilt, Finset.prod_singleton]

private lemma ellipticVandermondeD_baseXD {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) :
    ellipticVandermondeD q (baseXD n) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (baseXD n i)⁻¹ * (1 - baseXD n i / baseXD n j) *
          (1 - baseXD n i * baseXD n j)) *
      ((TauCeti.qPochhammerInf (q ^ (2 * n - 2)) (q ^ (2 * n - 2)) /
          TauCeti.qPochhammerInf q q) ^ n *
        TauCeti.qPochhammerInf (-q) q *
        TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ (n - 1))) := by
  set M : ℕ := 2 * n - 2
  have hnm1_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  conv_lhs =>
    simp only [ellipticVandermondeD_def, thetaQ_def,
      TauCeti.qTheta_eq_qPochhammerInf_mul hq, TauCeti.qPochhammerInf_def]
  have hfac2 (i j : Fin n) :
      (baseXD n i)⁻¹ *
        ((1 - baseXD n i / baseXD n j) *
          (∏' m, (1 - q ^ (m + 1) * (baseXD n i / baseXD n j))) *
          ((1 - q * (baseXD n i / baseXD n j)⁻¹) *
            ∏' m, (1 - q ^ (m + 1) * (q * (baseXD n i / baseXD n j)⁻¹)))) *
        ((1 - baseXD n i * baseXD n j) *
          (∏' m, (1 - q ^ (m + 1) * (baseXD n i * baseXD n j))) *
          ((1 - q * (baseXD n i * baseXD n j)⁻¹) *
            ∏' m, (1 - q ^ (m + 1) * (q * (baseXD n i * baseXD n j)⁻¹)))) =
      ((baseXD n i)⁻¹ * (1 - baseXD n i / baseXD n j) * (1 - baseXD n i * baseXD n j)) *
        (TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)) q *
          TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)⁻¹) q *
          TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)) q *
          TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)⁻¹) q) := by
    simp only [TauCeti.qPochhammerInf_def]
    have hs1 := (TauCeti.tprod_one_sub_pow_mul_eq hq (baseXD n i / baseXD n j)).symm
    have hs2 := (TauCeti.tprod_one_sub_pow_mul_eq hq (baseXD n i * baseXD n j)).symm
    rw [← hs1, ← hs2]; ring
  simp_rw [hfac2]
  have hsplit2 :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((baseXD n i)⁻¹ * (1 - baseXD n i / baseXD n j) * (1 - baseXD n i * baseXD n j)) *
          (TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)) q *
            TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)⁻¹) q *
            TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)) q *
            TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)⁻¹) q)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (baseXD n i)⁻¹ * (1 - baseXD n i / baseXD n j) * (1 - baseXD n i * baseXD n j)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)) q *
            TauCeti.qPochhammerInf (q * (baseXD n i / baseXD n j)⁻¹) q *
            TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)) q *
            TauCeti.qPochhammerInf (q * (baseXD n i * baseXD n j)⁻¹) q := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib
  rw [hsplit2, pair_prod_baseD hn q]
  congr 1
  let fTerm : ℕ → ℂ := fun a ↦ TauCeti.qPochhammerInf (q * zetaD n ^ a) q
  have hroot_all : (∏ s ∈ Finset.Ico 1 M, fTerm s ^ n) =
      (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n := by
    rw [Finset.prod_pow, ← prod_qPochhammerInf_roots_of_unity hq (by omega : 1 ≤ M)]
    congr 1
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    dsimp only [fTerm]; rw [zetaD_pow]
    have hM2 : (M : ℂ) = 2 * ((n - 1 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : M = 2 * (n - 1))
    rw [hM2]
    exact congrArg (fun z ↦ TauCeti.qPochhammerInf (q * cexp z) q)
      (by field_simp [hnm1_ne])
  have hroot_odd : (∏ k ∈ Finset.range (n - 1), fTerm (2 * k + 1)) =
      TauCeti.qPochhammerInf (-q ^ (n - 1)) (q ^ (n - 1)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun r ↦ fTerm (2 * r + 1)) (n - 1),
      ← prod_qPochhammerInf_neg_roots_of_unity hq (by omega : 1 ≤ n - 1)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    dsimp only [fTerm]; rw [zetaD_pow]
  have hfnm1 : fTerm (n - 1) = TauCeti.qPochhammerInf (-q) q := by
    simp only [fTerm, zetaD_pow_nm1 hn, mul_neg_one]
  dsimp only [fTerm] at hfnm1
  rw [hroot_all, hroot_odd, hfnm1]; ring

private lemma lhsD_eq_rhsD_base {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    lhsD n q (baseXD n) = rhsD n q (baseXD n) := by
  have hqM : ‖q ^ (2 * n - 2)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hL : lhsD n q (baseXD n) =
      (∏ j : Fin n, thetaQ (q ^ (2 * n - 2)) (-q ^ j.1)) *
      (2 * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (baseXD n i)⁻¹ * (1 - baseXD n i / baseXD n j) *
          (1 - baseXD n i * baseXD n j)) := by
    simp only [lhsD, rowEntryD]
    have hmat : (Matrix.of fun i j : Fin n ↦
          (baseXD n i) ^ (-((n - 1 - j.1 : ℕ) : ℤ)) *
            thetaQ (q ^ (2 * n - 2)) (-q ^ j.1 * (baseXD n i) ^ (2 * n - 2)) +
          (baseXD n i) ^ ((n - 1 - j.1 : ℕ) : ℤ) *
            thetaQ (q ^ (2 * n - 2)) (-q ^ j.1 * (baseXD n i) ^ (-((2 * n - 2 : ℕ) : ℤ)))) =
        Matrix.of fun i j : Fin n ↦
          thetaQ (q ^ (2 * n - 2)) (-q ^ j.1) *
            ((baseXD n i) ^ (-((n - 1 - j.1 : ℕ) : ℤ)) +
              (baseXD n i) ^ ((n - 1 - j.1 : ℕ) : ℤ)) := by
      ext i j
      simp only [Matrix.of_apply, _root_.zpow_neg, zpow_natCast, baseXD_pow_two_nm1 hn,
        inv_one, mul_one]
      ring
    have hdet := Matrix.det_mul_row (fun j : Fin n ↦ thetaQ (q ^ (2 * n - 2)) (-q ^ j.1))
      (Matrix.of fun i j : Fin n ↦
        (baseXD n i) ^ (-((n - 1 - j.1 : ℕ) : ℤ)) +
          (baseXD n i) ^ ((n - 1 - j.1 : ℕ) : ℤ))
    simp only [Matrix.of_apply] at hdet
    rw [hmat, hdet, det_laurent_D (by omega : 1 ≤ n) (baseXD n) (baseXD_ne_zero n)]
  dsimp only [rhsD]
  rw [hL, thetaQ_prod_baseD hn hq hq₀, ellipticVandermondeD_baseXD hn hq, div_pow, div_pow]
  have hq_ne1 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq_neM : TauCeti.qPochhammerInf (q ^ (2 * n - 2)) (q ^ (2 * n - 2)) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqM hqM
  field_simp [hq_ne1, hq_neM]; ring

private def GenD (n : ℕ) (q : ℂ) (y : Fin n → ℂ) : Prop :=
  (∀ i, y i ≠ 0) ∧
  (∀ i j, i ≠ j → ∀ r : ℤ, y i / y j ≠ q ^ r) ∧
  (∀ i j, i ≠ j → ∀ r : ℤ, y i * y j ≠ q ^ r) ∧
  (∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ n - 1 → ∀ r : ℤ, y i ^ 2 ≠ q ^ r) ∧
  (∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ n - 1 → ∀ r : ℤ, y i ≠ q ^ r) ∧
  (∀ i m, i ≠ m → ∀ r : ℤ, y i * baseXD n m ≠ q ^ r) ∧
  (∀ i m, i ≠ m → ∀ r : ℤ, y i * (baseXD n m)⁻¹ ≠ q ^ r) ∧
  (∀ i m, i ≠ m → y i ≠ baseXD n m) ∧
  (∀ i : Fin n, i.1 = 0 → y i = 1 ∨ ∀ r : ℤ, y i ^ 2 ≠ q ^ r) ∧
  (∀ i : Fin n, i.1 = n - 1 → y i = -1 ∨ ∀ r : ℤ, y i ^ 2 ≠ q ^ r)

private lemma baseXD_genD {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    GenD n q (baseXD n) := by
  refine ⟨baseXD_ne_zero n, baseXD_div_ne hn hq hq₀, baseXD_mul_ne hn hq hq₀,
    baseXD_sq_ne hn hq hq₀, baseXD_ne_zpow hn hq hq₀,
    fun i m him r ↦ baseXD_mul_ne hn hq hq₀ i m him r,
    fun i m him r hr ↦ baseXD_div_ne hn hq hq₀ i m him r (by rwa [div_eq_mul_inv]),
    fun i m him h ↦ baseXD_div_ne hn hq hq₀ i m him 0
      (by rw [h, div_self (baseXD_ne_zero n m), zpow_zero]),
    fun i hi0 ↦ Or.inl (by rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact baseXD_zero hn),
    ?_⟩
  intro i hilast
  exact Or.inl (by rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hilast]; exact baseXD_last hn)

private lemma genD_update {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (z : Fin n → ℂ) (k : Fin n) (hz : GenD n q z) :
    GenD n q (Function.update z k (baseXD n k)) := by
  obtain ⟨hz0, hdiv, hmul, hsq, hpow, hxmul, hxinv, hxne, hz_zero0, hz_last0⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]; exact baseXD_ne_zero n i
    · rw [Function.update_of_ne hik]; exact hz0 i
  · intro i j hij r hr
    by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := hij.symm
      rw [Function.update_self, Function.update_of_ne hjk] at hr
      refine hxinv j i hjk (-r) ?_
      rw [_root_.zpow_neg]
      apply mul_left_cancel₀ (baseXD_ne_zero n i)
      have hinv : baseXD n i * (baseXD n i)⁻¹ = 1 :=
        mul_inv_cancel₀ (baseXD_ne_zero n i)
      calc baseXD n i * (z j * (baseXD n i)⁻¹) = (baseXD n i * (baseXD n i)⁻¹) * z j := by ring
        _ = z j := by rw [hinv, one_mul]
        _ = baseXD n i * (q ^ r)⁻¹ := by
            have h1 := (div_eq_iff (hz0 j)).mp hr
            rw [h1]; field_simp [zpow_ne_zero r hq₀]
    · by_cases hjk : j = k
      · subst hjk
        rw [Function.update_self, Function.update_of_ne hik] at hr
        exact hxinv i j hik r (by rwa [← div_eq_mul_inv])
      · rw [Function.update_of_ne hik, Function.update_of_ne hjk] at hr
        exact hdiv i j hij r hr
  · intro i j hij r hr
    by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := hij.symm
      rw [Function.update_self, Function.update_of_ne hjk] at hr
      exact hxmul j i hjk r (by rwa [mul_comm])
    · by_cases hjk : j = k
      · subst hjk
        rw [Function.update_self, Function.update_of_ne hik] at hr
        exact hxmul i j hik r hr
      · rw [Function.update_of_ne hik, Function.update_of_ne hjk] at hr
        exact hmul i j hij r hr
  · intro i hi0 hilast r hr
    by_cases hik : i = k
    · subst hik; rw [Function.update_self] at hr
      exact baseXD_sq_ne hn hq hq₀ i hi0 hilast r hr
    · rw [Function.update_of_ne hik] at hr; exact hsq i hi0 hilast r hr
  · intro i hi0 hilast r hr
    by_cases hik : i = k
    · subst hik; rw [Function.update_self] at hr
      exact baseXD_ne_zpow hn hq hq₀ i hi0 hilast r hr
    · rw [Function.update_of_ne hik] at hr; exact hpow i hi0 hilast r hr
  · intro i m him r hr
    by_cases hik : i = k
    · subst hik; rw [Function.update_self] at hr
      exact baseXD_mul_ne hn hq hq₀ i m him r hr
    · rw [Function.update_of_ne hik] at hr; exact hxmul i m him r hr
  · intro i m him r hr
    by_cases hik : i = k
    · subst hik; rw [Function.update_self] at hr
      exact baseXD_div_ne hn hq hq₀ i m him r (by rwa [div_eq_mul_inv])
    · rw [Function.update_of_ne hik] at hr; exact hxinv i m him r hr
  · intro i m him h
    by_cases hik : i = k
    · subst hik; rw [Function.update_self] at h
      exact baseXD_div_ne hn hq hq₀ i m him 0
        (by rw [h, div_self (baseXD_ne_zero n m), zpow_zero])
    · rw [Function.update_of_ne hik] at h; exact hxne i m him h
  · intro i hi0
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]
      exact Or.inl (by rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact baseXD_zero hn)
    · rw [Function.update_of_ne hik]; exact hz_zero0 i hi0
  · intro i hilast
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]
      exact Or.inl (by rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hilast]; exact baseXD_last hn)
    · rw [Function.update_of_ne hik]; exact hz_last0 i hilast

private lemma exp_two_pi_I_sub_int_tau {q τ : ℂ} (hqτ : cexp (2 * π * I * τ) = q)
    (u : ℂ) (r : ℤ) :
    cexp (2 * π * I * (u - (r : ℂ) * τ)) = cexp (2 * π * I * u) * (q ^ r)⁻¹ := by
  rw [sub_eq_add_neg, mul_add, Complex.exp_add,
    show 2 * π * I * -((r : ℂ) * τ) = ((-r : ℤ) : ℂ) * (2 * π * I * τ) by push_cast; ring,
    Complex.exp_int_mul, hqτ, _root_.zpow_neg]

private lemma differentiable_rowEntryD_exp {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (j : Fin n) :
    Differentiable ℂ (fun u ↦ rowEntryD n q j (cexp (2 * π * I * u))) := by
  set M : ℕ := 2 * n - 2
  have hqM : ‖q ^ M‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have h1 : (fun u ↦ rowEntryD n q j (cexp (2 * π * I * u))) = fun u ↦
      cexp (2 * π * I * u) ^ (-((n - 1 - j.1 : ℕ) : ℤ)) *
        thetaQ (q ^ M) ((-q ^ j.1) * cexp (2 * π * I * ((M : ℂ) * u))) +
      cexp (2 * π * I * u) ^ ((n - 1 - j.1 : ℕ) : ℤ) *
        thetaQ (q ^ M) ((-q ^ j.1) * cexp (2 * π * I * ((-(M : ℂ)) * u))) := by
    ext u
    dsimp only [rowEntryD]
    have he1 : cexp (2 * π * I * u) ^ M = cexp (2 * π * I * ((M : ℂ) * u)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have he2 : cexp (2 * π * I * u) ^ (-(M : ℤ)) =
        cexp (2 * π * I * ((-(M : ℂ)) * u)) := by
      rw [_root_.zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    rw [he1, he2]
  rw [h1]
  exact ((Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)).mul
    ((differentiable_thetaQ_mul_exp hqM (neg_ne_zero.mpr (pow_ne_zero _ hq₀))).comp
      (by fun_prop))).add
    ((Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)).mul
    ((differentiable_thetaQ_mul_exp hqM (neg_ne_zero.mpr (pow_ne_zero _ hq₀))).comp
      (by fun_prop)))

private lemma differentiable_lhsD_update_exp {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (z : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (fun u ↦ lhsD n q (Function.update z k (cexp (2 * π * I * u)))) := by
  refine differentiable_det_updateRow _ k (fun i hik j u ↦ ?_) (fun j ↦ ?_)
  · simp only [Matrix.of_apply, Function.update_of_ne hik]
  · simp only [Matrix.of_apply, Function.update_self]
    exact differentiable_rowEntryD_exp hn hq hq₀ j

private lemma rowEntryD_q_mul {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (j : Fin n) {w : ℂ} (hw : w ≠ 0) :
    rowEntryD n q j (q * w) =
      (q ^ (-((n - 1 : ℕ) : ℤ)) * w ^ (-((2 * n - 2 : ℕ) : ℤ))) * rowEntryD n q j w := by
  dsimp only [rowEntryD]
  set M : ℕ := 2 * n - 2
  have hqM : ‖q ^ M‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqM₀ : q ^ M ≠ 0 := pow_ne_zero M hq₀
  rw [mul_zpow, mul_pow, mul_zpow, mul_zpow]
  have harg1 : -q ^ j.1 * (q ^ M * w ^ M) = (-q ^ j.1 * w ^ M) * (q ^ M) ^ (1 : ℤ) := by
    rw [zpow_one]; ring
  have hne1 : -q ^ j.1 * w ^ M ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq₀)) (pow_ne_zero _ hw)
  have harg2 : -q ^ j.1 * (q ^ (-(M : ℤ)) * w ^ (-(M : ℤ))) =
      (-q ^ j.1 * w ^ (-(M : ℤ))) * (q ^ M) ^ (-1 : ℤ) := by
    rw [zpow_neg_one, _root_.zpow_neg q (M : ℤ), zpow_natCast]; ring
  have hne2 : -q ^ j.1 * w ^ (-(M : ℤ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq₀)) (zpow_ne_zero _ hw)
  rw [harg1, thetaQ_shift hqM hqM₀ hne1 1, harg2, thetaQ_shift hqM hqM₀ hne2 (-1)]
  have hp1 : (-(-q ^ j.1 * w ^ M)) ^ (-(1 : ℤ)) * (q ^ M) ^ (-((1 : ℤ) * (1 - 1) / 2)) =
      (q ^ j.1)⁻¹ * (w ^ M)⁻¹ := by
    rw [show (-((1 : ℤ) * (1 - 1) / 2)) = 0 by decide, zpow_zero, mul_one, zpow_neg_one,
      show -(-q ^ j.1 * w ^ M) = q ^ j.1 * w ^ M by ring, mul_inv]
  have hp2 : (-(-q ^ j.1 * w ^ (-(M : ℤ)))) ^ (-(-1 : ℤ)) *
      (q ^ M) ^ (-((-1 : ℤ) * (-1 - 1) / 2)) =
      q ^ j.1 * (w ^ M)⁻¹ * (q ^ M)⁻¹ := by
    rw [show (-((-1 : ℤ) * (-1 - 1) / 2)) = -1 by decide, neg_neg, zpow_one, zpow_neg_one,
      _root_.zpow_neg, zpow_natCast]
    ring
  rw [hp1, hp2]
  simp only [_root_.zpow_neg, zpow_natCast]
  have hj : j.1 < n := j.2
  have hq_exp1 : (q ^ (n - 1 - j.1))⁻¹ * (q ^ j.1)⁻¹ = (q ^ (n - 1))⁻¹ := by
    rw [← mul_inv, ← pow_add]; congr 2; omega
  have hq_exp2 : q ^ (n - 1 - j.1) * (q ^ j.1 * (q ^ M)⁻¹) = (q ^ (n - 1))⁻¹ := by
    have hM_eq : M = (n - 1) + (n - 1 - j.1 + j.1) := by omega
    rw [hM_eq, pow_add, mul_inv]
    field_simp [pow_ne_zero _ hq₀]
    rw [← pow_add]
  calc (q ^ (n - 1 - j.1))⁻¹ * (w ^ (n - 1 - j.1))⁻¹ *
        ((q ^ j.1)⁻¹ * (w ^ M)⁻¹ * thetaQ (q ^ M) (-q ^ j.1 * w ^ M)) +
      q ^ (n - 1 - j.1) * w ^ (n - 1 - j.1) *
        (q ^ j.1 * (w ^ M)⁻¹ * (q ^ M)⁻¹ * thetaQ (q ^ M) (-q ^ j.1 * (w ^ M)⁻¹))
    _ = ((q ^ (n - 1 - j.1))⁻¹ * (q ^ j.1)⁻¹) * ((w ^ M)⁻¹ * (w ^ (n - 1 - j.1))⁻¹) *
          thetaQ (q ^ M) (-q ^ j.1 * w ^ M) +
        (q ^ (n - 1 - j.1) * (q ^ j.1 * (q ^ M)⁻¹)) * ((w ^ M)⁻¹ * w ^ (n - 1 - j.1)) *
          thetaQ (q ^ M) (-q ^ j.1 * (w ^ M)⁻¹) := by ring
    _ = (q ^ (n - 1))⁻¹ * (w ^ M)⁻¹ *
          ((w ^ (n - 1 - j.1))⁻¹ * thetaQ (q ^ M) (-q ^ j.1 * w ^ M) +
            w ^ (n - 1 - j.1) * thetaQ (q ^ M) (-q ^ j.1 * (w ^ M)⁻¹)) := by
        rw [hq_exp1, hq_exp2]; ring

private lemma lhsD_update_add_tau {n : ℕ} (hn : 2 ≤ n) {q τ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hqτ : cexp (2 * π * I * τ) = q) (z : Fin n → ℂ) (k : Fin n) (u : ℂ) :
    lhsD n q (Function.update z k (cexp (2 * π * I * (u + τ)))) =
      (q ^ (-((n - 1 : ℕ) : ℤ)) * cexp (2 * π * I * u) ^ (-((2 * n - 2 : ℕ) : ℤ))) *
        lhsD n q (Function.update z k (cexp (2 * π * I * u))) := by
  let cτ : ℂ := q ^ (-((n - 1 : ℕ) : ℤ)) * cexp (2 * π * I * u) ^ (-((2 * n - 2 : ℕ) : ℤ))
  have hmat : (Matrix.of fun i j : Fin n ↦
        rowEntryD n q j (Function.update z k (cexp (2 * π * I * (u + τ))) i)) =
      Matrix.of fun i j : Fin n ↦
        (if i = k then cτ else 1) *
          rowEntryD n q j (Function.update z k (cexp (2 * π * I * u)) i) := by
    ext i j
    simp only [Matrix.of_apply]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self, Function.update_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        exp_two_pi_I_add_tau hqτ, rowEntryD_q_mul hn hq hq₀ j (exp_ne_zero _)]
    · rw [Function.update_of_ne hik, Function.update_of_ne hik,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hik), one_mul]
  dsimp only [lhsD]
  have hdet := Matrix.det_mul_column
    (fun i : Fin n ↦ if i = k then cτ else 1)
    (Matrix.of fun i j : Fin n ↦ rowEntryD n q j (Function.update z k (cexp (2 * π * I * u)) i))
  simp only [Matrix.of_apply] at hdet
  have hprod : ∏ i : Fin n, (if i = k then cτ else 1) = cτ := by
    rw [Finset.prod_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  rw [hmat, hdet, hprod]

private lemma lhsD_update_mult_int {n : ℕ} (hn : 2 ≤ n) {q τ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hqτ : cexp (2 * π * I * τ) = q) (z : Fin n → ℂ) (k : Fin n) (r : ℤ) :
    ∃ Mr : ℂ → ℂ, Differentiable ℂ Mr ∧ (∀ u, Mr u ≠ 0) ∧
      ∀ u, lhsD n q (Function.update z k (cexp (2 * π * I * (u + (r : ℂ) * τ)))) =
        Mr u * lhsD n q (Function.update z k (cexp (2 * π * I * u))) := by
  let A : ℂ → ℂ := fun u ↦ lhsD n q (Function.update z k (cexp (2 * π * I * u)))
  let M_mult : ℂ → ℂ := fun u ↦
    q ^ (-((n - 1 : ℕ) : ℤ)) * cexp (2 * π * I * u) ^ (-((2 * n - 2 : ℕ) : ℤ))
  have hM_diff : Differentiable ℂ M_mult :=
    Differentiable.const_mul
      (Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)) _
  have hM_ne (u : ℂ) : M_mult u ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq₀) (zpow_ne_zero _ (exp_ne_zero _))
  have hAτ (u : ℂ) : A (u + τ) = M_mult u * A u :=
    lhsD_update_add_tau hn hq hq₀ hqτ z k u
  have hnat (m : ℕ) :
      (∃ Mp : ℂ → ℂ, Differentiable ℂ Mp ∧ (∀ u, Mp u ≠ 0) ∧
        ∀ u, A (u + (m : ℂ) * τ) = Mp u * A u) ∧
      (∃ Mn : ℂ → ℂ, Differentiable ℂ Mn ∧ (∀ u, Mn u ≠ 0) ∧
        ∀ u, A (u - (m : ℂ) * τ) = Mn u * A u) := by
    induction m with
    | zero =>
      refine ⟨⟨fun _ ↦ 1, differentiable_const 1, fun _ ↦ one_ne_zero,
          fun u ↦ by simp only [CharP.cast_eq_zero, zero_mul, add_zero, one_mul]⟩,
        ⟨fun _ ↦ 1, differentiable_const 1, fun _ ↦ one_ne_zero,
          fun u ↦ by simp only [CharP.cast_eq_zero, zero_mul, sub_zero, one_mul]⟩⟩
    | succ m ih =>
      obtain ⟨⟨Mp, hMp_d, hMp_ne, hMp_eq⟩, ⟨Mn, hMn_d, hMn_ne, hMn_eq⟩⟩ := ih
      refine ⟨⟨fun u ↦ M_mult (u + (m : ℂ) * τ) * Mp u,
          (hM_diff.comp (by fun_prop)).mul hMp_d,
          fun u ↦ mul_ne_zero (hM_ne _) (hMp_ne u), fun u ↦ ?_⟩,
        ⟨fun u ↦ (M_mult (u - ((m + 1 : ℕ) : ℂ) * τ))⁻¹ * Mn u,
          ((hM_diff.comp (by fun_prop)).inv fun u ↦ hM_ne _).mul hMn_d,
          fun u ↦ mul_ne_zero (inv_ne_zero (hM_ne _)) (hMn_ne u), fun u ↦ ?_⟩⟩
      · rw [show u + ((m + 1 : ℕ) : ℂ) * τ = (u + (m : ℂ) * τ) + τ by push_cast; ring,
          hAτ, hMp_eq]; ring
      · have hs := hAτ (u - ((m + 1 : ℕ) : ℂ) * τ)
        rw [show u - ((m + 1 : ℕ) : ℂ) * τ + τ = u - (m : ℂ) * τ by push_cast; ring,
          hMn_eq] at hs
        dsimp only
        rw [mul_assoc, hs, inv_mul_cancel_left₀ (hM_ne _)]
  cases r with
  | ofNat m => exact (hnat m).1
  | negSucc m =>
    obtain ⟨Mn, hMn_d, hMn_ne, hMn_eq⟩ := (hnat (m + 1)).2
    refine ⟨Mn, hMn_d, hMn_ne, fun u ↦ ?_⟩
    have h1 : u + (Int.negSucc m : ℂ) * τ = u - ((m + 1 : ℕ) : ℂ) * τ := by push_cast; ring
    change A (u + (Int.negSucc m : ℂ) * τ) = Mn u * A u
    rw [h1, hMn_eq]

private lemma lhsD_update_shift_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {q τ : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (hqτ : cexp (2 * π * I * τ) = q) (z : Fin n → ℂ) (k : Fin n)
    (u₀ : ℂ) (r : ℤ) :
    lhsD n q (Function.update z k (cexp (2 * π * I * (u₀ - (r : ℂ) * τ)))) = 0 ↔
      lhsD n q (Function.update z k (cexp (2 * π * I * u₀))) = 0 := by
  obtain ⟨Mr, _, hMr_ne, hMr_eq⟩ := lhsD_update_mult_int hn hq hq₀ hqτ z k r
  have h1 := hMr_eq (u₀ - (r : ℂ) * τ)
  rw [sub_add_cancel] at h1
  rw [h1, mul_eq_zero, or_iff_right (hMr_ne _)]

private noncomputable def rhsUpdateConst {n : ℕ} (q : ℂ) (z : Fin n → ℂ) (k : Fin n) : ℂ :=
  4 * (TauCeti.qPochhammerInf q q /
    TauCeti.qPochhammerInf (q ^ (2 * n - 2)) (q ^ (2 * n - 2))) ^ n *
  (∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
    (z i)⁻¹ * thetaQ q (z i / z j) * thetaQ q (z i * z j)) *
  (-1 : ℂ) ^ k.1

private lemma rhsUpdateConst_ne_zero {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1)
    (z : Fin n → ℂ) (k : Fin n) (hz : GenD n q z) :
    rhsUpdateConst q z k ≠ 0 := by
  have hqM : ‖q ^ (2 * n - 2)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  obtain ⟨hz0, hdiv, hmul, _, _, _, _, _, _, _⟩ := hz
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (div_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqM hqM))))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_))
    (pow_ne_zero _ (by norm_num))
  have hij := ne_of_lt (Finset.mem_Ioi.mp (Finset.mem_of_mem_erase hj))
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hz0 i))
    (TauCeti.qTheta_ne_zero hq (hdiv i j hij)))
    (TauCeti.qTheta_ne_zero hq (hmul i j hij))

private lemma rhsD_update_eq {n : ℕ} (q : ℂ) (z : Fin n → ℂ) (k : Fin n)
    (hz : ∀ m ∈ Finset.univ.erase k, z m ≠ 0) (u : ℂ) :
    rhsD n q (Function.update z k (cexp (2 * π * I * u))) =
      rhsUpdateConst q z k *
        (cexp (2 * π * I * u) ^ (-((n - 1 : ℕ) : ℤ)) *
          thetaPairProd q (Finset.univ.erase k) z u) := by
  simp only [rhsD, ellipticVandermondeD_update_eq q z k (cexp (2 * π * I * u))
    (exp_ne_zero _) hz, thetaPairProd_def]
  dsimp only [rhsUpdateConst]
  ring

private lemma hasDerivAt_lhsD_update_at_one {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (z : Fin n → ℂ) (k m₀ : Fin n) (hm₀_ne : m₀ ≠ k) (hz_m₀ : z m₀ = 1)
    {u₁ : ℂ} (hwu₁ : cexp (2 * π * I * u₁) = 1) :
    lhsD n q (Function.update z k (cexp (2 * π * I * u₁))) = 0 ∧
      HasDerivAt (fun u ↦ lhsD n q (Function.update z k (cexp (2 * π * I * u)))) 0 u₁ := by
  refine ⟨?_, ?_⟩
  · simp only [lhsD, hwu₁, ← hz_m₀]
    refine Matrix.det_zero_of_row_eq hm₀_ne.symm (funext fun j ↦ ?_)
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hm₀_ne]
  · have hd_entries (j : Fin n) :
        HasDerivAt (fun u ↦ rowEntryD n q j (cexp (2 * π * I * u))) 0 u₁ := by
      have hsym (u : ℂ) :
          rowEntryD n q j (cexp (2 * π * I * (2 * u₁ - u))) -
            rowEntryD n q j (cexp (2 * π * I * u)) = 0 := by
        have hw_refl : cexp (2 * π * I * (2 * u₁ - u)) = (cexp (2 * π * I * u))⁻¹ := by
          rw [show 2 * π * I * (2 * u₁ - u) =
                ((2 : ℕ) : ℂ) * (2 * π * I * u₁) - 2 * π * I * u by push_cast; ring,
            Complex.exp_sub, Complex.exp_nat_mul, hwu₁, one_pow, one_div]
        simp only [rowEntryD, hw_refl, _root_.zpow_neg, zpow_natCast, inv_pow, inv_inv,
          sub_eq_zero]
        ring
      have hd0 : HasDerivAt
          (fun u ↦ rowEntryD n q j (cexp (2 * π * I * (2 * u₁ - u))) -
            rowEntryD n q j (cexp (2 * π * I * u))) 0 u₁ :=
        (hasDerivAt_const u₁ (0 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hsym)
      have hgj := differentiable_rowEntryD_exp hn hq hq₀ j
      have hd_refl : HasDerivAt
          (fun u ↦ rowEntryD n q j (cexp (2 * π * I * (2 * u₁ - u))))
          (deriv (fun u ↦ rowEntryD n q j (cexp (2 * π * I * u))) u₁ * (-1)) u₁ := by
        have hc := (hgj (2 * u₁ - u₁)).hasDerivAt.comp u₁
          ((hasDerivAt_const u₁ (2 * u₁)).sub (hasDerivAt_id u₁))
        rw [show 2 * u₁ - u₁ = u₁ by ring, zero_sub] at hc
        exact hc
      have heq := (hd_refl.sub (hgj u₁).hasDerivAt).unique hd0
      have hder0 : deriv (fun u ↦ rowEntryD n q j (cexp (2 * π * I * u))) u₁ = 0 := by
        linear_combination -(1 / 2 : ℂ) * heq
      have hdu := (hgj u₁).hasDerivAt
      rwa [hder0] at hdu
    let M_mat : ℂ → Matrix (Fin n) (Fin n) ℂ := fun u ↦ Matrix.of fun i j : Fin n ↦
      rowEntryD n q j (Function.update z k (cexp (2 * π * I * u)) i)
    have hdet_eq (u : ℂ) : lhsD n q (Function.update z k (cexp (2 * π * I * u))) =
        ∑ σ : Equiv.Perm (Fin n),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ j ∈ Finset.univ.erase (σ⁻¹ k), M_mat 0 (σ j) j) *
            rowEntryD n q (σ⁻¹ k) (cexp (2 * π * I * u)) := by
      change (M_mat u).det = _
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ⁻¹ k))]
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Units.smul_def, zsmul_eq_mul]
      have hprod : ∏ j ∈ Finset.univ.erase (σ.symm k), M_mat u (σ j) j =
          ∏ j ∈ Finset.univ.erase (σ.symm k), M_mat 0 (σ j) j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : σ j ≠ k := fun h ↦
          (Finset.ne_of_mem_erase hj) (σ.injective (h.trans (Equiv.apply_symm_apply σ k).symm))
        simp only [M_mat, Matrix.of_apply, Function.update_of_ne hne]
      have hrowk : M_mat u k (σ.symm k) = rowEntryD n q (σ.symm k) (cexp (2 * π * I * u)) := by
        simp only [M_mat, Matrix.of_apply, Function.update_self]
      rw [hprod, hrowk]; ring
    rw [show (fun u ↦ lhsD n q (Function.update z k (cexp (2 * π * I * u)))) = _ from
      funext hdet_eq]
    convert HasDerivAt.fun_sum fun σ _ ↦ (hd_entries (σ⁻¹ k)).const_mul
      (((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ j ∈ Finset.univ.erase (σ⁻¹ k), M_mat 0 (σ j) j) using 1
    simp only [mul_zero, Finset.sum_const_zero]

private lemma lhsD_step_simple_from_sub {n : ℕ} (hn : 2 ≤ n) {q τ : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (hqτ : cexp (2 * π * I * τ) = q) (z : Fin n → ℂ) (k : Fin n)
    (hz : GenD n q z) (u₀ : ℂ) (S' : Finset (Fin n)) (hS'sub : S' ⊆ Finset.univ.erase k)
    (hS'sq : ∀ m ∈ S', ∀ r : ℤ, z m ^ 2 ≠ q ^ r)
    (hS'0 : thetaPairProd q S' z u₀ = 0) :
    lhsD n q (Function.update z k (cexp (2 * π * I * u₀))) = 0 ∧
      ∃ b' : ℂ, b' ≠ 0 ∧
        HasDerivAt (fun u ↦ rhsD n q (Function.update z k (cexp (2 * π * I * u)))) b' u₀ := by
  let S : Finset (Fin n) := Finset.univ.erase k
  have ⟨hz0, hdiv, hmul, _, _, _, _, _, _, _⟩ := hz
  have hS_ne : ∀ m ∈ S, z m ≠ 0 := fun m _ ↦ hz0 m
  have hS'ne : ∀ m ∈ S', z m ≠ 0 := fun m hm ↦ hS_ne m (hS'sub hm)
  have hS'rel : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → ∀ r : ℤ, z a / z b ≠ q ^ r ∧ z a * z b ≠ q ^ r :=
    fun a _ b _ hab r ↦ ⟨hdiv a b hab r, hmul a b hab r⟩
  obtain ⟨⟨m₀, hm₀S', r, hor⟩, p', hp', hdP⟩ :=
    thetaPairProd_zero_props hq hq₀ S' hS'ne hS'sq hS'rel hS'0
  have hm₀ : m₀ ∈ S := hS'sub hm₀S'
  have hm₀_ne : m₀ ≠ k := Finset.ne_of_mem_erase hm₀
  have hAu₀ : lhsD n q (Function.update z k (cexp (2 * π * I * u₀))) = 0 := by
    rw [← lhsD_update_shift_eq_zero_iff hn hq hq₀ hqτ z k u₀ r]
    rcases hor with hw1 | hw2
    · have hw' : cexp (2 * π * I * (u₀ - (r : ℂ) * τ)) = z m₀ := by
        rw [exp_two_pi_I_sub_int_tau hqτ, hw1]; field_simp [zpow_ne_zero r hq₀]
      simp only [lhsD, hw']
      refine Matrix.det_zero_of_row_eq hm₀_ne.symm (funext fun j ↦ ?_)
      simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hm₀_ne]
    · have hw' : cexp (2 * π * I * (u₀ - (r : ℂ) * τ)) = (z m₀)⁻¹ := by
        rw [exp_two_pi_I_sub_int_tau hqτ, hw2]; field_simp [zpow_ne_zero r hq₀]
      simp only [lhsD, hw']
      refine Matrix.det_zero_of_row_eq hm₀_ne.symm (funext fun j ↦ ?_)
      simp only [Matrix.of_apply, rowEntryD, Function.update_self, Function.update_of_ne hm₀_ne,
        _root_.zpow_neg, zpow_natCast, inv_pow, inv_inv]
      ring
  have hrest_ne : thetaPairProd q (S \ S') z u₀ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ ?_
    have hm_not : m ∉ S' := (Finset.mem_sdiff.mp hm).2
    have hm_ne_m₀ : m ≠ m₀ := fun h ↦ hm_not (h ▸ hm₀S')
    rcases mul_eq_zero.mp h0 with h1' | h2'
    · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h1'
      rw [div_eq_iff (hz0 m)] at hl
      rcases hor with hw1 | hw2
      · rw [hw1] at hl
        have hdiv_eq : z m₀ / z m = q ^ (l - r) := by
          rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
          field_simp [zpow_ne_zero r hq₀, hz0 m]; linear_combination hl
        exact hdiv m₀ m hm_ne_m₀.symm (l - r) hdiv_eq
      · rw [hw2] at hl
        have hmul_eq : z m₀ * z m = q ^ (r - l) := by
          have hprod : z m₀ * (q ^ l * z m) = q ^ r := by
            rw [← hl]; field_simp [hz0 m₀]
          rw [zpow_sub₀ hq₀, ← hprod]; field_simp [zpow_ne_zero l hq₀]
        exact hmul m₀ m hm_ne_m₀.symm (r - l) hmul_eq
    · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h2'
      rcases hor with hw1 | hw2
      · rw [hw1] at hl
        have hmul_eq : z m₀ * z m = q ^ (l - r) := by
          rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
          field_simp [zpow_ne_zero r hq₀]; linear_combination hl
        exact hmul m₀ m hm_ne_m₀.symm (l - r) hmul_eq
      · rw [hw2] at hl
        have hdiv_eq : z m₀ / z m = q ^ (r - l) := by
          rw [zpow_sub₀ hq₀, ← hl]; field_simp [zpow_ne_zero r hq₀, hz0 m₀, hz0 m]
        exact hdiv m₀ m hm_ne_m₀.symm (r - l) hdiv_eq
  have hP_split : thetaPairProd q S z = fun u ↦
      thetaPairProd q S' z u * thetaPairProd q (S \ S') z u := by
    have hS'sub' : S' ⊆ S := hS'sub
    ext u; simp only [thetaPairProd_def, ← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hS'sub']
  have hB_factor : (fun u ↦ rhsD n q (Function.update z k (cexp (2 * π * I * u)))) = fun u ↦
      rhsUpdateConst q z k *
        (cexp (2 * π * I * u) ^ (-((n - 1 : ℕ) : ℤ)) * thetaPairProd q S z u) :=
    funext (rhsD_update_eq q z k hS_ne)
  have hdB : HasDerivAt (fun u ↦ rhsD n q (Function.update z k (cexp (2 * π * I * u))))
      (rhsUpdateConst q z k * (cexp (2 * π * I * u₀) ^ (-((n - 1 : ℕ) : ℤ)) *
        (p' * thetaPairProd q (S \ S') z u₀))) u₀ := by
    rw [hB_factor, hP_split]
    have hd_prod := hdP.mul (differentiable_thetaPairProd hq (S \ S')
      (fun m hm ↦ hS_ne m (Finset.mem_sdiff.mp hm).1) u₀).hasDerivAt
    rw [hS'0, zero_mul, add_zero] at hd_prod
    have hdiff_w : Differentiable ℂ (fun u ↦ cexp (2 * π * I * u) ^ (-((n - 1 : ℕ) : ℤ))) :=
      Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)
    have hd_all := (((hdiff_w u₀).hasDerivAt).mul hd_prod).const_mul (rhsUpdateConst q z k)
    dsimp only [Pi.mul_apply] at hd_all
    rw [hS'0, zero_mul, mul_zero, zero_add] at hd_all
    exact hd_all
  exact ⟨hAu₀, _, mul_ne_zero (rhsUpdateConst_ne_zero hn hq z k hz)
    (mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) (mul_ne_zero hp' hrest_ne)), hdB⟩

private lemma lhsD_step_zeros {n : ℕ} (hn : 2 ≤ n) {q τ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hqτ : cexp (2 * π * I * τ) = q) (z : Fin n → ℂ) (k : Fin n) (hz : GenD n q z)
    (hz_sq : ∀ m ∈ Finset.univ.erase k, m.1 ≠ 0 → ∀ r : ℤ, z m ^ 2 ≠ q ^ r) :
    ∀ u₀, rhsD n q (Function.update z k (cexp (2 * π * I * u₀))) = 0 →
      (lhsD n q (Function.update z k (cexp (2 * π * I * u₀))) = 0 ∧
        ∃ b' : ℂ, b' ≠ 0 ∧
          HasDerivAt (fun u ↦ rhsD n q (Function.update z k (cexp (2 * π * I * u)))) b' u₀) ∨
      (lhsD n q (Function.update z k (cexp (2 * π * I * u₀))) = 0 ∧
        HasDerivAt (fun u ↦ lhsD n q (Function.update z k (cexp (2 * π * I * u)))) 0 u₀ ∧
        HasDerivAt (fun u ↦ rhsD n q (Function.update z k (cexp (2 * π * I * u)))) 0 u₀ ∧
        ∃ b'' : ℂ, b'' ≠ 0 ∧
          HasDerivAt (deriv fun u ↦ rhsD n q (Function.update z k (cexp (2 * π * I * u))))
            b'' u₀) := by
  let S : Finset (Fin n) := Finset.univ.erase k
  have ⟨hz0, _, _, _, hpow, _, _, _, hz_zero0, hz_last0⟩ := hz
  have hS_ne : ∀ m ∈ S, z m ≠ 0 := fun m _ ↦ hz0 m
  have hCconst := rhsUpdateConst_ne_zero hn hq z k hz
  let A : ℂ → ℂ := fun u ↦ lhsD n q (Function.update z k (cexp (2 * π * I * u)))
  let B : ℂ → ℂ := fun u ↦ rhsD n q (Function.update z k (cexp (2 * π * I * u)))
  have hB_factor : B = fun u ↦ rhsUpdateConst q z k *
      (cexp (2 * π * I * u) ^ (-((n - 1 : ℕ) : ℤ)) * thetaPairProd q S z u) :=
    funext (rhsD_update_eq q z k hS_ne)
  intro u₀ hBu₀
  have hBu₀' : B u₀ = 0 := hBu₀
  rw [hB_factor] at hBu₀'
  have h1 := (mul_eq_zero.mp hBu₀').resolve_left hCconst
  have hP0 : thetaPairProd q S z u₀ = 0 :=
    (mul_eq_zero.mp h1).resolve_left (zpow_ne_zero _ (exp_ne_zero _))
  obtain ⟨m₀, hm₀, hfac0⟩ := Finset.prod_eq_zero_iff.mp hP0
  by_cases hm₀_zero : m₀.1 = 0
  · rcases hz_zero0 m₀ hm₀_zero with hz0_one | hz0_sq
    · have hm₀_ne : m₀ ≠ k := Finset.ne_of_mem_erase hm₀
      have hth0 : thetaQ q (cexp (2 * π * I * u₀)) = 0 := by
        rcases mul_eq_zero.mp hfac0 with h1' | h2'
        · simpa only [hz0_one, div_one] using h1'
        · simpa only [hz0_one, mul_one] using h2'
      obtain ⟨r, hr⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hth0
      let u₁ : ℂ := u₀ - (r : ℂ) * τ
      have hwu₁ : cexp (2 * π * I * u₁) = 1 := by
        dsimp only [u₁]
        rw [exp_two_pi_I_sub_int_tau hqτ, hr, mul_inv_cancel₀ (zpow_ne_zero r hq₀)]
      obtain ⟨hAu₁, hdA_u₁⟩ := hasDerivAt_lhsD_update_at_one hn hq hq₀ z k m₀ hm₀_ne hz0_one hwu₁
      have hAu₀ : A u₀ = 0 := (lhsD_update_shift_eq_zero_iff hn hq hq₀ hqτ z k u₀ r).mp hAu₁
      have hdA_u₀ : HasDerivAt A 0 u₀ := by
        obtain ⟨Mr, hMr_d, _, hMr_eq⟩ := lhsD_update_mult_int hn hq hq₀ hqτ z k r
        have hmul_d : HasDerivAt (fun u ↦ Mr u * A u) (deriv Mr u₁ * A u₁ + Mr u₁ * 0) u₁ :=
          (hMr_d u₁).hasDerivAt.mul hdA_u₁
        have hAu₁' : A u₁ = 0 := hAu₁
        rw [hAu₁', mul_zero, mul_zero, add_zero] at hmul_d
        have hfun_eq : (fun u ↦ Mr u * A u) = fun u ↦ A (u + (r : ℂ) * τ) :=
          funext fun u ↦ (hMr_eq u).symm
        rw [hfun_eq] at hmul_d
        have hcomp := hmul_d.comp u₀ ((hasDerivAt_id' u₀).sub_const ((r : ℂ) * τ))
        simpa only [Function.comp_def, sub_add_cancel, mul_one] using hcomp
      let g : ℂ → ℂ := fun u ↦ thetaQ q (cexp (2 * π * I * u))
      let F : ℂ → ℂ := fun u ↦ rhsUpdateConst q z k *
        (cexp (2 * π * I * u) ^ (-((n - 1 : ℕ) : ℤ)) * thetaPairProd q (S.erase m₀) z u)
      have hB_sq : B = fun u ↦ F u * g u ^ 2 := by
        ext u; rw [hB_factor]
        simp only [thetaPairProd_def, ← Finset.mul_prod_erase S _ hm₀, hz0_one, div_one,
          mul_one, F, g]
        ring
      have hg_diff : Differentiable ℂ g := by
        simpa only [g, one_mul] using differentiable_thetaQ_mul_exp hq one_ne_zero
      have hF_diff : Differentiable ℂ F :=
        Differentiable.const_mul
          ((Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)).mul
            (differentiable_thetaPairProd hq (S.erase m₀)
              (fun m hm ↦ hS_ne m (Finset.mem_of_mem_erase hm)))) _
      have hF_ne : F u₀ ≠ 0 := by
        refine mul_ne_zero hCconst (mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) ?_)
        refine Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ ?_
        have hm_ne_m₀ : m ≠ m₀ := Finset.ne_of_mem_erase hm
        have hm_ne0 : m.1 ≠ 0 := fun h ↦ hm_ne_m₀ (Fin.ext (by omega))
        have hzm_ne_pow : ∀ l : ℤ, z m ≠ q ^ l := by
          intro l hzl
          by_cases hm_last : m.1 = n - 1
          · rcases hz_last0 m hm_last with hm_neg1 | hm_sq
            · rw [hm_neg1] at hzl
              have hnorm := congrArg norm hzl
              rw [norm_neg, norm_one, norm_zpow] at hnorm
              rcases lt_trichotomy l 0 with hl0 | rfl | hl0
              · have : 1 < ‖q‖ ^ l := one_lt_norm_zpow_of_neg hq hq₀ hl0; linarith
              · rw [zpow_zero] at hzl; norm_num at hzl
              · have : ‖q‖ ^ l < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hl0; linarith
            · exact hm_sq (2 * l)
                (by rw [hzl, ← zpow_natCast (q ^ l) 2, ← _root_.zpow_mul]; congr 1; ring)
          · exact hpow m hm_ne0 hm_last l hzl
        rcases mul_eq_zero.mp h0 with h1' | h2'
        · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h1'
          rw [hr, div_eq_iff (hz0 m)] at hl
          have hz_eq : z m = q ^ (r - l) := by
            rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero l hq₀)
            field_simp [zpow_ne_zero l hq₀]; linear_combination -hl
          exact hzm_ne_pow (r - l) hz_eq
        · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h2'
          rw [hr] at hl
          have hz_eq : z m = q ^ (l - r) := by
            rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
            field_simp [zpow_ne_zero r hq₀]; linear_combination hl
          exact hzm_ne_pow (l - r) hz_eq
      have hd_th : ∃ dg : ℂ, dg ≠ 0 ∧ HasDerivAt g dg u₀ := by
        have hth_d := thetaQ_exp_hasDerivAt_of_eq hq hr
        let pre : ℂ → ℂ := fun u ↦
          (-(cexp (2 * π * I * u) / q ^ r)) ^ (-r) * q ^ (-(r * (r - 1) / 2))
        have hshift_eq : g = fun u ↦ pre u * thetaQ q (cexp (2 * π * I * u) / q ^ r) := by
          ext u
          have hu_arg : cexp (2 * π * I * u) = (cexp (2 * π * I * u) / q ^ r) * q ^ r := by
            field_simp [zpow_ne_zero r hq₀]
          have h0 : cexp (2 * π * I * u) / q ^ r ≠ 0 :=
            div_ne_zero (exp_ne_zero _) (zpow_ne_zero r hq₀)
          dsimp only [g, pre]
          conv_lhs => rw [hu_arg, thetaQ_shift hq hq₀ h0 r]
        have hd_pre : DifferentiableAt ℂ pre u₀ := by
          dsimp only [pre]
          exact ((by fun_prop :
              DifferentiableAt ℂ (fun u ↦ -(cexp (2 * π * I * u) / q ^ r)) u₀).zpow
            (Or.inl (neg_ne_zero.mpr (div_ne_zero (exp_ne_zero _)
              (zpow_ne_zero r hq₀))))).mul_const _
        have hd_mul := hd_pre.hasDerivAt.mul hth_d
        have hth_z : thetaQ q (cexp (2 * π * I * u₀) / q ^ r) = 0 := by
          rw [hr, div_self (zpow_ne_zero r hq₀), thetaQ_one]
        rw [hth_z, mul_zero, zero_add] at hd_mul
        refine ⟨_, mul_ne_zero (mul_ne_zero
          (zpow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero (exp_ne_zero _)
            (zpow_ne_zero r hq₀)))) (zpow_ne_zero _ hq₀))
          (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero))
            (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq))),
          hd_mul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
            dsimp only [Pi.mul_apply]; rw [congrFun hshift_eq u])⟩
      obtain ⟨dg, hdg_ne, hdg⟩ := hd_th
      have hgu₀ : g u₀ = 0 := hth0
      have hg2 : HasDerivAt (fun v ↦ g v ^ 2) 0 u₀ := by
        have h1 : HasDerivAt (fun v ↦ g v ^ 2) (2 * g u₀ ^ (2 - 1) * dg) u₀ := hdg.pow 2
        rw [hgu₀, pow_one, mul_zero, zero_mul] at h1; exact h1
      have hdB0 : HasDerivAt B 0 u₀ := by
        rw [hB_sq]
        have hd1 := (hF_diff u₀).hasDerivAt.mul hg2
        rw [hgu₀, sq, mul_zero, mul_zero, mul_zero, add_zero] at hd1
        exact hd1
      have hderivB_eq : deriv B = fun u ↦
          deriv F u * g u ^ 2 + F u * (2 * g u * deriv g u) := by
        ext u; rw [hB_sq]
        have hg2_raw : HasDerivAt (fun v ↦ g v ^ 2) (2 * g u ^ (2 - 1) * deriv g u) u :=
          (hg_diff u).hasDerivAt.pow 2
        have hg2' : HasDerivAt (fun v ↦ g v ^ 2) (2 * g u * deriv g u) u := by
          simpa only [Nat.reduceSub, pow_one] using hg2_raw
        exact ((hF_diff u).hasDerivAt.mul hg2').deriv
      have hd2B : HasDerivAt (deriv B) (2 * F u₀ * dg ^ 2) u₀ := by
        rw [hderivB_eq]
        have hd_dF : DifferentiableAt ℂ (deriv F) u₀ :=
          (hF_diff.analyticAt u₀).deriv.differentiableAt
        have hd_dg : DifferentiableAt ℂ (deriv g) u₀ :=
          (hg_diff.analyticAt u₀).deriv.differentiableAt
        have ht1 := hd_dF.hasDerivAt.mul hg2
        have h2g : HasDerivAt (fun v ↦ 2 * g v * deriv g v)
            ((2 * dg) * deriv g u₀ + (2 * g u₀) * deriv (deriv g) u₀) u₀ :=
          (hdg.const_mul 2).mul hd_dg.hasDerivAt
        have ht2 := (hF_diff u₀).hasDerivAt.mul h2g
        convert ht1.add ht2 using 1
        rw [hgu₀, hdg.deriv]; ring
      exact Or.inr ⟨hAu₀, hdA_u₀, hdB0, 2 * F u₀ * dg ^ 2,
        mul_ne_zero (mul_ne_zero two_ne_zero hF_ne) (pow_ne_zero 2 hdg_ne), hd2B⟩
    · exact Or.inl (lhsD_step_simple_from_sub hn hq hq₀ hqτ z k hz u₀ S (Finset.Subset.refl S)
        (fun m hm r ↦ by
          by_cases hm0 : m.1 = 0
          · rw [show m = m₀ from Fin.ext (hm0.trans hm₀_zero.symm)]; exact hz0_sq r
          · exact hz_sq m hm hm0 r) hP0)
  · let S' : Finset (Fin n) := S.filter (fun m ↦ m.1 ≠ 0)
    have hS'sub : S' ⊆ S := Finset.filter_subset _ S
    have hm₀S' : m₀ ∈ S' := Finset.mem_filter.mpr ⟨hm₀, hm₀_zero⟩
    have hS'0 : thetaPairProd q S' z u₀ = 0 := Finset.prod_eq_zero hm₀S' hfac0
    exact Or.inl (lhsD_step_simple_from_sub hn hq hq₀ hqτ z k hz u₀ S' hS'sub
      (fun m hm r ↦ hz_sq m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2 r) hS'0)

private lemma lhsD_eq_rhsD_step {n : ℕ} (hn : 2 ≤ n) {q τ : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hτ : 0 < τ.im) (hqτ : cexp (2 * π * I * τ) = q) (z : Fin n → ℂ) (k : Fin n)
    (hz : GenD n q z) (hz_sq : ∀ m ∈ Finset.univ.erase k, m.1 ≠ 0 → ∀ r : ℤ, z m ^ 2 ≠ q ^ r)
    (hbase_z : lhsD n q (Function.update z k (baseXD n k)) =
      rhsD n q (Function.update z k (baseXD n k))) :
    lhsD n q z = rhsD n q z := by
  have hqM : ‖q ^ (2 * n - 2)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  let S : Finset (Fin n) := Finset.univ.erase k
  have hS_ne : ∀ m ∈ S, z m ≠ 0 := fun m _ ↦ hz.1 m
  let w : ℂ → ℂ := fun u ↦ cexp (2 * π * I * u)
  let A : ℂ → ℂ := fun u ↦ lhsD n q (Function.update z k (w u))
  let B : ℂ → ℂ := fun u ↦ rhsD n q (Function.update z k (w u))
  let M_mult : ℂ → ℂ := fun u ↦
    q ^ (-((n - 1 : ℕ) : ℤ)) * w u ^ (-((2 * n - 2 : ℕ) : ℤ))
  have hA_diff : Differentiable ℂ A := differentiable_lhsD_update_exp hn hq hq₀ z k
  have hM_diff : Differentiable ℂ M_mult :=
    Differentiable.const_mul
      (Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)) _
  have hM_ne (u : ℂ) : M_mult u ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq₀) (zpow_ne_zero _ (exp_ne_zero _))
  have hB_factor : B = fun u ↦
      rhsUpdateConst q z k * (w u ^ (-((n - 1 : ℕ) : ℤ)) * thetaPairProd q S z u) :=
    funext (rhsD_update_eq q z k hS_ne)
  have hB_diff : Differentiable ℂ B := by
    rw [hB_factor]
    refine Differentiable.const_mul ?_ _
    exact (Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)).mul
      (differentiable_thetaPairProd hq S hS_ne)
  have hA1 (u : ℂ) : A (u + 1) = A u := by dsimp only [A, w]; rw [exp_two_pi_I_add_one]
  have hB1 (u : ℂ) : B (u + 1) = B u := by dsimp only [B, w]; rw [exp_two_pi_I_add_one]
  have hAτ (u : ℂ) : A (u + τ) = M_mult u * A u :=
    lhsD_update_add_tau hn hq hq₀ hqτ z k u
  have hBτ (u : ℂ) : B (u + τ) = M_mult u * B u := by
    rw [hB_factor]
    dsimp only [S, M_mult, w]
    rw [exp_two_pi_I_add_tau hqτ,
      thetaPairProd_add_tau hq hq₀ hqτ (Finset.univ.erase k) hS_ne,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      mul_zpow, show 2 * (n - 1) = 2 * n - 2 by omega]
    ring
  have hB_zeros := lhsD_step_zeros hn hq hq₀ hqτ z k hz hz_sq
  obtain ⟨v, hv⟩ := exists_u_of_ne_zero (baseXD_ne_zero n k)
  obtain ⟨u, hu⟩ := exists_u_of_ne_zero (hz.1 k)
  have hBv : B v ≠ 0 := by
    intro h0
    have hv_upd : Function.update z k (w v) = Function.update z k (baseXD n k) := by
      dsimp only [w]; rw [hv]
    have hBeq : B v = rhsD n q (Function.update z k (baseXD n k)) := by
      dsimp only [B]; rw [hv_upd]
    rw [hBeq] at h0
    obtain ⟨hz'0, hz'div, hz'mul, _, _, _, _, _, _, _⟩ := genD_update hn hq hq₀ z k hz
    simp only [rhsD, ellipticVandermondeD_def] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h4 | hqp0
      · norm_num at h4
      · exact pow_ne_zero _ (div_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqM hqM)) hqp0
    · obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp h2
      obtain ⟨j, hj, hfac0⟩ := Finset.prod_eq_zero_iff.mp hi0
      rcases mul_eq_zero.mp hfac0 with h12 | hmul0
      · rcases mul_eq_zero.mp h12 with hinv0 | hdiv0
        · exact inv_ne_zero (hz'0 i) hinv0
        · exact TauCeti.qTheta_ne_zero hq
            (hz'div i j (ne_of_lt (Finset.mem_Ioi.mp hj))) hdiv0
      · exact TauCeti.qTheta_ne_zero hq
          (hz'mul i j (ne_of_lt (Finset.mem_Ioi.mp hj))) hmul0
  have hu_upd : Function.update z k (w u) = z := by
    dsimp only [w]; exact Function.update_eq_self_iff.mpr hu
  have hLz : lhsD n q z = A u := by dsimp only [A]; rw [hu_upd]
  have hRz : rhsD n q z = B u := by dsimp only [B]; rw [hu_upd]
  by_cases hBu : B u = 0
  · have hAu : A u = 0 := (hB_zeros u hBu).elim (fun h ↦ h.1) (fun h ↦ h.1)
    rw [hLz, hRz, hAu, hBu]
  · have hq_uv := elliptic_quotient_eq_const_order2 hτ hA_diff hB_diff hM_diff hM_ne
      hA1 hB1 hAτ hBτ hB_zeros hBu hBv
    have hv_upd : Function.update z k (w v) = Function.update z k (baseXD n k) := by
      dsimp only [w]; rw [hv]
    have hAv : A v = B v := by dsimp only [A, B]; rw [hv_upd]; exact hbase_z
    rw [hAv, div_self hBv, div_eq_one_iff_eq hBu] at hq_uv
    rw [hLz, hRz, hq_uv]

private lemma lhsD_eq_rhsD_of_genD {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ∀ y : Fin n → ℂ, GenD n q y → (∀ i : Fin n, ∀ r : ℤ, y i ^ 2 ≠ q ^ r) →
      lhsD n q y = rhsD n q y := by
  obtain ⟨τ, hτ, hqτ⟩ := exists_tau_of_norm_lt_one hq hq₀
  intro y hy hy_sq_all
  let last : Fin n := ⟨n - 1, by omega⟩
  let zero : Fin n := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap zero last
  refine eq_of_eq_at_base_elliptic_perm_orig σ hy (lhsD_eq_rhsD_base hn hq hq₀)
    (genD_update hn hq hq₀) fun z k hz hm_orig hbk ↦ ?_
  have hsq : ∀ m ∈ Finset.univ.erase k, m.1 ≠ 0 → ∀ r : ℤ, z m ^ 2 ≠ q ^ r := by
    intro m hm hm0 r
    rcases hm_orig m hm with hzy | ⟨hσm, hzx⟩
    · rw [hzy]; exact hy_sq_all m r
    · have hlast : m.1 ≠ n - 1 := by
        intro hval
        have hm_eq : m = last := Fin.ext hval
        subst hm_eq
        have hinv : σ⁻¹ last = zero := by
          simp only [σ, Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_right]
        rw [hinv] at hσm
        exact hσm rfl
      rw [hzx]; exact baseXD_sq_ne hn hq hq₀ m hm0 hlast r
  exact lhsD_eq_rhsD_step hn hq hq₀ hτ hqτ z k hz hsq hbk

private lemma continuousOn_lhsD {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) :
    ContinuousOn (lhsD n q) {y : Fin n → ℂ | ∀ i, y i ≠ 0} := by
  set M : ℕ := 2 * n - 2
  have hqM : ‖q ^ M‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  let dom : Set (Fin n → ℂ) := {y | ∀ i, y i ≠ 0}
  have hdom : ∀ {y : Fin n → ℂ}, y ∈ dom → ∀ i, y i ≠ 0 := fun hy i ↦ hy i
  refine continuousOn_det_of_entries (s := dom) fun i j ↦ ?_
  refine (((continuous_apply i).continuousOn.zpow₀ _ fun _ hy ↦ Or.inl (hdom hy i)).mul
    (continuousOn_thetaQ_comp hqM
      (continuousOn_const.mul ((continuous_apply i).continuousOn.pow M))
      fun _ hy ↦ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq₀))
        (pow_ne_zero _ (hdom hy i)))).add
    (((continuous_apply i).continuousOn.zpow₀ _ fun _ hy ↦ Or.inl (hdom hy i)).mul
    (continuousOn_thetaQ_comp hqM
      (continuousOn_const.mul ((continuous_apply i).continuousOn.zpow₀ _
        fun _ hy ↦ Or.inl (hdom hy i)))
      fun _ hy ↦ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq₀))
        (zpow_ne_zero _ (hdom hy i))))

private lemma continuousOn_rhsD {n : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    ContinuousOn (rhsD n q) {y : Fin n → ℂ | ∀ i, y i ≠ 0} := by
  let dom : Set (Fin n → ℂ) := {y | ∀ i, y i ≠ 0}
  have hdom : ∀ {y : Fin n → ℂ}, y ∈ dom → ∀ i, y i ≠ 0 := fun hy i ↦ hy i
  have hfn : rhsD n q = fun y ↦
      4 * (TauCeti.qPochhammerInf q q /
        TauCeti.qPochhammerInf (q ^ (2 * n - 2)) (q ^ (2 * n - 2))) ^ n *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y i)⁻¹ * thetaQ q (y i / y j) * thetaQ q (y i * y j) := by
    ext y; simp only [rhsD, ellipticVandermondeD_def]
  rw [hfn]
  refine continuousOn_const.mul ?_
  refine continuousOn_finset_prod_complex (t := dom) Finset.univ _ fun i _ ↦
    continuousOn_finset_prod_complex (t := dom) (Finset.Ioi i) _ fun j _ ↦ ?_
  refine (((continuous_apply i).continuousOn.inv₀ fun _ hy ↦ hdom hy i).mul
    (continuousOn_thetaQ_comp hq
      ((continuous_apply i).continuousOn.div (continuous_apply j).continuousOn
        fun _ hy ↦ hdom hy j)
      fun _ hy ↦ div_ne_zero (hdom hy i) (hdom hy j))).mul
    (continuousOn_thetaQ_comp hq
      ((continuous_apply i).continuousOn.mul (continuous_apply j).continuousOn)
      fun _ hy ↦ mul_ne_zero (hdom hy i) (hdom hy j))

/-- **Proposition 2.11(d)**: Rosengren--Schlosser type-$D_n$ elliptic Vandermonde determinant
identity (eq. 2.31d, `2 ≤ n`). -/
theorem rosengren_schlosser_D {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {x : Fin n → ℂ} (hx : ∀ i, x i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      (x i) ^ (-((n - 1 - j.1 : ℕ) : ℤ)) *
        thetaQ (q ^ (2 * n - 2)) (-q ^ j.1 * (x i) ^ (2 * n - 2)) +
      (x i) ^ ((n - 1 - j.1 : ℕ) : ℤ) *
        thetaQ (q ^ (2 * n - 2)) (-q ^ j.1 * (x i) ^ (-((2 * n - 2 : ℕ) : ℤ)))).det =
      4 * (TauCeti.qPochhammerInf q q /
        TauCeti.qPochhammerInf (q ^ (2 * n - 2)) (q ^ (2 * n - 2))) ^ n *
        ellipticVandermondeD q x := by
  refine eq_of_eqOn_generic_ne_zero
    ((Set.countable_range (baseXD n)).union (Set.countable_range fun m ↦ (baseXD n m)⁻¹))
    (continuousOn_lhsD hn hq hq₀) (continuousOn_rhsD hq)
    (fun y hy0 hdiv hmul hsq hpow hcmul _ ↦ lhsD_eq_rhsD_of_genD hn hq hq₀ y ⟨hy0, hdiv, hmul,
      fun i _ _ r hr ↦ hsq i r hr, fun i _ _ r hr ↦ hpow i r hr,
      fun i m _ r hr ↦ hcmul i (baseXD n m)⁻¹ (Or.inr (Set.mem_range_self m)) r
        (eq_mul_inv_iff_mul_eq₀ (baseXD_ne_zero n m) |>.mpr hr),
      fun i m _ r hr ↦ hcmul i (baseXD n m) (Or.inl (Set.mem_range_self m)) r
        (mul_inv_eq_iff_eq_mul₀ (baseXD_ne_zero n m) |>.mp hr),
      fun i m _ h ↦ hcmul i (baseXD n m) (Or.inl (Set.mem_range_self m)) 0
        (by rwa [zpow_zero, one_mul]),
      fun i _ ↦ Or.inr fun r hr ↦ hsq i r hr,
      fun i _ ↦ Or.inr fun r hr ↦ hsq i r hr⟩ hsq) hx

end Papers.arxiv_2603_12438
