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
public import Papers.arxiv_2603_12438.LaurentVandermonde

/-!
# Rosengren--Schlosser Elliptic Vandermonde Determinant for Type $C_n$

Proposition 2.11(c) (`rosengren_schlosser_C`) of Taro Kimura, *Determinantal formulas for
Sklyanin--Whittaker integrals* (`arXiv:2603.12438v1`, eq. 2.35c).
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Complex Filter Set Topology
open scoped BigOperators Real

private lemma rosengren_schlosser_C_base {n : ℕ} (hn : 1 ≤ n) {q : ℂ} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) :
    let M : ℕ := 2 * n + 2
    let ζ : ℂ := cexp (π * I / (n + 1 : ℕ))
    let x₀ : Fin n → ℂ := fun i ↦ ζ ^ (i.1 + 1)
    (Matrix.of fun i j : Fin n ↦
      (x₀ i) ^ (-((n - j.1 : ℕ) : ℤ)) * thetaQ (q ^ M) (-q ^ (j.1 + 1) * (x₀ i) ^ M) -
      (x₀ i) ^ ((n - j.1 : ℕ) : ℤ) *
        thetaQ (q ^ M) (-q ^ (j.1 + 1) * (x₀ i) ^ (-(M : ℤ)))).det =
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ M) (q ^ M)) ^ n *
        ellipticVandermondeC q x₀ := by
  intro M ζ x₀
  have hM_def : M = 2 * n + 2 := rfl
  have hnp1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqM : ‖q ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  let LHS : (Fin n → ℂ) → ℂ := fun y ↦
    (Matrix.of fun i j : Fin n ↦
      (y i) ^ (-((n - j.1 : ℕ) : ℤ)) * thetaQ (q ^ M) (-q ^ (j.1 + 1) * (y i) ^ M) -
      (y i) ^ ((n - j.1 : ℕ) : ℤ) *
        thetaQ (q ^ M) (-q ^ (j.1 + 1) * (y i) ^ (-(M : ℤ)))).det
  let RHS : (Fin n → ℂ) → ℂ := fun y ↦
    (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ M) (q ^ M)) ^ n *
      ellipticVandermondeC q y
  have hζ_pow (r : ℕ) : ζ ^ r = cexp (π * I * r / (n + 1 : ℕ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζ_np1 : ζ ^ (n + 1) = -1 := by
    rw [hζ_pow, show π * I * ((n + 1 : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) = π * I by
      field_simp [hnp1_ne], Complex.exp_pi_mul_I]
  have hζM : ζ ^ M = 1 := by
    have hM_eq : M = (n + 1) * 2 := by omega
    rw [hM_eq, pow_mul, hζ_np1, neg_one_sq]
  have hx₀_ne (i : Fin n) : x₀ i ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have hx₀_powM (i : Fin n) : x₀ i ^ M = 1 := by
    dsimp only [x₀]; rw [← pow_mul, mul_comm (i.1 + 1) M, pow_mul, hζM, one_pow]
  change LHS x₀ = RHS x₀
  have hL : LHS x₀ =
      (∏ j : Fin n, thetaQ (q ^ M) (-q ^ (j.1 + 1))) *
      ((∏ i : Fin n, (x₀ i)⁻¹ * (1 - x₀ i ^ 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x₀ i)⁻¹ * (1 - x₀ i / x₀ j) * (1 - x₀ i * x₀ j)) := by
    simp only [LHS]
    have hmat : (Matrix.of fun i j : Fin n ↦
          (x₀ i) ^ (-((n - j.1 : ℕ) : ℤ)) *
            thetaQ (q ^ M) (-q ^ (j.1 + 1) * (x₀ i) ^ M) -
          (x₀ i) ^ ((n - j.1 : ℕ) : ℤ) *
            thetaQ (q ^ M) (-q ^ (j.1 + 1) * (x₀ i) ^ (-(M : ℤ)))) =
        Matrix.of fun i j : Fin n ↦
          thetaQ (q ^ M) (-q ^ (j.1 + 1)) *
            ((x₀ i) ^ (-((n - j.1 : ℕ) : ℤ)) - (x₀ i) ^ ((n - j.1 : ℕ) : ℤ)) := by
      ext i j
      simp only [Matrix.of_apply, _root_.zpow_neg, zpow_natCast, hx₀_powM, inv_one, mul_one]
      ring
    have hdet := Matrix.det_mul_row (fun j : Fin n ↦ thetaQ (q ^ M) (-q ^ (j.1 + 1)))
      (Matrix.of fun i j : Fin n ↦
        (x₀ i) ^ (-((n - j.1 : ℕ) : ℤ)) - (x₀ i) ^ ((n - j.1 : ℕ) : ℤ))
    simp only [Matrix.of_apply] at hdet
    rw [hmat, hdet, det_laurent_C x₀ hx₀_ne]
  have htheta_prod_L :
      (∏ j : Fin n, thetaQ (q ^ M) (-q ^ (j.1 + 1))) *
        TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1)) =
      TauCeti.qPochhammerInf (-q) q := by
    have hfac (j : Fin n) : thetaQ (q ^ M) (-q ^ (j.1 + 1)) =
        TauCeti.qPochhammerInf (-q ^ (j.1 + 1)) (q ^ M) *
          TauCeti.qPochhammerInf (-q ^ (M - (j.1 + 1))) (q ^ M) := by
      rw [thetaQ_def, TauCeti.qTheta_eq_qPochhammerInf_mul hqM]
      congr 1; congr 1
      have hj : j.1 + 1 ≤ M := by omega
      have hinv : (-q ^ (j.1 + 1))⁻¹ = -(q ^ (j.1 + 1))⁻¹ := by field_simp
      rw [hinv, mul_neg]
      congr 1
      apply mul_right_cancel₀ (pow_ne_zero (j.1 + 1) hq₀)
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq₀), mul_one, ← pow_add,
        Nat.sub_add_cancel hj]
    simp_rw [hfac, Finset.prod_mul_distrib]
    have hp1 : (∏ j : Fin n, TauCeti.qPochhammerInf (-q ^ (j.1 + 1)) (q ^ M)) =
        ∏ m ∈ Finset.Ico 1 (n + 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M) := by
      rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_right,
        Fin.prod_univ_eq_prod_range (fun k ↦ TauCeti.qPochhammerInf (-q ^ (k + 1)) (q ^ M))]
      exact Finset.prod_congr rfl fun k _ ↦ by congr 2; ring
    have hp2 : (∏ j : Fin n, TauCeti.qPochhammerInf (-q ^ (M - (j.1 + 1))) (q ^ M)) =
        ∏ m ∈ Finset.Ico (n + 2) M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M) := by
      rw [Finset.prod_Ico_eq_prod_range, show M - (n + 2) = n by omega,
        Fin.prod_univ_eq_prod_range
          (fun k ↦ TauCeti.qPochhammerInf (-q ^ (M - (k + 1))) (q ^ M))]
      refine Finset.prod_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨n - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; simp only [Finset.mem_range] at hk; congr 3; omega
    have hnp1_split : TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1)) =
        TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ M) *
          TauCeti.qPochhammerInf (-q ^ M) (q ^ M) := by
      have hqnp1 : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [← tprod_qPochhammerInf_mul_pow hqnp1 (by omega : 1 ≤ 2) (-q ^ (n + 1)),
        Fin.prod_univ_two]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
        show (q ^ (n + 1)) ^ 2 = q ^ M by rw [← pow_mul]; congr 1; omega,
        show -q ^ (n + 1) * q ^ (n + 1) = -q ^ M by
          rw [neg_mul, ← pow_add]; congr 2; omega]
    rw [hp1, hp2, hnp1_split]
    have hIco : Finset.Ico 1 M =
        (Finset.Ico 1 (n + 1) ∪ Finset.Ico (n + 2) M) ∪ {n + 1} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Ico 1 (n + 1)) (Finset.Ico (n + 2) M) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
    have hdisj2 : Disjoint (Finset.Ico 1 (n + 1) ∪ Finset.Ico (n + 2) M) {n + 1} :=
      Finset.disjoint_singleton_right.mpr fun h ↦ by
        simp only [Finset.mem_union, Finset.mem_Ico] at h; omega
    have hall_Ico :
        (∏ m ∈ Finset.Ico 1 (n + 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          (∏ m ∈ Finset.Ico (n + 2) M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ M) =
        ∏ m ∈ Finset.Ico 1 M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M) := by
      rw [hIco, Finset.prod_union hdisj2, Finset.prod_union hdisj1, Finset.prod_singleton]
    calc (∏ m ∈ Finset.Ico 1 (n + 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          (∏ m ∈ Finset.Ico (n + 2) M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          (TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ M) *
            TauCeti.qPochhammerInf (-q ^ M) (q ^ M))
      _ = ((∏ m ∈ Finset.Ico 1 (n + 1), TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
            (∏ m ∈ Finset.Ico (n + 2) M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
            TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ M)) *
          TauCeti.qPochhammerInf (-q ^ M) (q ^ M) := by ring
      _ = (∏ m ∈ Finset.Ico 1 M, TauCeti.qPochhammerInf (-q ^ m) (q ^ M)) *
          TauCeti.qPochhammerInf (-q ^ M) (q ^ M) := by rw [hall_Ico]
      _ = TauCeti.qPochhammerInf (-q) q := by
          rw [← tprod_qPochhammerInf_mul_pow hq (by omega : 1 ≤ M) (-q),
            Fin.prod_univ_eq_prod_range (fun j ↦ TauCeti.qPochhammerInf (-q * q ^ j) (q ^ M)),
            show Finset.range M = Finset.range ((M - 1) + 1) by
              exact congrArg Finset.range (by omega),
            Finset.prod_range_succ]
          congr 1
          · rw [Finset.prod_Ico_eq_prod_range]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            exact congrArg (fun z : ℂ ↦ TauCeti.qPochhammerInf z (q ^ M))
              (by rw [neg_mul, ← pow_succ']; congr 2; omega)
          · exact congrArg (fun z : ℂ ↦ TauCeti.qPochhammerInf z (q ^ M))
              (by rw [neg_mul, ← pow_succ', show M - 1 + 1 = M by omega])
  have hW_C : ellipticVandermondeC q x₀ *
        TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1)) =
      ((∏ i : Fin n, (x₀ i)⁻¹ * (1 - x₀ i ^ 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x₀ i)⁻¹ * (1 - x₀ i / x₀ j) * (1 - x₀ i * x₀ j)) *
      ((TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
        TauCeti.qPochhammerInf (-q) q) := by
    conv_lhs =>
      arg 1
      simp only [ellipticVandermondeC_def, thetaQ_def,
        TauCeti.qTheta_eq_qPochhammerInf_mul hq, TauCeti.qPochhammerInf_def]
    have hfac1 (i : Fin n) :
        (x₀ i)⁻¹ * ((1 - x₀ i ^ 2) * (∏' m, (1 - q ^ (m + 1) * x₀ i ^ 2)) *
          ((1 - q * (x₀ i ^ 2)⁻¹) * ∏' m, (1 - q ^ (m + 1) * (q * (x₀ i ^ 2)⁻¹)))) =
        ((x₀ i)⁻¹ * (1 - x₀ i ^ 2)) *
          (TauCeti.qPochhammerInf (q * x₀ i ^ 2) q *
            TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q) := by
      simp only [TauCeti.qPochhammerInf_def]
      have hs := (TauCeti.tprod_one_sub_pow_mul_eq hq (x₀ i ^ 2)).symm
      rw [← hs]; ring
    have hfac2 (i j : Fin n) :
        (x₀ i)⁻¹ *
          ((1 - x₀ i / x₀ j) * (∏' m, (1 - q ^ (m + 1) * (x₀ i / x₀ j))) *
            ((1 - q * (x₀ i / x₀ j)⁻¹) * ∏' m, (1 - q ^ (m + 1) * (q * (x₀ i / x₀ j)⁻¹)))) *
          ((1 - x₀ i * x₀ j) * (∏' m, (1 - q ^ (m + 1) * (x₀ i * x₀ j))) *
            ((1 - q * (x₀ i * x₀ j)⁻¹) * ∏' m, (1 - q ^ (m + 1) * (q * (x₀ i * x₀ j)⁻¹)))) =
        ((x₀ i)⁻¹ * (1 - x₀ i / x₀ j) * (1 - x₀ i * x₀ j)) *
          (TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)) q *
            TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)⁻¹) q *
            TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)) q *
            TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)⁻¹) q) := by
      simp only [TauCeti.qPochhammerInf_def]
      have hs1 := (TauCeti.tprod_one_sub_pow_mul_eq hq (x₀ i / x₀ j)).symm
      have hs2 := (TauCeti.tprod_one_sub_pow_mul_eq hq (x₀ i * x₀ j)).symm
      rw [← hs1, ← hs2]; ring
    simp_rw [hfac1, hfac2]
    have hsplit1 :
        (∏ i : Fin n,
          ((x₀ i)⁻¹ * (1 - x₀ i ^ 2)) *
            (TauCeti.qPochhammerInf (q * x₀ i ^ 2) q *
              TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q)) =
        (∏ i : Fin n, (x₀ i)⁻¹ * (1 - x₀ i ^ 2)) *
          ∏ i : Fin n,
            TauCeti.qPochhammerInf (q * x₀ i ^ 2) q *
              TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q :=
      Finset.prod_mul_distrib
    have hsplit2 :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((x₀ i)⁻¹ * (1 - x₀ i / x₀ j) * (1 - x₀ i * x₀ j)) *
            (TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)) q *
              TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)⁻¹) q *
              TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)) q *
              TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)⁻¹) q)) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x₀ i)⁻¹ * (1 - x₀ i / x₀ j) * (1 - x₀ i * x₀ j)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)) q *
              TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)⁻¹) q *
              TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)) q *
              TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)⁻¹) q := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib
    rw [hsplit1, hsplit2]
    let fTerm : ℕ → ℂ := fun a ↦ TauCeti.qPochhammerInf (q * ζ ^ a) q
    have harg_sq (i : Fin n) :
        x₀ i ^ 2 = ζ ^ (2 * (i.1 + 1)) ∧ (x₀ i ^ 2)⁻¹ = ζ ^ (M - 2 * (i.1 + 1)) := by
      refine ⟨by simp only [x₀, ← pow_mul]; congr 1; ring, ?_⟩
      have hi : 2 * (i.1 + 1) ≤ M := by omega
      apply inv_eq_of_mul_eq_one_right
      rw [show x₀ i ^ 2 = ζ ^ (2 * (i.1 + 1)) by simp only [x₀, ← pow_mul]; congr 1; ring,
        ← pow_add, Nat.add_sub_cancel' hi, hζM]
    have harg_pair (i j : Fin n) (hij : i < j) :
        (x₀ i / x₀ j = ζ ^ (M + i.1 - j.1)) ∧
        ((x₀ i / x₀ j)⁻¹ = ζ ^ (j.1 - i.1)) ∧
        (x₀ i * x₀ j = ζ ^ (i.1 + j.1 + 2)) ∧
        ((x₀ i * x₀ j)⁻¹ = ζ ^ (M - i.1 - j.1 - 2)) := by
      have hij' : i.1 < j.1 := hij
      have hj : j.1 < n := j.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [div_eq_iff (hx₀_ne j)]
        calc x₀ i = 1 * ζ ^ (i.1 + 1) := (one_mul _).symm
          _ = ζ ^ M * ζ ^ (i.1 + 1) := by rw [hζM]
          _ = ζ ^ (M + (i.1 + 1)) := (pow_add _ _ _).symm
          _ = ζ ^ (M + i.1 - j.1) * ζ ^ (j.1 + 1) := by rw [← pow_add]; congr 1; omega
      · rw [inv_div, div_eq_iff (hx₀_ne i)]
        calc x₀ j = ζ ^ (j.1 + 1) := rfl
          _ = ζ ^ (j.1 - i.1) * ζ ^ (i.1 + 1) := by rw [← pow_add]; congr 1; omega
      · calc x₀ i * x₀ j = ζ ^ (i.1 + 1) * ζ ^ (j.1 + 1) := rfl
          _ = ζ ^ (i.1 + j.1 + 2) := by rw [← pow_add]; congr 1; omega
      · apply inv_eq_of_mul_eq_one_right
        calc x₀ i * x₀ j * ζ ^ (M - i.1 - j.1 - 2)
          _ = ζ ^ (i.1 + j.1 + 2) * ζ ^ (M - i.1 - j.1 - 2) := by
              rw [show x₀ i * x₀ j = ζ ^ (i.1 + j.1 + 2) by
                simp only [x₀, ← pow_add]; congr 1; omega]
          _ = ζ ^ M := by rw [← pow_add]; congr 1; omega
          _ = 1 := hζM
    have hsq_prod :
        (∏ i : Fin n,
          TauCeti.qPochhammerInf (q * x₀ i ^ 2) q *
            TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q) =
        ∏ s ∈ Finset.Ico 1 (n + 1), fTerm (2 * s) ^ 2 := by
      rw [Finset.prod_mul_distrib]
      have h1 : (∏ i : Fin n, TauCeti.qPochhammerInf (q * x₀ i ^ 2) q) =
          ∏ s ∈ Finset.Ico 1 (n + 1), fTerm (2 * s) := by
        have hrw : (∏ i : Fin n, TauCeti.qPochhammerInf (q * x₀ i ^ 2) q) =
            ∏ i : Fin n, fTerm (2 * (i.1 + 1)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            obtain ⟨ha, _⟩ := harg_sq i; dsimp only [fTerm]; rw [ha]
        rw [hrw, Fin.prod_univ_eq_prod_range (fun k ↦ fTerm (2 * (k + 1))) n,
          Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_right]
        exact Finset.prod_congr rfl fun k _ ↦ by congr 1; ring
      have h2 : (∏ i : Fin n, TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q) =
          ∏ s ∈ Finset.Ico 1 (n + 1), fTerm (2 * s) := by
        have hrw : (∏ i : Fin n, TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q) =
            ∏ i : Fin n, fTerm (M - 2 * (i.1 + 1)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            obtain ⟨_, hb⟩ := harg_sq i; dsimp only [fTerm]; rw [hb]
        rw [hrw, Fin.prod_univ_eq_prod_range (fun k ↦ fTerm (M - 2 * (k + 1))) n,
          Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_right]
        refine Finset.prod_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨n - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk; simp only [Finset.mem_range] at hk; congr 1; omega
      rw [h1, h2, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ ↦ by ring
    let P := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
    have hpair_prod :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)) q *
            TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)⁻¹) q *
            TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)) q *
            TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)⁻¹) q) =
        (∏ s ∈ Finset.Ico 1 n, fTerm s ^ (n - s)) *
        (∏ s ∈ Finset.Ico (n + 3) M, fTerm s ^ (s - (n + 2))) *
        (∏ s ∈ Finset.Ico 1 (n + 1), fTerm s ^ (2 * ((s - 1) / 2))) *
        (fTerm (n + 1) ^ (2 * (n / 2))) *
        (∏ s ∈ Finset.Ico (n + 2) M, fTerm s ^ (2 * ((2 * n + 1 - s) / 2))) := by
      have hrew : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)) q *
              TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)⁻¹) q *
              TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)) q *
              TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)⁻¹) q) =
          (∏ p ∈ P, fTerm (M + p.1.1 - p.2.1)) *
          (∏ p ∈ P, fTerm (p.2.1 - p.1.1)) *
          (∏ p ∈ P, fTerm (p.1.1 + p.2.1 + 2) * fTerm (M - p.1.1 - p.2.1 - 2)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_filter,
          Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.Ioi i))
          (fun j _ hj ↦ by simp [Finset.mem_Ioi.not.mp hj])]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hij := Finset.mem_Ioi.mp hj
        obtain ⟨h1, h2, h3, h4⟩ := harg_pair i j hij
        simp only [hij, ↓reduceIte]
        dsimp only [fTerm]; rw [h2, h4, h1, h3]; ring
      rw [hrew]
      have hA : (∏ p ∈ P, fTerm (M + p.1.1 - p.2.1)) =
          ∏ s ∈ Finset.Ico (n + 3) M, fTerm s ^ (s - (n + 2)) := by
        have hfiber := Finset.prod_fiberwise_of_maps_to (s := P)
          (g := fun p : Fin n × Fin n ↦ M + p.1.1 - p.2.1) (t := Finset.Ico (n + 3) M)
          (fun p hp ↦ by
            have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
            have hi := p.1.2; have hj := p.2.2; simp only [Finset.mem_Ico]; omega)
          (fun p ↦ fTerm (M + p.1.1 - p.2.1))
        rw [← hfiber]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_Ico] at hs
        have hc : (∏ p ∈ P.filter (fun p ↦ M + p.1.1 - p.2.1 = s),
              fTerm (M + p.1.1 - p.2.1)) =
            fTerm s ^ (P.filter (fun p ↦ M + p.1.1 - p.2.1 = s)).card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
        rw [hc]; congr 1
        have hbij : (P.filter (fun p ↦ M + p.1.1 - p.2.1 = s)).card =
            (Finset.range (s - (n + 2))).card := by
          refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hi := p.1.2; have hj := p.2.2; rw [Finset.mem_range]; omega
          · intro p₁ hp₁ p₂ hp₂ h12
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            ext <;> omega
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
        have hc : (∏ p ∈ P.filter (fun p ↦ p.2.1 - p.1.1 = s), fTerm (p.2.1 - p.1.1)) =
            fTerm s ^ (P.filter (fun p ↦ p.2.1 - p.1.1 = s)).card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
        rw [hc]; congr 1
        have hbij : (P.filter (fun p ↦ p.2.1 - p.1.1 = s)).card =
            (Finset.range (n - s)).card := by
          refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hi := p.1.2; have hj := p.2.2; rw [Finset.mem_range]; omega
          · intro p₁ hp₁ p₂ hp₂ h12
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            ext <;> omega
          · intro a ha; rw [Finset.mem_range] at ha
            refine ⟨(⟨a, by omega⟩, ⟨a + s, by omega⟩), ?_, rfl⟩
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            change a < a + s ∧ a + s - a = s; omega
        rw [hbij, Finset.card_range]
      have hC : (∏ p ∈ P, fTerm (p.1.1 + p.2.1 + 2) * fTerm (M - p.1.1 - p.2.1 - 2)) =
          (∏ s ∈ Finset.Ico 1 (n + 1), fTerm s ^ (2 * ((s - 1) / 2))) *
          (fTerm (n + 1) ^ (2 * (n / 2))) *
          (∏ s ∈ Finset.Ico (n + 2) M, fTerm s ^ (2 * ((2 * n + 1 - s) / 2))) := by
        have hcard_one (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ M - 1) :
            (P.filter (fun p ↦ p.1.1 + p.2.1 + 2 = t)).card =
              if t ≤ n + 1 then (t - 1) / 2 else (2 * n + 1 - t) / 2 := by
          split_ifs with htn
          · have hbij : (P.filter (fun p ↦ p.1.1 + p.2.1 + 2 = t)).card =
                (Finset.range ((t - 1) / 2)).card := by
              refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
              · intro p hp
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                rw [Finset.mem_range]; omega
              · intro p₁ hp₁ p₂ hp₂ h12
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
                ext <;> omega
              · intro a ha; rw [Finset.mem_range] at ha
                refine ⟨(⟨a, by omega⟩, ⟨t - 2 - a, by omega⟩), ?_, rfl⟩
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
                change a < t - 2 - a ∧ a + (t - 2 - a) + 2 = t; omega
            rw [hbij, Finset.card_range]
          · have hbij : (P.filter (fun p ↦ p.1.1 + p.2.1 + 2 = t)).card =
                (Finset.range ((2 * n + 1 - t) / 2)).card := by
              refine Finset.card_bij (fun p _ ↦ p.1.1 - (t - n - 1)) ?_ ?_ ?_
              · intro p hp
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                have hj := p.2.2; rw [Finset.mem_range]; omega
              · intro p₁ hp₁ p₂ hp₂ h12
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
                have hj1 := p₁.2.2; have hj2 := p₂.2.2; ext <;> omega
              · intro a ha; rw [Finset.mem_range] at ha
                refine ⟨(⟨t - n - 1 + a, by omega⟩, ⟨n - 1 - a, by omega⟩), ?_, by dsimp; omega⟩
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
                change t - n - 1 + a < n - 1 - a ∧ (t - n - 1 + a) + (n - 1 - a) + 2 = t
                omega
            rw [hbij, Finset.card_range]
        have hcard_sum (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ M - 1) :
            (P.filter (fun p ↦ p.1.1 + p.2.1 + 2 = t)).card +
            (P.filter (fun p ↦ M - p.1.1 - p.2.1 - 2 = t)).card =
            if t ≤ n then 2 * ((t - 1) / 2)
            else if t = n + 1 then 2 * (n / 2)
            else 2 * ((2 * n + 1 - t) / 2) := by
          have heq_set : P.filter (fun p ↦ M - p.1.1 - p.2.1 - 2 = t) =
              P.filter (fun p ↦ p.1.1 + p.2.1 + 2 = M - t) := by
            ext p; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hlt, h⟩; exact ⟨hlt, by omega⟩
            · intro ⟨hlt, h⟩; have hi := p.1.2; have hj := p.2.2; exact ⟨hlt, by omega⟩
          rw [heq_set, hcard_one t ht1 ht2, hcard_one (M - t) (by omega) (by omega)]
          split_ifs <;> omega
        rw [Finset.prod_mul_distrib]
        have hf1 := Finset.prod_fiberwise_of_maps_to (s := P)
          (g := fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 2) (t := Finset.Ico 1 M)
          (fun p hp ↦ by
            have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
            have hj := p.2.2; simp only [Finset.mem_Ico]; omega)
          (fun p ↦ fTerm (p.1.1 + p.2.1 + 2))
        have hf2 := Finset.prod_fiberwise_of_maps_to (s := P)
          (g := fun p : Fin n × Fin n ↦ M - p.1.1 - p.2.1 - 2) (t := Finset.Ico 1 M)
          (fun p hp ↦ by
            have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
            have hj := p.2.2; simp only [Finset.mem_Ico]; omega)
          (fun p ↦ fTerm (M - p.1.1 - p.2.1 - 2))
        rw [← hf1, ← hf2, ← Finset.prod_mul_distrib]
        have hIco : Finset.Ico 1 M =
            (Finset.Ico 1 (n + 1) ∪ {n + 1}) ∪ Finset.Ico (n + 2) M := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hd1 : Disjoint (Finset.Ico 1 (n + 1)) {n + 1} :=
          Finset.disjoint_singleton_right.mpr (by simp)
        have hd2 : Disjoint (Finset.Ico 1 (n + 1) ∪ {n + 1}) (Finset.Ico (n + 2) M) :=
          Finset.disjoint_left.mpr fun s h1 h2 ↦ by
            simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
        rw [hIco, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]
        have hterm_pow (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ M - 1) :
            (∏ p ∈ P.filter (fun p ↦ p.1.1 + p.2.1 + 2 = s), fTerm (p.1.1 + p.2.1 + 2)) *
              (∏ p ∈ P.filter (fun p ↦ M - p.1.1 - p.2.1 - 2 = s),
                fTerm (M - p.1.1 - p.2.1 - 2)) =
            fTerm s ^ (if s ≤ n then 2 * ((s - 1) / 2)
              else if s = n + 1 then 2 * (n / 2)
              else 2 * ((2 * n + 1 - s) / 2)) := by
          have c1 : (∏ p ∈ P.filter (fun p ↦ p.1.1 + p.2.1 + 2 = s),
                fTerm (p.1.1 + p.2.1 + 2)) =
              fTerm s ^ (P.filter (fun p ↦ p.1.1 + p.2.1 + 2 = s)).card := by
            rw [← Finset.prod_const]
            exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
          have c2 : (∏ p ∈ P.filter (fun p ↦ M - p.1.1 - p.2.1 - 2 = s),
                fTerm (M - p.1.1 - p.2.1 - 2)) =
              fTerm s ^ (P.filter (fun p ↦ M - p.1.1 - p.2.1 - 2 = s)).card := by
            rw [← Finset.prod_const]
            exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
          rw [c1, c2, ← pow_add, hcard_sum s hs1 hs2]
        congr 1
        · congr 1
          · refine Finset.prod_congr rfl fun s hs ↦ ?_
            simp only [Finset.mem_Ico] at hs
            have hsn : s ≤ n := by omega
            rw [hterm_pow s hs.1 (by omega)]
            simp only [hsn, ↓reduceIte]
          · have hn1 : ¬(n + 1 ≤ n) := by omega
            rw [hterm_pow (n + 1) (by omega) (by omega)]
            simp only [hn1, ↓reduceIte]
        · refine Finset.prod_congr rfl fun s hs ↦ ?_
          simp only [Finset.mem_Ico] at hs
          have hsn : ¬(s ≤ n) := by omega
          have hsnp1 : s ≠ n + 1 := by omega
          rw [hterm_pow s (by omega) (by omega)]
          simp only [hsn, hsnp1, ↓reduceIte]
      rw [hA, hB, hC]; ring
    have hodd_prod : (∏ s ∈ Finset.range (n + 1), fTerm (2 * s + 1)) =
        TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun r ↦ fTerm (2 * r + 1)) (n + 1),
        ← prod_qPochhammerInf_neg_roots_of_unity hq (by omega : 1 ≤ n + 1)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp only [fTerm]; rw [hζ_pow]
    have hfull_prod : (∏ a ∈ Finset.Ico 1 M, fTerm a ^ n) =
        (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n := by
      rw [Finset.prod_pow, ← prod_qPochhammerInf_roots_of_unity hq (by omega : 1 ≤ M)]
      congr 1
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      dsimp only [fTerm]; rw [hζ_pow]
      have hM2 : (M : ℂ) = 2 * ((n + 1 : ℕ) : ℂ) := by
        exact_mod_cast (by omega : M = 2 * (n + 1))
      rw [hM2]; congr 2; field_simp [hnp1_ne]
    have hcomb_inf :
        (∏ i : Fin n,
          TauCeti.qPochhammerInf (q * x₀ i ^ 2) q *
            TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)) q *
            TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)⁻¹) q *
            TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)) q *
            TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)⁻¹) q) *
        TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1)) =
        (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
          TauCeti.qPochhammerInf (-q) q := by
      rw [hsq_prod, hpair_prod, ← hodd_prod]
      let eL : ℕ → ℕ := fun a ↦
        (if a % 2 = 0 ∧ 2 ≤ a ∧ a ≤ 2 * n then 2 else 0) +
        (if 1 ≤ a ∧ a < n then n - a else 0) +
        (if n + 3 ≤ a ∧ a < M then a - (n + 2) else 0) +
        (if 1 ≤ a ∧ a < n + 1 then 2 * ((a - 1) / 2) else 0) +
        (if a = n + 1 then 2 * (n / 2) else 0) +
        (if n + 2 ≤ a ∧ a < M then 2 * ((2 * n + 1 - a) / 2) else 0) +
        (if a % 2 = 1 then 1 else 0)
      let eR : ℕ → ℕ := fun a ↦ n + (if a = n + 1 then 1 else 0)
      have hexp_eq : ∀ a ∈ Finset.Ico 1 M, eL a = eR a := by
        intro a ha
        simp only [Finset.mem_Ico] at ha
        simp only [eL, eR]
        split_ifs <;> omega
      have prod_pow_ite (Q : ℕ → Prop) [DecidablePred Q] (g : ℕ → ℕ) :
          (∏ a ∈ Finset.Ico 1 M, fTerm a ^ (if Q a then g a else 0)) =
            ∏ a ∈ (Finset.Ico 1 M).filter Q, fTerm a ^ g a := by
        rw [Finset.prod_filter]
        exact Finset.prod_congr rfl fun a _ ↦ by split_ifs <;> simp
      have hLHS_rew :
          (∏ s ∈ Finset.Ico 1 (n + 1), fTerm (2 * s) ^ 2) *
            ((∏ s ∈ Finset.Ico 1 n, fTerm s ^ (n - s)) *
             (∏ s ∈ Finset.Ico (n + 3) M, fTerm s ^ (s - (n + 2))) *
             (∏ s ∈ Finset.Ico 1 (n + 1), fTerm s ^ (2 * ((s - 1) / 2))) *
             (fTerm (n + 1) ^ (2 * (n / 2))) *
             (∏ s ∈ Finset.Ico (n + 2) M, fTerm s ^ (2 * ((2 * n + 1 - s) / 2)))) *
            (∏ s ∈ Finset.range (n + 1), fTerm (2 * s + 1)) =
          ∏ a ∈ Finset.Ico 1 M, fTerm a ^ eL a := by
        have p1 : (∏ s ∈ Finset.Ico 1 (n + 1), fTerm (2 * s) ^ 2) =
            ∏ a ∈ Finset.Ico 1 M,
              fTerm a ^ (if a % 2 = 0 ∧ 2 ≤ a ∧ a ≤ 2 * n then 2 else 0) := by
          rw [prod_pow_ite (fun a ↦ a % 2 = 0 ∧ 2 ≤ a ∧ a ≤ 2 * n) (fun _ ↦ 2)]
          refine Finset.prod_bij (fun s _ ↦ 2 * s) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_Ico, Finset.mem_filter] at hs ⊢; omega
          · intro a _ b _ hab; omega
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_Ico] at ha
            exact ⟨a / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have p2 : (∏ s ∈ Finset.Ico 1 n, fTerm s ^ (n - s)) =
            ∏ a ∈ Finset.Ico 1 M, fTerm a ^ (if 1 ≤ a ∧ a < n then n - a else 0) := by
          rw [prod_pow_ite (fun a ↦ 1 ≤ a ∧ a < n) (fun a ↦ n - a)]
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        have p3 : (∏ s ∈ Finset.Ico (n + 3) M, fTerm s ^ (s - (n + 2))) =
            ∏ a ∈ Finset.Ico 1 M, fTerm a ^ (if n + 3 ≤ a ∧ a < M then a - (n + 2) else 0) := by
          rw [prod_pow_ite (fun a ↦ n + 3 ≤ a ∧ a < M) (fun a ↦ a - (n + 2))]
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        have p4 : (∏ s ∈ Finset.Ico 1 (n + 1), fTerm s ^ (2 * ((s - 1) / 2))) =
            ∏ a ∈ Finset.Ico 1 M,
              fTerm a ^ (if 1 ≤ a ∧ a < n + 1 then 2 * ((a - 1) / 2) else 0) := by
          rw [prod_pow_ite (fun a ↦ 1 ≤ a ∧ a < n + 1) (fun a ↦ 2 * ((a - 1) / 2))]
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        have p5 : fTerm (n + 1) ^ (2 * (n / 2)) =
            ∏ a ∈ Finset.Ico 1 M, fTerm a ^ (if a = n + 1 then 2 * (n / 2) else 0) := by
          rw [prod_pow_ite (fun a ↦ a = n + 1) (fun _ ↦ 2 * (n / 2))]
          have hset : (Finset.Ico 1 M).filter (fun a ↦ a = n + 1) = {n + 1} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [hset, Finset.prod_singleton]
        have p6 : (∏ s ∈ Finset.Ico (n + 2) M, fTerm s ^ (2 * ((2 * n + 1 - s) / 2))) =
            ∏ a ∈ Finset.Ico 1 M,
              fTerm a ^ (if n + 2 ≤ a ∧ a < M then 2 * ((2 * n + 1 - a) / 2) else 0) := by
          rw [prod_pow_ite (fun a ↦ n + 2 ≤ a ∧ a < M) (fun a ↦ 2 * ((2 * n + 1 - a) / 2))]
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext a; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        have p7 : (∏ s ∈ Finset.range (n + 1), fTerm (2 * s + 1)) =
            ∏ a ∈ Finset.Ico 1 M, fTerm a ^ (if a % 2 = 1 then 1 else 0) := by
          rw [prod_pow_ite (fun a ↦ a % 2 = 1) (fun _ ↦ 1)]
          simp only [pow_one]
          refine Finset.prod_bij (fun s _ ↦ 2 * s + 1) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
            omega
          · intro a _ b _ hab; omega
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_Ico] at ha
            exact ⟨a / 2, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [p1, p2, p3, p4, p5, p6, p7]
        simp only [eL, pow_add, Finset.prod_mul_distrib]; ring
      have hRHS_rew :
          (∏ a ∈ Finset.Ico 1 M, fTerm a ^ n) * fTerm (n + 1) =
          ∏ a ∈ Finset.Ico 1 M, fTerm a ^ eR a := by
        have p2 : fTerm (n + 1) =
            ∏ a ∈ Finset.Ico 1 M, fTerm a ^ (if a = n + 1 then 1 else 0) := by
          have hset : (Finset.Ico 1 M).filter (fun a ↦ a = n + 1) = {n + 1} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [prod_pow_ite (fun a ↦ a = n + 1) (fun _ ↦ 1), hset, Finset.prod_singleton, pow_one]
        rw [p2]
        simp only [eR, pow_add, Finset.prod_mul_distrib]
      have hfnp1 : fTerm (n + 1) = TauCeti.qPochhammerInf (-q) q := by
        simp only [fTerm, hζ_np1, mul_neg_one]
      rw [hLHS_rew, Finset.prod_congr rfl fun a ha ↦ by rw [hexp_eq a ha], ← hRHS_rew,
        hfull_prod, hfnp1]
    calc ((∏ i : Fin n, (x₀ i)⁻¹ * (1 - x₀ i ^ 2)) *
            ∏ i : Fin n,
              TauCeti.qPochhammerInf (q * x₀ i ^ 2) q *
                TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q) *
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (x₀ i)⁻¹ * (1 - x₀ i / x₀ j) * (1 - x₀ i * x₀ j)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)) q *
                TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)⁻¹) q *
                TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)) q *
                TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)⁻¹) q) *
          TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1))
      _ = ((∏ i : Fin n, (x₀ i)⁻¹ * (1 - x₀ i ^ 2)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (x₀ i)⁻¹ * (1 - x₀ i / x₀ j) * (1 - x₀ i * x₀ j)) *
          ((∏ i : Fin n,
              TauCeti.qPochhammerInf (q * x₀ i ^ 2) q *
                TauCeti.qPochhammerInf (q * (x₀ i ^ 2)⁻¹) q) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)) q *
                TauCeti.qPochhammerInf (q * (x₀ i / x₀ j)⁻¹) q *
                TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)) q *
                TauCeti.qPochhammerInf (q * (x₀ i * x₀ j)⁻¹) q) *
            TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1))) := by ring
      _ = _ := by rw [hcomb_inf]
  have hqnp1 : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hne1 : TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1)) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnp1 (by simpa using hqnp1)
  have hne2 : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
  have hne3 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne4 : TauCeti.qPochhammerInf (q ^ M) (q ^ M) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqM hqM
  apply mul_right_cancel₀ hne1
  apply mul_right_cancel₀ hne2
  simp only [RHS]
  calc LHS x₀ * TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1)) *
        TauCeti.qPochhammerInf (-q) q
    _ = ((∏ j : Fin n, thetaQ (q ^ M) (-q ^ (j.1 + 1))) *
          TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1))) *
        ((∏ i : Fin n, (x₀ i)⁻¹ * (1 - x₀ i ^ 2)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (x₀ i)⁻¹ * (1 - x₀ i / x₀ j) * (1 - x₀ i * x₀ j)) *
        TauCeti.qPochhammerInf (-q) q := by rw [hL]; ring
    _ = (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ M) (q ^ M)) ^ n *
        (ellipticVandermondeC q x₀ *
          TauCeti.qPochhammerInf (-q ^ (n + 1)) (q ^ (n + 1))) *
        TauCeti.qPochhammerInf (-q) q := by
        rw [htheta_prod_L, hW_C, div_pow, div_pow]
        field_simp [pow_ne_zero n hne3, pow_ne_zero n hne4]
    _ = _ := by ring

/-- **Proposition 2.11(c)**: Rosengren--Schlosser type-$C_n$ elliptic Vandermonde determinant
identity (eq. 2.35c, `1 ≤ n`). -/
theorem rosengren_schlosser_C {n : ℕ} (hn : 1 ≤ n) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {x : Fin n → ℂ} (hx : ∀ i, x i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      (x i) ^ (-((n - j.1 : ℕ) : ℤ)) *
        thetaQ (q ^ (2 * n + 2)) (-q ^ (j.1 + 1) * (x i) ^ (2 * n + 2)) -
      (x i) ^ ((n - j.1 : ℕ) : ℤ) *
        thetaQ (q ^ (2 * n + 2)) (-q ^ (j.1 + 1) * (x i) ^ (-((2 * n + 2 : ℕ) : ℤ)))).det =
      (TauCeti.qPochhammerInf q q /
        TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ (2 * n + 2))) ^ n *
        ellipticVandermondeC q x := by
  set M : ℕ := 2 * n + 2
  have hM_def : M = 2 * n + 2 := rfl
  have hnp1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqM : ‖q ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqM₀ : q ^ M ≠ 0 := pow_ne_zero M hq₀
  obtain ⟨τ, hτ, hqτ⟩ := exists_tau_of_norm_lt_one hq hq₀
  let LHS : (Fin n → ℂ) → ℂ := fun y ↦
    (Matrix.of fun i j : Fin n ↦
      (y i) ^ (-((n - j.1 : ℕ) : ℤ)) *
        thetaQ (q ^ M) (-q ^ (j.1 + 1) * (y i) ^ M) -
      (y i) ^ ((n - j.1 : ℕ) : ℤ) *
        thetaQ (q ^ M) (-q ^ (j.1 + 1) * (y i) ^ (-(M : ℤ)))).det
  let RHS : (Fin n → ℂ) → ℂ := fun y ↦
    (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ M) (q ^ M)) ^ n *
      ellipticVandermondeC q y
  -- Step 1: Base tuple `x₀ i = exp(π i (i + 1) / (n + 1))`
  let ζ : ℂ := cexp (π * I / (n + 1 : ℕ))
  let x₀ : Fin n → ℂ := fun i ↦ ζ ^ (i.1 + 1)
  have hζ_pow (r : ℕ) : ζ ^ r = cexp (π * I * r / (n + 1 : ℕ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hx₀_ne (i : Fin n) : x₀ i ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have hx₀_unit (i : Fin n) : ‖x₀ i‖ = 1 := by
    simp only [x₀, norm_pow, ζ,
      show π * I / ((n + 1 : ℕ) : ℂ) = (((Real.pi / (n + 1 : ℕ) : ℝ) : ℂ)) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have hx₀_div_ne : ∀ a b : Fin n, a ≠ b → ∀ r : ℤ, x₀ a / x₀ b ≠ q ^ r := by
    intro a b hab r hr
    have hnorm := congrArg norm hr
    rw [norm_div, hx₀_unit, hx₀_unit, div_one, norm_zpow] at hnorm
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hr0; linarith
    · simp only [zpow_zero] at hr
      have heq := (div_eq_one_iff_eq (hx₀_ne b)).mp hr
      simp only [x₀, hζ_pow] at heq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
      have hpiI : π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hint : ((a.1 + 1 : ℕ) : ℤ) - (b.1 + 1 : ℕ) = 2 * k * (n + 1 : ℕ) := by
        have h1 : (((a.1 + 1 : ℕ) : ℂ) - (b.1 + 1 : ℕ)) / ((n + 1 : ℕ) : ℂ) = 2 * k := by
          apply mul_left_cancel₀ hpiI; linear_combination hk
        have h2 := congrArg (· * ((n + 1 : ℕ) : ℂ)) h1
        rw [div_mul_cancel₀ _ hnp1_ne] at h2; exact_mod_cast h2
      have ha : a.1 < n := a.2; have hb : b.1 < n := b.2
      rw [mul_assoc (2 : ℤ) k ((n + 1 : ℕ) : ℤ)] at hint
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have hkm : k * ((n + 1 : ℕ) : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by
          have := mul_le_mul_of_nonneg_right (by omega : k ≤ -1)
            (by omega : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))
          simpa using this
        omega
      · exact hab (Fin.ext (by omega))
      · have hkm : ((n + 1 : ℕ) : ℤ) ≤ k * ((n + 1 : ℕ) : ℤ) := by
          have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ k)
            (by omega : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))
          simpa using this
        omega
    · have : ‖q‖ ^ r < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hr0; linarith
  have hx₀_mul_ne : ∀ a b : Fin n, a ≠ b → ∀ r : ℤ, x₀ a * x₀ b ≠ q ^ r := by
    intro a b hab r hr
    have hnorm := congrArg norm hr
    rw [norm_mul, hx₀_unit, hx₀_unit, mul_one, norm_zpow] at hnorm
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hr0; linarith
    · simp only [zpow_zero] at hr
      dsimp only [x₀] at hr
      rw [← pow_add, hζ_pow] at hr
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hr.trans Complex.exp_zero.symm)
      have hpiI : π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hint : ((a.1 + 1 + (b.1 + 1) : ℕ) : ℤ) = 2 * k * (n + 1 : ℕ) := by
        have h1 : (((a.1 + 1 + (b.1 + 1) : ℕ) : ℂ)) / ((n + 1 : ℕ) : ℂ) = 2 * k := by
          apply mul_left_cancel₀ hpiI; linear_combination hk
        have h2 := congrArg (· * ((n + 1 : ℕ) : ℂ)) h1
        rw [div_mul_cancel₀ _ hnp1_ne] at h2; exact_mod_cast h2
      have ha : a.1 < n := a.2; have hb : b.1 < n := b.2
      have hne_ab : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      rw [mul_assoc (2 : ℤ) k ((n + 1 : ℕ) : ℤ)] at hint
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have hkm : k * ((n + 1 : ℕ) : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by
          have := mul_le_mul_of_nonneg_right (by omega : k ≤ -1)
            (by omega : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))
          simpa using this
        omega
      · omega
      · have hkm : ((n + 1 : ℕ) : ℤ) ≤ k * ((n + 1 : ℕ) : ℤ) := by
          have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ k)
            (by omega : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))
          simpa using this
        omega
    · have : ‖q‖ ^ r < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hr0; linarith
  have hx₀_sq_ne : ∀ i : Fin n, ∀ r : ℤ, x₀ i ^ 2 ≠ q ^ r := by
    intro i r hr
    have hnorm := congrArg norm hr
    rw [norm_pow, hx₀_unit, one_pow, norm_zpow] at hnorm
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hr0; linarith
    · simp only [zpow_zero] at hr
      dsimp only [x₀] at hr
      rw [← pow_mul, hζ_pow] at hr
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hr.trans Complex.exp_zero.symm)
      have hpiI : π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hint : (((i.1 + 1) * 2 : ℕ) : ℤ) = 2 * k * (n + 1 : ℕ) := by
        have h1 : (((i.1 + 1) * 2 : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) = 2 * k := by
          apply mul_left_cancel₀ hpiI; linear_combination hk
        have h2 := congrArg (· * ((n + 1 : ℕ) : ℂ)) h1
        rw [div_mul_cancel₀ _ hnp1_ne] at h2; exact_mod_cast h2
      have hi : i.1 < n := i.2
      have hint' : 2 * ((i.1 : ℤ) + 1) = 2 * (k * ((n + 1 : ℕ) : ℤ)) := by
        have hcast : (((i.1 + 1) * 2 : ℕ) : ℤ) = 2 * ((i.1 : ℤ) + 1) := by push_cast; ring
        rw [← hcast, hint, mul_assoc]
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have hkm : k * ((n + 1 : ℕ) : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by
          have := mul_le_mul_of_nonneg_right (by omega : k ≤ -1)
            (by omega : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))
          simpa using this
        omega
      · omega
      · have hkm : ((n + 1 : ℕ) : ℤ) ≤ k * ((n + 1 : ℕ) : ℤ) := by
          have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ k)
            (by omega : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ))
          simpa using this
        omega
    · have : ‖q‖ ^ r < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hr0; linarith
  have hx₀_pow_ne : ∀ i : Fin n, ∀ r : ℤ, x₀ i ≠ q ^ r := by
    intro i r hr
    have hnorm := congrArg norm hr
    rw [hx₀_unit, norm_zpow] at hnorm
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hr0; linarith
    · simp only [zpow_zero] at hr
      have hsq := congrArg (· ^ 2) hr
      rw [one_pow] at hsq
      exact hx₀_sq_ne i 0 (by simpa using hsq)
    · have : ‖q‖ ^ r < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hr0; linarith
  have hbase : LHS x₀ = RHS x₀ := rosengren_schlosser_C_base hn hq hq₀
  -- Step 2: Generic-tuple predicate `GenC` and coordinate-by-coordinate elliptic induction
  let GenC : (Fin n → ℂ) → Prop := fun y ↦
    (∀ i, y i ≠ 0) ∧
    (∀ a b, a ≠ b → ∀ r : ℤ, y a / y b ≠ q ^ r) ∧
    (∀ a b, a ≠ b → ∀ r : ℤ, y a * y b ≠ q ^ r) ∧
    (∀ i, ∀ r : ℤ, y i ^ 2 ≠ q ^ r) ∧
    (∀ i, ∀ r : ℤ, y i ≠ q ^ r) ∧
    (∀ i m, y i ≠ x₀ m → ∀ r : ℤ, y i ≠ q ^ r * x₀ m) ∧
    (∀ i m, y i ≠ x₀ m → ∀ r : ℤ, y i ≠ q ^ r * (x₀ m)⁻¹) ∧
    (∀ i m, i ≠ m → y i ≠ x₀ m)
  have hx₀_gen : GenC x₀ := by
    refine ⟨hx₀_ne, hx₀_div_ne, hx₀_mul_ne, hx₀_sq_ne, hx₀_pow_ne, ?_, ?_, ?_⟩
    · intro i m him r hr
      exact hx₀_div_ne i m (fun h ↦ him (congrArg x₀ h)) r ((div_eq_iff (hx₀_ne m)).mpr hr)
    · intro i m him r hr
      by_cases him_eq : i = m
      · subst him_eq; exact him rfl
      · refine hx₀_mul_ne i m him_eq r ?_
        apply mul_right_cancel₀ (inv_ne_zero (hx₀_ne m))
        rw [mul_assoc, mul_inv_cancel₀ (hx₀_ne m), mul_one]; exact hr
    · intro i m him h
      exact hx₀_div_ne i m him 0 (by rw [h, div_self (hx₀_ne m), zpow_zero])
  have hupd : ∀ (y : Fin n → ℂ) (k : Fin n), GenC y → GenC (Function.update y k (x₀ k)) := by
    intro y k hy
    obtain ⟨hy0, hdiv, hmul, hsq, hpow, hxmul, hxinv, hxne⟩ := hy
    refine ⟨fun i ↦ ?_, fun i j hij r hr ↦ ?_, fun i j hij r hr ↦ ?_,
      fun i r hr ↦ ?_, fun i r hr ↦ ?_, fun i m hne r hr ↦ ?_,
      fun i m hne r hr ↦ ?_, fun i m him h ↦ ?_⟩
    · by_cases hik : i = k
      · subst hik; simpa using hx₀_ne i
      · simp [hik, hy0 i]
    · by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := hij.symm
        simp only [Function.update_self, Function.update_of_ne hjk] at hr
        refine hxmul j i (hxne j i hjk) (-r) ?_
        rw [_root_.zpow_neg]
        apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
        rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero r hq₀), one_mul,
          ((div_eq_iff (hy0 j)).mp hr).symm]
      · by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self, Function.update_of_ne hik] at hr
          exact hxmul i j (hxne i j hik) r ((div_eq_iff (hx₀_ne j)).mp hr)
        · simp only [Function.update_of_ne hik, Function.update_of_ne hjk] at hr
          exact hdiv i j hij r hr
    · by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := hij.symm
        simp only [Function.update_self, Function.update_of_ne hjk] at hr
        refine hxinv j i (hxne j i hjk) r ?_
        apply mul_left_cancel₀ (hx₀_ne i)
        field_simp [hx₀_ne i]; linear_combination hr
      · by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self, Function.update_of_ne hik] at hr
          refine hxinv i j (hxne i j hik) r ?_
          apply mul_left_cancel₀ (hx₀_ne j)
          field_simp [hx₀_ne j]; linear_combination hr
        · simp only [Function.update_of_ne hik, Function.update_of_ne hjk] at hr
          exact hmul i j hij r hr
    · by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hr; exact hx₀_sq_ne i r hr
      · simp only [Function.update_of_ne hik] at hr; exact hsq i r hr
    · by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hr; exact hx₀_pow_ne i r hr
      · simp only [Function.update_of_ne hik] at hr; exact hpow i r hr
    · by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hne hr
        exact hx₀_gen.2.2.2.2.2.1 i m hne r hr
      · simp only [Function.update_of_ne hik] at hne hr; exact hxmul i m hne r hr
    · by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hne hr
        exact hx₀_gen.2.2.2.2.2.2.1 i m hne r hr
      · simp only [Function.update_of_ne hik] at hne hr; exact hxinv i m hne r hr
    · by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at h; exact hx₀_gen.2.2.2.2.2.2.2 i m him h
      · simp only [Function.update_of_ne hik] at h; exact hxne i m him h
  have hstep : ∀ (z : Fin n → ℂ) (k : Fin n), GenC z →
      LHS (Function.update z k (x₀ k)) = RHS (Function.update z k (x₀ k)) →
      LHS z = RHS z := by
    intro z k hz hbase_z
    have ⟨hz0, hdiv, hmul, hsq, hpow, _, _, _⟩ := hz
    let S : Finset (Fin n) := Finset.univ.erase k
    have hS_ne : ∀ m ∈ S, z m ≠ 0 := fun m _ ↦ hz0 m
    have hS_sq : ∀ m ∈ S, ∀ r : ℤ, z m ^ 2 ≠ q ^ r := fun m _ r ↦ hsq m r
    have hS_rel : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ r : ℤ, z a / z b ≠ q ^ r ∧ z a * z b ≠ q ^ r :=
      fun a _ b _ hab r ↦ ⟨hdiv a b hab r, hmul a b hab r⟩
    let w : ℂ → ℂ := fun u ↦ cexp (2 * π * I * u)
    let A : ℂ → ℂ := fun u ↦ LHS (Function.update z k (w u))
    let B : ℂ → ℂ := fun u ↦ RHS (Function.update z k (w u))
    let M_mult : ℂ → ℂ := fun u ↦ q ^ (-((n + 1 : ℕ) : ℤ)) * w u ^ (-(M : ℤ))
    have hA_diff : Differentiable ℂ A := by
      refine differentiable_det_updateRow _ k (fun i hik j u ↦ ?_) (fun j ↦ ?_)
      · simp only [Matrix.of_apply, Function.update_of_ne hik]
      · simp only [Matrix.of_apply, Function.update_self]
        have h1 : (fun u ↦
              w u ^ (-((n - j.1 : ℕ) : ℤ)) * thetaQ (q ^ M) (-q ^ (j.1 + 1) * w u ^ M) -
              w u ^ ((n - j.1 : ℕ) : ℤ) * thetaQ (q ^ M) (-q ^ (j.1 + 1) * w u ^ (-(M : ℤ)))) =
            fun u ↦
              w u ^ (-((n - j.1 : ℕ) : ℤ)) *
                thetaQ (q ^ M) ((-q ^ (j.1 + 1)) * cexp (2 * π * I * ((M : ℂ) * u))) -
              w u ^ ((n - j.1 : ℕ) : ℤ) *
                thetaQ (q ^ M) ((-q ^ (j.1 + 1)) * cexp (2 * π * I * ((-(M : ℂ)) * u))) := by
          ext u
          have he1 : w u ^ M = cexp (2 * π * I * ((M : ℂ) * u)) := by
            dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
          have he2 : w u ^ (-(M : ℤ)) = cexp (2 * π * I * ((-(M : ℂ)) * u)) := by
            dsimp only [w]
            rw [_root_.zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]
            congr 1; ring
          rw [he1, he2]
        rw [h1]
        refine ((Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)).mul
          ((differentiable_thetaQ_mul_exp hqM (neg_ne_zero.mpr (pow_ne_zero _ hq₀))).comp
            (by fun_prop))).sub
          ((Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)).mul
          ((differentiable_thetaQ_mul_exp hqM (neg_ne_zero.mpr (pow_ne_zero _ hq₀))).comp
            (by fun_prop)))
    have hM_diff : Differentiable ℂ M_mult :=
      Differentiable.const_mul
        (Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)) _
    have hM_ne (u : ℂ) : M_mult u ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ hq₀) (zpow_ne_zero _ (exp_ne_zero _))
    let Cconst : ℂ :=
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ M) (q ^ M)) ^ n *
      (∏ m ∈ S, (z m)⁻¹ * thetaQ q (z m ^ 2)) *
      (∏ i ∈ S, ∏ j ∈ (Finset.Ioi i).erase k,
        (z i)⁻¹ * thetaQ q (z i / z j) * thetaQ q (z i * z j)) *
      (-1 : ℂ) ^ k.1
    have hCconst : Cconst ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (div_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqM hqM)))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦
          mul_ne_zero (inv_ne_zero (hz0 m)) (TauCeti.qTheta_ne_zero hq (hsq m))))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_))
        (pow_ne_zero _ (by norm_num))
      have hij := ne_of_lt (Finset.mem_Ioi.mp (Finset.mem_of_mem_erase hj))
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hz0 i))
        (TauCeti.qTheta_ne_zero hq (hdiv i j hij)))
        (TauCeti.qTheta_ne_zero hq (hmul i j hij))
    have hB_factor : B = fun u ↦
        Cconst * (w u ^ (-((n : ℕ) : ℤ)) * thetaQ q (w u ^ 2) * thetaPairProd q S z u) := by
      ext u
      dsimp only [B, RHS]
      rw [ellipticVandermondeC_def, ← ellipticVandermondeD_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
        ellipticVandermondeD_update_eq q z k (w u) (exp_ne_zero _) hS_ne]
      have h1 : (∏ m ∈ Finset.univ.erase k,
            (Function.update z k (w u) m)⁻¹ * thetaQ q (Function.update z k (w u) m ^ 2)) =
          ∏ m ∈ S, (z m)⁻¹ * thetaQ q (z m ^ 2) :=
        Finset.prod_congr rfl fun m hm ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      have hw_pow : (w u)⁻¹ * (w u) ^ (-((n - 1 : ℕ) : ℤ)) = (w u) ^ (-((n : ℕ) : ℤ)) := by
        simp only [_root_.zpow_neg, zpow_natCast]
        rw [← mul_inv, ← pow_succ', Nat.sub_add_cancel hn]
      rw [h1, thetaPairProd_def]
      conv_rhs => rw [← hw_pow]
      dsimp only [Cconst, S, w]
      ring
    have hB_diff : Differentiable ℂ B := by
      rw [hB_factor]
      refine Differentiable.const_mul ?_ _
      have hth_sq : Differentiable ℂ fun u ↦ thetaQ q (w u ^ 2) := by
        have h1 : (fun u ↦ thetaQ q (w u ^ 2)) =
            fun u ↦ thetaQ q (1 * cexp (2 * π * I * (2 * u))) := by
          ext u; simp only [w, one_mul, ← Complex.exp_nat_mul]; congr 2; ring
        rw [h1]
        exact (differentiable_thetaQ_mul_exp hq one_ne_zero).comp (by fun_prop)
      exact ((Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)).mul hth_sq).mul
        (differentiable_thetaPairProd hq S hS_ne)
    have hA1 (u : ℂ) : A (u + 1) = A u := by
      simp only [A, LHS, w, exp_two_pi_I_add_one]
    have hB1 (u : ℂ) : B (u + 1) = B u := by
      simp only [B, RHS, w, exp_two_pi_I_add_one]
    have hAτ (u : ℂ) : A (u + τ) = M_mult u * A u := by
      let cτ : ℂ := q ^ (-((n + 1 : ℕ) : ℤ)) * w u ^ (-(M : ℤ))
      have hmat : (Matrix.of fun i j : Fin n ↦
            (Function.update z k (w (u + τ)) i) ^ (-((n - j.1 : ℕ) : ℤ)) *
              thetaQ (q ^ M) (-q ^ (j.1 + 1) * (Function.update z k (w (u + τ)) i) ^ M) -
            (Function.update z k (w (u + τ)) i) ^ ((n - j.1 : ℕ) : ℤ) *
              thetaQ (q ^ M) (-q ^ (j.1 + 1) * (Function.update z k (w (u + τ)) i) ^ (-(M : ℤ)))) =
          Matrix.of fun i j : Fin n ↦
            (if i = k then cτ else 1) *
              ((Function.update z k (w u) i) ^ (-((n - j.1 : ℕ) : ℤ)) *
                thetaQ (q ^ M) (-q ^ (j.1 + 1) * (Function.update z k (w u) i) ^ M) -
              (Function.update z k (w u) i) ^ ((n - j.1 : ℕ) : ℤ) *
                thetaQ (q ^ M) (-q ^ (j.1 + 1) * (Function.update z k (w u) i) ^ (-(M : ℤ)))) := by
        ext i j
        simp only [Matrix.of_apply]
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self, ↓reduceIte, w, exp_two_pi_I_add_tau hqτ,
            mul_zpow, mul_pow]
          have harg1 : -q ^ (j.1 + 1) * (q ^ M * cexp (2 * π * I * u) ^ M) =
              (-q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M) * (q ^ M) ^ (1 : ℤ) := by
            simp only [zpow_one]; ring
          have hne1 : -q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M ≠ 0 :=
            mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq₀)) (pow_ne_zero _ (exp_ne_zero _))
          have harg2 : -q ^ (j.1 + 1) * ((q ^ (-(M : ℤ))) * (cexp (2 * π * I * u)) ^ (-(M : ℤ))) =
              (-q ^ (j.1 + 1) * (cexp (2 * π * I * u)) ^ (-(M : ℤ))) * (q ^ M) ^ (-1 : ℤ) := by
            rw [zpow_neg_one, _root_.zpow_neg q (M : ℤ), zpow_natCast]; ring
          have hne2 : -q ^ (j.1 + 1) * (cexp (2 * π * I * u)) ^ (-(M : ℤ)) ≠ 0 :=
            mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq₀)) (zpow_ne_zero _ (exp_ne_zero _))
          rw [harg1, thetaQ_shift hqM hqM₀ hne1 1, harg2, thetaQ_shift hqM hqM₀ hne2 (-1)]
          dsimp only [cτ, w]
          have hp1 : (-(-q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M)) ^ (-(1 : ℤ)) *
              (q ^ M) ^ (-((1 : ℤ) * (1 - 1) / 2)) =
              (q ^ (j.1 + 1))⁻¹ * (cexp (2 * π * I * u) ^ M)⁻¹ := by
            rw [show (-((1 : ℤ) * (1 - 1) / 2)) = 0 by decide, zpow_zero, mul_one,
              zpow_neg_one, show -(-q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M) =
                q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M by ring, mul_inv]
          have hp2 : (-(-q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ (-(M : ℤ)))) ^ (-(-1 : ℤ)) *
              (q ^ M) ^ (-((-1 : ℤ) * (-1 - 1) / 2)) =
              q ^ (j.1 + 1) * (cexp (2 * π * I * u) ^ M)⁻¹ * (q ^ M)⁻¹ := by
            rw [show (-((-1 : ℤ) * (-1 - 1) / 2)) = -1 by decide, neg_neg, zpow_one,
              zpow_neg_one, _root_.zpow_neg, zpow_natCast]
            ring
          rw [hp1, hp2]
          simp only [_root_.zpow_neg, zpow_natCast]
          have hj : j.1 < n := j.2
          have hq_exp1 : (q ^ (n - j.1))⁻¹ * (q ^ (j.1 + 1))⁻¹ = (q ^ (n + 1))⁻¹ := by
            rw [← mul_inv, ← pow_add]; congr 2; omega
          have hq_exp2 : q ^ (n - j.1) * (q ^ (j.1 + 1) * (q ^ M)⁻¹) = (q ^ (n + 1))⁻¹ := by
            rw [show q ^ M = q ^ (n + 1) * (q ^ (n - j.1) * q ^ (j.1 + 1)) by
              rw [← pow_add, ← pow_add]; congr 1; omega]
            field_simp [pow_ne_zero (n + 1) hq₀, pow_ne_zero (n - j.1) hq₀,
              pow_ne_zero (j.1 + 1) hq₀]
          have hwu_exp1 : (cexp (2 * π * I * u) ^ (n - j.1))⁻¹ *
              (cexp (2 * π * I * u) ^ M)⁻¹ =
              (cexp (2 * π * I * u) ^ M)⁻¹ * (cexp (2 * π * I * u) ^ (n - j.1))⁻¹ := by ring
          have hwu_exp2 : cexp (2 * π * I * u) ^ (n - j.1) *
              (cexp (2 * π * I * u) ^ M)⁻¹ =
              (cexp (2 * π * I * u) ^ M)⁻¹ * cexp (2 * π * I * u) ^ (n - j.1) := by ring
          calc (q ^ (n - j.1))⁻¹ * (cexp (2 * π * I * u) ^ (n - j.1))⁻¹ *
                ((q ^ (j.1 + 1))⁻¹ * (cexp (2 * π * I * u) ^ M)⁻¹ *
                  thetaQ (q ^ M) (-q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M)) -
              q ^ (n - j.1) * cexp (2 * π * I * u) ^ (n - j.1) *
                (q ^ (j.1 + 1) * (cexp (2 * π * I * u) ^ M)⁻¹ * (q ^ M)⁻¹ *
                  thetaQ (q ^ M) (-q ^ (j.1 + 1) * (cexp (2 * π * I * u) ^ M)⁻¹))
            _ = ((q ^ (n - j.1))⁻¹ * (q ^ (j.1 + 1))⁻¹) *
                  ((cexp (2 * π * I * u) ^ (n - j.1))⁻¹ * (cexp (2 * π * I * u) ^ M)⁻¹) *
                  thetaQ (q ^ M) (-q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M) -
                (q ^ (n - j.1) * (q ^ (j.1 + 1) * (q ^ M)⁻¹)) *
                  (cexp (2 * π * I * u) ^ (n - j.1) * (cexp (2 * π * I * u) ^ M)⁻¹) *
                  thetaQ (q ^ M) (-q ^ (j.1 + 1) * (cexp (2 * π * I * u) ^ M)⁻¹) := by ring
            _ = (q ^ (n + 1))⁻¹ * ((cexp (2 * π * I * u) ^ M)⁻¹ *
                  (cexp (2 * π * I * u) ^ (n - j.1))⁻¹) *
                  thetaQ (q ^ M) (-q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M) -
                (q ^ (n + 1))⁻¹ * ((cexp (2 * π * I * u) ^ M)⁻¹ *
                  cexp (2 * π * I * u) ^ (n - j.1)) *
                  thetaQ (q ^ M) (-q ^ (j.1 + 1) * (cexp (2 * π * I * u) ^ M)⁻¹) := by
                rw [hq_exp1, hq_exp2, hwu_exp1, hwu_exp2]
            _ = (q ^ (n + 1))⁻¹ * (cexp (2 * π * I * u) ^ M)⁻¹ *
                  ((cexp (2 * π * I * u) ^ (n - j.1))⁻¹ *
                    thetaQ (q ^ M) (-q ^ (j.1 + 1) * cexp (2 * π * I * u) ^ M) -
                  cexp (2 * π * I * u) ^ (n - j.1) *
                    thetaQ (q ^ M) (-q ^ (j.1 + 1) * (cexp (2 * π * I * u) ^ M)⁻¹)) := by ring
        · simp only [Function.update_of_ne hik, hik, ↓reduceIte, one_mul]
      dsimp only [A, LHS]
      have hdet := Matrix.det_mul_column
        (fun i : Fin n ↦ if i = k then cτ else 1)
        (Matrix.of fun i j : Fin n ↦
          (Function.update z k (w u) i) ^ (-((n - j.1 : ℕ) : ℤ)) *
            thetaQ (q ^ M) (-q ^ (j.1 + 1) * (Function.update z k (w u) i) ^ M) -
          (Function.update z k (w u) i) ^ ((n - j.1 : ℕ) : ℤ) *
            thetaQ (q ^ M) (-q ^ (j.1 + 1) * (Function.update z k (w u) i) ^ (-(M : ℤ))))
      simp only [Matrix.of_apply] at hdet
      have hprod : ∏ i : Fin n, (if i = k then cτ else 1) = cτ := by
        rw [Finset.prod_ite_eq']; simp
      rw [hmat, hdet, hprod]
    have hBτ (u : ℂ) : B (u + τ) = M_mult u * B u := by
      rw [hB_factor]
      dsimp only [S, w]
      rw [exp_two_pi_I_add_tau hqτ,
        thetaPairProd_add_tau hq hq₀ hqτ (Finset.univ.erase k) hS_ne,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      have hth_sq : thetaQ q ((q * cexp (2 * π * I * u)) ^ 2) =
          q⁻¹ * (cexp (2 * π * I * u) ^ 4)⁻¹ * thetaQ q (cexp (2 * π * I * u) ^ 2) := by
        have harg : (q * cexp (2 * π * I * u)) ^ 2 =
            (cexp (2 * π * I * u) ^ 2) * q ^ (2 : ℤ) := by
          simp only [zpow_two]; ring
        rw [harg, thetaQ_shift hq hq₀ (pow_ne_zero 2 (exp_ne_zero _)) 2,
          show (-((2 : ℤ) * (2 - 1) / 2)) = -1 by decide, zpow_neg_one, _root_.zpow_neg,
          show (-(cexp (2 * π * I * u) ^ 2)) ^ (2 : ℤ) = cexp (2 * π * I * u) ^ 4 by
            rw [zpow_two]; ring]
        ring
      rw [mul_zpow, hth_sq]
      have hexp : q ^ (-((n : ℕ) : ℤ)) * q⁻¹ *
          ((cexp (2 * π * I * u) ^ 4)⁻¹ *
            cexp (2 * π * I * u) ^ (-((2 * (n - 1) : ℕ) : ℤ))) = M_mult u := by
        simp only [M_mult, w, _root_.zpow_neg, zpow_natCast]
        have hq_sum : q ^ n * q = q ^ (n + 1) := (pow_succ q n).symm
        have hw_sum : cexp (2 * π * I * u) ^ 4 * cexp (2 * π * I * u) ^ (2 * (n - 1)) =
            cexp (2 * π * I * u) ^ M := by
          rw [← pow_add]; congr 1; omega
        rw [← mul_inv, hq_sum, ← mul_inv, hw_sum]
      calc Cconst *
            (q ^ (-((n : ℕ) : ℤ)) * cexp (2 * π * I * u) ^ (-((n : ℕ) : ℤ)) *
              (q⁻¹ * (cexp (2 * π * I * u) ^ 4)⁻¹ * thetaQ q (cexp (2 * π * I * u) ^ 2)) *
              (cexp (2 * π * I * u) ^ (-((2 * (n - 1) : ℕ) : ℤ)) *
                thetaPairProd q (Finset.univ.erase k) z u))
        _ = (q ^ (-((n : ℕ) : ℤ)) * q⁻¹ *
              ((cexp (2 * π * I * u) ^ 4)⁻¹ *
                cexp (2 * π * I * u) ^ (-((2 * (n - 1) : ℕ) : ℤ)))) *
            (Cconst * (cexp (2 * π * I * u) ^ (-((n : ℕ) : ℤ)) *
              thetaQ q (cexp (2 * π * I * u) ^ 2) *
                thetaPairProd q (Finset.univ.erase k) z u)) := by ring
        _ = M_mult u * (Cconst * (cexp (2 * π * I * u) ^ (-((n : ℕ) : ℤ)) *
              thetaQ q (cexp (2 * π * I * u) ^ 2) *
                thetaPairProd q (Finset.univ.erase k) z u)) := by rw [hexp]
    have hshift_A (u₀ : ℂ) (r : ℤ) : A (u₀ - (r : ℂ) * τ) = 0 ↔ A u₀ = 0 := by
      have hnat (m : ℕ) :
          (A (u₀ + (m : ℂ) * τ) = 0 ↔ A u₀ = 0) ∧
            (A (u₀ - (m : ℂ) * τ) = 0 ↔ A u₀ = 0) := by
        induction m with
        | zero => simp
        | succ m ih =>
          refine ⟨?_, ?_⟩
          · rw [show u₀ + ((m + 1 : ℕ) : ℂ) * τ = (u₀ + (m : ℂ) * τ) + τ by push_cast; ring,
              hAτ, mul_eq_zero, or_iff_right (hM_ne _), ih.1]
          · have hs := hAτ (u₀ - ((m + 1 : ℕ) : ℂ) * τ)
            rw [show u₀ - ((m + 1 : ℕ) : ℂ) * τ + τ = u₀ - (m : ℂ) * τ by push_cast; ring] at hs
            rw [hs, mul_eq_zero, or_iff_right (hM_ne _)] at ih
            exact ih.2
      cases r with
      | ofNat m => simpa using (hnat m).2
      | negSucc m =>
        have h1 : u₀ - (Int.negSucc m : ℂ) * τ = u₀ + ((m + 1 : ℕ) : ℂ) * τ := by push_cast; ring
        rw [h1]; exact (hnat (m + 1)).1
    have hB_zeros : ∀ u₀, B u₀ = 0 → A u₀ = 0 ∧ ∃ b' : ℂ, b' ≠ 0 ∧ HasDerivAt B b' u₀ := by
      intro u₀ hBu₀
      rw [hB_factor] at hBu₀
      have h1 := (mul_eq_zero.mp hBu₀).resolve_left hCconst
      rcases mul_eq_zero.mp h1 with hth_or_pow | hP0
      · have hth0 : thetaQ q (w u₀ ^ 2) = 0 :=
          (mul_eq_zero.mp hth_or_pow).resolve_left (zpow_ne_zero _ (exp_ne_zero _))
        have hw_sq_exp : w u₀ ^ 2 = cexp (2 * π * I * (2 * u₀)) := by
          dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
        have hth0_exp : thetaQ q (cexp (2 * π * I * (2 * u₀))) = 0 := by rwa [← hw_sq_exp]
        obtain ⟨r, hr2⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hth0_exp
        have hr : w u₀ ^ 2 = q ^ r := hw_sq_exp.trans hr2
        have hP_ne : thetaPairProd q S z u₀ ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ ?_
          rcases mul_eq_zero.mp h0 with h1' | h2'
          · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h1'
            rw [div_eq_iff (hz0 m)] at hl
            have hsq_eq : z m ^ 2 = q ^ (r - 2 * l) := by
              have hql : q ^ (2 * l) = (q ^ l) ^ 2 := by
                rw [mul_comm 2 l, _root_.zpow_mul, zpow_two, sq]
              rw [zpow_sub₀ hq₀, hql]
              field_simp [pow_ne_zero 2 (zpow_ne_zero l hq₀)]
              calc z m ^ 2 * (q ^ l) ^ 2 = (q ^ l * z m) ^ 2 := by ring
                _ = w u₀ ^ 2 := by dsimp only [w]; rw [hl]
                _ = q ^ r := hr
            exact hsq m (r - 2 * l) hsq_eq
          · obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h2'
            have hsq_eq : z m ^ 2 = q ^ (2 * l - r) := by
              have hql : q ^ (2 * l) = (q ^ l) ^ 2 := by
                rw [mul_comm 2 l, _root_.zpow_mul, zpow_two, sq]
              rw [zpow_sub₀ hq₀, hql]
              field_simp [zpow_ne_zero r hq₀]
              calc z m ^ 2 * q ^ r = z m ^ 2 * w u₀ ^ 2 := by rw [hr]
                _ = (cexp (2 * π * I * u₀) * z m) ^ 2 := by dsimp only [w]; ring
                _ = (q ^ l) ^ 2 := by rw [hl]
            exact hsq m (2 * l - r) hsq_eq
        -- Show `A u₀ = 0` by shifting `r = 2 * m` or `r = 2 * m + 1`
        have hAu₀ : A u₀ = 0 := by
          let m : ℤ := r / 2
          have hmod : r % 2 = 0 ∨ r % 2 = 1 := Int.emod_two_eq_zero_or_one r
          rw [← hshift_A u₀ m]
          have hw1_sq : w (u₀ - (m : ℂ) * τ) ^ 2 = q ^ (r % 2) := by
            have hw_shift : w (u₀ - (m : ℂ) * τ) = w u₀ * q ^ (-m) := by
              dsimp only [w]
              rw [sub_eq_add_neg, mul_add, Complex.exp_add,
                show 2 * π * I * -((m : ℂ) * τ) = ((-m : ℤ) : ℂ) * (2 * π * I * τ) by
                  push_cast; ring,
                Complex.exp_int_mul, hqτ]
            rw [hw_shift, mul_pow, hr,
              show (q ^ (-m)) ^ 2 = q ^ ((-m) * 2) by rw [_root_.zpow_mul, zpow_two, sq],
              ← zpow_add₀ hq₀]
            congr 1; omega
          rcases hmod with hev | hodd
          · rw [hev, zpow_zero] at hw1_sq
            have hw1_cases : w (u₀ - (m : ℂ) * τ) = 1 ∨ w (u₀ - (m : ℂ) * τ) = -1 :=
              sq_eq_one_iff.mp hw1_sq
            rcases hw1_cases with hw1 | hw1
            · simp only [A, LHS, hw1]
              refine Matrix.det_eq_zero_of_row_eq_zero k fun j ↦ ?_
              simp [Matrix.of_apply, _root_.zpow_neg, zpow_natCast]
            · simp only [A, LHS, hw1]
              refine Matrix.det_eq_zero_of_row_eq_zero k fun j ↦ ?_
              have hMe : (-1 : ℂ) ^ M = 1 := by
                have hM2 : M = 2 * (n + 1) := by omega
                rw [hM2, pow_mul]; norm_num
              simp only [Matrix.of_apply, Function.update_self, _root_.zpow_neg, zpow_natCast,
                hMe, inv_one, mul_one]
              have hinv_m1 : ((-1 : ℂ) ^ (n - j.1))⁻¹ = (-1 : ℂ) ^ (n - j.1) := by
                rw [← inv_pow, inv_neg, inv_one]
              rw [hinv_m1]; ring
          · rw [hodd, zpow_one] at hw1_sq
            set w₁ : ℂ := w (u₀ - (m : ℂ) * τ)
            have hw₁_ne : w₁ ≠ 0 := exp_ne_zero _
            simp only [A, LHS]
            refine Matrix.det_eq_zero_of_row_eq_zero k fun j ↦ ?_
            simp only [Matrix.of_apply, Function.update_self, _root_.zpow_neg, zpow_natCast]
            have hj : j.1 < n := j.2
            have hw₁M : w₁ ^ M = q ^ (n + 1) := by
              have hM2 : M = 2 * (n + 1) := by omega
              rw [hM2, pow_mul, hw1_sq]
            have harg_a : -q ^ (j.1 + 1) * w₁ ^ M = q ^ M * (-q ^ (n - j.1))⁻¹ := by
              rw [hw₁M]
              apply mul_right_cancel₀ (neg_ne_zero.mpr (pow_ne_zero (n - j.1) hq₀))
              rw [mul_assoc (q ^ M), inv_mul_cancel₀ (neg_ne_zero.mpr (pow_ne_zero (n - j.1) hq₀)),
                mul_one, show (-q ^ (j.1 + 1) * q ^ (n + 1)) * (-q ^ (n - j.1)) =
                  q ^ (j.1 + 1) * q ^ (n + 1) * q ^ (n - j.1) by ring, ← pow_add, ← pow_add]
              exact congrArg (q ^ ·) (by omega)
            have harg_b : -q ^ (j.1 + 1) * (w₁ ^ M)⁻¹ = (-q ^ (n - j.1))⁻¹ := by
              rw [hw₁M, show q ^ (n + 1) = q ^ (j.1 + 1) * q ^ (n - j.1) by
                  rw [← pow_add]; congr 1; omega,
                mul_inv, show -q ^ (j.1 + 1) * ((q ^ (j.1 + 1))⁻¹ * (q ^ (n - j.1))⁻¹) =
                  -(q ^ (j.1 + 1) * (q ^ (j.1 + 1))⁻¹) * (q ^ (n - j.1))⁻¹ by ring,
                mul_inv_cancel₀ (pow_ne_zero (j.1 + 1) hq₀), neg_one_mul, ← neg_inv]
            have hth_a : thetaQ (q ^ M) (-q ^ (j.1 + 1) * w₁ ^ M) =
                thetaQ (q ^ M) (-q ^ (n - j.1)) := by
              have hnz : (-q ^ (n - j.1))⁻¹ ≠ 0 :=
                inv_ne_zero (neg_ne_zero.mpr (pow_ne_zero (n - j.1) hq₀))
              rw [harg_a, thetaQ_def, TauCeti.qTheta_mul_left hqM hqM₀ hnz, ← thetaQ_def,
                thetaQ_inv (q ^ M) (neg_ne_zero.mpr (pow_ne_zero (n - j.1) hq₀))]
              field_simp [pow_ne_zero (n - j.1) hq₀]
            have hth_b : thetaQ (q ^ M) (-q ^ (j.1 + 1) * (w₁ ^ M)⁻¹) =
                (q ^ (n - j.1))⁻¹ * thetaQ (q ^ M) (-q ^ (n - j.1)) := by
              rw [harg_b, thetaQ_inv (q ^ M) (neg_ne_zero.mpr (pow_ne_zero (n - j.1) hq₀))]
              field_simp [pow_ne_zero (n - j.1) hq₀]
            have hw_rel : w₁ ^ (n - j.1) * (q ^ (n - j.1))⁻¹ = (w₁ ^ (n - j.1))⁻¹ := by
              rw [← hw1_sq, ← pow_mul]
              have h2 : 2 * (n - j.1) = (n - j.1) + (n - j.1) := by omega
              rw [h2, pow_add]
              field_simp [pow_ne_zero (n - j.1) hw₁_ne]
            rw [hth_a, hth_b]
            calc (w₁ ^ (n - j.1))⁻¹ * thetaQ (q ^ M) (-q ^ (n - j.1)) -
                  w₁ ^ (n - j.1) * ((q ^ (n - j.1))⁻¹ * thetaQ (q ^ M) (-q ^ (n - j.1)))
              _ = ((w₁ ^ (n - j.1))⁻¹ - w₁ ^ (n - j.1) * (q ^ (n - j.1))⁻¹) *
                    thetaQ (q ^ M) (-q ^ (n - j.1)) := by ring
              _ = 0 := by rw [hw_rel, sub_self, zero_mul]
        -- Simple derivative of `thetaQ q (w u ^ 2)` at `u₀`
        have hd_th : ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun u ↦ thetaQ q (w u ^ 2)) d u₀ := by
          have h2u : HasDerivAt (fun u : ℂ ↦ 2 * u) 2 u₀ := by
            simpa using (hasDerivAt_id u₀).const_mul (2 : ℂ)
          have hth_d := (thetaQ_exp_hasDerivAt_of_eq hq hr2).comp u₀ h2u
          dsimp only [Function.comp_def] at hth_d
          let pre : ℂ → ℂ := fun u ↦
            (-(w u ^ 2 / q ^ r)) ^ (-r) * q ^ (-(r * (r - 1) / 2))
          have hshift_eq : (fun u ↦ thetaQ q (w u ^ 2)) = fun u ↦
              pre u * thetaQ q (cexp (2 * π * I * (2 * u)) / q ^ r) := by
            ext u
            have hw2 : cexp (2 * π * I * (2 * u)) = w u ^ 2 := by
              simp only [w, ← Complex.exp_nat_mul]; congr 1; ring
            have hu_arg : w u ^ 2 = (w u ^ 2 / q ^ r) * q ^ r := by field_simp [zpow_ne_zero r hq₀]
            have h0 : w u ^ 2 / q ^ r ≠ 0 :=
              div_ne_zero (pow_ne_zero 2 (exp_ne_zero _)) (zpow_ne_zero r hq₀)
            dsimp only [pre]
            conv_lhs => rw [hu_arg, thetaQ_shift hq hq₀ h0 r]
            rw [hw2]
          have hd_pre : DifferentiableAt ℂ pre u₀ := by
            dsimp only [pre]
            exact ((by fun_prop : DifferentiableAt ℂ (fun u ↦ -(w u ^ 2 / q ^ r)) u₀).zpow
              (Or.inl (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (exp_ne_zero _))
                (zpow_ne_zero r hq₀))))).mul_const _
          have hd_mul := hd_pre.hasDerivAt.mul hth_d
          have hth_z : thetaQ q (cexp (2 * π * I * (2 * u₀)) / q ^ r) = 0 := by
            rw [hr2, div_self (zpow_ne_zero r hq₀), thetaQ_one]
          rw [hth_z, mul_zero, zero_add] at hd_mul
          refine ⟨_, mul_ne_zero (mul_ne_zero
            (zpow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (exp_ne_zero _))
              (zpow_ne_zero r hq₀))))
            (zpow_ne_zero _ hq₀))
            (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, I_ne_zero]))
              (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq))) two_ne_zero),
            hd_mul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
              dsimp only [Pi.mul_apply]; rw [congrFun hshift_eq u])⟩
        obtain ⟨dth, hdth_ne, hdth⟩ := hd_th
        have hdB : HasDerivAt B
            (Cconst * ((w u₀ ^ (-((n : ℕ) : ℤ)) * dth) * thetaPairProd q S z u₀)) u₀ := by
          rw [hB_factor]
          have hd1 : HasDerivAt (fun u ↦ w u ^ (-((n : ℕ) : ℤ)) * thetaQ q (w u ^ 2))
              (deriv (fun u ↦ w u ^ (-((n : ℕ) : ℤ))) u₀ * thetaQ q (w u₀ ^ 2) +
                w u₀ ^ (-((n : ℕ) : ℤ)) * dth) u₀ :=
            ((Differentiable.zpow (by fun_prop)
              (Or.inl fun _ ↦ exp_ne_zero _) u₀).hasDerivAt).mul hdth
          rw [hth0, mul_zero, zero_add] at hd1
          have hd2 := (hd1.mul (differentiable_thetaPairProd hq S hS_ne u₀).hasDerivAt).const_mul
            Cconst
          have hth_or_pow0 : w u₀ ^ (-((n : ℕ) : ℤ)) * thetaQ q (w u₀ ^ 2) = 0 := by
            rw [hth0, mul_zero]
          rw [hth_or_pow0, zero_mul, add_zero] at hd2
          exact hd2
        refine ⟨hAu₀, _, mul_ne_zero hCconst
          (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) hdth_ne) hP_ne), hdB⟩
      · obtain ⟨⟨m₀, hm₀, r, hor⟩, p', hp', hdP⟩ :=
          thetaPairProd_zero_props hq hq₀ S hS_ne hS_sq hS_rel hP0
        have hm₀_ne : m₀ ≠ k := Finset.ne_of_mem_erase hm₀
        have hA_u0 : A u₀ = 0 := by
          rw [← hshift_A u₀ r]
          rcases hor with hw1 | hw2
          · have hw' : w (u₀ - (r : ℂ) * τ) = z m₀ := by
              dsimp only [w]
              rw [sub_eq_add_neg, mul_add, Complex.exp_add, hw1,
                show 2 * π * I * -((r : ℂ) * τ) = ((-r : ℤ) : ℂ) * (2 * π * I * τ) by
                  push_cast; ring,
                Complex.exp_int_mul, hqτ, _root_.zpow_neg]
              field_simp [zpow_ne_zero r hq₀]
            simp only [A, LHS, hw']
            refine Matrix.det_zero_of_row_eq hm₀_ne.symm (funext fun j ↦ ?_)
            simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hm₀_ne]
          · have hw' : w (u₀ - (r : ℂ) * τ) = (z m₀)⁻¹ := by
              dsimp only [w]
              rw [sub_eq_add_neg, mul_add, Complex.exp_add, hw2,
                show 2 * π * I * -((r : ℂ) * τ) = ((-r : ℤ) : ℂ) * (2 * π * I * τ) by
                  push_cast; ring,
                Complex.exp_int_mul, hqτ, _root_.zpow_neg]
              field_simp [zpow_ne_zero r hq₀]
            simp only [A, LHS, hw']
            let mat := Matrix.of fun i j : Fin n ↦
              (Function.update z k (z m₀)⁻¹ i) ^ (-((n - j.1 : ℕ) : ℤ)) *
                thetaQ (q ^ M) (-q ^ (j.1 + 1) * (Function.update z k (z m₀)⁻¹ i) ^ M) -
              (Function.update z k (z m₀)⁻¹ i) ^ ((n - j.1 : ℕ) : ℤ) *
                thetaQ (q ^ M) (-q ^ (j.1 + 1) * (Function.update z k (z m₀)⁻¹ i) ^ (-(M : ℤ)))
            have hrow_neg (j : Fin n) : mat k j = -mat m₀ j := by
              simp only [mat, Matrix.of_apply, Function.update_self,
                Function.update_of_ne hm₀_ne, _root_.zpow_neg, zpow_natCast, inv_pow, inv_inv]
              ring
            let mat' := mat.updateRow k (mat m₀)
            have hmat_mul : mat = Matrix.of fun i j : Fin n ↦
                (if i = k then (-1 : ℂ) else 1) * mat' i j := by
              ext i j
              by_cases hik : i = k
              · subst hik
                simp only [Matrix.of_apply, ↓reduceIte, mat', Matrix.updateRow_self, neg_one_mul]
                exact hrow_neg j
              · simp only [Matrix.of_apply, mat', hik, ↓reduceIte, one_mul,
                  Matrix.updateRow_ne hik]
            have hzero : mat'.det = 0 :=
              Matrix.det_zero_of_row_eq hm₀_ne.symm (funext fun j ↦ by
                dsimp only [mat']
                rw [Matrix.updateRow_self, Matrix.updateRow_ne hm₀_ne])
            change mat.det = 0
            rw [hmat_mul, Matrix.det_mul_column, hzero, mul_zero]
        have hth_ne : thetaQ q (w u₀ ^ 2) ≠ 0 := by
          intro hth0
          have hw_sq_exp : w u₀ ^ 2 = cexp (2 * π * I * (2 * u₀)) := by
            dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
          have hth0_exp : thetaQ q (cexp (2 * π * I * (2 * u₀))) = 0 := by rwa [← hw_sq_exp]
          obtain ⟨l, hl2⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hth0_exp
          have hl : cexp (2 * π * I * u₀) ^ 2 = q ^ l := hw_sq_exp.trans hl2
          rcases hor with hw1 | hw2
          · rw [hw1, mul_pow] at hl
            have hz_eq : z m₀ ^ 2 = q ^ (l - 2 * r) := by
              have hqr : q ^ (2 * r) = (q ^ r) ^ 2 := by
                rw [mul_comm 2 r, _root_.zpow_mul, zpow_two, sq]
              rw [zpow_sub₀ hq₀, hqr]
              field_simp [pow_ne_zero 2 (zpow_ne_zero r hq₀)]
              linear_combination hl
            exact hsq m₀ (l - 2 * r) hz_eq
          · rw [hw2, mul_pow, inv_pow] at hl
            have hz_eq : z m₀ ^ 2 = q ^ (2 * r - l) := by
              have hqr : q ^ (2 * r) = (q ^ r) ^ 2 := by
                rw [mul_comm 2 r, _root_.zpow_mul, zpow_two, sq]
              rw [zpow_sub₀ hq₀, hqr, ← hl]
              field_simp [pow_ne_zero 2 (zpow_ne_zero r hq₀), pow_ne_zero 2 (hz0 m₀)]
            exact hsq m₀ (2 * r - l) hz_eq
        have hdB : HasDerivAt B
            (Cconst * ((w u₀ ^ (-((n : ℕ) : ℤ)) * thetaQ q (w u₀ ^ 2)) * p')) u₀ := by
          rw [hB_factor]
          have hth_sq : Differentiable ℂ fun u ↦ thetaQ q (w u ^ 2) := by
            have h1 : (fun u ↦ thetaQ q (w u ^ 2)) =
                fun u ↦ thetaQ q (1 * cexp (2 * π * I * (2 * u))) := by
              ext u; simp only [w, one_mul, ← Complex.exp_nat_mul]; congr 2; ring
            rw [h1]
            exact (differentiable_thetaQ_mul_exp hq one_ne_zero).comp (by fun_prop)
          have hdiff1 : Differentiable ℂ (fun u ↦ w u ^ (-((n : ℕ) : ℤ)) * thetaQ q (w u ^ 2)) :=
            (Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)).mul hth_sq
          have hd2 := ((hdiff1 u₀).hasDerivAt.mul hdP).const_mul Cconst
          rw [hP0, mul_zero, zero_add] at hd2
          exact hd2
        refine ⟨hA_u0, _, mul_ne_zero hCconst
          (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) hth_ne) hp'), hdB⟩
    obtain ⟨v, hv⟩ := exists_u_of_ne_zero (hx₀_ne k)
    obtain ⟨u, hu⟩ := exists_u_of_ne_zero (hz0 k)
    have hBv : B v ≠ 0 := by
      intro h0
      have hv_upd : Function.update z k (w v) = Function.update z k (x₀ k) := by
        simp only [w, hv]
      have hBeq : B v = RHS (Function.update z k (x₀ k)) := by simp only [B, hv_upd]
      rw [hBeq] at h0
      obtain ⟨hz'0, hz'div, hz'mul, hz'sq, _, _, _, _⟩ := hupd z k hz
      simp only [RHS, ellipticVandermondeC_def] at h0
      rcases mul_eq_zero.mp h0 with hqp0 | hWC0
      · exact pow_ne_zero _ (div_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqM hqM)) hqp0
      · rcases mul_eq_zero.mp hWC0 with hth0 | h2
        · obtain ⟨i, _, hthi⟩ := Finset.prod_eq_zero_iff.mp hth0
          rcases mul_eq_zero.mp hthi with hinv0 | hth0'
          · exact inv_ne_zero (hz'0 i) hinv0
          · exact TauCeti.qTheta_ne_zero hq (hz'sq i) hth0'
        · obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp h2
          obtain ⟨j, hj, hfac0⟩ := Finset.prod_eq_zero_iff.mp hi0
          rcases mul_eq_zero.mp hfac0 with h12 | hmul0
          · rcases mul_eq_zero.mp h12 with hinv0 | hdiv0
            · exact inv_ne_zero (hz'0 i) hinv0
            · exact TauCeti.qTheta_ne_zero hq
                (hz'div i j (ne_of_lt (Finset.mem_Ioi.mp hj))) hdiv0
          · exact TauCeti.qTheta_ne_zero hq
              (hz'mul i j (ne_of_lt (Finset.mem_Ioi.mp hj))) hmul0
    by_cases hBu : B u = 0
    · obtain ⟨hAu, _, _, _⟩ := hB_zeros u hBu
      have hu_upd : Function.update z k (w u) = z := by simp [w, hu]
      rw [show LHS z = A u by simp [A, hu_upd], show RHS z = B u by simp [B, hu_upd], hAu, hBu]
    · have hq_uv := elliptic_quotient_eq_const hτ hA_diff hB_diff hM_diff hM_ne
        hA1 hB1 hAτ hBτ hB_zeros hBu hBv
      have hv_upd : Function.update z k (w v) = Function.update z k (x₀ k) := by
        simp only [w, hv]
      have hu_upd : Function.update z k (w u) = z := by simp [w, hu]
      have hAv : A v = B v := by simp only [A, B, hv_upd]; exact hbase_z
      rw [hAv, div_self hBv, div_eq_one_iff_eq hBu] at hq_uv
      simpa only [A, B, hu_upd] using hq_uv
  -- Step 3: Coordinate-by-coordinate induction + generic density
  have hgen_all : ∀ y : Fin n → ℂ, GenC y → LHS y = RHS y :=
    eq_of_eq_at_base_elliptic hx₀_gen hbase hupd hstep
  let dom : Set (Fin n → ℂ) := {y | ∀ i, y i ≠ 0}
  have hdom : ∀ {y : Fin n → ℂ}, y ∈ dom → ∀ i, y i ≠ 0 := fun hy i ↦ hy i
  have hLHS_cont : ContinuousOn (fun y : Fin n → ℂ ↦ LHS y) dom := by
    refine continuousOn_det_of_entries (s := dom) fun i j ↦ ?_
    refine (((continuous_apply i).continuousOn.zpow₀ _ fun y hy ↦ Or.inl (hdom hy i)).mul
      (continuousOn_thetaQ_comp hqM
        (continuousOn_const.mul ((continuous_apply i).continuousOn.pow M))
        fun y hy ↦ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq₀))
          (pow_ne_zero _ (hdom hy i)))).sub
      (((continuous_apply i).continuousOn.zpow₀ _ fun y hy ↦ Or.inl (hdom hy i)).mul
      (continuousOn_thetaQ_comp hqM
        (continuousOn_const.mul ((continuous_apply i).continuousOn.zpow₀ _
          fun y hy ↦ Or.inl (hdom hy i)))
        fun y hy ↦ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq₀))
          (zpow_ne_zero _ (hdom hy i))))
  have hRHS_cont : ContinuousOn (fun y : Fin n → ℂ ↦ RHS y) dom := by
    dsimp only [RHS, ellipticVandermondeC_def]
    refine continuousOn_const.mul ?_
    refine (continuousOn_finset_prod_complex (t := dom) Finset.univ _ fun i _ ↦
      ((continuous_apply i).continuousOn.inv₀ fun y hy ↦ hdom hy i).mul
        (continuousOn_thetaQ_comp hq ((continuous_apply i).continuousOn.pow 2)
          fun y hy ↦ pow_ne_zero 2 (hdom hy i))).mul
      (continuousOn_finset_prod_complex (t := dom) Finset.univ _ fun i _ ↦
        continuousOn_finset_prod_complex (t := dom) (Finset.Ioi i) _ fun j _ ↦ ?_)
    exact (((continuous_apply i).continuousOn.inv₀ fun y hy ↦ hdom hy i).mul
      (continuousOn_thetaQ_comp hq
        ((continuous_apply i).continuousOn.div (continuous_apply j).continuousOn
          fun y hy ↦ hdom hy j)
        fun y hy ↦ div_ne_zero (hdom hy i) (hdom hy j))).mul
      (continuousOn_thetaQ_comp hq
        ((continuous_apply i).continuousOn.mul (continuous_apply j).continuousOn)
        fun y hy ↦ mul_ne_zero (hdom hy i) (hdom hy j))
  refine eq_of_eqOn_generic_ne_zero
    ((Set.countable_range x₀).union (Set.countable_range fun m ↦ (x₀ m)⁻¹)) hLHS_cont hRHS_cont
    (fun y hy0 hdiv hmul hsq hpow hcmul _ ↦ hgen_all y ⟨hy0, hdiv, hmul, hsq, hpow,
      fun i m _ r hr ↦ hcmul i (x₀ m) (Or.inl (Set.mem_range_self m)) r hr,
      fun i m _ r hr ↦ hcmul i (x₀ m)⁻¹ (Or.inr (Set.mem_range_self m)) r hr,
      fun i m _ h ↦ hcmul i (x₀ m) (Or.inl (Set.mem_range_self m)) 0 (by simpa using h)⟩) hx

end Papers.arxiv_2603_12438
