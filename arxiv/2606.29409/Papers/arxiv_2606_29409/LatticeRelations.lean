module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29409.DualityIntegral

/-!
# Star-Triangle, Pentagon, and Standing Non-Vacuity Results

Derives the Section 3 spectral-parameter duality identity, the Section 3 star-triangle relation,
and the Section 4 pentagon relation from the $\mathbb{RP}^2 \times \mathbb{S}^1$ beta integral
(`mainIntegral`) and superconformal index equality (`theoryAIndex_eq_theoryBIndex`), together with
concrete non-degenerate non-vacuity witnesses for all headline theorems.

## Main declarations

* `Papers.arxiv_2606_29409.parametrized_duality_identity`: spectral-parameter form of the
  $\mathcal{I}_A = \mathcal{I}_B$ identity under $a_i = x_i^{-1} \alpha_i^{-1}$ and
  $b_i = x_i \alpha_i^{-1}$.
* `Papers.arxiv_2606_29409.starTriangleRelation`: Section 3 star-triangle relation in terms of
  `boltzmannWeight` and `spinNormFactor`.
* `Papers.arxiv_2606_29409.pentagonRelation`: Section 4 pentagon relation in terms of
  `pentagonB`.
* `Papers.arxiv_2606_29409.mainIntegral_hypotheses_nonvacuous`,
  `Papers.arxiv_2606_29409.genGasperIntegral_hypotheses_nonvacuous`,
  `Papers.arxiv_2606_29409.starTriangleRelation_hypotheses_nonvacuous`,
  `Papers.arxiv_2606_29409.pentagonRelation_hypotheses_nonvacuous`: concrete non-degenerate
  witnesses inhabiting all standing hypotheses on `circleCycle 0 1`.

## Source correspondence

Corresponds to Sections 3–4 of `main.tex` (`arXiv:2606.29409v1`):

* Section 3 parametrization and identity (L216–249): `parametrized_duality_identity`.
* Section 3 star-triangle relation (L274–288): `starTriangleRelation`.
* Section 4 pentagon relation (L309–311): `pentagonRelation`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Metric Set TauCeti TauCeti.Contour

private lemma spectral_balancing {q : ℂ} {x α : Fin 3 → ℂ}
    (hx : ∀ i, x i ≠ 0) (hα : ∀ i, α i ≠ 0)
    (hbal : ∏ i : Fin 3, (α i)⁻¹ ^ 2 = q) :
    ∏ i : Fin 3, ((x i)⁻¹ * (α i)⁻¹) * (x i * (α i)⁻¹) = q := by
  rw [← hbal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  field_simp [hx i, hα i]

private lemma spectral_integrand_eq {q : ℂ} {x α : Fin 3 → ℂ}
    (hx : ∀ i, x i ≠ 0) (hα : ∀ i, α i ≠ 0) (z : ℂ) :
    mainIntegrand q (fun i ↦ (x i)⁻¹ * (α i)⁻¹) (fun i ↦ x i * (α i)⁻¹) z =
      ∑ m ∈ Finset.range 2, q ^ m *
        (boltzmannWeight (α 0) (x 0) z q m *
         boltzmannWeight (α 1) (x 1) z q m *
         boltzmannWeight (α 2) (x 2) z q m) := by
  rw [mainIntegrand_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have hfac : ∀ i : Fin 3,
      (qPochhammerInf (z⁻¹ * q ^ (m + 1) * ((x i)⁻¹ * (α i)⁻¹)⁻¹) (q ^ 2) *
          qPochhammerInf (z * q ^ (m + 1) * (x i * (α i)⁻¹)⁻¹) (q ^ 2)) /
        (qPochhammerInf (z * q ^ m * ((x i)⁻¹ * (α i)⁻¹)) (q ^ 2) *
          qPochhammerInf (z⁻¹ * q ^ m * (x i * (α i)⁻¹)) (q ^ 2)) =
      boltzmannWeight (α i) (x i) z q m := fun i ↦ by
    rw [boltzmannWeight_def]
    have ha_inv : ((x i)⁻¹ * (α i)⁻¹)⁻¹ = x i * α i := by field_simp [hx i, hα i]
    have hb_inv : (x i * (α i)⁻¹)⁻¹ = (x i)⁻¹ * α i := by field_simp [hx i, hα i]
    rw [ha_inv, hb_inv]
    simp only [mul_assoc]
  rw [Fin.prod_univ_three, hfac 0, hfac 1, hfac 2]

private lemma spectral_mainRHS_eq {q : ℂ} {x α : Fin 3 → ℂ}
    (hx : ∀ i, x i ≠ 0) (hα : ∀ i, α i ≠ 0) :
    mainRHS q (fun i ↦ (x i)⁻¹ * (α i)⁻¹) (fun i ↦ x i * (α i)⁻¹) =
      ∏ i : Fin 3, ∏ j : Fin 3,
        qPochhammerInf (q * x i * (x j)⁻¹ * α i * α j) (q ^ 2) /
          qPochhammerInf (x j * (x i)⁻¹ * (α i)⁻¹ * (α j)⁻¹) (q ^ 2) := by
  rw [mainRHS_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have ha_inv : ((x i)⁻¹ * (α i)⁻¹)⁻¹ = x i * α i := by field_simp [hx i, hα i]
  have hb_inv : (x j * (α j)⁻¹)⁻¹ = (x j)⁻¹ * α j := by field_simp [hx j, hα j]
  rw [ha_inv, hb_inv]
  have h1 : q * (x i * α i) * ((x j)⁻¹ * α j) = q * x i * (x j)⁻¹ * α i * α j := by ring
  have h2 : (x i)⁻¹ * (α i)⁻¹ * (x j * (α j)⁻¹) = x j * (x i)⁻¹ * (α i)⁻¹ * (α j)⁻¹ := by ring
  rw [h1, h2]

/-- Spectral-parameter form of the $\mathcal{I}_A = \mathcal{I}_B$ superconformal index equality
(`main.tex:216–249`) under $a_i = x_i^{-1} \alpha_i^{-1}$ and $b_i = x_i \alpha_i^{-1}$. -/
theorem parametrized_duality_identity {q : ℂ} {x α : Fin 3 → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hx : ∀ i, x i ≠ 0) (hα : ∀ i, α i ≠ 0)
    (hbal : ∏ i : Fin 3, (α i)⁻¹ ^ 2 = q)
    (hsep : SeparatesPoles q (fun i ↦ (x i)⁻¹ * (α i)⁻¹) (fun i ↦ x i * (α i)⁻¹) C) :
    (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) * q ^ ((1 : ℂ) / 8) *
        contourIntegral C (fun z ↦ ∑ m ∈ Finset.range 2,
          q ^ (-(1 : ℂ) / 2 + (m : ℂ)) * ∏ i : Fin 3,
            (qPochhammerInf (z⁻¹ * q ^ (m + 1) * x i * α i) (q ^ 2) *
                qPochhammerInf (z * q ^ (m + 1) * (x i)⁻¹ * α i) (q ^ 2)) /
              (qPochhammerInf (z * q ^ m * (x i)⁻¹ * (α i)⁻¹) (q ^ 2) *
                qPochhammerInf (z⁻¹ * q ^ m * x i * (α i)⁻¹) (q ^ 2))) =
      q ^ (-(3 : ℂ) / 8) * ∏ i : Fin 3, ∏ j : Fin 3,
        qPochhammerInf (q * x i * (x j)⁻¹ * α i * α j) (q ^ 2) /
          qPochhammerInf (x j * (x i)⁻¹ * (α i)⁻¹ * (α j)⁻¹) (q ^ 2) := by
  have hid := theoryAIndex_eq_theoryBIndex hq0 hq1 (spectral_balancing hx hα hbal) hsep
  rw [theoryAIndex_def, theoryBIndex_def, spectral_mainRHS_eq hx hα] at hid
  have hlhs : (contourIntegral C fun z ↦ ∑ m ∈ Finset.range 2,
        q ^ (-(1 : ℂ) / 2 + (m : ℂ)) * ∏ i : Fin 3,
          (qPochhammerInf (z⁻¹ * q ^ (m + 1) * ((x i)⁻¹ * (α i)⁻¹)⁻¹) (q ^ 2) *
              qPochhammerInf (z * q ^ (m + 1) * (x i * (α i)⁻¹)⁻¹) (q ^ 2)) /
            (qPochhammerInf (z * q ^ m * ((x i)⁻¹ * (α i)⁻¹)) (q ^ 2) *
              qPochhammerInf (z⁻¹ * q ^ m * (x i * (α i)⁻¹)) (q ^ 2))) =
      contourIntegral C (fun z ↦ ∑ m ∈ Finset.range 2,
        q ^ (-(1 : ℂ) / 2 + (m : ℂ)) * ∏ i : Fin 3,
          (qPochhammerInf (z⁻¹ * q ^ (m + 1) * x i * α i) (q ^ 2) *
              qPochhammerInf (z * q ^ (m + 1) * (x i)⁻¹ * α i) (q ^ 2)) /
            (qPochhammerInf (z * q ^ m * (x i)⁻¹ * (α i)⁻¹) (q ^ 2) *
              qPochhammerInf (z⁻¹ * q ^ m * x i * (α i)⁻¹) (q ^ 2))) := by
    refine contourIntegral_congr fun z _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have ha_inv : ((x i)⁻¹ * (α i)⁻¹)⁻¹ = x i * α i := by field_simp [hx i, hα i]
    have hb_inv : (x i * (α i)⁻¹)⁻¹ = (x i)⁻¹ * α i := by field_simp [hx i, hα i]
    rw [ha_inv, hb_inv]
    simp only [mul_assoc]
  rwa [hlhs] at hid

private lemma spectral_pair_eq_boltzmannWeight (q : ℂ) (x α : Fin 3 → ℂ) (i j : Fin 3) :
    (qPochhammerInf (q * x i * (x j)⁻¹ * α i * α j) (q ^ 2) /
        qPochhammerInf (x j * (x i)⁻¹ * (α i)⁻¹ * (α j)⁻¹) (q ^ 2)) *
      (qPochhammerInf (q * x j * (x i)⁻¹ * α j * α i) (q ^ 2) /
        qPochhammerInf (x i * (x j)⁻¹ * (α j)⁻¹ * (α i)⁻¹) (q ^ 2)) =
      boltzmannWeight (α i * α j) (x i) (x j) q 0 := by
  rw [boltzmannWeight_def, div_mul_div_comm]
  simp only [zero_add, pow_one, pow_zero, mul_inv_rev]
  have hn1 : q * x i * (x j)⁻¹ * α i * α j = (x j)⁻¹ * q * x i * (α i * α j) := by ring
  have hn2 : q * x j * (x i)⁻¹ * α j * α i = x j * q * (x i)⁻¹ * (α i * α j) := by ring
  have hd1 : x j * (x i)⁻¹ * (α i)⁻¹ * (α j)⁻¹ = x j * 1 * (x i)⁻¹ * ((α j)⁻¹ * (α i)⁻¹) := by
    ring
  have hd2 : x i * (x j)⁻¹ * (α j)⁻¹ * (α i)⁻¹ =
      (x j)⁻¹ * 1 * x i * ((α j)⁻¹ * (α i)⁻¹) := by
    ring
  rw [hn1, hn2, hd1, hd2]

/-- Section 3 star-triangle relation (`main.tex:274–288`) for the two-dimensional lattice model
with continuous spins $x_i \in \mathbb{C}^\times$ and discrete spins $m \in \{0, 1\}$. -/
theorem starTriangleRelation {q : ℂ} {x α : Fin 3 → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hx : ∀ i, x i ≠ 0) (hα : ∀ i, α i ≠ 0)
    (hbal : ∏ i : Fin 3, (α i)⁻¹ ^ 2 = q)
    (hsep : SeparatesPoles q (fun i ↦ (x i)⁻¹ * (α i)⁻¹) (fun i ↦ x i * (α i)⁻¹) C) :
    (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        contourIntegral C (fun z ↦ ∑ m ∈ Finset.range 2, q ^ m *
          (boltzmannWeight (α 0) (x 0) z q m *
           boltzmannWeight (α 1) (x 1) z q m *
           boltzmannWeight (α 2) (x 2) z q m)) =
      spinNormFactor q α *
        boltzmannWeight (α 0 * α 1) (x 0) (x 1) q 0 *
        boltzmannWeight (α 2 * α 1) (x 2) (x 1) q 0 *
        boltzmannWeight (α 0 * α 2) (x 0) (x 2) q 0 := by
  have hmain := mainIntegral hq0 hq1 (spectral_balancing hx hα hbal) hsep
  rw [mainLHS_def, spectral_mainRHS_eq hx hα] at hmain
  have hlhs : contourIntegral C (mainIntegrand q (fun i ↦ (x i)⁻¹ * (α i)⁻¹)
        (fun i ↦ x i * (α i)⁻¹)) =
      contourIntegral C (fun z ↦ ∑ m ∈ Finset.range 2, q ^ m *
        (boltzmannWeight (α 0) (x 0) z q m *
         boltzmannWeight (α 1) (x 1) z q m *
         boltzmannWeight (α 2) (x 2) z q m)) :=
    contourIntegral_congr fun z _ ↦ spectral_integrand_eq hx hα z
  rw [hlhs] at hmain
  refine hmain.trans ?_
  let P : Fin 3 → Fin 3 → ℂ := fun i j ↦
    qPochhammerInf (q * x i * (x j)⁻¹ * α i * α j) (q ^ 2) /
      qPochhammerInf (x j * (x i)⁻¹ * (α i)⁻¹ * (α j)⁻¹) (q ^ 2)
  have hdiag : ∀ i : Fin 3,
      P i i = qPochhammerInf (q * α i ^ 2) (q ^ 2) / qPochhammerInf ((α i)⁻¹ ^ 2) (q ^ 2) :=
      fun i ↦ by
    dsimp [P]
    have hnum : q * x i * (x i)⁻¹ * α i * α i = q * α i ^ 2 := by
      field_simp [hx i]
    have hden : x i * (x i)⁻¹ * (α i)⁻¹ * (α i)⁻¹ = (α i)⁻¹ ^ 2 := by
      field_simp [hx i]
    rw [hnum, hden]
  have hR : P 0 0 * P 1 1 * P 2 2 = spinNormFactor q α := by
    rw [spinNormFactor_def, Fin.prod_univ_three, hdiag 0, hdiag 1, hdiag 2]
  have h01 := spectral_pair_eq_boltzmannWeight q x α 0 1
  have h21 := spectral_pair_eq_boltzmannWeight q x α 2 1
  have h02 := spectral_pair_eq_boltzmannWeight q x α 0 2
  change (∏ i : Fin 3, ∏ j : Fin 3, P i j) = _
  simp_rw [Fin.prod_univ_three]
  calc (P 0 0 * P 0 1 * P 0 2) * (P 1 0 * P 1 1 * P 1 2) * (P 2 0 * P 2 1 * P 2 2)
      = (P 0 0 * P 1 1 * P 2 2) * (P 0 1 * P 1 0) * (P 2 1 * P 1 2) * (P 0 2 * P 2 0) := by ring
    _ = spinNormFactor q α *
          boltzmannWeight (α 0 * α 1) (x 0) (x 1) q 0 *
          boltzmannWeight (α 2 * α 1) (x 2) (x 1) q 0 *
          boltzmannWeight (α 0 * α 2) (x 0) (x 2) q 0 := by rw [hR, h01, h21, h02]

/-- Section 4 integral pentagon relation (`main.tex:309–311`) in terms of `pentagonB`. -/
theorem pentagonRelation {q : ℂ} {a b : Fin 3 → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (hsep : SeparatesPoles q a b C) :
    (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        contourIntegral C (fun z ↦ ∑ m ∈ Finset.range 2, q ^ m *
          (pentagonB (z * a 0) (z * a 1) (z * a 2) m q *
           pentagonB (z⁻¹ * b 0) (z⁻¹ * b 1) (z⁻¹ * b 2) m q)) =
      pentagonB (a 0 * b 0) (a 0 * b 1) (a 0 * b 2) 0 q *
        pentagonB (a 1 * b 0) (a 1 * b 1) (a 1 * b 2) 0 q *
        pentagonB (a 2 * b 0) (a 2 * b 1) (a 2 * b 2) 0 q := by
  have hmain := mainIntegral hq0 hq1 hbal hsep
  rw [mainLHS_def, mainRHS_def] at hmain
  have hlhs : contourIntegral C (mainIntegrand q a b) =
      contourIntegral C (fun z ↦ ∑ m ∈ Finset.range 2, q ^ m *
        (pentagonB (z * a 0) (z * a 1) (z * a 2) m q *
         pentagonB (z⁻¹ * b 0) (z⁻¹ * b 1) (z⁻¹ * b 2) m q)) := by
    refine contourIntegral_congr fun z _ ↦ ?_
    rw [mainIntegrand_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [Fin.prod_univ_three, pentagonB_def, pentagonB_def,
      div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    simp only [mul_inv_rev, inv_inv]
    have ha' : ∀ i : Fin 3,
        z⁻¹ * q ^ (m + 1) * (a i)⁻¹ = q ^ (m + 1) * ((a i)⁻¹ * z⁻¹) ∧
        z * q ^ m * a i = q ^ m * (z * a i) := fun i ↦ ⟨by ring, by ring⟩
    have hb' : ∀ i : Fin 3,
        z * q ^ (m + 1) * (b i)⁻¹ = q ^ (m + 1) * ((b i)⁻¹ * z) ∧
        z⁻¹ * q ^ m * b i = q ^ m * (z⁻¹ * b i) := fun i ↦ ⟨by ring, by ring⟩
    simp only [(ha' 0).1, (ha' 1).1, (ha' 2).1, (ha' 0).2, (ha' 1).2, (ha' 2).2,
      (hb' 0).1, (hb' 1).1, (hb' 2).1, (hb' 0).2, (hb' 1).2, (hb' 2).2]
    ring
  have hrhs : (∏ i : Fin 3, ∏ j : Fin 3,
        qPochhammerInf (q * (a i)⁻¹ * (b j)⁻¹) (q ^ 2) / qPochhammerInf (a i * b j) (q ^ 2)) =
      pentagonB (a 0 * b 0) (a 0 * b 1) (a 0 * b 2) 0 q *
        pentagonB (a 1 * b 0) (a 1 * b 1) (a 1 * b 2) 0 q *
        pentagonB (a 2 * b 0) (a 2 * b 1) (a 2 * b 2) 0 q := by
    rw [Fin.prod_univ_three]
    have hrow : ∀ i : Fin 3,
        (∏ j : Fin 3, qPochhammerInf (q * (a i)⁻¹ * (b j)⁻¹) (q ^ 2) /
          qPochhammerInf (a i * b j) (q ^ 2)) =
        pentagonB (a i * b 0) (a i * b 1) (a i * b 2) 0 q := fun i ↦ by
      rw [Fin.prod_univ_three, pentagonB_def, div_mul_div_comm, div_mul_div_comm]
      simp only [zero_add, pow_one, pow_zero, one_mul, mul_inv_rev]
      have harg : ∀ j : Fin 3, q * (a i)⁻¹ * (b j)⁻¹ = q * ((b j)⁻¹ * (a i)⁻¹) := fun j ↦ by
        ring
      rw [harg 0, harg 1, harg 2]
    rw [hrow 0, hrow 1, hrow 2]
  rw [hlhs, hrhs] at hmain
  exact hmain

/-! ### Standing non-vacuity witnesses -/

private lemma ne_zpow_of_norm_bounds {w r : ℂ} (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1)
    (hw0 : ‖r‖ < ‖w‖) (hw1 : ‖w‖ ≠ 1) (hw2 : ‖w‖ < ‖r‖⁻¹) (k : ℤ) : w ≠ r ^ k := by
  intro h
  have hn := congrArg norm h
  rw [norm_zpow] at hn
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hle : ‖r‖⁻¹ ≤ ‖r‖ ^ k := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega)
    linarith
  · exact hw1 (by simpa using hn)
  · have hle : ‖r‖ ^ k ≤ ‖r‖ := by
      simpa only [zpow_one] using zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega : (1 : ℤ) ≤ k)
    linarith

private lemma fin3_injective {f : Fin 3 → ℂ}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma witness_main_hypotheses :
    let q : ℂ := 1 / 30030
    let a : Fin 3 → ℂ := ![1 / 2, 1 / 3, 1 / 5]
    let b : Fin 3 → ℂ := ![1 / 7, 1 / 11, 1 / 13]
    q ≠ 0 ∧ ‖q‖ < 1 ∧ (∏ i : Fin 3, a i * b i = q) ∧ SeparatesPoles q a b (circleCycle 0 1) ∧
      (∀ i, a i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧
      (∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k) ∧
      Function.Injective a ∧ Function.Injective b := by
  intro q a b
  have hq0 : q ≠ 0 := by dsimp [q]; norm_num
  have hqnorm : ‖q‖ = 1 / 30030 := by dsimp [q]; norm_num
  have hq1 : ‖q‖ < 1 := by rw [hqnorm]; norm_num
  have ha0 : ∀ i, a i ≠ 0 := fun i ↦ by dsimp [a]; fin_cases i <;> norm_num
  have hb0 : ∀ i, b i ≠ 0 := fun i ↦ by dsimp [b]; fin_cases i <;> norm_num
  have hbal : ∏ i : Fin 3, a i * b i = q := by
    rw [Fin.prod_univ_three]
    dsimp [a, b, q]
    norm_num
  have hsep : SeparatesPoles q a b (circleCycle 0 1) :=
    separatesPoles_circleCycle_one hq0 hq1
      (fun i ↦ ⟨ha0 i, by dsimp [a]; fin_cases i <;> norm_num⟩)
      (fun j ↦ by dsimp [b]; fin_cases j <;> norm_num)
  have ha01 : ∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k := fun k ↦
    ne_zpow_of_norm_bounds (by rw [hqnorm]; norm_num) hq1
      (by rw [hqnorm]; dsimp [a]; norm_num) (by dsimp [a]; norm_num)
      (by rw [hqnorm]; dsimp [a]; norm_num) k
  have hainj : Function.Injective a := fin3_injective (by dsimp [a]; norm_num)
    (by dsimp [a]; norm_num) (by dsimp [a]; norm_num)
  have hbinj : Function.Injective b := fin3_injective (by dsimp [b]; norm_num)
    (by dsimp [b]; norm_num) (by dsimp [b]; norm_num)
  exact ⟨hq0, hq1, hbal, hsep, ha0, hb0, ha01, hainj, hbinj⟩

/-- Non-vacuity witness for `mainIntegral`: concrete distinct parameters `a`, `b` and nome
`q = 1 / 30030` satisfying all standing hypotheses on `circleCycle 0 1`. -/
theorem mainIntegral_hypotheses_nonvacuous :
    ∃ (q : ℂ) (a b : Fin 3 → ℂ) (C : TauCeti.Contour.Cycle),
      q ≠ 0 ∧ ‖q‖ < 1 ∧ (∏ i : Fin 3, a i * b i = q) ∧ SeparatesPoles q a b C ∧
        Function.Injective a ∧ Function.Injective b := by
  obtain ⟨hq0, hq1, hbal, hsep, _, _, _, hainj, hbinj⟩ := witness_main_hypotheses
  exact ⟨1 / 30030, ![1 / 2, 1 / 3, 1 / 5], ![1 / 7, 1 / 11, 1 / 13], circleCycle 0 1,
    hq0, hq1, hbal, hsep, hainj, hbinj⟩

/-- Non-vacuity witness for `genGasperIntegral`: concrete distinct parameters `a`, `b`, nome
`q = 1 / 30030`, and the non-vanishing quasi-periodic theta function `dualityThetaFn q a b` on
`circleCycle 0 1`. -/
theorem genGasperIntegral_hypotheses_nonvacuous :
    ∃ (q : ℂ) (a b : Fin 3 → ℂ) (f : ℂ → ℂ) (C : TauCeti.Contour.Cycle),
      q ≠ 0 ∧ ‖q‖ < 1 ∧ (∏ i : Fin 3, a i * b i = q) ∧
        (∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k) ∧ SeparatesPoles q a b C ∧
        AnalyticOnNhd ℂ f {0}ᶜ ∧ IsQuasiPeriodic q b f ∧
        f (a 0)⁻¹ ≠ 0 ∧ Function.Injective a ∧ Function.Injective b := by
  let q : ℂ := 1 / 30030
  let a : Fin 3 → ℂ := ![1 / 2, 1 / 3, 1 / 5]
  let b : Fin 3 → ℂ := ![1 / 7, 1 / 11, 1 / 13]
  obtain ⟨hq0, hq1, hbal, hsep, ha0, hb0, ha01, hainj, hbinj⟩ := witness_main_hypotheses
  have hq2norm : ‖q ^ 2‖ = 1 / 901800900 := by rw [norm_pow]; dsimp [q]; norm_num
  have hq2lt1 : ‖q ^ 2‖ < 1 := by rw [hq2norm]; norm_num
  have hq2pos : 0 < ‖q ^ 2‖ := by rw [hq2norm]; norm_num
  have hfz : dualityThetaFn q a b (a 0)⁻¹ ≠ 0 := by
    rw [dualityThetaFn_def]
    have hzero : (∏ i : Fin 3, qTheta (q ^ 2) ((a 0)⁻¹ * a i) *
        qTheta (q ^ 2) (b i * ((a 0)⁻¹)⁻¹)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      rw [inv_mul_cancel₀ (ha0 0), TauCeti.qTheta_one, zero_mul]
    rw [hzero, mul_zero, add_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero ?_ ?_
    · refine TauCeti.qTheta_ne_zero hq2lt1 fun k ↦
        ne_zpow_of_norm_bounds hq2pos hq2lt1 ?_ ?_ ?_ k <;>
        (try rw [hq2norm]) <;>
        (dsimp [q, a]; fin_cases i <;> norm_num)
    · refine TauCeti.qTheta_ne_zero hq2lt1 fun k ↦
        ne_zpow_of_norm_bounds hq2pos hq2lt1 ?_ ?_ ?_ k <;>
        (try rw [hq2norm]) <;>
        (dsimp [q, a, b]; rw [inv_inv]; fin_cases i <;> norm_num)
  exact ⟨q, a, b, dualityThetaFn q a b, circleCycle 0 1,
    hq0, hq1, hbal, ha01, hsep,
    dualityThetaFn_analyticOnNhd hq1 a b,
    dualityThetaFn_isQuasiPeriodic hq0 hq1 ha0 hb0 hbal,
    hfz, hainj, hbinj⟩

/-- Non-vacuity witness for `starTriangleRelation` and `parametrized_duality_identity`: concrete
distinct parameters `x`, `α` and nome `q = 1 / 11025` satisfying all standing hypotheses on
`circleCycle 0 1`. -/
theorem starTriangleRelation_hypotheses_nonvacuous :
    ∃ (q : ℂ) (x α : Fin 3 → ℂ) (C : TauCeti.Contour.Cycle),
      q ≠ 0 ∧ ‖q‖ < 1 ∧ (∀ i, x i ≠ 0) ∧ (∀ i, α i ≠ 0) ∧
        (∏ i : Fin 3, (α i)⁻¹ ^ 2 = q) ∧
        SeparatesPoles q (fun i ↦ (x i)⁻¹ * (α i)⁻¹) (fun i ↦ x i * (α i)⁻¹) C ∧
        Function.Injective x ∧ Function.Injective α := by
  let q : ℂ := 1 / 11025
  let x : Fin 3 → ℂ := ![2, 1 / 2, 3 / 2]
  let α : Fin 3 → ℂ := ![3, 5, 7]
  have hq0 : q ≠ 0 := by dsimp [q]; norm_num
  have hq1 : ‖q‖ < 1 := by dsimp [q]; norm_num
  have hx : ∀ i, x i ≠ 0 := fun i ↦ by dsimp [x]; fin_cases i <;> norm_num
  have hα : ∀ i, α i ≠ 0 := fun i ↦ by dsimp [α]; fin_cases i <;> norm_num
  have hbal : ∏ i : Fin 3, (α i)⁻¹ ^ 2 = q := by
    rw [Fin.prod_univ_three]
    dsimp [α, q]
    norm_num
  have hsep : SeparatesPoles q (fun i ↦ (x i)⁻¹ * (α i)⁻¹) (fun i ↦ x i * (α i)⁻¹)
      (circleCycle 0 1) :=
    separatesPoles_circleCycle_one hq0 hq1
      (fun i ↦ ⟨mul_ne_zero (inv_ne_zero (hx i)) (inv_ne_zero (hα i)), by
        dsimp [x, α]; fin_cases i <;> norm_num⟩)
      (fun j ↦ by dsimp [x, α]; fin_cases j <;> norm_num)
  have hxinj : Function.Injective x := fin3_injective (by dsimp [x]; norm_num)
    (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
  have hαinj : Function.Injective α := fin3_injective (by dsimp [α]; norm_num)
    (by dsimp [α]; norm_num) (by dsimp [α]; norm_num)
  exact ⟨q, x, α, circleCycle 0 1, hq0, hq1, hx, hα, hbal, hsep, hxinj, hαinj⟩

/-- Non-vacuity witness for `pentagonRelation`: concrete distinct parameters `a`, `b` and nome
`q = 1 / 30030` satisfying all standing hypotheses on `circleCycle 0 1`. -/
theorem pentagonRelation_hypotheses_nonvacuous :
    ∃ (q : ℂ) (a b : Fin 3 → ℂ) (C : TauCeti.Contour.Cycle),
      q ≠ 0 ∧ ‖q‖ < 1 ∧ (∏ i : Fin 3, a i * b i = q) ∧ SeparatesPoles q a b C ∧
        Function.Injective a ∧ Function.Injective b := by
  obtain ⟨hq0, hq1, hbal, hsep, _, _, _, hainj, hbinj⟩ := witness_main_hypotheses
  exact ⟨1 / 30030, ![1 / 2, 1 / 3, 1 / 5], ![1 / 7, 1 / 11, 1 / 13], circleCycle 0 1,
    hq0, hq1, hbal, hsep, hainj, hbinj⟩

end Papers.arxiv_2606_29409
