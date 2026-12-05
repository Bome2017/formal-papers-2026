module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24691.Defs
public import Papers.arxiv_2607_24691.DelsarteBochner
public import Papers.arxiv_2607_24691.VerifySOS
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Set.Finite.Basic

/-!
# Verification of `(H6)` and Proof of Kuperberg's Six-Cylinder Theorem

Assembles the kernel-verified pure-integer sum-of-squares identity from `VerifySOS` and
`VerifyPolyP` to prove hypothesis `(H6)` (`G(q) ≥ 0` on the safe-zone cone `K`), and combines
`(H1)`–`(H6)` with Theorem `thm:polyform` (`polyform_ncard_le_six`) to prove Theorem `thm:main`
(at most six pairwise non-overlapping infinite unit cylinders can simultaneously touch a unit
ball, and six is attained).

## Main declarations

* `Papers.arxiv_2607_24691.cert_H6_cover`: proof of hypothesis `(H6)` (`0 ≤ eval q (polyG ...)`
  on `coneK`).
* `Papers.arxiv_2607_24691.nonOverlapping_finite_and_ncard_le_six`: every non-overlapping
  subset `X ⊆ SO(3)` is finite and has cardinality at most `6`.
* `Papers.arxiv_2607_24691.at_most_six_cylinders_touching_unitBall`: Theorem `thm:main` —
  every family of pairwise non-overlapping infinite unit cylinders touching the unit ball is
  finite and has cardinality at most `6`.
* `Papers.arxiv_2607_24691.kuperberg_six_cylinder_theorem`: complete resolution of
  Kuperberg's six-cylinder conjecture combining the upper bound `≤ 6` and the regular-hexagon
  lower bound `= 6`.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 1.1, `\label{thm:main}`:
    `at_most_six_cylinders_touching_unitBall` and `kuperberg_six_cylinder_theorem`.
  - Section 6 & Section 7:
    assembly of hypotheses `(H1)`–`(H6)` and verification of `(H6)` on `coneK`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Alignment of Weights and Hamilton Polynomials -/

private def certWeightsVal : (ℓ : Fin 4) → Fin (2 * (ℓ.1 + 1) + 1) → ℚ
  | ⟨0, _⟩, i => ![1 / 3, 1 / 3, 1 / 3] i
  | ⟨1, _⟩, i => ![4 / 5, 1 / 15, 1 / 15, 4 / 15, 1 / 15] i
  | ⟨2, _⟩, i => ![4 / 7, 8 / 21, 8 / 21, 4 / 105, 1 / 105, 8 / 35, 8 / 35] i
  | ⟨3, _⟩, i => ![64 / 9, 8 / 45, 8 / 45, 16 / 45, 4 / 45, 8 / 315, 8 / 315, 64 / 315, 4 / 315] i

private def apolarVal : (ℓ : Fin 4) → Fin (2 * (ℓ.1 + 1) + 1) → ℤ
  | ⟨0, _⟩, i => ![1, 1, 1] i
  | ⟨1, _⟩, i => ![12, 1, 1, 4, 1] i
  | ⟨2, _⟩, i => ![60, 40, 40, 4, 1, 24, 24] i
  | ⟨3, _⟩, i => ![6720, 168, 168, 336, 84, 24, 24, 192, 12] i

private lemma certWeightsRat_eq_weightsRat (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    certWeightsRat ℓ i = weightsRat ℓ i := by
  have h1 : certWeightsRat ℓ i = certWeightsVal ℓ i := by
    fin_cases ℓ <;> fin_cases i <;> rfl
  have h2 : ∀ (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)),
      apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) = apolarVal ℓ i := by
    decide
  rw [h1, weightsRat_def, h2]
  fin_cases ℓ <;> fin_cases i <;> norm_num [certWeightsVal, apolarVal, Nat.doubleFactorial]

private lemma quatMulPolyReal_eq_quatMulPolyR (i : Fin 4) :
    quatMulPolyReal i = quatMulPolyR i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, quatMulPolyReal_def, quatMulPolyR_def,
      quatMulPoly_zero, quatMulPoly_one, quatMulPoly_two, quatMulPoly_three,
      quatMulPolyInt_zero, quatMulPolyInt_one, quatMulPolyInt_two, quatMulPolyInt_three,
      map_sub, map_add, map_mul, MvPolynomial.map_X] <;>
    ring

private lemma quatLeftEmb_eq_quatLeftVar (i : Fin 4) :
    quatLeftEmb ℝ i = quatLeftVar ℝ i := by
  simp

private lemma quatRightEmb_eq_quatRightVar (i : Fin 4) :
    quatRightEmb ℝ i = quatRightVar ℝ i := by
  simp

/-! ### 2. Positivity of the SOS Decomposition and Proof of `(H6)` -/

private lemma allSosBlocks_den_dvd :
    allSosBlocks.all (fun b ↦ decide (b.den * (certDSos / b.den) = certDSos)) = true := by
  decide

private lemma eval_map_mon4_int (q : Fin 4 → ℝ) (e : Exp4) (c : ℤ) :
    MvPolynomial.eval q
        (MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.monomial (mon4 e) (c : ℚ))) =
      (c : ℝ) * evalMonom q e := by
  rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_four, mon4_apply_zero, mon4_apply_one, mon4_apply_two, mon4_apply_three,
    evalMonom_def]
  simp [mul_assoc]

private lemma evalMonom_add_exp (q : Fin 4 → ℝ) (e₁ e₂ : Exp4) :
    evalMonom q (e₁.1 + e₂.1, e₁.2.1 + e₂.2.1, e₁.2.2.1 + e₂.2.2.1, e₁.2.2.2 + e₂.2.2.2) =
      evalMonom q e₁ * evalMonom q e₂ := by
  simp only [evalMonom_def, pow_add]
  ring

private lemma eval_sosBlockQuadInt (b : SosBlockData) (q : Fin 4 → ℝ) :
    MvPolynomial.eval q (toMvPoly4IntR (sosBlockQuadInt b)) =
      ∑ i : Fin b.monoms.length, ∑ j : Fin b.monoms.length,
        (intMatGet b.mhat i.1 j.1 : ℝ) *
          evalMonom q (b.monoms.getD i.1 (0, 0, 0, 0)) *
          evalMonom q (b.monoms.getD j.1 (0, 0, 0, 0)) := by
  rw [toMvPoly4IntR_def, sosBlockQuadInt_def, toMvPoly4IntQ_mergeAll, List.map_map,
    ← Fin.sum_univ_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [toMvPoly4IntQ_mergeAll, List.map_map, ← Fin.sum_univ_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with hv
  · have hg : intMatGet b.mhat i.1 j.1 = 0 := hv
    simp [hg]
  · rw [toMvPoly4IntQ_cons, toMvPoly4IntQ_nil, add_zero, eval_map_mon4_int, evalMonom_add_exp]
    have hg : (b.mhat.getD i.1 []).getD j.1 0 = intMatGet b.mhat i.1 j.1 := rfl
    rw [hg]
    ring

private lemma eval_sosMultInt4_nonneg (idx : ℕ) {q : Fin 4 → ℝ} (hq : q ∈ coneK) :
    0 ≤ MvPolynomial.eval q (toMvPoly4IntR (sosMultInt4 idx)) := by
  rw [mem_coneK_def] at hq
  rcases idx with _ | _ | _ | n
  · have h0 : sosMultInt4 0 = [((0, 0, 0, 0), 1)] := rfl
    rw [h0, toMvPoly4IntR_def, toMvPoly4IntQ_unit, map_one, map_one]
    exact zero_le_one
  · have h1 : sosMultInt4 1 = qhInt4 := rfl
    rw [h1, toMvPoly4IntR_qhInt4]
    exact hq.2.1
  · have h2 : sosMultInt4 2 = uhInt4 := rfl
    rw [h2, toMvPoly4IntR_uhInt4]
    exact hq.2.2
  · have hmul : sosMultInt4 (n + 3) = Poly4Int.mul qhInt4 uhInt4 := rfl
    rw [hmul, toMvPoly4IntR_def, toMvPoly4IntQ_mul, map_mul, map_mul, ← toMvPoly4IntR_def,
      ← toMvPoly4IntR_def, toMvPoly4IntR_qhInt4, toMvPoly4IntR_uhInt4]
    exact mul_nonneg hq.2.1 hq.2.2

private lemma eval_sosTotalScaledInt_nonneg {q : Fin 4 → ℝ} (hq : q ∈ coneK) :
    0 ≤ MvPolynomial.eval q (toMvPoly4IntR sosTotalScaledInt) := by
  rw [toMvPoly4IntR_def, sosTotalScaledInt_def, toMvPoly4IntQ_mergeAll, List.map_map,
    map_list_sum, map_list_sum]
  refine List.sum_nonneg ?_
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨y, ⟨z, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  dsimp only [Function.comp_apply]
  rw [toMvPoly4IntQ_scale, toMvPoly4IntQ_mul, map_mul, map_mul, MvPolynomial.map_C,
    map_mul, map_mul, MvPolynomial.eval_C, ← toMvPoly4IntR_def, ← toMvPoly4IntR_def,
    eval_sosBlockQuadInt]
  have hdvd := List.all_eq_true.mp allSosBlocks_den_dvd b hb
  simp only [decide_eq_true_eq] at hdvd
  have hden_pos_b : (0 : ℝ) < (b.den : ℝ) := by
    have hall := List.all_eq_true.mp allSosBlocks_psd b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact_mod_cast hall.2
  have hscale_eq : ((certDSos / b.den : ℤ) : ℝ) = (certDSos : ℝ) * (1 / (b.den : ℝ)) := by
    have hcast : (b.den : ℝ) * ((certDSos / b.den : ℤ) : ℝ) = (certDSos : ℝ) := by
      exact_mod_cast hdvd
    field_simp [hden_pos_b.ne']
    linarith
  have hblock := sosBlock_eval_nonneg hb q
  have hmult := eval_sosMultInt4_nonneg b.termIdx hq
  have hdsos : (0 : ℝ) ≤ (certDSos : ℝ) := by rw [certDSos_def]; norm_num
  have hquad_nonneg :
      0 ≤ ((certDSos / b.den : ℤ) : ℝ) *
        ∑ i : Fin b.monoms.length, ∑ j : Fin b.monoms.length,
          (intMatGet b.mhat i.1 j.1 : ℝ) *
            evalMonom q (b.monoms.getD i.1 (0, 0, 0, 0)) *
            evalMonom q (b.monoms.getD j.1 (0, 0, 0, 0)) := by
    rw [hscale_eq, mul_assoc]
    exact mul_nonneg hdsos hblock
  have hrat_cast : (algebraMap ℚ ℝ) ((certDSos / b.den : ℤ) : ℚ) =
      ((certDSos / b.den : ℤ) : ℝ) := by simp
  rw [hrat_cast, ← mul_assoc]
  exact mul_nonneg hquad_nonneg hmult

/-- Hypothesis `(H6)`: `G(q) ≥ 0` on the safe-zone cone `K`. -/
theorem cert_H6_cover (q : Fin 4 → ℝ) (hq : q ∈ coneK) :
    0 ≤ MvPolynomial.eval q (polyG (fun ℓ i ↦ (weightsRat ℓ i : ℝ)) THarm certCMat) := by
  have hid : toMvPoly4IntR certLhsScaledInt = toMvPoly4IntR sosTotalScaledInt := by
    rw [toMvPoly4IntR_def, toMvPoly4IntR_def, toMvPoly4IntQ_certLhs_eq_sos]
  have hsos := eval_sosTotalScaledInt_nonneg hq
  rw [← hid] at hsos
  have hnsq : MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.normSq (Fin 4) ℚ) =
      MvPolynomial.normSq (Fin 4) ℝ := by
    simp [MvPolynomial.normSq_def, map_sum, map_pow]
  have hlhs_eq : toMvPoly4IntR certLhsScaledInt =
      MvPolynomial.C (certDSos : ℝ) *
        ((MvPolynomial.normSq (Fin 4) ℝ) ^ 2 *
          polyG (fun ℓ i ↦ (weightsRat ℓ i : ℝ)) THarm certCMat) := by
    rw [toMvPoly4IntR_def, certLhsScaledInt_def, toMvPoly4IntQ_mul, toMvPoly4IntQ_pow,
      toMvPoly4IntQ_normSqInt4, toMvPoly4IntQ_sub, toMvPoly4IntQ_scale, toMvPoly4IntQ_pow,
      toMvPoly4IntQ_normSqInt4, toMvPoly4IntQ_scale, map_mul, map_pow, hnsq, map_sub,
      map_mul, map_pow, hnsq, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
      ← toMvPoly4IntR_def, toMvPoly4IntR_certP25IntLiteral, polyG_def]
    have h1 : (algebraMap ℚ ℝ) (((-19 * (certDSos / 20) : ℤ) : ℚ)) =
        (certDSos : ℝ) * (-19 / 20 : ℝ) := by rw [certDSos_def]; norm_num
    have h2 : (algebraMap ℚ ℝ) (((certDSos / certD25 : ℤ) : ℚ)) * (certD25 : ℝ) =
        (certDSos : ℝ) := by rw [certDSos_def, certD25_def]; norm_num
    rw [h1, ← mul_assoc (MvPolynomial.C _), ← map_mul, h2]
    simp only [map_mul]
    ring
  rw [hlhs_eq, map_mul, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_normSq] at hsos
  have hpos : 0 < (certDSos : ℝ) * (∑ i : Fin 4, q i ^ 2) ^ 2 :=
    mul_pos (by rw [certDSos_def]; norm_num)
      (sq_pos_of_pos (sum_sq_pos_of_ne_zero ((mem_coneK_def q).mp hq).1))
  rw [← mul_assoc] at hsos
  exact nonneg_of_mul_nonneg_right hsos hpos

/-! ### 3. Proof of Theorem `thm:main` (Kuperberg's Six-Cylinder Conjecture) -/

private lemma cert_H1 (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    (THarm ℓ i j).IsHomogeneous (2 * (ℓ.1 + 1)) :=
  THarm_isHomogeneous ℓ i j

private lemma cert_H2 (ℓ : Fin 4) :
    (THarm ℓ).map (MvPolynomial.aeval quatMulPolyR) =
      (THarm ℓ).map (MvPolynomial.aeval (quatLeftVar ℝ)) *
        (THarm ℓ).map (MvPolynomial.aeval (quatRightVar ℝ)) := by
  have hm : quatMulPolyReal = quatMulPolyR := funext quatMulPolyReal_eq_quatMulPolyR
  have hl : quatLeftEmb ℝ = quatLeftVar ℝ := funext quatLeftEmb_eq_quatLeftVar
  have hr : quatRightEmb ℝ = quatRightVar ℝ := funext quatRightEmb_eq_quatRightVar
  simpa only [hm, hl, hr] using THarm_mul ℓ

private lemma cert_H3 (ℓ : Fin 4) :
    (THarm ℓ)ᵀ * (Matrix.diagonal fun i ↦ (weightsRat ℓ i : ℝ)).map MvPolynomial.C * THarm ℓ =
      (MvPolynomial.normSq (Fin 4) ℝ) ^ (2 * (ℓ.1 + 1)) •
        (Matrix.diagonal fun i ↦ (weightsRat ℓ i : ℝ)).map MvPolynomial.C := by
  simpa only [DMat_def] using THarm_orth ℓ

private lemma cert_H5 :
    (∑ ℓ : Fin 4, ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
      certCMat ℓ i i / (weightsRat ℓ i : ℝ)) ≤ 23017 / 4096 := by
  have heq : (∑ ℓ : Fin 4, ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
      certCMat ℓ i i / (weightsRat ℓ i : ℝ)) =
      ∑ ℓ : Fin 4, ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
        certCMat ℓ i i / (certWeightsRat ℓ i : ℝ) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [certWeightsRat_eq_weightsRat]
  rw [heq]
  exact certTraceSum_le

private lemma finite_nonOverlapping_ncard_le_six
    {X : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)}
    (hXfin : X.Finite) (hX : IsNonOverlapping X) :
    X.ncard ≤ 6 :=
  polyform_ncard_le_six (fun ℓ i ↦ by exact_mod_cast weightsRat_pos ℓ i)
    cert_H1 cert_H2 cert_H3 certCMat_posSemidef cert_H5 cert_H6_cover hXfin hX

/-- Every non-overlapping subset `X ⊆ SO(3)` is finite and has cardinality at most `6`. -/
theorem nonOverlapping_finite_and_ncard_le_six
    (X : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (hX : IsNonOverlapping X) :
    X.Finite ∧ X.ncard ≤ 6 := by
  have hfin : X.Finite := by
    by_contra hinf
    obtain ⟨F, hFX, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf 7
    have hF_no : IsNonOverlapping (F : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
      (isNonOverlapping_def _).mpr (((isNonOverlapping_def _).mp hX).mono hFX)
    have hle := finite_nonOverlapping_ncard_le_six F.finite_toSet hF_no
    rw [Set.ncard_coe_finset, hFcard] at hle
    omega
  exact ⟨hfin, finite_nonOverlapping_ncard_le_six hfin hX⟩

/-- Theorem `thm:main`: at most six pairwise non-overlapping infinite unit cylinders can
simultaneously touch a unit ball. -/
theorem at_most_six_cylinders_touching_unitBall
    (S : Set (Set (EuclideanSpace ℝ (Fin 3))))
    (hCyl : ∀ c ∈ S, IsUnitCylinder c)
    (hTouch : ∀ c ∈ S, TouchesUnitBall c)
    (hDisj : S.Pairwise fun c₁ c₂ ↦ Disjoint (interior c₁) (interior c₂)) :
    S.Finite ∧ S.ncard ≤ 6 := by
  obtain ⟨X, hX, f, hbij⟩ := nonOverlapping_of_touching_cylinders S hCyl hTouch hDisj
  obtain ⟨hXfin, hXcard⟩ := nonOverlapping_finite_and_ncard_le_six X hX
  have : Finite X := hXfin.to_subtype
  have hSfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_equiv X (Equiv.ofBijective f hbij).symm)
  have hcard : S.ncard = X.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr (Equiv.ofBijective f hbij)]
  exact ⟨hSfin, hcard ▸ hXcard⟩

/-- Complete resolution of Kuperberg's six-cylinder conjecture: at most six pairwise
non-overlapping infinite unit cylinders can simultaneously touch a unit ball, and six is
attained by the regular-hexagon configuration. -/
theorem kuperberg_six_cylinder_theorem :
    (∀ S : Set (Set (EuclideanSpace ℝ (Fin 3))),
      (∀ c ∈ S, IsUnitCylinder c) →
      (∀ c ∈ S, TouchesUnitBall c) →
      (S.Pairwise fun c₁ c₂ ↦ Disjoint (interior c₁) (interior c₂)) →
      S.Finite ∧ S.ncard ≤ 6) ∧
    (∃ S : Set (Set (EuclideanSpace ℝ (Fin 3))),
      S.Finite ∧ S.ncard = 6 ∧
      (∀ c ∈ S, IsUnitCylinder c) ∧
      (∀ c ∈ S, TouchesUnitBall c) ∧
      (S.Pairwise fun c₁ c₂ ↦ Disjoint (interior c₁) (interior c₂))) :=
  ⟨at_most_six_cylinders_touching_unitBall, exists_six_cylinders_touching_unitBall⟩

end Papers.arxiv_2607_24691
