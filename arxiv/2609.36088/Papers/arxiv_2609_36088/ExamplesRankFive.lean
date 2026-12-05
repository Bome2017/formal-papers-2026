module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Papers.arxiv_2609_36088.FactorBridge
public import Papers.arxiv_2609_36088.Resultant

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit $\mathrm{SU}(5)$ Verlinde Sum Examples ($6 \le m \le 10$)

Formalizes Section 6 (`subsec:N5`, $N = 5$ and $6 \le m \le 10$) and `eq:Vn5,10` from Jorgenson,
Karlsson, and Smajlović, *Resultants, Recursive Formulas and Binet Formulas for $\mathrm{SU}(N)$
Verlinde Sums* (`arXiv:2609.36088`, `v1`), under standard Lean axioms.

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Section 1 (`eq:Vn5,10`, lines 204–210) and Section 6 (`subsec:N5`,
  `eq:binet-5-10`, lines 1216–1409), `arXiv:2609.36088`.
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Common rank-4 helpers -/

private lemma newtonDeg2_zero (b c : ℤ) : newtonDeg2 b c 0 = 2 := rfl
private lemma newtonDeg2_one (b c : ℤ) : newtonDeg2 b c 1 = -b := rfl
private lemma newtonDeg2_succ (b c : ℤ) (n : ℕ) :
    newtonDeg2 b c (n + 2) = -b * newtonDeg2 b c (n + 1) - c * newtonDeg2 b c n := rfl
private lemma newtonDeg3_zero (b c d : ℤ) : newtonDeg3 b c d 0 = 3 := rfl
private lemma newtonDeg3_one (b c d : ℤ) : newtonDeg3 b c d 1 = -b := rfl
private lemma newtonDeg3_two (b c d : ℤ) : newtonDeg3 b c d 2 = b ^ 2 - 2 * c := rfl
private lemma newtonDeg3_succ (b c d : ℤ) (n : ℕ) : newtonDeg3 b c d (n + 3) =
    -b * newtonDeg3 b c d (n + 2) - c * newtonDeg3 b c d (n + 1) - d * newtonDeg3 b c d n := rfl
private lemma newtonPowerSum_deg1 (b : ℤ) (n : ℕ) : newtonPowerSum [1, b] n = (-b) ^ n := rfl
private lemma newtonPowerSum_deg2 (b c : ℤ) (n : ℕ) :
    newtonPowerSum [1, b, c] n = newtonDeg2 b c n := rfl
private lemma newtonPowerSum_deg3 (b c d : ℤ) (n : ℕ) :
    newtonPowerSum [1, b, c, d] n = newtonDeg3 b c d n := rfl
private lemma verlindeSeedSum_eq (s : List (List ℤ × ℕ × List (List ℤ))) (q : List (List ℤ))
    (n : ℕ) : verlindeSeedSum s q n =
      2 * ((s.zip q).map fun p ↦ (p.1.2.1 : ℤ) * newtonPowerSum p.2 n).sum := rfl

private lemma map_revCoeffs_deg1 {R : Type*} [CommRing R] (a : ℤ) :
    (revCoeffsToPoly [1, a]).map (Int.castRingHom R) = X + C (a : R) := by
  simp [revCoeffsToPoly_cons]

private lemma map_revCoeffs_deg2 {R : Type*} [CommRing R] (a b : ℤ) :
    (revCoeffsToPoly [1, a, b]).map (Int.castRingHom R) =
      X ^ 2 + C (a : R) * X + C (b : R) := by simp [revCoeffsToPoly_cons]; ring

private lemma map_revCoeffs_deg3 {R : Type*} [CommRing R] (a b c : ℤ) :
    (revCoeffsToPoly [1, a, b, c]).map (Int.castRingHom R) =
      X ^ 3 + C (a : R) * X ^ 2 + C (b : R) * X + C (c : R) := by simp [revCoeffsToPoly_cons]; ring

private def coeffRev : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: rest, k => (if k = rest.length then c else 0) + coeffRev rest k

private lemma coeff_revCoeffsToPoly :
    ∀ (cs : List ℤ) (k : ℕ), (revCoeffsToPoly cs).coeff k = coeffRev cs k
  | [], _ => by simp [coeffRev]
  | c :: r, k => by simp only [revCoeffsToPoly_cons, coeff_add, coeff_C_mul_X_pow, coeffRev,
      coeff_revCoeffsToPoly r k]

private def getAt : List ℤ → ℕ → ℤ
  | x :: _, 0 => x | _ :: xs, k + 1 => getAt xs k | [], _ => 0

private lemma sum_fin_rev {d n N m : ℕ} (cs v : List ℤ) (hn : d ≤ n)
    (hv : ∀ i : Fin d, coeffRev cs i.1 = getAt v i.1) :
    (∑ i : Fin d, -((revCoeffsToPoly cs).coeff i.1 : ℝ) * verlindeSum (n - d + i.1) N m) =
      ∑ i : Fin d, -(getAt v i.1 : ℝ) * verlindeSum (n - (d - i.1)) N m := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_revCoeffsToPoly, hv, show n - d + i.1 = n - (d - i.1) by omega]

private lemma irr_quad {a b k : ℕ} (hk : 1 ≤ k)
    (hm : (List.range k).all (fun i ↦ evalRevInt (i : ℤ) [1, -(a : ℤ), b] % k != 0) = true) :
    Irreducible (X ^ 2 - C (a : ℚ) * X + C (b : ℚ)) := by
  have h := irreducible_rat_of_monic_noRoot_mod (cs := [1, -(a : ℤ), b]) rfl (Or.inl rfl) hk hm
  rw [map_revCoeffs_deg2] at h; rwa [show X ^ 2 - C (a : ℚ) * X + C (b : ℚ) =
    X ^ 2 + C ((-(a : ℤ) : ℚ)) * X + C ((b : ℤ) : ℚ) by simp only [Int.cast_natCast, C_neg]; ring]

private lemma irr_cubic {a b c k : ℕ} (hk : 1 ≤ k) (hm : (List.range k).all
    (fun i ↦ evalRevInt (i : ℤ) [1, -(a : ℤ), b, -(c : ℤ)] % k != 0) = true) :
    Irreducible (X ^ 3 - C (a : ℚ) * X ^ 2 + C (b : ℚ) * X - C (c : ℚ)) := by
  have h := irreducible_rat_of_monic_noRoot_mod (cs := [1, -(a : ℤ), b, -(c : ℤ)])
    rfl (Or.inr rfl) hk hm
  rw [map_revCoeffs_deg3] at h; rwa [show X ^ 3 - C (a : ℚ) * X ^ 2 + C (b : ℚ) * X - C (c : ℚ) =
    X ^ 3 + C ((-(a : ℤ) : ℚ)) * X ^ 2 + C ((b : ℤ) : ℚ) * X + C ((-(c : ℤ) : ℚ)) by
      simp only [Int.cast_natCast, C_neg]; ring]

private lemma add_pow_eq_newtonDeg2 {b c : ℤ} {α β : ℝ}
    (hsum : α + β = -(b : ℝ)) (hprod : α * β = (c : ℝ)) (n : ℕ) :
    α ^ n + β ^ n = (newtonDeg2 b c n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [newtonDeg2_zero]; norm_num
  | one => simpa [newtonDeg2_one] using hsum
  | more k ih0 ih1 =>
    rw [newtonDeg2_succ]; push_cast
    rw [show α ^ (k + 2) + β ^ (k + 2) = (α + β) * (α ^ (k + 1) + β ^ (k + 1)) -
      (α * β) * (α ^ k + β ^ k) by ring, hsum, hprod, ih1, ih0]

private lemma p5 (b c : ℤ) (u v : ℝ) (hu : 2 * u = -(b : ℝ)) (hc : u ^ 2 - 5 * v ^ 2 = (c : ℝ))
    (n : ℕ) : (u + v * Real.sqrt 5) ^ n + (u - v * Real.sqrt 5) ^ n = (newtonDeg2 b c n : ℝ) :=
  add_pow_eq_newtonDeg2 (by linarith)
    (by linear_combination hc - v ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) n

private lemma sum_three_pow_eq_newtonDeg3 {b c d : ℕ} {y₀ y₁ y₂ : ℝ}
    (h : (X - C y₀) * (X - C y₁) * (X - C y₂) =
      X ^ 3 - C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ)) (n : ℕ) :
    y₀ ^ n + y₁ ^ n + y₂ ^ n = (newtonDeg3 (-↑b) (↑c) (-↑d) n : ℝ) := by
  have hex : X ^ 3 + C (-(y₀ + y₁ + y₂)) * X ^ 2 + C (y₀ * y₁ + y₁ * y₂ + y₂ * y₀) * X +
      C (-(y₀ * y₁ * y₂)) = X ^ 3 - C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ) := by
    rw [← h]; simp only [C_neg, C_add, C_mul]; ring
  have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hex
  have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hex
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2 h1
  norm_num at h2 h1
  have hrt (y : ℝ) (hy : ((X - C y₀) * (X - C y₁) * (X - C y₂)).eval y = 0) :
      y ^ 3 - (b : ℝ) * y ^ 2 + (c : ℝ) * y - (d : ℝ) = 0 := by
    simpa [hy] using (congrArg (Polynomial.eval y) h).symm
  have hy₀ := hrt y₀ (by simp); have hy₁ := hrt y₁ (by simp); have hy₂ := hrt y₂ (by simp)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | k
    · simp [newtonDeg3_zero]; norm_num
    · simp only [Nat.zero_add, newtonDeg3_one, pow_one, neg_neg, Int.cast_natCast]; linarith
    · simp only [Nat.reduceAdd, newtonDeg3_two, Int.cast_sub, Int.cast_pow, Int.cast_neg,
        Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
      linear_combination -(y₀ + y₁ + y₂ + (b : ℝ)) * h2 - 2 * h1
    · rw [newtonDeg3_succ]; push_cast
      linear_combination y₀ ^ k * hy₀ + y₁ ^ k * hy₁ + y₂ ^ k * hy₂ +
        (b : ℝ) * ih (k + 2) (by omega) - (c : ℝ) * ih (k + 1) (by omega) +
        (d : ℝ) * ih k (by omega)

private lemma cubic_splits_of_sign_changes (b c d : ℕ) (x₁ x₂ x₃ : ℝ)
    (hord : 0 < d ∧ 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃)
    (h1 : 0 < (X ^ 3 - C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ)).eval x₁)
    (h2 : (X ^ 3 - C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ)).eval x₂ < 0)
    (h3 : 0 < (X ^ 3 - C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ)).eval x₃) :
    ∃ y₀ y₁ y₂ : ℝ, (X - C y₀) * (X - C y₁) * (X - C y₂) =
      X ^ 3 - C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ) := by
  obtain ⟨hd, hx01, hx12, hx23⟩ := hord
  let P : ℝ[X] := X ^ 3 - C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ)
  have h0 : P.eval 0 < 0 := by simpa [P] using hd
  obtain ⟨y₀, hm0, hy0⟩ := intermediate_value_Ioo hx01.le P.continuous.continuousOn ⟨h0, h1⟩
  obtain ⟨y₁, hm1, hy1⟩ := intermediate_value_Ioo' hx12.le P.continuous.continuousOn ⟨h2, h1⟩
  obtain ⟨y₂, hm2, hy2⟩ := intermediate_value_Ioo hx23.le P.continuous.continuousOn ⟨h2, h3⟩
  have hP_rw : P = X ^ 3 + (-C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ)) := by dsimp [P]; ring
  have hdeg : (-C (b : ℝ) * X ^ 2 + C (c : ℝ) * X - C (d : ℝ)).degree < ((3 : ℕ) : WithBot ℕ) := by
    refine (degree_sub_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · rw [neg_mul, degree_neg]; exact (degree_C_mul_X_pow_le 2 _).trans_lt (by decide)
    · exact (degree_C_mul_X_le (c : ℝ)).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have hP_mon : P.Monic := hP_rw ▸ monic_X_pow_add hdeg
  have hP_deg : P.natDegree = 3 := by
    rw [hP_rw, add_comm, natDegree_add_eq_right_of_degree_lt (by simpa [degree_X_pow] using hdeg),
      natDegree_X_pow]
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr (show P.IsRoot y₀ from hy0)
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp (by
    simpa [hQ₁] using hy1)).resolve_left (sub_ne_zero.mpr (hm0.2.trans hm1.1).ne'))
  obtain ⟨Q₃, hQ₃⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp (by
    simpa [hQ₁, hQ₂, mul_assoc] using hy2)).resolve_left (mul_ne_zero
      (sub_ne_zero.mpr ((hm0.2.trans hx12).trans hm2.1).ne')
      (sub_ne_zero.mpr (hm1.2.trans hm2.1).ne')))
  let L : ℝ[X] := (X - C y₀) * (X - C y₁) * (X - C y₂)
  have hL_mon : L.Monic := ((monic_X_sub_C y₀).mul (monic_X_sub_C y₁)).mul (monic_X_sub_C y₂)
  have hfac : P = L * Q₃ := by rw [hQ₁, hQ₂, hQ₃]; dsimp only [L]; ring
  have hQ₃_deg : Q₃.natDegree = 0 := by
    have hd := congrArg natDegree hfac
    rw [hP_deg, natDegree_mul hL_mon.ne_zero (fun h ↦ hP_mon.ne_zero (by rw [hfac, h, mul_zero])),
      show L.natDegree = 3 by dsimp only [L]; compute_degree!] at hd; omega
  have hQ₃_mon : Q₃.Monic := by
    have hl := congrArg leadingCoeff hfac
    rw [hP_mon.leadingCoeff, leadingCoeff_mul, hL_mon.leadingCoeff, one_mul] at hl; exact hl.symm
  rw [eq_one_of_monic_natDegree_zero hQ₃_mon hQ₃_deg, mul_one] at hfac
  exact ⟨y₀, y₁, y₂, hfac.symm⟩

private lemma lucas_step2 (m : ℕ) :
    (Nat.lucas (m + 4) : ℤ) = 3 * Nat.lucas (m + 2) - Nat.lucas m := by
  have h1 := Nat.lucas_add_two m; have h2 := Nat.lucas_add_two (m + 1)
  have h3 := Nat.lucas_add_two (m + 2); simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3; omega

private lemma lucas_two_mul_step (k : ℕ) :
    (Nat.lucas (2 * (k + 2)) : ℤ) = 3 * Nat.lucas (2 * (k + 1)) - Nat.lucas (2 * k) := by
  simpa [Nat.mul_add] using lucas_step2 (2 * k)

private lemma lucas_four_mul_step (k : ℕ) :
    (Nat.lucas (4 * (k + 2)) : ℤ) = 7 * Nat.lucas (4 * (k + 1)) - Nat.lucas (4 * k) := by
  have h1 := lucas_step2 (4 * k); have h2 := lucas_step2 (4 * k + 2)
  have h3 := lucas_step2 (4 * k + 4); simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3
  rw [show 4 * (k + 2) = 4 * k + 8 by omega, show 4 * (k + 1) = 4 * k + 4 by omega]; omega

private lemma lucas_six_mul_step (k : ℕ) :
    (Nat.lucas (6 * (k + 2)) : ℤ) = 18 * Nat.lucas (6 * (k + 1)) - Nat.lucas (6 * k) := by
  have h1 := lucas_step2 (6 * k); have h2 := lucas_step2 (6 * k + 2)
  have h3 := lucas_step2 (6 * k + 4); have h4 := lucas_step2 (6 * k + 6)
  have h5 := lucas_step2 (6 * k + 8); simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4 h5
  rw [show 6 * (k + 2) = 6 * k + 12 by omega, show 6 * (k + 1) = 6 * k + 6 by omega]; omega

private lemma newtonDeg2_eq_pow_mul_lucas {d : ℕ} {t s : ℤ}
    (h0 : (Nat.lucas (d * 0) : ℤ) = 2) (h1 : (Nat.lucas (d * 1) : ℤ) = t)
    (hstep : ∀ k : ℕ,
      (Nat.lucas (d * (k + 2)) : ℤ) = t * Nat.lucas (d * (k + 1)) - Nat.lucas (d * k))
    (n : ℕ) : newtonDeg2 (-t * s) (s ^ 2) n = s ^ n * Nat.lucas (d * n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [newtonDeg2_zero, mul_zero, pow_zero, one_mul] at h0 ⊢; exact h0.symm
  | one => simp only [newtonDeg2_one, mul_one, pow_one, neg_mul, neg_neg] at h1 ⊢; rw [h1, mul_comm]
  | more k ih0 ih1 => rw [newtonDeg2_succ, ih1, ih0, hstep k]; ring

private lemma n2L2 (s : ℤ) (n : ℕ) : newtonDeg2 (-3 * s) (s ^ 2) n = s ^ n * Nat.lucas (2 * n) :=
  newtonDeg2_eq_pow_mul_lucas (by simp) (by simp) lucas_two_mul_step n

private lemma minPoly_of_fold {m : ℕ} (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m 5 qTail spec = true)
    {cVal : ℤ} (hc : (verlindeScale 5 m : ℤ) = cVal) {qList : List (List ℤ)}
    (hqchk : checkRecipSpec cVal spec qList = true) {cs : List ℤ}
    (hfold : qList.foldl mulPolyRev [1] = cs) :
    minimalVerlindePoly 5 m = (revCoeffsToPoly cs).map (Int.castRingHom ℝ) := by
  have h := minimalVerlindePoly_eq_of_checkRecipSpec (by omega) hm hqlen hq hchk (hc ▸ hqchk)
  have hR := congrArg (Polynomial.map (Int.castRingHom ℝ))
    ((prod_revCoeffsToPoly_eq_foldl qList).trans (congrArg revCoeffsToPoly hfold))
  rw [Polynomial.map_list_prod, List.map_map] at hR; simpa [Function.comp_def] using h.trans hR

private lemma seedSum_of_spec {m : ℕ} (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m 5 qTail spec = true)
    {cVal : ℤ} (hc : (verlindeScale 5 m : ℤ) = cVal) {qList : List (List ℤ)}
    (hqchk : checkRecipSpec cVal spec qList = true)
    (hdeg : qList.all (fun qcs ↦ (qcs.head? == some 1) && (2 ≤ qcs.length) &&
      (qcs.length ≤ 4)) = true) {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 5 m = (verlindeSeedSum spec qList n : ℝ) :=
  verlindeSum_eq_verlindeSeedSum (by omega) hm hqlen hq hchk (hc ▸ hqchk) hdeg hn

/-- For $N = 5$, the scaling factor is $c_{5, m} = 5 m^4$. -/
theorem verlindeScale_five (m : ℕ) : verlindeScale 5 m = 5 * m ^ 4 := by rw [verlindeScale_def]

/-! ### Example $N = 5, m = 6$ -/

private def spec_5_6 : List (List ℤ × ℕ × List (List ℤ)) := [([1, -1296], 5, [[1296]])]
private def qList_5_6 : List (List ℤ) := [[1, -5]]
private lemma check_5_6 : checkFactorSpec 6 5 [-1, 1] spec_5_6 = true := by decide
private lemma recip_5_6 : checkRecipSpec 6480 spec_5_6 qList_5_6 = true := by decide

/-- Spectral invariants, $D_5(w)$, $\widetilde{D}_5(w)$, and minimal polynomial for $(5, 6)$. -/
theorem spectral_five_six :
    verlindeScale 5 6 = 6480 ∧ alcoveCard 5 6 = 5 ∧ kMin 5 6 = 1 ∧ braceletCount 5 6 = 1 ∧
      verlindePoly 6 5 = (X - C 1296) ^ 5 ∧
      verlindePoly 6 5 =
        X ^ 5 - C 6480 * X ^ 4 + C 16796160 * X ^ 3 - C 21767823360 * X ^ 2 +
          C 14105549537280 * X - C 3656158440062976 ∧
      widetildeD 6 5 ℝ = X ^ 1176 * verlindePoly 6 5 ^ 24 ∧
      minimalVerlindePoly 5 6 = X - C 5 := by
  have hcard : alcoveCard 5 6 = 5 := by rw [alcoveCard_def]; decide
  have hb : braceletCount 5 6 = 1 := by
    have h := two_mul_braceletCount (N := 5) (m := 6) (by omega)
    have hr : braceletRotationSum 5 6 + braceletReflectionSum 5 6 = 12 := by
      rw [braceletRotationSum_def, braceletReflectionSum_def]; decide
    omega
  have hD := verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_six.1
    cycloAnnih_six.2 check_5_6
  simp only [spec_5_6, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, Int.cast_neg, Int.cast_ofNat, C_neg, ← sub_eq_add_neg] at hD
  have hmin := minimalVerlindePoly_eq_of_checkRecipSpec (by omega) (by omega) cycloAnnih_six.1
    cycloAnnih_six.2 check_5_6
    ((by norm_num [verlindeScale_def] : (verlindeScale 5 6 : ℤ) = 6480) ▸ recip_5_6)
  simp only [qList_5_6, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, Int.cast_neg, Int.cast_ofNat, C_neg, ← sub_eq_add_neg] at hmin
  refine ⟨by norm_num [verlindeScale_def], hcard,
    by rw [kMin_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_six.1 cycloAnnih_six.2
      check_5_6]; decide,
    hb, hD, by rw [hD]; simp only [C_ofNat]; ring, ?_, hmin⟩
  rw [widetildeD_eq (by omega) (by omega), resultantSign_of_three_le (by omega), hcard]; norm_num

/-- Unreduced denominator polynomial $Q_5(\tau)$, coefficients $(q_0..q_5)$, and order-$5$
unreduced recursion for $(5, 6)$. -/
theorem verlindeDenomPoly_six_five :
    verlindeDenomPoly 6 5 = C (1296 ^ 5) * (C 5 * X - 1) ^ 5 ∧
      verlindeDenomPoly 6 5 =
        C (-3656158440062976) + C 91403961001574400 * X - C 914039610015744000 * X ^ 2 +
          C 4570198050078720000 * X ^ 3 - C 11425495125196800000 * X ^ 4 +
          C 11425495125196800000 * X ^ 5 ∧
      (verlindeDenomPoly 6 5).coeff 0 = -3656158440062976 ∧
      (verlindeDenomPoly 6 5).coeff 1 = 91403961001574400 ∧
      (verlindeDenomPoly 6 5).coeff 2 = -914039610015744000 ∧
      (verlindeDenomPoly 6 5).coeff 3 = 4570198050078720000 ∧
      (verlindeDenomPoly 6 5).coeff 4 = -11425495125196800000 ∧
      (verlindeDenomPoly 6 5).coeff 5 = 11425495125196800000 := by
  have hfac : verlindeDenomPoly 6 5 = C (1296 ^ 5) * (C 5 * X - 1) ^ 5 := by
    rw [verlindeDenomPoly_def, spectral_five_six.1, spectral_five_six.2.2.2.2.1]
    simp only [Nat.cast_ofNat, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, map_pow]; simp only [C_ofNat]; ring
  have hexp : verlindeDenomPoly 6 5 = C (-3656158440062976) + C 91403961001574400 * X -
      C 914039610015744000 * X ^ 2 + C 4570198050078720000 * X ^ 3 -
      C 11425495125196800000 * X ^ 4 + C 11425495125196800000 * X ^ 5 := by
    rw [hfac]; simp only [map_pow, C_neg, C_ofNat]; ring
  refine ⟨hfac, hexp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hexp]; simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num

theorem verlindeSum_five_six_unreduced_rec {n : ℕ} (hn : 5 < n) :
    (-3656158440062976 : ℝ) * verlindeSum n 5 6 + 91403961001574400 * verlindeSum (n - 1) 5 6 -
        914039610015744000 * verlindeSum (n - 2) 5 6 +
        4570198050078720000 * verlindeSum (n - 3) 5 6 -
        11425495125196800000 * verlindeSum (n - 4) 5 6 +
        11425495125196800000 * verlindeSum (n - 5) 5 6 = 0 := by
  have h := verlindeSum_unreduced_recursion (m := 6) (N := 5) (by omega) (by omega) n
  rw [spectral_five_six.2.1, min_eq_right (by omega), ite_eq_right_iff.mpr (by omega),
    show (Finset.Icc 0 5 : Finset ℕ) = {0, 1, 2, 3, 4, 5} by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    Nat.sub_zero] at h
  obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := verlindeDenomPoly_six_five
  rw [c0, c1, c2, c3, c4, c5] at h; linarith

/-- Reduced order-$1$ recursion, seed $V_1(5, 6) = 50$, and closed form
$V_n(5, 6) = 2 \cdot 5^{n+1}$. -/
theorem verlindeSum_five_six_rec_and_binet :
    verlindeSum 1 5 6 = 50 ∧
      (∀ n : ℕ, 1 < n → verlindeSum n 5 6 = 5 * verlindeSum (n - 1) 5 6) ∧
      (∀ n : ℕ, 1 ≤ n → verlindeSum n 5 6 = 2 * (5 : ℝ) ^ (n + 1)) := by
  have hs (n : ℕ) (hn : 1 ≤ n) := seedSum_of_spec (by omega) cycloAnnih_six.1 cycloAnnih_six.2
    check_5_6 (by norm_num [verlindeScale_def]) recip_5_6 (by decide) hn
  refine ⟨by rw [hs 1 (by omega)]; norm_cast, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have h := verlindeSum_rec_step (N := 5) (m := 6) (cs := [1, -5]) rfl
      (by rw [spectral_five_six.2.2.2.2.2.2.2, map_revCoeffs_deg1]; simp [sub_eq_add_neg])
      (by simpa using hn)
    rw [show ([1, -5] : List ℤ).length - 1 = 1 from rfl,
      sum_fin_rev [1, -5] [-5] hn.le (by decide), Fin.sum_univ_one] at h
    simp only [getAt, Fin.val_zero, Nat.sub_zero] at h; simpa using h
  · have hseed : verlindeSeedSum spec_5_6 qList_5_6 n = 2 * (5 : ℤ) ^ (n + 1) := by
      simp only [verlindeSeedSum_eq, spec_5_6, qList_5_6, List.zip_cons_cons, List.zip_nil_right,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, newtonPowerSum_deg1,
        neg_neg]; ring
    rw [hs n hn, hseed]; push_cast; ring

/-! ### Example $N = 5, m = 7$ -/

private def spec_5_7 : List (List ℤ × ℕ × List (List ℤ)) :=
  [([1, -2401, 1647086, -282475249], 5,
    [[-343, -343, 0, 0, 686], [-343, 0, 0, -343, 0, 686], [343, 343, 343, 343, 0, 1029]])]
private def qList_5_7 : List (List ℤ) := [[1, -70, 1225, -6125]]
private lemma cyclo_7 : (List.replicate 6 (1 : ℤ)).length = Nat.totient 7 ∧
    circleRoot 7 1 ^ (List.replicate 6 (1 : ℤ)).length +
      evalRev (circleRoot 7 1) (List.replicate 6 1) = 0 := cycloAnnih_of_prime (p := 7) (by decide)
private lemma check_5_7 : checkFactorSpec 7 5 (List.replicate 6 1) spec_5_7 = true := by decide
private lemma recip_5_7 : checkRecipSpec 12005 spec_5_7 qList_5_7 = true := by decide

/-- Spectral invariants, $D_5(w)$, $\widetilde{D}_5(w)$, $\mathbb{Q}$-irreducibility, and
minimal polynomial for $(5, 7)$. -/
theorem spectral_five_seven :
    verlindeScale 5 7 = 12005 ∧ alcoveCard 5 7 = 15 ∧ kMin 5 7 = 3 ∧
      verlindePoly 7 5 = (X ^ 3 - C 2401 * X ^ 2 + C 1647086 * X - C 282475249) ^ 5 ∧
      widetildeD 7 5 ℝ = X ^ 2041 * verlindePoly 7 5 ^ 24 ∧
      Irreducible (X ^ 3 - C 2401 * X ^ 2 + C 1647086 * X - C 282475249 : ℚ[X]) ∧
      minimalVerlindePoly 5 7 = X ^ 3 - C 70 * X ^ 2 + C 1225 * X - C 6125 := by
  have hcard : alcoveCard 5 7 = 15 := by rw [alcoveCard_def]; decide
  have hD := verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) cyclo_7.1 cyclo_7.2 check_5_7
  simp only [spec_5_7, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg3, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul, ← sub_eq_add_neg] at hD
  have hmin := minimalVerlindePoly_eq_of_checkRecipSpec (by omega) (by omega) cyclo_7.1 cyclo_7.2
    check_5_7 ((by norm_num [verlindeScale_def] : (verlindeScale 5 7 : ℤ) = 12005) ▸ recip_5_7)
  simp only [qList_5_7, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg3, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul, ← sub_eq_add_neg] at hmin
  refine ⟨by norm_num [verlindeScale_def], hcard,
    by rw [kMin_eq_of_checkFactorSpec (by omega) (by omega) cyclo_7.1 cyclo_7.2 check_5_7]; decide,
    hD, ?_, irr_cubic (k := 2) (by decide) (by decide), hmin⟩
  rw [widetildeD_eq (by omega) (by omega), resultantSign_of_three_le (by omega), hcard]; norm_num

theorem verlindeSum_five_seven_rec {n : ℕ} (hn : 3 < n) :
    verlindeSum n 5 7 = 70 * verlindeSum (n - 1) 5 7 - 1225 * verlindeSum (n - 2) 5 7 +
      6125 * verlindeSum (n - 3) 5 7 := by
  have hmin : minimalVerlindePoly 5 7 =
      (revCoeffsToPoly [1, -70, 1225, -6125]).map (Int.castRingHom ℝ) := by
    rw [spectral_five_seven.2.2.2.2.2.2, map_revCoeffs_deg3]; simp [sub_eq_add_neg]
  have h := verlindeSum_rec_step (N := 5) (m := 7) (cs := [1, -70, 1225, -6125]) rfl hmin
    (by simpa using hn)
  rw [show ([1, -70, 1225, -6125] : List ℤ).length - 1 = 3 from rfl,
    sum_fin_rev [1, -70, 1225, -6125] [-6125, 1225, -70] hn.le (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, getAt,
    Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, add_zero, zero_add] at h
  rw [h]; norm_num; ring

theorem verlindeSum_five_seven_seeds :
    verlindeSum 1 5 7 = 700 ∧ verlindeSum 2 5 7 = 24500 ∧ verlindeSum 3 5 7 = 1041250 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [seedSum_of_spec (by omega) cyclo_7.1 cyclo_7.2 check_5_7 (by norm_num [verlindeScale_def])
        recip_5_7 (by decide) (by decide)]; norm_cast

/-- Binet formula $V_n(5, 7) = 10 (y_1^n + y_2^n + y_3^n)$ for roots of
$y^3 - 70 y^2 + 1225 y - 6125 = 0$. -/
theorem verlindeSum_five_seven_binet_of_roots {y₁ y₂ y₃ : ℝ}
    (hroots : (X - C y₁) * (X - C y₂) * (X - C y₃) =
      X ^ 3 - C 70 * X ^ 2 + C 1225 * X - C 6125)
    {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 5 7 = 10 * (y₁ ^ n + y₂ ^ n + y₃ ^ n) := by
  have hseed : (verlindeSeedSum spec_5_7 qList_5_7 n : ℝ) =
      10 * (newtonDeg3 (-70) 1225 (-6125) n : ℝ) := by
    simp only [verlindeSeedSum_eq, spec_5_7, qList_5_7, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, newtonPowerSum_deg3]
    push_cast; ring
  rw [seedSum_of_spec (by omega) cyclo_7.1 cyclo_7.2 check_5_7 (by norm_num [verlindeScale_def])
    recip_5_7 (by decide) hn, hseed, sum_three_pow_eq_newtonDeg3 hroots n]; norm_cast

theorem exists_roots_verlindeSum_five_seven_binet :
    ∃ y₁ y₂ y₃ : ℝ,
      (X - C y₁) * (X - C y₂) * (X - C y₃) = X ^ 3 - C 70 * X ^ 2 + C 1225 * X - C 6125 ∧
      ∀ n : ℕ, 1 ≤ n → verlindeSum n 5 7 = 10 * (y₁ ^ n + y₂ ^ n + y₃ ^ n) := by
  obtain ⟨y₁, y₂, y₃, hy⟩ := cubic_splits_of_sign_changes 70 1225 6125 10 20 50
    (by norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  exact ⟨y₁, y₂, y₃, hy, fun _ hn ↦ verlindeSum_five_seven_binet_of_roots hy hn⟩

/-! ### Example $N = 5, m = 8$ -/

private def spec_5_8 : List (List ℤ × ℕ × List (List ℤ)) :=
  [([1, -1024], 5, [[1024]]), ([1, -512], 10, [[512]]), ([1, -256], 10, [[256]]),
   ([1, -1536, 65536], 5, [[-512, 0, 512, 768], [512, 0, -512, 768]])]
private def qList_5_8 : List (List ℤ) := [[1, -20], [1, -40], [1, -80], [1, -480, 6400]]
private def charList_5_8 : List ℤ := [1, -620, 79200, -3648000, 66560000, -409600000]
private lemma check_5_8 : checkFactorSpec 8 5 [0, 0, 0, 1] spec_5_8 = true := by decide
private lemma recip_5_8 : checkRecipSpec 20480 spec_5_8 qList_5_8 = true := by decide
private lemma foldl_qList_5_8 : qList_5_8.foldl mulPolyRev [1] = charList_5_8 := by decide

/-- Spectral invariants, $D_5(w)$, $\widetilde{D}_5(w)$, $\mathbb{Q}$-irreducibility, and
minimal polynomial (factored and expanded) for $(5, 8)$. -/
theorem spectral_five_eight :
    verlindeScale 5 8 = 20480 ∧ alcoveCard 5 8 = 35 ∧ kMin 5 8 = 5 ∧
      verlindePoly 8 5 = (X - C 1024) ^ 5 * (X - C 512) ^ 10 * (X - C 256) ^ 10 *
        (X ^ 2 - C 1536 * X + C 65536) ^ 5 ∧
      widetildeD 8 5 ℝ = X ^ 3256 * verlindePoly 8 5 ^ 24 ∧
      Irreducible (X ^ 2 - C 1536 * X + C 65536 : ℚ[X]) ∧
      minimalVerlindePoly 5 8 =
        (X - C 20) * (X - C 40) * (X - C 80) * (X ^ 2 - C 480 * X + C 6400) ∧
      minimalVerlindePoly 5 8 = X ^ 5 - C 620 * X ^ 4 + C 79200 * X ^ 3 - C 3648000 * X ^ 2 +
        C 66560000 * X - C 409600000 := by
  have hcard : alcoveCard 5 8 = 35 := by rw [alcoveCard_def]; decide
  have hD := verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_eight.1
    cycloAnnih_eight.2 check_5_8
  simp only [spec_5_8, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, map_revCoeffs_deg2, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_assoc] at hD
  have hmin := minimalVerlindePoly_eq_of_checkRecipSpec (by omega) (by omega) cycloAnnih_eight.1
    cycloAnnih_eight.2 check_5_8
    ((by norm_num [verlindeScale_def] : (verlindeScale 5 8 : ℤ) = 20480) ▸ recip_5_8)
  simp only [qList_5_8, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, map_revCoeffs_deg2, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_assoc] at hmin
  refine ⟨by norm_num [verlindeScale_def], hcard,
    by rw [kMin_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_eight.1 cycloAnnih_eight.2
      check_5_8]; decide,
    hD, ?_, irr_quad (k := 3) (by decide) (by decide), hmin,
    by rw [hmin]; simp only [C_ofNat]; ring⟩
  rw [widetildeD_eq (by omega) (by omega), resultantSign_of_three_le (by omega), hcard]; norm_num

private lemma prod_lin_pow_eval_zero_mem (M : List (ℝ × ℕ)) {a : ℝ}
    (h : (M.map fun p : ℝ × ℕ ↦ (X - C p.1) ^ p.2).prod.eval a = 0) : a ∈ M.map Prod.fst := by
  rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff] at h
  simp only [List.mem_map, Prod.exists] at h; rcases h with ⟨_, ⟨x, k, hm, rfl⟩, h0⟩
  simp only [eval_pow, eval_sub, eval_X, eval_C] at h0
  exact List.mem_map.mpr ⟨(x, k), hm, (sub_eq_zero.mp (pow_eq_zero_iff'.mp h0).1).symm⟩

private lemma rootMult_mul_X_sub_C {a : ℝ} {k : ℕ} {Q : ℝ[X]} (hQ : Q.eval a ≠ 0) :
    ((X - C a) ^ k * Q).rootMultiplicity a = k := by
  have hnz : (X - C a) ^ k * Q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) fun h ↦ hQ (by rw [h, eval_zero])
  rw [Polynomial.rootMultiplicity_mul hnz, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero hQ, add_zero]

private lemma spectral_roots_of_prod {m N : ℕ} (L : List (ℝ × ℕ))
    (hP : verlindePoly m N = (L.map fun p : ℝ × ℕ ↦ (X - C p.1) ^ p.2).prod)
    (hnd : (L.map Prod.fst).Nodup) (hpos : ∀ p ∈ L, 0 < p.2) :
    distinctRoots m N = (L.map Prod.fst).toFinset ∧ ∀ p ∈ L, rootMult m N p.1 = p.2 := by
  classical
  have hrm : ∀ (M : List (ℝ × ℕ)), (M.map Prod.fst).Nodup → ∀ p ∈ M,
      (M.map fun q : ℝ × ℕ ↦ (X - C q.1) ^ q.2).prod.rootMultiplicity p.1 = p.2 := by
    intro M; induction M with
    | nil => intro _ _ hp; simp at hp
    | cons q M ih =>
      intro hM p hp; rw [List.map_cons, List.nodup_cons] at hM; rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hp with rfl | hpM
      · exact rootMult_mul_X_sub_C (mt (prod_lin_pow_eval_zero_mem M) hM.1)
      · have hM0 : (M.map fun r : ℝ × ℕ ↦ (X - C r.1) ^ r.2).prod ≠ 0 := List.prod_ne_zero
          fun h ↦ let ⟨r, _, hr⟩ := List.mem_map.mp h; pow_ne_zero _ (X_sub_C_ne_zero r.1) hr
        have h0 : ((X - C q.1) ^ q.2).eval p.1 ≠ 0 := by
          simpa using pow_ne_zero q.2 (sub_ne_zero.mpr fun (h : p.1 = q.1) ↦
            hM.1 (h ▸ List.mem_map.mpr ⟨p, hpM, rfl⟩))
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hM0),
          Polynomial.rootMultiplicity_eq_zero h0, zero_add]; exact ih hM.2 p hpM
  have hdist : distinctRoots m N = (L.map Prod.fst).toFinset := by
    ext r
    have hmem : r ∈ distinctRoots m N ↔ (verlindePoly m N).IsRoot r := by
      rw [verlindePoly_eq_prod_distinctRoots, Polynomial.IsRoot, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff]
      exact ⟨fun hr ↦ ⟨r, hr, by simp [Nat.ne_of_gt (rootMult_pos_iff.mpr hr)]⟩, fun ⟨_, _, h0⟩ ↦
        by simp only [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at h0
           rwa [h0.1]⟩
    rw [hmem, hP, Polynomial.IsRoot, List.mem_toFinset]
    refine ⟨prod_lin_pow_eval_zero_mem L, fun hr ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [Nat.ne_of_gt (hpos p hp)]⟩
  refine ⟨hdist, fun p hp ↦ ?_⟩
  have hmem : p.1 ∈ distinctRoots m N :=
    hdist ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hr : (∏ b ∈ (distinctRoots m N).erase p.1, (X - C b) ^ rootMult m N b).eval p.1 ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro b hb
    simpa using pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)
  have hm := congrArg (Polynomial.rootMultiplicity p.1) (verlindePoly_eq_prod_distinctRoots m N)
  rw [← Finset.mul_prod_erase _ _ hmem, rootMult_mul_X_sub_C hr] at hm
  rw [← hm, hP]; exact hrm L hnd p hp

/-- Explicit distinct spectral roots and multiplicities for $(N, m) = (5, 8)$ (`subsec:N5`). -/
theorem distinctRoots_five_eight :
    distinctRoots 8 5 =
      {1024, 512, 256, 768 + 512 * Real.sqrt 2, 768 - 512 * Real.sqrt 2} ∧
      rootMult 8 5 1024 = 5 ∧ rootMult 8 5 512 = 10 ∧ rootMult 8 5 256 = 10 ∧
      rootMult 8 5 (768 + 512 * Real.sqrt 2) = 5 ∧
      rootMult 8 5 (768 - 512 * Real.sqrt 2) = 5 := by
  have hD := spectral_five_eight.2.2.2.1
  let α := 768 + 512 * Real.sqrt 2
  let β := 768 - 512 * Real.sqrt 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquad : X ^ 2 - C 1536 * X + C 65536 = (X - C α) * (X - C β) := by
    rw [← show α + β = 1536 by ring, ← show α * β = 65536 by
      linear_combination -512 ^ 2 * hsq2]
    simp only [C_add, C_mul]; ring
  have hD_lin : verlindePoly 8 5 =
      ([(1024, 5), (512, 10), (256, 10), (α, 5), (β, 5)].map fun p : ℝ × ℕ ↦
        (X - C p.1) ^ p.2).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hD, hquad, mul_pow]
    simp only [mul_assoc]
  have h1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnd : ([1024, 512, 256, α, β] : List ℝ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_self, and_true]
    refine ⟨⟨by norm_num, by norm_num, ?_, ?_⟩, ⟨by norm_num, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (dsimp only [α, β]; linarith)
  obtain ⟨hdist, hrm⟩ := spectral_roots_of_prod
    [(1024, 5), (512, 10), (256, 10), (α, 5), (β, 5)] hD_lin hnd (by simp)
  exact ⟨by simpa using hdist, hrm (1024, 5) (by simp), hrm (512, 10) (by simp),
    hrm (256, 10) (by simp), hrm (α, 5) (by simp), hrm (β, 5) (by simp)⟩

/-- Order-$5$ minimal recursion and initial seeds for $(N, m) = (5, 8)$. -/
theorem verlindeSum_five_eight_rec {n : ℕ} (hn : 5 < n) :
    verlindeSum n 5 8 =
      620 * verlindeSum (n - 1) 5 8 - 79200 * verlindeSum (n - 2) 5 8 +
        3648000 * verlindeSum (n - 3) 5 8 - 66560000 * verlindeSum (n - 4) 5 8 +
        409600000 * verlindeSum (n - 5) 5 8 := by
  have h := verlindeSum_rec_step (N := 5) (m := 8) (cs := charList_5_8) rfl
    (minPoly_of_fold (by omega) cycloAnnih_eight.1 cycloAnnih_eight.2 check_5_8
      (by norm_num [verlindeScale_def]) recip_5_8 foldl_qList_5_8)
    (by simpa [charList_5_8] using hn)
  rw [show charList_5_8.length - 1 = 5 from rfl,
    sum_fin_rev charList_5_8 [-409600000, 66560000, -3648000, 79200, -620]
      hn.le (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, getAt,
    Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, add_zero, zero_add] at h
  rw [h]; norm_num; ring

theorem verlindeSum_five_eight_seeds :
    verlindeSum 1 5 8 = 7400 ∧ verlindeSum 2 5 8 = 2340000 ∧
      verlindeSum 3 5 8 = 1025360000 ∧ verlindeSum 4 5 8 = 473550400000 ∧
      verlindeSum 5 5 8 = 220465184000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [seedSum_of_spec (by omega) cycloAnnih_eight.1 cycloAnnih_eight.2 check_5_8
        (by norm_num [verlindeScale_def]) recip_5_8 (by decide) (by decide)]; norm_cast

/-- Binet formula for $(N, m) = (5, 8)$. -/
theorem verlindeSum_five_eight_binet {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 5 8 =
      2 * (5 * 20 ^ n + 10 * 40 ^ n + 10 * 80 ^ n +
        5 * (240 - 160 * Real.sqrt 2) ^ n + 5 * (240 + 160 * Real.sqrt 2) ^ n) := by
  have hnewt := add_pow_eq_newtonDeg2 (b := -480) (c := 6400)
    (α := 240 - 160 * Real.sqrt 2) (β := 240 + 160 * Real.sqrt 2)
    (by ring) (by linear_combination -160 ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)) n
  have hseed : (verlindeSeedSum spec_5_8 qList_5_8 n : ℝ) =
      2 * (5 * 20 ^ n + 10 * 40 ^ n + 10 * 80 ^ n + 5 * (newtonDeg2 (-480) 6400 n : ℝ)) := by
    simp only [verlindeSeedSum_eq, spec_5_8, qList_5_8, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, newtonPowerSum_deg1,
      newtonPowerSum_deg2, neg_neg]; push_cast; ring
  rw [seedSum_of_spec (by omega) cycloAnnih_eight.1 cycloAnnih_eight.2 check_5_8
    (by norm_num [verlindeScale_def]) recip_5_8 (by decide) hn, hseed, ← hnewt]; ring

/-! ### Example $N = 5, m = 9$ -/

private def spec_5_9 : List (List ℤ × ℕ × List (List ℤ)) :=
  [([1, -729], 10, [[729]]),
   ([1, -2187, 649539, -4782969], 5,
     [[-648, -324, 0, -324, 324, 729], [324, -324, 0, 648, -648, 729],
      [324, 648, 0, -324, 324, 729]]),
   ([1, -1458, 531441, -43046721], 5,
     [[-243, -243, 0, 0, 0, 486], [243, 0, -243, 243, 486], [243, 0, 0, 243, -243, 486]]),
   ([1, -729, 118098, -4782969], 10,
     [[-162, -81, 0, -81, 81, 243], [81, -81, 0, 162, -162, 243], [81, 162, 0, -81, 81, 243]])]
private def qList_5_9 : List (List ℤ) := [[1, -45], [1, -4455, 492075, -7381125],
  [1, -405, 36450, -820125], [1, -810, 164025, -7381125]]
private def charList_5_9 : List ℤ :=
  [1, -5715, 6688575, -3353491125, 880568212500, -131890370175000, 11743683572812500,
   -625714356960703125, 19306706595380859375, -312768646845169921875, 2010655586861806640625]
private lemma check_5_9 : checkFactorSpec 9 5 [0, 0, 1, 0, 0, 1] spec_5_9 = true := by decide
private lemma recip_5_9 : checkRecipSpec 32805 spec_5_9 qList_5_9 = true := by decide
private lemma foldl_qList_5_9 : qList_5_9.foldl mulPolyRev [1] = charList_5_9 := by decide

/-- Spectral invariants, $D_5(w)$, $\widetilde{D}_5(w)$, and $\mathbb{Q}$-irreducibility of all
three cubics for $(5, 9)$. -/
theorem spectral_five_nine :
    verlindeScale 5 9 = 32805 ∧ alcoveCard 5 9 = 70 ∧ kMin 5 9 = 10 ∧
      verlindePoly 9 5 =
        (X - C 729) ^ 10 * (X ^ 3 - C 2187 * X ^ 2 + C 649539 * X - C 4782969) ^ 5 *
          (X ^ 3 - C 1458 * X ^ 2 + C 531441 * X - C 43046721) ^ 5 *
          (X ^ 3 - C 729 * X ^ 2 + C 118098 * X - C 4782969) ^ 10 ∧
      widetildeD 9 5 ℝ = X ^ 4881 * verlindePoly 9 5 ^ 24 ∧
      Irreducible (X ^ 3 - C 2187 * X ^ 2 + C 649539 * X - C 4782969 : ℚ[X]) ∧
      Irreducible (X ^ 3 - C 1458 * X ^ 2 + C 531441 * X - C 43046721 : ℚ[X]) ∧
      Irreducible (X ^ 3 - C 729 * X ^ 2 + C 118098 * X - C 4782969 : ℚ[X]) := by
  have hcard : alcoveCard 5 9 = 70 := by rw [alcoveCard_def]; decide
  have hD := verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_nine.1
    cycloAnnih_nine.2 check_5_9
  simp only [spec_5_9, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, map_revCoeffs_deg3, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_assoc] at hD
  refine ⟨by norm_num [verlindeScale_def], hcard,
    by rw [kMin_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_nine.1 cycloAnnih_nine.2
      check_5_9]; decide,
    hD, ?_, irr_cubic (k := 5) (by decide) (by decide), irr_cubic (k := 2) (by decide) (by decide),
    irr_cubic (k := 2) (by decide) (by decide)⟩
  rw [widetildeD_eq (by omega) (by omega), resultantSign_of_three_le (by omega), hcard]; norm_num

private lemma minimalVerlindePoly_five_nine_charList :
    minimalVerlindePoly 5 9 = (revCoeffsToPoly charList_5_9).map (Int.castRingHom ℝ) :=
  minPoly_of_fold (by omega) cycloAnnih_nine.1 cycloAnnih_nine.2 check_5_9
    (by norm_num [verlindeScale_def]) recip_5_9 foldl_qList_5_9

/-- Degree-$10$ minimal characteristic polynomial for $(N, m) = (5, 9)$. -/
theorem minimalVerlindePoly_five_nine :
    minimalVerlindePoly 5 9 =
      X ^ 10 - C 5715 * X ^ 9 + C 6688575 * X ^ 8 - C 3353491125 * X ^ 7 +
        C 880568212500 * X ^ 6 - C 131890370175000 * X ^ 5 +
        C 11743683572812500 * X ^ 4 - C 625714356960703125 * X ^ 3 +
        C 19306706595380859375 * X ^ 2 - C 312768646845169921875 * X +
        C 2010655586861806640625 := by
  rw [minimalVerlindePoly_five_nine_charList]
  simp [C_ofNat, charList_5_9, revCoeffsToPoly_cons, revCoeffsToPoly_nil]; ring

/-- Order-$10$ minimal recursion, ten initial seeds, and independent check of $V_{11}(5, 9)$. -/
theorem verlindeSum_five_nine_rec {n : ℕ} (hn : 10 < n) :
    verlindeSum n 5 9 =
      5715 * verlindeSum (n - 1) 5 9 - 6688575 * verlindeSum (n - 2) 5 9 +
        3353491125 * verlindeSum (n - 3) 5 9 - 880568212500 * verlindeSum (n - 4) 5 9 +
        131890370175000 * verlindeSum (n - 5) 5 9 - 11743683572812500 * verlindeSum (n - 6) 5 9 +
        625714356960703125 * verlindeSum (n - 7) 5 9 -
        19306706595380859375 * verlindeSum (n - 8) 5 9 +
        312768646845169921875 * verlindeSum (n - 9) 5 9 -
        2010655586861806640625 * verlindeSum (n - 10) 5 9 := by
  have h := verlindeSum_rec_step (N := 5) (m := 9) (cs := charList_5_9) rfl
    minimalVerlindePoly_five_nine_charList (by simpa [charList_5_9] using hn)
  rw [show charList_5_9.length - 1 = 10 from rfl,
    sum_fin_rev charList_5_9 [2010655586861806640625, -312768646845169921875,
      19306706595380859375, -625714356960703125, 11743683572812500, -131890370175000,
      880568212500, -3353491125, 6688575, -5715] hn.le (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, getAt,
    Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, add_zero, zero_add] at h
  rw [h]; norm_num; ring

theorem verlindeSum_five_nine_seeds :
    verlindeSum 1 5 9 = 65700 ∧ verlindeSum 2 5 9 = 196141500 ∧
      verlindeSum 3 5 9 = 821988506250 ∧ verlindeSum 4 5 9 = 3556177391587500 ∧
      verlindeSum 5 5 9 = 15434912848584656250 ∧
      verlindeSum 6 5 9 = 67016244398814991406250 ∧
      verlindeSum 7 5 9 = 290987216868070298404687500 ∧
      verlindeSum 8 5 9 = 1263484301865900564451992187500 ∧
      verlindeSum 9 5 9 = 5486129342184888764351570039062500 ∧
      verlindeSum 10 5 9 = 23821124815261353542519236156347656250 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [seedSum_of_spec (by omega) cycloAnnih_nine.1 cycloAnnih_nine.2 check_5_9
        (by norm_num [verlindeScale_def]) recip_5_9 (by decide) (by decide)]; norm_cast

theorem verlindeSum_eleven_five_nine :
    verlindeSum 11 5 9 = 103432849797672199075728589595006835937500 := by
  have h := verlindeSum_five_nine_rec (n := 11) (by decide)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := verlindeSum_five_nine_seeds
  norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10] at h; exact h

/-- Binet formula for $(N, m) = (5, 9)$ and existence of real cubic roots. -/
theorem verlindeSum_five_nine_binet_of_roots {α₁ α₂ α₃ β₁ β₂ β₃ γ₁ γ₂ γ₃ : ℝ}
    (hα : (X - C α₁) * (X - C α₂) * (X - C α₃) =
      X ^ 3 - C 4455 * X ^ 2 + C 492075 * X - C 7381125)
    (hβ : (X - C β₁) * (X - C β₂) * (X - C β₃) =
      X ^ 3 - C 405 * X ^ 2 + C 36450 * X - C 820125)
    (hγ : (X - C γ₁) * (X - C γ₂) * (X - C γ₃) =
      X ^ 3 - C 810 * X ^ 2 + C 164025 * X - C 7381125)
    {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 5 9 =
      2 * (10 * 45 ^ n + 5 * (α₁ ^ n + α₂ ^ n + α₃ ^ n) +
        5 * (β₁ ^ n + β₂ ^ n + β₃ ^ n) + 10 * (γ₁ ^ n + γ₂ ^ n + γ₃ ^ n)) := by
  have hseed : (verlindeSeedSum spec_5_9 qList_5_9 n : ℝ) =
      2 * (10 * 45 ^ n + 5 * (newtonDeg3 (-4455) 492075 (-7381125) n : ℝ) +
        5 * (newtonDeg3 (-405) 36450 (-820125) n : ℝ) +
        10 * (newtonDeg3 (-810) 164025 (-7381125) n : ℝ)) := by
    simp only [verlindeSeedSum_eq, spec_5_9, qList_5_9, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, newtonPowerSum_deg1,
      newtonPowerSum_deg3, neg_neg]; push_cast; ring
  rw [seedSum_of_spec (by omega) cycloAnnih_nine.1 cycloAnnih_nine.2 check_5_9
    (by norm_num [verlindeScale_def]) recip_5_9 (by decide) hn, hseed,
    sum_three_pow_eq_newtonDeg3 hα n, sum_three_pow_eq_newtonDeg3 hβ n,
    sum_three_pow_eq_newtonDeg3 hγ n]; norm_cast

theorem exists_roots_verlindeSum_five_nine_binet :
    ∃ α₁ α₂ α₃ β₁ β₂ β₃ γ₁ γ₂ γ₃ : ℝ,
      (X - C α₁) * (X - C α₂) * (X - C α₃) =
        X ^ 3 - C 4455 * X ^ 2 + C 492075 * X - C 7381125 ∧
      (X - C β₁) * (X - C β₂) * (X - C β₃) =
        X ^ 3 - C 405 * X ^ 2 + C 36450 * X - C 820125 ∧
      (X - C γ₁) * (X - C γ₂) * (X - C γ₃) =
        X ^ 3 - C 810 * X ^ 2 + C 164025 * X - C 7381125 ∧
      ∀ n : ℕ, 1 ≤ n →
        verlindeSum n 5 9 =
          2 * (10 * 45 ^ n + 5 * (α₁ ^ n + α₂ ^ n + α₃ ^ n) +
            5 * (β₁ ^ n + β₂ ^ n + β₃ ^ n) + 10 * (γ₁ ^ n + γ₂ ^ n + γ₃ ^ n)) := by
  obtain ⟨α₁, α₂, α₃, hα⟩ := cubic_splits_of_sign_changes 4455 492075 7381125 18 96 4343
    (by norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  obtain ⟨β₁, β₂, β₃, hβ⟩ := cubic_splits_of_sign_changes 405 36450 820125 35 82 289
    (by norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  obtain ⟨γ₁, γ₂, γ₃, hγ⟩ := cubic_splits_of_sign_changes 810 164025 7381125 64 224 524
    (by norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  exact ⟨α₁, α₂, α₃, β₁, β₂, β₃, γ₁, γ₂, γ₃, hα, hβ, hγ,
    fun _ hn ↦ verlindeSum_five_nine_binet_of_roots hα hβ hγ hn⟩

/-! ### Example $N = 5, m = 10$ (`eq:binet-5-10`, `eq:Vn5,10`) -/

private def spec_5_10 : List (List ℤ × ℕ × List (List ℤ)) :=
  [([1, -125], 5, [[125]]), ([1, -400], 10, [[400]]), ([1, -3125], 1, [[3125]]),
   ([1, -450, 625], 5, [[-200, 200, 0, 325], [200, -200, 0, 125]]),
   ([1, -300, 10000], 20, [[-100, 100, 0, 200], [100, -100, 0, 100]]),
   ([1, -700, 10000], 10, [[-300, 300, 0, 500], [300, -300, 0, 200]]),
   ([1, -1200, 160000], 10, [[-400, 400, 0, 800], [400, -400, 0, 400]]),
   ([1, -1500, 250000], 10, [[-500, 500, 0, 1000], [500, -500, 0, 500]])]
private def qList_5_10 : List (List ℤ) := [[1, -400], [1, -125], [1, -16], [1, -36000, 4000000],
  [1, -1500, 250000], [1, -3500, 250000], [1, -375, 15625], [1, -300, 10000]]
private lemma check_5_10 : checkFactorSpec 10 5 [-1, 1, -1, 1] spec_5_10 = true := by decide
private lemma recip_5_10 : checkRecipSpec 50000 spec_5_10 qList_5_10 = true := by decide

private lemma seedSum_five_ten_newton (n : ℕ) (hn : 1 ≤ n) :
    verlindeSum n 5 10 =
      2 * (5 * 400 ^ n + 10 * 125 ^ n + 16 ^ n +
        5 * (newtonDeg2 (-36000) 4000000 n : ℝ) + 20 * (newtonDeg2 (-1500) 250000 n : ℝ) +
        10 * (newtonDeg2 (-3500) 250000 n : ℝ) + 10 * (newtonDeg2 (-375) 15625 n : ℝ) +
        10 * (newtonDeg2 (-300) 10000 n : ℝ)) := by
  rw [seedSum_of_spec (by omega) cycloAnnih_ten.1 cycloAnnih_ten.2 check_5_10
    (by norm_num [verlindeScale_def]) recip_5_10 (by decide) hn]
  simp only [verlindeSeedSum_eq, spec_5_10, qList_5_10, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, newtonPowerSum_deg1,
    newtonPowerSum_deg2, neg_neg]; push_cast; ring

/-- Spectral invariants, $D_5(w)$, and $\mathbb{Q}$-irreducibility of all five quadratics for
$(5, 10)$. -/
theorem spectral_five_ten :
    verlindeScale 5 10 = 50000 ∧ alcoveCard 5 10 = 126 ∧ kMin 5 10 = 13 ∧
      verlindePoly 10 5 =
        (X - C 125) ^ 5 * (X - C 400) ^ 10 * (X - C 3125) *
          (X ^ 2 - C 450 * X + C 625) ^ 5 * (X ^ 2 - C 300 * X + C 10000) ^ 20 *
          (X ^ 2 - C 700 * X + C 10000) ^ 10 * (X ^ 2 - C 1200 * X + C 160000) ^ 10 *
          (X ^ 2 - C 1500 * X + C 250000) ^ 10 ∧
      Irreducible (X ^ 2 - C 450 * X + C 625 : ℚ[X]) ∧
      Irreducible (X ^ 2 - C 300 * X + C 10000 : ℚ[X]) ∧
      Irreducible (X ^ 2 - C 700 * X + C 10000 : ℚ[X]) ∧
      Irreducible (X ^ 2 - C 1200 * X + C 160000 : ℚ[X]) ∧
      Irreducible (X ^ 2 - C 1500 * X + C 250000 : ℚ[X]) := by
  have hD := verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_ten.1
    cycloAnnih_ten.2 check_5_10
  simp only [spec_5_10, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pow_one, map_revCoeffs_deg1, map_revCoeffs_deg2, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_assoc] at hD
  exact ⟨by norm_num [verlindeScale_def], by rw [alcoveCard_def]; decide,
    by rw [kMin_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_ten.1 cycloAnnih_ten.2
      check_5_10]; decide,
    hD, irr_quad (k := 3) (by decide) (by decide), irr_quad (k := 3) (by decide) (by decide),
    irr_quad (k := 7) (by decide) (by decide), irr_quad (k := 3) (by decide) (by decide),
    irr_quad (k := 3) (by decide) (by decide)⟩

/-- Explicit Binet formula `eq:binet-5-10` for $V_n(5, 10)$ ($n \ge 1$). -/
theorem verlindeSum_five_ten_binet {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 5 10 =
      2 * (5 * 400 ^ n + 10 * 125 ^ n + 16 ^ n +
        5 * ((18000 + 8000 * Real.sqrt 5) ^ n + (18000 - 8000 * Real.sqrt 5) ^ n) +
        20 * ((750 + 250 * Real.sqrt 5) ^ n + (750 - 250 * Real.sqrt 5) ^ n) +
        10 * ((1750 + 750 * Real.sqrt 5) ^ n + (1750 - 750 * Real.sqrt 5) ^ n) +
        10 * (((375 + 125 * Real.sqrt 5) / 2) ^ n + ((375 - 125 * Real.sqrt 5) / 2) ^ n) +
        10 * ((150 + 50 * Real.sqrt 5) ^ n + (150 - 50 * Real.sqrt 5) ^ n)) := by
  rw [show (375 + 125 * Real.sqrt 5) / 2 = 375 / 2 + 125 / 2 * Real.sqrt 5 by ring,
    show (375 - 125 * Real.sqrt 5) / 2 = 375 / 2 - 125 / 2 * Real.sqrt 5 by ring,
    seedSum_five_ten_newton n hn,
    ← p5 (-36000) 4000000 18000 8000 (by norm_num) (by norm_num) n,
    ← p5 (-1500) 250000 750 250 (by norm_num) (by norm_num) n,
    ← p5 (-3500) 250000 1750 750 (by norm_num) (by norm_num) n,
    ← p5 (-375) 15625 (375 / 2) (125 / 2) (by norm_num) (by norm_num) n,
    ← p5 (-300) 10000 150 50 (by norm_num) (by norm_num) n]

/-- Closed-form Lucas identity `eq:Vn5,10` for $V_n(5, 10)$ ($n \ge 1$). -/
theorem verlindeSum_five_ten_lucas {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 5 10 =
      2 * (5 * 400 ^ n + 10 * 125 ^ n + 16 ^ n +
        5 * 2000 ^ n * (Nat.lucas (6 * n) : ℝ) +
        10 * 500 ^ n * (Nat.lucas (4 * n) : ℝ) +
        (20 * 500 ^ n + 10 * 125 ^ n + 10 * 100 ^ n) * (Nat.lucas (2 * n) : ℝ)) := by
  have h6 := newtonDeg2_eq_pow_mul_lucas (by simp) (by simp) lucas_six_mul_step (s := 2000) n
  have h4 := newtonDeg2_eq_pow_mul_lucas (by simp) (by simp) lucas_four_mul_step (s := 500) n
  have h2a := n2L2 500 n; have h2b := n2L2 125 n; have h2c := n2L2 100 n
  norm_num at h6 h4 h2a h2b h2c
  rw [seedSum_five_ten_newton n hn, h6, h4, h2a, h2b, h2c]; push_cast; ring

end Papers.arxiv_2609_36088
