module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19898.QRealNumbers

/-!
# Jouteur's `PGL(2, ℤ)` Symmetries for `q`-Irrational Numbers

This module formalizes Jouteur's `PGL(2, ℤ)` symmetries `\eqref{inv3}` for `[-x]_q` and `[1 / x]_q`
from Section 2.1 of Emmanuel Pedon, *Analytical properties of `q`-metallic
numbers* (`arXiv:2604.19898v2`), proved for all irrational `x ∈ ℝ`, together with explicit
counterexamples at `x = 1`. All proofs hold under standard Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`, `\eqref{inv3}`, L485–489):
  - `isUnit_qVar_sub_one_mul_qReal_add_one`, `qReal_neg_of_irrational`,
    `isUnit_qVar_mul_qReal_add_one_sub_qVar`, `qReal_inv_of_irrational`,
    `qReal_neg_one_ne_mobiusNeg`, `qReal_inv_one_ne_mobiusInv`.

## Formalization notes

* `\eqref{inv3}` (`arXiv:2604.19898v2`, Section 2.1, item 3, L485–489): stated in passing
  after `"for any x ∈ ℝ"` for `\eqref{inv1}`–`\eqref{inv2}`, Jouteur's `PGL(2, ℤ)` involutions
  hold for all irrational `x ∈ ℝ`, whereas at rational points such as `x = 1` the two
  continued-fraction lifts differ (`qReal_neg_one_ne_mobiusNeg`, `qReal_inv_one_ne_mobiusInv`).
-/

public section

namespace Papers.arxiv_2604_19898

open scoped PowerSeries

/-! ### Jouteur's `PGL(2, ℤ)` symmetries `\eqref{inv3}` (`Irrational x`) & `x = 1` -/

private noncomputable def qR : LaurentSeries ℚ := laurentToRat qVar

private lemma qR_ne : qR ≠ 0 := laurentToRat_ne_zero_of_isUnit isUnit_qVar

private lemma q1R_ne : (1 - qR : LaurentSeries ℚ) ≠ 0 := by
  simpa only [qR, map_sub, map_one] using laurentToRat_ne_zero_of_isUnit isUnit_one_sub_qVar

private noncomputable def qIntR (n : ℕ) : LaurentSeries ℚ :=
  laurentToRat (qIntNat n : LaurentSeries ℤ)

@[simp] private lemma qIntR_zero : qIntR 0 = 0 := by simp [qIntR]

private lemma qIntR_eq (c : ℕ) : qIntR c = (1 - qR ^ (c : ℤ)) / (1 - qR) := by
  have h := congrArg laurentToRat (qIntZ_eq_div (c : ℤ))
  rwa [qIntZ_natCast, laurentToRat_div_of_isUnit _ isUnit_one_sub_qVar, map_sub, map_one,
    laurentToRat_zpow_of_isUnit isUnit_qVar, map_sub, map_one] at h

private noncomputable def v2 (x y : LaurentSeries ℚ) : Fin 2 → LaurentSeries ℚ :=
  fun i ↦ if i = 0 then x else y

@[simp] private lemma v2_zero (x y : LaurentSeries ℚ) : v2 x y 0 = x := by simp [v2]

@[simp] private lemma v2_one (x y : LaurentSeries ℚ) : v2 x y 1 = y := by simp [v2]

private noncomputable def m2 (a b c d : LaurentSeries ℚ) :
    Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ) :=
  Matrix.of fun i j ↦ if i = 0 then if j = 0 then a else b else if j = 0 then c else d

private lemma m2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : LaurentSeries ℚ) :
    m2 a₁ b₁ c₁ d₁ * m2 a₂ b₂ c₂ d₂ =
      m2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma m2_smul (s a b c d : LaurentSeries ℚ) :
    s • m2 a b c d = m2 (s * a) (s * b) (s * c) (s * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2]

private lemma m2_mulVec (a b c d x y : LaurentSeries ℚ) :
    (m2 a b c d).mulVec (v2 x y) = v2 (a * x + b * y) (c * x + d * y) := by
  ext i; fin_cases i <;> simp [v2, m2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma ratio_smul {s : LaurentSeries ℚ} (hs : s ≠ 0) (v : Fin 2 → LaurentSeries ℚ) :
    (s • v) 0 / (s • v) 1 = v 0 / v 1 := by
  simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]

private lemma ratio_mulVec_div (M : Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ))
    {v : Fin 2 → LaurentSeries ℚ} (hv : v 1 ≠ 0) :
    M.mulVec (v2 (v 0 / v 1) 1) 0 / M.mulVec (v2 (v 0 / v 1) 1) 1 =
      M.mulVec v 0 / M.mulVec v 1 := by
  have hsc : v 1 • v2 (v 0 / v 1) 1 = v := by
    ext i; fin_cases i <;> simp [v2, mul_div_cancel₀ _ hv]
  conv_rhs => rw [← hsc, Matrix.mulVec_smul]
  exact (ratio_smul hv _).symm

private lemma ratio_mulVec_div' (M : Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ))
    {v : Fin 2 → LaurentSeries ℚ} (hv : v 0 ≠ 0) :
    M.mulVec (v2 1 (v 1 / v 0)) 0 / M.mulVec (v2 1 (v 1 / v 0)) 1 =
      M.mulVec v 0 / M.mulVec v 1 := by
  have hsc : v 0 • v2 1 (v 1 / v 0) = v := by
    ext i; fin_cases i <;> simp [v2, mul_div_cancel₀ _ hv]
  conv_rhs => rw [← hsc, Matrix.mulVec_smul]
  exact (ratio_smul hv _).symm

private noncomputable def matE (c : ℕ) := m2 (qIntR c) (qR ^ c) 1 0

private noncomputable def matO (c : ℕ) := m2 (qR ^ (1 - (c : ℤ)) * qIntR c) (qR ^ (-(c : ℤ))) 1 0

private noncomputable def matJodd := m2 1 (qR - 1) (1 - qR) qR

private noncomputable def matJeven := m2 qR (1 - qR) (qR - 1) 1

private noncomputable def matTneg := m2 (-1) (1 - qR⁻¹) (qR - 1) 1

private noncomputable def matShift := m2 1 (-1) 0 qR

private noncomputable def matOE : List ℕ → Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ)
  | [] | [_] => 1
  | c :: d :: rest => matO c * matE d * matOE rest

private lemma zpow_one_sub_eq (c : ℕ) : qR ^ (1 - (c : ℤ)) = qR * (qR ^ (c : ℤ))⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ qR_ne, zpow_one, zpow_neg]

private lemma zpow_one_sub_succ (k : ℕ) : qR ^ (1 - ((k + 1 : ℕ) : ℤ)) = (qR ^ (k : ℤ))⁻¹ := by
  rw [show (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) by omega, zpow_neg]

private lemma zpow_neg_succ (k : ℕ) : qR ^ (-((k + 1 : ℕ) : ℤ)) = qR⁻¹ * (qR ^ (k : ℤ))⁻¹ := by
  rw [show -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) by omega, zpow_add₀ qR_ne, zpow_neg_one, zpow_neg]

private lemma zpow_nat_succ (k : ℕ) : qR ^ ((k + 1 : ℕ) : ℤ) = qR * qR ^ (k : ℤ) := by
  rw [Nat.cast_add, Nat.cast_one, zpow_add₀ qR_ne, zpow_one, mul_comm]

private lemma matE_mul_matJeven (c : ℕ) :
    matE c * matJeven = qR ^ (c : ℤ) • (matJodd * matO c) := by
  simp only [matE, matJeven, matJodd, matO, m2_mul, m2_smul, qIntR_eq, ← zpow_natCast qR c,
    zpow_neg, zpow_one_sub_eq]
  congr 1 <;> field_simp [qR_ne, q1R_ne, zpow_ne_zero c qR_ne] <;> ring

private lemma matJeven_mul_matE (c : ℕ) :
    matJeven * matE c = qR ^ (c : ℤ) • (matO c * matJodd) := by
  simp only [matE, matJeven, matJodd, matO, m2_mul, m2_smul, qIntR_eq, ← zpow_natCast qR c,
    zpow_neg, zpow_one_sub_eq]
  congr 1 <;> field_simp [qR_ne, q1R_ne, zpow_ne_zero c qR_ne] <;> ring

private lemma matJodd_mul_matO (c : ℕ) :
    matJodd * matO c = qR ^ (-(c : ℤ)) • (matE c * matJeven) := by
  rw [matE_mul_matJeven c, smul_smul, ← zpow_add₀ qR_ne, neg_add_cancel, zpow_zero, one_smul]

private lemma push_matJodd_step (b c p : ℕ) :
    (matO b * matJodd) * (matO c * matE p) =
      (qR ^ (-(c : ℤ)) * qR ^ (p : ℤ)) • ((matO b * matE c) * (matO p * matJodd)) := by
  calc (matO b * matJodd) * (matO c * matE p)
      = matO b * (matJodd * matO c) * matE p := by simp only [mul_assoc]
    _ = qR ^ (-(c : ℤ)) • (matO b * matE c * (matJeven * matE p)) := by
          rw [matJodd_mul_matO c]; simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            mul_assoc]
    _ = _ := by rw [matJeven_mul_matE p, Algebra.mul_smul_comm, smul_smul, mul_assoc]

private lemma push_matJodd :
    ∀ (j : ℕ) (b c : ℕ) {v : List ℕ} (d : ℕ), v.length = 2 * j →
      ∃ s : LaurentSeries ℚ, s ≠ 0 ∧
        (matO b * matJodd) * matOE (c :: v ++ [d]) =
          s • (matOE (b :: c :: v) * (matO d * matJodd))
  | 0, b, c, v, d, hv => by
    rw [List.eq_nil_of_length_eq_zero hv]; simp only [List.singleton_append, matOE, mul_one]
    exact ⟨qR ^ (-(c : ℤ)) * qR ^ (d : ℤ),
      mul_ne_zero (zpow_ne_zero _ qR_ne) (zpow_ne_zero _ qR_ne), push_matJodd_step b c d⟩
  | j + 1, b, c, v, d, hv => by
    obtain ⟨p, q, v', rfl⟩ : ∃ p q v', v = p :: q :: v' := by
      rcases v with _ | ⟨p, _ | ⟨q, v'⟩⟩ <;> simp at hv <;> [omega; exact ⟨p, q, v', rfl⟩]
    obtain ⟨s', hs', hrec⟩ := push_matJodd j p q d (v := v') (by simp at hv; omega)
    refine ⟨qR ^ (-(c : ℤ)) * qR ^ (p : ℤ) * s',
      mul_ne_zero (mul_ne_zero (zpow_ne_zero _ qR_ne) (zpow_ne_zero _ qR_ne)) hs', ?_⟩
    rw [List.cons_append, List.cons_append, matOE, matOE, ← mul_assoc, push_matJodd_step b c p,
      Algebra.smul_mul_assoc, mul_assoc, hrec, Algebra.mul_smul_comm, smul_smul, ← mul_assoc]

private lemma base_matTneg_one (a₂ : ℕ) :
    matTneg * (matE 0 * (matO 1 * matE a₂)) =
      qR ^ ((a₂ : ℤ) - 1) • ((matShift * matE 0) * (matO (a₂ + 1) * matJodd)) := by
  have ha3 : qR ^ ((a₂ : ℤ) - 1) = qR⁻¹ * qR ^ (a₂ : ℤ) := by
    rw [sub_eq_add_neg, zpow_add₀ qR_ne, zpow_neg_one, mul_comm]
  simp only [matTneg, matE, matO, matShift, matJodd, m2_mul, m2_smul, qIntR_eq, Nat.cast_zero,
    pow_zero, mul_one, one_mul, zero_mul, add_zero, zero_add, zpow_zero,
    show (1 - (1 : ℤ)) = 0 by omega, show ((1 : ℕ) : ℤ) = 1 by rfl, zpow_one,
    ← zpow_natCast qR a₂, zpow_one_sub_succ, zpow_neg_succ, zpow_nat_succ, ha3]
  congr 1 <;> field_simp [qR_ne, q1R_ne, zpow_ne_zero a₂ qR_ne] <;> ring

private lemma base_matTneg_succ (d a₂ : ℕ) :
    matTneg * (matE 0 * (matO (d + 1) * matE a₂)) =
      (qR ^ (a₂ : ℤ) * qR⁻¹ * qR ^ (-(d : ℤ))) •
        ((matShift * matE 0) * ((matO 1 * matE d) * (matO a₂ * matJodd))) := by
  simp only [matTneg, matE, matO, matShift, matJodd, m2_mul, m2_smul, qIntR_eq, Nat.cast_zero,
    pow_zero, mul_one, one_mul, zero_mul, add_zero, zero_add, zpow_zero,
    show (1 - (1 : ℤ)) = 0 by omega, show ((1 : ℕ) : ℤ) = 1 by rfl, zpow_one,
    ← zpow_natCast qR d, ← zpow_natCast qR a₂, zpow_neg, zpow_one_sub_succ, zpow_nat_succ,
    zpow_one_sub_eq]
  congr 1 <;> field_simp [qR_ne, q1R_ne, zpow_ne_zero d qR_ne, zpow_ne_zero a₂ qR_ne] <;> ring

private noncomputable def psToRat (f : PowerSeries ℤ) : LaurentSeries ℚ :=
  laurentToRat (f : LaurentSeries ℤ)

@[simp] private lemma psToRat_one : psToRat 1 = 1 := by simp [psToRat]

@[simp] private lemma psToRat_add (f g : PowerSeries ℤ) :
    psToRat (f + g) = psToRat f + psToRat g := by simp [psToRat]

@[simp] private lemma psToRat_sub (f g : PowerSeries ℤ) :
    psToRat (f - g) = psToRat f - psToRat g := by simp [psToRat]

@[simp] private lemma psToRat_mul (f g : PowerSeries ℤ) :
    psToRat (f * g) = psToRat f * psToRat g := by simp [psToRat]

@[simp] private lemma psToRat_X : psToRat PowerSeries.X = qR := by
  dsimp [psToRat]; rw [coe_X_eq_qVar]; rfl

@[simp] private lemma psToRat_pow (f : PowerSeries ℤ) (n : ℕ) :
    psToRat (f ^ n) = psToRat f ^ n := by simp [psToRat]

@[simp] private lemma psToRat_qIntNat (n : ℕ) : psToRat (qIntNat n) = qIntR n := rfl

private lemma psToRat_invOfUnit {f : PowerSeries ℤ} (hf : PowerSeries.constantCoeff f = 1) :
    psToRat (PowerSeries.invOfUnit f 1) = (psToRat f)⁻¹ := by
  dsimp [psToRat]; rw [coe_powerSeries_invOfUnit hf, laurentToRat_inv_of_isUnit (isUnit_coe_ps hf)]

private lemma psToRat_qTwoStep (c d : ℕ) (t : PowerSeries ℤ) :
    ((matO c * matE d).mulVec (v2 1 (psToRat t))) 0 ≠ 0 ∧
      psToRat (qTwoStep c d t) = ((matO c * matE d).mulVec (v2 1 (psToRat t))) 1 /
        ((matO c * matE d).mulVec (v2 1 (psToRat t))) 0 := by
  set u := qIntNat d + PowerSeries.X ^ d * t; set D := 1 + PowerSeries.X * qIntNat c * u
  have hD_ps : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [D]
  have hpc : qR ^ (-(c : ℤ)) * qR ^ (c : ℤ) = 1 := by
    rw [← zpow_add₀ qR_ne, neg_add_cancel, zpow_zero]
  have hpc1 : qR ^ (1 - (c : ℤ)) = qR ^ (-(c : ℤ)) * qR := by
    rw [sub_eq_add_neg, add_comm, zpow_add₀ qR_ne, zpow_one]
  have hact : (matO c * matE d).mulVec (v2 1 (psToRat t)) =
      v2 (qR ^ (-(c : ℤ)) * psToRat D) (qR ^ (-(c : ℤ)) * (qR ^ (c : ℤ) * psToRat u)) := by
    simp only [matO, matE, m2_mul, m2_mulVec,
      show psToRat D = 1 + qR * qIntR c * psToRat u by simp [D],
      show psToRat u = qIntR d + qR ^ d * psToRat t by simp [u], mul_one, hpc1]
    congr 1; · ring
    · rw [← mul_assoc (qR ^ (-(c : ℤ))), hpc, one_mul]; ring
  rw [hact]; have hc_ne : qR ^ (-(c : ℤ)) ≠ 0 := zpow_ne_zero _ qR_ne
  refine ⟨by simpa only [v2_zero, psToRat] using
    mul_ne_zero hc_ne (laurentToRat_ne_zero_of_isUnit (isUnit_coe_ps hD_ps)), ?_⟩
  simp only [v2_zero, v2_one]
  rw [qTwoStep_def, psToRat_mul, psToRat_mul, psToRat_pow, psToRat_X, psToRat_invOfUnit hD_ps,
    zpow_natCast, mul_div_mul_left _ _ hc_ne, div_eq_mul_inv]

private lemma matE_zero_mulVec (v : Fin 2 → LaurentSeries ℚ) :
    (matE 0).mulVec v = v2 (v 1) (v 0) := by
  ext i; fin_cases i <;> simp [v2, matE, m2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma psToRat_qEvenFold :
    ∀ (m : ℕ) {l : List ℕ} (t : PowerSeries ℤ), l.length = 2 * m →
      ((matE 0 * matOE l).mulVec (v2 1 (psToRat t))) 1 ≠ 0 ∧
        psToRat (qEvenFold l t) = ((matE 0 * matOE l).mulVec (v2 1 (psToRat t))) 0 /
          ((matE 0 * matOE l).mulVec (v2 1 (psToRat t))) 1
  | 0, l, t, hlen => by
    rw [List.eq_nil_of_length_eq_zero hlen]; simp [matOE, matE_zero_mulVec]
  | m + 1, l, t, hlen => by
    obtain ⟨c, d, rest, rfl⟩ : ∃ c d rest, l = c :: d :: rest := by
      rcases l with _ | ⟨c, _ | ⟨d, rest⟩⟩ <;> simp at hlen <;> [omega; exact ⟨c, d, rest, rfl⟩]
    obtain ⟨ih_ne, ih_eq⟩ := psToRat_qEvenFold m (l := rest) t (by simp at hlen; omega)
    set w := (matOE rest).mulVec (v2 1 (psToRat t))
    set u := (matE 0 * matOE rest).mulVec (v2 1 (psToRat t))
    have hu : u = v2 (w 1) (w 0) := by
      simpa only [u, w, Matrix.mulVec_mulVec] using matE_zero_mulVec w
    have h0 : u 0 = w 1 := by simp only [hu, v2_zero]
    have h1 : u 1 = w 0 := by simp only [hu, v2_one]
    have hu_swap : w = u 1 • v2 1 (psToRat (qEvenFold rest t)) := by
      funext i; fin_cases i
      · simp [v2, h1]
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, v2_one, ih_eq, h0, h1]
        exact (mul_div_cancel₀ _ (h1 ▸ ih_ne)).symm
    obtain ⟨htwo1, htwo2⟩ := psToRat_qTwoStep c d (qEvenFold rest t)
    have hact_eq : (matE 0 * matOE (c :: d :: rest)).mulVec (v2 1 (psToRat t)) =
        u 1 • v2 (((matO c * matE d).mulVec (v2 1 (psToRat (qEvenFold rest t)))) 1)
                 (((matO c * matE d).mulVec (v2 1 (psToRat (qEvenFold rest t)))) 0) := by
      change (matE 0 * (matO c * matE d * matOE rest)).mulVec (v2 1 (psToRat t)) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change (matE 0).mulVec ((matO c * matE d).mulVec w) = _
      rw [hu_swap, Matrix.mulVec_smul, Matrix.mulVec_smul, matE_zero_mulVec]
    rw [hact_eq]
    exact ⟨by simp [mul_ne_zero ih_ne htwo1],
      by rw [qEvenFold_cons_cons, htwo2]; simp [mul_div_mul_left _ _ ih_ne]⟩

private noncomputable def tailAfterMatOJ (d : ℕ) (t : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.X ^ d * (1 + (PowerSeries.X - 1) * t) *
    PowerSeries.invOfUnit
      (1 + PowerSeries.X ^ 2 * qIntNat (d - 1) + PowerSeries.X ^ (d + 1) * t) 1

private lemma matO_mul_matJodd_act {d : ℕ} (hd : 1 ≤ d) (t : PowerSeries ℤ) :
    let v := (matO d * matJodd).mulVec (v2 1 (psToRat t))
    v 0 ≠ 0 ∧ v 1 / v 0 = psToRat (tailAfterMatOJ d t) := by
  set A : PowerSeries ℤ := 1 + PowerSeries.X ^ 2 * qIntNat (d - 1) + PowerSeries.X ^ (d + 1) * t
  set B : PowerSeries ℤ := 1 + (PowerSeries.X - 1) * t
  have hA_c : PowerSeries.constantCoeff A = ((1 : ℤˣ) : ℤ) := by simp [A]
  have hqint : qIntR d = 1 + qR * qIntR (d - 1) := by
    have hq : qIntNat d = 1 + PowerSeries.X * qIntNat (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, qIntNat_succ']
    simpa using congrArg psToRat hq
  have hq1_sub : qIntR d * (qR - 1) = qR ^ (d : ℤ) - 1 := by
    have hr := congrArg laurentToRat (one_sub_qVar_mul_qIntZ (d : ℤ))
    rw [map_mul, map_sub, map_one, qIntZ_natCast, map_sub, map_one,
      laurentToRat_zpow_of_isUnit isUnit_qVar] at hr
    change (1 - qR) * qIntR d = 1 - qR ^ (d : ℤ) at hr; linear_combination -hr
  have hv_eq : (matO d * matJodd).mulVec (v2 1 (psToRat t)) =
      v2 (qR ^ (-(d : ℤ)) * psToRat A) (psToRat B) := by
    have hpc : qR ^ (1 - (d : ℤ)) = qR ^ (-(d : ℤ)) * qR := by
      rw [sub_eq_add_neg, add_comm, zpow_add₀ qR_ne, zpow_one]
    have hp_d1 : qR ^ (d + 1) = qR * qR ^ (d : ℤ) := by rw [pow_succ', zpow_natCast]
    simp only [matO, matJodd, m2_mul, m2_mulVec, mul_one,
      show psToRat A = 1 + qR ^ 2 * qIntR (d - 1) + qR ^ (d + 1) * psToRat t by simp [A],
      show psToRat B = 1 + (qR - 1) * psToRat t by simp [B], hp_d1, hpc]
    congr 1
    · calc qR ^ (-(d : ℤ)) * qR * qIntR d + qR ^ (-(d : ℤ)) * (1 - qR) +
            (qR ^ (-(d : ℤ)) * qR * qIntR d * (qR - 1) + qR ^ (-(d : ℤ)) * qR) * psToRat t
          = qR ^ (-(d : ℤ)) * (qR * qIntR d + (1 - qR)) +
              qR ^ (-(d : ℤ)) * qR * (qIntR d * (qR - 1) + 1) * psToRat t := by ring
        _ = qR ^ (-(d : ℤ)) * (qR * (1 + qR * qIntR (d - 1)) + (1 - qR)) +
              qR ^ (-(d : ℤ)) * qR * ((qR ^ (d : ℤ) - 1) + 1) * psToRat t := by
            rw [hq1_sub, hqint]
        _ = qR ^ (-(d : ℤ)) * (1 + qR ^ 2 * qIntR (d - 1) + qR * qR ^ (d : ℤ) * psToRat t) := by
            ring
    · ring
  rw [hv_eq]
  refine ⟨?_, ?_⟩
  · simpa only [v2_zero, psToRat] using
      mul_ne_zero (zpow_ne_zero _ qR_ne) (laurentToRat_ne_zero_of_isUnit (isUnit_coe_ps hA_c))
  have hinv_d : (qR ^ (-(d : ℤ)))⁻¹ = qR ^ d := by rw [zpow_neg, inv_inv, zpow_natCast]
  simp only [v2_zero, v2_one]
  rw [tailAfterMatOJ, psToRat_mul, psToRat_mul, psToRat_pow, psToRat_X, psToRat_invOfUnit hA_c,
    div_eq_mul_inv, mul_inv, hinv_d]; ring

private lemma cfPrefix_tail_split (y : ℝ) (m k : ℕ) :
    cfPrefix y (m + k) = cfPrefix y m ++ cfPrefix (GenContFract.gaussMap^[m] y) k := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, cfPrefix_succ_left, cfPrefix_succ_left, List.cons_append,
      ih (GenContFract.gaussMap y), Function.iterate_succ_apply]

private lemma cfPrefix_1my_of_case_one {y : ℝ} (hy_ico : y ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational y) (ha1 : GenContFract.cfDigit y 1 = 1) :
    ∀ n : ℕ, 1 ≤ n → cfPrefix (1 - y) n = (GenContFract.cfDigit y 2 + 1) ::
      (List.range (n - 1)).map (fun i ↦ GenContFract.cfDigit y (i + 3)) := by
  have hpos := (GenContFract.irrational_iff_forall_one_le_cfDigit hy_ico).mp hirr
  set y₁ := GenContFract.gaussMap y; set y₂ := GenContFract.gaussMap y₁
  set a₂ := GenContFract.cfDigit y 2; have ha₂_ge : 1 ≤ a₂ := hpos 2 (by omega)
  have hy₁_ico := GenContFract.gaussMap_mem_Ico y; have hy₂_ico := GenContFract.gaussMap_mem_Ico y₁
  have h1my : 1 - y = GenContFract.gaussBranch ((a₂ + 1 : ℕ) : ℝ) y₂ := by
    conv_lhs => rw [eq_gaussBranch_cfDigit_one hy_ico hirr.ne_zero, ha1,
      eq_gaussBranch_cfDigit_one hy₁_ico (GenContFract.Irrational.gaussMap hirr).ne_zero,
      GenContFract.cfDigit_gaussMap y 0]
    rw [GenContFract.gaussBranch_eq_inv, GenContFract.gaussBranch_eq_inv,
      GenContFract.gaussBranch_eq_inv, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    have hpos1 : (0 : ℝ) < (a₂ : ℝ) + y₂ := by
      linarith [show (1 : ℝ) ≤ a₂ by exact_mod_cast ha₂_ge, hy₂_ico.1]
    change 1 - (1 + ((a₂ : ℝ) + y₂)⁻¹)⁻¹ = ((a₂ : ℝ) + 1 + y₂)⁻¹
    apply eq_inv_of_mul_eq_one_left
    field_simp [hpos1.ne', (add_pos zero_lt_one (inv_pos.mpr hpos1)).ne']; ring
  intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, cfPrefix_succ_left,
    show GenContFract.cfDigit (1 - y) 1 = a₂ + 1 by
      rw [h1my]; exact cfDigit_one_gaussBranch (by omega) hy₂_ico (Or.inl (by omega)),
    show GenContFract.gaussMap (1 - y) = y₂ by
      rw [h1my]; simpa using GenContFract.gaussMap_gaussBranch ((a₂ + 1 : ℕ) : ℤ)
        hy₂_ico.1 hy₂_ico.2,
    cfPrefix_def]
  exact congrArg _ (List.map_congr_left fun i _ ↦ by
    rw [GenContFract.cfDigit_gaussMap y₁ i, ← GenContFract.cfDigit_gaussMap y (i + 1)])

private lemma cfPrefix_1my_of_case_succ {y : ℝ} (hy_ico : y ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational y) {d : ℕ} (ha1 : GenContFract.cfDigit y 1 = d + 1) (hd : 1 ≤ d) :
    ∀ n : ℕ, 2 ≤ n → cfPrefix (1 - y) n = 1 :: d ::
      (List.range (n - 2)).map (fun i ↦ GenContFract.cfDigit y (i + 2)) := by
  set y₁ := GenContFract.gaussMap y; have hy₁_ico := GenContFract.gaussMap_mem_Ico y
  have hy₁_ne0 := (GenContFract.Irrational.gaussMap hirr).ne_zero
  set z := GenContFract.gaussBranch (d : ℝ) y₁
  have hz_ico := gaussBranch_mem_Ico hd hy₁_ico (Or.inr hy₁_ne0)
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdy1 : (0 : ℝ) < (d : ℝ) + y₁ := by linarith [hy₁_ico.1]
  have hz_ne0 : z ≠ 0 := by
    dsimp [z]; rw [GenContFract.gaussBranch_eq_inv]; exact inv_ne_zero hdy1.ne'
  have h1my : 1 - y = GenContFract.gaussBranch ((1 : ℕ) : ℝ) z := by
    conv_lhs => rw [eq_gaussBranch_cfDigit_one hy_ico hirr.ne_zero, ha1]
    simp only [z, GenContFract.gaussBranch_eq_inv, Nat.cast_add, Nat.cast_one]
    change 1 - ((d : ℝ) + 1 + y₁)⁻¹ = (1 + ((d : ℝ) + y₁)⁻¹)⁻¹
    field_simp [hdy1.ne', (by linarith : (0 : ℝ) < (d : ℝ) + 1 + y₁).ne',
      (add_pos zero_lt_one (inv_pos.mpr hdy1)).ne']; ring
  intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, show k + 2 = (k + 1) + 1 by omega, cfPrefix_succ_left,
    show GenContFract.cfDigit (1 - y) 1 = 1 by
      rw [h1my]; exact cfDigit_one_gaussBranch le_rfl hz_ico (Or.inr hz_ne0),
    show GenContFract.gaussMap (1 - y) = z by
      rw [h1my]; simpa using GenContFract.gaussMap_gaussBranch (1 : ℤ) hz_ico.1 hz_ico.2,
    cfPrefix_succ_left, cfDigit_one_gaussBranch hd hy₁_ico (Or.inr hy₁_ne0),
    show GenContFract.gaussMap z = y₁ by
      simpa [z] using GenContFract.gaussMap_gaussBranch (d : ℤ) hy₁_ico.1 hy₁_ico.2,
    cfPrefix_def]
  exact congrArg _ (congrArg _ (List.map_congr_left fun i _ ↦ GenContFract.cfDigit_gaussMap y i))

private lemma cfPrefix_two_plus {y : ℝ} (k : ℕ) :
    cfPrefix y (2 + (2 * k + 2)) = [GenContFract.cfDigit y 1, GenContFract.cfDigit y 2] ++
      (GenContFract.cfDigit y 3 ::
        (List.range (2 * k)).map (fun i ↦ GenContFract.cfDigit y (i + 4)) ++
        [GenContFract.cfDigit y (2 * k + 4)]) := by
  have hp2 : cfPrefix y 2 = [GenContFract.cfDigit y 1, GenContFract.cfDigit y 2] := by
    rw [cfPrefix_succ_left, cfPrefix_succ_left, cfPrefix_zero, GenContFract.cfDigit_gaussMap y 0]
  have hgm : ∀ i, GenContFract.cfDigit (GenContFract.gaussMap^[2] y) (i + 1) =
      GenContFract.cfDigit y (i + 3) := fun i ↦ by
    rw [Function.iterate_succ_apply, Function.iterate_one, GenContFract.cfDigit_gaussMap,
      GenContFract.cfDigit_gaussMap]
  have htail : cfPrefix (GenContFract.gaussMap^[2] y) (2 * k + 2) =
      GenContFract.cfDigit y 3 ::
        (List.range (2 * k)).map (fun i ↦ GenContFract.cfDigit y (i + 4)) ++
        [GenContFract.cfDigit y (2 * k + 4)] := by
    rw [cfPrefix_def, show 2 * k + 2 = (2 * k + 1) + 1 by omega, List.range_succ, List.map_append,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.map_singleton, List.cons_append,
      hgm (2 * k + 1), hgm 0]
    exact congrArg (GenContFract.cfDigit y 3 :: ·)
      (congrArg (· ++ [GenContFract.cfDigit y (2 * k + 4)])
        (List.map_congr_left fun i _ ↦ hgm (i + 1)))
  rw [cfPrefix_tail_split, hp2, htail]

private lemma qReal_neg_of_irr_approx {y : ℝ} (hy_ico : y ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational y) (hpos_1my : ∀ k, 1 ≤ k → 1 ≤ GenContFract.cfDigit (1 - y) k)
    (m : ℕ) (hm1 : 1 ≤ m) :
    ∃ l_lhs l_rhs : List ℕ, ∃ d : ℕ, ∃ z : ℝ,
      1 ≤ d ∧ z ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational z ∧ l_lhs.length = 2 * m ∧
      (∀ c ∈ l_lhs, 1 ≤ c) ∧ cfPrefix (1 - y) (2 * m) = l_lhs ∧
      qFract y = qEvenFold l_rhs (qFract z) ∧ (∃ m₂ : ℕ, l_rhs.length = 2 * m₂) ∧
      ∃ s : LaurentSeries ℚ, s ≠ 0 ∧ matTneg * (matE 0 * matOE l_rhs) =
        s • ((matShift * matE 0) * (matOE l_lhs * (matO d * matJodd))) := by
  have hpos := (GenContFract.irrational_iff_forall_one_le_cfDigit hy_ico).mp hirr
  set l_lhs := cfPrefix (1 - y) (2 * m)
  have hl_pos : ∀ c ∈ l_lhs, 1 ≤ c := fun c hc ↦ by
    dsimp [l_lhs] at hc; rw [cfPrefix_def, List.mem_map] at hc
    rcases hc with ⟨i, _, rfl⟩; exact hpos_1my (i + 1) (by omega)
  have hiter : ∀ n : ℕ, GenContFract.gaussMap^[2 * n] y ∈ Set.Ico (0 : ℝ) 1 ∧
      Irrational (GenContFract.gaussMap^[2 * n] y) ∧
      qFract y = qEvenFold (cfPrefix y (2 * n)) (qFract (GenContFract.gaussMap^[2 * n] y)) :=
    fun n ↦ ⟨GenContFract.iterate_gaussMap_mem_Ico hy_ico _,
      by simpa [Int.fract_eq_self.mpr hy_ico] using
        GenContFract.Irrational.iterate_gaussMap_fract hirr (2 * n),
      qFract_eq_qEvenFold_iterate hy_ico hirr n⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases eq_or_lt_of_le (hpos 1 le_rfl) with ha1 | ha2
  · set a₂ := GenContFract.cfDigit y 2; set a₃ := GenContFract.cfDigit y 3
    set d := GenContFract.cfDigit y (2 * (k + 1) + 2)
    set z := GenContFract.gaussMap^[2 * (k + 2)] y; set l_rhs := cfPrefix y (2 * (k + 2))
    set v : List ℕ := (List.range (2 * k)).map (fun i ↦ GenContFract.cfDigit y (i + 4))
    have hlhs_eq : l_lhs = (a₂ + 1) :: a₃ :: v := by
      dsimp [l_lhs]; rw [cfPrefix_1my_of_case_one hy_ico hirr ha1.symm (2 * (k + 1)) (by omega),
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.map_map]; rfl
    have hrhs_eq : l_rhs = 1 :: a₂ :: a₃ :: v ++ [d] := by
      dsimp [l_rhs]; rw [show 2 * (k + 2) = 2 + (2 * k + 2) by omega, cfPrefix_two_plus, ← ha1]; rfl
    obtain ⟨s', hs', hpush⟩ := push_matJodd k (a₂ + 1) a₃ d (v := v) (by simp [v])
    obtain ⟨hz_ico, hz_irr, hqy⟩ := hiter (k + 2)
    refine ⟨l_lhs, l_rhs, d, z, hpos _ (by omega), hz_ico, hz_irr, length_cfPrefix _ _, hl_pos,
      rfl, hqy, ⟨k + 2, length_cfPrefix _ _⟩, qR ^ ((a₂ : ℤ) - 1) * s',
      mul_ne_zero (zpow_ne_zero _ qR_ne) hs', ?_⟩
    have hOE_rhs : matOE l_rhs = (matO 1 * matE a₂) * matOE (a₃ :: v ++ [d]) := by
      rw [hrhs_eq]; cases v <;> rfl
    rw [hOE_rhs, ← mul_assoc, ← mul_assoc, mul_assoc matTneg, base_matTneg_one a₂,
      Algebra.smul_mul_assoc, mul_assoc, hpush, Algebra.mul_smul_comm, smul_smul, ← hlhs_eq]
  · set d₀ := GenContFract.cfDigit y 1 - 1
    have ha1_eq : GenContFract.cfDigit y 1 = d₀ + 1 := by omega
    set z := GenContFract.gaussMap^[2 * (k + 1)] y; set l_rhs := cfPrefix y (2 * (k + 1))
    set d := GenContFract.cfDigit y (2 * (k + 1))
    obtain ⟨hz_ico, hz_irr, hqy⟩ := hiter (k + 1)
    have h1my_eq :=
      cfPrefix_1my_of_case_succ hy_ico hirr ha1_eq (by omega) (2 * (k + 1)) (by omega)
    cases k with
    | zero =>
      set a₂ := GenContFract.cfDigit y 2
      refine ⟨l_lhs, l_rhs, d, z, hpos _ (by omega), hz_ico, hz_irr, length_cfPrefix _ _,
        hl_pos, rfl, hqy, ⟨1, length_cfPrefix _ _⟩, qR ^ (a₂ : ℤ) * qR⁻¹ * qR ^ (-(d₀ : ℤ)),
        mul_ne_zero (mul_ne_zero (zpow_ne_zero _ qR_ne) (inv_ne_zero qR_ne))
          (zpow_ne_zero _ qR_ne), ?_⟩
      rw [show l_rhs = [d₀ + 1, a₂] by
          dsimp [l_rhs]; rw [cfPrefix_succ_left, ha1_eq, cfPrefix_succ_left, cfPrefix_zero,
            GenContFract.cfDigit_gaussMap y 0],
        show l_lhs = [1, d₀] by dsimp [l_lhs]; rw [h1my_eq]; simp, show d = a₂ from rfl]
      simp only [matOE, mul_one]; exact base_matTneg_succ d₀ a₂
    | succ k' =>
      set a₂ := GenContFract.cfDigit y 2; set a₃ := GenContFract.cfDigit y 3
      set v : List ℕ := (List.range (2 * k')).map (fun i ↦ GenContFract.cfDigit y (i + 4))
      have hlhs_eq : l_lhs = 1 :: d₀ :: a₂ :: a₃ :: v := by
        dsimp [l_lhs]; rw [h1my_eq, show 2 * (k' + 1 + 1) - 2 = (2 * k' + 1) + 1 by omega,
          List.range_succ_eq_map, List.map_cons, List.map_map,
          List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      have hrhs_eq : l_rhs = (d₀ + 1) :: a₂ :: a₃ :: v ++ [d] := by
        dsimp [l_rhs]; rw [show 2 * (k' + 1 + 1) = 2 + (2 * k' + 2) by omega, cfPrefix_two_plus,
          ha1_eq]; rfl
      obtain ⟨s', hs', hpush⟩ := push_matJodd k' a₂ a₃ d (v := v) (by simp [v])
      refine ⟨l_lhs, l_rhs, d, z, hpos _ (by omega), hz_ico, hz_irr, length_cfPrefix _ _,
        hl_pos, rfl, hqy, ⟨k' + 2, length_cfPrefix _ _⟩,
        (qR ^ (a₂ : ℤ) * qR⁻¹ * qR ^ (-(d₀ : ℤ))) * s',
        mul_ne_zero (mul_ne_zero
          (mul_ne_zero (zpow_ne_zero _ qR_ne) (inv_ne_zero qR_ne)) (zpow_ne_zero _ qR_ne)) hs',
        ?_⟩
      have hOE_rhs : matOE l_rhs = (matO (d₀ + 1) * matE a₂) * matOE (a₃ :: v ++ [d]) := by
        rw [hrhs_eq]; cases v <;> rfl
      have hOE_lhs : matOE l_lhs = (matO 1 * matE d₀) * matOE (a₂ :: a₃ :: v) := by
        rw [hlhs_eq]; cases v <;> rfl
      rw [hOE_rhs, ← mul_assoc, ← mul_assoc, mul_assoc matTneg, base_matTneg_succ d₀ a₂,
        Algebra.smul_mul_assoc, mul_assoc (matShift * matE 0), mul_assoc (matO 1 * matE d₀),
        hpush, Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul,
        ← mul_assoc (matO 1 * matE d₀), ← hOE_lhs]

private lemma qReal_neg_of_mem_Ioo_irr {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational y) : IsUnit ((qVar - 1) * qReal y + 1) ∧
      qReal (-y) = (-qReal y + 1 - qVar⁻¹) / ((qVar - 1) * qReal y + 1) := by
  have hy_ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  have h1my_ico : 1 - y ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hirr_1my : Irrational (1 - y) := by
    simpa [sub_eq_add_neg, add_comm] using hirr.neg.add_intCast 1
  have hden_unit : IsUnit ((qVar - 1) * qReal y + 1) := by
    rw [qReal_of_mem_Ico hy_ico]
    simpa only [PowerSeries.coe_add, PowerSeries.coe_one, PowerSeries.coe_mul,
      PowerSeries.coe_sub, coe_X_eq_qVar] using
      isUnit_coe_ps (by simp [constantCoeff_qFract] :
        PowerSeries.constantCoeff ((PowerSeries.X - 1) * qFract y + 1) = 1)
  refine ⟨hden_unit, ?_⟩
  have hq_negy : qReal (-y) =
      qIntZ (-1) + qVar ^ (-1 : ℤ) * (qFract (1 - y) : LaurentSeries ℤ) := by
    rw [show -y = ((-1 : ℤ) : ℝ) + (1 - y) by push_cast; ring, qReal_def, Int.floor_intCast_add,
      Int.floor_eq_zero_iff.mpr h1my_ico, add_zero, Int.fract_intCast_add,
      Int.fract_eq_self.mpr h1my_ico]
  have hpos_1my := (GenContFract.irrational_iff_forall_one_le_cfDigit h1my_ico).mp hirr_1my
  apply laurentToRat_injective
  rw [laurentToRat_div_of_isUnit _ hden_unit, qReal_of_mem_Ico hy_ico]
  have hrhs_eq : laurentToRat (-(qFract y : LaurentSeries ℤ) + 1 - qVar⁻¹) /
      laurentToRat ((qVar - 1) * (qFract y : LaurentSeries ℤ) + 1) =
      (matTneg.mulVec (v2 (psToRat (qFract y)) 1)) 0 /
        (matTneg.mulVec (v2 (psToRat (qFract y)) 1)) 1 := by
    simp only [matTneg, m2_mulVec, v2_zero, v2_one, map_add, map_sub, map_neg, map_one, map_mul,
      laurentToRat_inv_of_isUnit isUnit_qVar, psToRat]
    rw [show qR = laurentToRat qVar from rfl]; ring
  change laurentToRat (qReal (-y)) = _; rw [hrhs_eq]; ext l
  set m : ℕ := l.natAbs + 2
  obtain ⟨l_lhs, l_rhs, d, z, hd, _, _, hl_len, hl_pos, hcf_1my, hq_y, ⟨m₂, hm₂⟩,
    s, hs, hmat⟩ := qReal_neg_of_irr_approx hy_ico hirr hpos_1my m (by omega)
  obtain ⟨hw_ne, hw_eq⟩ := psToRat_qEvenFold m₂ (qFract z) hm₂
  set tJ := tailAfterMatOJ d (qFract z)
  obtain ⟨hvJ_ne, hvJ_eq⟩ := matO_mul_matJodd_act hd (qFract z)
  obtain ⟨hu_ne, hu_eq⟩ := psToRat_qEvenFold m tJ hl_len
  have hrhs_final : (matTneg.mulVec (v2 (psToRat (qFract y)) 1)) 0 /
      (matTneg.mulVec (v2 (psToRat (qFract y)) 1)) 1 =
      -qR⁻¹ + qR⁻¹ * psToRat (qEvenFold l_lhs tJ) := by
    have hsh : (matShift.mulVec (v2 (psToRat (qEvenFold l_lhs tJ)) 1)) 0 /
        (matShift.mulVec (v2 (psToRat (qEvenFold l_lhs tJ)) 1)) 1 =
        -qR⁻¹ + qR⁻¹ * psToRat (qEvenFold l_lhs tJ) := by
      simp only [matShift, m2_mulVec, v2_zero, v2_one, mul_one, zero_mul, zero_add, div_eq_mul_inv]
      ring
    rw [hq_y, hw_eq, ratio_mulVec_div _ hw_ne, Matrix.mulVec_mulVec, hmat, Matrix.smul_mulVec,
      ratio_smul hs, ← mul_assoc, ← Matrix.mulVec_mulVec, ← ratio_mulVec_div' _ hvJ_ne, hvJ_eq,
      mul_assoc matShift, ← Matrix.mulVec_mulVec, ← ratio_mulVec_div _ hu_ne, ← hu_eq, hsh]
  have happrox_lhs :
      laurentToRat (qIntZ (-1) + qVar ^ (-1 : ℤ) * (qFract (1 - y) : LaurentSeries ℤ)) =
      -qR⁻¹ + qR⁻¹ * psToRat (qFract (1 - y)) := by
    simp only [map_add, map_mul, qIntZ_neg_one, map_neg, laurentToRat_inv_of_isUnit isUnit_qVar,
      zpow_neg_one, psToRat, qR]
  rw [hrhs_final, hq_negy, happrox_lhs]
  have hdvd : PowerSeries.X ^ (2 * m) ∣ (qFract (1 - y) - qEvenFold l_lhs tJ) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro j hj
    rw [map_sub, coeff_qFract_of_irrational h1my_ico hirr_1my hj, hcf_1my,
      ← qEvenFold_zero_of_even m hl_len]
    have h0 := (PowerSeries.X_pow_dvd_iff.mp
      (X_pow_dvd_qEvenFold_sub m (0 : PowerSeries ℤ) tJ hl_pos hl_len)) j hj
    rwa [map_sub] at h0
  have hsub_zero : (-qR⁻¹ + qR⁻¹ * psToRat (qFract (1 - y)) -
      (-qR⁻¹ + qR⁻¹ * psToRat (qEvenFold l_lhs tJ))).coeff l = 0 := by
    rw [show (-qR⁻¹ + qR⁻¹ * psToRat (qFract (1 - y)) -
        (-qR⁻¹ + qR⁻¹ * psToRat (qEvenFold l_lhs tJ))) =
        laurentToRat (qVar ^ (-1 : ℤ) *
          ((qFract (1 - y) - qEvenFold l_lhs tJ : PowerSeries ℤ) : LaurentSeries ℤ)) by
      simp [psToRat, qR, qVar_zpow_neg, laurentToRat_inv_of_isUnit isUnit_qVar]; ring,
      coeff_laurentToRat, coeff_qVar_zpow_mul]
    by_cases hneg : l - (-1 : ℤ) < 0
    · have h0 : ((qFract (1 - y) - qEvenFold l_lhs tJ : PowerSeries ℤ) : LaurentSeries ℤ).coeff
          (l - (-1 : ℤ)) = 0 := by
        rw [HahnSeries.ofPowerSeries_apply]; refine HahnSeries.embDomain_notin_image_support ?_
        rintro ⟨n, _, hne⟩; have heq : (n : ℤ) = l - (-1 : ℤ) := hne; omega
      rw [h0, Int.cast_zero]
    · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, l - -1 = (j : ℤ) := ⟨(l + 1).toNat, by omega⟩
      rw [hj_eq, HahnSeries.ofPowerSeries_apply_coeff,
        (PowerSeries.X_pow_dvd_iff.mp hdvd) j (by omega), Int.cast_zero]
  simp only [HahnSeries.coeff_sub] at hsub_zero; exact sub_eq_zero.mp hsub_zero

private noncomputable def mobiusNeg (S : LaurentSeries ℤ) : LaurentSeries ℤ :=
  (-S + 1 - qVar⁻¹) / ((qVar - 1) * S + 1)

private lemma shift_mobius_neg (S : LaurentSeries ℤ) (hS : IsUnit ((qVar - 1) * S + 1)) :
    IsUnit ((qVar - 1) * (qVar * S + 1) + 1) ∧
      qVar⁻¹ * mobiusNeg S + qIntZ (-1) = mobiusNeg (qVar * S + 1) := by
  have hden_eq : (qVar - 1) * (qVar * S + 1) + 1 = qVar * ((qVar - 1) * S + 1) := by ring
  have hqunit : IsUnit (qVar * ((qVar - 1) * S + 1)) := isUnit_qVar.mul hS
  refine ⟨hden_eq ▸ hqunit, ?_⟩; apply laurentToRat_injective
  have hD : 1 + qR * laurentToRat S - laurentToRat S ≠ 0 := by
    have hD0 := laurentToRat_ne_zero_of_isUnit hS
    simp only [map_add, map_sub, map_one, map_mul] at hD0
    simpa [qR] using show 1 + laurentToRat qVar * laurentToRat S - laurentToRat S ≠ 0 from by
      convert hD0 using 1; ring
  simp only [mobiusNeg, map_add, map_mul, qIntZ_neg_one]
  rw [laurentToRat_div_of_isUnit _ hS, laurentToRat_div_of_isUnit _ (hden_eq ▸ hqunit), hden_eq,
    map_mul]
  simp only [map_add, map_sub, map_neg, map_one, map_mul, laurentToRat_inv_of_isUnit isUnit_qVar]
  change (laurentToRat qVar)⁻¹ * _ + -(laurentToRat qVar)⁻¹ = _ / (laurentToRat qVar * _)
  rw [show laurentToRat qVar = qR from rfl,
    show (qR - 1) * laurentToRat S + 1 = 1 + qR * laurentToRat S - laurentToRat S by ring]
  field_simp [qR_ne, hD]; ring

private lemma shift_int_mobius_neg (S : LaurentSeries ℤ) (hS : IsUnit ((qVar - 1) * S + 1))
    (k : ℤ) : IsUnit ((qVar - 1) * (qVar ^ k * S + qIntZ k) + 1) ∧
      qVar ^ (-k) * mobiusNeg S + qIntZ (-k) = mobiusNeg (qVar ^ k * S + qIntZ k) := by
  have hqneg1 : qVar ^ (-1 : ℤ) = qVar⁻¹ := by rw [qVar_zpow_neg, zpow_one]
  induction k using Int.induction_on with
  | zero => simpa using hS
  | succ n ih =>
    obtain ⟨ih_u, ih_eq⟩ := ih
    rw [show qVar ^ ((n : ℤ) + 1) * S + qIntZ ((n : ℤ) + 1) =
        qVar * (qVar ^ (n : ℤ) * S + qIntZ n) + 1 by
        rw [qIntZ_add_one, qVar_zpow_add, zpow_one]; ring,
      show qVar ^ (-((n : ℤ) + 1)) * mobiusNeg S + qIntZ (-((n : ℤ) + 1)) =
        qVar⁻¹ * (qVar ^ (-(n : ℤ)) * mobiusNeg S + qIntZ (-(n : ℤ))) + qIntZ (-1) by
        rw [show -((n : ℤ) + 1) = -1 + -(n : ℤ) by omega, qVar_zpow_add, qIntZ_add, qIntZ_neg_one,
          hqneg1]; ring, ih_eq]
    exact shift_mobius_neg _ ih_u
  | pred n ih =>
    obtain ⟨ih_u, ih_eq⟩ := ih
    set T := qVar ^ (-(n : ℤ)) * S + qIntZ (-(n : ℤ))
    set T' := qVar ^ (-(n : ℤ) - 1) * S + qIntZ (-(n : ℤ) - 1)
    have hstep : qVar * T' + 1 = T := by
      dsimp [T, T']; rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega,
        qVar_zpow_add, qIntZ_add, hqneg1, qIntZ_neg_one]
      calc qVar * (qVar⁻¹ * qVar ^ (-(n : ℤ)) * S + (-qVar⁻¹ + qVar⁻¹ * qIntZ (-(n : ℤ)))) + 1
          = (qVar * qVar⁻¹) * T - (qVar * qVar⁻¹) + 1 := by dsimp [T]; ring
        _ = T := by rw [mul_inv_cancel_of_isUnit isUnit_qVar]; ring
    have hden' : (qVar - 1) * T' + 1 = qVar⁻¹ * ((qVar - 1) * T + 1) := by
      calc (qVar - 1) * T' + 1
          = (qVar⁻¹ * qVar) * ((qVar - 1) * T' + 1) := by
              rw [inv_mul_cancel_of_isUnit isUnit_qVar, one_mul]
        _ = qVar⁻¹ * ((qVar - 1) * (qVar * T' + 1) + 1) := by ring
        _ = qVar⁻¹ * ((qVar - 1) * T + 1) := by rw [hstep]
    have hu' : IsUnit ((qVar - 1) * T' + 1) := hden' ▸ (isUnit_inv_of_isUnit isUnit_qVar).mul ih_u
    have hsh := (shift_mobius_neg T' hu').2; rw [hstep, ← ih_eq] at hsh
    refine ⟨hu', ?_⟩; rw [show -( -(n : ℤ) - 1 ) = (n : ℤ) + 1 by omega]
    have hsh' : qVar⁻¹ * mobiusNeg T' + qIntZ (-1) =
        qVar ^ (n : ℤ) * mobiusNeg S + qIntZ (n : ℤ) := by simpa [neg_neg] using hsh
    calc qVar ^ ((n : ℤ) + 1) * mobiusNeg S + qIntZ ((n : ℤ) + 1)
        = qVar * (qVar⁻¹ * mobiusNeg T' + qIntZ (-1)) + 1 := by
          rw [hsh', qVar_zpow_add, zpow_one, qIntZ_add_one]; ring
      _ = mobiusNeg T' := by
          rw [qIntZ_neg_one]
          calc qVar * (qVar⁻¹ * mobiusNeg T' + -qVar⁻¹) + 1
              = (qVar * qVar⁻¹) * mobiusNeg T' - (qVar * qVar⁻¹) + 1 := by ring
            _ = mobiusNeg T' := by rw [mul_inv_cancel_of_isUnit isUnit_qVar]; ring

private lemma qReal_neg_of_irrational_pair {x : ℝ} (hx : Irrational x) :
    IsUnit ((qVar - 1) * qReal x + 1) ∧
      qReal (-x) = (-qReal x + 1 - qVar⁻¹) / ((qVar - 1) * qReal x + 1) := by
  set y := Int.fract x; set k := ⌊x⌋
  have hx_eq : x = y + (k : ℝ) := by linarith [Int.floor_add_fract x]
  have hy_pos : 0 < y := lt_of_le_of_ne (Int.fract_nonneg x)
    (Ne.symm fun h0 : y = 0 ↦ hx ⟨k, by rw [hx_eq, h0, zero_add]; norm_cast⟩)
  obtain ⟨hy_u, hy_eq⟩ := qReal_neg_of_mem_Ioo_irr ⟨hy_pos, Int.fract_lt_one x⟩
    (by rw [show y = x - k from rfl]; exact hx.sub_intCast k)
  obtain ⟨hu, heq⟩ := shift_int_mobius_neg (qReal y) hy_u k
  refine ⟨by rwa [hx_eq, qReal_add_int], ?_⟩
  rw [show -x = -y + ((-k : ℤ) : ℝ) by push_cast; linarith, qReal_add_int (-y) (-k), hy_eq,
    hx_eq, qReal_add_int y k]; exact heq

/-- Unit denominator for the `[-x]_q` Möbius involution (`\eqref{inv3}`) on irrational `x : ℝ`. -/
theorem isUnit_qVar_sub_one_mul_qReal_add_one {x : ℝ} (hx : Irrational x) :
    IsUnit ((qVar - 1) * qReal x + 1) := (qReal_neg_of_irrational_pair hx).1

/-- Jouteur's negation symmetry (`\eqref{inv3}`):
`[-x]_q = (-[x]_q + 1 - q⁻¹) / ((q - 1) [x]_q + 1)` for all irrational `x : ℝ`. -/
theorem qReal_neg_of_irrational {x : ℝ} (hx : Irrational x) :
    qReal (-x) = (-qReal x + 1 - qVar⁻¹) / ((qVar - 1) * qReal x + 1) :=
  (qReal_neg_of_irrational_pair hx).2

/-- Unit denominator for the `[1 / x]_q` Möbius involution (`\eqref{inv3}`) on irrational `x`. -/
theorem isUnit_qVar_mul_qReal_add_one_sub_qVar {x : ℝ} (hx : Irrational x) :
    IsUnit (qVar * qReal x + 1 - qVar) := by
  have hu := isUnit_qVar_sub_one_mul_qReal_add_one hx.inv.neg
  rw [qReal_neg_inv hx.ne_zero] at hu; have hqx := isUnit_qReal hx.ne_zero
  rw [show qVar * qReal x + 1 - qVar =
      ((qVar - 1) * -(qVar * qReal x)⁻¹ + 1) * (qVar * qReal x) by
    rw [show ((qVar - 1) * -(qVar * qReal x)⁻¹ + 1) * (qVar * qReal x) =
        -(qVar - 1) * ((qVar * qReal x)⁻¹ * (qVar * qReal x)) + qVar * qReal x by ring,
      inv_mul_cancel_of_isUnit (isUnit_qVar.mul hqx)]; ring]
  exact hu.mul (isUnit_qVar.mul hqx)

/-- Jouteur's reciprocal symmetry (`\eqref{inv3}`):
`[1 / x]_q = ((q - 1) [x]_q + 1) / (q [x]_q + 1 - q)` for all irrational `x : ℝ`. -/
theorem qReal_inv_of_irrational {x : ℝ} (hx : Irrational x) :
    qReal x⁻¹ = ((qVar - 1) * qReal x + 1) / (qVar * qReal x + 1 - qVar) := by
  have hxinv : Irrational (-x⁻¹) := hx.inv.neg
  have hden1 := isUnit_qVar_sub_one_mul_qReal_add_one hxinv
  have hden2 := isUnit_qVar_mul_qReal_add_one_sub_qVar hx; have hqx := isUnit_qReal hx.ne_zero
  apply laurentToRat_injective
  rw [show x⁻¹ = -(-x⁻¹) from (neg_neg _).symm, qReal_neg_of_irrational hxinv,
    laurentToRat_div_of_isUnit _ hden1, laurentToRat_div_of_isUnit _ hden2,
    qReal_neg_inv hx.ne_zero]
  have hd1_ne :
      (laurentToRat qVar - 1) * -(laurentToRat qVar * laurentToRat (qReal x))⁻¹ + 1 ≠ 0 := by
    simpa only [qReal_neg_inv hx.ne_zero, map_add, map_sub, map_neg, map_one, map_mul,
      laurentToRat_inv_of_isUnit (isUnit_qVar.mul hqx)] using laurentToRat_ne_zero_of_isUnit hden1
  simp only [map_add, map_sub, map_neg, map_one, map_mul,
    laurentToRat_inv_of_isUnit (isUnit_qVar.mul hqx), laurentToRat_inv_of_isUnit isUnit_qVar]
  field_simp [laurentToRat_ne_zero_of_isUnit isUnit_qVar,
    laurentToRat_ne_zero_of_isUnit hqx, hd1_ne, laurentToRat_ne_zero_of_isUnit hden2]; ring

/-- Counterexample showing Jouteur's negation formula (`\eqref{inv3}`) fails at `x = 1`. -/
theorem qReal_neg_one_ne_mobiusNeg :
    IsUnit ((qVar - 1) * qReal 1 + 1) ∧ qReal (-1) = -qVar⁻¹ ∧
      (-qReal 1 + 1 - qVar⁻¹) / ((qVar - 1) * qReal 1 + 1) = -(qVar ^ (-2 : ℤ)) ∧
      qReal (-1) ≠ (-qReal 1 + 1 - qVar⁻¹) / ((qVar - 1) * qReal 1 + 1) := by
  have hden : (qVar - 1) * qReal 1 + 1 = qVar := by rw [qReal_one]; ring
  have hneg : qReal (-1) = -qVar⁻¹ := by
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, qReal_intCast, qIntZ_neg_one]
  have hmob : (-qReal 1 + 1 - qVar⁻¹) / ((qVar - 1) * qReal 1 + 1) = -(qVar ^ (-2 : ℤ)) := by
    rw [show -qReal 1 + 1 - qVar⁻¹ = -qVar⁻¹ by rw [qReal_one]; ring, hden, div_eq_mul_inv,
      show -qVar⁻¹ * qVar⁻¹ = -(qVar ^ (-1 : ℤ) * qVar ^ (-1 : ℤ)) by
        rw [qVar_zpow_neg, zpow_one]; ring,
      ← qVar_zpow_add, show (-1 : ℤ) + -1 = -2 by rfl]
  refine ⟨by rw [hden]; exact isUnit_qVar, hneg, hmob, fun heq ↦ ?_⟩
  have hc := congrArg (fun S : LaurentSeries ℤ ↦ S.coeff (-1)) (hneg ▸ hmob ▸ heq)
  have hq1 : (qVar⁻¹ : LaurentSeries ℤ) = qVar ^ (-1 : ℤ) := by rw [qVar_zpow_neg, zpow_one]
  rw [hq1, HahnSeries.coeff_neg, HahnSeries.coeff_neg, coeff_qVar_zpow, coeff_qVar_zpow] at hc
  simp at hc

/-- Counterexample showing Jouteur's reciprocal formula (`\eqref{inv3}`) fails at `x = 1`. -/
theorem qReal_inv_one_ne_mobiusInv :
    IsUnit (qVar * qReal 1 + 1 - qVar) ∧ qReal (1 : ℝ)⁻¹ = 1 ∧
      ((qVar - 1) * qReal 1 + 1) / (qVar * qReal 1 + 1 - qVar) = qVar ∧
      qReal (1 : ℝ)⁻¹ ≠ ((qVar - 1) * qReal 1 + 1) / (qVar * qReal 1 + 1 - qVar) := by
  have hden : qVar * qReal 1 + 1 - qVar = 1 := by rw [qReal_one]; ring
  have hinv : qReal (1 : ℝ)⁻¹ = 1 := by rw [inv_one, qReal_one]
  have hmob : ((qVar - 1) * qReal 1 + 1) / (qVar * qReal 1 + 1 - qVar) = qVar := by
    rw [show (qVar - 1) * qReal 1 + 1 = qVar by rw [qReal_one]; ring,
      hden, div_eq_mul_inv, laurent_inv_one, mul_one]
  refine ⟨by rw [hden]; exact isUnit_one, hinv, hmob, fun heq ↦ ?_⟩
  have hc := congrArg (fun S : LaurentSeries ℤ ↦ S.coeff 0) (hinv ▸ hmob ▸ heq)
  have hq0 : qVar.coeff 0 = 0 := by rw [← zpow_one qVar, coeff_qVar_zpow]; simp
  rw [hq0, HahnSeries.coeff_one] at hc; simp at hc

end Papers.arxiv_2604_19898
