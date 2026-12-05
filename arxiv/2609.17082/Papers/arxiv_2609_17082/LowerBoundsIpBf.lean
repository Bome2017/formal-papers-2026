module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.LowerBoundsEqHc

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\varepsilon$-Hypercube, Inner Product, Grigoriev's Bound, and Bilinear Forms (§1, §6.2–§6.3)

This module proves Lemma 6.3, Remark 6.4, Lemma 6.5, Theorem 6.6 ($\varepsilon$-Hypercube),
Theorem 6.7, Theorem 1.1, and Corollary 6.8 (Inner Product & Bilinear Forms) of `arXiv:2609.17082`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators _root_.Matrix Topology
open Set Polynomial MvPolynomial PaperLib

/-- **Lemma 6.3 over $\mathbb{C}$ (`lem:p_epsilon-irreducible`, `main.tex:1729-1746`)**: for every
$n \ge 3$ and $\varepsilon \in \mathbb{C}$, $\mathsf{HC}_{n,\varepsilon}$ is irreducible over
$\mathbb{C}$. -/
theorem irreducible_epsHcPoly_complex {n : ℕ} (hn : 3 ≤ n) (ε : ℂ) :
    Irreducible (epsHcPoly ℂ n ε) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  let q : MvPolynomial (Fin (m + 1)) ℂ :=
    (∑ i : Fin (m + 1), (MvPolynomial.X i ^ 2 - 1) ^ 2) - MvPolynomial.C ε
  have hC_shear : diffShearEquiv ℂ (m + 1) (MvPolynomial.C ε) = MvPolynomial.C ε :=
    AlgEquiv.commutes _ ε
  have heq : epsHcPoly ℂ (m + 1) ε =
      diffShearEquiv ℂ (m + 1) (MvPolynomial.rename Sum.inl q) := by
    rw [epsHcPoly_eq_sum_sub]
    simp [q, map_sub, map_sum, map_pow, hC_shear]
  rw [heq]
  refine (MulEquiv.irreducible_iff (diffShearEquiv ℂ (m + 1)).toMulEquiv).mpr
    (irreducible_rename_inl ?_)
  let B := MvPolynomial (Fin m) ℂ
  let S : B := (∑ j : Fin m, (MvPolynomial.X j ^ 2 - 1) ^ 2) - MvPolynomial.C ε
  have hfin_C : MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C ε) =
      Polynomial.C (MvPolynomial.C ε) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  have hfin : MvPolynomial.finSuccEquiv ℂ m q =
      Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (1 + S) := by
    simp only [q, S, Fin.sum_univ_succ, map_sub, map_add, map_sum, map_pow, map_one,
      MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, hfin_C, map_ofNat]
    ring
  refine (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ m).toRingEquiv.toMulEquiv).mp ?_
  change Irreducible (MvPolynomial.finSuccEquiv ℂ m q)
  rw [hfin]
  -- Specialize `Fin m → MvPolynomial (Fin 2) ℂ` sending `0 ↦ X 0`, `1 ↦ X 1`, and `j ≥ 2 ↦ 1`!
  let proj2 : B →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval fun j : Fin m ↦
      if j.1 = 0 then MvPolynomial.X 0 else if j.1 = 1 then MvPolynomial.X 1 else 1
  have hproj_S : proj2 S =
      ((MvPolynomial.X 0 ^ 2 - 1) ^ 2 + (MvPolynomial.X 1 ^ 2 - 1) ^ 2) - MvPolynomial.C ε := by
    change MvPolynomial.aeval (fun j : Fin m ↦
        if j.1 = 0 then MvPolynomial.X 0 else if j.1 = 1 then MvPolynomial.X 1 else 1)
      ((∑ j : Fin m, (MvPolynomial.X j ^ 2 - 1) ^ 2) - MvPolynomial.C ε) = _
    simp only [map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_sum, map_pow,
      map_one, MvPolynomial.aeval_X]
    congr 1
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    have h01 : j0 ≠ j1 := by intro h; simp [j0, j1, Fin.ext_iff] at h
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩)]
    have hrest0 :
        (∑ j ∈ (Finset.univ.erase j0).erase j1,
          ((if j.1 = 0 then MvPolynomial.X 0
            else if j.1 = 1 then MvPolynomial.X 1
            else (1 : MvPolynomial (Fin 2) ℂ)) ^ 2 - 1) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase] at hj
      have hj1 : j.1 ≠ 1 := fun h ↦ hj.1 (Fin.ext h)
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj.2).1 (Fin.ext h)
      simp [hj0, hj1]
    rw [hrest0, add_zero]
    simp [j0, j1]
  refine irreducible_depressed_quartic
    (fun A hA ↦ not_sq_eq_bivariate_quartic ε (-1) (by norm_num) (proj2 (A ^ 2 - 1)) ?_)
    (fun M hM ↦ not_sq_eq_bivariate_quartic (4 * ε) (-4) (by norm_num) (proj2 M) ?_)
    (fun Q hQ ↦ not_sq_eq_bivariate_quartic (1 - ε) 1 one_ne_zero (proj2 Q) ?_)
  · have := congrArg proj2 hA
    rw [map_pow, map_neg, hproj_S] at this
    rw [this]; simp only [map_neg, map_one]; ring
  · have := congrArg proj2 hM
    rw [map_pow, map_mul, map_neg, map_ofNat, hproj_S] at this
    rw [this]; simp only [map_mul, map_neg, map_ofNat]; ring
  · have := congrArg proj2 hQ
    rw [map_pow, map_add, map_one, hproj_S] at this
    rw [this]; simp only [map_sub, map_one]; ring

/-- **Lemma 6.3 over $\mathbb{R}$ (`lem:p_epsilon-irreducible`, `main.tex:1729-1746`)**: for every
$n \ge 3$ and $\varepsilon \in \mathbb{R}$, $\mathsf{HC}_{n,\varepsilon}$ is irreducible over
$\mathbb{R}$. -/
theorem irreducible_epsHcPoly_real {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) :
    Irreducible (epsHcPoly ℝ n ε) := by
  apply irreducible_real_of_complex
  rw [map_epsHcPoly]
  exact irreducible_epsHcPoly_complex hn (ε : ℂ)

/-- **Remark 6.4 (`main.tex:1734-1736`)**: for $n = 2$, $\mathsf{HC}_{2,\varepsilon}$ is irreducible
over $\mathbb{R}$ whenever $\varepsilon \neq 1$. -/
theorem irreducible_epsHcPoly_real_two {ε : ℝ} (hε : ε ≠ 1) :
    Irreducible (epsHcPoly ℝ 2 ε) := by
  let q : MvPolynomial (Fin 2) ℝ :=
    (∑ i : Fin 2, (MvPolynomial.X i ^ 2 - 1) ^ 2) - MvPolynomial.C ε
  have hC_shear : diffShearEquiv ℝ 2 (MvPolynomial.C ε) = MvPolynomial.C ε :=
    AlgEquiv.commutes _ ε
  have heq : epsHcPoly ℝ 2 ε = diffShearEquiv ℝ 2 (MvPolynomial.rename Sum.inl q) := by
    rw [epsHcPoly_eq_sum_sub]
    simp [q, map_sub, map_pow, hC_shear]
  rw [heq]
  refine (MulEquiv.irreducible_iff (diffShearEquiv ℝ 2).toMulEquiv).mpr
    (irreducible_rename_inl ?_)
  let B := MvPolynomial (Fin 1) ℝ
  let S : B := (MvPolynomial.X 0 ^ 2 - 1) ^ 2 - MvPolynomial.C ε
  have hfin_C : MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.C ε) =
      Polynomial.C (MvPolynomial.C ε) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  have hfin : MvPolynomial.finSuccEquiv ℝ 1 q =
      Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (1 + S) := by
    simp only [q, S, Fin.sum_univ_succ, Fin.sum_univ_zero, map_sub, map_add, map_pow, map_one,
      map_zero, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, hfin_C,
      map_ofNat]
    ring
  refine (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℝ 1).toRingEquiv.toMulEquiv).mp ?_
  change Irreducible (MvPolynomial.finSuccEquiv ℝ 1 q)
  rw [hfin]
  -- Pass from `MvPolynomial (Fin 1) ℝ` to `Polynomial ℝ` via `pUnitAlgEquiv` / `aeval (fun _ ↦ X)`.
  let toUni : B →ₐ[ℝ] Polynomial ℝ := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
  have hS_uni : toUni S = (Polynomial.X ^ 2 - 1) ^ 2 - Polynomial.C ε := by
    change MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
      ((MvPolynomial.X 0 ^ 2 - 1) ^ 2 - MvPolynomial.C ε) = _
    simp [Polynomial.algebraMap_eq]
  refine irreducible_depressed_quartic
    (fun A hA ↦ ?_) (fun M hM ↦ ?_) (fun Q hQ ↦ ?_)
  · -- `(toUni (A^2 - 1))^2 = C ε - (X^2 - 1)^2` has negative leading coeff `-1` at `X^4`,
    -- impossible for a square in `Polynomial ℝ`!
    have hu := congrArg toUni hA
    rw [map_pow, map_neg, hS_uni, neg_sub] at hu
    set P := toUni (A ^ 2 - 1)
    have hrhs_deg : (Polynomial.C ε - (Polynomial.X ^ 2 - 1) ^ 2 : Polynomial ℝ).natDegree = 4 := by
      have hex : (Polynomial.C ε - (Polynomial.X ^ 2 - 1) ^ 2 : Polynomial ℝ) =
          Polynomial.C (-1) * Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 2 +
            Polynomial.C (ε - 1) := by
        simp only [Polynomial.C_neg, Polynomial.C_1, Polynomial.C_ofNat, Polynomial.C_sub]; ring
      rw [hex, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
        have h1 : (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2).natDegree ≤ 2 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have h4 : (Polynomial.C (-1 : ℝ) * Polynomial.X ^ 4).natDegree = 4 := by simp
        simp only [Polynomial.natDegree_C]
        omega
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [Polynomial.leadingCoeff_pow] at hlc
    have hrhs_lc :
        (Polynomial.C ε - (Polynomial.X ^ 2 - 1) ^ 2 : Polynomial ℝ).leadingCoeff = -1 := by
      rw [Polynomial.leadingCoeff, hrhs_deg]
      have hex : (Polynomial.C ε - (Polynomial.X ^ 2 - 1) ^ 2 : Polynomial ℝ) =
          Polynomial.C (-1) * Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 2 +
            Polynomial.C (ε - 1) := by
        simp only [Polynomial.C_neg, Polynomial.C_sub, Polynomial.C_1, Polynomial.C_ofNat]; ring
      rw [hex]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C]
      norm_num
    rw [hrhs_lc] at hlc
    nlinarith [sq_nonneg P.leadingCoeff]
  · -- `(toUni M)^2 = -4 * toUni S` has leading coeff `-4` at `X^4`, impossible in `Polynomial ℝ`!
    have hu := congrArg toUni hM
    rw [map_pow, map_mul, map_neg, map_ofNat, hS_uni] at hu
    set P := toUni M
    have hrhs_deg : (-4 * ((Polynomial.X ^ 2 - 1) ^ 2 - Polynomial.C ε) : Polynomial ℝ).natDegree =
      4 := by
      have hex : (-4 * ((Polynomial.X ^ 2 - 1) ^ 2 - Polynomial.C ε) : Polynomial ℝ) =
          Polynomial.C (-4) * Polynomial.X ^ 4 + Polynomial.C 8 * Polynomial.X ^ 2 +
            Polynomial.C (4 * ε - 4) := by
        simp only [Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_sub, Polynomial.C_mul]; ring
      rw [hex, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
        have h1 : (Polynomial.C (8 : ℝ) * Polynomial.X ^ 2).natDegree ≤ 2 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have h4 : (Polynomial.C (-4 : ℝ) * Polynomial.X ^ 4).natDegree = 4 := by simp
        simp only [Polynomial.natDegree_C]
        omega
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [Polynomial.leadingCoeff_pow] at hlc
    have hrhs_lc :
        (-4 * ((Polynomial.X ^ 2 - 1) ^ 2 - Polynomial.C ε) : Polynomial ℝ).leadingCoeff = -4 := by
      rw [Polynomial.leadingCoeff, hrhs_deg]
      have hex : (-4 * ((Polynomial.X ^ 2 - 1) ^ 2 - Polynomial.C ε) : Polynomial ℝ) =
          Polynomial.C (-4) * Polynomial.X ^ 4 + Polynomial.C 8 * Polynomial.X ^ 2 +
            Polynomial.C (4 * ε - 4) := by
        simp only [Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_sub, Polynomial.C_mul]; ring
      rw [hex]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C]
      norm_num
    rw [hrhs_lc] at hlc
    nlinarith [sq_nonneg P.leadingCoeff]
  · -- `(toUni Q)^2 = X^4 - 2 X^2 + C (2 - ε)` forces `ε = 1`!
    have hu := congrArg toUni hQ
    rw [map_pow, map_add, map_one, hS_uni] at hu
    set P := toUni Q
    have hex : (1 + ((Polynomial.X ^ 2 - 1) ^ 2 - Polynomial.C ε) : Polynomial ℝ) =
        Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 - ε) := by
      simp only [Polynomial.C_sub, Polynomial.C_ofNat]; ring
    rw [hex] at hu
    have hrhs_deg :
        (Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 - ε) :
          Polynomial ℝ).natDegree = 4 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · simp
        · rw [Polynomial.natDegree_neg]
          exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
      · rw [Polynomial.natDegree_C]
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · simp
        · rw [Polynomial.natDegree_neg]
          exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega), eq_comm] at hu
      rw [hu, Polynomial.natDegree_zero] at hrhs_deg; omega
    have hP_deg2 : P.natDegree = 2 := by
      have h2 := Polynomial.natDegree_pow' (n := 2) (p :=
        P) (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hP_ne))
      rw [hu, hrhs_deg] at h2; omega
    have hP_form : P = Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
      ext k
      rcases k with _ | _ | _ | k
      · simp
      · simp [Polynomial.coeff_C_mul]
      · simp [Polynomial.coeff_C_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hP_sq : P ^ 2 =
        Polynomial.C (P.coeff 2 ^ 2) * Polynomial.X ^ 4 +
          Polynomial.C (2 * P.coeff 2 * P.coeff 1) * Polynomial.X ^ 3 +
          Polynomial.C (2 * P.coeff 2 * P.coeff 0 + P.coeff 1 ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (2 * P.coeff 1 * P.coeff 0) * Polynomial.X +
          Polynomial.C (P.coeff 0 ^ 2) := by
      conv_lhs => rw [hP_form]
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    rw [hP_sq] at hu
    have hc4 := congrArg (fun R : Polynomial ℝ ↦ R.coeff 4) hu
    have hc3 := congrArg (fun R : Polynomial ℝ ↦ R.coeff 3) hu
    have hc2 := congrArg (fun R : Polynomial ℝ ↦ R.coeff 2) hu
    have hc0 := congrArg (fun R : Polynomial ℝ ↦ R.coeff 0) hu
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc4 hc3 hc2 hc0
    norm_num at hc4 hc3 hc2 hc0
    exact hε (by
      rcases hc4 with h2 | h2 <;> (norm_num [h2] at hc3 hc2; rw [hc3] at hc2; nlinarith [hc0]))

/-- **Lemma 6.5 (`lem:hessian-p`, matrix formula, `main.tex:1753-1759`)**:
$\mathsf{H}_{X|Y}(\mathsf{HC}_{n,\varepsilon}) = -\mathrm{diag}(12 d_1^2 - 4, \dots,
12 d_n^2 - 4)$ where $d_i = X_i - Y_i$. -/
theorem mixedHessianPoly_epsHcPoly (F : Type*) [CommRing F] (n : ℕ) (ε : F) :
    mixedHessianPoly (epsHcPoly F n ε) =
      -_root_.Matrix.diagonal (fun i : Fin n ↦
        12 * (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2 - 4) := by
  refine _root_.Matrix.ext fun i j ↦ ?_
  rw [mixedHessianPoly_apply_eq_gradX_gradY, gradY_epsHcPoly]
  let d : MvPolynomial (Fin n ⊕ Fin n) F :=
    MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)
  have hd : gradX d i = if i = j then 1 else 0 := by
    change MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X (Sum.inl j) -
      MvPolynomial.X (Sum.inr j)) = _
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h ↦ hij (Sum.inl.inj h).symm
      simp [MvPolynomial.pderiv_X, hij, hne]
  have hexp :
      -4 * d * (d ^ 2 - 1) = MvPolynomial.C (-4 : F) * (d ^ 3 - d) := by
    simp only [map_neg, map_ofNat]; ring
  change gradX (-4 * d * (d ^ 2 - 1)) i = _
  rw [hexp, gradX_mul, gradX_C, mul_zero, add_zero, gradX_sub, gradX_pow, hd]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, _root_.Matrix.neg_apply, _root_.Matrix.diagonal_apply_eq,
      Nat.cast_ofNat, map_neg, map_ofNat]
    dsimp [d]; ring
  · simp [hij]

/-- **Lemma 6.5 (`lem:hessian-p`, determinant formula, `main.tex:1760-1765`)**. -/
theorem det_mixedHessianPoly_epsHcPoly (F : Type*) [CommRing F] (n : ℕ) (ε : F) :
    (mixedHessianPoly (epsHcPoly F n ε)).det =
      (-1) ^ n * ∏ i : Fin n,
        (12 * (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2 - 4) := by
  rw [mixedHessianPoly_epsHcPoly, ← neg_one_smul (MvPolynomial (Fin n ⊕ Fin n) F) _,
    _root_.Matrix.det_smul, Fintype.card_fin, _root_.Matrix.det_diagonal]

private theorem evalXY_borderedHessianDet_epsHcPoly_ne_zero (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    evalXY (borderedHessianDet (epsHcPoly ℝ (d + 1) ε))
      (fun i ↦ if i = 0 then Real.sqrt (1 + Real.sqrt ε) else 1, fun _ ↦ 0) ≠ 0 := by
  let d0 : ℝ := Real.sqrt (1 + Real.sqrt ε)
  have hd0_pos : 0 < d0 := Real.sqrt_pos.mpr (by positivity)
  have hd0_sq : d0 ^ 2 = 1 + Real.sqrt ε := Real.sq_sqrt (by positivity)
  let u : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    (fun i ↦ if i = 0 then d0 else 1, fun _ ↦ 0)
  let v0 : ℝ := 4 * d0 * Real.sqrt ε
  have hv0_ne : v0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd0_pos.ne') (Real.sqrt_ne_zero'.mpr hε)
  let Ddiag : Fin (d + 1) → ℝ := fun i ↦ if i = 0 then -(12 * d0 ^ 2 - 4) else -8
  have hev4 : evalXY (4 : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ) u = 4 := by
    rw [show (4 : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ) = ((4 : ℕ) : _) by norm_num,
      evalXY_natCast]; norm_num
  have hev12 : evalXY (12 : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ) u = 12 := by
    rw [show (12 : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ) = ((12 : ℕ) : _) by norm_num,
      evalXY_natCast]; norm_num
  rw [evalXY_borderedHessianDet]
  have hmat_u :
      ((borderedHessianMatrix (epsHcPoly ℝ (d + 1) ε)).map fun q ↦ evalXY q u) =
      _root_.Matrix.fromBlocks (_root_.Matrix.diagonal Ddiag)
        (_root_.Matrix.of fun i (_ : Unit) ↦ if i = 0 then v0 else 0)
        (_root_.Matrix.of fun (_ : Unit) j ↦ if j = 0 then -v0 else 0)
        (0 : _root_.Matrix Unit Unit ℝ) := by
    ext r s
    rcases r with i | w <;> rcases s with j | v
    · simp only [_root_.Matrix.map_apply, borderedHessianMatrix_inl_inl,
        mixedHessianPoly_epsHcPoly, _root_.Matrix.fromBlocks_apply₁₁, _root_.Matrix.neg_apply,
        _root_.Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi0 : i = 0 <;> simp [u, Ddiag, hi0, hev4, hev12]; ring
      · simp [hij]
    · cases v
      simp only [_root_.Matrix.map_apply, borderedHessianMatrix_inl_inr, gradX_epsHcPoly,
        _root_.Matrix.fromBlocks_apply₁₂, _root_.Matrix.of_apply, evalXY_mul, evalXY_sub,
        evalXY_pow, evalXY_one, evalXY_X_inl, evalXY_X_inr]
      by_cases hi0 : i = 0
      · subst hi0; simp [u, v0, hd0_sq, hev4]
      · simp [u, hi0]
    · cases w
      simp only [_root_.Matrix.map_apply, borderedHessianMatrix_inr_inl, gradY_epsHcPoly,
        _root_.Matrix.fromBlocks_apply₂₁, _root_.Matrix.of_apply, evalXY_mul, evalXY_neg,
        evalXY_sub, evalXY_pow, evalXY_one, evalXY_X_inl, evalXY_X_inr]
      by_cases hj0 : j = 0
      · subst hj0; simp [u, v0, hd0_sq, hev4]
      · simp [u, hj0]
    · cases w; cases v
      simp only [_root_.Matrix.map_apply, borderedHessianMatrix_inr_inr, evalXY_zero,
        _root_.Matrix.fromBlocks_apply₂₂, _root_.Matrix.zero_apply]
  rw [hmat_u, det_bordered_diagonal_single_zero]
  have hprod : (∏ i : Fin d, Ddiag i.succ) = (-8 : ℝ) ^ d := by
    simp [Ddiag, Fin.succ_ne_zero]
  rw [hprod]
  exact mul_ne_zero (by nlinarith [sq_pos_of_ne_zero hv0_ne]) (pow_ne_zero d (by norm_num))

/-- **Theorem 6.6 (`thm:epsilon-hypercube`, real case, `main.tex:1783-1799`)**: for every $n \ge 3$
and $\varepsilon > 0$,
$\mathrm{PCC}_{\mathbb{R}}(S(\mathsf{HC}_{n,\varepsilon})) =
\mathrm{DCC}_{\mathbb{R}}(S(\mathsf{HC}_{n,\varepsilon})) = 2n$. -/
theorem pccReal_dccReal_epsHcPoly {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    pccReal (thresholdSetXY (epsHcPoly ℝ n ε)) = 2 * n ∧
      dccReal (thresholdSetXY (epsHcPoly ℝ n ε)) = 2 * n := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  let d0 : ℝ := Real.sqrt (1 + Real.sqrt ε)
  have hd0_sq : d0 ^ 2 = 1 + Real.sqrt ε := Real.sq_sqrt (by positivity)
  let u : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    (fun i ↦ if i = 0 then d0 else 1, fun _ ↦ 0)
  have hu_zero : evalXY (epsHcPoly ℝ (d + 1) ε) u = 0 := by
    simp [u, Fin.sum_univ_succ, hd0_sq, Real.sq_sqrt hε.le]
  have hRF_u := evalXY_borderedHessianDet_epsHcPoly_ne_zero d hε
  have hlb := framework_real_threshold (irreducible_epsHcPoly_real hn ε) hu_zero hRF_u
  have hub := dccReal_thresholdSetXY_le (epsHcPoly ℝ (d + 1) ε)
  have hmid := pccReal_le_dccReal (thresholdSetXY (epsHcPoly ℝ (d + 1) ε))
  exact ⟨le_antisymm (hmid.trans hub) hlb, le_antisymm hub (hlb.trans hmid)⟩

/-- **Theorem 6.6 (`thm:epsilon-hypercube`, complex case, `main.tex:1800-1806`)**: for every
$n \ge 3$ and $\varepsilon > 0$,
$\mathrm{PCC}_{\mathbb{C}}(V(\mathsf{HC}_{n,\varepsilon})) =
\mathrm{DCC}_{\mathbb{C}}(V(\mathsf{HC}_{n,\varepsilon})) = 2n$. -/
theorem pccComplex_dccComplex_epsHcPoly {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    pccComplex (zeroSetXY (epsHcPoly ℂ n (ε : ℂ))) = 2 * n ∧
      dccComplex (zeroSetXY (epsHcPoly ℂ n (ε : ℂ))) = 2 * n := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  let d0 : ℝ := Real.sqrt (1 + Real.sqrt ε)
  have hd0_sq : d0 ^ 2 = 1 + Real.sqrt ε := Real.sq_sqrt (by positivity)
  let uR : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    (fun i ↦ if i = 0 then d0 else 1, fun _ ↦ 0)
  let uC : (Fin (d + 1) → ℂ) × (Fin (d + 1) → ℂ) :=
    (Complex.ofReal ∘ uR.1, Complex.ofReal ∘ uR.2)
  have huC_zero : evalXY (epsHcPoly ℂ (d + 1) (ε : ℂ)) uC = 0 := by
    change evalXY (epsHcPoly ℂ (d + 1) (Complex.ofRealHom ε)) uC = 0
    rw [← map_epsHcPoly Complex.ofRealHom (d + 1) ε, evalXY_map_ofReal, Complex.ofReal_eq_zero]
    simp [uR, Fin.sum_univ_succ, hd0_sq, Real.sq_sqrt hε.le]
  have huC_RF : evalXY (borderedHessianDet (epsHcPoly ℂ (d + 1) (ε : ℂ))) uC ≠ 0 := by
    change evalXY (borderedHessianDet (epsHcPoly ℂ (d + 1) (Complex.ofRealHom ε))) uC ≠ 0
    rw [← map_epsHcPoly Complex.ofRealHom (d + 1) ε, ← mvMap_borderedHessianDet,
      evalXY_map_ofReal, Complex.ofReal_ne_zero]
    exact evalXY_borderedHessianDet_epsHcPoly_ne_zero d hε
  have hlb := framework_complex_hypersurface (irreducible_epsHcPoly_complex hn (ε : ℂ))
    huC_zero huC_RF
  have hub := dccField_zeroSetXY_le (epsHcPoly ℂ (d + 1) (ε : ℂ))
  have hmid := pccField_le_dccField (zeroSetXY (epsHcPoly ℂ (d + 1) (ε : ℂ)))
  exact ⟨le_antisymm (hmid.trans hub) hlb, le_antisymm hub (hlb.trans hmid)⟩

/-! ### Section 6.3: Inner Product, Theorem 1.1, and Bilinear Forms (`main.tex:128, 1853-1964`) -/

/-- Irreducibility of $\mathsf{IP}_n(X, Y) = \sum_{i=1}^n X_i Y_i$ over any field $F$ for
$n \ge 2$ (`main.tex:1878`). -/
theorem irreducible_ipPoly {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    Irreducible (ipPoly F n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  -- Separate `Sum.inl 0` via `renameEquiv` to `Fin (2 * m + 1 + 1)` and `finSuccEquiv`!
  let eIdx : (Fin (m + 1) ⊕ Fin (m + 1)) ≃ Fin (2 * m + 1 + 1) :=
    { toFun := fun w ↦ match w with
        | Sum.inl i => if h : i.1 = 0 then 0 else ⟨i.1, by omega⟩
        | Sum.inr j => ⟨m + 1 + j.1, by omega⟩
      invFun := fun k ↦
        if h0 : k.1 = 0 then Sum.inl 0
        else if hm1 : k.1 < m + 1 then Sum.inl ⟨k.1, hm1⟩
        else Sum.inr ⟨k.1 - (m + 1), by omega⟩
      left_inv := fun w ↦ by
        rcases w with ⟨i, hi⟩ | ⟨j, hj⟩
        · by_cases h : i = 0
          · subst h; simp
          · simp [h, hi]
        · have h1 : m + 1 + j ≠ 0 := by omega
          have h2 : ¬ m + 1 + j < m + 1 := by omega
          simp only [h1, ↓reduceDIte, h2, Sum.inr.injEq]
          ext; dsimp; omega
      right_inv := fun ⟨k, hk⟩ ↦ by
        by_cases h0 : k = 0
        · subst h0; simp
        · by_cases hm1 : k < m + 1
          · simp [h0, hm1]
          · simp only [h0, ↓reduceDIte, hm1]
            ext; dsimp; omega }
  let B := MvPolynomial (Fin (2 * m + 1)) F
  let y0_idx : Fin (2 * m + 1) := ⟨m, by omega⟩
  let a1 : B := MvPolynomial.X y0_idx
  let a0 : B := ∑ r : Fin m,
    MvPolynomial.X ⟨r.1, by omega⟩ * MvPolynomial.X ⟨m + 1 + r.1, by omega⟩
  let Plin : Polynomial B := Polynomial.C a1 * Polynomial.X + Polynomial.C a0
  let Ψ := (MvPolynomial.renameEquiv F eIdx).toRingEquiv.trans
    (MvPolynomial.finSuccEquiv F (2 * m + 1)).toRingEquiv
  have hΨ_ip : Ψ (ipPoly F (m + 1)) = Plin := by
    have h0_inl : eIdx (Sum.inl 0) = 0 := by simp [eIdx]
    have h0_inr : eIdx (Sum.inr 0) = y0_idx.succ := by ext; simp [eIdx, y0_idx]
    have hr_inl (r : Fin m) : eIdx (Sum.inl r.succ) = (⟨r.1, by omega⟩ : Fin (2 * m + 1)).succ := by
      ext; simp [eIdx, Fin.succ_ne_zero]
    have hr_inr (r : Fin m) :
        eIdx (Sum.inr r.succ) = (⟨m + 1 + r.1, by omega⟩ : Fin (2 * m + 1)).succ := by
      ext; simp [eIdx]; omega
    change (MvPolynomial.finSuccEquiv F (2 * m + 1))
      ((MvPolynomial.renameEquiv F eIdx) (ipPoly F (m + 1))) = Plin
    rw [ipPoly_succ]
    simp only [Plin, a1, a0, map_add, map_sum, map_mul, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, h0_inl, h0_inr, hr_inl, hr_inr, MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ]
    ring
  refine (MulEquiv.irreducible_iff Ψ.toMulEquiv).mp ?_
  change Irreducible (Ψ (ipPoly F (m + 1)))
  rw [hΨ_ip]
  -- Check `a1 = X y0_idx` is irreducible in `B`, and `¬ (a1 ∣ a0)`!
  have ha1_ne : a1 ≠ 0 := MvPolynomial.X_ne_zero y0_idx
  have ha1_irr : Irreducible a1 := by
    have hdeg1 : a1.totalDegree = 1 := MvPolynomial.totalDegree_X y0_idx
    refine ⟨fun hu ↦ ?_, fun u v huv ↦ ?_⟩
    · have hd0 := (isUnit_mvPoly_iff_eq_C.mp hu).1; omega
    · have hu0 : u ≠ 0 := fun h0 ↦ ha1_ne (by rw [huv, h0, zero_mul])
      have hv0 : v ≠ 0 := fun h0 ↦ ha1_ne (by rw [huv, h0, mul_zero])
      have hd := totalDegree_mul_eq hu0 hv0
      rw [← huv, hdeg1] at hd
      by_cases hud : u.totalDegree = 0
      · left; refine isUnit_mvPoly_iff_eq_C.mpr ⟨hud, fun hc0 ↦ hu0 ?_⟩
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hud, hc0, map_zero]
      · right; have hvd : v.totalDegree = 0 := by omega
        refine isUnit_mvPoly_iff_eq_C.mpr ⟨hvd, fun hc0 ↦ hv0 ?_⟩
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hvd, hc0, map_zero]
  have hndvd_a0 : ¬ (a1 ∣ a0) := by
    rintro ⟨q, hq⟩
    let pt : Fin (2 * m + 1) → F := fun k ↦
      if k.1 = 0 ∨ k.1 = m + 1 then 1 else 0
    have hev := congrArg (MvPolynomial.eval pt) hq
    have ha1_pt : MvPolynomial.eval pt a1 = 0 := by
      simp only [a1, MvPolynomial.eval_X, pt, y0_idx]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    have ha0_pt : MvPolynomial.eval pt a0 = 1 := by
      simp only [a0, map_sum, map_mul, MvPolynomial.eval_X]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [pt]
      · intro r _ hr0
        have hr_ne : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        have h1 : ¬ (r.1 = 0 ∨ r.1 = m + 1) := by have := r.isLt; have := hr_ne; omega
        simp [pt, h1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [map_mul, ha1_pt, zero_mul, ha0_pt] at hev
    exact one_ne_zero hev
  have hPlin_deg : Plin.natDegree = 1 := by
    dsimp [Plin]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul ha1_ne, Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C_mul ha1_ne, Polynomial.natDegree_X, Polynomial.natDegree_C]
      omega
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun f g hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hfg
    have := congrArg (fun Q : Polynomial B ↦ Q.coeff 1) hfg
    simp [Plin, ha1_ne] at this
  have hg0 : g ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfg
    have := congrArg (fun Q : Polynomial B ↦ Q.coeff 1) hfg
    simp [Plin, ha1_ne] at this
  have hsum_deg : f.natDegree + g.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hPlin_deg]
  by_cases hf_d0 : f.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hf_d0] at hfg ⊢
    have hc1 := congrArg (fun Q : Polynomial B ↦ Q.coeff 1) hfg
    have hc0 := congrArg (fun Q : Polynomial B ↦ Q.coeff 0) hfg
    simp only [Plin, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, ↓reduceIte, mul_one, add_zero, one_ne_zero, mul_zero,
      zero_add] at hc1 hc0
    rcases ha1_irr.isUnit_or_isUnit hc1 with hfu | hgu
    · exact Or.inl (hfu.map Polynomial.C)
    · exfalso
      obtain ⟨ug, hug⟩ := hgu
      exact hndvd_a0 ⟨(↑ug⁻¹ : B) * g.coeff 0, by
        calc a0 = f.coeff 0 * g.coeff 0 := hc0
          _ = (a1 * ↑ug⁻¹) * g.coeff 0 := by
            congr 1; rw [hc1, ← hug, mul_assoc, Units.mul_inv, mul_one]
          _ = a1 * (↑ug⁻¹ * g.coeff 0) := mul_assoc _ _ _⟩
  · have hg_d0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_d0, mul_comm f] at hfg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_d0]
    have hc1 := congrArg (fun Q : Polynomial B ↦ Q.coeff 1) hfg
    have hc0 := congrArg (fun Q : Polynomial B ↦ Q.coeff 0) hfg
    simp only [Plin, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, ↓reduceIte, mul_one, add_zero, one_ne_zero, mul_zero,
      zero_add] at hc1 hc0
    rcases ha1_irr.isUnit_or_isUnit hc1 with hgu | hfu
    · exact Or.inr (hgu.map Polynomial.C)
    · exfalso
      obtain ⟨uf, huf⟩ := hfu
      exact hndvd_a0 ⟨(↑uf⁻¹ : B) * f.coeff 0, by
        calc a0 = g.coeff 0 * f.coeff 0 := hc0
          _ = (a1 * ↑uf⁻¹) * f.coeff 0 := by
            congr 1; rw [hc1, ← huf, mul_assoc, Units.mul_inv, mul_one]
          _ = a1 * (↑uf⁻¹ * f.coeff 0) := mul_assoc _ _ _⟩

/-- **Boundary Claim in Theorem 6.7 (`main.tex:1883-1919`)**: for $n \ge 1$,
$\partial S(\mathsf{IP}_n) = V(\mathsf{IP}_n)$. -/
theorem euclideanBoundaryXY_thresholdSetXY_ipPoly {n : ℕ} (hn : 1 ≤ n) :
    euclideanBoundaryXY (thresholdSetXY (ipPoly ℝ n)) = zeroSetXY (ipPoly ℝ n) := by
  ext u
  rw [euclideanBoundaryXY_eq_frontier, frontier, Set.mem_sdiff, Metric.mem_closure_iff,
    mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  have hcont : Continuous (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ evalXY (ipPoly ℝ n) w) :=
    continuous_evalXY (ipPoly ℝ n)
  refine ⟨fun ⟨hcl, hint⟩ ↦ ?_, fun hu0 ↦ ⟨fun ε hε ↦ ?_, fun ⟨ε, hε, hball⟩ ↦ ?_⟩⟩
  · change evalXY (ipPoly ℝ n) u = 0
    rcases lt_trichotomy (evalXY (ipPoly ℝ n) u) 0 with hlt | heq | hgt
    · obtain ⟨δ, hδ, hb⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_lt hcont continuous_const).mem_nhds hlt)
      exact absurd ⟨δ, hδ, fun w hw ↦ (hb hw).le⟩ hint
    · exact heq
    · obtain ⟨δ, hδ, hb⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hcont).mem_nhds hgt)
      obtain ⟨w, hwS, hwu⟩ := hcl δ hδ
      have hwpos : 0 < evalXY (ipPoly ℝ n) w := hb (Metric.mem_ball'.mpr hwu)
      have hwle : evalXY (ipPoly ℝ n) w ≤ 0 := hwS
      linarith
  · -- Construct a point `w ∈ ball u ε` with `evalXY (ipPoly ℝ n) w ≤ 0` (`u ∈ V(IP_n)` itself!).
    exact ⟨u, show evalXY (ipPoly ℝ n) u ≤ 0 by rw [show evalXY (ipPoly ℝ n) u = 0 from hu0],
      by simp [hε]⟩
  · -- Construct a point `w ∈ ball u ε` with `0 < evalXY (ipPoly ℝ n) w` (`main.tex:1894-1918`).
    have hip_eq (x y : Fin n → ℝ) : evalXY (ipPoly ℝ n) (x, y) = ∑ i : Fin n, x i * y i :=
      evalXY_ipPoly (x, y)
    have hu_sum : ∑ i : Fin n, u.1 i * u.2 i = 0 := by rw [← hip_eq]; exact hu0
    by_cases hx0 : u.1 = 0
    · by_cases hy0 : u.2 = 0
      · -- Both `X = 0` and `Y = 0`: perturb index `⟨0, hn⟩` by `t = ε / 2 > 0`!
        let i₀ : Fin n := ⟨0, hn⟩
        let t : ℝ := ε / 2
        let w : (Fin n → ℝ) × (Fin n → ℝ) :=
          (fun i ↦ if i = i₀ then t else 0, fun j ↦ if j = i₀ then t else 0)
        have hwB : w ∈ Metric.ball u ε := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨(dist_pi_lt_iff hε).mpr fun i ↦ ?_, (dist_pi_lt_iff hε).mpr fun j ↦ ?_⟩
          · by_cases h : i = i₀ <;>
              simp [w, hx0, h, t, abs_of_pos hε] <;> linarith
          · by_cases h : j = i₀ <;>
              simp [w, hy0, h, t, abs_of_pos hε] <;> linarith
        have hwle : evalXY (ipPoly ℝ n) w ≤ 0 := hball hwB
        rw [hip_eq, Finset.sum_eq_single i₀] at hwle
        · simp only [↓reduceIte] at hwle
          have ht : 0 < t := half_pos hε
          nlinarith
        · intro i _ hi; simp [hi]
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      · -- `X = 0` and `Y ≠ 0`: set `w = (t • Y, Y)` for small `t > 0`!
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy0
        let M : ℝ := 1 + ∑ j : Fin n, |u.2 j|
        have hM_pos : 0 < M := by
          have : 0 ≤ ∑ j : Fin n, |u.2 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
        let t : ℝ := ε / (2 * M)
        have ht_pos : 0 < t := div_pos hε (by positivity)
        let w : (Fin n → ℝ) × (Fin n → ℝ) := (fun i ↦ t * u.2 i, u.2)
        have hwB : w ∈ Metric.ball u ε := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨(dist_pi_lt_iff hε).mpr fun i ↦ ?_, by simp [w, hε]⟩
          rw [hx0, Pi.zero_apply, Real.dist_eq, sub_zero, abs_mul, abs_of_pos ht_pos]
          have hle_M : |u.2 i| < M := by
            have : |u.2 i| ≤ ∑ j : Fin n, |u.2 j| :=
              Finset.single_le_sum (f :=
                fun j : Fin n ↦ |u.2 j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            dsimp [M]; linarith
          dsimp [t]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        have hwle : evalXY (ipPoly ℝ n) w ≤ 0 := hball hwB
        rw [hip_eq] at hwle
        have hpos_sum : 0 < ∑ i : Fin n, t * u.2 i * u.2 i := by
          have hsq : 0 < (u.2 j₀) ^ 2 := sq_pos_of_ne_zero hj₀
          have hj_term : t * (u.2 j₀) ^ 2 ≤ ∑ i : Fin n, t * u.2 i * u.2 i := by
            have := Finset.single_le_sum (f := fun i : Fin n ↦ t * u.2 i * u.2 i)
              (fun i _ ↦ by nlinarith [sq_nonneg (u.2 i)]) (Finset.mem_univ j₀)
            linarith
          nlinarith
        linarith
    · -- `X ≠ 0`: set `w = (X, Y + t • X)` for small `t > 0`!
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
      let M : ℝ := 1 + ∑ i : Fin n, |u.1 i|
      have hM_pos : 0 < M := by
        have : 0 ≤ ∑ i : Fin n, |u.1 i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      let t : ℝ := ε / (2 * M)
      have ht_pos : 0 < t := div_pos hε (by positivity)
      let w : (Fin n → ℝ) × (Fin n → ℝ) := (u.1, fun j ↦ u.2 j + t * u.1 j)
      have hwB : w ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨by simp [w, hε], (dist_pi_lt_iff hε).mpr fun j ↦ ?_⟩
        simp only [w, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos ht_pos]
        have hle_M : |u.1 j| < M := by
          have : |u.1 j| ≤ ∑ i : Fin n, |u.1 i| :=
            Finset.single_le_sum (f :=
              fun i : Fin n ↦ |u.1 i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          dsimp [M]; linarith
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      have hwle : evalXY (ipPoly ℝ n) w ≤ 0 := hball hwB
      rw [hip_eq] at hwle
      have hexp :
          (∑ i : Fin n, u.1 i * (u.2 i + t * u.1 i)) =
            (∑ i : Fin n, u.1 i * u.2 i) + t * ∑ i : Fin n, (u.1 i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hexp, hu_sum, zero_add] at hwle
      have hsq_pos : 0 < ∑ i : Fin n, (u.1 i) ^ 2 := by
        have h1 : (u.1 i₀) ^ 2 ≤ ∑ i : Fin n, (u.1 i) ^ 2 :=
          Finset.single_le_sum (f :=
            fun i : Fin n ↦ (u.1 i) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
        nlinarith [sq_pos_of_ne_zero hi₀]
      nlinarith

/-- **Theorem 6.7 over $\mathbb{R}$ (`thm:inner-product-set-recognition`, `main.tex:1864-1875`)**:
for every $n \ge 3$, $\mathrm{PCC}_{\mathbb{R}}(S(\mathsf{IP}_n)) \ge 2(n - 2)$. -/
theorem pccReal_ipPoly_ge {n : ℕ} (hn : 3 ≤ n) :
    (2 * (n - 2) : ℕ∞) ≤ pccReal (thresholdSetXY (ipPoly ℝ n)) := by
  have hirr := irreducible_ipPoly (F := ℝ) (by omega : 2 ≤ n)
  -- Verify `semialgebraicDimXY (∂ S(IP_n) ∩ V(IP_n)) = 2n - 1` via Proposition 2.3 at
  -- `u = ((1, 0, …, 0), 0)` (`main.tex:1880-1882`).
  have hbnd := euclideanBoundaryXY_thresholdSetXY_ipPoly (by omega : 1 ≤ n)
  rw [show (2 * (n - 2) : ℕ∞) = (2 * (n - 2) : ℕ∞) from rfl]
  refine framework_real_mixed_hessian (r := n) hirr ?_ id id ?_
  · rw [hbnd, inter_self]
    let eIdx := sumFinEquivFin2n n
    let p : MvPolynomial (Fin (2 * n)) ℝ := MvPolynomial.renameEquiv ℝ eIdx (ipPoly ℝ n)
    have hp0 : p ≠ 0 := fun h0 ↦ hirr.ne_zero ((MvPolynomial.renameEquiv ℝ eIdx).injective
      (h0.trans (map_zero _).symm))
    have himg : xyEquivFin2n ℝ n '' zeroSetXY (ipPoly ℝ n) = zeroSet p :=
      image_xyEquivFin2n_zeroSetXY (ipPoly ℝ n)
    rw [semialgebraicDimXY_eq_of_image_eq himg]
    let u₀ : (Fin n → ℝ) × (Fin n → ℝ) :=
      (fun i ↦ if i.1 = 0 then 1 else 0, fun _ ↦ 0)
    let x₀ : Fin (2 * n) → ℝ := xyEquivFin2n ℝ n u₀
    have hx₀_p : x₀ ∈ zeroSet p := by
      rw [← himg]
      refine mem_image_of_mem _ ?_
      simp [u₀]
    let j₀ : Fin n := ⟨0, by omega⟩
    let idx_y0 : Fin (2 * n) := eIdx (Sum.inr j₀)
    have hgrad_ne : MvPolynomial.eval x₀ (gradPoly p idx_y0) ≠ 0 := by
      rw [eval_gradPoly]
      dsimp [p, idx_y0, x₀, eIdx]
      rw [pderiv_renameEquiv, eval_renameEquiv_sumFinEquivFin2n, pderiv_inr_ipPoly]
      simp [u₀, j₀]
    exact semialgebraicDim_zeroSet_of_exists_grad_ne_zero hp0 hx₀_p hgrad_ne
  · simp only [_root_.Matrix.submatrix_id_id, mixedHessianPoly_ipPoly, _root_.Matrix.det_one]
    exact fun hd ↦ hirr.not_isUnit (isUnit_of_dvd_one hd)

/-- **Theorem 6.7 over $\mathbb{C}$ (`thm:inner-product-set-recognition`, `main.tex:1864-1875`)**:
for every $n \ge 3$, $\mathrm{PCC}_{\mathbb{C}}(V(\mathsf{IP}_n)) \ge 2(n - 2)$. -/
theorem pccComplex_ipPoly_ge {n : ℕ} (hn : 3 ≤ n) :
    (2 * (n - 2) : ℕ∞) ≤ pccComplex (zeroSetXY (ipPoly ℂ n)) := by
  have hirr := irreducible_ipPoly (F := ℂ) (by omega : 2 ≤ n)
  refine framework_complex_mixed_hessian (r := n)
    (isConstructibleSetXY_zeroSetXY _) (complexAlgDimXY_zeroSetXY_of_irreducible hirr) hirr
    (subset_zariskiClosureXY _) id id ?_
  simp only [_root_.Matrix.submatrix_id_id, mixedHessianPoly_ipPoly, _root_.Matrix.det_one]
  exact fun hd ↦ hirr.not_isUnit (isUnit_of_dvd_one hd)

/-- Deterministic corollaries of Theorem 6.7 (`main.tex:1872-1874`). -/
theorem dccReal_ipPoly_ge {n : ℕ} (hn : 3 ≤ n) :
    (2 * (n - 2) : ℕ∞) ≤ dccReal (thresholdSetXY (ipPoly ℝ n)) :=
  (pccReal_ipPoly_ge hn).trans (pccReal_le_dccReal _)

theorem dccComplex_ipPoly_ge {n : ℕ} (hn : 3 ≤ n) :
    (2 * (n - 2) : ℕ∞) ≤ dccComplex (zeroSetXY (ipPoly ℂ n)) :=
  (pccComplex_ipPoly_ge hn).trans (pccField_le_dccField _)

/-- **Theorem 1.1 (`thm:grigoriev`, Grigoriev 2008 Proposition 3.1 & Corollary 3.2,
`main.tex:128-131`)**: $\mathrm{PCC}_{\mathbb{R}}(S(\mathsf{IP}_n)) \ge 2(n - 3)$ and
$\mathrm{PCC}_{\mathbb{C}}(V(\mathsf{IP}_n)) \ge 2(n - 3)$. -/
theorem grigoriev_ipPoly_bounds (n : ℕ) :
    (2 * (n - 3) : ℕ∞) ≤ pccReal (thresholdSetXY (ipPoly ℝ n)) ∧
      (2 * (n - 3) : ℕ∞) ≤ pccComplex (zeroSetXY (ipPoly ℂ n)) := by
  by_cases hn3 : 3 ≤ n
  · have hle : (2 * (n - 3) : ℕ∞) ≤ (2 * (n - 2) : ℕ∞) := by
      exact_mod_cast (show 2 * (n - 3) ≤ 2 * (n - 2) by omega)
    exact ⟨hle.trans (pccReal_ipPoly_ge hn3), hle.trans (pccComplex_ipPoly_ge hn3)⟩
  · have hsub : (n : ℕ∞) - 3 = 0 := tsub_eq_zero_of_le (by exact_mod_cast (show n ≤ 3 by omega))
    simp [hsub]

/-- **Corollary 6.8 over $\mathbb{R}$ (`thm:bilinear-form-bounds`, `main.tex:1940-1949`)**: for
any $A \in \mathbb{R}^{n \times n}$ of rank $r = A.\mathrm{rank} \ge 1$,
$2(r - 2) \le \mathrm{PCC}_{\mathbb{R}}(S(\mathsf{BF}_{n,A})) \le
\mathrm{DCC}_{\mathbb{R}}(S(\mathsf{BF}_{n,A})) \le 2r$. -/
theorem bilinear_form_bounds_real {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℝ) :
    (2 * (A.rank - 2) : ℕ∞) ≤ pccReal (thresholdSetXY (bfPoly A)) ∧
      pccReal (thresholdSetXY (bfPoly A)) ≤ dccReal (thresholdSetXY (bfPoly A)) ∧
      dccReal (thresholdSetXY (bfPoly A)) ≤ 2 * A.rank := by
  obtain ⟨hdcc, hpcc⟩ := bilinear_form_equiv_ip_real A
  refine ⟨?_, pccReal_le_dccReal _, hdcc.trans_le (dccReal_thresholdSetXY_le _)⟩
  rw [hpcc]
  by_cases hr3 : 3 ≤ A.rank
  · exact pccReal_ipPoly_ge hr3
  · have hsub : (A.rank : ℕ∞) - 2 = 0 :=
      tsub_eq_zero_of_le (by exact_mod_cast (show A.rank ≤ 2 by omega))
    simp [hsub]

/-- **Corollary 6.8 over $\mathbb{C}$ (`thm:bilinear-form-bounds`, `main.tex:1950-1958`)**: for
any $A \in \mathbb{C}^{n \times n}$ of rank $r = A.\mathrm{rank} \ge 1$,
$2(r - 2) \le \mathrm{PCC}_{\mathbb{C}}(V(\mathsf{BF}_{n,A})) \le
\mathrm{DCC}_{\mathbb{C}}(V(\mathsf{BF}_{n,A})) \le 2r$. -/
theorem bilinear_form_bounds_complex {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℂ) :
    (2 * (A.rank - 2) : ℕ∞) ≤ pccComplex (zeroSetXY (bfPoly A)) ∧
      pccComplex (zeroSetXY (bfPoly A)) ≤ dccComplex (zeroSetXY (bfPoly A)) ∧
      dccComplex (zeroSetXY (bfPoly A)) ≤ 2 * A.rank := by
  obtain ⟨hdcc, hpcc⟩ := bilinear_form_equiv_ip_complex A
  refine ⟨?_, pccField_le_dccField _, hdcc.trans_le (dccField_zeroSetXY_le _)⟩
  rw [hpcc]
  by_cases hr3 : 3 ≤ A.rank
  · exact pccComplex_ipPoly_ge hr3
  · have hsub : (A.rank : ℕ∞) - 2 = 0 :=
      tsub_eq_zero_of_le (by exact_mod_cast (show A.rank ≤ 2 by omega))
    simp [hsub]


end Papers.arxiv_2609_17082
