module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.DoubleDualConj

import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Symbolic Row-Vector Reduction Modulo $\psi^\vee$

This module develops the $c$-parametrized row-vector evaluation and reduction loop
`reduceModDualDrinfeld` modulo $\mathrm{Der}_{\mathrm{in}}(\psi^\vee, C)$ used in Algorithm 3
of `arXiv:2606.14399`.

## Main declarations

* `Papers.arxiv_2606_14399.interpSymb`, `Papers.arxiv_2606_14399.interpRow`,
  `Papers.arxiv_2606_14399.coeff_interpSymb`
* `Papers.arxiv_2606_14399.reduceModDualDrinfeld`,
  `Papers.arxiv_2606_14399.diffConst_reduceModDualDrinfeld`,
  `Papers.arxiv_2606_14399.reduceModDualDrinfeld_add`,
  `Papers.arxiv_2606_14399.reduceModDualDrinfeld_smul`,
  `Papers.arxiv_2606_14399.reduceModDualDrinfeld_baseChange`,
  `Papers.arxiv_2606_14399.reduceModDualDrinfeld_spec`,
  `Papers.arxiv_2606_14399.reduceModDualDrinfeld_eq_of_infinite`,
  `Papers.arxiv_2606_14399.reduceModDualDrinfeld_congr_iff`

## Source correspondence

* `DDC.tex:573-637`: `interpSymb`, `interpRow`, `reduceModDualDrinfeld`,
  `reduceModDualDrinfeld_spec`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

section DoubleDualReduce

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma X_ne_zero_L {L : Type w} [Field L] [Algebra F L] : (X : FrobeniusSkewPoly F L) ≠ 0 :=
  fun h ↦ by have := congrArg TauCeti.OreExtension.natDegree h; simp at this

private lemma C_ne_zero_of {L : Type w} [Field L] [Algebra F L] {a : L} (ha : a ≠ 0) :
    (C a : FrobeniusSkewPoly F L) ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff 0) h)

private lemma frobPow_ne_zero (k : ℕ) {a : K} (ha : a ≠ 0) : frobPow F K k a ≠ 0 :=
  frobPow_apply F K k a ▸ pow_ne_zero _ ha

private lemma evalLinearHom_X_pow (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (n : ℕ) (x : L) :
    evalLinearHom F K L (X ^ n) x = x ^ (Nat.card F ^ n) := by
  induction n with | zero => simp | succ k ih =>
    rw [pow_succ', map_mul]; change evalLinearHom F K L X (evalLinearHom F K L (X ^ k) x) = _
    rw [evalLinearHom_X, ih, pow_succ, pow_mul]

private lemma evalLinearHom_C_mul (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (a : K) (p : FrobeniusSkewPoly F K) (x : L) :
    evalLinearHom F K L (C a * p) x = algebraMap K L a * evalLinearHom F K L p x := by
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C]

private lemma algebraMap_frobPow (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    (k : ℕ) (a : K) :
    algebraMap K L (frobPow F K k a) = frobPow F L k (algebraMap K L a) := by
  rw [frobPow_apply, frobPow_apply, map_pow]

private lemma natDegree_C_mul_X_pow_le {L : Type w} [Field L] [Algebra F L] (a : L) (k : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).natDegree ≤ k := by
  by_cases ha : a = 0 <;> [simp [ha]; rw [natDegree_mul_of_ne_zero (C_ne_zero_of ha)
    (pow_ne_zero _ X_ne_zero_L), natDegree_C, zero_add, natDegree_X_pow]]

/-- Evaluate a finitely supported $c$-parametrized skew polynomial $\sum_n P_n(c)\tau^n$ at
$c \in L$. -/
def interpSymb (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (p : ℕ →₀ FrobeniusSkewPoly F K) (c : L) : FrobeniusSkewPoly F L :=
  ∑ n ∈ p.support, C (evalLinearHom F K L (p n) c) * X ^ n

/-- Evaluate a $c$-parametrized row vector at $c \in L$. -/
def interpRow (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {m : ℕ} (w : Fin m → ℕ →₀ FrobeniusSkewPoly F K) (c : L) :
    Matrix (Fin 1) (Fin m) (FrobeniusSkewPoly F L) :=
  Matrix.of fun _ j ↦ interpSymb (F := F) (K := K) L (w j) c

@[simp, grind =] theorem interpRow_apply (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {m : ℕ} (w : Fin m → ℕ →₀ FrobeniusSkewPoly F K) (c : L)
    (i : Fin 1) (j : Fin m) :
    interpRow (F := F) (K := K) L w c i j = interpSymb L (w j) c := by rfl

private lemma coeff_C_X_pow {L : Type w} [Field L] [Algebra F L] (a : L) (k n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).coeff n = if k = n then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]

theorem coeff_interpSymb (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (p : ℕ →₀ FrobeniusSkewPoly F K) (c : L) (n : ℕ) :
    (interpSymb (F := F) (K := K) L p c).coeff n = evalLinearHom F K L (p n) c := by
  rw [interpSymb, finsetSum_coeff]
  have ht : ∀ m ∈ p.support, (C (evalLinearHom F K L (p m) c) *
      (X : FrobeniusSkewPoly F L) ^ m).coeff n =
      if m = n then evalLinearHom F K L (p m) c else 0 := fun m _ ↦ coeff_C_X_pow _ m n
  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']; split_ifs with hn
  · rfl
  · by_cases h0 : p n = 0
    · rw [h0, map_zero, LinearMap.zero_apply]
    · exact False.elim (hn (Finsupp.mem_support_iff.mpr h0))

private lemma interpRow_fun (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {m : ℕ} (P : Fin m → ℕ →₀ FrobeniusSkewPoly F K) (c : L) (i : Fin 1) (j : Fin m) (n : ℕ) :
    (interpRow (F := F) (K := K) L P c i j).coeff n = evalLinearHom F K L (P j n) c := by
  rw [interpRow_apply, coeff_interpSymb]

private lemma eval_C_X_pow (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (a : K) (p : ℕ) (M : FrobeniusSkewPoly F K) (c : L) :
    evalLinearHom F K L (C a * X ^ p * M) c =
      Algebra.algHom F K L a * frobPow F L p (evalLinearHom F K L M c) := by
  rw [mul_assoc, evalLinearHom_C_mul, map_mul, mul_apply_eq_comp, evalLinearHom_X_pow,
    frobPow_apply]; rfl

private lemma bc_rank_lc {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    (ψ.baseChange f hpos).rank = ψ.rank ∧ (ψ.baseChange f hpos).leadCoeff = f ψ.leadCoeff :=
  ⟨by rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
      ← DrinfeldModule.rank_def],
   by rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT, leadingCoeff_def,
      natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom, ← leadingCoeff_def,
      ← DrinfeldModule.leadCoeff_def]⟩

private noncomputable def finsuppOfFin {m : ℕ} (N : ℕ) (f : Fin m → ℕ → FrobeniusSkewPoly F K) :
    Fin m → ℕ →₀ FrobeniusSkewPoly F K := fun j ↦
  Finsupp.onFinset (Finset.range (N + 1)) (fun n ↦ if n ≤ N then f j n else 0)
    fun n hn ↦ by
      rw [Finset.mem_range]
      by_contra hlt
      have hnot : ¬ n ≤ N := by omega
      simp [hnot] at hn

private lemma finsuppOfFin_apply {m : ℕ} (N : ℕ) (f : Fin m → ℕ → FrobeniusSkewPoly F K)
    (j : Fin m) (n : ℕ) : finsuppOfFin N f j n = if n ≤ N then f j n else 0 :=
  Finsupp.onFinset_apply

private def deltaW {θ : K} (ψ : DrinfeldModule F K θ) (s d : ℕ)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K :=
  if hs : s + 1 < ψ.rank - 1 then if 1 ≤ d then
    let M := P ⟨s, by omega⟩ d
    finsuppOfFin (max (Finset.univ.sup fun k ↦ (P k).support.sup id) d) fun j n ↦
      P j n - (if j.1 = s ∧ n = d then M else 0) -
        (if s < j.1 ∧ n = d - 1 then C (frobPow F K (d - 1) θ - θ) * X ^ (j.1 - s - 1) * M
          else 0) +
        (if j.1 = ψ.rank - 2 ∧ n = d then
          (∑ j' ∈ Finset.Icc (s + 2) ψ.rank, C (frobPow F K (d - 1) (ψ.atT.coeff j') /
            frobPow F K (d - 1) ψ.leadCoeff) * X ^ (j' - s - 2)) * M else 0)
  else P else P

private lemma degBound_spec {m : ℕ} (w : Fin m → ℕ →₀ FrobeniusSkewPoly F K) (j : Fin m)
    {n : ℕ} (hn : (Finset.univ.sup fun k ↦ (w k).support.sup id) < n) : w j n = 0 := by
  by_contra hne
  have h1 : n ≤ (w j).support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
  have h2 : (w j).support.sup id ≤ Finset.univ.sup fun k ↦ (w k).support.sup id :=
    Finset.le_sup (f := fun k ↦ (w k).support.sup id) (Finset.mem_univ j)
  omega

private lemma deltaW_apply {θ : K} (ψ : DrinfeldModule F K θ) (s d : ℕ)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) (j : Fin (ψ.rank - 1)) (n : ℕ) :
    deltaW ψ s d P j n = if hs : s + 1 < ψ.rank - 1 then if 1 ≤ d then
      let M := P ⟨s, by omega⟩ d
      P j n - (if j.1 = s ∧ n = d then M else 0) -
        (if s < j.1 ∧ n = d - 1 then C (frobPow F K (d - 1) θ - θ) * X ^ (j.1 - s - 1) * M
          else 0) +
        (if j.1 = ψ.rank - 2 ∧ n = d then
          (∑ j' ∈ Finset.Icc (s + 2) ψ.rank, C (frobPow F K (d - 1) (ψ.atT.coeff j') /
            frobPow F K (d - 1) ψ.leadCoeff) * X ^ (j' - s - 2)) * M else 0)
    else P j n else P j n := by
  dsimp only [deltaW]; by_cases hs : s + 1 < ψ.rank - 1 <;> by_cases hd : 1 ≤ d
  · simp only [hs, hd, dite_true, ite_true]
    rw [finsuppOfFin_apply]
    by_cases hle : n ≤ max (Finset.univ.sup fun k ↦ (P k).support.sup id) d
    · simp only [hle, ↓reduceIte]
    · have hgt : P j n = 0 := degBound_spec P j (by omega)
      have hn0 : n ≠ d := by omega
      have hn1 : n ≠ d - 1 := by omega
      simp only [hle, ↓reduceIte, hgt, hn0, hn1, and_false, sub_zero, add_zero]
  · simp [hs, hd]
  · simp [hs]
  · simp [hs]

private lemma deltaW_add {θ : K} (ψ : DrinfeldModule F K θ) (s d : ℕ)
    (P Q : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    deltaW ψ s d (P + Q) = deltaW ψ s d P + deltaW ψ s d Q := by
  ext j n; simp only [deltaW_apply, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> simp [mul_add] <;> abel

private lemma deltaW_smul {θ : K} (ψ : DrinfeldModule F K θ) (s d : ℕ) (c : F)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    deltaW ψ s d (c • P) = c • deltaW ψ s d P := by
  ext j n; simp only [deltaW_apply, Finsupp.coe_smul, Pi.smul_apply]
  split_ifs <;> simp [smul_add, smul_sub]

private lemma diffConst_deltaW {θ : K} (ψ : DrinfeldModule F K θ) (s d : ℕ)
    {P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K}
    (h : ∀ j n, diffConstAlgHom F K (P j n) = 0) (j : Fin (ψ.rank - 1)) (n : ℕ) :
    diffConstAlgHom F K (deltaW ψ s d P j n) = 0 := by
  rw [deltaW_apply]; split_ifs <;> simp [h]

private def elimWUpTo {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ) :
    ℕ → (Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) →
      (Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K)
  | 0, P => P
  | s + 1, P => if s + 1 < ψ.rank - 1 then deltaW ψ s d (elimWUpTo ψ d s P) else elimWUpTo ψ d s P

private lemma elimWUpTo_invariants {θ : K} (ψ : DrinfeldModule F K θ) (d s : ℕ) (hd : 1 ≤ d)
    {P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K}
    (h0 : ∀ j, P j 0 = 0) (hgt : ∀ j n, d < n → P j n = 0) :
    let Q := elimWUpTo ψ d s P
    (∀ j, Q j 0 = 0) ∧ (∀ j n, d < n → Q j n = 0) ∧
      (∀ j : Fin (ψ.rank - 1), j.1 < s → j.1 + 1 < ψ.rank - 1 → Q j d = 0) := by
  induction s with
  | zero => exact ⟨h0, hgt, fun _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ s ih =>
    rcases ih with ⟨ih0, ihgt, ihw⟩; dsimp [elimWUpTo]; split_ifs with hs
    · refine ⟨fun j ↦ ?_, fun j n hn ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
      · rw [deltaW_apply]; simp only [hs, hd, ↓reduceDIte, ↓reduceIte, ih0]
        by_cases h1 : d = 1 <;> [simp [h1, frobPow_zero];
          simp [show (0 : ℕ) ≠ d - 1 by omega, show (0 : ℕ) ≠ d by omega]]
      · rw [deltaW_apply]; simp only [hs, hd, ↓reduceDIte, ↓reduceIte, show n ≠ d by omega,
          show n ≠ d - 1 by omega, and_false, sub_zero, add_zero, ihgt j n hn]
      · rw [deltaW_apply]; simp only [hs, hd, ↓reduceDIte, ↓reduceIte]
        by_cases hjs : j.1 = s
        · simp [show s ≠ ψ.rank - 2 by omega, show d ≠ d - 1 by omega,
            show j = ⟨s, by omega⟩ from Fin.ext hjs]
        · simp [hjs, show ¬ s < j.1 by omega, show j.1 ≠ ψ.rank - 2 by omega, ihw j (by omega) hj2]
    · exact ⟨ih0, ihgt, fun j hj1 hj2 ↦ ihw j (by omega) hj2⟩

private lemma interpRow_deltaW {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    {s d : ℕ} (hs : s + 1 < ψ.rank - 1) (hd : 1 ≤ d)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) (c : L) :
    let μ := evalLinearHom F K L (P ⟨s, by omega⟩ d) c
    let U := rowW F ψ.rank (s + 1) μ (d - 1)
    interpRow (F := F) (K := K) L (deltaW ψ s d P) c = interpRow (F := F) (K := K) L P c -
      (U * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
        (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U) := by
  intro μ U; refine Matrix.ext fun i m ↦ TauCeti.OreExtension.ext fun n ↦ ?_
  rw [Subsingleton.elim i 0, Matrix.sub_apply, coeff_sub, interpRow_fun, interpRow_fun]
  have hrow := congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff n)
    (baseChange_innerBideriv_rowW ψ hr (Algebra.algHom F K L) (l := s + 1) hs μ (d - 1) m)
  dsimp only [U] at *; rw [hrow]; clear hrow
  rw [deltaW_apply]; simp only [hs, hd, dite_true, ite_true]
  have h1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have ha : ∀ a : K, Algebra.algHom F K L a = algebraMap K L a := fun _ ↦ rfl
  by_cases hm1 : m.1 + 1 < s + 1
  · simp [hm1, show m.1 ≠ s by omega, show ¬ s < m.1 by omega, show m.1 ≠ ψ.rank - 2 by omega]
  · by_cases hm2 : m.1 + 1 = s + 1
    · have hmeq : m = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
      have hms : m.1 = s := by omega
      have hsn : s ≠ ψ.rank - 2 := by omega
      have hm1' : ¬ (s + 1 < s + 1) := Nat.lt_irrefl _
      simp only [hm1', ↓reduceIte, h1, hmeq, hsn, lt_self_iff_false, false_and,
        sub_zero, add_zero, coeff_C_X_pow]
      by_cases hnd : n = d
      · simp [hnd, μ]
      · simp [hnd, Ne.symm hnd]
    · have hms : m.1 ≠ s := by omega
      have hsm : s < m.1 := by omega
      by_cases hcol : m.1 + 1 < ψ.rank - 1
      · have hmn : m.1 ≠ ψ.rank - 2 := by omega
        simp only [hm1, hm2, hcol, ↓reduceIte, hms, hsm, hmn, true_and, false_and, sub_zero,
          add_zero, coeff_C_X_pow, show m.1 - (s + 1) = m.1 - s - 1 by omega]
        by_cases hnd : n = d - 1
        · simp only [hnd, ↓reduceIte, map_sub, LinearMap.sub_apply]
          rw [← map_sub C, eval_C_X_pow, map_sub]
        · simp [hnd, Ne.symm hnd]
      · have hm_last : m.1 = ψ.rank - 2 := by have := m.isLt; omega
        have hm1' : ¬ (ψ.rank - 2 + 1 < s + 1) := by omega
        have hm2' : ¬ (ψ.rank - 2 + 1 = s + 1) := by omega
        have hcol' : ¬ (ψ.rank - 2 + 1 < ψ.rank - 1) := by omega
        have hsn : s < ψ.rank - 2 := by omega
        have hns : ψ.rank - 2 ≠ s := by omega
        have hs0 : s + 1 ≠ 0 := by omega
        simp only [hm_last, hm1', hm2', hcol', hsn, hns, hs0, ↓reduceIte, true_and, false_and,
          add_zero, h1, show ψ.rank - 2 - (s + 1) = ψ.rank - 2 - s - 1 by omega,
          show ∀ j', j' - (s + 1) - 1 = j' - s - 2 by omega]
        rw [Finset.sum_mul, coeff_sub, coeff_C_X_pow, coeff_C_X_pow]
        by_cases hnd : n = d <;> by_cases hnd1 : n = d - 1
        · omega
        · rw [hnd]
          simp only [↓reduceIte, show d ≠ d - 1 by omega, show d - 1 ≠ d by omega, sub_zero,
            zero_sub, sub_neg_eq_add, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
            show s + 1 + 1 = s + 2 from rfl]
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [eval_C_X_pow]
        · rw [hnd1]
          simp only [↓reduceIte, show d - 1 ≠ d by omega, show d ≠ d - 1 by omega, map_sub,
            LinearMap.sub_apply, add_zero, sub_zero]
          rw [← map_sub C, eval_C_X_pow, map_sub]
        · simp [hnd, hnd1, Ne.symm hnd, Ne.symm hnd1]

private lemma interpRow_elimWUpTo {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    {d : ℕ} (hd : 1 ≤ d) (s : ℕ)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) (c : L) :
    ∃ U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L),
      interpRow (F := F) (K := K) L P c - interpRow (F := F) (K := K) L (elimWUpTo ψ d s P) c =
        U * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
          (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U := by
  induction s with | zero => exact ⟨0, by simp [elimWUpTo]⟩ | succ s ih =>
    dsimp only [elimWUpTo]; split_ifs with hs
    · obtain ⟨U₀, hU₀⟩ := ih; let Q := elimWUpTo ψ d s P
      let U₁ := rowW F ψ.rank (s + 1) (evalLinearHom F K L (Q ⟨s, by omega⟩ d) c) (d - 1)
      have hδ := interpRow_deltaW ψ hr hs hd L Q c; refine ⟨U₀ + U₁, ?_⟩
      rw [show interpRow L P c - interpRow L (deltaW ψ s d Q) c =
        (interpRow L P c - interpRow L Q c) + (interpRow L Q c - interpRow L (deltaW ψ s d Q) c)
        by abel, hU₀, hδ]; simp only [Matrix.add_mul, Matrix.mul_add]; abel
    · exact ih

private def deltaV {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K :=
  if hr : 2 ≤ ψ.rank then if 2 ≤ d then
    let M := P ⟨ψ.rank - 2, by omega⟩ d
    finsuppOfFin (max (Finset.univ.sup fun k ↦ (P k).support.sup id) d) fun j n ↦
      P j n - (if j.1 = ψ.rank - 2 ∧ n = d then M else 0) -
        (if n = d - 2 then C ((frobPow F K (d - 2) θ - θ) *
          frobPow F K (j.1 + (d - 1)) ψ.leadCoeff) * X ^ j.1 * M else 0) +
        (if j.1 = ψ.rank - 2 ∧ n = d - 1 then
          (∑ j' ∈ Finset.Icc 1 ψ.rank, C ((frobPow F K (d - 2) (ψ.atT.coeff j') /
            frobPow F K (d - 2) ψ.leadCoeff) *
            frobPow F K ((j' - 1) + (d - 1)) ψ.leadCoeff) * X ^ (j' - 1)) * M else 0)
  else P else P

private lemma deltaV_apply {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) (j : Fin (ψ.rank - 1)) (n : ℕ) :
    deltaV ψ d P j n = if hr : 2 ≤ ψ.rank then if 2 ≤ d then
      let M := P ⟨ψ.rank - 2, by omega⟩ d
      P j n - (if j.1 = ψ.rank - 2 ∧ n = d then M else 0) -
        (if n = d - 2 then C ((frobPow F K (d - 2) θ - θ) *
          frobPow F K (j.1 + (d - 1)) ψ.leadCoeff) * X ^ j.1 * M else 0) +
        (if j.1 = ψ.rank - 2 ∧ n = d - 1 then
          (∑ j' ∈ Finset.Icc 1 ψ.rank, C ((frobPow F K (d - 2) (ψ.atT.coeff j') /
            frobPow F K (d - 2) ψ.leadCoeff) *
            frobPow F K ((j' - 1) + (d - 1)) ψ.leadCoeff) * X ^ (j' - 1)) * M else 0)
    else P j n else P j n := by
  dsimp only [deltaV]; by_cases hr : 2 ≤ ψ.rank <;> by_cases hd : 2 ≤ d
  · simp only [hr, hd, dite_true, ite_true]; rw [finsuppOfFin_apply]
    by_cases hle : n ≤ max (Finset.univ.sup fun k ↦ (P k).support.sup id) d
    · simp only [hle, ↓reduceIte]
    · have hgt : P j n = 0 := degBound_spec P j (by omega)
      have hn0 : n ≠ d := by omega
      have hn1 : n ≠ d - 1 := by omega
      have hn2 : n ≠ d - 2 := by omega
      simp only [hle, ↓reduceIte, hgt, hn0, hn1, hn2, and_false, sub_zero, add_zero]
  · simp [hr, hd]
  · simp [hr]
  · simp [hr]

private lemma deltaV_add {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ)
    (P Q : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    deltaV ψ d (P + Q) = deltaV ψ d P + deltaV ψ d Q := by
  ext j n; simp only [deltaV_apply, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> simp [mul_add] <;> abel

private lemma deltaV_smul {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ) (c : F)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    deltaV ψ d (c • P) = c • deltaV ψ d P := by
  ext j n; simp only [deltaV_apply, Finsupp.coe_smul, Pi.smul_apply]
  split_ifs <;> simp [smul_add, smul_sub]

private lemma diffConst_deltaV {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ)
    {P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K}
    (h : ∀ j n, diffConstAlgHom F K (P j n) = 0) (j : Fin (ψ.rank - 1)) (n : ℕ) :
    diffConstAlgHom F K (deltaV ψ d P j n) = 0 := by rw [deltaV_apply]; split_ifs <;> simp [h]

private lemma interpRow_deltaV {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    {d : ℕ} (hd : 2 ≤ d)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) (c : L) :
    let μ := Algebra.algHom F K L (frobPow F K (d - 1) ψ.leadCoeff) *
      evalLinearHom F K L (P ⟨ψ.rank - 2, by omega⟩ d) c
    let U := rowV F ψ.rank μ (d - 2)
    interpRow (F := F) (K := K) L (deltaV ψ d P) c = interpRow (F := F) (K := K) L P c -
      (U * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
        (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U) := by
  intro μ U; refine Matrix.ext fun i m ↦ TauCeti.OreExtension.ext fun n ↦ ?_
  rw [Subsingleton.elim i 0, Matrix.sub_apply, coeff_sub, interpRow_fun, interpRow_fun]
  have hrow := congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff n)
    (baseChange_innerBideriv_rowW ψ hr (Algebra.algHom F K L) (l := 0) (by omega) μ (d - 2) m)
  rw [show rowW F ψ.rank 0 μ (d - 2) = U from Matrix.ext fun _ _ ↦ by simp [U]] at hrow
  rw [hrow]; clear hrow; rw [deltaV_apply]; simp only [hr, hd, dite_true, ite_true]
  have h1 : d - 2 + 1 = d - 1 := by omega
  have h2 : d - 2 + 2 = d := by omega
  have ha : ∀ a : K, Algebra.algHom F K L a = algebraMap K L a := fun _ ↦ rfl
  have hne : Algebra.algHom F K L (frobPow F K (d - 1) ψ.leadCoeff) ≠ 0 :=
    (map_ne_zero_iff (Algebra.algHom F K L).toRingHom
      (Algebra.algHom F K L).toRingHom.injective).mpr
      (frobPow_ne_zero (d - 1) (DrinfeldModule.leadCoeff_ne_zero F K ψ))
  have hdiv : μ / Algebra.algHom F K L (frobPow F K (d - 1) ψ.leadCoeff) =
      evalLinearHom F K L (P ⟨ψ.rank - 2, by omega⟩ d) c := mul_div_cancel_left₀ _ hne
  have hfp_m : ∀ p : ℕ, frobPow F L p μ =
      Algebra.algHom F K L (frobPow F K (p + (d - 1)) ψ.leadCoeff) *
        frobPow F L p (evalLinearHom F K L (P ⟨ψ.rank - 2, by omega⟩ d) c) := fun p ↦ by
    dsimp [μ]; rw [map_mul, ha, algebraMap_frobPow, ← frobPow_add, ← algebraMap_frobPow, ha]
  have hlt0 : ¬ m.1 + 1 < 0 := by omega
  have heq0 : m.1 + 1 ≠ 0 := by omega
  by_cases hcol : m.1 + 1 < ψ.rank - 1
  · have hmn : m.1 ≠ ψ.rank - 2 := by omega
    simp only [hcol, hlt0, heq0, hmn, ↓reduceIte, false_and, sub_zero, add_zero, coeff_C_X_pow]
    by_cases hnd : n = d - 2
    · simp only [hnd, ↓reduceIte, map_sub, LinearMap.sub_apply]
      rw [eval_C_X_pow, ha, map_mul, map_sub, algebraMap_frobPow, algebraMap_frobPow, hfp_m]
      simp only [Nat.sub_zero, algebraMap_frobPow, ha]; ring
    · simp [hnd, Ne.symm hnd]
  · have hm_last : m.1 = ψ.rank - 2 := by have := m.isLt; omega
    have hlt0' : ¬ (ψ.rank - 2 + 1 < 0) := by omega
    have heq0' : ψ.rank - 2 + 1 ≠ 0 := by omega
    have hcol' : ¬ (ψ.rank - 2 + 1 < ψ.rank - 1) := by omega
    simp only [hm_last, hlt0', heq0', hcol', ↓reduceIte, true_and, h1, h2, Nat.sub_zero]
    rw [Finset.sum_mul, coeff_add, coeff_sub, coeff_C_X_pow, coeff_C_X_pow, coeff_C_X_pow]
    by_cases hnd : n = d <;> by_cases hnd1 : n = d - 1 <;> by_cases hnd2 : n = d - 2
    · omega
    · omega
    · omega
    · rw [hnd]
      simp [show d ≠ d - 2 by omega, show d ≠ d - 1 by omega, show d - 2 ≠ d by omega,
        show d - 1 ≠ d by omega, hdiv]
    · omega
    · rw [hnd1]
      simp only [↓reduceIte, show d - 1 ≠ d by omega, show d - 1 ≠ d - 2 by omega,
        show d - 2 ≠ d - 1 by omega, show d ≠ d - 1 by omega, Nat.zero_add, add_zero, sub_zero,
        zero_sub, sub_neg_eq_add, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [eval_C_X_pow, map_mul, hfp_m (x - 1)]; ring
    · rw [hnd2]
      simp only [↓reduceIte, show d - 2 ≠ d by omega, show d - 2 ≠ d - 1 by omega,
        show d - 1 ≠ d - 2 by omega, show d ≠ d - 2 by omega, add_zero, sub_zero, map_sub,
        LinearMap.sub_apply]
      rw [eval_C_X_pow, ha, map_mul, hfp_m, map_sub, algebraMap_frobPow, algebraMap_frobPow]
      simp only [algebraMap_frobPow, ha]; ring
    · simp [hnd, hnd1, hnd2, Ne.symm hnd, Ne.symm hnd1, Ne.symm hnd2]

private def reduceDown {θ : K} (ψ : DrinfeldModule F K θ) :
    ℕ → (Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) →
      (Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K)
  | 0, P => P
  | d + 1, P => reduceDown ψ d (deltaV ψ (d + 1) (elimWUpTo ψ (d + 1) (ψ.rank - 2) P))

private lemma elimWUpTo_add {θ : K} (ψ : DrinfeldModule F K θ) (d s : ℕ)
    (P Q : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    elimWUpTo ψ d s (P + Q) = elimWUpTo ψ d s P + elimWUpTo ψ d s Q := by
  induction s with | zero => rfl | succ s ih =>
    dsimp [elimWUpTo]; split_ifs <;> [rw [ih, deltaW_add]; exact ih]

private lemma elimWUpTo_smul {θ : K} (ψ : DrinfeldModule F K θ) (d s : ℕ) (c : F)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    elimWUpTo ψ d s (c • P) = c • elimWUpTo ψ d s P := by
  induction s with | zero => rfl | succ s ih =>
    dsimp [elimWUpTo]; split_ifs <;> [rw [ih, deltaW_smul]; exact ih]

private lemma reduceDown_add {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ)
    (P Q : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    reduceDown ψ d (P + Q) = reduceDown ψ d P + reduceDown ψ d Q := by
  induction d generalizing P Q with | zero => rfl | succ d ih =>
    dsimp [reduceDown]; rw [elimWUpTo_add, deltaV_add, ih]

private lemma reduceDown_smul {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ) (c : F)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    reduceDown ψ d (c • P) = c • reduceDown ψ d P := by
  induction d generalizing P with | zero => rfl | succ d ih =>
    dsimp [reduceDown]; rw [elimWUpTo_smul, deltaV_smul, ih]

private lemma diffConst_elimWUpTo {θ : K} (ψ : DrinfeldModule F K θ) (d s : ℕ)
    {P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K}
    (h : ∀ j n, diffConstAlgHom F K (P j n) = 0) (j : Fin (ψ.rank - 1)) (n : ℕ) :
    diffConstAlgHom F K (elimWUpTo ψ d s P j n) = 0 := by
  induction s generalizing j n with
  | zero => exact h j n
  | succ s ih =>
    dsimp [elimWUpTo]; split_ifs <;> [exact diffConst_deltaW _ _ _ ih _ _; exact ih _ _]

private lemma diffConst_reduceDown {θ : K} (ψ : DrinfeldModule F K θ) (d : ℕ)
    {P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K}
    (h : ∀ j n, diffConstAlgHom F K (P j n) = 0) (j : Fin (ψ.rank - 1)) (n : ℕ) :
    diffConstAlgHom F K (reduceDown ψ d P j n) = 0 := by
  induction d generalizing P j n with
  | zero => exact h j n
  | succ d ih =>
    exact ih (diffConst_deltaV ψ (d + 1) (diffConst_elimWUpTo ψ (d + 1) (ψ.rank - 2) h)) j n

private lemma reduceDown_invariants {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (d : ℕ) {P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K}
    (h0 : ∀ j, P j 0 = 0) (hgt : ∀ j n, d < n → P j n = 0) :
    let Q := reduceDown ψ d P
    (∀ j, Q j 0 = 0) ∧ (∀ j n, 1 < n → Q j n = 0) ∧
      (∀ j : Fin (ψ.rank - 1), j.1 + 1 < ψ.rank - 1 → Q j 1 = 0) := by
  induction d generalizing P with
  | zero => exact ⟨h0, fun j n hn ↦ hgt j n (by omega), fun j _ ↦ hgt j 1 zero_lt_one⟩
  | succ d ih =>
    obtain ⟨w0, wgt, ww⟩ := elimWUpTo_invariants ψ (d + 1) (ψ.rank - 2) (by omega) h0 hgt
    let W := elimWUpTo ψ (d + 1) (ψ.rank - 2) P
    cases d with
    | zero =>
      have hdv : deltaV ψ 1 W = W := by ext j n; rw [deltaV_apply]; simp
      dsimp only [reduceDown]; rw [hdv]; exact ⟨w0, wgt, fun j hj ↦ ww j (by omega) hj⟩
    | succ d =>
      have hv0 : ∀ j, deltaV ψ (d + 2) W j 0 = 0 := fun j ↦ by
        rw [deltaV_apply]
        simp only [hr, show 2 ≤ d + 2 by omega, ↓reduceDIte]
        have hw0 : W j 0 = 0 := w0 j
        cases d <;> simp [hw0, frobPow_zero]
      have hvgt : ∀ j n, d + 1 < n → deltaV ψ (d + 2) W j n = 0 := fun j n hn ↦ by
        rw [deltaV_apply]; simp only [hr, show 2 ≤ d + 2 by omega, ↓reduceDIte]
        by_cases hnd : j.1 = ψ.rank - 2 ∧ n = d + 2
        · have hj_eq : j = ⟨ψ.rank - 2, by omega⟩ := Fin.ext hnd.1
          simp [hj_eq, hnd.2]
        · have hne1 : ¬ (j.1 = ψ.rank - 2 ∧ n = d + 1) := fun h ↦ by omega
          have hne0 : n ≠ d := by omega
          have hd2 : d + 2 - 2 = d := by omega
          have hd1 : d + 2 - 1 = d + 1 := by omega
          simp only [hnd, hne1, hd2, hd1, hne0, ↓reduceIte, sub_zero, add_zero]
          rcases eq_or_lt_of_le (by omega : d + 2 ≤ n) with rfl | hlt
          · exact ww j (by have := j.isLt; omega) (by have := j.isLt; omega)
          · exact wgt j n (by omega)
      exact ih hv0 hvgt

private lemma reduceDown_eq_of_le {θ : K} (ψ : DrinfeldModule F K θ) {N N' : ℕ}
    (hle : N ≤ N') {P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K}
    (hgt : ∀ j n, N < n → P j n = 0) : reduceDown ψ N' P = reduceDown ψ N P := by
  induction N' with
  | zero => rw [Nat.eq_zero_of_le_zero hle]
  | succ m ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hW : elimWUpTo ψ (m + 1) (ψ.rank - 2) P = P := by
        induction (ψ.rank - 2) with | zero => rfl | succ s ihs =>
          dsimp [elimWUpTo]; split_ifs with hs
          · rw [ihs]; ext j n; rw [deltaW_apply]; simp [hs, hgt ⟨s, by omega⟩ (m + 1) (by omega)]
          · exact ihs
      have hV : deltaV ψ (m + 1) P = P := by
        ext j n; rw [deltaV_apply]; split_ifs <;> simp [hgt _ (m + 1) (by omega)]
      dsimp [reduceDown]; rw [hW, hV]; exact ih (Nat.lt_succ_iff.mp hlt)

private lemma interpRow_reduceDown {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (N' : ℕ) (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K)
    (h0 : ∀ j, P j 0 = 0) (hgt : ∀ j n, N' < n → P j n = 0) (c : L) :
    ∃ U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L),
      interpRow (F := F) (K := K) L P c -
        Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦ if j.1 + 1 < ψ.rank - 1 then 0 else
          C (evalLinearHom F K L (reduceDown ψ N' P ⟨ψ.rank - 2, by omega⟩ 1) c) * X) =
        U * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
          (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U := by
  have hphase : ∀ d, ∀ Q : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K,
      ∃ U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L),
        interpRow (F := F) (K := K) L Q c - interpRow (F := F) (K := K) L (reduceDown ψ d Q) c =
          U * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
            (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U := by
    intro d; induction d with
    | zero => intro Q; exact ⟨0, by simp [reduceDown]⟩
    | succ d ih =>
      intro Q
      obtain ⟨U₁, hU₁⟩ := interpRow_elimWUpTo ψ hr (by omega : 1 ≤ d + 1) (ψ.rank - 2) L Q c
      let W := elimWUpTo ψ (d + 1) (ψ.rank - 2) Q
      have hV : ∃ U₂ : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L),
          interpRow (F := F) (K := K) L W c -
            interpRow (F := F) (K := K) L (deltaV ψ (d + 1) W) c =
            U₂ * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
              (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U₂ := by
        cases d with
        | zero => exact ⟨0, by rw [show deltaV ψ 1 W = W from by
            ext j n; rw [deltaV_apply]; simp]; simp⟩
        | succ d =>
          have hδ := interpRow_deltaV ψ hr (by omega : 2 ≤ d + 2) L W c
          exact ⟨_, by rw [show d + 1 + 1 = d + 2 from rfl, hδ]; abel⟩
      obtain ⟨U₂, hU₂⟩ := hV; obtain ⟨U₃, hU₃⟩ := ih (deltaV ψ (d + 1) W)
      refine ⟨U₁ + U₂ + U₃, ?_⟩
      rw [show interpRow L Q c - interpRow L (reduceDown ψ (d + 1) Q) c =
        (interpRow L Q c - interpRow L W c) + (interpRow L W c - interpRow L (deltaV ψ (d + 1) W) c)
          + (interpRow L (deltaV ψ (d + 1) W) c -
            interpRow L (reduceDown ψ d (deltaV ψ (d + 1) W)) c) by dsimp [reduceDown]; abel,
        hU₁, hU₂, hU₃]; simp only [Matrix.add_mul, Matrix.mul_add]; abel
  obtain ⟨U, hU⟩ := hphase N' P; obtain ⟨r0, rgt, r1⟩ := reduceDown_invariants ψ hr N' h0 hgt
  have hR : interpRow (F := F) (K := K) L (reduceDown ψ N' P) c =
      Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦ if j.1 + 1 < ψ.rank - 1 then 0 else
        C (evalLinearHom F K L (reduceDown ψ N' P ⟨ψ.rank - 2, by omega⟩ 1) c) * X) := by
    refine Matrix.ext fun i j ↦ TauCeti.OreExtension.ext fun n ↦ ?_; fin_cases i
    rw [interpRow_fun, Matrix.of_apply]; split_ifs with hcol
    · rcases lt_trichotomy n 1 with hn0 | rfl | hn1
      · simp [show n = 0 by omega, r0 j]
      · simp [r1 j hcol]
      · simp [rgt j n hn1]
    · have hj_eq : j = ⟨ψ.rank - 2, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [← pow_one (X : FrobeniusSkewPoly F L), coeff_C_X_pow]
      rcases lt_trichotomy n 1 with hn0 | rfl | hn1
      · simp [show n = 0 by omega, r0 j]
      · simp [hj_eq]
      · simp [rgt j n hn1, show (1 : ℕ) ≠ n by omega]
  exact ⟨U, hR ▸ hU⟩

private lemma reduceDown_baseChange {θ : K} (ψ : DrinfeldModule F K θ) (N : ℕ)
    {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree)
    (P : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    let ψ' := ψ.baseChange f hpos
    let hrk : ψ'.rank - 1 = ψ.rank - 1 := by rw [(bc_rank_lc ψ f hpos).1]
    reduceDown ψ' N (fun j ↦ (P (Fin.cast hrk j)).mapRange (baseChangeAlgHom F K f) (map_zero _)) =
      fun j ↦ (reduceDown ψ N P (Fin.cast hrk j)).mapRange (baseChangeAlgHom F K f)
        (map_zero _) := by
  intro ψ' hrk
  have hrk' : ψ'.rank = ψ.rank := (bc_rank_lc ψ f hpos).1
  have hlc : ψ'.leadCoeff = f ψ.leadCoeff := (bc_rank_lc ψ f hpos).2
  have hfp : ∀ k a, f (frobPow F K k a) = frobPow F L k (f a) := fun k a ↦ by
    rw [frobPow_apply, frobPow_apply, map_pow]
  have hatT : ψ'.atT = baseChangeAlgHom F K f ψ.atT := DrinfeldModule.baseChange_atT f ψ hpos
  have hW1 : ∀ s d Q, deltaW ψ' s d (fun j ↦ (Q (Fin.cast hrk j)).mapRange
      (baseChangeAlgHom F K f) (map_zero _)) = fun j ↦ (deltaW ψ s d Q (Fin.cast hrk j)).mapRange
      (baseChangeAlgHom F K f) (map_zero _) := fun s d Q ↦ by
    ext j n; simp only [deltaW_apply, Finsupp.mapRange_apply]
    by_cases hs : s + 1 < ψ.rank - 1 <;> by_cases hd : 1 ≤ d
    · have hs' : s + 1 < ψ'.rank - 1 := hrk' ▸ hs
      have hcast_s : Fin.cast hrk ⟨s, by omega⟩ = ⟨s, by omega⟩ := Fin.ext rfl
      have hIcc : Finset.Icc (s + 2) ψ'.rank = Finset.Icc (s + 2) ψ.rank := congrArg _ hrk'
      simp only [hs, hs', hd, ↓reduceDIte, ↓reduceIte, map_sub, map_add,
        apply_ite (baseChangeAlgHom F K f), map_zero, map_mul, map_sum, map_pow, map_div₀,
        baseChangeAlgHom_C, baseChangeAlgHom_X, hfp, hlc, hatT, coeff_baseChangeAlgHom,
        show ψ'.rank - 2 = ψ.rank - 2 by omega, hcast_s, hIcc, Fin.val_cast]
    · simp only [hs, show s + 1 < ψ'.rank - 1 from hrk' ▸ hs, hd, ↓reduceDIte, ↓reduceIte]
    · simp only [hs, show ¬ s + 1 < ψ'.rank - 1 from hrk' ▸ hs, ↓reduceDIte]
    · simp only [hs, show ¬ s + 1 < ψ'.rank - 1 from hrk' ▸ hs, ↓reduceDIte]
  have hW : ∀ d s Q, elimWUpTo ψ' d s (fun j ↦ (Q (Fin.cast hrk j)).mapRange
      (baseChangeAlgHom F K f) (map_zero _)) = fun j ↦ (elimWUpTo ψ d s Q
      (Fin.cast hrk j)).mapRange (baseChangeAlgHom F K f) (map_zero _) := fun d s Q ↦ by
    induction s with | zero => rfl | succ s ih =>
      dsimp [elimWUpTo]; split_ifs with hs hs'
      · rw [ih, hW1]
      · omega
      · omega
      · exact ih
  have hV : ∀ d Q, deltaV ψ' d (fun j ↦ (Q (Fin.cast hrk j)).mapRange
      (baseChangeAlgHom F K f) (map_zero _)) = fun j ↦ (deltaV ψ d Q (Fin.cast hrk j)).mapRange
      (baseChangeAlgHom F K f) (map_zero _) := fun d Q ↦ by
    ext j n; simp only [deltaV_apply, Finsupp.mapRange_apply]
    by_cases hr : 2 ≤ ψ.rank <;> by_cases hd : 2 ≤ d
    · have hr' : 2 ≤ ψ'.rank := hrk' ▸ hr
      have hcast_r : Fin.cast hrk ⟨ψ.rank - 2, by omega⟩ = ⟨ψ.rank - 2, by omega⟩ := Fin.ext rfl
      have hIcc : Finset.Icc 1 ψ'.rank = Finset.Icc 1 ψ.rank := congrArg _ hrk'
      simp only [hr, hr', hd, ↓reduceDIte, ↓reduceIte, map_sub, map_add,
        apply_ite (baseChangeAlgHom F K f), map_zero, map_mul, map_sum, map_pow, map_div₀,
        baseChangeAlgHom_C, baseChangeAlgHom_X, hfp, hlc, hatT, coeff_baseChangeAlgHom,
        show ψ'.rank - 2 = ψ.rank - 2 by omega, hcast_r, hIcc, Fin.val_cast]
    · simp only [hr, show 2 ≤ ψ'.rank from hrk' ▸ hr, hd, ↓reduceDIte, ↓reduceIte]
    · simp only [hr, show ¬ 2 ≤ ψ'.rank from hrk' ▸ hr, ↓reduceDIte]
    · simp only [hr, show ¬ 2 ≤ ψ'.rank from hrk' ▸ hr, ↓reduceDIte]
  induction N generalizing P with | zero => rfl | succ d ih =>
    dsimp [reduceDown]; rw [hW, hV, show ψ'.rank - 2 = ψ.rank - 2 by omega, ih]

/-- Reduce a finitely supported $c$-parametrized row vector `w` modulo
$\mathrm{Der}_{\mathrm{in}}(\psi^\vee, C)$, returning the normalized $\tau^1$-coefficient in
column $\mathrm{rk}\,\psi - 2$. -/
def reduceModDualDrinfeld {θ : K} (ψ : DrinfeldModule F K θ)
    (w : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) : FrobeniusSkewPoly F K :=
  if hr : 2 ≤ ψ.rank then
    reduceDown ψ (Finset.univ.sup fun j ↦ (w j).support.sup id) w ⟨ψ.rank - 2, by omega⟩ 1
  else 0

private lemma reduceModDualDrinfeld_eq_of_le {θ : K} (ψ : DrinfeldModule F K θ)
    (hr : 2 ≤ ψ.rank) (w : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) {N : ℕ}
    (hN : ∀ j n, N < n → w j n = 0) :
    reduceModDualDrinfeld ψ w = reduceDown ψ N w ⟨ψ.rank - 2, by omega⟩ 1 := by
  let M := Finset.univ.sup fun j ↦ (w j).support.sup id
  dsimp [reduceModDualDrinfeld]; simp only [hr, ↓reduceDIte]
  exact congrFun (congrArg (fun f ↦ f ⟨ψ.rank - 2, by omega⟩) ((reduceDown_eq_of_le ψ
    (le_max_left M N) (fun j n hn ↦ degBound_spec w j hn)).symm.trans
    (reduceDown_eq_of_le ψ (le_max_right M N) hN))) 1

theorem diffConst_reduceModDualDrinfeld {θ : K} (ψ : DrinfeldModule F K θ)
    (w : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K)
    (hw : ∀ j n, diffConstAlgHom F K (w j n) = 0) :
    diffConstAlgHom F K (reduceModDualDrinfeld ψ w) = 0 := by
  dsimp [reduceModDualDrinfeld]; split_ifs
  · exact diffConst_reduceDown ψ _ hw _ _
  · simp

theorem reduceModDualDrinfeld_add {θ : K} (ψ : DrinfeldModule F K θ)
    (w₁ w₂ : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    reduceModDualDrinfeld ψ (w₁ + w₂) =
      reduceModDualDrinfeld ψ w₁ + reduceModDualDrinfeld ψ w₂ := by
  by_cases hr : 2 ≤ ψ.rank
  · let N := max (Finset.univ.sup fun j ↦ (w₁ j).support.sup id)
      (Finset.univ.sup fun j ↦ (w₂ j).support.sup id)
    have h1 : ∀ j n, N < n → w₁ j n = 0 := fun j n hn ↦ degBound_spec w₁ j (by omega)
    have h2 : ∀ j n, N < n → w₂ j n = 0 := fun j n hn ↦ degBound_spec w₂ j (by omega)
    rw [reduceModDualDrinfeld_eq_of_le ψ hr (w₁ + w₂) (fun j n hn ↦ by simp [h1 j n hn, h2 j n hn]),
      reduceModDualDrinfeld_eq_of_le ψ hr w₁ h1, reduceModDualDrinfeld_eq_of_le ψ hr w₂ h2,
      reduceDown_add]; rfl
  · simp [reduceModDualDrinfeld, hr]

theorem reduceModDualDrinfeld_smul {θ : K} (ψ : DrinfeldModule F K θ) (c : F)
    (w : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    reduceModDualDrinfeld ψ (c • w) = c • reduceModDualDrinfeld ψ w := by
  by_cases hr : 2 ≤ ψ.rank
  · let N := Finset.univ.sup fun j ↦ (w j).support.sup id
    have hw : ∀ j n, N < n → w j n = 0 := fun j n hn ↦ degBound_spec w j hn
    rw [reduceModDualDrinfeld_eq_of_le ψ hr (c • w) (fun j n hn ↦ by simp [hw j n hn]),
      reduceModDualDrinfeld_eq_of_le ψ hr w hw, reduceDown_smul]; rfl
  · simp [reduceModDualDrinfeld, hr]

theorem reduceModDualDrinfeld_baseChange {θ : K} (ψ : DrinfeldModule F K θ)
    {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree)
    (w : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) :
    let ψ' := ψ.baseChange f hpos
    let hrk : ψ'.rank - 1 = ψ.rank - 1 := by
      rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
        ← DrinfeldModule.rank_def]
    reduceModDualDrinfeld ψ'
      (fun j ↦ (w (Fin.cast hrk j)).mapRange (baseChangeAlgHom F K f) (map_zero _)) =
      baseChangeAlgHom F K f (reduceModDualDrinfeld ψ w) := by
  intro ψ' hrk; obtain ⟨hrk', _⟩ := bc_rank_lc ψ f hpos
  by_cases hr : 2 ≤ ψ.rank
  · have hr' : 2 ≤ ψ'.rank := hrk' ▸ hr
    let N := Finset.univ.sup fun j ↦ (w j).support.sup id
    have hw : ∀ j n, N < n → w j n = 0 := fun j n hn ↦ degBound_spec w j hn
    have hw' : ∀ j n, N < n →
        ((w (Fin.cast hrk j)).mapRange (baseChangeAlgHom F K f) (map_zero _)) n = 0 :=
      fun j n hn ↦ by simp [hw (Fin.cast hrk j) n hn]
    rw [reduceModDualDrinfeld_eq_of_le ψ' hr' _ hw', reduceModDualDrinfeld_eq_of_le ψ hr w hw,
      reduceDown_baseChange]
    have hcast : Fin.cast hrk ⟨ψ'.rank - 2, by omega⟩ = ⟨ψ.rank - 2, by omega⟩ :=
      Fin.ext (by dsimp; rw [hrk'])
    simp [hcast]
  · simp [reduceModDualDrinfeld, hr, show ¬ 2 ≤ ψ'.rank from hrk' ▸ hr]

/-- Exact congruence specification for `reduceModDualDrinfeld` over any extension `L / K`. -/
theorem reduceModDualDrinfeld_spec {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (w : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) (hw0 : ∀ j, w j 0 = 0)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L) :
    ∃ U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L),
      interpRow (F := F) (K := K) L w c -
        Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦ if j.1 + 1 < ψ.rank - 1 then 0 else
          C (evalLinearHom F K L (reduceModDualDrinfeld ψ w) c) * X) =
        U * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
          (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U := by
  let N := Finset.univ.sup fun j ↦ (w j).support.sup id
  have hN : ∀ j n, N < n → w j n = 0 := fun j n hn ↦ degBound_spec w j hn
  rw [reduceModDualDrinfeld_eq_of_le ψ hr w hN]
  exact interpRow_reduceDown ψ hr N L w hw0 hN c

/-- Uniqueness of `reduceModDualDrinfeld` from innerness over an infinite extension `L / K`. -/
theorem reduceModDualDrinfeld_eq_of_infinite {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (w : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) (hw0 : ∀ j, w j 0 = 0)
    (P : FrobeniusSkewPoly F K) (L : Type w) [Field L] [Infinite L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L]
    (h : ∀ c : L, ∃ U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L),
      interpRow (F := F) (K := K) L w c -
        Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦ if j.1 + 1 < ψ.rank - 1 then 0 else
          C (evalLinearHom F K L P c) * X) =
        U * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
          (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U) :
    P = reduceModDualDrinfeld ψ w := by
  let R := reduceModDualDrinfeld ψ w
  suffices h0 : R - P = 0 from (sub_eq_zero.mp h0).symm
  refine eq_zero_of_evalLinearHom_eq_zero (F := F) (K := K) (L := L) fun c ↦ ?_
  obtain ⟨U₁, hU₁⟩ := h c; obtain ⟨U₂, hU₂⟩ := reduceModDualDrinfeld_spec ψ hr w hw0 L c
  have hdiff : Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦ if j.1 + 1 < ψ.rank - 1 then 0 else
        C (evalLinearHom F K L (R - P) c) * X) =
      (U₁ - U₂) * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
        (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * (U₁ - U₂) := by
    have hsub := congrArg₂ (· - ·) hU₁ hU₂
    have hmat : (interpRow L w c - Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦
          if j.1 + 1 < ψ.rank - 1 then 0 else C (evalLinearHom F K L P c) * X)) -
        (interpRow L w c - Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦
          if j.1 + 1 < ψ.rank - 1 then 0 else C (evalLinearHom F K L R c) * X)) =
        Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦ if j.1 + 1 < ψ.rank - 1 then 0 else
          C (evalLinearHom F K L (R - P) c) * X) := Matrix.ext fun _ j ↦ by
      simp only [Matrix.sub_apply, Matrix.of_apply]; split_ifs with hlt
      · simp
      · rw [map_sub, LinearMap.sub_apply, sub_sub_sub_cancel_left]
        exact TauCeti.OreExtension.ext fun n ↦ by
          rw [coeff_sub, ← pow_one (X : FrobeniusSkewPoly F L), coeff_C_X_pow, coeff_C_X_pow,
            coeff_C_X_pow]; split_ifs <;> ring
    rw [hmat] at hsub; rw [hsub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hU0 : U₁ - U₂ = 0 := dualDrinfeld_baseChange_unique_reduced ψ hr (Algebra.algHom F K L)
    (U₁ - U₂) (fun m hm ↦ by rw [← hdiff, Matrix.of_apply]; simp [hm])
    (fun hm ↦ by
      rw [← hdiff, Matrix.of_apply]
      simp only [show ¬ ψ.rank - 2 + 1 < ψ.rank - 1 by omega, ↓reduceIte]
      simpa using natDegree_C_mul_X_pow_le (evalLinearHom F K L (R - P) c) 1)
  rw [hU0, Matrix.zero_mul, Matrix.mul_zero, sub_zero] at hdiff
  have hcol := congrFun (congrFun hdiff 0) ⟨ψ.rank - 2, by omega⟩
  simp only [Matrix.of_apply, show ¬ ψ.rank - 2 + 1 < ψ.rank - 1 by omega, ↓reduceIte] at hcol
  have h00 : (0 : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L)) 0
      ⟨ψ.rank - 2, by omega⟩ = 0 := rfl
  rw [h00] at hcol
  have hC0 :=
    (noZeroDivisors_frobeniusSkewPoly.eq_zero_or_eq_zero_of_mul_eq_zero hcol).resolve_right
      X_ne_zero_L
  simpa using congrArg (fun q : FrobeniusSkewPoly F L ↦ q.coeff 0) hC0

/-- Characterization of `reduceModDualDrinfeld` by congruence modulo
$\mathrm{Der}_{\mathrm{in}}(\psi_L^\vee, C_L)$ over all extensions `L : Type v` of `K`. -/
theorem reduceModDualDrinfeld_congr_iff {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (w : Fin (ψ.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K) (hw0 : ∀ j, w j 0 = 0)
    (P : FrobeniusSkewPoly F K) :
    P = reduceModDualDrinfeld ψ w ↔
      ∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L),
        ∃ U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L),
          interpRow (F := F) (K := K) L w c -
            Matrix.of (fun _ (j : Fin (ψ.rank - 1)) ↦ if j.1 + 1 < ψ.rank - 1 then 0 else
              C (evalLinearHom F K L P c) * X) =
            U * ((dualDrinfeld ψ).baseChange (Algebra.algHom F K L)).atT -
              (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U := by
  refine ⟨fun h L _ _ _ _ c ↦ h ▸ reduceModDualDrinfeld_spec ψ hr w hw0 L c, fun h ↦ ?_⟩
  have : Infinite (AlgebraicClosure K) := infinite_of_isAlgClosed (AlgebraicClosure K)
  exact reduceModDualDrinfeld_eq_of_infinite ψ hr w hw0 P (AlgebraicClosure K) (h _)

end DoubleDualReduce

end Papers.arxiv_2606_14399

end
