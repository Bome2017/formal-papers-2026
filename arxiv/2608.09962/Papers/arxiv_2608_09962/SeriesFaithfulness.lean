module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Singh, "Fixed-Lowering
   $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence
   Locality", arXiv:2608.09962, https://arxiv.org/abs/2608.09962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09962.LaurentShiftAlg
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Faithfulness of $\mathbb{K}[[D]]$ and Evaluation Kernel at $D = 0$

This module formalizes the second half of Lemma `lem:faithful` and Lemma `lem:evaluation` in
Section 2 of Kyle Singh, *Fixed-lowering $\mathfrak{sl}_2$-triples for Laurent-shift operators:
exact stencil endpoints and recurrence locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».evalSeriesDHom`: the locally finite representation
  $\mathbb{K}[[D]] \to_{\mathbb{K}} \mathrm{End}_{\mathbb{K}}(\mathbb{K}[x])$ acting via
  $D = S - 1$.
* `Papers.«arxiv-2608.09962».laurentD`: the element $D = S - 1$ inside $R = \mathbb{K}[S, S^{-1}]$.
* `Papers.«arxiv-2608.09962».evZero`: the evaluation $\mathbb{K}$-algebra homomorphism
  $\mathrm{ev}_0 : R = \mathbb{K}[S, S^{-1}] \to_{\mathbb{K}} \mathbb{K}$ at $D = 0$ ($S = 1$).

## Main statements

* `Papers.«arxiv-2608.09962».evalSeriesDHom_injective` (`lem:faithful`): faithfulness of the
  locally finite $\mathbb{K}[[D]]$-action on $\mathbb{K}[x]$.
* `Papers.«arxiv-2608.09962».evZero_eq_zero_iff` (`lem:evaluation`): $\ker(\mathrm{ev}_0) = D R$.

## Source correspondence

* `lem:faithful`, `lem:evaluation` in `main-3.tex`
  (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial

section FallingFactorialAndSeries

variable {K : Type*} [CommRing K]

/-- Action of $D = S - 1$ on the falling factorial $x^{\underline{n}}$:
$D x^{\underline{n}} = n x^{\underline{n-1}}$. -/
lemma evalPolyHom_opD_descPochhammer_succ (n : ℕ) :
    evalPolyHom (opD : LaurentShiftAlg K) (descPochhammer K (n + 1)) =
      ((n + 1 : K) • descPochhammer K n) := by
  rw [evalPolyHom_opD]
  nth_rw 1 [descPochhammer_succ_left]
  rw [polyShift_def, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc,
    show (Polynomial.X - 1 : K[X]).comp (Polynomial.X + Polynomial.C ((1 : ℤ) : K)) =
      Polynomial.X by simp [sub_eq_add_neg, add_assoc],
    Polynomial.comp_X]
  have hright : (descPochhammer K (n + 1) : K[X]) =
      (Polynomial.X - Polynomial.C (n : K)) * descPochhammer K n := by
    rw [descPochhammer_succ_right, mul_comm, Polynomial.C_eq_natCast]
  rw [hright, ← sub_mul]
  have hlin : (Polynomial.X + Polynomial.C ((1 : ℤ) : K) - (Polynomial.X - Polynomial.C (n : K))) =
      Polynomial.C ((n + 1 : K)) := by
    simp [sub_eq_add_neg]
    ring
  rw [hlin, Polynomial.C_mul']

/-- Action of $X = x S^{-1}$ on the falling factorial $x^{\underline{n}}$:
$X x^{\underline{n}} = x^{\underline{n+1}}$. -/
lemma evalPolyHom_opX_descPochhammer (n : ℕ) :
    evalPolyHom (opX : LaurentShiftAlg K) (descPochhammer K n) =
      descPochhammer K (n + 1) := by
  rw [evalPolyHom_opX, polyShift_def, descPochhammer_succ_left]
  congr 2
  simp [sub_eq_add_neg]

/-- Action of $D^k$ on $x^{\underline{m}}$ for $k \le m$. -/
lemma evalPolyHom_opD_pow_descPochhammer_of_le {k m : ℕ} (hkm : k ≤ m) :
    ((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) (descPochhammer K m) =
      (m.descFactorial k : K) • descPochhammer K (m - k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hkm' : k ≤ m' := Nat.le_of_succ_le_succ hkm
    rw [pow_succ, mul_apply_eq_comp, evalPolyHom_opD_descPochhammer_succ,
      map_smul, ih hkm', smul_smul, Nat.succ_sub_succ]
    congr 1
    rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- Diagonal action $D^m x^{\underline{m}} = m!$. -/
lemma evalPolyHom_opD_pow_descPochhammer_self (m : ℕ) :
    ((evalPolyHom (opD : LaurentShiftAlg K)) ^ m) (descPochhammer K m) =
      Polynomial.C (m.factorial : K) := by
  rw [evalPolyHom_opD_pow_descPochhammer_of_le le_rfl, Nat.sub_self,
    descPochhammer_zero, Nat.descFactorial_self, Algebra.smul_def, mul_one,
    Polynomial.C_eq_algebraMap]

/-- Local nilpotency step: $\deg(D f) < \deg(f)$ whenever $\deg(f) > 0$. -/
lemma natDegree_evalPolyHom_opD_lt [NoZeroDivisors K] {f : K[X]} (hf : 0 < f.natDegree) :
    (evalPolyHom (opD : LaurentShiftAlg K) f).natDegree < f.natDegree := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exfalso
    have hf0 : f = 0 := Subsingleton.elim _ _
    rw [hf0, Polynomial.natDegree_zero] at hf
    exact Nat.lt_irrefl 0 hf
  rw [evalPolyHom_opD, polyShift_def]
  have h1 : (Polynomial.X + Polynomial.C ((1 : ℤ) : K)) = Polynomial.X + Polynomial.C 1 := by
    simp
  rw [h1]
  have hdeg1 : (Polynomial.X + Polynomial.C (1 : K)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C 1
  have hlead1 : (Polynomial.X + Polynomial.C (1 : K)).leadingCoeff = 1 :=
    Polynomial.leadingCoeff_X_add_C 1
  rw [Nat.lt_iff_le_pred hf]
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le (Nat.le_of_pred_lt hN) with rfl | hgt
  · have hcomp_deg : (f.comp (Polynomial.X + Polynomial.C 1)).natDegree = f.natDegree := by
      rw [Polynomial.natDegree_comp, hdeg1, mul_one]
    have hcomp_lead : (f.comp (Polynomial.X + Polynomial.C 1)).leadingCoeff = f.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by omega), hlead1, one_pow, mul_one]
    have hcoeff : (f.comp (Polynomial.X + Polynomial.C 1)).coeff f.natDegree = f.leadingCoeff := by
      rw [← hcomp_deg]; exact hcomp_lead
    change (f.comp (Polynomial.X + Polynomial.C 1)).coeff f.natDegree - f.coeff f.natDegree = 0
    rw [hcoeff, Polynomial.coeff_natDegree, sub_self]
  · have hcomp_deg : (f.comp (Polynomial.X + Polynomial.C 1)).natDegree ≤ f.natDegree := by
      rw [Polynomial.natDegree_comp, hdeg1, mul_one]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hcomp_deg hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt, sub_zero]

lemma evalPolyHom_opD_C (c : K) :
    evalPolyHom (opD : LaurentShiftAlg K) (Polynomial.C c) = 0 := by
  rw [evalPolyHom_opD, polyShift_apply_C, sub_self]

/-- Degree bound for iterates of $D$: $\deg(D^k f) \le \deg(f)$. -/
lemma evalPolyHom_opD_pow_natDegree_le [NoZeroDivisors K] (k : ℕ) (f : K[X]) :
    (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    set g := ((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f
    by_cases hg : g.natDegree = 0
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hg
      rw [← hc, evalPolyHom_opD_C, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · exact le_trans (le_of_lt (natDegree_evalPolyHom_opD_lt (Nat.pos_of_ne_zero hg))) ih

/-- Local nilpotency of $D$: $D^k f = 0$ whenever $\deg(f) < k$. -/
lemma evalPolyHom_opD_pow_eq_zero_of_lt [NoZeroDivisors K] {f : K[X]} {k : ℕ}
    (hk : f.natDegree < k) :
    ((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f = 0 := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    by_cases hf : f.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hf
      rw [evalPolyHom_opD_C, map_zero]
    · have hlt : (evalPolyHom (opD : LaurentShiftAlg K) f).natDegree < f.natDegree :=
        natDegree_evalPolyHom_opD_lt (Nat.pos_of_ne_zero hf)
      exact ih (by omega)

private lemma sum_range_antidiagonal_eq {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → M) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal k, g ij) =
      ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
        if i + j ≤ N then g (i, j) else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit_inner : ∀ j ∈ Finset.range (N + 1),
        (∑ i ∈ Finset.range (N + 2), if i + j ≤ N + 1 then g (i, j) else 0) =
          (∑ i ∈ Finset.range (N + 1), if i + j ≤ N then g (i, j) else 0) +
            ∑ i ∈ Finset.range (N + 2), if i + j = N + 1 then g (i, j) else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.sum_range_succ (n := N + 1) (f := fun i ↦ if i + j ≤ N + 1 then g (i, j) else 0),
        Finset.sum_range_succ (n := N + 1) (f := fun i ↦ if i + j = N + 1 then g (i, j) else 0)]
      have hbody : (∑ x ∈ Finset.range (N + 1),
          (if x + j ≤ N + 1 then g (x, j) else 0)) =
          (∑ x ∈ Finset.range (N + 1), if x + j ≤ N then g (x, j) else 0) +
            (∑ x ∈ Finset.range (N + 1), if x + j = N + 1 then g (x, j) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> first | omega | simp
      rw [hbody]
      have hlast : (if N + 1 + j ≤ N + 1 then g (N + 1, j) else 0) =
          if N + 1 + j = N + 1 then g (N + 1, j) else 0 := by
        split_ifs <;> first | rfl | omega
      rw [hlast]
      abel
    have hlast_j : (∑ i ∈ Finset.range (N + 2), if i + (N + 1) ≤ N + 1 then g (i, N + 1) else 0) =
        ∑ i ∈ Finset.range (N + 2), if i + (N + 1) = N + 1 then g (i, N + 1) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> first | rfl | omega
    rw [Finset.sum_range_succ (n := N + 1)
      (f := fun j ↦ ∑ i ∈ Finset.range (N + 2), if i + j ≤ N + 1 then g (i, j) else 0),
      Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, hlast_j, add_assoc]
    congr 1
    rw [← Finset.sum_range_succ (n := N + 1)
      (f := fun j ↦ ∑ i ∈ Finset.range (N + 2), if i + j = N + 1 then g (i, j) else 0),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ g (i, j)) (N + 1),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Finset.sum_eq_single (N + 1 - j)]
    · split_ifs <;> first | rfl | omega
    · intro i _ hne
      split_ifs <;> first | rfl | omega
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- The locally finite $\mathbb{K}$-algebra action of $\mathbb{K}[[D]]$ on $\mathbb{K}[x]$
(`lem:faithful`). -/
@[expose] def evalSeriesDHom [NoZeroDivisors K] : PowerSeries K →ₐ[K] Module.End K K[X] where
  toFun A :=
    { toFun := fun f ↦ ∑ k ∈ Finset.range (f.natDegree + 1),
        (PowerSeries.coeff k A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)
      map_add' := fun f g ↦ by
        set N := max f.natDegree g.natDegree
        have hsum : ∀ (p : K[X]), p.natDegree ≤ N →
            (∑ k ∈ Finset.range (p.natDegree + 1),
              (PowerSeries.coeff k A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) p)) =
            ∑ k ∈ Finset.range (N + 1),
              (PowerSeries.coeff k A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) p) := by
          intro p hp
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun k _ hk ↦ ?_
          rw [Finset.mem_range, not_lt] at hk
          rw [evalPolyHom_opD_pow_eq_zero_of_lt (Nat.lt_of_succ_le hk), smul_zero]
        rw [hsum (f + g) (Polynomial.natDegree_add_le f g), hsum f (le_max_left _ _),
          hsum g (le_max_right _ _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_add, smul_add]
      map_smul' := fun c f ↦ by
        have hdeg : (c • f).natDegree ≤ f.natDegree := Polynomial.natDegree_smul_le c f
        have hsum : (∑ k ∈ Finset.range ((c • f).natDegree + 1),
            (PowerSeries.coeff k A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) (c • f))) =
            ∑ k ∈ Finset.range (f.natDegree + 1),
              (PowerSeries.coeff k A) •
                (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) (c • f)) := by
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hk ↦ ?_
          rw [Finset.mem_range, not_lt] at hk
          rw [evalPolyHom_opD_pow_eq_zero_of_lt (Nat.lt_of_succ_le hk), smul_zero]
        rw [RingHom.id_apply, hsum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_comm] }
  map_one' := by
    refine LinearMap.ext fun f ↦ ?_
    change (∑ k ∈ Finset.range (f.natDegree + 1),
      (PowerSeries.coeff k (1 : PowerSeries K)) •
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) = f
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [PowerSeries.coeff_one, hk]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  map_mul' A B := by
    refine LinearMap.ext fun f ↦ ?_
    set N := f.natDegree
    have hB : (∑ j ∈ Finset.range (N + 1),
        (PowerSeries.coeff j B) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ j) f)).natDegree ≤
        N := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le N, fun j _ ↦ ?_⟩
      exact le_trans (Polynomial.natDegree_smul_le _ _) (evalPolyHom_opD_pow_natDegree_le j f)
    have hsum_outer : ∀ (p : K[X]), p.natDegree ≤ N →
        (∑ i ∈ Finset.range (p.natDegree + 1),
          (PowerSeries.coeff i A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ i) p)) =
        ∑ i ∈ Finset.range (N + 1),
          (PowerSeries.coeff i A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ i) p) := by
      intro p hp
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun i _ hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      rw [evalPolyHom_opD_pow_eq_zero_of_lt (Nat.lt_of_succ_le hi), smul_zero]
    change (∑ k ∈ Finset.range (N + 1),
      (PowerSeries.coeff k (A * B)) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) =
      ∑ i ∈ Finset.range ((∑ j ∈ Finset.range (N + 1),
        (PowerSeries.coeff j B) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ j) f)).natDegree + 1),
        (PowerSeries.coeff i A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ i)
          (∑ j ∈ Finset.range (N + 1),
            (PowerSeries.coeff j B) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ j) f)))
    rw [hsum_outer _ hB]
    simp_rw [map_sum, map_smul, Finset.smul_sum, ← mul_apply_eq_comp, ← pow_add,
      smul_smul, PowerSeries.coeff_mul, Finset.sum_smul]
    have hanti : ∀ k ∈ Finset.range (N + 1),
        (∑ ij ∈ Finset.antidiagonal k,
          (PowerSeries.coeff ij.1 A * PowerSeries.coeff ij.2 B) •
            (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) =
        ∑ ij ∈ Finset.antidiagonal k,
          (PowerSeries.coeff ij.1 A * PowerSeries.coeff ij.2 B) •
            (((evalPolyHom (opD : LaurentShiftAlg K)) ^ (ij.1 + ij.2)) f) := by
      intro k _
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal.mp hij]
    rw [Finset.sum_congr rfl hanti,
      sum_range_antidiagonal_eq
        (fun ij ↦ (PowerSeries.coeff ij.1 A * PowerSeries.coeff ij.2 B) •
          (((evalPolyHom (opD : LaurentShiftAlg K)) ^ (ij.1 + ij.2)) f)) N]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hle
    · rfl
    · rw [evalPolyHom_opD_pow_eq_zero_of_lt (by omega), smul_zero]
  map_zero' := by
    refine LinearMap.ext fun f ↦ ?_
    change (∑ k ∈ Finset.range (f.natDegree + 1),
      (PowerSeries.coeff k (0 : PowerSeries K)) •
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) = 0
    simp
  map_add' A B := by
    refine LinearMap.ext fun f ↦ ?_
    change (∑ k ∈ Finset.range (f.natDegree + 1),
      (PowerSeries.coeff k (A + B)) •
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) =
      (∑ k ∈ Finset.range (f.natDegree + 1),
        (PowerSeries.coeff k A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) +
      (∑ k ∈ Finset.range (f.natDegree + 1),
        (PowerSeries.coeff k B) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_add, add_smul]
  commutes' c := by
    refine LinearMap.ext fun f ↦ ?_
    change (∑ k ∈ Finset.range (f.natDegree + 1),
      (PowerSeries.coeff k (PowerSeries.C c)) •
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) = c • f
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [PowerSeries.coeff_C, hk]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

@[simp]
lemma evalSeriesDHom_apply [NoZeroDivisors K] (A : PowerSeries K) (f : K[X]) :
    evalSeriesDHom A f = ∑ k ∈ Finset.range (f.natDegree + 1),
      (PowerSeries.coeff k A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f) :=
  rfl

/-- Faithfulness of the locally finite $\mathbb{K}[[D]]$-action on $\mathbb{K}[x]$ in
characteristic zero (`lem:faithful`). -/
theorem evalSeriesDHom_injective [IsDomain K] [CharZero K] :
    Function.Injective (evalSeriesDHom : PowerSeries K →ₐ[K] Module.End K K[X]) := by
  rw [injective_iff_map_eq_zero]
  intro A hA
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm : evalSeriesDHom A (descPochhammer K m) = 0 := by
      rw [hA, LinearMap.zero_apply]
    rw [evalSeriesDHom_apply, descPochhammer_natDegree] at hm
    rw [Finset.sum_eq_single m] at hm
    · rw [evalPolyHom_opD_pow_descPochhammer_self, Polynomial.C_eq_natCast,
        Algebra.smul_def, ← Polynomial.C_eq_algebraMap, ← Polynomial.C_eq_natCast,
        ← map_mul, Polynomial.C_eq_zero, mul_eq_zero] at hm
      exact hm.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    · intro k hk hne
      rw [Finset.mem_range] at hk
      have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hne
      rw [ih k hlt, map_zero, zero_smul]
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_range.mpr (Nat.lt_succ_self m)))

end FallingFactorialAndSeries

section EvaluationLemma

variable {K : Type*} [CommRing K]

/-- The element $D = S - 1$ inside $R = \mathbb{K}[S, S^{-1}]$. -/
@[expose] def laurentD : K[T;T⁻¹] :=
  LaurentPolynomial.T 1 - 1

lemma laurentD_def : (laurentD : K[T;T⁻¹]) = LaurentPolynomial.T 1 - 1 := rfl

/-- The evaluation $\mathbb{K}$-algebra homomorphism $\mathrm{ev}_0 : R \to_{\mathbb{K}} \mathbb{K}$
at $D = 0$ ($S = 1$) (`lem:evaluation`). -/
@[expose] def evZero : K[T;T⁻¹] →ₐ[K] K where
  toRingHom := LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)
  commutes' c := by simp

@[simp]
lemma evZero_C (c : K) : evZero (LaurentPolynomial.C c) = c := by
  simp [evZero]

@[simp]
lemma evZero_T (j : ℤ) : evZero (LaurentPolynomial.T j : K[T;T⁻¹]) = 1 := by
  change LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (LaurentPolynomial.T j) = 1
  rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]

@[simp]
lemma evZero_toLaurent (p : K[X]) : evZero (p.toLaurent) = p.eval 1 := by
  change LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) p.toLaurent = p.eval 1
  rw [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval_eq_sum, Polynomial.eval₂_eq_sum]
  simp

@[simp]
lemma evZero_laurentD : evZero (laurentD : K[T;T⁻¹]) = 0 := by
  simp [laurentD]

/-- Kernel characterization $\ker(\mathrm{ev}_0) = D R$ (`lem:evaluation`). -/
theorem evZero_eq_zero_iff (r : K[T;T⁻¹]) :
    evZero r = 0 ↔ ∃ s : K[T;T⁻¹], r = laurentD * s := by
  refine ⟨fun hr ↦ ?_, ?_⟩
  · obtain ⟨m, a, ha⟩ := LaurentPolynomial.exists_T_pow r
    have ha0 : a.eval 1 = 0 := by
      rw [← evZero_toLaurent, ha, map_mul, hr, zero_mul]
    obtain ⟨b, hb⟩ := Polynomial.dvd_iff_isRoot.mpr ha0
    refine ⟨b.toLaurent * LaurentPolynomial.T (-(m : ℤ)), ?_⟩
    have htol : a.toLaurent = laurentD * b.toLaurent := by
      rw [hb, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C 1]
      rfl
    calc r = r * (LaurentPolynomial.T (m : ℤ) * LaurentPolynomial.T (-(m : ℤ))) := by
            rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = (r * LaurentPolynomial.T (m : ℤ)) * LaurentPolynomial.T (-(m : ℤ)) := by ring
      _ = a.toLaurent * LaurentPolynomial.T (-(m : ℤ)) := by rw [← ha]
      _ = laurentD * (b.toLaurent * LaurentPolynomial.T (-(m : ℤ))) := by rw [htol]; ring
  · rintro ⟨s, rfl⟩
    simp

end EvaluationLemma

end Papers.arxiv_2608_09962
