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

public import Papers.arxiv_2608_09962.FixedLoweringClass

/-!
# Shift Support, Endpoint Rigidity, Stencil Layers, and Recognition

This module formalizes Section 3 of Kyle Singh, *Fixed-lowering $\mathfrak{sl}_2$-triples for
Laurent-shift operators: exact stencil endpoints and recurrence locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».suppS`, `Papers.«arxiv-2608.09962».nuMin`,
  `Papers.«arxiv-2608.09962».nuMax`: the shift support $\mathrm{supp}_S(T)$ and left/right
  endpoints $\nu_-(T)$, $\nu_+(T)$ of a nonzero operator $T \in \mathcal{A}$.
* `Papers.«arxiv-2608.09962».inStencilLayer`: the $m$th one-sided stencil layer $\mathcal{L}_m$
  (`def:layers`).
* `Papers.«arxiv-2608.09962».recognitionRemainder`: $R_H = H - (2x - 2x S^{-1})$
  (`prop:recognition`).

## Main statements

* `Papers.«arxiv-2608.09962».stencilEndpoints_zero` and
  `Papers.«arxiv-2608.09962».stencilEndpoints_of_bounds` (`thm:support`): exact extreme shifts
  $\nu_\pm(H)$ and $\nu_\pm(E)$, including boundary non-cancellation at $p = -1$ and $q = -1$.
* `Papers.«arxiv-2608.09962».inStencilLayer_iff` (`cor:all-layers`): characterization of
  $\mathcal{L}_m$ via $g(S) \in \mathrm{span}_{\mathbb{K}}\{S^{-1}, 1, \dots, S^{m-1}\}$.
* `Papers.«arxiv-2608.09962».inStencilLayer_zero_iff` (`cor:minimal-layer`) and
  `Papers.«arxiv-2608.09962».inStencilLayer_one_iff` (`cor:first-layer`).
* `Papers.«arxiv-2608.09962».recognition_iff` (`prop:recognition`): intrinsic recognition and
  explicit reconstruction of $g$, $\lambda$, and $E$ from $H$.

## Source correspondence

* `thm:support`, `eq:g-pq`, `eq:H-endpoints`, `eq:E-endpoints`, `eq:H-shift-form`,
  `eq:E-expand`, `def:layers`, `eq:layer`, `cor:all-layers`, `eq:layer-g-space`,
  `cor:minimal-layer`, `cor:first-layer`, `prop:recognition`, `eq:recognition` in
  `main-3.tex` (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial
open scoped LieRing

attribute [local instance 100] LieRing.ofAssociativeRing

section SupportAndEndpoints

variable {K : Type*} [CommRing K]

/-- The shift support $\mathrm{supp}_S(T) = \{j \in \mathbb{Z} : t_j(x) \ne 0\}$ of
$T = \sum_j t_j(x) S^j \in \mathcal{A}$. -/
def suppS (T : LaurentShiftAlg K) : Finset ℤ :=
  T.toFinsupp.support

lemma mem_suppS_iff {T : LaurentShiftAlg K} {j : ℤ} :
    j ∈ suppS T ↔ shiftCoeff T j ≠ 0 :=
  Finsupp.mem_support_iff

lemma suppS_nonempty_of_ne_zero {T : LaurentShiftAlg K} (hT : T ≠ 0) :
    (suppS T).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  apply hT
  refine shiftCoeff_ext fun j ↦ ?_
  rw [shiftCoeff_zero, ← not_ne_iff, ← mem_suppS_iff, hemp]
  exact Finset.notMem_empty j

/-- Left stencil endpoint $\nu_-(T) = \min \mathrm{supp}_S(T)$ for $T \ne 0$. -/
def nuMin {T : LaurentShiftAlg K} (hT : T ≠ 0) : ℤ :=
  (suppS T).min' (suppS_nonempty_of_ne_zero hT)

/-- Right stencil endpoint $\nu_+(T) = \max \mathrm{supp}_S(T)$ for $T \ne 0$. -/
def nuMax {T : LaurentShiftAlg K} (hT : T ≠ 0) : ℤ :=
  (suppS T).max' (suppS_nonempty_of_ne_zero hT)

lemma nuMin_eq_iff {T : LaurentShiftAlg K} (hT : T ≠ 0) (a : ℤ) :
    nuMin hT = a ↔ shiftCoeff T a ≠ 0 ∧ ∀ j : ℤ, shiftCoeff T j ≠ 0 → a ≤ j := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hle⟩ ↦ ?_⟩
  · subst h
    refine ⟨mem_suppS_iff.mp (Finset.min'_mem _ _), fun j hj ↦ ?_⟩
    exact Finset.min'_le _ _ (mem_suppS_iff.mpr hj)
  · apply le_antisymm
    · exact Finset.min'_le _ _ (mem_suppS_iff.mpr ha)
    · exact (Finset.le_min'_iff _ _).mpr fun j hj ↦ hle j (mem_suppS_iff.mp hj)

lemma nuMax_eq_iff {T : LaurentShiftAlg K} (hT : T ≠ 0) (b : ℤ) :
    nuMax hT = b ↔ shiftCoeff T b ≠ 0 ∧ ∀ j : ℤ, shiftCoeff T j ≠ 0 → j ≤ b := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hle⟩ ↦ ?_⟩
  · subst h
    refine ⟨mem_suppS_iff.mp (Finset.max'_mem _ _), fun j hj ↦ ?_⟩
    exact Finset.le_max' _ _ (mem_suppS_iff.mpr hj)
  · apply le_antisymm
    · exact (Finset.max'_le_iff _ _).mpr fun j hj ↦ hle j (mem_suppS_iff.mp hj)
    · exact Finset.le_max' _ _ (mem_suppS_iff.mpr hb)

@[simp]
lemma shiftCoeff_opX_mul_opD (j : ℤ) :
    shiftCoeff ((opX : LaurentShiftAlg K) * opD) j =
      (if j = 0 then Polynomial.X else 0) + (if j = -1 then -Polynomial.X else 0) := by
  have hXD : (opX : LaurentShiftAlg K) * opD =
      polyC Polynomial.X - polyC Polynomial.X * shiftS (-1) := by
    calc (polyX * shiftS (-1)) * (shiftS 1 - 1)
        = polyX * (shiftS (-1) * shiftS 1) - polyX * shiftS (-1) := by noncomm_ring
      _ = polyX - polyX * shiftS (-1) := by simp
      _ = polyC Polynomial.X - polyC Polynomial.X * shiftS (-1) := rfl
  rw [hXD, shiftCoeff_sub, polyC_mul_shiftS, ← mul_one (polyC Polynomial.X),
    ← shiftS_zero, polyC_mul_shiftS, shiftCoeff_shiftMonomial, shiftCoeff_shiftMonomial]
  simp only [eq_comm (a := (0 : ℤ)), eq_comm (a := (-1 : ℤ))]
  split_ifs with h1 h2 <;> simp

@[simp]
lemma shiftCoeff_laurentEmbed_mul_opD (g : K[T;T⁻¹]) (j : ℤ) :
    shiftCoeff (laurentEmbed g * (opD : LaurentShiftAlg K)) j =
      Polynomial.C (g.coeff (j - 1) - g.coeff j) := by
  have hd : (opD : LaurentShiftAlg K) = laurentEmbed (LaurentPolynomial.T 1 - 1) := by
    rw [map_sub, laurentEmbed_T, map_one]
    rfl
  rw [hd, ← map_mul, shiftCoeff_laurentEmbed]
  congr 1
  rw [mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
  congr 1
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp [add_mul, AddMonoidAlgebra.coeff_add, hp, hq]
  | C_mul_T k c =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (k + 1) c) j = (Finsupp.single k c) (j - 1)
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- Exact shift-expansion of $H = 2x - 2x S^{-1} + 2 g(S)(S - 1) - \lambda$ (`eq:H-shift-form`). -/
lemma shiftCoeff_normalH (g : K[T;T⁻¹]) (lam : K) (j : ℤ) :
    shiftCoeff (normalH g lam) j =
      (if j = 0 then 2 * Polynomial.X - Polynomial.C lam else 0) +
      (if j = -1 then -2 * Polynomial.X else 0) +
      Polynomial.C (2 * (g.coeff (j - 1) - g.coeff j)) := by
  have h1 : normalH g lam =
      2 * ((opX : LaurentShiftAlg K) * opD) + 2 * (laurentEmbed g * opD) -
        algebraMap K (LaurentShiftAlg K) lam := by
    change 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam = _
    noncomm_ring
  have h2 : (2 : LaurentShiftAlg K) = algebraMap K (LaurentShiftAlg K) 2 := by
    rw [map_ofNat]
  rw [h1, shiftCoeff_sub, shiftCoeff_add, h2, ← Algebra.smul_def, ← Algebra.smul_def,
    shiftCoeff_smul, shiftCoeff_smul, shiftCoeff_opX_mul_opD, shiftCoeff_laurentEmbed_mul_opD,
    algebraMap_laurentShiftAlg, ← mul_one (polyC (Polynomial.C lam)), ← shiftS_zero,
    polyC_mul_shiftS, shiftCoeff_shiftMonomial]
  simp only [Algebra.smul_def, map_mul, map_ofNat, eq_comm (a := (0 : ℤ))]
  split_ifs with h0 hm1 <;> simp [h0] <;> ring

@[simp]
lemma shiftCoeff_opX_sq_mul_opD (j : ℤ) :
    shiftCoeff ((opX : LaurentShiftAlg K) ^ 2 * opD) j =
      (if j = -1 then Polynomial.X * (Polynomial.X - 1) else 0) +
      (if j = -2 then -(Polynomial.X * (Polynomial.X - 1)) else 0) := by
  have hX : (opX : LaurentShiftAlg K) = shiftMonomial (-1) Polynomial.X :=
    polyC_mul_shiftS Polynomial.X (-1)
  have hx2 : (opX : LaurentShiftAlg K) ^ 2 =
      shiftMonomial (-2) (Polynomial.X * (Polynomial.X - 1)) := by
    rw [sq, hX, shiftMonomial_mul_shiftMonomial, polyShift_apply_X]
    have h1 : (-1 : ℤ) + -1 = -2 := by ring
    have h2 : (Polynomial.X : K[X]) * (Polynomial.X + Polynomial.C ((-1 : ℤ) : K)) =
        Polynomial.X * (Polynomial.X - 1) := by
      simp [sub_eq_add_neg]
    rw [h1, h2]
  have hx2d : (opX : LaurentShiftAlg K) ^ 2 * opD =
      shiftMonomial (-1) (Polynomial.X * (Polynomial.X - 1)) -
        shiftMonomial (-2) (Polynomial.X * (Polynomial.X - 1)) := by
    have hd_eq : (opD : LaurentShiftAlg K) = shiftS 1 - 1 := rfl
    rw [hx2, hd_eq, mul_sub, mul_one, ← one_mul (shiftS 1), ← map_one polyC, polyC_mul_shiftS,
      shiftMonomial_mul_shiftMonomial, ← map_one Polynomial.C, polyShift_apply_C, map_one,
      mul_one]
    have h1 : (-2 : ℤ) + 1 = -1 := by ring
    rw [h1]
  rw [hx2d, shiftCoeff_sub, shiftCoeff_shiftMonomial, shiftCoeff_shiftMonomial]
  simp only [eq_comm (a := (-1 : ℤ)), eq_comm (a := (-2 : ℤ))]
  split_ifs with h1 h2 <;> simp

private lemma shiftCoeff_opX_mul_laurentEmbed (u : K[T;T⁻¹]) (j : ℤ) :
    shiftCoeff ((opX : LaurentShiftAlg K) * laurentEmbed u) j =
      Polynomial.X * Polynomial.C (u.coeff (j + 1)) := by
  have hX : (opX : LaurentShiftAlg K) = shiftMonomial (-1) Polynomial.X :=
    polyC_mul_shiftS Polynomial.X (-1)
  induction u using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, mul_add, AddMonoidAlgebra.coeff_add, hp, hq]
  | C_mul_T k c =>
    rw [hX, map_mul, laurentEmbed_C, laurentEmbed_T, polyC_mul_shiftS,
      shiftMonomial_mul_shiftMonomial, shiftCoeff_shiftMonomial, polyShift_apply_C,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change (if (-1 : ℤ) + k = j then Polynomial.X * Polynomial.C c else 0) =
      Polynomial.X * Polynomial.C ((Finsupp.single k c) (j + 1))
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 <;> first | (simp; done) | omega

private lemma shiftCoeff_laurentEmbed_mul_opX (u : K[T;T⁻¹]) (j : ℤ) :
    shiftCoeff (laurentEmbed u * (opX : LaurentShiftAlg K)) j =
      (Polynomial.X + Polynomial.C ((j + 1 : ℤ) : K)) * Polynomial.C (u.coeff (j + 1)) := by
  have hX : (opX : LaurentShiftAlg K) = shiftMonomial (-1) Polynomial.X :=
    polyC_mul_shiftS Polynomial.X (-1)
  induction u using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, add_mul, AddMonoidAlgebra.coeff_add, hp, hq]
    ring
  | C_mul_T k c =>
    rw [hX, map_mul, laurentEmbed_C, laurentEmbed_T, polyC_mul_shiftS,
      shiftMonomial_mul_shiftMonomial, shiftCoeff_shiftMonomial, polyShift_apply_X,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change (if k + (-1 : ℤ) = j then Polynomial.C c * (Polynomial.X + Polynomial.C (k : K))
      else 0) = (Polynomial.X + Polynomial.C ((j + 1 : ℤ) : K)) *
        Polynomial.C ((Finsupp.single k c) (j + 1))
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · have hk : k = j + 1 := by omega
      subst hk
      simp [mul_comm]
    · omega
    · omega
    · simp

/-- Exact shift-expansion of $E = (X + g)^2 D - \lambda (X + g)$ (`eq:E-expand`). -/
lemma shiftCoeff_normalE (g : K[T;T⁻¹]) (lam : K) (j : ℤ) :
    shiftCoeff (normalE g lam) j =
      (if j = -1 then Polynomial.X * (Polynomial.X - 1) else 0) +
      (if j = -2 then -(Polynomial.X * (Polynomial.X - 1)) else 0) +
      (2 * Polynomial.X + Polynomial.C ((j + 1 : ℤ) : K)) *
        Polynomial.C (g.coeff j - g.coeff (j + 1)) +
      Polynomial.C ((g ^ 2).coeff (j - 1) - (g ^ 2).coeff j) -
      (if j = -1 then Polynomial.C lam * Polynomial.X else 0) -
      Polynomial.C (lam * g.coeff j) -
      Polynomial.C (g.coeff j) := by
  have hd : (opD : LaurentShiftAlg K) = laurentEmbed (LaurentPolynomial.T 1 - 1) := by
    rw [map_sub, laurentEmbed_T, map_one]
    rfl
  have hE : normalE g lam =
      (opX : LaurentShiftAlg K) ^ 2 * opD +
      (opX * laurentEmbed (g * (LaurentPolynomial.T 1 - 1)) +
        laurentEmbed (g * (LaurentPolynomial.T 1 - 1)) * opX) +
      laurentEmbed (g ^ 2) * opD -
      algebraMap K (LaurentShiftAlg K) lam * opX -
      laurentEmbed (LaurentPolynomial.C lam * g) -
      laurentEmbed g := by
    have hmid : laurentEmbed g * ((opX : LaurentShiftAlg K) * opD) =
        laurentEmbed (g * (LaurentPolynomial.T 1 - 1)) * opX - laurentEmbed g := by
      have h1 : (opX : LaurentShiftAlg K) * opD = opD * opX - 1 := by
        have hc : (opD : LaurentShiftAlg K) * opX - opX * opD = 1 := by
          rw [← LieRing.of_associative_ring_bracket, comm_opD_opX]
        calc (opX : LaurentShiftAlg K) * opD
            = opD * opX - (opD * opX - opX * opD) := by abel
          _ = opD * opX - 1 := by rw [hc]
      rw [h1, mul_sub, mul_one, ← mul_assoc, hd, ← map_mul]
    have hgd : laurentEmbed g * (opD : LaurentShiftAlg K) =
        laurentEmbed (g * (LaurentPolynomial.T 1 - 1)) := by
      rw [hd, ← map_mul]
    have hne_def : normalE g lam = (opX + laurentEmbed g) ^ 2 * opD -
        algebraMap K (LaurentShiftAlg K) lam * (opX + laurentEmbed g) := rfl
    rw [hne_def, sq, sq, map_pow, sq, map_mul laurentEmbed (LaurentPolynomial.C lam) g,
      laurentEmbed_C, ← algebraMap_laurentShiftAlg]
    calc (opX + laurentEmbed g) * (opX + laurentEmbed g) * opD -
          (algebraMap K (LaurentShiftAlg K)) lam * (opX + laurentEmbed g)
        = (opX * opX) * opD +
            (opX * (laurentEmbed g * opD) + laurentEmbed g * (opX * opD)) +
            (laurentEmbed g * laurentEmbed g) * opD -
            (algebraMap K (LaurentShiftAlg K)) lam * opX -
            (algebraMap K (LaurentShiftAlg K)) lam * laurentEmbed g := by noncomm_ring
      _ = _ := by
          rw [hmid, hgd]
          noncomm_ring
  have hcoeff_u : ∀ k : ℤ,
      (g * (LaurentPolynomial.T (1 : ℤ) - 1)).coeff k = g.coeff (k - 1) - g.coeff k := by
    intro k
    have h1 := shiftCoeff_laurentEmbed_mul_opD g k
    rw [hd, ← map_mul, shiftCoeff_laurentEmbed, Polynomial.C_inj] at h1
    exact h1
  have hX : (opX : LaurentShiftAlg K) = shiftMonomial (-1) Polynomial.X :=
    polyC_mul_shiftS Polynomial.X (-1)
  have hX_term : shiftCoeff (algebraMap K (LaurentShiftAlg K) lam * opX) j =
      if j = -1 then Polynomial.C lam * Polynomial.X else 0 := by
    rw [← Algebra.smul_def, shiftCoeff_smul, hX, shiftCoeff_shiftMonomial, Polynomial.C_mul']
    by_cases hj : j = -1 <;> simp [hj, eq_comm]
  rw [hE, shiftCoeff_sub, shiftCoeff_sub, shiftCoeff_sub, shiftCoeff_add, shiftCoeff_add,
    shiftCoeff_add, shiftCoeff_opX_sq_mul_opD, shiftCoeff_opX_mul_laurentEmbed,
    shiftCoeff_laurentEmbed_mul_opX, shiftCoeff_laurentEmbed_mul_opD, hX_term,
    shiftCoeff_laurentEmbed, shiftCoeff_laurentEmbed, hcoeff_u (j + 1)]
  have hj1 : j + 1 - 1 = j := by ring
  simp only [hj1, ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma laurent_sq_coeff_lt {g : K[T;T⁻¹]} {p : ℤ}
    (hp : ∀ j : ℤ, g.coeff j ≠ 0 → p ≤ j) {k : ℤ} (hk : k < 2 * p) :
    (g ^ 2).coeff k = 0 := by
  classical
  rw [sq, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hip : p ≤ i := hp i (Finsupp.mem_support_iff.mp hi)
  have hjp : p ≤ j := hp j (Finsupp.mem_support_iff.mp hj)
  split_ifs with heq
  · omega
  · rfl

private lemma laurent_sq_coeff_gt {g : K[T;T⁻¹]} {q : ℤ}
    (hq : ∀ j : ℤ, g.coeff j ≠ 0 → j ≤ q) {k : ℤ} (hk : 2 * q < k) :
    (g ^ 2).coeff k = 0 := by
  classical
  rw [sq, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hiq : i ≤ q := hq i (Finsupp.mem_support_iff.mp hi)
  have hjq : j ≤ q := hq j (Finsupp.mem_support_iff.mp hj)
  split_ifs with heq
  · omega
  · rfl

private lemma laurent_sq_coeff_two_mul_min {g : K[T;T⁻¹]} {p : ℤ}
    (hp : ∀ j : ℤ, g.coeff j ≠ 0 → p ≤ j) :
    (g ^ 2).coeff (2 * p) = g.coeff p ^ 2 := by
  classical
  rw [sq, sq, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  by_cases hcp : g.coeff p = 0
  · simp only [hcp, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hip : p ≤ i := hp i (Finsupp.mem_support_iff.mp hi)
    have hjp : p ≤ j := hp j (Finsupp.mem_support_iff.mp hj)
    split_ifs with heq
    · have hip' : i = p := by omega
      subst hip'
      simp [hcp]
    · rfl
  · have hmem : p ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hcp
    rw [Finset.sum_eq_single p]
    · rw [Finsupp.sum, Finset.sum_eq_single p]
      · rw [ite_eq_left (by omega)]
      · intro j hj hne
        have hjp : p ≤ j := hp j (Finsupp.mem_support_iff.mp hj)
        split_ifs with heq
        · omega
        · rfl
      · intro hnot; exact False.elim (hnot hmem)
    · intro i hi hne
      have hip : p ≤ i := hp i (Finsupp.mem_support_iff.mp hi)
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjp : p ≤ j := hp j (Finsupp.mem_support_iff.mp hj)
      split_ifs with heq
      · omega
      · rfl
    · intro hnot; exact False.elim (hnot hmem)

private lemma laurent_sq_coeff_two_mul_max {g : K[T;T⁻¹]} {q : ℤ}
    (hq : ∀ j : ℤ, g.coeff j ≠ 0 → j ≤ q) :
    (g ^ 2).coeff (2 * q) = g.coeff q ^ 2 := by
  classical
  rw [sq, sq, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  by_cases hcq : g.coeff q = 0
  · simp only [hcq, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hiq : i ≤ q := hq i (Finsupp.mem_support_iff.mp hi)
    have hjq : j ≤ q := hq j (Finsupp.mem_support_iff.mp hj)
    split_ifs with heq
    · have hiq' : i = q := by omega
      subst hiq'
      simp [hcq]
    · rfl
  · have hmem : q ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hcq
    rw [Finset.sum_eq_single q]
    · rw [Finsupp.sum, Finset.sum_eq_single q]
      · rw [ite_eq_left (by omega)]
      · intro j hj hne
        have hjq : j ≤ q := hq j (Finsupp.mem_support_iff.mp hj)
        split_ifs with heq
        · omega
        · rfl
      · intro hnot; exact False.elim (hnot hmem)
    · intro i hi hne
      have hiq : i ≤ q := hq i (Finsupp.mem_support_iff.mp hi)
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjq : j ≤ q := hq j (Finsupp.mem_support_iff.mp hj)
      split_ifs with heq
      · omega
      · rfl
    · intro hnot; exact False.elim (hnot hmem)

private lemma poly_linear_ne_zero (a c : K) (ha : a ≠ 0) :
    a • Polynomial.X + Polynomial.C c ≠ 0 := by
  intro h0
  have hc1 := congrArg (fun p : K[X] ↦ p.coeff 1) h0
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X,
    Polynomial.coeff_C, Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, add_zero, smul_eq_mul,
    mul_one] at hc1
  exact ha hc1

private lemma poly_monic_quad_ne_zero [Nontrivial K] (s : K) (b c : K) (hs : s = 1 ∨ s = -1) :
    s • (Polynomial.X * (Polynomial.X - 1)) + b • Polynomial.X + Polynomial.C c ≠ 0 := by
  intro h0
  have hc2 := congrArg (fun p : K[X] ↦ p.coeff 2) h0
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C,
    Polynomial.coeff_zero, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero, smul_eq_mul] at hc2
  have hq2 : (Polynomial.X * (Polynomial.X - 1) : K[X]).coeff 2 = 1 := by
    have hexp : (Polynomial.X * (Polynomial.X - 1) : K[X]) = Polynomial.X ^ 2 - Polynomial.X := by
      ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
    simp
  rw [hq2, mul_one, Polynomial.coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1), mul_zero,
    add_zero] at hc2
  rcases hs with rfl | rfl
  · exact one_ne_zero hc2
  · exact neg_ne_zero.mpr one_ne_zero hc2

end SupportAndEndpoints

section FieldEndpoints

variable {K : Type*} [Field K] [CharZero K]

lemma normalH_ne_zero_of_charZero (g : K[T;T⁻¹]) (lam : K) :
    normalH g lam ≠ 0 := by
  intro h0
  have h1 := congrArg (fun T ↦ shiftCoeff T (-1)) h0
  rw [shiftCoeff_zero, shiftCoeff_normalH] at h1
  simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, zero_add] at h1
  have hlin : (-2 : K) • Polynomial.X +
      Polynomial.C (2 * (g.coeff (-1 - 1) - g.coeff (-1))) = 0 := by
    have hc : -2 * (Polynomial.X : K[X]) = (-2 : K) • Polynomial.X := by
      rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, map_neg, map_ofNat]
    rw [hc] at h1
    exact h1
  exact poly_linear_ne_zero (-2) _ (by norm_num) hlin

omit [CharZero K] in
lemma normalE_ne_zero_of_charZero (g : K[T;T⁻¹]) (lam : K) :
    normalE g lam ≠ 0 := by
  intro h0
  have h2 := congrArg (fun T ↦ shiftCoeff T (-2)) h0
  rw [shiftCoeff_zero, shiftCoeff_normalE] at h2
  simp only [show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte, zero_add, sub_zero] at h2
  have hquad : (-1 : K) • (Polynomial.X * (Polynomial.X - 1)) +
      (2 * (g.coeff (-2) - g.coeff (-2 + 1))) • Polynomial.X +
      Polynomial.C (((-2 + 1 : ℤ) : K) * (g.coeff (-2) - g.coeff (-2 + 1)) +
        ((g ^ 2).coeff (-2 - 1) - (g ^ 2).coeff (-2)) - lam * g.coeff (-2) -
        g.coeff (-2)) = 0 := by
    have hsm1 : (-1 : K) • (Polynomial.X * (Polynomial.X - 1) : K[X]) =
        -(Polynomial.X * (Polynomial.X - 1)) := by simp
    have hsm2 : (2 * (g.coeff (-2) - g.coeff (-2 + 1))) • (Polynomial.X : K[X]) +
        Polynomial.C (((-2 + 1 : ℤ) : K) * (g.coeff (-2) - g.coeff (-2 + 1))) =
        (2 * Polynomial.X + Polynomial.C ((-2 + 1 : ℤ) : K)) *
          Polynomial.C (g.coeff (-2) - g.coeff (-2 + 1)) := by
      simp only [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, Polynomial.C_mul,
        Polynomial.C_ofNat]
      ring
    rw [hsm1, Polynomial.C_sub, Polynomial.C_sub, Polynomial.C_add, ← add_sub_assoc,
      ← add_sub_assoc, ← add_assoc, add_assoc (-(Polynomial.X * (Polynomial.X - 1))), hsm2]
    exact h2
  exact poly_monic_quad_ne_zero (-1) _ _ (Or.inr rfl) hquad

/-- Exact stencil endpoints for the unshifted triple ($g = 0$, `thm:support`). -/
theorem stencilEndpoints_zero (lam : K) :
    nuMin (normalH_ne_zero_of_charZero (0 : K[T;T⁻¹]) lam) = -1 ∧
    nuMax (normalH_ne_zero_of_charZero (0 : K[T;T⁻¹]) lam) = 0 ∧
    nuMin (normalE_ne_zero_of_charZero (0 : K[T;T⁻¹]) lam) = -2 ∧
    nuMax (normalE_ne_zero_of_charZero (0 : K[T;T⁻¹]) lam) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nuMin_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [shiftCoeff_normalH]
      simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, zero_add,
        AddMonoidAlgebra.coeff_zero]
      have hlin : (-2 : K) • Polynomial.X + Polynomial.C (0 : K) ≠ 0 :=
        poly_linear_ne_zero (-2) 0 (by norm_num)
      simp [Algebra.smul_def] at hlin ⊢
    · rw [shiftCoeff_normalH] at hj
      by_contra hlt
      push Not at hlt
      simp [show j ≠ 0 by omega, show j ≠ -1 by omega] at hj
  · rw [nuMax_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [shiftCoeff_normalH]
      simp only [↓reduceIte, show (0 : ℤ) ≠ -1 by decide, add_zero,
        AddMonoidAlgebra.coeff_zero]
      have hlin : (2 : K) • Polynomial.X + Polynomial.C (-lam) ≠ 0 :=
        poly_linear_ne_zero 2 (-lam) (by norm_num)
      convert hlin using 1
      simp [Algebra.smul_def, sub_eq_add_neg, Polynomial.C_ofNat]
    · rw [shiftCoeff_normalH] at hj
      by_contra hgt
      push Not at hgt
      simp [show j ≠ 0 by omega, show j ≠ -1 by omega] at hj
  · rw [nuMin_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [shiftCoeff_normalE]
      simp only [show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte, zero_add,
        AddMonoidAlgebra.coeff_zero, zero_pow two_ne_zero]
      have hq := poly_monic_quad_ne_zero (-1 : K) 0 0 (Or.inr rfl)
      simpa using hq
    · rw [shiftCoeff_normalE] at hj
      by_contra hlt
      push Not at hlt
      simp [show j ≠ -1 by omega, show j ≠ -2 by omega] at hj
  · rw [nuMax_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [shiftCoeff_normalE]
      simp only [↓reduceIte, show (-1 : ℤ) ≠ -2 by decide, add_zero,
        AddMonoidAlgebra.coeff_zero, zero_pow two_ne_zero]
      have hq := poly_monic_quad_ne_zero (1 : K) (-lam) 0 (Or.inl rfl)
      simpa [Algebra.smul_def, sub_eq_add_neg] using hq
    · rw [shiftCoeff_normalE] at hj
      by_contra hgt
      push Not at hgt
      simp [show j ≠ -1 by omega, show j ≠ -2 by omega] at hj

/-- Exact stencil endpoints for any nonzero Laurent shear $g(S) = \sum_{j=p}^q c_j S^j$ with
$c_p c_q \ne 0$, including the boundary cases $p = -1$ and $q = -1$ (`thm:support`,
`eq:H-endpoints`, `eq:E-endpoints`). -/
theorem stencilEndpoints_of_bounds {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : ∀ j : ℤ, g.coeff j ≠ 0 → p ≤ j ∧ j ≤ q)
    (hp : g.coeff p ≠ 0) (hq : g.coeff q ≠ 0) (lam : K) :
    nuMin (normalH_ne_zero_of_charZero g lam) = min (-1) p ∧
    nuMax (normalH_ne_zero_of_charZero g lam) = max 0 (q + 1) ∧
    nuMin (normalE_ne_zero_of_charZero g lam) = min (-2) (2 * p) ∧
    nuMax (normalE_ne_zero_of_charZero g lam) = max (-1) (2 * q + 1) := by
  have hp_min : ∀ j : ℤ, g.coeff j ≠ 0 → p ≤ j := fun j hj ↦ (hsupp j hj).1
  have hq_max : ∀ j : ℤ, g.coeff j ≠ 0 → j ≤ q := fun j hj ↦ (hsupp j hj).2
  have hg_lt_p : ∀ j : ℤ, j < p → g.coeff j = 0 := fun j hlt ↦ by
    by_contra hne; have := hp_min j hne; omega
  have hg_gt_q : ∀ j : ℤ, q < j → g.coeff j = 0 := fun j hgt ↦ by
    by_contra hne; have := hq_max j hne; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `ν_-(H) = min(-1, p)`
    rw [nuMin_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [shiftCoeff_normalH]
      by_cases hlt : p < -1
      · rw [min_eq_right (le_of_lt hlt), ite_eq_right (by omega), ite_eq_right (by omega),
          zero_add, zero_add, hg_lt_p (p - 1) (by omega), zero_sub, Polynomial.C_ne_zero]
        exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr hp)
      · rw [min_eq_left (by omega)]
        simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, zero_add]
        have hlin : (-2 : K) • Polynomial.X +
            Polynomial.C (2 * (g.coeff (-1 - 1) - g.coeff (-1))) ≠ 0 :=
          poly_linear_ne_zero (-2) _ (by norm_num)
        convert hlin using 1
        simp [Algebra.smul_def, Polynomial.C_ofNat]
    · rw [shiftCoeff_normalH] at hj
      by_contra hlt
      push Not at hlt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hg_lt_p (j - 1) (by omega),
        hg_lt_p j (by omega)] at hj
      simp at hj
  · -- `ν_+(H) = max(0, q + 1)`
    rw [nuMax_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [shiftCoeff_normalH]
      by_cases hgt : 0 < q + 1
      · rw [max_eq_right (le_of_lt hgt), ite_eq_right (by omega), ite_eq_right (by omega),
          zero_add, zero_add, add_sub_cancel_right, hg_gt_q (q + 1) (by omega), sub_zero,
          Polynomial.C_ne_zero]
        exact mul_ne_zero (by norm_num) hq
      · rw [max_eq_left (by omega)]
        simp only [↓reduceIte, show (0 : ℤ) ≠ -1 by decide, add_zero]
        have hlin : (2 : K) • Polynomial.X +
            Polynomial.C (-lam + 2 * (g.coeff (0 - 1) - g.coeff 0)) ≠ 0 :=
          poly_linear_ne_zero 2 _ (by norm_num)
        convert hlin using 1
        simp [Algebra.smul_def, sub_eq_add_neg, add_assoc, Polynomial.C_ofNat]
    · rw [shiftCoeff_normalH] at hj
      by_contra hgt
      push Not at hgt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hg_gt_q (j - 1) (by omega),
        hg_gt_q j (by omega)] at hj
      simp at hj
  · -- `ν_-(E) = min(-2, 2p)`
    rw [nuMin_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [shiftCoeff_normalE]
      rcases lt_trichotomy p (-1) with hlt | rfl | hgt
      · rw [min_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          zero_add, zero_add, hg_lt_p (2 * p) (by omega), hg_lt_p (2 * p + 1) (by omega),
          sub_self, map_zero, mul_zero, zero_add, laurent_sq_coeff_lt hp_min (by omega),
          laurent_sq_coeff_two_mul_min hp_min, zero_sub, ite_eq_right (by omega), sub_zero,
          mul_zero, map_zero, sub_zero, sub_zero, Polynomial.C_ne_zero, neg_ne_zero]
        exact pow_ne_zero 2 hp
      · rw [min_eq_left (by omega)]
        simp only [show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte, zero_add, sub_zero]
        have hq_quad := poly_monic_quad_ne_zero (-1 : K)
          (2 * (g.coeff (-2) - g.coeff (-2 + 1)))
          (((-2 + 1 : ℤ) : K) * (g.coeff (-2) - g.coeff (-2 + 1)) +
            ((g ^ 2).coeff (-2 - 1) - (g ^ 2).coeff (-2)) - lam * g.coeff (-2) -
            g.coeff (-2))
          (Or.inr rfl)
        convert hq_quad using 1
        simp only [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, map_sub, map_add, map_mul,
          map_ofNat, map_neg, map_one]
        ring
      · rw [min_eq_left (by omega)]
        simp only [show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte, zero_add, sub_zero]
        have hq_quad := poly_monic_quad_ne_zero (-1 : K)
          (2 * (g.coeff (-2) - g.coeff (-2 + 1)))
          (((-2 + 1 : ℤ) : K) * (g.coeff (-2) - g.coeff (-2 + 1)) +
            ((g ^ 2).coeff (-2 - 1) - (g ^ 2).coeff (-2)) - lam * g.coeff (-2) -
            g.coeff (-2))
          (Or.inr rfl)
        convert hq_quad using 1
        simp only [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, map_sub, map_add, map_mul,
          map_ofNat, map_neg, map_one]
        ring
    · rw [shiftCoeff_normalE] at hj
      by_contra hlt
      push Not at hlt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hg_lt_p j (by omega),
        hg_lt_p (j + 1) (by omega), laurent_sq_coeff_lt hp_min (by omega),
        laurent_sq_coeff_lt hp_min (by omega)] at hj
      simp [show j ≠ -1 by omega] at hj
  · -- `ν_+(E) = max(-1, 2q + 1)`
    rw [nuMax_eq_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [shiftCoeff_normalE]
      rcases lt_trichotomy q (-1) with hlt | rfl | hgt
      · rw [max_eq_left (by omega)]
        simp only [↓reduceIte, show (-1 : ℤ) ≠ -2 by decide, add_zero]
        have hq_quad := poly_monic_quad_ne_zero (1 : K)
          (2 * (g.coeff (-1) - g.coeff (-1 + 1)) - lam)
          (((-1 + 1 : ℤ) : K) * (g.coeff (-1) - g.coeff (-1 + 1)) +
            ((g ^ 2).coeff (-1 - 1) - (g ^ 2).coeff (-1)) - lam * g.coeff (-1) -
            g.coeff (-1))
          (Or.inl rfl)
        convert hq_quad using 1
        simp only [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, map_sub, map_add, map_mul,
          map_ofNat, map_one]
        ring
      · rw [max_eq_left (by omega)]
        simp only [↓reduceIte, show (-1 : ℤ) ≠ -2 by decide, add_zero]
        have hq_quad := poly_monic_quad_ne_zero (1 : K)
          (2 * (g.coeff (-1) - g.coeff (-1 + 1)) - lam)
          (((-1 + 1 : ℤ) : K) * (g.coeff (-1) - g.coeff (-1 + 1)) +
            ((g ^ 2).coeff (-1 - 1) - (g ^ 2).coeff (-1)) - lam * g.coeff (-1) -
            g.coeff (-1))
          (Or.inl rfl)
        convert hq_quad using 1
        simp only [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, map_sub, map_add, map_mul,
          map_ofNat, map_one]
        ring
      · rw [max_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          zero_add, zero_add, hg_gt_q (2 * q + 1) (by omega), hg_gt_q (2 * q + 1 + 1) (by omega),
          sub_self, map_zero, mul_zero, zero_add, add_sub_cancel_right,
          laurent_sq_coeff_two_mul_max hq_max, laurent_sq_coeff_gt hq_max (by omega), sub_zero,
          ite_eq_right (by omega), sub_zero, mul_zero, map_zero, sub_zero, Polynomial.C_ne_zero,
          sub_zero]
        exact pow_ne_zero 2 hq
    · rw [shiftCoeff_normalE] at hj
      by_contra hgt
      push Not at hgt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hg_gt_q j (by omega),
        hg_gt_q (j + 1) (by omega), laurent_sq_coeff_gt hq_max (by omega),
        laurent_sq_coeff_gt hq_max (by omega)] at hj
      simp [show j ≠ -1 by omega] at hj

end FieldEndpoints

section StencilLayersAndRecognition

variable {K : Type*} [Field K] [CharZero K]

/-- The $m$th one-sided stencil layer $\mathcal{L}_m$ (`def:layers`, `eq:layer`). -/
def inStencilLayer (m : ℕ) (H E : LaurentShiftAlg K) : Prop :=
  IsSl2Triple H E (opF : LaurentShiftAlg K) ∧
  (∀ j ∈ suppS H, -1 ≤ j ∧ j ≤ (m : ℤ)) ∧
  (∀ j ∈ suppS E, -2 ≤ j ∧ j ≤ 2 * (m : ℤ) - 1)

omit [CharZero K] in
theorem inStencilLayer_def (m : ℕ) (H E : LaurentShiftAlg K) :
    inStencilLayer m H E ↔
      IsSl2Triple H E (opF : LaurentShiftAlg K) ∧
      (∀ j ∈ suppS H, -1 ≤ j ∧ j ≤ (m : ℤ)) ∧
      (∀ j ∈ suppS E, -2 ≤ j ∧ j ≤ 2 * (m : ℤ) - 1) := by
  rfl

/-- Characterization of the $m$th one-sided stencil layer $\mathcal{L}_m$ (`cor:all-layers`,
`eq:layer-g-space`). -/
theorem inStencilLayer_iff (m : ℕ) (H E : LaurentShiftAlg K) :
    inStencilLayer m H E ↔
      ∃ (g : K[T;T⁻¹]) (lam : K), H = normalH g lam ∧ E = normalE g lam ∧
        ∀ j : ℤ, g.coeff j ≠ 0 → -1 ≤ j ∧ j ≤ (m : ℤ) - 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨htriple, hH_supp, hE_supp⟩
    obtain ⟨⟨g, lam⟩, ⟨rfl, rfl⟩, _⟩ := (isSl2Triple_fixedLowering_iff H E).mp htriple
    refine ⟨g, lam, rfl, rfl, fun j hj ↦ ?_⟩
    by_cases hg0 : g = 0
    · simp [hg0] at hj
    · classical
      have hne : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
        (fun hc0 ↦ hg0 (by ext k; rw [hc0]; rfl))
      let p : ℤ := g.coeff.support.min' hne
      let q : ℤ := g.coeff.support.max' hne
      have hsupp : ∀ i : ℤ, g.coeff i ≠ 0 → p ≤ i ∧ i ≤ q := fun i hi ↦
        ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hi),
         Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hi)⟩
      have hp : g.coeff p ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
      have hq : g.coeff q ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
      obtain ⟨hminH, hmaxH, _, _⟩ := stencilEndpoints_of_bounds hsupp hp hq lam
      have hp_ge : -1 ≤ p := by
        have hmem := hH_supp _ (Finset.min'_mem (suppS (normalH g lam))
          (suppS_nonempty_of_ne_zero (normalH_ne_zero_of_charZero g lam)))
        change -1 ≤ nuMin (normalH_ne_zero_of_charZero g lam) ∧ _ at hmem
        rw [hminH] at hmem
        omega
      have hq_le : q ≤ (m : ℤ) - 1 := by
        have hmem := hH_supp _ (Finset.max'_mem (suppS (normalH g lam))
          (suppS_nonempty_of_ne_zero (normalH_ne_zero_of_charZero g lam)))
        change _ ∧ nuMax (normalH_ne_zero_of_charZero g lam) ≤ (m : ℤ) at hmem
        rw [hmaxH] at hmem
        omega
      have hij := hsupp j hj
      omega
  · rintro ⟨g, lam, rfl, rfl, hg⟩
    refine ⟨(isSl2Triple_fixedLowering_iff _ _).mpr
      ⟨(g, lam), ⟨rfl, rfl⟩, fun p' ⟨h1, _⟩ ↦ by
        obtain ⟨hg_eq, hlam_eq⟩ := normalH_injective h1
        exact Prod.ext hg_eq.symm hlam_eq.symm⟩, ?_, ?_⟩
    · intro j hj
      rw [mem_suppS_iff, shiftCoeff_normalH] at hj
      by_contra hnot
      have hrange : j < -1 ∨ (m : ℤ) < j := by omega
      rcases hrange with hlt | hgt
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hj
        have hc1 : g.coeff (j - 1) = 0 := by by_contra h; have := hg _ h; omega
        have hc2 : g.coeff j = 0 := by by_contra h; have := hg _ h; omega
        simp [hc1, hc2] at hj
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hj
        have hc1 : g.coeff (j - 1) = 0 := by by_contra h; have := hg _ h; omega
        have hc2 : g.coeff j = 0 := by by_contra h; have := hg _ h; omega
        simp [hc1, hc2] at hj
    · intro j hj
      rw [mem_suppS_iff, shiftCoeff_normalE] at hj
      by_contra hnot
      have hrange : j < -2 ∨ 2 * (m : ℤ) - 1 < j := by omega
      rcases hrange with hlt | hgt
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hj
        have hc1 : g.coeff j = 0 := by by_contra h; have := hg _ h; omega
        have hc2 : g.coeff (j + 1) = 0 := by by_contra h; have := hg _ h; omega
        have hq1 : (g ^ 2).coeff (j - 1) = 0 :=
          laurent_sq_coeff_lt (fun i hi ↦ (hg i hi).1) (by omega)
        have hq2 : (g ^ 2).coeff j = 0 :=
          laurent_sq_coeff_lt (fun i hi ↦ (hg i hi).1) (by omega)
        simp [hc1, hc2, hq1, hq2, show j ≠ -1 by omega] at hj
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hj
        have hc1 : g.coeff j = 0 := by by_contra h; have := hg _ h; omega
        have hc2 : g.coeff (j + 1) = 0 := by by_contra h; have := hg _ h; omega
        have hq1 : (g ^ 2).coeff (j - 1) = 0 :=
          laurent_sq_coeff_gt (fun i hi ↦ (hg i hi).2) (by omega)
        have hq2 : (g ^ 2).coeff j = 0 :=
          laurent_sq_coeff_gt (fun i hi ↦ (hg i hi).2) (by omega)
        simp [hc1, hc2, hq1, hq2, show j ≠ -1 by omega] at hj

/-- Minimal one-sided stencil layer $\mathcal{L}_0$ (`cor:minimal-layer`). -/
theorem inStencilLayer_zero_iff (H E : LaurentShiftAlg K) :
    inStencilLayer 0 H E ↔
      ∃ (c lam : K),
        H = normalH (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) lam ∧
        E = normalE (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) lam := by
  rw [inStencilLayer_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, lam, rfl, rfl, hg⟩
    refine ⟨g.coeff (-1), lam, ?_, ?_⟩
    · congr 1
      ext j
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      change g.coeff j = (Finsupp.single (-1 : ℤ) (g.coeff (-1))) j
      rw [Finsupp.single_apply]
      split_ifs with hj
      · subst hj; rfl
      · by_contra hne
        have := hg j hne
        omega
    · congr 1
      ext j
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      change g.coeff j = (Finsupp.single (-1 : ℤ) (g.coeff (-1))) j
      rw [Finsupp.single_apply]
      split_ifs with hj
      · subst hj; rfl
      · by_contra hne
        have := hg j hne
        omega
  · rintro ⟨c, lam, rfl, rfl⟩
    refine ⟨LaurentPolynomial.C c * LaurentPolynomial.T (-1), lam, rfl, rfl, fun j hj ↦ ?_⟩
    rw [← LaurentPolynomial.single_eq_C_mul_T] at hj
    change (Finsupp.single (-1 : ℤ) c) j ≠ 0 at hj
    rw [Finsupp.single_apply] at hj
    split_ifs at hj with heq
    · omega
    · exact False.elim (hj rfl)

omit [CharZero K] in
/-- Translation identity $X + c S^{-1} = (x + c) S^{-1}$ in the minimal layer $\mathcal{L}_0$
(`cor:minimal-layer`). -/
lemma opX_add_minimal_shear (c : K) :
    (opX : LaurentShiftAlg K) +
      laurentEmbed (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) =
      polyC (Polynomial.X + Polynomial.C c) * shiftS (-1) := by
  change polyC Polynomial.X * shiftS (-1) + _ = _
  rw [map_mul, laurentEmbed_C, laurentEmbed_T, map_add, add_mul]

/-- First one-sided stencil layer $\mathcal{L}_1$ (`cor:first-layer`). -/
theorem inStencilLayer_one_iff (H E : LaurentShiftAlg K) :
    inStencilLayer 1 H E ↔
      ∃ (c_neg1 c_0 lam : K),
        H = normalH (LaurentPolynomial.C c_neg1 * LaurentPolynomial.T (-1) +
          LaurentPolynomial.C c_0) lam ∧
        E = normalE (LaurentPolynomial.C c_neg1 * LaurentPolynomial.T (-1) +
          LaurentPolynomial.C c_0) lam := by
  rw [inStencilLayer_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, lam, rfl, rfl, hg⟩
    have hg_eq : g = LaurentPolynomial.C (g.coeff (-1)) * LaurentPolynomial.T (-1) +
        LaurentPolynomial.C (g.coeff 0) := by
      ext j
      rw [AddMonoidAlgebra.coeff_add, ← LaurentPolynomial.single_eq_C_mul_T,
        ← mul_one (LaurentPolynomial.C (g.coeff 0)), ← LaurentPolynomial.T_zero,
        ← LaurentPolynomial.single_eq_C_mul_T]
      change g.coeff j = (Finsupp.single (-1 : ℤ) (g.coeff (-1))) j +
        (Finsupp.single (0 : ℤ) (g.coeff 0)) j
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · omega
      · subst h1; simp
      · subst h2; simp
      · by_contra hne
        rw [add_zero] at hne
        have := hg j hne
        omega
    exact ⟨g.coeff (-1), g.coeff 0, lam,
      by conv_lhs => rw [hg_eq], by conv_lhs => rw [hg_eq]⟩
  · rintro ⟨c_neg1, c_0, lam, rfl, rfl⟩
    refine ⟨LaurentPolynomial.C c_neg1 * LaurentPolynomial.T (-1) + LaurentPolynomial.C c_0,
      lam, rfl, rfl, fun j hj ↦ ?_⟩
    rw [AddMonoidAlgebra.coeff_add, ← LaurentPolynomial.single_eq_C_mul_T,
      ← mul_one (LaurentPolynomial.C c_0), ← LaurentPolynomial.T_zero,
      ← LaurentPolynomial.single_eq_C_mul_T] at hj
    change (Finsupp.single (-1 : ℤ) c_neg1) j + (Finsupp.single (0 : ℤ) c_0) j ≠ 0 at hj
    rw [Finsupp.single_apply, Finsupp.single_apply] at hj
    split_ifs at hj with h1 h2 h2 <;> first | omega | simp at hj

/-- Remainder operator $R_H = H - (2x - 2x S^{-1})$ used for Cartan recognition
(`prop:recognition`). -/
def recognitionRemainder (H : LaurentShiftAlg K) : LaurentShiftAlg K :=
  H - (2 * polyX - 2 * polyX * shiftS (-1))

omit [CharZero K] in
theorem recognitionRemainder_def (H : LaurentShiftAlg K) :
    recognitionRemainder H = H - (2 * polyX - 2 * polyX * shiftS (-1)) := by
  rfl

/-- Intrinsic recognition and explicit reconstruction of $(g, \lambda, E)$ from the Cartan
operator $H$ (`prop:recognition`, `eq:recognition`). -/
theorem recognition_iff (H : LaurentShiftAlg K) :
    (∃ E : LaurentShiftAlg K, IsSl2Triple H E (opF : LaurentShiftAlg K)) ↔
      ∃ R_H : K[T;T⁻¹], recognitionRemainder H = laurentEmbed R_H := by
  have hbase : 2 * (opX : LaurentShiftAlg K) * opD = 2 * polyX - 2 * polyX * shiftS (-1) := by
    have hXD : (opX : LaurentShiftAlg K) * opD = polyX - polyX * shiftS (-1) := by
      calc (polyX * shiftS (-1)) * (shiftS 1 - 1)
          = polyX * (shiftS (-1) * shiftS 1) - polyX * shiftS (-1) := by noncomm_ring
        _ = polyX - polyX * shiftS (-1) := by simp
    calc 2 * (opX : LaurentShiftAlg K) * opD
        = 2 * ((opX : LaurentShiftAlg K) * opD) := mul_assoc _ _ _
      _ = 2 * (polyX - polyX * shiftS (-1)) := by rw [hXD]
      _ = 2 * polyX - 2 * polyX * shiftS (-1) := by noncomm_ring
  have hd : (opD : LaurentShiftAlg K) = laurentEmbed laurentD := by
    rw [laurentD_def, map_sub, laurentEmbed_T, map_one]
    rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨E, htriple⟩
    obtain ⟨⟨g, lam⟩, ⟨rfl, _⟩, _⟩ := (isSl2Triple_fixedLowering_iff H E).mp htriple
    refine ⟨2 * laurentD * g - LaurentPolynomial.C lam, ?_⟩
    have hnH : normalH g lam =
        2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam := rfl
    rw [recognitionRemainder, hnH, ← hbase, map_sub, map_mul, map_mul,
      map_ofNat (f := laurentEmbed), laurentEmbed_C,
      ← algebraMap_laurentShiftAlg, ← hd]
    have hd_g : (opD : LaurentShiftAlg K) * laurentEmbed g = laurentEmbed g * opD := by
      rw [hd, ← map_mul, ← map_mul, mul_comm]
    calc 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam -
          2 * opX * opD
        = 2 * (laurentEmbed g * opD) - algebraMap K (LaurentShiftAlg K) lam := by noncomm_ring
      _ = 2 * (opD * laurentEmbed g) - algebraMap K (LaurentShiftAlg K) lam := by rw [hd_g]
      _ = _ := by noncomm_ring
  · rintro ⟨R_H, hRH⟩
    let lam : K := -evZero R_H
    have hvan : evZero (R_H - LaurentPolynomial.C (evZero R_H)) = 0 := by simp
    obtain ⟨g₀, hg₀⟩ := (evZero_eq_zero_iff _).mp hvan
    let g : K[T;T⁻¹] := (1 / 2 : K) • g₀
    have hRH_eq : R_H = 2 * laurentD * g - LaurentPolynomial.C lam := by
      have h2g : 2 * laurentD * g = laurentD * g₀ := by
        dsimp only [g]
        rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap]
        calc 2 * laurentD * (LaurentPolynomial.C (1 / 2) * g₀)
            = laurentD * ((LaurentPolynomial.C (1 / 2) + LaurentPolynomial.C (1 / 2)) * g₀) := by
                rw [two_mul]; ring
          _ = laurentD * g₀ := by rw [← map_add, add_halves, map_one, one_mul]
      have hlam : LaurentPolynomial.C lam = -LaurentPolynomial.C (evZero R_H) := by
        simp [lam]
      linear_combination hg₀ - h2g + hlam
    have hH : H = normalH g lam := by
      have hsub : H = recognitionRemainder H + (2 * polyX - 2 * polyX * shiftS (-1)) := by
        rw [recognitionRemainder]
        abel
      have hnH : normalH g lam =
          2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam := rfl
      rw [hsub, hRH, hRH_eq, ← hbase, hnH, map_sub, map_mul, map_mul,
        map_ofNat (f := laurentEmbed), laurentEmbed_C,
        ← algebraMap_laurentShiftAlg, ← hd]
      have hd_g : (opD : LaurentShiftAlg K) * laurentEmbed g = laurentEmbed g * opD := by
        rw [hd, ← map_mul, ← map_mul, mul_comm]
      calc (2 * opD * laurentEmbed g - algebraMap K (LaurentShiftAlg K) lam) + 2 * opX * opD
          = 2 * opX * opD + 2 * (opD * laurentEmbed g) -
              algebraMap K (LaurentShiftAlg K) lam := by noncomm_ring
        _ = 2 * opX * opD + 2 * (laurentEmbed g * opD) -
              algebraMap K (LaurentShiftAlg K) lam := by rw [hd_g]
        _ = _ := by noncomm_ring
    refine ⟨normalE g lam, ?_⟩
    rw [isSl2Triple_fixedLowering_iff]
    refine ⟨(g, lam), ⟨hH, rfl⟩, fun p' ⟨h1, _⟩ ↦ ?_⟩
    obtain ⟨hg_eq, hlam_eq⟩ := normalH_injective (hH.symm.trans h1)
    exact Prod.ext hg_eq.symm hlam_eq.symm

/-- Explicit parameter reconstruction formulas $\lambda = -R_H(1)$ and
$2(S - 1) g(S) = R_H(S) - R_H(1)$ from $R_H$ (`eq:recognition`). -/
theorem recognition_reconstruction {H : LaurentShiftAlg K} {R_H : K[T;T⁻¹]}
    (hRH : recognitionRemainder H = laurentEmbed R_H) :
    ∃! g : K[T;T⁻¹],
      2 * laurentD * g = R_H - LaurentPolynomial.C (evZero R_H) ∧
      H = normalH g (-evZero R_H) ∧
      IsSl2Triple H (normalE g (-evZero R_H)) (opF : LaurentShiftAlg K) := by
  obtain ⟨E, htriple⟩ := (recognition_iff H).mpr ⟨R_H, hRH⟩
  obtain ⟨⟨g, lam⟩, ⟨hH, rfl⟩, _⟩ := (isSl2Triple_fixedLowering_iff H E).mp htriple
  have hbase : 2 * (opX : LaurentShiftAlg K) * opD = 2 * polyX - 2 * polyX * shiftS (-1) := by
    have hXD : (opX : LaurentShiftAlg K) * opD = polyX - polyX * shiftS (-1) := by
      calc (polyX * shiftS (-1)) * (shiftS 1 - 1)
          = polyX * (shiftS (-1) * shiftS 1) - polyX * shiftS (-1) := by noncomm_ring
        _ = polyX - polyX * shiftS (-1) := by simp
    calc 2 * (opX : LaurentShiftAlg K) * opD
        = 2 * ((opX : LaurentShiftAlg K) * opD) := mul_assoc _ _ _
      _ = 2 * (polyX - polyX * shiftS (-1)) := by rw [hXD]
      _ = 2 * polyX - 2 * polyX * shiftS (-1) := by noncomm_ring
  have hd : (opD : LaurentShiftAlg K) = laurentEmbed laurentD := by
    rw [laurentD_def, map_sub, laurentEmbed_T, map_one]
    rfl
  have hRH_eq : R_H = 2 * laurentD * g - LaurentPolynomial.C lam := by
    apply laurentEmbed_injective
    rw [← hRH, recognitionRemainder, hH]
    have hnH : normalH g lam =
        2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam := rfl
    rw [hnH, ← hbase, map_sub, map_mul, map_mul, map_ofNat (f := laurentEmbed),
      laurentEmbed_C, ← algebraMap_laurentShiftAlg, ← hd]
    have hd_g : (opD : LaurentShiftAlg K) * laurentEmbed g = laurentEmbed g * opD := by
      rw [hd, ← map_mul, ← map_mul, mul_comm]
    calc 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam - 2 * opX * opD
        = 2 * (laurentEmbed g * opD) - algebraMap K (LaurentShiftAlg K) lam := by noncomm_ring
      _ = 2 * (opD * laurentEmbed g) - algebraMap K (LaurentShiftAlg K) lam := by rw [hd_g]
      _ = _ := by noncomm_ring
  have hlam : lam = -evZero R_H := by
    have hev := congrArg evZero hRH_eq
    simp only [map_sub, map_mul, evZero_laurentD, mul_zero, zero_mul, zero_sub, evZero_C] at hev
    rw [hev, neg_neg]
  subst hlam
  have h2g : 2 * laurentD * g = R_H - LaurentPolynomial.C (evZero R_H) := by
    rw [map_neg] at hRH_eq
    linear_combination -hRH_eq
  refine ⟨g, ⟨h2g, hH, htriple⟩, fun g' ⟨_, hH', _⟩ ↦ ?_⟩
  exact (normalH_injective (hH'.symm.trans hH)).1

end StencilLayersAndRecognition

end Papers.arxiv_2608_09962
