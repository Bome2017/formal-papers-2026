module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Sao, "Fast Evaluation of Truncated
   Neumann Series by Low-Product Radix Kernels", arXiv:2602.11843v1,
   https://arxiv.org/abs/2602.11843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11843.Background
public import Papers.arxiv_2602_11843.Defs
public import Papers.arxiv_2602_11843.GeneralFramework

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Approximate Radix-15 Circuit Structure and Non-Uniqueness

Formalizes Section 4.1 (`src/radix15.tex:32-49`, Equations `(3)`–`(4)`) and Remark 4.1
(`src/radix15.tex:79-90`, `rem:nonunique`) of Piyush Sao, *Fast Evaluation of Truncated Neumann
Series by Low-Product Radix Kernels* (`arXiv:2602.11843v1`), under standard Lean axioms.

## Main declarations

- `Radix15Params`, `Radix15Params.toCircuit`, `Radix15Params.evalPoly`: the 28-parameter,
  4-product radix-15 circuit family of Equations `(3)`–`(4)` (`eq:factors`, `eq:radix15kernel`).
- `Radix15Params.hasMulCost`, `Radix15Params.natDegree_le`, `Radix15Params.evalCoeffs`,
  `Radix15Params.evalPoly_eq_polyOfCoeffs`, `Radix15Params.evalPoly_coeff`: multiplication cost
  (4 products), degree bound ($\le 16$), and exact computable coefficient extraction.
- `radix15Params_scale_evalPoly`, `exists_distinct_approxRadixKernel_with_lead`: Remark 4.1
  (`rem:nonunique`) on circuit rescaling and spillover non-uniqueness.
-/

public section

namespace Papers.arxiv_2602_11843

open scoped Polynomial
open Polynomial Finset

/-! ### 28-Parameter, 4-Product Radix-15 Circuit Family (Section 4.1) -/

/-- The 28 free parameters of the 4-product radix-15 circuit ansatz in Section 4.1
(`src/radix15.tex:32-49`, Equations `(3)`–`(4)`):
- $P_1 = B^2$, $\mathcal{B}_1 = \{I, B, P_1\}$;
- $P_2 = L_2 R_2$ over $\mathcal{B}_1$ ($3 + 3 = 6$ parameters);
- $P_3 = L_3 R_3$ over $\mathcal{B}_2 = \mathcal{B}_1 \cup \{P_2\}$ ($4 + 4 = 8$ parameters);
- $P_4 = L_4 R_4$ over $\mathcal{B}_3 = \mathcal{B}_2 \cup \{P_3\}$ ($5 + 5 = 10$ parameters);
- $\widetilde{T}_{15}(B) = I + \gamma_1 B + \gamma_2 P_1 + \gamma_3 P_2 + \gamma_4 P_3 + P_4$
  ($4$ parameters). -/
structure Radix15Params (R : Type*) where
  /-- Left factor weights for $P_2 = L_2 R_2$ over $\{I, B, P_1\}$. -/
  l2 : Fin 3 → R
  /-- Right factor weights for $P_2 = L_2 R_2$ over $\{I, B, P_1\}$. -/
  r2 : Fin 3 → R
  /-- Left factor weights for $P_3 = L_3 R_3$ over $\{I, B, P_1, P_2\}$. -/
  l3 : Fin 4 → R
  /-- Right factor weights for $P_3 = L_3 R_3$ over $\{I, B, P_1, P_2\}$. -/
  r3 : Fin 4 → R
  /-- Left factor weights for $P_4 = L_4 R_4$ over $\{I, B, P_1, P_2, P_3\}$. -/
  l4 : Fin 5 → R
  /-- Right factor weights for $P_4 = L_4 R_4$ over $\{I, B, P_1, P_2, P_3\}$. -/
  r4 : Fin 5 → R
  /-- Output linear-combination weights $(\gamma_1, \gamma_2, \gamma_3, \gamma_4)$ on
  $(B, P_1, P_2, P_3)$. -/
  γ : Fin 4 → R

/-- Build the 4-product `PolyEvalCircuit R 4` specified by `Radix15Params R`. -/
def Radix15Params.toCircuit {R : Type*} [CommRing R] (p : Radix15Params R) :
    PolyEvalCircuit R 4 where
  chain :=
    let c1 : MulChain R 1 := MulChain.mul MulChain.base ![0, 1] ![0, 1]
    let c2 : MulChain R 2 := MulChain.mul c1 p.l2 p.r2
    let c3 : MulChain R 3 := MulChain.mul c2 p.l3 p.r3
    MulChain.mul c3 p.l4 p.r4
  out := ![1, p.γ 0, p.γ 1, p.γ 2, p.γ 3, 1]

/-- The polynomial $\widetilde{T}_{15}(X) \in R[X]$ computed by a 4-product radix-15 circuit. -/
noncomputable def Radix15Params.evalPoly {R : Type*} [CommRing R] (p : Radix15Params R) : R[X] :=
  evalCircuit p.toCircuit

/-- Unfolding lemma for `Radix15Params.evalPoly`. -/
theorem Radix15Params.evalPoly_def {R : Type*} [CommRing R] (p : Radix15Params R) :
    p.evalPoly = evalCircuit p.toCircuit := by rfl

/-- Every instance of the 28-parameter radix-15 ansatz uses at most 4 non-scalar products. -/
theorem Radix15Params.hasMulCost {R : Type*} [CommRing R] (p : Radix15Params R) :
    HasMulCost 4 p.evalPoly :=
  (hasMulCost_iff 4 p.evalPoly).mpr ⟨p.toCircuit, rfl⟩

/-- Every polynomial produced by the 4-product radix-15 ansatz has degree at most $16$. -/
theorem Radix15Params.natDegree_le {R : Type*} [CommRing R] (p : Radix15Params R) :
    p.evalPoly.natDegree ≤ 16 := by
  simpa [Radix15Params.evalPoly] using evalCircuit_natDegree_le p.toCircuit

/-! ### Exact Computable Coefficient Evaluator for the 4-Product Circuit -/

/-- Truncated Cauchy convolution of two degree-$\le 16$ coefficient vectors. -/
def radix15Conv17 {R : Type*} [CommRing R] (a b : Fin 17 → R) : Fin 17 → R :=
  fun k => ∑ i : Fin 17, if h : (i : ℕ) ≤ (k : ℕ) then
    a i * b ⟨(k : ℕ) - (i : ℕ), by omega⟩ else 0

/-- Coefficient vector of $1$ in degree $\le 16$. -/
def radix15BasisI17 {R : Type*} [CommRing R] : Fin 17 → R :=
  fun k => if k.val = 0 then 1 else 0

/-- Coefficient vector of $X$ in degree $\le 16$. -/
def radix15BasisB17 {R : Type*} [CommRing R] : Fin 17 → R :=
  fun k => if k.val = 1 then 1 else 0

/-- Coefficient vector of $X^2$ in degree $\le 16$. -/
def radix15BasisP117 {R : Type*} [CommRing R] : Fin 17 → R :=
  fun k => if k.val = 2 then 1 else 0

/-- Unfolding lemma for `radix15Conv17`. -/
theorem radix15Conv17_apply {R : Type*} [CommRing R] (a b : Fin 17 → R) (k : Fin 17) :
    radix15Conv17 a b k =
      ∑ i : Fin 17, if h : (i : ℕ) ≤ (k : ℕ) then
        a i * b ⟨(k : ℕ) - (i : ℕ), by omega⟩ else 0 := by rfl

/-- Unfolding lemma for `radix15BasisI17`. -/
theorem radix15BasisI17_apply {R : Type*} [CommRing R] (k : Fin 17) :
    radix15BasisI17 (R := R) k = if k.val = 0 then 1 else 0 := by rfl

/-- Unfolding lemma for `radix15BasisB17`. -/
theorem radix15BasisB17_apply {R : Type*} [CommRing R] (k : Fin 17) :
    radix15BasisB17 (R := R) k = if k.val = 1 then 1 else 0 := by rfl

/-- Unfolding lemma for `radix15BasisP117`. -/
theorem radix15BasisP117_apply {R : Type*} [CommRing R] (k : Fin 17) :
    radix15BasisP117 (R := R) k = if k.val = 2 then 1 else 0 := by rfl

/-- Exact computable coefficient vector of `p.evalPoly` on degrees $0, \dots, 16$. -/
def Radix15Params.evalCoeffs {R : Type*} [CommRing R] (p : Radix15Params R) : Fin 17 → R :=
  let vI : Fin 17 → R := radix15BasisI17
  let vB : Fin 17 → R := radix15BasisB17
  let vP1 : Fin 17 → R := radix15BasisP117
  let vL2 := fun k => p.l2 0 * vI k + p.l2 1 * vB k + p.l2 2 * vP1 k
  let vR2 := fun k => p.r2 0 * vI k + p.r2 1 * vB k + p.r2 2 * vP1 k
  let vP2 := radix15Conv17 vL2 vR2
  let vL3 := fun k => p.l3 0 * vI k + p.l3 1 * vB k + p.l3 2 * vP1 k + p.l3 3 * vP2 k
  let vR3 := fun k => p.r3 0 * vI k + p.r3 1 * vB k + p.r3 2 * vP1 k + p.r3 3 * vP2 k
  let vP3 := radix15Conv17 vL3 vR3
  let vL4 := fun k =>
    p.l4 0 * vI k + p.l4 1 * vB k + p.l4 2 * vP1 k + p.l4 3 * vP2 k + p.l4 4 * vP3 k
  let vR4 := fun k =>
    p.r4 0 * vI k + p.r4 1 * vB k + p.r4 2 * vP1 k + p.r4 3 * vP2 k + p.r4 4 * vP3 k
  let vP4 := radix15Conv17 vL4 vR4
  fun k => vI k + p.γ 0 * vB k + p.γ 1 * vP1 k + p.γ 2 * vP2 k + p.γ 3 * vP3 k + vP4 k

/-- Unfolding lemma for `Radix15Params.evalCoeffs`. -/
theorem Radix15Params.evalCoeffs_def {R : Type*} [CommRing R] (p : Radix15Params R) :
    p.evalCoeffs =
      let vI : Fin 17 → R := radix15BasisI17
      let vB : Fin 17 → R := radix15BasisB17
      let vP1 : Fin 17 → R := radix15BasisP117
      let vL2 := fun k => p.l2 0 * vI k + p.l2 1 * vB k + p.l2 2 * vP1 k
      let vR2 := fun k => p.r2 0 * vI k + p.r2 1 * vB k + p.r2 2 * vP1 k
      let vP2 := radix15Conv17 vL2 vR2
      let vL3 := fun k => p.l3 0 * vI k + p.l3 1 * vB k + p.l3 2 * vP1 k + p.l3 3 * vP2 k
      let vR3 := fun k => p.r3 0 * vI k + p.r3 1 * vB k + p.r3 2 * vP1 k + p.r3 3 * vP2 k
      let vP3 := radix15Conv17 vL3 vR3
      let vL4 := fun k =>
        p.l4 0 * vI k + p.l4 1 * vB k + p.l4 2 * vP1 k + p.l4 3 * vP2 k + p.l4 4 * vP3 k
      let vR4 := fun k =>
        p.r4 0 * vI k + p.r4 1 * vB k + p.r4 2 * vP1 k + p.r4 3 * vP2 k + p.r4 4 * vP3 k
      let vP4 := radix15Conv17 vL4 vR4
      fun k => vI k + p.γ 0 * vB k + p.γ 1 * vP1 k + p.γ 2 * vP2 k + p.γ 3 * vP3 k + vP4 k := by
  rfl

private noncomputable def polyOfVec17 {R : Type*} [CommRing R] (a : Fin 17 → R) : R[X] :=
  ∑ j : Fin 17, C (a j) * X ^ (j : ℕ)

private lemma polyOfVec17_coeff {R : Type*} [CommRing R] (a : Fin 17 → R) (j : ℕ) :
    (polyOfVec17 a).coeff j = if h : j < 17 then a ⟨j, h⟩ else 0 := by
  rw [polyOfVec17, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
  by_cases hj : j < 17
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have hne : j ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : j ≠ (b : ℕ) := by omega
    simp [hne]

private lemma polyOfVec17_add {R : Type*} [CommRing R] (a b : Fin 17 → R) :
    polyOfVec17 a + polyOfVec17 b = polyOfVec17 (fun k => a k + b k) := by
  ext j
  rw [coeff_add, polyOfVec17_coeff, polyOfVec17_coeff, polyOfVec17_coeff]
  split_ifs <;> simp

private lemma polyOfVec17_C_mul {R : Type*} [CommRing R] (c : R) (a : Fin 17 → R) :
    C c * polyOfVec17 a = polyOfVec17 (fun k => c * a k) := by
  ext j
  rw [coeff_C_mul, polyOfVec17_coeff, polyOfVec17_coeff]
  split_ifs <;> simp

private lemma polyOfVec17_mul_of_support {R : Type*} [CommRing R]
    {a b : Fin 17 → R} {da db : ℕ} (hd : da + db < 17)
    (ha : ∀ i : Fin 17, da < (i : ℕ) → a i = 0)
    (hb : ∀ i : Fin 17, db < (i : ℕ) → b i = 0) :
    polyOfVec17 a * polyOfVec17 b = polyOfVec17 (radix15Conv17 a b) := by
  ext k
  rw [Polynomial.coeff_mul, polyOfVec17_coeff]
  by_cases hk : k < 17
  · simp only [hk, ↓reduceDIte, radix15Conv17]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (polyOfVec17 a).coeff i * (polyOfVec17 b).coeff j) k]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (polyOfVec17 a).coeff i *
      (polyOfVec17 b).coeff (k - i)) (k + 1)]
    have hsum1 :
        ∑ x : Fin (k + 1), (polyOfVec17 a).coeff x * (polyOfVec17 b).coeff (k - x) =
        ∑ x : Fin (k + 1), a ⟨x, by omega⟩ * b ⟨k - x, by omega⟩ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx1 : (x : ℕ) < 17 := by omega
      have hx2 : k - (x : ℕ) < 17 := by omega
      simp only [polyOfVec17_coeff, hx1, hx2, ↓reduceDIte]
    rw [hsum1]
    symm
    have hsplit :
        (∑ i : Fin 17, if h : (i : ℕ) ≤ k then a i * b ⟨k - (i : ℕ), by omega⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 17 => (i : ℕ) ≤ k),
          a i * b ⟨k - (i : ℕ), by omega⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin 17) hi => ⟨(i : ℕ), by
      have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro x _
      have hxle : (x : ℕ) ≤ k := by omega
      refine ⟨⟨(x : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxle⟩, ?_⟩
      exact Fin.ext rfl
    · intro i _
      rfl
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    rw [polyOfVec17_coeff, polyOfVec17_coeff]
    by_cases h1 : x.1 < 17
    · by_cases h2 : x.2 < 17
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hda : da < x.1
        · rw [ha ⟨x.1, h1⟩ hda, zero_mul]
        · have hdb : db < x.2 := by omega
          rw [hb ⟨x.2, h2⟩ hdb, mul_zero]
      · simp only [h2, ↓reduceDIte, mul_zero]
    · simp only [h1, ↓reduceDIte, zero_mul]

private lemma conv17_eq_zero_of_gt {R : Type*} [CommRing R]
    {a b : Fin 17 → R} {da db : ℕ}
    (ha : ∀ i : Fin 17, da < (i : ℕ) → a i = 0)
    (hb : ∀ i : Fin 17, db < (i : ℕ) → b i = 0)
    {k : Fin 17} (hk : da + db < (k : ℕ)) :
    radix15Conv17 a b k = 0 := by
  rw [radix15Conv17]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · by_cases hda : da < (i : ℕ)
    · rw [ha i hda, zero_mul]
    · have hdb : db < (k : ℕ) - (i : ℕ) := by omega
      rw [hb ⟨(k : ℕ) - (i : ℕ), by omega⟩ hdb, mul_zero]
  · rfl

private lemma polyOfVec17_basisI {R : Type*} [CommRing R] :
    polyOfVec17 (radix15BasisI17 (R := R)) = 1 := by
  ext j
  rw [polyOfVec17_coeff, coeff_one]
  by_cases hj : j < 17
  · simp [hj, radix15BasisI17]
  · simp only [hj, ↓reduceDIte]
    have hne : j ≠ 0 := by omega
    simp [hne]

private lemma polyOfVec17_basisB {R : Type*} [CommRing R] :
    polyOfVec17 (radix15BasisB17 (R := R)) = X := by
  ext j
  rw [polyOfVec17_coeff, coeff_X]
  by_cases hj : j < 17
  · simp [hj, radix15BasisB17, eq_comm]
  · simp only [hj, ↓reduceDIte]
    have hne : 1 ≠ j := by omega
    simp [hne]

private lemma polyOfVec17_basisP1 {R : Type*} [CommRing R] :
    polyOfVec17 (radix15BasisP117 (R := R)) = X ^ 2 := by
  ext j
  rw [polyOfVec17_coeff, coeff_X_pow]
  by_cases hj : j < 17
  · simp [hj, radix15BasisP117]
  · simp only [hj, ↓reduceDIte]
    have hne : j ≠ 2 := by omega
    simp [hne]

/-- Exact bridge theorem: for any parameter vector `p : Radix15Params R`, `p.evalPoly` equals
the polynomial assembled from `p.evalCoeffs`, so every coefficient of `p.evalPoly` agrees
exactly with `p.evalCoeffs` on degrees $0, \dots, 16$ and vanishes for degree $\ge 17$. -/
theorem Radix15Params.evalPoly_eq_polyOfCoeffs {R : Type*} [CommRing R] (p : Radix15Params R) :
    p.evalPoly = ∑ j : Fin 17, C (p.evalCoeffs j) * X ^ (j : ℕ) := by
  change evalCircuit p.toCircuit = polyOfVec17 p.evalCoeffs
  set vI : Fin 17 → R := radix15BasisI17
  set vB : Fin 17 → R := radix15BasisB17
  set vP1 : Fin 17 → R := radix15BasisP117
  set vL2 : Fin 17 → R := fun k => p.l2 0 * vI k + p.l2 1 * vB k + p.l2 2 * vP1 k
  set vR2 : Fin 17 → R := fun k => p.r2 0 * vI k + p.r2 1 * vB k + p.r2 2 * vP1 k
  set vP2 : Fin 17 → R := radix15Conv17 vL2 vR2
  set vL3 : Fin 17 → R := fun k =>
    p.l3 0 * vI k + p.l3 1 * vB k + p.l3 2 * vP1 k + p.l3 3 * vP2 k
  set vR3 : Fin 17 → R := fun k =>
    p.r3 0 * vI k + p.r3 1 * vB k + p.r3 2 * vP1 k + p.r3 3 * vP2 k
  set vP3 : Fin 17 → R := radix15Conv17 vL3 vR3
  set vL4 : Fin 17 → R := fun k =>
    p.l4 0 * vI k + p.l4 1 * vB k + p.l4 2 * vP1 k + p.l4 3 * vP2 k + p.l4 4 * vP3 k
  set vR4 : Fin 17 → R := fun k =>
    p.r4 0 * vI k + p.r4 1 * vB k + p.r4 2 * vP1 k + p.r4 3 * vP2 k + p.r4 4 * vP3 k
  set vP4 : Fin 17 → R := radix15Conv17 vL4 vR4
  have hI_sup : ∀ i : Fin 17, 2 < (i : ℕ) → vI i = 0 := fun i hi => by
    simp [vI, radix15BasisI17]; omega
  have hB_sup : ∀ i : Fin 17, 2 < (i : ℕ) → vB i = 0 := fun i hi => by
    simp [vB, radix15BasisB17]; omega
  have hP1_sup : ∀ i : Fin 17, 2 < (i : ℕ) → vP1 i = 0 := fun i hi => by
    simp [vP1, radix15BasisP117]; omega
  have hL2_sup : ∀ i : Fin 17, 2 < (i : ℕ) → vL2 i = 0 := fun i hi => by
    simp [vL2, hI_sup i hi, hB_sup i hi, hP1_sup i hi]
  have hR2_sup : ∀ i : Fin 17, 2 < (i : ℕ) → vR2 i = 0 := fun i hi => by
    simp [vR2, hI_sup i hi, hB_sup i hi, hP1_sup i hi]
  have hP2_sup : ∀ i : Fin 17, 4 < (i : ℕ) → vP2 i = 0 := fun i hi =>
    conv17_eq_zero_of_gt hL2_sup hR2_sup (by omega)
  have hL3_sup : ∀ i : Fin 17, 4 < (i : ℕ) → vL3 i = 0 := fun i hi => by
    simp [vL3, hI_sup i (by omega), hB_sup i (by omega), hP1_sup i (by omega), hP2_sup i hi]
  have hR3_sup : ∀ i : Fin 17, 4 < (i : ℕ) → vR3 i = 0 := fun i hi => by
    simp [vR3, hI_sup i (by omega), hB_sup i (by omega), hP1_sup i (by omega), hP2_sup i hi]
  have hP3_sup : ∀ i : Fin 17, 8 < (i : ℕ) → vP3 i = 0 := fun i hi =>
    conv17_eq_zero_of_gt hL3_sup hR3_sup (by omega)
  have hL4_sup : ∀ i : Fin 17, 8 < (i : ℕ) → vL4 i = 0 := fun i hi => by
    simp [vL4, hI_sup i (by omega), hB_sup i (by omega), hP1_sup i (by omega),
      hP2_sup i (by omega), hP3_sup i hi]
  have hR4_sup : ∀ i : Fin 17, 8 < (i : ℕ) → vR4 i = 0 := fun i hi => by
    simp [vR4, hI_sup i (by omega), hB_sup i (by omega), hP1_sup i (by omega),
      hP2_sup i (by omega), hP3_sup i hi]
  have hP2_poly : polyOfVec17 vL2 * polyOfVec17 vR2 = polyOfVec17 vP2 :=
    polyOfVec17_mul_of_support (da := 2) (db := 2) (by omega) hL2_sup hR2_sup
  have hP3_poly : polyOfVec17 vL3 * polyOfVec17 vR3 = polyOfVec17 vP3 :=
    polyOfVec17_mul_of_support (da := 4) (db := 4) (by omega) hL3_sup hR3_sup
  have hP4_poly : polyOfVec17 vL4 * polyOfVec17 vR4 = polyOfVec17 vP4 :=
    polyOfVec17_mul_of_support (da := 8) (db := 8) (by omega) hL4_sup hR4_sup
  have hI_p : (1 : R[X]) = polyOfVec17 vI := polyOfVec17_basisI.symm
  have hB_p : (X : R[X]) = polyOfVec17 vB := polyOfVec17_basisB.symm
  have hP1_p : (X : R[X]) ^ 2 = polyOfVec17 vP1 := polyOfVec17_basisP1.symm
  have hL2_eq : C (p.l2 0) * 1 + C (p.l2 1) * X + C (p.l2 2) * X ^ 2 = polyOfVec17 vL2 := by
    rw [hP1_p, hB_p, hI_p,
      polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_add, polyOfVec17_add]
  have hR2_eq : C (p.r2 0) * 1 + C (p.r2 1) * X + C (p.r2 2) * X ^ 2 = polyOfVec17 vR2 := by
    rw [hP1_p, hB_p, hI_p,
      polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_add, polyOfVec17_add]
  have hL3_eq :
      C (p.l3 0) * 1 + C (p.l3 1) * X + C (p.l3 2) * X ^ 2 + C (p.l3 3) * polyOfVec17 vP2 =
        polyOfVec17 vL3 := by
    rw [hP1_p, hB_p, hI_p,
      polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul,
      polyOfVec17_add, polyOfVec17_add, polyOfVec17_add]
  have hR3_eq :
      C (p.r3 0) * 1 + C (p.r3 1) * X + C (p.r3 2) * X ^ 2 + C (p.r3 3) * polyOfVec17 vP2 =
        polyOfVec17 vR3 := by
    rw [hP1_p, hB_p, hI_p,
      polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul,
      polyOfVec17_add, polyOfVec17_add, polyOfVec17_add]
  have hL4_eq :
      C (p.l4 0) * 1 + C (p.l4 1) * X + C (p.l4 2) * X ^ 2 + C (p.l4 3) * polyOfVec17 vP2 +
        C (p.l4 4) * polyOfVec17 vP3 = polyOfVec17 vL4 := by
    rw [hP1_p, hB_p, hI_p,
      polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul,
      polyOfVec17_C_mul, polyOfVec17_add, polyOfVec17_add, polyOfVec17_add, polyOfVec17_add]
  have hR4_eq :
      C (p.r4 0) * 1 + C (p.r4 1) * X + C (p.r4 2) * X ^ 2 + C (p.r4 3) * polyOfVec17 vP2 +
        C (p.r4 4) * polyOfVec17 vP3 = polyOfVec17 vR4 := by
    rw [hP1_p, hB_p, hI_p,
      polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul,
      polyOfVec17_C_mul, polyOfVec17_add, polyOfVec17_add, polyOfVec17_add, polyOfVec17_add]
  have hOut_eq :
      1 + C (p.γ 0) * X + C (p.γ 1) * X ^ 2 + C (p.γ 2) * polyOfVec17 vP2 +
        C (p.γ 3) * polyOfVec17 vP3 + polyOfVec17 vP4 = polyOfVec17 p.evalCoeffs := by
    rw [hP1_p, hB_p, hI_p,
      polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul, polyOfVec17_C_mul,
      polyOfVec17_add, polyOfVec17_add, polyOfVec17_add, polyOfVec17_add, polyOfVec17_add]
    rfl
  let c1 : MulChain R 1 := MulChain.mul MulChain.base ![0, 1] ![0, 1]
  let c2 : MulChain R 2 := MulChain.mul c1 p.l2 p.r2
  let c3 : MulChain R 3 := MulChain.mul c2 p.l3 p.r3
  let c4 : MulChain R 4 := MulChain.mul c3 p.l4 p.r4
  have hc1 : evalChain c1 = ![1, X, X ^ 2] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [evalChain_mul, Fin.snoc_last, evalChain_base]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, map_zero, zero_mul, zero_add, add_zero, map_one, one_mul]
      exact (sq X).symm
    · rw [evalChain_mul, Fin.snoc_castSucc, evalChain_base]
      fin_cases j <;> rfl
  have hc2 : evalChain c2 = ![1, X, X ^ 2, polyOfVec17 vP2] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [evalChain_mul, Fin.snoc_last, hc1]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      rw [← add_assoc, ← add_assoc]
      exact (congrArg₂ (· * ·) hL2_eq hR2_eq).trans hP2_poly
    · rw [evalChain_mul, Fin.snoc_castSucc, hc1]
      fin_cases j <;> rfl
  have hc3 : evalChain c3 = ![1, X, X ^ 2, polyOfVec17 vP2, polyOfVec17 vP3] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [evalChain_mul, Fin.snoc_last, hc2]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
      exact (congrArg₂ (· * ·) hL3_eq hR3_eq).trans hP3_poly
    · rw [evalChain_mul, Fin.snoc_castSucc, hc2]
      fin_cases j <;> rfl
  have hc4 : evalChain c4 = ![1, X, X ^ 2, polyOfVec17 vP2, polyOfVec17 vP3, polyOfVec17 vP4] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [evalChain_mul, Fin.snoc_last, hc3]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
      exact (congrArg₂ (· * ·) hL4_eq hR4_eq).trans hP4_poly
    · rw [evalChain_mul, Fin.snoc_castSucc, hc3]
      fin_cases j <;> rfl
  rw [evalCircuit_def]
  change ∑ i, C (p.toCircuit.out i) * evalChain c4 i = polyOfVec17 p.evalCoeffs
  rw [hc4]
  simp only [Radix15Params.toCircuit, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, map_one, one_mul]
  rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
  exact hOut_eq

/-- Coefficient extraction for `Radix15Params.evalPoly`. -/
theorem Radix15Params.evalPoly_coeff {R : Type*} [CommRing R] (p : Radix15Params R) (j : ℕ) :
    p.evalPoly.coeff j = if h : j < 17 then p.evalCoeffs ⟨j, h⟩ else 0 := by
  rw [p.evalPoly_eq_polyOfCoeffs]
  exact polyOfVec17_coeff p.evalCoeffs j

/-! ### Remark 4.1: Non-Uniqueness of Circuits and Spillover Structure -/

private lemma radix15Conv17_scale {R : Type*} [CommRing R] (c d : R) (a b : Fin 17 → R)
    (k : Fin 17) :
    radix15Conv17 (fun i => c * a i) (fun i => d * b i) k = (c * d) * radix15Conv17 a b k := by
  simp only [radix15Conv17, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · ring
  · simp

/-- Rescaling the final factor pair $(L_4, R_4) \mapsto (t L_4, t^{-1} R_4)$ for any unit
$t \in R^\times$ preserves the evaluated polynomial while changing the parameter vector
(Remark 4.1, `rem:nonunique`). -/
theorem radix15Params_scale_evalPoly {R : Type*} [CommRing R] (p : Radix15Params R) (t : Rˣ) :
    ({ p with
        l4 := fun i => (t : R) * p.l4 i
        r4 := fun i => ((t⁻¹ : Rˣ) : R) * p.r4 i } : Radix15Params R).evalPoly = p.evalPoly := by
  ext j
  rw [Radix15Params.evalPoly_coeff, Radix15Params.evalPoly_coeff]
  split_ifs with hj
  · set vP2 : Fin 17 → R :=
      radix15Conv17
        (fun k =>
          p.l2 0 * radix15BasisI17 k + p.l2 1 * radix15BasisB17 k + p.l2 2 * radix15BasisP117 k)
        (fun k =>
          p.r2 0 * radix15BasisI17 k + p.r2 1 * radix15BasisB17 k + p.r2 2 * radix15BasisP117 k)
    set vP3 : Fin 17 → R :=
      radix15Conv17
        (fun k =>
          p.l3 0 * radix15BasisI17 k + p.l3 1 * radix15BasisB17 k + p.l3 2 * radix15BasisP117 k +
            p.l3 3 * vP2 k)
        (fun k =>
          p.r3 0 * radix15BasisI17 k + p.r3 1 * radix15BasisB17 k + p.r3 2 * radix15BasisP117 k +
            p.r3 3 * vP2 k)
    dsimp only [Radix15Params.evalCoeffs]
    have hL :
        (fun k =>
          (t : R) * p.l4 0 * radix15BasisI17 k + (t : R) * p.l4 1 * radix15BasisB17 k +
            (t : R) * p.l4 2 * radix15BasisP117 k +
            (t : R) * p.l4 3 * vP2 k + (t : R) * p.l4 4 * vP3 k) =
        fun k => (t : R) *
          (p.l4 0 * radix15BasisI17 k + p.l4 1 * radix15BasisB17 k + p.l4 2 * radix15BasisP117 k +
            p.l4 3 * vP2 k + p.l4 4 * vP3 k) := by
      funext k; ring
    have hR :
        (fun k =>
          ((t⁻¹ : Rˣ) : R) * p.r4 0 * radix15BasisI17 k +
            ((t⁻¹ : Rˣ) : R) * p.r4 1 * radix15BasisB17 k +
            ((t⁻¹ : Rˣ) : R) * p.r4 2 * radix15BasisP117 k +
            ((t⁻¹ : Rˣ) : R) * p.r4 3 * vP2 k + ((t⁻¹ : Rˣ) : R) * p.r4 4 * vP3 k) =
        fun k => ((t⁻¹ : Rˣ) : R) *
          (p.r4 0 * radix15BasisI17 k + p.r4 1 * radix15BasisB17 k + p.r4 2 * radix15BasisP117 k +
            p.r4 3 * vP2 k + p.r4 4 * vP3 k) := by
      funext k; ring
    change _ + radix15Conv17
      (fun k =>
        (t : R) * p.l4 0 * radix15BasisI17 k + (t : R) * p.l4 1 * radix15BasisB17 k +
          (t : R) * p.l4 2 * radix15BasisP117 k +
          (t : R) * p.l4 3 * vP2 k + (t : R) * p.l4 4 * vP3 k)
      (fun k =>
        ((t⁻¹ : Rˣ) : R) * p.r4 0 * radix15BasisI17 k +
          ((t⁻¹ : Rˣ) : R) * p.r4 1 * radix15BasisB17 k +
          ((t⁻¹ : Rˣ) : R) * p.r4 2 * radix15BasisP117 k +
          ((t⁻¹ : Rˣ) : R) * p.r4 3 * vP2 k + ((t⁻¹ : Rˣ) : R) * p.r4 4 * vP3 k)
      ⟨j, hj⟩ = _
    rw [hL, hR, radix15Conv17_scale, Units.mul_inv, one_mul]
  · rfl

/-- Remark 4.1 (`rem:nonunique`, `src/radix15.tex:79-90`): for every radix $m \ge 1$ and every
choice of leading error coefficient $c \in R$, the polynomial $T_m(X) + (1 - c) X^m$ is an
approximate radix-$m$ kernel with leading error-map coefficient $(E(X))_m = c$; distinct $c$
yield distinct kernels to all of which the Section 5 framework applies. -/
theorem exists_distinct_approxRadixKernel_with_lead {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (c : R) :
    let f : R[X] := neumannSeries m X + C (1 - c) * X ^ m
    IsApproxRadixKernel m f ∧ (errorMap f).coeff m = c := by
  intro f
  have hf : IsApproxRadixKernel m f := by
    rw [isApproxRadixKernel_iff_coeff]
    intro j hj
    simp only [f, coeff_add, neumannSeries_X_coeff, hj, ↓reduceIte, coeff_C_mul_X_pow]
    have hne : j ≠ m := Nat.ne_of_lt hj
    simp [hne]
  refine ⟨hf, ?_⟩
  rw [errorMap_coeff_eq hm hf]
  simp only [f, coeff_add, neumannSeries_X_coeff, lt_irrefl, ↓reduceIte, zero_add,
    coeff_C_mul_X_pow, sub_sub_cancel]

end Papers.arxiv_2602_11843

end
