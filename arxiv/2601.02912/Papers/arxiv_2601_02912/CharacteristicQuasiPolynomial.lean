module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import Papers.arxiv_2601_02912.BrokenCircuit
public import Papers.arxiv_2601_02912.ModularSystems

import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Characteristic Quasi-Polynomials of Truncated Arrangements

Formalizes Section 2.2 (`\label{Sec2-2}`, lines 265--268, 277--310, 446--577) of Ying Cao and
Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements* (`arXiv:2601.02912v1`):
- Modular hyperplanes `truncHyperplaneMod`, truncated modular complements `truncComplementMod`,
  and cardinalities `truncComplementCard`.
- The lcm period `lcmPeriod` ($\rho_C$), threshold `thresholdQ0` ($q_0$), invariant-factor products
  `dJFactor` ($d_J(q)$), and weighted coefficients `tildeDJ` ($\tilde{d}_J(q)$).
- Theorem 2.3: inclusion-exclusion
  counting formula and eventual quasi-polynomiality over `ℚ` and `ℤ` of period $\rho_C$ via
  `EventuallyIsQuasiPolynomialOfPeriod`.
- Theorem 2.4: constituent polynomials `constituentPoly` ($f_a(t)$), uniqueness,
  the gcd property, and evaluation at $\gcd(q, \rho_C)$.
- Corollary 2.5 and bridges from `truncCharPoly` ($\chi(\mathcal{A}^{(B,
  \bm b)}, t)$) to the set-of-subspaces characteristic polynomial (`\label{Sec1}`, line 267) and
  `HyperplaneArrangement.charPolyAffine` via Rota's crosscut theorem.

All proofs rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02912

open Finset Matrix Polynomial

/-! ### 1. Modular Hyperplanes and Truncated Complements (`Manuscript.tex`, lines 277--310) -/

section ModularComplement

/-- The $i$-th reduced hyperplane $H_{i, q}^{(B, \bm b)} = H_{i, q} \cap V_q(B, \bm b)$ in
$(\mathbb{Z}/q\mathbb{Z})^n$. -/
def truncHyperplaneMod {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (i : Fin m) : Set (Fin n → ZMod q) :=
  {x | x ∈ modSolSet q B b ∧ ∑ k : Fin n, (A i k : ZMod q) * x k = (a i : ZMod q)}

/-- Definitional equation for `truncHyperplaneMod`. -/
theorem truncHyperplaneMod_def {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (i : Fin m) :
    truncHyperplaneMod q B b A a i =
      {x | x ∈ modSolSet q B b ∧ ∑ k : Fin n, (A i k : ZMod q) * x k = (a i : ZMod q)} := by
  rfl

/-- Pointwise membership criterion for `truncHyperplaneMod`. -/
@[simp, grind =]
theorem mem_truncHyperplaneMod_iff {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (i : Fin m)
    (x : Fin n → ZMod q) :
    x ∈ truncHyperplaneMod q B b A a i ↔
      x ∈ modSolSet q B b ∧ ∑ k : Fin n, (A i k : ZMod q) * x k = (a i : ZMod q) := by
  rfl

/-- The intersection $V_q(B, \bm b) \cap \bigcap_{j \in J} H_{j, q}^{(B, \bm b)}$ coincides with
$V_q(C_J, \bm c_J)$. -/
theorem modSolSet_inter_truncHyperplaneMod {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    (modSolSet q B b ∩ ⋂ j ∈ J, truncHyperplaneMod q B b A a j) =
      modSolSet q (truncMatrix B A J) (truncRhs b a J) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_truncHyperplaneMod_iff, mem_modSolSet_iff]
  constructor
  · rintro ⟨hB, hJ⟩
    ext i
    simp only [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, Matrix.intCastVecHom_apply, truncMatrix_apply, truncRhs_apply]
    cases h : finSumFinEquiv.symm i with
    | inl i₁ =>
      have hi₁ := congrFun hB i₁
      simpa [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, h] using hi₁
    | inr i₂ =>
      exact (hJ (J.orderEmbOfFin rfl i₂) (J.orderEmbOfFin_mem rfl i₂)).2
  · intro hsol
    have hB : Matrix.modMulVec q B x = Matrix.intCastVecHom (Fin l) q b := by
      ext i₁
      have hi := congrFun hsol (finSumFinEquiv (Sum.inl i₁))
      simpa [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct] using hi
    refine ⟨hB, fun j hj ↦ ⟨hB, ?_⟩⟩
    have hj_mem : j ∈ Set.range (J.orderEmbOfFin (rfl : J.card = J.card)) := by
      simp [Finset.range_orderEmbOfFin, hj]
    rcases hj_mem with ⟨i₂, rfl⟩
    have hi := congrFun hsol (finSumFinEquiv (Sum.inr i₂))
    simpa [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct] using hi

/-- The complement $M(\mathcal{A}_q^{(B, \bm b)}) = V_q(B, \bm b) \setminus \bigcup_{i=1}^m
H_{i, q}^{(B, \bm b)}$ in $(\mathbb{Z}/q\mathbb{Z})^n$. -/
def truncComplementMod {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) : Set (Fin n → ZMod q) :=
  {x | x ∈ modSolSet q B b ∧ ∀ i : Fin m, x ∉ truncHyperplaneMod q B b A a i}

/-- Definitional equation for `truncComplementMod`. -/
theorem truncComplementMod_def {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    truncComplementMod q B b A a =
      {x | x ∈ modSolSet q B b ∧ ∀ i : Fin m, x ∉ truncHyperplaneMod q B b A a i} := by
  rfl

/-- Pointwise membership criterion for `truncComplementMod`. -/
@[simp, grind =]
theorem mem_truncComplementMod_iff {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (x : Fin n → ZMod q) :
    x ∈ truncComplementMod q B b A a ↔
      Matrix.modMulVec q B x = Matrix.intCastVecHom (Fin l) q b ∧
        ∀ i : Fin m, ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q) := by
  rw [truncComplementMod_def]
  simp only [Set.mem_ofPred_eq, mem_modSolSet_iff, mem_truncHyperplaneMod_iff, not_and]
  exact ⟨fun ⟨hB, hA⟩ ↦ ⟨hB, fun i ↦ hA i hB⟩, fun ⟨hB, hA⟩ ↦ ⟨hB, fun i _ ↦ hA i⟩⟩

/-- When $l = 0$ (no truncation constraints), `truncComplementMod` reduces to the complement of
the affine arrangement $\mathcal{A}_q$ in $(\mathbb{Z}/q\mathbb{Z})^n$. -/
@[simp]
theorem truncComplementMod_zero_rows {m n : ℕ} (q : ℕ) (B : Matrix (Fin 0) (Fin n) ℤ)
    (b : Fin 0 → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    truncComplementMod q B b A a =
      {x | ∀ i : Fin m, ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q)} := by
  ext x
  simp [Subsingleton.elim _ (Matrix.intCastVecHom (Fin 0) q b)]

/-- Cardinality $\#M(\mathcal{A}_q^{(B, \bm b)})$ of the truncated modular complement. -/
noncomputable def truncComplementCard {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) : ℕ :=
  Nat.card (truncComplementMod q B b A a)

/-- Definitional equation for `truncComplementCard`. -/
theorem truncComplementCard_def {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    truncComplementCard q B b A a = Nat.card (truncComplementMod q B b A a) := by
  rfl

/-- `Finset.filter` cardinality form of `truncComplementCard` when `[NeZero q]`. -/
theorem truncComplementCard_eq_card_filter {l m n q : ℕ} [NeZero q]
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    truncComplementCard q B b A a =
      (Finset.univ.filter fun x : Fin n → ZMod q ↦
        Matrix.modMulVec q B x = Matrix.intCastVecHom (Fin l) q b ∧
          ∀ i : Fin m, ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q)).card := by
  classical
  let S := Finset.univ.filter fun x : Fin n → ZMod q ↦
    Matrix.modMulVec q B x = Matrix.intCastVecHom (Fin l) q b ∧
      ∀ i : Fin m, ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q)
  have heq : truncComplementMod q B b A a ≃ S :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_truncComplementMod_iff q B b A a x.1).mp x.2⟩⟩
      invFun := fun y ↦ ⟨y.1, (mem_truncComplementMod_iff q B b A a y.1).mpr
        (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [truncComplementCard_def, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

end ModularComplement

/-! ### 2. LCM Period, Threshold `q_0`, and Weighted Factors (`Manuscript.tex`, lines 446--470) -/

section Parameters

/-- The lcm period $\rho_C = \mathrm{lcm}(d_{J, r(J)} : J \subseteq [m],\, \bar r(J) = r(J))$,
equal to $1$ when no central subset has positive rank. -/
noncomputable def lcmPeriod {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsCentralSubset B b A a)).lcm
    fun J ↦ (maxInvFactor (truncMatrix B A J)).natAbs

/-- Definitional equation for `lcmPeriod`. -/
theorem lcmPeriod_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    [DecidablePred (IsCentralSubset B b A a)] :
    lcmPeriod B b A a =
      (Finset.univ.filter (IsCentralSubset B b A a)).lcm
        fun J ↦ (maxInvFactor (truncMatrix B A J)).natAbs := by
  classical
  rw [lcmPeriod, Finset.filter_congr_decidable]

/-- `lcmPeriod B b A a` is always strictly positive (`0 < ρ_C`). -/
theorem lcmPeriod_pos {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    0 < lcmPeriod B b A a := by
  classical
  rw [lcmPeriod]
  refine Nat.pos_of_ne_zero ?_
  have hne : ∀ s : Finset (Finset (Fin m)),
      s.lcm (fun J ↦ (maxInvFactor (truncMatrix B A J)).natAbs) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert J s hJ ih =>
      rw [Finset.lcm_insert]
      exact Nat.lcm_ne_zero
        (Int.natAbs_ne_zero.mpr (maxInvFactor_ne_zero (truncMatrix B A J))) ih
  exact hne _

/-- For every central subset `J` and index `i < r(J)`, `|d_{J, i}|` divides `lcmPeriod B b A a`. -/
theorem invFactor_truncMatrix_dvd_lcmPeriod {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    {J : Finset (Fin m)} (hJ : IsCentralSubset B b A a J) {i : ℕ}
    (hi : i < intRank (truncMatrix B A J)) :
    (invFactor (truncMatrix B A J) i).natAbs ∣ lcmPeriod B b A a := by
  classical
  have hdvd₁ : (invFactor (truncMatrix B A J) i).natAbs ∣
      (maxInvFactor (truncMatrix B A J)).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (invFactor_dvd_maxInvFactor (truncMatrix B A J) hi)
  have hdvd₂ : (maxInvFactor (truncMatrix B A J)).natAbs ∣ lcmPeriod B b A a := by
    rw [lcmPeriod_def]
    exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  exact hdvd₁.trans hdvd₂

/-- By Thompson interlacing, for every central subset `J` and `i < r̄(J)`,
`|\bar d_{J, i}|` also divides `lcmPeriod B b A a`. -/
theorem invFactor_truncAugMatrix_dvd_lcmPeriod {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    {J : Finset (Fin m)} (hJ : IsCentralSubset B b A a J) {i : ℕ}
    (hi : i < intRank (truncAugMatrix B b A a J)) :
    (invFactor (truncAugMatrix B b A a J) i).natAbs ∣ lcmPeriod B b A a := by
  have hrank : intRank (truncAugMatrix B b A a J) = intRank (truncMatrix B A J) :=
    (isCentralSubset_iff_intRank_truncAugMatrix_eq B b A a J).mp hJ
  have hi' : i < intRank (truncMatrix B A J) := hrank ▸ hi
  have hdvd : (invFactor (truncAugMatrix B b A a J) i).natAbs ∣
      (invFactor (truncMatrix B A J) i).natAbs := by
    rw [truncAugMatrix_def]
    exact Int.natAbs_dvd_natAbs.mpr
      ((thompson_interlacing_col (truncMatrix B A J) (truncRhs b a J)).2 i).1
  exact hdvd.trans (invFactor_truncMatrix_dvd_lcmPeriod B b A a hJ hi')

/-- The threshold $q_0(\bar C) = \max\{\bar d_{J, \bar r(J)} : J \subseteq [m],\,
\bar r(J) = r(J) + 1\}$, defaulting to $0$ when the set is empty. -/
noncomputable def thresholdQ0 {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun J ↦ ¬ IsCentralSubset B b A a J).sup
    fun J ↦ (maxInvFactor (truncAugMatrix B b A a J)).natAbs

/-- Definitional equation for `thresholdQ0`. -/
theorem thresholdQ0_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    [DecidablePred (IsCentralSubset B b A a)] :
    thresholdQ0 B b A a =
      (Finset.univ.filter fun J ↦ ¬ IsCentralSubset B b A a J).sup
        fun J ↦ (maxInvFactor (truncAugMatrix B b A a J)).natAbs := by
  classical
  rw [thresholdQ0, Finset.filter_congr_decidable]

/-- For every non-central subset `J`, `|maxInvFactor (truncAugMatrix B b A a J)| ≤ thresholdQ0`
and `intRank (truncAugMatrix B b A a J) = intRank (truncMatrix B A J) + 1`. -/
theorem le_thresholdQ0_of_not_central {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) {J : Finset (Fin m)}
    (hJ : ¬ IsCentralSubset B b A a J) :
    (maxInvFactor (truncAugMatrix B b A a J)).natAbs ≤ thresholdQ0 B b A a ∧
      intRank (truncAugMatrix B b A a J) = intRank (truncMatrix B A J) + 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [thresholdQ0_def]
    exact Finset.le_sup (f := fun J ↦ (maxInvFactor (truncAugMatrix B b A a J)).natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  · have hne : intRank (truncAugMatrix B b A a J) ≠ intRank (truncMatrix B A J) :=
      mt (isCentralSubset_iff_intRank_truncAugMatrix_eq B b A a J).mpr hJ
    have hth := (thompson_interlacing_col (truncMatrix B A J) (truncRhs b a J)).1
    rw [← truncAugMatrix_def] at hth
    omega

/-- In the central case ($\bm b = \bm 0, \bm a = \bm 0$), every subset is central so
`thresholdQ0 B 0 A 0 = 0`. -/
@[simp]
theorem thresholdQ0_zero {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) : thresholdQ0 B 0 A 0 = 0 := by
  classical
  have hempty : (Finset.univ.filter fun J : Finset (Fin m) ↦ ¬ IsCentralSubset B 0 A 0 J) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro J _ hnot
    exact hnot (isCentralSubset_zero B A J)
  rw [thresholdQ0_def, hempty, Finset.sup_empty]
  rfl

/-- The invariant-factor gcd product $d_J(q) = \prod_{j=1}^{r(J)} \gcd(d_{J, j}, q)$. -/
noncomputable def dJFactor {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) : ℕ :=
  ∏ j : Fin (intRank (truncMatrix B A J)), Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs

/-- Definitional equation for `dJFactor`. -/
theorem dJFactor_def {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    dJFactor q B A J =
      ∏ j : Fin (intRank (truncMatrix B A J)),
        Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs := by
  rfl

/-- At `q = 1`, `dJFactor 1 B A J = 1`. -/
@[simp]
theorem dJFactor_one {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    dJFactor 1 B A J = 1 := by
  simp [dJFactor_def]

/-- The weighted coefficient $\tilde d_J(q)$ (`Manuscript.tex`, lines 464--470): equals $d_J(q)$
if $\gcd(q, d_{J, j}) = \gcd(q, \bar d_{J, j})$ for all $j < \bar r(J)$, and $0$ otherwise. -/
noncomputable def tildeDJ {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) : ℕ := by
  classical
  exact if ∀ j < intRank (truncAugMatrix B b A a J),
      Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs =
        Nat.gcd q (invFactor (truncAugMatrix B b A a J) j).natAbs
    then dJFactor q B A J else 0

/-- Definitional equation for `tildeDJ`. -/
theorem tildeDJ_def {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m))
    [Decidable (∀ j < intRank (truncAugMatrix B b A a J),
      Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs =
        Nat.gcd q (invFactor (truncAugMatrix B b A a J) j).natAbs)] :
    tildeDJ q B b A a J =
      if ∀ j < intRank (truncAugMatrix B b A a J),
          Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs =
            Nat.gcd q (invFactor (truncAugMatrix B b A a J) j).natAbs
      then dJFactor q B A J else 0 := by
  classical
  dsimp [tildeDJ]
  split_ifs with h <;> rfl

/-- For `0 < q`, `tildeDJ q` detects solvability `[\bm c_J]_q ∈ Col_q(C_J)` via KTT Lemma 2.1. -/
theorem tildeDJ_eq_ite_mem_modSubgroup {l m n q : ℕ} (hq : 0 < q)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m))
    [Decidable (Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) ∈
      Matrix.modSubgroup q (truncMatrix B A J))] :
    tildeDJ q B b A a J =
      if Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) ∈
          Matrix.modSubgroup q (truncMatrix B A J)
      then dJFactor q B A J else 0 := by
  classical
  rw [tildeDJ_def]
  have heq :
      (∀ j < intRank (truncAugMatrix B b A a J),
        Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs =
          Nat.gcd q (invFactor (truncAugMatrix B b A a J) j).natAbs) ↔
        Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) ∈
          Matrix.modSubgroup q (truncMatrix B A J) := by
    rw [mem_modSubgroup_iff_gcd_invFactor_snocCol hq, truncAugMatrix_def]
    exact forall₂_congr fun j _ ↦ eq_comm
  by_cases hmem : Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) ∈
      Matrix.modSubgroup q (truncMatrix B A J)
  · rw [ite_eq_left hmem, ite_eq_left (heq.mpr hmem)]
  · rw [ite_eq_right hmem, ite_eq_right (mt heq.mp hmem)]

/-- At `q = 1`, `tildeDJ 1 B b A a J = 1`. -/
@[simp]
theorem tildeDJ_one {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (J : Finset (Fin m)) :
    tildeDJ 1 B b A a J = 1 := by
  classical
  simp [tildeDJ_def]

/-- In the central case (`b = 0, a = 0`), `tildeDJ q` equals `dJFactor q` for every `q`. -/
@[simp]
theorem tildeDJ_zero {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (J : Finset (Fin m)) :
    tildeDJ q B 0 A 0 J = dJFactor q B A J := by
  classical
  have hrhs : truncRhs (0 : Fin l → ℤ) (0 : Fin m → ℤ) J = 0 := by
    ext i; simp [truncRhs_apply]; cases finSumFinEquiv.symm i <;> rfl
  rw [tildeDJ_def, ite_eq_left_iff]
  intro hnot
  exfalso
  apply hnot
  intro j _
  rw [truncAugMatrix_def, hrhs, invFactor_snocCol_zero]

/-- For non-central `J`, `tildeDJ q B b A a J = 0` whenever `thresholdQ0 B b A a < q`. -/
theorem tildeDJ_eq_zero_of_not_central_of_gt {l m n q : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) {J : Finset (Fin m)}
    (hJ : ¬ IsCentralSubset B b A a J) (hq : thresholdQ0 B b A a < q) :
    tildeDJ q B b A a J = 0 := by
  classical
  obtain ⟨hle, hrank⟩ := le_thresholdQ0_of_not_central B b A a hJ
  have hlt : (maxInvFactor (truncAugMatrix B b A a J)).natAbs < q := lt_of_le_of_lt hle hq
  rw [tildeDJ_def, ite_eq_right_iff]
  intro hall
  have hmem := hall (intRank (truncMatrix B A J)) (by omega)
  rw [invFactor_eq_zero_of_ge (truncMatrix B A J) le_rfl, Int.natAbs_zero,
    Nat.gcd_zero_right] at hmem
  have hmax : (invFactor (truncAugMatrix B b A a J) (intRank (truncMatrix B A J))).natAbs =
      (maxInvFactor (truncAugMatrix B b A a J)).natAbs := by
    rw [maxInvFactor_def, ite_eq_left (by omega), hrank, Nat.add_sub_cancel]
  rw [hmax] at hmem
  have hle_gcd : Nat.gcd q (maxInvFactor (truncAugMatrix B b A a J)).natAbs ≤
      (maxInvFactor (truncAugMatrix B b A a J)).natAbs :=
    Nat.gcd_le_right q (Int.natAbs_pos.mpr (maxInvFactor_ne_zero _))
  omega

/-- Periodicity of `tildeDJ`: for central `J` and any `q`,
`tildeDJ q B b A a J = tildeDJ (Nat.gcd q (lcmPeriod B b A a)) B b A a J`. -/
theorem tildeDJ_eq_tildeDJ_gcd_lcmPeriod {l m n : ℕ} (q : ℕ)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    {J : Finset (Fin m)} (hJ : IsCentralSubset B b A a J) :
    tildeDJ q B b A a J = tildeDJ (Nat.gcd q (lcmPeriod B b A a)) B b A a J := by
  classical
  let ρ := lcmPeriod B b A a
  have hgcd_dJ : ∀ j : Fin (intRank (truncMatrix B A J)),
      Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs =
        Nat.gcd (Nat.gcd q ρ) (invFactor (truncMatrix B A J) j).natAbs := by
    intro j
    rw [Nat.gcd_assoc, Nat.gcd_comm ρ,
      Nat.gcd_eq_left (invFactor_truncMatrix_dvd_lcmPeriod B b A a hJ j.isLt)]
  have hdJ : dJFactor q B A J = dJFactor (Nat.gcd q ρ) B A J := by
    simp only [dJFactor_def]
    exact Finset.prod_congr rfl fun j _ ↦ hgcd_dJ j
  have hcond :
      (∀ j < intRank (truncAugMatrix B b A a J),
        Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs =
          Nat.gcd q (invFactor (truncAugMatrix B b A a J) j).natAbs) ↔
      (∀ j < intRank (truncAugMatrix B b A a J),
        Nat.gcd (Nat.gcd q ρ) (invFactor (truncMatrix B A J) j).natAbs =
          Nat.gcd (Nat.gcd q ρ) (invFactor (truncAugMatrix B b A a J) j).natAbs) := by
    have hrank : intRank (truncAugMatrix B b A a J) = intRank (truncMatrix B A J) :=
      (isCentralSubset_iff_intRank_truncAugMatrix_eq B b A a J).mp hJ
    refine forall₂_congr fun j hj ↦ ?_
    have h1 := hgcd_dJ ⟨j, hrank ▸ hj⟩
    have h2 : Nat.gcd q (invFactor (truncAugMatrix B b A a J) j).natAbs =
        Nat.gcd (Nat.gcd q ρ) (invFactor (truncAugMatrix B b A a J) j).natAbs := by
      rw [Nat.gcd_assoc, Nat.gcd_comm ρ,
        Nat.gcd_eq_left (invFactor_truncAugMatrix_dvd_lcmPeriod B b A a hJ hj)]
    rw [← h1, ← h2]
  rw [tildeDJ_def, tildeDJ_def, hdJ]
  dsimp only [ρ]
  by_cases h : ∀ j < intRank (truncAugMatrix B b A a J),
      Nat.gcd q (invFactor (truncMatrix B A J) j).natAbs =
        Nat.gcd q (invFactor (truncAugMatrix B b A a J) j).natAbs
  · rw [ite_eq_left h, ite_eq_left (by simpa [ρ] using hcond.mp h)]
  · rw [ite_eq_right h, ite_eq_right (by simpa [ρ] using mt hcond.mpr h)]

/-- For central `J`, `tildeDJ` is periodic with period `lcmPeriod B b A a`. -/
theorem tildeDJ_add_lcmPeriod {l m n : ℕ} (q : ℕ)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    {J : Finset (Fin m)} (hJ : IsCentralSubset B b A a J) :
    tildeDJ (q + lcmPeriod B b A a) B b A a J = tildeDJ q B b A a J := by
  have hmod : q + lcmPeriod B b A a ≡ q [MOD lcmPeriod B b A a] := by
    simp [Nat.ModEq, Nat.add_mod_right]
  rw [tildeDJ_eq_tildeDJ_gcd_lcmPeriod (q + lcmPeriod B b A a) B b A a hJ,
    tildeDJ_eq_tildeDJ_gcd_lcmPeriod q B b A a hJ, hmod.gcd_eq]

/-- For central `J`, if `q ≡ k [MOD lcmPeriod B b A a]`, then `tildeDJ q = tildeDJ k`. -/
theorem tildeDJ_eq_of_modEq {l m n : ℕ} {q k : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hmod : q ≡ k [MOD lcmPeriod B b A a])
    {J : Finset (Fin m)} (hJ : IsCentralSubset B b A a J) :
    tildeDJ q B b A a J = tildeDJ k B b A a J := by
  rw [tildeDJ_eq_tildeDJ_gcd_lcmPeriod q B b A a hJ,
    tildeDJ_eq_tildeDJ_gcd_lcmPeriod k B b A a hJ, hmod.gcd_eq]

end Parameters

/-! ### 3. Quasi-Polynomials, Constituents, and Characteristic Polynomial (`Sec2-2`, `Main1`,
`Main2`, `Char-Quasi`) -/

section MainTheorems

/-- The characteristic quasi-polynomial $\chi^{\text{quasi}}(\mathcal{A}^{(B, \bm b)}, q)$
(`Manuscript.tex`, line 480). -/
noncomputable def charQuasiPoly {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (q : ℕ) : ℤ := by
  classical
  exact ∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
    (-1 : ℤ) ^ J.card * (tildeDJ q B b A a J : ℤ) * (q : ℤ) ^ (n - subRank B A J)

/-- Definitional equation for `charQuasiPoly`. -/
theorem charQuasiPoly_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (q : ℕ)
    [DecidablePred (IsCentralSubset B b A a)] :
    charQuasiPoly B b A a q =
      ∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
        (-1 : ℤ) ^ J.card * (tildeDJ q B b A a J : ℤ) * (q : ℤ) ^ (n - subRank B A J) := by
  classical
  dsimp [charQuasiPoly]
  rw [Finset.filter_congr_decidable]

/-- The $k$-constituent polynomial $f_k(\mathcal{A}^{(B, \bm b)}, t) \in \mathbb{Z}[t]$ of
$\chi^{\text{quasi}}$ (`Manuscript.tex`, line 529). -/
noncomputable def constituentPoly {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
    Polynomial.C ((-1 : ℤ) ^ J.card * (tildeDJ k B b A a J : ℤ)) *
      Polynomial.X ^ (n - subRank B A J)

/-- Definitional equation for `constituentPoly`. -/
theorem constituentPoly_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k : ℕ)
    [DecidablePred (IsCentralSubset B b A a)] :
    constituentPoly B b A a k =
      ∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
        Polynomial.C ((-1 : ℤ) ^ J.card * (tildeDJ k B b A a J : ℤ)) *
          Polynomial.X ^ (n - subRank B A J) := by
  classical
  dsimp [constituentPoly]
  rw [Finset.filter_congr_decidable]

/-- The characteristic polynomial $\chi(\mathcal{A}^{(B, \bm b)}, t) \in \mathbb{Z}[t]$
(`Manuscript.tex`, lines 555--562). -/
noncomputable def truncCharPoly {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) : Polynomial ℤ := by
  classical
  exact ∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
    Polynomial.C ((-1 : ℤ) ^ J.card) * Polynomial.X ^ (n - subRank B A J)

/-- Definitional equation for `truncCharPoly`. -/
theorem truncCharPoly_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    [DecidablePred (IsCentralSubset B b A a)] :
    truncCharPoly B b A a =
      ∑ J : Finset (Fin m) with IsCentralSubset B b A a J,
        Polynomial.C ((-1 : ℤ) ^ J.card) * Polynomial.X ^ (n - subRank B A J) := by
  classical
  dsimp [truncCharPoly]
  rw [Finset.filter_congr_decidable]

private lemma prod_one_sub_indicator {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    (∏ i : Fin m, (1 - if p i then (1 : ℤ) else 0)) =
      ∑ J : Finset (Fin m), (-1 : ℤ) ^ J.card * if ∀ i ∈ J, p i then 1 else 0 := by
  have hprod : (∏ i : Fin m, ((if p i then (-1 : ℤ) else 0) + (1 : ℤ))) =
      ∑ J ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ i ∈ J, if p i then (-1 : ℤ) else 0) *
          ∏ _i ∈ (Finset.univ : Finset (Fin m)) \ J, (1 : ℤ) :=
    Finset.prod_add (fun i ↦ if p i then (-1 : ℤ) else 0) (fun _ ↦ (1 : ℤ)) Finset.univ
  have hlhs : (∏ i : Fin m, (1 - if p i then (1 : ℤ) else 0)) =
      ∏ i : Fin m, ((if p i then (-1 : ℤ) else 0) + (1 : ℤ)) :=
    Finset.prod_congr rfl fun i _ ↦ by by_cases hpi : p i <;> simp [hpi]
  rw [hlhs, hprod, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.prod_const_one, mul_one]
  by_cases hJ : ∀ i ∈ J, p i
  · rw [ite_eq_left hJ, mul_one]
    trans ∏ _i ∈ J, (-1 : ℤ)
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hJ i hi]
    · simp
  · rw [ite_eq_right hJ, mul_zero]
    push Not at hJ
    rcases hJ with ⟨i, hiJ, hpi⟩
    exact Finset.prod_eq_zero hiJ (by simp [hpi])

/-- **Theorem 2.3, Eq. (2.2):** exact inclusion-exclusion formula
for $\#M(\mathcal{A}_q^{(B, \bm b)})$ valid for all integers `0 < q`. -/
theorem truncComplementCard_eq_sum {l m n q : ℕ} (hq : 0 < q)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    (truncComplementCard q B b A a : ℤ) =
      ∑ J : Finset (Fin m),
        (-1 : ℤ) ^ J.card * (tildeDJ q B b A a J : ℤ) * (q : ℤ) ^ (n - subRank B A J) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  rw [truncComplementCard_eq_card_filter]
  let S_amb := Finset.univ.filter fun x : Fin n → ZMod q ↦ x ∈ modSolSet q B b
  have hcomp :
      ((Finset.univ.filter fun x : Fin n → ZMod q ↦
        Matrix.modMulVec q B x = Matrix.intCastVecHom (Fin l) q b ∧
          ∀ i : Fin m, ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q)).card : ℤ) =
      ∑ x ∈ S_amb, (∏ i : Fin m,
        (1 - if x ∈ truncHyperplaneMod q B b A a i then (1 : ℤ) else 0)) := by
    trans ∑ x ∈ S_amb,
        if ∀ i : Fin m, ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q) then (1 : ℤ) else 0
    · rw [Finset.sum_boole, Finset.filter_filter]
      refine congrArg (Nat.cast : ℕ → ℤ) (congrArg Finset.card ?_)
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_modSolSet_iff]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxB : x ∈ modSolSet q B b := (Finset.mem_filter.mp hx).2
      have hprod_ite : (∏ i : Fin m,
          (1 - if x ∈ truncHyperplaneMod q B b A a i then (1 : ℤ) else 0)) =
          if ∀ i : Fin m, ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q) then 1 else 0 := by
        by_cases hall : ∀ i : Fin m, ∑ k : Fin n, (A i k : ZMod q) * x k ≠ (a i : ZMod q)
        · rw [ite_eq_left hall]
          exact Finset.prod_eq_one fun i _ ↦ by
            simp only [mem_truncHyperplaneMod_iff, hxB, hall i, and_false, ite_false, sub_zero]
        · rw [ite_eq_right hall]
          push Not at hall
          rcases hall with ⟨i, hi⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by
            simp only [mem_truncHyperplaneMod_iff, hxB, hi, true_and, ite_true, sub_self])
      exact hprod_ite.symm
  rw [hcomp]
  have hprod_sum :
      (∑ x ∈ S_amb, ∏ i : Fin m,
        (1 - if x ∈ truncHyperplaneMod q B b A a i then (1 : ℤ) else 0)) =
      ∑ x ∈ S_amb, ∑ J : Finset (Fin m),
        (-1 : ℤ) ^ J.card * if ∀ i ∈ J, x ∈ truncHyperplaneMod q B b A a i then 1 else 0 :=
    Finset.sum_congr rfl fun x _ ↦
      prod_one_sub_indicator (fun i ↦ x ∈ truncHyperplaneMod q B b A a i)
  rw [hprod_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  have hcardJ : (∑ x ∈ S_amb, if ∀ i ∈ J, x ∈ truncHyperplaneMod q B b A a i
      then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun x : Fin n → ZMod q ↦
        Matrix.modMulVec q (truncMatrix B A J) x =
          Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J)).card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_filter]
    refine congrArg (Nat.cast : ℕ → ℤ) (congrArg Finset.card ?_)
    ext x
    have hmem : (x ∈ modSolSet q B b ∧ ∀ i ∈ J, x ∈ truncHyperplaneMod q B b A a i) ↔
        Matrix.modMulVec q (truncMatrix B A J) x =
          Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) := by
      have heq := congrArg (x ∈ ·) (modSolSet_inter_truncHyperplaneMod q B b A a J)
      simpa [Set.mem_inter_iff, Set.mem_iInter, mem_modSolSet_iff] using heq
    simpa only [S_amb, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  rw [hcardJ, card_modSolSet, tildeDJ_eq_ite_mem_modSubgroup hq]
  split_ifs with hc
  · rw [dJFactor_def, intRank_truncMatrix_eq_subRank, Nat.cast_mul, Nat.cast_pow, mul_comm]
  · simp

/-- **Theorem 2.3, Eq. (2.3):** for all integers `q > thresholdQ0 B b A a`,
`#M(\mathcal{A}_q^{(B, \bm b)})` coincides with `charQuasiPoly B b A a q`. -/
theorem truncComplementCard_eq_charQuasiPoly_of_gt {l m n q : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hq : thresholdQ0 B b A a < q) :
    (truncComplementCard q B b A a : ℤ) = charQuasiPoly B b A a q := by
  classical
  have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  rw [truncComplementCard_eq_sum hqpos, charQuasiPoly_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (IsCentralSubset B b A a)]
  have hzero : ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin m) ↦ ¬ IsCentralSubset B b A a J),
      (-1 : ℤ) ^ J.card * (tildeDJ q B b A a J : ℤ) * (q : ℤ) ^ (n - subRank B A J) = 0 := by
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rw [tildeDJ_eq_zero_of_not_central_of_gt B b A a (Finset.mem_filter.mp hJ).2 hq]
    simp
  rw [hzero, add_zero]

/-- `charQuasiPoly` evaluates to `(constituentPoly B b A a k).eval (q : ℤ)` whenever
`q ≡ k [MOD lcmPeriod B b A a]`. -/
theorem charQuasiPoly_eq_constituentPoly_eval_of_modEq {l m n q k : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hmod : q ≡ k [MOD lcmPeriod B b A a]) :
    charQuasiPoly B b A a q = (constituentPoly B b A a k).eval (q : ℤ) := by
  classical
  rw [charQuasiPoly_def, constituentPoly_def, ← Polynomial.coe_evalRingHom, map_sum,
    Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X,
    tildeDJ_eq_of_modEq B b A a hmod (Finset.mem_filter.mp hJ).2]

/-- **Theorem 2.3 (`\label{Main1}`, `ℤ` form):** for `q > thresholdQ0 B b A a`,
`truncComplementCard` is eventually a quasi-polynomial over `ℤ` of period `lcmPeriod B b A a`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_truncComplementCard_int {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ (lcmPeriod B b A a)
      (fun q ↦ (truncComplementCard q B b A a : ℤ)) := by
  refine ⟨lcmPeriod_pos B b A a, thresholdQ0 B b A a + 1,
    fun r ↦ constituentPoly B b A a r.val, fun q hq ↦ ?_⟩
  dsimp only
  rw [truncComplementCard_eq_charQuasiPoly_of_gt B b A a hq]
  exact charQuasiPoly_eq_constituentPoly_eval_of_modEq B b A a (Nat.ModEq.symm (Nat.mod_modEq _ _))

/-- **Theorem 2.3 (`\label{Main1}`, `ℚ` form):** for `q > thresholdQ0 B b A a`,
`truncComplementCard` is eventually a quasi-polynomial over `ℚ` of period `lcmPeriod B b A a`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_truncComplementCard {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    EventuallyIsQuasiPolynomialOfPeriod ℚ (lcmPeriod B b A a)
      (fun q ↦ (truncComplementCard q B b A a : ℚ)) := by
  simpa using (eventuallyIsQuasiPolynomialOfPeriod_truncComplementCard_int B b A a).map
    (Int.castRingHom ℚ)

/-- **Theorem 2.4(1):** `constituentPoly B b A a` realizes the unique
constituent polynomials of the characteristic quasi-polynomial (`1 ≤ k ≤ ρ_C`, or any residue). -/
theorem constituentPoly_unique {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    {N : ℕ} (Q : Fin (lcmPeriod B b A a) → Polynomial ℚ)
    (hQ : ∀ q : ℕ, N ≤ q →
      (truncComplementCard q B b A a : ℚ) =
        (Q ⟨q % lcmPeriod B b A a, Nat.mod_lt q (lcmPeriod_pos B b A a)⟩).eval (q : ℚ)) :
    Q = fun r ↦ (constituentPoly B b A a r.val).map (Int.castRingHom ℚ) := by
  let P : Fin (lcmPeriod B b A a) → Polynomial ℚ :=
    fun r ↦ (constituentPoly B b A a r.val).map (Int.castRingHom ℚ)
  have hP : ∀ q : ℕ, thresholdQ0 B b A a + 1 ≤ q →
      (truncComplementCard q B b A a : ℚ) =
        (P ⟨q % lcmPeriod B b A a, Nat.mod_lt q (lcmPeriod_pos B b A a)⟩).eval (q : ℚ) := by
    intro q hq
    have hint := truncComplementCard_eq_charQuasiPoly_of_gt B b A a hq
    rw [charQuasiPoly_eq_constituentPoly_eval_of_modEq B b A a
      (Nat.ModEq.symm (Nat.mod_modEq _ _))] at hint
    have hrat : ((truncComplementCard q B b A a : ℤ) : ℚ) =
        (Int.castRingHom ℚ)
          ((constituentPoly B b A a (q % lcmPeriod B b A a)).eval (q : ℤ)) :=
      congrArg (Int.cast : ℤ → ℚ) hint
    have heval := Polynomial.hom_eval₂
      (constituentPoly B b A a (q % lcmPeriod B b A a)) (RingHom.id ℤ) (Int.castRingHom ℚ) (q : ℤ)
    rw [RingHom.comp_id, Polynomial.eval₂_id, ← eval_map] at heval
    simpa [P] using hrat.trans heval
  exact EventuallyIsQuasiPolynomialOfPeriod.unique_constituents
    (lcmPeriod_pos B b A a) Q P hQ hP

/-- **Theorem 2.4(2) (`\label{Main2}`, gcd property):** `constituentPoly B b A a k` depends on `k`
only through `Nat.gcd k (lcmPeriod B b A a)`. -/
theorem constituentPoly_eq_gcd_lcmPeriod {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k : ℕ) :
    constituentPoly B b A a k = constituentPoly B b A a (Nat.gcd k (lcmPeriod B b A a)) := by
  classical
  rw [constituentPoly_def, constituentPoly_def]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [tildeDJ_eq_tildeDJ_gcd_lcmPeriod k B b A a (Finset.mem_filter.mp hJ).2]

/-- **Theorem 2.4(2):** if `gcd(a, ρ_C) = gcd(b, ρ_C)`, then
$f_a(\mathcal{A}^{(B, \bm b)}, t) = f_b(\mathcal{A}^{(B, \bm b)}, t)$. -/
theorem constituentPoly_eq_of_gcd_eq {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) {k₁ k₂ : ℕ}
    (hgcd : Nat.gcd k₁ (lcmPeriod B b A a) = Nat.gcd k₂ (lcmPeriod B b A a)) :
    constituentPoly B b A a k₁ = constituentPoly B b A a k₂ := by
  rw [constituentPoly_eq_gcd_lcmPeriod B b A a k₁,
    constituentPoly_eq_gcd_lcmPeriod B b A a k₂, hgcd]

/-- **Theorem 2.4(3):** for `q > q_0` and `k = gcd(q, ρ_C)`,
$\chi^{\text{quasi}}(\mathcal{A}^{(B, \bm b)}, q) = f_k(\mathcal{A}^{(B, \bm b)}, q)$. -/
theorem charQuasiPoly_eq_constituentPoly_eval_gcd {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (q : ℕ) :
    charQuasiPoly B b A a q =
      (constituentPoly B b A a (Nat.gcd q (lcmPeriod B b A a))).eval (q : ℤ) := by
  have h1 := charQuasiPoly_eq_constituentPoly_eval_of_modEq B b A a (Nat.ModEq.refl q)
  rwa [constituentPoly_eq_gcd_lcmPeriod B b A a q] at h1

/-- **Corollary 2.5:** the characteristic polynomial coincides with the
first constituent $f_1(\mathcal{A}^{(B, \bm b)}, t)$. -/
theorem truncCharPoly_eq_constituentPoly_one {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    truncCharPoly B b A a = constituentPoly B b A a 1 := by
  classical
  rw [truncCharPoly_def, constituentPoly_def]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp

/-- **Corollary 2.5:** if `Nat.Coprime q (lcmPeriod B b A a)`, then
`(truncCharPoly B b A a).eval (q : ℤ) = charQuasiPoly B b A a q` (and equals `truncComplementCard`
when `q > thresholdQ0`). -/
theorem truncCharPoly_eval_eq_charQuasiPoly_of_coprime {l m n q : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hcop : Nat.Coprime q (lcmPeriod B b A a)) :
    (truncCharPoly B b A a).eval (q : ℤ) = charQuasiPoly B b A a q := by
  rw [charQuasiPoly_eq_constituentPoly_eval_gcd, hcop.gcd_eq_one,
    ← truncCharPoly_eq_constituentPoly_one]

/-- When $V(B, \bm b) = \emptyset$, `truncCharPoly`, `constituentPoly`, and `charQuasiPoly` are
all identically zero (`Manuscript.tex`, lines 555--558). -/
theorem truncCharPoly_eq_zero_of_not_central_empty {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hempty : ¬ IsCentralSubset B b A a ∅) :
    truncCharPoly B b A a = 0 ∧ (∀ k, constituentPoly B b A a k = 0) ∧
      (∀ q, charQuasiPoly B b A a q = 0) := by
  classical
  have hfilt : (Finset.univ.filter (IsCentralSubset B b A a)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro J _ hJ
    exact hempty (hJ.subset (Finset.empty_subset J))
  refine ⟨by rw [truncCharPoly_def, hfilt, Finset.sum_empty],
    fun k ↦ by rw [constituentPoly_def, hfilt, Finset.sum_empty],
    fun q ↦ by rw [charQuasiPoly_def, hfilt, Finset.sum_empty]⟩

/-- When `rank(B) = rank([B; A]) = s` or in general, `truncCharPoly` equals the NBC alternating
sum from `BrokenCircuit.lean`. -/
theorem truncCharPoly_eq_sum_nbc {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    truncCharPoly B b A a =
      ∑ j ∈ Finset.Icc (subRank B A ∅) (subRank B A Finset.univ),
        Polynomial.C ((-1 : ℤ) ^ (j - subRank B A ∅) *
          (whitneyNBC B b A a j : ℤ)) * Polynomial.X ^ (n - j) := by
  classical
  rw [truncCharPoly_def, sum_central_eq_sum_nbc]
  simp [whitneyNBC_apply]

end MainTheorems

/-! ### 4. Characteristic Polynomial Bridges (Set-of-Subspaces and `HyperplaneArrangement`) -/

section CharPolyBridges

private lemma sum_neg_one_pow_image_eq {α β : Type*} [DecidableEq β] (f : α → β) :
    ∀ (t : Finset β) (s : Finset α), (∀ a ∈ s, f a ∈ t) →
      (∑ J ∈ s.powerset with J.image f = t, (-1 : ℤ) ^ J.card) =
        if ∀ b ∈ t, ∃ a ∈ s, f a = b then (-1 : ℤ) ^ t.card else 0 := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro s _
    have hcov : ∀ b ∈ (∅ : Finset β), ∃ a ∈ s, f a = b :=
      fun b hb ↦ False.elim (Finset.notMem_empty b hb)
    rw [ite_eq_left hcov, Finset.card_empty, pow_zero]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro J hJ hJne
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.image_eq_empty] at hJ
      exact False.elim (hJne hJ.2)
    · intro h0; exact False.elim (h0 (by simp))
  | @insert b t hb ih =>
    intro s hs
    let s_b := s.filter fun a ↦ f a = b
    let s_rest := s.filter fun a ↦ f a ≠ b
    have hdisj : Disjoint s_b s_rest :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
    have hunion : s_b ∪ s_rest = s := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter, s_b, s_rest]
      by_cases hfa : f a = b <;> simp [hfa]
    have hrest_maps : ∀ a ∈ s_rest, f a ∈ t := fun a ha ↦ by
      rcases Finset.mem_filter.mp ha with ⟨has, hne⟩
      exact (Finset.mem_insert.mp (hs a has)).resolve_left hne
    have hsplit :
        (∑ J ∈ s.powerset with J.image f = insert b t, (-1 : ℤ) ^ J.card) =
        (∑ A ∈ s_b.powerset with A.Nonempty, (-1 : ℤ) ^ A.card) *
          (∑ K ∈ s_rest.powerset with K.image f = t, (-1 : ℤ) ^ K.card) := by
      have hbij :
          ∑ p ∈ (s_b.powerset.filter Finset.Nonempty) ×ˢ
              (s_rest.powerset.filter fun K ↦ K.image f = t),
            (-1 : ℤ) ^ p.1.card * (-1 : ℤ) ^ p.2.card =
          ∑ J ∈ s.powerset with J.image f = insert b t, (-1 : ℤ) ^ J.card := by
        refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
        · intro ⟨A, K⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hA, hK⟩
          rcases Finset.mem_filter.mp hA with ⟨hAs, hAne⟩
          rcases Finset.mem_filter.mp hK with ⟨hKs, hKim⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · exact Finset.union_subset
              ((Finset.mem_powerset.mp hAs).trans (Finset.filter_subset _ s))
              ((Finset.mem_powerset.mp hKs).trans (Finset.filter_subset _ s))
          · rw [Finset.image_union, hKim]
            have hAim : A.image f = {b} := by
              ext y; simp only [Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨a, haA, rfl⟩
                exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hAs haA)).2
              · rintro rfl; rcases hAne with ⟨a, haA⟩
                exact ⟨a, haA, (Finset.mem_filter.mp (Finset.mem_powerset.mp hAs haA)).2⟩
            rw [hAim]; ext y; simp [Finset.mem_insert]
        · intro ⟨A₁, K₁⟩ hp₁ ⟨A₂, K₂⟩ hp₂ heq
          rcases Finset.mem_product.mp hp₁ with ⟨hA₁, hK₁⟩
          rcases Finset.mem_product.mp hp₂ with ⟨hA₂, hK₂⟩
          have hA₁s := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
          have hK₁s := Finset.mem_powerset.mp (Finset.mem_filter.mp hK₁).1
          have hA₂s := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
          have hK₂s := Finset.mem_powerset.mp (Finset.mem_filter.mp hK₂).1
          have hAeq : A₁ = A₂ := by
            have hcap := congrArg (· ∩ s_b) heq
            simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA₁s,
              Finset.inter_eq_left.mpr hA₂s, Finset.disjoint_iff_inter_eq_empty.mp
                (hdisj.symm.mono_left hK₁s), Finset.disjoint_iff_inter_eq_empty.mp
                (hdisj.symm.mono_left hK₂s)] using hcap
          have hKeq : K₁ = K₂ := by
            have hcap := congrArg (· ∩ s_rest) heq
            simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hK₁s,
              Finset.inter_eq_left.mpr hK₂s, Finset.disjoint_iff_inter_eq_empty.mp
                (hdisj.mono_left hA₁s), Finset.disjoint_iff_inter_eq_empty.mp
                (hdisj.mono_left hA₂s)] using hcap
          exact Prod.ext hAeq hKeq
        · intro J hJ
          rcases Finset.mem_filter.mp hJ with ⟨hJs, hJim⟩
          have hJsub : J ⊆ s := Finset.mem_powerset.mp hJs
          refine ⟨⟨J ∩ s_b, J ∩ s_rest⟩, Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
            have hb_im : b ∈ J.image f := hJim ▸ Finset.mem_insert_self b t
            rcases Finset.mem_image.mp hb_im with ⟨a, haJ, hfa⟩
            exact ⟨a, Finset.mem_inter.mpr ⟨haJ, Finset.mem_filter.mpr ⟨hJsub haJ, hfa⟩⟩⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
            ext y
            simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, s_rest]
            constructor
            · rintro ⟨a, ⟨haJ, _, hne⟩, rfl⟩
              have ha_ins : f a ∈ insert b t := hJim ▸ Finset.mem_image_of_mem f haJ
              exact (Finset.mem_insert.mp ha_ins).resolve_left hne
            · intro hy
              have hy_im : y ∈ J.image f := hJim ▸ Finset.mem_insert_of_mem hy
              rcases Finset.mem_image.mp hy_im with ⟨a, haJ, rfl⟩
              exact ⟨a, ⟨haJ, hJsub haJ, fun hfa ↦ hb (hfa ▸ hy)⟩, rfl⟩
          · rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hJsub]
        · intro ⟨A, K⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hA, hK⟩
          have hdisjAK : Disjoint A K :=
            hdisj.mono (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
              (Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1)
          rw [Finset.card_union_of_disjoint hdisjAK, pow_add]
      rw [← hbij, Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum]
    rw [hsplit, ih s_rest hrest_maps]
    by_cases hsb : s_b.Nonempty
    · have hsum_sb : (∑ A ∈ s_b.powerset with A.Nonempty, (-1 : ℤ) ^ A.card) = -1 := by
        have htot : (∑ A ∈ s_b.powerset, (-1 : ℤ) ^ A.card) = 0 := by
          have h := Finset.prod_add (fun _ ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ)) s_b
          have h0 : (∏ _i ∈ s_b, ((-1 : ℤ) + 1)) = 0 :=
            Finset.prod_eq_zero hsb.choose_spec (by simp)
          rw [h0] at h
          simpa using h.symm
        have hsplit_e : (∑ A ∈ s_b.powerset, (-1 : ℤ) ^ A.card) =
            (-1 : ℤ) ^ (∅ : Finset α).card +
              ∑ A ∈ s_b.powerset with A.Nonempty, (-1 : ℤ) ^ A.card := by
          rw [← Finset.add_sum_erase s_b.powerset _ (Finset.empty_mem_powerset s_b)]
          congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext A; simp [Finset.nonempty_iff_ne_empty, and_comm]
        rw [hsplit_e, Finset.card_empty, pow_zero] at htot
        linarith
      rw [hsum_sb]
      have hcond : (∀ y ∈ insert b t, ∃ a ∈ s, f a = y) ↔ (∀ y ∈ t, ∃ a ∈ s_rest, f a = y) := by
        constructor
        · intro hall y hy
          rcases hall y (Finset.mem_insert_of_mem hy) with ⟨a, has, rfl⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨has, fun hfa ↦ hb (hfa ▸ hy)⟩, rfl⟩
        · intro hall y hy
          rcases Finset.mem_insert.mp hy with rfl | hyt
          · rcases hsb with ⟨a, ha⟩
            exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
          · rcases hall y hyt with ⟨a, ha, rfl⟩
            exact ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
      by_cases hcov : ∀ y ∈ t, ∃ a ∈ s_rest, f a = y
      · rw [ite_eq_left hcov, ite_eq_left (hcond.mpr hcov), Finset.card_insert_of_notMem hb,
          pow_succ]
        ring
      · rw [ite_eq_right hcov, ite_eq_right (mt hcond.mp hcov)]
        simp
    · have hempty_sb : (s_b.powerset.filter Finset.Nonempty) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A hA hAne
        rcases hAne with ⟨a, haA⟩
        exact hsb ⟨a, Finset.mem_powerset.mp hA haA⟩
      have hnot_cov : ¬ ∀ y ∈ insert b t, ∃ a ∈ s, f a = y := by
        intro hall
        rcases hall b (Finset.mem_insert_self b t) with ⟨a, has, hfa⟩
        exact hsb ⟨a, Finset.mem_filter.mpr ⟨has, hfa⟩⟩
      rw [hempty_sb, Finset.sum_empty, zero_mul, ite_eq_right hnot_cov]

/-- **Set-of-subspaces bridge (`Manuscript.tex`, line 267):** `truncCharPoly B b A a` equals the
characteristic polynomial defined over the set of truncated affine subspaces
$\mathcal{A}^{(B, \bm b)} = \{H_i^{(B, \bm b)} \mid i \in [m]\}$ (handling repeated, empty,
and ambient hyperplanes verbatim). -/
theorem truncCharPoly_eq_setCharPoly {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    [DecidablePred fun Bsub : Finset (Set (Fin n → ℝ)) ↦
      (realSolSet B b ∩ ⋂ S ∈ Bsub, S).Nonempty] :
    let H : Fin m → Set (Fin n → ℝ) := fun i ↦ truncSubspace B b A a {i}
    let Aset : Finset (Set (Fin n → ℝ)) := Finset.univ.image H
    truncCharPoly B b A a =
      ∑ Bsub ∈ Aset.powerset with (realSolSet B b ∩ ⋂ S ∈ Bsub, S).Nonempty,
        Polynomial.C ((-1 : ℤ) ^ Bsub.card) *
          Polynomial.X ^ Module.finrank ℝ (vectorSpan ℝ (realSolSet B b ∩ ⋂ S ∈ Bsub, S)) := by
  intro H Aset
  have hinter : ∀ J : Finset (Fin m),
      truncSubspace B b A a J = realSolSet B b ∩ ⋂ S ∈ J.image H, S := by
    intro J; ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_image, mem_truncSubspace_iff,
      mem_realSolSet_iff, H]
    constructor
    · rintro ⟨hxB, hxJ⟩
      refine ⟨hxB, ?_⟩
      rintro S ⟨j, hj, rfl⟩
      rw [mem_truncSubspace_iff]
      exact ⟨hxB, fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; exact hxJ j hj⟩
    · rintro ⟨hxB, hxS⟩
      refine ⟨hxB, fun j hj ↦ ?_⟩
      exact ((mem_truncSubspace_iff B b A a {j} x).mp
        (hxS (H j) ⟨j, hj, rfl⟩)).2 j (Finset.mem_singleton_self j)
  have hdim_eq : ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
      Module.finrank ℝ (vectorSpan ℝ (realSolSet B b ∩ ⋂ S ∈ J.image H, S)) =
        n - subRank B A J := by
    intro J hJ
    rw [← hinter J, ← coe_truncAffineSubspace B b A a J, ← AffineSubspace.direction_eq_vectorSpan,
      finrank_direction_truncAffineSubspace B b A a hJ]
  classical
  rw [truncCharPoly_def]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun J ↦ J.image H)
    (t := Aset.powerset) (s := Finset.univ.filter (IsCentralSubset B b A a))
    (fun J _ ↦ Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ J)))]
  rw [← Finset.sum_filter_add_sum_filter_not Aset.powerset
    (fun Bsub ↦ (realSolSet B b ∩ ⋂ S ∈ Bsub, S).Nonempty)]
  have hbad :
      ∑ Bsub ∈ Aset.powerset.filter (fun Bsub ↦ ¬ (realSolSet B b ∩ ⋂ S ∈ Bsub, S).Nonempty),
        ∑ J ∈ (Finset.univ.filter (IsCentralSubset B b A a)).filter (fun J ↦ J.image H = Bsub),
          Polynomial.C ((-1 : ℤ) ^ J.card) * Polynomial.X ^ (n - subRank B A J) = 0 := by
    refine Finset.sum_eq_zero fun Bsub hBsub ↦ ?_
    have hnot : ¬ (realSolSet B b ∩ ⋂ S ∈ Bsub, S).Nonempty := (Finset.mem_filter.mp hBsub).2
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rcases Finset.mem_filter.mp hJ with ⟨hJc, hJim⟩
    have hne : (realSolSet B b ∩ ⋂ S ∈ Bsub, S).Nonempty := by
      rw [← hJim, ← hinter J]
      exact (isCentralSubset_iff B b A a J).mp (Finset.mem_filter.mp hJc).2
    exact False.elim (hnot hne)
  rw [hbad, add_zero]
  refine Finset.sum_congr (by ext Bsub; simp) fun Bsub hBsub ↦ ?_
  rcases Finset.mem_filter.mp hBsub with ⟨hBsub_pow, hBsub_ne⟩
  let s_0 := Finset.univ.filter fun j : Fin m ↦ H j ∈ Bsub
  have hsub_eq :
      (Finset.univ.filter (IsCentralSubset B b A a)).filter (fun J ↦ J.image H = Bsub) =
        s_0.powerset.filter (fun J ↦ J.image H = Bsub) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, s_0]
    constructor
    · rintro ⟨_, rfl⟩
      refine ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem H hj⟩,
        rfl⟩
    · rintro ⟨hJs, hJim⟩
      refine ⟨?_, hJim⟩
      rw [isCentralSubset_iff, hinter J, hJim]; exact hBsub_ne
  rw [hsub_eq]
  have hterm_X : ∀ J ∈ s_0.powerset.filter (fun J ↦ J.image H = Bsub),
      Polynomial.C ((-1 : ℤ) ^ J.card) * Polynomial.X ^ (n - subRank B A J) =
        Polynomial.C ((-1 : ℤ) ^ J.card) *
          Polynomial.X ^ Module.finrank ℝ (vectorSpan ℝ (realSolSet B b ∩ ⋂ S ∈ Bsub, S)) := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨_, hJim⟩
    have hJc : IsCentralSubset B b A a J := by
      rw [isCentralSubset_iff, hinter J, hJim]; exact hBsub_ne
    rw [← hdim_eq J hJc, hJim]
  rw [Finset.sum_congr rfl hterm_X, ← Finset.sum_mul, ← map_sum]
  congr 2
  rw [sum_neg_one_pow_image_eq H Bsub s_0 (fun j hj ↦ (Finset.mem_filter.mp hj).2), ite_eq_left]
  intro S hS
  have hSA : S ∈ Aset := Finset.mem_powerset.mp hBsub_pow hS
  rcases Finset.mem_image.mp hSA with ⟨j, _, rfl⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩

/-- The induced affine hyperplane arrangement in `ker (B_ℝ)` obtained by translating by
`x₀ ∈ realSolSet B b`. -/
noncomputable def truncAffineArr {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (x₀ : Fin n → ℝ) :
    Fin m → (LinearMap.ker ((B.map (Int.cast : ℤ → ℝ)).mulVecLin) →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦
    ( { toFun := fun v ↦ ∑ k : Fin n, (A i k : ℝ) * v.1 k
        map_add' := fun u w ↦ by
          simp only [Submodule.coe_add, Pi.add_apply, mul_add, sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
            ← Finset.mul_sum] },
      (a i : ℝ) - ∑ k : Fin n, (A i k : ℝ) * x₀ k )

/-- Linear functional evaluation of `truncAffineArr`. -/
@[simp, grind =]
theorem truncAffineArr_apply_fst {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (x₀ : Fin n → ℝ) (i : Fin m)
    (v : LinearMap.ker ((B.map (Int.cast : ℤ → ℝ)).mulVecLin)) :
    (truncAffineArr B A a x₀ i).1 v = ∑ k : Fin n, (A i k : ℝ) * v.1 k := by
  rw [truncAffineArr]; rfl

/-- Constant offset evaluation of `truncAffineArr`. -/
@[simp, grind =]
theorem truncAffineArr_apply_snd {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (x₀ : Fin n → ℝ) (i : Fin m) :
    (truncAffineArr B A a x₀ i).2 = (a i : ℝ) - ∑ k : Fin n, (A i k : ℝ) * x₀ k := by
  rw [truncAffineArr]

/-- Membership criterion for hyperplanes of `truncAffineArr`. -/
theorem mem_affineHyperplaneSet_truncAffineArr_iff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (x₀ : Fin n → ℝ) (i : Fin m)
    (v : LinearMap.ker ((B.map (Int.cast : ℤ → ℝ)).mulVecLin)) :
    v ∈ HyperplaneArrangement.affineHyperplaneSet (truncAffineArr B A a x₀ i) ↔
      ∑ k : Fin n, (A i k : ℝ) * v.1 k = (a i : ℝ) - ∑ k : Fin n, (A i k : ℝ) * x₀ k := by
  rw [HyperplaneArrangement.mem_affineHyperplaneSet_iff, truncAffineArr_apply_fst,
    truncAffineArr_apply_snd]

/-- **Canonical HyperplaneArrangement bridge:** whenever $V(B, \bm b) \neq \emptyset$ (witnessed by
$x_0$) and no $H_i^{(B, \bm b)}$ equals the entire ambient space $V(B, \bm b)$,
`truncCharPoly B b A a` coincides with `HyperplaneArrangement.charPolyAffine` of `truncAffineArr`
via Rota's crosscut theorem. -/
theorem truncCharPoly_eq_charPolyAffine {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realSolSet B b)
    (hne_univ : ∀ i : Fin m,
      HyperplaneArrangement.affineHyperplaneSet (truncAffineArr B A a x₀ i) ≠ Set.univ) :
    truncCharPoly B b A a = HyperplaneArrangement.charPolyAffine (truncAffineArr B A a x₀) := by
  classical
  let V := LinearMap.ker ((B.map (Int.cast : ℤ → ℝ)).mulVecLin)
  let arr := truncAffineArr B A a x₀
  have hker_mem : ∀ v : Fin n → ℝ, x₀ + v ∈ realSolSet B b ↔ v ∈ V := fun v ↦ by
    rw [mem_realSolSet_iff] at hx₀ ⊢
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_add, hx₀, add_eq_left]
  have hmem_arr : ∀ (i : Fin m) (v : V),
      v ∈ HyperplaneArrangement.affineHyperplaneSet (arr i) ↔
        x₀ + v.1 ∈ truncSubspace B b A a {i} := fun i v ↦ by
    rw [HyperplaneArrangement.mem_affineHyperplaneSet_iff, mem_truncSubspace_iff]
    have hx₀v : B.map (Int.cast : ℤ → ℝ) *ᵥ (x₀ + v.1) = fun r ↦ (b r : ℝ) :=
      (mem_realSolSet_iff B b (x₀ + v.1)).mp ((hker_mem v.1).mpr v.2)
    simp only [arr, truncAffineArr, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_singleton,
      forall_eq, hx₀v, true_and, Pi.add_apply]
    have hsum : (∑ k : Fin n, (A i k : ℝ) * (x₀ k + v.1 k)) =
        (∑ k : Fin n, (A i k : ℝ) * x₀ k) + ∑ k : Fin n, (A i k : ℝ) * v.1 k := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsum]; constructor <;> intro h <;> linarith
  have hset_inter : ∀ J : Finset (Fin m),
      (fun v : V ↦ x₀ + v.1) '' (⋂ i ∈ J, HyperplaneArrangement.affineHyperplaneSet (arr i)) =
        truncSubspace B b A a J := by
    intro J; ext y
    simp only [Set.mem_image, Set.mem_iInter, mem_truncSubspace_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(mem_realSolSet_iff B b (x₀ + v.1)).mp ((hker_mem v.1).mpr v.2), fun j hj ↦ ?_⟩
      exact ((mem_truncSubspace_iff B b A a {j} (x₀ + v.1)).mp
        ((hmem_arr j v).mp (hv j hj))).2 j (Finset.mem_singleton_self j)
    · rintro ⟨hyB, hyJ⟩
      have hv_ker : y - x₀ ∈ V := (hker_mem (y - x₀)).mp (by simpa [add_sub_cancel] using hyB)
      refine ⟨⟨y - x₀, hv_ker⟩, fun j hj ↦ ?_, by simp⟩
      refine (hmem_arr j ⟨y - x₀, hv_ker⟩).mpr ((mem_truncSubspace_iff B b A a {j} _).mpr ?_)
      exact ⟨by simpa [add_sub_cancel] using hyB, fun k hk ↦ by
        rw [Finset.mem_singleton.mp hk]; simpa [add_sub_cancel] using hyJ j hj⟩
  have hnonzero_of_cent : ∀ {J : Finset (Fin m)}, IsCentralSubset B b A a J →
      ∀ i ∈ J, (arr i).1 ≠ 0 := by
    intro J hJ i hi hzero
    rcases (isCentralSubset_iff B b A a J).mp hJ with ⟨y, hy⟩
    have hy' : y ∈ (fun v : V ↦ x₀ + v.1) ''
        (⋂ j ∈ J, HyperplaneArrangement.affineHyperplaneSet (arr j)) := hset_inter J ▸ hy
    rcases hy' with ⟨v, hv, _⟩
    have hvi := Set.mem_iInter₂.mp hv i hi
    rw [HyperplaneArrangement.mem_affineHyperplaneSet_iff, hzero, LinearMap.zero_apply] at hvi
    apply hne_univ i
    ext w
    dsimp only [arr] at hzero hvi
    simp only [HyperplaneArrangement.mem_affineHyperplaneSet_iff, Set.mem_univ, iff_true]
    rw [hzero, LinearMap.zero_apply, hvi]
  have hcent_flat : ∀ {J : Finset (Fin m)} (hJ : IsCentralSubset B b A a J),
      (⋂ i ∈ J, HyperplaneArrangement.affineHyperplaneSet (arr i)) ∈
        HyperplaneArrangement.affineFlatFinset arr := by
    intro J hJ
    rw [HyperplaneArrangement.mem_affineFlatFinset_iff]
    refine ⟨?_, J, hnonzero_of_cent hJ, rfl⟩
    rcases (isCentralSubset_iff B b A a J).mp hJ with ⟨y, hy⟩
    have hy' : y ∈ (fun v : V ↦ x₀ + v.1) ''
        (⋂ j ∈ J, HyperplaneArrangement.affineHyperplaneSet (arr j)) := hset_inter J ▸ hy
    rcases hy' with ⟨v, hv, _⟩
    exact ⟨v, hv⟩
  let flatOf : ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
      HyperplaneArrangement.AffineFlat arr :=
    fun J hJ ↦ ⟨OrderDual.toDual (⋂ i ∈ J, HyperplaneArrangement.affineHyperplaneSet (arr i)),
      hcent_flat hJ⟩
  have hflat_dim : ∀ (J : Finset (Fin m)) (hJ : IsCentralSubset B b A a J),
      HyperplaneArrangement.affineFlatDim (flatOf J hJ) = n - subRank B A J := by
    intro J hJ
    let fMap : V →ᵃ[ℝ] Fin n → ℝ :=
      (AffineEquiv.vaddConst ℝ x₀).toAffineMap.comp V.subtype.toAffineMap
    have hvs : vectorSpan ℝ (truncSubspace B b A a J) =
        (vectorSpan ℝ (flatOf J hJ).set).map V.subtype := by
      have himg : truncSubspace B b A a J = fMap '' (flatOf J hJ).set := by
        rw [← hset_inter J]
        have hflat_set : (flatOf J hJ).set =
            ⋂ i ∈ J, HyperplaneArrangement.affineHyperplaneSet (arr i) := rfl
        rw [hflat_set]
        ext y
        simp [fMap, AffineMap.coe_comp, AffineEquiv.coe_toAffineMap,
          AffineEquiv.vaddConst_apply, vadd_eq_add, add_comm]
      have hlin : fMap.linear = V.subtype := by
        ext v k; simp [fMap]
      rw [himg, ← AffineMap.map_vectorSpan, hlin]
    rw [HyperplaneArrangement.affineFlatDim_def,
      (Submodule.equivMapOfInjective V.subtype (Submodule.injective_subtype V)
        (vectorSpan ℝ (flatOf J hJ).set)).finrank_eq,
      ← hvs, ← coe_truncAffineSubspace B b A a J, ← AffineSubspace.direction_eq_vectorSpan,
      finrank_direction_truncAffineSubspace B b A a hJ]
  let f : HyperplaneArrangement.AffineFlat arr → ℤ := fun Z ↦
    ∑ J : Finset (Fin m) with ∃ hJ : IsCentralSubset B b A a J, flatOf J hJ = Z,
      (-1 : ℤ) ^ J.card
  have hzeta : ∀ X : HyperplaneArrangement.AffineFlat arr,
      (if X = ⊥ then (1 : ℤ) else 0) = ∑ Z ∈ Finset.Iic X, f Z := by
    intro X
    let SX : Finset (Fin m) := Finset.univ.filter fun i ↦
      X.set ⊆ HyperplaneArrangement.affineHyperplaneSet (arr i)
    have hS_bot : SX = ∅ ↔ X = ⊥ := by
      constructor
      · intro hSX
        obtain ⟨_, T, _, hTX⟩ := HyperplaneArrangement.mem_affineFlatFinset_iff.mp X.2
        have hTS : T ⊆ SX := fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun v hv ↦ by
            have hv' : v ∈ ⋂ j ∈ T, HyperplaneArrangement.affineHyperplaneSet (arr j) := hTX ▸ hv
            exact Set.mem_iInter₂.mp hv' i hi⟩
        rw [hSX, Finset.subset_empty] at hTS
        subst hTS
        apply HyperplaneArrangement.AffineFlat.ext
        rw [HyperplaneArrangement.AffineFlat.set_bot, HyperplaneArrangement.AffineFlat.set_def,
          ← hTX]
        simp
      · rintro rfl
        rw [Finset.filter_eq_empty_iff]
        intro i _ hsub
        rw [HyperplaneArrangement.AffineFlat.set_bot] at hsub
        exact hne_univ i (Set.eq_univ_of_univ_subset hsub)
    have hsum_eq : ∑ Z ∈ Finset.Iic X, f Z = ∑ J ∈ SX.powerset, (-1 : ℤ) ^ J.card := by
      have hmaps : ∀ J ∈ SX.powerset, ∀ hJc : IsCentralSubset B b A a J,
          flatOf J hJc ∈ Finset.Iic X := by
        intro J hJ hJc
        rw [Finset.mem_Iic, HyperplaneArrangement.AffineFlat.le_iff]
        intro v hv
        exact Set.mem_iInter₂.mpr fun i hi ↦
          (Finset.mem_filter.mp ((Finset.mem_powerset.mp hJ) hi)).2 hv
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (s := SX.powerset) (t := Finset.Iic X)
        (g := fun J ↦ if hJ : IsCentralSubset B b A a J then flatOf J hJ else ⊥)
        (fun J hJ ↦ by
          have hJc : IsCentralSubset B b A a J := by
            rw [isCentralSubset_iff, ← hset_inter J]
            rcases X.set_nonempty with ⟨v, hv⟩
            exact ⟨x₀ + v.1, v, Set.mem_iInter₂.mpr fun i hi ↦
              (Finset.mem_filter.mp ((Finset.mem_powerset.mp hJ) hi)).2 hv, rfl⟩
          rw [dite_eq_left hJc]; exact hmaps J hJ hJc)]
      refine Finset.sum_congr rfl fun Z hZ ↦ ?_
      dsimp only [f]
      congr 1; ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hJSX, hflat⟩
        have hJc : IsCentralSubset B b A a J := by
          rw [isCentralSubset_iff, ← hset_inter J]
          rcases X.set_nonempty with ⟨v, hv⟩
          exact ⟨x₀ + v.1, v, Set.mem_iInter₂.mpr fun i hi ↦
            (Finset.mem_filter.mp (hJSX hi)).2 hv, rfl⟩
        rw [dite_eq_left hJc] at hflat
        exact ⟨hJc, hflat⟩
      · rintro ⟨hJc, rfl⟩
        have hZX : X.set ⊆ (flatOf J hJc).set :=
          HyperplaneArrangement.AffineFlat.le_iff.mp (Finset.mem_Iic.mp hZ)
        refine ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩, ?_⟩
        · exact Set.mem_iInter₂.mp (hZX hv) i hi
        · rw [dite_eq_left hJc]
    rw [hsum_eq, ← hS_bot]
    by_cases hSX : SX = ∅
    · rw [hSX, ite_eq_left rfl]; simp
    · rw [ite_eq_right hSX]
      have hne : SX.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSX
      have h0 : (∏ _i ∈ SX, ((-1 : ℤ) + 1)) = 0 := Finset.prod_eq_zero hne.choose_spec (by simp)
      have hprod := Finset.prod_add (fun _ ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ)) SX
      rw [h0] at hprod
      simpa using hprod
  have hf_mu := (IncidenceAlgebra.moebius_inversion_bot_iff
    (α := HyperplaneArrangement.AffineFlat arr) (M := ℤ)).mp hzeta
  have hf_eq : ∀ X : HyperplaneArrangement.AffineFlat (truncAffineArr B A a x₀),
      f X = HyperplaneArrangement.affineMobius (truncAffineArr B A a x₀) ⊥ X := by
    intro X
    rw [hf_mu X, HyperplaneArrangement.affineMobius_def]
    rw [Finset.sum_eq_single ⊥]
    · simp
    · intro Y _ hYne; simp [hYne]
    · intro hbot; exact False.elim (hbot (Finset.mem_Iic.mpr bot_le))
  rw [HyperplaneArrangement.charPolyAffine_def]
  simp_rw [← hf_eq]
  rw [truncCharPoly_def]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (IsCentralSubset B b A a))
    (t := Finset.univ)
    (g := fun J ↦ if hJ : IsCentralSubset B b A a J then flatOf J hJ else ⊥)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have heq_filt :
      (Finset.univ.filter (IsCentralSubset B b A a)).filter
        (fun J ↦ (if hJ : IsCentralSubset B b A a J then flatOf J hJ else ⊥) = X) =
      Finset.univ.filter fun J ↦ ∃ hJ : IsCentralSubset B b A a J, flatOf J hJ = X := by
    ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hJc, heq⟩ ↦ ⟨hJc, by rwa [dite_eq_left hJc] at heq⟩,
      fun ⟨hJc, heq⟩ ↦ ⟨hJc, by rwa [dite_eq_left hJc]⟩⟩
  rw [heq_filt, Finset.sum_congr rfl (f := fun J ↦
      Polynomial.C ((-1 : ℤ) ^ J.card) * Polynomial.X ^ (n - subRank B A J))
      (g := fun J ↦ Polynomial.C ((-1 : ℤ) ^ J.card) *
        Polynomial.X ^ HyperplaneArrangement.affineFlatDim X) ?_]
  · rw [← Finset.sum_mul, ← map_sum]
  · intro J hJ
    rcases (Finset.mem_filter.mp hJ).2 with ⟨hJc, rfl⟩
    rw [hflat_dim J hJc]

end CharPolyBridges

end Papers.arxiv_2601_02912
