module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2609_17742.MultConnection
public import Papers.arxiv_2609_17742.WeightFunction

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rank-One Weight Functions, Bethe Vectors, and Large-Twist Asymptotics

This module formalizes Appendices B.1--B.3 of Tarasov--Varchenko (`arXiv:2609.17742v2`):

1. **Appendix B.1 (`r = 1` rank-one functions)**: `phiOne`, `psiOne`, `tildePhiOne`,
   `tildePsiOne`, and exact bridges to `masterPhi`, `masterPsi`, `rankOneMulMonodromyT`, and
   `rankOneMulMonodromyZ`.
2. **Appendix B.2 (`r = 1` weight function and Bethe vector)**: `weightCoeffOne`, `weightVecOne`,
   `betheVecOne`, `betheVecOneCoord`, and exact bridges to `weightCoeffPart`, `weightVec`, and
   `weightSpaceBasis`.
3. **Appendix B.3 (Asymptotics as `\kappa \to \infty`)**:
   - Genericity conditions `IsGenericBasisParams` (`\eqref{B:ass}`) and their non-vacuity.
   - Holomorphic deformation of Bethe roots `y_i(\varepsilon)` and `u_i(\varepsilon)`
     (`exists_betheRoot_asymptotics`, `\eqref{BAE1}` and `\eqref{ass:t}`), pairwise distinctness,
     and nonvanishing of transition denominators.
   - Lemma `\ref{lem:B1}` (`prod_phiOne_isBigO`, `tendsto_prod_phiOne_zero`).
   - Lemma `\ref{lem:B2}` (`tendsto_weightCoeffOne`, `weightCoeffOne_eq_zero_of_gt`
     (`\eqref{B15}`), `weightCoeffOne_diag_eq`, `weightCoeffOne_diag_ne_zero` (`\eqref{B16}`)).
   - Corollary `\ref{cor:lim}` (`tendsto_betheVecOneCoord` (`\eqref{lim:I}`),
     `det_limitWeightMatrix_ne_zero`, `linearIndependent_limitWeightVecOne`,
     `basis_limitWeightVecOne`), together with asymptotic linear independence of the Bethe vectors.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open Filter Asymptotics
open scoped BigOperators Topology

/-! ### Part 1: Rank-One Functions, Weight Function, and Bethe Vector (`r = 1`) -/

section RankOneDefs
variable {n : ℕ}

/-- Rank-one transition function `\Phi_1(t; z)` for `r = 1` (eq. `\eqref{BPhi}`). -/
noncomputable def phiOne (μ : Fin n → ℂ) (κ p t : ℂ) (z : Fin n → ℂ) : ℂ :=
  κ * ∏ i : Fin n, (1 - μ i * (t / z i)) / (μ i - p * (t / z i))

theorem phiOne_def (μ : Fin n → ℂ) (κ p t : ℂ) (z : Fin n → ℂ) :
    phiOne μ κ p t z = κ * ∏ i : Fin n, (1 - μ i * (t / z i)) / (μ i - p * (t / z i)) := by rfl

/-- Rank-one transition function `\Psi_m(t; z)` for `r = 1` (eq. `\eqref{BPsi}`). -/
noncomputable def psiOne (μ : Fin n → ℂ) (p : ℂ) (m : Fin n) (t : ℂ) (z : Fin n → ℂ) : ℂ :=
  (μ m - t / z m) / (1 - μ m * (t / (p * z m)))

theorem psiOne_def (μ : Fin n → ℂ) (p : ℂ) (m : Fin n) (t : ℂ) (z : Fin n → ℂ) :
    psiOne μ p m t z = (μ m - t / z m) / (1 - μ m * (t / (p * z m))) := by rfl

/-- Rank-one monodromy function `\tilde\Phi_1(t; z)` for `r = 1` (eq. `\eqref{mo phi no}`). -/
noncomputable def tildePhiOne (μ : Fin n → ℂ) (κ : ℂ) (k : ℕ) (t : ℂ) (z : Fin n → ℂ) : ℂ :=
  κ ^ k * ∏ i : Fin n, (1 - μ i ^ k * (t ^ k / z i ^ k)) / (μ i ^ k - t ^ k / z i ^ k)

theorem tildePhiOne_def (μ : Fin n → ℂ) (κ : ℂ) (k : ℕ) (t : ℂ) (z : Fin n → ℂ) :
    tildePhiOne μ κ k t z =
      κ ^ k * ∏ i : Fin n, (1 - μ i ^ k * (t ^ k / z i ^ k)) / (μ i ^ k - t ^ k / z i ^ k) := by
  rfl

/-- Rank-one monodromy function `\tilde\Psi_m(t; z)` for `r = 1` (eq. `\eqref{mo psi no}`). -/
noncomputable def tildePsiOne (μ : Fin n → ℂ) (k : ℕ) (m : Fin n) (t : ℂ) (z : Fin n → ℂ) : ℂ :=
  (μ m ^ k - t ^ k / z m ^ k) / (1 - μ m ^ k * (t ^ k / z m ^ k))

theorem tildePsiOne_def (μ : Fin n → ℂ) (k : ℕ) (m : Fin n) (t : ℂ) (z : Fin n → ℂ) :
    tildePsiOne μ k m t z = (μ m ^ k - t ^ k / z m ^ k) / (1 - μ m ^ k * (t ^ k / z m ^ k)) := by
  rfl

/-- Bridge between `phiOne` and the general `r`-variable `masterPhi` at `r = 1`. -/
theorem phiOne_eq_masterPhi (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (t : Fin 1 → ℂ) (z : Fin n → ℂ) :
    phiOne μ κ p (t 0) z = masterPhi q μ κ p 0 t z := by
  rw [phiOne_def, masterPhi_def]
  have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext j; simp [Subsingleton.elim j 0]
  rw [hempty, Finset.prod_empty, mul_one]

/-- Bridge between `psiOne` and the general `r`-variable `masterPsi` at `r = 1`. -/
theorem psiOne_eq_masterPsi (μ : Fin n → ℂ) (p : ℂ) (m : Fin n) (t : Fin 1 → ℂ) (z : Fin n → ℂ) :
    psiOne μ p m (t 0) z = masterPsi μ p m t z := by
  rw [psiOne_def, masterPsi_def, Fin.prod_univ_one, mul_div_assoc]

/-- Bridge between `tildePhiOne` and `rankOneMulMonodromyT` of `masterPhi` at `r = 1`. -/
theorem tildePhiOne_eq_masterMonodromyPhi {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (t : Fin 1 → ℂ) (z : Fin n → ℂ) :
    tildePhiOne μ κ k (t 0) z = rankOneMulMonodromyT p k (masterPhi q μ κ p) 0 t z := by
  rw [masterMonodromyPhi_eq hp hk 0 t z (fun j hj ↦ absurd (Subsingleton.elim j 0) hj),
    tildePhiOne_def]
  have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext j; simp [Subsingleton.elim j 0]
  rw [hempty, Finset.prod_empty, mul_one]

/-- Bridge between `tildePsiOne` and `rankOneMulMonodromyZ` of `masterPsi` at `r = 1`. -/
theorem tildePsiOne_eq_masterMonodromyPsi {μ : Fin n → ℂ} {p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (m : Fin n) (t : Fin 1 → ℂ) (z : Fin n → ℂ) :
    tildePsiOne μ k m (t 0) z = rankOneMulMonodromyZ p k (masterPsi μ p) m t z := by
  rw [masterMonodromyPsi_eq hp hk m t z, tildePsiOne_def, Fin.prod_univ_one]

/-- Product of `k` multiplicative shifts of `phiOne` equals `tildePhiOne`. -/
theorem prod_range_phiOne_eq_tildePhiOne {μ : Fin n → ℂ} {κ p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (t : ℂ) (z : Fin n → ℂ) :
    ∏ c ∈ Finset.range k, phiOne μ κ p (p ^ c * t) z = tildePhiOne μ κ k t z := by
  have h := tildePhiOne_eq_masterMonodromyPhi (q := 1) (μ := μ) (κ := κ) hp hk (fun _ ↦ t) z
  rw [h, rankOneMulMonodromyT_apply]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← phiOne_eq_masterPhi 1 μ κ p (mulShift (fun _ : Fin 1 ↦ t) 0 (p ^ c)) z, mulShift_same]

/-- Product of `k` multiplicative shifts of `psiOne` equals `tildePsiOne`. -/
theorem prod_range_psiOne_eq_tildePsiOne {μ : Fin n → ℂ} {p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (m : Fin n) (t : ℂ) (z : Fin n → ℂ) :
    ∏ c ∈ Finset.range k, psiOne μ p m t (mulShift z m (p ^ c)) = tildePsiOne μ k m t z := by
  have h := tildePsiOne_eq_masterMonodromyPsi (μ := μ) hp hk m (fun _ ↦ t) z
  rw [h, rankOneMulMonodromyZ_apply]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← psiOne_eq_masterPsi μ p m (fun _ ↦ t) (mulShift z m (p ^ c))]

/-- Weight function coordinate `W_j(t; z)` for `r = 1` (eq. `\eqref{BW2}`). -/
noncomputable def weightCoeffOne (μ : Fin n → ℂ) (j : Fin n) (t : ℂ) (z : Fin n → ℂ) : ℂ :=
  (t / z j) *
    (∏ l ∈ Finset.univ.filter (fun l ↦ l < j), (1 - μ l * (t / z l))) *
    (∏ l ∈ Finset.univ.filter (fun l ↦ j < l), (μ l - t / z l))

theorem weightCoeffOne_def (μ : Fin n → ℂ) (j : Fin n) (t : ℂ) (z : Fin n → ℂ) :
    weightCoeffOne μ j t z =
      (t / z j) *
        (∏ l ∈ Finset.univ.filter (fun l ↦ l < j), (1 - μ l * (t / z l))) *
        (∏ l ∈ Finset.univ.filter (fun l ↦ j < l), (μ l - t / z l)) := by rfl

theorem weightCoeffOne_eq_weightSiteFactor (μ : Fin n → ℂ) (j : Fin n) (t : ℂ) (z : Fin n → ℂ) :
    weightCoeffOne μ j t z = weightSiteFactor μ j t z := by
  rw [weightCoeffOne_def, weightSiteFactor_def]

/-- Bridge between `weightCoeffOne` and the general partition-sum `weightCoeffPart` at `r = 1`. -/
theorem weightCoeffOne_eq_weightCoeffPart (q : ℂ) (μ : Fin n → ℂ) (j : Fin n)
    (t : Fin 1 → ℂ) (z : Fin n → ℂ) :
    weightCoeffOne μ j (t 0) z = weightCoeffPart q μ (finEquivWeightIdxOne n j) t z := by
  rw [weightCoeffPart_one, weightCoeffOne_eq_weightSiteFactor]

/-- Weight vector `W(t; z) = ∑_j W_j(t; z) f^{(j)}` in `WeightSpace q μ 1` (eq. `\eqref{BW1}`). -/
noncomputable def weightVecOne (q : ℂ) (μ : Fin n → ℂ) (t : ℂ) (z : Fin n → ℂ) :
    WeightSpace q μ 1 :=
  ∑ j : Fin n, weightCoeffOne μ j t z •
    (⟨vermaTensorVec q μ (Pi.single j 1),
      vermaTensorVec_mem_weightSpace (by simp)⟩ : WeightSpace q μ 1)

theorem weightVecOne_def (q : ℂ) (μ : Fin n → ℂ) (t : ℂ) (z : Fin n → ℂ) :
    weightVecOne q μ t z =
      ∑ j : Fin n, weightCoeffOne μ j t z •
        (⟨vermaTensorVec q μ (Pi.single j 1),
          vermaTensorVec_mem_weightSpace (by simp)⟩ : WeightSpace q μ 1) := by rfl

/-- Bridge between `weightVecOne` and the general `r`-variable `weightVec` at `r = 1`. -/
theorem weightVecOne_eq_weightVec (q : ℂ) (μ : Fin n → ℂ) (t : Fin 1 → ℂ) (z : Fin n → ℂ) :
    weightVecOne q μ (t 0) z = weightVec q μ t z := by
  rw [weightVecOne_def, weightVec_def, ← Equiv.sum_comp (finEquivWeightIdxOne n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightCoeffOne_eq_weightCoeffPart q μ j t z]
  congr 1; apply Subtype.ext; simp

/-- Coordinates of `weightVecOne` in `weightSpaceBasis` equal `weightCoeffOne`. -/
theorem weightSpaceBasis_repr_weightVecOne {q : ℂ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (t : ℂ) (z : Fin n → ℂ) (j : Fin n) :
    (weightSpaceBasis hq hμ 1).repr (weightVecOne q μ t z) (finEquivWeightIdxOne n j) =
      weightCoeffOne μ j t z := by
  have h1 := weightVecOne_eq_weightVec q μ (fun _ ↦ t) z
  rw [h1, weightSpaceBasis_repr_weightVec hq hμ, ← weightCoeffOne_eq_weightCoeffPart q μ j _ z]

/-- Bethe vector `I(t; z)` for `r = 1` in `WeightSpace q μ 1` (eq. `\eqref{mx1}`). -/
noncomputable def betheVecOne (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (k : ℕ)
    (t : ℂ) (z : Fin n → ℂ) : WeightSpace q μ 1 :=
  ∑ d ∈ Finset.range k,
    (∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * t) z) • weightVecOne q μ (p ^ d * t) z

theorem betheVecOne_def (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (k : ℕ) (t : ℂ) (z : Fin n → ℂ) :
    betheVecOne q μ κ p k t z =
      ∑ d ∈ Finset.range k,
        (∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * t) z) • weightVecOne q μ (p ^ d * t) z := by
  rfl

/-- Basis coordinate of `betheVecOne` along `f^{(j)}` (eq. `\eqref{mx1}` in `weightSpaceBasis`). -/
noncomputable def betheVecOneCoord (μ : Fin n → ℂ) (κ p : ℂ) (k : ℕ)
    (t : ℂ) (z : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∑ d ∈ Finset.range k,
    (∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * t) z) * weightCoeffOne μ j (p ^ d * t) z

theorem betheVecOneCoord_def (μ : Fin n → ℂ) (κ p : ℂ) (k : ℕ)
    (t : ℂ) (z : Fin n → ℂ) (j : Fin n) :
    betheVecOneCoord μ κ p k t z j =
      ∑ d ∈ Finset.range k,
        (∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * t) z) *
          weightCoeffOne μ j (p ^ d * t) z := by rfl

/-- Coordinates of `betheVecOne` in `weightSpaceBasis` equal `betheVecOneCoord`. -/
theorem weightSpaceBasis_repr_betheVecOne {q : ℂ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (k : ℕ) (t : ℂ) (z : Fin n → ℂ) (j : Fin n) :
    (weightSpaceBasis hq hμ 1).repr (betheVecOne q μ κ p k t z) (finEquivWeightIdxOne n j) =
      betheVecOneCoord μ κ p k t z j := by
  rw [betheVecOne_def, betheVecOneCoord_def, map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, weightSpaceBasis_repr_weightVecOne hq hμ]

/-- Expansion of `betheVecOne` in the weight-one basis. -/
theorem betheVecOne_eq_sum_basis {q : ℂ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (κ p : ℂ) (k : ℕ) (t : ℂ) (z : Fin n → ℂ) :
    betheVecOne q μ κ p k t z =
      ∑ j : Fin n, betheVecOneCoord μ κ p k t z j •
        weightSpaceBasis hq hμ 1 (finEquivWeightIdxOne n j) := by
  conv_lhs => rw [← (weightSpaceBasis hq hμ 1).sum_repr (betheVecOne q μ κ p k t z)]
  rw [← Equiv.sum_comp (finEquivWeightIdxOne n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightSpaceBasis_repr_betheVecOne hq hμ]

end RankOneDefs

/-! ### Part 2: Genericity Condition `\eqref{B:ass}` and Holomorphic Root Deformation -/

section GenericityAndRoots

/-- Genericity assumptions `\eqref{B:ass}` on `(\mu, z^0, k)` for the `r = 1` asymptotic basis
construction in Appendix B.3. -/
def IsGenericBasisParams {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) : Prop :=
  (∀ i, μ i ≠ 0) ∧
  (∀ i, z0 i ≠ 0) ∧
  (∀ i m : Fin n, μ m ^ k * z0 m ^ k ≠ (μ i ^ k)⁻¹ * z0 i ^ k) ∧
  (∀ i m : Fin n, i ≠ m → μ m ^ k * z0 i ^ k ≠ μ i ^ k * z0 m ^ k)

theorem isGenericBasisParams_def {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) :
    IsGenericBasisParams μ z0 k =
      ((∀ i, μ i ≠ 0) ∧
        (∀ i, z0 i ≠ 0) ∧
        (∀ i m : Fin n, μ m ^ k * z0 m ^ k ≠ (μ i ^ k)⁻¹ * z0 i ^ k) ∧
        (∀ i m : Fin n, i ≠ m → μ m ^ k * z0 i ^ k ≠ μ i ^ k * z0 m ^ k)) := by rfl

@[simp]
theorem isGenericBasisParams_iff {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) :
    IsGenericBasisParams μ z0 k ↔
      (∀ i, μ i ≠ 0) ∧
      (∀ i, z0 i ≠ 0) ∧
      (∀ i m : Fin n, μ m ^ k * z0 m ^ k ≠ (μ i ^ k)⁻¹ * z0 i ^ k) ∧
      (∀ i m : Fin n, i ≠ m → μ m ^ k * z0 i ^ k ≠ μ i ^ k * z0 m ^ k) := Iff.rfl

namespace IsGenericBasisParams
variable {n k : ℕ} {μ z0 : Fin n → ℂ}

theorem mu_ne_zero (h : IsGenericBasisParams μ z0 k) (i : Fin n) : μ i ≠ 0 := h.1 i

theorem z0_ne_zero (h : IsGenericBasisParams μ z0 k) (i : Fin n) : z0 i ≠ 0 := h.2.1 i

/-- Diagonal case `i = m` of `\eqref{B:ass}`: `\mu_m^{2k} \ne 1`. -/
theorem mu_pow_two_mul_ne_one (h : IsGenericBasisParams μ z0 k) (m : Fin n) :
    μ m ^ (2 * k) ≠ 1 := by
  intro h1
  apply h.2.2.1 m m
  have hsq : μ m ^ k * μ m ^ k = 1 := by
    rw [← pow_add, ← two_mul]; exact h1
  have hinv : (μ m ^ k)⁻¹ = μ m ^ k := inv_eq_of_mul_eq_one_right hsq
  rw [hinv]

/-- Nonvanishing of each factor of the RHS polynomial at the `i`-th limiting root `y_i^0`. -/
theorem rhs_factor_ne_zero (h : IsGenericBasisParams μ z0 k) (i m : Fin n) :
    μ m ^ k - ((μ i)⁻¹ * z0 i) ^ k / z0 m ^ k ≠ 0 := by
  intro h0
  apply h.2.2.1 i m
  have hzm : z0 m ^ k ≠ 0 := pow_ne_zero k (h.z0_ne_zero m)
  have heq : μ m ^ k = ((μ i)⁻¹ * z0 i) ^ k / z0 m ^ k := sub_eq_zero.mp h0
  have hmul : μ m ^ k * z0 m ^ k = ((μ i)⁻¹ * z0 i) ^ k := (eq_div_iff hzm).mp heq
  rw [hmul, mul_pow, inv_pow]

/-- Nonvanishing of each `m ≠ i` factor of the LHS polynomial at the `i`-th limiting root `y_i^0`.
-/
theorem lhs_factor_ne_zero (h : IsGenericBasisParams μ z0 k) {i m : Fin n} (him : i ≠ m) :
    1 - μ m ^ k * (((μ i)⁻¹ * z0 i) ^ k / z0 m ^ k) ≠ 0 := by
  intro h0
  apply h.2.2.2 i m him
  have hμi : μ i ^ k ≠ 0 := pow_ne_zero k (h.mu_ne_zero i)
  have hzm : z0 m ^ k ≠ 0 := pow_ne_zero k (h.z0_ne_zero m)
  have h1 : μ m ^ k * (((μ i)⁻¹ * z0 i) ^ k / z0 m ^ k) = 1 := (sub_eq_zero.mp h0).symm
  rw [mul_pow, inv_pow] at h1
  have h2 := congrArg (· * (μ i ^ k * z0 m ^ k)) h1
  have h3 : μ m ^ k * ((μ i ^ k)⁻¹ * z0 i ^ k / z0 m ^ k) * (μ i ^ k * z0 m ^ k) =
      μ m ^ k * z0 i ^ k := by field_simp [hμi, hzm]
  rw [h3, one_mul] at h2
  exact h2

/-- The limiting roots `y_i^0 = (\mu_i^{-1} z_i^0)^k` are pairwise distinct. -/
theorem root0_ne (h : IsGenericBasisParams μ z0 k) {i m : Fin n} (him : i ≠ m) :
    ((μ i)⁻¹ * z0 i) ^ k ≠ ((μ m)⁻¹ * z0 m) ^ k := by
  intro h0
  apply h.2.2.2 i m him
  have hμi : μ i ^ k ≠ 0 := pow_ne_zero k (h.mu_ne_zero i)
  have hμm : μ m ^ k ≠ 0 := pow_ne_zero k (h.mu_ne_zero m)
  rw [mul_pow, mul_pow, inv_pow, inv_pow] at h0
  have h1 := congrArg (· * (μ i ^ k * μ m ^ k)) h0
  field_simp [hμi, hμm] at h1
  rwa [mul_comm] at h1

/-- Nonvanishing of shifted transition denominators `\mu_m - p^c (\mu_i^{-1} z_i^0 / z_m^0)`
whenever `p^k = 1`. -/
theorem denom_shift_ne_zero (h : IsGenericBasisParams μ z0 k) {p : ℂ} (hp : p ^ k = 1)
    (c : ℕ) (i m : Fin n) :
    μ m - p ^ c * (((μ i)⁻¹ * z0 i) / z0 m) ≠ 0 := by
  intro h0
  apply h.rhs_factor_ne_zero i m
  have heq : μ m = p ^ c * (((μ i)⁻¹ * z0 i) / z0 m) := sub_eq_zero.mp h0
  have hpow : μ m ^ k = ((μ i)⁻¹ * z0 i) ^ k / z0 m ^ k := by
    calc μ m ^ k = (p ^ c * (((μ i)⁻¹ * z0 i) / z0 m)) ^ k := by rw [heq]
      _ = (p ^ k) ^ c * (((μ i)⁻¹ * z0 i) ^ k / z0 m ^ k) := by
          rw [mul_pow, div_pow, ← pow_mul, mul_comm c k, pow_mul]
      _ = ((μ i)⁻¹ * z0 i) ^ k / z0 m ^ k := by rw [hp, one_pow, one_mul]
  exact sub_eq_zero.mpr hpow

/-- Nonvanishing of `l > i` factors in `W_i(\mu_i^{-1} z_i^0; z^0)` (`\eqref{B16}`). -/
theorem weight_gt_factor_ne_zero (h : IsGenericBasisParams μ z0 k) (i l : Fin n) :
    μ l - (μ i)⁻¹ * (z0 i / z0 l) ≠ 0 := by
  have h0 := h.denom_shift_ne_zero (p := 1) (one_pow k) 0 i l
  simpa [mul_div_assoc] using h0

/-- Nonvanishing of `l < i` (in fact any `l ≠ i`) factors in `W_i(\mu_i^{-1} z_i^0; z^0)`. -/
theorem weight_lt_factor_ne_zero (h : IsGenericBasisParams μ z0 k) {i l : Fin n} (hil : i ≠ l) :
    1 - μ l * (μ i)⁻¹ * (z0 i / z0 l) ≠ 0 := by
  intro h0
  apply h.lhs_factor_ne_zero hil
  have heq : 1 = μ l * ((μ i)⁻¹ * z0 i / z0 l) := by
    have h1 := sub_eq_zero.mp h0
    rw [mul_assoc, ← mul_div_assoc] at h1
    exact h1
  have hpow : (1 : ℂ) = μ l ^ k * (((μ i)⁻¹ * z0 i) ^ k / z0 l ^ k) := by
    calc (1 : ℂ) = (1 : ℂ) ^ k := (one_pow k).symm
      _ = (μ l * ((μ i)⁻¹ * z0 i / z0 l)) ^ k := by rw [heq]
      _ = μ l ^ k * (((μ i)⁻¹ * z0 i) ^ k / z0 l ^ k) := by rw [mul_pow, div_pow]
  exact sub_eq_zero.mpr hpow

end IsGenericBasisParams

/-- Non-vacuity of `IsGenericBasisParams`: for every `n : ℕ` and `k > 0`, concrete parameters
`\mu_i = 2` and `z_i^0 = 3^i` satisfy `\eqref{B:ass}`. -/
theorem exists_isGenericBasisParams {n k : ℕ} (hk : 0 < k) :
    ∃ μ z0 : Fin n → ℂ, IsGenericBasisParams μ z0 k := by
  refine ⟨fun _ ↦ 2, fun i ↦ (3 : ℂ) ^ (i : ℕ), fun _ ↦ by norm_num,
    fun i ↦ pow_ne_zero _ (by norm_num), fun i m h ↦ ?_, fun i m him h ↦ ?_⟩
  · have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hmul : (2 : ℂ) ^ k * ((2 : ℂ) ^ k * ((3 : ℂ) ^ (m : ℕ)) ^ k) =
        ((3 : ℂ) ^ (i : ℕ)) ^ k := by
      have h' := congrArg ((2 : ℂ) ^ k * ·) h
      rwa [mul_inv_cancel_left₀ h2] at h'
    have hnat : 2 ^ k * (2 ^ k * (3 ^ (m : ℕ)) ^ k) = (3 ^ (i : ℕ)) ^ k := by
      exact_mod_cast hmul
    have heven : 2 ∣ 2 ^ k * (2 ^ k * (3 ^ (m : ℕ)) ^ k) :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _
    rw [hnat, ← pow_mul] at heven
    exact absurd (Nat.prime_two.dvd_of_dvd_pow heven) (by decide)
  · have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h3 : ((3 : ℂ) ^ (i : ℕ)) ^ k = ((3 : ℂ) ^ (m : ℕ)) ^ k := mul_left_cancel₀ h2 h
    have hnat : 3 ^ ((i : ℕ) * k) = 3 ^ ((m : ℕ) * k) := by
      have hnat' : (3 ^ (i : ℕ)) ^ k = (3 ^ (m : ℕ)) ^ k := by exact_mod_cast h3
      simpa [← pow_mul] using hnat'
    have hmul := (Nat.pow_right_injective (by omega : 1 < 3)) hnat
    exact him (Fin.ext (Nat.eq_of_mul_eq_mul_right hk hmul))

/-- Left-hand side polynomial of `\eqref{BAE1}` in the variable `y = t^k`. -/
noncomputable def bethePolyLHS {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (y : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - μ i ^ k * (y / z0 i ^ k))

theorem bethePolyLHS_def {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (y : ℂ) :
    bethePolyLHS μ z0 k y = ∏ i : Fin n, (1 - μ i ^ k * (y / z0 i ^ k)) := by rfl

/-- Right-hand side polynomial of `\eqref{BAE1}` in the variable `y = t^k`. -/
noncomputable def bethePolyRHS {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (y : ℂ) : ℂ :=
  ∏ i : Fin n, (μ i ^ k - y / z0 i ^ k)

theorem bethePolyRHS_def {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (y : ℂ) :
    bethePolyRHS μ z0 k y = ∏ i : Fin n, (μ i ^ k - y / z0 i ^ k) := by rfl

/-- Rational representation `\tilde\Phi_1(t; z^0) = \kappa^k P_{\mathrm{LHS}}(t^k) /
P_{\mathrm{RHS}}(t^k)`. -/
theorem tildePhiOne_eq_div_bethePoly {n : ℕ} (μ z0 : Fin n → ℂ) (κ : ℂ) (k : ℕ) (t : ℂ) :
    tildePhiOne μ κ k t z0 =
      κ ^ k * (bethePolyLHS μ z0 k (t ^ k) / bethePolyRHS μ z0 k (t ^ k)) := by
  rw [tildePhiOne_def, bethePolyLHS_def, bethePolyRHS_def, Finset.prod_div_distrib]

/-- The limiting root `y_i^0 = (\mu_i^{-1} z_i^0)^k` is a root of `bethePolyLHS`. -/
theorem bethePolyLHS_root0 {n k : ℕ} {μ z0 : Fin n → ℂ} (i : Fin n)
    (hμ : μ i ≠ 0) (hz : z0 i ≠ 0) :
    bethePolyLHS μ z0 k (((μ i)⁻¹ * z0 i) ^ k) = 0 := by
  rw [bethePolyLHS_def]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hμk : μ i ^ k ≠ 0 := pow_ne_zero k hμ
  have hzk : z0 i ^ k ≠ 0 := pow_ne_zero k hz
  rw [mul_pow, inv_pow, mul_div_cancel_right₀ _ hzk, mul_inv_cancel₀ hμk, sub_self]

/-- The RHS polynomial `bethePolyRHS` does not vanish at any limiting root `y_i^0`. -/
theorem bethePolyRHS_root0_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hgen : IsGenericBasisParams μ z0 k) (i : Fin n) :
    bethePolyRHS μ z0 k (((μ i)⁻¹ * z0 i) ^ k) ≠ 0 := by
  rw [bethePolyRHS_def]
  exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ hgen.rhs_factor_ne_zero i m

/-- Any function satisfying `u(\varepsilon) - u_0 = O(\varepsilon^k)` with `k > 0` tends to `u_0`
as `\varepsilon \to 0`. -/
theorem tendsto_of_sub_isBigO_pow {k : ℕ} (hk : 0 < k) {u : ℂ → ℂ} {u0 : ℂ}
    (hu : (fun ε ↦ u ε - u0) =O[nhds 0] (fun ε ↦ ε ^ k)) :
    Tendsto u (nhds 0) (nhds u0) := by
  have hpow : Tendsto (fun ε : ℂ ↦ ε ^ k) (nhds 0) (nhds 0) := by
    simpa [zero_pow hk.ne'] using (continuous_pow k).continuousAt (x := (0 : ℂ)) |>.tendsto
  have hsub : Tendsto (fun ε : ℂ ↦ u ε - u0) (nhds 0) (nhds 0) :=
    hu.trans_tendsto hpow
  simpa using hsub.add_const u0

private theorem analyticAt_bethePolyLHS {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (y : ℂ) :
    AnalyticAt ℂ (bethePolyLHS μ z0 k) y := by
  have heq : bethePolyLHS μ z0 k = fun w ↦ ∏ m : Fin n, (1 - μ m ^ k * (w / z0 m ^ k)) := rfl
  rw [heq]
  exact Finset.analyticAt_fun_prod Finset.univ fun m _ ↦
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id.div_const)

private theorem analyticAt_bethePolyRHS {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (y : ℂ) :
    AnalyticAt ℂ (bethePolyRHS μ z0 k) y := by
  have heq : bethePolyRHS μ z0 k = fun w ↦ ∏ m : Fin n, (μ m ^ k - w / z0 m ^ k) := rfl
  rw [heq]
  exact Finset.analyticAt_fun_prod Finset.univ fun m _ ↦
    analyticAt_const.sub analyticAt_id.div_const

private theorem hasStrictDerivAt_bethePolyLHS_root0 {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hgen : IsGenericBasisParams μ z0 k) (i : Fin n) :
    let y0 := ((μ i)⁻¹ * z0 i) ^ k
    HasStrictDerivAt (bethePolyLHS μ z0 k)
      (-(μ i ^ k / z0 i ^ k) *
        ∏ m ∈ Finset.univ.erase i, (1 - μ m ^ k * (y0 / z0 m ^ k))) y0 := by
  intro y0
  let g1 : ℂ → ℂ := fun y ↦ 1 - μ i ^ k * (y / z0 i ^ k)
  let g2 : ℂ → ℂ := fun y ↦ ∏ m ∈ Finset.univ.erase i, (1 - μ m ^ k * (y / z0 m ^ k))
  have hsplit : bethePolyLHS μ z0 k = g1 * g2 := by
    funext y
    simp only [Pi.mul_apply, g1, g2]
    rw [bethePolyLHS_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hg1_zero : g1 y0 = 0 := by
    dsimp only [g1, y0]
    have hμk : μ i ^ k ≠ 0 := pow_ne_zero k (hgen.mu_ne_zero i)
    have hzk : z0 i ^ k ≠ 0 := pow_ne_zero k (hgen.z0_ne_zero i)
    rw [mul_pow, inv_pow, mul_div_cancel_right₀ _ hzk, mul_inv_cancel₀ hμk, sub_self]
  have hg1_deriv : HasStrictDerivAt g1 (-(μ i ^ k / z0 i ^ k)) y0 := by
    have h1 : HasStrictDerivAt (fun y : ℂ ↦ 1 - (μ i ^ k / z0 i ^ k) * y)
        (0 - (μ i ^ k / z0 i ^ k) * 1) y0 :=
      (hasStrictDerivAt_const y0 (1 : ℂ)).sub
        ((hasStrictDerivAt_id y0).const_mul (μ i ^ k / z0 i ^ k))
    have hfun : g1 = fun y : ℂ ↦ 1 - (μ i ^ k / z0 i ^ k) * y := by
      funext y; dsimp only [g1]; ring
    rw [hfun]
    simpa using h1
  have hg2_an : AnalyticAt ℂ g2 y0 :=
    Finset.analyticAt_fun_prod (Finset.univ.erase i) fun m _ ↦
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id.div_const)
  have hmul := hg1_deriv.mul hg2_an.hasStrictDerivAt
  rw [hg1_zero, zero_mul, add_zero] at hmul
  rw [hsplit]
  exact hmul

private theorem exists_single_betheRoot_asymptotics {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hk : 0 < k) (hgen : IsGenericBasisParams μ z0 k) (i : Fin n) :
    ∃ (yi ui : ℂ → ℂ),
      AnalyticAt ℂ yi 0 ∧ AnalyticAt ℂ ui 0 ∧
      (∀ᶠ ε in nhds (0 : ℂ),
        bethePolyLHS μ z0 k (yi ε) = ε ^ k * bethePolyRHS μ z0 k (yi ε) ∧
        bethePolyRHS μ z0 k (yi ε) ≠ 0 ∧
        ui ε ^ k = yi ε) ∧
      ((fun ε ↦ yi ε - ((μ i)⁻¹ * z0 i) ^ k) =O[nhds 0] (fun ε ↦ ε ^ k)) ∧
      ((fun ε ↦ ui ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ, tildePhiOne μ ε⁻¹ k (ui ε) z0 = 1) := by
  set u0 : ℂ := (μ i)⁻¹ * z0 i
  set y0 : ℂ := u0 ^ k
  set F : ℂ → ℂ := fun y ↦ bethePolyLHS μ z0 k y / bethePolyRHS μ z0 k y
  have hL0 : bethePolyLHS μ z0 k y0 = 0 :=
    bethePolyLHS_root0 i (hgen.mu_ne_zero i) (hgen.z0_ne_zero i)
  have hR0 : bethePolyRHS μ z0 k y0 ≠ 0 := bethePolyRHS_root0_ne_zero hgen i
  have hF0 : F y0 = 0 := by simp [F, hL0]
  have hFan : AnalyticAt ℂ F y0 :=
    (analyticAt_bethePolyLHS μ z0 k y0).div (analyticAt_bethePolyRHS μ z0 k y0) hR0
  have hLderiv := hasStrictDerivAt_bethePolyLHS_root0 hgen i
  have hRderiv := (analyticAt_bethePolyRHS μ z0 k y0).hasStrictDerivAt
  have hFderiv := hLderiv.div hRderiv hR0
  set L' : ℂ := -(μ i ^ k / z0 i ^ k) *
    ∏ m ∈ Finset.univ.erase i, (1 - μ m ^ k * (y0 / z0 m ^ k))
  have hL'_ne : L' ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero k (hgen.mu_ne_zero i))
      (pow_ne_zero k (hgen.z0_ne_zero i)))) ?_
    exact Finset.prod_ne_zero_iff.mpr fun m hm ↦
      hgen.lhs_factor_ne_zero (Finset.mem_erase.mp hm).1.symm
  have hderivF_eq : deriv F y0 = (L' * bethePolyRHS μ z0 k y0 -
      bethePolyLHS μ z0 k y0 * deriv (bethePolyRHS μ z0 k) y0) /
      bethePolyRHS μ z0 k y0 ^ 2 := hFderiv.hasDerivAt.deriv
  have hF'_ne : deriv F y0 ≠ 0 := by
    rw [hderivF_eq, hL0, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero hL'_ne hR0) (pow_ne_zero 2 hR0)
  let g : ℂ → ℂ := hFan.hasStrictDerivAt.localInverse F (deriv F y0) y0 hF'_ne
  have hg_an : AnalyticAt ℂ g 0 := by
    simpa [g, hF0] using hFan.analyticAt_localInverse hF'_ne
  have hg0 : g 0 = y0 := by
    have h := HasStrictFDerivAt.localInverse_apply_image
      (hFan.hasStrictDerivAt.hasStrictFDerivAt_equiv hF'_ne)
    simpa [g, hF0] using h
  have hg_inv : ∀ᶠ w in nhds (0 : ℂ), F (g w) = w := by
    simpa [g, hF0] using hFan.hasStrictDerivAt.eventually_right_inverse (hf' := hF'_ne)
  have hg_bigO : (fun w : ℂ ↦ g w - y0) =O[nhds 0] (fun w : ℂ ↦ w) := by
    have hsd : HasStrictDerivAt g (deriv F y0)⁻¹ 0 := by
      simpa [g, hF0] using hFan.hasStrictDerivAt.to_localInverse (hf' := hF'_ne)
    simpa [hg0] using hsd.hasDerivAt.isBigO_sub
  let yi : ℂ → ℂ := fun ε ↦ g (ε ^ k)
  have hpow_an : AnalyticAt ℂ (fun ε : ℂ ↦ ε ^ k) 0 := analyticAt_id.pow k
  have hpow0 : Tendsto (fun ε : ℂ ↦ ε ^ k) (nhds 0) (nhds 0) := by
    simpa [zero_pow hk.ne'] using (continuous_pow k).continuousAt (x := (0 : ℂ)) |>.tendsto
  have hg_an' : AnalyticAt ℂ g ((fun ε : ℂ ↦ ε ^ k) 0) := by
    simpa [zero_pow hk.ne'] using hg_an
  have hyi_an : AnalyticAt ℂ yi 0 := hg_an'.comp (f := fun ε : ℂ ↦ ε ^ k) hpow_an
  have hyi0 : yi 0 = y0 := by simp [yi, zero_pow hk.ne', hg0]
  have hyi_tend : Tendsto yi (nhds 0) (nhds y0) := by
    simpa [hyi0] using hyi_an.continuousAt.tendsto
  have hyi_F : ∀ᶠ ε in nhds (0 : ℂ), F (yi ε) = ε ^ k := hpow0.eventually hg_inv
  have hyi_Rne : ∀ᶠ ε in nhds (0 : ℂ), bethePolyRHS μ z0 k (yi ε) ≠ 0 :=
    ((analyticAt_bethePolyRHS μ z0 k y0).continuousAt.tendsto.comp hyi_tend).eventually_ne hR0
  have hyi_bigO : (fun ε ↦ yi ε - y0) =O[nhds 0] (fun ε ↦ ε ^ k) :=
    hg_bigO.comp_tendsto hpow0
  let P : ℂ → ℂ := fun u ↦ u ^ k
  have hPan : AnalyticAt ℂ P u0 := analyticAt_id.pow k
  have hPderiv : HasStrictDerivAt P ((k : ℂ) * u0 ^ (k - 1)) u0 := hasStrictDerivAt_pow k u0
  have hP'_ne : deriv P u0 ≠ 0 := by
    rw [hPderiv.hasDerivAt.deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne')
      (pow_ne_zero (k - 1) (mul_ne_zero (inv_ne_zero (hgen.mu_ne_zero i)) (hgen.z0_ne_zero i)))
  let h : ℂ → ℂ := hPan.hasStrictDerivAt.localInverse P (deriv P u0) u0 hP'_ne
  have hh_an : AnalyticAt ℂ h y0 := by
    simpa [h, P, y0] using hPan.analyticAt_localInverse hP'_ne
  have hh0 : h y0 = u0 := by simp [h, P, y0]
  have hh_inv : ∀ᶠ y in nhds y0, h y ^ k = y := by
    simpa [h, P, y0] using hPan.hasStrictDerivAt.eventually_right_inverse (hf' := hP'_ne)
  have hh_bigO : (fun y ↦ h y - u0) =O[nhds y0] (fun y ↦ y - y0) := by
    have hsd : HasStrictDerivAt h (deriv P u0)⁻¹ y0 := by
      simpa [h, P, y0] using hPan.hasStrictDerivAt.to_localInverse (hf' := hP'_ne)
    simpa [hh0] using hsd.hasDerivAt.isBigO_sub
  let ui : ℂ → ℂ := fun ε ↦ h (yi ε)
  have hh_an' : AnalyticAt ℂ h (yi 0) := by simpa [hyi0] using hh_an
  have hui_an : AnalyticAt ℂ ui 0 := hh_an'.comp hyi_an
  have hui_pow : ∀ᶠ ε in nhds (0 : ℂ), ui ε ^ k = yi ε := hyi_tend.eventually hh_inv
  have hui_bigO : (fun ε ↦ ui ε - u0) =O[nhds 0] (fun ε ↦ ε ^ k) :=
    (hh_bigO.comp_tendsto hyi_tend).trans hyi_bigO
  have hmain : ∀ᶠ ε in nhds (0 : ℂ),
      bethePolyLHS μ z0 k (yi ε) = ε ^ k * bethePolyRHS μ z0 k (yi ε) ∧
      bethePolyRHS μ z0 k (yi ε) ≠ 0 ∧
      ui ε ^ k = yi ε := by
    filter_upwards [hyi_F, hyi_Rne, hui_pow] with ε hFε hRε hpowε
    refine ⟨?_, hRε, hpowε⟩
    exact (div_eq_iff hRε).mp hFε
  have hBAE : ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ, tildePhiOne μ ε⁻¹ k (ui ε) z0 = 1 := by
    have hmainW := nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)) hmain
    have hne0 : ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ, ε ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hmainW, hne0] with ε ⟨hpoly, hRε, hpowε⟩ hε
    rw [tildePhiOne_eq_div_bethePoly, hpowε, hpoly, mul_div_cancel_right₀ _ hRε, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero k hε)]
  exact ⟨yi, ui, hyi_an, hui_an, hmain, hyi_bigO, hui_bigO, hBAE⟩

/-- Holomorphic root deformation for `\eqref{BAE1}` and `\eqref{ass:t}` (Appendix B.3):
under `\eqref{B:ass}` and `0 < k`, the `n` simple roots `y_i^0 = (\mu_i^{-1} z_i^0)^k` deform
holomorphically into branches `y_i(\varepsilon) = y_i^0 + O(\varepsilon^k)` with `k`-th roots
`u_i(\varepsilon) = \mu_i^{-1} z_i^0 + O(\varepsilon^k)` solving `\eqref{BAE}`. -/
theorem exists_betheRoot_asymptotics {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hk : 0 < k) (hgen : IsGenericBasisParams μ z0 k) :
    ∃ (y u : Fin n → ℂ → ℂ),
      (∀ i, AnalyticAt ℂ (y i) 0 ∧ AnalyticAt ℂ (u i) 0) ∧
      (∀ i, ∀ᶠ ε in nhds (0 : ℂ),
        bethePolyLHS μ z0 k (y i ε) = ε ^ k * bethePolyRHS μ z0 k (y i ε) ∧
        bethePolyRHS μ z0 k (y i ε) ≠ 0 ∧
        u i ε ^ k = y i ε) ∧
      (∀ i, (fun ε ↦ y i ε - ((μ i)⁻¹ * z0 i) ^ k) =O[nhds 0] (fun ε ↦ ε ^ k)) ∧
      (∀ i, (fun ε ↦ u i ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) ∧
      (∀ i, ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ, tildePhiOne μ ε⁻¹ k (u i ε) z0 = 1) := by
  choose y u hyan huan hmain hyO huO hBAE using
    fun i ↦ exists_single_betheRoot_asymptotics hk hgen i
  exact ⟨y, u, fun i ↦ ⟨hyan i, huan i⟩, hmain, hyO, huO, hBAE⟩

/-- Pairwise distinctness of the deformed roots `y_i(\varepsilon)` and `u_i(\varepsilon)` for
sufficiently small `\varepsilon`. -/
theorem eventually_betheRoots_injective {n k : ℕ} {μ z0 : Fin n → ℂ}
    {y u : Fin n → ℂ → ℂ} (hgen : IsGenericBasisParams μ z0 k)
    (hy : ∀ i, Tendsto (y i) (nhds 0) (nhds (((μ i)⁻¹ * z0 i) ^ k)))
    (hpow : ∀ i, ∀ᶠ ε in nhds (0 : ℂ), u i ε ^ k = y i ε) :
    ∀ᶠ ε in nhds (0 : ℂ),
      Function.Injective (fun i ↦ y i ε) ∧ Function.Injective (fun i ↦ u i ε) := by
  have hpair : ∀ i m : Fin n, ∀ᶠ ε in nhds (0 : ℂ), i ≠ m → y i ε ≠ y m ε := fun i m ↦ by
    by_cases him : i = m
    · exact Eventually.of_forall fun _ h ↦ absurd him h
    · have hne : Tendsto (fun ε ↦ y i ε - y m ε) (nhds 0)
          (nhds (((μ i)⁻¹ * z0 i) ^ k - ((μ m)⁻¹ * z0 m) ^ k)) := (hy i).sub (hy m)
      have hsub := hne.eventually_ne (sub_ne_zero.mpr (hgen.root0_ne him))
      exact hsub.mono fun ε hε _ ↦ sub_ne_zero.mp hε
  have hall_y : ∀ᶠ ε in nhds (0 : ℂ), ∀ i m : Fin n, i ≠ m → y i ε ≠ y m ε :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun m ↦ hpair i m
  have hall_pow : ∀ᶠ ε in nhds (0 : ℂ), ∀ i : Fin n, u i ε ^ k = y i ε :=
    eventually_all.mpr hpow
  filter_upwards [hall_y, hall_pow] with ε hyε hpowε
  refine ⟨fun i m h ↦ by_contra fun him ↦ hyε i m him h,
    fun i m h ↦ by_contra fun him ↦ hyε i m him ?_⟩
  rw [← hpowε i, ← hpowε m]
  exact congrArg (· ^ k) h

/-- Nonvanishing of all shifted transition denominators `\mu_m - p^{a+1} u(\varepsilon) / z_m^0`
for `a < k` and sufficiently small `\varepsilon`. -/
theorem eventually_phiOne_denom_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ} {u : ℂ → ℂ}
    {i : Fin n} (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : Tendsto u (nhds 0) (nhds ((μ i)⁻¹ * z0 i))) :
    ∀ᶠ ε in nhds (0 : ℂ),
      ∀ a ∈ Finset.range k, ∀ m : Fin n, μ m - p ^ (a + 1) * (u ε / z0 m) ≠ 0 := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all]
  intro m
  have htend : Tendsto (fun ε ↦ μ m - p ^ (a + 1) * (u ε / z0 m)) (nhds 0)
      (nhds (μ m - p ^ (a + 1) * (((μ i)⁻¹ * z0 i) / z0 m))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (hu.div_const (z0 m)))
  exact htend.eventually_ne (hgen.denom_shift_ne_zero hp (a + 1) i m)

/-- Nonvanishing of all monodromy factors `1 - \mu_m^k u(\varepsilon)^k / (z_m^0)^k` and
`\mu_m^k - u(\varepsilon)^k / (z_m^0)^k` for sufficiently small `\varepsilon \ne 0`. -/
theorem eventually_tildePsiOne_denom_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ} {y u : ℂ → ℂ}
    (hpoly : ∀ᶠ ε in nhds (0 : ℂ),
      bethePolyLHS μ z0 k (y ε) = ε ^ k * bethePolyRHS μ z0 k (y ε) ∧
      bethePolyRHS μ z0 k (y ε) ≠ 0 ∧
      u ε ^ k = y ε) :
    ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ,
      ∀ m : Fin n,
        1 - μ m ^ k * (u ε ^ k / z0 m ^ k) ≠ 0 ∧ μ m ^ k - u ε ^ k / z0 m ^ k ≠ 0 := by
  have hpolyW := nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)) hpoly
  have hne0 : ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ, ε ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hpolyW, hne0] with ε ⟨hLHS, hRHS, hpow⟩ hε m
  have hLHS_ne : bethePolyLHS μ z0 k (y ε) ≠ 0 := by
    rw [hLHS]; exact mul_ne_zero (pow_ne_zero k hε) hRHS
  rw [hpow]
  rw [bethePolyLHS_def, Finset.prod_ne_zero_iff] at hLHS_ne
  rw [bethePolyRHS_def, Finset.prod_ne_zero_iff] at hRHS
  exact ⟨hLHS_ne m (Finset.mem_univ m), hRHS m (Finset.mem_univ m)⟩

end GenericityAndRoots

/-! ### Part 3: Lemma `\ref{lem:B1}`, Lemma `\ref{lem:B2}`, and Corollary `\ref{cor:lim}` -/

section AsymptoticLemmas

/-- First step of Lemma `\ref{lem:B1}`: `\Phi_1(u_i(\varepsilon); z^0) = O(\varepsilon^{k-1})`
as `\varepsilon \to 0`, `\varepsilon \ne 0`. -/
theorem phiOne_zero_isBigO {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ} {u : ℂ → ℂ} {i : Fin n}
    (hk : 1 ≤ k) (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : (fun ε ↦ u ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) :
    (fun ε ↦ phiOne μ ε⁻¹ p (u ε) z0) =O[nhdsWithin 0 {0}ᶜ] (fun ε ↦ ε ^ (k - 1)) := by
  have hu_tend : Tendsto u (nhds 0) (nhds ((μ i)⁻¹ * z0 i)) :=
    tendsto_of_sub_isBigO_pow hk hu
  have hden_tend : ∀ m : Fin n,
      Tendsto (fun ε ↦ μ m - p * (u ε / z0 m)) (nhds 0)
        (nhds (μ m - p * (((μ i)⁻¹ * z0 i) / z0 m))) := fun m ↦
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (hu_tend.div_const (z0 m)))
  have hden_ne : ∀ m : Fin n, μ m - p * (((μ i)⁻¹ * z0 i) / z0 m) ≠ 0 := fun m ↦ by
    simpa [pow_one] using hgen.denom_shift_ne_zero hp 1 i m
  have hnum_i : (fun ε ↦ 1 - μ i * (u ε / z0 i)) =O[nhds 0] (fun ε ↦ ε ^ k) := by
    have heq : (fun ε ↦ 1 - μ i * (u ε / z0 i)) =
        fun ε ↦ -(μ i / z0 i) * (u ε - (μ i)⁻¹ * z0 i) := by
      funext ε
      have hμi := hgen.mu_ne_zero i
      have hzi := hgen.z0_ne_zero i
      field_simp [hμi, hzi]
      ring
    rw [heq]
    exact hu.const_mul_left (-(μ i / z0 i))
  have hinv_i : (fun ε ↦ (μ i - p * (u ε / z0 i))⁻¹) =O[nhds 0] (fun _ ↦ (1 : ℂ)) :=
    ((hden_tend i).inv₀ (hden_ne i)).isBigO_one ℂ
  have hfac_i :
      (fun ε ↦ (1 - μ i * (u ε / z0 i)) / (μ i - p * (u ε / z0 i))) =O[nhds 0]
        (fun ε ↦ ε ^ k) := by
    simpa only [div_eq_mul_inv, mul_one] using hnum_i.mul hinv_i
  have hrest_tend :
      Tendsto (fun ε ↦ ∏ m ∈ Finset.univ.erase i,
          (1 - μ m * (u ε / z0 m)) / (μ m - p * (u ε / z0 m))) (nhds 0)
        (nhds (∏ m ∈ Finset.univ.erase i,
          (1 - μ m * (((μ i)⁻¹ * z0 i) / z0 m)) / (μ m - p * (((μ i)⁻¹ * z0 i) / z0 m)))) := by
    refine tendsto_finsetProd (Finset.univ.erase i) fun m _ ↦ ?_
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hu_tend.div_const (z0 m)))).div
      (hden_tend m) (hden_ne m)
  have hprod :
      (fun ε ↦ ∏ m : Fin n, (1 - μ m * (u ε / z0 m)) / (μ m - p * (u ε / z0 m))) =O[nhds 0]
        (fun ε ↦ ε ^ k) := by
    have hsplit :
        (fun ε ↦ ∏ m : Fin n, (1 - μ m * (u ε / z0 m)) / (μ m - p * (u ε / z0 m))) =
          fun ε ↦ ((1 - μ i * (u ε / z0 i)) / (μ i - p * (u ε / z0 i))) *
            ∏ m ∈ Finset.univ.erase i,
              (1 - μ m * (u ε / z0 m)) / (μ m - p * (u ε / z0 m)) := by
      funext ε
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [hsplit]
    simpa only [mul_one] using hfac_i.mul (hrest_tend.isBigO_one ℂ)
  have hmul : (fun ε ↦ phiOne μ ε⁻¹ p (u ε) z0) =O[nhdsWithin 0 {0}ᶜ]
      (fun ε ↦ ε⁻¹ * ε ^ k) := by
    have hfun : (fun ε ↦ phiOne μ ε⁻¹ p (u ε) z0) =
        fun ε ↦ ε⁻¹ * ∏ m : Fin n, (1 - μ m * (u ε / z0 m)) / (μ m - p * (u ε / z0 m)) := by
      funext ε; rw [phiOne_def]
    rw [hfun]
    exact (isBigO_refl (fun ε : ℂ ↦ ε⁻¹) _).mul (hprod.mono nhdsWithin_le_nhds)
  refine hmul.congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk_eq, pow_succ']
  rw [inv_mul_cancel_left₀ hε]

/-- Second step of Lemma `\ref{lem:B1}`: for every `a : ℕ`,
`\Phi_1(p^a u_i(\varepsilon); z^0) = O(\varepsilon^{-1})` as `\varepsilon \to 0`,
`\varepsilon \ne 0`. -/
theorem phiOne_shift_isBigO {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ} {u : ℂ → ℂ} {i : Fin n}
    (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : Tendsto u (nhds 0) (nhds ((μ i)⁻¹ * z0 i))) (a : ℕ) :
    (fun ε ↦ phiOne μ ε⁻¹ p (p ^ a * u ε) z0) =O[nhdsWithin 0 {0}ᶜ] (fun ε ↦ ε⁻¹) := by
  have hprod_tend :
      Tendsto (fun ε ↦ ∏ m : Fin n,
          (1 - μ m * (p ^ a * u ε / z0 m)) / (μ m - p * (p ^ a * u ε / z0 m))) (nhds 0)
        (nhds (∏ m : Fin n,
          (1 - μ m * (p ^ a * ((μ i)⁻¹ * z0 i) / z0 m)) /
            (μ m - p * (p ^ a * ((μ i)⁻¹ * z0 i) / z0 m)))) := by
    refine tendsto_finsetProd Finset.univ fun m _ ↦ ?_
    have hnum : Tendsto (fun ε ↦ 1 - μ m * (p ^ a * u ε / z0 m)) (nhds 0)
        (nhds (1 - μ m * (p ^ a * ((μ i)⁻¹ * z0 i) / z0 m))) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hu).div_const (z0 m)))
    have hden : Tendsto (fun ε ↦ μ m - p * (p ^ a * u ε / z0 m)) (nhds 0)
        (nhds (μ m - p * (p ^ a * ((μ i)⁻¹ * z0 i) / z0 m))) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hu).div_const (z0 m)))
    have hne : μ m - p * (p ^ a * ((μ i)⁻¹ * z0 i) / z0 m) ≠ 0 := by
      have h0 := hgen.denom_shift_ne_zero hp (a + 1) i m
      convert h0 using 1
      rw [pow_succ']
      ring
    exact hnum.div hden hne
  have hfun : (fun ε ↦ phiOne μ ε⁻¹ p (p ^ a * u ε) z0) =
      fun ε ↦ ε⁻¹ * ∏ m : Fin n,
        (1 - μ m * (p ^ a * u ε / z0 m)) / (μ m - p * (p ^ a * u ε / z0 m)) := by
    funext ε; rw [phiOne_def]
  rw [hfun]
  simpa only [mul_one] using
    (isBigO_refl (fun ε : ℂ ↦ ε⁻¹) (nhdsWithin 0 {0}ᶜ)).mul
      ((hprod_tend.isBigO_one ℂ).mono nhdsWithin_le_nhds)

/-- Remark in the proof of Lemma `\ref{lem:B1}`: for a primitive `k`-th root of unity `p` and
`1 ≤ a < k`, the `i`-th numerator factor at `p^a \mu_i^{-1} z_i^0` equals `1 - p^a ≠ 0`. -/
theorem phiOne_num_limit_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    (hp : IsPrimitiveRoot p k) (i : Fin n) (hμ : μ i ≠ 0) (hz : z0 i ≠ 0)
    {a : ℕ} (ha1 : 1 ≤ a) (hak : a < k) :
    1 - μ i * (p ^ a * ((μ i)⁻¹ * z0 i) / z0 i) ≠ 0 := by
  have heq : 1 - μ i * (p ^ a * ((μ i)⁻¹ * z0 i) / z0 i) = 1 - p ^ a := by
    field_simp [hμ, hz]
  rw [heq]
  exact sub_ne_zero.mpr (hp.pow_ne_one_of_pos_of_lt (by omega) hak).symm

/-- **Lemma `\ref{lem:B1}`** (asymptotic order): for `1 ≤ d ≤ k`,
`\prod_{a=0}^{d-1} \Phi_1(p^a u_i(\varepsilon); z^0) = O(\varepsilon^{k-d})` as `\varepsilon \to 0`,
`\varepsilon \ne 0`. -/
theorem prod_phiOne_isBigO {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ} {u : ℂ → ℂ} {i : Fin n}
    (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : (fun ε ↦ u ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k))
    {d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    (fun ε ↦ ∏ a ∈ Finset.range d, phiOne μ ε⁻¹ p (p ^ a * u ε) z0) =O[nhdsWithin 0 {0}ᶜ]
      (fun ε ↦ ε ^ (k - d)) := by
  have hk1 : 1 ≤ k := le_trans hd1 hdk
  have hu_tend : Tendsto u (nhds 0) (nhds ((μ i)⁻¹ * z0 i)) :=
    tendsto_of_sub_isBigO_pow hk1 hu
  induction d with
  | zero => exact absurd hd1 (by omega)
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simpa [Finset.prod_range_one] using phiOne_zero_isBigO hk1 hp hgen hu
    · have hih := ih hdpos (Nat.le_of_succ_le hdk)
      have hstep := phiOne_shift_isBigO hp hgen hu_tend d
      have hmul : (fun ε ↦ ∏ a ∈ Finset.range (d + 1), phiOne μ ε⁻¹ p (p ^ a * u ε) z0)
          =O[nhdsWithin 0 {0}ᶜ] (fun ε ↦ ε ^ (k - d) * ε⁻¹) := by
        simpa only [Finset.prod_range_succ] using hih.mul hstep
      refine hmul.congr' EventuallyEq.rfl ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hsub : k - d = (k - (d + 1)) + 1 := by omega
      rw [hsub, pow_succ, mul_inv_cancel_right₀ hε]

/-- **Lemma `\ref{lem:B1}`** (vanishing): for `1 ≤ d < k`,
`\prod_{a=0}^{d-1} \Phi_1(p^a u_i(\varepsilon); z^0) \to 0` as `\varepsilon \to 0`,
`\varepsilon \ne 0`. -/
theorem tendsto_prod_phiOne_zero {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ} {u : ℂ → ℂ} {i : Fin n}
    (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : (fun ε ↦ u ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k))
    {d : ℕ} (hd1 : 1 ≤ d) (hdk : d < k) :
    Tendsto (fun ε ↦ ∏ a ∈ Finset.range d, phiOne μ ε⁻¹ p (p ^ a * u ε) z0)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hO := prod_phiOne_isBigO hp hgen hu hd1 hdk.le
  have hpow : Tendsto (fun ε : ℂ ↦ ε ^ (k - d)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hpos : k - d ≠ 0 := by omega
    have hc : Tendsto (fun ε : ℂ ↦ ε ^ (k - d)) (nhds 0) (nhds 0) := by
      simpa [zero_pow hpos] using (continuous_pow (k - d)).continuousAt (x := (0 : ℂ)) |>.tendsto
    exact hc.mono_left nhdsWithin_le_nhds
  exact hO.trans_tendsto hpow

/-- Continuity of the polynomial weight coordinate `t ↦ W_j(t; z^0)`. -/
theorem continuous_weightCoeffOne {n : ℕ} (μ z0 : Fin n → ℂ) (j : Fin n) :
    Continuous (fun t ↦ weightCoeffOne μ j t z0) := by
  have heq : (fun t ↦ weightCoeffOne μ j t z0) =
      fun t ↦ (t / z0 j) *
        (∏ l ∈ Finset.univ.filter (fun l ↦ l < j), (1 - μ l * (t / z0 l))) *
        (∏ l ∈ Finset.univ.filter (fun l ↦ j < l), (μ l - t / z0 l)) := rfl
  rw [heq]
  exact ((continuous_id.div_const (z0 j)).mul
      (continuous_finsetProd _ fun l _ ↦
        continuous_const.sub (continuous_const.mul (continuous_id.div_const (z0 l))))).mul
    (continuous_finsetProd _ fun l _ ↦
      continuous_const.sub (continuous_id.div_const (z0 l)))

/-- **Lemma `\ref{lem:B2}`** (limit): `W_j(p^d u(\varepsilon); z^0) \to W_j(p^d u_0; z^0)`
as `\varepsilon \to 0`. -/
theorem tendsto_weightCoeffOne {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) {u : ℂ → ℂ} {u0 : ℂ}
    (hu : Tendsto u (nhds 0) (nhds u0)) (j : Fin n) (d : ℕ) :
    Tendsto (fun ε ↦ weightCoeffOne μ j (p ^ d * u ε) z0) (nhds 0)
      (nhds (weightCoeffOne μ j (p ^ d * u0) z0)) :=
  ((continuous_weightCoeffOne μ z0 j).tendsto (p ^ d * u0)).comp (tendsto_const_nhds.mul hu)

/-- **Lemma `\ref{lem:B2}`** (eq. `\eqref{B15}`): for `i < j`,
`W_j(\mu_i^{-1} z_i^0; z^0) = 0`. -/
theorem weightCoeffOne_eq_zero_of_gt {n : ℕ} {μ z0 : Fin n → ℂ} {i j : Fin n}
    (hμ : μ i ≠ 0) (hz : z0 i ≠ 0) (hij : i < j) :
    weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0 = 0 := by
  rw [weightCoeffOne_def]
  have hprod : ∏ l ∈ Finset.univ.filter (fun l ↦ l < j),
      (1 - μ l * (((μ i)⁻¹ * z0 i) / z0 l)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩) ?_
    rw [mul_div_cancel_right₀ _ hz, mul_inv_cancel₀ hμ, sub_self]
  rw [hprod, mul_zero, zero_mul]

/-- **Lemma `\ref{lem:B2}`** (eq. `\eqref{B16}` formula): explicit product formula for the
diagonal entry `W_i(\mu_i^{-1} z_i^0; z^0)`. -/
theorem weightCoeffOne_diag_eq {n : ℕ} {μ z0 : Fin n → ℂ} (i : Fin n) (hz : z0 i ≠ 0) :
    weightCoeffOne μ i ((μ i)⁻¹ * z0 i) z0 =
      (μ i)⁻¹ *
        (∏ l ∈ Finset.univ.filter (fun l ↦ l < i), (1 - μ l * (μ i)⁻¹ * (z0 i / z0 l))) *
        (∏ l ∈ Finset.univ.filter (fun l ↦ i < l), (μ l - (μ i)⁻¹ * (z0 i / z0 l))) := by
  rw [weightCoeffOne_def, mul_div_cancel_right₀ _ hz]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun l _ ↦ by ring
  · exact Finset.prod_congr rfl fun l _ ↦ by rw [mul_div_assoc]

/-- **Lemma `\ref{lem:B2}`** (eq. `\eqref{B16}` nonvanishing): under `\eqref{B:ass}`, every
diagonal weight entry `W_i(\mu_i^{-1} z_i^0; z^0)` is nonzero. -/
theorem weightCoeffOne_diag_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hgen : IsGenericBasisParams μ z0 k) (i : Fin n) :
    weightCoeffOne μ i ((μ i)⁻¹ * z0 i) z0 ≠ 0 := by
  rw [weightCoeffOne_diag_eq i (hgen.z0_ne_zero i)]
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (hgen.mu_ne_zero i)) ?_) ?_
  · refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
    exact hgen.weight_lt_factor_ne_zero (ne_of_gt (Finset.mem_filter.mp hl).2)
  · refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ ?_
    exact hgen.weight_gt_factor_ne_zero i l

/-- **Corollary `\ref{cor:lim}`** (eq. `\eqref{lim:I}`, coordinatewise): as `\varepsilon \to 0`,
`\varepsilon \ne 0`, each `weightSpaceBasis` coordinate of `I(u_i(\varepsilon); z^0)` converges to
`W_j(\mu_i^{-1} z_i^0; z^0)`. -/
theorem tendsto_betheVecOneCoord {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ} {u : ℂ → ℂ} {i : Fin n}
    (hk : 0 < k) (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : (fun ε ↦ u ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) (j : Fin n) :
    Tendsto (fun ε ↦ betheVecOneCoord μ ε⁻¹ p k (u ε) z0 j) (nhdsWithin 0 {0}ᶜ)
      (nhds (weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0)) := by
  have hu_tend : Tendsto u (nhds 0) (nhds ((μ i)⁻¹ * z0 i)) :=
    tendsto_of_sub_isBigO_pow hk hu
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hsplit : (fun ε ↦ betheVecOneCoord μ ε⁻¹ p k (u ε) z0 j) =
      fun ε ↦ (∑ d ∈ Finset.range (k - 1),
          (∏ a ∈ Finset.range (d + 1), phiOne μ ε⁻¹ p (p ^ a * u ε) z0) *
            weightCoeffOne μ j (p ^ (d + 1) * u ε) z0) +
        weightCoeffOne μ j (u ε) z0 := by
    funext ε
    rw [betheVecOneCoord_def, hk_eq, Finset.sum_range_succ']
    simp
  rw [hsplit]
  have htail :
      Tendsto (fun ε ↦ ∑ d ∈ Finset.range (k - 1),
          (∏ a ∈ Finset.range (d + 1), phiOne μ ε⁻¹ p (p ^ a * u ε) z0) *
            weightCoeffOne μ j (p ^ (d + 1) * u ε) z0)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hsum := tendsto_finsetSum (Finset.range (k - 1)) fun d hd ↦
      (tendsto_prod_phiOne_zero hp hgen hu (Nat.succ_pos d)
          (by rw [Finset.mem_range] at hd; omega)).mul
        ((tendsto_weightCoeffOne μ z0 p hu_tend j (d + 1)).mono_left nhdsWithin_le_nhds)
    simpa only [zero_mul, Finset.sum_const_zero] using hsum
  have hhead : Tendsto (fun ε ↦ weightCoeffOne μ j (u ε) z0) (nhdsWithin 0 {0}ᶜ)
      (nhds (weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0)) := by
    simpa [pow_zero, one_mul] using
      (tendsto_weightCoeffOne μ z0 p hu_tend j 0).mono_left nhdsWithin_le_nhds
  simpa only [zero_add] using htail.add hhead

/-- **Corollary `\ref{cor:lim}`** (eq. `\eqref{lim:I}`, vector of coordinates in `Fin n → ℂ`). -/
theorem tendsto_betheVecOneCoords {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ} {u : ℂ → ℂ} {i : Fin n}
    (hk : 0 < k) (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : (fun ε ↦ u ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) :
    Tendsto (fun ε j ↦ betheVecOneCoord μ ε⁻¹ p k (u ε) z0 j) (nhdsWithin 0 {0}ᶜ)
      (nhds (fun j ↦ weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0)) :=
  tendsto_pi_nhds.mpr fun j ↦ tendsto_betheVecOneCoord hk hp hgen hu j

/-- **Corollary `\ref{cor:lim}`** (eq. `\eqref{lim:I}` expressed via `weightSpaceBasis.repr`). -/
theorem tendsto_betheVecOne_repr {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ} {u : ℂ → ℂ}
    {i : Fin n} (hq : q ≠ 0) (hk : 0 < k) (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : (fun ε ↦ u ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) :
    Tendsto
      (fun ε j ↦ (weightSpaceBasis hq hgen.mu_ne_zero 1).repr
        (betheVecOne q μ ε⁻¹ p k (u ε) z0) (finEquivWeightIdxOne n j))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (fun j ↦ (weightSpaceBasis hq hgen.mu_ne_zero 1).repr
        (weightVecOne q μ ((μ i)⁻¹ * z0 i) z0) (finEquivWeightIdxOne n j))) := by
  simpa only [weightSpaceBasis_repr_betheVecOne, weightSpaceBasis_repr_weightVecOne] using
    tendsto_betheVecOneCoords hk hp hgen hu

/-- Determinant of the triangular limiting weight matrix equals the product of its diagonal
entries `W_i(\mu_i^{-1} z_i^0; z^0)`. -/
theorem det_limitWeightMatrix_eq {n : ℕ} {μ z0 : Fin n → ℂ}
    (hμ : ∀ i, μ i ≠ 0) (hz : ∀ i, z0 i ≠ 0) :
    Matrix.det (Matrix.of fun j i : Fin n ↦ weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0) =
      ∏ i : Fin n, weightCoeffOne μ i ((μ i)⁻¹ * z0 i) z0 :=
  Matrix.det_of_isUpperTriangular fun _ i hij ↦ weightCoeffOne_eq_zero_of_gt (hμ i) (hz i) hij

/-- **Corollary `\ref{cor:lim}`** (invertibility of limiting weight matrix): under `\eqref{B:ass}`,
the limiting weight coordinate matrix has nonzero determinant. -/
theorem det_limitWeightMatrix_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hgen : IsGenericBasisParams μ z0 k) :
    Matrix.det (Matrix.of fun j i : Fin n ↦ weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0) ≠ 0 := by
  rw [det_limitWeightMatrix_eq hgen.mu_ne_zero hgen.z0_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ weightCoeffOne_diag_ne_zero hgen i

/-- Basis of `WeightSpace q μ 1` constructed from any `n`-tuple of vectors whose coordinate matrix
in `weightSpaceBasis` has nonzero determinant. -/
noncomputable def basisOfDetNeZero {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (v : Fin n → WeightSpace q μ 1)
    (hdet : Matrix.det (Matrix.of fun j i : Fin n ↦
      (weightSpaceBasis hq hμ 1).repr (v i) (finEquivWeightIdxOne n j)) ≠ 0) :
    Module.Basis (Fin n) ℂ (WeightSpace q μ 1) :=
  let b0 : Module.Basis (Fin n) ℂ (WeightSpace q μ 1) :=
    (weightSpaceBasis hq hμ 1).reindex (finEquivWeightIdxOne n).symm
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i : Fin n ↦
    (weightSpaceBasis hq hμ 1).repr (v i) (finEquivWeightIdxOne n j)
  b0.map (Matrix.toLinOfInv b0 b0
    (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet))
    (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)))

@[simp]
theorem basisOfDetNeZero_apply {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (v : Fin n → WeightSpace q μ 1)
    (hdet : Matrix.det (Matrix.of fun j i : Fin n ↦
      (weightSpaceBasis hq hμ 1).repr (v i) (finEquivWeightIdxOne n j)) ≠ 0) (i : Fin n) :
    basisOfDetNeZero hq hμ v hdet i = v i := by
  let b0 : Module.Basis (Fin n) ℂ (WeightSpace q μ 1) :=
    (weightSpaceBasis hq hμ 1).reindex (finEquivWeightIdxOne n).symm
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i : Fin n ↦
    (weightSpaceBasis hq hμ 1).repr (v i) (finEquivWeightIdxOne n j)
  change Matrix.toLin b0 b0 M (b0 i) = v i
  rw [Matrix.toLin_self]
  have hrepr : ∀ j, M j i = b0.repr (v i) j := fun j ↦ by
    simp [M, b0]
  simp_rw [hrepr]
  exact b0.sum_repr (v i)

/-- Linear independence of any `n`-tuple in `WeightSpace q μ 1` whose coordinate matrix has nonzero
determinant. -/
theorem linearIndependent_of_det_ne_zero {q : ℂ} {n : ℕ} {μ : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (v : Fin n → WeightSpace q μ 1)
    (hdet : Matrix.det (Matrix.of fun j i : Fin n ↦
      (weightSpaceBasis hq hμ 1).repr (v i) (finEquivWeightIdxOne n j)) ≠ 0) :
    LinearIndependent ℂ v := by
  have heq : v = ⇑(basisOfDetNeZero hq hμ v hdet) :=
    funext fun i ↦ (basisOfDetNeZero_apply hq hμ v hdet i).symm
  rw [heq]
  exact (basisOfDetNeZero hq hμ v hdet).linearIndependent

/-- **Corollary `\ref{cor:lim}`** (basis of `WeightSpace q μ 1`): under `\eqref{B:ass}`, the
limiting weight vectors `W(\mu_i^{-1} z_i^0; z^0)`, `i = 1, \dots, n`, form a basis of
`WeightSpace q μ 1`. -/
noncomputable def basis_limitWeightVecOne {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hq : q ≠ 0) (hgen : IsGenericBasisParams μ z0 k) :
    Module.Basis (Fin n) ℂ (WeightSpace q μ 1) :=
  basisOfDetNeZero hq hgen.mu_ne_zero (fun i ↦ weightVecOne q μ ((μ i)⁻¹ * z0 i) z0)
    (by
      simpa only [weightSpaceBasis_repr_weightVecOne] using det_limitWeightMatrix_ne_zero hgen)

@[simp]
theorem basis_limitWeightVecOne_apply {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hq : q ≠ 0) (hgen : IsGenericBasisParams μ z0 k) (i : Fin n) :
    basis_limitWeightVecOne hq hgen i = weightVecOne q μ ((μ i)⁻¹ * z0 i) z0 :=
  basisOfDetNeZero_apply hq hgen.mu_ne_zero _ _ i

/-- **Corollary `\ref{cor:lim}`** (linear independence): the limiting weight vectors
`W(\mu_i^{-1} z_i^0; z^0)` are linearly independent over `ℂ`. -/
theorem linearIndependent_limitWeightVecOne {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hq : q ≠ 0) (hgen : IsGenericBasisParams μ z0 k) :
    LinearIndependent ℂ (fun i : Fin n ↦ weightVecOne q μ ((μ i)⁻¹ * z0 i) z0) := by
  have heq : (fun i : Fin n ↦ weightVecOne q μ ((μ i)⁻¹ * z0 i) z0) =
      ⇑(basis_limitWeightVecOne hq hgen) :=
    funext fun i ↦ (basis_limitWeightVecOne_apply hq hgen i).symm
  rw [heq]
  exact (basis_limitWeightVecOne hq hgen).linearIndependent

/-- Convergence of the Bethe-vector coordinate matrix determinant to the nonzero limiting
determinant as `\varepsilon \to 0`, `\varepsilon \ne 0`. -/
theorem tendsto_det_betheCoordMatrix {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    {u : Fin n → ℂ → ℂ} (hk : 0 < k) (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : ∀ i, (fun ε ↦ u i ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) :
    Tendsto
      (fun ε ↦ Matrix.det (Matrix.of fun j i : Fin n ↦
        betheVecOneCoord μ ε⁻¹ p k (u i ε) z0 j))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (Matrix.det (Matrix.of fun j i : Fin n ↦
        weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0))) := by
  have hmat :
      Tendsto
        (fun ε ↦ Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ ε⁻¹ p k (u i ε) z0 j)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (Matrix.of fun j i : Fin n ↦ weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0)) := by
    change Tendsto (fun ε j i ↦ betheVecOneCoord μ ε⁻¹ p k (u i ε) z0 j)
      (nhdsWithin 0 {0}ᶜ) (nhds (fun j i ↦ weightCoeffOne μ j ((μ i)⁻¹ * z0 i) z0))
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_betheVecOneCoord hk hp hgen (hu i) j
  exact (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hmat

/-- For sufficiently small `\varepsilon \ne 0`, the Bethe-vector coordinate matrix has nonzero
determinant, so the Bethe vectors `I(u_i(\varepsilon); z^0)` are nonzero and linearly independent
(hence form a basis of `WeightSpace q μ 1`). -/
theorem eventually_det_betheCoordMatrix_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    {u : Fin n → ℂ → ℂ} (hk : 0 < k) (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k)
    (hu : ∀ i, (fun ε ↦ u i ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) :
    ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ,
      Matrix.det (Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ ε⁻¹ p k (u i ε) z0 j) ≠ 0 :=
  (tendsto_det_betheCoordMatrix hk hp hgen hu).eventually_ne (det_limitWeightMatrix_ne_zero hgen)

/-- For sufficiently small `\varepsilon \ne 0`, the `n` Bethe vectors `I(u_i(\varepsilon); z^0)`
are linearly independent in `WeightSpace q μ 1` (and in particular nonzero). -/
theorem eventually_linearIndependent_betheVecOne {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    {u : Fin n → ℂ → ℂ} (hq : q ≠ 0) (hk : 0 < k) (hp : p ^ k = 1)
    (hgen : IsGenericBasisParams μ z0 k)
    (hu : ∀ i, (fun ε ↦ u i ε - (μ i)⁻¹ * z0 i) =O[nhds 0] (fun ε ↦ ε ^ k)) :
    ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ,
      LinearIndependent ℂ (fun i : Fin n ↦ betheVecOne q μ ε⁻¹ p k (u i ε) z0) := by
  filter_upwards [eventually_det_betheCoordMatrix_ne_zero hk hp hgen hu] with ε hdet
  refine linearIndependent_of_det_ne_zero hq hgen.mu_ne_zero
    (fun i ↦ betheVecOne q μ ε⁻¹ p k (u i ε) z0) ?_
  simpa only [weightSpaceBasis_repr_betheVecOne] using hdet

end AsymptoticLemmas

end

end Papers.arxiv_2609_17742
