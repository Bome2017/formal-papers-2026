module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Electrical Network Effective Resistance and Circulant Cycle Bounds

This module formalizes Section 2.2 ("The inverse Hessian as a network resistance") of Yan Ru Pei,
"Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases"
(`arXiv:2609.28503v1`), under standard Lean axioms, using `ElectricalNetwork.ResistorNetwork` and
its Thomson's principle / Laplacian API.

## Main Definitions and Results

- `IsPositiveConductance`, `posPartNetwork`, `groundedLaplacian`: strictly positive off-diagonal
  conductances, positive-part resistor network constructor, and grounded Laplacian $A$ obtained by
  deleting row and column $0$ from `R.laplacianMatrix`.
- `groundedLaplacian_quadratic_form`, `groundedLaplacian_posDef`: quadratic form identity for $A$
  and positive definiteness / invertibility for connected networks.
- `effectiveResistance_eq_groundedInv`: grounded inverse identity $R(0, i) = [A^{-1}]_{ii}$.
- `cycleNatDist`, `detConductance`, `detNetwork`, `cycleEigenvalue`: cyclic distance $d_N(i, j)$,
  deterministic conductances $w_{ij} = d_N(i, j)^{a-2}$, deterministic network `detNetwork`, and
  circulant eigenvalues $\lambda_m$.
- `cycleEigenvalue_ge_etaConst`, `detResistance_le_constD`, `expected_resistance_le_constB_mul`:
  spectral lower bounds and expected resistance comparison.
-/

public section

namespace Papers.arxiv_2609_28503

open Finset Matrix MeasureTheory
open scoped BigOperators

/-! ### Electrical Network Laplacians and Effective Resistance -/

/-- Symmetric conductances that are strictly positive on every off-diagonal pair. -/
def IsPositiveConductance {N : ℕ} (c : Fin N → Fin N → ℝ) : Prop :=
  (∀ i j, c i j = c j i) ∧ ∀ i j, i ≠ j → 0 < c i j

theorem isPositiveConductance_def {N : ℕ} (c : Fin N → Fin N → ℝ) :
    IsPositiveConductance c ↔ (∀ i j, c i j = c j i) ∧ ∀ i j, i ≠ j → 0 < c i j :=
  Iff.rfl

/-- Resistor network on `Fin N` obtained by taking the positive part of off-diagonal symmetric
conductances `c`. -/
def posPartNetwork {N : ℕ} (c : Fin N → Fin N → ℝ) (hc_symm : ∀ i j, c i j = c j i) :
    ElectricalNetwork.ResistorNetwork (Fin N) where
  conductance i j := if i = j then 0 else max 0 (c i j)
  conductance_nonneg i j := by split_ifs <;> simp
  conductance_symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hc_symm i j]
  conductance_self i := by simp

@[simp]
theorem posPartNetwork_conductance {N : ℕ} (c : Fin N → Fin N → ℝ)
    (hc_symm : ∀ i j, c i j = c j i) (i j : Fin N) :
    (posPartNetwork c hc_symm).conductance i j = if i = j then 0 else max 0 (c i j) := by
  rfl

theorem posPartNetwork_conductance_eq {N : ℕ}
    {c : Fin N → Fin N → ℝ} (hc_symm : ∀ i j, c i j = c j i)
    (hc_nonneg : ∀ i j, 0 ≤ c i j) (hc_diag : ∀ i, c i i = 0) (i j : Fin N) :
    (posPartNetwork c hc_symm).conductance i j = c i j := by
  by_cases hij : i = j
  · subst hij; simp [hc_diag]
  · simp [hij, hc_nonneg i j]

/-- Grounded Laplacian $A$ obtained by removing row and column $0$ from `R.laplacianMatrix`. -/
def groundedLaplacian {N : ℕ} (R : ElectricalNetwork.ResistorNetwork (Fin N)) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦ R.laplacianMatrix ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩

theorem groundedLaplacian_def {N : ℕ} (R : ElectricalNetwork.ResistorNetwork (Fin N)) :
    groundedLaplacian R =
      Matrix.of fun i j ↦ R.laplacianMatrix ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
  rfl

@[simp]
theorem groundedLaplacian_apply {N : ℕ} (R : ElectricalNetwork.ResistorNetwork (Fin N))
    (i j : Fin (N - 1)) :
    groundedLaplacian R i j = R.laplacianMatrix ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
  rfl

/-- Extend a grounded potential `v : Fin (N - 1) → ℝ` to `Fin N` by setting index `0` to `0`. -/
@[expose]
def extendGrounded {N : ℕ} (v : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 = 0 then 0 else v ⟨i.1 - 1, by omega⟩

theorem extendGrounded_def {N : ℕ} (v : Fin (N - 1) → ℝ) (i : Fin N) :
    extendGrounded v i = if h : i.1 = 0 then 0 else v ⟨i.1 - 1, by omega⟩ := by
  rfl

@[simp]
lemma extendGrounded_zero {N : ℕ} (hN : 1 ≤ N) (v : Fin (N - 1) → ℝ) :
    extendGrounded v ⟨0, hN⟩ = 0 := by
  simp [extendGrounded]

@[simp]
lemma extendGrounded_succ {N : ℕ} (v : Fin (N - 1) → ℝ) (k : ℕ) (hk : k + 1 < N) :
    extendGrounded v ⟨k + 1, hk⟩ = v ⟨k, by omega⟩ := by
  simp [extendGrounded]

/-! ### Cycle Distance, Deterministic Conductances, and Explicit Constants -/

/-- Cyclic label distance $d_N(i, j) = \min\{|i - j|, N - |i - j|\}$. -/
@[expose]
def cycleNatDist (N i j : ℕ) : ℕ :=
  min (Int.natAbs ((i : ℤ) - j)) (N - Int.natAbs ((i : ℤ) - j))

theorem cycleNatDist_def (N i j : ℕ) :
    cycleNatDist N i j = min (Int.natAbs ((i : ℤ) - j)) (N - Int.natAbs ((i : ℤ) - j)) := by
  rfl

/-- Deterministic power-law conductances $w_{ij} = d_N(i, j)^{a - 2}$ for $i \neq j$. -/
noncomputable def detConductance (a : ℝ) (N : ℕ) (i j : Fin N) : ℝ :=
  if i = j then 0 else (cycleNatDist N i.1 j.1 : ℝ) ^ (a - 2)

theorem detConductance_def (a : ℝ) (N : ℕ) (i j : Fin N) :
    detConductance a N i j = if i = j then 0 else (cycleNatDist N i.1 j.1 : ℝ) ^ (a - 2) := by
  rfl

private lemma cycleNatDist_symm_aux (N i j : ℕ) : cycleNatDist N i j = cycleNatDist N j i := by
  have h : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by omega
  simp only [cycleNatDist, h]

theorem detConductance_isPositiveConductance (a : ℝ) (N : ℕ) :
    IsPositiveConductance (detConductance a N) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases h : i = j
    · subst h; rfl
    · simp [detConductance, h, Ne.symm h, cycleNatDist_symm_aux]
  · simp only [detConductance, hij, ↓reduceIte]
    refine Real.rpow_pos_of_pos (Nat.cast_pos.mpr ?_) _
    have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp only [cycleNatDist, lt_min_iff]; omega

/-- Deterministic power-law resistor network on `Fin N` with conductances `detConductance a N`. -/
noncomputable def detNetwork (a : ℝ) (N : ℕ) : ElectricalNetwork.ResistorNetwork (Fin N) where
  conductance := detConductance a N
  conductance_nonneg i j := by
    by_cases hij : i = j
    · simp [detConductance, hij]
    · exact ((detConductance_isPositiveConductance a N).2 i j hij).le
  conductance_symm i j := (detConductance_isPositiveConductance a N).1 i j
  conductance_self i := by simp [detConductance]

@[simp]
theorem detNetwork_conductance (a : ℝ) (N : ℕ) (i j : Fin N) :
    (detNetwork a N).conductance i j = detConductance a N i j := by
  rfl

/-- Constant $B_a = 2^{(2 - a)/2} / (a(1 - a))$ from Lemma `lem:network`. -/
noncomputable def constB (a : ℝ) : ℝ :=
  2 ^ ((2 - a) / 2) / (a * (1 - a))

theorem constB_def (a : ℝ) : constB a = 2 ^ ((2 - a) / 2) / (a * (1 - a)) := by rfl

/-- Spectral constant $\eta_a = \min\{3^{2 - a}/24, 1 - \sqrt{3}/2\}$ from Lemma `lem:network`. -/
noncomputable def etaConst (a : ℝ) : ℝ :=
  min (3 ^ (2 - a) / 24) (1 - Real.sqrt 3 / 2)

theorem etaConst_def (a : ℝ) : etaConst a = min (3 ^ (2 - a) / 24) (1 - Real.sqrt 3 / 2) := by rfl

/-- Constant $D_a = 2^{3 - a} / (a \eta_a)$ from Lemma `lem:network`. -/
noncomputable def constD (a : ℝ) : ℝ :=
  2 ^ (3 - a) / (a * etaConst a)

theorem constD_def (a : ℝ) : constD a = 2 ^ (3 - a) / (a * etaConst a) := by rfl

/-- Combined displacement constant $C_a = B_a D_a$ from Theorem `thm:finite`. -/
noncomputable def constC (a : ℝ) : ℝ :=
  constB a * constD a

theorem constC_def (a : ℝ) : constC a = constB a * constD a := by rfl

/-- Nonzero circulant Laplacian eigenvalues $\lambda_m$ of the deterministic network. -/
noncomputable def cycleEigenvalue (a : ℝ) (N m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 N,
    (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
      (1 - Real.cos (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ)))

theorem cycleEigenvalue_def (a : ℝ) (N m : ℕ) :
    cycleEigenvalue a N m = ∑ r ∈ Finset.Ico 1 N,
      (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
        (1 - Real.cos (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ))) := by
  rfl

theorem constB_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < constB a :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos ha0 (sub_pos.mpr ha1))

theorem etaConst_pos {a : ℝ} : 0 < etaConst a := by
  rw [etaConst_def]
  refine lt_min (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) ?_
  have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem constD_pos {a : ℝ} (ha0 : 0 < a) : 0 < constD a :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos ha0 etaConst_pos)

theorem constC_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < constC a :=
  mul_pos (constB_pos ha0 ha1) (constD_pos ha0)

/-! ### Quadratic Form, Positive Definiteness, and Grounded Inverse Identity -/

private lemma sum_fin_erase_zero {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) :
    ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), f i =
      ∑ i : Fin (N - 1), f ⟨i.1 + 1, by omega⟩ := by
  refine (Finset.sum_bij (s := (Finset.univ : Finset (Fin (N - 1))))
    (t := Finset.univ.erase (⟨0, by omega⟩ : Fin N))
    (fun i _ ↦ (⟨i.1 + 1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_).symm
  · intro i _; simp
  · intro i₁ _ i₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
  · intro i hi
    have hi0 : i.1 ≠ 0 := fun h0' ↦ Finset.ne_of_mem_erase hi (Fin.ext h0')
    exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
  · intro _ _; rfl

theorem dirichletEnergy_eq_sum_lt {N : ℕ} (R : ElectricalNetwork.ResistorNetwork (Fin N))
    (φ : Fin N → ℝ) :
    R.dirichletEnergy φ =
      ∑ i : Fin N, ∑ j : Fin N with i < j, R.conductance i j * (φ j - φ i) ^ 2 := by
  rw [R.dirichletEnergy_eq_half_sum_sq]
  have hdiag : ∀ i : Fin N,
      ∑ j : Fin N, R.conductance i j * (φ i - φ j) ^ 2 =
        (∑ j : Fin N with i < j, R.conductance i j * (φ i - φ j) ^ 2) +
          (∑ j : Fin N with j < i, R.conductance i j * (φ i - φ j) ^ 2) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    rw [← Finset.sum_union]
    · congr 1; ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, ne_eq, Fin.ext_iff, Fin.lt_def]
      omega
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact absurd (h1.trans h2) (lt_irrefl _)
  simp_rw [hdiag, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N with j < i, R.conductance i j * (φ i - φ j) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N with i < j, R.conductance i j * (φ j - φ i) ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;> simp [hij, R.conductance_symm j i]
  have hflip :
      (∑ i : Fin N, ∑ j : Fin N with i < j, R.conductance i j * (φ i - φ j) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N with i < j, R.conductance i j * (φ j - φ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap, hflip]; ring

theorem groundedLaplacian_quadratic_form {N : ℕ} (hN : 2 ≤ N)
    (R : ElectricalNetwork.ResistorNetwork (Fin N)) (v : Fin (N - 1) → ℝ) :
    v ⬝ᵥ (groundedLaplacian R).mulVec v = R.dirichletEnergy (extendGrounded v) := by
  rw [← R.dotProduct_laplacianMatrix_mulVec (extendGrounded v)]
  have houter :
      (extendGrounded v ⬝ᵥ R.laplacianMatrix.mulVec (extendGrounded v)) =
        ∑ i : Fin (N - 1),
          v i * ∑ j : Fin N, R.laplacianMatrix ⟨i.1 + 1, by omega⟩ j * extendGrounded v j := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
    simp only [extendGrounded_zero, zero_mul, zero_add]
    rw [sum_fin_erase_zero hN]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [houter]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  simp only [extendGrounded_zero, mul_zero, zero_add]
  rw [sum_fin_erase_zero hN]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

theorem groundedLaplacian_isSymm {N : ℕ} (R : ElectricalNetwork.ResistorNetwork (Fin N)) :
    (groundedLaplacian R).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, groundedLaplacian_apply]
  exact congrFun (congrFun R.laplacianMatrix_transpose ⟨i.1 + 1, by omega⟩) ⟨j.1 + 1, by omega⟩

theorem isConnected_of_isPositiveConductance {N : ℕ} (hN : 1 ≤ N)
    {R : ElectricalNetwork.ResistorNetwork (Fin N)}
    (hpos : IsPositiveConductance R.conductance) : R.Connected := by
  rw [R.connected_iff]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((R.supportGraph_adj u v).mpr (hpos.2 u v huv))

theorem detNetwork_connected (a : ℝ) (N : ℕ) (hN : 1 ≤ N) : (detNetwork a N).Connected :=
  isConnected_of_isPositiveConductance hN (detConductance_isPositiveConductance a N)

theorem groundedLaplacian_posDef {N : ℕ} (hN : 2 ≤ N)
    {R : ElectricalNetwork.ResistorNetwork (Fin N)} (hconn : R.Connected) :
    (groundedLaplacian R).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; exact groundedLaplacian_isSymm R
  have hquad : star v ⬝ᵥ (groundedLaplacian R *ᵥ v) = R.dirichletEnergy (extendGrounded v) := by
    simpa only [star_trivial] using groundedLaplacian_quadratic_form hN R v
  rw [hquad]
  refine lt_of_le_of_ne (R.dirichletEnergy_nonneg (extendGrounded v)) fun hzero ↦ ?_
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hreach : R.supportGraph.Reachable ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ :=
    hconn.preconnected _ _
  have heq := (R.dirichletEnergy_eq_zero_iff_forall_reachable (extendGrounded v)).mp hzero.symm
    ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ hreach
  simp only [extendGrounded_succ] at heq
  exact hk heq.symm

theorem groundedLaplacian_det_isUnit {N : ℕ} (hN : 2 ≤ N)
    {R : ElectricalNetwork.ResistorNetwork (Fin N)} (hconn : R.Connected) :
    IsUnit (groundedLaplacian R).det :=
  (groundedLaplacian_posDef hN hconn).det_pos.ne'.isUnit

theorem groundedLaplacian_mul_inv {N : ℕ} (hN : 2 ≤ N)
    {R : ElectricalNetwork.ResistorNetwork (Fin N)} (hconn : R.Connected) :
    groundedLaplacian R * (groundedLaplacian R)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (groundedLaplacian_det_isUnit hN hconn)

theorem effectiveResistance_eq_groundedInv {N : ℕ} (hN : 2 ≤ N)
    {R : ElectricalNetwork.ResistorNetwork (Fin N)} (hconn : R.Connected) (i : Fin (N - 1)) :
    R.effectiveResistance ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ = (groundedLaplacian R)⁻¹ i i := by
  let v0 : Fin N := ⟨0, by omega⟩
  let vi : Fin N := ⟨i.1 + 1, by omega⟩
  let u : Fin (N - 1) → ℝ := fun j ↦ (groundedLaplacian R)⁻¹ j i
  let φ : Fin N → ℝ := extendGrounded u
  have hsucc : ∀ j : Fin (N - 1),
      R.netCurrent φ ⟨j.1 + 1, by omega⟩ = if j = i then 1 else 0 := by
    intro j
    rw [← R.laplacianMatrix_mulVec_eq_netCurrent φ]
    have hmul : (R.laplacianMatrix.mulVec φ) ⟨j.1 + 1, by omega⟩ =
        ((groundedLaplacian R) *ᵥ u) j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)]
      simp only [φ, v0, extendGrounded_zero, mul_zero, zero_add]
      rw [sum_fin_erase_zero hN]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [groundedLaplacian_apply]
    rw [hmul]
    have hinv := congrFun (congrFun (groundedLaplacian_mul_inv hN hconn) j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, u] using hinv
  have hpot : R.IsUnitPotential vi v0 φ := by
    rw [R.isUnitPotential_def]
    intro x
    by_cases hx0 : x = v0
    · rw [hx0]
      have hsum := R.sum_netCurrent_eq_zero φ
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0), sum_fin_erase_zero hN] at hsum
      simp_rw [hsucc] at hsum
      have hsum1 : (∑ j : Fin (N - 1), (if j = i then (1 : ℝ) else 0)) = 1 := by simp
      have hne : v0 ≠ vi := by simp [v0, vi, Fin.ext_iff]
      rw [ElectricalNetwork.unitDemand_apply_right hne.symm]
      linarith
    · have hx0' : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      let j : Fin (N - 1) := ⟨x.1 - 1, by omega⟩
      have hxj : x = ⟨j.1 + 1, by omega⟩ := by ext; dsimp [j]; omega
      rw [hxj, hsucc j, ElectricalNetwork.unitDemand_def]
      by_cases hji : j = i
      · subst hji; simp [vi, v0, Fin.ext_iff]
      · have h1 : (⟨j.1 + 1, by omega⟩ : Fin N) ≠ vi := fun h ↦
          hji (Fin.ext (by have := congrArg Fin.val h; dsimp [vi] at this; omega))
        have h2 : (⟨j.1 + 1, by omega⟩ : Fin N) ≠ v0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [v0] at this; omega
        simp [hji, h1, h2]
  rw [R.effectiveResistance_symm, R.effectiveResistance_eq_of_isUnitPotential hpot]
  simp [φ, vi, v0, u]

/-! ### Circulant Eigenvalues and Spectral Formula -/

private lemma cycleNatDist_symm (N i j : ℕ) : cycleNatDist N i j = cycleNatDist N j i := by
  have h : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by omega
  simp only [cycleNatDist, h]

private lemma cycleNatDist_sub_self (N r : ℕ) (hr : r ≤ N) :
    cycleNatDist N 0 (N - r) = cycleNatDist N 0 r := by
  simp only [cycleNatDist]
  have h1 : Int.natAbs (((0 : ℕ) : ℤ) - ((N - r : ℕ) : ℤ)) = N - r := by omega
  have h2 : Int.natAbs (((0 : ℕ) : ℤ) - (r : ℤ)) = r := by omega
  rw [h1, h2, show N - (N - r) = r by omega, Nat.min_comm]

private lemma cycleNatDist_shift (N i r : ℕ) (hi : i < N) (hr : r < N) :
    cycleNatDist N i ((i + r) % N) = cycleNatDist N 0 r := by
  simp only [cycleNatDist]
  have h2 : Int.natAbs (((0 : ℕ) : ℤ) - (r : ℤ)) = r := by omega
  by_cases hir : i + r < N
  · rw [Nat.mod_eq_of_lt hir]
    have h1 : Int.natAbs ((i : ℤ) - ((i + r : ℕ) : ℤ)) = r := by omega
    rw [h1, h2]
  · have hmod : (i + r) % N = i + r - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : Int.natAbs ((i : ℤ) - ((i + r - N : ℕ) : ℤ)) = N - r := by omega
    rw [h1, h2, show N - (N - r) = r by omega, Nat.min_comm]

theorem cycleEigenvalue_pos {a : ℝ} {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) :
    0 < cycleEigenvalue a N m := by
  refine Finset.sum_pos' (fun r hr ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
  · obtain ⟨hr1, hrN⟩ := Finset.mem_Ico.mp hr
    have hd : 0 < (cycleNatDist N 0 r : ℝ) := by
      rw [Nat.cast_pos]; simp only [cycleNatDist, lt_min_iff]; omega
    exact mul_nonneg (Real.rpow_pos_of_pos hd _).le (sub_nonneg.mpr (Real.cos_le_one _))
  · have hd1 : cycleNatDist N 0 1 = 1 := by simp only [cycleNatDist]; omega
    rw [hd1, Nat.cast_one, Real.one_rpow, one_mul, mul_one, sub_pos]
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < 2 * Real.pi * (m : ℝ) / (N : ℝ) := by positivity
    have hlt : 2 * Real.pi * (m : ℝ) / (N : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ hNpos]
      have hmN' : (m : ℝ) < N := Nat.cast_lt.mpr hmN; nlinarith [Real.pi_pos]
    by_cases hle : 2 * Real.pi * (m : ℝ) / (N : ℝ) ≤ Real.pi
    · calc
        Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ))
            < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hpos
        _ = 1 := Real.cos_zero
    · push Not at hle
      calc
        Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ))
            = Real.cos (2 * Real.pi - 2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
              rw [Real.cos_two_pi_sub]
        _ < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
        _ = 1 := Real.cos_zero

theorem cycleEigenvalue_symm {a : ℝ} {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    cycleEigenvalue a N (N - m) = cycleEigenvalue a N m := by
  simp only [cycleEigenvalue]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 2
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : 2 * Real.pi * ((N - m : ℕ) : ℝ) * (r : ℝ) / (N : ℝ) =
      (r : ℕ) * (2 * Real.pi) - 2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hmN.le]; field_simp
  rw [hang, Real.cos_nat_mul_two_pi_sub]

private lemma cycleEigenvalue_complex {a : ℝ} {N m : ℕ} (hN : 2 ≤ N) :
    (∑ r ∈ Finset.Ico 1 N,
        (((cycleNatDist N 0 r : ℝ) ^ (a - 2) : ℝ) : ℂ) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (r : ℝ) / (N : ℝ)))) =
      (cycleEigenvalue a N m : ℂ) := by
  have him_zero :
      ∑ r ∈ Finset.Ico 1 N,
        (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
          Real.sin (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ)) = 0 := by
    have hbij :
        ∑ r ∈ Finset.Ico 1 N,
          (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
            Real.sin (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ)) =
        ∑ r ∈ Finset.Ico 1 N,
          (cycleNatDist N 0 (N - r) : ℝ) ^ (a - 2) *
            Real.sin (2 * Real.pi * (m : ℝ) * ((N - r : ℕ) : ℝ) / (N : ℝ)) := by
      refine Finset.sum_bij (fun r _ ↦ N - r)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
        (fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          exact ⟨N - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun r hr ↦ by
          obtain ⟨_, hrN⟩ := Finset.mem_Ico.mp hr
          rw [show N - (N - r) = r by omega])
    have hneg :
        ∑ r ∈ Finset.Ico 1 N,
          (cycleNatDist N 0 (N - r) : ℝ) ^ (a - 2) *
            Real.sin (2 * Real.pi * (m : ℝ) * ((N - r : ℕ) : ℝ) / (N : ℝ)) =
        -∑ r ∈ Finset.Ico 1 N,
          (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
            Real.sin (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨_, hrN⟩ := Finset.mem_Ico.mp hr
      rw [cycleNatDist_sub_self N r hrN.le]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hang : 2 * Real.pi * (m : ℝ) * ((N - r : ℕ) : ℝ) / (N : ℝ) =
          (m : ℕ) * (2 * Real.pi) - 2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub hrN.le]; field_simp
      rw [hang, Real.sin_nat_mul_two_pi_sub]; ring
    linarith
  have harg_eq : ∀ r : ℕ,
      (2 : ℂ) * Real.pi * Complex.I * (m : ℝ) * (r : ℝ) / (N : ℝ) =
        ((2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := fun r ↦ by
    push_cast; ring
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.one_re, zero_mul, sub_zero, cycleEigenvalue]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [harg_eq, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, zero_mul, add_zero, zero_sub]
    have him_term : ∀ r ∈ Finset.Ico 1 N,
        (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
          -(Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (r : ℝ) / (N : ℝ))).im =
        -((cycleNatDist N 0 r : ℝ) ^ (a - 2) *
          Real.sin (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ))) := fun r _ ↦ by
      rw [harg_eq, Complex.exp_mul_I]
      simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
        Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
      ring
    rw [Finset.sum_congr rfl him_term, Finset.sum_neg_distrib, him_zero, neg_zero]

private lemma detLaplacian_fourier_eigenvector {a : ℝ} {N m : ℕ} (hN : 2 ≤ N) (n : Fin N) :
    ∑ n' : Fin N, ((detNetwork a N).laplacianMatrix n n' : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (n'.1 : ℝ) / (N : ℝ)) =
      (cycleEigenvalue a N m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (n.1 : ℝ) / (N : ℝ)) := by
  let R := detNetwork a N
  let w := detConductance a N
  let φ : Fin N → ℂ := fun k ↦
    Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (k.1 : ℝ) / (N : ℝ))
  change ∑ n' : Fin N, (R.laplacianMatrix n n' : ℂ) * φ n' = (cycleEigenvalue a N m : ℂ) * φ n
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  have hdiag : (R.laplacianMatrix n n : ℂ) * φ n =
      ∑ n' ∈ Finset.univ.erase n, (w n n' : ℂ) * φ n := by
    rw [R.laplacianMatrix_apply_diag n,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), R.conductance_self n, zero_add]
    simp only [R, detNetwork_conductance, Complex.ofReal_sum, Finset.sum_mul]; rfl
  have hoff : ∑ n' ∈ Finset.univ.erase n, (R.laplacianMatrix n n' : ℂ) * φ n' =
      -∑ n' ∈ Finset.univ.erase n, (w n n' : ℂ) * φ n' := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    have hnn' : n ≠ n' := (Finset.ne_of_mem_erase hn').symm
    rw [R.laplacianMatrix_apply_ne hnn']
    simp only [R, detNetwork_conductance, Complex.ofReal_neg]; ring
  rw [hdiag, hoff, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hreidx :
      (∑ n' ∈ Finset.univ.erase n, ((w n n' : ℂ) * φ n - (w n n' : ℂ) * φ n')) =
        ∑ r ∈ Finset.Ico 1 N,
          (((cycleNatDist N 0 r : ℝ) ^ (a - 2) : ℝ) : ℂ) *
            (1 - Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (r : ℝ) / (N : ℝ))) * φ n := by
    refine (Finset.sum_bij (s := Finset.Ico 1 N) (t := Finset.univ.erase n)
      (fun r _ ↦ (⟨(n.1 + r) % N, Nat.mod_lt _ (by omega)⟩ : Fin N)) ?_ ?_ ?_ ?_).symm
    · intro r hr
      obtain ⟨hr1, hrN⟩ := Finset.mem_Ico.mp hr
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      have hval := congrArg Fin.val heq; dsimp at hval
      by_cases hnr : n.1 + r < N
      · rw [Nat.mod_eq_of_lt hnr] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · intro r₁ hr₁ r₂ hr₂ h
      obtain ⟨hr₁1, hr₁N⟩ := Finset.mem_Ico.mp hr₁
      obtain ⟨hr₂1, hr₂N⟩ := Finset.mem_Ico.mp hr₂
      have hval := congrArg Fin.val h; dsimp at hval
      have hm1 : (n.1 + r₁) % N = if n.1 + r₁ < N then n.1 + r₁ else n.1 + r₁ - N := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hm2 : (n.1 + r₂) % N = if n.1 + r₂ < N then n.1 + r₂ else n.1 + r₂ - N := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at hval; split_ifs at hval <;> omega
    · intro n' hn'
      have hval : n'.1 ≠ n.1 := fun h ↦ Finset.ne_of_mem_erase hn' (Fin.ext h)
      let r := (n'.1 + N - n.1) % N
      have hr : r ∈ Finset.Ico 1 N := by
        rw [Finset.mem_Ico]; refine ⟨?_, Nat.mod_lt _ (by omega)⟩
        by_contra h0; have hr0 : r = 0 := by omega
        by_cases hlt : n.1 ≤ n'.1
        · dsimp [r] at hr0
          rw [show n'.1 + N - n.1 = (n'.1 - n.1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hr0; omega
        · dsimp [r] at hr0; rw [Nat.mod_eq_of_lt (by omega)] at hr0; omega
      refine ⟨r, hr, ?_⟩
      ext; dsimp [r]
      by_cases hlt : n.1 ≤ n'.1
      · rw [show n'.1 + N - n.1 = (n'.1 - n.1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : n'.1 - n.1 < N),
          show n.1 + (n'.1 - n.1) = n'.1 by omega, Nat.mod_eq_of_lt n'.2]
      · rw [Nat.mod_eq_of_lt (by omega : n'.1 + N - n.1 < N),
          show n.1 + (n'.1 + N - n.1) = n'.1 + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt n'.2]
    · intro r hr
      obtain ⟨hr1, hrN⟩ := Finset.mem_Ico.mp hr
      let n' : Fin N := ⟨(n.1 + r) % N, Nat.mod_lt _ (by omega)⟩
      have hnn' : n ≠ n' := fun heq ↦ by
        have hval := congrArg Fin.val heq; dsimp [n'] at hval
        by_cases hnr : n.1 + r < N
        · rw [Nat.mod_eq_of_lt hnr] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hw : w n n' = (cycleNatDist N 0 r : ℝ) ^ (a - 2) := by
        simp only [w, detConductance, hnn', ↓reduceIte, n', cycleNatDist_shift N n.1 r n.2 hrN]
      have hφ : φ n' =
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (r : ℝ) / (N : ℝ)) * φ n := by
        simp only [φ, n']
        have hdiv : ((n.1 + r) % N : ℕ) + N * ((n.1 + r) / N) = n.1 + r := Nat.mod_add_div _ _
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast : (((n.1 + r : ℕ) : ℂ)) =
            (((n.1 + r) % N : ℕ) : ℂ) + (N : ℂ) * (((n.1 + r) / N : ℕ) : ℂ) := by
          exact_mod_cast hdiv.symm
        have harg : (2 : ℂ) * Real.pi * Complex.I * (m : ℝ) * ((n.1 + r : ℕ) : ℝ) / (N : ℝ) =
            (2 * Real.pi * Complex.I * (m : ℝ) * (((n.1 + r) % N : ℕ) : ℝ) / (N : ℝ)) +
              (((m * ((n.1 + r) / N) : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
          simp only [Complex.ofReal_natCast]; rw [hcast]; push_cast; field_simp [hNne]
        have hexp_shift :
            Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (((n.1 + r) % N : ℕ) : ℝ) / (N : ℝ)) =
              Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * ((n.1 + r : ℕ) : ℝ) / (N : ℝ)) := by
          rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
        rw [hexp_shift, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hw, hφ]; push_cast; ring
  rw [hreidx, ← Finset.sum_mul, cycleEigenvalue_complex hN]

private lemma sum_roots_of_unity_Ico {N : ℕ} (hN : 2 ≤ N) (d : ℤ) :
    (∑ m ∈ Finset.Ico 1 N,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (d : ℝ) / (N : ℝ))) =
      if (N : ℤ) ∣ d then (N : ℂ) - 1 else -1 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℝ) / (N : ℝ))
  have hzpow : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (d : ℝ) / (N : ℝ)) = z ^ m := fun m ↦ by
    simp only [z, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hzpow]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hd : (N : ℤ) ∣ d
  · obtain ⟨q, rfl⟩ := hd
    have hz1 : z = 1 := by
      simp only [z]
      have harg : (2 : ℂ) * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℝ) / (N : ℝ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hz1, Nat.cast_sub (by omega : 1 ≤ N)]
  · have hzne : z ≠ 1 := by
      intro hz1; rw [Complex.exp_eq_one_iff] at hz1; obtain ⟨q, hq⟩ := hz1
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (2 : ℂ) * Real.pi * Complex.I * (d : ℝ) =
          (2 * Real.pi * Complex.I) * ((q : ℂ) * (N : ℂ)) := by
        calc
          (2 : ℂ) * Real.pi * Complex.I * (d : ℝ)
              = ((2 : ℂ) * Real.pi * Complex.I * (d : ℝ) / (N : ℝ)) * (N : ℂ) := by
                push_cast; field_simp [hNne]
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hq]
          _ = (2 * Real.pi * Complex.I) * ((q : ℂ) * (N : ℂ)) := by ring
      have hdq : d = (N : ℤ) * q := by
        exact_mod_cast (mul_left_cancel₀ hpi hmul).trans (mul_comm _ _)
      exact hd ⟨q, hdq⟩
    have hzN : z ^ N = 1 := by
      simp only [z, ← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℝ) / (N : ℝ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ m ∈ Finset.range N, z ^ m = 0 := by
      rw [geom_sum_eq hzne N, hzN, sub_self, zero_div]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N), pow_zero] at hgeom
    simp only [hd, ↓reduceIte]; linear_combination hgeom

theorem detResistance_eq_spectral {a : ℝ} {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (detNetwork a N).effectiveResistance ⟨0, by omega⟩ i =
      (1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
        (Complex.normSq
          (1 - Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (i.1 : ℝ) / (N : ℝ)))) /
          cycleEigenvalue a N m := by
  let R := detNetwork a N
  have hconn : R.Connected := detNetwork_connected a N (by omega)
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, R.effectiveResistance_self]; simp
  · let k : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
    have hi_eq : i = ⟨k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
    rw [hi_eq, effectiveResistance_eq_groundedInv hN hconn k]
    let φ : ℕ → ℕ → ℂ := fun m n ↦
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (n : ℝ) / (N : ℝ))
    let ψ : ℕ → ℕ → ℂ := fun m n ↦
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (n : ℝ) / (N : ℝ))
    let u : Fin (N - 1) → ℝ := fun j ↦
      (1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
        ((1 - ψ m (k.1 + 1)) * (1 - φ m (j.1 + 1))).re / cycleEigenvalue a N m
    have huExt : ∀ n : Fin N, extendGrounded u n =
        (1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
          ((1 - ψ m (k.1 + 1)) * (1 - φ m n.1)).re / cycleEigenvalue a N m := by
      intro n
      by_cases hn0 : n.1 = 0
      · have hn_eq : n = ⟨0, by omega⟩ := Fin.ext hn0
        rw [hn_eq]; simp [φ]
      · let j : Fin (N - 1) := ⟨n.1 - 1, by omega⟩
        have hn_eq : n = ⟨j.1 + 1, by omega⟩ := by ext; dsimp [j]; omega
        rw [hn_eq, extendGrounded_succ]
    have hAu : ∀ j : Fin (N - 1),
        ((groundedLaplacian R) *ᵥ u) j = if j = k then 1 else 0 := by
      intro j
      let vj : Fin N := ⟨j.1 + 1, by omega⟩
      have hstep1 : ((groundedLaplacian R) *ᵥ u) j =
          ∑ n' : Fin N, R.laplacianMatrix vj n' * extendGrounded u n' := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
        simp only [extendGrounded_zero, mul_zero, zero_add]
        rw [sum_fin_erase_zero hN]; simp [mulVec, dotProduct, groundedLaplacian_apply, vj]
      have hstep2 : ∑ n' : Fin N, R.laplacianMatrix vj n' * extendGrounded u n' =
          ∑ n' : Fin N, R.laplacianMatrix vj n' *
            ((1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
              ((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)).re / cycleEigenvalue a N m) :=
        Finset.sum_congr rfl fun n' _ ↦ by rw [huExt n']
      have hswap_sum :
          (∑ n' : Fin N, R.laplacianMatrix vj n' *
            ((1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
              ((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)).re / cycleEigenvalue a N m)) =
          (1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
            ∑ n' : Fin N, R.laplacianMatrix vj n' *
              (((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)).re / cycleEigenvalue a N m) := by
        calc
          (∑ n' : Fin N, R.laplacianMatrix vj n' *
              ((1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
                ((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)).re / cycleEigenvalue a N m))
              = ∑ n' : Fin N, ∑ m ∈ Finset.Ico 1 N,
                  (1 / (N : ℝ)) * (R.laplacianMatrix vj n' *
                    (((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)).re / cycleEigenvalue a N m)) := by
                refine Finset.sum_congr rfl fun n' _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = (1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
                ∑ n' : Fin N, R.laplacianMatrix vj n' *
                  (((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)).re / cycleEigenvalue a N m) := by
                rw [Finset.sum_comm, Finset.mul_sum]
                exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
      rw [hstep1, hstep2, hswap_sum]
      have hinner_m : ∀ m ∈ Finset.Ico 1 N,
          ∑ n' : Fin N, R.laplacianMatrix vj n' *
            (((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)).re / cycleEigenvalue a N m) =
          ((1 - ψ m (k.1 + 1)) * (-φ m (j.1 + 1))).re := by
        intro m hm
        obtain ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hm
        have hlam_ne : cycleEigenvalue a N m ≠ 0 := (cycleEigenvalue_pos hN hm1 hmN).ne'
        have hrow0 : ∑ n' : Fin N, R.laplacianMatrix vj n' = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (R.laplacianMatrix_mulVec_const 1) vj
        have hcplx_sum :
            ∑ n' : Fin N, (R.laplacianMatrix vj n' : ℂ) * ((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)) =
              (1 - ψ m (k.1 + 1)) * (-(cycleEigenvalue a N m : ℂ) * φ m (j.1 + 1)) := by
          have hdecomp : ∀ n' : Fin N,
              (R.laplacianMatrix vj n' : ℂ) * ((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)) =
                (1 - ψ m (k.1 + 1)) *
                  ((R.laplacianMatrix vj n' : ℂ) - (R.laplacianMatrix vj n' : ℂ) * φ m n'.1) :=
            fun n' ↦ by ring
          simp_rw [hdecomp, ← Finset.mul_sum, Finset.sum_sub_distrib]
          have h0c : ∑ n' : Fin N, (R.laplacianMatrix vj n' : ℂ) = 0 := by exact_mod_cast hrow0
          rw [h0c, zero_sub, detLaplacian_fourier_eigenvector hN vj]; dsimp [vj, φ]; ring
        have hre_sum :
            ∑ n' : Fin N, R.laplacianMatrix vj n' * ((1 - ψ m (k.1 + 1)) * (1 - φ m n'.1)).re =
              ((1 - ψ m (k.1 + 1)) * (-(cycleEigenvalue a N m : ℂ) * φ m (j.1 + 1))).re := by
          simpa [Complex.re_sum] using congrArg Complex.re hcplx_sum
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        rw [hre_sum]
        have hassoc : (1 - ψ m (k.1 + 1)) * (-(cycleEigenvalue a N m : ℂ) * φ m (j.1 + 1)) =
            (cycleEigenvalue a N m : ℂ) * ((1 - ψ m (k.1 + 1)) * (-φ m (j.1 + 1))) := by ring
        rw [hassoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_div_cancel_left₀ _ hlam_ne]
      rw [Finset.sum_congr rfl hinner_m]
      have hexpand : ∀ m : ℕ,
          (1 - ψ m (k.1 + 1)) * (-φ m (j.1 + 1)) =
            Complex.exp
                (2 * Real.pi * Complex.I * (m : ℝ) * (((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) / (N : ℝ)) -
              Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        intro m
        have hprod : ψ m (k.1 + 1) * φ m (j.1 + 1) =
            Complex.exp
              (2 * Real.pi * Complex.I * (m : ℝ) * (((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) / (N : ℝ)) := by
          simp only [ψ, φ, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
        calc
          (1 - ψ m (k.1 + 1)) * (-φ m (j.1 + 1))
              = ψ m (k.1 + 1) * φ m (j.1 + 1) - φ m (j.1 + 1) := by ring
          _ = _ := by rw [hprod]
      have hroot1 := sum_roots_of_unity_Ico hN ((j.1 : ℤ) - (k.1 : ℤ))
      have hroot2 := sum_roots_of_unity_Ico hN (j.1 + 1 : ℤ)
      push_cast at hroot1 hroot2
      simp_rw [hexpand]
      rw [← Complex.re_sum, Finset.sum_sub_distrib]
      push_cast
      rw [hroot1, hroot2]
      have hndiv1 : ¬ ((N : ℤ) ∣ (j.1 + 1 : ℤ)) := fun hdvd ↦ by
        have hle := Int.le_of_dvd (by omega) hdvd; omega
      have hdiv_iff : ((N : ℤ) ∣ ((j.1 : ℤ) - (k.1 : ℤ))) ↔ j = k := by
        refine ⟨fun ⟨q, hq⟩ ↦ ?_, by rintro rfl; simp⟩
        have hq0 : q = 0 := by
          nlinarith [show (0 : ℤ) < N by omega,
            show -((N : ℤ) - 1) ≤ (j.1 : ℤ) - (k.1 : ℤ) by omega,
            show (j.1 : ℤ) - (k.1 : ℤ) ≤ (N : ℤ) - 1 by omega]
        subst hq0; ext; omega
      simp only [hndiv1, ↓reduceIte, hdiv_iff]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, Complex.sub_re, Complex.natCast_re, Complex.one_re,
          Complex.neg_re]
        field_simp; ring
      · simp [hjk]
    have hu_eq : u = (groundedLaplacian R)⁻¹ *ᵥ (fun j ↦ if j = k then 1 else 0) := by
      have hinv_mul : (groundedLaplacian R)⁻¹ * groundedLaplacian R = 1 :=
        Matrix.nonsing_inv_mul _ (groundedLaplacian_det_isUnit hN hconn)
      calc
        u = (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
        _ = ((groundedLaplacian R)⁻¹ * groundedLaplacian R) *ᵥ u := by rw [hinv_mul]
        _ = (groundedLaplacian R)⁻¹ *ᵥ ((groundedLaplacian R) *ᵥ u) :=
              (Matrix.mulVec_mulVec u _ _).symm
        _ = (groundedLaplacian R)⁻¹ *ᵥ (fun j ↦ if j = k then 1 else 0) := by
              congr 1; ext j; exact hAu j
    have huk : u k = (groundedLaplacian R)⁻¹ k k := by rw [hu_eq]; simp [mulVec, dotProduct]
    rw [← huk]; simp only [u]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    have hconj : 1 - ψ m (k.1 + 1) = starRingEnd ℂ (1 - φ m (k.1 + 1)) := by
      simp only [map_sub, map_one, ψ, φ, ← Complex.exp_conj, map_div₀, map_mul,
        Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I]
      congr 2; ring
    rw [hconj, ← Complex.normSq_eq_conj_mul_self]; simp [φ]

/-! ### Spectral Lower Bound and Deterministic Resistance Bound -/

private lemma card_Icc_spectral_band {N m : ℕ} (hm1 : 1 ≤ m) (hm12 : 12 * m ≤ N) :
    (N : ℝ) / (12 * (m : ℝ)) ≤
      ((Finset.Icc ((N + 6 * m - 1) / (6 * m)) (N / (3 * m))).card : ℝ) := by
  have hLmul : ((N + 6 * m - 1) / (6 * m)) * (6 * m) ≤ N + 6 * m :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
  have hm3 : 0 < 3 * m := by omega
  have hUmul : N + 1 ≤ N / (3 * m) * (3 * m) + 3 * m := Nat.lt_div_mul_add hm3
  have hLU : (N + 6 * m - 1) / (6 * m) ≤ N / (3 * m) := by
    by_contra hlt
    have h1 : (N / (3 * m) + 1) * (6 * m) ≤ ((N + 6 * m - 1) / (6 * m)) * (6 * m) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (N / (3 * m) + 1) * (6 * m) = 2 * (N / (3 * m) * (3 * m) + 3 * m) := by ring
    have h3 : 2 * (N + 1) ≤ N + 6 * m := by nlinarith
    omega
  rw [Nat.card_Icc ((N + 6 * m - 1) / (6 * m)) (N / (3 * m)), div_le_iff₀ (by positivity)]
  have hnat : N ≤ (N / (3 * m) + 1 - (N + 6 * m - 1) / (6 * m)) * (12 * m) := by
    have h1 : (N / (3 * m) + 1 - (N + 6 * m - 1) / (6 * m)) * (6 * m) +
        ((N + 6 * m - 1) / (6 * m)) * (6 * m) = (N / (3 * m) + 1) * (6 * m) := by
      rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right _ (by omega))]
    have h2 : (N / (3 * m) + 1) * (6 * m) = 2 * (N / (3 * m) * (3 * m) + 3 * m) := by ring
    have h3 : (N / (3 * m) + 1 - (N + 6 * m - 1) / (6 * m)) * (12 * m) =
        2 * ((N / (3 * m) + 1 - (N + 6 * m - 1) / (6 * m)) * (6 * m)) := by ring
    have h4 : 2 * (N + 1) ≤
        (N / (3 * m) + 1 - (N + 6 * m - 1) / (6 * m)) * (6 * m) + (N + 6 * m) := by nlinarith
    omega
  exact_mod_cast hnat

theorem cycleEigenvalue_ge_etaConst {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ N) :
    etaConst a * ((m : ℝ) / (N : ℝ)) ^ (1 - a) ≤ cycleEigenvalue a N m := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hterm_nonneg : ∀ r ∈ Finset.Ico 1 N,
      0 ≤ (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
        (1 - Real.cos (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ))) := by
    intro r hr; obtain ⟨hr1, hrN⟩ := Finset.mem_Ico.mp hr
    have hd : 0 < (cycleNatDist N 0 r : ℝ) := by
      rw [Nat.cast_pos]; simp only [cycleNatDist, lt_min_iff]; omega
    exact mul_nonneg (Real.rpow_pos_of_pos hd _).le (sub_nonneg.mpr (Real.cos_le_one _))
  by_cases hm12 : 12 * m ≤ N
  · let S := Finset.Icc ((N + 6 * m - 1) / (6 * m)) (N / (3 * m))
    have hLge : 1 ≤ (N + 6 * m - 1) / (6 * m) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hsub : S ⊆ Finset.Ico 1 N := by
      intro r hr; obtain ⟨hrL, hrU⟩ := Finset.mem_Icc.mp hr
      have hUlt : N / (3 * m) < N := Nat.div_lt_self (by omega) (by omega)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hUhalf : 2 * (N / (3 * m)) ≤ N := by
      have : (N / (3 * m)) * (3 * m) ≤ N := Nat.div_mul_le_self _ _; nlinarith
    have hband_term : ∀ r ∈ S,
        (1 / 2 : ℝ) * ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2) ≤
          (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
            (1 - Real.cos (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ))) := by
      intro r hr; obtain ⟨hrL, hrU⟩ := Finset.mem_Icc.mp hr
      have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hd_eq : cycleNatDist N 0 r = r := by unfold cycleNatDist; simp; omega
      rw [hd_eq]
      have hUmul : 3 * m * r ≤ N := by
        have h1 : (N / (3 * m)) * (3 * m) ≤ N := Nat.div_mul_le_self _ _; nlinarith
      have hcos_le : Real.cos (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ)) ≤ 1 / 2 := by
        have hLmul : N ≤ 6 * m * r := by
          have hm6 : 0 < 6 * m := by omega
          have h0 : N + 6 * m ≤ N + 6 * m - 1 + 1 := by omega
          have h1 : N + 6 * m - 1 + 1 ≤ (N + 6 * m - 1) / (6 * m) * (6 * m) + 6 * m :=
            Nat.lt_div_mul_add hm6
          have h2 : ((N + 6 * m - 1) / (6 * m)) * (6 * m) ≤ r * (6 * m) :=
            Nat.mul_le_mul_right _ hrL
          nlinarith [show r * (6 * m) = 6 * m * r by ring]
        have hlo : Real.pi / 3 ≤ 2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ) := by
          rw [le_div_iff₀ hNpos]; have : (N : ℝ) ≤ 6 * (m : ℝ) * (r : ℝ) := by exact_mod_cast hLmul
          nlinarith [Real.pi_pos]
        have hhi : 2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ) ≤ 2 * Real.pi / 3 := by
          rw [div_le_iff₀ hNpos]; have : 3 * (m : ℝ) * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hUmul
          nlinarith [Real.pi_pos]
        exact (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hlo
          ).trans_eq Real.cos_pi_div_three
      have hrpow_ge : ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2) ≤ (r : ℝ) ^ (a - 2) := by
        refine Real.rpow_le_rpow_of_nonpos hrpos ?_ (by linarith)
        rw [le_div_iff₀ (by positivity)]
        have hrUmul : (r : ℝ) * (3 * (m : ℝ)) ≤ (N : ℝ) := by
          exact_mod_cast (show r * (3 * m) ≤ N by nlinarith)
        linarith
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul hrpow_ge (by linarith) (by norm_num) (Real.rpow_pos_of_pos hrpos _).le
    have hsum_ge :
        ((S.card : ℝ) * ((1 / 2 : ℝ) * ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2))) ≤
          cycleEigenvalue a N m := by
      calc
        (S.card : ℝ) * ((1 / 2 : ℝ) * ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2))
            = ∑ _r ∈ S, (1 / 2 : ℝ) * ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ S, (cycleNatDist N 0 r : ℝ) ^ (a - 2) *
              (1 - Real.cos (2 * Real.pi * (m : ℝ) * (r : ℝ) / (N : ℝ))) :=
            Finset.sum_le_sum hband_term
        _ ≤ cycleEigenvalue a N m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ ↦ hterm_nonneg r hr
    have hcoeff_pos : 0 < (1 / 2 : ℝ) * ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have halg :
        ((N : ℝ) / (12 * (m : ℝ))) * ((1 / 2 : ℝ) * ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2)) =
          (3 ^ (2 - a) / 24) * ((m : ℝ) / (N : ℝ)) ^ (1 - a) := by
      have hinv : (N : ℝ) / (3 * (m : ℝ)) = (3 * ((m : ℝ) / (N : ℝ)))⁻¹ := by field_simp
      rw [hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ))]
      have hsplit : ((m : ℝ) / (N : ℝ)) ^ (2 - a) =
          ((m : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ)) ^ (1 - a) := by
        have hexp : (2 - a : ℝ) = 1 + (1 - a) := by ring
        rw [hexp, Real.rpow_add (by positivity), Real.rpow_one]
      rw [hsplit]; field_simp; ring
    calc
      etaConst a * ((m : ℝ) / (N : ℝ)) ^ (1 - a)
          ≤ (3 ^ (2 - a) / 24) * ((m : ℝ) / (N : ℝ)) ^ (1 - a) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos (by positivity) _).le
      _ = ((N : ℝ) / (12 * (m : ℝ))) * ((1 / 2 : ℝ) * ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2)) :=
            halg.symm
      _ ≤ (S.card : ℝ) * ((1 / 2 : ℝ) * ((N : ℝ) / (3 * (m : ℝ))) ^ (a - 2)) :=
            mul_le_mul_of_nonneg_right (card_Icc_spectral_band hm1 hm12) hcoeff_pos.le
      _ ≤ cycleEigenvalue a N m := hsum_ge
  · push Not at hm12
    have hsingle : 1 - Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ≤ cycleEigenvalue a N m := by
      have h := Finset.single_le_sum hterm_nonneg (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      have hd1 : cycleNatDist N 0 1 = 1 := by simp only [cycleNatDist]; omega
      rwa [hd1, Nat.cast_one, Real.one_rpow, one_mul, mul_one] at h
    have hlo : Real.pi / 6 ≤ 2 * Real.pi * (m : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]; have hm12' : (N : ℝ) < 12 * (m : ℝ) := by exact_mod_cast hm12
      nlinarith [Real.pi_pos]
    have hhi : 2 * Real.pi * (m : ℝ) / (N : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]; have hm2' : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have hcos_le : Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ≤ Real.sqrt 3 / 2 :=
      (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hhi hlo).trans_eq Real.cos_pi_div_six
    have hpow_le : ((m : ℝ) / (N : ℝ)) ^ (1 - a) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by linarith)
      rw [div_le_one hNpos]; exact_mod_cast (show m ≤ N by omega)
    have h1sqrt : 0 < 1 - Real.sqrt 3 / 2 := by
      have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    calc
      etaConst a * ((m : ℝ) / (N : ℝ)) ^ (1 - a)
          ≤ (1 - Real.sqrt 3 / 2) * ((m : ℝ) / (N : ℝ)) ^ (1 - a) :=
            mul_le_mul_of_nonneg_right
              (min_le_right _ _) (Real.rpow_pos_of_pos (by positivity) _).le
      _ ≤ (1 - Real.sqrt 3 / 2) * 1 := mul_le_mul_of_nonneg_left hpow_le h1sqrt.le
      _ ≤ 1 - Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) := by linarith
      _ ≤ cycleEigenvalue a N m := hsingle

private lemma normSq_one_sub_exp_mul_I_le_four (θ : ℝ) :
    Complex.normSq (1 - Complex.exp ((θ : ℂ) * Complex.I)) ≤ 4 := by
  rw [Complex.exp_mul_I]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
    Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im,
    Complex.one_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add, zero_sub]
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  nlinarith

private lemma sum_rpow_sub_one_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (a - 1) ≤ (M : ℝ) ^ a / a := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ (a - 1) ≤ (m : ℝ) ^ a / a - ((m - 1 : ℕ) : ℝ) ^ a / a := by
    intro m hm1
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1nonneg : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted ha0.le (sub_nonneg.mpr ha1.le)
      (div_nonneg hm1nonneg hmpos.le) zero_le_one (add_sub_cancel a 1)
    rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hm1nonneg hmpos.le] at hamgm
    have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_pos_of_pos hmpos a).le
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hmpos a).ne'] at hmul
    have hrhs :
        (a * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) + (1 - a)) * (m : ℝ) ^ a =
          (m : ℝ) ^ a - a * (m : ℝ) ^ (a - 1) := by
      have hpow_sub : (m : ℝ) ^ (a - 1) = (m : ℝ) ^ a / (m : ℝ) := by
        rw [Real.rpow_sub hmpos, Real.rpow_one]
      rw [hm1_eq, hpow_sub]; field_simp [hmpos.ne']; ring
    rw [hrhs] at hmul
    have hle : a * (m : ℝ) ^ (a - 1) ≤ (m : ℝ) ^ a - ((m - 1 : ℕ) : ℝ) ^ a := by linarith
    have hdiv := div_le_div_of_nonneg_right hle ha0.le
    rwa [mul_div_cancel_left₀ _ ha0.ne', sub_div] at hdiv
  calc
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (a - 1)
        ≤ ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ a / a - ((m - 1 : ℕ) : ℝ) ^ a / a) :=
          Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Icc.mp hm).1
    _ = (M : ℝ) ^ a / a := by
          induction M with
          | zero => simp [Real.zero_rpow ha0.ne']
          | succ k ih =>
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
            simp only [Nat.add_sub_cancel]; ring

theorem detResistance_le_constD {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (detNetwork a N).effectiveResistance ⟨0, by omega⟩ i ≤ constD a := by
  rw [detResistance_eq_spectral hN i]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let f : ℕ → ℝ := fun m ↦ 4 / cycleEigenvalue a N m
  have hnum : ∀ m ∈ Finset.Ico 1 N,
      Complex.normSq
        (1 - Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (i.1 : ℝ) / (N : ℝ))) /
        cycleEigenvalue a N m ≤ f m := by
    intro m hm; obtain ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hm
    refine div_le_div_of_nonneg_right ?_ (cycleEigenvalue_pos hN hm1 hmN).le
    have harg : (2 : ℂ) * Real.pi * Complex.I * (m : ℝ) * (i.1 : ℝ) / (N : ℝ) =
        ((2 * Real.pi * (m : ℝ) * (i.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]; exact normSq_one_sub_exp_mul_I_le_four _
  let S₁ := Finset.Icc 1 (N / 2); let S₂ := S₁.image (fun m ↦ N - m)
  have hcov : Finset.Ico 1 N ⊆ S₁ ∪ S₂ := by
    intro m hm; obtain ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hm; rw [Finset.mem_union]
    by_cases hmhalf : m ≤ N / 2
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hm1, hmhalf⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
  have hf_nonneg : ∀ m ∈ S₁ ∪ S₂, 0 ≤ f m := by
    intro m hm; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hm
    rcases hm with ⟨hm1, _⟩ | ⟨k, hk, rfl⟩
    · exact div_nonneg (by norm_num) (cycleEigenvalue_pos hN hm1 (by omega)).le
    · obtain ⟨hk1, hkhalf⟩ := Finset.mem_Icc.mp hk
      exact div_nonneg (by norm_num) (cycleEigenvalue_pos hN (by omega) (by omega)).le
  have hS₂ : ∑ m ∈ S₂, f m = ∑ m ∈ S₁, f m := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
      simp only [f, cycleEigenvalue_symm hm1 (by omega : m < N)]
    · intro m₁ hm₁ m₂ hm₂ h
      obtain ⟨_, hm₁'⟩ := Finset.mem_Icc.mp hm₁
      obtain ⟨_, hm₂'⟩ := Finset.mem_Icc.mp hm₂; dsimp at h; omega
  have hhalf_sum : ∑ m ∈ Finset.Ico 1 N, f m ≤ 2 * ∑ m ∈ S₁, f m := by
    have hunion := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := f)
    have hinter_nonneg : 0 ≤ ∑ m ∈ S₁ ∩ S₂, f m :=
      Finset.sum_nonneg fun m hm ↦
        hf_nonneg m (Finset.mem_union_left _ (Finset.mem_of_mem_inter_left hm))
    have hsub_le : ∑ m ∈ Finset.Ico 1 N, f m ≤ ∑ m ∈ S₁ ∪ S₂, f m :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun m hm _ ↦ hf_nonneg m hm
    linarith
  have hterm_bound : ∀ m ∈ S₁,
      f m ≤ (4 * (N : ℝ) ^ (1 - a) / etaConst a) * (m : ℝ) ^ (a - 1) := by
    intro m hm; obtain ⟨hm1, hmhalf⟩ := Finset.mem_Icc.mp hm
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlam_ge := cycleEigenvalue_ge_etaConst ha0 ha1 hm1 (by omega : 2 * m ≤ N)
    have hlow_pos : 0 < etaConst a * ((m : ℝ) / (N : ℝ)) ^ (1 - a) :=
      mul_pos etaConst_pos (Real.rpow_pos_of_pos (by positivity) _)
    refine (div_le_div_of_nonneg_left (by norm_num) hlow_pos hlam_ge).trans_eq ?_
    have hm_neg : ((m : ℝ) ^ (1 - a))⁻¹ = (m : ℝ) ^ (a - 1) := by
      rw [← Real.rpow_neg hmpos.le, neg_sub]
    rw [Real.div_rpow hmpos.le hNpos.le (1 - a), div_eq_mul_inv (4 : ℝ), mul_inv,
      inv_div, div_eq_mul_inv ((N : ℝ) ^ (1 - a)), hm_neg]; ring
  have hhalf_le : (N / 2 : ℕ) ≤ (N : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self N 2
  have heta : 0 < etaConst a := etaConst_pos
  have hpref_nonneg : 0 ≤ 8 * (N : ℝ) ^ (-a) / etaConst a := by positivity
  calc
    (1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N,
        Complex.normSq
          (1 - Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (i.1 : ℝ) / (N : ℝ))) /
          cycleEigenvalue a N m
        ≤ (1 / (N : ℝ)) * ∑ m ∈ Finset.Ico 1 N, f m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hnum) (by positivity)
    _ ≤ (1 / (N : ℝ)) * (2 * ∑ m ∈ S₁, f m) :=
          mul_le_mul_of_nonneg_left hhalf_sum (by positivity)
    _ ≤ (1 / (N : ℝ)) *
          (2 * ∑ m ∈ S₁, (4 * (N : ℝ) ^ (1 - a) / etaConst a) * (m : ℝ) ^ (a - 1)) := by
          gcongr with m hm; exact hterm_bound m hm
    _ = (8 * (N : ℝ) ^ (-a) / etaConst a) * ∑ m ∈ S₁, (m : ℝ) ^ (a - 1) := by
          rw [← Finset.mul_sum]
          have hNpow : (N : ℝ) ^ (1 - a) / (N : ℝ) = (N : ℝ) ^ (-a) := by
            have hexp : (1 - a : ℝ) = 1 + (-a) := by ring
            rw [hexp, Real.rpow_add hNpos, Real.rpow_one]; field_simp [hNpos.ne']
          rw [← hNpow]; ring
    _ ≤ (8 * (N : ℝ) ^ (-a) / etaConst a) * (((N / 2 : ℕ) : ℝ) ^ a / a) :=
          mul_le_mul_of_nonneg_left (sum_rpow_sub_one_le ha0 ha1 (N / 2)) hpref_nonneg
    _ ≤ (8 * (N : ℝ) ^ (-a) / etaConst a) * (((N : ℝ) / 2) ^ a / a) := by gcongr
    _ = constD a := by
          have hhalf_pow : ((N : ℝ) / 2) ^ a = (N : ℝ) ^ a * (2 : ℝ) ^ (-a) := by
            rw [Real.div_rpow hNpos.le (by norm_num) a, div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          have hNN : (N : ℝ) ^ (-a) * (N : ℝ) ^ a = 1 := by
            rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
          have h8 : (8 : ℝ) * (2 : ℝ) ^ (-a) = (2 : ℝ) ^ (3 - a) := by
            rw [show (3 - a : ℝ) = 3 + (-a) by ring, Real.rpow_add (by norm_num)]; norm_num
          rw [hhalf_pow, constD_def]
          linear_combination ((8 * (2 : ℝ) ^ (-a)) / (a * etaConst a)) * hNN +
            (1 / (a * etaConst a)) * h8

/-! ### Random Conductance Comparison -/

private lemma groundedLaplacian_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {N : ℕ} {R : Ω → ElectricalNetwork.ResistorNetwork (Fin N)}
    (hR_int : ∀ v w : Fin N, v ≠ w → Integrable (fun ω ↦ ((R ω).conductance v w)⁻¹) ℙ)
    (i j : Fin (N - 1)) :
    AEMeasurable (fun ω ↦ groundedLaplacian (R ω) i j) ℙ := by
  have hoff_meas : ∀ v w : Fin N, v ≠ w → AEMeasurable (fun ω ↦ (R ω).conductance v w) ℙ := by
    intro v w hvw
    have hinv_eq : (fun ω ↦ (R ω).conductance v w) = fun ω ↦ (((R ω).conductance v w)⁻¹)⁻¹ := by
      ext ω; exact (inv_inv _).symm
    rw [hinv_eq]; exact measurable_id.inv.comp_aemeasurable (hR_int v w hvw).aemeasurable
  let vi : Fin N := ⟨i.1 + 1, by omega⟩; let vj : Fin N := ⟨j.1 + 1, by omega⟩
  by_cases hij : i = j
  · subst hij
    have heq : (fun ω ↦ groundedLaplacian (R ω) i i) =
        fun ω ↦ ∑ k ∈ Finset.univ.erase vi, (R ω).conductance vi k := by
      ext ω
      rw [groundedLaplacian_apply, (R ω).laplacianMatrix_apply_diag vi]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ vi), (R ω).conductance_self vi,
        zero_add]
    rw [heq]; exact Finset.aemeasurable_fun_sum _ fun k hk ↦
      hoff_meas vi k (Finset.ne_of_mem_erase hk).symm
  · have hvij : vi ≠ vj := fun h ↦ hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp [vi, vj] at this; omega))
    have heq : (fun ω ↦ groundedLaplacian (R ω) i j) = fun ω ↦ -(R ω).conductance vi vj := by
      ext ω; rw [groundedLaplacian_apply, (R ω).laplacianMatrix_apply_ne hvij]
    rw [heq]; exact (hoff_meas vi vj hvij).neg

private lemma det_fin_measurable (n : ℕ) :
    Measurable (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).det) := by
  have heq : (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).det) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k := by
    ext M; simp [Matrix.det_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul
    (Finset.measurable_prod _ fun k _ ↦ (measurable_pi_apply k).comp (measurable_pi_apply (σ k))) _

private lemma inv_fin_succ_measurable (m : ℕ) (i j : Fin (m + 1)) :
    Measurable (fun M : Fin (m + 1) → Fin (m + 1) → ℝ ↦ (Matrix.of M)⁻¹ i j) := by
  have hadj :
      Measurable (fun M : Fin (m + 1) → Fin (m + 1) → ℝ ↦ (Matrix.of M).adjugate i j) := by
    have heq : (fun M : Fin (m + 1) → Fin (m + 1) → ℝ ↦ (Matrix.of M).adjugate i j) =
        fun M ↦ (Matrix.of (Function.update M j (Pi.single i 1))).det := by
      ext M; rw [Matrix.adjugate_apply]; congr 1
    rw [heq]
    refine (det_fin_measurable (m + 1)).comp (measurable_pi_iff.mpr fun r ↦ ?_)
    by_cases hr : r = j
    · subst hr; simp [measurable_const]
    · simpa [hr] using measurable_pi_apply r
  have heq : (fun M : Fin (m + 1) → Fin (m + 1) → ℝ ↦ (Matrix.of M)⁻¹ i j) =
      fun M ↦ (Matrix.of M).det⁻¹ * (Matrix.of M).adjugate i j := by
    ext M; simp [Matrix.inv_def]
  rw [heq]
  exact (measurable_id.inv.comp (det_fin_measurable (m + 1))).mul hadj

private lemma groundedLaplacian_inv_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {N : ℕ} {R : Ω → ElectricalNetwork.ResistorNetwork (Fin N)}
    (hR_int : ∀ v w : Fin N, v ≠ w → Integrable (fun ω ↦ ((R ω).conductance v w)⁻¹) ℙ)
    (i j : Fin (N - 1)) :
    AEStronglyMeasurable (fun ω ↦ (groundedLaplacian (R ω))⁻¹ i j) ℙ := by
  have hm : N - 1 = (N - 2) + 1 := by have : 0 < N - 1 := Fin.pos i; omega
  let G : Ω → Fin ((N - 2) + 1) → Fin ((N - 2) + 1) → ℝ :=
    fun ω r s ↦ groundedLaplacian (R ω) (r.cast hm.symm) (s.cast hm.symm)
  have hG_meas : AEMeasurable G ℙ := by
    rw [aemeasurable_pi_iff]; intro r; rw [aemeasurable_pi_iff]; intro s
    exact groundedLaplacian_aemeasurable hR_int _ _
  have heq : (fun ω ↦ (groundedLaplacian (R ω))⁻¹ i j) =
      fun ω ↦ (Matrix.of (G ω))⁻¹ (i.cast hm) (j.cast hm) := by
    ext ω
    have hmat :
        Matrix.of (G ω) = (groundedLaplacian (R ω)).reindex (finCongr hm) (finCongr hm) := by
      ext r s; simp [G, Matrix.reindex_apply]
    rw [hmat, Matrix.inv_reindex, Matrix.reindex_apply]; simp
  rw [heq]
  exact ((inv_fin_succ_measurable (N - 2) (i.cast hm) (j.cast hm)).comp_aemeasurable
    hG_meas).aestronglyMeasurable

private def singleEdgeUnitFlow {N : ℕ} (src dst : Fin N) (v w : Fin N) : ℝ :=
  (if v = src ∧ w = dst then 1 else 0) - (if w = src ∧ v = dst then 1 else 0)

private lemma singleEdgeUnitFlow_isUnitFlow {N : ℕ}
    {R : ElectricalNetwork.ResistorNetwork (Fin N)}
    (hpos : IsPositiveConductance R.conductance) (src dst : Fin N) (hne : src ≠ dst) :
    R.IsUnitFlow src dst (singleEdgeUnitFlow src dst) := by
  rw [R.isUnitFlow_def, R.isFlow_iff]
  refine ⟨⟨fun v w ↦ by simp only [singleEdgeUnitFlow]; ring, fun v w h0 ↦ ?_⟩, fun v ↦ ?_⟩
  · have hvw : v = w := by_contra fun hne' ↦ (hpos.2 v w hne').ne' h0
    subst hvw; simp [singleEdgeUnitFlow]
  · rw [ElectricalNetwork.flowDivergence_apply, ElectricalNetwork.unitDemand_def]
    simp only [singleEdgeUnitFlow, Finset.sum_sub_distrib]
    by_cases hvs : v = src
    · subst hvs; simp [hne]
    · by_cases hvd : v = dst
      · subst hvd; simp [hvs]
      · simp [hvs, hvd]

private lemma singleEdgeUnitFlow_energy {N : ℕ}
    {R : ElectricalNetwork.ResistorNetwork (Fin N)} (src dst : Fin N) (hne : src ≠ dst) :
    R.flowEnergy (singleEdgeUnitFlow src dst) = (R.conductance src dst)⁻¹ := by
  rw [R.flowEnergy_def]
  simp only [ElectricalNetwork.ResistorNetwork.resistance_def, singleEdgeUnitFlow]
  have hrow : ∀ v : Fin N,
      (∑ w : Fin N, (R.conductance v w)⁻¹ *
        ((if v = src ∧ w = dst then (1 : ℝ) else 0) -
          (if w = src ∧ v = dst then 1 else 0)) ^ 2) =
      if v = src then (R.conductance src dst)⁻¹
      else if v = dst then (R.conductance dst src)⁻¹ else 0 := by
    intro v
    by_cases hvs : v = src
    · subst hvs; rw [Finset.sum_eq_single dst
        (fun w _ hwd ↦ by simp [hwd, hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [hne]
    · by_cases hvd : v = dst
      · subst hvd; rw [Finset.sum_eq_single src
          (fun w _ hws ↦ by simp [hws, Ne.symm hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp [Ne.symm hne]
      · simp only [hvs, hvd, ↓reduceIte]; exact Finset.sum_eq_zero fun w _ ↦ by simp
  simp_rw [hrow]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ src),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩)]
  have hrest : ∑ v ∈ (Finset.univ.erase src).erase dst,
      (if v = src then (R.conductance src dst)⁻¹
        else if v = dst then (R.conductance dst src)⁻¹ else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv), Finset.ne_of_mem_erase hv]
  rw [hrest, add_zero]; simp only [↓reduceIte, Ne.symm hne, R.conductance_symm dst src]; ring

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ x ∈ s, Integrable (f x) ℙ) :
    Integrable (fun ω ↦ ∑ x ∈ s, f x ω) ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ x ∈ s, Integrable (f x) ℙ) :
    ∫ ω, ∑ x ∈ s, f x ω ∂ℙ = ∑ x ∈ s, ∫ ω, f x ω ∂ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

theorem expected_resistance_le_constB_mul {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {a : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {R : Ω → ElectricalNetwork.ResistorNetwork (Fin N)}
    (hR_pos : ∀ᵐ ω ∂ℙ, IsPositiveConductance (R ω).conductance)
    (hR_int : ∀ v w : Fin N, v ≠ w → Integrable (fun ω ↦ ((R ω).conductance v w)⁻¹) ℙ)
    (hR_bound : ∀ v w : Fin N, v ≠ w →
      ∫ ω, ((R ω).conductance v w)⁻¹ ∂ℙ ≤ constB a / detConductance a N v w)
    (i : Fin N) :
    ∫ ω, (R ω).effectiveResistance ⟨0, by omega⟩ i ∂ℙ ≤
      constB a * (detNetwork a N).effectiveResistance ⟨0, by omega⟩ i := by
  let Rw := detNetwork a N
  have hconn_w : Rw.Connected := detNetwork_connected a N (by omega)
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi_eq]
    have hae0 : (fun ω ↦ (R ω).effectiveResistance ⟨0, by omega⟩ ⟨0, by omega⟩) =ᶠ[ae ℙ] 0 :=
      Filter.Eventually.of_forall fun ω ↦ (R ω).effectiveResistance_self _
    rw [integral_congr_ae hae0, Rw.effectiveResistance_self]; simp
  · let k : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
    have hi_eq : i = ⟨k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
    rw [hi_eq]
    let v0 : Fin N := ⟨0, by omega⟩; let vk : Fin N := ⟨k.1 + 1, by omega⟩
    have hne : vk ≠ v0 := by simp [vk, v0, Fin.ext_iff]
    have hae_eq : (fun ω ↦ (R ω).effectiveResistance v0 vk) =ᶠ[ae ℙ]
        fun ω ↦ (groundedLaplacian (R ω))⁻¹ k k := by
      filter_upwards [hR_pos] with ω hω
      exact effectiveResistance_eq_groundedInv hN
        (isConnected_of_isPositiveConductance (by omega) hω) k
    have hae_nonneg : ∀ᵐ ω ∂ℙ, 0 ≤ (R ω).effectiveResistance v0 vk :=
      Filter.Eventually.of_forall fun ω ↦ (R ω).effectiveResistance_nonneg v0 vk
    have hae_dom : ∀ᵐ ω ∂ℙ, ‖(R ω).effectiveResistance v0 vk‖ ≤ ((R ω).conductance vk v0)⁻¹ := by
      filter_upwards [hR_pos, hae_nonneg] with ω hω hnonneg
      rw [Real.norm_of_nonneg hnonneg, ← singleEdgeUnitFlow_energy vk v0 hne,
        (R ω).effectiveResistance_symm v0 vk]
      exact (R ω).effectiveResistance_le_flowEnergy (singleEdgeUnitFlow_isUnitFlow hω vk v0 hne)
    have hint_res : Integrable (fun ω ↦ (R ω).effectiveResistance v0 vk) ℙ :=
      (hR_int vk v0 hne).mono'
        ((groundedLaplacian_inv_aestronglyMeasurable hR_int k k).congr hae_eq.symm) hae_dom
    obtain ⟨φw, ⟨hφw, _⟩, _⟩ := Rw.existsUnique_isUnitPotential_grounded hconn_w vk v0
    let θw : Fin N → Fin N → ℝ := Rw.ohmCurrent φw
    have hθw_flow : Rw.IsUnitFlow vk v0 θw := hφw.isUnitFlow_ohmCurrent
    have hθw_energy : Rw.flowEnergy θw = Rw.effectiveResistance v0 vk := by
      rw [Rw.effectiveResistance_symm v0 vk, Rw.effectiveResistance_eq_of_isUnitPotential hφw,
        Rw.flowEnergy_ohmCurrent_eq_potential_diff hφw]
    let term : Fin N → Fin N → Ω → ℝ := fun v w' ω ↦
      if v = w' then 0 else ((θw v w') ^ 2) * ((R ω).conductance v w')⁻¹
    have hterm_int : ∀ v w' : Fin N, Integrable (term v w') ℙ := fun v w' ↦ by
      by_cases hvw : v = w'
      · simp [term, hvw]
      · simp only [term, hvw, ↓reduceIte]; exact (hR_int v w' hvw).const_mul _
    have hsum_int :
        Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ v : Fin N, ∑ w' : Fin N, term v w' ω) ℙ :=
      (integrable_finset_sum' _ fun v _ ↦
        integrable_finset_sum' _ fun w' _ ↦ hterm_int v w').const_mul _
    have hae_le :
        (fun ω ↦ (R ω).effectiveResistance v0 vk) ≤ᶠ[ae ℙ]
          fun ω ↦ (1 / 2 : ℝ) * ∑ v : Fin N, ∑ w' : Fin N, term v w' ω := by
      filter_upwards [hR_pos] with ω hω
      have hω_flow : (R ω).IsUnitFlow vk v0 θw := by
        rw [(R ω).isUnitFlow_def, (R ω).isFlow_iff]
        refine ⟨⟨fun x y ↦ Rw.ohmCurrent_skew φw x y, fun x y h0 ↦ ?_⟩, ?_⟩
        · have hxy : x = y := by_contra fun hne' ↦ (hω.2 x y hne').ne' h0
          subst hxy; simp [θw]
        · exact ((Rw.isUnitFlow_def vk v0 θw).mp hθw_flow).2
      rw [(R ω).effectiveResistance_symm v0 vk]
      refine ((R ω).effectiveResistance_le_flowEnergy hω_flow).trans_eq ?_
      rw [(R ω).flowEnergy_def]
      simp only [ElectricalNetwork.ResistorNetwork.resistance_def, term]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
      rcases eq_or_ne v w' with rfl | hvw
      · simp [θw]
      · simp [hvw, mul_comm]
    calc
      ∫ ω, (R ω).effectiveResistance v0 vk ∂ℙ
          ≤ ∫ ω, (1 / 2 : ℝ) * ∑ v : Fin N, ∑ w' : Fin N, term v w' ω ∂ℙ :=
            integral_mono_ae hint_res hsum_int hae_le
      _ = (1 / 2 : ℝ) * ∑ v : Fin N, ∑ w' : Fin N, ∫ ω, term v w' ω ∂ℙ := by
            rw [integral_const_mul, integral_finset_sum' _ fun v _ ↦
              integrable_finset_sum' _ fun w' _ ↦ hterm_int v w']
            congr 1; exact Finset.sum_congr rfl fun v _ ↦
              integral_finset_sum' _ fun w' _ ↦ hterm_int v w'
      _ ≤ (1 / 2 : ℝ) * ∑ v : Fin N, ∑ w' : Fin N,
            (if v = w' then 0 else (θw v w') ^ 2 * (constB a / detConductance a N v w')) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w' _ ↦ ?_) (by norm_num)
            by_cases hvw : v = w'
            · simp [term, hvw]
            · simp only [term, hvw, ↓reduceIte, integral_const_mul]
              exact mul_le_mul_of_nonneg_left (hR_bound v w' hvw) (sq_nonneg _)
      _ = constB a * Rw.flowEnergy θw := by
            rw [Rw.flowEnergy_def]
            simp only [ElectricalNetwork.ResistorNetwork.resistance_def, Rw, detNetwork_conductance]
            have hinner :
                (∑ v : Fin N, ∑ w' : Fin N,
                  (if v = w' then 0 else (θw v w') ^ 2 * (constB a / detConductance a N v w'))) =
                constB a * ∑ v : Fin N, ∑ w' : Fin N,
                  (detConductance a N v w')⁻¹ * (θw v w') ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w' _ ↦ ?_
              rcases eq_or_ne v w' with rfl | hvw
              · simp [θw]
              · simp only [hvw, ↓reduceIte]; ring
            rw [hinner]; ring
      _ = constB a * (detNetwork a N).effectiveResistance v0 vk := by rw [hθw_energy]

theorem expected_resistance_le_constC {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 2 ≤ N)
    {R : Ω → ElectricalNetwork.ResistorNetwork (Fin N)}
    (hR_pos : ∀ᵐ ω ∂ℙ, IsPositiveConductance (R ω).conductance)
    (hR_int : ∀ v w : Fin N, v ≠ w → Integrable (fun ω ↦ ((R ω).conductance v w)⁻¹) ℙ)
    (hR_bound : ∀ v w : Fin N, v ≠ w →
      ∫ ω, ((R ω).conductance v w)⁻¹ ∂ℙ ≤ constB a / detConductance a N v w)
    (i : Fin N) :
    ∫ ω, (R ω).effectiveResistance ⟨0, by omega⟩ i ∂ℙ ≤ constC a :=
  (expected_resistance_le_constB_mul hN hR_pos hR_int hR_bound i).trans
    (mul_le_mul_of_nonneg_left (detResistance_le_constD ha0 ha1 hN i) (constB_pos ha0 ha1).le)

end Papers.arxiv_2609_28503
