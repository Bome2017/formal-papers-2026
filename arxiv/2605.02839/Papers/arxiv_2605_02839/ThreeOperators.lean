module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2605_02839.Defs
import all Papers.arxiv_2605_02839.Defs

/-!
# Three Operators on Formal Hamiltonian Series

This module formalizes Section 2.3 and Equation (3.3) of
D. Treschev, *Combinatorics of Hamiltonian Normal Forms* (`arXiv:2605.02839` v2):

- The coordinate identity $\{H_2, F\} = \mathcal{D} F$ in linearly normal (LN) coordinates.
- The operator algebra of $\mathcal{D}$, $\mathcal{A}$, and $\mathcal{B}$ on `FormalSeries n` and
  on the submodule $\mathcal{F} = \mathrm{HigherOrderSeries}\ n$ (Equation (3.3)).
- **Proposition 2.1** (`prop_D_directSum` / `isCompl_ker_range_opDF`): the direct-sum
  decomposition $\mathcal{F} = \ker \mathcal{D} \oplus \mathrm{im}\,\mathcal{D}$.
- **Corollary 2.1** (`cor_opB_ker`, `cor_opD_opB_range`, `cor_opB_opD_range`, `opDRangeEquiv`):
  invertibility of $\mathcal{D}|_{\mathrm{im}\,\mathcal{D}}$ with partial inverse $\mathcal{B}$.
- The derivation property of $\mathcal{D}$ on the canonical Poisson bracket
  (`opD_poissonBracket`).
- **Lemma 2.2** (`lem_aver_coeff`, `lem_aver_productTopology`): when
  $\lambda_1,\ldots,\lambda_n \in i\mathbb{R}$, the operator $\mathcal{A} F$ coincides with the
  time average $\lim_{T \to +\infty} \frac{1}{T} \int_0^T (F \circ \phi^t)\,dt$ in the product
  topology.
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators Topology
open MvPowerSeries

public section

/-! ## 1. LN Coordinate Formula for $\{H_2, F\} = \mathcal{D} F$ -/

theorem varX_def {n : ℕ} (j : Fin n) : varX j = MvPowerSeries.X (Sum.inl j) := by
  rfl

theorem varY_def {n : ℕ} (j : Fin n) : varY j = MvPowerSeries.X (Sum.inr j) := by
  rfl

theorem pderivX_apply {n : ℕ} (j : Fin n) (F : FormalSeries n) :
    pderivX j F = MvPowerSeries.pderiv (Sum.inl j) F := by
  ext d
  rw [coeff_pderivX, MvPowerSeries.coeff_pderiv]

theorem pderivY_apply {n : ℕ} (j : Fin n) (F : FormalSeries n) :
    pderivY j F = MvPowerSeries.pderiv (Sum.inr j) F := by
  ext d
  rw [coeff_pderivY, MvPowerSeries.coeff_pderiv]

@[simp]
theorem pderivX_varX_self {n : ℕ} (j : Fin n) :
    pderivX j (varX j) = 1 := by
  rw [pderivX_apply, varX_def, MvPowerSeries.pderiv_X_self]

theorem pderivX_varX_of_ne {n : ℕ} {j k : Fin n} (h : k ≠ j) :
    pderivX j (varX k) = 0 := by
  rw [pderivX_apply, varX_def, MvPowerSeries.pderiv_X_of_ne]
  simp [h]

theorem pderivX_varX {n : ℕ} (j k : Fin n) :
    pderivX j (varX k) = if k = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact pderivX_varX_self _
  · exact pderivX_varX_of_ne h

@[simp]
theorem pderivY_varX {n : ℕ} (j k : Fin n) :
    pderivY j (varX k) = 0 := by
  rw [pderivY_apply, varX_def, MvPowerSeries.pderiv_X_of_ne]
  simp

@[simp]
theorem pderivX_varY {n : ℕ} (j k : Fin n) :
    pderivX j (varY k) = 0 := by
  rw [pderivX_apply, varY_def, MvPowerSeries.pderiv_X_of_ne]
  simp

@[simp]
theorem pderivY_varY_self {n : ℕ} (j : Fin n) :
    pderivY j (varY j) = 1 := by
  rw [pderivY_apply, varY_def, MvPowerSeries.pderiv_X_self]

theorem pderivY_varY_of_ne {n : ℕ} {j k : Fin n} (h : k ≠ j) :
    pderivY j (varY k) = 0 := by
  rw [pderivY_apply, varY_def, MvPowerSeries.pderiv_X_of_ne]
  simp [h]

theorem pderivY_varY {n : ℕ} (j k : Fin n) :
    pderivY j (varY k) = if k = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact pderivY_varY_self _
  · exact pderivY_varY_of_ne h

@[simp]
theorem pderivX_quadHamiltonian {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) :
    pderivX j (quadHamiltonian lam) = lam j • varY j := by
  rw [quadHamiltonian_def, map_sum]
  have hterm : ∀ k : Fin n,
      pderivX j (lam k • (varX k * varY k)) = if k = j then lam j • varY j else 0 := by
    intro k
    rw [Derivation.map_smul, Derivation.leibniz, pderivX_varY, pderivX_varX, smul_zero, zero_add]
    split_ifs with h
    · subst h
      simp
    · simp
  simp [hterm]

@[simp]
theorem pderivY_quadHamiltonian {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) :
    pderivY j (quadHamiltonian lam) = lam j • varX j := by
  rw [quadHamiltonian_def, map_sum]
  have hterm : ∀ k : Fin n,
      pderivY j (lam k • (varX k * varY k)) = if k = j then lam j • varX j else 0 := by
    intro k
    rw [Derivation.map_smul, Derivation.leibniz, pderivY_varX, pderivY_varY, smul_zero, add_zero]
    split_ifs with h
    · subst h
      simp
    · simp
  simp [hterm]

/-- Multiplying by $x_j$ after applying $\partial_{x_j}$ multiplies the coefficient of
$x^\alpha y^\beta$ by $\alpha_j$. -/
@[simp]
theorem coeff_varX_mul_pderivX {n : ℕ} (j : Fin n) (F : FormalSeries n)
    (d : PhaseVar n →₀ ℕ) :
    coeff d (varX j * pderivX j F) = (d (Sum.inl j) : ℂ) * coeff d F := by
  rw [varX_def, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single (Sum.inl j : PhaseVar n) 1 ≤ d
  · simp only [h, ↓reduceIte, one_mul, coeff_pderivX, tsub_add_cancel_of_le h]
    have h1 : 1 ≤ d (Sum.inl j) := by
      have := h (Sum.inl j)
      simpa using this
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub h1, Nat.cast_one,
      sub_add_cancel, mul_comm]
  · simp only [h, ↓reduceIte]
    have h0 : d (Sum.inl j) = 0 := by
      by_contra hne
      apply h
      intro v
      by_cases hv : v = Sum.inl j
      · subst hv
        simp only [Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.single_apply, Ne.symm hv, ↓reduceIte]
        exact Nat.zero_le _
    simp [h0]

/-- Multiplying by $y_j$ after applying $\partial_{y_j}$ multiplies the coefficient of
$x^\alpha y^\beta$ by $\beta_j$. -/
@[simp]
theorem coeff_varY_mul_pderivY {n : ℕ} (j : Fin n) (F : FormalSeries n)
    (d : PhaseVar n →₀ ℕ) :
    coeff d (varY j * pderivY j F) = (d (Sum.inr j) : ℂ) * coeff d F := by
  rw [varY_def, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single (Sum.inr j : PhaseVar n) 1 ≤ d
  · simp only [h, ↓reduceIte, one_mul, coeff_pderivY, tsub_add_cancel_of_le h]
    have h1 : 1 ≤ d (Sum.inr j) := by
      have := h (Sum.inr j)
      simpa using this
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub h1, Nat.cast_one,
      sub_add_cancel, mul_comm]
  · simp only [h, ↓reduceIte]
    have h0 : d (Sum.inr j) = 0 := by
      by_contra hne
      apply h
      intro v
      by_cases hv : v = Sum.inr j
      · subst hv
        simp only [Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.single_apply, Ne.symm hv, ↓reduceIte]
        exact Nat.zero_le _
    simp [h0]

/-- In linearly normal (LN) coordinates, the Poisson bracket $\{H_2, F\}$ with the semisimple
quadratic Hamiltonian $H_2 = \sum_{j=1}^n \lambda_j x_j y_j$ coincides with $\mathcal{D} F$
(Section 2.3, lines 339–356). -/
theorem poissonBracket_quadHamiltonian_left {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    poissonBracket (quadHamiltonian lam) F = opD lam F := by
  ext d
  rw [poissonBracket_def, map_sum, coeff_opD, freqPairing_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderivY_quadHamiltonian, pderivX_quadHamiltonian, smul_mul_assoc, smul_mul_assoc,
    map_sub, map_smul, map_smul, coeff_varX_mul_pderivX, coeff_varY_mul_pderivY,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Anticommutativity counterpart $\{F, H_2\} = -\mathcal{D} F$. -/
theorem poissonBracket_quadHamiltonian_right {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    poissonBracket F (quadHamiltonian lam) = -opD lam F := by
  rw [poissonBracket_swap, poissonBracket_quadHamiltonian_left]

/-! ## 2. Operator Algebra of $\mathcal{D}$, $\mathcal{A}$, and $\mathcal{B}$ -/

theorem opD_mem_higherOrderSeries {n : ℕ} (lam : Fin n → ℂ) {F : FormalSeries n}
    (hF : F ∈ HigherOrderSeries n) :
    opD lam F ∈ HigherOrderSeries n := by
  intro d hd
  rw [coeff_opD, hF d hd, mul_zero]

theorem opA_mem_higherOrderSeries {n : ℕ} (lam : Fin n → ℂ) {F : FormalSeries n}
    (hF : F ∈ HigherOrderSeries n) :
    opA lam F ∈ HigherOrderSeries n := by
  intro d hd
  rw [coeff_opA, hF d hd, ite_self]

theorem opB_mem_higherOrderSeries {n : ℕ} (lam : Fin n → ℂ) {F : FormalSeries n}
    (hF : F ∈ HigherOrderSeries n) :
    opB lam F ∈ HigherOrderSeries n := by
  intro d hd
  rw [coeff_opB, hF d hd, zero_div, ite_self]

theorem opD_homPart {n : ℕ} (lam : Fin n → ℂ) (m : ℕ) (F : FormalSeries n) :
    opD lam (homPart m F) = homPart m (opD lam F) := by
  ext d
  simp only [coeff_opD, coeff_homPart]
  split_ifs <;> simp

theorem opA_homPart {n : ℕ} (lam : Fin n → ℂ) (m : ℕ) (F : FormalSeries n) :
    opA lam (homPart m F) = homPart m (opA lam F) := by
  ext d
  simp only [coeff_opA, coeff_homPart]
  split_ifs <;> rfl

theorem opB_homPart {n : ℕ} (lam : Fin n → ℂ) (m : ℕ) (F : FormalSeries n) :
    opB lam (homPart m F) = homPart m (opB lam F) := by
  ext d
  simp only [coeff_opB, coeff_homPart]
  split_ifs <;> simp

theorem isHomogeneousDeg_opD {n : ℕ} (lam : Fin n → ℂ) {m : ℕ} {F : FormalSeries n}
    (hF : IsHomogeneousDeg m F) :
    IsHomogeneousDeg m (opD lam F) := by
  intro d hd
  rw [coeff_opD, hF d hd, mul_zero]

theorem isHomogeneousDeg_opA {n : ℕ} (lam : Fin n → ℂ) {m : ℕ} {F : FormalSeries n}
    (hF : IsHomogeneousDeg m F) :
    IsHomogeneousDeg m (opA lam F) := by
  intro d hd
  rw [coeff_opA, hF d hd, ite_self]

theorem isHomogeneousDeg_opB {n : ℕ} (lam : Fin n → ℂ) {m : ℕ} {F : FormalSeries n}
    (hF : IsHomogeneousDeg m F) :
    IsHomogeneousDeg m (opB lam F) := by
  intro d hd
  rw [coeff_opB, hF d hd, zero_div, ite_self]

/-- Restriction of $\mathcal{D}$ to the higher-order series space
$\mathcal{F} = \mathrm{HigherOrderSeries}\ n$. -/
noncomputable def opDF {n : ℕ} (lam : Fin n → ℂ) :
    HigherOrderSeries n →ₗ[ℂ] HigherOrderSeries n where
  toFun F := ⟨opD lam F.1, opD_mem_higherOrderSeries lam F.2⟩
  map_add' F G := by
    ext d
    exact congrArg (coeff d) (map_add (opD lam) F.1 G.1)
  map_smul' c F := by
    ext d
    exact congrArg (coeff d) (map_smul (opD lam) c F.1)

/-- Restriction of $\mathcal{A}$ to the higher-order series space
$\mathcal{F} = \mathrm{HigherOrderSeries}\ n$. -/
noncomputable def opAF {n : ℕ} (lam : Fin n → ℂ) :
    HigherOrderSeries n →ₗ[ℂ] HigherOrderSeries n where
  toFun F := ⟨opA lam F.1, opA_mem_higherOrderSeries lam F.2⟩
  map_add' F G := by
    ext d
    exact congrArg (coeff d) (map_add (opA lam) F.1 G.1)
  map_smul' c F := by
    ext d
    exact congrArg (coeff d) (map_smul (opA lam) c F.1)

/-- Restriction of $\mathcal{B}$ to the higher-order series space
$\mathcal{F} = \mathrm{HigherOrderSeries}\ n$. -/
noncomputable def opBF {n : ℕ} (lam : Fin n → ℂ) :
    HigherOrderSeries n →ₗ[ℂ] HigherOrderSeries n where
  toFun F := ⟨opB lam F.1, opB_mem_higherOrderSeries lam F.2⟩
  map_add' F G := by
    ext d
    exact congrArg (coeff d) (map_add (opB lam) F.1 G.1)
  map_smul' c F := by
    ext d
    exact congrArg (coeff d) (map_smul (opB lam) c F.1)

@[simp]
theorem coe_opDF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    (opDF lam F : FormalSeries n) = opD lam F.1 := by
  rfl

@[simp]
theorem coe_opAF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    (opAF lam F : FormalSeries n) = opA lam F.1 := by
  rfl

@[simp]
theorem coe_opBF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    (opBF lam F : FormalSeries n) = opB lam F.1 := by
  rfl

@[simp]
theorem opA_opD {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opA lam (opD lam F) = 0 := by
  ext d
  simp only [coeff_opA, coeff_opD, map_zero]
  split_ifs with h
  · simp [h]
  · rfl

@[simp]
theorem opA_comp_opD {n : ℕ} (lam : Fin n → ℂ) :
    opA lam ∘ₗ opD lam = 0 := by
  ext F d
  exact congrArg (coeff d) (opA_opD lam F)

@[simp]
theorem opD_opA {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opD lam (opA lam F) = 0 := by
  ext d
  simp only [coeff_opD, coeff_opA, map_zero]
  split_ifs with h
  · simp [h]
  · simp

@[simp]
theorem opD_comp_opA {n : ℕ} (lam : Fin n → ℂ) :
    opD lam ∘ₗ opA lam = 0 := by
  ext F d
  exact congrArg (coeff d) (opD_opA lam F)

@[simp]
theorem opA_opB {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opA lam (opB lam F) = 0 := by
  ext d
  simp only [coeff_opA, coeff_opB, map_zero]
  split_ifs <;> rfl

@[simp]
theorem opA_comp_opB {n : ℕ} (lam : Fin n → ℂ) :
    opA lam ∘ₗ opB lam = 0 := by
  ext F d
  exact congrArg (coeff d) (opA_opB lam F)

@[simp]
theorem opB_opA {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opB lam (opA lam F) = 0 := by
  ext d
  simp only [coeff_opB, coeff_opA, map_zero]
  split_ifs <;> simp

@[simp]
theorem opB_comp_opA {n : ℕ} (lam : Fin n → ℂ) :
    opB lam ∘ₗ opA lam = 0 := by
  ext F d
  exact congrArg (coeff d) (opB_opA lam F)

@[simp]
theorem opA_opA {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opA lam (opA lam F) = opA lam F := by
  ext d
  simp only [coeff_opA]
  split_ifs <;> rfl

@[simp]
theorem opA_comp_opA {n : ℕ} (lam : Fin n → ℂ) :
    opA lam ∘ₗ opA lam = opA lam := by
  ext F d
  exact congrArg (coeff d) (opA_opA lam F)

theorem opD_opB {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opD lam (opB lam F) = F - opA lam F := by
  ext d
  simp only [coeff_opD, coeff_opB, map_sub, coeff_opA]
  split_ifs with h
  · simp
  · rw [mul_div_cancel₀ _ h, sub_zero]

theorem opD_comp_opB {n : ℕ} (lam : Fin n → ℂ) :
    opD lam ∘ₗ opB lam = LinearMap.id - opA lam := by
  ext F d
  exact congrArg (coeff d) (opD_opB lam F)

theorem opB_opD {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opB lam (opD lam F) = F - opA lam F := by
  ext d
  simp only [coeff_opB, coeff_opD, map_sub, coeff_opA]
  split_ifs with h
  · simp
  · rw [mul_div_cancel_left₀ _ h, sub_zero]

theorem opB_comp_opD {n : ℕ} (lam : Fin n → ℂ) :
    opB lam ∘ₗ opD lam = LinearMap.id - opA lam := by
  ext F d
  exact congrArg (coeff d) (opB_opD lam F)

theorem opA_add_opD_opB {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opA lam F + opD lam (opB lam F) = F := by
  rw [opD_opB, add_sub_cancel]

theorem opA_add_opB_opD {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opA lam F + opB lam (opD lam F) = F := by
  rw [opB_opD, add_sub_cancel]

@[simp]
theorem opB_opD_opB {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opB lam (opD lam (opB lam F)) = opB lam F := by
  rw [opD_opB, map_sub, opB_opA, sub_zero]

@[simp]
theorem opD_opB_opD {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    opD lam (opB lam (opD lam F)) = opD lam F := by
  rw [opB_opD, map_sub, opD_opA, sub_zero]

@[simp]
theorem opAF_opDF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    opAF lam (opDF lam F) = 0 := by
  ext d
  exact congrArg (coeff d) (opA_opD lam F.1)

@[simp]
theorem opAF_comp_opDF {n : ℕ} (lam : Fin n → ℂ) :
    opAF lam ∘ₗ opDF lam = 0 := by
  ext F d
  exact congrArg (coeff d) (opA_opD lam F.1)

@[simp]
theorem opDF_opAF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    opDF lam (opAF lam F) = 0 := by
  ext d
  exact congrArg (coeff d) (opD_opA lam F.1)

@[simp]
theorem opDF_comp_opAF {n : ℕ} (lam : Fin n → ℂ) :
    opDF lam ∘ₗ opAF lam = 0 := by
  ext F d
  exact congrArg (coeff d) (opD_opA lam F.1)

@[simp]
theorem opAF_opBF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    opAF lam (opBF lam F) = 0 := by
  ext d
  exact congrArg (coeff d) (opA_opB lam F.1)

@[simp]
theorem opAF_comp_opBF {n : ℕ} (lam : Fin n → ℂ) :
    opAF lam ∘ₗ opBF lam = 0 := by
  ext F d
  exact congrArg (coeff d) (opA_opB lam F.1)

@[simp]
theorem opBF_opAF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    opBF lam (opAF lam F) = 0 := by
  ext d
  exact congrArg (coeff d) (opB_opA lam F.1)

@[simp]
theorem opBF_comp_opAF {n : ℕ} (lam : Fin n → ℂ) :
    opBF lam ∘ₗ opAF lam = 0 := by
  ext F d
  exact congrArg (coeff d) (opB_opA lam F.1)

@[simp]
theorem opAF_opAF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    opAF lam (opAF lam F) = opAF lam F := by
  ext d
  exact congrArg (coeff d) (opA_opA lam F.1)

@[simp]
theorem opAF_comp_opAF {n : ℕ} (lam : Fin n → ℂ) :
    opAF lam ∘ₗ opAF lam = opAF lam := by
  ext F d
  exact congrArg (coeff d) (opA_opA lam F.1)

theorem opDF_opBF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    opDF lam (opBF lam F) = F - opAF lam F := by
  ext d
  exact congrArg (coeff d) (opD_opB lam F.1)

theorem opDF_comp_opBF {n : ℕ} (lam : Fin n → ℂ) :
    opDF lam ∘ₗ opBF lam = LinearMap.id - opAF lam := by
  ext F d
  exact congrArg (coeff d) (opD_opB lam F.1)

theorem opBF_opDF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    opBF lam (opDF lam F) = F - opAF lam F := by
  ext d
  exact congrArg (coeff d) (opB_opD lam F.1)

theorem opBF_comp_opDF {n : ℕ} (lam : Fin n → ℂ) :
    opBF lam ∘ₗ opDF lam = LinearMap.id - opAF lam := by
  ext F d
  exact congrArg (coeff d) (opB_opD lam F.1)

theorem opAF_add_opDF_opBF {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    opAF lam F + opDF lam (opBF lam F) = F := by
  rw [opDF_opBF, add_sub_cancel]

/-! ## 3. Proposition 2.1 ($\mathcal{F} = \ker \mathcal{D} \oplus \mathrm{im}\,\mathcal{D}$)
and Corollary 2.1 -/

theorem mem_ker_opD_iff {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    F ∈ LinearMap.ker (opD lam) ↔ ∀ d : PhaseVar n →₀ ℕ, freqPairing lam d ≠ 0 → coeff d F = 0 := by
  rw [LinearMap.mem_ker, MvPowerSeries.ext_iff]
  refine ⟨fun h d hd => ?_, fun h d => ?_⟩
  · have hd0 := h d
    rw [coeff_opD, map_zero, mul_eq_zero] at hd0
    exact hd0.resolve_left hd
  · rw [coeff_opD, map_zero]
    by_cases hd : freqPairing lam d = 0
    · simp [hd]
    · simp [h d hd]

theorem mem_ker_opD_iff_opA_eq_self {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    F ∈ LinearMap.ker (opD lam) ↔ opA lam F = F := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hdecomp := opA_add_opB_opD lam F
    rw [h, map_zero, add_zero] at hdecomp
    exact hdecomp
  · rw [← h, opD_opA]

theorem mem_range_opD_iff_opA_eq_zero {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    F ∈ LinearMap.range (opD lam) ↔ opA lam F = 0 := by
  rw [LinearMap.mem_range]
  refine ⟨?_, fun h => ⟨opB lam F, ?_⟩⟩
  · rintro ⟨G, rfl⟩
    exact opA_opD lam G
  · rw [opD_opB, h, sub_zero]

theorem mem_range_opD_iff {n : ℕ} (lam : Fin n → ℂ) (F : FormalSeries n) :
    F ∈ LinearMap.range (opD lam) ↔
      ∀ d : PhaseVar n →₀ ℕ, freqPairing lam d = 0 → coeff d F = 0 := by
  rw [mem_range_opD_iff_opA_eq_zero, MvPowerSeries.ext_iff]
  refine ⟨fun h d hd => ?_, fun h d => ?_⟩
  · have hd0 := h d
    simpa [coeff_opA, hd] using hd0
  · rw [coeff_opA, map_zero]
    split_ifs with hd
    · exact h d hd
    · rfl

theorem mem_ker_opDF_iff_opAF_eq_self {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    F ∈ LinearMap.ker (opDF lam) ↔ opAF lam F = F := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hdecomp := opAF_add_opDF_opBF lam F
    have hB : opBF lam (opDF lam F) = 0 := by rw [h, map_zero]
    rw [opBF_opDF, sub_eq_zero] at hB
    exact hB.symm
  · rw [← h, opDF_opAF]

theorem mem_ker_opDF_iff {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    F ∈ LinearMap.ker (opDF lam) ↔
      ∀ d : PhaseVar n →₀ ℕ, freqPairing lam d ≠ 0 → coeff d (F : FormalSeries n) = 0 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  exact mem_ker_opD_iff lam F.1

theorem mem_range_opDF_iff_opAF_eq_zero {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    F ∈ LinearMap.range (opDF lam) ↔ opAF lam F = 0 := by
  rw [LinearMap.mem_range]
  refine ⟨?_, fun h => ⟨opBF lam F, ?_⟩⟩
  · rintro ⟨G, rfl⟩
    exact opAF_opDF lam G
  · rw [opDF_opBF, h, sub_zero]

theorem mem_range_opDF_iff {n : ℕ} (lam : Fin n → ℂ) (F : HigherOrderSeries n) :
    F ∈ LinearMap.range (opDF lam) ↔
      ∀ d : PhaseVar n →₀ ℕ, freqPairing lam d = 0 → coeff d (F : FormalSeries n) = 0 := by
  rw [mem_range_opDF_iff_opAF_eq_zero, Subtype.ext_iff]
  change opA lam F.1 = 0 ↔ _
  rw [← mem_range_opD_iff_opA_eq_zero]
  exact mem_range_opD_iff lam F.1

/-- Direct-sum decomposition `FormalSeries n = ker (opD lam) ⊕ range (opD lam)`. -/
theorem isCompl_ker_range_opD {n : ℕ} (lam : Fin n → ℂ) :
    IsCompl (LinearMap.ker (opD lam)) (LinearMap.range (opD lam)) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro F hker hrange
    rw [mem_ker_opD_iff_opA_eq_self] at hker
    rw [mem_range_opD_iff_opA_eq_zero] at hrange
    rw [← hker, hrange]
  · rw [codisjoint_iff_le_sup]
    intro F _
    rw [← opA_add_opD_opB lam F]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LinearMap.mem_ker, opD_opA]
    · exact LinearMap.mem_range_self (opD lam) (opB lam F)

/-- **Proposition 2.1** (`\label{prop:D}`, Section 2.3):
When $H_2$ is semisimple, $\mathcal{F} = \ker \mathcal{D} \oplus \mathrm{im}\,\mathcal{D}$. -/
theorem isCompl_ker_range_opDF {n : ℕ} (lam : Fin n → ℂ) :
    IsCompl (LinearMap.ker (opDF lam)) (LinearMap.range (opDF lam)) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro F hker hrange
    rw [mem_ker_opDF_iff_opAF_eq_self] at hker
    rw [mem_range_opDF_iff_opAF_eq_zero] at hrange
    rw [← hker, hrange]
  · rw [codisjoint_iff_le_sup]
    intro F _
    rw [← opAF_add_opDF_opBF lam F]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LinearMap.mem_ker, opDF_opAF]
    · exact LinearMap.mem_range_self (opDF lam) (opBF lam F)

/-- Alias for Proposition 2.1. -/
theorem prop_D_directSum {n : ℕ} (lam : Fin n → ℂ) :
    IsCompl (LinearMap.ker (opDF lam)) (LinearMap.range (opDF lam)) :=
  isCompl_ker_range_opDF lam

/-- **Corollary 2.1** (part 1): $\mathcal{B} F_1 = 0$ for any $F_1 \in \ker \mathcal{D}$. -/
theorem cor_opB_ker {n : ℕ} {lam : Fin n → ℂ} {F₁ : FormalSeries n}
    (hF₁ : F₁ ∈ LinearMap.ker (opD lam)) :
    opB lam F₁ = 0 := by
  rw [mem_ker_opD_iff_opA_eq_self] at hF₁
  rw [← hF₁, opB_opA]

/-- **Corollary 2.1** (part 1 on $\mathcal{F}$): $\mathcal{B} F_1 = 0$ for any
$F_1 \in \ker \mathcal{D} \subset \mathcal{F}$. -/
theorem cor_opBF_ker {n : ℕ} {lam : Fin n → ℂ} {F₁ : HigherOrderSeries n}
    (hF₁ : F₁ ∈ LinearMap.ker (opDF lam)) :
    opBF lam F₁ = 0 := by
  rw [mem_ker_opDF_iff_opAF_eq_self] at hF₁
  rw [← hF₁, opBF_opAF]

/-- **Corollary 2.1** (part 2a): $\mathcal{D}(\mathcal{B} F_2) = F_2$ for any
$F_2 \in \mathrm{im}\,\mathcal{D}$. -/
theorem cor_opD_opB_range {n : ℕ} {lam : Fin n → ℂ} {F₂ : FormalSeries n}
    (hF₂ : F₂ ∈ LinearMap.range (opD lam)) :
    opD lam (opB lam F₂) = F₂ := by
  rw [mem_range_opD_iff_opA_eq_zero] at hF₂
  rw [opD_opB, hF₂, sub_zero]

/-- **Corollary 2.1** (part 2a on $\mathcal{F}$): $\mathcal{D}(\mathcal{B} F_2) = F_2$ for any
$F_2 \in \mathrm{im}\,\mathcal{D} \subset \mathcal{F}$. -/
theorem cor_opDF_opBF_range {n : ℕ} {lam : Fin n → ℂ} {F₂ : HigherOrderSeries n}
    (hF₂ : F₂ ∈ LinearMap.range (opDF lam)) :
    opDF lam (opBF lam F₂) = F₂ := by
  rw [mem_range_opDF_iff_opAF_eq_zero] at hF₂
  rw [opDF_opBF, hF₂, sub_zero]

/-- **Corollary 2.1** (part 2b): $\mathcal{B}(\mathcal{D} F_2) = F_2$ for any
$F_2 \in \mathrm{im}\,\mathcal{D}$. -/
theorem cor_opB_opD_range {n : ℕ} {lam : Fin n → ℂ} {F₂ : FormalSeries n}
    (hF₂ : F₂ ∈ LinearMap.range (opD lam)) :
    opB lam (opD lam F₂) = F₂ := by
  rw [mem_range_opD_iff_opA_eq_zero] at hF₂
  rw [opB_opD, hF₂, sub_zero]

/-- **Corollary 2.1** (part 2b on $\mathcal{F}$): $\mathcal{B}(\mathcal{D} F_2) = F_2$ for any
$F_2 \in \mathrm{im}\,\mathcal{D} \subset \mathcal{F}$. -/
theorem cor_opBF_opDF_range {n : ℕ} {lam : Fin n → ℂ} {F₂ : HigherOrderSeries n}
    (hF₂ : F₂ ∈ LinearMap.range (opDF lam)) :
    opBF lam (opDF lam F₂) = F₂ := by
  rw [mem_range_opDF_iff_opAF_eq_zero] at hF₂
  rw [opBF_opDF, hF₂, sub_zero]

theorem cor_opA_range {n : ℕ} {lam : Fin n → ℂ} {F₂ : FormalSeries n}
    (hF₂ : F₂ ∈ LinearMap.range (opD lam)) :
    opA lam F₂ = 0 :=
  (mem_range_opD_iff_opA_eq_zero lam F₂).mp hF₂

theorem cor_opAF_range {n : ℕ} {lam : Fin n → ℂ} {F₂ : HigherOrderSeries n}
    (hF₂ : F₂ ∈ LinearMap.range (opDF lam)) :
    opAF lam F₂ = 0 :=
  (mem_range_opDF_iff_opAF_eq_zero lam F₂).mp hF₂

theorem cor_opA_ker {n : ℕ} {lam : Fin n → ℂ} {F₁ : FormalSeries n}
    (hF₁ : F₁ ∈ LinearMap.ker (opD lam)) :
    opA lam F₁ = F₁ ∧ opA lam (opA lam F₁) = F₁ := by
  have h := (mem_ker_opD_iff_opA_eq_self lam F₁).mp hF₁
  exact ⟨h, by rw [opA_opA, h]⟩

theorem cor_opAF_ker {n : ℕ} {lam : Fin n → ℂ} {F₁ : HigherOrderSeries n}
    (hF₁ : F₁ ∈ LinearMap.ker (opDF lam)) :
    opAF lam F₁ = F₁ ∧ opAF lam (opAF lam F₁) = F₁ := by
  have h := (mem_ker_opDF_iff_opAF_eq_self lam F₁).mp hF₁
  exact ⟨h, by rw [opAF_opAF, h]⟩

/-- **Corollary 2.1** as an explicit `LinearEquiv`: the restriction
$\mathcal{D}|_{\mathrm{im}\,\mathcal{D}} : \mathrm{im}\,\mathcal{D} \simeq_{\mathbb{C}}
\mathrm{im}\,\mathcal{D}$ is invertible with inverse $\mathcal{B}|_{\mathrm{im}\,\mathcal{D}}$. -/
noncomputable def opDRangeEquiv {n : ℕ} (lam : Fin n → ℂ) :
    LinearMap.range (opDF lam) ≃ₗ[ℂ] LinearMap.range (opDF lam) where
  toFun x := ⟨opDF lam x.1, LinearMap.mem_range_self (opDF lam) x.1⟩
  map_add' x y := by
    ext d
    exact congrArg (coeff d) (map_add (opD lam) x.1.1 y.1.1)
  map_smul' c x := by
    ext d
    exact congrArg (coeff d) (map_smul (opD lam) c x.1.1)
  invFun x := ⟨opBF lam x.1, by rw [mem_range_opDF_iff_opAF_eq_zero, opAF_opBF]⟩
  left_inv x := Subtype.ext (cor_opBF_opDF_range x.2)
  right_inv x := Subtype.ext (cor_opDF_opBF_range x.2)

@[simp]
theorem opDRangeEquiv_apply {n : ℕ} (lam : Fin n → ℂ) (x : LinearMap.range (opDF lam)) :
    (opDRangeEquiv lam x : HigherOrderSeries n) = opDF lam x.1 := by
  rfl

@[simp]
theorem opDRangeEquiv_symm_apply {n : ℕ} (lam : Fin n → ℂ) (x : LinearMap.range (opDF lam)) :
    ((opDRangeEquiv lam).symm x : HigherOrderSeries n) = opBF lam x.1 := by
  rfl

/-! ## 4. Derivation Property of $\mathcal{D}$ on Multiplication and Poisson Brackets -/

@[simp]
theorem freqPairing_zero {n : ℕ} (lam : Fin n → ℂ) :
    freqPairing lam 0 = 0 := by
  simp [freqPairing_def]

theorem freqPairing_add {n : ℕ} (lam : Fin n → ℂ) (d₁ d₂ : PhaseVar n →₀ ℕ) :
    freqPairing lam (d₁ + d₂) = freqPairing lam d₁ + freqPairing lam d₂ := by
  simp only [freqPairing_def, Finsupp.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp]
theorem freqPairing_single_inl {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) :
    freqPairing lam (Finsupp.single (Sum.inl j) 1) = lam j := by
  rw [freqPairing_def, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have h1 : (Finsupp.single (Sum.inl j : PhaseVar n) 1) (Sum.inl k) = 0 :=
      Finsupp.single_eq_of_ne (fun h => hkj (Sum.inl.inj h))
    have h2 : (Finsupp.single (Sum.inl j : PhaseVar n) 1) (Sum.inr k) = 0 :=
      Finsupp.single_eq_of_ne (by simp)
    simp [h1, h2]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

@[simp]
theorem freqPairing_single_inr {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) :
    freqPairing lam (Finsupp.single (Sum.inr j) 1) = -lam j := by
  rw [freqPairing_def, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have h1 : (Finsupp.single (Sum.inr j : PhaseVar n) 1) (Sum.inl k) = 0 :=
      Finsupp.single_eq_of_ne (by simp)
    have h2 : (Finsupp.single (Sum.inr j : PhaseVar n) 1) (Sum.inr k) = 0 :=
      Finsupp.single_eq_of_ne (fun h => hkj (Sum.inr.inj h))
    simp [h1, h2]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The operator $\mathcal{D}$ is a derivation of formal power series multiplication. -/
theorem opD_mul {n : ℕ} (lam : Fin n → ℂ) (F G : FormalSeries n) :
    opD lam (F * G) = opD lam F * G + F * opD lam G := by
  classical
  ext d
  rw [coeff_opD, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp, freqPairing_add, coeff_opD, coeff_opD]
  ring

theorem opD_pderivX {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) (F : FormalSeries n) :
    opD lam (pderivX j F) = pderivX j (opD lam F) - lam j • pderivX j F := by
  ext d
  rw [coeff_opD, map_sub, map_smul, coeff_pderivX, coeff_pderivX, coeff_opD,
    freqPairing_add, freqPairing_single_inl, smul_eq_mul]
  ring

theorem opD_pderivY {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) (F : FormalSeries n) :
    opD lam (pderivY j F) = pderivY j (opD lam F) + lam j • pderivY j F := by
  ext d
  rw [coeff_opD, map_add, map_smul, coeff_pderivY, coeff_pderivY, coeff_opD,
    freqPairing_add, freqPairing_single_inr, smul_eq_mul]
  ring

/-- Jacobi identity for $\mathcal{D} = \{H_2, \cdot\}$: the operator $\mathcal{D}$ is a derivation
of the canonical Poisson bracket:
$$\mathcal{D}\{F, G\} = \{\mathcal{D} F, G\} + \{F, \mathcal{D} G\}.$$ -/
theorem opD_poissonBracket {n : ℕ} (lam : Fin n → ℂ) (F G : FormalSeries n) :
    opD lam (poissonBracket F G) =
      poissonBracket (opD lam F) G + poissonBracket F (opD lam G) := by
  simp only [poissonBracket_def, map_sum, map_sub, opD_mul, opD_pderivX, opD_pderivY,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm]
  abel

/-! ## 5. Lemma 2.2: Time Average of $F \circ \phi^t$ -/

/-- When $\lambda_1, \ldots, \lambda_n \in i\mathbb{R}$, every resonance pairing
$\langle \alpha - \beta, \lambda \rangle$ is purely imaginary. -/
theorem freqPairing_re_eq_zero {n : ℕ} {lam : Fin n → ℂ} (hlam : ∀ j : Fin n, (lam j).re = 0)
    (d : PhaseVar n →₀ ℕ) :
    (freqPairing lam d).re = 0 := by
  rw [freqPairing_def, Complex.re_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Complex.mul_re, hlam j]
  simp

/-- The finite-horizon time average $\frac{1}{T} \int_0^T (F \circ \phi^t)\,dt$ of a formal
power series $F$ under the linear flow $\phi^t$ of $H_2$ (Equation (2.6)). -/
noncomputable def timeAveragedSeries {n : ℕ} (lam : Fin n → ℂ) (T : ℝ)
    (F : FormalSeries n) : FormalSeries n :=
  fun d => ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T, coeff d (linearFlowAction lam t F)

@[simp]
theorem coeff_timeAveragedSeries {n : ℕ} (lam : Fin n → ℂ) (T : ℝ)
    (F : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (timeAveragedSeries lam T F) =
      ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T, coeff d (linearFlowAction lam t F) := by
  rfl

private theorem hasDerivAt_cexp_freq_mul {z c : ℂ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Complex.exp (z * (x : ℂ)) / z) * c)
      (Complex.exp (z * (t : ℂ)) * c) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z t := by
    simpa using h1.const_mul z
  have h3 : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)))
      (Complex.exp (z * (t : ℂ)) * z) t := h2.cexp
  have h4 : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)) / z)
      (Complex.exp (z * (t : ℂ))) t := by
    simpa [mul_div_cancel_right₀ _ hz] using h3.div_const z
  exact h4.mul_const c

private theorem intervalIntegral_cexp_freq_mul {z c : ℂ} (hz : z ≠ 0) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Complex.exp (z * (t : ℂ)) * c) =
      ((Complex.exp (z * (T : ℂ)) - 1) / z) * c := by
  have hcont : Continuous (fun t : ℝ => Complex.exp (z * (t : ℂ)) * c) := by
    fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (z * (t : ℂ)) * c)
      MeasureTheory.volume 0 T :=
    hcont.intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_cexp_freq_mul hz t) hint]
  simp [sub_div, sub_mul]

/-- **Lemma 2.2** (coefficientwise version, equation (2.6) `\label{time_aver}`):
Suppose $\lambda_1, \ldots, \lambda_n \in i\mathbb{R}$. Then for every multi-index $d$,
$$\lim_{T \to +\infty} \frac{1}{T} \int_0^T \mathrm{coeff}_d(F \circ \phi^t)\,dt
  = \mathrm{coeff}_d(\mathcal{A} F).$$ -/
theorem lem_aver_coeff {n : ℕ} {lam : Fin n → ℂ} (hlam : ∀ j : Fin n, (lam j).re = 0)
    (F : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    Filter.Tendsto
      (fun T : ℝ => ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T, coeff d (linearFlowAction lam t F))
      Filter.atTop
      (nhds (coeff d (opA lam F))) := by
  simp only [coeff_linearFlowAction, coeff_opA]
  set z : ℂ := freqPairing lam d
  set c : ℂ := coeff d F
  by_cases hz : z = 0
  · simp only [hz, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
    simp only [zero_mul, Complex.exp_zero, one_mul, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, inv_mul_cancel_left₀ hT0]
  · simp only [hz, ↓reduceIte]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz_re : z.re = 0 := freqPairing_re_eq_zero hlam d
    have hbound : ∀ᶠ T : ℝ in Filter.atTop,
        ‖((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T, Complex.exp (z * (t : ℂ)) * c‖ ≤
          (2 / ‖z‖ * ‖c‖) * T⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      rw [intervalIntegral_cexp_freq_mul hz T, norm_mul, norm_mul, norm_div, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hT)]
      have hexp : ‖Complex.exp (z * (T : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (z * (T : ℂ)).re = 0 := by
          simp [Complex.mul_re, hz_re]
        rw [hre, Real.exp_zero]
      have hsub : ‖Complex.exp (z * (T : ℂ)) - 1‖ ≤ 2 := by
        calc
          ‖Complex.exp (z * (T : ℂ)) - 1‖ ≤ ‖Complex.exp (z * (T : ℂ))‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
          _ = 2 := by rw [hexp, norm_one]; norm_num
      have hdiv : ‖Complex.exp (z * (T : ℂ)) - 1‖ / ‖z‖ * ‖c‖ ≤ 2 / ‖z‖ * ‖c‖ := by
        gcongr
      calc
        T⁻¹ * (‖Complex.exp (z * (T : ℂ)) - 1‖ / ‖z‖ * ‖c‖)
          ≤ T⁻¹ * (2 / ‖z‖ * ‖c‖) := by gcongr
        _ = (2 / ‖z‖ * ‖c‖) * T⁻¹ := mul_comm _ _
    have hlim : Filter.Tendsto (fun T : ℝ => (2 / ‖z‖ * ‖c‖) * T⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 / ‖z‖ * ‖c‖)).mul tendsto_inv_atTop_zero
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

open scoped MvPowerSeries.WithPiTopology in
/-- **Lemma 2.2** (`\label{lem:aver}`, equation (2.6) `\label{time_aver}`):
Suppose $\lambda_1, \ldots, \lambda_n \in i\mathbb{R}$. Then for any $F$ (in particular
$F \in \mathcal{F}$), $\mathcal{A} F$ coincides with the time average of $F \circ \phi^t$ as
$T \to +\infty$ in the product topology on formal power series. -/
theorem lem_aver_productTopology {n : ℕ} {lam : Fin n → ℂ} (hlam : ∀ j : Fin n, (lam j).re = 0)
    (F : FormalSeries n) :
    Filter.Tendsto (fun T : ℝ => timeAveragedSeries lam T F) Filter.atTop (nhds (opA lam F)) := by
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simpa only [coeff_timeAveragedSeries] using lem_aver_coeff hlam F d

end

end Papers.arxiv_2605_02839
