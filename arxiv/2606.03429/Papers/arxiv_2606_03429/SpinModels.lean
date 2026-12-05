module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# High-Order Vector Potts Models and $q$-State Spin Operators

This module formalizes the foundational definitions, algebraic properties, comparison models,
geometric representation, and single-interaction entropy theory from Section 2 (Sections 2.1, 2.2,
2.3.1, and 2.4) and Appendices A.1 and A.5 of Aaron De Clercq, Merijn Moody, and Clélia de
Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `ColorState`, `InteractionVec`, `colorDot`: color states and interaction vectors in
  $(\mathbb{Z}/q\mathbb{Z})^n$ with modular dot product $\boldsymbol{\alpha}\cdot\boldsymbol{\mu}$.
* `firstRoot`, `spinVar`, `spinState`, `spinVar_injective`, `spinState_injective`: primitive $q$-th
  root of unity $z_q = \exp(2\pi i / q)$, $q$-state planar spin variables $s_j = z_q^{\alpha_j}$,
  and the bijection between color states and spin configurations.
* `spinOp`, `ensembleAvg`, `spinMoment`, `sum_spinOp`: complex spin operators
  $\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) = \prod_{j=1}^n s_j^{\mu_j} =
  z_q^{\boldsymbol{\alpha}\cdot\boldsymbol{\mu}}$, multiplicative group laws, equi-repartition sum,
  and multivariate moments.
* `realSpinOpCos`, `realSpinOpSin`, `sum_realSpinOpCos`, `sum_realSpinOpSin`: real cosine and sine
  spin operators $\varphi^{\boldsymbol{\mu}}$ and $\psi^{\boldsymbol{\mu}}$ and their sum laws.
* `IsConjugateClosed`, `IsConjugateParam`, `complexEnergy`, `partitionFunction`, `spinModelProb`,
  `realEnergy`, `realPartitionFunction`, `realSpinModelProb`: complex and real $q$-state spin
  models under conjugate-pair symmetry.
* `baseQVal`, `trigEnergy`, `trigPartitionFunction`, `trigSpinModelProb`,
  `trigEnergy_eq_realEnergy`, `trigSpinModelProb_eq_realSpinModelProb`: base-$q$ ordering of
  interaction vectors and the trigonometric maximum-entropy family.
* `interactionSupport`, `interactionOrder`, `operatorDegree`, comparison Hamiltonians
  (`planarPottsHamiltonian`, `antisymPlanarPottsHamiltonian`,
  `generalizedPairwisePottsHamiltonian`, `xyHamiltonian`, `hyperedgeDelta`), and 2D complex-plane
  energy projection (`spinOpVec`, `paramConjVec`, `pairInteractionEnergy_eq_neg_trig`).
* `card_colorDot_fiber`, `singleOpRootProb`, `shannonEntropy`,
  `singleInteraction_shannonEntropy_eq`: state-space equipartition into $q$ fibers of size
  $q^{n-1}$ and the Shannon entropy decomposition
  $S[P] = (n - 1)\log q + S[\phi^{\boldsymbol{\mu}}]$.

## Source correspondence

* Section 2.1, Definition 1 (`def:alpha_j`, `def:s_j`): `ColorState`, `firstRoot`, `spinVar`,
  `spinState`, `spinVar_eq_firstRoot_pow`, `spinVar_pow_q`, `spinVar_injective`,
  `spinState_injective`.
* Section 2.1.1, Definitions 2–4 (`eq:def:multivariate-moments`, `eq:def:monomials:s`,
  `eq:def:monomials:alpha`, `eq:def:monomials:spin:real`, `eq:def:monomials:alpha:real`):
  `spinOp`, `spinOp_eq_prod_spinState`, `ensembleAvg`, `spinMoment`, `realSpinOpCos`,
  `realSpinOpSin`.
* Section 2.1.2, Definitions 5–6 (`eq:q-spin_models`, `eq:q-spin_models:real`) & Appendix A.1:
  `complexEnergy`, `spinModelProb`, `complexEnergy_im_eq_zero`, `realSpinModelProb`, `baseQVal`,
  `trigEnergy`, `trigSpinModelProb`, `selfConj_eq_zero_of_odd`, `trigEnergy_eq_realEnergy`.
* Section 2.1.3, Definitions 7–8 & Section 2.2, Examples 1–4: `interactionOrder`,
  `planarPottsHamiltonian`, `antisymPlanarPottsHamiltonian`,
  `generalizedPairwisePottsHamiltonian`, `xyHamiltonian`, `hyperedgeDelta_q_two_pairwise`.
* Section 2.3.1, Properties 1–2: `spinOp_add`, `spinOp_neg_eq_conj`, `sum_spinOp`,
  `sum_realSpinOpCos`, `sum_realSpinOpSin`.
* Section 2.4.1, Definition 9 & Property 7 (`eq:energy_projection`): `spinOpVec`, `paramConjVec`,
  `pairInteractionEnergy_eq_neg_trig`.
* Section 2.4.3 & Appendix A.5 (`app:entropy:single-mu`): `card_colorDot_fiber`,
  `singleInteractionStateProb_eq`, `singleInteraction_shannonEntropy_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 2.1: Color states and $q$-state planar spin variables -/

/-- A discrete color state $\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n$ of an $n$-variable
$q$-state system. -/
abbrev ColorState (q n : ℕ) : Type := Fin n → ZMod q

/-- An interaction vector $\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n$ indexing a $q$-state
spin operator or moment. -/
abbrev InteractionVec (q n : ℕ) : Type := Fin n → ZMod q

/-- The modular dot product $\boldsymbol{\alpha} \cdot \boldsymbol{\mu} =
\sum_{j=1}^n \alpha_j \mu_j$ in $\mathbb{Z}/q\mathbb{Z}$. -/
def colorDot {q n : ℕ} (α μ : Fin n → ZMod q) : ZMod q := ∑ j : Fin n, α j * μ j

theorem colorDot_def {q n : ℕ} (α μ : Fin n → ZMod q) :
    colorDot α μ = ∑ j : Fin n, α j * μ j := by rfl

theorem colorDot_comm {q n : ℕ} (α μ : Fin n → ZMod q) : colorDot α μ = colorDot μ α := by
  unfold colorDot; exact Finset.sum_congr rfl fun j _ ↦ mul_comm (α j) (μ j)

@[simp] theorem colorDot_zero_right {q n : ℕ} (α : Fin n → ZMod q) : colorDot α 0 = 0 := by
  simp [colorDot]

@[simp] theorem colorDot_zero_left {q n : ℕ} (μ : Fin n → ZMod q) : colorDot 0 μ = 0 := by
  simp [colorDot]

@[simp] theorem colorDot_add_right {q n : ℕ} (α μ ν : Fin n → ZMod q) :
    colorDot α (μ + ν) = colorDot α μ + colorDot α ν := by
  simp only [colorDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem colorDot_add_left {q n : ℕ} (α β μ : Fin n → ZMod q) :
    colorDot (α + β) μ = colorDot α μ + colorDot β μ := by
  simp only [colorDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem colorDot_neg_right {q n : ℕ} (α μ : Fin n → ZMod q) :
    colorDot α (-μ) = -colorDot α μ := by
  simp only [colorDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp] theorem colorDot_neg_left {q n : ℕ} (α μ : Fin n → ZMod q) :
    colorDot (-α) μ = -colorDot α μ := by
  simp only [colorDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem colorDot_sub_right {q n : ℕ} (α μ ν : Fin n → ZMod q) :
    colorDot α (μ - ν) = colorDot α μ - colorDot α ν := by simp [sub_eq_add_neg]

@[simp] theorem colorDot_sub_left {q n : ℕ} (α β μ : Fin n → ZMod q) :
    colorDot (α - β) μ = colorDot α μ - colorDot β μ := by simp [sub_eq_add_neg]

@[simp] theorem colorDot_smul_right {q n : ℕ} (r : ZMod q) (α μ : Fin n → ZMod q) :
    colorDot α (r • μ) = r * colorDot α μ := by
  unfold colorDot; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem colorDot_nsmul_right {q n : ℕ} (r : ℕ) (α μ : Fin n → ZMod q) :
    colorDot α (r • μ) = (r : ZMod q) * colorDot α μ := by
  unfold colorDot; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, nsmul_eq_mul]; ring

@[simp] theorem colorDot_single_left {q n : ℕ} (j : Fin n) (c : ZMod q) (μ : Fin n → ZMod q) :
    colorDot (Pi.single j c) μ = c * μ j := by
  unfold colorDot
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

@[simp] theorem colorDot_single_right {q n : ℕ} (α : Fin n → ZMod q) (j : Fin n) (c : ZMod q) :
    colorDot α (Pi.single j c) = α j * c := by
  rw [colorDot_comm, colorDot_single_left, mul_comm]

/-- The primitive $q$-th root of unity $z_q = \exp(2\pi i / q) \in \mathbb{C}$. -/
noncomputable def firstRoot (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

theorem firstRoot_def (q : ℕ) : firstRoot q = Complex.exp (2 * Real.pi * Complex.I / q) := by rfl

/-- The $q$-state planar spin variable $s(a) = \exp(2\pi i a / q) \in \mathbb{C}$ associated to a
color $a \in \mathbb{Z}/q\mathbb{Z}$. -/
noncomputable def spinVar {q : ℕ} (a : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / q)

theorem spinVar_def {q : ℕ} (a : ZMod q) :
    spinVar a = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / q) := by rfl

/-- The complex spin configuration $\boldsymbol{s} = (s_1, \dots, s_n) \in \mathbb{C}^n$ associated
to a color state $\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def spinState {q n : ℕ} (α : ColorState q n) : Fin n → ℂ := fun j ↦ spinVar (α j)

theorem spinState_def {q n : ℕ} (α : ColorState q n) : spinState α = fun j ↦ spinVar (α j) := by
  rfl

@[simp] theorem spinState_apply {q n : ℕ} (α : ColorState q n) (j : Fin n) :
    spinState α j = spinVar (α j) := by rfl

/-- Every $q$-state spin variable is a power of the first $q$-th root of unity: $s(a) = z_q^a$. -/
theorem spinVar_eq_firstRoot_pow {q : ℕ} (a : ZMod q) :
    spinVar a = (firstRoot q) ^ a.val := by
  unfold spinVar firstRoot; rw [← Complex.exp_nat_mul]; congr 1; ring

@[simp] theorem spinVar_zero {q : ℕ} : spinVar (0 : ZMod q) = 1 := by simp [spinVar]

@[simp] theorem spinVar_ne_zero {q : ℕ} (a : ZMod q) : spinVar a ≠ 0 :=
  Complex.exp_ne_zero _

/-- The spin variable evaluated at a natural-number cast depends only on its residue modulo $q$. -/
theorem spinVar_natCast_eq_exp {q : ℕ} [NeZero q] (k : ℕ) :
    spinVar (k : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / q) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold spinVar; rw [ZMod.val_natCast]
  let m : ℕ := k / q
  have hdiv : ((k % q : ℕ) : ℂ) = (k : ℂ) - (q : ℂ) * (m : ℂ) := by
    have hk : (k % q : ℕ) + q * m = k := Nat.mod_add_div k q
    have hkC : ((k % q : ℕ) : ℂ) + (q : ℂ) * (m : ℂ) = (k : ℂ) := by exact_mod_cast hk
    linear_combination hkC
  have hexp :
      2 * Real.pi * Complex.I * ((k % q : ℕ) : ℂ) / q =
        2 * Real.pi * Complex.I * (k : ℂ) / q +
          ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]; push_cast; field_simp [hq]; ring
  rw [hexp]
  exact Complex.exp_periodic.int_mul (-(m : ℤ)) (2 * Real.pi * Complex.I * (k : ℂ) / q)

/-- Addition of colors translates to multiplication of planar spin variables. -/
theorem spinVar_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    spinVar (a + b) = spinVar a * spinVar b := by
  have hab : ((a.val + b.val : ℕ) : ZMod q) = a + b := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hab, spinVar_natCast_eq_exp]
  unfold spinVar; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The spin variable of a finite sum of colors is the product of the individual spin variables. -/
theorem spinVar_sum {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    spinVar (∑ i ∈ s, f i) = ∏ i ∈ s, spinVar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, spinVar_add, ih, Finset.prod_insert hi]

/-- Multiplying a color by a natural number raises the spin variable to that power. -/
theorem spinVar_mul_natCast {q : ℕ} [NeZero q] (a : ZMod q) (m : ℕ) :
    spinVar (a * (m : ZMod q)) = (spinVar a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; rw [mul_add, mul_one, spinVar_add, ih, pow_succ]

/-- Multiplying a color by $b \in \mathbb{Z}/q\mathbb{Z}$ raises the spin variable to the power
`b.val`. -/
theorem spinVar_mul_val {q : ℕ} [NeZero q] (a b : ZMod q) :
    spinVar (a * b) = (spinVar a) ^ b.val := by
  have hb : (b.val : ZMod q) = b := ZMod.natCast_zmod_val b
  nth_rw 1 [← hb]; exact spinVar_mul_natCast a b.val

/-- Negating a color yields the multiplicative inverse spin variable: $s(-a) = s(a)^{-1}$. -/
theorem spinVar_neg_eq_inv {q : ℕ} [NeZero q] (a : ZMod q) : spinVar (-a) = (spinVar a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← spinVar_add, add_neg_cancel, spinVar_zero]

/-- Negating a color yields the complex-conjugate spin variable: $s(-a) = s(a)^*$. -/
theorem spinVar_neg_eq_conj {q : ℕ} [NeZero q] (a : ZMod q) :
    spinVar (-a) = starRingEnd ℂ (spinVar a) := by
  rw [spinVar_neg_eq_inv]; symm; refine eq_inv_of_mul_eq_one_left ?_
  unfold spinVar; rw [← Complex.exp_conj, ← Complex.exp_add]
  have hzero :
      (starRingEnd ℂ) (2 * Real.pi * Complex.I * (a.val : ℂ) / q) +
        2 * Real.pi * Complex.I * (a.val : ℂ) / q = 0 := by
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]; ring
  rw [hzero, Complex.exp_zero]

/-- The spin variable evaluated at an integer cast agrees with the complex exponential formula. -/
theorem spinVar_intCast_eq_exp {q : ℕ} [NeZero q] (k : ℤ) :
    spinVar (k : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / q) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using spinVar_natCast_eq_exp n
  · push_cast; rw [spinVar_neg_eq_conj, spinVar_natCast_eq_exp, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]; ring

/-- Subtracting colors multiplies by the conjugate spin variable. -/
theorem spinVar_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    spinVar (a - b) = spinVar a * starRingEnd ℂ (spinVar b) := by
  rw [sub_eq_add_neg, spinVar_add, spinVar_neg_eq_conj]

/-- Every $q$-state spin variable is a $q$-th root of unity: $s(a)^q = 1$. -/
@[simp] theorem spinVar_pow_q {q : ℕ} [NeZero q] (a : ZMod q) : (spinVar a) ^ q = 1 := by
  rw [← spinVar_mul_natCast, ZMod.natCast_self, mul_zero, spinVar_zero]

/-- Every $q$-state spin variable lies on the complex unit circle. -/
@[simp] theorem norm_spinVar {q : ℕ} (a : ZMod q) : ‖spinVar a‖ = 1 := by
  unfold spinVar
  let θ : ℝ := 2 * Real.pi * (a.val : ℝ) / q
  have hEq : 2 * Real.pi * Complex.I * (a.val : ℂ) / q = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [hEq]; exact Complex.norm_exp_ofReal_mul_I θ

/-- The map $a \mapsto \exp(2\pi i a / q)$ from colors in $\mathbb{Z}/q\mathbb{Z}$ to complex spin
values is injective. -/
theorem spinVar_injective {q : ℕ} [NeZero q] : Function.Injective (@spinVar q) := by
  intro a b hab; unfold spinVar at hab; rw [Complex.exp_eq_exp_iff_exists_int] at hab
  rcases hab with ⟨k, hk⟩
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hC : ((a.val : ℤ) : ℂ) = ((b.val : ℤ) + k * (q : ℤ) : ℤ) := by
    push_cast
    have h1 :
        (2 * Real.pi * Complex.I) * ((a.val : ℂ) - ((b.val : ℂ) + (k : ℂ) * (q : ℂ))) = 0 := by
      calc
        (2 * Real.pi * Complex.I) * ((a.val : ℂ) - ((b.val : ℂ) + (k : ℂ) * (q : ℂ)))
          = (2 * Real.pi * Complex.I * (a.val : ℂ) / q -
              (2 * Real.pi * Complex.I * (b.val : ℂ) / q +
                (k : ℂ) * (2 * Real.pi * Complex.I))) * q := by field_simp [hq]
        _ = 0 := by rw [hk, sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpi)
  have hZ : (a.val : ℤ) = (b.val : ℤ) + k * (q : ℤ) := by exact_mod_cast hC
  simpa using congrArg (Int.cast : ℤ → ZMod q) hZ

/-- The mapping $\boldsymbol{\alpha} \mapsto \boldsymbol{s}(\boldsymbol{\alpha})$ from $n$-tuple
color states to $n$-tuple complex spin configurations is injective. -/
theorem spinState_injective {q n : ℕ} [NeZero q] : Function.Injective (@spinState q n) := by
  intro α β h; ext j; exact spinVar_injective (congrFun h j)

/-! ### Section 2.1.1 & Section 2.3.1: Complex spin operators, moments, and group properties -/

/-- The complex spin operator $\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\exp\left(\frac{2\pi i}{q} \boldsymbol{\alpha} \cdot \boldsymbol{\mu}\right)$ indexed by an
interaction vector $\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def spinOp {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) : ℂ :=
  spinVar (colorDot α μ)

theorem spinOp_def {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    spinOp μ α = spinVar (colorDot α μ) := by rfl

/-- Color-variable exponential expression for the complex spin operator. -/
theorem spinOp_eq_exp {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    spinOp μ α = Complex.exp (2 * Real.pi * Complex.I * ((colorDot α μ).val : ℂ) / q) := by rfl

/-- Representation of the complex spin operator as a power of the first $q$-th root of unity
$z_q^{\boldsymbol{\alpha}\cdot\boldsymbol{\mu}}$. -/
theorem spinOp_eq_firstRoot_pow {q n : ℕ} (μ : InteractionVec q n)
    (α : ColorState q n) : spinOp μ α = (firstRoot q) ^ (colorDot α μ).val :=
  spinVar_eq_firstRoot_pow (colorDot α μ)

/-- Equivalence between the color-dot-product formula and the monomial product
$\phi^{\boldsymbol{\mu}}(\boldsymbol{s}) = \prod_{j=1}^n s_j^{\mu_j}$. -/
theorem spinOp_eq_prod_spinState {q n : ℕ} [NeZero q] (μ : InteractionVec q n)
    (α : ColorState q n) : spinOp μ α = ∏ j : Fin n, (spinState α j) ^ (μ j).val := by
  unfold spinOp colorDot; rw [spinVar_sum]
  exact Finset.prod_congr rfl fun j _ ↦ spinVar_mul_val (α j) (μ j)

/-- Symmetry of the spin operator in the state vector and interaction vector:
$\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) = \phi^{\boldsymbol{\alpha}}(\boldsymbol{\mu})$. -/
theorem spinOp_comm {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    spinOp μ α = spinOp α μ := by simp [spinOp, colorDot_comm]

@[simp] theorem spinOp_zero {q n : ℕ} (α : ColorState q n) :
    spinOp (0 : InteractionVec q n) α = 1 := by simp [spinOp]

@[simp] theorem spinOp_zero_state {q n : ℕ} (μ : InteractionVec q n) :
    spinOp μ (0 : ColorState q n) = 1 := by simp [spinOp]

/-- Multiplicative group closure of complex spin operators:
$\phi^{\boldsymbol{\mu}+\boldsymbol{\nu}}(\boldsymbol{\alpha}) =
\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})\,\phi^{\boldsymbol{\nu}}(\boldsymbol{\alpha})$. -/
theorem spinOp_add {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) (α : ColorState q n) :
    spinOp (μ + ν) α = spinOp μ α * spinOp ν α := by simp [spinOp, spinVar_add]

/-- Conjugate-operator product rule for differences of interaction vectors. -/
theorem spinOp_sub {q n : ℕ} [NeZero q] (μ ν : InteractionVec q n) (α : ColorState q n) :
    spinOp (μ - ν) α = spinOp μ α * starRingEnd ℂ (spinOp ν α) := by simp [spinOp, spinVar_sub]

/-- The spin operator indexed by $-\boldsymbol{\mu}$ is the complex conjugate of
$\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
theorem spinOp_neg_eq_conj {q n : ℕ} [NeZero q] (μ : InteractionVec q n) (α : ColorState q n) :
    spinOp (-μ) α = starRingEnd ℂ (spinOp μ α) := by simp [spinOp, spinVar_neg_eq_conj]

/-- The spin operator indexed by $-\boldsymbol{\mu}$ is the multiplicative inverse of
$\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
theorem spinOp_neg_eq_inv {q n : ℕ} [NeZero q] (μ : InteractionVec q n) (α : ColorState q n) :
    spinOp (-μ) α = (spinOp μ α)⁻¹ := by simp [spinOp, spinVar_neg_eq_inv]

/-- Natural-number scalar multiplication of the interaction vector raises the spin operator to the
corresponding power. -/
theorem spinOp_nsmul {q n : ℕ} [NeZero q] (r : ℕ) (μ : InteractionVec q n) (α : ColorState q n) :
    spinOp (r • μ) α = (spinOp μ α) ^ r := by
  unfold spinOp; rw [colorDot_nsmul_right, mul_comm, spinVar_mul_natCast]

/-- Scalar multiplication of the interaction vector by $r \in \mathbb{Z}/q\mathbb{Z}$ raises the
spin operator to the power `r.val`. -/
theorem spinOp_zmod_smul {q n : ℕ} [NeZero q] (r : ZMod q) (μ : InteractionVec q n)
    (α : ColorState q n) : spinOp (r • μ) α = (spinOp μ α) ^ r.val := by
  unfold spinOp; rw [colorDot_smul_right, mul_comm, spinVar_mul_val]

/-- Every complex spin operator has order dividing $q$:
$[\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})]^q = 1$. -/
@[simp] theorem spinOp_pow_q {q n : ℕ} [NeZero q] (μ : InteractionVec q n) (α : ColorState q n) :
    (spinOp μ α) ^ q = 1 := spinVar_pow_q (colorDot α μ)

@[simp] theorem norm_spinOp {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    ‖spinOp μ α‖ = 1 := norm_spinVar (colorDot α μ)

/-- In the binary Ising case ($q = 2$), the spin operator takes values
$\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) = (-1)^{\boldsymbol{\alpha}\cdot\boldsymbol{\mu}}$. -/
theorem spinOp_q_two {n : ℕ} (μ : InteractionVec 2 n) (α : ColorState 2 n) :
    spinOp μ α = (-1 : ℂ) ^ (colorDot α μ).val := by
  rw [spinOp_eq_firstRoot_pow]
  have hroot : firstRoot 2 = -1 := by
    unfold firstRoot
    have hpi : (2 : ℂ) * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I := by push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]
  rw [hroot]

/-- The ensemble average $\langle f \rangle_p = \sum_{\boldsymbol{\alpha}} p(\boldsymbol{\alpha})
f(\boldsymbol{\alpha})$ of an observable $f$ with respect to a weight function $p$. -/
noncomputable def ensembleAvg {q n : ℕ} [NeZero q] (p : ColorState q n → ℂ)
    (f : ColorState q n → ℂ) : ℂ := ∑ α : ColorState q n, p α * f α

theorem ensembleAvg_def {q n : ℕ} [NeZero q] (p : ColorState q n → ℂ) (f : ColorState q n → ℂ) :
    ensembleAvg p f = ∑ α : ColorState q n, p α * f α := by rfl

/-- The multivariate spin moment $\langle \phi^{\boldsymbol{\mu}} \rangle_p =
\left\langle \prod_{j=1}^n s_j^{\mu_j} \right\rangle_p$ of an $n$-spin system. -/
noncomputable def spinMoment {q n : ℕ} [NeZero q] (p : ColorState q n → ℂ)
    (μ : InteractionVec q n) : ℂ := ensembleAvg p (spinOp μ)

theorem spinMoment_def {q n : ℕ} [NeZero q] (p : ColorState q n → ℂ) (μ : InteractionVec q n) :
    spinMoment p μ = ensembleAvg p (spinOp μ) := by rfl

/-- For any normalized distribution $p$, the trivial moment at $\boldsymbol{\mu} = \boldsymbol{0}$
is equal to $1$. -/
theorem spinMoment_zero {q n : ℕ} [NeZero q] (p : ColorState q n → ℂ)
    (hp : ∑ α : ColorState q n, p α = 1) : spinMoment p 0 = 1 := by
  unfold spinMoment ensembleAvg; simp only [spinOp_zero, mul_one, hp]

/-- The number of non-trivial moment index vectors
$\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n \setminus \{\boldsymbol{0}\}$ is $q^n - 1$. -/
theorem card_nonZeroInteractionVec {q n : ℕ} [NeZero q] :
    Fintype.card {μ : InteractionVec q n // μ ≠ 0} = q ^ n - 1 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun μ : InteractionVec q n ↦ μ ≠ 0) = Finset.univ.erase 0 := by
    ext μ; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]; simp [InteractionVec]

/-- Character sum of $q$-state spin variables:
$\sum_{a \in \mathbb{Z}/q\mathbb{Z}} \exp(2\pi i a m / q) = q\,\delta_{m, 0}$. -/
theorem sum_spinVar_mul {q : ℕ} [NeZero q] (m : ZMod q) :
    (∑ a : ZMod q, spinVar (a * m)) = if m = 0 then (q : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hmul : (∑ a : ZMod q, spinVar (a * m)) * spinVar m = ∑ a : ZMod q, spinVar (a * m) := by
      rw [Finset.sum_mul]
      have hshift :
          (∑ a : ZMod q, spinVar (a * m) * spinVar m) =
            ∑ a : ZMod q, spinVar ((a + 1) * m) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← spinVar_add, add_mul, one_mul]
      rw [hshift]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) fun a ↦ spinVar (a * m)
    have hsub : (∑ a : ZMod q, spinVar (a * m)) * (spinVar m - 1) = 0 := by
      calc
        (∑ a : ZMod q, spinVar (a * m)) * (spinVar m - 1)
          = (∑ a : ZMod q, spinVar (a * m)) * spinVar m - ∑ a : ZMod q, spinVar (a * m) := by ring
        _ = 0 := by rw [hmul, sub_self]
    have hne : spinVar m - 1 ≠ 0 := fun h ↦
      hm (spinVar_injective (by rw [spinVar_zero]; exact sub_eq_zero.mp h))
    exact (mul_eq_zero.mp hsub).resolve_right hne

/-- Equi-repartition sum of complex spin operator values over all $q^n$ states:
$\sum_{\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n}
\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) = q^n\,\delta_{\boldsymbol{\mu}, \boldsymbol{0}}$. -/
theorem sum_spinOp {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    (∑ α : ColorState q n, spinOp μ α) = if μ = 0 then (q : ℂ) ^ n else 0 := by
  classical
  split_ifs with hμ
  · subst hμ; simp [ColorState]
  · have hex : ∃ j : Fin n, μ j ≠ 0 := by by_contra h; push Not at h; exact hμ (funext h)
    rcases hex with ⟨j, hj⟩
    let δ : ColorState q n := Pi.single j 1
    have hmul :
        (∑ α : ColorState q n, spinOp μ α) * spinVar (μ j) =
          ∑ α : ColorState q n, spinOp μ α := by
      rw [Finset.sum_mul]
      have hshift :
          (∑ α : ColorState q n, spinOp μ α * spinVar (μ j)) =
            ∑ α : ColorState q n, spinOp μ (α + δ) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        unfold spinOp; rw [colorDot_add_left, colorDot_single_left, one_mul, spinVar_add]
      rw [hshift]; exact Equiv.sum_comp (Equiv.addRight δ) fun α ↦ spinOp μ α
    have hsub : (∑ α : ColorState q n, spinOp μ α) * (spinVar (μ j) - 1) = 0 := by
      calc
        (∑ α : ColorState q n, spinOp μ α) * (spinVar (μ j) - 1)
          = (∑ α : ColorState q n, spinOp μ α) * spinVar (μ j) -
              ∑ α : ColorState q n, spinOp μ α := by ring
        _ = 0 := by rw [hmul, sub_self]
    have hne : spinVar (μ j) - 1 ≠ 0 := fun h ↦
      hj (spinVar_injective (by rw [spinVar_zero]; exact sub_eq_zero.mp h))
    exact (mul_eq_zero.mp hsub).resolve_right hne

/-! ### Section 2.1.1 & Section 2.3.1: Real spin operators -/

/-- The real cosine spin operator
$\varphi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\mathrm{Re}[\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})]$. -/
noncomputable def realSpinOpCos {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) : ℝ :=
  (spinOp μ α).re

theorem realSpinOpCos_def {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    realSpinOpCos μ α = (spinOp μ α).re := by rfl

/-- The real sine spin operator
$\psi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\mathrm{Im}[\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})]$. -/
noncomputable def realSpinOpSin {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) : ℝ :=
  (spinOp μ α).im

theorem realSpinOpSin_def {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    realSpinOpSin μ α = (spinOp μ α).im := by rfl

/-- Cosine expression for the real spin operator $\varphi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\cos\left(\frac{2\pi}{q}\boldsymbol{\alpha}\cdot\boldsymbol{\mu}\right)$. -/
theorem realSpinOpCos_eq_cos {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    realSpinOpCos μ α = Real.cos (2 * Real.pi * ((colorDot α μ).val : ℝ) / q) := by
  unfold realSpinOpCos spinOp spinVar
  let θ : ℝ := 2 * Real.pi * ((colorDot α μ).val : ℝ) / q
  have hEq : 2 * Real.pi * Complex.I * ((colorDot α μ).val : ℂ) / q = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [hEq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; rfl

/-- Sine expression for the real spin operator $\psi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\sin\left(\frac{2\pi}{q}\boldsymbol{\alpha}\cdot\boldsymbol{\mu}\right)$. -/
theorem realSpinOpSin_eq_sin {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    realSpinOpSin μ α = Real.sin (2 * Real.pi * ((colorDot α μ).val : ℝ) / q) := by
  unfold realSpinOpSin spinOp spinVar
  let θ : ℝ := 2 * Real.pi * ((colorDot α μ).val : ℝ) / q
  have hEq : 2 * Real.pi * Complex.I * ((colorDot α μ).val : ℂ) / q = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [hEq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]; rfl

/-- Decomposition of the complex spin operator into its real cosine and sine spin operators. -/
theorem spinOp_eq_cos_add_sin {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    spinOp μ α = (realSpinOpCos μ α : ℂ) + (realSpinOpSin μ α : ℂ) * Complex.I :=
  (Complex.re_add_im (spinOp μ α)).symm

/-- Representation of the cosine spin operator as the average of conjugate complex spin
operators. -/
theorem realSpinOpCos_eq_half_add {q n : ℕ} [NeZero q] (μ : InteractionVec q n)
    (α : ColorState q n) : (realSpinOpCos μ α : ℂ) = (spinOp μ α + spinOp (-μ) α) / 2 := by
  rw [spinOp_neg_eq_conj, spinOp_eq_cos_add_sin]
  simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]; ring

/-- Representation of the sine spin operator in terms of conjugate complex spin operators. -/
theorem realSpinOpSin_eq_half_sub {q n : ℕ} [NeZero q] (μ : InteractionVec q n)
    (α : ColorState q n) :
    (realSpinOpSin μ α : ℂ) = (spinOp μ α - spinOp (-μ) α) / (2 * Complex.I) := by
  rw [spinOp_neg_eq_conj, spinOp_eq_cos_add_sin]
  simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]; ring

@[simp] theorem realSpinOpCos_zero {q n : ℕ} (α : ColorState q n) :
    realSpinOpCos (0 : InteractionVec q n) α = 1 := by simp [realSpinOpCos]

@[simp] theorem realSpinOpSin_zero {q n : ℕ} (α : ColorState q n) :
    realSpinOpSin (0 : InteractionVec q n) α = 0 := by simp [realSpinOpSin]

/-- The cosine spin operator is even under negation of the interaction vector. -/
@[simp] theorem realSpinOpCos_neg {q n : ℕ} [NeZero q] (μ : InteractionVec q n)
    (α : ColorState q n) : realSpinOpCos (-μ) α = realSpinOpCos μ α := by
  simp [realSpinOpCos, spinOp_neg_eq_conj]

/-- The sine spin operator is odd under negation of the interaction vector. -/
@[simp] theorem realSpinOpSin_neg {q n : ℕ} [NeZero q] (μ : InteractionVec q n)
    (α : ColorState q n) : realSpinOpSin (-μ) α = -realSpinOpSin μ α := by
  simp [realSpinOpSin, spinOp_neg_eq_conj]

/-- For a self-conjugate interaction vector $-\boldsymbol{\mu} = \boldsymbol{\mu}$, the sine spin
operator vanishes identically. -/
theorem realSpinOpSin_eq_zero_of_neg_eq {q n : ℕ} [NeZero q] {μ : InteractionVec q n}
    (hμ : -μ = μ) (α : ColorState q n) : realSpinOpSin μ α = 0 := by
  have h := realSpinOpSin_neg μ α; rw [hμ] at h; linarith

/-- For a self-conjugate interaction vector $-\boldsymbol{\mu} = \boldsymbol{\mu}$, the complex spin
operator is real and equal to $\varphi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
theorem realSpinOpCos_eq_spinOp_of_neg_eq {q n : ℕ} [NeZero q] {μ : InteractionVec q n}
    (hμ : -μ = μ) (α : ColorState q n) : (realSpinOpCos μ α : ℂ) = spinOp μ α := by
  rw [spinOp_eq_cos_add_sin μ α, realSpinOpSin_eq_zero_of_neg_eq hμ α]; simp

/-- Equi-repartition sum of cosine spin operator values over all $q^n$ states. -/
theorem sum_realSpinOpCos {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    (∑ α : ColorState q n, realSpinOpCos μ α) = if μ = 0 then (q : ℝ) ^ n else 0 := by
  have h := congrArg Complex.re (sum_spinOp μ); rw [Complex.re_sum] at h
  change (∑ α : ColorState q n, realSpinOpCos μ α) = (if μ = 0 then (q : ℂ) ^ n else 0).re at h
  rw [h]; split_ifs
  · rw [← Nat.cast_pow, Complex.natCast_re, Nat.cast_pow]
  · rfl

/-- Equi-repartition sum of sine spin operator values over all $q^n$ states. -/
theorem sum_realSpinOpSin {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    (∑ α : ColorState q n, realSpinOpSin μ α) = 0 := by
  have h := congrArg Complex.im (sum_spinOp μ); rw [Complex.im_sum] at h
  change (∑ α : ColorState q n, realSpinOpSin μ α) = (if μ = 0 then (q : ℂ) ^ n else 0).im at h
  rw [h]; split_ifs
  · rw [← Nat.cast_pow, Complex.natCast_im]
  · rfl

/-! ### Section 2.1.2 & Appendix A.1: $q$-state spin models and trigonometric representation -/

/-- A subset $\mathcal{M} \subseteq (\mathbb{Z}/q\mathbb{Z})^n$ of interaction vectors is closed
under negation if $-\boldsymbol{\mu} \in \mathcal{M}$ for all $\boldsymbol{\mu} \in \mathcal{M}$. -/
def IsConjugateClosed {q n : ℕ} (M : Finset (InteractionVec q n)) : Prop := ∀ μ ∈ M, -μ ∈ M

theorem IsConjugateClosed_def {q n : ℕ} (M : Finset (InteractionVec q n)) :
    IsConjugateClosed M ↔ ∀ μ ∈ M, -μ ∈ M := Iff.rfl

/-- A complex parameter vector $\boldsymbol{g} : (\mathbb{Z}/q\mathbb{Z})^n \to \mathbb{C}$
satisfies the conjugate symmetry constraint if $g_{-\boldsymbol{\mu}} = g_{\boldsymbol{\mu}}^*$. -/
def IsConjugateParam {q n : ℕ} (g : InteractionVec q n → ℂ) : Prop :=
  ∀ μ, g (-μ) = starRingEnd ℂ (g μ)

theorem IsConjugateParam_def {q n : ℕ} (g : InteractionVec q n → ℂ) :
    IsConjugateParam g ↔ ∀ μ, g (-μ) = starRingEnd ℂ (g μ) := Iff.rfl

/-- The complex log-weight (minus Hamiltonian) of a $q$-state spin model. -/
noncomputable def complexEnergy {q n : ℕ} (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) : ℂ := ∑ μ ∈ M, g μ * spinOp μ α

theorem complexEnergy_def {q n : ℕ} (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    complexEnergy M g α = ∑ μ ∈ M, g μ * spinOp μ α := by rfl

/-- The complex Hamiltonian $H(\boldsymbol{\alpha} \mid \mathcal{M}, \boldsymbol{g})$ of a
$q$-state spin model. -/
noncomputable def complexHamiltonian {q n : ℕ} (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) : ℂ := -complexEnergy M g α

theorem complexHamiltonian_def {q n : ℕ} (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    complexHamiltonian M g α = -complexEnergy M g α := by rfl

/-- The complex partition function $Z_{\mathcal{M}}(\boldsymbol{g})$ of a $q$-state spin model. -/
noncomputable def partitionFunction {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) : ℂ :=
  ∑ α : ColorState q n, Complex.exp (complexEnergy M g α)

theorem partitionFunction_def {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) :
    partitionFunction M g = ∑ α : ColorState q n, Complex.exp (complexEnergy M g α) := by rfl

/-- The state probability $p(\boldsymbol{\alpha} \mid \boldsymbol{g}, \mathcal{M})$ in the complex
$q$-state spin model. -/
noncomputable def spinModelProb {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) : ℂ :=
  Complex.exp (complexEnergy M g α) / partitionFunction M g

theorem spinModelProb_def {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    spinModelProb M g α = Complex.exp (complexEnergy M g α) / partitionFunction M g := by rfl

/-- Under conjugate closure of $\mathcal{M}$ and conjugate symmetry $g_{-\boldsymbol{\mu}} =
g_{\boldsymbol{\mu}}^*$, the complex energy is invariant under complex conjugation. -/
theorem complexEnergy_conj_eq {q n : ℕ} [NeZero q] {M : Finset (InteractionVec q n)}
    (hM : IsConjugateClosed M) {g : InteractionVec q n → ℂ} (hg : IsConjugateParam g)
    (α : ColorState q n) : starRingEnd ℂ (complexEnergy M g α) = complexEnergy M g α := by
  unfold complexEnergy; rw [map_sum]
  have hterm :
      (∑ μ ∈ M, (starRingEnd ℂ) (g μ * spinOp μ α)) = ∑ μ ∈ M, g (-μ) * spinOp (-μ) α := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [map_mul, ← hg μ, ← spinOp_neg_eq_conj]
  rw [hterm]
  exact Finset.sum_bij (fun μ _ ↦ -μ) (fun μ hμ ↦ hM μ hμ)
    (fun _ _ _ _ h ↦ neg_inj.mp h) (fun ν hν ↦ ⟨-ν, hM ν hν, neg_neg ν⟩) (fun _ _ ↦ rfl)

/-- Under conjugate closure of $\mathcal{M}$ and conjugate symmetry $g_{-\boldsymbol{\mu}} =
g_{\boldsymbol{\mu}}^*$, the imaginary part of the complex energy vanishes for all states. -/
theorem complexEnergy_im_eq_zero {q n : ℕ} [NeZero q] {M : Finset (InteractionVec q n)}
    (hM : IsConjugateClosed M) {g : InteractionVec q n → ℂ} (hg : IsConjugateParam g)
    (α : ColorState q n) : (complexEnergy M g α).im = 0 :=
  Complex.conj_eq_iff_im.mp (complexEnergy_conj_eq hM hg α)

/-- Imaginary part of a conjugate-operator pair contribution (Appendix A.1). -/
theorem pair_im_eq_cos_add_sin {q n : ℕ} [NeZero q] (g : InteractionVec q n → ℂ)
    (μ : InteractionVec q n) (α : ColorState q n) :
    (g μ * spinOp μ α + g (-μ) * spinOp (-μ) α).im =
      ((g μ).im + (g (-μ)).im) * realSpinOpCos μ α +
        ((g μ).re - (g (-μ)).re) * realSpinOpSin μ α := by
  rw [spinOp_neg_eq_conj]
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    realSpinOpCos, realSpinOpSin]; ring

/-- Conjugate-pair interaction term when $g_{-\boldsymbol{\mu}} = g_{\boldsymbol{\mu}}^*$
(Appendix A.1). -/
theorem pair_complex_eq_two_re_cos_sub_two_im_sin {q n : ℕ} [NeZero q] (g : InteractionVec q n → ℂ)
    (μ : InteractionVec q n) (α : ColorState q n) :
    g μ * spinOp μ α + starRingEnd ℂ (g μ) * spinOp (-μ) α =
      ((2 * (g μ).re * realSpinOpCos μ α - 2 * (g μ).im * realSpinOpSin μ α : ℝ) : ℂ) := by
  rw [spinOp_neg_eq_conj]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      realSpinOpCos, realSpinOpSin] <;> ring

/-- The real log-weight (minus Hamiltonian) of a $q$-state spin model. -/
noncomputable def realEnergy {q n : ℕ} (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) : ℝ := (complexEnergy M g α).re

theorem realEnergy_def {q n : ℕ} (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    realEnergy M g α = (complexEnergy M g α).re := by rfl

/-- The real partition function $Z_{\mathcal{M}}(\boldsymbol{g})$ of a $q$-state spin model. -/
noncomputable def realPartitionFunction {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) : ℝ :=
  ∑ α : ColorState q n, Real.exp (realEnergy M g α)

theorem realPartitionFunction_def {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) :
    realPartitionFunction M g = ∑ α : ColorState q n, Real.exp (realEnergy M g α) := by rfl

/-- The real state probability $p(\boldsymbol{\alpha} \mid \boldsymbol{g}, \mathcal{M})$ in a
conjugate-symmetric $q$-state spin model. -/
noncomputable def realSpinModelProb {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) : ℝ :=
  Real.exp (realEnergy M g α) / realPartitionFunction M g

theorem realSpinModelProb_def {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    realSpinModelProb M g α = Real.exp (realEnergy M g α) / realPartitionFunction M g := by rfl

/-- The real partition function of any $q$-state spin model is strictly positive. -/
theorem realPartitionFunction_pos {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) : 0 < realPartitionFunction M g := by
  unfold realPartitionFunction
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Every state probability in a real $q$-state spin model is strictly positive. -/
theorem realSpinModelProb_pos {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (α : ColorState q n) : 0 < realSpinModelProb M g α :=
  div_pos (Real.exp_pos _) (realPartitionFunction_pos M g)

/-- The state probabilities of a real $q$-state spin model sum to $1$. -/
@[simp] theorem sum_realSpinModelProb {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) : (∑ α : ColorState q n, realSpinModelProb M g α) = 1 := by
  unfold realSpinModelProb; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (realPartitionFunction_pos M g))

/-- Under conjugate closure of $\mathcal{M}$ and conjugate symmetry of $\boldsymbol{g}$, the
complex energy equals the coercion of the real energy. -/
theorem complexEnergy_eq_ofReal_realEnergy {q n : ℕ} [NeZero q] {M : Finset (InteractionVec q n)}
    (hM : IsConjugateClosed M) {g : InteractionVec q n → ℂ} (hg : IsConjugateParam g)
    (α : ColorState q n) : complexEnergy M g α = (realEnergy M g α : ℂ) :=
  Complex.ext rfl (by simp [complexEnergy_im_eq_zero hM hg α])

/-- Under conjugate closure of $\mathcal{M}$ and conjugate symmetry of $\boldsymbol{g}$, the
complex partition function is real and coincides with `realPartitionFunction`. -/
theorem partitionFunction_eq_realPartitionFunction {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} (hM : IsConjugateClosed M) {g : InteractionVec q n → ℂ}
    (hg : IsConjugateParam g) : partitionFunction M g = (realPartitionFunction M g : ℂ) := by
  unfold partitionFunction realPartitionFunction; push_cast
  exact Finset.sum_congr rfl fun α _ ↦ by rw [complexEnergy_eq_ofReal_realEnergy hM hg α]

/-- Under conjugate closure of $\mathcal{M}$ and conjugate symmetry of $\boldsymbol{g}$, the
complex state probability distribution is real and coincides with `realSpinModelProb`. -/
theorem spinModelProb_eq_realSpinModelProb {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} (hM : IsConjugateClosed M) {g : InteractionVec q n → ℂ}
    (hg : IsConjugateParam g) (α : ColorState q n) :
    spinModelProb M g α = (realSpinModelProb M g α : ℂ) := by
  unfold spinModelProb realSpinModelProb; push_cast
  rw [complexEnergy_eq_ofReal_realEnergy hM hg α,
    partitionFunction_eq_realPartitionFunction hM hg]

/-- The integer in $\{0, \dots, q^n - 1\}$ represented in base $q$ by an interaction vector
$\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n$, used to order conjugate pairs
$(\boldsymbol{\mu}, -\boldsymbol{\mu})$. -/
def baseQVal {q n : ℕ} (μ : InteractionVec q n) : ℕ := ∑ j : Fin n, (μ j).val * q ^ (j : ℕ)

theorem baseQVal_def {q n : ℕ} (μ : InteractionVec q n) :
    baseQVal μ = ∑ j : Fin n, (μ j).val * q ^ (j : ℕ) := by rfl

@[simp] theorem baseQVal_zero {q n : ℕ} :
    baseQVal (0 : InteractionVec q n) = 0 := by simp [baseQVal]

/-- The base-$q$ integer value of any vector $\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n$ is
strictly less than $q^n$. -/
theorem baseQVal_lt {q n : ℕ} [NeZero q] (μ : InteractionVec q n) : baseQVal μ < q ^ n := by
  induction n with
  | zero => simp [baseQVal]
  | succ n ih =>
    unfold baseQVal; rw [Fin.sum_univ_castSucc]
    have hlt1 : (∑ i : Fin n, (μ i.castSucc).val * q ^ (i : ℕ)) < q ^ n :=
      ih (fun i ↦ μ i.castSucc)
    have hlt2 : (μ (Fin.last n)).val + 1 ≤ q := ZMod.val_lt (μ (Fin.last n))
    have hmul : ((μ (Fin.last n)).val + 1) * q ^ n ≤ q * q ^ n :=
      Nat.mul_le_mul_right (q ^ n) hlt2
    calc
      (∑ i : Fin n, (μ i.castSucc).val * q ^ (i : ℕ)) +
          (μ (Fin.last n)).val * q ^ (Fin.last n : ℕ)
        < q ^ n + (μ (Fin.last n)).val * q ^ n := by simp only [Fin.val_last]; omega
      _ = ((μ (Fin.last n)).val + 1) * q ^ n := by ring
      _ ≤ q * q ^ n := hmul
      _ = q ^ (n + 1) := by rw [pow_succ']

/-- The base-$q$ evaluation map $\boldsymbol{\mu} \mapsto \sum_{j=0}^{n-1} \mu_j q^j$ is injective,
so it induces a strict linear ordering on interaction vectors. -/
theorem baseQVal_injective {q n : ℕ} [NeZero q] : Function.Injective (@baseQVal q n) := by
  induction n with
  | zero => intro μ ν _; ext j; exact Fin.elim0 j
  | succ n ih =>
    intro μ ν hEq; unfold baseQVal at hEq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hEq
    simp only [Fin.val_last] at hEq
    let A := ∑ i : Fin n, (μ i.castSucc).val * q ^ (i : ℕ)
    let B := ∑ i : Fin n, (ν i.castSucc).val * q ^ (i : ℕ)
    have hA : A < q ^ n := baseQVal_lt (fun i ↦ μ i.castSucc)
    have hB : B < q ^ n := baseQVal_lt (fun i ↦ ν i.castSucc)
    have hlast_val : (μ (Fin.last n)).val = (ν (Fin.last n)).val := by
      have hdiv :
          (A + (μ (Fin.last n)).val * q ^ n) / q ^ n =
            (B + (ν (Fin.last n)).val * q ^ n) / q ^ n := congrArg (· / q ^ n) hEq
      have hqn : 0 < q ^ n := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne q))
      rw [Nat.add_mul_div_right _ _ hqn, Nat.add_mul_div_right _ _ hqn,
        Nat.div_eq_zero_iff.mpr (Or.inr hA), Nat.div_eq_zero_iff.mpr (Or.inr hB),
        zero_add, zero_add] at hdiv
      exact hdiv
    have hlast : μ (Fin.last n) = ν (Fin.last n) := ZMod.val_injective q hlast_val
    have hAB : A = B := by rw [hlast_val] at hEq; exact Nat.add_right_cancel hEq
    have hinit : (fun i : Fin n ↦ μ i.castSucc) = (fun i : Fin n ↦ ν i.castSucc) := ih hAB
    ext j; exact Fin.lastCases hlast (fun i ↦ congrFun hinit i) j

/-- The trigonometric log-weight (minus Hamiltonian)
$\sum_{\boldsymbol{\mu} \in \mathcal{M}_0 \cup \mathcal{M}_{\mathrm{Re}}}
a_{\boldsymbol{\mu}} \cos\left(\frac{2\pi}{q}\boldsymbol{\alpha}\cdot\boldsymbol{\mu}\right) +
\sum_{\boldsymbol{\mu} \in \mathcal{M}_{\mathrm{Im}}}
b_{\boldsymbol{\mu}} \sin\left(\frac{2\pi}{q}\boldsymbol{\alpha}\cdot\boldsymbol{\mu}\right)$
of the complete family of real maximum-entropy models for discrete data. -/
noncomputable def trigEnergy {q n : ℕ} (M₀ MRe MIm : Finset (InteractionVec q n))
    (a b : InteractionVec q n → ℝ) (α : ColorState q n) : ℝ :=
  (∑ μ ∈ M₀ ∪ MRe, a μ * realSpinOpCos μ α) + (∑ μ ∈ MIm, b μ * realSpinOpSin μ α)

theorem trigEnergy_def {q n : ℕ} (M₀ MRe MIm : Finset (InteractionVec q n))
    (a b : InteractionVec q n → ℝ) (α : ColorState q n) :
    trigEnergy M₀ MRe MIm a b α =
      (∑ μ ∈ M₀ ∪ MRe, a μ * realSpinOpCos μ α) + (∑ μ ∈ MIm, b μ * realSpinOpSin μ α) := by rfl

/-- The partition function $Z_{\mathcal{M}}(\boldsymbol{a}, \boldsymbol{b})$ of the trigonometric
spin model. -/
noncomputable def trigPartitionFunction {q n : ℕ} [NeZero q]
    (M₀ MRe MIm : Finset (InteractionVec q n)) (a b : InteractionVec q n → ℝ) : ℝ :=
  ∑ α : ColorState q n, Real.exp (trigEnergy M₀ MRe MIm a b α)

theorem trigPartitionFunction_def {q n : ℕ} [NeZero q]
    (M₀ MRe MIm : Finset (InteractionVec q n)) (a b : InteractionVec q n → ℝ) :
    trigPartitionFunction M₀ MRe MIm a b =
      ∑ α : ColorState q n, Real.exp (trigEnergy M₀ MRe MIm a b α) := by rfl

/-- The state probability $p(\boldsymbol{\alpha} \mid \boldsymbol{a}, \boldsymbol{b}, \mathcal{M})$
in the trigonometric maximum-entropy spin model. -/
noncomputable def trigSpinModelProb {q n : ℕ} [NeZero q]
    (M₀ MRe MIm : Finset (InteractionVec q n)) (a b : InteractionVec q n → ℝ)
    (α : ColorState q n) : ℝ :=
  Real.exp (trigEnergy M₀ MRe MIm a b α) / trigPartitionFunction M₀ MRe MIm a b

theorem trigSpinModelProb_def {q n : ℕ} [NeZero q] (M₀ MRe MIm : Finset (InteractionVec q n))
    (a b : InteractionVec q n → ℝ) (α : ColorState q n) :
    trigSpinModelProb M₀ MRe MIm a b α =
      Real.exp (trigEnergy M₀ MRe MIm a b α) / trigPartitionFunction M₀ MRe MIm a b := by rfl

theorem trigPartitionFunction_pos {q n : ℕ} [NeZero q] (M₀ MRe MIm : Finset (InteractionVec q n))
    (a b : InteractionVec q n → ℝ) : 0 < trigPartitionFunction M₀ MRe MIm a b := by
  unfold trigPartitionFunction
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem trigSpinModelProb_pos {q n : ℕ} [NeZero q] (M₀ MRe MIm : Finset (InteractionVec q n))
    (a b : InteractionVec q n → ℝ) (α : ColorState q n) :
    0 < trigSpinModelProb M₀ MRe MIm a b α :=
  div_pos (Real.exp_pos _) (trigPartitionFunction_pos M₀ MRe MIm a b)

@[simp] theorem sum_trigSpinModelProb {q n : ℕ} [NeZero q]
    (M₀ MRe MIm : Finset (InteractionVec q n)) (a b : InteractionVec q n → ℝ) :
    (∑ α : ColorState q n, trigSpinModelProb M₀ MRe MIm a b α) = 1 := by
  unfold trigSpinModelProb; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (trigPartitionFunction_pos M₀ MRe MIm a b))

/-- For odd $q$, the only self-conjugate interaction vector satisfying $-\boldsymbol{\mu} =
\boldsymbol{\mu}$ in $(\mathbb{Z}/q\mathbb{Z})^n$ is $\boldsymbol{\mu} = \boldsymbol{0}$. -/
theorem selfConj_eq_zero_of_odd {q n : ℕ} (hq : Odd q) {μ : InteractionVec q n}
    (hμ : -μ = μ) : μ = 0 := by
  rcases hq with ⟨k, rfl⟩; ext j
  have hj : -μ j = μ j := congrFun hμ j
  have h2 : (2 : ZMod (2 * k + 1)) * μ j = 0 := by
    calc
      (2 : ZMod (2 * k + 1)) * μ j = μ j + μ j := two_mul (μ j)
      _ = -μ j + μ j := by nth_rw 1 [← hj]
      _ = 0 := neg_add_cancel (μ j)
  have hq0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
  have hq1 : (2 : ZMod (2 * k + 1)) * (k : ZMod (2 * k + 1)) + 1 = 0 := by exact_mod_cast hq0
  calc
    μ j = ((2 : ZMod (2 * k + 1)) * (k : ZMod (2 * k + 1)) + 1) * μ j -
        (k : ZMod (2 * k + 1)) * ((2 : ZMod (2 * k + 1)) * μ j) := by ring
    _ = 0 * μ j - (k : ZMod (2 * k + 1)) * 0 := by rw [hq1, h2]
    _ = 0 := by ring

/-- Special case (i) of the trigonometric model: for odd $q$, the set of non-zero self-conjugate
interaction vectors $\{\boldsymbol{\mu} \neq \boldsymbol{0} \mid -\boldsymbol{\mu} =
\boldsymbol{\mu}\}$ is empty, so $\mathcal{M}_0 = \emptyset$. -/
theorem selfConj_nonZero_empty_of_odd {q n : ℕ} (hq : Odd q) :
    {μ : InteractionVec q n | μ ≠ 0 ∧ -μ = μ} = ∅ := by
  ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hne hconj; exact hne (selfConj_eq_zero_of_odd hq hconj)

/-- Complex parameter assignment corresponding to real trigonometric parameters $(a, b)$ on a
partition $\mathcal{M} = \mathcal{M}_0 \cup \mathcal{M}_{\mathrm{Re}} \cup
(-\mathcal{M}_{\mathrm{Re}})$. -/
noncomputable def complexParamOfTrig {q n : ℕ}
    (M₀ MRe : Finset (InteractionVec q n)) (a b : InteractionVec q n → ℝ)
    (μ : InteractionVec q n) : ℂ :=
  if μ ∈ M₀ then (a μ : ℂ)
  else if μ ∈ MRe then ((a μ : ℂ) - Complex.I * (b μ : ℂ)) / 2
  else if -μ ∈ MRe then ((a (-μ) : ℂ) + Complex.I * (b (-μ) : ℂ)) / 2
  else 0

/-- Equivalence of the trigonometric model with $\mathcal{M}_{\mathrm{Re}} =
\mathcal{M}_{\mathrm{Im}}$ and the complex spin model on $\mathcal{M} = \mathcal{M}_0 \cup
\mathcal{M}_{\mathrm{Re}} \cup (-\mathcal{M}_{\mathrm{Re}})$: the trigonometric energy equals the
real energy of the complex spin model. -/
theorem trigEnergy_eq_realEnergy {q n : ℕ} [NeZero q]
    (M₀ MRe : Finset (InteractionVec q n)) (a b : InteractionVec q n → ℝ)
    (hM₀ : ∀ μ ∈ M₀, -μ = μ) (hDisj₀ : Disjoint M₀ MRe)
    (hDisjNeg : Disjoint MRe (MRe.image (-·))) (α : ColorState q n) :
    trigEnergy M₀ MRe MRe a b α =
      realEnergy (M₀ ∪ MRe ∪ MRe.image (-·)) (complexParamOfTrig M₀ MRe a b) α := by
  have hDisj₀Neg : Disjoint M₀ (MRe.image (-·)) := by
    rw [Finset.disjoint_left]; intro μ hμ₀ hμNeg
    rcases Finset.mem_image.mp hμNeg with ⟨ν, hν, hνμ⟩
    have hν_in_M₀ : ν ∈ M₀ := by
      have : -μ = ν := by rw [← hνμ, neg_neg]
      rw [← this, hM₀ μ hμ₀]; exact hμ₀
    exact Finset.disjoint_left.mp hDisj₀ hν_in_M₀ hν
  have hDisjUnion : Disjoint (M₀ ∪ MRe) (MRe.image (-·)) :=
    Finset.disjoint_union_left.mpr ⟨hDisj₀Neg, hDisjNeg⟩
  unfold trigEnergy realEnergy complexEnergy
  rw [Complex.re_sum, Finset.sum_union hDisjUnion, Finset.sum_union hDisj₀,
    Finset.sum_union hDisj₀]
  have hSum₀ :
      (∑ x ∈ M₀, (complexParamOfTrig M₀ MRe a b x * spinOp x α).re) =
        ∑ x ∈ M₀, a x * realSpinOpCos x α := by
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hparam : complexParamOfTrig M₀ MRe a b μ = (a μ : ℂ) := by
      unfold complexParamOfTrig; simp [hμ]
    rw [hparam]; simp [realSpinOpCos]
  have hSumRe :
      (∑ x ∈ MRe, (complexParamOfTrig M₀ MRe a b x * spinOp x α).re) +
          (∑ x ∈ MRe.image (-·), (complexParamOfTrig M₀ MRe a b x * spinOp x α).re) =
        (∑ x ∈ MRe, a x * realSpinOpCos x α) + (∑ x ∈ MRe, b x * realSpinOpSin x α) := by
    have hImage :
        (∑ x ∈ MRe.image (-·), (complexParamOfTrig M₀ MRe a b x * spinOp x α).re) =
          ∑ x ∈ MRe, (complexParamOfTrig M₀ MRe a b (-x) * spinOp (-x) α).re :=
      Finset.sum_image fun _ _ _ _ hxy ↦ neg_inj.mp hxy
    rw [hImage, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hnot₀ : μ ∉ M₀ := Finset.disjoint_right.mp hDisj₀ hμ
    have hneg_not₀ : -μ ∉ M₀ := fun hneg₀ ↦
      hnot₀ (by rw [← neg_neg μ, hM₀ (-μ) hneg₀]; exact hneg₀)
    have hneg_notRe : -μ ∉ MRe := fun hnegRe ↦
      Finset.disjoint_left.mp hDisjNeg hnegRe (Finset.mem_image_of_mem (-·) hμ)
    have hp1 : complexParamOfTrig M₀ MRe a b μ = ((a μ : ℂ) - Complex.I * (b μ : ℂ)) / 2 := by
      unfold complexParamOfTrig; simp [hnot₀, hμ]
    have hp2 : complexParamOfTrig M₀ MRe a b (-μ) = ((a μ : ℂ) + Complex.I * (b μ : ℂ)) / 2 := by
      unfold complexParamOfTrig; simp [hneg_not₀, hneg_notRe, hμ]
    rw [hp1, hp2, spinOp_neg_eq_conj, spinOp_eq_cos_add_sin]
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.div_ofNat_im, Complex.conj_re, Complex.conj_im]; ring
  linarith [hSum₀, hSumRe]

/-- Equivalence of the state probability distributions of the trigonometric model and the
conjugate-symmetric complex spin model when $\mathcal{M}_{\mathrm{Re}} =
\mathcal{M}_{\mathrm{Im}}$. -/
theorem trigSpinModelProb_eq_realSpinModelProb {q n : ℕ} [NeZero q]
    (M₀ MRe : Finset (InteractionVec q n)) (a b : InteractionVec q n → ℝ)
    (hM₀ : ∀ μ ∈ M₀, -μ = μ) (hDisj₀ : Disjoint M₀ MRe)
    (hDisjNeg : Disjoint MRe (MRe.image (-·))) (α : ColorState q n) :
    trigSpinModelProb M₀ MRe MRe a b α =
      realSpinModelProb (M₀ ∪ MRe ∪ MRe.image (-·)) (complexParamOfTrig M₀ MRe a b) α := by
  have hpart :
      trigPartitionFunction M₀ MRe MRe a b =
        realPartitionFunction (M₀ ∪ MRe ∪ MRe.image (-·)) (complexParamOfTrig M₀ MRe a b) := by
    unfold trigPartitionFunction realPartitionFunction
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [trigEnergy_eq_realEnergy M₀ MRe a b hM₀ hDisj₀ hDisjNeg β]
  unfold trigSpinModelProb realSpinModelProb
  rw [trigEnergy_eq_realEnergy M₀ MRe a b hM₀ hDisj₀ hDisjNeg α, hpart]

/-! ### Section 2.1.3 & Section 2.2: Order of interactions and comparison models -/

/-- The support of an interaction vector $\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n$: the set
of variable indices $j \in \{1, \dots, n\}$ for which $\mu_j \neq 0$. -/
def interactionSupport {q n : ℕ} (μ : InteractionVec q n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ μ j ≠ 0

theorem interactionSupport_def {q n : ℕ} (μ : InteractionVec q n) :
    interactionSupport μ = Finset.univ.filter fun j ↦ μ j ≠ 0 := by rfl

@[simp] theorem mem_interactionSupport {q n : ℕ} (μ : InteractionVec q n) (j : Fin n) :
    j ∈ interactionSupport μ ↔ μ j ≠ 0 := by simp [interactionSupport]

/-- The order $|\boldsymbol{\mu}| = \sum_{j=1}^n (1 - \delta_{0, \mu_j})$ of an interaction
$\boldsymbol{\mu}$, equal to the number of variables with non-zero weight $\mu_j \neq 0$. -/
def interactionOrder {q n : ℕ} (μ : InteractionVec q n) : ℕ := (interactionSupport μ).card

theorem interactionOrder_def {q n : ℕ} (μ : InteractionVec q n) :
    interactionOrder μ = (interactionSupport μ).card := by rfl

/-- The polynomial degree (or moment order) $\sum_{j=1}^n \mu_j$ of the spin operator
$\phi^{\boldsymbol{\mu}}(\boldsymbol{s}) = \prod_{j=1}^n s_j^{\mu_j}$. -/
def operatorDegree {q n : ℕ} (μ : InteractionVec q n) : ℕ := ∑ j : Fin n, (μ j).val

theorem operatorDegree_def {q n : ℕ} (μ : InteractionVec q n) :
    operatorDegree μ = ∑ j : Fin n, (μ j).val := by rfl

/-- The interaction order equals the indicator sum $\sum_{j=1}^n (1 - \delta_{0, \mu_j})$. -/
theorem interactionOrder_eq_sum_indicator {q n : ℕ} (μ : InteractionVec q n) :
    interactionOrder μ = ∑ j : Fin n, if μ j = 0 then 0 else 1 := by
  unfold interactionOrder interactionSupport; rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp_all

@[simp] theorem interactionOrder_eq_zero_iff {q n : ℕ} (μ : InteractionVec q n) :
    interactionOrder μ = 0 ↔ μ = 0 := by
  unfold interactionOrder interactionSupport
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp [funext_iff]

@[simp] theorem interactionOrder_zero {q n : ℕ} :
    interactionOrder (0 : InteractionVec q n) = 0 := (interactionOrder_eq_zero_iff 0).mpr rfl

/-- Negating an interaction vector preserves its interaction support and interaction order. -/
@[simp] theorem interactionOrder_neg {q n : ℕ} (μ : InteractionVec q n) :
    interactionOrder (-μ) = interactionOrder μ := by
  unfold interactionOrder interactionSupport; congr 1; ext j; simp

/-- The order of any interaction on $n$ variables is at most $n$. -/
theorem interactionOrder_le_n {q n : ℕ} (μ : InteractionVec q n) : interactionOrder μ ≤ n := by
  unfold interactionOrder; simpa using Finset.card_le_univ (interactionSupport μ)

/-- The pairwise planar-Potts interaction vector $\boldsymbol{\mu}^{(i,j)}$ with $\mu_i = 1$,
$\mu_j = -1 \equiv q - 1 \pmod q$, and $\mu_k = 0$ for $k \neq i, j$. -/
def pairwiseInteractionVec {q n : ℕ} (i j : Fin n) : InteractionVec q n :=
  Pi.single i 1 + Pi.single j (-1)

theorem pairwiseInteractionVec_def {q n : ℕ} (i j : Fin n) :
    (pairwiseInteractionVec i j : InteractionVec q n) = Pi.single i 1 + Pi.single j (-1) := by rfl

@[simp] theorem colorDot_pairwiseInteractionVec {q n : ℕ} (α : ColorState q n) (i j : Fin n) :
    colorDot α (pairwiseInteractionVec i j) = α i - α j := by
  unfold pairwiseInteractionVec
  rw [colorDot_add_right, colorDot_single_right, colorDot_single_right, mul_one, mul_neg, mul_one,
    sub_eq_add_neg]

/-- The planar Potts (vector Potts / clock model) Hamiltonian. -/
noncomputable def planarPottsHamiltonian {q n : ℕ} (edges : Finset (Fin n × Fin n))
    (J : Fin n × Fin n → ℝ) (α : ColorState q n) : ℝ :=
  -∑ e ∈ edges, J e * Real.cos (2 * Real.pi * ((α e.1 - α e.2).val : ℝ) / q)

theorem planarPottsHamiltonian_def {q n : ℕ} (edges : Finset (Fin n × Fin n))
    (J : Fin n × Fin n → ℝ) (α : ColorState q n) :
    planarPottsHamiltonian edges J α =
      -∑ e ∈ edges, J e * Real.cos (2 * Real.pi * ((α e.1 - α e.2).val : ℝ) / q) := by rfl

/-- The planar Potts Hamiltonian is an instance of the cosine spin-operator energy with pairwise
interaction vectors $\boldsymbol{\mu}^{(i,j)} = \boldsymbol{e}_i - \boldsymbol{e}_j$. -/
theorem planarPottsHamiltonian_eq_sum_realSpinOpCos {q n : ℕ}
    (edges : Finset (Fin n × Fin n)) (J : Fin n × Fin n → ℝ) (α : ColorState q n) :
    planarPottsHamiltonian edges J α =
      -∑ e ∈ edges, J e * realSpinOpCos (pairwiseInteractionVec e.1 e.2) α := by
  unfold planarPottsHamiltonian; congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [realSpinOpCos_eq_cos, colorDot_pairwiseInteractionVec]

/-- The antisymmetric planar Potts Hamiltonian. -/
noncomputable def antisymPlanarPottsHamiltonian {q n : ℕ} (edges : Finset (Fin n × Fin n))
    (J : Fin n × Fin n → ℝ) (α : ColorState q n) : ℝ :=
  -∑ e ∈ edges, J e * Real.sin (2 * Real.pi * ((α e.1 - α e.2).val : ℝ) / q)

theorem antisymPlanarPottsHamiltonian_def {q n : ℕ} (edges : Finset (Fin n × Fin n))
    (J : Fin n × Fin n → ℝ) (α : ColorState q n) :
    antisymPlanarPottsHamiltonian edges J α =
      -∑ e ∈ edges, J e * Real.sin (2 * Real.pi * ((α e.1 - α e.2).val : ℝ) / q) := by rfl

/-- The antisymmetric planar Potts Hamiltonian is an instance of the sine spin-operator energy with
pairwise interaction vectors $\boldsymbol{\mu}^{(i,j)} = \boldsymbol{e}_i - \boldsymbol{e}_j$. -/
theorem antisymPlanarPottsHamiltonian_eq_sum_realSpinOpSin {q n : ℕ}
    (edges : Finset (Fin n × Fin n)) (J : Fin n × Fin n → ℝ) (α : ColorState q n) :
    antisymPlanarPottsHamiltonian edges J α =
      -∑ e ∈ edges, J e * realSpinOpSin (pairwiseInteractionVec e.1 e.2) α := by
  unfold antisymPlanarPottsHamiltonian; congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [realSpinOpSin_eq_sin, colorDot_pairwiseInteractionVec]

/-- The one-body interaction vector supported at site $j$ with weight
$m \in \mathbb{Z}/q\mathbb{Z}$. -/
def oneBodyVec {q n : ℕ} (j : Fin n) (m : ZMod q) : InteractionVec q n := Pi.single j m

theorem oneBodyVec_def {q n : ℕ} (j : Fin n) (m : ZMod q) :
    (oneBodyVec j m : InteractionVec q n) = Pi.single j m := by rfl

/-- The two-body interaction vector supported at sites $i, j$ with weights
$m_i, m_j \in \mathbb{Z}/q\mathbb{Z}$. -/
def twoBodyVec {q n : ℕ} (i j : Fin n) (mi mj : ZMod q) : InteractionVec q n :=
  Pi.single i mi + Pi.single j mj

theorem twoBodyVec_def {q n : ℕ} (i j : Fin n) (mi mj : ZMod q) :
    (twoBodyVec i j mi mj : InteractionVec q n) = Pi.single i mi + Pi.single j mj := by rfl

@[simp] theorem spinOp_oneBodyVec {q n : ℕ} (j : Fin n) (m : ZMod q) (α : ColorState q n) :
    spinOp (oneBodyVec j m) α = spinVar (α j * m) := by simp [oneBodyVec, spinOp]

@[simp] theorem spinOp_twoBodyVec {q n : ℕ} (i j : Fin n) (mi mj : ZMod q) (α : ColorState q n) :
    spinOp (twoBodyVec i j mi mj) α = spinVar (α i * mi + α j * mj) := by
  simp [twoBodyVec, spinOp]

/-- The generalized pairwise Potts Hamiltonian used in statistical inference. -/
noncomputable def generalizedPairwisePottsHamiltonian {q n : ℕ}
    (edges : Finset (Fin n × Fin n)) (J : Fin n → Fin n → ZMod q → ZMod q → ℂ)
    (h : Fin n → ZMod q → ℂ) (α : ColorState q n) : ℂ :=
  (∑ e ∈ edges, J e.1 e.2 (α e.1) (α e.2)) + (∑ i : Fin n, h i (α i))

theorem generalizedPairwisePottsHamiltonian_def {q n : ℕ}
    (edges : Finset (Fin n × Fin n)) (J : Fin n → Fin n → ZMod q → ZMod q → ℂ)
    (h : Fin n → ZMod q → ℂ) (α : ColorState q n) :
    generalizedPairwisePottsHamiltonian edges J h α =
      (∑ e ∈ edges, J e.1 e.2 (α e.1) (α e.2)) + (∑ i : Fin n, h i (α i)) := by rfl

/-- Expansion of the generalized pairwise Potts fields and couplings in terms of one-body and
two-body $q$-state spin operators. -/
theorem generalizedPairwisePotts_param_expansion {q n : ℕ} [NeZero q]
    (g : InteractionVec q n → ℂ) (α : ColorState q n) (i j : Fin n) :
    (∑ m ∈ Finset.univ.erase (0 : ZMod q), g (oneBodyVec j m) * spinVar (m * α j)) =
      (∑ m ∈ Finset.univ.erase (0 : ZMod q), g (oneBodyVec j m) * spinOp (oneBodyVec j m) α) ∧
    (∑ mi ∈ Finset.univ.erase (0 : ZMod q),
      ∑ mj ∈ Finset.univ.erase (0 : ZMod q),
        g (twoBodyVec i j mi mj) * spinVar (mi * α i + mj * α j)) =
      (∑ mi ∈ Finset.univ.erase (0 : ZMod q),
        ∑ mj ∈ Finset.univ.erase (0 : ZMod q),
          g (twoBodyVec i j mi mj) * spinOp (twoBodyVec i j mi mj) α) := by
  constructor
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [spinOp_oneBodyVec, mul_comm (α j) m]
  · refine Finset.sum_congr rfl fun mi _ ↦ Finset.sum_congr rfl fun mj _ ↦ ?_
    rw [spinOp_twoBodyVec, mul_comm (α i) mi, mul_comm (α j) mj]

/-- The continuous XY model Hamiltonian. -/
noncomputable def xyHamiltonian {n : ℕ} (edges : Finset (Fin n × Fin n))
    (J : Fin n × Fin n → ℝ) (h : Fin n → ℝ) (θ : Fin n → ℝ) : ℝ :=
  (-∑ e ∈ edges, J e * Real.cos (θ e.1 - θ e.2)) - (∑ j : Fin n, h j * Real.cos (θ j))

theorem xyHamiltonian_def {n : ℕ} (edges : Finset (Fin n × Fin n)) (J : Fin n × Fin n → ℝ)
    (h : Fin n → ℝ) (θ : Fin n → ℝ) : xyHamiltonian edges J h θ =
      (-∑ e ∈ edges, J e * Real.cos (θ e.1 - θ e.2)) - (∑ j : Fin n, h j * Real.cos (θ j)) := by
  rfl

/-- The hyperedge Kronecker delta $\delta_e(\boldsymbol{\alpha})$ of the high-order standard Potts
model, equal to $1$ if all variables in $e$ take the same color and $0$ otherwise. -/
def hyperedgeDelta {q n : ℕ} (e : Finset (Fin n)) (α : ColorState q n) : ℝ :=
  if ∀ i ∈ e, ∀ j ∈ e, α i = α j then 1 else 0

theorem hyperedgeDelta_def {q n : ℕ} (e : Finset (Fin n)) (α : ColorState q n) :
    hyperedgeDelta e α = if ∀ i ∈ e, ∀ j ∈ e, α i = α j then 1 else 0 := by rfl

/-- The high-order standard Potts Hamiltonian. -/
def standardHighOrderPottsHamiltonian {q n : ℕ} (E : Finset (Finset (Fin n)))
    (J : Finset (Fin n) → ℝ) (α : ColorState q n) : ℝ :=
  -∑ e ∈ E, J e * hyperedgeDelta e α

theorem standardHighOrderPottsHamiltonian_def {q n : ℕ} (E : Finset (Finset (Fin n)))
    (J : Finset (Fin n) → ℝ) (α : ColorState q n) :
    standardHighOrderPottsHamiltonian E J α = -∑ e ∈ E, J e * hyperedgeDelta e α := by rfl

/-- In the binary case ($q = 2$), a pairwise standard Potts interaction on $e = \{i, j\}$
maps to the pairwise Ising spin operator via
$\delta_{ij}(\boldsymbol{\alpha}) = (1 + \phi^{(ij)}(\boldsymbol{\alpha})) / 2$. -/
theorem hyperedgeDelta_q_two_pairwise {n : ℕ} {i j : Fin n} (α : ColorState 2 n) :
    (hyperedgeDelta ({i, j} : Finset (Fin n)) α : ℂ) =
      (1 + spinOp (twoBodyVec i j 1 1) α) / 2 := by
  rw [spinOp_q_two, twoBodyVec]
  have hdot : colorDot α (Pi.single i 1 + Pi.single j 1) = α i + α j := by
    rw [colorDot_add_right, colorDot_single_right, colorDot_single_right, mul_one, mul_one]
  rw [hdot]; unfold hyperedgeDelta; split_ifs with hAll
  · have hEq : α i = α j := hAll i (by simp) j (by simp)
    rw [hEq, CharTwo.add_self_eq_zero]; norm_num
  · have hNe : α i ≠ α j := by
      intro hij; apply hAll; intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb', hij]
      · rw [Finset.mem_singleton.mp ha', hij]
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    have hne0 : α i + α j ≠ 0 := fun h0 ↦ hNe (by
      calc α i = α i + (α j + α j) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (α i + α j) + α j := by ring
        _ = α j := by rw [h0, zero_add])
    have hval_ne0 : (α i + α j).val ≠ 0 := fun h0 ↦ hne0 ((ZMod.val_eq_zero _).mp h0)
    have hval_lt2 : (α i + α j).val < 2 := ZMod.val_lt _
    have hone : (α i + α j).val = 1 := by omega
    rw [hone]; norm_num

/-! ### Section 2.4.1: Geometrical representation of the interaction energy -/

/-- The 2D unit-circle vector representation of a spin operator in the complex plane. -/
noncomputable def spinOpVec {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    Fin 2 → ℝ := ![realSpinOpCos μ α, realSpinOpSin μ α]

theorem spinOpVec_def {q n : ℕ} (μ : InteractionVec q n) (α : ColorState q n) :
    spinOpVec μ α = ![realSpinOpCos μ α, realSpinOpSin μ α] := by rfl

/-- The 2D vector representation of the conjugate interaction parameter in the complex plane. -/
noncomputable def paramConjVec {q n : ℕ} (g : InteractionVec q n → ℂ)
    (μ : InteractionVec q n) : Fin 2 → ℝ :=
  ![(starRingEnd ℂ (g μ)).re, (starRingEnd ℂ (g μ)).im]

theorem paramConjVec_def {q n : ℕ} (g : InteractionVec q n → ℂ) (μ : InteractionVec q n) :
    paramConjVec g μ = ![(starRingEnd ℂ (g μ)).re, (starRingEnd ℂ (g μ)).im] := by rfl

/-- The interaction energy $H^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$ expressed as a 2D Euclidean
dot product in the complex plane. -/
noncomputable def pairInteractionEnergy {q n : ℕ}
    (g : InteractionVec q n → ℂ) (μ : InteractionVec q n) (α : ColorState q n) : ℝ :=
  if -μ = μ then -dotProduct (paramConjVec g μ) (spinOpVec μ α)
  else -2 * dotProduct (paramConjVec g μ) (spinOpVec μ α)

theorem pairInteractionEnergy_def {q n : ℕ}
    (g : InteractionVec q n → ℂ) (μ : InteractionVec q n) (α : ColorState q n) :
    pairInteractionEnergy g μ α =
      if -μ = μ then -dotProduct (paramConjVec g μ) (spinOpVec μ α)
      else -2 * dotProduct (paramConjVec g μ) (spinOpVec μ α) := by rfl

/-- Dot product identity $\vec{g}_{\boldsymbol{\mu}}^* \cdot
\vec{\phi}^{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\mathrm{Re}[g_{\boldsymbol{\mu}}\,\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})]$. -/
theorem dotProduct_paramConjVec_spinOpVec {q n : ℕ} (g : InteractionVec q n → ℂ)
    (μ : InteractionVec q n) (α : ColorState q n) :
    dotProduct (paramConjVec g μ) (spinOpVec μ α) = (g μ * spinOp μ α).re := by
  simp only [paramConjVec, spinOpVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.conj_re, Complex.conj_im, Complex.mul_re, realSpinOpCos,
    realSpinOpSin]; ring

/-- Projection formula for the interaction energy $H^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
theorem pairInteractionEnergy_eq_neg_trig {q n : ℕ} [NeZero q]
    (a b : InteractionVec q n → ℝ) (μ : InteractionVec q n) (α : ColorState q n) :
    let g : InteractionVec q n → ℂ := fun ν ↦
      if -ν = ν then (a ν : ℂ) else ((a ν : ℂ) - Complex.I * (b ν : ℂ)) / 2
    pairInteractionEnergy g μ α = -(a μ * realSpinOpCos μ α + b μ * realSpinOpSin μ α) := by
  intro g; unfold pairInteractionEnergy; split_ifs with hμ
  · have hg : g μ = (a μ : ℂ) := by simp [g, hμ]
    rw [dotProduct_paramConjVec_spinOpVec, hg, realSpinOpSin_eq_zero_of_neg_eq hμ α]
    simp [realSpinOpCos]
  · have hg : g μ = ((a μ : ℂ) - Complex.I * (b μ : ℂ)) / 2 := by simp [g, hμ]
    rw [dotProduct_paramConjVec_spinOpVec, hg]
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im,
      Complex.div_ofNat_im, realSpinOpCos, realSpinOpSin]; ring

/-! ### Section 2.4.3 & Appendix A.5: Single-interaction state-space equipartition and entropy -/

/-- State-space equipartition theorem for a single interaction $\boldsymbol{\mu}$: whenever
$c\boldsymbol{\mu} \neq \boldsymbol{0}$ for all non-zero $c \in \mathbb{Z}/q\mathbb{Z}$
(which holds in particular for every $\boldsymbol{\mu} \neq \boldsymbol{0}$ when $q$ is prime),
for every $r \in \mathbb{Z}/q\mathbb{Z}$ there are exactly $q^{n-1}$ states
$\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n$ satisfying
$\boldsymbol{\alpha} \cdot \boldsymbol{\mu} = r$. -/
theorem card_colorDot_fiber {q n : ℕ} [NeZero q] {μ : InteractionVec q n}
    (hμ : ∀ c : ZMod q, c • μ = 0 → c = 0) (r : ZMod q) :
    (Finset.univ.filter fun α : ColorState q n ↦ colorDot α μ = r).card = q ^ (n - 1) := by
  classical
  let S : Finset (ZMod q) := Finset.univ.image (fun α : ColorState q n ↦ colorDot α μ)
  have hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
    rintro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨α, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨β, _, rfl⟩
    exact Finset.mem_image.mpr ⟨α + β, Finset.mem_univ _, colorDot_add_left α β μ⟩
  have hS_mul : ∀ x ∈ S, (S.card : ZMod q) * x = 0 := fun x hx ↦ by
    have hshift : S.image (· + x) = S := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩; exact hS_add z hz x hx)
      (by rw [Finset.card_image_of_injective S fun _ _ h ↦ add_right_cancel h])
    have hsum : ∑ y ∈ S, y = ∑ y ∈ S, (y + x) := by
      nth_rw 1 [← hshift, Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    linear_combination -hsum
  have hqdvd : q ∣ S.card := (ZMod.natCast_eq_zero_iff S.card q).mp <| hμ (S.card : ZMod q) <| by
    ext j
    have hj : μ j ∈ S := Finset.mem_image.mpr ⟨Pi.single j 1, Finset.mem_univ _, by simp⟩
    simpa [Pi.smul_apply, smul_eq_mul] using hS_mul (μ j) hj
  have hS_pos : 0 < S.card := Finset.card_pos.mpr
    ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [colorDot]⟩⟩
  have hS_le : S.card ≤ q := by simpa [ZMod.card] using Finset.card_le_univ S
  have hS_eq : S = Finset.univ := Finset.eq_univ_of_card S <| by
    rw [ZMod.card]; exact le_antisymm hS_le (Nat.le_of_dvd hS_pos hqdvd)
  have hfiber_eq : ∀ s : ZMod q,
      (Finset.univ.filter fun α : ColorState q n ↦ colorDot α μ = s).card =
        (Finset.univ.filter fun α : ColorState q n ↦ colorDot α μ = 0).card := fun s ↦ by
    rcases Finset.mem_image.mp (hS_eq ▸ Finset.mem_univ s) with ⟨α₀, _, hα₀⟩
    refine Finset.card_bij (fun α _ ↦ α - α₀)
      (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hadd : colorDot (α - α₀) μ + colorDot α₀ μ = 0 + colorDot α₀ μ := by
          rw [← colorDot_add_left, sub_add_cancel, (Finset.mem_filter.mp hα).2, zero_add, hα₀]
        exact add_right_cancel hadd⟩)
      (fun _ _ _ _ h ↦ sub_left_injective h)
      (fun β hβ ↦ ⟨β + α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [colorDot_add_left, (Finset.mem_filter.mp hβ).2, zero_add, hα₀]⟩, by simp⟩)
  have htotal :
      (∑ s : ZMod q, (Finset.univ.filter fun α : ColorState q n ↦ colorDot α μ = s).card) =
        q ^ n := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun α : ColorState q n ↦ colorDot α μ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  simp_rw [hfiber_eq, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at htotal
  rw [hfiber_eq r]
  by_cases hn : n = 0
  · subst hn
    have hq1 : q = 1 := by
      by_contra hne; have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hne
      exact one_ne_zero (hμ 1 (Subsingleton.elim _ _))
    subst hq1; simpa using htotal
  · rw [show q ^ n = q * q ^ (n - 1) from
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]] at htotal
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero (NeZero.ne q)) htotal

/-- When $q$ is prime, every non-zero interaction vector $\boldsymbol{\mu} \neq \boldsymbol{0}$
divides the state space into $q$ equal-sized fibers of $q^{n-1}$ states each. -/
theorem card_colorDot_fiber_of_prime {q n : ℕ} [Fact (Nat.Prime q)] {μ : InteractionVec q n}
    (hμ : μ ≠ 0) (r : ZMod q) :
    (Finset.univ.filter fun α : ColorState q n ↦ colorDot α μ = r).card = q ^ (n - 1) :=
  card_colorDot_fiber (fun _ hc ↦ (smul_eq_zero.mp hc).resolve_right hμ) r

/-- The Boltzmann weight $\exp(2\,\mathrm{Re}[g_{\boldsymbol{\mu}}\,z_q^r]) =
\exp(2\,\vec{g}_{\boldsymbol{\mu}}^* \cdot \vec{z}_q^r)$ at the $r$-th root of unity in a
single-interaction model. -/
noncomputable def singleOpRootWeight {q : ℕ} (g : ℂ) (r : ZMod q) : ℝ :=
  Real.exp (2 * (g * spinVar r).re)

/-- The single-operator root partition function
$Z_q(g_{\boldsymbol{\mu}}) = \sum_{r=0}^{q-1} \exp(2\,\vec{g}_{\boldsymbol{\mu}}^* \cdot
\vec{z}_q^r)$. -/
noncomputable def singleOpRootPartition (q : ℕ) [NeZero q] (g : ℂ) : ℝ :=
  ∑ r : ZMod q, singleOpRootWeight g r

/-- The probability $p_r = \frac{\exp(2\,\vec{g}_{\boldsymbol{\mu}}^* \cdot \vec{z}_q^r)}{Z_q}$ that
a single spin operator $\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$ takes the $q$-th root-of-unity
value $z_q^r$ (Appendix A.5). -/
noncomputable def singleOpRootProb {q : ℕ} [NeZero q] (g : ℂ) (r : ZMod q) : ℝ :=
  singleOpRootWeight g r / singleOpRootPartition q g

/-- The state probability $P(\boldsymbol{\alpha} \mid \{\boldsymbol{\mu}\}, g_{\boldsymbol{\mu}})$
of a $q$-state spin model with a single conjugate-pair interaction $(\boldsymbol{\mu},
-\boldsymbol{\mu})$. -/
noncomputable def singleInteractionStateProb {q n : ℕ} [NeZero q] (μ : InteractionVec q n) (g : ℂ)
    (α : ColorState q n) : ℝ :=
  Real.exp (2 * (g * spinOp μ α).re) /
    ∑ β : ColorState q n, Real.exp (2 * (g * spinOp μ β).re)

/-- The Shannon entropy $S[P] = -\sum_x P(x) \log P(x)$ of a discrete distribution on a finite
type. -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (P : ι → ℝ) : ℝ :=
  -∑ x : ι, P x * Real.log (P x)

theorem shannonEntropy_def {ι : Type*} [Fintype ι] (P : ι → ℝ) :
    shannonEntropy P = -∑ x : ι, P x * Real.log (P x) := by rfl

theorem singleOpRootPartition_pos {q : ℕ} [NeZero q] (g : ℂ) :
    0 < singleOpRootPartition q g := by
  unfold singleOpRootPartition
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem singleOpRootProb_pos {q : ℕ} [NeZero q] (g : ℂ) (r : ZMod q) :
    0 < singleOpRootProb g r :=
  div_pos (Real.exp_pos _) (singleOpRootPartition_pos g)

@[simp] theorem sum_singleOpRootProb {q : ℕ} [NeZero q] (g : ℂ) :
    (∑ r : ZMod q, singleOpRootProb g r) = 1 := by
  unfold singleOpRootProb; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (singleOpRootPartition_pos g))

/-- The total partition function of a single-interaction model factors as
$q^{n-1} Z_q(g_{\boldsymbol{\mu}})$. -/
theorem sum_singleInteractionWeight_eq {q n : ℕ} [NeZero q] {μ : InteractionVec q n}
    (hμ : ∀ c : ZMod q, c • μ = 0 → c = 0) (g : ℂ) :
    (∑ β : ColorState q n, Real.exp (2 * (g * spinOp μ β).re)) =
      (q : ℝ) ^ (n - 1) * singleOpRootPartition q g := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : ColorState q n ↦ colorDot β μ)
    (fun _ _ ↦ Finset.mem_univ _)]
  unfold singleOpRootPartition singleOpRootWeight; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst :
      (∑ β ∈ Finset.univ.filter (fun β : ColorState q n ↦ colorDot β μ = r),
        Real.exp (2 * (g * spinOp μ β).re)) =
        (∑ _β ∈ Finset.univ.filter (fun β : ColorState q n ↦ colorDot β μ = r),
          Real.exp (2 * (g * spinVar r).re)) := by
    refine Finset.sum_congr rfl fun β hβ ↦ ?_; rw [spinOp, (Finset.mem_filter.mp hβ).2]
  rw [hconst, Finset.sum_const, card_colorDot_fiber hμ r, nsmul_eq_mul, Nat.cast_pow]

/-- In a single-interaction model with $c\boldsymbol{\mu} \neq \boldsymbol{0}$ for all
non-zero $c \in \mathbb{Z}/q\mathbb{Z}$, every state $\boldsymbol{\alpha}$ with
$\boldsymbol{\alpha} \cdot \boldsymbol{\mu} = r$ has probability
$P(\boldsymbol{\alpha} \mid \{\boldsymbol{\mu}\}, g_{\boldsymbol{\mu}}) = p_r / q^{n-1}$
(Appendix A.5). -/
theorem singleInteractionStateProb_eq {q n : ℕ} [NeZero q] {μ : InteractionVec q n}
    (hμ : ∀ c : ZMod q, c • μ = 0 → c = 0) (g : ℂ) (α : ColorState q n) :
    singleInteractionStateProb μ g α =
      singleOpRootProb g (colorDot α μ) / (q : ℝ) ^ (n - 1) := by
  unfold singleInteractionStateProb singleOpRootProb singleOpRootWeight
  rw [sum_singleInteractionWeight_eq hμ g, spinOp, div_div, mul_comm ((q : ℝ) ^ (n - 1))]

/-- The induced probability that the operator $\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$ takes
the value $z_q^r$ under the single-interaction model is $p_r$ (Appendix A.5). -/
theorem sum_singleInteractionStateProb_fiber {q n : ℕ} [NeZero q] {μ : InteractionVec q n}
    (hμ : ∀ c : ZMod q, c • μ = 0 → c = 0) (g : ℂ) (r : ZMod q) :
    (∑ α ∈ Finset.univ.filter (fun α : ColorState q n ↦ colorDot α μ = r),
      singleInteractionStateProb μ g α) = singleOpRootProb g r := by
  have hconst :
      (∑ α ∈ Finset.univ.filter (fun α : ColorState q n ↦ colorDot α μ = r),
        singleInteractionStateProb μ g α) =
        ∑ _α ∈ Finset.univ.filter (fun α : ColorState q n ↦ colorDot α μ = r),
          (singleOpRootProb g r / (q : ℝ) ^ (n - 1)) := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [singleInteractionStateProb_eq hμ g α, (Finset.mem_filter.mp hα).2]
  rw [hconst, Finset.sum_const, card_colorDot_fiber hμ r, nsmul_eq_mul, Nat.cast_pow]
  have hq : (q : ℝ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero (n - 1) (Nat.cast_ne_zero.mpr (NeZero.ne q))
  exact mul_div_cancel₀ (singleOpRootProb g r) hq

/-- Entropy decomposition for a single-interaction $q$-state spin model:
$S[P(\boldsymbol{\alpha} \mid \{\boldsymbol{\mu}\}, g_{\boldsymbol{\mu}})] =
(n - 1)\log q + S[\phi^{\boldsymbol{\mu}}]$, corresponding to $(n - 1)$ purely random $q$-state
variables plus the entropy of the operator $\phi^{\boldsymbol{\mu}}$ (Section 2.4.3 and
Appendix A.5). -/
theorem singleInteraction_shannonEntropy_eq {q n : ℕ} [NeZero q] {μ : InteractionVec q n}
    (hμ : ∀ c : ZMod q, c • μ = 0 → c = 0) (g : ℂ) :
    shannonEntropy (singleInteractionStateProb μ g) =
      ((n : ℝ) - 1) * Real.log (q : ℝ) + shannonEntropy (singleOpRootProb (q := q) g) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq_pow_ne : (q : ℝ) ^ (n - 1) ≠ 0 := ne_of_gt (pow_pos hq_pos (n - 1))
  have hlog_sub : ((n - 1 : ℕ) : ℝ) * Real.log (q : ℝ) = ((n : ℝ) - 1) * Real.log (q : ℝ) := by
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq1
      have hμ0 : μ ≠ 0 := fun h0 ↦ one_ne_zero (hμ 1 (by rw [h0, smul_zero]))
      have hn : 1 ≤ n := by
        by_contra hlt
        have hn0 : n = 0 := by omega
        subst hn0
        exact hμ0 (Subsingleton.elim _ _)
      rw [Nat.cast_sub hn, Nat.cast_one]
  unfold shannonEntropy
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α : ColorState q n ↦ colorDot α μ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber :
      (∑ r : ZMod q,
        ∑ α ∈ Finset.univ.filter (fun α : ColorState q n ↦ colorDot α μ = r),
          singleInteractionStateProb μ g α * Real.log (singleInteractionStateProb μ g α)) =
        ∑ r : ZMod q,
          (singleOpRootProb g r * Real.log (singleOpRootProb g r) -
            singleOpRootProb g r * (((n : ℝ) - 1) * Real.log (q : ℝ))) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst :
        (∑ α ∈ Finset.univ.filter (fun α : ColorState q n ↦ colorDot α μ = r),
          singleInteractionStateProb μ g α * Real.log (singleInteractionStateProb μ g α)) =
          ∑ _α ∈ Finset.univ.filter (fun α : ColorState q n ↦ colorDot α μ = r),
            ((singleOpRootProb g r / (q : ℝ) ^ (n - 1)) *
              Real.log (singleOpRootProb g r / (q : ℝ) ^ (n - 1))) := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [singleInteractionStateProb_eq hμ g α, (Finset.mem_filter.mp hα).2]
    rw [hconst, Finset.sum_const, card_colorDot_fiber hμ r, nsmul_eq_mul,
      Nat.cast_pow, ← mul_assoc, mul_div_cancel₀ _ hq_pow_ne,
      Real.log_div (ne_of_gt (singleOpRootProb_pos g r)) hq_pow_ne, Real.log_pow,
      hlog_sub, mul_sub]
  rw [hfiber, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_singleOpRootProb, one_mul]; ring

/-- Rotating the parameter $g_{\boldsymbol{\mu}}$ by a $q$-th root of unity $z_q^{-s}$ cyclicly
permutes the root probabilities $p_r \mapsto p_{r-s}$ and leaves the single-operator Shannon
entropy invariant (Section 2.4.3). -/
theorem shannonEntropy_singleOpRootProb_rotate {q : ℕ} [NeZero q] (g : ℂ) (s : ZMod q) :
    shannonEntropy (singleOpRootProb (q := q) (g * spinVar (-s))) =
      shannonEntropy (singleOpRootProb (q := q) g) := by
  have hweight : ∀ r : ZMod q, singleOpRootWeight (g * spinVar (-s)) r =
      singleOpRootWeight g (r - s) := by
    intro r; unfold singleOpRootWeight; rw [mul_assoc, ← spinVar_add, neg_add_eq_sub]
  have hpart : singleOpRootPartition q (g * spinVar (-s)) = singleOpRootPartition q g := by
    unfold singleOpRootPartition; simp_rw [hweight]
    exact Equiv.sum_comp (Equiv.subRight s) fun r ↦ singleOpRootWeight g r
  have hprob : ∀ r : ZMod q, singleOpRootProb (g * spinVar (-s)) r =
      singleOpRootProb g (r - s) := by
    intro r; unfold singleOpRootProb; rw [hweight, hpart]
  unfold shannonEntropy; simp_rw [hprob]; congr 1
  exact Equiv.sum_comp (Equiv.subRight s) fun r ↦
    singleOpRootProb g r * Real.log (singleOpRootProb g r)

end Papers.arxiv_2606_03429
