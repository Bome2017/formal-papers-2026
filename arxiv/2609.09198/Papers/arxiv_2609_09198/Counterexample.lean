module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import Papers.arxiv_2609_09198.ReflexiveHull
public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Lie Algebra Counterexample for Local Antiderivations

Formalization of the counterexample in the Remark of Section 2.2 (compiled Remark 2.9, unlabeled
`\begin{rem}`, L262–322; full remark L226–322) of Zeyu Hao and Liangyun Chen,
*Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J. Math., 2026):
a four-dimensional complex Lie algebra $L$ whose local antiderivations
$\mathrm{LocDer}_{-1}(L) = \mathrm{Ref}_a(\mathrm{Der}_{-1}(L))$ do not form a Lie triple
system under $[[D_1, D_2], D_3]$. Also includes non-vacuity witnesses showing that
`CounterexampleLie` satisfies the joint hypotheses of Sections 2.1 and 2.3.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_09198.CounterexampleLie`, `Papers.arxiv_2609_09198.counterexampleBasis`
- `Papers.arxiv_2609_09198.mem_antiDer_counterexampleLie_iff`,
  `Papers.arxiv_2609_09198.mem_locAntiDer_counterexampleLie_iff`
- `Papers.arxiv_2609_09198.matrixUnit_01_mem_locAntiDer`,
  `Papers.arxiv_2609_09198.matrixUnit_11_mem_locAntiDer`,
  `Papers.arxiv_2609_09198.matrixUnit_10_mem_locAntiDer`
- `Papers.arxiv_2609_09198.lieTriple_matrixUnits_eq`,
  `Papers.arxiv_2609_09198.exists_not_lieTriple_mem_locAntiDer`,
  `Papers.arxiv_2609_09198.exists_not_lieTriple_mem_locAntiDer_commutatorRing`
- `Papers.arxiv_2609_09198.counterexampleLie_nonabelian`,
  `Papers.arxiv_2609_09198.counterexampleLie_normalizer_witness`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Remark 2.9 (unlabeled `\begin{rem}`, Section 2.2, L262–322) — `CounterexampleLie`,
    `mem_antiDer_counterexampleLie_iff`, `mem_locAntiDer_counterexampleLie_iff`,
    `matrixUnit_01_mem_locAntiDer`, `matrixUnit_11_mem_locAntiDer`,
    `matrixUnit_10_mem_locAntiDer`, `lieTriple_matrixUnits_eq`,
    `exists_not_lieTriple_mem_locAntiDer`,
    `exists_not_lieTriple_mem_locAntiDer_commutatorRing`
  - Non-vacuity witnesses (Sections 2.1 and 2.3) — `counterexampleLie_nonabelian`,
    `counterexampleLie_normalizer_witness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Four-dimensional Lie algebra counterexample for local antiderivations -/

section Counterexample

/-- The four-dimensional complex Lie algebra with basis $e_0, e_1, e_2, e_3$ and nonzero
brackets $[e_3, e_0] = e_0$, $[e_3, e_1] = -e_1$, $[e_3, e_2] = e_2$. -/
@[ext]
structure CounterexampleLie : Type where
  /-- Coordinate representation in $\mathbb{C}^4$. -/
  toFun : Fin 4 → ℂ

/-- Additive commutative group structure on `CounterexampleLie`. -/
instance CounterexampleLie.instAddCommGroup : AddCommGroup CounterexampleLie where
  add x y := ⟨x.toFun + y.toFun⟩
  add_assoc _ _ _ := CounterexampleLie.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := CounterexampleLie.ext (zero_add _)
  add_zero _ := CounterexampleLie.ext (add_zero _)
  nsmul n x := ⟨n • x.toFun⟩
  nsmul_zero _ := CounterexampleLie.ext (zero_smul _ _)
  nsmul_succ n x := CounterexampleLie.ext (succ_nsmul x.toFun n)
  neg x := ⟨-x.toFun⟩
  zsmul n x := ⟨n • x.toFun⟩
  zsmul_zero' _ := CounterexampleLie.ext (zero_smul _ _)
  zsmul_succ' n x := CounterexampleLie.ext (by
    change ((n : ℤ) + 1) • x.toFun = (n : ℤ) • x.toFun + x.toFun
    rw [add_smul, one_smul])
  zsmul_neg' n x := CounterexampleLie.ext (by
    change Int.negSucc n • x.toFun = -(((n + 1 : ℕ) : ℤ) • x.toFun)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  neg_add_cancel _ := CounterexampleLie.ext (neg_add_cancel _)
  add_comm _ _ := CounterexampleLie.ext (add_comm _ _)

/-- Complex vector space structure on `CounterexampleLie`. -/
instance CounterexampleLie.instModule : Module ℂ CounterexampleLie where
  smul c x := ⟨c • x.toFun⟩
  one_smul _ := CounterexampleLie.ext (one_smul _ _)
  mul_smul _ _ _ := CounterexampleLie.ext (mul_smul _ _ _)
  smul_zero _ := CounterexampleLie.ext (smul_zero _)
  smul_add _ _ _ := CounterexampleLie.ext (smul_add _ _ _)
  add_smul _ _ _ := CounterexampleLie.ext (add_smul _ _ _)
  zero_smul _ := CounterexampleLie.ext (zero_smul _ _)

@[simp] theorem CounterexampleLie.toFun_zero : (0 : CounterexampleLie).toFun = 0 := rfl
@[simp] theorem CounterexampleLie.toFun_add (x y : CounterexampleLie) :
    (x + y).toFun = x.toFun + y.toFun := rfl
@[simp] theorem CounterexampleLie.toFun_neg (x : CounterexampleLie) :
    (-x).toFun = -x.toFun := rfl
@[simp] theorem CounterexampleLie.toFun_sub (x y : CounterexampleLie) :
    (x - y).toFun = x.toFun - y.toFun := by
  change (x + -y).toFun = x.toFun - y.toFun
  simp [sub_eq_add_neg]
@[simp] theorem CounterexampleLie.toFun_smul (c : ℂ) (x : CounterexampleLie) :
    (c • x).toFun = c • x.toFun := rfl

/-- Lie bracket on `CounterexampleLie` determined by $[e_3, e_0] = e_0$, $[e_3, e_1] = -e_1$,
$[e_3, e_2] = e_2$. -/
instance CounterexampleLie.instBracket : Bracket CounterexampleLie CounterexampleLie where
  bracket x y :=
    ⟨fun i ↦ match i with
      | 0 => x.toFun 3 * y.toFun 0 - y.toFun 3 * x.toFun 0
      | 1 => -(x.toFun 3 * y.toFun 1 - y.toFun 3 * x.toFun 1)
      | 2 => x.toFun 3 * y.toFun 2 - y.toFun 3 * x.toFun 2
      | 3 => 0⟩

@[simp] theorem CounterexampleLie.bracket_toFun_zero (x y : CounterexampleLie) :
    ⁅x, y⁆.toFun 0 = x.toFun 3 * y.toFun 0 - y.toFun 3 * x.toFun 0 := rfl
@[simp] theorem CounterexampleLie.bracket_toFun_one (x y : CounterexampleLie) :
    ⁅x, y⁆.toFun 1 = -(x.toFun 3 * y.toFun 1 - y.toFun 3 * x.toFun 1) := rfl
@[simp] theorem CounterexampleLie.bracket_toFun_two (x y : CounterexampleLie) :
    ⁅x, y⁆.toFun 2 = x.toFun 3 * y.toFun 2 - y.toFun 3 * x.toFun 2 := rfl
@[simp] theorem CounterexampleLie.bracket_toFun_three (x y : CounterexampleLie) :
    ⁅x, y⁆.toFun 3 = 0 := rfl

/-- Lie ring structure on `CounterexampleLie`. -/
instance CounterexampleLie.instLieRing : LieRing CounterexampleLie where
  add_lie x y z := by
    ext i
    fin_cases i <;> simp <;> ring
  lie_add x y z := by
    ext i
    fin_cases i <;> simp <;> ring
  lie_self x := by
    ext i
    fin_cases i <;> simp
  leibniz_lie x y z := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Complex Lie algebra structure on `CounterexampleLie`. -/
instance CounterexampleLie.instLieAlgebra : LieAlgebra ℂ CounterexampleLie where
  lie_smul c x y := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Coordinate linear equivalence `CounterexampleLie ≃ₗ[ℂ] (Fin 4 → ℂ)`. -/
def counterexampleLieEquiv : CounterexampleLie ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := x.toFun
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `CounterexampleLie` is finite-dimensional over `ℂ`. -/
instance CounterexampleLie.instFiniteDimensional : FiniteDimensional ℂ CounterexampleLie :=
  LinearEquiv.finiteDimensional counterexampleLieEquiv.symm

/-- Standard basis $\{e_0, e_1, e_2, e_3\}$ of `CounterexampleLie`. -/
noncomputable def counterexampleBasis : Module.Basis (Fin 4) ℂ CounterexampleLie :=
  Module.Basis.ofEquivFun counterexampleLieEquiv

@[simp]
theorem counterexampleBasis_toFun (i j : Fin 4) :
    (counterexampleBasis i).toFun j = if j = i then 1 else 0 := by
  have h : counterexampleBasis.repr (counterexampleBasis i) j =
      (counterexampleBasis i).toFun j := by
    rw [counterexampleBasis, Module.Basis.ofEquivFun_repr_apply]
    rfl
  rw [← h, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Ne.symm hji]

/-- Basis bracket $[e_3, e_0] = e_0$. -/
theorem counterexampleBasis_bracket_three_zero :
    ⁅counterexampleBasis 3, counterexampleBasis 0⁆ = counterexampleBasis 0 := by
  ext i
  fin_cases i <;> simp

/-- Basis bracket $[e_3, e_1] = -e_1$. -/
theorem counterexampleBasis_bracket_three_one :
    ⁅counterexampleBasis 3, counterexampleBasis 1⁆ = -counterexampleBasis 1 := by
  ext i
  fin_cases i <;> simp

/-- Basis bracket $[e_3, e_2] = e_2$. -/
theorem counterexampleBasis_bracket_three_two :
    ⁅counterexampleBasis 3, counterexampleBasis 2⁆ = counterexampleBasis 2 := by
  ext i
  fin_cases i <;> simp

/-- Matrix representation of an endomorphism of `CounterexampleLie` in the standard basis. -/
noncomputable def counterexampleMatrix (f : Module.End ℂ CounterexampleLie) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix counterexampleBasis counterexampleBasis f

/-- Endomorphism of `CounterexampleLie` associated with a $4 \times 4$ complex matrix. -/
noncomputable def counterexampleOfMatrix (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Module.End ℂ CounterexampleLie :=
  (LinearMap.toMatrix counterexampleBasis counterexampleBasis).symm M

@[simp]
theorem counterexampleMatrix_ofMatrix (M : Matrix (Fin 4) (Fin 4) ℂ) :
    counterexampleMatrix (counterexampleOfMatrix M) = M :=
  (LinearMap.toMatrix counterexampleBasis counterexampleBasis).apply_symm_apply M

@[simp]
theorem counterexampleMatrix_apply (f : Module.End ℂ CounterexampleLie) (i j : Fin 4) :
    counterexampleMatrix f i j = (f (counterexampleBasis j)).toFun i := by
  rw [counterexampleMatrix, LinearMap.toMatrix_apply, counterexampleBasis,
    Module.Basis.ofEquivFun_repr_apply]
  rfl

theorem counterexampleEnd_apply_toFun (f : Module.End ℂ CounterexampleLie)
    (x : CounterexampleLie) (i : Fin 4) :
    (f x).toFun i = ∑ j : Fin 4, counterexampleMatrix f i j * x.toFun j := by
  have hx : x = ∑ j : Fin 4, x.toFun j • counterexampleBasis j := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_four]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul]
  have hsum : ∀ (g : Fin 4 → CounterexampleLie),
      (∑ j : Fin 4, g j).toFun i = ∑ j : Fin 4, (g j).toFun i := fun g ↦ by
    simp [Fin.sum_univ_four]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [counterexampleMatrix_apply, mul_comm]

theorem counterexampleOfMatrix_apply_toFun (M : Matrix (Fin 4) (Fin 4) ℂ)
    (x : CounterexampleLie) (i : Fin 4) :
    (counterexampleOfMatrix M x).toFun i = ∑ j : Fin 4, M i j * x.toFun j := by
  rw [counterexampleEnd_apply_toFun, counterexampleMatrix_ofMatrix]

/-- Matrix characterization of the space of antiderivations $\mathrm{Der}_{-1}(L)$ of the
four-dimensional counterexample Lie algebra `CounterexampleLie`. -/
theorem mem_antiDer_counterexampleLie_iff (D : Module.End ℂ CounterexampleLie) :
    D ∈ LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1) ↔
      let M := counterexampleMatrix D
      M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 ∧ M 3 3 = -2 * M 0 0 ∧
      M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 := by
  rw [LieAlgebra.mem_deltaDerivationSubmodule_iff, LieAlgebra.isDeltaDerivation_iff]
  constructor
  · intro hD
    have h01 := hD (counterexampleBasis 0) (counterexampleBasis 1)
    have h02 := hD (counterexampleBasis 0) (counterexampleBasis 2)
    have h30 := hD (counterexampleBasis 3) (counterexampleBasis 0)
    have h31 := hD (counterexampleBasis 3) (counterexampleBasis 1)
    have h32 := hD (counterexampleBasis 3) (counterexampleBasis 2)
    have h01_0 : (D ⁅counterexampleBasis 0, counterexampleBasis 1⁆).toFun 0 =
        ((-1 : ℂ) • (⁅D (counterexampleBasis 0), counterexampleBasis 1⁆ +
          ⁅counterexampleBasis 0, D (counterexampleBasis 1)⁆)).toFun 0 := congrArg (·.toFun 0) h01
    have h01_1 : (D ⁅counterexampleBasis 0, counterexampleBasis 1⁆).toFun 1 =
        ((-1 : ℂ) • (⁅D (counterexampleBasis 0), counterexampleBasis 1⁆ +
          ⁅counterexampleBasis 0, D (counterexampleBasis 1)⁆)).toFun 1 := congrArg (·.toFun 1) h01
    have h02_0 : (D ⁅counterexampleBasis 0, counterexampleBasis 2⁆).toFun 0 =
        ((-1 : ℂ) • (⁅D (counterexampleBasis 0), counterexampleBasis 2⁆ +
          ⁅counterexampleBasis 0, D (counterexampleBasis 2)⁆)).toFun 0 := congrArg (·.toFun 0) h02
    have h30_0 : (D ⁅counterexampleBasis 3, counterexampleBasis 0⁆).toFun 0 =
        ((-1 : ℂ) • (⁅D (counterexampleBasis 3), counterexampleBasis 0⁆ +
          ⁅counterexampleBasis 3, D (counterexampleBasis 0)⁆)).toFun 0 := congrArg (·.toFun 0) h30
    have h30_2 : (D ⁅counterexampleBasis 3, counterexampleBasis 0⁆).toFun 2 =
        ((-1 : ℂ) • (⁅D (counterexampleBasis 3), counterexampleBasis 0⁆ +
          ⁅counterexampleBasis 3, D (counterexampleBasis 0)⁆)).toFun 2 := congrArg (·.toFun 2) h30
    have h31_1 : (D ⁅counterexampleBasis 3, counterexampleBasis 1⁆).toFun 1 =
        ((-1 : ℂ) • (⁅D (counterexampleBasis 3), counterexampleBasis 1⁆ +
          ⁅counterexampleBasis 3, D (counterexampleBasis 1)⁆)).toFun 1 := congrArg (·.toFun 1) h31
    have h32_0 : (D ⁅counterexampleBasis 3, counterexampleBasis 2⁆).toFun 0 =
        ((-1 : ℂ) • (⁅D (counterexampleBasis 3), counterexampleBasis 2⁆ +
          ⁅counterexampleBasis 3, D (counterexampleBasis 2)⁆)).toFun 0 := congrArg (·.toFun 0) h32
    have h32_2 : (D ⁅counterexampleBasis 3, counterexampleBasis 2⁆).toFun 2 =
        ((-1 : ℂ) • (⁅D (counterexampleBasis 3), counterexampleBasis 2⁆ +
          ⁅counterexampleBasis 3, D (counterexampleBasis 2)⁆)).toFun 2 := congrArg (·.toFun 2) h32
    have hz01 : ⁅counterexampleBasis 0, counterexampleBasis 1⁆ = 0 := by
      ext i; fin_cases i <;> simp
    have hz02 : ⁅counterexampleBasis 0, counterexampleBasis 2⁆ = 0 := by
      ext i; fin_cases i <;> simp
    rw [hz01, map_zero] at h01_0 h01_1
    rw [hz02, map_zero] at h02_0
    rw [counterexampleBasis_bracket_three_zero] at h30_0 h30_2
    rw [counterexampleBasis_bracket_three_one, map_neg] at h31_1
    rw [counterexampleBasis_bracket_three_two] at h32_0 h32_2
    simp only [CounterexampleLie.toFun_zero, CounterexampleLie.toFun_smul,
      CounterexampleLie.toFun_add, CounterexampleLie.toFun_neg, Pi.zero_apply, Pi.smul_apply,
      Pi.add_apply, Pi.neg_apply, smul_eq_mul, CounterexampleLie.bracket_toFun_zero,
      CounterexampleLie.bracket_toFun_one, CounterexampleLie.bracket_toFun_two,
      counterexampleBasis_toFun, ← counterexampleMatrix_apply]
      at h01_0 h01_1 h02_0 h30_0 h30_2 h31_1 h32_0 h32_2
    norm_num at h01_0 h01_1 h02_0 h30_0 h30_2 h31_1 h32_0 h32_2
    simp only [counterexampleMatrix_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -(h30_0 + h31_1) / 2
    · linear_combination (h32_2 - h30_0) / 2
    · linear_combination h30_0
    · linear_combination h32_0 / 2
    · linear_combination h30_2 / 2
    · linear_combination -h01_1
    · linear_combination -h01_0
    · linear_combination -h02_0
  · rintro ⟨h11, h22, h33, h02, h20, h30, h31, h32⟩ x y
    ext i
    simp only [counterexampleEnd_apply_toFun, Fin.sum_univ_four, CounterexampleLie.toFun_smul,
      CounterexampleLie.toFun_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    match i with
    | 0 =>
      simp only [CounterexampleLie.bracket_toFun_zero, CounterexampleLie.bracket_toFun_one,
        CounterexampleLie.bracket_toFun_two, CounterexampleLie.bracket_toFun_three,
        counterexampleEnd_apply_toFun, Fin.sum_univ_four, h33, h02, h30, h31, h32]; ring
    | 1 =>
      simp only [CounterexampleLie.bracket_toFun_zero, CounterexampleLie.bracket_toFun_one,
        CounterexampleLie.bracket_toFun_two, CounterexampleLie.bracket_toFun_three,
        counterexampleEnd_apply_toFun, Fin.sum_univ_four, h11, h33, h30, h31, h32]; ring
    | 2 =>
      simp only [CounterexampleLie.bracket_toFun_zero, CounterexampleLie.bracket_toFun_one,
        CounterexampleLie.bracket_toFun_two, CounterexampleLie.bracket_toFun_three,
        counterexampleEnd_apply_toFun, Fin.sum_univ_four, h22, h33, h20, h30, h31, h32]; ring
    | 3 =>
      simp only [CounterexampleLie.bracket_toFun_zero, CounterexampleLie.bracket_toFun_one,
        CounterexampleLie.bracket_toFun_two, CounterexampleLie.bracket_toFun_three,
        h30, h31, h32]; ring

private def mkAntiDerMatrix (t a b c d p q r : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => t | 0, 1 => a | 0, 2 => 0 | 0, 3 => p
    | 1, 0 => b | 1, 1 => t | 1, 2 => c | 1, 3 => q
    | 2, 0 => 0 | 2, 1 => d | 2, 2 => t | 2, 3 => r
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => -2 * t

private theorem ofMatrix_mkAntiDerMatrix_mem (t a b c d p q r : ℂ) :
    counterexampleOfMatrix (mkAntiDerMatrix t a b c d p q r) ∈
      LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1) := by
  rw [mem_antiDer_counterexampleLie_iff, counterexampleMatrix_ofMatrix]
  simp [mkAntiDerMatrix]

/-- Matrix characterization of the space of local antiderivations $\mathrm{LocDer}_{-1}(L)$ of
the four-dimensional counterexample Lie algebra `CounterexampleLie`. -/
theorem mem_locAntiDer_counterexampleLie_iff (f : Module.End ℂ CounterexampleLie) :
    f ∈ reflexiveHullSubmodule
        (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) ↔
      let M := counterexampleMatrix f
      M 0 0 = M 2 2 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 := by
  rw [mem_reflexiveHullSubmodule_iff]
  constructor
  · intro hf
    obtain ⟨D0, hD0, hf0⟩ := hf (counterexampleBasis 0)
    obtain ⟨D1, hD1, hf1⟩ := hf (counterexampleBasis 1)
    obtain ⟨D2, hD2, hf2⟩ := hf (counterexampleBasis 2)
    obtain ⟨D02, hD02, hf02⟩ := hf (counterexampleBasis 0 + counterexampleBasis 2)
    rw [mem_antiDer_counterexampleLie_iff] at hD0 hD1 hD2 hD02
    have hm20 : counterexampleMatrix f 2 0 = 0 := by
      rw [counterexampleMatrix_apply, hf0, ← counterexampleMatrix_apply]
      exact hD0.2.2.2.2.1
    have hm30 : counterexampleMatrix f 3 0 = 0 := by
      rw [counterexampleMatrix_apply, hf0, ← counterexampleMatrix_apply]
      exact hD0.2.2.2.2.2.1
    have hm31 : counterexampleMatrix f 3 1 = 0 := by
      rw [counterexampleMatrix_apply, hf1, ← counterexampleMatrix_apply]
      exact hD1.2.2.2.2.2.2.1
    have hm02 : counterexampleMatrix f 0 2 = 0 := by
      rw [counterexampleMatrix_apply, hf2, ← counterexampleMatrix_apply]
      exact hD2.2.2.2.1
    have hm32 : counterexampleMatrix f 3 2 = 0 := by
      rw [counterexampleMatrix_apply, hf2, ← counterexampleMatrix_apply]
      exact hD2.2.2.2.2.2.2.2
    have hc0 : (f (counterexampleBasis 0 + counterexampleBasis 2)).toFun 0 =
        (D02 (counterexampleBasis 0 + counterexampleBasis 2)).toFun 0 := congrArg (·.toFun 0) hf02
    have hc2 : (f (counterexampleBasis 0 + counterexampleBasis 2)).toFun 2 =
        (D02 (counterexampleBasis 0 + counterexampleBasis 2)).toFun 2 := congrArg (·.toFun 2) hf02
    rw [map_add, map_add, CounterexampleLie.toFun_add, CounterexampleLie.toFun_add, Pi.add_apply,
      Pi.add_apply, ← counterexampleMatrix_apply, ← counterexampleMatrix_apply,
      ← counterexampleMatrix_apply, ← counterexampleMatrix_apply] at hc0 hc2
    rw [hm02, hD02.2.2.2.1, add_zero, add_zero] at hc0
    rw [hm20, hD02.2.2.2.2.1, zero_add, zero_add, hD02.2.1] at hc2
    exact ⟨hc0.trans hc2.symm, hm02, hm20, hm30, hm31, hm32⟩
  · rintro ⟨h0022, h02, h20, h30, h31, h32⟩ x
    let M := counterexampleMatrix f
    by_cases hx3 : x.toFun 3 ≠ 0
    · let t : ℂ := -M 3 3 / 2
      let p : ℂ := ((f x).toFun 0 - t * x.toFun 0) / x.toFun 3
      let q : ℂ := ((f x).toFun 1 - t * x.toFun 1) / x.toFun 3
      let r : ℂ := ((f x).toFun 2 - t * x.toFun 2) / x.toFun 3
      refine ⟨counterexampleOfMatrix (mkAntiDerMatrix t 0 0 0 0 p q r),
        ofMatrix_mkAntiDerMatrix_mem t 0 0 0 0 p q r, ?_⟩
      ext i
      rw [counterexampleOfMatrix_apply_toFun, Fin.sum_univ_four]
      match i with
      | 0 => simp only [mkAntiDerMatrix, Matrix.of_apply, p]; field_simp [hx3]; ring
      | 1 => simp only [mkAntiDerMatrix, Matrix.of_apply, q]; field_simp [hx3]; ring
      | 2 => simp only [mkAntiDerMatrix, Matrix.of_apply, r]; field_simp [hx3]; ring
      | 3 =>
        rw [counterexampleEnd_apply_toFun, Fin.sum_univ_four]
        simp only [mkAntiDerMatrix, Matrix.of_apply, t, M]; rw [h30, h31, h32]; ring
    · push Not at hx3
      by_cases hx1 : x.toFun 1 ≠ 0
      · let a : ℂ := ((M 0 0 - M 1 1) * x.toFun 0 + M 0 1 * x.toFun 1) / x.toFun 1
        let d : ℂ := ((M 2 2 - M 1 1) * x.toFun 2 + M 2 1 * x.toFun 1) / x.toFun 1
        refine ⟨counterexampleOfMatrix (mkAntiDerMatrix (M 1 1) a (M 1 0) (M 1 2) d 0 0 0),
          ofMatrix_mkAntiDerMatrix_mem (M 1 1) a (M 1 0) (M 1 2) d 0 0 0, ?_⟩
        ext i
        rw [counterexampleEnd_apply_toFun, counterexampleOfMatrix_apply_toFun, Fin.sum_univ_four,
          Fin.sum_univ_four]
        match i with
        | 0 =>
          simp only [mkAntiDerMatrix, Matrix.of_apply, hx3, a, M]; rw [h02]; field_simp [hx1]
          ring
        | 1 => simp only [mkAntiDerMatrix, Matrix.of_apply, hx3, M]; ring
        | 2 =>
          simp only [mkAntiDerMatrix, Matrix.of_apply, hx3, d, M]; rw [h20]; field_simp [hx1]
          ring
        | 3 => simp only [mkAntiDerMatrix, Matrix.of_apply, hx3, M]; rw [h30, h31, h32]; ring
      · push Not at hx1
        refine ⟨counterexampleOfMatrix (mkAntiDerMatrix (M 0 0) 0 (M 1 0) (M 1 2) 0 0 0 0),
          ofMatrix_mkAntiDerMatrix_mem (M 0 0) 0 (M 1 0) (M 1 2) 0 0 0 0, ?_⟩
        ext i
        rw [counterexampleEnd_apply_toFun, counterexampleOfMatrix_apply_toFun, Fin.sum_univ_four,
          Fin.sum_univ_four]
        match i with
        | 0 => simp only [mkAntiDerMatrix, Matrix.of_apply, hx1, hx3, M]; rw [h02]; ring
        | 1 => simp only [mkAntiDerMatrix, Matrix.of_apply, hx1, hx3, M]; ring
        | 2 => simp only [mkAntiDerMatrix, Matrix.of_apply, hx1, hx3, M]; rw [h20, h0022]; ring
        | 3 => simp only [mkAntiDerMatrix, Matrix.of_apply, hx1, hx3, M]; rw [h30, h31, h32]; ring

/-- Standard matrix unit $E_{ij}$ on `CounterexampleLie` satisfying $E_{ij}(e_j) = e_i$. -/
noncomputable def counterexampleMatrixUnit (i j : Fin 4) : Module.End ℂ CounterexampleLie :=
  counterexampleOfMatrix (Matrix.single i j (1 : ℂ))

theorem counterexampleMatrix_unit (i j : Fin 4) :
    counterexampleMatrix (counterexampleMatrixUnit i j) = Matrix.single i j (1 : ℂ) :=
  counterexampleMatrix_ofMatrix _

/-- The matrix unit $E_{01}$ (corresponding to $E_{12}$ in 1-based indexing) is a local
antiderivation of `CounterexampleLie`. -/
theorem matrixUnit_01_mem_locAntiDer :
    counterexampleMatrixUnit 0 1 ∈
      reflexiveHullSubmodule (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) := by
  rw [mem_locAntiDer_counterexampleLie_iff, counterexampleMatrix_unit]
  simp [Matrix.single]

/-- The matrix unit $E_{11}$ (corresponding to $E_{22}$ in 1-based indexing) is a local
antiderivation of `CounterexampleLie`. -/
theorem matrixUnit_11_mem_locAntiDer :
    counterexampleMatrixUnit 1 1 ∈
      reflexiveHullSubmodule (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) := by
  rw [mem_locAntiDer_counterexampleLie_iff, counterexampleMatrix_unit]
  simp [Matrix.single]

/-- The matrix unit $E_{10}$ (corresponding to $E_{21}$ in 1-based indexing) is a local
antiderivation of `CounterexampleLie`. -/
theorem matrixUnit_10_mem_locAntiDer :
    counterexampleMatrixUnit 1 0 ∈
      reflexiveHullSubmodule (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) := by
  rw [mem_locAntiDer_counterexampleLie_iff, counterexampleMatrix_unit]
  simp [Matrix.single]

/-- Explicit Lie triple product computation:
$[[E_{01}, E_{11}], E_{10}] = E_{00} - E_{11}$. -/
theorem lieTriple_matrixUnits_eq :
    ⁅⁅counterexampleMatrixUnit 0 1, counterexampleMatrixUnit 1 1⁆,
      counterexampleMatrixUnit 1 0⁆ =
      counterexampleMatrixUnit 0 0 - counterexampleMatrixUnit 1 1 := by
  apply (LinearMap.toMatrix counterexampleBasis counterexampleBasis).injective
  have hsub : ∀ a b : Module.End ℂ CounterexampleLie,
      LinearMap.toMatrix counterexampleBasis counterexampleBasis (a - b) =
        LinearMap.toMatrix counterexampleBasis counterexampleBasis a -
          LinearMap.toMatrix counterexampleBasis counterexampleBasis b := fun a b ↦
    map_sub (LinearMap.toMatrix counterexampleBasis counterexampleBasis).toLinearMap a b
  have hmul : ∀ a b : Module.End ℂ CounterexampleLie,
      LinearMap.toMatrix counterexampleBasis counterexampleBasis (a * b) =
        LinearMap.toMatrix counterexampleBasis counterexampleBasis a *
          LinearMap.toMatrix counterexampleBasis counterexampleBasis b := fun a b ↦
    LinearMap.toMatrix_mul counterexampleBasis a b
  have hlie : ∀ a b : Module.End ℂ CounterexampleLie,
      LinearMap.toMatrix counterexampleBasis counterexampleBasis ⁅a, b⁆ =
        LinearMap.toMatrix counterexampleBasis counterexampleBasis a *
          LinearMap.toMatrix counterexampleBasis counterexampleBasis b -
        LinearMap.toMatrix counterexampleBasis counterexampleBasis b *
          LinearMap.toMatrix counterexampleBasis counterexampleBasis a := by
    intro a b
    change LinearMap.toMatrix counterexampleBasis counterexampleBasis (a * b - b * a) = _
    rw [hsub, hmul, hmul]
  rw [hlie, hlie, hsub]
  change (counterexampleMatrix (counterexampleMatrixUnit 0 1) *
      counterexampleMatrix (counterexampleMatrixUnit 1 1) -
    counterexampleMatrix (counterexampleMatrixUnit 1 1) *
      counterexampleMatrix (counterexampleMatrixUnit 0 1)) *
      counterexampleMatrix (counterexampleMatrixUnit 1 0) -
    counterexampleMatrix (counterexampleMatrixUnit 1 0) *
      (counterexampleMatrix (counterexampleMatrixUnit 0 1) *
        counterexampleMatrix (counterexampleMatrixUnit 1 1) -
      counterexampleMatrix (counterexampleMatrixUnit 1 1) *
        counterexampleMatrix (counterexampleMatrixUnit 0 1)) =
    counterexampleMatrix (counterexampleMatrixUnit 0 0) -
      counterexampleMatrix (counterexampleMatrixUnit 1 1)
  simp only [counterexampleMatrix_unit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_four]

/-- Local antiderivations of a four-dimensional complex Lie algebra need not be closed under the
Lie triple product $[[D_1, D_2], D_3]$. -/
theorem exists_not_lieTriple_mem_locAntiDer :
    ∃ D₁ D₂ D₃ : Module.End ℂ CounterexampleLie,
      D₁ ∈ reflexiveHullSubmodule
          (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) ∧
      D₂ ∈ reflexiveHullSubmodule
          (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) ∧
      D₃ ∈ reflexiveHullSubmodule
          (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) ∧
      ⁅⁅D₁, D₂⁆, D₃⁆ ∉ reflexiveHullSubmodule
          (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) := by
  refine ⟨counterexampleMatrixUnit 0 1, counterexampleMatrixUnit 1 1, counterexampleMatrixUnit 1 0,
    matrixUnit_01_mem_locAntiDer, matrixUnit_11_mem_locAntiDer, matrixUnit_10_mem_locAntiDer, ?_⟩
  rw [lieTriple_matrixUnits_eq, mem_locAntiDer_counterexampleLie_iff]
  intro h
  have h0022 := h.1
  have hsub : counterexampleMatrix (counterexampleMatrixUnit 0 0 - counterexampleMatrixUnit 1 1) =
      counterexampleMatrix (counterexampleMatrixUnit 0 0) -
        counterexampleMatrix (counterexampleMatrixUnit 1 1) :=
    map_sub (LinearMap.toMatrix counterexampleBasis counterexampleBasis).toLinearMap _ _
  rw [hsub, counterexampleMatrix_unit, counterexampleMatrix_unit] at h0022
  simp [Matrix.single] at h0022

private theorem toCommutatorRingEnd_mem_locAntiDer_iff (f : Module.End ℂ CounterexampleLie) :
    LieAlgebra.toCommutatorRingEnd f ∈
        reflexiveHullSubmodule
          (NonAssocRing.deltaDerivationSubmodule ℂ (CommutatorRing CounterexampleLie) (-1)) ↔
      f ∈ reflexiveHullSubmodule
          (LieAlgebra.deltaDerivationSubmodule ℂ CounterexampleLie (-1)) := by
  simp only [mem_reflexiveHullSubmodule_iff, NonAssocRing.mem_deltaDerivationSubmodule_iff,
    LieAlgebra.mem_deltaDerivationSubmodule_iff]
  constructor
  · intro hf x
    obtain ⟨D, hD, hx⟩ := hf x
    let D' : Module.End ℂ CounterexampleLie :=
      { toFun := D
        map_add' := D.map_add'
        map_smul' := D.map_smul' }
    exact ⟨D', LieAlgebra.isDeltaDerivation_iff_nonAssocRing.mpr hD, hx⟩
  · intro hf x
    obtain ⟨D, hD, hx⟩ := hf x
    exact ⟨LieAlgebra.toCommutatorRingEnd D,
      LieAlgebra.isDeltaDerivation_iff_nonAssocRing.mp hD, hx⟩

private theorem toCommutatorRingEnd_lie (f g : Module.End ℂ CounterexampleLie) :
    LieAlgebra.toCommutatorRingEnd ⁅f, g⁆ =
      ⁅LieAlgebra.toCommutatorRingEnd f, LieAlgebra.toCommutatorRingEnd g⁆ := by
  ext x
  rfl

/-- Local antiderivations of `CounterexampleLie` viewed as the nonassociative commutator algebra
`CommutatorRing CounterexampleLie` are not closed under the Lie triple product
$[[D_1, D_2], D_3]$. -/
theorem exists_not_lieTriple_mem_locAntiDer_commutatorRing :
    ∃ D₁ D₂ D₃ : Module.End ℂ (CommutatorRing CounterexampleLie),
      D₁ ∈ reflexiveHullSubmodule
          (NonAssocRing.deltaDerivationSubmodule ℂ (CommutatorRing CounterexampleLie) (-1)) ∧
      D₂ ∈ reflexiveHullSubmodule
          (NonAssocRing.deltaDerivationSubmodule ℂ (CommutatorRing CounterexampleLie) (-1)) ∧
      D₃ ∈ reflexiveHullSubmodule
          (NonAssocRing.deltaDerivationSubmodule ℂ (CommutatorRing CounterexampleLie) (-1)) ∧
      ⁅⁅D₁, D₂⁆, D₃⁆ ∉ reflexiveHullSubmodule
          (NonAssocRing.deltaDerivationSubmodule ℂ (CommutatorRing CounterexampleLie) (-1)) := by
  obtain ⟨D₁, D₂, D₃, h₁, h₂, h₃, hnot⟩ := exists_not_lieTriple_mem_locAntiDer
  refine ⟨LieAlgebra.toCommutatorRingEnd D₁, LieAlgebra.toCommutatorRingEnd D₂,
    LieAlgebra.toCommutatorRingEnd D₃,
    (toCommutatorRingEnd_mem_locAntiDer_iff D₁).mpr h₁,
    (toCommutatorRingEnd_mem_locAntiDer_iff D₂).mpr h₂,
    (toCommutatorRingEnd_mem_locAntiDer_iff D₃).mpr h₃, ?_⟩
  rw [← toCommutatorRingEnd_lie, ← toCommutatorRingEnd_lie,
    toCommutatorRingEnd_mem_locAntiDer_iff]
  exact hnot

end Counterexample

/-! ### 2. Non-vacuity witnesses for Sections 2.1 and 2.3 -/

section NonVacuityWitnesses

/-- `CounterexampleLie` is non-abelian: $[e_3, e_0] \ne 0$. -/
theorem counterexampleLie_nonabelian :
    ⁅counterexampleBasis 3, counterexampleBasis 0⁆ ≠ 0 := by
  rw [counterexampleBasis_bracket_three_zero]
  exact counterexampleBasis.ne_zero 0

/-- Non-vacuity witness showing that `CounterexampleLie` satisfies the normalizer inclusion for
inner derivations together with a nonzero almost inner derivation $\mathrm{ad}_{e_3}$. -/
theorem counterexampleLie_normalizer_witness :
    (lieDerSubalgebra ℂ CounterexampleLie).toSubmodule ≤
        endNormalizer (innerLieDerSubmodule ℂ CounterexampleLie) ∧
      LieAlgebra.ad ℂ CounterexampleLie (counterexampleBasis 3) ≠ 0 ∧
      LieAlgebra.ad ℂ CounterexampleLie (counterexampleBasis 3) ∈
        almostInnerLieDerSubmodule ℂ CounterexampleLie := by
  refine ⟨fun D hD ↦ mem_endNormalizer_iff.mpr fun f hf ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := mem_innerLieDerSubmodule_iff.mp hf
    refine mem_innerLieDerSubmodule_iff.mpr ⟨D x, LinearMap.ext fun y ↦ ?_⟩
    have hleib := (mem_lieDerSubalgebra_iff.mp hD) x y
    change LieAlgebra.ad ℂ CounterexampleLie (D x) y = D ⁅x, y⁆ - ⁅x, D y⁆
    rw [hleib, add_sub_cancel_right]
    rfl
  · intro h0
    apply counterexampleLie_nonabelian
    exact congrArg (fun f : Module.End ℂ CounterexampleLie ↦ f (counterexampleBasis 0)) h0
  · rw [mem_almostInnerLieDerSubmodule_iff, mem_lieDerSubalgebra_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ⟨counterexampleBasis 3, rfl⟩⟩
    change ⁅counterexampleBasis 3, ⁅x, y⁆⁆ =
      ⁅⁅counterexampleBasis 3, x⁆, y⁆ + ⁅x, ⁅counterexampleBasis 3, y⁆⁆
    exact leibniz_lie (counterexampleBasis 3) x y

end NonVacuityWitnesses

end Papers.arxiv_2609_09198
