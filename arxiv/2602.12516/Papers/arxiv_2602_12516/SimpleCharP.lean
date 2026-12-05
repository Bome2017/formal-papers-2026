module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "Jacobi
   algebras and Jacobi Novikov-Poisson algebras", arXiv:2602.12516,
   https://arxiv.org/abs/2602.12516. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12516/README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis
public import Papers.arxiv_2602_12516.Defs

/-!
# Prime-Characteristic Simple Jacobi Novikov-Poisson Algebras

This module formalizes Example 2.13, the model algebra of Proposition 2.12,
the field-extension counterexample to Proposition 2.12 over non-algebraically-closed fields of
characteristic `3` (`prop_simple_char3_counterexample`), and the complete repaired classification
of `3`-dimensional Jacobi Novikov-Poisson algebras with simple Novikov structure over algebraically
closed fields of characteristic `3` (`classification_3dim_simple_char3`).

## Main declarations

- `DividedPowerAlg`, `DividedPowerAlg.basis`, `DividedPowerAlg.topBasis`, `dpDeriv`,
  `xuSimpleCirc`, `xuSimpleCirc_basis`, `isJacobiNovikovPoisson_xuSimpleCirc`,
  `isSimpleBilin_xuSimpleCirc`: Example 2.13, constructing `p^n`-dimensional
  Jacobi Novikov-Poisson algebras with simple Novikov structure in prime characteristic `p > 2`.
- `SimpleChar3Alg`, `xuSimpleCirc3`, `isJacobiNovikovPoisson_xuSimpleCirc3`,
  `isSimpleBilin_xuSimpleCirc3`: the `3`-dimensional characteristic-`3` model family of
  Proposition 2.12.
- `char3IrredCubic`, `irreducible_char3IrredCubic`, `Char3CubicFieldAlg`,
  `prop_simple_char3_counterexample`: counterexample to Proposition 2.12 over `ZMod 3`.
- `classification_3dim_simple_char3`: repaired Proposition 2.12 over algebraically closed fields
  of characteristic `3`.

## Source correspondence

From `arXiv:2602.12516`
`Jacobi_algebras_and_Jacobi_Novikov_Poisson_algebras_Lu_Hong_Final_add.tex` (`arXiv:2602.12516`):
- Proposition 2.12 (lines 954–968): `SimpleChar3Alg`, `xuSimpleCirc3`,
  `isJacobiNovikovPoisson_xuSimpleCirc3`, `isSimpleBilin_xuSimpleCirc3`,
  `classification_3dim_simple_char3`.
- Example 2.13 (`\label{ex-simple}`, lines 975–982): `DividedPowerAlg`, `dpDeriv`,
  `xuSimpleCirc`, `xuSimpleCirc_basis`, `isJacobiNovikovPoisson_xuSimpleCirc`,
  `isSimpleBilin_xuSimpleCirc`.

## Formalization Notes

Proposition 2.12 (lines 954–964) states over an arbitrary field `k` with `char k = 3` (under the
standing assumption on line 357) that every `3`-dimensional Jacobi Novikov-Poisson algebra with
simple Novikov structure `(A, ∘)` is isomorphic to `SimpleChar3Alg`. Its appeal to Xu (1996) on
line 950 tacitly uses algebraic closure: over `k = ZMod 3`, the cubic field extension
`A = AdjoinRoot (X^3 - X + 1)` with `a ∘ b = a * b` has `dim_k A = 3`, satisfies
`IsJacobiNovikovPoisson` and `IsSimpleBilin`, yet has no nonzero nilpotent elements, whereas
`y₁ ≠ 0` satisfies `y₁ * y₁ = 0` in every `SimpleChar3Alg`. See
`prop_simple_char3_counterexample` and `classification_3dim_simple_char3`.
-/

public section

namespace Papers.arxiv_2602_12516

/-! ### 1. Example 2.13: Truncated Divided-Power Simple JNPA in Characteristic `p > 2` -/

/-- Truncated divided-power algebra `⨁_{i=-1}^{p^n-2} k y_i` of Example 2.13,
where basis index `r : Fin (p ^ n)` corresponds to `y_{r - 1}` (so `r = 0` represents `y_{-1} = 1`
and `r = p^n - 1` represents `y_{p^n - 2}`). -/
@[ext]
structure DividedPowerAlg (k : Type*) (p n : ℕ) where
  /-- Coordinate function in the divided-power basis `{y_{-1}, y_0, ..., y_{p^n - 2}}`. -/
  coeff : Fin (p ^ n) → k

namespace DividedPowerAlg

section RingStructure

variable {k : Type*} [CommRing k] {p n : ℕ}

instance instZero : Zero (DividedPowerAlg k p n) := ⟨⟨fun _ ↦ 0⟩⟩
instance instOne : One (DividedPowerAlg k p n) := ⟨⟨fun m ↦ if m.val = 0 then 1 else 0⟩⟩
instance instAdd : Add (DividedPowerAlg k p n) := ⟨fun f g ↦ ⟨fun m ↦ f.coeff m + g.coeff m⟩⟩
instance instNeg : Neg (DividedPowerAlg k p n) := ⟨fun f ↦ ⟨fun m ↦ -f.coeff m⟩⟩
instance instSub : Sub (DividedPowerAlg k p n) := ⟨fun f g ↦ ⟨fun m ↦ f.coeff m - g.coeff m⟩⟩
instance instMul : Mul (DividedPowerAlg k p n) :=
  ⟨fun f g ↦ ⟨fun m ↦ ∑ r : Fin (p ^ n),
    if h : r.val ≤ m.val then
      (Nat.choose m.val r.val : k) * f.coeff r * g.coeff ⟨m.val - r.val, by omega⟩
    else 0⟩⟩

@[simp] theorem zero_coeff (m : Fin (p ^ n)) : (0 : DividedPowerAlg k p n).coeff m = 0 := by rfl
@[simp] theorem one_coeff (m : Fin (p ^ n)) :
    (1 : DividedPowerAlg k p n).coeff m = if m.val = 0 then 1 else 0 := by rfl
@[simp] theorem add_coeff (f g : DividedPowerAlg k p n) (m : Fin (p ^ n)) :
    (f + g).coeff m = f.coeff m + g.coeff m := by rfl
@[simp] theorem neg_coeff (f : DividedPowerAlg k p n) (m : Fin (p ^ n)) :
    (-f).coeff m = -f.coeff m := by rfl
@[simp] theorem sub_coeff (f g : DividedPowerAlg k p n) (m : Fin (p ^ n)) :
    (f - g).coeff m = f.coeff m - g.coeff m := by rfl

/-- Coordinate formula for multiplication in `DividedPowerAlg k p n`. -/
theorem mul_coeff (f g : DividedPowerAlg k p n) (m : Fin (p ^ n)) :
    (f * g).coeff m = ∑ r : Fin (p ^ n),
      if h : r.val ≤ m.val then
        (Nat.choose m.val r.val : k) * f.coeff r * g.coeff ⟨m.val - r.val, by omega⟩
      else 0 := by rfl

/-- Totalized coordinate lookup returning `0` for indices `≥ p ^ n`. -/
def coeffNat (f : DividedPowerAlg k p n) (r : ℕ) : k :=
  if h : r < p ^ n then f.coeff ⟨r, h⟩ else 0

@[simp] theorem coeffNat_coe (f : DividedPowerAlg k p n) (r : Fin (p ^ n)) :
    f.coeffNat r.val = f.coeff r := by simp [coeffNat, r.isLt]

theorem coeffNat_of_lt (f : DividedPowerAlg k p n) {r : ℕ} (hr : r < p ^ n) :
    f.coeffNat r = f.coeff ⟨r, hr⟩ := by simp [coeffNat, hr]

theorem coeffNat_of_ge (f : DividedPowerAlg k p n) {r : ℕ} (hr : p ^ n ≤ r) :
    f.coeffNat r = 0 := by simp [coeffNat, show ¬ r < p ^ n by omega]

/-- Range-sum formula for `(f * g).coeff m` via `coeffNat`. -/
theorem mul_coeff_eq_range (f g : DividedPowerAlg k p n) (m : Fin (p ^ n)) :
    (f * g).coeff m = ∑ r ∈ Finset.range (m.val + 1),
      (Nat.choose m.val r : k) * f.coeffNat r * g.coeffNat (m.val - r) := by
  rw [mul_coeff, Finset.sum_fin_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ m.isLt]
  have hm := m.isLt
  have hzero : ∑ r ∈ Finset.Ico (m.val + 1) (p ^ n),
      (if h : r < p ^ n then if h2 : (⟨r, h⟩ : Fin (p ^ n)).val ≤ m.val then
        (Nat.choose m.val r : k) * f.coeff ⟨r, h⟩ * g.coeff ⟨m.val - r, by omega⟩ else 0 else 0) =
      0 := Finset.sum_eq_zero fun r hr ↦ by
    rw [Finset.mem_Ico] at hr; simp [hr.2, show ¬ r ≤ m.val by omega]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  simp [show r < p ^ n by omega, show m.val - r < p ^ n by omega, show r ≤ m.val by omega, coeffNat]

/-- Commutative ring structure on `DividedPowerAlg k p n` with multiplication
`y_i * y_j = C(i + j + 2, j + 1) y_{i + j + 1}` and identity `y_{-1}` (`r = 0`). -/
instance instCommRing : CommRing (DividedPowerAlg k p n) where
  zero := 0; one := 1; add := (· + ·); neg := Neg.neg; sub := (· - ·); mul := (· * ·)
  nsmul s f := ⟨fun m ↦ s • f.coeff m⟩; zsmul s f := ⟨fun m ↦ s • f.coeff m⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ s _ := by ext; exact succ_nsmul _ s
  zsmul_zero' _ := by ext; exact zero_smul ℤ _
  zsmul_succ' s _ := by ext; exact SubNegMonoid.zsmul_succ' s _
  zsmul_neg' s _ := by ext; exact SubNegMonoid.zsmul_neg' s _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _
  mul_assoc f g h := by
    ext m; have hm := m.isLt
    have hlhs : (f * g * h).coeff m = ∑ u ∈ Finset.range (m.val + 1), ∑ r ∈ Finset.range (u + 1),
        (Nat.choose m.val u : k) * (Nat.choose u r : k) *
          f.coeffNat r * g.coeffNat (u - r) * h.coeffNat (m.val - u) := by
      rw [mul_coeff_eq_range]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu; have hult : u < p ^ n := by omega
      rw [coeffNat_of_lt (f * g) hult, mul_coeff_eq_range f g ⟨u, hult⟩,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp; ring
    have hrhs : (f * (g * h)).coeff m =
        ∑ r ∈ Finset.range (m.val + 1), ∑ s ∈ Finset.range (m.val - r + 1),
          (Nat.choose m.val r : k) * (Nat.choose (m.val - r) s : k) *
            f.coeffNat r * g.coeffNat s * h.coeffNat (m.val - r - s) := by
      rw [mul_coeff_eq_range]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr; have hvlt : m.val - r < p ^ n := by omega
      rw [coeffNat_of_lt (g * h) hvlt, mul_coeff_eq_range g h ⟨m.val - r, hvlt⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp; ring
    rw [hlhs, hrhs, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ ↦ (⟨x.2, x.1 - x.2⟩ : (r : ℕ) × ℕ))
      (fun y _ ↦ (⟨y.1 + y.2, y.1⟩ : (u : ℕ) × ℕ))
      (fun x hx ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega)
      (fun y hy ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢; omega)
      (fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        exact Sigma.ext (by change x.2 + (x.1 - x.2) = x.1; omega) (heq_of_eq rfl))
      (fun y hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hy
        exact Sigma.ext rfl (heq_of_eq (by change y.1 + y.2 - y.1 = y.2; omega)))
      (fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        have hch : (Nat.choose m.val x.1 : k) * (Nat.choose x.1 x.2 : k) =
            (Nat.choose m.val x.2 : k) * (Nat.choose (m.val - x.2) (x.1 - x.2) : k) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul (by omega)]
        dsimp; rw [show m.val - x.2 - (x.1 - x.2) = m.val - x.1 by omega]
        linear_combination f.coeffNat x.2 * g.coeffNat (x.1 - x.2) * h.coeffNat (m.val - x.1) * hch)
  one_mul a := by
    ext m; have hm := m.isLt; rw [mul_coeff_eq_range, Finset.sum_eq_single 0]
    · simp [coeffNat_of_lt _ (by omega : 0 < p ^ n), coeffNat_of_lt a hm]
    · intro r hr hr0; rw [Finset.mem_range] at hr
      simp [coeffNat_of_lt _ (by omega : r < p ^ n), hr0]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  mul_one a := by
    ext m; have hm := m.isLt; rw [mul_coeff_eq_range, Finset.sum_eq_single m.val]
    · simp [coeffNat_of_lt a hm, coeffNat_of_lt _ (by omega : 0 < p ^ n)]
    · intro r hr hrm; rw [Finset.mem_range] at hr
      simp [coeffNat_of_lt _ (by omega : m.val - r < p ^ n), show m.val - r ≠ 0 by omega]
    · intro hm_mem; rw [Finset.mem_range] at hm_mem; omega
  left_distrib a b c := by
    ext m; have hm := m.isLt
    rw [mul_coeff_eq_range, add_coeff, mul_coeff_eq_range, mul_coeff_eq_range,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    simp only [coeffNat_of_lt _ (by omega : m.val - r < p ^ n), add_coeff]; ring
  right_distrib a b c := by
    ext m; have hm := m.isLt
    rw [mul_coeff_eq_range, add_coeff, mul_coeff_eq_range, mul_coeff_eq_range,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    simp only [coeffNat_of_lt _ (by omega : r < p ^ n), add_coeff]; ring
  zero_mul a := by
    ext m; have hm := m.isLt; rw [mul_coeff_eq_range, zero_coeff]
    refine Finset.sum_eq_zero fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    simp [coeffNat_of_lt _ (by omega : r < p ^ n)]
  mul_zero a := by
    ext m; have hm := m.isLt; rw [mul_coeff_eq_range, zero_coeff]
    refine Finset.sum_eq_zero fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    simp [coeffNat_of_lt _ (by omega : m.val - r < p ^ n)]
  mul_comm f g := by
    ext m; rw [mul_coeff_eq_range, mul_coeff_eq_range, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    rw [show m.val + 1 - 1 - r = m.val - r by omega, show m.val - (m.val - r) = r by omega,
      ← Nat.choose_symm (by omega : r ≤ m.val)]; ring

/-- `k`-algebra structure on `DividedPowerAlg k p n`. -/
instance instAlgebra : Algebra k (DividedPowerAlg k p n) where
  smul c f := ⟨fun m ↦ c * f.coeff m⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨fun m ↦ if m.val = 0 then c else 0⟩
      map_one' := by rfl
      map_mul' := fun c d ↦ by
        ext m; have hm := m.isLt; rw [mul_coeff_eq_range, Finset.sum_eq_single 0]
        · simp only [coeffNat_of_lt _ (by omega : 0 < p ^ n), coeffNat_of_lt _ hm,
            Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          dsimp; split_ifs <;> ring
        · intro r hr hr0; rw [Finset.mem_range] at hr
          simp [coeffNat_of_lt _ (by omega : r < p ^ n), hr0]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
      map_zero' := by ext m; simp
      map_add' := fun c d ↦ by ext m; rw [add_coeff]; dsimp; split_ifs <;> ring }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := by
    ext m; have hm := m.isLt; change c * f.coeff m = _
    rw [mul_coeff_eq_range, Finset.sum_eq_single 0]
    · simp [coeffNat_of_lt _ (by omega : 0 < p ^ n), coeffNat_of_lt f hm]
    · intro r hr hr0; rw [Finset.mem_range] at hr
      simp [coeffNat_of_lt _ (by omega : r < p ^ n), hr0]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

@[simp] theorem smul_coeff (c : k) (f : DividedPowerAlg k p n) (m : Fin (p ^ n)) :
    (c • f).coeff m = c * f.coeff m := by rfl

@[simp] theorem algebraMap_coeff (c : k) (m : Fin (p ^ n)) :
    (algebraMap k (DividedPowerAlg k p n) c).coeff m = if m.val = 0 then c else 0 := by rfl

end RingStructure

/-- `k`-linear equivalence between `DividedPowerAlg k p n` and `Fin (p ^ n) → k`. -/
def linearEquivPi (k : Type*) [CommRing k] (p n : ℕ) :
    DividedPowerAlg k p n ≃ₗ[k] Fin (p ^ n) → k where
  toFun := DividedPowerAlg.coeff
  invFun := DividedPowerAlg.mk
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- `DividedPowerAlg k p n` has dimension `p ^ n` over any field `k`. -/
theorem finrank (k : Type*) [Field k] (p n : ℕ) :
    Module.finrank k (DividedPowerAlg k p n) = p ^ n := by
  rw [(linearEquivPi k p n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Finite-dimensionality instance for `DividedPowerAlg k p n`. -/
instance instFiniteDimensional (k : Type*) [Field k] (p n : ℕ) :
    FiniteDimensional k (DividedPowerAlg k p n) :=
  FiniteDimensional.of_injective (linearEquivPi k p n).toLinearMap (linearEquivPi k p n).injective

/-- Divided-power basis vector `basis r = y_{r - 1}` (`r : Fin (p ^ n)`). -/
def basis (k : Type*) [CommRing k] {p n : ℕ} (r : Fin (p ^ n)) : DividedPowerAlg k p n :=
  ⟨fun m ↦ if m = r then 1 else 0⟩

@[simp] theorem basis_coeff {k : Type*} [CommRing k] {p n : ℕ} (r m : Fin (p ^ n)) :
    (basis k r).coeff m = if m = r then 1 else 0 := by rfl

/-- Top divided-power basis element `topBasis = y_{p^n - 2}` (index `p^n - 1`). -/
def topBasis (k : Type*) [CommRing k] {p n : ℕ} (hp : 0 < p ^ n) : DividedPowerAlg k p n :=
  basis k ⟨p ^ n - 1, Nat.sub_lt hp zero_lt_one⟩

/-- Basis multiplication matching line 979 (`y_i * y_j = C(i + j + 2, j + 1) y_{i + j + 1}`). -/
theorem basis_mul_basis {k : Type*} [CommRing k] {p n : ℕ} (r s : Fin (p ^ n)) :
    basis k r * basis k s =
      if h : r.val + s.val < p ^ n then
        (Nat.choose (r.val + s.val) s.val : k) • basis k ⟨r.val + s.val, h⟩
      else 0 := by
  ext m; rw [mul_coeff_eq_range]; have hm := m.isLt
  have hsum : (∑ u ∈ Finset.range (m.val + 1),
      (Nat.choose m.val u : k) * (basis k r).coeffNat u * (basis k s).coeffNat (m.val - u)) =
      if m.val = r.val + s.val then (Nat.choose m.val r.val : k) else 0 := by
    by_cases hrm : r.val ≤ m.val
    · rw [Finset.sum_eq_single r.val]
      · simp only [coeffNat_of_lt _ r.isLt, coeffNat_of_lt _ (by omega : m.val - r.val < p ^ n),
          basis_coeff, Fin.ext_iff, ↓reduceIte, mul_one]
        by_cases hms : m.val - r.val = s.val
        · simp [show m.val = r.val + s.val by omega]
        · simp [hms, show m.val ≠ r.val + s.val by omega]
      · intro u hu hur; rw [Finset.mem_range] at hu
        simp [coeffNat_of_lt _ (by omega : u < p ^ n), basis_coeff, Fin.ext_iff, hur]
      · intro hr_mem; rw [Finset.mem_range] at hr_mem; omega
    · simp only [show m.val ≠ r.val + s.val by omega, ↓reduceIte]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      simp [coeffNat_of_lt _ (by omega : u < p ^ n), basis_coeff, Fin.ext_iff,
        show u ≠ r.val by omega]
  rw [hsum]
  by_cases hlt : r.val + s.val < p ^ n
  · by_cases heq : m.val = r.val + s.val
    · simp only [hlt, ↓reduceDIte, smul_coeff, basis_coeff, Fin.ext_iff, heq, ↓reduceIte, mul_one]
      rw [Nat.choose_symm_add]
    · simp [hlt, Fin.ext_iff, heq]
  · simp [hlt, show m.val ≠ r.val + s.val by omega]

/-- Basis expansion `f = ∑ r, f.coeff r • basis k r` in `DividedPowerAlg k p n`. -/
theorem eq_sum_basis {k : Type*} [CommRing k] {p n : ℕ} (f : DividedPowerAlg k p n) :
    f = ∑ r : Fin (p ^ n), f.coeff r • basis k r := by
  ext m
  have hcoeff : ∀ s : Finset (Fin (p ^ n)), (g : Fin (p ^ n) → DividedPowerAlg k p n) →
      (∑ r ∈ s, g r).coeff m = ∑ r ∈ s, (g r).coeff m := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hcoeff]; simp [Finset.sum_ite_eq]

end DividedPowerAlg

section Example213

/-- The shift derivation `dpDeriv` on `DividedPowerAlg k p n` sending `y_i ↦ y_{i - 1}` in prime
characteristic `p`. -/
def dpDeriv (k : Type*) [CommRing k] (p n : ℕ) [Fact p.Prime] [CharP k p] :
    Derivation k (DividedPowerAlg k p n) (DividedPowerAlg k p n) :=
  Derivation.mk'
    { toFun := fun f ↦ ⟨fun m ↦ if h : m.val + 1 < p ^ n then f.coeff ⟨m.val + 1, h⟩ else 0⟩
      map_add' := fun f g ↦ by
        ext m
        change (if h : m.val + 1 < p ^ n then _ else 0) =
          (if h : m.val + 1 < p ^ n then _ else 0) + (if h : m.val + 1 < p ^ n then _ else 0)
        split_ifs <;> simp
      map_smul' := fun c f ↦ by
        ext m
        change (if h : m.val + 1 < p ^ n then c * _ else 0) =
          c * (if h : m.val + 1 < p ^ n then _ else 0)
        split_ifs <;> ring }
    fun f g ↦ by
      simp only [smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
      ext m
      rw [DividedPowerAlg.add_coeff, DividedPowerAlg.mul_coeff_eq_range,
        DividedPowerAlg.mul_coeff_eq_range]
      have hm := m.isLt
      have h1 : (∑ r ∈ Finset.range (m.val + 1),
            (Nat.choose m.val r : k) * f.coeffNat r *
              (⟨fun u ↦ if h : u.val + 1 < p ^ n then g.coeff ⟨u.val + 1, h⟩ else 0⟩ :
                DividedPowerAlg k p n).coeffNat (m.val - r)) =
          f.coeffNat 0 * g.coeffNat (m.val + 1) +
            ∑ r ∈ Finset.range m.val,
              (Nat.choose m.val (r + 1) : k) * f.coeffNat (r + 1) * g.coeffNat (m.val - r) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          DividedPowerAlg.coeffNat_of_lt _ hm]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [DividedPowerAlg.coeffNat_of_lt _ (by omega : m.val - (r + 1) < p ^ n)]
        change _ * _ * g.coeffNat (m.val - (r + 1) + 1) = _
        rw [show m.val - (r + 1) + 1 = m.val - r by omega]
      have h2 : (∑ r ∈ Finset.range (m.val + 1),
            (Nat.choose m.val r : k) * g.coeffNat r *
              (⟨fun u ↦ if h : u.val + 1 < p ^ n then f.coeff ⟨u.val + 1, h⟩ else 0⟩ :
                DividedPowerAlg k p n).coeffNat (m.val - r)) =
          (∑ r ∈ Finset.range m.val,
            (Nat.choose m.val r : k) * f.coeffNat (r + 1) * g.coeffNat (m.val - r)) +
            f.coeffNat (m.val + 1) * g.coeffNat 0 := by
        rw [← Finset.sum_range_reflect, Finset.sum_range_succ]
        have hlast : (Nat.choose m.val (m.val + 1 - 1 - m.val) : k) *
            g.coeffNat (m.val + 1 - 1 - m.val) *
            (⟨fun u ↦ if h : u.val + 1 < p ^ n then f.coeff ⟨u.val + 1, h⟩ else 0⟩ :
              DividedPowerAlg k p n).coeffNat (m.val - (m.val + 1 - 1 - m.val)) =
            f.coeffNat (m.val + 1) * g.coeffNat 0 := by
          simp only [show m.val + 1 - 1 - m.val = 0 by omega, Nat.choose_zero_right,
            Nat.cast_one, one_mul, Nat.sub_zero, DividedPowerAlg.coeffNat_of_lt _ hm]
          change g.coeffNat 0 * f.coeffNat (m.val + 1) = _; ring
        rw [hlast]; congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [show m.val + 1 - 1 - r = m.val - r by omega,
          show m.val - (m.val - r) = r by omega, ← Nat.choose_symm (by omega : r ≤ m.val),
          DividedPowerAlg.coeffNat_of_lt _ (by omega : r < p ^ n)]
        change _ * g.coeffNat (m.val - r) * f.coeffNat (r + 1) = _; ring
      have htot : (∑ r ∈ Finset.range (m.val + 2),
            (Nat.choose (m.val + 1) r : k) * f.coeffNat r * g.coeffNat (m.val + 1 - r)) =
          (f.coeffNat 0 * g.coeffNat (m.val + 1) +
            ∑ r ∈ Finset.range m.val,
              (Nat.choose m.val (r + 1) : k) * f.coeffNat (r + 1) * g.coeffNat (m.val - r)) +
          ((∑ r ∈ Finset.range m.val,
              (Nat.choose m.val r : k) * f.coeffNat (r + 1) * g.coeffNat (m.val - r)) +
            f.coeffNat (m.val + 1) * g.coeffNat 0) := by
        rw [show m.val + 2 = (m.val + 1) + 1 from rfl, Finset.sum_range_succ,
          Finset.sum_range_succ']
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.choose_zero_right,
          Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        have hmid : (∑ r ∈ Finset.range m.val,
              (Nat.choose (m.val + 1) (r + 1) : k) * f.coeffNat (r + 1) * g.coeffNat (m.val - r)) =
            (∑ r ∈ Finset.range m.val,
              (Nat.choose m.val (r + 1) : k) * f.coeffNat (r + 1) * g.coeffNat (m.val - r)) +
            (∑ r ∈ Finset.range m.val,
              (Nat.choose m.val r : k) * f.coeffNat (r + 1) * g.coeffNat (m.val - r)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Nat.choose_succ_succ, Nat.cast_add]; ring
        rw [hmid]; abel
      rw [h1, h2, ← htot]
      by_cases hlt : m.val + 1 < p ^ n
      · simp only [hlt, ↓reduceDIte]
        exact DividedPowerAlg.mul_coeff_eq_range f g ⟨m.val + 1, hlt⟩
      · simp only [hlt, ↓reduceDIte]
        symm; rw [show m.val + 1 = p ^ n by omega]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        by_cases hr0 : r = 0
        · subst hr0; simp [DividedPowerAlg.coeffNat_of_ge g (le_refl (p ^ n))]
        · by_cases hrp : r = p ^ n
          · subst hrp; simp [DividedPowerAlg.coeffNat_of_ge f (le_refl (p ^ n))]
          · rw [(CharP.cast_eq_zero_iff k p _).mpr ((Fact.out : p.Prime).dvd_choose_pow hr0 hrp),
              zero_mul, zero_mul]

@[simp]
theorem dpDeriv_coeff {k : Type*} [CommRing k] {p n : ℕ} [Fact p.Prime] [CharP k p]
    (f : DividedPowerAlg k p n) (m : Fin (p ^ n)) :
    (dpDeriv k p n f).coeff m = if h : m.val + 1 < p ^ n then f.coeff ⟨m.val + 1, h⟩ else 0 := by
  rfl

/-- Action of `dpDeriv` on basis elements: `dpDeriv (basis 0) = 0` and
`dpDeriv (basis (r + 1)) = basis r`. -/
theorem dpDeriv_basis {k : Type*} [CommRing k] {p n : ℕ} [Fact p.Prime] [CharP k p]
    (r : Fin (p ^ n)) :
    dpDeriv k p n (DividedPowerAlg.basis k r) =
      if hr : 1 ≤ r.val then DividedPowerAlg.basis k ⟨r.val - 1, by omega⟩ else 0 := by
  ext m; rw [dpDeriv_coeff]; have hm := m.isLt; have hrlt := r.isLt
  by_cases hr : 1 ≤ r.val
  · simp only [hr, ↓reduceDIte, DividedPowerAlg.basis_coeff, Fin.ext_iff]
    by_cases hlt : m.val + 1 < p ^ n
    · simp only [hlt, ↓reduceDIte]
      by_cases heq : m.val = r.val - 1
      · simp [heq, show r.val - 1 + 1 = r.val by omega]
      · simp [heq, show m.val + 1 ≠ r.val by omega]
    · simp [hlt, show m.val ≠ r.val - 1 by omega]
  · simp only [hr, ↓reduceDIte, DividedPowerAlg.zero_coeff]
    by_cases hlt : m.val + 1 < p ^ n
    · simp [hlt, DividedPowerAlg.basis_coeff, Fin.ext_iff, show m.val + 1 ≠ r.val by omega]
    · simp [hlt]

/-- Example 2.13 (`\label{ex-simple}`, line 980): Xu's simple Novikov product on
`DividedPowerAlg k p n`, given by `a * (dpDeriv + b • top • dpDeriv)(b) + (a • top) * a * b`. -/
def xuSimpleCirc (k : Type*) [CommRing k] {p n : ℕ} [Fact p.Prime] [CharP k p] (a b : k) :
    DividedPowerAlg k p n →ₗ[k] DividedPowerAlg k p n →ₗ[k] DividedPowerAlg k p n :=
  let top := DividedPowerAlg.topBasis k (pow_pos (Fact.out : p.Prime).pos n)
  shiftMul (a • top) (derivationJNPA (dpDeriv k p n + (b • top) • dpDeriv k p n))

/-- Example 2.13: `(DividedPowerAlg k p n, ·, xuSimpleCirc k a b)` is a
Jacobi Novikov-Poisson algebra. -/
theorem isJacobiNovikovPoisson_xuSimpleCirc {k : Type*} [CommRing k] {p n : ℕ}
    [Fact p.Prime] [CharP k p] (a b : k) :
    IsJacobiNovikovPoisson (xuSimpleCirc k (p := p) (n := n) a b) :=
  isJacobiNovikovPoisson_shiftMul_derivationJNPA _ _

/-- Evaluation of `xuSimpleCirc` on basis elements, matching line 980 verbatim. -/
theorem xuSimpleCirc_basis {k : Type*} [CommRing k] {p n : ℕ} [Fact p.Prime] [CharP k p]
    (hn : 1 ≤ n) (a b : k) (r s : Fin (p ^ n)) :
    xuSimpleCirc k a b (DividedPowerAlg.basis k r) (DividedPowerAlg.basis k s) =
      let hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
      (if h : r.val + s.val - 1 < p ^ n ∧ 1 ≤ s.val then
        (Nat.choose (r.val + s.val - 1) (s.val - 1) : k) •
          DividedPowerAlg.basis k ⟨r.val + s.val - 1, h.1⟩
      else 0) +
      (if r.val = 0 ∧ s.val = 0 then a • DividedPowerAlg.topBasis k hp else 0) +
      (if r.val = 0 ∧ s.val = 1 then b • DividedPowerAlg.topBasis k hp else 0) := by
  have hp2 : 2 ≤ p ^ n :=
    (show 2 ≤ p ^ 1 by simpa using (Fact.out : p.Prime).two_le).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn)
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  let top := DividedPowerAlg.topBasis k hp
  have htop_mul : ∀ u : Fin (p ^ n),
      top * DividedPowerAlg.basis k u = if u.val = 0 then top else 0 := fun u ↦ by
    change DividedPowerAlg.basis k ⟨p ^ n - 1, _⟩ * DividedPowerAlg.basis k u = _
    rw [DividedPowerAlg.basis_mul_basis]
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte, Nat.add_zero, Nat.sub_lt hp zero_lt_one, ↓reduceDIte,
        Nat.choose_zero_right, Nat.cast_one, one_smul]; rfl
    · simp [hu0, show ¬ p ^ n - 1 + u.val < p ^ n by omega]
  dsimp only
  simp only [xuSimpleCirc, shiftMul_apply, derivationJNPA_apply, add_apply, smul_apply, smul_eq_mul]
  change (DividedPowerAlg.basis k r *
      (dpDeriv k p n (DividedPowerAlg.basis k s) +
        (b • top) * dpDeriv k p n (DividedPowerAlg.basis k s)) +
      (a • top) * DividedPowerAlg.basis k r * DividedPowerAlg.basis k s) = _
  rw [dpDeriv_basis]
  have hterm_a : (a • top) * DividedPowerAlg.basis k r * DividedPowerAlg.basis k s =
      if r.val = 0 ∧ s.val = 0 then a • top else 0 := by
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, htop_mul r]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, true_and, htop_mul s]
      by_cases hs0 : s.val = 0 <;> simp [hs0]
    · simp [hr0]
  rw [hterm_a]
  by_cases hs1 : 1 ≤ s.val
  · simp only [hs1, ↓reduceDIte, and_true]
    have hterm_b : DividedPowerAlg.basis k r *
        ((b • top) * DividedPowerAlg.basis k ⟨s.val - 1, by omega⟩) =
        if r.val = 0 ∧ s.val = 1 then b • top else 0 := by
      rw [Algebra.smul_mul_assoc, mul_smul_comm, htop_mul ⟨s.val - 1, by omega⟩]; dsimp
      by_cases hs_one : s.val = 1
      · simp only [hs_one, Nat.sub_self, ↓reduceIte, and_true,
          mul_comm (DividedPowerAlg.basis k r) top, htop_mul r]
        by_cases hr0 : r.val = 0 <;> simp [hr0]
      · simp [show s.val - 1 ≠ 0 by omega, hs_one]
    rw [mul_add, hterm_b, DividedPowerAlg.basis_mul_basis]
    have hadd : r.val + (s.val - 1) = r.val + s.val - 1 := by omega
    by_cases hlt : r.val + s.val - 1 < p ^ n
    · have hlt' : r.val + (s.val - 1) < p ^ n := by omega
      simp only [hlt', hlt, ↓reduceDIte]
      rw [show (⟨r.val + (s.val - 1), hlt'⟩ : Fin (p ^ n)) = ⟨r.val + s.val - 1, hlt⟩ from
        Fin.ext hadd, hadd]
      change _ = _ + (if r.val = 0 ∧ s.val = 0 then a • top else 0) +
        (if r.val = 0 ∧ s.val = 1 then b • top else 0)
      abel
    · simp only [show ¬ r.val + (s.val - 1) < p ^ n by omega, hlt, ↓reduceDIte]
      change _ = 0 + (if r.val = 0 ∧ s.val = 0 then a • top else 0) +
        (if r.val = 0 ∧ s.val = 1 then b • top else 0)
      abel
  · simp [show s.val = 0 by omega, top]

/-- Binomial identity modulo `p`: `C(p^n - 1, m) = (-1)^m ≠ 0` in characteristic `p` for
`m < p ^ n`. -/
theorem choose_pow_sub_one_cast_ne_zero {k : Type*} [Field k] {p n : ℕ}
    [Fact p.Prime] [CharP k p] {m : ℕ} (hm : m < p ^ n) :
    (Nat.choose (p ^ n - 1) m : k) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hval : ∀ j < p ^ n, (Nat.choose (p ^ n - 1) j : k) = (-1 : k) ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hp_pos : 0 < p ^ n := pow_pos hp.pos n
      have hpas : Nat.choose (p ^ n) (j + 1) =
          Nat.choose (p ^ n - 1) j + Nat.choose (p ^ n - 1) (j + 1) := by
        simpa [show p ^ n - 1 + 1 = p ^ n by omega] using Nat.choose_succ_succ (p ^ n - 1) j
      have hcast := congrArg (Nat.cast (R := k)) hpas
      rw [(CharP.cast_eq_zero_iff k p _).mpr (hp.dvd_choose_pow (by omega) (by omega)),
        Nat.cast_add, ih (by omega)] at hcast
      rw [pow_succ]; linear_combination -hcast
  rw [hval m hm]
  exact pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)

/-- Example 2.13 (`\label{ex-simple}`, lines 975–982): For every field `k` of prime characteristic
`p > 2`, positive integer `n ≥ 1`, and scalars `a, b : k`, the Novikov algebra
`(DividedPowerAlg k p n, xuSimpleCirc k a b)` is simple. -/
theorem isSimpleBilin_xuSimpleCirc {k : Type*} [Field k] {p n : ℕ}
    [Fact p.Prime] [CharP k p] (hp2 : 2 < p) (hn : 1 ≤ n) (a b : k) :
    IsSimpleBilin (xuSimpleCirc k (p := p) (n := n) a b) := by
  have hp3 : 3 ≤ p ^ n := by
    calc 3 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hp_pos : 0 < p ^ n := by omega
  let circ := xuSimpleCirc k (p := p) (n := n) a b
  let e : (r : ℕ) → r < p ^ n → DividedPowerAlg k p n :=
    fun r hr ↦ DividedPowerAlg.basis k ⟨r, hr⟩
  have hcirc_e0_succ : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m + 1 < p ^ n),
      circ (e 0 hp_pos) (e (m + 1) hm) = e m (by omega) := fun m hm1 hm ↦ by
    change xuSimpleCirc k a b _ _ = _
    rw [xuSimpleCirc_basis hn a b ⟨0, hp_pos⟩ ⟨m + 1, hm⟩]; dsimp only
    simp [show m < p ^ n by omega, show 1 ≤ m + 1 by omega, show m ≠ 0 by omega, e]
  rw [isSimpleBilin_iff]
  refine ⟨⟨e 0 hp_pos, e 2 (by omega), ?_⟩, fun I hI ↦ ?_⟩
  · change circ (e 0 hp_pos) (e 2 (by omega)) ≠ 0
    rw [hcirc_e0_succ 1 (le_refl 1) (by omega)]
    intro h0; have hc := congrArg (fun f ↦ f.coeff ⟨1, by omega⟩) h0; simp [e] at hc
  · classical
    rw [isBilinIdeal_iff] at hI; rcases hI with ⟨hI_left, hI_right⟩
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨z, hzI, hzne⟩ : ∃ z ∈ I, z ≠ 0 := by
        by_contra hall; apply hbot; ext x; simp only [Submodule.mem_bot]
        exact ⟨fun hx ↦ by_contra fun hx0 ↦ hall ⟨x, hx, hx0⟩, fun hx ↦ hx ▸ I.zero_mem⟩
      have hex_pos : ∃ w ∈ I, ∃ r : Fin (p ^ n), 1 ≤ r.val ∧ w.coeff r ≠ 0 := by
        by_cases hpos : ∃ r : Fin (p ^ n), 1 ≤ r.val ∧ z.coeff r ≠ 0
        · exact ⟨z, hzI, hpos⟩
        · have hall0 : ∀ r : Fin (p ^ n), 1 ≤ r.val → z.coeff r = 0 := fun r hr1 ↦
            by_contra fun hne ↦ hpos ⟨r, hr1, hne⟩
          have hz0_ne : z.coeff ⟨0, hp_pos⟩ ≠ 0 := fun hc0 ↦ hzne <| by
            ext r; by_cases hr : r.val = 0
            · have hreq : r = ⟨0, hp_pos⟩ := Fin.ext hr; simpa [hreq] using hc0
            · exact hall0 r (by omega)
          have hz_eq : z = z.coeff ⟨0, hp_pos⟩ • e 0 hp_pos := by
            ext r; by_cases hr : r.val = 0
            · have hreq : r = ⟨0, hp_pos⟩ := Fin.ext hr; simp [e, hreq]
            · simp [e, Fin.ext_iff, hr, hall0 r (by omega)]
          have he0_mem : e 0 hp_pos ∈ I := by
            have hsmul := I.smul_mem (z.coeff ⟨0, hp_pos⟩)⁻¹ hzI
            conv at hsmul => arg 2; arg 2; rw [hz_eq]
            rwa [inv_smul_smul₀ hz0_ne] at hsmul
          have he1_mem : e 1 (by omega) ∈ I := by
            rw [← hcirc_e0_succ 1 (le_refl 1) (by omega)]
            exact hI_right (e 0 hp_pos) he0_mem (e 2 (by omega))
          exact ⟨e 1 (by omega), he1_mem, ⟨1, by omega⟩, le_refl 1, by simp [e]⟩
      rcases hex_pos with ⟨w, hwI, hex_r⟩
      have hex_nat : ∃ r : ℕ, ∃ hr : r < p ^ n, 1 ≤ r ∧ w.coeff ⟨r, hr⟩ ≠ 0 := by
        rcases hex_r with ⟨r, hr1, hrw⟩; exact ⟨r.val, r.isLt, hr1, hrw⟩
      let r₀ := Nat.find hex_nat
      rcases Nat.find_spec hex_nat with ⟨hr₀_lt, hr₀_ge1, hwr₀_ne⟩
      have hr₀_min : ∀ (s : ℕ) (hs : s < p ^ n), 1 ≤ s → s < r₀ → w.coeff ⟨s, hs⟩ = 0 :=
        fun s hs hs1 hslt ↦ by_contra fun hne ↦ Nat.find_min hex_nat hslt ⟨hs, hs1, hne⟩
      have hpr_lt : p ^ n - r₀ < p ^ n := by omega
      have hprod : circ (e (p ^ n - r₀) hpr_lt) w =
          (w.coeff ⟨r₀, hr₀_lt⟩ * (Nat.choose (p ^ n - 1) (r₀ - 1) : k)) •
            DividedPowerAlg.topBasis k hp_pos := by
        conv_lhs => rw [DividedPowerAlg.eq_sum_basis w]
        rw [map_sum, Finset.sum_eq_single ⟨r₀, hr₀_lt⟩]
        · rw [LinearMap.map_smul]
          change w.coeff ⟨r₀, hr₀_lt⟩ •
            xuSimpleCirc k a b (DividedPowerAlg.basis k ⟨p ^ n - r₀, hpr_lt⟩)
              (DividedPowerAlg.basis k ⟨r₀, hr₀_lt⟩) = _
          rw [xuSimpleCirc_basis hn a b]; dsimp only
          have hsum_eq : p ^ n - r₀ + r₀ - 1 = p ^ n - 1 := by omega
          have hcond : (⟨p ^ n - r₀, hpr_lt⟩ : Fin (p ^ n)).val +
              (⟨r₀, hr₀_lt⟩ : Fin (p ^ n)).val - 1 < p ^ n ∧
              1 ≤ (⟨r₀, hr₀_lt⟩ : Fin (p ^ n)).val := ⟨by dsimp; omega, hr₀_ge1⟩
          simp only [hcond]
          change w.coeff ⟨r₀, hr₀_lt⟩ •
            (((Nat.choose (p ^ n - r₀ + r₀ - 1) (r₀ - 1) : k) •
              DividedPowerAlg.basis k ⟨p ^ n - r₀ + r₀ - 1, _⟩) +
              (if p ^ n - r₀ = 0 ∧ r₀ = 0 then _ else 0) +
              (if p ^ n - r₀ = 0 ∧ r₀ = 1 then _ else 0)) = _
          simp only [show p ^ n - r₀ ≠ 0 by omega, false_and, ↓reduceIte, add_zero, smul_smul]
          rw [show (⟨p ^ n - r₀ + r₀ - 1, hcond.1⟩ : Fin (p ^ n)) =
            ⟨p ^ n - 1, Nat.sub_lt hp_pos zero_lt_one⟩ from Fin.ext hsum_eq, hsum_eq]
          rfl
        · intro s _ hsr₀; rw [LinearMap.map_smul]
          by_cases hs0 : s.val = 0
          · change _ • xuSimpleCirc k a b _ _ = 0; rw [xuSimpleCirc_basis hn a b]
            simp [show ¬ 1 ≤ s.val by omega, show p ^ n - r₀ ≠ 0 by omega]
          · by_cases hslt : s.val < r₀
            · rw [hr₀_min s.val s.isLt (by omega) hslt, zero_smul]
            · have hsgt : r₀ < s.val := by
                have hne_val : s.val ≠ r₀ := fun heq ↦ hsr₀ (Fin.ext heq); omega
              change _ • xuSimpleCirc k a b _ _ = 0; rw [xuSimpleCirc_basis hn a b]
              simp [show ¬ ((p ^ n - r₀) + s.val - 1 < p ^ n) by omega,
                show p ^ n - r₀ ≠ 0 by omega]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have htop_mem : DividedPowerAlg.topBasis k hp_pos ∈ I := by
        have hmem := hI_left (e (p ^ n - r₀) hpr_lt) w hwI
        rw [hprod] at hmem
        have hne_c : w.coeff ⟨r₀, hr₀_lt⟩ * (Nat.choose (p ^ n - 1) (r₀ - 1) : k) ≠ 0 :=
          mul_ne_zero hwr₀_ne (choose_pow_sub_one_cast_ne_zero (by omega))
        have hsmul := I.smul_mem
          (w.coeff ⟨r₀, hr₀_lt⟩ * (Nat.choose (p ^ n - 1) (r₀ - 1) : k))⁻¹ hmem
        rwa [inv_smul_smul₀ hne_c] at hsmul
      have he_pos_mem : ∀ (d : ℕ) (hd : d ≤ p ^ n - 2), e (p ^ n - 1 - d) (by omega) ∈ I := by
        intro d hd
        induction d with
        | zero => simpa [e, DividedPowerAlg.topBasis] using htop_mem
        | succ d ih =>
          have hstep := hI_left (e 0 hp_pos) _ (ih (by omega))
          have hidx : (⟨p ^ n - 1 - d, by omega⟩ : Fin (p ^ n)) =
              ⟨(p ^ n - 1 - (d + 1)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          change circ (e 0 hp_pos) (DividedPowerAlg.basis k ⟨p ^ n - 1 - d, _⟩) ∈ I at hstep
          rw [hidx] at hstep
          change circ (e 0 hp_pos) (e ((p ^ n - 1 - (d + 1)) + 1) _) ∈ I at hstep
          rwa [hcirc_e0_succ (p ^ n - 1 - (d + 1)) (by omega) (by omega)] at hstep
      have he1_mem : e 1 (by omega) ∈ I := by
        have h := he_pos_mem (p ^ n - 2) (le_refl _)
        have hidx : (⟨p ^ n - 1 - (p ^ n - 2), by omega⟩ : Fin (p ^ n)) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [e, hidx] using h
      have he0_mem : e 0 hp_pos ∈ I := by
        have h01 : circ (e 0 hp_pos) (e 1 (by omega)) =
            e 0 hp_pos + b • DividedPowerAlg.topBasis k hp_pos := by
          change xuSimpleCirc k a b _ _ = _
          rw [xuSimpleCirc_basis hn a b ⟨0, hp_pos⟩ ⟨1, by omega⟩]; simp [hp_pos, e]
        have hmem := hI_left (e 0 hp_pos) (e 1 (by omega)) he1_mem
        rw [h01] at hmem
        simpa using I.sub_mem hmem (I.smul_mem b htop_mem)
      refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
      rw [DividedPowerAlg.eq_sum_basis f]
      refine Submodule.sum_mem I fun r _ ↦ I.smul_mem (f.coeff r) ?_
      by_cases hr0 : r.val = 0
      · have hreq : r = ⟨0, hp_pos⟩ := Fin.ext hr0; simpa [e, hreq] using he0_mem
      · have hrlt := r.isLt
        have hreq : (⟨p ^ n - 1 - (p ^ n - 1 - r.val), by omega⟩ : Fin (p ^ n)) = r :=
          Fin.ext (by dsimp; omega)
        simpa [e, hreq] using he_pos_mem (p ^ n - 1 - r.val) (by omega)

end Example213

/-! ### 2. Proposition 2.12 Model Family `SimpleChar3Alg` in Characteristic `3` -/

/-- Model `3`-dimensional commutative associative `k`-algebra `k y_{-1} ⊕ k y_0 ⊕ k y_1` of
Proposition 2.12 (lines 955–963), parameterized by `k₁ : kˣ` and `k₂, k₃ : k`. -/
@[ext]
structure SimpleChar3Alg (k : Type*) [Monoid k] (k₁ : kˣ) (k₂ k₃ : k) where
  /-- Coefficient of `y_{-1}`. -/
  ym1 : k
  /-- Coefficient of `y_0`. -/
  y0 : k
  /-- Coefficient of `y_1`. -/
  y1 : k

namespace SimpleChar3Alg

section RingStructure

variable {k : Type*} [Field k] {k₁ : kˣ} {k₂ k₃ : k}

instance instZero : Zero (SimpleChar3Alg k k₁ k₂ k₃) := ⟨⟨0, 0, 0⟩⟩
instance instOne : One (SimpleChar3Alg k k₁ k₂ k₃) :=
  ⟨⟨(k₁ : k)⁻¹, -((k₁ : k)⁻¹ ^ 2 * k₂), -((k₁ : k)⁻¹ ^ 2 * k₃ + (k₁ : k)⁻¹ ^ 3 * k₂ ^ 2)⟩⟩
instance instAdd : Add (SimpleChar3Alg k k₁ k₂ k₃) :=
  ⟨fun u v ↦ ⟨u.ym1 + v.ym1, u.y0 + v.y0, u.y1 + v.y1⟩⟩
instance instNeg : Neg (SimpleChar3Alg k k₁ k₂ k₃) := ⟨fun u ↦ ⟨-u.ym1, -u.y0, -u.y1⟩⟩
instance instSub : Sub (SimpleChar3Alg k k₁ k₂ k₃) :=
  ⟨fun u v ↦ ⟨u.ym1 - v.ym1, u.y0 - v.y0, u.y1 - v.y1⟩⟩
instance instMul : Mul (SimpleChar3Alg k k₁ k₂ k₃) :=
  ⟨fun u v ↦
    ⟨(k₁ : k) * u.ym1 * v.ym1,
      k₂ * u.ym1 * v.ym1 + (k₁ : k) * (u.ym1 * v.y0 + u.y0 * v.ym1),
      k₃ * u.ym1 * v.ym1 - k₂ * (u.ym1 * v.y0 + u.y0 * v.ym1) +
        (k₁ : k) * (u.ym1 * v.y1 + u.y1 * v.ym1 - u.y0 * v.y0)⟩⟩

@[simp] theorem zero_ym1 : (0 : SimpleChar3Alg k k₁ k₂ k₃).ym1 = 0 := by rfl
@[simp] theorem zero_y0 : (0 : SimpleChar3Alg k k₁ k₂ k₃).y0 = 0 := by rfl
@[simp] theorem zero_y1 : (0 : SimpleChar3Alg k k₁ k₂ k₃).y1 = 0 := by rfl
@[simp] theorem one_ym1 : (1 : SimpleChar3Alg k k₁ k₂ k₃).ym1 = (k₁ : k)⁻¹ := by rfl
@[simp] theorem one_y0 : (1 : SimpleChar3Alg k k₁ k₂ k₃).y0 = -((k₁ : k)⁻¹ ^ 2 * k₂) := by rfl
@[simp] theorem one_y1 :
    (1 : SimpleChar3Alg k k₁ k₂ k₃).y1 = -((k₁ : k)⁻¹ ^ 2 * k₃ + (k₁ : k)⁻¹ ^ 3 * k₂ ^ 2) := by rfl
@[simp] theorem add_ym1 (u v : SimpleChar3Alg k k₁ k₂ k₃) : (u + v).ym1 = u.ym1 + v.ym1 := by rfl
@[simp] theorem add_y0 (u v : SimpleChar3Alg k k₁ k₂ k₃) : (u + v).y0 = u.y0 + v.y0 := by rfl
@[simp] theorem add_y1 (u v : SimpleChar3Alg k k₁ k₂ k₃) : (u + v).y1 = u.y1 + v.y1 := by rfl
@[simp] theorem neg_ym1 (u : SimpleChar3Alg k k₁ k₂ k₃) : (-u).ym1 = -u.ym1 := by rfl
@[simp] theorem neg_y0 (u : SimpleChar3Alg k k₁ k₂ k₃) : (-u).y0 = -u.y0 := by rfl
@[simp] theorem neg_y1 (u : SimpleChar3Alg k k₁ k₂ k₃) : (-u).y1 = -u.y1 := by rfl
@[simp] theorem sub_ym1 (u v : SimpleChar3Alg k k₁ k₂ k₃) : (u - v).ym1 = u.ym1 - v.ym1 := by rfl
@[simp] theorem sub_y0 (u v : SimpleChar3Alg k k₁ k₂ k₃) : (u - v).y0 = u.y0 - v.y0 := by rfl
@[simp] theorem sub_y1 (u v : SimpleChar3Alg k k₁ k₂ k₃) : (u - v).y1 = u.y1 - v.y1 := by rfl
@[simp] theorem mul_ym1 (u v : SimpleChar3Alg k k₁ k₂ k₃) :
    (u * v).ym1 = (k₁ : k) * u.ym1 * v.ym1 := by rfl
@[simp] theorem mul_y0 (u v : SimpleChar3Alg k k₁ k₂ k₃) :
    (u * v).y0 = k₂ * u.ym1 * v.ym1 + (k₁ : k) * (u.ym1 * v.y0 + u.y0 * v.ym1) := by rfl
@[simp] theorem mul_y1 (u v : SimpleChar3Alg k k₁ k₂ k₃) :
    (u * v).y1 = k₃ * u.ym1 * v.ym1 - k₂ * (u.ym1 * v.y0 + u.y0 * v.ym1) +
      (k₁ : k) * (u.ym1 * v.y1 + u.y1 * v.ym1 - u.y0 * v.y0) := by rfl

/-- Commutative ring structure on `SimpleChar3Alg k k₁ k₂ k₃`. -/
instance instCommRing : CommRing (SimpleChar3Alg k k₁ k₂ k₃) where
  zero := 0; one := 1; add := (· + ·); neg := Neg.neg; sub := (· - ·); mul := (· * ·)
  nsmul s u := ⟨s • u.ym1, s • u.y0, s • u.y1⟩; zsmul s u := ⟨s • u.ym1, s • u.y0, s • u.y1⟩
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ s _ := by ext <;> exact succ_nsmul _ s
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' s _ := by ext <;> exact SubNegMonoid.zsmul_succ' s _
  zsmul_neg' s _ := by ext <;> exact SubNegMonoid.zsmul_neg' s _
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp [add_comm]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by
    have hk : (k₁ : k) ≠ 0 := k₁.ne_zero
    ext <;> simp only [mul_ym1, mul_y0, mul_y1, one_ym1, one_y0, one_y1] <;> field_simp <;> ring
  mul_one _ := by
    have hk : (k₁ : k) ≠ 0 := k₁.ne_zero
    ext <;> simp only [mul_ym1, mul_y0, mul_y1, one_ym1, one_y0, one_y1] <;> field_simp <;> ring
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

/-- `k`-algebra structure on `SimpleChar3Alg k k₁ k₂ k₃`. -/
instance instAlgebra : Algebra k (SimpleChar3Alg k k₁ k₂ k₃) where
  smul c u := ⟨c * u.ym1, c * u.y0, c * u.y1⟩
  algebraMap :=
    { toFun := fun c ↦
        ⟨c * (k₁ : k)⁻¹, -(c * ((k₁ : k)⁻¹ ^ 2 * k₂)),
          -(c * ((k₁ : k)⁻¹ ^ 2 * k₃ + (k₁ : k)⁻¹ ^ 3 * k₂ ^ 2))⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by
        have hk : (k₁ : k) ≠ 0 := k₁.ne_zero
        ext <;> simp only [mul_ym1, mul_y0, mul_y1] <;> field_simp <;> ring
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp only [add_ym1, add_y0, add_y1] <;> ring }
  commutes' _ _ := mul_comm _ _
  smul_def' c u := by
    have hk : (k₁ : k) ≠ 0 := k₁.ne_zero
    let sc : SimpleChar3Alg k k₁ k₂ k₃ :=
      ⟨c * (k₁ : k)⁻¹, -(c * ((k₁ : k)⁻¹ ^ 2 * k₂)),
        -(c * ((k₁ : k)⁻¹ ^ 2 * k₃ + (k₁ : k)⁻¹ ^ 3 * k₂ ^ 2))⟩
    ext
    · change c * u.ym1 = (sc * u).ym1; simp only [mul_ym1, sc]; field_simp
    · change c * u.y0 = (sc * u).y0; simp only [mul_y0, sc]; field_simp; ring
    · change c * u.y1 = (sc * u).y1; simp only [mul_y1, sc]; field_simp; ring

@[simp] theorem smul_ym1 (c : k) (u : SimpleChar3Alg k k₁ k₂ k₃) :
    (c • u).ym1 = c * u.ym1 := by rfl
@[simp] theorem smul_y0 (c : k) (u : SimpleChar3Alg k k₁ k₂ k₃) :
    (c • u).y0 = c * u.y0 := by rfl
@[simp] theorem smul_y1 (c : k) (u : SimpleChar3Alg k k₁ k₂ k₃) :
    (c • u).y1 = c * u.y1 := by rfl

/-- Basis element `y_{-1}` of `SimpleChar3Alg k k₁ k₂ k₃`. -/
def basisYm1 : SimpleChar3Alg k k₁ k₂ k₃ := ⟨1, 0, 0⟩
/-- Basis element `y_0` of `SimpleChar3Alg k k₁ k₂ k₃`. -/
def basisY0 : SimpleChar3Alg k k₁ k₂ k₃ := ⟨0, 1, 0⟩
/-- Basis element `y_1` of `SimpleChar3Alg k k₁ k₂ k₃`. -/
def basisY1 : SimpleChar3Alg k k₁ k₂ k₃ := ⟨0, 0, 1⟩

@[simp] theorem basisY1_mul_basisY1 : (basisY1 : SimpleChar3Alg k k₁ k₂ k₃) * basisY1 = 0 := by
  ext <;> simp [basisY1]

theorem basisY1_ne_zero : (basisY1 : SimpleChar3Alg k k₁ k₂ k₃) ≠ 0 := fun h ↦ by
  have hc := congrArg SimpleChar3Alg.y1 h; simp [basisY1] at hc

/-- `k`-linear equivalence between `SimpleChar3Alg k k₁ k₂ k₃` and `k × k × k`. -/
def linearEquivProd : SimpleChar3Alg k k₁ k₂ k₃ ≃ₗ[k] k × k × k where
  toFun u := (u.ym1, u.y0, u.y1)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- `SimpleChar3Alg k k₁ k₂ k₃` has `k`-dimension `3`. -/
theorem finrank : Module.finrank k (SimpleChar3Alg k k₁ k₂ k₃) = 3 := by
  rw [linearEquivProd.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

/-- Finite-dimensionality instance for `SimpleChar3Alg k k₁ k₂ k₃`. -/
instance instFiniteDimensional :
    FiniteDimensional k (SimpleChar3Alg k k₁ k₂ k₃) :=
  FiniteDimensional.of_injective linearEquivProd.toLinearMap linearEquivProd.injective

/-- `k`-linear equivalence from `DividedPowerAlg k 3 1` to `SimpleChar3Alg k k₁ k₂ k₃`. -/
def equivFromDividedPower :
    DividedPowerAlg k 3 1 ≃ₗ[k] SimpleChar3Alg k k₁ k₂ k₃ where
  toFun f := ⟨f.coeff ⟨0, by decide⟩, f.coeff ⟨1, by decide⟩, f.coeff ⟨2, by decide⟩⟩
  invFun u := ⟨fun m ↦ match m.val with | 0 => u.ym1 | 1 => u.y0 | _ => u.y1⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv f := by ext ⟨m, hm⟩; match m, hm with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  right_inv _ := by rfl

end RingStructure

end SimpleChar3Alg

/-- Proposition 2.12 (line 960): The Novikov product `∘` on `SimpleChar3Alg k k₁ k₂ k₃`. -/
def xuSimpleCirc3 (k : Type*) [Field k] {k₁ : kˣ} {k₂ k₃ : k} (a b : k) :
    SimpleChar3Alg k k₁ k₂ k₃ →ₗ[k] SimpleChar3Alg k k₁ k₂ k₃ →ₗ[k]
      SimpleChar3Alg k k₁ k₂ k₃ :=
  LinearMap.mk₂ k
    (fun u v ↦ ⟨u.ym1 * v.y0, u.y0 * v.y0 + u.ym1 * v.y1,
      a * u.ym1 * v.ym1 + b * u.ym1 * v.y0 + u.y1 * v.y0 + 2 * u.y0 * v.y1⟩)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

@[simp] theorem xuSimpleCirc3_apply {k : Type*} [Field k] {k₁ : kˣ} {k₂ k₃ : k}
    (a b : k) (u v : SimpleChar3Alg k k₁ k₂ k₃) :
    xuSimpleCirc3 k (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) a b u v =
      ⟨u.ym1 * v.y0, u.y0 * v.y0 + u.ym1 * v.y1,
        a * u.ym1 * v.ym1 + b * u.ym1 * v.y0 + u.y1 * v.y0 + 2 * u.y0 * v.y1⟩ := by rfl

/-- Proposition 2.12: `(SimpleChar3Alg k k₁ k₂ k₃, ·, xuSimpleCirc3 k a b)` is a JNPA in
characteristic `3`. -/
theorem isJacobiNovikovPoisson_xuSimpleCirc3 {k : Type*} [Field k] [CharP k 3]
    {k₁ : kˣ} {k₂ k₃ : k} (a b : k) :
    IsJacobiNovikovPoisson (xuSimpleCirc3 k (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) a b) := by
  have hchar3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hk : (k₁ : k) ≠ 0 := k₁.ne_zero
  rw [isJacobiNovikovPoisson_iff]
  refine ⟨(isNovikov_iff _).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · ext <;> simp only [SimpleChar3Alg.sub_ym1, SimpleChar3Alg.sub_y0, SimpleChar3Alg.sub_y1,
      xuSimpleCirc3_apply]
    · ring
    · ring
    · linear_combination
        (-x.y1 * y.ym1 * z.y1 + x.ym1 * y.y1 * z.y1 - b * x.y0 * y.ym1 * z.y0 +
          b * x.ym1 * y.y0 * z.y0 - a * x.y0 * y.ym1 * z.ym1 + a * x.ym1 * y.y0 * z.ym1) * hchar3
  · ext <;> simp <;> ring
  · ext <;> simp only [SimpleChar3Alg.mul_ym1, SimpleChar3Alg.mul_y0, SimpleChar3Alg.mul_y1,
      xuSimpleCirc3_apply]
    · ring
    · ring
    · linear_combination (k₂ * x.ym1 * y.ym1 * z.y1 + (k₁ : k) * x.y0 * y.ym1 * z.y1) * hchar3
  · ext <;> simp only [SimpleChar3Alg.mul_ym1, SimpleChar3Alg.mul_y0, SimpleChar3Alg.mul_y1,
      SimpleChar3Alg.add_ym1, SimpleChar3Alg.add_y0, SimpleChar3Alg.add_y1,
      SimpleChar3Alg.sub_ym1, SimpleChar3Alg.sub_y0, SimpleChar3Alg.sub_y1,
      SimpleChar3Alg.one_ym1, SimpleChar3Alg.one_y0, SimpleChar3Alg.one_y1, xuSimpleCirc3_apply] <;>
      field_simp
    · ring
    · linear_combination
        -((k₁ : k) * k₂ * x.y0 * y.ym1 * z.ym1 + (k₁ : k) * k₂ * x.ym1 * y.y0 * z.ym1 +
          k₂ ^ 2 * x.ym1 * y.ym1 * z.ym1 + (k₁ : k) ^ 2 * x.y0 * y.y0 * z.ym1) * hchar3
    · linear_combination
        ((k₁ : k) ^ 2 * k₂ * x.y0 * y.y0 * z.ym1 + (k₁ : k) * k₂ ^ 2 * x.y0 * y.ym1 * z.ym1 +
          (k₁ : k) * k₂ ^ 2 * x.ym1 * y.y0 * z.ym1 + k₂ ^ 3 * x.ym1 * y.ym1 * z.ym1) * hchar3

/-- Proposition 2.12: `(SimpleChar3Alg k k₁ k₂ k₃, xuSimpleCirc3 k a b)` is simple in char `3`. -/
theorem isSimpleBilin_xuSimpleCirc3 {k : Type*} [Field k] [CharP k 3]
    {k₁ : kˣ} {k₂ k₃ : k} (a b : k) :
    IsSimpleBilin (xuSimpleCirc3 k (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) a b) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : DividedPowerAlg k 3 1 ≃ₗ[k] SimpleChar3Alg k k₁ k₂ k₃ :=
    SimpleChar3Alg.equivFromDividedPower
  refine (isSimpleBilin_xuSimpleCirc (k := k) (p := 3) (n := 1) (by omega) (le_refl 1) a b
    |>.of_linearEquiv e ?_)
  intro f g
  have hexp : ∀ h : DividedPowerAlg k 3 1,
      h = h.coeff ⟨0, by decide⟩ • DividedPowerAlg.basis k ⟨0, by decide⟩ +
        h.coeff ⟨1, by decide⟩ • DividedPowerAlg.basis k ⟨1, by decide⟩ +
        h.coeff ⟨2, by decide⟩ • DividedPowerAlg.basis k ⟨2, by decide⟩ := fun h ↦ by
    ext ⟨m, hm⟩; match m, hm with | 0, _ => simp | 1, _ => simp | 2, _ => simp
  conv_lhs => rw [hexp f, hexp g]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    xuSimpleCirc_basis (le_refl 1) a b]
  ext <;> simp [e, SimpleChar3Alg.equivFromDividedPower, DividedPowerAlg.topBasis] <;> ring

/-! ### 3. Counterexample to Proposition 2.12 Over Non-Algebraically-Closed Fields (`char k = 3`) -/

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The Artin-Schreier cubic polynomial `X^3 - X + 1` over `ZMod 3`. -/
noncomputable def char3IrredCubic : Polynomial (ZMod 3) :=
  Polynomial.X ^ 3 - Polynomial.X + 1

/-- `X^3 - X + 1` is monic over `ZMod 3`. -/
theorem monic_char3IrredCubic : char3IrredCubic.Monic := by
  unfold char3IrredCubic; monicity!

/-- `X^3 - X + 1` has degree `3` over `ZMod 3`. -/
theorem natDegree_char3IrredCubic : char3IrredCubic.natDegree = 3 := by
  unfold char3IrredCubic; compute_degree!

/-- `X^3 - X + 1` is irreducible over `ZMod 3`. -/
theorem irreducible_char3IrredCubic : Irreducible char3IrredCubic := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_char3IrredCubic]; decide) fun x hx ↦ ?_
  rw [Polynomial.IsRoot.def, char3IrredCubic, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hx
  fin_cases x <;> revert hx <;> decide

local instance instFactIrreducibleChar3IrredCubic : Fact (Irreducible char3IrredCubic) :=
  ⟨irreducible_char3IrredCubic⟩

/-- The `3`-dimensional cubic field extension `AdjoinRoot (X^3 - X + 1)` over `ZMod 3`. -/
abbrev Char3CubicFieldAlg : Type :=
  AdjoinRoot char3IrredCubic

/-- `Char3CubicFieldAlg` has `ZMod 3`-dimension `3`. -/
theorem finrank_char3CubicFieldAlg : Module.finrank (ZMod 3) Char3CubicFieldAlg = 3 := by
  change Module.finrank (ZMod 3) (AdjoinRoot char3IrredCubic) = 3
  rw [(AdjoinRoot.powerBasis monic_char3IrredCubic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_char3IrredCubic]

/-- Counterexample to Proposition 2.12 as stated over an arbitrary field `k` of characteristic `3`:
over `k = ZMod 3`, `A = AdjoinRoot (X^3 - X + 1)` with `a ∘ b = a * b` (`P = 0, ξ = 1`) is a
`3`-dimensional JNPA with simple Novikov structure `(A, ∘)`, yet is not isomorphic to any
`(SimpleChar3Alg (ZMod 3) k₁ k₂ k₃, xuSimpleCirc3 (ZMod 3) a b)`. -/
theorem prop_simple_char3_counterexample :
    CharP (ZMod 3) 3 ∧
      Module.finrank (ZMod 3) Char3CubicFieldAlg = 3 ∧
      IsJacobiNovikovPoisson (LinearMap.mul (ZMod 3) Char3CubicFieldAlg) ∧
      IsSimpleBilin (LinearMap.mul (ZMod 3) Char3CubicFieldAlg) ∧
      ∀ (k₁ : (ZMod 3)ˣ) (k₂ k₃ a b : ZMod 3),
        IsEmpty (JacobiNovikovPoissonEquiv (ZMod 3)
          (LinearMap.mul (ZMod 3) Char3CubicFieldAlg)
          (xuSimpleCirc3 (ZMod 3) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) a b)) := by
  refine ⟨ZMod.charP 3, finrank_char3CubicFieldAlg, ?_, ?_, ?_⟩
  · have heq : LinearMap.mul (ZMod 3) Char3CubicFieldAlg =
        shiftMul (1 : Char3CubicFieldAlg) (derivationJNPA 0) := by ext x y; simp
    rw [heq]; exact isJacobiNovikovPoisson_shiftMul_derivationJNPA 0 1
  · rw [isSimpleBilin_iff]
    refine ⟨⟨1, 1, by simp⟩, fun I hI ↦ ?_⟩
    rw [isBilinIdeal_iff] at hI; classical
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨z, hzI, hzne⟩ : ∃ z ∈ I, z ≠ 0 := by
        by_contra hall; apply hbot; ext x; simp only [Submodule.mem_bot]
        exact ⟨fun hx ↦ by_contra fun hx0 ↦ hall ⟨x, hx, hx0⟩, fun hx ↦ hx ▸ I.zero_mem⟩
      refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
      have hmem := hI.1 (x * z⁻¹) z hzI
      change (x * z⁻¹) * z ∈ I at hmem
      rwa [mul_assoc, inv_mul_cancel₀ hzne, mul_one] at hmem
  · intro k₁ k₂ k₃ a b
    refine ⟨fun e ↦ ?_⟩
    let w : Char3CubicFieldAlg :=
      e.toAlgEquiv.symm (SimpleChar3Alg.basisY1 (k := ZMod 3) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃))
    have hw_ne : w ≠ 0 := fun hw0 ↦
      SimpleChar3Alg.basisY1_ne_zero (k := ZMod 3) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) <| by
        simpa [w] using congrArg e.toAlgEquiv hw0
    have hw_sq : w * w = 0 := e.toAlgEquiv.injective (by simp [w])
    exact mul_self_ne_zero.mpr hw_ne hw_sq

/-! ### 4. Repaired Proposition 2.12 Over Algebraically Closed Fields of Characteristic `3` -/

section ClassificationChar3

private theorem exists_nilpotent_of_no_idempotent {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] (hdim : Module.finrank k A = 3)
    (hno_idem : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (u : A) :
    ∃ c : k, (u - algebraMap k A c) ^ 3 = 0 := by
  have _ : Module.Finite k A := Module.finite_of_finrank_pos (by omega)
  have _ : Nontrivial A :=
    ⟨⟨0, 1, fun h01 ↦ by
      have _ : Subsingleton A := subsingleton_of_zero_eq_one h01
      have h0 : Module.finrank k A = 0 := Module.finrank_zero_of_subsingleton; omega⟩⟩
  have hu_int : _root_.IsIntegral k u := Algebra.IsIntegral.isIntegral u
  let p : Polynomial k := minpoly k u
  have hp_monic : p.Monic := minpoly.monic hu_int
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_deg_pos : 0 < p.natDegree := minpoly.natDegree_pos hu_int
  have hp_deg_le : p.natDegree ≤ 3 := hdim ▸ minpoly.natDegree_le u
  have hp_deg_ne : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp_ne]; exact_mod_cast hp_deg_pos.ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hp_deg_ne
  obtain ⟨q, hq_eq, hq_ndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp_ne c
  set r := p.rootMultiplicity c
  let g : Polynomial k := (Polynomial.X - Polynomial.C c) ^ r
  have hg_monic : g.Monic := (Polynomial.monic_X_sub_C c).pow r
  have hr_pos : 0 < r := (Polynomial.rootMultiplicity_pos hp_ne).mpr hc
  have hg_deg : g.natDegree = r := by simp [g, Polynomial.natDegree_pow]
  have hq_monic : q.Monic := hg_monic.of_mul_monic_left (hq_eq ▸ hp_monic)
  have hq_eq_one : q = 1 := by
    by_contra hq_ne1
    have hq_deg_pos : 0 < q.natDegree := by
      by_contra h0
      exact hq_ne1 (Polynomial.eq_one_of_monic_natDegree_zero hq_monic (by omega))
    have hcop : IsCoprime g q :=
      ((Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr hq_ndvd).pow_left
    rcases hcop with ⟨a, b, hab⟩
    let e : A := Polynomial.aeval u (a * g)
    have hmul0 : Polynomial.aeval u g * Polynomial.aeval u q = 0 := by
      rw [← map_mul, show g * q = p from hq_eq.symm, minpoly.aeval k u]
    have hab_eval : e + Polynomial.aeval u (b * q) = 1 := by
      simpa only [map_add, map_one, e] using congrArg (Polynomial.aeval u) hab
    have he_idem : e * e = e := by
      have hprod0 : e * Polynomial.aeval u (b * q) = 0 := by
        simp only [e, map_mul]
        calc Polynomial.aeval u a * Polynomial.aeval u g *
              (Polynomial.aeval u b * Polynomial.aeval u q)
            = Polynomial.aeval u a * Polynomial.aeval u b *
              (Polynomial.aeval u g * Polynomial.aeval u q) := by ring
          _ = 0 := by rw [hmul0, mul_zero]
      calc e * e = e * (1 - Polynomial.aeval u (b * q)) := by
            congr 1; rw [← hab_eval]; abel
        _ = e - e * Polynomial.aeval u (b * q) := by ring
        _ = e := by rw [hprod0, sub_zero]
    have hdeg_eq : p.natDegree = g.natDegree + q.natDegree := by
      rw [hq_eq, Polynomial.natDegree_mul hg_monic.ne_zero hq_monic.ne_zero]
    rcases hno_idem e he_idem with he0 | he1
    · have hbq1 : Polynomial.aeval u (b * q) = 1 := by rw [← hab_eval, he0, zero_add]
      have hr_eval : Polynomial.aeval u g = 0 := by
        have hq_mul : Polynomial.aeval u (b * q) * Polynomial.aeval u g = 0 := by
          simp only [map_mul]
          calc Polynomial.aeval u b * Polynomial.aeval u q * Polynomial.aeval u g
              = Polynomial.aeval u b * (Polynomial.aeval u g * Polynomial.aeval u q) := by ring
            _ = 0 := by rw [hmul0, mul_zero]
        rw [← one_mul (Polynomial.aeval u g), ← hbq1, hq_mul]
      have hdeg : p.natDegree ≤ g.natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd k u hr_eval) hg_monic.ne_zero
      omega
    · have hq0 : Polynomial.aeval u q = 0 := by
        have h1 : e * Polynomial.aeval u q = 0 := by
          simp only [e, map_mul]
          calc Polynomial.aeval u a * Polynomial.aeval u g * Polynomial.aeval u q
              = Polynomial.aeval u a * (Polynomial.aeval u g * Polynomial.aeval u q) := by ring
            _ = 0 := by rw [hmul0, mul_zero]
        simpa only [he1, one_mul] using h1
      have hdeg : p.natDegree ≤ q.natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd k u hq0) hq_monic.ne_zero
      omega
  refine ⟨c, ?_⟩
  have hp_pow : p = g := by rw [hq_eq, hq_eq_one, mul_one]
  have hr_le3 : r ≤ 3 := by have hdeg_r : p.natDegree = r := hp_pow ▸ hg_deg; omega
  have hu_r : (u - algebraMap k A c) ^ r = 0 := by
    have h : Polynomial.aeval u p = 0 := minpoly.aeval k u
    simpa [hp_pow, g] using h
  rw [show (3 : ℕ) = r + (3 - r) by omega, pow_add, hu_r, zero_mul]

/-- Repaired Proposition 2.12: Over an algebraically closed field `k` of characteristic `3`, every
`3`-dimensional Jacobi Novikov-Poisson algebra `(A, ·, ∘)` whose Novikov algebra `(A, ∘)` is
simple is isomorphic to `(SimpleChar3Alg k k₁ k₂ k₃, ·, xuSimpleCirc3 k a b)` for some
`k₁ : kˣ` and `k₂, k₃, a, b : k` (in fact with `k₁ = 1`). -/
theorem classification_3dim_simple_char3 {k A : Type*} [Field k] [IsAlgClosed k] [CharP k 3]
    [CommRing A] [Algebra k A] (hdim : Module.finrank k A = 3)
    (circ : A →ₗ[k] A →ₗ[k] A) (hjnpa : IsJacobiNovikovPoisson circ)
    (hsimple : IsSimpleBilin circ) :
    ∃ (k₁ : kˣ) (k₂ k₃ a b : k),
      Nonempty (JacobiNovikovPoissonEquiv k circ
        (xuSimpleCirc3 k (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) a b)) := by
  have _ : Module.Finite k A := Module.finite_of_finrank_pos (by omega)
  have hchar3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have h2ne : (2 : k) ≠ 0 := fun h20 ↦
    one_ne_zero (by linear_combination hchar3 - h20 : (1 : k) = 0)
  have h1ne : (1 : A) ≠ 0 := by
    intro h10; have _ : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    have h0 : Module.finrank k A = 0 := Module.finrank_zero_of_subsingleton; omega
  let P : Derivation k A A := derivationOfJNPA hjnpa
  let ξ : A := shiftOfJNPA circ
  have hcirc_eq : ∀ u v : A, circ u v = u * P v + ξ * u * v := fun u v ↦ by
    have h := congrArg (fun f : A →ₗ[k] A →ₗ[k] A ↦ f u v) hjnpa.eq_shiftMul_derivationOfJNPA
    simpa [P, ξ] using h
  -- Any proper nonzero ideal `I` of `A` preserved by `P` contradicts `IsSimpleBilin circ`.
  have hno_P_ideal : ∀ I : Submodule k A, (∀ a x, x ∈ I → a * x ∈ I) →
      (∀ x ∈ I, P x ∈ I) → I = ⊥ ∨ I = ⊤ := fun I hI_mul hI_P ↦ by
    refine ((isSimpleBilin_iff circ).mp hsimple).2 I
      ((isBilinIdeal_iff circ I).mpr ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩)
    · rw [hcirc_eq]; exact I.add_mem (hI_mul a _ (hI_P x hx)) (hI_mul (ξ * a) x hx)
    · rw [hcirc_eq]; exact I.add_mem (by rw [mul_comm]; exact hI_mul (P a) x hx)
        (by rw [show ξ * x * a = (ξ * a) * x by ring]; exact hI_mul (ξ * a) x hx)
  -- Step 1: `A` has no nontrivial idempotents.
  have hno_idem : ∀ e : A, e * e = e → e = 0 ∨ e = 1 := by
    intro e he
    have hPe_eq : P e = (2 : k) • (e * P e) := by
      have h := congrArg P he
      rw [P.leibniz, smul_eq_mul] at h; rw [two_smul]; linear_combination -h
    have hePe : e * P e = 0 := by
      have h := congrArg (e * ·) hPe_eq
      rw [mul_smul_comm, ← mul_assoc, he, two_smul] at h; linear_combination -h
    have hPe : P e = 0 := by rw [hPe_eq, hePe, smul_zero]
    let Ie : Submodule k A := LinearMap.range (LinearMap.mulLeft k e)
    have hIe_mul : ∀ a x, x ∈ Ie → a * x ∈ Ie := by
      rintro a _ ⟨y, rfl⟩; exact ⟨a * y, by change e * (a * y) = a * (e * y); ring⟩
    have hIe_P : ∀ x ∈ Ie, P x ∈ Ie := by
      rintro _ ⟨y, rfl⟩; refine ⟨P y, ?_⟩
      change e * P y = P (e * y); rw [P.leibniz, smul_eq_mul, hPe, smul_zero, add_zero]
    rcases hno_P_ideal Ie hIe_mul hIe_P with hbot | htop
    · left
      have he_mem : e ∈ Ie := ⟨1, by change e * 1 = e; exact mul_one e⟩
      rw [hbot, Submodule.mem_bot] at he_mem; exact he_mem
    · right
      have h1_mem : (1 : A) ∈ Ie := by rw [htop]; trivial
      rcases h1_mem with ⟨y, hy⟩; change e * y = 1 at hy
      calc e = e * (e * y) := by rw [hy, mul_one]
        _ = (e * e) * y := by rw [mul_assoc]
        _ = e * y := by rw [he]
        _ = 1 := hy
  -- Step 2: Nilpotent maximal ideal `m = {u : A | u^3 = 0}` satisfies `A = k·1 + m`.
  have hchar3_A : (3 : A) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k A) hchar3
  have hadd_cube : ∀ u v : A, (u + v) ^ 3 = u ^ 3 + v ^ 3 := fun u v ↦ by
    linear_combination (u ^ 2 * v + u * v ^ 2) * hchar3_A
  let m : Submodule k A :=
    { carrier := {u : A | u ^ 3 = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by change (u + v) ^ 3 = 0; rw [hadd_cube, hu, hv, add_zero]
      smul_mem' := fun c {u} hu ↦ by change (c • u) ^ 3 = 0; rw [smul_pow, hu, smul_zero] }
  have hm_mul : ∀ a x, x ∈ m → a * x ∈ m := fun a x hx ↦ by
    change (a * x) ^ 3 = 0; rw [mul_pow, hx, mul_zero]
  have h1_not_m : (1 : A) ∉ m := fun h ↦ h1ne (by simpa [m] using h)
  have hm_ne_top : m ≠ ⊤ := fun htop ↦ h1_not_m (htop ▸ trivial)
  have hm_ne_bot : m ≠ ⊥ := by
    intro hbot
    have htop1 : Submodule.span k {(1 : A)} = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun u ↦ ?_
      rcases exists_nilpotent_of_no_idempotent hdim hno_idem u with ⟨c, hc⟩
      have hmem : u - algebraMap k A c ∈ m := hc
      rw [hbot, Submodule.mem_bot, sub_eq_zero, Algebra.algebraMap_eq_smul_one] at hmem
      rw [hmem]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have h1 := finrank_span_singleton (K := k) h1ne
    rw [htop1, finrank_top] at h1; omega
  -- Step 3: There exists `x ∈ m` with `x ^ 2 ≠ 0` (otherwise `m` is `P`-invariant).
  have hex_x : ∃ x ∈ m, x ^ 2 ≠ 0 := by
    by_contra hall
    have hsq0 : ∀ u ∈ m, u ^ 2 = 0 := fun u hu ↦ by_contra fun hne ↦ hall ⟨u, hu, hne⟩
    have hmul0 : ∀ u ∈ m, ∀ v ∈ m, u * v = 0 := fun u hu v hv ↦ by
      have h1 := hsq0 (u + v) (m.add_mem hu hv)
      have h2 := hsq0 u hu; have h3 := hsq0 v hv
      have h2uv : (2 : k) • (u * v) = 0 := by rw [two_smul]; linear_combination h1 - h2 - h3
      simpa [inv_smul_smul₀ h2ne] using congrArg ((2 : k)⁻¹ • ·) h2uv
    have hm_P : ∀ u ∈ m, P u ∈ m := fun u hu ↦ by
      rcases exists_nilpotent_of_no_idempotent hdim hno_idem (P u) with ⟨c, hc⟩
      have hw : P u - algebraMap k A c ∈ m := hc
      by_cases hu0 : u = 0
      · rw [hu0, map_zero]; exact m.zero_mem
      · have h2uPu : (2 : k) • (u * P u) = 0 := by
          have h := congrArg P (hsq0 u hu)
          rw [sq, P.leibniz, smul_eq_mul, map_zero] at h
          rw [two_smul]; linear_combination h
        have huPu : u * P u = 0 := by
          simpa [inv_smul_smul₀ h2ne] using congrArg ((2 : k)⁻¹ • ·) h2uPu
        have hcu : c • u = 0 := by
          have hmul := hmul0 u hu (P u - algebraMap k A c) hw
          rw [mul_sub, huPu, zero_sub, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
            mul_one] at hmul
          linear_combination -hmul
        simpa [(smul_eq_zero.mp hcu).resolve_right hu0] using hw
    exact (hno_P_ideal m hm_mul hm_P).elim hm_ne_bot hm_ne_top
  rcases hex_x with ⟨x, hx_m, hx2_ne⟩
  have hx3 : x ^ 3 = 0 := hx_m
  have hx_mul_x : x * x = x ^ 2 := (sq x).symm
  have hx_mul_x2 : x * x ^ 2 = 0 := by rw [← pow_succ', hx3]
  have hx2_mul_x : x ^ 2 * x = 0 := by rw [← pow_succ, hx3]
  have hx2_mul_x2 : x ^ 2 * x ^ 2 = 0 := by
    rw [← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_add, hx3, zero_mul]
  -- Step 4: `{1, x, x^2}` is a `k`-basis of `A`.
  let φ : (k × k × k) →ₗ[k] A :=
    { toFun := fun p ↦ p.1 • (1 : A) + p.2.1 • x + p.2.2 • x ^ 2
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c p ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]; rfl }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a0, a1, a2⟩ h0
    change a0 • (1 : A) + a1 • x + a2 • x ^ 2 = 0 at h0
    have ha0 : a0 = 0 := by
      have hm2 := congrArg (· * x ^ 2) h0
      simp only [add_mul, Algebra.smul_mul_assoc, one_mul, hx_mul_x2, hx2_mul_x2, smul_zero,
        add_zero, zero_mul] at hm2
      exact (smul_eq_zero.mp hm2).resolve_right hx2_ne
    subst ha0; simp only [zero_smul, zero_add] at h0
    have ha1 : a1 = 0 := by
      have hm1 := congrArg (· * x) h0
      simp only [add_mul, Algebra.smul_mul_assoc, hx2_mul_x, smul_zero, add_zero, zero_mul,
        hx_mul_x] at hm1
      exact (smul_eq_zero.mp hm1).resolve_right hx2_ne
    subst ha1; simp only [zero_smul, zero_add] at h0
    have ha2 : a2 = 0 := (smul_eq_zero.mp h0).resolve_right hx2_ne
    subst ha2; rfl
  have hφ_dim : Module.finrank k (k × k × k) = Module.finrank k A := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim]
  have hφ_surj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hφ_dim).mp hφ_inj
  -- Step 5: Expand `P x` and `ξ` in `{1, x, x^2}`; simplicity forces `c₀ ≠ 0`.
  rcases hφ_surj (P x) with ⟨⟨c₀, c₁, c₂⟩, hPx⟩
  change c₀ • (1 : A) + c₁ • x + c₂ • x ^ 2 = P x at hPx
  rcases hφ_surj ξ with ⟨⟨z₀, z₁, z₂⟩, hξ⟩
  have hPx2 : P (x ^ 2) = (2 * c₀) • x + (2 * c₁) • x ^ 2 := by
    rw [sq, P.leibniz, smul_eq_mul, ← hPx]
    simp only [mul_add, Algebra.mul_smul_comm, mul_one, hx_mul_x, hx_mul_x2, smul_zero, add_zero]
    rw [mul_smul, mul_smul, two_smul, two_smul]; abel
  have hc₀ : c₀ ≠ 0 := by
    intro hc0
    have hm_P : ∀ u ∈ m, P u ∈ m := by
      intro u hu
      rcases hφ_surj u with ⟨⟨u0, u1, u2⟩, hu_eq⟩
      change u0 • (1 : A) + u1 • x + u2 • x ^ 2 = u at hu_eq
      have hx2_m : x ^ 2 ∈ m := by rw [sq]; exact hm_mul x x hx_m
      have hu0 : u0 = 0 := by
        have hu_mem : u0 • (1 : A) ∈ m := by
          have h1 : u0 • (1 : A) = u - (u1 • x + u2 • x ^ 2) := by
            rw [← hu_eq]; abel
          rw [h1]; exact m.sub_mem hu (m.add_mem (m.smul_mem u1 hx_m) (m.smul_mem u2 hx2_m))
        have hcube : (u0 ^ 3) • (1 : A) = 0 := by
          have hc : (u0 • (1 : A)) ^ 3 = 0 := hu_mem
          rwa [smul_pow, one_pow] at hc
        exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hcube).resolve_right h1ne)
      rw [← hu_eq, hu0, zero_smul, zero_add, map_add, P.map_smul, P.map_smul, ← hPx, hc0,
        zero_smul, zero_add, hPx2]
      exact m.add_mem (m.smul_mem u1 (m.add_mem (m.smul_mem c₁ hx_m) (m.smul_mem c₂ hx2_m)))
        (m.smul_mem u2 (m.add_mem (m.smul_mem (2 * c₀) hx_m) (m.smul_mem (2 * c₁) hx2_m)))
    exact (hno_P_ideal m hm_mul hm_P).elim hm_ne_bot hm_ne_top
  -- Step 6: Construct the explicit `JacobiNovikovPoissonEquiv` from `SimpleChar3Alg` to `A`.
  let d : k := c₀⁻¹
  let α : k := -z₀ * d
  let β : k := (α * c₁ + z₀ * α + z₁) * d
  let k₂ : k := -z₀
  let k₃ : k := -(z₀ ^ 2) - c₀ * z₁
  let a_p : k := z₀ ^ 3 - c₁ ^ 2 * z₀ + c₀ * c₂ * z₀ + c₀ * c₁ * z₁ - c₀ ^ 2 * z₂
  let b_p : k := -(z₀ ^ 2) + c₁ ^ 2 - c₀ * z₁ - c₀ * c₂
  let ψ_lin : SimpleChar3Alg k 1 k₂ k₃ →ₗ[k] A :=
    { toFun := fun u ↦ φ (u.ym1, u.ym1 * α + u.y0 * d,
        u.ym1 * β + u.y0 * ((c₁ + z₀) * d ^ 2) - u.y1 * d ^ 2)
      map_add' := fun u v ↦ by
        rw [← map_add]; congr 1
        refine Prod.ext rfl (Prod.ext (by simp; ring) (by simp; ring))
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1
        refine Prod.ext rfl (Prod.ext (by simp; ring) (by simp; ring)) }
  have hψ_inj : Function.Injective ψ_lin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : (u.ym1, u.ym1 * α + u.y0 * d,
        u.ym1 * β + u.y0 * ((c₁ + z₀) * d ^ 2) - u.y1 * d ^ 2) = (0, 0, 0) :=
      hφ_inj (hu.trans φ.map_zero.symm)
    have h1 : u.ym1 = 0 := congrArg Prod.fst h0
    have h2 : u.ym1 * α + u.y0 * d = 0 := congrArg (fun p ↦ p.2.1) h0
    have h3 : u.ym1 * β + u.y0 * ((c₁ + z₀) * d ^ 2) - u.y1 * d ^ 2 = 0 :=
      congrArg (fun p ↦ p.2.2) h0
    have hd_ne : d ≠ 0 := inv_ne_zero hc₀
    have hy0 : u.y0 = 0 := by
      rw [h1, zero_mul, zero_add] at h2; exact (mul_eq_zero.mp h2).resolve_right hd_ne
    have hy1 : u.y1 = 0 := by
      rw [h1, hy0, zero_mul, zero_mul, add_zero, zero_sub, neg_eq_zero] at h3
      exact (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 hd_ne)
    exact SimpleChar3Alg.ext h1 hy0 hy1
  have hmul_φ : ∀ p q : k × k × k,
      φ p * φ q = φ (p.1 * q.1, p.1 * q.2.1 + p.2.1 * q.1,
        p.1 * q.2.2 + p.2.1 * q.2.1 + p.2.2 * q.1) := fun p q ↦ by
    change (p.1 • (1 : A) + p.2.1 • x + p.2.2 • x ^ 2) *
        (q.1 • (1 : A) + q.2.1 • x + q.2.2 • x ^ 2) =
      (p.1 * q.1) • (1 : A) + (p.1 * q.2.1 + p.2.1 * q.1) • x +
        (p.1 * q.2.2 + p.2.1 * q.2.1 + p.2.2 * q.1) • x ^ 2
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      one_mul, mul_one, hx_mul_x, hx_mul_x2, hx2_mul_x, hx2_mul_x2, smul_zero, add_zero]
    module
  have hP_φ : ∀ q : k × k × k,
      P (φ q) = φ (q.2.1 * c₀, q.2.1 * c₁ + 2 * q.2.2 * c₀, q.2.1 * c₂ + 2 * q.2.2 * c₁) :=
    fun q ↦ by
      change P (q.1 • (1 : A) + q.2.1 • x + q.2.2 • x ^ 2) = _
      rw [map_add, map_add, P.map_smul, P.map_smul, P.map_smul, P.map_one_eq_zero, smul_zero,
        zero_add, ← hPx, hPx2]
      change _ = (q.2.1 * c₀) • (1 : A) + (q.2.1 * c₁ + 2 * q.2.2 * c₀) • x +
        (q.2.1 * c₂ + 2 * q.2.2 * c₁) • x ^ 2
      module
  have hψ1 : ψ_lin 1 = 1 := by
    change φ ((1 : SimpleChar3Alg k 1 k₂ k₃).ym1, _, _) = 1
    simp only [SimpleChar3Alg.one_ym1, SimpleChar3Alg.one_y0, SimpleChar3Alg.one_y1,
      Units.val_one]
    have h1 : ((1 : k)⁻¹, (1 : k)⁻¹ * α + -(1⁻¹ ^ 2 * k₂) * d,
        (1 : k)⁻¹ * β + -(1⁻¹ ^ 2 * k₂) * ((c₁ + z₀) * d ^ 2) -
          -(1⁻¹ ^ 2 * k₃ + 1⁻¹ ^ 3 * k₂ ^ 2) * d ^ 2) = (1, 0, 0) := by
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · simp only [α, k₂, d]; ring
      · simp only [α, β, k₂, k₃, d]; field_simp; ring
    rw [h1]; simp [φ]
  let ψ_alg : SimpleChar3Alg k 1 k₂ k₃ →ₐ[k] A :=
    { toFun := ψ_lin
      map_one' := hψ1
      map_mul' := fun u v ↦ by
        change ψ_lin (u * v) = ψ_lin u * ψ_lin v
        simp only [ψ_lin, LinearMap.coe_mk, AddHom.coe_mk, hmul_φ]
        congr 1
        refine Prod.ext (by simp) (Prod.ext ?_ ?_)
        · simp only [SimpleChar3Alg.mul_ym1, SimpleChar3Alg.mul_y0, Units.val_one, α, k₂, d]
          field_simp; ring
        · simp only [SimpleChar3Alg.mul_ym1, SimpleChar3Alg.mul_y0, SimpleChar3Alg.mul_y1,
            Units.val_one, α, β, k₂, k₃, d]
          field_simp; ring
      map_zero' := ψ_lin.map_zero
      map_add' := ψ_lin.map_add
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, ψ_lin.map_smul, hψ1, Algebra.algebraMap_eq_smul_one] }
  have hψ_dim : Module.finrank k (SimpleChar3Alg k 1 k₂ k₃) = Module.finrank k A := by
    rw [SimpleChar3Alg.finrank, hdim]
  have hψ_bij : Function.Bijective ψ_alg :=
    ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ψ_alg.toLinearMap) hψ_dim).mp hψ_inj⟩
  let e_inv : SimpleChar3Alg k 1 k₂ k₃ ≃ₐ[k] A := AlgEquiv.ofBijective ψ_alg hψ_bij
  have he_circ : ∀ u v : SimpleChar3Alg k 1 k₂ k₃,
      e_inv (xuSimpleCirc3 k (k₁ := 1) (k₂ := k₂) (k₃ := k₃) a_p b_p u v) =
        circ (e_inv u) (e_inv v) := by
    intro u v
    change ψ_lin (xuSimpleCirc3 k a_p b_p u v) = circ (ψ_lin u) (ψ_lin v)
    rw [hcirc_eq, show ξ = φ (z₀, z₁, z₂) from hξ.symm]
    simp only [ψ_lin, LinearMap.coe_mk, AddHom.coe_mk, hP_φ, hmul_φ, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [xuSimpleCirc3_apply, Prod.fst_add, α, β, d]; field_simp; ring
    · simp only [xuSimpleCirc3_apply, Prod.snd_add, Prod.fst_add, α, β, d]
      field_simp
      linear_combination
        (u.ym1 * (v.ym1 * (-c₀ * z₁ + z₀ * (z₀ + c₁)) - v.y0 * (z₀ + c₁) + v.y1)) * hchar3
    · simp only [xuSimpleCirc3_apply, Prod.snd_add, α, β, a_p, b_p, d]
      field_simp
      linear_combination
        (u.ym1 * v.ym1 * (c₀ * (z₀ - c₁) * z₁ - z₀ * (z₀ ^ 2 - c₁ ^ 2)) +
          u.ym1 * v.y0 * (z₀ ^ 2 - c₁ ^ 2) + u.ym1 * v.y1 * c₁ +
          u.y0 * v.ym1 * (-c₀ * z₁ + z₀ * (z₀ + c₁)) - u.y0 * v.y0 * (z₀ + c₁)) * hchar3
  exact ⟨1, k₂, k₃, a_p, b_p, ⟨(JacobiNovikovPoissonEquiv.mk e_inv he_circ).symm⟩⟩

end ClassificationChar3

end Papers.arxiv_2602_12516
