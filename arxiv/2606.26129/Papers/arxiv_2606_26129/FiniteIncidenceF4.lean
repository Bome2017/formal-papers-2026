module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2606_26129.Defs
public import Papers.arxiv_2606_26129.FiniteIncidence

/-!
# Order-Two `𝔽₄` Model and Finite Triangle Example

Formalizes the concrete `𝔽₄` field realization and triangle calculation from Section 21 of the
source paper:

- Concrete four-element field `F4 = {0, 1, ω, ω²}` with `ω² + ω + 1 = 0` and Frobenius
  involution `a* = a²`.
- Example (A finite `𝔽_4` triangle calculation): three distinct anisotropic projective points
  `u = (0, 0, 1)`, `v = (1, 1, 1)`, `w = (1, 1, ω)` with `h(u, u) = h(v, v) = h(w, w) = 1`,
  vanishing pairwise Gram determinants and quadrances, and nonzero triple product
  `T_H(u, v, w) = 1`.
- Concrete non-vacuity witness `f4_concrete_witness` instantiating the order-two unital counts
  (`9` boundary points, `12` anisotropic poles) and the `𝔽_4` triangle invariants on `F4`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2606_26129

public section

section F4TriangleExample

/-- Concrete four-element field `𝔽₄ = {0, 1, ω, ω²}` with `ω² + ω + 1 = 0` and Frobenius
involution `a* = a²`. -/
inductive F4 : Type
  | zero | one | omega | omega2
  deriving DecidableEq, Repr

/-- Addition on `𝔽₄`. -/
def f4Add : F4 → F4 → F4
  | .zero, b => b | a, .zero => a
  | .one, .one => .zero | .one, .omega => .omega2 | .one, .omega2 => .omega
  | .omega, .one => .omega2 | .omega, .omega => .zero | .omega, .omega2 => .one
  | .omega2, .one => .omega | .omega2, .omega => .one | .omega2, .omega2 => .zero

/-- Multiplication on `𝔽₄`. -/
def f4Mul : F4 → F4 → F4
  | .zero, _ => .zero | _, .zero => .zero
  | .one, b => b | a, .one => a
  | .omega, .omega => .omega2 | .omega, .omega2 => .one
  | .omega2, .omega => .one | .omega2, .omega2 => .omega

/-- Multiplicative inverse on `𝔽₄` (sending `0` to `0`). -/
def f4Inv : F4 → F4
  | .zero => .zero | .one => .one | .omega => .omega2 | .omega2 => .omega

/-- Frobenius involution `a ↦ a²` on `𝔽₄`. -/
def f4Star : F4 → F4
  | .zero => .zero | .one => .one | .omega => .omega2 | .omega2 => .omega

theorem f4Add_assoc (a b c : F4) : f4Add (f4Add a b) c = f4Add a (f4Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f4Zero_add (a : F4) : f4Add .zero a = a := by cases a <;> rfl
theorem f4Neg_add (a : F4) : f4Add a a = .zero := by cases a <;> rfl
theorem f4Mul_assoc (a b c : F4) : f4Mul (f4Mul a b) c = f4Mul a (f4Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f4Mul_comm (a b : F4) : f4Mul a b = f4Mul b a := by cases a <;> cases b <;> rfl
theorem f4One_mul (a : F4) : f4Mul .one a = a := by cases a <;> rfl
theorem f4Mul_inv (a : F4) (ha : a ≠ .zero) : f4Mul a (f4Inv a) = .one := by
  cases a with | zero => exact absurd rfl ha | _ => rfl
theorem f4Inv_zero : f4Inv .zero = .zero := by rfl
theorem f4Left_distrib (a b c : F4) : f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

instance : Fintype F4 where
  elems := {.zero, .one, .omega, .omega2}
  complete x := by cases x <;> decide

instance : Field F4 :=
  let : Zero F4 := ⟨.zero⟩; let : One F4 := ⟨.one⟩; let : Add F4 := ⟨f4Add⟩
  let : Neg F4 := ⟨id⟩; let : Mul F4 := ⟨f4Mul⟩; let : Inv F4 := ⟨f4Inv⟩
  Field.ofMinimalAxioms F4 f4Add_assoc f4Zero_add f4Neg_add f4Mul_assoc f4Mul_comm
    f4One_mul f4Mul_inv f4Inv_zero f4Left_distrib ⟨.zero, .one, by decide⟩

theorem f4Star_invol (a : F4) : f4Star (f4Star a) = a := by cases a <;> rfl
theorem f4Star_mul (a b : F4) : f4Star (a * b) = f4Star b * f4Star a := by
  cases a <;> cases b <;> rfl
theorem f4Star_add (a b : F4) : f4Star (a + b) = f4Star a + f4Star b := by
  cases a <;> cases b <;> rfl

instance : StarRing F4 where
  star := f4Star
  star_involutive := f4Star_invol
  star_mul := f4Star_mul
  star_add := f4Star_add

theorem card_F4 : Fintype.card F4 = 4 := by rfl
theorem F4.star_eq_sq (a : F4) : star a = a ^ 2 := by rw [sq]; cases a <;> rfl
theorem F4.omega_sq_add_omega_add_one : F4.omega ^ 2 + F4.omega + 1 = 0 := by rw [sq]; rfl
theorem F4.star_omega : star F4.omega = F4.omega2 := by rfl
theorem F4.star_omega2 : star F4.omega2 = F4.omega := by rfl
theorem F4.omega_mul_omega2 : F4.omega * F4.omega2 = 1 := by rfl

/-- First triangle vector `u = (0, 0, 1)` in the `𝔽_4` triangle example. -/
def f4TriangleU (K : Type*) [Zero K] [One K] : Fin 3 → K := ![0, 0, 1]

/-- Second triangle vector `v = (1, 1, 1)` in the `𝔽_4` triangle example. -/
def f4TriangleV (K : Type*) [One K] : Fin 3 → K := ![1, 1, 1]

/-- Third triangle vector `w = (1, 1, ω)` in the `𝔽_4` triangle example. -/
def f4TriangleW {K : Type*} [One K] (ω : K) : Fin 3 → K := ![1, 1, ω]

variable {K : Type*} [Field K]

theorem f4TriangleU_ne_zero : f4TriangleU K ≠ 0 := fun h0 => one_ne_zero (congrFun h0 2)
theorem f4TriangleV_ne_zero : f4TriangleV K ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
theorem f4TriangleW_ne_zero (ω : K) : f4TriangleW ω ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)

private theorem orderTwo_omega_props [Fintype K] [StarRing K] (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ≠ 0 ∧ ω ≠ 1 ∧ star ω = ω ^ 2 ∧ star (ω ^ 2) = ω ∧ ω * ω ^ 2 = 1 ∧ ω ^ 2 * ω = 1 := by
  have h11 : (1 : K) + 1 = 0 := orderTwo_charTwo hcard
  have hω0 : ω ≠ 0 := fun h0 => by rw [h0] at hω; simp at hω
  have hω1 : ω ≠ 1 := fun h1 => by rw [h1] at hω; exact one_ne_zero (by linear_combination hω - h11)
  have hsω : star ω = ω ^ 2 := hstar ω
  have hnorm : ω * ω ^ 2 = 1 := by
    rw [← hsω, ← scalarNorm_def]; exact orderTwo_scalarNorm_eq_one hcard hstar hω0
  exact ⟨hω0, hω1, hsω, by rw [← hsω, star_star], hnorm, by rw [mul_comm, hnorm]⟩

/-- Example (A finite `𝔽_4` triangle calculation), Part 1: `u, v, w` represent three distinct
anisotropic projective points with `h(u, u) = h(v, v) = h(w, w) = 1`. -/
theorem f4Triangle_points [Fintype K] [StarRing K] (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    Projectivization.mk K (f4TriangleU K) f4TriangleU_ne_zero ≠
      Projectivization.mk K (f4TriangleV K) f4TriangleV_ne_zero ∧
    Projectivization.mk K (f4TriangleV K) f4TriangleV_ne_zero ≠
      Projectivization.mk K (f4TriangleW ω) (f4TriangleW_ne_zero ω) ∧
    Projectivization.mk K (f4TriangleW ω) (f4TriangleW_ne_zero ω) ≠
      Projectivization.mk K (f4TriangleU K) f4TriangleU_ne_zero ∧
    diagHermForm K (f4TriangleU K) (f4TriangleU K) = 1 ∧
    diagHermForm K (f4TriangleV K) (f4TriangleV K) = 1 ∧
    diagHermForm K (f4TriangleW ω) (f4TriangleW ω) = 1 := by
  have h11 : (1 : K) + 1 = 0 := orderTwo_charTwo hcard
  rcases orderTwo_omega_props hcard hstar hω with ⟨_, hω1, hsω, _, hnorm, _⟩
  refine ⟨?_, ?_, ?_, by simp [f4TriangleU, diagHermForm_apply],
    by simp [f4TriangleV, diagHermForm_apply, h11],
    by simp [f4TriangleW, diagHermForm_apply, h11, hsω, hnorm]⟩
  · intro heq; rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq with ⟨a, ha⟩
    have h0 := congrFun ha 0
    simp only [f4TriangleU, f4TriangleV, Pi.smul_apply, Matrix.cons_val_zero,
      Units.smul_def, smul_eq_mul, mul_one] at h0; exact a.ne_zero h0
  · intro heq; rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq with ⟨a, ha⟩
    have h0 := congrFun ha 0; have h2 := congrFun ha 2
    simp only [f4TriangleV, f4TriangleW, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val, Units.smul_def, smul_eq_mul, mul_one] at h0 h2
    rw [h0, one_mul] at h2; exact hω1 h2
  · intro heq; rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq with ⟨a, ha⟩
    have h0 := congrFun ha 0
    simp only [f4TriangleW, f4TriangleU, Pi.smul_apply, Matrix.cons_val_zero,
      Units.smul_def, smul_eq_mul, mul_zero] at h0; exact zero_ne_one h0

/-- Example (A finite `𝔽_4` triangle calculation), Part 2: forward and reverse Hermitian pairings,
vanishing pairwise Gram determinants and quadrances, and nonzero triple product `T_H(u, v, w) = 1`.
-/
theorem f4Triangle_invariants [Fintype K] [StarRing K] (hcard : Fintype.card K = 4)
    (hstar : ∀ a : K, star a = a ^ 2) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    let h := diagHermForm K; let u := f4TriangleU K; let v := f4TriangleV K
    let w := f4TriangleW ω
    h u v = 1 ∧ h v w = ω ^ 2 ∧ h w u = ω ∧
    h v u = 1 ∧ h w v = ω ∧ h u w = ω ^ 2 ∧
    gramDet2 h u v = 0 ∧ gramDet2 h v w = 0 ∧ gramDet2 h w u = 0 ∧
    quadrance h u v = 0 ∧ quadrance h v w = 0 ∧ quadrance h w u = 0 ∧
    tripleProduct h u v w = 1 ∧ tripleProduct h u v w ≠ 0 := by
  have h11 : (1 : K) + 1 = 0 := orderTwo_charTwo hcard
  have hneg1 : (-1 : K) = 1 := by rw [neg_eq_iff_add_eq_zero, h11]
  rcases orderTwo_omega_props hcard hstar hω with ⟨_, _, hsω, hsω2, hnorm, hnorm'⟩
  rcases f4Triangle_points hcard hstar hω with ⟨_, _, _, huu, hvv, hww⟩
  have huv : diagHermForm K (f4TriangleU K) (f4TriangleV K) = 1 := by
    simp [f4TriangleU, f4TriangleV, diagHermForm_apply]
  have hvw : diagHermForm K (f4TriangleV K) (f4TriangleW ω) = ω ^ 2 := by
    simp [f4TriangleV, f4TriangleW, diagHermForm_apply, h11, hsω]
  have hwu : diagHermForm K (f4TriangleW ω) (f4TriangleU K) = ω := by
    simp [f4TriangleW, f4TriangleU, diagHermForm_apply]
  have hvu : diagHermForm K (f4TriangleV K) (f4TriangleU K) = 1 := by
    rw [← (isHermitianForm_diagHermForm K).star_apply, huv, star_one]
  have hwv : diagHermForm K (f4TriangleW ω) (f4TriangleV K) = ω := by
    rw [← (isHermitianForm_diagHermForm K).star_apply, hvw, hsω2]
  have huw : diagHermForm K (f4TriangleU K) (f4TriangleW ω) = ω ^ 2 := by
    rw [← (isHermitianForm_diagHermForm K).star_apply, hwu, hsω]
  refine ⟨huv, hvw, hwu, hvu, hwv, huw,
    by rw [gramDet2_def, huu, hvv, huv, hvu]; ring,
    by rw [gramDet2_def, hvv, hww, hvw, hwv, hnorm']; ring,
    by rw [gramDet2_def, hww, huu, hwu, huw, hnorm]; ring,
    by rw [quadrance_def, pairInv_def, huu, hvv, huv, hvu]; simp,
    by rw [quadrance_def, pairInv_def, hvv, hww, hvw, hwv, hnorm']; simp,
    by rw [quadrance_def, pairInv_def, hww, huu, hwu, huw, hnorm]; simp,
    by rw [tripleProduct_def, huv, hvw, hwu, one_mul, hnorm', hneg1], ?_⟩
  rw [tripleProduct_def, huv, hvw, hwu, one_mul, hnorm', hneg1]; exact one_ne_zero

/-- Concrete instantiation on `F4` confirming non-vacuity of the order-two unital counts and the
`𝔽_4` triangle calculation. -/
theorem f4_concrete_witness :
    Nat.card (finiteBoundary (diagHermForm F4)) = 9 ∧
    Nat.card (finitePoles (diagHermForm F4)) = 12 ∧
    quadrance (diagHermForm F4) (f4TriangleU F4) (f4TriangleV F4) = 0 ∧
    quadrance (diagHermForm F4) (f4TriangleV F4) (f4TriangleW F4.omega) = 0 ∧
    quadrance (diagHermForm F4) (f4TriangleW F4.omega) (f4TriangleU F4) = 0 ∧
    tripleProduct (diagHermForm F4) (f4TriangleU F4) (f4TriangleV F4)
      (f4TriangleW F4.omega) = 1 := by
  have hinv := f4Triangle_invariants card_F4 F4.star_eq_sq F4.omega_sq_add_omega_add_one
  exact ⟨orderTwo_card_finiteBoundary card_F4 F4.star_eq_sq,
    orderTwo_card_finitePoles card_F4 F4.star_eq_sq,
    hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end F4TriangleExample

end

end Papers.arxiv_2606_26129
