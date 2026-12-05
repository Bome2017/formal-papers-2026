module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev and Nikita Gaevoy,
   "Intersection Theorems: A Potential Approach to Proof Complexity Lower Bounds",
   lipics-itcs-2026-8, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.8. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Proof Systems (`uSA`, `NS_q^*`, `SA_q`) and Theorem 37

This module formalizes Section 5.1 and Appendix B of the source paper on top of the upstream
squarefree twin-variable PCR encoding `Cslib.Logic.PL.CNF.toPCRPolys`:

* **Definition 33 (`uSA`)**: Unary Sherali–Adams refutations `∑ P_i h_i = c + J` with `c ≥ 1` and
  a conical junta `J` (nonnegative integer combination of monomials in literal variables).
* **Definition 35 (`NS_q^*`)**: Generalized Nullstellensatz refutations over `ZMod q` (`q ≥ 2`):
  `∑ P_i h_i ≡ c (mod q)` with `c ≠ 0` in `ZMod q`.
* **Definition 36 (`SA_q`)**: `q`-Sherali–Adams refutations `∑ P_i h_i = c + q • J'` with
  `1 ≤ c < q` and a conical junta `J'`.
* **Theorem 37 (`theorem37_saq_intersection`)**: `NS_q^* ⋏ uSA ≡ SA_q` for every `q ≥ 2`, with
  explicit bilinear unary size bound `≤ 8 * q * (S₁ + 1) * (S₂ + 1)`.
* **Compiling counterexample (`usa_literal_lhs_junta_refutes_empty`)**: shows that placing `+ J`
  on the LHS as literally printed in Definition 33 allows refuting the satisfiable empty CNF `[]`.
* **Concrete non-vacuity witness (`nonvacuity_algebraic_contradiction`)**: explicitly instantiates
  `uSA`, `NS_q^*`, and `SA_q` refutations on the contradictory 1-variable CNF `x ∧ ¬x`.

## Main definitions

* `Papers.lipics_itcs_2026_8.unaryNorm`, `IsConicalJunta`
* `Papers.lipics_itcs_2026_8.USARefutation`, `NSModQRefutation`, `SAQRefutation`

## Main results

* `Papers.lipics_itcs_2026_8.USARefutation.not_satisfiable`
* `Papers.lipics_itcs_2026_8.NSModQRefutation.not_satisfiable`
* `Papers.lipics_itcs_2026_8.SAQRefutation.not_satisfiable`
* `Papers.lipics_itcs_2026_8.usa_literal_lhs_junta_refutes_empty`
* `Papers.lipics_itcs_2026_8.theorem37_saq_intersection`
* `Papers.lipics_itcs_2026_8.nonvacuity_algebraic_contradiction`
-/

public section

namespace Papers.lipics_itcs_2026_8

open Cslib.Logic.PL MvPolynomial

/-! ### Unary norm and conical juntas over `ℤ` -/

/-- Unary size (`ℓ₁`-norm of integer coefficients) of a multivariate polynomial over `ℤ`. -/
noncomputable def unaryNorm {σ : Type*} (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs

/-- A polynomial in literal variables is a **conical junta** when every monomial coefficient is a
nonnegative integer. On Boolean twin-variable assignments (`Literal.toPolyAssignment ℤ σ`), every
monomial evaluates to `0` or `1`, so every conical junta evaluates to a nonnegative integer. -/
def IsConicalJunta {V : Type*} (J : MvPolynomial (Literal V) ℤ) : Prop :=
  ∀ m : Literal V →₀ ℕ, 0 ≤ J.coeff m

theorem unaryNorm_eq {σ : Type*} (p : MvPolynomial σ ℤ) :
    unaryNorm p = ∑ m ∈ p.support, (p.coeff m).natAbs := by rfl

theorem isConicalJunta_iff {V : Type*} (J : MvPolynomial (Literal V) ℤ) :
    IsConicalJunta J ↔ ∀ m : Literal V →₀ ℕ, 0 ≤ J.coeff m := by rfl

@[simp] theorem unaryNorm_zero {σ : Type*} : unaryNorm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [unaryNorm]

theorem unaryNorm_monomial {σ : Type*} (m : σ →₀ ℕ) (a : ℤ) :
    unaryNorm (monomial m a) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [unaryNorm]
  · simp [unaryNorm, MvPolynomial.support_monomial, ha]

theorem unaryNorm_C {σ : Type*} (a : ℤ) : unaryNorm (C a : MvPolynomial σ ℤ) = a.natAbs := by
  rw [MvPolynomial.C_apply, unaryNorm_monomial]

theorem unaryNorm_X {σ : Type*} (x : σ) : unaryNorm (X x : MvPolynomial σ ℤ) = 1 := by
  rw [MvPolynomial.X, unaryNorm_monomial]; rfl

theorem unaryNorm_neg {σ : Type*} (p : MvPolynomial σ ℤ) : unaryNorm (-p) = unaryNorm p := by
  classical
  simp only [unaryNorm, MvPolynomial.support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

private theorem unaryNorm_eq_sum_of_subset {σ : Type*} (p : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    unaryNorm p = ∑ m ∈ s, (p.coeff m).natAbs := by
  rw [unaryNorm]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  rfl

theorem unaryNorm_add_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    unaryNorm (p + q) ≤ unaryNorm p + unaryNorm q := by
  classical
  let s := p.support ∪ q.support
  have hp : unaryNorm p = ∑ m ∈ s, (p.coeff m).natAbs :=
    unaryNorm_eq_sum_of_subset p Finset.subset_union_left
  have hq : unaryNorm q = ∑ m ∈ s, (q.coeff m).natAbs :=
    unaryNorm_eq_sum_of_subset q Finset.subset_union_right
  have hpq : unaryNorm (p + q) = ∑ m ∈ s, ((p + q).coeff m).natAbs :=
    unaryNorm_eq_sum_of_subset (p + q) MvPolynomial.support_add
  rw [hp, hq, hpq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hc : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [hc]
  exact Int.natAbs_add_le _ _

theorem unaryNorm_sub_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    unaryNorm (p - q) ≤ unaryNorm p + unaryNorm q := by
  rw [sub_eq_add_neg]
  exact (unaryNorm_add_le p (-q)).trans (by rw [unaryNorm_neg])

theorem unaryNorm_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    unaryNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, unaryNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (unaryNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem unaryNorm_zsmul {σ : Type*} (a : ℤ) (p : MvPolynomial σ ℤ) :
    unaryNorm (a • p) = a.natAbs * unaryNorm p := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · have hsup : (a • p).support = p.support := by
      ext m
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul,
        mul_ne_zero_iff]
      exact and_iff_right ha
    rw [unaryNorm, hsup, unaryNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]

private theorem unaryNorm_monomial_mul_le {σ : Type*} (m : σ →₀ ℕ) (a : ℤ)
    (q : MvPolynomial σ ℤ) :
    unaryNorm (monomial m a * q) ≤ a.natAbs * unaryNorm q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum q]
  rw [Finset.mul_sum]
  refine (unaryNorm_sum_le q.support _).trans ?_
  rw [unaryNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [MvPolynomial.monomial_mul_monomial, unaryNorm_monomial, Int.natAbs_mul]

theorem unaryNorm_mul_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    unaryNorm (p * q) ≤ unaryNorm p * unaryNorm q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.sum_mul]
  refine (unaryNorm_sum_le p.support _).trans ?_
  rw [unaryNorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => unaryNorm_monomial_mul_le m (p.coeff m) q

/-- Conical juntas are closed under addition. -/
theorem IsConicalJunta.add {V : Type*} {J₁ J₂ : MvPolynomial (Literal V) ℤ}
    (h₁ : IsConicalJunta J₁) (h₂ : IsConicalJunta J₂) : IsConicalJunta (J₁ + J₂) := fun m => by
  have hc : (J₁ + J₂).coeff m = J₁.coeff m + J₂.coeff m := by simp
  rw [hc]; exact add_nonneg (h₁ m) (h₂ m)

/-- Conical juntas are closed under nonnegative integer scalar multiplication. -/
theorem IsConicalJunta.natCast_smul {V : Type*} (k : ℕ) {J : MvPolynomial (Literal V) ℤ}
    (hJ : IsConicalJunta J) : IsConicalJunta ((k : ℤ) • J) := fun m => by
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg k) (hJ m)

/-- Conical juntas are closed under multiplication. -/
theorem IsConicalJunta.mul {V : Type*} {J₁ J₂ : MvPolynomial (Literal V) ℤ}
    (h₁ : IsConicalJunta J₁) (h₂ : IsConicalJunta J₂) : IsConicalJunta (J₁ * J₂) := fun m => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (h₁ x.1) (h₂ x.2)

/-- Every conical junta evaluates to a nonnegative integer on every Boolean twin-variable
assignment. -/
theorem IsConicalJunta.eval_nonneg {V : Type*} {J : MvPolynomial (Literal V) ℤ}
    (hJ : IsConicalJunta J) (σ : V → Bool) :
    0 ≤ eval (Literal.toPolyAssignment ℤ σ) J := by
  conv_rhs => rw [MvPolynomial.as_sum J]
  rw [map_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  refine mul_nonneg (hJ m) ?_
  classical
  clear hJ
  induction m.support using Finset.induction with
  | empty => simp
  | @insert l s hl ih =>
    rw [Finset.prod_insert hl]
    refine mul_nonneg (pow_nonneg ?_ _) ih
    cases h : Literal.eval σ l <;> simp [Literal.toPolyAssignment, h]

/-! ### Connecting `φ.toPCRPolys ℤ` and `φ.toPCRPolys (ZMod q)` -/

private theorem map_toPCRPoly_int {V : Type*} [DecidableEq V] (R : Type*) [CommRing R]
    (c : Clause V) :
    MvPolynomial.map (Int.castRingHom R) (c.toPCRPoly ℤ) = c.toPCRPoly R := by
  rw [Clause.toPCRPoly_eq_prod, Clause.toPCRPoly_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => MvPolynomial.map_X _ _

private theorem map_complementAxiom_int {V : Type*} (R : Type*) [CommRing R] (v : V) :
    MvPolynomial.map (Int.castRingHom R) (PCR.complementAxiom v : MvPolynomial (Literal V) ℤ) =
      (PCR.complementAxiom v : MvPolynomial (Literal V) R) := by
  simp [PCR.complementAxiom]

private theorem map_boolAxiom_int {V : Type*} (R : Type*) [CommRing R] (l : Literal V) :
    MvPolynomial.map (Int.castRingHom R) (Algebraic.boolAxiom l : MvPolynomial (Literal V) ℤ) =
      (Algebraic.boolAxiom l : MvPolynomial (Literal V) R) := by
  simp [Algebraic.boolAxiom]

section PCRBridge

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Mapping the integer PCR polynomial list of `φ` through `Int.castRingHom R` yields the PCR
polynomial list of `φ` over any commutative ring `R`. -/
theorem map_toPCRPolys_int (R : Type*) [CommRing R] (φ : CNF V) :
    (φ.toPCRPolys ℤ).map (MvPolynomial.map (Int.castRingHom R)) = φ.toPCRPolys R := by
  simp only [CNF.toPCRPolys, PCR.axioms, Algebraic.boolAxioms, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun c _ => map_toPCRPoly_int R c
  · congr 1
    · exact List.map_congr_left fun v _ => map_complementAxiom_int R v
    · exact List.map_congr_left fun l _ => map_boolAxiom_int R l

/-- The length of `φ.toPCRPolys R` is independent of the commutative ring `R`. -/
private theorem length_toPCRPolys_eq (R : Type*) [CommRing R] (φ : CNF V) :
    (φ.toPCRPolys R).length = (φ.toPCRPolys ℤ).length := by
  rw [← map_toPCRPolys_int R φ, List.length_map]

/-- Every polynomial in `φ.toPCRPolys ℤ` has unary norm at most `3`. -/
theorem unaryNorm_mem_toPCRPolys_le (φ : CNF V) {h : MvPolynomial (Literal V) ℤ}
    (hh : h ∈ φ.toPCRPolys ℤ) : unaryNorm h ≤ 3 := by
  rcases List.mem_append.mp hh with hc | hax
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
    have hprod : unaryNorm (c.toPCRPoly ℤ) ≤ 1 := by
      rw [Clause.toPCRPoly_eq_prod]
      induction c.toFinset using Finset.induction with
      | empty =>
        rw [Finset.prod_empty, show (1 : MvPolynomial (Literal V) ℤ) = C 1 from rfl, unaryNorm_C]
        rfl
      | insert l s hl ih =>
        rw [Finset.prod_insert hl]
        exact (unaryNorm_mul_le _ _).trans (by rw [unaryNorm_X, one_mul]; exact ih)
    omega
  · rcases List.mem_append.mp hax with hcomp | hbool
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcomp
      change unaryNorm (X (v, true) + X (v, false) - (1 : MvPolynomial (Literal V) ℤ)) ≤ 3
      have h1 : unaryNorm (X (v, true) + X (v, false) : MvPolynomial (Literal V) ℤ) ≤ 2 :=
        (unaryNorm_add_le _ _).trans (by rw [unaryNorm_X, unaryNorm_X])
      have h2 : unaryNorm (1 : MvPolynomial (Literal V) ℤ) = 1 := by
        rw [show (1 : MvPolynomial (Literal V) ℤ) = C 1 from rfl, unaryNorm_C]; rfl
      exact (unaryNorm_sub_le _ _).trans (by omega)
    · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.mp hbool
      change unaryNorm ((X l : MvPolynomial (Literal V) ℤ) ^ 2 - X l) ≤ 3
      have hsq : unaryNorm ((X l : MvPolynomial (Literal V) ℤ) ^ 2) ≤ 1 := by
        rw [sq]
        exact (unaryNorm_mul_le _ _).trans (by rw [unaryNorm_X])
      exact (unaryNorm_sub_le _ _).trans (by rw [unaryNorm_X]; omega)

end PCRBridge

/-! ### Definitions 33, 35, 36 (`uSA`, `NS_q^*`, `SA_q`) and soundness -/

section Systems

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Definition 33 (Unary Sherali–Adams, `uSA`)**: a polynomial identity
`∑ P_i h_i = c + J` over `ℤ[Literal V]`, where `h_i` ranges over `φ.toPCRPolys ℤ`, `c ≥ 1`, and
`J` is a conical junta. (See `usa_literal_lhs_junta_refutes_empty` below for why `+ J` must stand
on the RHS as used in the proof of Theorem 37.) -/
structure USARefutation (φ : CNF V) where
  /-- Polynomial multipliers for the PCR equations of `φ`. -/
  multipliers : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ
  /-- Positive constant `c ≥ 1`. -/
  c : ℕ
  /-- Positivity of `c`. -/
  hc_pos : 1 ≤ c
  /-- Conical junta `J`. -/
  junta : MvPolynomial (Literal V) ℤ
  /-- Nonnegativity of every monomial coefficient of `J`. -/
  hjunta : IsConicalJunta junta
  /-- The Sherali–Adams polynomial identity `∑ P_i h_i = c + J`. -/
  identity :
    ∑ i : Fin (φ.toPCRPolys ℤ).length, multipliers i * (φ.toPCRPolys ℤ)[i] =
      C (c : ℤ) + junta

/-- Unary size of a `uSA` refutation. -/
noncomputable def USARefutation.size {φ : CNF V} (π : USARefutation φ) : ℕ :=
  (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π.multipliers i)) + π.c + unaryNorm π.junta

theorem USARefutation.size_eq {φ : CNF V} (π : USARefutation φ) :
    π.size =
      (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π.multipliers i)) + π.c + unaryNorm π.junta :=
  by rfl

/-- **Definition 35 (Generalized Nullstellensatz over `ℤ/qℤ`, `NS_q^*`)**: a polynomial identity
`∑ P_i h_i = c` over `(ZMod q)[Literal V]` with `c ≠ 0` in `ZMod q`. -/
structure NSModQRefutation (q : ℕ) (φ : CNF V) where
  /-- Polynomial multipliers over `ZMod q`. -/
  multipliers : Fin (φ.toPCRPolys (ZMod q)).length → MvPolynomial (Literal V) (ZMod q)
  /-- Nonzero constant `c ∈ ZMod q`. -/
  c : ZMod q
  /-- `c ≠ 0` in `ZMod q`. -/
  hc_ne : c ≠ 0
  /-- The Nullstellensatz identity `∑ P_i h_i = c` over `ZMod q`. -/
  identity :
    ∑ i : Fin (φ.toPCRPolys (ZMod q)).length, multipliers i * (φ.toPCRPolys (ZMod q))[i] = C c

/-- Size of an `NS_q^*` refutation: total number of monomials across all multipliers (Def. 35). -/
noncomputable def NSModQRefutation.size {q : ℕ} {φ : CNF V} (π : NSModQRefutation q φ) : ℕ :=
  ∑ i : Fin (φ.toPCRPolys (ZMod q)).length, (π.multipliers i).support.card

theorem NSModQRefutation.size_eq {q : ℕ} {φ : CNF V} (π : NSModQRefutation q φ) :
    π.size = ∑ i : Fin (φ.toPCRPolys (ZMod q)).length, (π.multipliers i).support.card := by rfl

/-- **Definition 36 (`q`-Sherali–Adams, `SA_q`)**: a `uSA` refutation with `1 ≤ c < q` whose
conical junta has the form `q • J'` for a conical junta `J'`. -/
structure SAQRefutation (q : ℕ) (φ : CNF V) where
  /-- Polynomial multipliers over `ℤ`. -/
  multipliers : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ
  /-- Constant `c` with `1 ≤ c < q`. -/
  c : ℕ
  /-- Lower bound `1 ≤ c`. -/
  hc_pos : 1 ≤ c
  /-- Upper bound `c < q`. -/
  hc_lt : c < q
  /-- Conical junta factor `J'` (so the full junta is `q • J'`). -/
  juntaDiv : MvPolynomial (Literal V) ℤ
  /-- `J'` is a conical junta. -/
  hjuntaDiv : IsConicalJunta juntaDiv
  /-- The `SA_q` polynomial identity `∑ P_i h_i = c + q • J'`. -/
  identity :
    ∑ i : Fin (φ.toPCRPolys ℤ).length, multipliers i * (φ.toPCRPolys ℤ)[i] =
      C (c : ℤ) + (q : ℤ) • juntaDiv

/-- Unary size of an `SA_q` refutation (matching `uSA` size on `J = q • J'`). -/
noncomputable def SAQRefutation.size {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) : ℕ :=
  (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π.multipliers i)) + π.c +
    q * unaryNorm π.juntaDiv

theorem SAQRefutation.size_eq {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) :
    π.size =
      (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π.multipliers i)) + π.c +
        q * unaryNorm π.juntaDiv := by rfl

/-- Soundness of `uSA`: any CNF with a `uSA` refutation is unsatisfiable. -/
theorem USARefutation.not_satisfiable {φ : CNF V} (π : USARefutation φ) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hzero := (CNF.eval_eq_true_iff_forall_eval_toPCRPolys_eq_zero (R := ℤ) φ σ).mp hσ
  have hev := congrArg (MvPolynomial.eval (Literal.toPolyAssignment ℤ σ)) π.identity
  rw [map_sum, map_add, eval_C] at hev
  have hlhs : (∑ i : Fin (φ.toPCRPolys ℤ).length,
      eval (Literal.toPolyAssignment ℤ σ) (π.multipliers i * (φ.toPCRPolys ℤ)[i])) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmem : (φ.toPCRPolys ℤ)[i] ∈ φ.toPCRPolys ℤ := List.getElem_mem i.isLt
    rw [map_mul, hzero _ hmem, mul_zero]
  rw [hlhs] at hev
  have hJ := π.hjunta.eval_nonneg σ
  have hc : (1 : ℤ) ≤ (π.c : ℤ) := by exact_mod_cast π.hc_pos
  linarith

/-- Soundness of `NS_q^*` (for `q ≥ 2`): any CNF with an `NS_q^*` refutation is unsatisfiable. -/
theorem NSModQRefutation.not_satisfiable {q : ℕ} (hq : 2 ≤ q) {φ : CNF V}
    (π : NSModQRefutation q φ) : ¬ φ.Satisfiable := by
  have : NeZero q := ⟨by omega⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  rintro ⟨σ, hσ⟩
  have hzero := (CNF.eval_eq_true_iff_forall_eval_toPCRPolys_eq_zero (R := ZMod q) φ σ).mp hσ
  have hev := congrArg (MvPolynomial.eval (Literal.toPolyAssignment (ZMod q) σ)) π.identity
  rw [map_sum, eval_C] at hev
  have hlhs : (∑ i : Fin (φ.toPCRPolys (ZMod q)).length,
      eval (Literal.toPolyAssignment (ZMod q) σ)
        (π.multipliers i * (φ.toPCRPolys (ZMod q))[i])) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmem : (φ.toPCRPolys (ZMod q))[i] ∈ φ.toPCRPolys (ZMod q) := List.getElem_mem i.isLt
    rw [map_mul, hzero _ hmem, mul_zero]
  rw [hlhs] at hev
  exact π.hc_ne hev.symm

/-- Embed an `SA_q` refutation directly as a `uSA` refutation of identical size. -/
noncomputable def SAQRefutation.toUSARefutation {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) :
    USARefutation φ where
  multipliers := π.multipliers
  c := π.c
  hc_pos := π.hc_pos
  junta := (q : ℤ) • π.juntaDiv
  hjunta := π.hjuntaDiv.natCast_smul q
  identity := π.identity

theorem SAQRefutation.size_toUSARefutation {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) :
    π.toUSARefutation.size = π.size := by
  rw [USARefutation.size_eq, SAQRefutation.size_eq]
  simp only [toUSARefutation, unaryNorm_zsmul, Int.natAbs_natCast]

/-- Soundness of `SA_q`: any CNF with an `SA_q` refutation is unsatisfiable. -/
theorem SAQRefutation.not_satisfiable {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) :
    ¬ φ.Satisfiable :=
  π.toUSARefutation.not_satisfiable

end Systems

/-! ### Compiling counterexample for literal Definition 33 (LHS `+ J(x)`) -/

/-- **Counterexample to literal Definition 33**: placing `+ J(x)` on the left-hand side of the
equation `∑ P_i h_i + J = c` (as printed in Definition 33 of the source paper) is unsound: the
satisfiable empty CNF `[]` satisfies `0 + 1 = 1` with `P_i = 0`, conical junta `J = 1`, and
`c = 1`. -/
theorem usa_literal_lhs_junta_refutes_empty :
    let φ : CNF (Fin 1) := []
    CNF.Satisfiable φ ∧
    ∃ (P : Fin (CNF.toPCRPolys φ ℤ).length → MvPolynomial (Literal (Fin 1)) ℤ)
      (J : MvPolynomial (Literal (Fin 1)) ℤ) (c : ℕ),
      1 ≤ c ∧ IsConicalJunta J ∧
      (∑ i : Fin (CNF.toPCRPolys φ ℤ).length,
        P i * (CNF.toPCRPolys φ ℤ)[i]) + J = C (c : ℤ) := by
  intro φ
  refine ⟨⟨fun _ => true, by simp [φ, CNF.eval]⟩, fun _ => 0, C 1, 1, le_rfl, ?_, by simp⟩
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs <;> omega

/-! ### Helpers for Theorem 37: lifting, exact division by `q`, and positive/negative split -/

/-- Lift a polynomial over `ZMod q` to `ℤ` by choosing representatives in `{0, …, q - 1}`. -/
private noncomputable def liftModQ {σ : Type*} (q : ℕ) (p : MvPolynomial σ (ZMod q)) :
    MvPolynomial σ ℤ :=
  ∑ m ∈ p.support, monomial m ((p.coeff m).val : ℤ)

private theorem map_liftModQ {σ : Type*} {q : ℕ} [NeZero q] (p : MvPolynomial σ (ZMod q)) :
    MvPolynomial.map (Int.castRingHom (ZMod q)) (liftModQ q p) = p := by
  classical
  rw [liftModQ, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem unaryNorm_liftModQ_le {σ : Type*} {q : ℕ} [NeZero q] (p : MvPolynomial σ (ZMod q)) :
    unaryNorm (liftModQ q p) ≤ q * p.support.card := by
  classical
  rw [liftModQ]
  refine (unaryNorm_sum_le p.support _).trans ?_
  have hle : ∀ m ∈ p.support, unaryNorm (monomial m ((p.coeff m).val : ℤ)) ≤ q := fun m _ => by
    rw [unaryNorm_monomial, Int.natAbs_natCast]
    exact le_of_lt (ZMod.val_lt _)
  exact (Finset.sum_le_sum hle).trans (by simp [mul_comm])

/-- Exact quotient of an integer polynomial by `q` when every coefficient is divisible by `q`. -/
private noncomputable def divByQ {σ : Type*} (q : ℕ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ p.support, monomial m (p.coeff m / (q : ℤ))

private theorem coeff_divByQ {σ : Type*} (q : ℕ) (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (divByQ q p).coeff m = p.coeff m / (q : ℤ) := by
  classical
  rw [divByQ, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun b hb => by simp [show b ≠ m from fun h => hm (h ▸ hb)]]
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

private theorem smul_divByQ_eq {σ : Type*} {q : ℕ} (p : MvPolynomial σ ℤ)
    (h0 : MvPolynomial.map (Int.castRingHom (ZMod q)) p = 0) :
    (q : ℤ) • divByQ q p = p := by
  ext m
  rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_divByQ]
  have hcm : ((p.coeff m : ℤ) : ZMod q) = 0 := by
    have h := congrArg (fun r => r.coeff m) h0
    simpa [MvPolynomial.coeff_map] using h
  have hdvd : (q : ℤ) ∣ p.coeff m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcm
  exact Int.mul_ediv_cancel' hdvd

private theorem mul_unaryNorm_divByQ_eq {σ : Type*} {q : ℕ} (p : MvPolynomial σ ℤ)
    (h0 : MvPolynomial.map (Int.castRingHom (ZMod q)) p = 0) :
    q * unaryNorm (divByQ q p) = unaryNorm p := by
  have h := congrArg unaryNorm (smul_divByQ_eq p h0)
  rw [unaryNorm_zsmul, Int.natAbs_natCast] at h
  exact h

/-- Positive part of an integer polynomial. -/
private noncomputable def posPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    MvPolynomial (Literal V) ℤ :=
  ∑ m ∈ p.support, if 0 ≤ p.coeff m then monomial m (p.coeff m) else 0

/-- Negative part of an integer polynomial (with nonnegative coefficients). -/
private noncomputable def negPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    MvPolynomial (Literal V) ℤ :=
  ∑ m ∈ p.support, if p.coeff m < 0 then monomial m (-p.coeff m) else 0

private theorem coeff_posPart {V : Type*} (p : MvPolynomial (Literal V) ℤ)
    (m : Literal V →₀ ℕ) :
    (posPart p).coeff m = if 0 ≤ p.coeff m then p.coeff m else 0 := by
  classical
  rw [posPart, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · split_ifs <;> simp
    · intro b _ hb; split_ifs <;> simp [MvPolynomial.coeff_monomial, hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun b hb => by
      split_ifs <;> simp [MvPolynomial.coeff_monomial, show b ≠ m from fun h => hm (h ▸ hb)]]
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

private theorem coeff_negPart {V : Type*} (p : MvPolynomial (Literal V) ℤ)
    (m : Literal V →₀ ℕ) :
    (negPart p).coeff m = if p.coeff m < 0 then -p.coeff m else 0 := by
  classical
  rw [negPart, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · split_ifs <;> simp
    · intro b _ hb; split_ifs <;> simp [MvPolynomial.coeff_monomial, hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun b hb => by
      split_ifs <;> simp [MvPolynomial.coeff_monomial, show b ≠ m from fun h => hm (h ▸ hb)]]
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

private theorem isConicalJunta_posPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    IsConicalJunta (posPart p) := fun m => by
  rw [coeff_posPart]; split_ifs with h <;> linarith

private theorem isConicalJunta_negPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    IsConicalJunta (negPart p) := fun m => by
  rw [coeff_negPart]; split_ifs with h <;> linarith

private theorem posPart_sub_negPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    posPart p - negPart p = p := by
  ext m
  rw [MvPolynomial.coeff_sub, coeff_posPart, coeff_negPart]
  by_cases h : 0 ≤ p.coeff m
  · have hlt : ¬ p.coeff m < 0 := not_lt.mpr h
    simp [h, hlt]
  · have hlt : p.coeff m < 0 := lt_of_not_ge h
    simp [h, hlt]

private theorem unaryNorm_posPart_le {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    unaryNorm (posPart p) ≤ unaryNorm p := by
  classical
  have hsub : (posPart p).support ⊆ p.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff, coeff_posPart] at hm
    rw [MvPolynomial.mem_support_iff]
    intro h0; simp [h0] at hm
  rw [unaryNorm_eq_sum_of_subset _ hsub, unaryNorm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [coeff_posPart]
  split_ifs <;> simp

private theorem unaryNorm_negPart_le {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    unaryNorm (negPart p) ≤ unaryNorm p := by
  classical
  have hsub : (negPart p).support ⊆ p.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff, coeff_negPart] at hm
    rw [MvPolynomial.mem_support_iff]
    intro h0; simp [h0] at hm
  rw [unaryNorm_eq_sum_of_subset _ hsub, unaryNorm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [coeff_negPart]
  split_ifs <;> simp

/-! ### Theorem 37: `NS_q^* ⋏ uSA ≡ SA_q` -/

section Theorem37

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Theorem 37 (`NS_q^* ⋏ uSA ≡ SA_q`)**: for every `q ≥ 2`, a CNF `φ` has a polynomial-size
`SA_q` refutation if and only if it has both a polynomial-size `NS_q^*` refutation and a
polynomial-size `uSA` refutation:

* From `π_ns : NS_q^*` of size `S₁` and `π_usa : uSA` of size `S₂`, we construct `π_sa : SA_q` of
  size at most `8 * q * (S₁ + 1) * (S₂ + 1)`.
* Conversely, any `π_sa : SA_q` of size `S` yields both `π_ns : NS_q^*` of size `≤ S` and
  `π_usa : uSA` of exact size `S`. -/
theorem theorem37_saq_intersection {q : ℕ} (hq : 2 ≤ q) {φ : CNF V} {S₁ S₂ : ℕ} :
    (∀ (π_ns : NSModQRefutation q φ) (π_usa : USARefutation φ),
      π_ns.size ≤ S₁ → π_usa.size ≤ S₂ →
      ∃ π_sa : SAQRefutation q φ, π_sa.size ≤ 8 * q * (S₁ + 1) * (S₂ + 1)) ∧
    (∀ π_sa : SAQRefutation q φ,
      ∃ (π_ns : NSModQRefutation q φ) (π_usa : USARefutation φ),
        π_ns.size ≤ π_sa.size ∧ π_usa.size = π_sa.size) := by
  have : NeZero q := ⟨by omega⟩
  have hlen : (φ.toPCRPolys (ZMod q)).length = (φ.toPCRPolys ℤ).length :=
    length_toPCRPolys_eq (ZMod q) φ
  have hmap_idx : ∀ i : Fin (φ.toPCRPolys ℤ).length,
      MvPolynomial.map (Int.castRingHom (ZMod q)) (φ.toPCRPolys ℤ)[i] =
        (φ.toPCRPolys (ZMod q))[i.cast hlen.symm] := fun i => by
    have h := congrArg (fun l => l[i.val]?) (map_toPCRPolys_int (ZMod q) φ)
    simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some] at h
    have hlt : i.val < (φ.toPCRPolys (ZMod q)).length := by omega
    rw [List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h
  constructor
  · -- Intersection direction: `NS_q^* ⋏ uSA → SA_q`
    intro π_ns π_usa hS₁ hS₂
    let P' : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ :=
      fun i => liftModQ q (π_ns.multipliers (i.cast hlen.symm))
    let c₀ : ℕ := π_ns.c.val
    have hc₀_pos : 1 ≤ c₀ := by
      by_contra h
      have h0 : π_ns.c.val = 0 := by omega
      exact π_ns.hc_ne ((ZMod.val_eq_zero π_ns.c).mp h0)
    have hc₀_lt : c₀ < q := ZMod.val_lt π_ns.c
    let D : MvPolynomial (Literal V) ℤ :=
      (∑ i : Fin (φ.toPCRPolys ℤ).length, P' i * (φ.toPCRPolys ℤ)[i]) - C (c₀ : ℤ)
    have hD_mod : MvPolynomial.map (Int.castRingHom (ZMod q)) D = 0 := by
      have hC : MvPolynomial.map (Int.castRingHom (ZMod q))
          (C (c₀ : ℤ) : MvPolynomial (Literal V) ℤ) = C π_ns.c := by
        rw [MvPolynomial.map_C]
        simp [c₀]
      simp only [D, map_sub, map_sum, map_mul, hC]
      have hsum :
          (∑ i : Fin (φ.toPCRPolys ℤ).length,
            MvPolynomial.map (Int.castRingHom (ZMod q)) (P' i) *
            MvPolynomial.map (Int.castRingHom (ZMod q)) (φ.toPCRPolys ℤ)[i]) =
          ∑ j : Fin (φ.toPCRPolys (ZMod q)).length,
            π_ns.multipliers j * (φ.toPCRPolys (ZMod q))[j] := by
        refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_
        simp only [P', finCongr_apply, map_liftModQ, hmap_idx]
      rw [hsum, π_ns.identity, sub_self]
    let R : MvPolynomial (Literal V) ℤ := divByQ q D
    have hR_eq : ∑ i : Fin (φ.toPCRPolys ℤ).length, P' i * (φ.toPCRPolys ℤ)[i] =
        C (c₀ : ℤ) + (q : ℤ) • R := by
      have h1 := smul_divByQ_eq D hD_mod
      change (q : ℤ) • R = (∑ i, P' i * (φ.toPCRPolys ℤ)[i]) - C (c₀ : ℤ) at h1
      rw [h1, add_sub_cancel]
    let Rp := posPart R
    let Rn := negPart R
    let P'' : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ :=
      fun i => P' i + (q : ℤ) • (Rn * π_usa.multipliers i)
    let J' : MvPolynomial (Literal V) ℤ :=
      Rp + ((π_usa.c - 1 : ℕ) : ℤ) • Rn + Rn * π_usa.junta
    have hJ' : IsConicalJunta J' :=
      ((isConicalJunta_posPart R).add ((isConicalJunta_negPart R).natCast_smul _)).add
        ((isConicalJunta_negPart R).mul π_usa.hjunta)
    have hId : ∑ i : Fin (φ.toPCRPolys ℤ).length, P'' i * (φ.toPCRPolys ℤ)[i] =
        C (c₀ : ℤ) + (q : ℤ) • J' := by
      have hsplit : (∑ i : Fin (φ.toPCRPolys ℤ).length, P'' i * (φ.toPCRPolys ℤ)[i]) =
          (∑ i : Fin (φ.toPCRPolys ℤ).length, P' i * (φ.toPCRPolys ℤ)[i]) +
          (q : ℤ) • (Rn * ∑ i : Fin (φ.toPCRPolys ℤ).length,
            π_usa.multipliers i * (φ.toPCRPolys ℤ)[i]) := by
        simp only [P'', add_mul, Finset.sum_add_distrib, smul_mul_assoc, mul_assoc,
          ← Finset.smul_sum, ← Finset.mul_sum]
      rw [hsplit, hR_eq, π_usa.identity]
      have hRnRp : R = Rp - Rn := (posPart_sub_negPart R).symm
      have hc_eq : (π_usa.c : ℤ) = 1 + ((π_usa.c - 1 : ℕ) : ℤ) := by
        have := π_usa.hc_pos; omega
      have hC_smul : Rn * C (π_usa.c : ℤ) = (π_usa.c : ℤ) • Rn := by
        rw [mul_comm, MvPolynomial.C_mul']
      rw [hRnRp, mul_add, hC_smul, hc_eq, add_smul, one_smul]
      simp only [J', smul_sub, smul_add]
      abel
    refine ⟨{ multipliers := P''
              c := c₀
              hc_pos := hc₀_pos
              hc_lt := hc₀_lt
              juntaDiv := J'
              hjuntaDiv := hJ'
              identity := hId }, ?_⟩
    -- Explicit unary size bound `≤ 8 * q * (S₁ + 1) * (S₂ + 1)`
    rw [SAQRefutation.size_eq]
    rw [NSModQRefutation.size_eq] at hS₁
    rw [USARefutation.size_eq] at hS₂
    have hP'_sum : ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (P' i) ≤ q * S₁ := by
      have h1 : ∀ i : Fin (φ.toPCRPolys ℤ).length,
          unaryNorm (P' i) ≤ q * (π_ns.multipliers (i.cast hlen.symm)).support.card :=
        fun i => unaryNorm_liftModQ_le _
      have h2 : ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (P' i) ≤
          ∑ i : Fin (φ.toPCRPolys ℤ).length,
            q * (π_ns.multipliers (i.cast hlen.symm)).support.card :=
        Finset.sum_le_sum fun i _ => h1 i
      rw [← Finset.mul_sum] at h2
      have heq : (∑ i : Fin (φ.toPCRPolys ℤ).length,
          (π_ns.multipliers (i.cast hlen.symm)).support.card) =
          ∑ j : Fin (φ.toPCRPolys (ZMod q)).length, (π_ns.multipliers j).support.card :=
        Fintype.sum_equiv (finCongr hlen.symm) _ _ fun _ => rfl
      rw [heq] at h2
      exact h2.trans (Nat.mul_le_mul_left q hS₁)
    have hD_norm : unaryNorm D ≤ 3 * q * S₁ + c₀ := by
      refine (unaryNorm_sub_le _ _).trans ?_
      rw [unaryNorm_C, Int.natAbs_natCast]
      have hsum_le : unaryNorm (∑ i : Fin (φ.toPCRPolys ℤ).length,
          P' i * (φ.toPCRPolys ℤ)[i]) ≤ 3 * q * S₁ := by
        refine (unaryNorm_sum_le _ _).trans ?_
        have hterm : ∀ i : Fin (φ.toPCRPolys ℤ).length,
            unaryNorm (P' i * (φ.toPCRPolys ℤ)[i]) ≤ 3 * unaryNorm (P' i) := fun i => by
          have h3 := unaryNorm_mem_toPCRPolys_le φ (List.getElem_mem i.isLt)
          exact (unaryNorm_mul_le _ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ h3)
        exact (Finset.sum_le_sum fun i _ => hterm i).trans
          (by rw [← Finset.mul_sum]; exact (Nat.mul_le_mul_left 3 hP'_sum).trans_eq (by ring))
      omega
    have hR_norm : unaryNorm R ≤ 3 * S₁ + 1 := by
      have hqR := mul_unaryNorm_divByQ_eq D hD_mod
      have h1 : q * unaryNorm R ≤ q * (3 * S₁ + 1) := by
        change q * unaryNorm (divByQ q D) ≤ q * (3 * S₁ + 1)
        rw [hqR]
        have : 3 * q * S₁ + c₀ ≤ q * (3 * S₁ + 1) := by nlinarith
        exact hD_norm.trans this
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hRp_norm : unaryNorm Rp ≤ 3 * S₁ + 1 := (unaryNorm_posPart_le R).trans hR_norm
    have hRn_norm : unaryNorm Rn ≤ 3 * S₁ + 1 := (unaryNorm_negPart_le R).trans hR_norm
    have hP''_sum : ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (P'' i) ≤
        q * S₁ + q * (3 * S₁ + 1) * S₂ := by
      have hterm : ∀ i : Fin (φ.toPCRPolys ℤ).length,
          unaryNorm (P'' i) ≤
            unaryNorm (P' i) + q * (3 * S₁ + 1) * unaryNorm (π_usa.multipliers i) := fun i => by
        refine (unaryNorm_add_le _ _).trans (Nat.add_le_add_left ?_ _)
        rw [unaryNorm_zsmul, Int.natAbs_natCast]
        calc q * unaryNorm (Rn * π_usa.multipliers i)
            ≤ q * (unaryNorm Rn * unaryNorm (π_usa.multipliers i)) :=
              Nat.mul_le_mul_left q (unaryNorm_mul_le _ _)
          _ ≤ q * ((3 * S₁ + 1) * unaryNorm (π_usa.multipliers i)) :=
              Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hRn_norm)
          _ = q * (3 * S₁ + 1) * unaryNorm (π_usa.multipliers i) := by ring
      calc ∑ i, unaryNorm (P'' i)
          ≤ ∑ i, (unaryNorm (P' i) + q * (3 * S₁ + 1) * unaryNorm (π_usa.multipliers i)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i, unaryNorm (P' i)) +
            q * (3 * S₁ + 1) * ∑ i, unaryNorm (π_usa.multipliers i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ q * S₁ + q * (3 * S₁ + 1) * S₂ :=
            Nat.add_le_add hP'_sum (Nat.mul_le_mul_left _ (by omega))
    have hJ'_norm : unaryNorm J' ≤ (3 * S₁ + 1) * (S₂ + 1) := by
      have h1 : unaryNorm J' ≤
          unaryNorm Rp + (π_usa.c - 1) * unaryNorm Rn + unaryNorm Rn * unaryNorm π_usa.junta := by
        refine (unaryNorm_add_le _ _).trans ?_
        refine Nat.add_le_add ((unaryNorm_add_le _ _).trans ?_) (unaryNorm_mul_le _ _)
        rw [unaryNorm_zsmul, Int.natAbs_natCast]
      have h2 : (π_usa.c - 1) * unaryNorm Rn ≤ (π_usa.c - 1) * (3 * S₁ + 1) :=
        Nat.mul_le_mul_left _ hRn_norm
      have h3 : unaryNorm Rn * unaryNorm π_usa.junta ≤ (3 * S₁ + 1) * unaryNorm π_usa.junta :=
        Nat.mul_le_mul_right _ hRn_norm
      have h4 : (π_usa.c - 1) + unaryNorm π_usa.junta ≤ S₂ := by omega
      calc unaryNorm J'
          ≤ (3 * S₁ + 1) + (π_usa.c - 1) * (3 * S₁ + 1) +
            (3 * S₁ + 1) * unaryNorm π_usa.junta := by omega
        _ = (3 * S₁ + 1) * (1 + (π_usa.c - 1) + unaryNorm π_usa.junta) := by ring
        _ ≤ (3 * S₁ + 1) * (S₂ + 1) := Nat.mul_le_mul_left _ (by omega)
    have hqJ' : q * unaryNorm J' ≤ q * ((3 * S₁ + 1) * (S₂ + 1)) :=
      Nat.mul_le_mul_left q hJ'_norm
    calc (∑ i, unaryNorm (P'' i)) + c₀ + q * unaryNorm J'
        ≤ (q * S₁ + q * (3 * S₁ + 1) * S₂) + q + q * ((3 * S₁ + 1) * (S₂ + 1)) := by omega
      _ = q * (S₁ + 1 + (3 * S₁ + 1) * (2 * S₂ + 1)) := by ring
      _ ≤ q * (8 * (S₁ + 1) * (S₂ + 1)) := Nat.mul_le_mul_left q (by nlinarith)
      _ = 8 * q * (S₁ + 1) * (S₂ + 1) := by ring
  · -- Projection direction: `SA_q → NS_q^*` and `SA_q → uSA`
    intro π_sa
    let P_ns : Fin (φ.toPCRPolys (ZMod q)).length → MvPolynomial (Literal V) (ZMod q) :=
      fun j => MvPolynomial.map (Int.castRingHom (ZMod q)) (π_sa.multipliers (j.cast hlen))
    have hc_ne : ((π_sa.c : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ π_sa.c := (ZMod.natCast_eq_zero_iff π_sa.c q).mp h0
      have hle : q ≤ π_sa.c := Nat.le_of_dvd (by have := π_sa.hc_pos; omega) hdvd
      have := π_sa.hc_lt; omega
    have hns_id : ∑ j : Fin (φ.toPCRPolys (ZMod q)).length,
        P_ns j * (φ.toPCRPolys (ZMod q))[j] = C ((π_sa.c : ℕ) : ZMod q) := by
      have h0 : ∑ i : Fin (φ.toPCRPolys ℤ).length,
          π_sa.multipliers i * (φ.toPCRPolys ℤ)[i] =
          C (π_sa.c : ℤ) + C (q : ℤ) * π_sa.juntaDiv := by
        rw [π_sa.identity, MvPolynomial.C_mul']
      have h := congrArg (MvPolynomial.map (Int.castRingHom (ZMod q))) h0
      have hC1 : MvPolynomial.map (Int.castRingHom (ZMod q))
          (C (π_sa.c : ℤ) : MvPolynomial (Literal V) ℤ) = C ((π_sa.c : ℕ) : ZMod q) := by
        rw [MvPolynomial.map_C]; simp
      have hCq : MvPolynomial.map (Int.castRingHom (ZMod q))
          (C (q : ℤ) : MvPolynomial (Literal V) ℤ) = 0 := by
        rw [MvPolynomial.map_C]; simp
      simp only [map_sum, map_mul, map_add, hC1, hCq, zero_mul, add_zero] at h
      rw [← h]
      refine (Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_).symm
      have hcast : (i.cast hlen.symm).cast hlen = i := Fin.ext rfl
      simp only [P_ns, finCongr_apply, hcast, hmap_idx]
    let π_ns : NSModQRefutation q φ :=
      { multipliers := P_ns
        c := (π_sa.c : ZMod q)
        hc_ne := hc_ne
        identity := hns_id }
    refine ⟨π_ns, π_sa.toUSARefutation, ?_, π_sa.size_toUSARefutation⟩
    rw [NSModQRefutation.size_eq, SAQRefutation.size_eq]
    have hcard_le : ∀ p : MvPolynomial (Literal V) ℤ,
        (MvPolynomial.map (Int.castRingHom (ZMod q)) p).support.card ≤ unaryNorm p := fun p => by
      classical
      have hsub : (MvPolynomial.map (Int.castRingHom (ZMod q)) p).support ⊆ p.support :=
        MvPolynomial.support_map_subset _ _
      have h1 : (MvPolynomial.map (Int.castRingHom (ZMod q)) p).support.card ≤ p.support.card :=
        Finset.card_le_card hsub
      have h2 : p.support.card ≤ unaryNorm p := by
        rw [unaryNorm, Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun m hm => ?_
        have hne : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        exact Int.natAbs_pos.mpr hne
      exact h1.trans h2
    have hsum : ∑ j : Fin (φ.toPCRPolys (ZMod q)).length, (P_ns j).support.card ≤
        ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π_sa.multipliers i) := by
      have heq : (∑ j : Fin (φ.toPCRPolys (ZMod q)).length, (P_ns j).support.card) =
          ∑ i : Fin (φ.toPCRPolys ℤ).length,
            (MvPolynomial.map (Int.castRingHom (ZMod q)) (π_sa.multipliers i)).support.card :=
        (Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => by
          simp [P_ns, finCongr_apply]).symm
      rw [heq]
      exact Finset.sum_le_sum fun i _ => hcard_le (π_sa.multipliers i)
    dsimp only [π_ns]
    omega

end Theorem37

/-! ### Non-vacuity witness on the contradictory CNF `x ∧ ¬x` -/

/-- Concrete non-vacuity witness on the unsatisfiable CNF `φ = [[(0, true)], [(0, false)]]`:
for every `q ≥ 2`, `φ` admits an explicit `SA_q` refutation (and therefore both `NS_q^*` and `uSA`
refutations via `theorem37_saq_intersection`) with `c = 1` and `J' = 0`. -/
theorem nonvacuity_algebraic_contradiction {q : ℕ} (hq : 2 ≤ q) :
    let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
    Nonempty (SAQRefutation q φ) ∧
    Nonempty (NSModQRefutation q φ) ∧
    Nonempty (USARefutation φ) := by
  intro φ
  let c0 : Clause (Fin 1) := [((0 : Fin 1), true)]
  let c1 : Clause (Fin 1) := [((0 : Fin 1), false)]
  have h0_mem : Clause.toPCRPoly c0 ℤ ∈ φ.toPCRPolys ℤ :=
    CNF.toPCRPoly_mem_toPCRPolys (by simp [φ, c0])
  have h1_mem : Clause.toPCRPoly c1 ℤ ∈ φ.toPCRPolys ℤ :=
    CNF.toPCRPoly_mem_toPCRPolys (by simp [φ, c1])
  have hcomp_mem : (PCR.complementAxiom (0 : Fin 1) : MvPolynomial (Literal (Fin 1)) ℤ) ∈
      φ.toPCRPolys ℤ :=
    CNF.axioms_subset_toPCRPolys φ (PCR.complementAxiom_mem_axioms 0)
  obtain ⟨i0, hi0⟩ := List.mem_iff_get.mp h0_mem
  obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp h1_mem
  obtain ⟨ic, hic⟩ := List.mem_iff_get.mp hcomp_mem
  let P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal (Fin 1)) ℤ :=
    fun i => (if i = i0 then 1 else 0) + (if i = i1 then 1 else 0) + (if i = ic then -1 else 0)
  have hId : ∑ i : Fin (φ.toPCRPolys ℤ).length, P i * (φ.toPCRPolys ℤ)[i] =
      C (1 : ℤ) + (q : ℤ) • (0 : MvPolynomial (Literal (Fin 1)) ℤ) := by
    simp only [P, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, neg_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_zero, add_zero]
    change (φ.toPCRPolys ℤ).get i0 + (φ.toPCRPolys ℤ).get i1 + -(φ.toPCRPolys ℤ).get ic = C 1
    rw [hi0, hi1, hic]
    simp only [c0, c1, Clause.toPCRPoly_eq_prod, List.toFinset_cons, List.toFinset_nil,
      Finset.prod_insert (Finset.notMem_empty _), Finset.prod_empty, mul_one,
      Std.Sat.Literal.negate, Bool.not_true, Bool.not_false, PCR.complementAxiom, map_one]
    ring
  let π_sa : SAQRefutation q φ :=
    { multipliers := P
      c := 1
      hc_pos := le_rfl
      hc_lt := by omega
      juntaDiv := 0
      hjuntaDiv := fun _ => by simp
      identity := hId }
  obtain ⟨π_ns, π_usa, -, -⟩ := (theorem37_saq_intersection hq (S₁ := 0) (S₂ := 0)).2 π_sa
  exact ⟨⟨π_sa⟩, ⟨π_ns⟩, ⟨π_usa⟩⟩

end Papers.lipics_itcs_2026_8
