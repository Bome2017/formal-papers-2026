module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, "Asymptotics of the d'Arcais
   Numbers at Small $k$", arXiv:2601.18599, https://arxiv.org/abs/2601.18599. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorics and Bell-Transform Identities for the d'Arcais Numbers

This module formalizes under standard Lean axioms the combinatorial foundations of the
generalized d'Arcais numbers $A(\ell, n, k)$, the two-dimensional d'Arcais array
$A(2, n, k)$, and the normalized coefficients $\alpha(n, k) = k! \, A(2, n, k) / n!$.

Starting from genuine $\ell$-tuples of pairwise commuting permutations in
$\mathrm{Perm}(\mathrm{Fin}\, n)$ and the orbit quotient of their generated subgroup acting on
$\mathrm{Fin}\, n$, we establish:

1. Boundary, diagonal, and row-sum identities for $A(\ell, n, k)$, $A(2, n, k)$, and $\alpha(n, k)$.
2. The single-orbit evaluation $A(2, n, 1) = (n - 1)! \, \sigma_1(n)$ for $n \ge 1$ via an explicit
   pointed bijection with twisted discrete two-dimensional tori
   $\mathbb{Z}/d\mathbb{Z} \times \mathrm{Fin}(n/d)$, yielding
   $\alpha(n, 1) = \sigma_1(n) / n = \sum_{d \mid n} 1 / d$.
3. The general orbit-partition Bell-transform decomposition of $k! \, A(\ell, n, k)$ over ordered
   compositions of $n$ into $k$ positive parts, specialized at $\ell = 2$ to the abundance-index
   Bell-transform formulas for $\alpha(n, k)$ and $A(2, n, k)$.
4. The additive divisor-ratio convolution recurrence
   $\alpha(n, K + 1) = \sum_{m=1}^{n-1} \alpha(m, K) \, \alpha(n - m, 1)$ for $K \ge 1$, strict
   positivity on $1 \le k \le n$, and concrete small-$n$ benchmark evaluations.

## Main declarations

- `Papers.arxiv_2601_18599.IsCommutingTuple`, `Papers.arxiv_2601_18599.tupleSubgroup`,
  `Papers.arxiv_2601_18599.orbitCount`: commuting $\ell$-tuples, generated permutation subgroup,
  and orbit count on `Fin n`.
- `Papers.arxiv_2601_18599.dArcaisGen`, `Papers.arxiv_2601_18599.dArcais`,
  `Papers.arxiv_2601_18599.alpha`: generalized d'Arcais numbers $A(\ell, n, k)$, two-dimensional
  d'Arcais numbers $A(2, n, k)$, and normalized ratios $\alpha(n, k) = k! \, A(2, n, k) / n!$.
- `Papers.arxiv_2601_18599.dArcais_one`, `Papers.arxiv_2601_18599.alpha_one`,
  `Papers.arxiv_2601_18599.alpha_one_eq_sum_divisors`: single-orbit evaluations
  $A(2, n, 1) = (n - 1)! \, \sigma_1(n)$ and $\alpha(n, 1) = \sigma_1(n) / n = \sum_{d \mid n} 1/d$.
- `Papers.arxiv_2601_18599.factorial_mul_dArcaisGen_eq_sum`,
  `Papers.arxiv_2601_18599.alpha_eq_bell_sum`,
  `Papers.arxiv_2601_18599.dArcais_cast_eq_bell_sum`: multinomial orbit-partition decomposition
  and Bell-transform identities.
- `Papers.arxiv_2601_18599.alpha_succ_eq_sum`, `Papers.arxiv_2601_18599.alpha_pos`,
  `Papers.arxiv_2601_18599.dArcais_pos`: additive convolution recurrence and strict positivity
  for $1 \le k \le n$.

## Source correspondence

Source file: `dArcaisSmall.tex`:

- Section 1 (lines 159–197): abundance index $\sigma_1(n)/n = \sum_{d \mid n} 1/d$, commuting
  $\ell$-tuples in $S_n$, orbit count $\mathcal{K}(\pi^{(1)}, \dots, \pi^{(\ell)})$, generalized
  combinatorial numbers $A(\ell, n, k)$, boundary values, twisted discrete tori representation for
  $A(2, n, 1)$, and Bell-transform expansion of $A(2, n, k)$.
- Section 2 (lines 320–326): definition and Bell-transform representation of
  $\alpha(n, k) = k! \, A(2, n, k) / n!$.
- Appendix A (lines 682–705): $k$-fold convolution recurrence
  $\alpha(n, K + 1) = \sum_{m=1}^{n-1} \alpha(m, K) \, \alpha(n - m, 1)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18599

/-! ### Commuting tuples, generated subgroups, and orbit counts -/

/-- An `l`-tuple `π : Fin l → α` in a multiplicative type is commuting if all coordinates
pairwise commute. -/
def IsCommutingTuple {α : Type*} [Mul α] {l : ℕ} (π : Fin l → α) : Prop :=
  ∀ i j : Fin l, π i * π j = π j * π i

/-- Definitional unfolding of `IsCommutingTuple`. -/
theorem isCommutingTuple_def {α : Type*} [Mul α] {l : ℕ} (π : Fin l → α) :
    IsCommutingTuple π = ∀ i j : Fin l, π i * π j = π j * π i := by rfl

/-- Characterization of `IsCommutingTuple` by pairwise coordinate commutativity. -/
@[simp, grind =]
theorem isCommutingTuple_iff {α : Type*} [Mul α] {l : ℕ} {π : Fin l → α} :
    IsCommutingTuple π ↔ ∀ i j : Fin l, π i * π j = π j * π i := by rfl

/-- Decidability of `IsCommutingTuple` over a type with decidable equality. -/
instance instDecidablePredIsCommutingTuple {α : Type*} [Mul α] [DecidableEq α] {l : ℕ} :
    DecidablePred (IsCommutingTuple (α := α) (l := l)) :=
  fun π ↦ inferInstanceAs (Decidable (∀ i j : Fin l, π i * π j = π j * π i))

/-- Coordinates of a commuting tuple satisfy `Commute`. -/
theorem IsCommutingTuple.commute {α : Type*} [Mul α] {l : ℕ} {π : Fin l → α}
    (hπ : IsCommutingTuple π) (i j : Fin l) : Commute (π i) (π j) := hπ i j

/-- Any constant tuple is commuting. -/
theorem isCommutingTuple_const {α : Type*} [Mul α] {l : ℕ} (a : α) :
    IsCommutingTuple (fun _ : Fin l ↦ a) := fun _ _ ↦ rfl

/-- The subgroup of `Equiv.Perm (Fin n)` generated by the entries of `π`. -/
def tupleSubgroup {l n : ℕ} (π : Fin l → Equiv.Perm (Fin n)) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure (Set.range π)

/-- Definitional unfolding of `tupleSubgroup`. -/
theorem tupleSubgroup_def {l n : ℕ} (π : Fin l → Equiv.Perm (Fin n)) :
    tupleSubgroup π = Subgroup.closure (Set.range π) := by rfl

/-- Every coordinate permutation `π i` belongs to `tupleSubgroup π`. -/
theorem mem_tupleSubgroup_of_index {l n : ℕ} (π : Fin l → Equiv.Perm (Fin n)) (i : Fin l) :
    π i ∈ tupleSubgroup π := Subgroup.subset_closure ⟨i, rfl⟩

/-- When `π` is a commuting tuple, `tupleSubgroup π` is a commutative group. -/
theorem isMulCommutative_tupleSubgroup {l n : ℕ} {π : Fin l → Equiv.Perm (Fin n)}
    (hπ : IsCommutingTuple π) : IsMulCommutative (tupleSubgroup π) := by
  rw [tupleSubgroup_def]
  refine Subgroup.isMulCommutative_closure ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact hπ.commute i j

/-- Elements of `tupleSubgroup π` commute when `π` is a commuting tuple. -/
theorem mul_comm_of_mem_tupleSubgroup {l n : ℕ} {π : Fin l → Equiv.Perm (Fin n)}
    (hπ : IsCommutingTuple π) {g h : Equiv.Perm (Fin n)}
    (hg : g ∈ tupleSubgroup π) (hh : h ∈ tupleSubgroup π) : g * h = h * g :=
  congrArg Subtype.val (isMulCommutative_iff.1 (isMulCommutative_tupleSubgroup hπ) ⟨g, hg⟩ ⟨h, hh⟩)

/-- Finite-type instance on the orbit quotient of `tupleSubgroup π` acting on `Fin n`. -/
noncomputable instance instFintypeOrbitQuotientTupleSubgroup {l n : ℕ}
    (π : Fin l → Equiv.Perm (Fin n)) :
    Fintype (MulAction.orbitRel.Quotient (tupleSubgroup π) (Fin n)) := by
  classical exact Quotient.fintype _

/-- The number of disjoint orbits partitioning `Fin n` under the action of `tupleSubgroup π`. -/
noncomputable def orbitCount {l n : ℕ} (π : Fin l → Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card (MulAction.orbitRel.Quotient (tupleSubgroup π) (Fin n))

/-- Definitional unfolding of `orbitCount`. -/
theorem orbitCount_def {l n : ℕ} (π : Fin l → Equiv.Perm (Fin n)) :
    orbitCount π = Fintype.card (MulAction.orbitRel.Quotient (tupleSubgroup π) (Fin n)) := by rfl

/-- On the empty domain `Fin 0`, every tuple has `0` orbits. -/
@[simp]
theorem orbitCount_zero {l : ℕ} (π : Fin l → Equiv.Perm (Fin 0)) : orbitCount π = 0 := by
  rw [orbitCount_def]; exact Fintype.card_eq_zero

/-- On a nonempty domain `Fin n` (`0 < n`), every tuple has at least one orbit. -/
theorem orbitCount_pos {l n : ℕ} (hn : 0 < n) (π : Fin l → Equiv.Perm (Fin n)) :
    0 < orbitCount π := by
  rw [orbitCount_def]
  have _ : Nonempty (MulAction.orbitRel.Quotient (tupleSubgroup π) (Fin n)) := ⟨⟦⟨0, hn⟩⟧⟩
  exact Fintype.card_pos

/-- The number of orbits of any tuple on `Fin n` is at most `n`. -/
theorem orbitCount_le {l n : ℕ} (π : Fin l → Equiv.Perm (Fin n)) : orbitCount π ≤ n := by
  classical
  rw [orbitCount_def]
  exact (Fintype.card_le_of_surjective Quotient.mk'' Quotient.mk''_surjective).trans_eq
    (Fintype.card_fin n)

/-- The trivial tuple `(1, ..., 1)` fixes every point and hence has `n` singleton orbits. -/
@[simp]
theorem orbitCount_one (l n : ℕ) : orbitCount (fun _ : Fin l ↦ (1 : Equiv.Perm (Fin n))) = n := by
  classical
  rw [orbitCount_def]
  have htriv : ∀ g ∈ tupleSubgroup (fun _ : Fin l ↦ (1 : Equiv.Perm (Fin n))), g = 1 := by
    intro g hg
    refine Subgroup.closure_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by rw [ha, hb, mul_one])
      (fun _ _ ha ↦ by rw [ha, inv_one]) hg
    rintro _ ⟨_, rfl⟩; rfl
  have hbij : Function.Bijective
      (Quotient.mk'' : Fin n → MulAction.orbitRel.Quotient
        (tupleSubgroup (fun _ : Fin l ↦ (1 : Equiv.Perm (Fin n)))) (Fin n)) := by
    refine ⟨fun x y hxy ↦ ?_, Quotient.mk''_surjective⟩
    rcases Quotient.exact hxy with ⟨⟨g, hg⟩, rfl⟩
    change g y = y; rw [htriv g hg]; rfl
  exact (Fintype.card_of_bijective hbij).symm.trans (Fintype.card_fin n)

/-- A tuple on `Fin n` has `n` orbits if and only if every coordinate permutation is `1`. -/
theorem orbitCount_eq_self_iff {l n : ℕ} {π : Fin l → Equiv.Perm (Fin n)} :
    orbitCount π = n ↔ π = fun _ ↦ 1 := by
  classical
  refine ⟨fun hcard ↦ ?_, fun h ↦ h ▸ orbitCount_one l n⟩
  have hbij : Function.Bijective
      (Quotient.mk'' : Fin n → MulAction.orbitRel.Quotient (tupleSubgroup π) (Fin n)) :=
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨Quotient.mk''_surjective, (Fintype.card_fin n).trans hcard.symm⟩
  ext i x : 2
  exact hbij.1 (Quotient.sound ⟨⟨π i, mem_tupleSubgroup_of_index π i⟩, rfl⟩)

/-! ### Generalized d'Arcais numbers, d'Arcais numbers, and normalized ratios -/

/-- The generalized d'Arcais number $A(\ell, n, k)$ counting commuting `l`-tuples of permutations
of `Fin n` whose generated subgroup partitions `Fin n` into `k` orbits. -/
noncomputable def dArcaisGen (l n k : ℕ) : ℕ :=
  Fintype.card { π : Fin l → Equiv.Perm (Fin n) // IsCommutingTuple π ∧ orbitCount π = k }

/-- Definitional unfolding of `dArcaisGen`. -/
theorem dArcaisGen_def (l n k : ℕ) :
    dArcaisGen l n k =
      Fintype.card { π : Fin l → Equiv.Perm (Fin n) // IsCommutingTuple π ∧ orbitCount π = k } := by
  rfl

/-- The two-dimensional d'Arcais number $A(2, n, k)$ counting commuting pairs of permutations of
`Fin n` with `k` joint orbits. -/
noncomputable def dArcais (n k : ℕ) : ℕ := dArcaisGen 2 n k

/-- Definitional unfolding of `dArcais`. -/
theorem dArcais_def (n k : ℕ) : dArcais n k = dArcaisGen 2 n k := by rfl

/-- The normalized d'Arcais coefficient $\alpha(n, k) = k! \, A(2, n, k) / n!$. -/
noncomputable def alpha (n k : ℕ) : ℝ :=
  (k.factorial : ℝ) * (dArcais n k : ℝ) / (n.factorial : ℝ)

/-- Definitional unfolding of `alpha`. -/
theorem alpha_def (n k : ℕ) :
    alpha n k = (k.factorial : ℝ) * (dArcais n k : ℝ) / (n.factorial : ℝ) := by rfl

/-- Base evaluation $A(\ell, 0, 0) = 1$. -/
theorem dArcaisGen_zero_zero (l : ℕ) : dArcaisGen l 0 0 = 1 := by
  rw [dArcaisGen_def]
  refine Fintype.card_eq_one_iff.2 ⟨⟨fun _ ↦ 1, isCommutingTuple_const 1, orbitCount_zero _⟩, ?_⟩
  rintro ⟨π, -⟩
  exact Subtype.ext (funext fun _ ↦ Equiv.ext fun x ↦ Fin.elim0 x)

/-- Boundary vanishing $A(\ell, 0, k) = 0$ for $k > 0$. -/
@[simp]
theorem dArcaisGen_zero_pos {l k : ℕ} (hk : 0 < k) : dArcaisGen l 0 k = 0 := by
  rw [dArcaisGen_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨π, _, horb⟩ ↦ by rw [orbitCount_zero] at horb; omega⟩

/-- Boundary vanishing $A(\ell, n, 0) = 0$ for $n > 0$. -/
@[simp]
theorem dArcaisGen_pos_zero {l n : ℕ} (hn : 0 < n) : dArcaisGen l n 0 = 0 := by
  rw [dArcaisGen_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨π, _, horb⟩ ↦ by have := orbitCount_pos hn π; omega⟩

/-- Above-diagonal vanishing $A(\ell, n, k) = 0$ for $n < k$. -/
theorem dArcaisGen_eq_zero_of_lt {l n k : ℕ} (h : n < k) : dArcaisGen l n k = 0 := by
  rw [dArcaisGen_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨π, _, horb⟩ ↦ by have := orbitCount_le π; omega⟩

/-- Diagonal evaluation $A(\ell, n, n) = 1$: only the identity tuple has $n$ orbits. -/
@[simp]
theorem dArcaisGen_self (l n : ℕ) : dArcaisGen l n n = 1 := by
  rw [dArcaisGen_def]
  refine Fintype.card_eq_one_iff.2 ⟨⟨fun _ ↦ 1, isCommutingTuple_const 1, orbitCount_one l n⟩, ?_⟩
  rintro ⟨π, _, horb⟩
  exact Subtype.ext (orbitCount_eq_self_iff.1 horb)

/-- Base evaluation $A(2, 0, 0) = 1$. -/
theorem dArcais_zero_zero : dArcais 0 0 = 1 := dArcaisGen_zero_zero 2

/-- Boundary vanishing $A(2, 0, k) = 0$ for $k > 0$. -/
@[simp]
theorem dArcais_zero_pos {k : ℕ} (hk : 0 < k) : dArcais 0 k = 0 := dArcaisGen_zero_pos hk

/-- Boundary vanishing $A(2, n, 0) = 0$ for $n > 0$. -/
@[simp]
theorem dArcais_pos_zero {n : ℕ} (hn : 0 < n) : dArcais n 0 = 0 := dArcaisGen_pos_zero hn

/-- Above-diagonal vanishing $A(2, n, k) = 0$ for $n < k$. -/
theorem dArcais_eq_zero_of_lt {n k : ℕ} (h : n < k) : dArcais n k = 0 := dArcaisGen_eq_zero_of_lt h

/-- Diagonal evaluation $A(2, n, n) = 1$. -/
@[simp]
theorem dArcais_self (n : ℕ) : dArcais n n = 1 := dArcaisGen_self 2 n

/-- Base evaluation $\alpha(0, 0) = 1$. -/
theorem alpha_zero_zero : alpha 0 0 = 1 := by simp [alpha_def]

/-- Boundary vanishing $\alpha(0, k) = 0$ for $k > 0$. -/
@[simp]
theorem alpha_zero_pos {k : ℕ} (hk : 0 < k) : alpha 0 k = 0 := by
  simp [alpha_def, dArcais_zero_pos hk]

/-- Boundary vanishing $\alpha(n, 0) = 0$ for $n > 0$. -/
@[simp]
theorem alpha_pos_zero {n : ℕ} (hn : 0 < n) : alpha n 0 = 0 := by
  simp [alpha_def, dArcais_pos_zero hn]

/-- Above-diagonal vanishing $\alpha(n, k) = 0$ for $n < k$. -/
theorem alpha_eq_zero_of_lt {n k : ℕ} (h : n < k) : alpha n k = 0 := by
  simp [alpha_def, dArcais_eq_zero_of_lt h]

/-- Diagonal evaluation $\alpha(n, n) = 1$. -/
@[simp]
theorem alpha_self (n : ℕ) : alpha n n = 1 := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [alpha_def, dArcais_self, Nat.cast_one, mul_one, div_self hfac]

/-- Row-sum identity: summing $A(\ell, n, k)$ over $0 \le k \le n$ counts all commuting
$\ell$-tuples in $\mathrm{Perm}(\mathrm{Fin}\, n)$. -/
theorem sum_dArcaisGen_eq_card_commutingTuple (l n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), dArcaisGen l n k =
      Fintype.card { π : Fin l → Equiv.Perm (Fin n) // IsCommutingTuple π } := by
  classical
  let f : { π : Fin l → Equiv.Perm (Fin n) // IsCommutingTuple π } → Fin (n + 1) :=
    fun π ↦ ⟨orbitCount π.1, Nat.lt_succ_of_le (orbitCount_le π.1)⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dArcaisGen_def]
  exact Fintype.card_congr
    { toFun := fun ⟨π, hπ, hk⟩ ↦ ⟨⟨π, hπ⟩, Fin.ext hk⟩
      invFun := fun ⟨⟨π, hπ⟩, hk⟩ ↦ ⟨π, hπ, congrArg Fin.val hk⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Row-sum Burnside identity:
$\sum_{k=0}^{n} A(2, n, k) = |\mathrm{ConjClasses}(S_n)| \cdot n!$. -/
theorem sum_dArcais_eq_card_conjClasses_mul_factorial (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), dArcais n k =
      Fintype.card (ConjClasses (Equiv.Perm (Fin n))) * n.factorial := by
  classical
  simp_rw [dArcais_def]
  rw [sum_dArcaisGen_eq_card_commutingTuple]
  have hequiv : { π : Fin 2 → Equiv.Perm (Fin n) // IsCommutingTuple π } ≃
      { p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2 } :=
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨(π 0, π 1), hπ 0 1⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨![p.1, p.2], fun i j ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact hp
        · exact hp.symm
        · rfl⟩
      left_inv := fun ⟨π, _⟩ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr hequiv, ← Nat.card_eq_fintype_card,
    card_comm_eq_card_conjClasses_mul_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-! ### Twisted discrete two-tori and the single-orbit formula -/

private def torusShift0 (d e : ℕ) : Equiv.Perm (ZMod d × Fin e) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def torusShift1 (d e : ℕ) (he : 1 ≤ e) (r : ZMod d) : Equiv.Perm (ZMod d × Fin e) where
  toFun p :=
    if h : p.2.1 + 1 = e then (p.1 + r, ⟨0, he⟩) else (p.1, ⟨p.2.1 + 1, by omega⟩)
  invFun p :=
    if p.2.1 = 0 then (p.1 - r, ⟨e - 1, by omega⟩) else (p.1, ⟨p.2.1 - 1, by omega⟩)
  left_inv := fun ⟨x, ⟨j, hj⟩⟩ ↦ by
    dsimp only
    by_cases h1 : j + 1 = e
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      exact Prod.ext (add_sub_cancel_right x r) (Fin.ext (by dsimp; omega))
    · have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [h1, ↓reduceDIte, hne, ↓reduceIte]
      exact Prod.ext rfl (Fin.ext rfl)
  right_inv := fun ⟨x, ⟨j, hj⟩⟩ ↦ by
    dsimp only
    by_cases h1 : j = 0
    · have he1 : e - 1 + 1 = e := by omega
      simp only [h1, ↓reduceIte, he1, ↓reduceDIte]
      exact Prod.ext (sub_add_cancel x r) (Fin.ext rfl)
    · have hne : j - 1 + 1 ≠ e := by omega
      simp only [h1, ↓reduceIte, hne, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))

private theorem commute_torusShift (d e : ℕ) (he : 1 ≤ e) (r : ZMod d) :
    Commute (torusShift0 d e) (torusShift1 d e he r) := by
  refine Equiv.ext fun ⟨x, j⟩ ↦ ?_
  simp only [Equiv.Perm.mul_apply, torusShift0, torusShift1, Equiv.coe_fn_mk]
  split_ifs with h
  · exact Prod.ext (by dsimp; ring) rfl
  · rfl

private theorem torusShift0_pow_apply (d e m : ℕ) (x : ZMod d) (j : Fin e) :
    ((torusShift0 d e) ^ m) (x, j) = (x + (m : ZMod d), j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    exact Prod.ext (by simp [torusShift0, Nat.cast_add, add_assoc]) rfl

private theorem torusShift1_pow_apply_of_lt (d e : ℕ) (he : 1 ≤ e) (r : ZMod d)
    {m : ℕ} (hm : m < e) (x : ZMod d) :
    ((torusShift1 d e he r) ^ m) (x, ⟨0, he⟩) = (x, ⟨m, hm⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hm)]
    simp only [torusShift1, Equiv.coe_fn_mk]
    split_ifs with h
    · omega
    · rfl

private theorem torusShift1_pow_e_apply (d e : ℕ) (he : 1 ≤ e) (r : ZMod d) (x : ZMod d) :
    ((torusShift1 d e he r) ^ e) (x, ⟨0, he⟩) = (x + r, ⟨0, he⟩) := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : e ≠ 0)
  rw [pow_succ', Equiv.Perm.mul_apply,
    torusShift1_pow_apply_of_lt d (e' + 1) he r (Nat.lt_succ_self e') x]
  simp [torusShift1]

private theorem torusShift_reach (d e : ℕ) [NeZero d] (he : 1 ≤ e) (r : ZMod d)
    (p : ZMod d × Fin e) :
    ((torusShift0 d e) ^ p.1.val) (((torusShift1 d e he r) ^ p.2.1) (0, ⟨0, he⟩)) = p := by
  rcases p with ⟨x, ⟨j, hj⟩⟩
  rw [torusShift1_pow_apply_of_lt d e he r hj 0, torusShift0_pow_apply, zero_add,
    ZMod.natCast_zmod_val]

private theorem permCongr_pow_apply {α β : Type*} (φ : α ≃ β) (σ : Equiv.Perm α)
    (m : ℕ) (z : α) : ((φ.permCongr σ) ^ m) (φ z) = φ ((σ ^ m) z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]

private instance instNeZeroDivisorsCoe {n : ℕ} (d : n.divisors) : NeZero d.1 :=
  ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors d.2)⟩

private abbrev TwistedTorusParam (n : ℕ) (hn : 1 ≤ n) : Type :=
  Σ d : n.divisors,
    ZMod d.1 ×
      { φ : ZMod d.1 × Fin (n / d.1) ≃ Fin n //
          φ (0, ⟨0, Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2)⟩) = ⟨0, hn⟩ }

private def torusPair {n d : ℕ} (he : 1 ≤ n / d) (r : ZMod d)
    (φ : ZMod d × Fin (n / d) ≃ Fin n) : Fin 2 → Equiv.Perm (Fin n) :=
  fun i ↦
    if (i : ℕ) = 0 then φ.permCongr (torusShift0 d (n / d))
    else φ.permCongr (torusShift1 d (n / d) he r)

private def torusParamToTuple {n : ℕ} (hn : 1 ≤ n) :
    TwistedTorusParam n hn →
      { π : Fin 2 → Equiv.Perm (Fin n) // IsCommutingTuple π ∧ orbitCount π = 1 }
  | ⟨⟨d, hd⟩, r, ⟨φ, hφ⟩⟩ =>
    let he : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    ⟨torusPair he r φ,
      by
        intro i j
        have hcomm := commute_torusShift d (n / d) he r
        fin_cases i <;> fin_cases j
        · rfl
        · refine Equiv.ext fun y ↦ ?_
          change (φ.permCongr (torusShift0 d (n / d)))
              ((φ.permCongr (torusShift1 d (n / d) he r)) y) =
            (φ.permCongr (torusShift1 d (n / d) he r))
              ((φ.permCongr (torusShift0 d (n / d))) y)
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact congrArg φ (Equiv.Perm.ext_iff.1 hcomm (φ.symm y))
        · refine Equiv.ext fun y ↦ ?_
          change (φ.permCongr (torusShift1 d (n / d) he r))
              ((φ.permCongr (torusShift0 d (n / d))) y) =
            (φ.permCongr (torusShift0 d (n / d)))
              ((φ.permCongr (torusShift1 d (n / d) he r)) y)
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact congrArg φ (Equiv.Perm.ext_iff.1 hcomm.symm (φ.symm y))
        · rfl,
      by
        have _ : NeZero d := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)⟩
        rw [orbitCount_def]
        refine Fintype.card_eq_one_iff.2 ⟨⟦⟨0, hn⟩⟧, fun q ↦ ?_⟩
        rcases Quotient.mk''_surjective q with ⟨y, rfl⟩
        let p := φ.symm y
        let π := torusPair he r φ
        let g : Equiv.Perm (Fin n) := (π 0) ^ p.1.val * (π 1) ^ p.2.1
        have hg_mem : g ∈ tupleSubgroup π :=
          mul_mem (pow_mem (mem_tupleSubgroup_of_index π 0) _)
            (pow_mem (mem_tupleSubgroup_of_index π 1) _)
        have hg_act : g ⟨0, hn⟩ = y := by
          change ((φ.permCongr (torusShift0 d (n / d))) ^ p.1.val)
            (((φ.permCongr (torusShift1 d (n / d) he r)) ^ p.2.1) ⟨0, hn⟩) = y
          rw [← hφ, permCongr_pow_apply, permCongr_pow_apply,
            torusShift_reach d (n / d) he r p, φ.apply_symm_apply]
        exact Quotient.sound ⟨⟨g, hg_mem⟩, hg_act⟩⟩

private theorem torusParamToTuple_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (torusParamToTuple hn) := by
  classical
  rintro ⟨⟨d₁, hd₁⟩, r₁, ⟨φ₁, hφ₁⟩⟩ ⟨⟨d₂, hd₂⟩, r₂, ⟨φ₂, hφ₂⟩⟩ heq
  have hπ := congrArg Subtype.val heq
  have hπ0 := congrFun hπ 0
  have hπ1 := congrFun hπ 1
  let x₀ : Fin n := ⟨0, hn⟩
  have hcard_orb : ∀ (d : ℕ) (hd : d ∈ n.divisors) (r : ZMod d)
      (φ : ZMod d × Fin (n / d) ≃ Fin n)
      (hφ : φ (0, ⟨0, Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)⟩) = x₀),
      (Finset.univ.filter (fun y : Fin n ↦
        ∃ m : ℕ, ((torusPair (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)) r φ 0) ^ m) x₀ = y)).card = d := by
    intro d hd r φ hφ
    have _ : NeZero d := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)⟩
    have he := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
    have hset : Finset.univ.filter (fun y : Fin n ↦
        ∃ m : ℕ, ((torusPair he r φ 0) ^ m) x₀ = y) =
        Finset.univ.image (fun x : ZMod d ↦ φ (x, ⟨0, he⟩)) := by
      refine Finset.ext fun y ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨(m : ZMod d), ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x.val, ?_⟩⟩
      · subst hm
        change φ ((m : ZMod d), ⟨0, he⟩) = ((φ.permCongr (torusShift0 d (n / d))) ^ m) x₀
        rw [← hφ, permCongr_pow_apply, torusShift0_pow_apply, zero_add]
      · subst hx
        change ((φ.permCongr (torusShift0 d (n / d))) ^ x.val) x₀ = φ (x, ⟨0, he⟩)
        rw [← hφ, permCongr_pow_apply, torusShift0_pow_apply, zero_add, ZMod.natCast_zmod_val]
    rw [hset, Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj (φ.injective hab)).1),
      Finset.card_univ, ZMod.card]
  have hd_eq : d₁ = d₂ := by
    rw [← hcard_orb d₁ hd₁ r₁ φ₁ hφ₁, ← hcard_orb d₂ hd₂ r₂ φ₂ hφ₂]
    exact congrArg (fun σ : Equiv.Perm (Fin n) ↦
      (Finset.univ.filter (fun y ↦ ∃ m : ℕ, (σ ^ m) x₀ = y)).card) hπ0
  subst hd_eq
  have _ : NeZero d₁ := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors hd₁)⟩
  have he := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd₁))
    (Nat.pos_of_mem_divisors hd₁)
  have hφ_eval : ∀ (r : ZMod d₁) (φ : ZMod d₁ × Fin (n / d₁) ≃ Fin n)
      (hφ : φ (0, ⟨0, he⟩) = x₀) (p : ZMod d₁ × Fin (n / d₁)),
      φ p = ((torusPair he r φ 0) ^ p.1.val) (((torusPair he r φ 1) ^ p.2.1) x₀) := by
    intro r φ hφ p
    change φ p = ((φ.permCongr (torusShift0 d₁ (n / d₁))) ^ p.1.val)
      (((φ.permCongr (torusShift1 d₁ (n / d₁) he r)) ^ p.2.1) x₀)
    rw [← hφ, permCongr_pow_apply, permCongr_pow_apply, torusShift_reach d₁ (n / d₁) he r p]
  have hφ_eq : φ₁ = φ₂ := by
    ext p
    have hcongr : ((torusPair he r₁ φ₁ 0) ^ p.1.val) (((torusPair he r₁ φ₁ 1) ^ p.2.1) x₀) =
        ((torusPair he r₂ φ₂ 0) ^ p.1.val) (((torusPair he r₂ φ₂ 1) ^ p.2.1) x₀) := by
      change (((torusParamToTuple hn ⟨⟨d₁, hd₁⟩, r₁, ⟨φ₁, hφ₁⟩⟩).1 0) ^ p.1.val)
        ((((torusParamToTuple hn ⟨⟨d₁, hd₁⟩, r₁, ⟨φ₁, hφ₁⟩⟩).1 1) ^ p.2.1) x₀) = _
      rw [hπ0, hπ1]; rfl
    exact congrArg Fin.val
      ((hφ_eval r₁ φ₁ hφ₁ p).trans (hcongr.trans (hφ_eval r₂ φ₂ hφ₂ p).symm))
  subst hφ_eq
  have hr_eval : ∀ (r : ZMod d₁) (hφ : φ₁ (0, ⟨0, he⟩) = x₀),
      ((torusPair he r φ₁ 1) ^ (n / d₁)) x₀ = φ₁ (r, ⟨0, he⟩) := by
    intro r hφ
    change ((φ₁.permCongr (torusShift1 d₁ (n / d₁) he r)) ^ (n / d₁)) x₀ = φ₁ (r, ⟨0, he⟩)
    rw [← hφ, permCongr_pow_apply, torusShift1_pow_e_apply, zero_add]
  have hr_eq : r₁ = r₂ := by
    have h1 := hr_eval r₁ hφ₁
    have h2 := hr_eval r₂ hφ₂
    change (((torusParamToTuple hn ⟨⟨d₁, hd₁⟩, r₁, ⟨φ₁, hφ₁⟩⟩).1 1) ^ (n / d₁)) x₀ = _ at h1
    rw [hπ1] at h1
    exact (Prod.mk.inj (φ₁.injective (h1.symm.trans h2))).1
  subst hr_eq; rfl

private theorem exists_nat_pow_eq_of_orbitCount_one {n : ℕ} {π : Fin 2 → Equiv.Perm (Fin n)}
    (hcomm : IsCommutingTuple π) (horb : orbitCount π = 1) (x₀ y : Fin n) :
    ∃ a b : ℕ, ((π 0) ^ a) (((π 1) ^ b) x₀) = y := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun z : Fin n ↦ ∃ a b : ℕ, ((π 0) ^ a) (((π 1) ^ b) x₀) = z)
  have hx₀ : x₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, 0, rfl⟩
  have hmaps0 : ∀ z ∈ S, π 0 z ∈ S := fun z hz ↦ by
    rcases (Finset.mem_filter.1 hz).2 with ⟨a, b, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a + 1, b,
      by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hmaps1 : ∀ z ∈ S, π 1 z ∈ S := fun z hz ↦ by
    rcases (Finset.mem_filter.1 hz).2 with ⟨a, b, rfl⟩
    have hc : Commute (π 1) ((π 0) ^ a) := (hcomm.commute 1 0).pow_right a
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b + 1, by
      rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (π 1) ((π 0) ^ a),
        hc.eq, Equiv.Perm.mul_apply]⟩
  have hinv_closed : ∀ σ : Equiv.Perm (Fin n), (∀ z ∈ S, σ z ∈ S) → ∀ z ∈ S, σ⁻¹ z ∈ S := by
    intro σ hσ z hz
    have himg : S.image σ = S := Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩; exact hσ u hu)
      (by rw [Finset.card_image_of_injective _ σ.injective])
    rw [← himg] at hz
    rcases Finset.mem_image.1 hz with ⟨u, hu, rfl⟩
    simpa using hu
  have hsub : ∀ g ∈ tupleSubgroup π, ∀ z ∈ S, g z ∈ S := fun g hg ↦
    Subgroup.closure_induction
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hmaps0; exact hmaps1])
      (fun _ hz ↦ hz) (fun _ _ _ _ ih1 ih2 z hz ↦ ih1 _ (ih2 z hz))
      (fun g₁ _ ih z hz ↦ hinv_closed g₁ ih z hz) hg
  have hq_sub : Subsingleton (MulAction.orbitRel.Quotient (tupleSubgroup π) (Fin n)) :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [← orbitCount_def, horb])
  rcases Quotient.exact (hq_sub.elim (⟦y⟧ : MulAction.orbitRel.Quotient (tupleSubgroup π) _) ⟦x₀⟧)
    with ⟨⟨g, hg⟩, hgy⟩
  change g x₀ = y at hgy
  have hyS : y ∈ S := by rw [← hgy]; exact hsub g hg x₀ hx₀
  exact (Finset.mem_filter.1 hyS).2

private theorem exists_pos_pow_fix {n : ℕ} (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) x₀ = x₀ := by
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ ↦ (σ ^ m) x₀)
  wlog hab : a < b generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm (by omega)
  have hsplit : a + (b - a) = b := by omega
  rw [← hsplit, pow_add, Equiv.Perm.mul_apply] at hab_eq
  exact ⟨b - a, by omega, (σ ^ a).injective (by simpa using hab_eq.symm)⟩

private theorem torusParamToTuple_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (torusParamToTuple hn) := by
  classical
  rintro ⟨π, hcomm, horb⟩
  let x₀ : Fin n := ⟨0, hn⟩
  let π₀ := π 0
  let π₁ := π 1
  have hc01 : Commute π₀ π₁ := hcomm.commute 0 1
  have hex_d := exists_pos_pow_fix π₀ x₀
  let d : ℕ := Nat.find hex_d
  have hd_pos : 0 < d := (Nat.find_spec hex_d).1
  have hd_fix : (π₀ ^ d) x₀ = x₀ := (Nat.find_spec hex_d).2
  have hd_min : ∀ m : ℕ, 0 < m → m < d → (π₀ ^ m) x₀ ≠ x₀ :=
    fun m hm hlt hfix ↦ Nat.find_min hex_d hlt ⟨hm, hfix⟩
  have _ : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hd_mod : ∀ m b : ℕ, (π₀ ^ m) ((π₁ ^ b) x₀) = (π₀ ^ (m % d)) ((π₁ ^ b) x₀) := by
    intro m b
    have hfix_b : (π₀ ^ d) ((π₁ ^ b) x₀) = (π₁ ^ b) x₀ := by
      rw [← Equiv.Perm.mul_apply, ((hc01.pow_left d).pow_right b).eq, Equiv.Perm.mul_apply, hd_fix]
    have hmul : ∀ q : ℕ, (π₀ ^ (d * q)) ((π₁ ^ b) x₀) = (π₁ ^ b) x₀ := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix_b, ih]
    conv_lhs => rw [← Nat.mod_add_div m d, pow_add, Equiv.Perm.mul_apply, hmul]
  have hex_e : ∃ m : ℕ, 0 < m ∧ ∃ i : ℕ, i < d ∧ (π₁ ^ m) x₀ = (π₀ ^ i) x₀ := by
    obtain ⟨m, hm_pos, hm_fix⟩ := exists_pos_pow_fix π₁ x₀
    exact ⟨m, hm_pos, 0, hd_pos, by simpa using hm_fix⟩
  obtain ⟨e, he_def⟩ : ∃ e', Nat.find hex_e = e' := ⟨_, rfl⟩
  have he_pos : 0 < e := he_def ▸ (Nat.find_spec hex_e).1
  have he_ret : ∃ i : ℕ, i < d ∧ (π₁ ^ e) x₀ = (π₀ ^ i) x₀ := he_def ▸ (Nat.find_spec hex_e).2
  have he_min : ∀ m : ℕ, 0 < m → m < e → ∀ i : ℕ, i < d → (π₁ ^ m) x₀ ≠ (π₀ ^ i) x₀ := by
    rw [← he_def]; exact fun m hm hlt i hi hEq ↦ Nat.find_min hex_e hlt ⟨hm, i, hi, hEq⟩
  clear he_def
  let r_nat : ℕ := Nat.find he_ret
  have hr_lt : r_nat < d := (Nat.find_spec he_ret).1
  have hr_eq : (π₁ ^ e) x₀ = (π₀ ^ r_nat) x₀ := (Nat.find_spec he_ret).2
  let r : ZMod d := (r_nat : ZMod d)
  have hr_val : r.val = r_nat := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
  have hswap : ∀ a b : ℕ, (π₀ ^ a) ((π₁ ^ b) x₀) = (π₁ ^ b) ((π₀ ^ a) x₀) := fun a b ↦ by
    rw [← Equiv.Perm.mul_apply, ((hc01.pow_left a).pow_right b).eq, Equiv.Perm.mul_apply]
  let φ_fun : ZMod d × Fin e → Fin n := fun p ↦ (π₀ ^ p.1.val) ((π₁ ^ p.2.1) x₀)
  have hφ_inj : Function.Injective φ_fun := by
    rintro ⟨x₁, j₁⟩ ⟨x₂, j₂⟩ hEq
    dsimp only [φ_fun] at hEq
    have haux : ∀ (u₁ u₂ : ZMod d) (k₁ k₂ : Fin e), k₁.1 ≤ k₂.1 →
        (π₀ ^ u₁.val) ((π₁ ^ k₁.1) x₀) = (π₀ ^ u₂.val) ((π₁ ^ k₂.1) x₀) → u₁ = u₂ ∧ k₁ = k₂ := by
      intro u₁ u₂ k₁ k₂ hkle hEq'
      by_cases hk : k₁.1 = k₂.1
      · have hk_eq : k₁ = k₂ := Fin.ext hk
        subst hk_eq
        rw [hswap, hswap] at hEq'
        have hu_orb := (π₁ ^ k₁.1).injective hEq'
        have hu_lt : ∀ a b : ℕ, a < b → b < d → (π₀ ^ a) x₀ ≠ (π₀ ^ b) x₀ :=
          fun a b _ _ hEqv ↦ by
            have hsplit : a + (b - a) = b := by omega
            rw [← hsplit, pow_add, Equiv.Perm.mul_apply] at hEqv
            exact hd_min (b - a) (by omega) (by omega)
              ((π₀ ^ a).injective (by simpa using hEqv.symm))
        have hu_val : u₁.val = u₂.val := by
          rcases lt_trichotomy u₁.val u₂.val with hlt | hEqv | hgt
          · exact absurd hu_orb (hu_lt _ _ hlt u₂.val_lt)
          · exact hEqv
          · exact absurd hu_orb.symm (hu_lt _ _ hgt u₁.val_lt)
        exact ⟨ZMod.val_injective d hu_val, rfl⟩
      · exfalso
        have hsplit_k : k₁.1 + (k₂.1 - k₁.1) = k₂.1 := by omega
        have hrew2 : (π₀ ^ u₂.val) ((π₁ ^ k₂.1) x₀) =
            (π₁ ^ k₁.1) ((π₀ ^ u₂.val) ((π₁ ^ (k₂.1 - k₁.1)) x₀)) := by
          conv_lhs => rw [← hsplit_k, pow_add, Equiv.Perm.mul_apply]
          rw [← Equiv.Perm.mul_apply (π₀ ^ u₂.val) (π₁ ^ k₁.1),
            ((hc01.pow_left _).pow_right _).eq, Equiv.Perm.mul_apply]
        rw [hswap u₁.val k₁.1, hrew2] at hEq'
        have hcancel := (π₁ ^ k₁.1).injective hEq'
        have hcomp : (π₀ ^ (d - u₂.val)) ((π₀ ^ u₂.val) ((π₁ ^ (k₂.1 - k₁.1)) x₀)) =
            (π₁ ^ (k₂.1 - k₁.1)) x₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt u₂.val_lt),
            hd_mod d, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
        have hret' : (π₁ ^ (k₂.1 - k₁.1)) x₀ = (π₀ ^ ((d - u₂.val + u₁.val) % d)) x₀ := by
          rw [← hcomp, ← hcancel, ← Equiv.Perm.mul_apply, ← pow_add]
          simpa using hd_mod (d - u₂.val + u₁.val) 0
        exact he_min (k₂.1 - k₁.1) (by omega) (by omega)
          ((d - u₂.val + u₁.val) % d) (Nat.mod_lt _ hd_pos) hret'
    rcases le_total j₁.1 j₂.1 with hle | hle
    · rcases haux x₁ x₂ j₁ j₂ hle hEq with ⟨rfl, rfl⟩; rfl
    · rcases haux x₂ x₁ j₂ j₁ hle hEq.symm with ⟨rfl, rfl⟩; rfl
  have hφ_shift0 : ∀ p : ZMod d × Fin e, φ_fun (torusShift0 d e p) = π₀ (φ_fun p) := by
    rintro ⟨x, j⟩
    dsimp only [φ_fun, torusShift0, Equiv.coe_fn_mk]
    have hval1 : (x + 1).val = (x.val + 1) % d := by
      rw [← Nat.cast_one, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    rw [hval1, ← hd_mod (x.val + 1) j.1, pow_succ', Equiv.Perm.mul_apply]
  have hφ_shift1 : ∀ p : ZMod d × Fin e, φ_fun (torusShift1 d e he_pos r p) = π₁ (φ_fun p) := by
    rintro ⟨x, ⟨j, hj⟩⟩
    dsimp only [φ_fun, torusShift1, Equiv.coe_fn_mk]
    have hcomm_x : π₁ ((π₀ ^ x.val) ((π₁ ^ j) x₀)) = (π₀ ^ x.val) ((π₁ ^ (j + 1)) x₀) := by
      rw [← Equiv.Perm.mul_apply π₁ (π₀ ^ x.val), (hc01.symm.pow_right x.val).eq,
        Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    rw [hcomm_x]
    split_ifs with hje
    · dsimp only
      rw [hje, hr_eq, pow_zero, Equiv.Perm.one_apply, ZMod.val_add, hr_val]
      conv_rhs => rw [← Equiv.Perm.mul_apply, ← pow_add]
      simpa using (hd_mod (x.val + r_nat) 0).symm
    · rfl
  have hφ_surj : Function.Surjective φ_fun := fun y ↦ by
    obtain ⟨a, b, hy⟩ := exists_nat_pow_eq_of_orbitCount_one hcomm horb x₀ y
    change (π₀ ^ a) ((π₁ ^ b) x₀) = y at hy; subst hy
    induction a with
    | zero =>
      induction b with
      | zero => exact ⟨(0, ⟨0, he_pos⟩), by simp [φ_fun]⟩
      | succ b ih =>
        rcases ih with ⟨p, hp⟩
        exact ⟨torusShift1 d e he_pos r p, by
          rw [hφ_shift1, hp, pow_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply,
            pow_succ', Equiv.Perm.mul_apply]⟩
    | succ a ih =>
      rcases ih with ⟨p, hp⟩
      exact ⟨torusShift0 d e p, by rw [hφ_shift0, hp, pow_succ', Equiv.Perm.mul_apply]⟩
  let φ0 : ZMod d × Fin e ≃ Fin n := Equiv.ofBijective φ_fun ⟨hφ_inj, hφ_surj⟩
  have hcard_prod : d * e = n := by
    simpa [Fintype.card_prod, ZMod.card, Fintype.card_fin] using Fintype.card_congr φ0
  have hd_mem : d ∈ n.divisors := Nat.mem_divisors.2 ⟨⟨e, hcard_prod.symm⟩, by omega⟩
  have he_eq : e = n / d := by rw [← hcard_prod, Nat.mul_div_right e hd_pos]
  subst he_eq
  have hφ0_base : φ0 (0, ⟨0, he_pos⟩) = x₀ := by change φ_fun (0, ⟨0, he_pos⟩) = x₀; simp [φ_fun]
  refine ⟨⟨⟨d, hd_mem⟩, r, ⟨φ0, hφ0_base⟩⟩, Subtype.ext (funext fun i ↦ Equiv.ext fun y ↦ ?_)⟩
  fin_cases i
  · change φ_fun (torusShift0 d (n / d) (φ0.symm y)) = π₀ y
    rw [hφ_shift0]; exact congrArg π₀ (φ0.apply_symm_apply y)
  · change φ_fun (torusShift1 d (n / d) he_pos r (φ0.symm y)) = π₁ y
    rw [hφ_shift1]; exact congrArg π₁ (φ0.apply_symm_apply y)

private def optionComplEquiv {α : Type*} [DecidableEq α] (a₀ : α) :
    Option { x : α // x ≠ a₀ } ≃ α where
  toFun o := Option.casesOn o a₀ Subtype.val
  invFun x := if hx : x = a₀ then none else some ⟨x, hx⟩
  left_inv o := by cases o with | none => simp | some x => simp [x.2]
  right_inv x := by by_cases hx : x = a₀ <;> simp [hx]

private theorem card_pointed_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} (ha : Fintype.card α = n) (hb : Fintype.card β = n)
    (a₀ : α) (b₀ : β) :
    Fintype.card { φ : α ≃ β // φ a₀ = b₀ } = (n - 1).factorial := by
  let eα := optionComplEquiv a₀
  let eβ := optionComplEquiv b₀
  let restrictEquiv : ({ x : α // x ≠ a₀ } ≃ { y : β // y ≠ b₀ }) ≃
      { φ : α ≃ β // φ a₀ = b₀ } :=
    { toFun := fun ψ ↦
        ⟨eα.symm.trans ((Equiv.optionCongr ψ).trans eβ), by simp [eα, eβ, optionComplEquiv]⟩
      invFun := fun ⟨φ, hφ⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, fun h ↦ hx (φ.injective (h.trans hφ.symm))⟩
          invFun := fun ⟨y, hy⟩ ↦
            ⟨φ.symm y, fun h ↦ hy ((φ.apply_symm_apply y).symm.trans ((congrArg φ h).trans hφ))⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }
      left_inv := fun ψ ↦ by ext ⟨x, hx⟩; simp [eα, eβ, optionComplEquiv, hx]
      right_inv := fun ⟨φ, hφ⟩ ↦ by
        ext x
        by_cases hx : x = a₀
        · subst hx; simpa [eα, eβ, optionComplEquiv] using hφ.symm
        · simp [eα, eβ, optionComplEquiv, hx] }
  have hcard_α : Fintype.card { x : α // x ≠ a₀ } = n - 1 := by
    have hc := Fintype.card_congr eα; rw [Fintype.card_option, ha] at hc; omega
  have hcard_β : Fintype.card { y : β // y ≠ b₀ } = n - 1 := by
    have hc := Fintype.card_congr eβ; rw [Fintype.card_option, hb] at hc; omega
  rw [← Fintype.card_congr restrictEquiv,
    Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hcard_α)
      (Fintype.equivFinOfCardEq hcard_β)), Fintype.card_perm, Fintype.card_fin]

/-- Single-orbit d'Arcais theorem: for $n \ge 1$, the number of commuting pairs in $S_n$ acting
transitively on $\mathrm{Fin}\, n$ equals $(n - 1)! \, \sigma_1(n)$. -/
theorem dArcais_one {n : ℕ} (hn : 1 ≤ n) :
    dArcais n 1 = (n - 1).factorial * ArithmeticFunction.sigma 1 n := by
  classical
  rw [dArcais_def, dArcaisGen_def]
  let bij := Equiv.ofBijective (torusParamToTuple hn)
    ⟨torusParamToTuple_injective hn, torusParamToTuple_surjective hn⟩
  rw [← Fintype.card_congr bij, Fintype.card_sigma]
  have hterm : ∀ d : n.divisors,
      Fintype.card
        (ZMod d.1 ×
          { φ : ZMod d.1 × Fin (n / d.1) ≃ Fin n //
              φ (0, ⟨0, Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors d.2))
                (Nat.pos_of_mem_divisors d.2)⟩) = ⟨0, hn⟩ }) =
        (n - 1).factorial * d.1 := by
    intro ⟨d, hd⟩
    have _ : NeZero d := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)⟩
    have hcard_dom : Fintype.card (ZMod d × Fin (n / d)) = n := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [Fintype.card_prod, ZMod.card,
      card_pointed_equiv hcard_dom (Fintype.card_fin n), mul_comm]
  simp_rw [hterm]
  rw [Finset.univ_eq_attach, Finset.sum_attach n.divisors (fun d ↦ (n - 1).factorial * d),
    ← Finset.mul_sum, ArithmeticFunction.sigma_apply]
  simp

/-- Single-orbit normalized ratio: for $n \ge 1$, $\alpha(n, 1) = \sigma_1(n) / n$. -/
theorem alpha_one {n : ℕ} (hn : 1 ≤ n) :
    alpha n 1 = (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) := by
  rw [alpha_def, dArcais_one hn]
  have hn_fac : n.factorial = n * (n - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.factorial_one, hn_fac]
  push_cast
  rw [one_mul, mul_comm ((n - 1).factorial : ℝ), mul_div_mul_right _ _ hfac_ne]

/-- Abundance-index divisor sum representation: for $n \ge 1$,
$\alpha(n, 1) = \sum_{d \mid n} 1 / d$. -/
theorem alpha_one_eq_sum_divisors {n : ℕ} (hn : 1 ≤ n) :
    alpha n 1 = ∑ d ∈ n.divisors, (1 : ℝ) / (d : ℝ) := by
  rw [alpha_one hn, ArithmeticFunction.sigma_apply]
  simp only [pow_one, Nat.cast_sum]
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) (by omega),
      ← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) (by omega), heq]
  · intro d hd
    exact ⟨n / d, Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)⟩
  · intro d hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), Nat.cast_mul]
    rw [div_mul_eq_div_mul_one_div, div_self hd_ne, one_mul]

/-! ### Orbit-partition Bell transform, convolution recurrence, and positivity -/

private def extendZeroFiber {α : Type*} [DecidableEq α] {k : ℕ} (S : Finset α)
    (c' : { x : α // x ∉ S } → Fin k) (x : α) : Fin (k + 1) :=
  if hx : x ∈ S then 0 else (c' ⟨x, hx⟩).succ

private theorem filter_extendZeroFiber_zero {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (S : Finset α) (c' : { x : α // x ∉ S } → Fin k) :
    Finset.univ.filter (fun x ↦ extendZeroFiber S c' x = 0) = S := by
  refine Finset.ext fun x ↦ ?_
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, extendZeroFiber]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx, Fin.succ_ne_zero]

private theorem card_filter_extendZeroFiber_succ {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (S : Finset α) (c' : { x : α // x ∉ S } → Fin k) (i : Fin k) :
    (Finset.univ.filter (fun x ↦ extendZeroFiber S c' x = i.succ)).card =
      (Finset.univ.filter (fun u : { x : α // x ∉ S } ↦ c' u = i)).card := by
  have himg : (Finset.univ.filter (fun u : { x : α // x ∉ S } ↦ c' u = i)).image Subtype.val =
      Finset.univ.filter (fun x ↦ extendZeroFiber S c' x = i.succ) := by
    refine Finset.ext fun x ↦ ?_
    rw [Finset.mem_image, Finset.mem_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extendZeroFiber]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl, rfl⟩
      simp [hy]
    · intro h
      by_cases hx : x ∈ S
      · exfalso; simp only [hx, ↓reduceDIte] at h; exact Fin.succ_ne_zero i h.symm
      · simp only [hx, ↓reduceDIte, Fin.succ_inj] at h
        exact ⟨⟨x, hx⟩, h, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

private theorem card_fun_fiber_eq_multinomial :
    ∀ (k : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (ν : Fin k → ℕ),
      ∑ j : Fin k, ν j = Fintype.card α →
      Fintype.card { c : α → Fin k //
        ∀ j : Fin k, (Finset.univ.filter (fun x ↦ c x = j)).card = ν j } =
        Nat.multinomial Finset.univ ν
  | 0, α, _, _, ν, hsum => by
    have _ : IsEmpty α := Fintype.card_eq_zero_iff.1 (by simpa using hsum.symm)
    rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, Nat.multinomial_empty]
    exact Fintype.card_eq_one_iff.2
      ⟨⟨isEmptyElim, fun j ↦ Fin.elim0 j⟩, fun ⟨_, _⟩ ↦ Subtype.ext (funext isEmptyElim)⟩
  | k + 1, α, _, _, ν, hsum => by
    let Dom := Finset.univ.filter
      (fun c : α → Fin (k + 1) ↦
        ∀ j : Fin (k + 1), (Finset.univ.filter (fun x ↦ c x = j)).card = ν j)
    have hdom_card : Fintype.card { c : α → Fin (k + 1) //
        ∀ j : Fin (k + 1), (Finset.univ.filter (fun x ↦ c x = j)).card = ν j } = Dom.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun c ↦ by simp [Dom])
    rw [hdom_card]
    have hmaps : ∀ c ∈ Dom,
        Finset.univ.filter (fun x ↦ c x = 0) ∈ Finset.univ.powersetCard (ν 0) := by
      intro c hc
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.1 hc).2 0⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hsum_succ : ν 0 + ∑ i : Fin k, ν i.succ = Fintype.card α := by
      simpa [Fin.sum_univ_succ] using hsum
    have hfiber : ∀ S ∈ Finset.univ.powersetCard (ν 0),
        (Dom.filter (fun c ↦ Finset.univ.filter (fun x ↦ c x = 0) = S)).card =
          Nat.multinomial Finset.univ (fun i : Fin k ↦ ν i.succ) := by
      intro S hS
      have hS_card : S.card = ν 0 := (Finset.mem_powersetCard.1 hS).2
      have hbij_S : (Dom.filter (fun c ↦ Finset.univ.filter (fun x ↦ c x = 0) = S)).card =
          Fintype.card { c' : { x : α // x ∉ S } → Fin k //
            ∀ i : Fin k, (Finset.univ.filter (fun u ↦ c' u = i)).card = ν i.succ } := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun c hc_mem ↦
            let hc_dom := (Finset.mem_filter.1 (Finset.mem_filter.1 hc_mem).1).2
            let hS_eq := (Finset.mem_filter.1 hc_mem).2
            let c' : { x : α // x ∉ S } → Fin k := fun u ↦
              Fin.pred (c u.1) (fun h0 ↦
                u.2 (Eq.mp (congrArg (u.1 ∈ ·) hS_eq)
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)))
            ⟨c', fun i ↦ by
              have hrec : extendZeroFiber S c' = c := by
                ext x
                dsimp only [extendZeroFiber, c']
                by_cases hx : x ∈ S
                · have hx' : x ∈ Finset.univ.filter (fun y ↦ c y = 0) :=
                    Eq.mp (congrArg (x ∈ ·) hS_eq.symm) hx
                  have hx0 : c x = 0 := (Finset.mem_filter.1 hx').2
                  simp [hx, hx0]
                · simp [hx, Fin.succ_pred]
              rw [← card_filter_extendZeroFiber_succ S c' i, hrec, hc_dom i.succ]⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ heq ↦ by
            have hS1 := (Finset.mem_filter.1 hc₁).2
            have hS2 := (Finset.mem_filter.1 hc₂).2
            refine funext fun x ↦ ?_
            by_cases hx : x ∈ S
            · have hx1 : x ∈ Finset.univ.filter (fun y ↦ c₁ y = 0) :=
                Eq.mp (congrArg (x ∈ ·) hS1.symm) hx
              have hx2 : x ∈ Finset.univ.filter (fun y ↦ c₂ y = 0) :=
                Eq.mp (congrArg (x ∈ ·) hS2.symm) hx
              rw [(Finset.mem_filter.1 hx1).2, (Finset.mem_filter.1 hx2).2]
            · have hp := congrFun (congrArg Subtype.val heq) ⟨x, hx⟩
              dsimp only at hp
              exact by simpa [Fin.succ_pred] using congrArg Fin.succ hp)
          (fun ⟨c', hc'⟩ _ ↦
            ⟨extendZeroFiber S c',
              Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦
                Fin.cases (by rw [filter_extendZeroFiber_zero, hS_card])
                  (fun i ↦ by rw [card_filter_extendZeroFiber_succ, hc' i]) j⟩,
               filter_extendZeroFiber_zero S c'⟩,
              Subtype.ext (funext fun ⟨x, hx⟩ ↦ by simp [extendZeroFiber, hx])⟩)
      rw [hbij_S]
      have hcard_compl : Fintype.card { x : α // x ∉ S } = Fintype.card α - ν 0 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hS_card]
      exact card_fun_fiber_eq_multinomial k (fun i ↦ ν i.succ) (by omega)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ]
    have hpos : 0 < ∏ j : Fin (k + 1), (ν j).factorial :=
      Finset.prod_pos fun j _ ↦ Nat.factorial_pos (ν j)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [Nat.multinomial_spec, hsum, Fin.prod_univ_succ]
    calc ((ν 0).factorial * ∏ i : Fin k, (ν i.succ).factorial) *
          ((Fintype.card α).choose (ν 0) * Nat.multinomial Finset.univ (fun i : Fin k ↦ ν i.succ))
        = (Fintype.card α).choose (ν 0) * (ν 0).factorial *
            ((∏ i : Fin k, (ν i.succ).factorial) *
              Nat.multinomial Finset.univ (fun i : Fin k ↦ ν i.succ)) := by ring
      _ = (Fintype.card α).choose (ν 0) * (ν 0).factorial *
            (Fintype.card α - ν 0).factorial := by
          rw [Nat.multinomial_spec, show (∑ i : Fin k, ν i.succ) = Fintype.card α - ν 0 by omega]
      _ = (Fintype.card α).factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)

private def IsOrbitLabeling {l n k : ℕ} (π : Fin l → Equiv.Perm (Fin n))
    (c : Fin n → Fin k) : Prop :=
  Function.Surjective c ∧
    ∀ x y : Fin n, c x = c y ↔
      (⟦x⟧ : MulAction.orbitRel.Quotient (tupleSubgroup π) (Fin n)) = ⟦y⟧

private noncomputable instance instDecidableIsOrbitLabeling {l n k : ℕ}
    (π : Fin l → Equiv.Perm (Fin n)) (c : Fin n → Fin k) :
    Decidable (IsOrbitLabeling π c) := by classical exact inferInstance

private noncomputable def orbitLabelingEquivQuotientEquiv {l n k : ℕ}
    (π : Fin l → Equiv.Perm (Fin n)) :
    { c : Fin n → Fin k // IsOrbitLabeling π c } ≃
      (MulAction.orbitRel.Quotient (tupleSubgroup π) (Fin n) ≃ Fin k) where
  toFun := fun ⟨c, hsurj, hiff⟩ ↦
    Equiv.ofBijective (Quotient.lift c fun x y hxy ↦ (hiff x y).2 (Quotient.sound hxy))
      ⟨fun q₁ q₂ hq ↦ by
        rcases Quotient.mk''_surjective q₁ with ⟨x, rfl⟩
        rcases Quotient.mk''_surjective q₂ with ⟨y, rfl⟩
        exact (hiff x y).1 hq,
       fun j ↦ by rcases hsurj j with ⟨x, hx⟩; exact ⟨⟦x⟧, hx⟩⟩
  invFun := fun e ↦ ⟨fun x ↦ e ⟦x⟧, e.surjective.comp Quotient.mk''_surjective,
    fun _ _ ↦ e.injective.eq_iff⟩
  left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
  right_inv := fun e ↦ by ext q; rcases Quotient.mk''_surjective q with ⟨x, rfl⟩; rfl

private def fiberPreservingSubgroup {n k : ℕ} (c : Fin n → Fin k) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := { g | ∀ x, c (g x) = c x }
  one_mem' _ := rfl
  mul_mem' hg₁ hg₂ x := (hg₁ _).trans (hg₂ x)
  inv_mem' {g} hg x := (hg (g⁻¹ x)).symm.trans (congrArg c (g.apply_symm_apply x))

private noncomputable def fiberIso {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) :
    Fin (Finset.univ.filter (fun x ↦ c x = j)).card ≃ { x : Fin n // c x = j } :=
  (Fintype.equivFinOfCardEq (Fintype.card_of_subtype
    (Finset.univ.filter (fun x ↦ c x = j)) fun _ ↦ by simp)).symm

private def fiberResPerm {n k : ℕ} (c : Fin n → Fin k) (j : Fin k)
    (g : fiberPreservingSubgroup c) : Equiv.Perm { x : Fin n // c x = j } where
  toFun u := ⟨g.1 u.1, (g.2 u.1).trans u.2⟩
  invFun u := ⟨g.1⁻¹ u.1, ((fiberPreservingSubgroup c).inv_mem g.2 u.1).trans u.2⟩
  left_inv u := Subtype.ext (g.1.left_inv u.1)
  right_inv u := Subtype.ext (g.1.right_inv u.1)

private noncomputable def fiberResHom {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) :
    fiberPreservingSubgroup c →*
      Equiv.Perm (Fin (Finset.univ.filter (fun x ↦ c x = j)).card) where
  toFun g := (fiberIso c j).symm.permCongr (fiberResPerm c j g)
  map_one' := Equiv.ext fun _ ↦ by simp [fiberResPerm]
  map_mul' _ _ := Equiv.ext fun _ ↦ by
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, fiberResPerm, Equiv.coe_fn_mk]
    rfl

private noncomputable def fiberGlueEquiv {n k : ℕ} (c : Fin n → Fin k) :
    fiberPreservingSubgroup c ≃
      ∀ j : Fin k, Equiv.Perm (Fin (Finset.univ.filter (fun x ↦ c x = j)).card) :=
  let etot : (Σ j : Fin k, Fin (Finset.univ.filter (fun x ↦ c x = j)).card) ≃ Fin n :=
    (Equiv.sigmaCongrRight (fiberIso c)).trans (Equiv.sigmaFiberEquiv c)
  { toFun := fun g j ↦ fiberResHom c j g
    invFun := fun σ ↦
      ⟨etot.permCongr (Equiv.sigmaCongrRight σ), fun x ↦ by
        rcases etot.surjective x with ⟨⟨j, u⟩, rfl⟩
        rw [Equiv.permCongr_apply, etot.symm_apply_apply]
        change c (fiberIso c j (σ j u)).1 = c (fiberIso c j u).1
        rw [(fiberIso c j (σ j u)).2, (fiberIso c j u).2]⟩
    left_inv := fun g ↦ Subtype.ext (Equiv.ext fun x ↦ by
      rcases etot.surjective x with ⟨⟨j, u⟩, rfl⟩
      simp only [Equiv.permCongr_apply, etot.symm_apply_apply, Equiv.sigmaCongrRight_apply]
      change (fiberIso c j (((fiberIso c j).symm.permCongr (fiberResPerm c j g)) u)).1 =
        g.1 (fiberIso c j u).1
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl)
    right_inv := fun σ ↦ funext fun j ↦ Equiv.ext fun u ↦ by
      have happ : (etot.permCongr (Equiv.sigmaCongrRight σ)) (etot ⟨j, u⟩) =
          (fiberIso c j (σ j u)).1 := by
        rw [Equiv.permCongr_apply, etot.symm_apply_apply]; rfl
      change ((fiberIso c j).symm
        ⟨(etot.permCongr (Equiv.sigmaCongrRight σ)) (etot ⟨j, u⟩), _⟩) = σ j u
      have hsub : (⟨(etot.permCongr (Equiv.sigmaCongrRight σ)) (etot ⟨j, u⟩),
          by rw [happ]; exact (fiberIso c j (σ j u)).2⟩ :
          { x : Fin n // c x = j }) = fiberIso c j (σ j u) := Subtype.ext happ
      exact (congrArg (fiberIso c j).symm hsub).trans ((fiberIso c j).symm_apply_apply (σ j u)) }

private theorem isOrbitLabeling_iff_fiber {l n k : ℕ} (c : Fin n → Fin k)
    (hc : Function.Surjective c) (π : Fin l → fiberPreservingSubgroup c) :
    (IsCommutingTuple (fun i ↦ (π i).1) ∧ IsOrbitLabeling (fun i ↦ (π i).1) c) ↔
      ∀ j : Fin k,
        IsCommutingTuple (fun i ↦ fiberResHom c j (π i)) ∧
          orbitCount (fun i ↦ fiberResHom c j (π i)) = 1 := by
  classical
  let π_raw : Fin l → Equiv.Perm (Fin n) := fun i ↦ (π i).1
  let τ : ∀ j : Fin k, Fin l → Equiv.Perm (Fin (Finset.univ.filter (fun x ↦ c x = j)).card) :=
    fun j i ↦ fiberResHom c j (π i)
  have hcomm_iff : IsCommutingTuple π_raw ↔ ∀ j : Fin k, IsCommutingTuple (τ j) :=
    ⟨fun h j i₁ i₂ ↦ by
      change fiberResHom c j (π i₁) * fiberResHom c j (π i₂) =
        fiberResHom c j (π i₂) * fiberResHom c j (π i₁)
      rw [← map_mul, ← map_mul]
      exact congrArg (fiberResHom c j) (Subtype.ext (h i₁ i₂)),
     fun h i₁ i₂ ↦ congrArg Subtype.val ((fiberGlueEquiv c).injective (funext fun j ↦ by
      change fiberResHom c j (π i₁ * π i₂) = fiberResHom c j (π i₂ * π i₁)
      rw [map_mul, map_mul]; exact h j i₁ i₂))⟩
  let G_sub : Subgroup (fiberPreservingSubgroup c) := Subgroup.closure (Set.range π)
  have hmap_raw : G_sub.map (fiberPreservingSubgroup c).subtype = tupleSubgroup π_raw := by
    rw [tupleSubgroup_def, MonoidHom.map_closure]; congr 1; ext g; simp [π_raw]
  have hmap_j : ∀ j : Fin k, G_sub.map (fiberResHom c j) = tupleSubgroup (τ j) := fun j ↦ by
    rw [tupleSubgroup_def, MonoidHom.map_closure]; congr 1; ext h; simp [τ]
  have horb_j : ∀ (j : Fin k) (u v : Fin (Finset.univ.filter (fun x ↦ c x = j)).card),
      ((⟦(fiberIso c j u).1⟧ : MulAction.orbitRel.Quotient (tupleSubgroup π_raw) (Fin n)) =
        ⟦(fiberIso c j v).1⟧) ↔
      ((⟦u⟧ : MulAction.orbitRel.Quotient (tupleSubgroup (τ j)) _) = ⟦v⟧) := by
    intro j u v
    rw [Quotient.eq'', Quotient.eq'']
    constructor
    · rintro ⟨⟨g, hg⟩, hgv⟩
      change g (fiberIso c j v).1 = (fiberIso c j u).1 at hgv
      rw [← hmap_raw] at hg
      rcases Subgroup.mem_map.1 hg with ⟨g', hg', rfl⟩
      refine ⟨⟨fiberResHom c j g', hmap_j j ▸ Subgroup.mem_map_of_mem _ hg'⟩, ?_⟩
      change ((fiberIso c j).symm ⟨g'.1 (fiberIso c j v).1, _⟩) = u
      have hsub : (⟨g'.1 (fiberIso c j v).1,
          (g'.2 (fiberIso c j v).1).trans (fiberIso c j v).2⟩ :
          { x : Fin n // c x = j }) = fiberIso c j u := Subtype.ext hgv
      exact (congrArg (fiberIso c j).symm hsub).trans ((fiberIso c j).symm_apply_apply u)
    · rintro ⟨⟨h, hh⟩, hhv⟩
      change h v = u at hhv
      rw [← hmap_j j] at hh
      rcases Subgroup.mem_map.1 hh with ⟨g', hg', rfl⟩
      refine ⟨⟨g'.1, hmap_raw ▸ Subgroup.mem_map_of_mem _ hg'⟩, ?_⟩
      change g'.1 (fiberIso c j v).1 = (fiberIso c j u).1
      have h1 : (fiberIso c j ((fiberResHom c j g') v)).1 = (fiberIso c j u).1 :=
        congrArg (fun w ↦ (fiberIso c j w).1) hhv
      dsimp only [fiberResHom, MonoidHom.coe_mk, OneHom.coe_mk] at h1
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at h1
      exact h1
  have hlabel_iff : IsOrbitLabeling π_raw c ↔ ∀ j : Fin k, orbitCount (τ j) = 1 := by
    refine ⟨fun ⟨_, hiff⟩ j ↦ ?_, fun horb1 ↦ ⟨hc, fun x y ↦ ⟨fun hxy ↦ ?_, fun hmk ↦ ?_⟩⟩⟩
    · rcases hc j with ⟨x₀, hx₀⟩
      have hpos : 0 < (Finset.univ.filter (fun x ↦ c x = j)).card :=
        Finset.card_pos.2 ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀⟩⟩
      have hsub : Subsingleton (MulAction.orbitRel.Quotient (tupleSubgroup (τ j)) _) :=
        ⟨fun q₁ q₂ ↦ by
          rcases Quotient.mk''_surjective q₁ with ⟨u, rfl⟩
          rcases Quotient.mk''_surjective q₂ with ⟨v, rfl⟩
          exact (horb_j j u v).1 ((hiff _ _).1 ((fiberIso c j u).2.trans (fiberIso c j v).2.symm))⟩
      have hle : orbitCount (τ j) ≤ 1 := by
        rw [orbitCount_def]; exact Fintype.card_le_one_iff_subsingleton.2 hsub
      have hge := orbitCount_pos hpos (τ j)
      omega
    · let j := c x
      let u := (fiberIso c j).symm ⟨x, rfl⟩
      let v := (fiberIso c j).symm ⟨y, hxy.symm⟩
      have hu : (fiberIso c j u).1 = x := congrArg Subtype.val ((fiberIso c j).apply_symm_apply _)
      have hv : (fiberIso c j v).1 = y := congrArg Subtype.val ((fiberIso c j).apply_symm_apply _)
      rw [← hu, ← hv, horb_j j u v]
      have hsub : Subsingleton (MulAction.orbitRel.Quotient (tupleSubgroup (τ j)) _) :=
        Fintype.card_le_one_iff_subsingleton.1 (by rw [← orbitCount_def, horb1 j])
      exact hsub.elim _ _
    · rcases Quotient.exact hmk with ⟨⟨g, hg⟩, hgy⟩
      change g y = x at hgy
      rw [← hmap_raw] at hg
      rcases Subgroup.mem_map.1 hg with ⟨g', _, rfl⟩
      exact hgy ▸ g'.2 y
  rw [hcomm_iff, hlabel_iff, forall_and]

/-- General orbit-partition Bell-transform identity in `ℕ`: for all `l, n, k : ℕ`,
`k! * A(l, n, k)` equals the multinomial sum over positive compositions of `n` into `k` parts. -/
theorem factorial_mul_dArcaisGen_eq_sum (l n k : ℕ) :
    k.factorial * dArcaisGen l n k =
      ∑ ν ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
          (fun ν ↦ ∑ j : Fin k, ν j = n),
        Nat.multinomial Finset.univ ν * ∏ j : Fin k, dArcaisGen l (ν j) 1 := by
  classical
  let Labeled :=
    { p : (Fin l → Equiv.Perm (Fin n)) × (Fin n → Fin k) //
      IsCommutingTuple p.1 ∧ IsOrbitLabeling p.1 p.2 }
  have hleft : Fintype.card Labeled = k.factorial * dArcaisGen l n k := by
    let eLeft1 : Labeled ≃
        Σ π : { π : Fin l → Equiv.Perm (Fin n) // IsCommutingTuple π },
          { c : Fin n → Fin k // IsOrbitLabeling π.1 c } :=
      { toFun := fun ⟨⟨π, c⟩, hπ, hc⟩ ↦ ⟨⟨π, hπ⟩, ⟨c, hc⟩⟩
        invFun := fun ⟨⟨π, hπ⟩, ⟨c, hc⟩⟩ ↦ ⟨(π, c), hπ, hc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eLeft1, Fintype.card_sigma]
    have hfiber : ∀ π : { π : Fin l → Equiv.Perm (Fin n) // IsCommutingTuple π },
        Fintype.card { c : Fin n → Fin k // IsOrbitLabeling π.1 c } =
          if orbitCount π.1 = k then k.factorial else 0 := by
      intro π
      rw [Fintype.card_congr (orbitLabelingEquivQuotientEquiv π.1)]
      split_ifs with hk
      · rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hk) (Equiv.refl _)),
          Fintype.card_perm, Fintype.card_fin]
      · exact Fintype.card_eq_zero_iff.2 ⟨fun e ↦ hk (by
          rw [orbitCount_def, Fintype.card_congr e, Fintype.card_fin])⟩
    simp_rw [hfiber]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm, dArcaisGen_def]
    congr 1
    refine (Fintype.card_of_subtype _
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))).symm.trans ?_
    exact Fintype.card_congr
      { toFun := fun ⟨⟨π, hπ⟩, hk⟩ ↦ ⟨π, hπ, hk⟩
        invFun := fun ⟨π, hπ, hk⟩ ↦ ⟨⟨π, hπ⟩, hk⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hright : Fintype.card Labeled =
      ∑ ν ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
          (fun ν ↦ ∑ j : Fin k, ν j = n),
        Nat.multinomial Finset.univ ν * ∏ j : Fin k, dArcaisGen l (ν j) 1 := by
    let eRight1 : Labeled ≃
        Σ c : { c : Fin n → Fin k // Function.Surjective c },
          { π : Fin l → Equiv.Perm (Fin n) // IsCommutingTuple π ∧ IsOrbitLabeling π c.1 } :=
      { toFun := fun ⟨⟨π, c⟩, hπ, hc⟩ ↦ ⟨⟨c, hc.1⟩, ⟨π, hπ, hc⟩⟩
        invFun := fun ⟨c, ⟨π, hπ, hc⟩⟩ ↦ ⟨(π, c.1), hπ, hc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eRight1, Fintype.card_sigma]
    have hfiber_c : ∀ c : { c : Fin n → Fin k // Function.Surjective c },
        Fintype.card { π : Fin l → Equiv.Perm (Fin n) //
          IsCommutingTuple π ∧ IsOrbitLabeling π c.1 } =
          ∏ j : Fin k, dArcaisGen l (Finset.univ.filter (fun x ↦ c.1 x = j)).card 1 := by
      intro ⟨c, hc⟩
      have hpres : ∀ π : Fin l → Equiv.Perm (Fin n),
          IsOrbitLabeling π c → ∀ i : Fin l, π i ∈ fiberPreservingSubgroup c :=
        fun π ⟨_, hiff⟩ i x ↦
          (hiff (π i x) x).2 (Quotient.sound ⟨⟨π i, mem_tupleSubgroup_of_index π i⟩, rfl⟩)
      let eSub : { π : Fin l → Equiv.Perm (Fin n) //
            IsCommutingTuple π ∧ IsOrbitLabeling π c } ≃
          ∀ j : Fin k,
            { τ : Fin l → Equiv.Perm (Fin (Finset.univ.filter (fun x ↦ c x = j)).card) //
              IsCommutingTuple τ ∧ orbitCount τ = 1 } :=
        { toFun := fun ⟨π, hπ, hlab⟩ j ↦
            ⟨fun i ↦ fiberResHom c j ⟨π i, hpres π hlab i⟩,
             (isOrbitLabeling_iff_fiber c hc fun i ↦ ⟨π i, hpres π hlab i⟩).1 ⟨hπ, hlab⟩ j⟩
          invFun := fun τ ↦
            let π_sub : Fin l → fiberPreservingSubgroup c :=
              fun i ↦ (fiberGlueEquiv c).symm (fun j ↦ (τ j).1 i)
            have hres : ∀ j i, fiberResHom c j (π_sub i) = (τ j).1 i := fun j i ↦
              congrFun ((fiberGlueEquiv c).apply_symm_apply (fun j' ↦ (τ j').1 i)) j
            ⟨fun i ↦ (π_sub i).1,
             (isOrbitLabeling_iff_fiber c hc π_sub).2 fun j ↦ by simp_rw [hres j]; exact (τ j).2⟩
          left_inv := fun ⟨π, hπ, hlab⟩ ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val
            ((fiberGlueEquiv c).symm_apply_apply ⟨π i, hpres π hlab i⟩))
          right_inv := fun τ ↦ funext fun j ↦ Subtype.ext (funext fun i ↦
            congrFun ((fiberGlueEquiv c).apply_symm_apply (fun j' ↦ (τ j').1 i)) j) }
      rw [Fintype.card_congr eSub, Fintype.card_pi]
      exact Finset.prod_congr rfl fun j _ ↦ (dArcaisGen_def _ _ _).symm
    simp_rw [hfiber_c]
    let CompSet :=
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun ν ↦ ∑ j : Fin k, ν j = n)
    let νOf : { c : Fin n → Fin k // Function.Surjective c } → Fin k → ℕ :=
      fun c j ↦ (Finset.univ.filter (fun x ↦ c.1 x = j)).card
    have hν_mem : ∀ c : { c : Fin n → Fin k // Function.Surjective c }, νOf c ∈ CompSet := by
      intro ⟨c, hc⟩
      simp only [CompSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun j ↦ ⟨?_, (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩, ?_⟩
      · rcases hc j with ⟨x, hx⟩
        exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
      · simpa [Finset.card_fin] using (Finset.card_eq_sum_card_fiberwise
          (f := c) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [← Finset.sum_fiberwise_of_maps_to (fun c _ ↦ hν_mem c)]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hν_parsed := Finset.mem_filter.1 hν
    have hν_Icc : ∀ j : Fin k, 1 ≤ ν j ∧ ν j ≤ n := fun j ↦
      Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 hν_parsed.1) j)
    have hconst : ∀ c ∈ Finset.univ.filter
        (fun c : { c : Fin n → Fin k // Function.Surjective c } ↦ νOf c = ν),
        (∏ j : Fin k, dArcaisGen l (νOf c j) 1) = ∏ j : Fin k, dArcaisGen l (ν j) 1 :=
      fun _ hc_mem ↦ by rw [(Finset.mem_filter.1 hc_mem).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    refine (Fintype.card_of_subtype _
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))).symm.trans ?_
    have hcard_eq : Fintype.card
        { c : { c : Fin n → Fin k // Function.Surjective c } // νOf c = ν } =
        Fintype.card { c : Fin n → Fin k //
          ∀ j : Fin k, (Finset.univ.filter (fun x ↦ c x = j)).card = ν j } :=
      Fintype.card_congr
        { toFun := fun ⟨⟨c, _⟩, hmem⟩ ↦ ⟨c, congrFun hmem⟩
          invFun := fun ⟨c, hc_card⟩ ↦
            ⟨⟨c, fun j ↦ by
              rcases Finset.card_pos.1 (hc_card j ▸ (hν_Icc j).1) with ⟨x, hx⟩
              exact ⟨x, (Finset.mem_filter.1 hx).2⟩⟩, funext hc_card⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq]
    exact card_fun_fiber_eq_multinomial k ν (hν_parsed.2.trans (Fintype.card_fin n).symm)
  exact hleft.symm.trans hright

/-- Bell-transform formula for the normalized d'Arcais coefficients:
$\alpha(n, k) = \sum_{\nu_1 + \dots + \nu_k = n} \prod_{j=1}^k \frac{\sigma_1(\nu_j)}{\nu_j}$. -/
theorem alpha_eq_bell_sum (n k : ℕ) :
    alpha n k =
      ∑ ν ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
          (fun ν ↦ ∑ j : Fin k, ν j = n),
        ∏ j : Fin k, ((ArithmeticFunction.sigma 1 (ν j) : ℝ) / (ν j : ℝ)) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (factorial_mul_dArcaisGen_eq_sum 2 n k)
  push_cast at hnat
  rw [alpha_def, dArcais_def, hnat, Finset.sum_div]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_parsed := Finset.mem_filter.1 hν
  have hν_Icc : ∀ j : Fin k, 1 ≤ ν j := fun j ↦
    (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 hν_parsed.1) j)).1
  have hmult : (Nat.multinomial Finset.univ ν : ℝ) * (∏ j : Fin k, ((ν j).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.multinomial_spec Finset.univ ν).trans (by rw [hν_parsed.2])
  have hmult_ne : (Nat.multinomial Finset.univ ν : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.multinomial_pos _ _))
  rw [← hmult, mul_div_mul_left _ _ hmult_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : ((dArcaisGen 2 (ν j) 1 : ℝ) / ((ν j).factorial : ℝ)) = alpha (ν j) 1 := by
    simp [alpha_def, dArcais_def]
  rw [h1, alpha_one (hν_Icc j)]

/-- Bell-transform formula for the d'Arcais numbers $A(2, n, k)$ over $\mathbb{R}$. -/
theorem dArcais_cast_eq_bell_sum (n k : ℕ) :
    (dArcais n k : ℝ) =
      (n.factorial : ℝ) / (k.factorial : ℝ) *
        ∑ ν ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
            (fun ν ↦ ∑ j : Fin k, ν j = n),
          ∏ j : Fin k, ((ArithmeticFunction.sigma 1 (ν j) : ℝ) / (ν j : ℝ)) := by
  rw [← alpha_eq_bell_sum, alpha_def]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [div_mul_div_comm, mul_comm (n.factorial : ℝ), mul_assoc,
    mul_div_mul_left _ _ hk_ne, mul_div_cancel_right₀ _ hn_ne]

/-- Additive divisor-ratio convolution recurrence: for $K \ge 1$,
$\alpha(n, K + 1) = \sum_{m=1}^{n-1} \alpha(m, K) \, \alpha(n - m, 1)$. -/
theorem alpha_succ_eq_sum {K n : ℕ} (hK : 1 ≤ K) :
    alpha n (K + 1) = ∑ m ∈ Finset.Icc 1 (n - 1), alpha m K * alpha (n - m) 1 := by
  by_cases hn2 : n ≤ 1
  · rw [alpha_eq_zero_of_lt (by omega), Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
  · push Not at hn2
    let f : ℕ → ℝ := fun r ↦ (ArithmeticFunction.sigma 1 r : ℝ) / (r : ℝ)
    let CompBig :=
      (Fintype.piFinset fun _ : Fin (K + 1) ↦ Finset.Icc 1 n).filter
        (fun ν ↦ ∑ j : Fin (K + 1), ν j = n)
    let initSum : (Fin (K + 1) → ℕ) → ℕ := fun ν ↦ ∑ j : Fin K, ν (Fin.castSucc j)
    have hmaps : ∀ ν ∈ CompBig, initSum ν ∈ Finset.Icc 1 (n - 1) := by
      intro ν hν
      have hp := Finset.mem_filter.1 hν
      have hIcc : ∀ j : Fin (K + 1), 1 ≤ ν j ∧ ν j ≤ n := fun j ↦
        Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 hp.1) j)
      have hsplit : initSum ν + ν (Fin.last K) = n := by
        simpa [initSum, Fin.sum_univ_castSucc] using hp.2
      let i0 : Fin K := ⟨0, hK⟩
      have hge1 : 1 ≤ initSum ν := (hIcc i0.castSucc).1.trans
        (Finset.single_le_sum (f := fun j : Fin K ↦ ν j.castSucc)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0))
      have hlast := (hIcc (Fin.last K)).1
      exact Finset.mem_Icc.2 ⟨hge1, by omega⟩
    rw [alpha_eq_bell_sum n (K + 1)]
    change (∑ ν ∈ CompBig, ∏ j : Fin (K + 1), f (ν j)) = _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_Icc := Finset.mem_Icc.1 hm
    rw [alpha_eq_bell_sum m K, alpha_one (by omega : 1 ≤ n - m), Finset.sum_mul]
    change _ = ∑ μ ∈ (Fintype.piFinset fun _ : Fin K ↦ Finset.Icc 1 m).filter
        (fun μ ↦ ∑ j : Fin K, μ j = m), (∏ j : Fin K, f (μ j)) * f (n - m)
    refine Finset.sum_bij (fun ν _ j ↦ ν (Fin.castSucc j)) ?_ ?_ ?_ ?_
    · intro ν hν
      rcases Finset.mem_filter.1 hν with ⟨hν_big, hν_m⟩
      have hIcc : ∀ j : Fin (K + 1), 1 ≤ ν j ∧ ν j ≤ n := fun j ↦
        Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 (Finset.mem_filter.1 hν_big).1) j)
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun j ↦ ⟨(hIcc _).1, hν_m ▸
        Finset.single_le_sum (f := fun i : Fin K ↦ ν i.castSucc)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)⟩, hν_m⟩
    · intro ν₁ hν₁ ν₂ hν₂ heq
      rcases Finset.mem_filter.1 hν₁ with ⟨hν₁_big, hν₁_m⟩
      rcases Finset.mem_filter.1 hν₂ with ⟨hν₂_big, hν₂_m⟩
      have hs1 : initSum ν₁ + ν₁ (Fin.last K) = n := by
        simpa [initSum, Fin.sum_univ_castSucc] using (Finset.mem_filter.1 hν₁_big).2
      have hs2 : initSum ν₂ + ν₂ (Fin.last K) = n := by
        simpa [initSum, Fin.sum_univ_castSucc] using (Finset.mem_filter.1 hν₂_big).2
      ext j
      exact Fin.lastCases (by omega) (fun i ↦ congrFun heq i) j
    · intro μ hμ
      rcases Finset.mem_filter.1 hμ with ⟨hμ_pi, hμ_sum⟩
      have hμ_Icc : ∀ i : Fin K, 1 ≤ μ i ∧ μ i ≤ m := fun i ↦
        Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 hμ_pi) i)
      let ν : Fin (K + 1) → ℕ := Fin.snoc μ (n - m)
      have hinit : initSum ν = m := by simp [initSum, ν, Fin.snoc_castSucc, hμ_sum]
      refine ⟨ν, Finset.mem_filter.2 ⟨?_, hinit⟩, funext fun i ↦ by simp [ν, Fin.snoc_castSucc]⟩
      simp only [CompBig, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun j ↦ Fin.lastCases (by simp only [ν, Fin.snoc_last]; omega)
        (fun i ↦ by simp only [ν, Fin.snoc_castSucc]; have := hμ_Icc i; omega) j, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [ν, Fin.snoc_castSucc, Fin.snoc_last, hμ_sum]
      omega
    · intro ν hν
      rcases Finset.mem_filter.1 hν with ⟨hν_big, hν_m⟩
      have hs : initSum ν + ν (Fin.last K) = n := by
        simpa [initSum, Fin.sum_univ_castSucc] using (Finset.mem_filter.1 hν_big).2
      rw [Fin.prod_univ_castSucc, show ν (Fin.last K) = n - m by omega]

/-- Strict positivity of $\alpha(n, k)$ on the triangle $1 \le k \le n$. -/
theorem alpha_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < alpha n k := by
  have hsigma_pos : ∀ r : ℕ, 1 ≤ r → 0 < (ArithmeticFunction.sigma 1 r : ℝ) / (r : ℝ) := by
    intro r hr
    have h1 : 1 ≤ ArithmeticFunction.sigma 1 r := by
      rw [ArithmeticFunction.sigma_apply]
      exact le_trans (by simp) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Nat.one_mem_divisors.2 (by omega)))
    exact div_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction K generalizing n with
  | zero => rw [alpha_one hkn]; exact hsigma_pos n hkn
  | succ K ih =>
    rw [alpha_succ_eq_sum (Nat.succ_pos K)]
    refine Finset.sum_pos' (fun m hm ↦ ?_) ⟨K + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    · have hm_Icc := Finset.mem_Icc.1 hm
      by_cases hmK : K + 1 ≤ m
      · exact mul_nonneg (le_of_lt (ih hmK))
          (le_of_lt (by rw [alpha_one (by omega)]; exact hsigma_pos _ (by omega)))
      · rw [alpha_eq_zero_of_lt (by omega), zero_mul]
    · exact mul_pos (ih le_rfl)
        (by rw [alpha_one (by omega)]; exact hsigma_pos _ (by omega))

/-- Strict positivity of $A(2, n, k)$ on the triangle $1 \le k \le n$. -/
theorem dArcais_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < dArcais n k := by
  by_contra h0
  have hd0 : dArcais n k = 0 := by omega
  have ha0 : alpha n k = 0 := by simp [alpha_def, hd0]
  exact absurd ha0 (ne_of_gt (alpha_pos hk hkn))

/-! ### Concrete small-$n$ benchmark evaluations -/

/-- Concrete evaluation $A(2, 1, 1) = 1$. -/
theorem dArcais_one_one : dArcais 1 1 = 1 := dArcais_self 1

/-- Concrete evaluation $A(2, 2, 1) = 3$. -/
@[simp]
theorem dArcais_two_one : dArcais 2 1 = 3 := by
  rw [dArcais_one (by decide), ArithmeticFunction.sigma_apply]; decide

/-- Concrete evaluation $A(2, 2, 2) = 1$. -/
theorem dArcais_two_two : dArcais 2 2 = 1 := dArcais_self 2

/-- Concrete evaluation $A(2, 3, 1) = 8$. -/
@[simp]
theorem dArcais_three_one : dArcais 3 1 = 8 := by
  rw [dArcais_one (by decide), ArithmeticFunction.sigma_apply]; decide

/-- Concrete evaluation $A(2, 3, 2) = 9$. -/
@[simp]
theorem dArcais_three_two : dArcais 3 2 = 9 := by
  have ha1 : alpha 1 1 = 1 := alpha_self 1
  have ha2 : alpha 2 1 = 3 / 2 := by rw [alpha_def, dArcais_two_one]; norm_num
  have ha32 : alpha 3 2 = 3 := by
    rw [alpha_succ_eq_sum (K := 1) (n := 3) le_rfl,
      show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide), ha1, ha2]
    norm_num
  rw [alpha_def] at ha32
  have hcast : (dArcais 3 2 : ℝ) = (9 : ℕ) := by norm_num [Nat.factorial] at ha32 ⊢; linarith
  exact Nat.cast_injective hcast

/-- Concrete evaluation $A(2, 3, 3) = 1$. -/
theorem dArcais_three_three : dArcais 3 3 = 1 := dArcais_self 3

end Papers.arxiv_2601_18599
