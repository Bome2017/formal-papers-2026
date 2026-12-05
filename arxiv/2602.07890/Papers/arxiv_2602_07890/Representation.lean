module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Igor
   Mikhailovich Nikonov, "A generalisation of the Burau representation and groups $G_{n}^{3}$
   for classical braids", arXiv:2602.07890, https://arxiv.org/abs/2602.07890v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import PaperLib.Combinatorics.Enumerative.MorrisIdentity.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic
public import Papers.arxiv_2602_07890.ModifiedG3Group

/-!
# Linear Representations of $\hat{G}_n^3$ and the Pure Braid Group

This file formalizes under standard Lean axioms the linear representation of the modified
configuration group $\hat{G}_n^3$, its induced representation of the pure braid group $PB_n$,
universal Laurent-polynomial specialization, and the real symmetric/alternating decomposition from
the second part of Section 2 of Vassily Olegovich Manturov and Igor Mikhailovich Nikonov,
*"A generalisation of the Burau representation and groups $G_n^3$ for classical braids"*
(`arXiv:2602.07890`).

Given a natural number $n$, let `OrderedStrandPair n` be the finite type of ordered pairs
`(i, j)` of distinct elements of `Fin n`, of cardinality `n * (n - 1)`. Over any commutative ring
`R` equipped with invertible parameters `t s : Fin n → Rˣ`, we define for each ordered distinct
triple `u = (i, j, k)` the `R`-linear endomorphism `rhoEnd t s u` of the free module
`OrderedStrandPair n → R` acting on the standard basis vectors `x_{pq}` by:
* `x_{ij} ↦ t_i x_{ij} + (1 - t_i) x_{ik}`,
* `x_{kj} ↦ t_k⁻¹ x_{kj} + (1 - t_k⁻¹) x_{ki}`,
* `x_{jk} ↦ s_j x_{jk}`,
* `x_{ji} ↦ s_j⁻¹ x_{ji}`, and
* `x_{pq} ↦ x_{pq}` for all other ordered distinct pairs `(p, q)`.

We prove that `rhoEnd t s` satisfies reversal inversion, distant commutativity whenever at least
`5` distinct strand indices occur, and the four-strand tetrahedron relation, hence lifts via
`G3Hat.lift` to group homomorphisms `g3HatRepGL` into `GL (OrderedStrandPair n) R` and
`g3HatRepEnd` into `Module.End R (OrderedStrandPair n → R)`. Specializing to the universal Laurent
polynomial ring $A_n = \mathbb{Z}[t_1^{\pm 1}, \dots, t_n^{\pm 1}, s_1^{\pm 1}, \dots, s_n^{\pm 1}]$
yields the universal representations `universalG3HatRepEnd` and `universalPureBraidRepEnd` on the
free module $V_n$ of rank $n(n - 1)$, together with naturality under `laurentEval`. Finally, over
$\mathbb{R}$ we establish the direct-sum decomposition $V_{\mathbb{R}} = V_{\mathrm{sym}} \oplus
V_{\mathrm{alt}}$ and prove that `realG3HatRepEnd` need not preserve $V_{\mathrm{sym}}$.

## Main declarations

* `Papers.arxiv_2602_07890.OrderedStrandPair`: ordered pairs of distinct elements of `Fin n`,
  with `OrderedStrandPair.swap`, `OrderedStrandPair.toFinset`, `card_orderedStrandPair`, and
  standard basis vectors `strandPairBasis`.
* `Papers.arxiv_2602_07890.rhoStepVec`, `Papers.arxiv_2602_07890.rhoEnd`,
  `Papers.arxiv_2602_07890.rhoLinearEquiv`, `Papers.arxiv_2602_07890.rhoMatrix`, and
  `Papers.arxiv_2602_07890.rhoGL`: the elementary operators $\rho_{ijk}$ as coordinate maps,
  linear endomorphisms, linear equivalences, matrices, and general linear group elements, with
  basis evaluation formulas `rhoEnd_basis_ij`, `rhoEnd_basis_kj`, `rhoEnd_basis_jk`,
  `rhoEnd_basis_ji`, `rhoEnd_basis_other`, and `rhoEnd_strandPairBasis`.
* `Papers.arxiv_2602_07890.rhoEnd_rev_mul`, `Papers.arxiv_2602_07890.rhoEnd_comm`, and
  `Papers.arxiv_2602_07890.rhoEnd_tetrahedron`: verification of the three defining relations of
  $\hat{G}_n^3$.
* `Papers.arxiv_2602_07890.g3HatRepGL`, `Papers.arxiv_2602_07890.g3HatRepEnd`,
  `Papers.arxiv_2602_07890.g3HatModuleRep`, `Papers.arxiv_2602_07890.pureBraidRepEnd`, and
  `Papers.arxiv_2602_07890.pureBraidRepGL`: representations of $\hat{G}_n^3$ and $PB_n$ over an
  arbitrary commutative ring.
* `Papers.arxiv_2602_07890.LaurentRing`, `Papers.arxiv_2602_07890.LaurentModule`,
  `Papers.arxiv_2602_07890.laurentT`, `Papers.arxiv_2602_07890.laurentS`,
  `Papers.arxiv_2602_07890.finrank_laurentModule`,
  `Papers.arxiv_2602_07890.universalG3HatRepEnd`,
  `Papers.arxiv_2602_07890.universalG3HatRepGL`,
  `Papers.arxiv_2602_07890.universalG3HatModuleRep`,
  `Papers.arxiv_2602_07890.universalPureBraidRepEnd`,
  `Papers.arxiv_2602_07890.universalPureBraidRepGL`,
  `Papers.arxiv_2602_07890.universalPureBraidModuleRep`, and
  `Papers.arxiv_2602_07890.laurentEval`: the universal Laurent ring $A_n$, free module $V_n$ of
  rank $n(n - 1)$, universal representations, and specialization ring homomorphism.
* `Papers.arxiv_2602_07890.realG3HatRepEnd`, `Papers.arxiv_2602_07890.symSubspace`,
  `Papers.arxiv_2602_07890.altSubspace`,
  `Papers.arxiv_2602_07890.isCompl_symSubspace_altSubspace`,
  `Papers.arxiv_2602_07890.exists_not_mem_symSubspace_realG3HatRepEnd`, and
  `Papers.arxiv_2602_07890.exists_realG3HatRepEnd_ne_directSum`: real specialization,
  the splitting $V_{\mathbb{R}} = V_{\mathrm{sym}} \oplus V_{\mathrm{alt}}$, non-invariance of
  $V_{\mathrm{sym}}$, and distinction from direct-sum extensions.

## Source correspondence

* `gnk2.tex`, lines 139–152:
  `OrderedStrandPair`, `card_orderedStrandPair`, `strandPairBasis`, `LaurentRing`, `LaurentModule`,
  `finrank_laurentModule`, `rhoStepVec`, `rhoEnd`, `rhoEnd_strandPairBasis`.
* `gnk2.tex`, lines 154–159 (Theorem 1):
  `rhoEnd_rev_mul`, `rhoEnd_comm`, `rhoEnd_tetrahedron`, `g3HatRepGL`, `g3HatRepEnd`,
  `universalG3HatRepEnd`, `universalG3HatRepGL`, `universalG3HatModuleRep`.
* `gnk2.tex`, lines 161–163 (Corollary 2):
  `pureBraidRepEnd`, `pureBraidRepGL`, `universalPureBraidRepEnd`, `universalPureBraidRepGL`,
  `universalPureBraidModuleRep`, `laurentEval`, `map_universalG3HatRepGL`,
  `map_universalPureBraidRepGL`.
* `gnk2.tex`, lines 181–185 (Remark 1):
  `realG3HatRepEnd`, `symSubspace`, `altSubspace`, `symSubspace_eq_span`, `altSubspace_eq_span`,
  `isCompl_symSubspace_altSubspace`, `exists_not_mem_symSubspace_realG3HatRepEnd`,
  `exists_realG3HatRepEnd_ne_directSum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_07890

/-! ### Ordered pairs of distinct strand indices -/

/-- An ordered pair `(fst, snd)` of distinct elements of `Fin n`, indexing the standard basis
elements $x_{ij}$ ($i \ne j$) of the representation module $V$. -/
@[ext]
structure OrderedStrandPair (n : ℕ) where
  /-- First strand index of the pair. -/
  fst : Fin n
  /-- Second strand index of the pair. -/
  snd : Fin n
  /-- The two strand indices are distinct. -/
  fst_ne_snd : fst ≠ snd
  deriving DecidableEq

namespace OrderedStrandPair

variable {n : ℕ}

/-- Smart constructor for `OrderedStrandPair n` from two distinct elements of `Fin n`. -/
@[expose]
def mk' (i j : Fin n) (h : i ≠ j) : OrderedStrandPair n :=
  ⟨i, j, by exact h⟩

@[simp] theorem mk'_fst (i j : Fin n) (h : i ≠ j) : (mk' i j h).fst = i := rfl
@[simp] theorem mk'_snd (i j : Fin n) (h : i ≠ j) : (mk' i j h).snd = j := rfl

theorem snd_ne_fst (p : OrderedStrandPair n) : p.snd ≠ p.fst := p.fst_ne_snd.symm

/-- Canonical equivalence between `OrderedStrandPair n` and the subtype of distinct pairs in
`Fin n × Fin n`. -/
def equivSubtype (n : ℕ) :
    OrderedStrandPair n ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun p := ⟨(p.fst, p.snd), p.fst_ne_snd⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (OrderedStrandPair n) :=
  Fintype.ofEquiv _ (equivSubtype n).symm

/-- Coordinate swap `(i, j) ↦ (j, i)` on `OrderedStrandPair n`. -/
@[expose]
def swap (p : OrderedStrandPair n) : OrderedStrandPair n :=
  ⟨p.snd, p.fst, by exact p.snd_ne_fst⟩

@[simp] theorem swap_fst (p : OrderedStrandPair n) : p.swap.fst = p.snd := rfl
@[simp] theorem swap_snd (p : OrderedStrandPair n) : p.swap.snd = p.fst := rfl
@[simp] theorem swap_swap (p : OrderedStrandPair n) : p.swap.swap = p := by ext <;> rfl

theorem swap_ne_self (p : OrderedStrandPair n) : p.swap ≠ p :=
  fun h ↦ p.snd_ne_fst (congrArg OrderedStrandPair.fst h)

/-- The underlying `2`-element `Finset (Fin n)` of strand indices occurring in `p`. -/
@[expose]
def toFinset (p : OrderedStrandPair n) : Finset (Fin n) := {p.fst, p.snd}

@[simp] theorem mem_toFinset {p : OrderedStrandPair n} {x : Fin n} :
    x ∈ p.toFinset ↔ x = p.fst ∨ x = p.snd := by simp [toFinset]

@[simp] theorem card_toFinset (p : OrderedStrandPair n) : p.toFinset.card = 2 :=
  Finset.card_pair p.fst_ne_snd

@[simp] theorem toFinset_swap (p : OrderedStrandPair n) : p.swap.toFinset = p.toFinset := by
  ext x; simp only [mem_toFinset, swap_fst, swap_snd]; tauto

end OrderedStrandPair

/-- For `n ≤ 1`, there are no ordered pairs of distinct elements in `Fin n`. -/
theorem isEmpty_orderedStrandPair_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsEmpty (OrderedStrandPair n) := by
  refine ⟨fun p ↦ ?_⟩
  have h1 : p.fst.1 < 1 := Nat.lt_of_lt_of_le p.fst.isLt hn
  have h2 : p.snd.1 < 1 := Nat.lt_of_lt_of_le p.snd.isLt hn
  have h12 : p.fst.1 ≠ p.snd.1 := Fin.val_ne_of_ne p.fst_ne_snd
  omega

/-- The number of ordered pairs of distinct strand indices in `Fin n` is `n * (n - 1)`. -/
theorem card_orderedStrandPair (n : ℕ) :
    Fintype.card (OrderedStrandPair n) = n * (n - 1) := by
  let e : OrderedStrandPair n ≃ Σ i : Fin n, {j : Fin n // j ≠ i} :=
    { toFun := fun p ↦ ⟨p.fst, ⟨p.snd, p.snd_ne_fst⟩⟩
      invFun := fun s ↦ ⟨s.1, s.2.1, s.2.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hinner : ∀ i : Fin n, Fintype.card {j : Fin n // j ≠ i} = n - 1 := fun i ↦ by
    have heq : {j : Fin n // j ≠ i} ≃ {j : Fin n // j ∈ Finset.univ.erase i} :=
      Equiv.subtypeEquivRight fun j ↦ by simp
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  simp [hinner]

/-- Standard basis vector $x_{pq}$ in `OrderedStrandPair n → R` associated to `p`. -/
def strandPairBasis {n : ℕ} (R : Type*) [Semiring R] (p : OrderedStrandPair n) :
    OrderedStrandPair n → R :=
  Pi.single p 1

theorem strandPairBasis_def {n : ℕ} (R : Type*) [Semiring R] (p : OrderedStrandPair n) :
    strandPairBasis R p = Pi.single p 1 := (rfl)

@[simp]
theorem strandPairBasis_apply {n : ℕ} (R : Type*) [Semiring R]
    (p q : OrderedStrandPair n) :
    strandPairBasis R p q = if q = p then 1 else 0 :=
  Pi.single_apply p (1 : R) q

/-! ### Elementary linear endomorphisms $\rho_{ijk}$ -/

/-- Computable coordinate action of the elementary operator $\rho_{ijk}$ on a vector
`v : OrderedStrandPair n → R` with explicit forward and inverse scalar parameters. -/
@[expose]
def rhoStepVec {n : ℕ} {R : Type*} [Ring R] (tVal tInv sVal sInv : Fin n → R)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) (pq : OrderedStrandPair n) : R :=
  if pq.fst = u.fst ∧ pq.snd = u.snd then tVal u.fst * v pq
  else if pq.fst = u.fst ∧ pq.snd = u.trd then
    v pq + (1 - tVal u.fst) * v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd)
  else if pq.fst = u.trd ∧ pq.snd = u.snd then tInv u.trd * v pq
  else if pq.fst = u.trd ∧ pq.snd = u.fst then
    v pq + (1 - tInv u.trd) * v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd)
  else if pq.fst = u.snd ∧ pq.snd = u.trd then sVal u.snd * v pq
  else if pq.fst = u.snd ∧ pq.snd = u.fst then sInv u.snd * v pq
  else v pq

private theorem rhoStepVec_add {n : ℕ} {R : Type*} [Ring R]
    (tVal tInv sVal sInv : Fin n → R) (u : DistinctTriple n)
    (v w : OrderedStrandPair n → R) :
    rhoStepVec tVal tInv sVal sInv u (v + w) =
      rhoStepVec tVal tInv sVal sInv u v + rhoStepVec tVal tInv sVal sInv u w := by
  ext pq
  simp only [rhoStepVec, Pi.add_apply]
  split_ifs <;> simp [mul_add, add_assoc, add_left_comm]

private theorem rhoStepVec_smul {n : ℕ} {R : Type*} [CommRing R]
    (tVal tInv sVal sInv : Fin n → R) (u : DistinctTriple n)
    (c : R) (v : OrderedStrandPair n → R) :
    rhoStepVec tVal tInv sVal sInv u (c • v) =
      c • rhoStepVec tVal tInv sVal sInv u v := by
  ext pq
  simp only [rhoStepVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The `R`-linear endomorphism $\rho_{ijk}$ of `OrderedStrandPair n → R` associated to unit
parameters `t s : Fin n → Rˣ` and an ordered distinct triple `u = (i, j, k)`. -/
def rhoEnd {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ) (u : DistinctTriple n) :
    Module.End R (OrderedStrandPair n → R) where
  toFun := rhoStepVec (fun i ↦ (t i : R)) (fun i ↦ ((t i)⁻¹ : Rˣ))
    (fun i ↦ (s i : R)) (fun i ↦ ((s i)⁻¹ : Rˣ)) u
  map_add' := rhoStepVec_add _ _ _ _ u
  map_smul' c v := rhoStepVec_smul _ _ _ _ u c v

theorem rhoEnd_apply {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) (pq : OrderedStrandPair n) :
    rhoEnd t s u v pq =
      rhoStepVec (fun i ↦ (t i : R)) (fun i ↦ ((t i)⁻¹ : Rˣ))
        (fun i ↦ (s i : R)) (fun i ↦ ((s i)⁻¹ : Rˣ)) u v pq := (rfl)

private theorem rhoEnd_coord_ij {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) :
    rhoEnd t s u v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) =
      (t u.fst : R) * v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) := by
  simp [rhoEnd_apply, rhoStepVec]

private theorem rhoEnd_coord_ik {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) :
    rhoEnd t s u v (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd) =
      v (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd) +
        (1 - (t u.fst : R)) * v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) := by
  simp [rhoEnd_apply, rhoStepVec, u.trd_ne_snd]

private theorem rhoEnd_coord_kj {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) :
    rhoEnd t s u v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) =
      (((t u.trd)⁻¹ : Rˣ) : R) * v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) := by
  simp [rhoEnd_apply, rhoStepVec, u.trd_ne_fst]

private theorem rhoEnd_coord_ki {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) :
    rhoEnd t s u v (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst) =
      v (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst) +
        (1 - (((t u.trd)⁻¹ : Rˣ) : R)) *
          v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) := by
  simp [rhoEnd_apply, rhoStepVec, u.trd_ne_fst, u.fst_ne_snd]

private theorem rhoEnd_coord_jk {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) :
    rhoEnd t s u v (OrderedStrandPair.mk' u.snd u.trd u.snd_ne_trd) =
      (s u.snd : R) * v (OrderedStrandPair.mk' u.snd u.trd u.snd_ne_trd) := by
  simp [rhoEnd_apply, rhoStepVec, u.snd_ne_fst, u.snd_ne_trd]

private theorem rhoEnd_coord_ji {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) :
    rhoEnd t s u v (OrderedStrandPair.mk' u.snd u.fst u.snd_ne_fst) =
      (((s u.snd)⁻¹ : Rˣ) : R) * v (OrderedStrandPair.mk' u.snd u.fst u.snd_ne_fst) := by
  simp [rhoEnd_apply, rhoStepVec, u.snd_ne_fst, u.snd_ne_trd, u.fst_ne_trd]

/-- Coordinate invariance of `rhoEnd t s u` outside the `3`-element index set `u.toFinset`. -/
theorem rhoEnd_apply_of_not_subset {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) {pq : OrderedStrandPair n}
    (h : ¬ pq.toFinset ⊆ u.toFinset) :
    rhoEnd t s u v pq = v pq := by
  have h1 : ¬ (pq.fst = u.fst ∧ pq.snd = u.snd) := fun ⟨ha, hb⟩ ↦ h fun x hx ↦ by
    rcases OrderedStrandPair.mem_toFinset.mp hx with rfl | rfl <;> simp [ha, hb]
  have h2 : ¬ (pq.fst = u.fst ∧ pq.snd = u.trd) := fun ⟨ha, hb⟩ ↦ h fun x hx ↦ by
    rcases OrderedStrandPair.mem_toFinset.mp hx with rfl | rfl <;> simp [ha, hb]
  have h3 : ¬ (pq.fst = u.trd ∧ pq.snd = u.snd) := fun ⟨ha, hb⟩ ↦ h fun x hx ↦ by
    rcases OrderedStrandPair.mem_toFinset.mp hx with rfl | rfl <;> simp [ha, hb]
  have h4 : ¬ (pq.fst = u.trd ∧ pq.snd = u.fst) := fun ⟨ha, hb⟩ ↦ h fun x hx ↦ by
    rcases OrderedStrandPair.mem_toFinset.mp hx with rfl | rfl <;> simp [ha, hb]
  have h5 : ¬ (pq.fst = u.snd ∧ pq.snd = u.trd) := fun ⟨ha, hb⟩ ↦ h fun x hx ↦ by
    rcases OrderedStrandPair.mem_toFinset.mp hx with rfl | rfl <;> simp [ha, hb]
  have h6 : ¬ (pq.fst = u.snd ∧ pq.snd = u.fst) := fun ⟨ha, hb⟩ ↦ h fun x hx ↦ by
    rcases OrderedStrandPair.mem_toFinset.mp hx with rfl | rfl <;> simp [ha, hb]
  simp [rhoEnd_apply, rhoStepVec, h1, h2, h3, h4, h5, h6]

/-- Locality of `rhoEnd t s u` on `u.toFinset`: if two vectors agree on all pairs supported in
`u.toFinset`, then their images under `rhoEnd t s u` also agree on all pairs supported in
`u.toFinset`. -/
private theorem rhoEnd_apply_congr_subset {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) {v w : OrderedStrandPair n → R} {pq : OrderedStrandPair n}
    (hpq : pq.toFinset ⊆ u.toFinset)
    (hvw : ∀ ab : OrderedStrandPair n, ab.toFinset ⊆ u.toFinset → v ab = w ab) :
    rhoEnd t s u v pq = rhoEnd t s u w pq := by
  have hij : (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd).toFinset ⊆ u.toFinset := by
    intro x hx; rcases OrderedStrandPair.mem_toFinset.mp hx with rfl | rfl <;> simp
  have hkj : (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd).toFinset ⊆ u.toFinset := by
    intro x hx; rcases OrderedStrandPair.mem_toFinset.mp hx with rfl | rfl <;> simp
  simp only [rhoEnd_apply, rhoStepVec, hvw pq hpq, hvw _ hij, hvw _ hkj]

/-- Action of $\rho_{ijk}$ on $x_{ij}$:
$\rho_{ijk}(x_{ij}) = t_i x_{ij} + (1 - t_i) x_{ik}$. -/
@[simp]
theorem rhoEnd_basis_ij {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoEnd t s u (strandPairBasis R (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd)) =
      (t u.fst : R) • strandPairBasis R (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) +
        (1 - (t u.fst : R)) •
          strandPairBasis R (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd) := by
  ext ab
  rw [rhoEnd_apply]
  dsimp only [rhoStepVec]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rcases h1 with ⟨ha, hb⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, hb, u.snd_ne_trd]
  · rcases h2 with ⟨ha, hb⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, hb, u.trd_ne_snd]
  · rcases h3 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.trd_ne_fst]
  · rcases h4 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.trd_ne_fst]
  · rcases h5 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.snd_ne_fst]
  · rcases h6 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.snd_ne_fst]
  · simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, h1, h2]

/-- Action of $\rho_{ijk}$ on $x_{kj}$:
$\rho_{ijk}(x_{kj}) = t_k^{-1} x_{kj} + (1 - t_k^{-1}) x_{ki}$. -/
@[simp]
theorem rhoEnd_basis_kj {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoEnd t s u (strandPairBasis R (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd)) =
      (((t u.trd)⁻¹ : Rˣ) : R) •
          strandPairBasis R (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) +
        (1 - (((t u.trd)⁻¹ : Rˣ) : R)) •
          strandPairBasis R (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst) := by
  ext ab
  rw [rhoEnd_apply]
  dsimp only [rhoStepVec]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rcases h1 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.fst_ne_trd]
  · rcases h2 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.fst_ne_trd]
  · rcases h3 with ⟨ha, hb⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, hb, u.snd_ne_fst]
  · rcases h4 with ⟨ha, hb⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, hb, u.fst_ne_snd]
  · rcases h5 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.snd_ne_trd]
  · rcases h6 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.snd_ne_trd]
  · simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, h3, h4]

/-- Action of $\rho_{ijk}$ on $x_{jk}$: $\rho_{ijk}(x_{jk}) = s_j x_{jk}$. -/
@[simp]
theorem rhoEnd_basis_jk {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoEnd t s u (strandPairBasis R (OrderedStrandPair.mk' u.snd u.trd u.snd_ne_trd)) =
      (s u.snd : R) • strandPairBasis R (OrderedStrandPair.mk' u.snd u.trd u.snd_ne_trd) := by
  ext ab
  rw [rhoEnd_apply]
  dsimp only [rhoStepVec]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rcases h1 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.fst_ne_snd]
  · rcases h2 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.fst_ne_snd]
  · rcases h3 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.trd_ne_snd]
  · rcases h4 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.trd_ne_snd]
  · rcases h5 with ⟨ha, hb⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, hb]
  · rcases h6 with ⟨ha, hb⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, hb, u.fst_ne_trd]
  · simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, h5]

/-- Action of $\rho_{ijk}$ on $x_{ji}$: $\rho_{ijk}(x_{ji}) = s_j^{-1} x_{ji}$. -/
@[simp]
theorem rhoEnd_basis_ji {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoEnd t s u (strandPairBasis R (OrderedStrandPair.mk' u.snd u.fst u.snd_ne_fst)) =
      (((s u.snd)⁻¹ : Rˣ) : R) •
        strandPairBasis R (OrderedStrandPair.mk' u.snd u.fst u.snd_ne_fst) := by
  ext ab
  rw [rhoEnd_apply]
  dsimp only [rhoStepVec]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rcases h1 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.fst_ne_snd]
  · rcases h2 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.fst_ne_snd]
  · rcases h3 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.trd_ne_snd]
  · rcases h4 with ⟨ha, _⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, u.trd_ne_snd]
  · rcases h5 with ⟨ha, hb⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, hb, u.trd_ne_fst]
  · rcases h6 with ⟨ha, hb⟩
    simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, ha, hb]
  · simp [strandPairBasis_apply, OrderedStrandPair.ext_iff, h6]

/-- Action of $\rho_{ijk}$ on $x_{pq}$ when `(p, q)` is none of `(i, j), (k, j), (j, k), (j, i)`:
$\rho_{ijk}(x_{pq}) = x_{pq}$. -/
theorem rhoEnd_basis_other {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) {pq : OrderedStrandPair n}
    (hij : pq ≠ OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd)
    (hkj : pq ≠ OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd)
    (hjk : pq ≠ OrderedStrandPair.mk' u.snd u.trd u.snd_ne_trd)
    (hji : pq ≠ OrderedStrandPair.mk' u.snd u.fst u.snd_ne_fst) :
    rhoEnd t s u (strandPairBasis R pq) = strandPairBasis R pq := by
  have hij' : ¬ (pq.fst = u.fst ∧ pq.snd = u.snd) :=
    fun ⟨h1, h2⟩ ↦ hij (OrderedStrandPair.ext h1 h2)
  have hkj' : ¬ (pq.fst = u.trd ∧ pq.snd = u.snd) :=
    fun ⟨h1, h2⟩ ↦ hkj (OrderedStrandPair.ext h1 h2)
  have hjk' : ¬ (pq.fst = u.snd ∧ pq.snd = u.trd) :=
    fun ⟨h1, h2⟩ ↦ hjk (OrderedStrandPair.ext h1 h2)
  have hji' : ¬ (pq.fst = u.snd ∧ pq.snd = u.fst) :=
    fun ⟨h1, h2⟩ ↦ hji (OrderedStrandPair.ext h1 h2)
  ext ab
  rw [rhoEnd_apply]
  dsimp only [rhoStepVec]
  split_ifs with h1 h2 h3 h4 h5 h6
  · have hab : ab ≠ pq := fun e ↦ hij' (e ▸ h1)
    simp [strandPairBasis_apply, hab]
  · simp [strandPairBasis_apply, Ne.symm hij]
  · have hab : ab ≠ pq := fun e ↦ hkj' (e ▸ h3)
    simp [strandPairBasis_apply, hab]
  · simp [strandPairBasis_apply, Ne.symm hkj]
  · have hab : ab ≠ pq := fun e ↦ hjk' (e ▸ h5)
    simp [strandPairBasis_apply, hab]
  · have hab : ab ≠ pq := fun e ↦ hji' (e ▸ h6)
    simp [strandPairBasis_apply, hab]
  · rfl

/-- Complete five-branch basis formula for $\rho_{ijk}(x_{pq})$. -/
theorem rhoEnd_strandPairBasis {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (pq : OrderedStrandPair n) :
    rhoEnd t s u (strandPairBasis R pq) =
      if pq = OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd then
        (t u.fst : R) • strandPairBasis R (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) +
          (1 - (t u.fst : R)) •
            strandPairBasis R (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd)
      else if pq = OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd then
        (((t u.trd)⁻¹ : Rˣ) : R) •
            strandPairBasis R (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) +
          (1 - (((t u.trd)⁻¹ : Rˣ) : R)) •
            strandPairBasis R (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst)
      else if pq = OrderedStrandPair.mk' u.snd u.trd u.snd_ne_trd then
        (s u.snd : R) • strandPairBasis R (OrderedStrandPair.mk' u.snd u.trd u.snd_ne_trd)
      else if pq = OrderedStrandPair.mk' u.snd u.fst u.snd_ne_fst then
        (((s u.snd)⁻¹ : Rˣ) : R) •
          strandPairBasis R (OrderedStrandPair.mk' u.snd u.fst u.snd_ne_fst)
      else strandPairBasis R pq := by
  split_ifs with h1 h2 h3 h4
  · subst h1; exact rhoEnd_basis_ij t s u
  · subst h2; exact rhoEnd_basis_kj t s u
  · subst h3; exact rhoEnd_basis_jk t s u
  · subst h4; exact rhoEnd_basis_ji t s u
  · exact rhoEnd_basis_other t s u h1 h2 h3 h4

/-! ### Defining relations of $\hat{G}_n^3$ for `rhoEnd` -/

/-- Reversal relation for `rhoEnd`: $\rho_{kji} \rho_{ijk} = 1$. -/
@[simp]
theorem rhoEnd_rev_mul {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoEnd t s u.rev * rhoEnd t s u = 1 := by
  refine LinearMap.ext fun v ↦ funext fun pq ↦ ?_
  change rhoEnd t s u.rev (rhoEnd t s u v) pq = v pq
  by_cases hsub : pq.toFinset ⊆ u.toFinset
  · have hp : pq.fst = u.fst ∨ pq.fst = u.snd ∨ pq.fst = u.trd := by
      simpa using hsub (OrderedStrandPair.mem_toFinset.mpr (Or.inl rfl))
    have hq : pq.snd = u.fst ∨ pq.snd = u.snd ∨ pq.snd = u.trd := by
      simpa using hsub (OrderedStrandPair.mem_toFinset.mpr (Or.inr rfl))
    have hcases :
        pq = OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd ∨
        pq = OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd ∨
        pq = OrderedStrandPair.mk' u.snd u.fst u.snd_ne_fst ∨
        pq = OrderedStrandPair.mk' u.snd u.trd u.snd_ne_trd ∨
        pq = OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst ∨
        pq = OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd := by
      rcases hp with ha | ha | ha <;> rcases hq with hb | hb | hb
      · exact (pq.fst_ne_snd (ha.trans hb.symm)).elim
      · exact Or.inl (OrderedStrandPair.ext ha hb)
      · exact Or.inr (Or.inl (OrderedStrandPair.ext ha hb))
      · exact Or.inr (Or.inr (Or.inl (OrderedStrandPair.ext ha hb)))
      · exact (pq.fst_ne_snd (ha.trans hb.symm)).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inl (OrderedStrandPair.ext ha hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderedStrandPair.ext ha hb)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (OrderedStrandPair.ext ha hb)))))
      · exact (pq.fst_ne_snd (ha.trans hb.symm)).elim
    have ht_fst : (((t u.fst)⁻¹ : Rˣ) : R) * (t u.fst : R) = 1 := Units.inv_mul (t u.fst)
    have ht_trd : (t u.trd : R) * (((t u.trd)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (t u.trd)
    have hs_snd₁ : (((s u.snd)⁻¹ : Rˣ) : R) * (s u.snd : R) = 1 := Units.inv_mul (s u.snd)
    have hs_snd₂ : (s u.snd : R) * (((s u.snd)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (s u.snd)
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [rhoEnd_apply, rhoStepVec, DistinctTriple.rev_fst, DistinctTriple.rev_snd,
        DistinctTriple.rev_trd, OrderedStrandPair.mk'_fst, OrderedStrandPair.mk'_snd,
        u.fst_ne_snd, u.snd_ne_fst, u.fst_ne_trd, u.trd_ne_fst, u.snd_ne_trd, u.trd_ne_snd,
        and_self, and_false, false_and, ↓reduceIte]
    · rw [← mul_assoc, ht_fst, one_mul]
    · calc v (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd) +
              (1 - (t u.fst : R)) * v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) +
              (1 - (((t u.fst)⁻¹ : Rˣ) : R)) *
                ((t u.fst : R) * v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd))
          = v (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd) +
              (1 - ((((t u.fst)⁻¹ : Rˣ) : R) * (t u.fst : R))) *
                v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) := by ring
        _ = v (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd) := by rw [ht_fst]; ring
    · rw [← mul_assoc, hs_snd₂, one_mul]
    · rw [← mul_assoc, hs_snd₁, one_mul]
    · calc v (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst) +
              (1 - (((t u.trd)⁻¹ : Rˣ) : R)) *
                v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) +
              (1 - (t u.trd : R)) *
                ((((t u.trd)⁻¹ : Rˣ) : R) *
                  v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd))
          = v (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst) +
              (1 - ((t u.trd : R) * (((t u.trd)⁻¹ : Rˣ) : R))) *
                v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) := by ring
        _ = v (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst) := by rw [ht_trd]; ring
    · rw [← mul_assoc, ht_trd, one_mul]
  · have hrev : ¬ pq.toFinset ⊆ u.rev.toFinset := by simpa using hsub
    rw [rhoEnd_apply_of_not_subset t s u.rev _ hrev, rhoEnd_apply_of_not_subset t s u _ hsub]

/-- Right-inverse form of the reversal relation: $\rho_{ijk} \rho_{kji} = 1$. -/
@[simp]
theorem rhoEnd_mul_rev {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoEnd t s u * rhoEnd t s u.rev = 1 := by
  simpa using rhoEnd_rev_mul t s u.rev

/-- The linear automorphism of `OrderedStrandPair n → R` induced by `rhoEnd t s u`, with inverse
`rhoEnd t s u.rev`. -/
def rhoLinearEquiv {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    (OrderedStrandPair n → R) ≃ₗ[R] (OrderedStrandPair n → R) :=
  LinearEquiv.ofLinearMap (rhoEnd t s u) (rhoEnd t s u.rev)
    (rhoEnd_mul_rev t s u) (rhoEnd_rev_mul t s u)

@[simp]
theorem rhoLinearEquiv_apply {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) :
    rhoLinearEquiv t s u v = rhoEnd t s u v := (rfl)

@[simp]
theorem rhoLinearEquiv_symm {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    (rhoLinearEquiv t s u).symm = rhoLinearEquiv t s u.rev := by
  ext v pq; rfl

/-- Matrix of `rhoEnd t s u` in the standard `OrderedStrandPair n` basis. -/
def rhoMatrix {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    Matrix (OrderedStrandPair n) (OrderedStrandPair n) R :=
  LinearMap.toMatrix' (rhoEnd t s u)

theorem rhoMatrix_def {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoMatrix t s u = LinearMap.toMatrix' (rhoEnd t s u) := (rfl)

@[simp]
theorem rhoMatrix_mulVec {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) (v : OrderedStrandPair n → R) :
    (rhoMatrix t s u).mulVec v = rhoEnd t s u v :=
  LinearMap.toMatrix'_mulVec (rhoEnd t s u) v

@[simp]
theorem rhoMatrix_rev_mul {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoMatrix t s u.rev * rhoMatrix t s u = 1 := by
  rw [rhoMatrix_def, rhoMatrix_def, ← LinearMap.toMatrix'_mul, rhoEnd_rev_mul,
    LinearMap.toMatrix'_one]

@[simp]
theorem rhoMatrix_mul_rev {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoMatrix t s u * rhoMatrix t s u.rev = 1 := by
  rw [rhoMatrix_def, rhoMatrix_def, ← LinearMap.toMatrix'_mul, rhoEnd_mul_rev,
    LinearMap.toMatrix'_one]

/-- Invertible matrix `rhoGL t s u ∈ GL (OrderedStrandPair n) R` representing $\rho_{ijk}$. -/
def rhoGL {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    GL (OrderedStrandPair n) R where
  val := rhoMatrix t s u
  inv := rhoMatrix t s u.rev
  val_inv := rhoMatrix_mul_rev t s u
  inv_val := rhoMatrix_rev_mul t s u

@[simp]
theorem coe_rhoGL {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    (rhoGL t s u : Matrix (OrderedStrandPair n) (OrderedStrandPair n) R) = rhoMatrix t s u := (rfl)

@[simp]
theorem rhoGL_rev {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoGL t s u.rev = (rhoGL t s u)⁻¹ := by
  ext ab pq; rfl

/-- Distant-commutativity relation for `rhoEnd`: when at least `5` distinct strand indices appear
in `u₁` and `u₂`, the operators `rhoEnd t s u₁` and `rhoEnd t s u₂` commute. -/
theorem rhoEnd_comm {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    {u₁ u₂ : DistinctTriple n} (h5 : 5 ≤ (u₁.toFinset ∪ u₂.toFinset).card) :
    rhoEnd t s u₁ * rhoEnd t s u₂ = rhoEnd t s u₂ * rhoEnd t s u₁ := by
  have hinter : (u₁.toFinset ∩ u₂.toFinset).card ≤ 1 := by
    have hcard := Finset.card_union_add_card_inter u₁.toFinset u₂.toFinset
    rw [DistinctTriple.card_toFinset, DistinctTriple.card_toFinset] at hcard
    omega
  have hnot_both : ∀ ab : OrderedStrandPair n,
      ¬ (ab.toFinset ⊆ u₁.toFinset ∧ ab.toFinset ⊆ u₂.toFinset) := by
    rintro ab ⟨hs₁, hs₂⟩
    have hsub : ab.toFinset ⊆ u₁.toFinset ∩ u₂.toFinset := Finset.subset_inter hs₁ hs₂
    have hle := Finset.card_le_card hsub
    rw [OrderedStrandPair.card_toFinset] at hle
    omega
  refine LinearMap.ext fun v ↦ funext fun pq ↦ ?_
  change rhoEnd t s u₁ (rhoEnd t s u₂ v) pq = rhoEnd t s u₂ (rhoEnd t s u₁ v) pq
  by_cases hpq₁ : pq.toFinset ⊆ u₁.toFinset
  · have hpq₂ : ¬ pq.toFinset ⊆ u₂.toFinset := fun hpq₂ ↦ hnot_both pq ⟨hpq₁, hpq₂⟩
    rw [rhoEnd_apply_of_not_subset t s u₂ _ hpq₂]
    exact rhoEnd_apply_congr_subset t s u₁ hpq₁ fun ab hab₁ ↦
      rhoEnd_apply_of_not_subset t s u₂ v fun hab₂ ↦ hnot_both ab ⟨hab₁, hab₂⟩
  · rw [rhoEnd_apply_of_not_subset t s u₁ _ hpq₁]
    by_cases hpq₂ : pq.toFinset ⊆ u₂.toFinset
    · symm
      exact rhoEnd_apply_congr_subset t s u₂ hpq₂ fun ab hab₂ ↦
        rhoEnd_apply_of_not_subset t s u₁ v fun hab₁ ↦ hnot_both ab ⟨hab₁, hab₂⟩
    · rw [rhoEnd_apply_of_not_subset t s u₂ _ hpq₂, rhoEnd_apply_of_not_subset t s u₂ _ hpq₂,
        rhoEnd_apply_of_not_subset t s u₁ _ hpq₁]

/-- Four-strand tetrahedron relation for `rhoEnd`: for pairwise distinct `i, j, k, l : Fin n`,
$\rho_{ijk} \rho_{ijl} \rho_{ikl} \rho_{jkl} = \rho_{jkl} \rho_{ikl} \rho_{ijl} \rho_{ijk}$. -/
theorem rhoEnd_tetrahedron {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    rhoEnd t s (DistinctTriple.mk' i j k hij hik hjk) *
        rhoEnd t s (DistinctTriple.mk' i j l hij hil hjl) *
        rhoEnd t s (DistinctTriple.mk' i k l hik hil hkl) *
        rhoEnd t s (DistinctTriple.mk' j k l hjk hjl hkl) =
      rhoEnd t s (DistinctTriple.mk' j k l hjk hjl hkl) *
        rhoEnd t s (DistinctTriple.mk' i k l hik hil hkl) *
        rhoEnd t s (DistinctTriple.mk' i j l hij hil hjl) *
        rhoEnd t s (DistinctTriple.mk' i j k hij hik hjk) := by
  let u_ijk := DistinctTriple.mk' i j k hij hik hjk
  let u_ijl := DistinctTriple.mk' i j l hij hil hjl
  let u_ikl := DistinctTriple.mk' i k l hik hil hkl
  let u_jkl := DistinctTriple.mk' j k l hjk hjl hkl
  refine LinearMap.ext fun v ↦ funext fun pq ↦ ?_
  change rhoEnd t s u_ijk (rhoEnd t s u_ijl (rhoEnd t s u_ikl (rhoEnd t s u_jkl v))) pq =
    rhoEnd t s u_jkl (rhoEnd t s u_ikl (rhoEnd t s u_ijl (rhoEnd t s u_ijk v))) pq
  by_cases hsub : pq.toFinset ⊆ ({i, j, k, l} : Finset (Fin n))
  · have hp : pq.fst = i ∨ pq.fst = j ∨ pq.fst = k ∨ pq.fst = l := by
      simpa using hsub (OrderedStrandPair.mem_toFinset.mpr (Or.inl rfl))
    have hq : pq.snd = i ∨ pq.snd = j ∨ pq.snd = k ∨ pq.snd = l := by
      simpa using hsub (OrderedStrandPair.mem_toFinset.mpr (Or.inr rfl))
    have hpq_cases :
        pq = OrderedStrandPair.mk' i j hij ∨ pq = OrderedStrandPair.mk' i k hik ∨
        pq = OrderedStrandPair.mk' i l hil ∨ pq = OrderedStrandPair.mk' j i hij.symm ∨
        pq = OrderedStrandPair.mk' j k hjk ∨ pq = OrderedStrandPair.mk' j l hjl ∨
        pq = OrderedStrandPair.mk' k i hik.symm ∨ pq = OrderedStrandPair.mk' k j hjk.symm ∨
        pq = OrderedStrandPair.mk' k l hkl ∨ pq = OrderedStrandPair.mk' l i hil.symm ∨
        pq = OrderedStrandPair.mk' l j hjl.symm ∨ pq = OrderedStrandPair.mk' l k hkl.symm := by
      rcases hp with ha | ha | ha | ha <;> rcases hq with hb | hb | hb | hb <;>
        try exact (pq.fst_ne_snd (ha.trans hb.symm)).elim
      · exact Or.inl (OrderedStrandPair.ext ha hb)
      · exact Or.inr (Or.inl (OrderedStrandPair.ext ha hb))
      · exact Or.inr (Or.inr (Or.inl (OrderedStrandPair.ext ha hb)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (OrderedStrandPair.ext ha hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderedStrandPair.ext ha hb)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrderedStrandPair.ext ha hb))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (OrderedStrandPair.ext ha hb)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (OrderedStrandPair.ext ha hb))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (OrderedStrandPair.ext ha hb)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (OrderedStrandPair.ext ha hb))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (OrderedStrandPair.ext ha hb)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (OrderedStrandPair.ext ha hb)))))))))))
    rcases hpq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [rhoEnd_apply, rhoStepVec, u_ijk, u_ijl, u_ikl, u_jkl,
        DistinctTriple.mk'_fst, DistinctTriple.mk'_snd, DistinctTriple.mk'_trd,
        OrderedStrandPair.mk'_fst, OrderedStrandPair.mk'_snd,
        hij, hij.symm, hik, hik.symm, hil, hil.symm,
        hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm,
        and_self, and_false, false_and, ↓reduceIte] <;>
      ring
  · have h1 : ¬ pq.toFinset ⊆ u_ijk.toFinset := fun h ↦ hsub (h.trans fun x hx ↦ by
      rcases DistinctTriple.mem_toFinset.mp hx with rfl | rfl | rfl <;> simp)
    have h2 : ¬ pq.toFinset ⊆ u_ijl.toFinset := fun h ↦ hsub (h.trans fun x hx ↦ by
      rcases DistinctTriple.mem_toFinset.mp hx with rfl | rfl | rfl <;> simp)
    have h3 : ¬ pq.toFinset ⊆ u_ikl.toFinset := fun h ↦ hsub (h.trans fun x hx ↦ by
      rcases DistinctTriple.mem_toFinset.mp hx with rfl | rfl | rfl <;> simp)
    have h4 : ¬ pq.toFinset ⊆ u_jkl.toFinset := fun h ↦ hsub (h.trans fun x hx ↦ by
      rcases DistinctTriple.mem_toFinset.mp hx with rfl | rfl | rfl <;> simp)
    rw [rhoEnd_apply_of_not_subset t s u_ijk _ h1, rhoEnd_apply_of_not_subset t s u_ijl _ h2,
      rhoEnd_apply_of_not_subset t s u_ikl _ h3, rhoEnd_apply_of_not_subset t s u_jkl _ h4,
      rhoEnd_apply_of_not_subset t s u_jkl _ h4, rhoEnd_apply_of_not_subset t s u_ikl _ h3,
      rhoEnd_apply_of_not_subset t s u_ijl _ h2, rhoEnd_apply_of_not_subset t s u_ijk _ h1]

/-! ### Group representations of $\hat{G}_n^3$ and $PB_n$ -/

private theorem rhoGL_comm {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    {u₁ u₂ : DistinctTriple n} (h5 : 5 ≤ (u₁.toFinset ∪ u₂.toFinset).card) :
    rhoGL t s u₁ * rhoGL t s u₂ = rhoGL t s u₂ * rhoGL t s u₁ := by
  apply Units.ext
  simp only [Units.val_mul, coe_rhoGL, rhoMatrix_def, ← LinearMap.toMatrix'_mul,
    rhoEnd_comm t s h5]

private theorem rhoGL_tetrahedron {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    rhoGL t s (DistinctTriple.mk' i j k hij hik hjk) *
        rhoGL t s (DistinctTriple.mk' i j l hij hil hjl) *
        rhoGL t s (DistinctTriple.mk' i k l hik hil hkl) *
        rhoGL t s (DistinctTriple.mk' j k l hjk hjl hkl) =
      rhoGL t s (DistinctTriple.mk' j k l hjk hjl hkl) *
        rhoGL t s (DistinctTriple.mk' i k l hik hil hkl) *
        rhoGL t s (DistinctTriple.mk' i j l hij hil hjl) *
        rhoGL t s (DistinctTriple.mk' i j k hij hik hjk) := by
  apply Units.ext
  simp only [Units.val_mul, coe_rhoGL, rhoMatrix_def, ← LinearMap.toMatrix'_mul,
    rhoEnd_tetrahedron t s hij hik hil hjk hjl hkl]

/-- Matrix general-linear representation $\hat{G}_n^3 \to \mathrm{GL}_{n(n-1)}(R)$ sending each
generator $a_{ijk}$ to `rhoGL t s (i, j, k)`. -/
def g3HatRepGL (n : ℕ) {R : Type*} [CommRing R] (t s : Fin n → Rˣ) :
    G3Hat n →* GL (OrderedStrandPair n) R :=
  G3Hat.lift (rhoGL t s) (rhoGL_rev t s) (fun _ _ h5 ↦ rhoGL_comm t s h5)
    (rhoGL_tetrahedron t s)

@[simp]
theorem g3HatRepGL_gen {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    g3HatRepGL n t s (g3HatGen u) = rhoGL t s u :=
  G3Hat.lift_gen _ _ _ _ u

@[simp]
theorem g3HatRepGL_genOf {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    g3HatRepGL n t s (g3HatGenOf i j k hij hik hjk) =
      rhoGL t s (DistinctTriple.mk' i j k hij hik hjk) :=
  G3Hat.lift_genOf _ _ _ _ i j k hij hik hjk

/-- Unit in `(Module.End R (OrderedStrandPair n → R))ˣ` corresponding to `rhoEnd t s u`. -/
private def rhoEndUnit {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    (Module.End R (OrderedStrandPair n → R))ˣ where
  val := rhoEnd t s u
  inv := rhoEnd t s u.rev
  val_inv := rhoEnd_mul_rev t s u
  inv_val := rhoEnd_rev_mul t s u

private theorem rhoEndUnit_rev {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    rhoEndUnit t s u.rev = (rhoEndUnit t s u)⁻¹ := by
  ext v pq; rfl

private theorem rhoEndUnit_comm {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u₁ u₂ : DistinctTriple n) (h5 : 5 ≤ (u₁.toFinset ∪ u₂.toFinset).card) :
    rhoEndUnit t s u₁ * rhoEndUnit t s u₂ = rhoEndUnit t s u₂ * rhoEndUnit t s u₁ :=
  Units.ext (rhoEnd_comm t s h5)

private theorem rhoEndUnit_tetrahedron {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    rhoEndUnit t s (DistinctTriple.mk' i j k hij hik hjk) *
        rhoEndUnit t s (DistinctTriple.mk' i j l hij hil hjl) *
        rhoEndUnit t s (DistinctTriple.mk' i k l hik hil hkl) *
        rhoEndUnit t s (DistinctTriple.mk' j k l hjk hjl hkl) =
      rhoEndUnit t s (DistinctTriple.mk' j k l hjk hjl hkl) *
        rhoEndUnit t s (DistinctTriple.mk' i k l hik hil hkl) *
        rhoEndUnit t s (DistinctTriple.mk' i j l hij hil hjl) *
        rhoEndUnit t s (DistinctTriple.mk' i j k hij hik hjk) :=
  Units.ext (rhoEnd_tetrahedron t s hij hik hil hjk hjl hkl)

/-- Endomorphism-ring representation $\hat{G}_n^3 \to \mathrm{End}_R(V)$ sending each generator
$a_{ijk}$ to `rhoEnd t s (i, j, k)`. -/
def g3HatRepEnd (n : ℕ) {R : Type*} [CommRing R] (t s : Fin n → Rˣ) :
    G3Hat n →* Module.End R (OrderedStrandPair n → R) :=
  (Units.coeHom (Module.End R (OrderedStrandPair n → R))).comp
    (G3Hat.lift (rhoEndUnit t s) (rhoEndUnit_rev t s) (rhoEndUnit_comm t s)
      (rhoEndUnit_tetrahedron t s))

@[simp]
theorem g3HatRepEnd_gen {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (u : DistinctTriple n) :
    g3HatRepEnd n t s (g3HatGen u) = rhoEnd t s u := by
  simp [g3HatRepEnd, rhoEndUnit]

@[simp]
theorem g3HatRepEnd_genOf {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    g3HatRepEnd n t s (g3HatGenOf i j k hij hik hjk) =
      rhoEnd t s (DistinctTriple.mk' i j k hij hik hjk) := by
  simp [g3HatRepEnd, rhoEndUnit]

/-- Compatibility between the matrix representation `g3HatRepGL` and the linear endomorphism
representation `g3HatRepEnd` via `LinearMap.toMatrix'`. -/
@[simp]
theorem toMatrix'_g3HatRepEnd {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (g : G3Hat n) :
    LinearMap.toMatrix' (g3HatRepEnd n t s g) =
      (g3HatRepGL n t s g : Matrix (OrderedStrandPair n) (OrderedStrandPair n) R) := by
  let ψ : G3Hat n →* (Module.End R (OrderedStrandPair n → R))ˣ :=
    G3Hat.lift (rhoEndUnit t s) (rhoEndUnit_rev t s) (rhoEndUnit_comm t s)
      (rhoEndUnit_tetrahedron t s)
  let φ : G3Hat n →* GL (OrderedStrandPair n) R :=
    (Units.map (LinearMap.toMatrixAlgEquiv' (R := R) (n := OrderedStrandPair n)).toMonoidHom).comp
      ψ
  have hφ : φ = g3HatRepGL n t s := G3Hat.hom_ext fun u ↦ by
    apply Units.ext
    have hψ : ψ (g3HatGen u) = rhoEndUnit t s u := G3Hat.lift_gen _ _ _ _ u
    simp only [φ, MonoidHom.comp_apply, hψ, Units.coe_map, g3HatRepGL_gen, coe_rhoGL,
      rhoMatrix_def]
    rfl
  have hval : (φ g : Matrix (OrderedStrandPair n) (OrderedStrandPair n) R) =
      LinearMap.toMatrix' (g3HatRepEnd n t s g) := rfl
  rw [← hval, DFunLike.congr_fun hφ g]

/-- Matrix-vector multiplication by `g3HatRepGL n t s g` agrees with `g3HatRepEnd n t s g`. -/
@[simp]
theorem mulVec_g3HatRepGL {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (g : G3Hat n) (v : OrderedStrandPair n → R) :
    (g3HatRepGL n t s g : Matrix (OrderedStrandPair n) (OrderedStrandPair n) R).mulVec v =
      g3HatRepEnd n t s g v := by
  rw [← toMatrix'_g3HatRepEnd, LinearMap.toMatrix'_mulVec]

/-- Bundled `Representation R (G3Hat n) (OrderedStrandPair n → R)` given by `g3HatRepEnd`. -/
def g3HatModuleRep (n : ℕ) {R : Type*} [CommRing R] (t s : Fin n → Rˣ) :
    Representation R (G3Hat n) (OrderedStrandPair n → R) :=
  g3HatRepEnd n t s

@[simp]
theorem g3HatModuleRep_apply {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (g : G3Hat n) :
    g3HatModuleRep n t s g = g3HatRepEnd n t s g := (rfl)

/-! ### Universal Laurent polynomial ring $A_n$, free module $V_n$, and pure braid representation -/

open PaperLib (MvLaurentPolynomial)

/-- The universal Laurent polynomial ring
$A_n = \mathbb{Z}[t_1^{\pm 1}, \dots, t_n^{\pm 1}, s_1^{\pm 1}, \dots, s_n^{\pm 1}]$, realized as
`MvLaurentPolynomial (Fin n ⊕ Fin n) ℤ`. -/
abbrev LaurentRing (n : ℕ) : Type :=
  MvLaurentPolynomial (Fin n ⊕ Fin n) ℤ

/-- Invertible Laurent indeterminate $t_i \in A_n^\times$. -/
noncomputable def laurentT (n : ℕ) (i : Fin n) : (LaurentRing n)ˣ where
  val := MvLaurentPolynomial.X (Sum.inl i)
  inv := MvLaurentPolynomial.XInv (Sum.inl i)
  val_inv := MvLaurentPolynomial.X_mul_XInv (Sum.inl i)
  inv_val := MvLaurentPolynomial.XInv_mul_X (Sum.inl i)

/-- Invertible Laurent indeterminate $s_i \in A_n^\times$. -/
noncomputable def laurentS (n : ℕ) (i : Fin n) : (LaurentRing n)ˣ where
  val := MvLaurentPolynomial.X (Sum.inr i)
  inv := MvLaurentPolynomial.XInv (Sum.inr i)
  val_inv := MvLaurentPolynomial.X_mul_XInv (Sum.inr i)
  inv_val := MvLaurentPolynomial.XInv_mul_X (Sum.inr i)

theorem val_laurentT (n : ℕ) (i : Fin n) :
    (laurentT n i : LaurentRing n) =
      AddMonoidAlgebra.single (Finsupp.single (Sum.inl i) 1) 1 := by
  change (MvLaurentPolynomial.X (Sum.inl i) : LaurentRing n) = _
  exact MvLaurentPolynomial.X_def (Sum.inl i : Fin n ⊕ Fin n)

theorem val_inv_laurentT (n : ℕ) (i : Fin n) :
    (((laurentT n i)⁻¹ : (LaurentRing n)ˣ) : LaurentRing n) =
      AddMonoidAlgebra.single (Finsupp.single (Sum.inl i) (-1)) 1 := by
  change (MvLaurentPolynomial.XInv (Sum.inl i) : LaurentRing n) = _
  exact MvLaurentPolynomial.XInv_def (Sum.inl i : Fin n ⊕ Fin n)

theorem val_laurentS (n : ℕ) (i : Fin n) :
    (laurentS n i : LaurentRing n) =
      AddMonoidAlgebra.single (Finsupp.single (Sum.inr i) 1) 1 := by
  change (MvLaurentPolynomial.X (Sum.inr i) : LaurentRing n) = _
  exact MvLaurentPolynomial.X_def (Sum.inr i : Fin n ⊕ Fin n)

theorem val_inv_laurentS (n : ℕ) (i : Fin n) :
    (((laurentS n i)⁻¹ : (LaurentRing n)ˣ) : LaurentRing n) =
      AddMonoidAlgebra.single (Finsupp.single (Sum.inr i) (-1)) 1 := by
  change (MvLaurentPolynomial.XInv (Sum.inr i) : LaurentRing n) = _
  exact MvLaurentPolynomial.XInv_def (Sum.inr i : Fin n ⊕ Fin n)

/-- The free $A_n$-module $V_n = A_n\langle x_{ij} \mid i \ne j \rangle$ of functions on
`OrderedStrandPair n`. -/
abbrev LaurentModule (n : ℕ) : Type :=
  OrderedStrandPair n → LaurentRing n

/-- The module `LaurentModule n` is free over `LaurentRing n`. -/
theorem free_laurentModule (n : ℕ) : Module.Free (LaurentRing n) (LaurentModule n) :=
  inferInstance

/-- The free $A_n$-module `LaurentModule n` has finite rank `n * (n - 1)`. -/
theorem finrank_laurentModule (n : ℕ) :
    Module.finrank (LaurentRing n) (LaurentModule n) = n * (n - 1) := by
  rw [Module.finrank_pi, card_orderedStrandPair]

/-- Universal linear representation $\hat{G}_n^3 \to \mathrm{End}_{A_n}(V_n)$ sending
$a_{ijk} \mapsto \rho_{ijk}$. -/
noncomputable def universalG3HatRepEnd (n : ℕ) :
    G3Hat n →* Module.End (LaurentRing n) (LaurentModule n) :=
  g3HatRepEnd n (laurentT n) (laurentS n)

theorem universalG3HatRepEnd_def (n : ℕ) :
    universalG3HatRepEnd n = g3HatRepEnd n (laurentT n) (laurentS n) := (rfl)

/-- Universal matrix representation $\hat{G}_n^3 \to \mathrm{GL}_{n(n-1)}(A_n)$. -/
noncomputable def universalG3HatRepGL (n : ℕ) :
    G3Hat n →* GL (OrderedStrandPair n) (LaurentRing n) :=
  g3HatRepGL n (laurentT n) (laurentS n)

theorem universalG3HatRepGL_def (n : ℕ) :
    universalG3HatRepGL n = g3HatRepGL n (laurentT n) (laurentS n) := (rfl)

@[simp]
theorem universalG3HatRepEnd_gen {n : ℕ} (u : DistinctTriple n) :
    universalG3HatRepEnd n (g3HatGen u) = rhoEnd (laurentT n) (laurentS n) u :=
  g3HatRepEnd_gen (laurentT n) (laurentS n) u

@[simp]
theorem universalG3HatRepGL_gen {n : ℕ} (u : DistinctTriple n) :
    universalG3HatRepGL n (g3HatGen u) = rhoGL (laurentT n) (laurentS n) u :=
  g3HatRepGL_gen (laurentT n) (laurentS n) u

/-- Pure braid group representation $\rho \circ \phi_n \colon PB_n \to \mathrm{End}_R(V)$ over an
arbitrary commutative ring `R`. -/
def pureBraidRepEnd (n : ℕ) {R : Type*} [CommRing R] (t s : Fin n → Rˣ) :
    TauCeti.BraidGroup.pureSubgroup n →* Module.End R (OrderedStrandPair n → R) :=
  (g3HatRepEnd n t s).comp (purePhiHom n)

/-- Matrix pure braid group representation $\rho \circ \phi_n \colon PB_n \to \mathrm{GL}(V)$ over
an arbitrary commutative ring `R`. -/
def pureBraidRepGL (n : ℕ) {R : Type*} [CommRing R] (t s : Fin n → Rˣ) :
    TauCeti.BraidGroup.pureSubgroup n →* GL (OrderedStrandPair n) R :=
  (g3HatRepGL n t s).comp (purePhiHom n)

@[simp]
theorem pureBraidRepEnd_apply {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (β : TauCeti.BraidGroup.pureSubgroup n) :
    pureBraidRepEnd n t s β = g3HatRepEnd n t s (purePhiHom n β) := (rfl)

@[simp]
theorem pureBraidRepGL_apply {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (β : TauCeti.BraidGroup.pureSubgroup n) :
    pureBraidRepGL n t s β = g3HatRepGL n t s (purePhiHom n β) := (rfl)

/-- Universal pure braid group representation $\rho \circ \phi_n \colon PB_n \to
\mathrm{End}_{A_n}(V_n)$ on the free module $V_n$ of rank $n(n - 1)$. -/
noncomputable def universalPureBraidRepEnd (n : ℕ) :
    TauCeti.BraidGroup.pureSubgroup n →* Module.End (LaurentRing n) (LaurentModule n) :=
  pureBraidRepEnd n (laurentT n) (laurentS n)

theorem universalPureBraidRepEnd_def (n : ℕ) :
    universalPureBraidRepEnd n = pureBraidRepEnd n (laurentT n) (laurentS n) := (rfl)

@[simp]
theorem universalPureBraidRepEnd_apply {n : ℕ} (β : TauCeti.BraidGroup.pureSubgroup n) :
    universalPureBraidRepEnd n β = universalG3HatRepEnd n (purePhiHom n β) := (rfl)

/-- Universal matrix pure braid group representation $PB_n \to \mathrm{GL}_{n(n-1)}(A_n)$. -/
noncomputable def universalPureBraidRepGL (n : ℕ) :
    TauCeti.BraidGroup.pureSubgroup n →* GL (OrderedStrandPair n) (LaurentRing n) :=
  pureBraidRepGL n (laurentT n) (laurentS n)

theorem universalPureBraidRepGL_def (n : ℕ) :
    universalPureBraidRepGL n = pureBraidRepGL n (laurentT n) (laurentS n) := (rfl)

@[simp]
theorem universalPureBraidRepGL_apply {n : ℕ} (β : TauCeti.BraidGroup.pureSubgroup n) :
    universalPureBraidRepGL n β = universalG3HatRepGL n (purePhiHom n β) := (rfl)

/-- Universal bundled `Representation (LaurentRing n) (G3Hat n) (LaurentModule n)` (Theorem 1). -/
noncomputable def universalG3HatModuleRep (n : ℕ) :
    Representation (LaurentRing n) (G3Hat n) (LaurentModule n) :=
  universalG3HatRepEnd n

@[simp]
theorem universalG3HatModuleRep_apply {n : ℕ} (g : G3Hat n) :
    universalG3HatModuleRep n g = universalG3HatRepEnd n g := (rfl)

/-- Universal bundled pure braid representation
`Representation (LaurentRing n) (TauCeti.BraidGroup.pureSubgroup n) (LaurentModule n)`
(Corollary 2). -/
noncomputable def universalPureBraidModuleRep (n : ℕ) :
    Representation (LaurentRing n) (TauCeti.BraidGroup.pureSubgroup n) (LaurentModule n) :=
  universalPureBraidRepEnd n

@[simp]
theorem universalPureBraidModuleRep_apply {n : ℕ} (β : TauCeti.BraidGroup.pureSubgroup n) :
    universalPureBraidModuleRep n β = universalPureBraidRepEnd n β := (rfl)

/-! ### Specialization from the universal Laurent ring -/

private noncomputable def laurentMonomialEval {n : ℕ} {R : Type*} [CommRing R]
    (t s : Fin n → Rˣ) :
    Multiplicative ((Fin n ⊕ Fin n) →₀ ℤ) →* R :=
  (Units.coeHom R).comp <|
    (Finsupp.liftAddHom fun x : Fin n ⊕ Fin n ↦
      Sum.elim (fun i ↦ zmultiplesHom (Additive Rˣ) (Additive.ofMul (t i)))
        (fun i ↦ zmultiplesHom (Additive Rˣ) (Additive.ofMul (s i))) x).toMultiplicativeLeft

/-- Universal specialization homomorphism $A_n \to R$ sending $t_i \mapsto t(i)$ and
$s_i \mapsto s(i)$ for any commutative ring `R` and units `t s : Fin n → Rˣ`. -/
noncomputable def laurentEval {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ) :
    LaurentRing n →+* R :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom R) (laurentMonomialEval t s)
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem laurentEval_laurentT {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ) (i : Fin n) :
    laurentEval t s (laurentT n i : LaurentRing n) = (t i : R) := by
  rw [val_laurentT, laurentEval, AddMonoidAlgebra.liftNCRingHom_single]
  simp [laurentMonomialEval, AddMonoidHom.coe_toMultiplicativeLeft]

@[simp]
theorem laurentEval_inv_laurentT {n : ℕ} {R : Type*} [CommRing R]
    (t s : Fin n → Rˣ) (i : Fin n) :
    laurentEval t s (((laurentT n i)⁻¹ : (LaurentRing n)ˣ) : LaurentRing n) =
      (((t i)⁻¹ : Rˣ) : R) :=
  Units.mul_right_inj (t i) |>.mp <| by
    rw [Units.mul_inv, ← laurentEval_laurentT t s i, ← map_mul, Units.mul_inv, map_one]

@[simp]
theorem laurentEval_laurentS {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ) (i : Fin n) :
    laurentEval t s (laurentS n i : LaurentRing n) = (s i : R) := by
  rw [val_laurentS, laurentEval, AddMonoidAlgebra.liftNCRingHom_single]
  simp [laurentMonomialEval, AddMonoidHom.coe_toMultiplicativeLeft]

@[simp]
theorem laurentEval_inv_laurentS {n : ℕ} {R : Type*} [CommRing R]
    (t s : Fin n → Rˣ) (i : Fin n) :
    laurentEval t s (((laurentS n i)⁻¹ : (LaurentRing n)ˣ) : LaurentRing n) =
      (((s i)⁻¹ : Rˣ) : R) :=
  Units.mul_right_inj (s i) |>.mp <| by
    rw [Units.mul_inv, ← laurentEval_laurentS t s i, ← map_mul, Units.mul_inv, map_one]

private theorem map_rhoMatrix_laurentEval {n : ℕ} {R : Type*} [CommRing R]
    (t s : Fin n → Rˣ) (u : DistinctTriple n) :
    (rhoMatrix (laurentT n) (laurentS n) u).map (laurentEval t s) = rhoMatrix t s u := by
  ext pq ab
  simp only [Matrix.map_apply, rhoMatrix_def, LinearMap.toMatrix'_apply]
  change laurentEval t s (rhoEnd (laurentT n) (laurentS n) u (Pi.single ab 1) pq) =
    rhoEnd t s u (Pi.single ab 1) pq
  rw [rhoEnd_apply, rhoEnd_apply]
  dsimp only [rhoStepVec]
  split_ifs
  · by_cases h : pq = ab <;> simp [h]
  · by_cases h1 : pq = ab <;>
      by_cases h2 : OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd = ab <;>
      simp [h1, h2]
  · by_cases h : pq = ab <;> simp [h]
  · by_cases h1 : pq = ab <;>
      by_cases h2 : OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd = ab <;>
      simp [h1, h2]
  · by_cases h : pq = ab <;> simp [h]
  · by_cases h : pq = ab <;> simp [h]
  · by_cases h : pq = ab <;> simp [h]

/-- Naturality of `universalG3HatRepGL` under specialization `laurentEval t s`. -/
@[simp]
theorem mapGL_universalG3HatRepGL {n : ℕ} {R : Type*} [CommRing R]
    (t s : Fin n → Rˣ) (g : G3Hat n) :
    Matrix.GeneralLinearGroup.map (laurentEval t s) (universalG3HatRepGL n g) =
      g3HatRepGL n t s g := by
  let φ : G3Hat n →* GL (OrderedStrandPair n) R :=
    (Matrix.GeneralLinearGroup.map (laurentEval t s)).comp (universalG3HatRepGL n)
  have hφ : φ = g3HatRepGL n t s := G3Hat.hom_ext fun u ↦ by
    apply Units.ext
    simpa [φ, RingHom.mapMatrix_apply] using map_rhoMatrix_laurentEval t s u
  exact DFunLike.congr_fun hφ g

/-- Entrywise specialization of the universal matrix representation `universalG3HatRepGL` recovers
`g3HatRepGL n t s`. -/
theorem map_universalG3HatRepGL {n : ℕ} {R : Type*} [CommRing R]
    (t s : Fin n → Rˣ) (g : G3Hat n) :
    (universalG3HatRepGL n g :
        Matrix (OrderedStrandPair n) (OrderedStrandPair n) (LaurentRing n)).map
      (laurentEval t s) =
      (g3HatRepGL n t s g : Matrix (OrderedStrandPair n) (OrderedStrandPair n) R) := by
  ext pq ab
  rw [Matrix.map_apply, ← Matrix.GeneralLinearGroup.map_apply (laurentEval t s) pq ab,
    mapGL_universalG3HatRepGL]

/-- Entrywise specialization of the universal pure braid representation `universalPureBraidRepGL`
recovers `pureBraidRepGL n t s`. -/
theorem map_universalPureBraidRepGL {n : ℕ} {R : Type*} [CommRing R]
    (t s : Fin n → Rˣ) (β : TauCeti.BraidGroup.pureSubgroup n) :
    (universalPureBraidRepGL n β :
        Matrix (OrderedStrandPair n) (OrderedStrandPair n) (LaurentRing n)).map
      (laurentEval t s) =
      (pureBraidRepGL n t s β : Matrix (OrderedStrandPair n) (OrderedStrandPair n) R) :=
  map_universalG3HatRepGL t s (purePhiHom n β)

/-! ### Real specialization and the splitting $V_{\mathbb{R}} = V_{\mathrm{sym}} \oplus
V_{\mathrm{alt}}$ -/

/-- Real specialization of the representation of $\hat{G}_n^3$ on
$V_{\mathbb{R}} = \mathbb{R}\langle x_{ij} \mid i \ne j \rangle$. -/
def realG3HatRepEnd (n : ℕ) (t s : Fin n → ℝˣ) :
    G3Hat n →* Module.End ℝ (OrderedStrandPair n → ℝ) :=
  g3HatRepEnd n t s

@[simp]
theorem realG3HatRepEnd_apply {n : ℕ} (t s : Fin n → ℝˣ) (g : G3Hat n) :
    realG3HatRepEnd n t s g = g3HatRepEnd n t s g := (rfl)

/-- Symmetric half-sum vector $(x_{ij} + x_{ji}) / 2 \in V_{\mathbb{R}}$ associated to an ordered
strand pair `p = (i, j)`. -/
noncomputable def symPairBasis {n : ℕ} (p : OrderedStrandPair n) : OrderedStrandPair n → ℝ :=
  (2⁻¹ : ℝ) • (strandPairBasis ℝ p + strandPairBasis ℝ p.swap)

/-- Alternating half-difference vector $(x_{ij} - x_{ji}) / 2 \in V_{\mathbb{R}}$ associated to an
ordered strand pair `p = (i, j)`. -/
noncomputable def altPairBasis {n : ℕ} (p : OrderedStrandPair n) : OrderedStrandPair n → ℝ :=
  (2⁻¹ : ℝ) • (strandPairBasis ℝ p - strandPairBasis ℝ p.swap)

/-- The symmetric subspace $V_{\mathrm{sym}} \subset V_{\mathbb{R}}$ of vectors invariant under
swapping strand indices `(i, j) ↦ (j, i)`. -/
def symSubspace (n : ℕ) : Submodule ℝ (OrderedStrandPair n → ℝ) where
  carrier := {v | ∀ p : OrderedStrandPair n, v p.swap = v p}
  zero_mem' _ := rfl
  add_mem' {v w} hv hw p := by simp [hv p, hw p]
  smul_mem' c {v} hv p := by simp [hv p]

@[simp]
theorem mem_symSubspace {n : ℕ} {v : OrderedStrandPair n → ℝ} :
    v ∈ symSubspace n ↔ ∀ p : OrderedStrandPair n, v p.swap = v p := Iff.rfl

/-- The alternating subspace $V_{\mathrm{alt}} \subset V_{\mathbb{R}}$ of vectors negated under
swapping strand indices `(i, j) ↦ (j, i)`. -/
def altSubspace (n : ℕ) : Submodule ℝ (OrderedStrandPair n → ℝ) where
  carrier := {v | ∀ p : OrderedStrandPair n, v p.swap = -v p}
  zero_mem' _ := by simp
  add_mem' {v w} hv hw p := by simp [hv p, hw p, neg_add_rev, add_comm]
  smul_mem' c {v} hv p := by simp [hv p]

@[simp]
theorem mem_altSubspace {n : ℕ} {v : OrderedStrandPair n → ℝ} :
    v ∈ altSubspace n ↔ ∀ p : OrderedStrandPair n, v p.swap = -v p := Iff.rfl

theorem symPairBasis_mem_symSubspace {n : ℕ} (p : OrderedStrandPair n) :
    symPairBasis p ∈ symSubspace n := fun q ↦ by
  have h1 : q.swap = p ↔ q = p.swap :=
    ⟨fun h ↦ by simpa using congrArg OrderedStrandPair.swap h,
     fun h ↦ by simpa using congrArg OrderedStrandPair.swap h⟩
  have h2 : q.swap = p.swap ↔ q = p :=
    ⟨fun h ↦ by simpa using congrArg OrderedStrandPair.swap h,
     fun h ↦ by simpa using congrArg OrderedStrandPair.swap h⟩
  simp only [symPairBasis, Pi.smul_apply, Pi.add_apply, strandPairBasis_apply, smul_eq_mul,
    h1, h2]
  ring

theorem altPairBasis_mem_altSubspace {n : ℕ} (p : OrderedStrandPair n) :
    altPairBasis p ∈ altSubspace n := fun q ↦ by
  have h1 : q.swap = p ↔ q = p.swap :=
    ⟨fun h ↦ by simpa using congrArg OrderedStrandPair.swap h,
     fun h ↦ by simpa using congrArg OrderedStrandPair.swap h⟩
  have h2 : q.swap = p.swap ↔ q = p :=
    ⟨fun h ↦ by simpa using congrArg OrderedStrandPair.swap h,
     fun h ↦ by simpa using congrArg OrderedStrandPair.swap h⟩
  simp only [altPairBasis, Pi.smul_apply, Pi.sub_apply, strandPairBasis_apply, smul_eq_mul,
    h1, h2]
  ring

/-- `symSubspace n` equals the $\mathbb{R}$-linear span of the vectors
$(x_{ij} + x_{ji}) / 2$ for $i \ne j$. -/
theorem symSubspace_eq_span (n : ℕ) :
    symSubspace n = Submodule.span ℝ (Set.range (symPairBasis (n := n))) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hsum : v = ∑ p : OrderedStrandPair n, v p • symPairBasis p := by
      ext q
      have hswap : ∀ p : OrderedStrandPair n, (q = p.swap ↔ p = q.swap) := fun p ↦
        ⟨fun h ↦ by simpa using congrArg OrderedStrandPair.swap h.symm,
         fun h ↦ by simpa using congrArg OrderedStrandPair.swap h.symm⟩
      simp only [Finset.sum_apply, symPairBasis, Pi.smul_apply, Pi.add_apply,
        strandPairBasis_apply, smul_eq_mul]
      have hsplit :
          (∑ p : OrderedStrandPair n,
              v p * (2⁻¹ * ((if q = p then (1 : ℝ) else 0) +
                if q = p.swap then (1 : ℝ) else 0))) =
            ∑ p : OrderedStrandPair n, (if p = q then 2⁻¹ * v p else 0) +
              ∑ p : OrderedStrandPair n, (if p = q.swap then 2⁻¹ * v p else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have heq : (q = p ↔ p = q) := eq_comm
        simp only [heq, hswap p]
        split_ifs <;> ring
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, hv q]
      ring
    rw [hsum]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    exact symPairBasis_mem_symSubspace p

/-- `altSubspace n` equals the $\mathbb{R}$-linear span of the vectors
$(x_{ij} - x_{ji}) / 2$ for $i \ne j$. -/
theorem altSubspace_eq_span (n : ℕ) :
    altSubspace n = Submodule.span ℝ (Set.range (altPairBasis (n := n))) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hsum : v = ∑ p : OrderedStrandPair n, v p • altPairBasis p := by
      ext q
      have hswap : ∀ p : OrderedStrandPair n, (q = p.swap ↔ p = q.swap) := fun p ↦
        ⟨fun h ↦ by simpa using congrArg OrderedStrandPair.swap h.symm,
         fun h ↦ by simpa using congrArg OrderedStrandPair.swap h.symm⟩
      simp only [Finset.sum_apply, altPairBasis, Pi.smul_apply, Pi.sub_apply,
        strandPairBasis_apply, smul_eq_mul]
      have hsplit :
          (∑ p : OrderedStrandPair n,
              v p * (2⁻¹ * ((if q = p then (1 : ℝ) else 0) -
                if q = p.swap then (1 : ℝ) else 0))) =
            ∑ p : OrderedStrandPair n, (if p = q then 2⁻¹ * v p else 0) -
              ∑ p : OrderedStrandPair n, (if p = q.swap then 2⁻¹ * v p else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have heq : (q = p ↔ p = q) := eq_comm
        simp only [heq, hswap p]
        split_ifs <;> ring
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, hv q]
      ring
    rw [hsum]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    exact altPairBasis_mem_altSubspace p

/-- Direct-sum decomposition $V_{\mathbb{R}} = V_{\mathrm{sym}} \oplus V_{\mathrm{alt}}$. -/
theorem isCompl_symSubspace_altSubspace (n : ℕ) :
    IsCompl (symSubspace n) (altSubspace n) := by
  refine IsCompl.of_eq ?_ ?_
  · ext v
    simp only [Submodule.mem_inf, mem_symSubspace, mem_altSubspace, Submodule.mem_bot]
    refine ⟨fun ⟨hs, ha⟩ ↦ funext fun p ↦ ?_, fun hv ↦ by subst hv; simp⟩
    have hsum : v p + v p = 0 := by
      have hneg : v p = -v p := (hs p).symm.trans (ha p)
      calc v p + v p = v p + (-v p) := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel (v p)
    have hmul : (2 : ℝ) * v p = 0 := by rwa [two_mul]
    exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
  · rw [Submodule.eq_top_iff']
    intro v
    let vs : OrderedStrandPair n → ℝ := fun p ↦ (v p + v p.swap) / 2
    let va : OrderedStrandPair n → ℝ := fun p ↦ (v p - v p.swap) / 2
    have hvs : vs ∈ symSubspace n := fun p ↦ by simp [vs, add_comm]
    have hva : va ∈ altSubspace n := fun p ↦ by simp [va]; ring
    have hv_eq : vs + va = v := by ext p; simp [vs, va]; ring
    exact hv_eq ▸ Submodule.add_mem_sup hvs hva

/-- For `3 ≤ n`, the real specializations `realG3HatRepEnd n t s` do not preserve the symmetric
subspace `symSubspace n` in general: there exist real unit parameters `t, s`, a group element
`g ∈ G3Hat n`, and a symmetric vector `v ∈ symSubspace n` whose image leaves `symSubspace n`. -/
theorem exists_not_mem_symSubspace_realG3HatRepEnd {n : ℕ} (hn : 3 ≤ n) :
    ∃ (t s : Fin n → ℝˣ) (g : G3Hat n) (v : OrderedStrandPair n → ℝ),
      v ∈ symSubspace n ∧ realG3HatRepEnd n t s g v ∉ symSubspace n := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have h02 : i₀ ≠ i₂ := by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega
  have h12 : i₁ ≠ i₂ := by intro h; have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  let u : DistinctTriple n := DistinctTriple.mk' i₀ i₁ i₂ h01 h02 h12
  let p₀₁ : OrderedStrandPair n := OrderedStrandPair.mk' i₀ i₁ h01
  let p₀₂ : OrderedStrandPair n := OrderedStrandPair.mk' i₀ i₂ h02
  let t : Fin n → ℝˣ := fun _ ↦ Units.mk0 2 (by norm_num)
  let s : Fin n → ℝˣ := fun _ ↦ 1
  let v : OrderedStrandPair n → ℝ := symPairBasis p₀₁
  refine ⟨t, s, g3HatGen u, v, symPairBasis_mem_symSubspace p₀₁, ?_⟩
  rw [realG3HatRepEnd_apply, g3HatRepEnd_gen, mem_symSubspace]
  intro hsym
  have hval := hsym p₀₂
  have hleft : rhoEnd t s u v p₀₂.swap = 0 := by
    change rhoEnd t s u v (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst) = 0
    rw [rhoEnd_coord_ki t s u v]
    have hv_20 : v (OrderedStrandPair.mk' u.trd u.fst u.trd_ne_fst) = 0 := by
      have hne1 : OrderedStrandPair.mk' i₂ i₀ h02.symm ≠ p₀₁ := by
        intro h; exact h02.symm (congrArg OrderedStrandPair.fst h)
      have hne2 : OrderedStrandPair.mk' i₂ i₀ h02.symm ≠ p₀₁.swap := by
        intro h; exact h12.symm (congrArg OrderedStrandPair.fst h)
      simp [v, symPairBasis, strandPairBasis_apply, u, hne1, hne2]
    have hv_21 : v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) = 0 := by
      have hne1 : OrderedStrandPair.mk' i₂ i₁ h12.symm ≠ p₀₁ := by
        intro h; exact h02.symm (congrArg OrderedStrandPair.fst h)
      have hne2 : OrderedStrandPair.mk' i₂ i₁ h12.symm ≠ p₀₁.swap := by
        intro h; exact h12.symm (congrArg OrderedStrandPair.fst h)
      simp [v, symPairBasis, strandPairBasis_apply, u, hne1, hne2]
    simp [hv_20, hv_21]
  have hright : rhoEnd t s u v p₀₂ = -2⁻¹ := by
    change rhoEnd t s u v (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd) = -2⁻¹
    rw [rhoEnd_coord_ik t s u v]
    have hv_02 : v (OrderedStrandPair.mk' u.fst u.trd u.fst_ne_trd) = 0 := by
      have hne1 : p₀₂ ≠ p₀₁ := by
        intro h; exact h12.symm (congrArg OrderedStrandPair.snd h)
      have hne2 : p₀₂ ≠ p₀₁.swap := by
        intro h; exact h01 (congrArg OrderedStrandPair.fst h)
      simp [v, symPairBasis, strandPairBasis_apply, u, p₀₂, hne1, hne2]
    have hv_01 : v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) = 2⁻¹ := by
      have hne : p₀₁ ≠ p₀₁.swap := p₀₁.swap_ne_self.symm
      simp [v, symPairBasis, strandPairBasis_apply, u, p₀₁, hne]
    rw [hv_02, hv_01]
    simp [t]
    norm_num
  rw [hleft, hright] at hval
  norm_num at hval

/-- Direct-sum extension of a representation `ρ_sym` on `symSubspace n` and a representation
`ρ_alt` on `altSubspace n` to $V_{\mathbb{R}} = V_{\mathrm{sym}} \oplus V_{\mathrm{alt}}$
(Remark 1, `gnk2.tex:183-185`). -/
noncomputable def directSumG3HatRepEnd (n : ℕ)
    (ρ_sym : Representation ℝ (G3Hat n) (symSubspace n))
    (ρ_alt : Representation ℝ (G3Hat n) (altSubspace n)) :
    Representation ℝ (G3Hat n) (OrderedStrandPair n → ℝ) where
  toFun g :=
    let e := (symSubspace n).prodEquivOfIsCompl (altSubspace n)
      (isCompl_symSubspace_altSubspace n)
    e.toLinearMap.comp (((ρ_sym g).prodMap (ρ_alt g)).comp e.symm.toLinearMap)
  map_one' := by
    ext v
    simp only [map_one, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply,
      one_apply_eq_self, Prod.mk.eta, LinearEquiv.apply_symm_apply]
  map_mul' g₁ g₂ := by
    ext v
    simp only [map_mul, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.prodMap_apply, LinearEquiv.symm_apply_apply]

/-- Remark 1 (`gnk2.tex:183-185`): for `3 ≤ n`, there exist real unit parameters `t, s` such
that `realG3HatRepEnd n t s` is distinct from `directSumG3HatRepEnd n ρ_sym ρ_alt` for every
choice of representations `ρ_sym` on $V_{\mathrm{sym}}$ and `ρ_alt` on $V_{\mathrm{alt}}$. -/
theorem exists_realG3HatRepEnd_ne_directSum {n : ℕ} (hn : 3 ≤ n) :
    ∃ (t s : Fin n → ℝˣ),
      ∀ (ρ_sym : Representation ℝ (G3Hat n) (symSubspace n))
        (ρ_alt : Representation ℝ (G3Hat n) (altSubspace n)),
        realG3HatRepEnd n t s ≠ directSumG3HatRepEnd n ρ_sym ρ_alt := by
  obtain ⟨t, s, g, v, hv, hnot⟩ := exists_not_mem_symSubspace_realG3HatRepEnd hn
  refine ⟨t, s, fun ρ_sym ρ_alt heq ↦ hnot ?_⟩
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun heq g) v
  let e := (symSubspace n).prodEquivOfIsCompl (altSubspace n)
    (isCompl_symSubspace_altSubspace n)
  have hsym_eq : e.symm v = ((⟨v, hv⟩ : symSubspace n), 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left (symSubspace n) (altSubspace n)
      (isCompl_symSubspace_altSubspace n) ⟨v, hv⟩
  change realG3HatRepEnd n t s g v = e ((ρ_sym g) (e.symm v).1, (ρ_alt g) (e.symm v).2) at h1
  rw [hsym_eq] at h1
  dsimp only [e] at h1
  simp only [map_zero, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero] at h1
  rw [h1]
  exact (ρ_sym g ⟨v, hv⟩).2

end Papers.arxiv_2602_07890
