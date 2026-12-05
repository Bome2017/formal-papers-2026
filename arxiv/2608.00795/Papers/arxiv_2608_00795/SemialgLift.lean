module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.Defs
public import Papers.arxiv_2608_00795.FullSteiner
public import Papers.arxiv_2608_00795.ConvexBody
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Basic Closed Semialgebraic Lifts and Affine Pullbacks

This module formalizes the lifted semialgebraic descriptions from Sections 2.3 and 3.3 of Woo and
Shin (*Exact Algorithms for Minimum Steiner Point Trees with Bounded Edge Length*,
`arXiv:2608.00795`):

* **`BasicClosedSemialgSet N`**: basic closed semialgebraic sets `Ŝ ⊆ ℝ^N` defined by finite sets
  of polynomial equations `p(u) = 0` and nonstrict inequalities `p(u) ≤ 0`, with closedness,
  `TauCeti.IsSemialgebraic` membership, coordinate projection (`projCarrier`), and Tarski–Seidenberg
  projection semialgebraicity (`isSemialgebraic_projCarrier`).
* **Compact graph lift (`compactGraphLift`)**: `{(u, t) ∈ Ŝ × ℝ | t = f(π(u))}` for Theorem 2
  (`thmsemialgopt`, `main.tex:145–148`), preserving compactness, adding one variable and one
  equation, and attaining the exact projected minimum of `f`.
* **Injective affine pullbacks (`pullbackAffine`)**: `main.tex:460–470`, preserving compactness
  (for any left-invertible matrix `A`), constraint count, and maximum polynomial degree.
* **Explicit lifts `thresholdBodyLift` (`L_{H, M}`) and `compactCountBodyLift`**: compact lifts
  of `K_{H, M}` and `compactCountBody P H` with `O(n)` variables, `O(n)` constraints, and constant
  metric-dependent degree, proving `isSemialgebraic_thresholdBody` and
  `isSemialgebraic_compactCountBody`.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

/-! ## Compact Basic Closed Semialgebraic Sets (`BasicClosedSemialgSet`) -/

/-- A basic closed semialgebraic description `Ŝ ⊆ ℝ^N` specified by finite sets of multivariate
polynomial equations `p(u) = 0` and nonstrict inequalities `p(u) ≤ 0` (`main.tex` Theorem 2 and
Lemma 12). -/
@[ext]
structure BasicClosedSemialgSet (N : ℕ) where
  /-- Polynomial equations `p(u) = 0`. -/
  eqs : Finset (MvPolynomial (Fin N) ℝ)
  /-- Nonstrict polynomial inequalities `p(u) ≤ 0`. -/
  ineqs : Finset (MvPolynomial (Fin N) ℝ)

namespace BasicClosedSemialgSet

/-- The subset of `ℝ^N` cut out by the equations and inequalities of `S`. -/
def carrier {N : ℕ} (S : BasicClosedSemialgSet N) : Set (Fin N → ℝ) :=
  {u | (∀ p ∈ S.eqs, MvPolynomial.eval u p = 0) ∧ (∀ p ∈ S.ineqs, MvPolynomial.eval u p ≤ 0)}

/-- Membership in `S.carrier`. -/
theorem mem_carrier_iff {N : ℕ} (S : BasicClosedSemialgSet N) {u : Fin N → ℝ} :
    u ∈ S.carrier ↔
      (∀ p ∈ S.eqs, MvPolynomial.eval u p = 0) ∧ (∀ p ∈ S.ineqs, MvPolynomial.eval u p ≤ 0) := by
  rfl

/-- Total number `s` of polynomial equations and inequalities defining `S`. -/
def numConstraints {N : ℕ} (S : BasicClosedSemialgSet N) : ℕ :=
  S.eqs.card + S.ineqs.card

/-- Formula for `numConstraints`. -/
theorem numConstraints_eq {N : ℕ} (S : BasicClosedSemialgSet N) :
    S.numConstraints = S.eqs.card + S.ineqs.card := by rfl

/-- Maximum total degree `δ` among all defining polynomials of `S`. -/
noncomputable def maxDegree {N : ℕ} (S : BasicClosedSemialgSet N) : ℕ :=
  max (S.eqs.sup MvPolynomial.totalDegree) (S.ineqs.sup MvPolynomial.totalDegree)

/-- Formula for `maxDegree`. -/
theorem maxDegree_eq {N : ℕ} (S : BasicClosedSemialgSet N) :
    S.maxDegree =
      max (S.eqs.sup MvPolynomial.totalDegree) (S.ineqs.sup MvPolynomial.totalDegree) := by rfl

/-- Coordinate projection of `S : BasicClosedSemialgSet (r + m)` onto the first `r` coordinates. -/
def projCarrier {r m : ℕ} (S : BasicClosedSemialgSet (r + m)) : Set (Fin r → ℝ) :=
  {q | ∃ y : Fin m → ℝ, Fin.append q y ∈ S.carrier}

/-- Membership in `S.projCarrier`. -/
theorem mem_projCarrier_iff {r m : ℕ} (S : BasicClosedSemialgSet (r + m)) {q : Fin r → ℝ} :
    q ∈ S.projCarrier ↔ ∃ y : Fin m → ℝ, Fin.append q y ∈ S.carrier := by
  rfl

private theorem continuous_mvPolynomial_eval {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    Continuous (fun u : Fin N → ℝ ↦ MvPolynomial.eval u p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : Fin N → ℝ ↦ a)
  | add p q hp hq =>
    have heq : (fun u : Fin N → ℝ ↦ MvPolynomial.eval u (p + q)) =
        fun u ↦ MvPolynomial.eval u p + MvPolynomial.eval u q := by
      ext u; simp [map_add]
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : (fun u : Fin N → ℝ ↦ MvPolynomial.eval u (p * MvPolynomial.X i)) =
        fun u ↦ MvPolynomial.eval u p * u i := by
      ext u; simp [map_mul]
    rw [heq]; exact hp.mul (continuous_apply i)

/-- Every `BasicClosedSemialgSet` defines a closed subset of `ℝ^N`. -/
theorem isClosed_carrier {N : ℕ} (S : BasicClosedSemialgSet N) : IsClosed S.carrier := by
  have heq : S.carrier =
      (⋂ p ∈ (S.eqs : Set (MvPolynomial (Fin N) ℝ)), {u | MvPolynomial.eval u p = 0}) ∩
      (⋂ p ∈ (S.ineqs : Set (MvPolynomial (Fin N) ℝ)), {u | MvPolynomial.eval u p ≤ 0}) := by
    ext u; simp [carrier]
  rw [heq]
  exact (isClosed_biInter fun p _ ↦
      isClosed_eq (continuous_mvPolynomial_eval p) continuous_const).inter
    (isClosed_biInter fun p _ ↦
      isClosed_le (continuous_mvPolynomial_eval p) continuous_const)

/-- Every `BasicClosedSemialgSet` is semialgebraic in the sense of `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_carrier {N : ℕ} (S : BasicClosedSemialgSet N) :
    TauCeti.IsSemialgebraic S.carrier := by
  have heq : S.carrier =
      (⋂ p ∈ (S.eqs : Set (MvPolynomial (Fin N) ℝ)), {u | MvPolynomial.eval u p = 0}) ∩
      (⋂ p ∈ (S.ineqs : Set (MvPolynomial (Fin N) ℝ)), {u | MvPolynomial.eval u p ≤ 0}) := by
    ext u; simp [carrier]
  rw [heq]
  exact (TauCeti.IsSemialgebraic.biInter S.eqs.finite_toSet
      fun p _ ↦ TauCeti.isSemialgebraic_eval_eq_zero p).inter
    (TauCeti.IsSemialgebraic.biInter S.ineqs.finite_toSet
      fun p _ ↦ TauCeti.isSemialgebraic_eval_nonpos p)

/-- Projection of a `BasicClosedSemialgSet` onto the first `r` coordinates is semialgebraic
(via Tarski–Seidenberg / CAD projection in `TauCeti`). -/
theorem isSemialgebraic_projCarrier {r m : ℕ} (S : BasicClosedSemialgSet (r + m)) :
    TauCeti.IsSemialgebraic S.projCarrier := by
  have hpre : TauCeti.IsSemialgebraic
      ((fun z : Fin r ⊕ Fin m → ℝ ↦ z ∘ finSumFinEquiv.symm) ⁻¹' S.carrier) :=
    S.isSemialgebraic_carrier.preimage_comp finSumFinEquiv.symm
  have hproj := hpre.setOf_exists_sumElim
  convert hproj using 1
  ext q
  simp only [mem_projCarrier_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    convert hy using 1
    ext i
    simp [Fin.append, Fin.addCases, finSumFinEquiv]
    split_ifs with h
    · simp [Fin.castLT]
    · simp [Fin.subNat]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    convert hy using 1
    ext i
    simp [Fin.append, Fin.addCases, finSumFinEquiv]
    split_ifs with h
    · simp [Fin.castLT]
    · simp [Fin.subNat]

/-- Negation does not increase polynomial total degree. -/
theorem totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = MvPolynomial.C (-1 : ℝ) * p := by simp
  rw [h]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

/-- Subtraction total degree bound. -/
theorem totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl (totalDegree_neg_le q))

/-- Finset sum total degree bound. -/
theorem totalDegree_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

/-- Power total degree bound. -/
theorem totalDegree_pow_le {σ : Type*} (p : MvPolynomial σ ℝ) (k : ℕ) :
    (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private theorem eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (v : τ → ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private theorem totalDegree_bind₁_le_of_le_one {σ τ : Type*} (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ p.totalDegree := by
  classical
  have hsum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  conv_lhs => rw [hsum]
  rw [map_sum]
  refine (totalDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  have hmon : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i :=
    MvPolynomial.monomial_eq
  rw [hmon, map_mul, MvPolynomial.bind₁_C_right, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : ∀ (s : Finset σ) (g : σ → MvPolynomial τ ℝ),
      (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  calc (∏ i ∈ d.support, MvPolynomial.bind₁ f (MvPolynomial.X i ^ d i)).totalDegree
      ≤ ∑ i ∈ d.support, (MvPolynomial.bind₁ f (MvPolynomial.X i ^ d i)).totalDegree := hprod _ _
    _ = ∑ i ∈ d.support, (f i ^ d i).totalDegree :=
        Finset.sum_congr rfl fun i _ ↦ by simp [map_pow]
    _ ≤ ∑ i ∈ d.support, d i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ totalDegree_pow_le _ _
    _ ≤ ∑ i ∈ d.support, d i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hf i)
    _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hd

/-- Affine pullback of a lifted semialgebraic set `S : BasicClosedSemialgSet (r + m)` along
`t ↦ A *ᵥ t + b` on the first `r` coordinates, keeping the `m` auxiliary coordinates unchanged
(`main.tex:460–470`). -/
noncomputable def pullbackAffine {r m k : ℕ} (S : BasicClosedSemialgSet (r + m))
    (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ) : BasicClosedSemialgSet (k + m) := by
  classical
  let sub : Fin (r + m) → MvPolynomial (Fin (k + m)) ℝ :=
    Fin.addCases
      (fun i ↦ MvPolynomial.C (b i) +
        ∑ j : Fin k, MvPolynomial.C (A i j) * MvPolynomial.X (Fin.castAdd m j))
      (fun j ↦ MvPolynomial.X (Fin.natAdd k j))
  exact ⟨S.eqs.image (MvPolynomial.bind₁ sub), S.ineqs.image (MvPolynomial.bind₁ sub)⟩

private theorem eval_bind₁_pullbackAffine {r m k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (b : Fin r → ℝ) (t : Fin k → ℝ) (y : Fin m → ℝ) (p : MvPolynomial (Fin (r + m)) ℝ) :
    let sub : Fin (r + m) → MvPolynomial (Fin (k + m)) ℝ :=
      Fin.addCases
        (fun i ↦ MvPolynomial.C (b i) +
          ∑ j : Fin k, MvPolynomial.C (A i j) * MvPolynomial.X (Fin.castAdd m j))
        (fun j ↦ MvPolynomial.X (Fin.natAdd k j))
    MvPolynomial.eval (Fin.append t y) (MvPolynomial.bind₁ sub p) =
      MvPolynomial.eval (Fin.append (A.mulVec t + b) y) p := by
  intro sub
  rw [eval_bind₁_eq]
  apply congrArg (fun g ↦ MvPolynomial.eval g p)
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp only [sub, Fin.addCases_left, map_add, MvPolynomial.eval_C, map_sum, map_mul,
      MvPolynomial.eval_X, Fin.append_left, Pi.add_apply, Matrix.mulVec, dotProduct]
    ring
  · simp [sub]

/-- Correctness of `pullbackAffine` on the projected set. -/
theorem projCarrier_pullbackAffine {r m k : ℕ} (S : BasicClosedSemialgSet (r + m))
    (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ) :
    (S.pullbackAffine A b).projCarrier = {t : Fin k → ℝ | A.mulVec t + b ∈ S.projCarrier} := by
  classical
  ext t
  simp only [mem_projCarrier_iff, mem_carrier_iff, Set.mem_ofPred_eq, pullbackAffine,
    Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨y, heq, hineq⟩
    refine ⟨y, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [← eval_bind₁_pullbackAffine A b t y p]; exact heq p hp
    · rw [← eval_bind₁_pullbackAffine A b t y p]; exact hineq p hp
  · rintro ⟨y, heq, hineq⟩
    refine ⟨y, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [eval_bind₁_pullbackAffine A b t y p]; exact heq p hp
    · rw [eval_bind₁_pullbackAffine A b t y p]; exact hineq p hp

/-- `pullbackAffine` does not increase the constraint count. -/
theorem numConstraints_pullbackAffine_le {r m k : ℕ} (S : BasicClosedSemialgSet (r + m))
    (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ) :
    (S.pullbackAffine A b).numConstraints ≤ S.numConstraints := by
  classical
  simp only [numConstraints, pullbackAffine]
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- `pullbackAffine` does not increase the maximum polynomial degree. -/
theorem maxDegree_pullbackAffine_le {r m k : ℕ} (S : BasicClosedSemialgSet (r + m))
    (A : Matrix (Fin r) (Fin k) ℝ) (b : Fin r → ℝ) :
    (S.pullbackAffine A b).maxDegree ≤ S.maxDegree := by
  classical
  let sub : Fin (r + m) → MvPolynomial (Fin (k + m)) ℝ :=
    Fin.addCases
      (fun i ↦ MvPolynomial.C (b i) +
        ∑ j : Fin k, MvPolynomial.C (A i j) * MvPolynomial.X (Fin.castAdd m j))
      (fun j ↦ MvPolynomial.X (Fin.natAdd k j))
  have hsub_deg : ∀ idx : Fin (r + m), (sub idx).totalDegree ≤ 1 := by
    intro idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [sub, Fin.addCases_left]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · simp [sub]
  simp only [maxDegree, pullbackAffine]
  refine max_le_max ?_ ?_
  · refine Finset.sup_le fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (totalDegree_bind₁_le_of_le_one sub hsub_deg p).trans
      (Finset.le_sup (f := MvPolynomial.totalDegree) hp)
  · refine Finset.sup_le fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (totalDegree_bind₁_le_of_le_one sub hsub_deg p).trans
      (Finset.le_sup (f := MvPolynomial.totalDegree) hp)

/-- Compactness preservation under `pullbackAffine` when `A` has a left inverse `B` (`B * A = 1`,
i.e., `A` has full column rank; `main.tex` line 469). -/
theorem isCompact_pullbackAffine {r m k : ℕ} {S : BasicClosedSemialgSet (r + m)}
    (hcomp : IsCompact S.carrier) (A : Matrix (Fin r) (Fin k) ℝ) (B : Matrix (Fin k) (Fin r) ℝ)
    (hBA : B * A = 1) (b : Fin r → ℝ) :
    IsCompact (S.pullbackAffine A b).carrier := by
  classical
  let g : (Fin (r + m) → ℝ) → (Fin (k + m) → ℝ) := fun u ↦
    Fin.append (B.mulVec ((fun i ↦ u (Fin.castAdd m i)) - b)) (fun j ↦ u (Fin.natAdd r j))
  have hg_cont : Continuous g := by
    refine continuous_pi fun idx ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
    · simp only [g, Fin.append_left, Matrix.mulVec, dotProduct, Pi.sub_apply]
      exact continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((continuous_apply _).sub continuous_const)
    · simp only [g, Fin.append_right]
      exact continuous_apply _
  refine (hcomp.image hg_cont).of_isClosed_subset (isClosed_carrier _) ?_
  intro z hz
  let t : Fin k → ℝ := fun j ↦ z (Fin.castAdd m j)
  let y : Fin m → ℝ := fun j ↦ z (Fin.natAdd k j)
  have hz_eq : z = Fin.append t y := by
    ext idx
    refine Fin.addCases (fun j ↦ by simp [t]) (fun j ↦ by simp [y]) idx
  have hu_mem : Fin.append (A.mulVec t + b) y ∈ S.carrier := by
    rw [mem_carrier_iff] at hz ⊢
    rw [hz_eq] at hz
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [← eval_bind₁_pullbackAffine A b t y p]
      exact hz.1 _ (Finset.mem_image_of_mem _ hp)
    · rw [← eval_bind₁_pullbackAffine A b t y p]
      exact hz.2 _ (Finset.mem_image_of_mem _ hp)
  refine ⟨Fin.append (A.mulVec t + b) y, hu_mem, ?_⟩
  rw [hz_eq]
  ext idx
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
  · simp only [g, Fin.append_left]
    have hsub : (fun i : Fin r ↦ (A.mulVec t + b) i) - b = A.mulVec t := by ext i; simp
    change (B.mulVec ((fun i : Fin r ↦ (A.mulVec t + b) i) - b)) j = t j
    rw [hsub, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  · simp [g]

/-- Compact graph lift `{(u, t) ∈ Ŝ × ℝ | t = f(π(u))}` for Theorem 2 (`thmsemialgopt`,
`main.tex:145–148`). Places `t` in the last coordinate `Fin.last (r + m)`. -/
noncomputable def compactGraphLift {r m : ℕ} (S : BasicClosedSemialgSet (r + m))
    (f : MvPolynomial (Fin r) ℝ) : BasicClosedSemialgSet (r + m + 1) := by
  classical
  let embS : MvPolynomial (Fin (r + m)) ℝ → MvPolynomial (Fin (r + m + 1)) ℝ :=
    MvPolynomial.rename Fin.castSucc
  let embF : MvPolynomial (Fin r) ℝ → MvPolynomial (Fin (r + m + 1)) ℝ :=
    MvPolynomial.rename (fun i ↦ (Fin.castAdd m i).castSucc)
  let graphEq : MvPolynomial (Fin (r + m + 1)) ℝ :=
    MvPolynomial.X (Fin.last (r + m)) - embF f
  exact ⟨insert graphEq (S.eqs.image embS), S.ineqs.image embS⟩

/-- Specification of `compactGraphLift` (mathematical core of Theorem 2, `main.tex:138–149`):
adding one variable and one equation preserves compactness, increases `numConstraints` by at most
`1`, keeps `maxDegree ≤ max S.maxDegree (max 1 f.totalDegree)`, and whenever `S.carrier` is
nonempty, `f` attains its exact minimum on `S.projCarrier` together with a lifted minimizer in
`S.carrier`. -/
theorem compactGraphLift_spec {r m : ℕ} {S : BasicClosedSemialgSet (r + m)}
    (hcomp : IsCompact S.carrier) (f : MvPolynomial (Fin r) ℝ) :
    let G := S.compactGraphLift f
    IsCompact G.carrier ∧
      G.numConstraints ≤ S.numConstraints + 1 ∧
      G.maxDegree ≤ max S.maxDegree (max 1 f.totalDegree) ∧
      (∀ u : Fin (r + m) → ℝ, ∀ t : ℝ,
        Fin.snoc u t ∈ G.carrier ↔
          u ∈ S.carrier ∧ t = MvPolynomial.eval (fun i : Fin r ↦ u (Fin.castAdd m i)) f) ∧
      (S.projCarrier.Nonempty →
        ∃ qMin ∈ S.projCarrier, ∃ yMin : Fin m → ℝ,
          Fin.append qMin yMin ∈ S.carrier ∧
          ∀ q ∈ S.projCarrier, MvPolynomial.eval qMin f ≤ MvPolynomial.eval q f) := by
  classical
  intro G
  have hmem_snoc : ∀ (u : Fin (r + m) → ℝ) (t : ℝ),
      Fin.snoc u t ∈ G.carrier ↔
        u ∈ S.carrier ∧ t = MvPolynomial.eval (fun i : Fin r ↦ u (Fin.castAdd m i)) f := by
    intro u t
    simp only [G, compactGraphLift, mem_carrier_iff, Finset.mem_insert, Finset.mem_image,
      forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      map_sub, MvPolynomial.eval_X, Fin.snoc_last, MvPolynomial.eval_rename, sub_eq_zero]
    have hcomp1 : Fin.snoc u t ∘ Fin.castSucc = u := by ext i; simp
    have hcomp2 : Fin.snoc u t ∘ (fun i : Fin r ↦ (Fin.castAdd m i).castSucc) =
        fun i ↦ u (Fin.castAdd m i) := by ext i; simp
    rw [hcomp1, hcomp2]
    tauto
  have hG_comp : IsCompact G.carrier := by
    let φ : (Fin (r + m) → ℝ) → (Fin (r + m + 1) → ℝ) := fun u ↦
      Fin.snoc u (MvPolynomial.eval (fun i : Fin r ↦ u (Fin.castAdd m i)) f)
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun idx ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) idx
      · simp only [φ, Fin.snoc_last]
        exact (continuous_mvPolynomial_eval f).comp (continuous_pi fun i ↦ continuous_apply _)
      · simp only [φ, Fin.snoc_castSucc]
        exact continuous_apply i
    have hEq : G.carrier = φ '' S.carrier := by
      ext z
      have hz : z = Fin.snoc (fun i : Fin (r + m) ↦ z i.castSucc) (z (Fin.last (r + m))) := by
        ext idx; refine Fin.lastCases (by simp) (fun i ↦ by simp) idx
      constructor
      · intro hzm
        rw [hz] at hzm
        obtain ⟨hu, ht⟩ := (hmem_snoc _ _).mp hzm
        refine ⟨fun i ↦ z i.castSucc, hu, ?_⟩
        dsimp only [φ]
        rw [← ht, ← hz]
      · rintro ⟨u, hu, rfl⟩
        exact (hmem_snoc u _).mpr ⟨hu, rfl⟩
    rw [hEq]
    exact hcomp.image hφ_cont
  have hcard : G.numConstraints ≤ S.numConstraints + 1 := by
    simp only [G, compactGraphLift, numConstraints]
    have h1 := Finset.card_insert_le
      (MvPolynomial.X (Fin.last (r + m)) -
        MvPolynomial.rename (fun i : Fin r ↦ (Fin.castAdd m i).castSucc) f)
      (S.eqs.image (MvPolynomial.rename Fin.castSucc))
    have h2 : (S.eqs.image (MvPolynomial.rename Fin.castSucc)).card ≤ S.eqs.card :=
      Finset.card_image_le
    have h3 : (S.ineqs.image (MvPolynomial.rename Fin.castSucc)).card ≤ S.ineqs.card :=
      Finset.card_image_le
    omega
  have hdeg : G.maxDegree ≤ max S.maxDegree (max 1 f.totalDegree) := by
    simp only [G, compactGraphLift, maxDegree, Finset.sup_insert]
    have hren : ∀ {a b : ℕ} (g : Fin a → Fin b) (p : MvPolynomial (Fin a) ℝ),
        (MvPolynomial.rename g p).totalDegree ≤ p.totalDegree := fun g p ↦
      MvPolynomial.totalDegree_rename_le g p
    have hgeq : (MvPolynomial.X (Fin.last (r + m)) -
        MvPolynomial.rename (fun i : Fin r ↦ (Fin.castAdd m i).castSucc) f).totalDegree ≤
        max 1 f.totalDegree :=
      (totalDegree_sub_le _ _).trans (max_le_max (by simp) (hren _ f))
    have heqs : (S.eqs.image (MvPolynomial.rename Fin.castSucc)).sup MvPolynomial.totalDegree ≤
        S.eqs.sup MvPolynomial.totalDegree := by
      refine Finset.sup_le fun q hq ↦ ?_
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact (hren _ p).trans (Finset.le_sup (f := MvPolynomial.totalDegree) hp)
    have hineqs : (S.ineqs.image (MvPolynomial.rename Fin.castSucc)).sup MvPolynomial.totalDegree ≤
        S.ineqs.sup MvPolynomial.totalDegree := by
      refine Finset.sup_le fun q hq ↦ ?_
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact (hren _ p).trans (Finset.le_sup (f := MvPolynomial.totalDegree) hp)
    omega
  refine ⟨hG_comp, hcard, hdeg, hmem_snoc, fun ⟨q₀, y₀, hy₀⟩ ↦ ?_⟩
  have hcont : ContinuousOn (fun u : Fin (r + m) → ℝ ↦
      MvPolynomial.eval (fun i : Fin r ↦ u (Fin.castAdd m i)) f) S.carrier :=
    ((continuous_mvPolynomial_eval f).comp (continuous_pi fun i ↦ continuous_apply _)).continuousOn
  obtain ⟨uMin, huMin, hmin⟩ := hcomp.exists_isMinOn ⟨Fin.append q₀ y₀, hy₀⟩ hcont
  let qMin : Fin r → ℝ := fun i ↦ uMin (Fin.castAdd m i)
  let yMin : Fin m → ℝ := fun j ↦ uMin (Fin.natAdd r j)
  have huEq : Fin.append qMin yMin = uMin := by
    ext idx; refine Fin.addCases (fun i ↦ by simp [qMin]) (fun j ↦ by simp [yMin]) idx
  refine ⟨qMin, ⟨yMin, huEq.symm ▸ huMin⟩, yMin, huEq.symm ▸ huMin, fun q ⟨y, hy⟩ ↦ ?_⟩
  have h1 := hmin hy
  simpa [qMin] using h1

end BasicClosedSemialgSet

end Papers.arxiv_2608_00795
