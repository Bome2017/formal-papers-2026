module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08215.SymplecticMonoid
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Symplectic Quotient Monoid and Group $\mathrm{Sp}_{[n_1,\dots,n_k]}$

This module formalizes the finite quotient monoid `SQuot d` ($\mathcal{S}_{[d_1,\dots,d_k]} /
{\equiv}$) and the finite symplectic group `Sp d` ($\mathrm{Sp}_{[d_1,\dots,d_k]}$) together with
its `Group` and `Finite` instances, matrix constructor `Sp.mkOfSMat`, and representative
eliminator `Sp.exists_rep`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».SQuot`: quotient monoid $\mathcal{S}_{[d_1,\dots,d_k]} / {\equiv}$
  with `Monoid`, `Finite`, and `SQuot.adjoint`.
* `Papers.«arxiv-2606.08215».Sp`: finite symplectic group $\mathrm{Sp}_{[d_1,\dots,d_k]}$ with
  `Group` and `Finite` instances.
* `Papers.«arxiv-2606.08215».Sp.mkOfSMat`, `Papers.«arxiv-2606.08215».Sp.exists_rep`:
  constructor and representative eliminator for elements of $\mathrm{Sp}_{[d_1,\dots,d_k]}$.

## Source correspondence

* `arXiv:2606.08215v1`, Section 2, Definition 2.3 (`\label{def_11}`, equation `\label{group}`):
  $\mathcal{S}_{[n_1,\dots,n_k]} / {\equiv}$ and $\mathrm{Sp}_{[n_1,\dots,n_k]}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08215

/-- Quotient monoid $\mathcal{S}_{[d_1,\dots,d_k]} / {\equiv}$. -/
abbrev SQuot {k : ℕ} (d : Fin k → ℕ) : Type :=
  Quotient (SMat.setoid d)

/-- Canonical quotient projection
$\mathcal{S}_{[d_1,\dots,d_k]} \to \mathcal{S}_{[d_1,\dots,d_k]} / {\equiv}$. -/
@[expose] def SQuot.mk {k : ℕ} (d : Fin k → ℕ) (A : SMat d) : SQuot d :=
  Quotient.mk (SMat.setoid d) A

/-- Equality of equivalence classes in `SQuot d` iff `SMat.Congruent`. -/
@[simp]
theorem SQuot.mk_eq_iff {k : ℕ} {d : Fin k → ℕ} (A B : SMat d) :
    SQuot.mk d A = SQuot.mk d B ↔ A.Congruent B :=
  Quotient.eq (r := SMat.setoid d)

/-- Quotient soundness wrapper for `SMat.Congruent`. -/
theorem SQuot.sound {k : ℕ} {d : Fin k → ℕ} {A B : SMat d} (h : A.Congruent B) :
    SQuot.mk d A = SQuot.mk d B :=
  Quotient.sound (s := SMat.setoid d) h

/-- Surjectivity of `SQuot.mk d`. -/
theorem SQuot.exists_rep {k : ℕ} {d : Fin k → ℕ} (x : SQuot d) :
    ∃ A : SMat d, SQuot.mk d A = x :=
  Quotient.exists_rep x

/-- Identity element of `SQuot d`. -/
instance {k : ℕ} {d : Fin k → ℕ} : One (SQuot d) where
  one := SQuot.mk d 1

/-- Multiplication on `SQuot d` descended from `SMat d`. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : Mul (SQuot d) where
  mul := Quotient.lift₂ (fun A B ↦ SQuot.mk d (A * B)) fun _ _ _ _ h1 h2 ↦
    SQuot.sound (SMat.mul_congruent h1 h2)

/-- Projection of `1 : SMat d` is `1 : SQuot d`. -/
@[simp]
theorem SQuot.mk_one {k : ℕ} (d : Fin k → ℕ) : SQuot.mk d 1 = 1 := by rfl

/-- `SQuot.mk d` preserves multiplication. -/
@[simp]
theorem SQuot.mk_mul {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d) :
    SQuot.mk d A * SQuot.mk d B = SQuot.mk d (A * B) := by rfl

/-- Monoid structure on the quotient $\mathcal{S}_{[d_1,\dots,d_k]} / {\equiv}$. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : Monoid (SQuot d) where
  mul_assoc := Quotient.ind fun A ↦ Quotient.ind₂ fun B C ↦ by
    change SQuot.mk d A * SQuot.mk d B * SQuot.mk d C = SQuot.mk d A * (SQuot.mk d B * SQuot.mk d C)
    simp only [SQuot.mk_mul, mul_assoc]
  one_mul := Quotient.ind fun A ↦ by
    change 1 * SQuot.mk d A = SQuot.mk d A
    rw [← SQuot.mk_one, SQuot.mk_mul, one_mul]
  mul_one := Quotient.ind fun A ↦ by
    change SQuot.mk d A * 1 = SQuot.mk d A
    rw [← SQuot.mk_one, SQuot.mk_mul, mul_one]

/-- Induced adjoint on the quotient monoid $\mathcal{S}_{[d_1,\dots,d_k]} / {\equiv}$. -/
def SQuot.adjoint {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : SQuot d → SQuot d :=
  Quotient.lift (fun A ↦ SQuot.mk d A.adjoint) fun _ _ h ↦
    SQuot.sound (SMat.adjoint_congruent h)

/-- `SQuot.adjoint` lifts `SMat.adjoint`. -/
@[simp]
theorem SQuot.adjoint_mk {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A : SMat d) :
    (SQuot.mk d A).adjoint = SQuot.mk d A.adjoint := by rfl

/-- `SQuot.adjoint` fixes `1`. -/
@[simp]
theorem SQuot.adjoint_one {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] :
    (1 : SQuot d).adjoint = 1 := by
  rw [← SQuot.mk_one, SQuot.adjoint_mk, SMat.adjoint_one]

/-- `SQuot.adjoint` is involutive. -/
@[simp]
theorem SQuot.adjoint_adjoint {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (x : SQuot d) :
    x.adjoint.adjoint = x :=
  Quotient.inductionOn x fun A ↦ by
    change (SQuot.mk d A).adjoint.adjoint = SQuot.mk d A
    simp only [SQuot.adjoint_mk, SMat.adjoint_adjoint]

/-- `SQuot.adjoint` reverses multiplication. -/
theorem SQuot.adjoint_mul {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (x y : SQuot d) :
    (x * y).adjoint = y.adjoint * x.adjoint :=
  Quotient.inductionOn₂ x y fun A B ↦ by
    change (SQuot.mk d A * SQuot.mk d B).adjoint = (SQuot.mk d B).adjoint * (SQuot.mk d A).adjoint
    simp only [SQuot.mk_mul, SQuot.adjoint_mk, SMat.adjoint_mul]

/-- Finiteness of the quotient monoid $\mathcal{S}_{[d_1,\dots,d_k]} / {\equiv}$. -/
theorem SQuot.finite {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] : Finite (SQuot d) := by
  let g (i j : Fin k) : ℕ := Nat.gcd (d i) (d j)
  have hg : ∀ i j, 0 < g i j := fun i _ ↦ Nat.gcd_pos_of_pos_left _ (NeZero.pos (d i))
  let rep : ((i j : Fin k) → Fin 2 → Fin 2 → Fin (g i j)) → SQuot d :=
    fun f ↦ SQuot.mk d ⟨fun i j ↦ Matrix.of fun α β ↦ ((f i j α β : ℕ) : ℤ)⟩
  refine Finite.of_surjective rep (Quotient.ind fun A ↦ ?_)
  refine ⟨fun i j α β ↦ ⟨(A.blk i j α β % (g i j : ℤ)).toNat, ?_⟩, ?_⟩
  · have hnn : 0 ≤ A.blk i j α β % (g i j : ℤ) :=
      Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (hg i j).ne')
    have hlt : A.blk i j α β % (g i j : ℤ) < (g i j : ℤ) :=
      Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (hg i j))
    omega
  · apply SQuot.sound
    rw [SMat.congruent_iff_gcd]
    intro i j α β
    have hnn : 0 ≤ A.blk i j α β % (g i j : ℤ) :=
      Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (hg i j).ne')
    simp only [Matrix.of_apply, Int.toNat_of_nonneg hnn]
    have hdiv := Int.mul_ediv_add_emod (A.blk i j α β) (g i j : ℤ)
    refine ⟨-(A.blk i j α β / (g i j : ℤ)), ?_⟩
    calc
      A.blk i j α β % (g i j : ℤ) - A.blk i j α β
          = A.blk i j α β % (g i j : ℤ) -
              ((g i j : ℤ) * (A.blk i j α β / (g i j : ℤ)) + A.blk i j α β % (g i j : ℤ)) := by
        rw [hdiv]
      _ = (g i j : ℤ) * -(A.blk i j α β / (g i j : ℤ)) := by
        rw [add_comm, sub_add_cancel_left, mul_neg]

/-- `Finite` instance on `SQuot d` when all $d_i$ are nonzero. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : Finite (SQuot d) :=
  SQuot.finite d

/-- In the finite monoid `SQuot d`, every left inverse is also a right inverse. -/
theorem SQuot.mul_eq_one_comm {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    {x y : SQuot d} (h : y * x = 1) : x * y = 1 := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ x ^ n)
  have hpow : ∀ n : ℕ, y ^ n * x ^ n = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          y ^ (n + 1) * x ^ (n + 1) = (y ^ n * y) * (x * x ^ n) := by rw [pow_succ, pow_succ']
          _ = y ^ n * (y * x) * x ^ n := by simp only [mul_assoc]
          _ = y ^ n * x ^ n := by rw [h, mul_one]
          _ = 1 := ih
  have hstep : ∀ {p q : ℕ}, p < q → x ^ p = x ^ q → x * y = 1 := by
    intro p q hlt hpq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 : x * x ^ m = 1 := by
      calc
        x * x ^ m = x ^ (m + 1) := (pow_succ' x m).symm
        _ = 1 * x ^ (m + 1) := (one_mul _).symm
        _ = (y ^ p * x ^ p) * x ^ (m + 1) := by rw [hpow p]
        _ = y ^ p * (x ^ p * x ^ (m + 1)) := by rw [mul_assoc]
        _ = y ^ p * x ^ (p + (m + 1)) := by rw [← pow_add]
        _ = y ^ p * x ^ (p + m + 1) := by rw [Nat.add_assoc]
        _ = y ^ p * x ^ p := by rw [← hpq]
        _ = 1 := hpow p
    have hy : y = x ^ m := by
      calc
        y = y * (x * x ^ m) := by rw [h1, mul_one]
        _ = (y * x) * x ^ m := by rw [mul_assoc]
        _ = x ^ m := by rw [h, one_mul]
    rwa [hy]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hstep hlt heq
  · exact absurd rfl hab
  · exact hstep hgt heq.symm

/-- Multipartite symplectic group $\mathrm{Sp}_{[d_1,\dots,d_k]}$ consisting of equivalence
classes $[\mathbb{H}] \in \mathcal{S}_{[d_1,\dots,d_k]} / {\equiv}$ satisfying
$\mathbb{H}^* \mathbb{J} \mathbb{H} \equiv \mathbb{J}$. -/
@[ext]
structure Sp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] : Type where
  /-- Underlying equivalence class in $\mathcal{S}_{[d_1,\dots,d_k]} / {\equiv}$. -/
  val : SQuot d
  /-- Symplectic relation $\mathbb{H}^* \mathbb{J} \mathbb{H} \equiv \mathbb{J}$. -/
  property : val.adjoint * SQuot.mk d (SMat.J d) * val = SQuot.mk d (SMat.J d)

/-- Identity element of $\mathrm{Sp}_{[d_1,\dots,d_k]}$. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : One (Sp d) where
  one := ⟨1, by rw [SQuot.adjoint_one, one_mul, mul_one]⟩

/-- Multiplication on $\mathrm{Sp}_{[d_1,\dots,d_k]}$. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : Mul (Sp d) where
  mul x y := ⟨x.val * y.val, by
    calc
      (x.val * y.val).adjoint * SQuot.mk d (SMat.J d) * (x.val * y.val)
        = y.val.adjoint * (x.val.adjoint * SQuot.mk d (SMat.J d) * x.val) * y.val := by
            rw [SQuot.adjoint_mul]; simp only [mul_assoc]
      _ = SQuot.mk d (SMat.J d) := by rw [x.property, y.property]⟩

/-- Symplectic inverse $[\mathbb{H}]^{-1} = [-\mathbb{J} \mathbb{H}^* \mathbb{J}]$ on
$\mathrm{Sp}_{[d_1,\dots,d_k]}$. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : Inv (Sp d) where
  inv x := ⟨SQuot.mk d (-SMat.J d) * x.val.adjoint * SQuot.mk d (SMat.J d), by
    let J := SQuot.mk d (SMat.J d)
    let nJ := SQuot.mk d (-SMat.J d)
    let v : SQuot d := nJ * x.val.adjoint * J
    have hnJJ : nJ * J = 1 := by
      simp only [nJ, J, SQuot.mk_mul, SMat.neg_J_mul_J, SQuot.mk_one]
    have hvx : v * x.val = 1 := by
      calc
        nJ * x.val.adjoint * J * x.val = nJ * (x.val.adjoint * J * x.val) := by
          simp only [mul_assoc]
        _ = nJ * J := by rw [x.property]
        _ = 1 := hnJJ
    have hxv : x.val * v = 1 := SQuot.mul_eq_one_comm hvx
    have hadj : v.adjoint * x.val.adjoint = 1 := by
      rw [← SQuot.adjoint_mul, hxv, SQuot.adjoint_one]
    calc
      v.adjoint * J * v = v.adjoint * (x.val.adjoint * J * x.val) * v := by rw [x.property]
      _ = (v.adjoint * x.val.adjoint) * J * (x.val * v) := by simp only [mul_assoc]
      _ = J := by rw [hadj, hxv, one_mul, mul_one]⟩

/-- Underlying class of `1 : Sp d`. -/
@[simp]
theorem Sp.one_val {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : (1 : Sp d).val = 1 := by rfl

/-- Underlying class of a product in `Sp d`. -/
@[simp]
theorem Sp.mul_val {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (x y : Sp d) :
    (x * y).val = x.val * y.val := by rfl

/-- Explicit formula for the underlying class of `x⁻¹` in `Sp d`. -/
theorem Sp.inv_val {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (x : Sp d) :
    x⁻¹.val = SQuot.mk d (-SMat.J d) * x.val.adjoint * SQuot.mk d (SMat.J d) := by rfl

/-- Group structure on $\mathrm{Sp}_{[d_1,\dots,d_k]}$. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : Group (Sp d) where
  mul_assoc a b c := Sp.ext (mul_assoc a.val b.val c.val)
  one_mul a := Sp.ext (one_mul a.val)
  mul_one a := Sp.ext (mul_one a.val)
  inv_mul_cancel a := Sp.ext (by
    rw [Sp.mul_val, Sp.inv_val, Sp.one_val]
    calc
      SQuot.mk d (-SMat.J d) * a.val.adjoint * SQuot.mk d (SMat.J d) * a.val
        = SQuot.mk d (-SMat.J d) * (a.val.adjoint * SQuot.mk d (SMat.J d) * a.val) := by
          simp only [mul_assoc]
      _ = SQuot.mk d (-SMat.J d) * SQuot.mk d (SMat.J d) := by rw [a.property]
      _ = 1 := by simp only [SQuot.mk_mul, SMat.neg_J_mul_J, SQuot.mk_one])

/-- Finiteness of $\mathrm{Sp}_{[d_1,\dots,d_k]}$. -/
instance {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] : Finite (Sp d) :=
  Finite.of_injective Sp.val fun _ _ ↦ Sp.ext

/-- The identity matrix in `SMat d` satisfies the symplectic congruence. -/
theorem SMat.one_symp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    ((1 : SMat d).adjoint * SMat.J d * 1).Congruent (SMat.J d) := by
  rw [SMat.adjoint_one, one_mul, mul_one]
  exact SMat.congruent_refl _

/-- Products of symplectic block matrices in `SMat d` satisfy the symplectic congruence. -/
theorem SMat.mul_symp {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] {A B : SMat d}
    (hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d))
    (hB : (B.adjoint * SMat.J d * B).Congruent (SMat.J d)) :
    ((A * B).adjoint * SMat.J d * (A * B)).Congruent (SMat.J d) := by
  rw [SMat.adjoint_mul]
  have h1 : (B.adjoint * A.adjoint * SMat.J d * (A * B)) =
      B.adjoint * (A.adjoint * SMat.J d * A) * B := by simp only [mul_assoc]
  rw [h1]
  exact SMat.congruent_trans
    (SMat.mul_congruent (SMat.mul_congruent (SMat.congruent_refl _) hA) (SMat.congruent_refl _))
    hB

/-- Construct an element of $\mathrm{Sp}_{[d_1,\dots,d_k]}$ from a representative block matrix
`A : SMat d` satisfying `(A.adjoint * SMat.J d * A).Congruent (SMat.J d)`. -/
def Sp.mkOfSMat {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A : SMat d)
    (hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d)) : Sp d :=
  ⟨SQuot.mk d A, by
    simp only [SQuot.adjoint_mk, SQuot.mk_mul]
    exact SQuot.sound hA⟩

/-- Underlying quotient class of `Sp.mkOfSMat A hA`. -/
@[simp]
theorem Sp.mkOfSMat_val {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A : SMat d)
    (hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d)) :
    (Sp.mkOfSMat A hA).val = SQuot.mk d A := by rfl

/-- `Sp.mkOfSMat` applied to `1` yields `1 : Sp d`. -/
@[simp]
theorem Sp.mkOfSMat_one {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (h1 : ((1 : SMat d).adjoint * SMat.J d * 1).Congruent (SMat.J d)) :
    Sp.mkOfSMat 1 h1 = 1 := by
  apply Sp.ext
  rw [Sp.mkOfSMat_val, Sp.one_val, SQuot.mk_one]

/-- Multiplication of `Sp.mkOfSMat` elements corresponds to multiplication in `SMat d`. -/
@[simp]
theorem Sp.mkOfSMat_mul {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d)
    (hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d))
    (hB : (B.adjoint * SMat.J d * B).Congruent (SMat.J d)) :
    Sp.mkOfSMat A hA * Sp.mkOfSMat B hB = Sp.mkOfSMat (A * B) (SMat.mul_symp hA hB) := by
  apply Sp.ext
  rw [Sp.mul_val, Sp.mkOfSMat_val, Sp.mkOfSMat_val, Sp.mkOfSMat_val, SQuot.mk_mul]

/-- Two `Sp.mkOfSMat` elements are equal iff their representing matrices are congruent. -/
@[simp]
theorem Sp.mkOfSMat_eq_iff {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (A B : SMat d)
    (hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d))
    (hB : (B.adjoint * SMat.J d * B).Congruent (SMat.J d)) :
    Sp.mkOfSMat A hA = Sp.mkOfSMat B hB ↔ A.Congruent B := by
  rw [Sp.ext_iff, Sp.mkOfSMat_val, Sp.mkOfSMat_val, SQuot.mk_eq_iff]

/-- Every element of $\mathrm{Sp}_{[d_1,\dots,d_k]}$ is represented via `Sp.mkOfSMat` by a
symplectic block matrix in $\mathcal{S}_{[d_1,\dots,d_k]}$. -/
theorem Sp.exists_rep {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)] (x : Sp d) :
    ∃ (A : SMat d) (hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d)),
      x = Sp.mkOfSMat A hA := by
  rcases x with ⟨q, hq⟩
  obtain ⟨A, rfl⟩ := SQuot.exists_rep q
  have hA : (A.adjoint * SMat.J d * A).Congruent (SMat.J d) := by
    rw [← SQuot.mk_eq_iff]
    simpa only [SQuot.adjoint_mk, SQuot.mk_mul] using hq
  exact ⟨A, hA, by apply Sp.ext; rfl⟩

end Papers.arxiv_2606_08215
