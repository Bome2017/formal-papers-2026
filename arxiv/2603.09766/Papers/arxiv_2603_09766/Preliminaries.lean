module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithat Konuralp Demir, "Foundations and
   Classification of Invariant Subalgebras of Grassmann Algebra", arXiv:2603.09766,
   https://arxiv.org/abs/2603.09766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Preliminaries and Parity Grading of the Exterior Algebra

Foundational algebraic predicates and grading structures for the exterior algebra
`ExteriorAlgebra R M`:

* alternating versus anti-commutative bilinear maps in characteristic `≠ 2` and `= 2`;
* `G`-graded algebras over a multiplicative group `G`, nonnegatively `ℤ`-graded algebras
  (`A_ i = ⊥` for `i < 0`), and connected graded algebras (`A_ 0 = 1`), bridged from
  `ℕ`-gradings via `TauCeti.Graded.extendByZero` and specialized to
  `TauCeti.ExteriorAlgebra.integerGrading`;
* the even subalgebra `exteriorEven R M` and odd submodule `exteriorOdd R M`, identified with
  `CliffordAlgebra.evenOdd (0 : QuadraticForm R M)` to obtain the `ℤ/2ℤ`-grading
  `ExteriorAlgebra R M = A_even ⊕ A_odd`;
* multiplicative extension of scalar dilations on `M` to homogeneous gradings on `ExteriorAlgebra`.

## Main declarations

* `Papers.«arxiv-2603.09766».IsAlternatingBilin`: alternating property `f v v = 0` for a bilinear
  map.
* `Papers.«arxiv-2603.09766».IsAntiCommBilin`: anti-commutativity `f u v = -f v u` for a bilinear
  map.
* `Papers.«arxiv-2603.09766».isAlternatingBilin_iff_isAntiCommBilin`: equivalence in characteristic
  `≠ 2`.
* `Papers.«arxiv-2603.09766».IsGroupGraded`: `G`-graded `R`-algebra (`A = ⨁_{g ∈ G} A_g` and
  `A_g * A_h ≤ A_{gh}`).
* `Papers.«arxiv-2603.09766».IsNonnegZGraded`: `ℤ`-graded algebra with `A_i = ⊥` for `i < 0`.
* `Papers.«arxiv-2603.09766».IsConnectedGraded`: connected graded algebra (`IsNonnegZGraded` with
  `A_0 = 1`).
* `Papers.«arxiv-2603.09766».isConnectedGraded_extendByZero`: connected `ℤ`-grading induced from an
  `ℕ`-graded algebra with `B_0 = 1` via `TauCeti.Graded.extendByZero`.
* `Papers.«arxiv-2603.09766».exteriorGrade`: the `k`-th exterior power submodule `⋀[R]^k M`.
* `Papers.«arxiv-2603.09766».exteriorAlgebra_isConnectedGraded`: connected `ℤ`-grading of
  `ExteriorAlgebra R M` via `TauCeti.ExteriorAlgebra.integerGrading`.
* `Papers.«arxiv-2603.09766».exteriorEven`: the subalgebra of even-grade multivectors.
* `Papers.«arxiv-2603.09766».exteriorOdd`: the submodule of odd-grade multivectors.
* `Papers.«arxiv-2603.09766».exteriorEven_isCompl_exteriorOdd`: direct-sum decomposition
  `A = A_even ⊕ A_odd` derived from `CliffordAlgebra.evenOdd_isCompl`.

## Source correspondence

Formalizes Section 1 (`sec1_introduction.tex`, `rmk:altanti`, `grading`) and Section 2.1
(`sec2_exteriorAlgebra.tex`, `A_{even}`, `A_{odd}`, and gradings) of `arXiv:2603.09766v1`.

In `sec2_exteriorAlgebra.tex:22`, the sum defining `A_{odd}` starts at `i = 1` (`A_{2i+1}`), which
omits `A_1 = V` and invalidates `A = A_{even} ⊕ A_{odd}` (`sec2_exteriorAlgebra.tex:29`) whenever
`dim(V) ≥ 1`. Here `exteriorOdd` sums `exteriorGrade R M (2 * i + 1)` over all `i : ℕ` (`i ≥ 0`).
-/

public section

namespace Papers.arxiv_2603_09766

open scoped DirectSum

section BilinearParity

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A bilinear map `f : V →ₗ[R] V →ₗ[R] W` is alternating if `f v v = 0` for all `v : V`. -/
def IsAlternatingBilin (f : V →ₗ[R] V →ₗ[R] W) : Prop :=
  ∀ v : V, f v v = 0

/-- A bilinear map `f : V →ₗ[R] V →ₗ[R] W` is anti-commutative if `f u v = -f v u` for all
`u, v : V`. -/
def IsAntiCommBilin (f : V →ₗ[R] V →ₗ[R] W) : Prop :=
  ∀ u v : V, f u v = -f v u

@[simp]
theorem isAlternatingBilin_iff (f : V →ₗ[R] V →ₗ[R] W) :
    IsAlternatingBilin f ↔ ∀ v : V, f v v = 0 :=
  Iff.rfl

@[simp]
theorem isAntiCommBilin_iff (f : V →ₗ[R] V →ₗ[R] W) :
    IsAntiCommBilin f ↔ ∀ u v : V, f u v = -f v u :=
  Iff.rfl

/-- Any alternating bilinear map is anti-commutative over an arbitrary ring. -/
theorem isAntiCommBilin_of_isAlternatingBilin {f : V →ₗ[R] V →ₗ[R] W}
    (hf : IsAlternatingBilin f) : IsAntiCommBilin f := by
  intro u v
  have h := hf (u + v)
  simp only [map_add, LinearMap.add_apply, hf u, hf v, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

end BilinearParity

section BilinearFieldParity

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Over a field `K` with `NeZero (2 : K)`, any anti-commutative bilinear map is alternating. -/
theorem isAlternatingBilin_of_isAntiCommBilin [NeZero (2 : K)]
    {f : V →ₗ[K] V →ₗ[K] W} (hf : IsAntiCommBilin f) : IsAlternatingBilin f := by
  intro v
  have h := hf v v
  have h2 : (2 : K) • f v v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))

/-- Over a field `K` with `NeZero (2 : K)`, alternating and anti-commutative bilinear maps
coincide. -/
theorem isAlternatingBilin_iff_isAntiCommBilin [NeZero (2 : K)]
    (f : V →ₗ[K] V →ₗ[K] W) : IsAlternatingBilin f ↔ IsAntiCommBilin f :=
  ⟨isAntiCommBilin_of_isAlternatingBilin, isAlternatingBilin_of_isAntiCommBilin⟩

/-- In characteristic `2`, anti-commutativity of a bilinear map is equivalent to commutativity. -/
theorem char_two_isAntiCommBilin_iff_comm [CharP K 2]
    (f : V →ₗ[K] V →ₗ[K] W) : IsAntiCommBilin f ↔ ∀ u v : V, f u v = f v u := by
  refine ⟨fun hf u v => ?_, fun hf u v => ?_⟩
  · rw [hf u v]
    have h2 : (2 : K) • f v u = 0 := by
      rw [← Nat.cast_two, CharP.cast_eq_zero K 2, zero_smul]
    rw [two_smul] at h2
    exact neg_eq_of_add_eq_zero_left h2
  · rw [hf u v]
    have h2 : (2 : K) • f v u = 0 := by
      rw [← Nat.cast_two, CharP.cast_eq_zero K 2, zero_smul]
    rw [two_smul] at h2
    exact (neg_eq_of_add_eq_zero_left h2).symm

end BilinearFieldParity

section BilinearCharTwoExample

/-- Over `ZMod 2`, standard multiplication is bilinear and anti-commutative without being
alternating (`1 * 1 = 1 ≠ 0`). -/
theorem char_two_antiComm_not_alternating :
    ∃ f : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2,
      IsAntiCommBilin f ∧ ¬IsAlternatingBilin f := by
  refine ⟨LinearMap.mul (ZMod 2) (ZMod 2), ?_, ?_⟩
  · intro u v
    revert u v
    decide
  · intro h
    have h1 := h 1
    simp at h1

end BilinearCharTwoExample

section GradedAlgebras

/-- A `G`-graded `R`-algebra (`G` a multiplicative group): `A` decomposes as an internal direct
sum `⨁ i : G, A_ i` and multiplication satisfies `A_ g * A_ h ≤ A_ (g * h)` for all `g, h : G`. -/
def IsGroupGraded {G R A : Type*} [Group G] [DecidableEq G]
    [CommSemiring R] [Semiring A] [Algebra R A] (A_ : G → Submodule R A) : Prop :=
  DirectSum.IsInternal A_ ∧ ∀ g h : G, A_ g * A_ h ≤ A_ (g * h)

theorem isGroupGraded_iff {G R A : Type*} [Group G] [DecidableEq G]
    [CommSemiring R] [Semiring A] [Algebra R A] (A_ : G → Submodule R A) :
    IsGroupGraded A_ ↔ DirectSum.IsInternal A_ ∧ ∀ g h : G, A_ g * A_ h ≤ A_ (g * h) :=
  Iff.rfl

private theorem isInternal_additive_iff {G R A : Type*} [DecidableEq G]
    [CommSemiring R] [Semiring A] [Algebra R A] (A_ : G → Submodule R A) :
    DirectSum.IsInternal (fun a : Additive G => A_ (Additive.toMul a)) ↔
      DirectSum.IsInternal A_ := by
  let e : (⨁ i : G, A_ i) ≃ₗ[R] ⨁ a : Additive G, A_ (Additive.toMul a) :=
    DirectSum.lequivCongrLeft R (Additive.ofMul : G ≃ Additive G)
  have hcomp_hom :
      DirectSum.coeAddMonoidHom A_ =
        (DirectSum.coeAddMonoidHom (fun a : Additive G => A_ (Additive.toMul a))).comp
          e.toAddEquiv.toAddMonoidHom := by
    ext g y
    change (DirectSum.coeAddMonoidHom A_) (DirectSum.of (fun i : G => ↥(A_ i)) g y) =
      DirectSum.coeAddMonoidHom (fun a : Additive G => A_ (Additive.toMul a))
        (e (DirectSum.lof R G (fun i : G => ↥(A_ i)) g y))
    have hl : e (DirectSum.lof R G (fun i : G => ↥(A_ i)) g y) =
        DirectSum.of (fun a : Additive G => ↥(A_ (Additive.toMul a))) (Additive.ofMul g) y := by
      rw [DirectSum.lequivCongrLeft_lof (R := R) (M := fun i => ↥(A_ i))
        (e := (Additive.ofMul : G ≃ Additive G)) (i := g) (k := Additive.ofMul g) rfl y y rfl,
        DirectSum.lof_eq_of R]
      rfl
    rw [DirectSum.coeAddMonoidHom_of, hl, DirectSum.coeAddMonoidHom_of]
  have hcomp :
      ⇑(DirectSum.coeAddMonoidHom A_) =
        ⇑(DirectSum.coeAddMonoidHom (fun a : Additive G => A_ (Additive.toMul a))) ∘
          ⇑e.toAddEquiv :=
    congrArg DFunLike.coe hcomp_hom
  rw [DirectSum.IsInternal, DirectSum.IsInternal, hcomp,
    Function.Bijective.of_comp_iff _ e.toAddEquiv.bijective]

/-- Any Mathlib `GradedAlgebra` indexed by `Additive G` satisfies multiplicative
`IsGroupGraded`. -/
theorem isGroupGraded_of_gradedAlgebra {G R A : Type*} [Group G] [DecidableEq G]
    [CommSemiring R] [Semiring A] [Algebra R A] (A_ : G → Submodule R A)
    [GradedAlgebra (fun a : Additive G => A_ (Additive.toMul a))] :
    IsGroupGraded A_ := by
  refine ⟨(isInternal_additive_iff A_).mp
      (DirectSum.Decomposition.isInternal (fun a : Additive G => A_ (Additive.toMul a))),
    fun g h => Submodule.mul_le.mpr fun x hx y hy => ?_⟩
  exact SetLike.GradedMul.mul_mem
    (A := fun a : Additive G => A_ (Additive.toMul a)) hx hy

/-- Converse bridge: any `G`-graded algebra `IsGroupGraded A_` induces a Mathlib `GradedAlgebra`
over `Additive G`. -/
theorem nonempty_gradedAlgebra_of_isGroupGraded {G R A : Type*} [Group G] [DecidableEq G]
    [CommSemiring R] [Semiring A] [Algebra R A] {A_ : G → Submodule R A}
    (h : IsGroupGraded A_) :
    Nonempty (GradedAlgebra (fun a : Additive G => A_ (Additive.toMul a))) := by
  classical
  let B_ : Additive G → Submodule R A := fun a => A_ (Additive.toMul a)
  have hIntB : DirectSum.IsInternal B_ := (isInternal_additive_iff A_).mpr h.1
  have hmulB : ∀ a b : Additive G, ∀ x ∈ B_ a, ∀ y ∈ B_ b, x * y ∈ B_ (a + b) :=
    fun a b x hx y hy => h.2 (Additive.toMul a) (Additive.toMul b) (Submodule.mul_mem_mul hx hy)
  let _ : DirectSum.Decomposition B_ := hIntB.chooseDecomposition
  let d1 := DirectSum.decompose B_ (1 : A)
  have hone : (1 : A) ∈ B_ 0 := by
    have hcomp0 : ∀ a : Additive G, a ≠ 0 → (d1 a : A) = 0 := fun a ha => by
      have hmul0 : ∀ b : Additive G, ∀ y ∈ B_ b, (d1 a : A) * y = 0 := fun b y hy => by
        have hsum1 := DirectSum.sum_support_decompose B_ (1 : A)
        have hy_eq : (∑ c ∈ d1.support, (d1 c : A) * y) = y := by
          rw [← Finset.sum_mul, hsum1, one_mul]
        have hdecomp : DirectSum.decompose B_ y =
            DirectSum.of (fun b' => B_ b') b ⟨y, hy⟩ := DirectSum.decompose_coe B_ ⟨y, hy⟩
        have hsum_decomp :
            DirectSum.decompose B_ (∑ c ∈ d1.support, (d1 c : A) * y) =
              ∑ c ∈ d1.support, DirectSum.of (fun b' => B_ b') (c + b)
                ⟨(d1 c : A) * y, hmulB c b _ (d1 c).2 _ hy⟩ := by
          change (DirectSum.decomposeAddEquiv B_) (∑ c ∈ d1.support, (d1 c : A) * y) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          exact DirectSum.decompose_coe B_ ⟨(d1 c : A) * y, hmulB c b _ (d1 c).2 _ hy⟩
        rw [hy_eq] at hsum_decomp
        have heval := congrArg (fun f : ⨁ b' : Additive G, B_ b' => (f (a + b) : A))
          hsum_decomp
        have hne_ab : a + b ≠ b := fun h' =>
          ha (add_right_cancel (b := b) (by simpa using h'))
        rw [hdecomp, DirectSum.of_eq_of_ne _ _ _ hne_ab, Submodule.coe_zero] at heval
        have hsum_eval :
            ((∑ c ∈ d1.support, DirectSum.of (fun b' => B_ b') (c + b)
              ⟨(d1 c : A) * y, hmulB c b _ (d1 c).2 _ hy⟩) (a + b) : A) =
              (d1 a : A) * y := by
          rw [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
          by_cases has : a ∈ d1.support
          · rw [Finset.sum_eq_single a (fun c _ hca => by
              have hne_cb : a + b ≠ c + b := fun h' => hca (add_right_cancel h'.symm)
              rw [DirectSum.of_eq_of_ne _ _ _ hne_cb, Submodule.coe_zero])
              (fun h' => absurd has h'), DirectSum.of_eq_same]
          · have h0a : (d1 a : A) = 0 := by simp [DFinsupp.notMem_support_iff.mp has]
            rw [h0a, zero_mul]
            exact Finset.sum_eq_zero fun c hc => by
              have hne_cb : a + b ≠ c + b := fun h' => has (add_right_cancel h'.symm ▸ hc)
              rw [DirectSum.of_eq_of_ne _ _ _ hne_cb, Submodule.coe_zero]
        exact (heval.trans hsum_eval).symm
      have hmul_all : ∀ y : A, (d1 a : A) * y = 0 := fun y => by
        induction y using DirectSum.Decomposition.inductionOn B_ with
        | zero => simp
        | add y₁ y₂ ih₁ ih₂ => rw [mul_add, ih₁, ih₂, add_zero]
        | @homogeneous b y => exact hmul0 b y y.2
      simpa using hmul_all 1
    have hsum1 := DirectSum.sum_support_decompose B_ (1 : A)
    have h1_eq : (1 : A) = (d1 0 : A) := by
      rw [← hsum1]
      by_cases h0 : (0 : Additive G) ∈ d1.support
      · rw [← Finset.add_sum_erase _ _ h0,
          Finset.sum_eq_zero (fun a ha => hcomp0 a (Finset.ne_of_mem_erase ha)), add_zero]
      · have h0d : (d1 0 : A) = 0 := by simp [DFinsupp.notMem_support_iff.mp h0]
        rw [h0d]
        exact Finset.sum_eq_zero fun a ha => hcomp0 a (fun h' => h0 (h' ▸ ha))
    exact h1_eq ▸ (d1 0).2
  let _ : SetLike.GradedMonoid B_ :=
    { one_mem := hone, mul_mem := fun {_ _ _ _} hx hy => hmulB _ _ _ hx _ hy }
  exact ⟨GradedRing.mk⟩

/-- A nonnegatively `ℤ`-graded `R`-algebra: a `ℤ`-graded `R`-algebra `A_` with `A_ i = ⊥` for every
negative degree `i < 0`. -/
def IsNonnegZGraded {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (A_ : ℤ → Submodule R A) : Prop :=
  Nonempty (GradedAlgebra A_) ∧ ∀ i : ℤ, i < 0 → A_ i = ⊥

theorem isNonnegZGraded_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (A_ : ℤ → Submodule R A) :
    IsNonnegZGraded A_ ↔ Nonempty (GradedAlgebra A_) ∧ ∀ i : ℤ, i < 0 → A_ i = ⊥ :=
  Iff.rfl

/-- Every nonnegatively `ℤ`-graded algebra is `Multiplicative ℤ`-graded in the sense of
`IsGroupGraded`. -/
theorem isGroupGraded_of_isNonnegZGraded {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {A_ : ℤ → Submodule R A} (h : IsNonnegZGraded A_) :
    IsGroupGraded (fun m : Multiplicative ℤ => A_ (Multiplicative.toAdd m)) := by
  obtain ⟨⟨hga⟩, _⟩ := h
  let _ : GradedAlgebra
      (fun a : Additive (Multiplicative ℤ) => A_ (Multiplicative.toAdd (Additive.toMul a))) :=
    hga
  exact isGroupGraded_of_gradedAlgebra (fun m : Multiplicative ℤ => A_ (Multiplicative.toAdd m))

/-- Extending an `ℕ`-graded algebra by `⊥` in negative degrees via `TauCeti.Graded.extendByZero`
yields a nonnegatively `ℤ`-graded algebra. -/
theorem isNonnegZGraded_extendByZero {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (B_ : ℕ → Submodule R A) [GradedAlgebra B_] :
    IsNonnegZGraded (TauCeti.Graded.extendByZero B_) :=
  ⟨⟨TauCeti.Graded.gradedAlgebraExtendByZero B_⟩,
    fun _ hd => TauCeti.Graded.extendByZero_of_neg B_ hd⟩

/-- A connected graded algebra (`sec1_introduction.tex:75-77`): a nonnegatively `ℤ`-graded
`R`-algebra with degree-`0` piece `A_ 0 = 1 = LinearMap.range (Algebra.linearMap R A)`.
When `algebraMap R A` is injective (in particular when `Nontrivial A` over a field), `A_ 0` is
canonically isomorphic to `R`. -/
def IsConnectedGraded {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (A_ : ℤ → Submodule R A) : Prop :=
  IsNonnegZGraded A_ ∧ A_ 0 = 1

theorem isConnectedGraded_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (A_ : ℤ → Submodule R A) :
    IsConnectedGraded A_ ↔ IsNonnegZGraded A_ ∧ A_ 0 = 1 :=
  Iff.rfl

/-- Extending an `ℕ`-graded algebra with `B_ 0 = 1` by zero in negative degrees via
`TauCeti.Graded.extendByZero` yields a connected `ℤ`-graded algebra. -/
theorem isConnectedGraded_extendByZero {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (B_ : ℕ → Submodule R A) [GradedAlgebra B_] (h0 : B_ 0 = 1) :
    IsConnectedGraded (TauCeti.Graded.extendByZero B_) :=
  ⟨isNonnegZGraded_extendByZero B_, (TauCeti.Graded.extendByZero_natCast B_ 0).trans h0⟩

/-- When `A_ 0 = 1` and `algebraMap R A` is injective, `A_ 0` is linearly isomorphic to `R`
(excluding zero-ring degeneracies such as `A = PUnit`). -/
noncomputable def connectedGradeZeroLinearEquiv {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {A_ : ℤ → Submodule R A} (h0 : A_ 0 = 1)
    (hinj : Function.Injective (algebraMap R A)) :
    R ≃ₗ[R] A_ 0 :=
  LinearEquiv.ofBijective
    ((Algebra.linearMap R A).codRestrict (A_ 0) fun r => by
      rw [h0, Submodule.one_eq_range]; exact ⟨r, rfl⟩)
    ⟨fun r₁ r₂ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rw [h0, Submodule.one_eq_range] at hy
      obtain ⟨r, rfl⟩ := hy
      exact ⟨r, Subtype.ext rfl⟩⟩

end GradedAlgebras

section ExteriorGrading

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The grade-`k` homogeneous submodule `A_k = ⋀[R]^k M` of `ExteriorAlgebra R M`. -/
abbrev exteriorGrade (k : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  ⋀[R]^k M

theorem mem_exteriorGrade_iff (k : ℕ) (x : ExteriorAlgebra R M) :
    x ∈ exteriorGrade R M k ↔ x ∈ ⋀[R]^k M :=
  Iff.rfl

/-- Degree `0` of the exterior algebra equals `1 : Submodule R (ExteriorAlgebra R M)`. -/
theorem exteriorGrade_zero_eq_one :
    exteriorGrade R M 0 = 1 := by
  change (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ 0 = 1
  rw [pow_zero]

/-- Degree `0` of the exterior algebra equals the scalar subalgebra `range (algebraMap R _)`. -/
theorem exteriorGrade_zero_eq_range_algebraMap :
    exteriorGrade R M 0 = LinearMap.range (Algebra.linearMap R (ExteriorAlgebra R M)) := by
  rw [exteriorGrade_zero_eq_one, Submodule.one_eq_range]

/-- Degree `1` of the exterior algebra equals the image of `ExteriorAlgebra.ι R`. -/
theorem exteriorGrade_one_eq_range_ι :
    exteriorGrade R M 1 = LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M) := by
  change (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ 1 = _
  rw [pow_one]

/-- `ExteriorAlgebra R M` is a connected `ℤ`-graded algebra under
`TauCeti.ExteriorAlgebra.integerGrading R M`. -/
theorem exteriorAlgebra_isConnectedGraded :
    IsConnectedGraded (TauCeti.ExteriorAlgebra.integerGrading R M) :=
  ⟨⟨⟨TauCeti.ExteriorAlgebra.integerGradedAlgebra R M⟩,
      fun _ hp => TauCeti.ExteriorAlgebra.integerGrading_of_neg hp⟩,
    (TauCeti.ExteriorAlgebra.integerGrading_natCast 0).trans (exteriorGrade_zero_eq_one R M)⟩

/-- Multiplication of homogeneous multivectors adds grades: `A_i * A_j ≤ A_{i + j}`. -/
theorem exteriorGrade_mul_mem {i j : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ exteriorGrade R M i) (hy : y ∈ exteriorGrade R M j) :
    x * y ∈ exteriorGrade R M (i + j) :=
  SetLike.GradedMul.mul_mem hx hy

/-- Multiplicative bound `exteriorGrade R M i * exteriorGrade R M j ≤ exteriorGrade R M (i + j)`. -/
theorem exteriorGrade_mul_le (i j : ℕ) :
    exteriorGrade R M i * exteriorGrade R M j ≤ exteriorGrade R M (i + j) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  exact exteriorGrade_mul_mem R M hx hy

/-- The submodule of even-grade elements `A_{even} = ⨆ i : ℕ, A_{2i}`. -/
def exteriorEvenSubmodule : Submodule R (ExteriorAlgebra R M) :=
  ⨆ i : ℕ, exteriorGrade R M (2 * i)

/-- The subalgebra of even-grade elements `A_{even} ⊆ ExteriorAlgebra R M`. -/
def exteriorEven : Subalgebra R (ExteriorAlgebra R M) where
  carrier := exteriorEvenSubmodule R M
  add_mem' {x y} hx hy := (exteriorEvenSubmodule R M).add_mem hx hy
  zero_mem' := (exteriorEvenSubmodule R M).zero_mem
  one_mem' := by
    change (1 : ExteriorAlgebra R M) ∈ exteriorEvenSubmodule R M
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [Nat.mul_zero, exteriorGrade_zero_eq_range_algebraMap]
    exact ⟨1, rfl⟩
  mul_mem' {x y} hx hy := by
    change x ∈ exteriorEvenSubmodule R M at hx
    change y ∈ exteriorEvenSubmodule R M at hy
    change x * y ∈ exteriorEvenSubmodule R M
    induction hx using Submodule.iSup_induction' with
    | mem i u hu =>
      induction hy using Submodule.iSup_induction' with
      | mem j v hv =>
        refine Submodule.mem_iSup_of_mem (i + j) ?_
        have h := exteriorGrade_mul_mem R M hu hv
        rwa [← Nat.mul_add] at h
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ =>
        rw [mul_add]
        exact Submodule.add_mem _ ih₁ ih₂
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
  algebraMap_mem' r := by
    change algebraMap R (ExteriorAlgebra R M) r ∈ exteriorEvenSubmodule R M
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [Nat.mul_zero, exteriorGrade_zero_eq_range_algebraMap]
    exact ⟨r, rfl⟩

/-- The submodule of odd-grade elements `A_{odd} = ⨆ i : ℕ, A_{2i + 1}`. -/
def exteriorOdd : Submodule R (ExteriorAlgebra R M) :=
  ⨆ i : ℕ, exteriorGrade R M (2 * i + 1)

@[simp]
theorem exteriorEven_toSubmodule :
    (exteriorEven R M).toSubmodule = exteriorEvenSubmodule R M := by
  ext x
  rfl

theorem exteriorEvenSubmodule_def :
    exteriorEvenSubmodule R M = ⨆ i : ℕ, exteriorGrade R M (2 * i) := by
  rfl

theorem exteriorGrade_two_mul_le_exteriorEven (i : ℕ) :
    exteriorGrade R M (2 * i) ≤ (exteriorEven R M).toSubmodule := by
  rw [exteriorEven_toSubmodule]
  exact le_iSup (fun k : ℕ => exteriorGrade R M (2 * k)) i

theorem exteriorGrade_two_mul_add_one_le_exteriorOdd (i : ℕ) :
    exteriorGrade R M (2 * i + 1) ≤ exteriorOdd R M :=
  le_iSup (fun k : ℕ => exteriorGrade R M (2 * k + 1)) i

/-- `exteriorEven R M` coincides as a submodule with `CliffordAlgebra.evenOdd 0 0`. -/
theorem exteriorEven_toSubmodule_eq_evenOdd_zero :
    (exteriorEven R M).toSubmodule = CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [exteriorEven_toSubmodule, exteriorEvenSubmodule_def, CliffordAlgebra.evenOdd]
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun ⟨n, hn⟩ => ?_)
  · exact le_iSup (fun j : { n : ℕ // (n : ZMod 2) = 0 } =>
      LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm R M)) ^ (j : ℕ))
      ⟨2 * i, by simp [Nat.cast_mul, h2]⟩
  · rcases Nat.even_or_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hi' : n = 2 * i := by omega
      subst hi'
      exact le_iSup (fun k : ℕ => exteriorGrade R M (2 * k)) i
    · have h1 : (n : ZMod 2) = 1 := by
        rw [hi, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul, zero_add]
      rw [h1] at hn
      exact absurd hn one_ne_zero

/-- `exteriorOdd R M` coincides with `CliffordAlgebra.evenOdd 0 1`. -/
theorem exteriorOdd_eq_evenOdd_one :
    exteriorOdd R M = CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [exteriorOdd, CliffordAlgebra.evenOdd]
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun ⟨n, hn⟩ => ?_)
  · exact le_iSup (fun j : { n : ℕ // (n : ZMod 2) = 1 } =>
      LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm R M)) ^ (j : ℕ))
      ⟨2 * i + 1, by simp [Nat.cast_add, Nat.cast_mul, h2]⟩
  · rcases Nat.even_or_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
    · have h0 : (n : ZMod 2) = 0 := by
        rw [hi, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
      rw [h0] at hn
      exact absurd hn zero_ne_one
    · subst hi
      exact le_iSup (fun k : ℕ => exteriorGrade R M (2 * k + 1)) i

/-- `ℤ/2ℤ`-grading decomposition `ExteriorAlgebra R M = A_even ⊕ A_odd`, inherited from
`CliffordAlgebra.evenOdd_isCompl`. -/
theorem exteriorEven_isCompl_exteriorOdd :
    IsCompl (exteriorEven R M).toSubmodule (exteriorOdd R M) := by
  rw [exteriorEven_toSubmodule_eq_evenOdd_zero, exteriorOdd_eq_evenOdd_one]
  exact CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm R M)

/-- Every element of `ExteriorAlgebra R M` is a sum of an even-grade and an odd-grade element. -/
theorem exteriorEven_sup_exteriorOdd :
    (exteriorEven R M).toSubmodule ⊔ exteriorOdd R M = ⊤ :=
  (exteriorEven_isCompl_exteriorOdd R M).sup_eq_top

/-- The even and odd submodules of `ExteriorAlgebra R M` have trivial intersection. -/
theorem exteriorEven_disjoint_exteriorOdd :
    Disjoint (exteriorEven R M).toSubmodule (exteriorOdd R M) :=
  (exteriorEven_isCompl_exteriorOdd R M).disjoint

/-- Product of two odd-grade elements lies in `exteriorEven R M`. -/
theorem exteriorOdd_mul_exteriorOdd_mem {x y : ExteriorAlgebra R M}
    (hx : x ∈ exteriorOdd R M) (hy : y ∈ exteriorOdd R M) :
    x * y ∈ exteriorEven R M := by
  change x * y ∈ (exteriorEven R M).toSubmodule
  induction hx using Submodule.iSup_induction' with
  | mem i u hu =>
    induction hy using Submodule.iSup_induction' with
    | mem j v hv =>
      have h := exteriorGrade_mul_mem R M hu hv
      have hdeg : (2 * i + 1) + (2 * j + 1) = 2 * (i + j + 1) := by omega
      rw [hdeg] at h
      exact exteriorGrade_two_mul_le_exteriorEven R M (i + j + 1) h
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂

/-- Product of an even-grade element and an odd-grade element lies in `exteriorOdd R M`. -/
theorem exteriorEven_mul_exteriorOdd_mem {x y : ExteriorAlgebra R M}
    (hx : x ∈ exteriorEven R M) (hy : y ∈ exteriorOdd R M) :
    x * y ∈ exteriorOdd R M := by
  change x ∈ (exteriorEven R M).toSubmodule at hx
  rw [exteriorEven_toSubmodule] at hx
  induction hx using Submodule.iSup_induction' with
  | mem i u hu =>
    induction hy using Submodule.iSup_induction' with
    | mem j v hv =>
      have h := exteriorGrade_mul_mem R M hu hv
      have hdeg : 2 * i + (2 * j + 1) = 2 * (i + j) + 1 := by omega
      rw [hdeg] at h
      exact exteriorGrade_two_mul_add_one_le_exteriorOdd R M (i + j) h
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂

/-- Product of an odd-grade element and an even-grade element lies in `exteriorOdd R M`. -/
theorem exteriorOdd_mul_exteriorEven_mem {x y : ExteriorAlgebra R M}
    (hx : x ∈ exteriorOdd R M) (hy : y ∈ exteriorEven R M) :
    x * y ∈ exteriorOdd R M := by
  change y ∈ (exteriorEven R M).toSubmodule at hy
  rw [exteriorEven_toSubmodule] at hy
  induction hy using Submodule.iSup_induction' with
  | mem j v hv =>
    induction hx using Submodule.iSup_induction' with
    | mem i u hu =>
      have h := exteriorGrade_mul_mem R M hu hv
      have hdeg : (2 * i + 1) + 2 * j = 2 * (i + j) + 1 := by omega
      rw [hdeg] at h
      exact exteriorGrade_two_mul_add_one_le_exteriorOdd R M (i + j) h
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
  | zero => simp
  | add v₁ v₂ _ _ ih₁ ih₂ =>
    rw [mul_add]
    exact Submodule.add_mem _ ih₁ ih₂

/-- `ExteriorAlgebra.map (c • LinearMap.id)` scales grade-`k` elements by `c ^ k`. -/
theorem exteriorAlgebra_map_smul_of_mem_exteriorGrade (c : R) {k : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ exteriorGrade R M k) :
    ExteriorAlgebra.map (c • (LinearMap.id : M →ₗ[R] M)) x = c ^ k • x := by
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ k at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp [AlgHom.commutes]
  | add u v _ _ _ ihu ihv =>
    rw [map_add, ihu, ihv, smul_add]
  | mem_mul u hu k' v _ ihv =>
    obtain ⟨m, rfl⟩ := hu
    rw [map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, smul_mul_assoc, ihv, mul_smul_comm, smul_smul, pow_succ']

end ExteriorGrading

end Papers.arxiv_2603_09766
