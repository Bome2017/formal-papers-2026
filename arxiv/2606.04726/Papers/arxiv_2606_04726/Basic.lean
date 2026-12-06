module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Lyubimtsev, Askar Tuganbaev, "On
   Centrally Essential Subrings of Formal Triangular Matrix Rings", arXiv:2606.04726,
   https://arxiv.org/abs/2606.04726. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Center
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Centrally Essential Rings and Formal Triangular Matrix Subrings

This module defines centrally essential rings, essential submodules, formal triangular matrix
rings `T(R, S, M)` and `T(R, M)`, the ideal-determined triangular subrings `K(R, M, I)`, the
isomorphism with `TrivSqZeroExt R M` when `I = ⊥`, and the annihilator and centralizer submodules
over the center `Subring.center R`.

## Main declarations

- `Papers.arxiv_2606_04726.IsCentrallyEssential`: centrally essential associative rings with
  nonzero identity.
- `Papers.arxiv_2606_04726.IsEssential`: essential submodules of a module.
- `Papers.arxiv_2606_04726.FormalTriangularMatrix`,
  `Papers.arxiv_2606_04726.UpperTriangular2`: formal triangular matrix rings `T(R, S, M)` and
  `T(R, M)`.
- `Papers.arxiv_2606_04726.not_isCentrallyEssential_upperTriangular2`: `T(R, M)` is not centrally
  essential when `M` is nontrivial.
- `Papers.arxiv_2606_04726.triangularIdealSubring`, `Papers.arxiv_2606_04726.diagonalSubring`,
  `Papers.arxiv_2606_04726.trivSqZeroExtEquivDiagonalSubring`: unital subrings determined by a
  two-sided ideal `I` and isomorphism with `TrivSqZeroExt R M` at `I = ⊥`.
- `Papers.arxiv_2606_04726.annIdealMod`, `Papers.arxiv_2606_04726.centerSubmodule`,
  `Papers.arxiv_2606_04726.annModIdeal`, `Papers.arxiv_2606_04726.centralizerSubmodule`,
  `Papers.arxiv_2606_04726.centralAnnSubmodule`,
  `Papers.arxiv_2606_04726.annRingTwoSidedIdeal`,
  `Papers.arxiv_2606_04726.annIdealCenter`: annihilator and centralizer submodules over
  `Subring.center R`.

## Source correspondence

- `LyubTug26_On_Centrally_Essential_Formal_Triangular_Matrix_Rings.tex` (`arXiv:2606.04726`),
  Section 1:
  - Definition of centrally essential ring (p. 1): `IsCentrallyEssential`.
  - Formal triangular matrix ring `T(R, S, M)` and `T(R, M)` (p. 1): `FormalTriangularMatrix`,
    `UpperTriangular2`.
  - Non-central-essentiality of `T(R, M)` for `M ≠ 0` (p. 2):
    `not_isCentrallyEssential_upperTriangular2`.
  - Essential submodule `A ≤_e M` (p. 2): `IsEssential`.
  - Subrings `K(R, M, I)`, annihilators `\mathrm{Ann}_M I`, `\mathrm{Ann}_I M`, centralizer
    `C_R(M)`, `N`, `J`, and trivial extension `\Lambda = R \ltimes M` (pp. 2–3):
    `triangularIdealSubring`, `diagonalSubring`, `trivSqZeroExtEquivDiagonalSubring`,
    `annIdealMod`, `centerSubmodule`, `annModIdeal`, `centralizerSubmodule`,
    `centralAnnSubmodule`, `annRingTwoSidedIdeal`, `annIdealCenter`.
-/

public section

namespace Papers.arxiv_2606_04726

/-! ### 1. Centrally essential rings -/

section CentrallyEssential

variable (R : Type*) [Ring R]

/-- An associative ring `R` with nonzero identity is *centrally essential* if it is nontrivial
and for every `a ≠ 0` in `R` there exist nonzero central elements `x, y ∈ Subring.center R` such
that `a * x = y`. -/
@[expose, nolint defsWithUnderscore]
def IsCentrallyEssential : Prop :=
  Nontrivial R ∧ ∀ a : R, a ≠ 0 → ∃ x ∈ Subring.center R, ∃ y ∈ Subring.center R,
    x ≠ 0 ∧ y ≠ 0 ∧ a * x = y

variable {R}

/-- Unfolding characterization of `IsCentrallyEssential`. -/
theorem isCentrallyEssential_iff :
    IsCentrallyEssential R ↔
      Nontrivial R ∧ ∀ a : R, a ≠ 0 → ∃ x ∈ Subring.center R, ∃ y ∈ Subring.center R,
        x ≠ 0 ∧ y ≠ 0 ∧ a * x = y :=
  Iff.rfl

/-- Over a nontrivial ring `R`, `IsCentrallyEssential R` reduces to the central-multiplier
condition for every nonzero element. -/
theorem isCentrallyEssential_iff_of_nontrivial [Nontrivial R] :
    IsCentrallyEssential R ↔
      ∀ a : R, a ≠ 0 → ∃ x ∈ Subring.center R, ∃ y ∈ Subring.center R,
        x ≠ 0 ∧ y ≠ 0 ∧ a * x = y :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- A centrally essential ring is nontrivial (`1 ≠ 0`). -/
theorem IsCentrallyEssential.nontrivial (hR : IsCentrallyEssential R) : Nontrivial R :=
  hR.1

/-- For any nonzero element `a` of a centrally essential ring `R`, there exists a nonzero central
element `x` such that `a * x` is a nonzero central element. -/
theorem IsCentrallyEssential.exists_center_mul_mem_center (hR : IsCentrallyEssential R) {a : R}
    (ha : a ≠ 0) :
    ∃ x ∈ Subring.center R, x ≠ 0 ∧ a * x ∈ Subring.center R ∧ a * x ≠ 0 := by
  obtain ⟨x, hx, y, hy, hx0, hy0, hxy⟩ := hR.2 a ha
  exact ⟨x, hx, hx0, hxy ▸ hy, hxy ▸ hy0⟩

/-- Every nontrivial commutative ring is centrally essential. -/
theorem IsCentrallyEssential.of_commRing {C : Type*} [CommRing C] [Nontrivial C] :
    IsCentrallyEssential C := by
  refine ⟨inferInstance, fun a ha ↦ ?_⟩
  refine ⟨1, Subring.one_mem _, a, Subring.mem_center_iff.mpr (fun _ ↦ mul_comm _ _),
    one_ne_zero, ha, mul_one a⟩

/-- Central essentiality is invariant under ring isomorphisms. -/
theorem isCentrallyEssential_congr {S : Type*} [Ring S] (e : R ≃+* S) :
    IsCentrallyEssential R ↔ IsCentrallyEssential S := by
  constructor
  · rintro ⟨hR, h⟩
    have : Nontrivial S := by
      obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
      exact ⟨⟨e x, e y, fun h0 ↦ hxy (e.injective h0)⟩⟩
    refine ⟨this, fun b hb ↦ ?_⟩
    have ha : e.symm b ≠ 0 := fun h0 ↦ hb (by simpa using congrArg e h0)
    obtain ⟨x, hx, y, hy, hx0, hy0, hxy⟩ := h (e.symm b) ha
    refine ⟨e x, Subring.mem_center_iff.mpr fun s ↦ ?_,
      e y, Subring.mem_center_iff.mpr fun s ↦ ?_,
      fun h0 ↦ hx0 (e.injective (by simpa using h0)),
      fun h0 ↦ hy0 (e.injective (by simpa using h0)), ?_⟩
    · rw [← e.apply_symm_apply s, ← map_mul, ← map_mul, Subring.mem_center_iff.mp hx]
    · rw [← e.apply_symm_apply s, ← map_mul, ← map_mul, Subring.mem_center_iff.mp hy]
    · rw [← e.apply_symm_apply b, ← map_mul, hxy]
  · rintro ⟨hS, h⟩
    have : Nontrivial R := by
      obtain ⟨x, y, hxy⟩ := hS.exists_pair_ne
      exact ⟨⟨e.symm x, e.symm y, fun h0 ↦ hxy (e.symm.injective h0)⟩⟩
    refine ⟨this, fun a ha ↦ ?_⟩
    have hb : e a ≠ 0 := fun h0 ↦ ha (e.injective (by simpa using h0))
    obtain ⟨x, hx, y, hy, hx0, hy0, hxy⟩ := h (e a) hb
    refine ⟨e.symm x, Subring.mem_center_iff.mpr fun r ↦ ?_,
      e.symm y, Subring.mem_center_iff.mpr fun r ↦ ?_,
      fun h0 ↦ hx0 (e.symm.injective (by simpa using h0)),
      fun h0 ↦ hy0 (e.symm.injective (by simpa using h0)), ?_⟩
    · rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, Subring.mem_center_iff.mp hx]
    · rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, Subring.mem_center_iff.mp hy]
    · rw [← e.symm_apply_apply a, ← map_mul, hxy]

end CentrallyEssential

/-! ### 2. Essential submodules -/

section EssentialSubmodule

/-- A submodule `A` of an `R`-module `M` is *essential* (`A ≤_e M`) if `A ⊓ B ≠ ⊥` for every
nonzero submodule `B` of `M`. -/
@[expose, nolint defsWithUnderscore]
def IsEssential {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (A : Submodule R M) : Prop :=
  ∀ B : Submodule R M, B ≠ ⊥ → A ⊓ B ≠ ⊥

/-- Unfolding characterization of `IsEssential`. -/
theorem isEssential_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (A : Submodule R M) :
    IsEssential A ↔ ∀ B : Submodule R M, B ≠ ⊥ → A ⊓ B ≠ ⊥ :=
  Iff.rfl

/-- Elementwise characterization of essential submodules over a ring: `A ≤_e M` if and only if
every nonzero element of `M` has a nonzero scalar multiple in `A`. -/
theorem isEssential_iff_forall_ne_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A : Submodule R M) :
    IsEssential A ↔ ∀ m : M, m ≠ 0 → ∃ r : R, r • m ∈ A ∧ r • m ≠ 0 := by
  constructor
  · intro hA m hm
    have hspan : Submodule.span R ({m} : Set M) ≠ ⊥ := by
      intro hbot
      have hm_mem : m ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.subset_span (Set.mem_singleton m)
      exact hm ((Submodule.mem_bot R).mp hm_mem)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hA _ hspan)
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
    obtain ⟨⟨r, rfl⟩, hxA⟩ := hx.symm
    exact ⟨r, hxA, hx0⟩
  · intro h B hB
    obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
    obtain ⟨r, hrA, hr0⟩ := h b hb0
    intro hbot
    have hmem : r • b ∈ (⊥ : Submodule R M) :=
      hbot ▸ Submodule.mem_inf.mpr ⟨hrA, B.smul_mem r hbB⟩
    exact hr0 ((Submodule.mem_bot R).mp hmem)

/-- The top submodule `⊤` is always essential. -/
theorem isEssential_top {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsEssential (⊤ : Submodule R M) := by
  intro B hB
  rwa [top_inf_eq]

/-- The zero submodule `⊥` is essential if and only if the ambient module is subsingleton. -/
theorem isEssential_bot_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsEssential (⊥ : Submodule R M) ↔ Subsingleton M := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    by_contra hxy
    have htop : (⊤ : Submodule R M) ≠ ⊥ := fun hbot ↦ by
      have hx : x ∈ (⊥ : Submodule R M) := hbot ▸ trivial
      have hy : y ∈ (⊥ : Submodule R M) := hbot ▸ trivial
      exact hxy (((Submodule.mem_bot R).mp hx).trans ((Submodule.mem_bot R).mp hy).symm)
    have hinf := h ⊤ htop
    rw [bot_inf_eq] at hinf
    exact hinf rfl
  · intro h B hB
    exfalso
    exact hB (Subsingleton.elim B ⊥)

/-- Over a commutative domain `R`, a submodule `A` of a nonzero ideal `I` is essential in `I`
if and only if `A ≠ ⊥`. -/
theorem isEssential_iff_ne_bot_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) (A : Submodule R I) :
    IsEssential A ↔ A ≠ ⊥ := by
  constructor
  · intro hA hbot
    rw [hbot, isEssential_bot_iff] at hA
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have : (⟨x, hxI⟩ : I) = 0 := Subsingleton.elim _ _
    exact hx0 (congrArg Subtype.val this)
  · intro hA B hB
    obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
    have ha_val : (a : R) ≠ 0 := fun h ↦ ha0 (Subtype.ext h)
    have hb_val : (b : R) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
    have hab_I : (a : R) * (b : R) ∈ I := I.mul_mem_right (b : R) a.2
    let c : I := ⟨(a : R) * (b : R), hab_I⟩
    have hcA : c ∈ A := by
      have : (b : R) • a = c := Subtype.ext (mul_comm (b : R) (a : R))
      exact this ▸ A.smul_mem (b : R) haA
    have hcB : c ∈ B := by
      have : (a : R) • b = c := Subtype.ext rfl
      exact this ▸ B.smul_mem (a : R) hbB
    have hc0 : c ≠ 0 := fun h ↦ mul_ne_zero ha_val hb_val (congrArg Subtype.val h)
    intro hbot
    have hmem : c ∈ (⊥ : Submodule R I) := hbot ▸ Submodule.mem_inf.mpr ⟨hcA, hcB⟩
    exact hc0 ((Submodule.mem_bot R).mp hmem)

end EssentialSubmodule

/-! ### 3. Formal triangular matrix rings `T(R, S, M)` and `T(R, M)` -/

section FormalTriangularMatrixDef

/-- Elements of the formal triangular matrix ring `T(R, S, M) = \begin{pmatrix} R & M \\ 0 & S
\end{pmatrix}` with top-left entry `fst : R`, top-right entry `snd : M`, and bottom-right entry
`thd : S`. -/
@[ext]
structure FormalTriangularMatrix (R S M : Type*) where
  /-- Top-left diagonal entry in `R`. -/
  fst : R
  /-- Top-right off-diagonal entry in `M`. -/
  snd : M
  /-- Bottom-right diagonal entry in `S`. -/
  thd : S

attribute [nolint defsWithUnderscore]
  FormalTriangularMatrix.fst FormalTriangularMatrix.snd FormalTriangularMatrix.thd

namespace FormalTriangularMatrix

section Add

variable {R S M : Type*} [Add R] [Add S] [Add M]

@[nolint defsWithUnderscore]
instance : Add (FormalTriangularMatrix R S M) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd, x.thd + y.thd⟩

@[simp]
theorem fst_add (x y : FormalTriangularMatrix R S M) : (x + y).fst = x.fst + y.fst :=
  rfl

@[simp]
theorem snd_add (x y : FormalTriangularMatrix R S M) : (x + y).snd = x.snd + y.snd :=
  rfl

@[simp]
theorem thd_add (x y : FormalTriangularMatrix R S M) : (x + y).thd = x.thd + y.thd :=
  rfl

end Add

section Zero

variable {R S M : Type*} [Zero R] [Zero S] [Zero M]

@[nolint defsWithUnderscore]
instance : Zero (FormalTriangularMatrix R S M) where
  zero := ⟨0, 0, 0⟩

@[simp]
theorem fst_zero : (0 : FormalTriangularMatrix R S M).fst = 0 :=
  rfl

@[simp]
theorem snd_zero : (0 : FormalTriangularMatrix R S M).snd = 0 :=
  rfl

@[simp]
theorem thd_zero : (0 : FormalTriangularMatrix R S M).thd = 0 :=
  rfl

end Zero

section Neg

variable {R S M : Type*} [Neg R] [Neg S] [Neg M]

@[nolint defsWithUnderscore]
instance : Neg (FormalTriangularMatrix R S M) where
  neg x := ⟨-x.fst, -x.snd, -x.thd⟩

@[simp]
theorem fst_neg (x : FormalTriangularMatrix R S M) : (-x).fst = -x.fst :=
  rfl

@[simp]
theorem snd_neg (x : FormalTriangularMatrix R S M) : (-x).snd = -x.snd :=
  rfl

@[simp]
theorem thd_neg (x : FormalTriangularMatrix R S M) : (-x).thd = -x.thd :=
  rfl

end Neg

section Sub

variable {R S M : Type*} [Sub R] [Sub S] [Sub M]

@[nolint defsWithUnderscore]
instance : Sub (FormalTriangularMatrix R S M) where
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd, x.thd - y.thd⟩

@[simp]
theorem fst_sub (x y : FormalTriangularMatrix R S M) : (x - y).fst = x.fst - y.fst :=
  rfl

@[simp]
theorem snd_sub (x y : FormalTriangularMatrix R S M) : (x - y).snd = x.snd - y.snd :=
  rfl

@[simp]
theorem thd_sub (x y : FormalTriangularMatrix R S M) : (x - y).thd = x.thd - y.thd :=
  rfl

end Sub

section AddCommGroup

variable {R S M : Type*} [AddCommGroup R] [AddCommGroup S] [AddCommGroup M]

@[nolint defsWithUnderscore]
instance : AddCommGroup (FormalTriangularMatrix R S M) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := ⟨n • a.fst, n • a.snd, n • a.thd⟩
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul n a := ⟨n • a.fst, n • a.snd, n • a.thd⟩
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

end AddCommGroup

section One

variable {R S M : Type*} [One R] [One S] [Zero M]

@[nolint defsWithUnderscore]
instance : One (FormalTriangularMatrix R S M) where
  one := ⟨1, 0, 1⟩

@[simp]
theorem fst_one : (1 : FormalTriangularMatrix R S M).fst = 1 :=
  rfl

@[simp]
theorem snd_one : (1 : FormalTriangularMatrix R S M).snd = 0 :=
  rfl

@[simp]
theorem thd_one : (1 : FormalTriangularMatrix R S M).thd = 1 :=
  rfl

end One

section Mul

variable {R S M : Type*} [Mul R] [Mul S] [Add M] [SMul R M] [SMul Sᵐᵒᵖ M]

@[nolint defsWithUnderscore]
instance : Mul (FormalTriangularMatrix R S M) where
  mul x y :=
    ⟨x.fst * y.fst, x.fst • y.snd + MulOpposite.op y.thd • x.snd, x.thd * y.thd⟩

@[simp]
theorem fst_mul (x y : FormalTriangularMatrix R S M) : (x * y).fst = x.fst * y.fst :=
  rfl

@[simp]
theorem snd_mul (x y : FormalTriangularMatrix R S M) :
    (x * y).snd = x.fst • y.snd + MulOpposite.op y.thd • x.snd :=
  rfl

@[simp]
theorem thd_mul (x y : FormalTriangularMatrix R S M) : (x * y).thd = x.thd * y.thd :=
  rfl

end Mul

section Ring

variable {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
  [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]

@[nolint defsWithUnderscore]
instance : Ring (FormalTriangularMatrix R S M) where
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · simp only [snd_mul, fst_mul, thd_mul, smul_add, mul_smul, MulOpposite.op_mul,
        smul_comm a.fst (MulOpposite.op c.thd) b.snd]
      abel
    · exact mul_assoc _ _ _
  one_mul a := by
    ext
    · exact one_mul _
    · simp
    · exact one_mul _
  mul_one a := by
    ext
    · exact mul_one _
    · simp
    · exact mul_one _
  zero_mul a := by
    ext
    · exact zero_mul _
    · simp
    · exact zero_mul _
  mul_zero a := by
    ext
    · exact mul_zero _
    · simp
    · exact mul_zero _
  left_distrib a b c := by
    ext
    · exact left_distrib _ _ _
    · simp only [snd_mul, snd_add, thd_add, smul_add, MulOpposite.op_add, add_smul]
      abel
    · exact left_distrib _ _ _
  right_distrib a b c := by
    ext
    · exact right_distrib _ _ _
    · simp only [snd_mul, fst_add, snd_add, add_smul, smul_add]
      abel
    · exact right_distrib _ _ _

end Ring

end FormalTriangularMatrix

end FormalTriangularMatrixDef

/-- The formal triangular matrix ring `T(R, M) = T(R, R, M)` over a single ring `R` and
`R`-`R`-bimodule `M`. -/
@[nolint defsWithUnderscore]
abbrev UpperTriangular2 (R M : Type*) := FormalTriangularMatrix R R M

/-- For any nontrivial `R`-`R`-bimodule `M`, the full formal triangular matrix ring `T(R, M)` is
never centrally essential because `e₁₂(m₀)` has zero central multiples. -/
theorem not_isCentrallyEssential_upperTriangular2 {R M : Type*} [Ring R] [AddCommGroup M]
    [Nontrivial M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    ¬ IsCentrallyEssential (UpperTriangular2 R M) := by
  intro hT
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have he12 : (⟨0, m₀, 0⟩ : UpperTriangular2 R M) ≠ 0 :=
    fun h0 ↦ hm₀ (congrArg FormalTriangularMatrix.snd h0)
  obtain ⟨_, _, y, hy, _, hy0, hxy⟩ := hT.2 ⟨0, m₀, 0⟩ he12
  have h1 : (⟨1, 0, 0⟩ : UpperTriangular2 R M) * y = y * ⟨1, 0, 0⟩ :=
    Subring.mem_center_iff.mp hy ⟨1, 0, 0⟩
  have hy_snd : y.snd = 0 := by
    have := congrArg FormalTriangularMatrix.snd h1
    simpa using this
  apply hy0
  ext
  · have := congrArg FormalTriangularMatrix.fst hxy
    simpa using this.symm
  · exact hy_snd
  · have := congrArg FormalTriangularMatrix.thd hxy
    simpa using this.symm

/-! ### 4. Ideal-determined triangular subrings `K(R, M, I)` and `TrivSqZeroExt R M` -/

section TriangularIdealSubring

variable (R M : Type*) [Ring R] [AddCommGroup M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The unital subring `K(R, M, I) = { (a, m; 0, b) ∈ T(R, M) | a - b ∈ I }` associated to a
two-sided ideal `I` of `R`. -/
@[expose, nolint defsWithUnderscore]
def triangularIdealSubring (I : TwoSidedIdeal R) : Subring (UpperTriangular2 R M) where
  carrier := {x : UpperTriangular2 R M | x.fst - x.thd ∈ I}
  mul_mem' {x y} hx hy := by
    change x.fst * y.fst - x.thd * y.thd ∈ I
    have hdecomp : x.fst * y.fst - x.thd * y.thd =
        (x.fst - x.thd) * y.fst + x.thd * (y.fst - y.thd) := by
      rw [sub_mul, mul_sub]
      abel
    rw [hdecomp]
    exact I.add_mem (I.mul_mem_right _ y.fst hx) (I.mul_mem_left x.thd _ hy)
  one_mem' := by
    change (1 : R) - 1 ∈ I
    rw [sub_self]
    exact I.zero_mem
  add_mem' {x y} hx hy := by
    change (x.fst + y.fst) - (x.thd + y.thd) ∈ I
    have hdecomp : (x.fst + y.fst) - (x.thd + y.thd) = (x.fst - x.thd) + (y.fst - y.thd) := by
      abel
    rw [hdecomp]
    exact I.add_mem hx hy
  zero_mem' := by
    change (0 : R) - 0 ∈ I
    rw [sub_self]
    exact I.zero_mem
  neg_mem' {x} hx := by
    change -x.fst - -x.thd ∈ I
    have hdecomp : -x.fst - -x.thd = -(x.fst - x.thd) := by abel
    rw [hdecomp]
    exact I.neg_mem hx

/-- Membership criterion for `triangularIdealSubring R M I`. -/
@[simp]
theorem mem_triangularIdealSubring_iff {I : TwoSidedIdeal R} {x : UpperTriangular2 R M} :
    x ∈ triangularIdealSubring R M I ↔ x.fst - x.thd ∈ I :=
  Iff.rfl

/-- The diagonal-equal subring `K(R, M, ⊥)` of `T(R, M)` corresponding to the trivial extension
`R ⋉ M`. -/
@[nolint defsWithUnderscore]
abbrev diagonalSubring : Subring (UpperTriangular2 R M) :=
  triangularIdealSubring R M ⊥

/-- Definitional unfolding of `diagonalSubring R M`. -/
theorem diagonalSubring_def :
    diagonalSubring R M = triangularIdealSubring R M ⊥ :=
  rfl

/-- The canonical ring isomorphism between the trivial square-zero extension `TrivSqZeroExt R M`
and the subring `diagonalSubring R M = K(R, M, ⊥)` of `T(R, M)`. -/
@[expose, nolint defsWithUnderscore]
def trivSqZeroExtEquivDiagonalSubring : TrivSqZeroExt R M ≃+* diagonalSubring R M where
  toFun x := ⟨⟨x.fst, x.snd, x.fst⟩, by simp⟩
  invFun x := (x.1.fst, x.1.snd)
  left_inv x := TrivSqZeroExt.ext rfl rfl
  right_inv x := Subtype.ext (FormalTriangularMatrix.ext rfl rfl (sub_eq_zero.mp x.2))
  map_mul' x y := by
    ext <;> rfl
  map_add' x y := by
    ext <;> rfl

@[simp]
theorem coe_trivSqZeroExtEquivDiagonalSubring (x : TrivSqZeroExt R M) :
    ((trivSqZeroExtEquivDiagonalSubring R M x : diagonalSubring R M) : UpperTriangular2 R M) =
      ⟨x.fst, x.snd, x.fst⟩ :=
  rfl

@[simp]
theorem fst_trivSqZeroExtEquivDiagonalSubring_symm (x : diagonalSubring R M) :
    ((trivSqZeroExtEquivDiagonalSubring R M).symm x).fst = x.1.fst :=
  rfl

@[simp]
theorem snd_trivSqZeroExtEquivDiagonalSubring_symm (x : diagonalSubring R M) :
    ((trivSqZeroExtEquivDiagonalSubring R M).symm x).snd = x.1.snd :=
  rfl

end TriangularIdealSubring

/-! ### 5. Annihilator and centralizer submodules over `Z(R)` -/

section Submodules

variable {R : Type*} [Ring R]

/-- The two-sided ideal `I` viewed as a submodule over the center `Subring.center R`. -/
@[expose, nolint defsWithUnderscore]
def idealCenterSubmodule (I : TwoSidedIdeal R) : Submodule (Subring.center R) R where
  carrier := I
  add_mem' hx hy := I.add_mem hx hy
  zero_mem' := I.zero_mem
  smul_mem' z _ hx := I.mul_mem_left (z : R) _ hx

/-- The intersection `I ∩ Z(R)` viewed as a `Z(R)`-submodule of `I`. -/
@[expose, nolint defsWithUnderscore]
def centerSubmodule (I : TwoSidedIdeal R) :
    Submodule (Subring.center R) (idealCenterSubmodule I) where
  carrier := {x : idealCenterSubmodule I | (x : R) ∈ Subring.center R}
  add_mem' hx hy := Subring.add_mem (Subring.center R) hx hy
  zero_mem' := Subring.zero_mem (Subring.center R)
  smul_mem' z _ hx := Subring.mul_mem (Subring.center R) z.2 hx

@[simp]
theorem mem_centerSubmodule_iff {I : TwoSidedIdeal R} {x : idealCenterSubmodule I} :
    x ∈ centerSubmodule I ↔ (x : R) ∈ Subring.center R :=
  Iff.rfl

variable (M : Type*) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The left annihilator `\mathrm{Ann}_I M = { i ∈ I | ∀ m ∈ M, i • m = 0 }` viewed as a
`Z(R)`-submodule of `I`. -/
@[expose, nolint defsWithUnderscore]
def annIdealMod (I : TwoSidedIdeal R) : Submodule (Subring.center R) (idealCenterSubmodule I) where
  carrier := {x : idealCenterSubmodule I | ∀ m : M, (x : R) • m = 0}
  add_mem' {x y} hx hy m := by
    change ((x : R) + (y : R)) • m = 0
    rw [add_smul, hx m, hy m, add_zero]
  zero_mem' m := zero_smul R m
  smul_mem' z x hx m := by
    change ((z : R) * (x : R)) • m = 0
    rw [mul_smul, hx m, smul_zero]

omit [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] in
@[simp]
theorem mem_annIdealMod_iff {I : TwoSidedIdeal R} {x : idealCenterSubmodule I} :
    x ∈ annIdealMod M I ↔ ∀ m : M, (x : R) • m = 0 :=
  Iff.rfl

/-- The right annihilator `\mathrm{Ann}_M I = { m ∈ M | ∀ i ∈ I, m · i = 0 }` viewed as a
`Z(R)`-submodule of `M`. -/
@[expose, nolint defsWithUnderscore]
def annModIdeal (I : TwoSidedIdeal R) : Submodule (Subring.center R) M where
  carrier := {m : M | ∀ i ∈ I, MulOpposite.op i • m = 0}
  add_mem' {m₁ m₂} hm₁ hm₂ i hi := by
    rw [smul_add, hm₁ i hi, hm₂ i hi, add_zero]
  zero_mem' _ _ := smul_zero _
  smul_mem' z m hm i hi := by
    change MulOpposite.op i • ((z : R) • m) = 0
    rw [← smul_comm, hm i hi, smul_zero]

@[simp]
theorem mem_annModIdeal_iff {I : TwoSidedIdeal R} {m : M} :
    m ∈ annModIdeal M I ↔ ∀ i ∈ I, MulOpposite.op i • m = 0 :=
  Iff.rfl

variable (R)

/-- The bimodule centralizer `C_R(M) = { m ∈ M | ∀ r ∈ R, m · r = r · m }` viewed as a
`Z(R)`-submodule of `M`. -/
@[expose, nolint defsWithUnderscore]
def centralizerSubmodule : Submodule (Subring.center R) M where
  carrier := {m : M | ∀ r : R, MulOpposite.op r • m = r • m}
  add_mem' {m₁ m₂} hm₁ hm₂ r := by
    rw [smul_add, smul_add, hm₁ r, hm₂ r]
  zero_mem' r := by
    rw [smul_zero, smul_zero]
  smul_mem' z m hm r := by
    change MulOpposite.op r • ((z : R) • m) = r • ((z : R) • m)
    rw [← smul_comm, hm r, ← mul_smul, ← mul_smul, Subring.mem_center_iff.mp z.2 r]

@[simp]
theorem mem_centralizerSubmodule_iff {m : M} :
    m ∈ centralizerSubmodule R M ↔ ∀ r : R, MulOpposite.op r • m = r • m :=
  Iff.rfl

/-- The subbimodule `N = \mathrm{Ann}_M I ∩ C_R(M)` viewed as a `Z(R)`-submodule of `M`. -/
@[expose, nolint defsWithUnderscore]
def centralAnnSubmodule (I : TwoSidedIdeal R) : Submodule (Subring.center R) M :=
  annModIdeal M I ⊓ centralizerSubmodule R M

/-- Definitional unfolding of `centralAnnSubmodule R M I`. -/
theorem centralAnnSubmodule_def (I : TwoSidedIdeal R) :
    centralAnnSubmodule R M I = annModIdeal M I ⊓ centralizerSubmodule R M :=
  rfl

@[simp]
theorem mem_centralAnnSubmodule_iff {I : TwoSidedIdeal R} {m : M} :
    m ∈ centralAnnSubmodule R M I ↔
      (∀ i ∈ I, MulOpposite.op i • m = 0) ∧ (∀ r : R, MulOpposite.op r • m = r • m) :=
  Iff.rfl

/-- The two-sided annihilator ideal `J = \mathrm{Ann}_R N = { r ∈ R | ∀ n ∈ N, r · n = 0 }`
in `R`. -/
@[expose, nolint defsWithUnderscore]
def annRingTwoSidedIdeal (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r : R | ∀ n ∈ centralAnnSubmodule R M I, r • n = 0}
    (fun _ _ ↦ zero_smul R _)
    (fun {a b} ha hb n hn ↦ by rw [add_smul, ha n hn, hb n hn, add_zero])
    (fun {a} ha n hn ↦ by rw [neg_smul, ha n hn, neg_zero])
    (fun {a b} hb n hn ↦ by rw [mul_smul, hb n hn, smul_zero])
    (fun {a b} ha n hn ↦ by
      have hbn : MulOpposite.op b • n = b • n := ((mem_centralAnnSubmodule_iff R M).mp hn).2 b
      rw [mul_smul, ← hbn, smul_comm, ha n hn, smul_zero])

@[simp]
theorem mem_annRingTwoSidedIdeal_iff {I : TwoSidedIdeal R} {r : R} :
    r ∈ annRingTwoSidedIdeal R M I ↔ ∀ n ∈ centralAnnSubmodule R M I, r • n = 0 := by
  simp [annRingTwoSidedIdeal]

/-- The intersection `J ∩ Z(R)` viewed as a `Z(R)`-submodule of `J = \mathrm{Ann}_R N`. -/
@[expose, nolint defsWithUnderscore]
def annIdealCenter (I : TwoSidedIdeal R) :
    Submodule (Subring.center R) (idealCenterSubmodule (annRingTwoSidedIdeal R M I)) :=
  centerSubmodule (annRingTwoSidedIdeal R M I)

/-- Definitional unfolding of `annIdealCenter R M I`. -/
theorem annIdealCenter_def (I : TwoSidedIdeal R) :
    annIdealCenter R M I = centerSubmodule (annRingTwoSidedIdeal R M I) :=
  rfl

end Submodules

end Papers.arxiv_2606_04726
