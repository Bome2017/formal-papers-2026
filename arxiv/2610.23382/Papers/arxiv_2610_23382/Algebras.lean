module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev,
   Zarina Shermatova, "Quasi-derivations of the (extended) Schrödinger--Witt algebras",
   arXiv:2610.23382, https://arxiv.org/abs/2610.23382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_23382/README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The (Extended) Schrödinger–Witt Algebras and Their Gradings

This module constructs the Schrödinger–Witt Lie algebras $\mathrm{SV}(\varepsilon)$ and the
extended Schrödinger–Witt Lie algebras $\mathrm{ESV}(\varepsilon)$ over $\mathbb{C}$ for
$\varepsilon \in \{0, \tfrac{1}{2}\}$, establishes their $\tfrac{1}{2}\mathbb{Z} \times
\mathbb{Z}_2$ Lie algebra gradings, defines the outer derivations $D_1, D_2, D_3$ of
$\mathrm{SV}(\varepsilon)$, and proves perfectness and the center formulas for both families in
standard Lean axioms.

## Main declarations

* `ShiftParam`, `ShiftedInt`, `GradingGroup`: shift parameter $\varepsilon \in \{0, \tfrac{1}{2}\}$,
  coset $\varepsilon + \mathbb{Z} \subset \mathbb{C}$, and grading group
  $G = \tfrac{1}{2}\mathbb{Z} \times \mathbb{Z}_2$.
* `ExtSchrodingerWitt`, `esvBasis`, `esvGrading`: extended Schrödinger–Witt Lie algebra
  $\mathrm{ESV}(\varepsilon)$, canonical basis $\{L_m, M_m, N_m, Y_n\}$, and `GradedLieAlgebra`.
* `esv_derivedSeries_one_eq_top`, `esv_center_eq_bot`: perfectness and trivial center of
  $\mathrm{ESV}(\varepsilon)$.
* `SchrodingerWitt`, `svBasis`, `svToESV`, `svGrading`: Schrödinger–Witt Lie algebra
  $\mathrm{SV}(\varepsilon)$, embedding into $\mathrm{ESV}(\varepsilon)$, and `GradedLieAlgebra`.
* `svD1`, `svD2`, `svD3`, `svToESV_svD3`: outer derivations of $\mathrm{SV}(\varepsilon)$ and
  compatibility of $D_3$ with $\mathrm{ad}_{N_0}$.
* `sv_derivedSeries_one_eq_top`, `sv_center_eq_span_svM_zero`: perfectness of
  $\mathrm{SV}(\varepsilon)$ and $Z(\mathrm{SV}(\varepsilon)) = \mathrm{Span}_{\mathbb{C}}\{M_0\}$.

## Source correspondence

* Section 2: definition of $\mathrm{SV}(\varepsilon)$, $G$-grading, perfectness and center, outer
  derivations $D_1, D_2, D_3$, and inner derivation formulas.
* Section 3: definition of $\mathrm{ESV}(\varepsilon)$, $G$-grading, subalgebra embedding
  $\mathrm{SV}(\varepsilon) \hookrightarrow \mathrm{ESV}(\varepsilon)$, perfectness, and center.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_23382

/-! ### 1. Shift Parameter, Shifted Integer Coset, and Grading Group -/

/-- Shift parameter $\varepsilon \in \{0, 1/2\}$ indexing the twisted and original algebras. -/
abbrev ShiftParam : Type := {ε : ℂ // ε = 0 ∨ ε = 1 / 2}
/-- The zero shift parameter $\varepsilon = 0$ corresponding to the twisted algebras. -/
def shiftZero : ShiftParam := ⟨0, Or.inl rfl⟩
/-- The half-integer shift parameter $\varepsilon = 1/2$ corresponding to the original algebras. -/
noncomputable def shiftHalf : ShiftParam := ⟨1 / 2, Or.inr rfl⟩
/-- The underlying complex value of `shiftZero` is `0`. -/
@[simp] theorem coe_shiftZero : (shiftZero : ℂ) = 0 := rfl
/-- The underlying complex value of `shiftHalf` is `1 / 2`. -/
@[simp] theorem coe_shiftHalf : (shiftHalf : ℂ) = 1 / 2 := rfl
/-- Every `ShiftParam` equals either `shiftZero` or `shiftHalf`. -/
theorem shiftParam_eq_zero_or_half (ε : ShiftParam) : ε = shiftZero ∨ ε = shiftHalf := by
  rcases ε with ⟨_, rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl]

/-- The shifted integer coset $\varepsilon + \mathbb{Z} \subset \mathbb{C}$ indexing $Y_n$. -/
abbrev ShiftedInt (ε : ShiftParam) : Type := {n : ℂ // ∃ k : ℤ, n = (ε : ℂ) + (k : ℂ)}
/-- Construct an element of $\varepsilon + \mathbb{Z}$ from its offset $k \in \mathbb{Z}$. -/
noncomputable def mkShiftedInt (ε : ShiftParam) (k : ℤ) : ShiftedInt ε :=
  ⟨(ε : ℂ) + (k : ℂ), ⟨k, rfl⟩⟩
/-- Complex coercion of `mkShiftedInt ε k` is `(ε : ℂ) + (k : ℂ)`. -/
@[simp] theorem val_mkShiftedInt (ε : ShiftParam) (k : ℤ) :
    ((mkShiftedInt ε k : ShiftedInt ε) : ℂ) = (ε : ℂ) + (k : ℂ) := rfl
/-- `mkShiftedInt ε` is injective on `ℤ`. -/
theorem mkShiftedInt_injective (ε : ShiftParam) : Function.Injective (mkShiftedInt ε) :=
  fun _ _ h ↦ Int.cast_injective (add_left_cancel (congrArg Subtype.val h))

/-- Canonical bijection between `ℤ` and the shifted coset `ShiftedInt ε`. -/
noncomputable def shiftedIntEquiv (ε : ShiftParam) : ℤ ≃ ShiftedInt ε where
  toFun := mkShiftedInt ε
  invFun n := n.2.choose
  left_inv k := by
    exact mkShiftedInt_injective ε (Subtype.ext (mkShiftedInt ε k).2.choose_spec.symm)
  right_inv n := by exact Subtype.ext n.2.choose_spec.symm

/-- Applying `shiftedIntEquiv ε` coincides with `mkShiftedInt ε`. -/
@[simp] theorem shiftedIntEquiv_apply (ε : ShiftParam) (k : ℤ) :
    shiftedIntEquiv ε k = mkShiftedInt ε k := rfl

/-- Translate an element of $\varepsilon + \mathbb{Z}$ by an integer $m \in \mathbb{Z}$. -/
noncomputable def shiftByInt {ε : ShiftParam} (m : ℤ) (n : ShiftedInt ε) : ShiftedInt ε :=
  ⟨(m : ℂ) + (n : ℂ), by rcases n.2 with ⟨k, hk⟩; exact ⟨m + k, by push_cast; rw [hk]; ring⟩⟩
/-- Complex value of `shiftByInt m n` is `(m : ℂ) + (n : ℂ)`. -/
@[simp] theorem val_shiftByInt {ε : ShiftParam} (m : ℤ) (n : ShiftedInt ε) :
    ((shiftByInt m n : ShiftedInt ε) : ℂ) = (m : ℂ) + (n : ℂ) := rfl
/-- Shifting by `0 : ℤ` is the identity on `ShiftedInt ε`. -/
@[simp] theorem shiftByInt_zero {ε : ShiftParam} (n : ShiftedInt ε) : shiftByInt 0 n = n := by
  ext; simp
/-- Shifting by `m₁ + m₂` equals shifting successively by `m₂` and then `m₁`. -/
theorem shiftByInt_add {ε : ShiftParam} (m₁ m₂ : ℤ) (n : ShiftedInt ε) :
    shiftByInt (m₁ + m₂) n = shiftByInt m₁ (shiftByInt m₂ n) := by
  ext; simp [val_shiftByInt]; ring
/-- Successive integer shifts combine additively. -/
@[simp] theorem shiftByInt_shiftByInt {ε : ShiftParam} (m₁ m₂ : ℤ) (n : ShiftedInt ε) :
    shiftByInt m₁ (shiftByInt m₂ n) = shiftByInt (m₁ + m₂) n := (shiftByInt_add m₁ m₂ n).symm
/-- For fixed `n : ShiftedInt ε`, shifting `n` by `m : ℤ` is injective in `m`. -/
theorem shiftByInt_injective_left {ε : ShiftParam} (n : ShiftedInt ε) :
    Function.Injective (fun m : ℤ ↦ shiftByInt m n) :=
  fun _ _ h ↦ Int.cast_injective (add_right_cancel (congrArg Subtype.val h))
/-- For fixed `m : ℤ`, `shiftByInt m` is injective on `ShiftedInt ε`. -/
theorem shiftByInt_injective_right {ε : ShiftParam} (m : ℤ) :
    Function.Injective (shiftByInt m : ShiftedInt ε → ShiftedInt ε) :=
  fun _ _ h ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val h))

/-- Negation on the coset $\varepsilon + \mathbb{Z}$ for $\varepsilon \in \{0, 1/2\}$. -/
noncomputable instance instNegShiftedInt {ε : ShiftParam} : Neg (ShiftedInt ε) where
  neg s := ⟨-(s : ℂ), by
    rcases s.2 with ⟨k, hk⟩; rcases shiftParam_eq_zero_or_half ε with rfl | rfl
    · exact ⟨-k, by push_cast; rw [hk]; simp⟩
    · exact ⟨-1 - k, by push_cast; rw [hk, coe_shiftHalf]; ring⟩⟩
/-- Complex value of `-s` in `ShiftedInt ε` is `-(s : ℂ)`. -/
@[simp] theorem val_neg_shiftedInt {ε : ShiftParam} (s : ShiftedInt ε) :
    ((-s : ShiftedInt ε) : ℂ) = -(s : ℂ) := rfl
/-- Negation on `ShiftedInt ε` is involutive. -/
noncomputable instance instInvolutiveNegShiftedInt {ε : ShiftParam} :
    InvolutiveNeg (ShiftedInt ε) where neg_neg s := by ext; simp

/-- Sum of two elements of $\varepsilon + \mathbb{Z}$ as an integer in $\mathbb{Z}$. -/
noncomputable def addShiftedInt {ε : ShiftParam} (m n : ShiftedInt ε) : ℤ :=
  (if (ε : ℂ) = 0 then 0 else 1) + (shiftedIntEquiv ε).symm m + (shiftedIntEquiv ε).symm n

/-- Casting `addShiftedInt m n` to `ℂ` yields `(m : ℂ) + (n : ℂ)`. -/
@[simp] theorem cast_addShiftedInt {ε : ShiftParam} (m n : ShiftedInt ε) :
    ((addShiftedInt m n : ℤ) : ℂ) = (m : ℂ) + (n : ℂ) := by
  have hm : (m : ℂ) = (ε : ℂ) + (((shiftedIntEquiv ε).symm m : ℤ) : ℂ) :=
    congrArg Subtype.val ((shiftedIntEquiv ε).apply_symm_apply m).symm
  have hn : (n : ℂ) = (ε : ℂ) + (((shiftedIntEquiv ε).symm n : ℤ) : ℂ) :=
    congrArg Subtype.val ((shiftedIntEquiv ε).apply_symm_apply n).symm
  unfold addShiftedInt; rcases shiftParam_eq_zero_or_half ε with rfl | rfl
  · simp [hm, hn]
  · have hne : ((shiftHalf : ℂ) = 0) = False := eq_false (by norm_num [coe_shiftHalf])
    simp only [hne, ite_false]; push_cast; rw [hm, hn, coe_shiftHalf]; ring

/-- `addShiftedInt` is commutative. -/
theorem addShiftedInt_comm {ε : ShiftParam} (m n : ShiftedInt ε) :
    addShiftedInt m n = addShiftedInt n m := Int.cast_injective (α := ℂ) (by simp [add_comm])
/-- Adding `s` and `-s` in `ShiftedInt ε` yields `0 : ℤ`. -/
@[simp] theorem addShiftedInt_neg_self {ε : ShiftParam} (s : ShiftedInt ε) :
    addShiftedInt s (-s) = 0 := Int.cast_injective (α := ℂ) (by simp)
/-- `addShiftedInt` commutes with `shiftByInt` in the first argument. -/
@[simp] theorem addShiftedInt_shiftByInt_left {ε : ShiftParam} (k : ℤ) (m n : ShiftedInt ε) :
    addShiftedInt (shiftByInt k m) n = k + addShiftedInt m n :=
  Int.cast_injective (α := ℂ) (by push_cast; simp [add_assoc])
/-- `addShiftedInt` commutes with `shiftByInt` in the second argument. -/
@[simp] theorem addShiftedInt_shiftByInt_right {ε : ShiftParam} (m : ShiftedInt ε) (k : ℤ)
    (n : ShiftedInt ε) : addShiftedInt m (shiftByInt k n) = k + addShiftedInt m n :=
  Int.cast_injective (α := ℂ) (by push_cast; simp; ring)
/-- Twice an element of $\varepsilon + \mathbb{Z}$ as an integer in $\mathbb{Z}$. -/
noncomputable def twoMulShiftedInt {ε : ShiftParam} (n : ShiftedInt ε) : ℤ := addShiftedInt n n
/-- Casting `twoMulShiftedInt n` to `ℂ` yields `2 * (n : ℂ)`. -/
@[simp] theorem cast_twoMulShiftedInt {ε : ShiftParam} (n : ShiftedInt ε) :
    ((twoMulShiftedInt n : ℤ) : ℂ) = 2 * (n : ℂ) := by simp [twoMulShiftedInt, two_mul]
/-- Shifting `n` by `addShiftedInt r (-n)` recovers `r`. -/
@[simp] theorem shiftByInt_addShiftedInt_neg {ε : ShiftParam} (r n : ShiftedInt ε) :
    shiftByInt (addShiftedInt r (-n)) n = r := by ext; simp

/-- For any complex number `z`, there exists `n : ShiftedInt ε` with `(n : ℂ) ≠ z`. -/
theorem exists_shiftedInt_ne (ε : ShiftParam) (z : ℂ) : ∃ n : ShiftedInt ε, (n : ℂ) ≠ z := by
  by_cases h : (mkShiftedInt ε 0 : ℂ) = z
  · refine ⟨mkShiftedInt ε 1, fun h1 ↦ ?_⟩
    have hc : (ε : ℂ) + 0 = (ε : ℂ) + 1 := by simpa using h.trans h1.symm
    norm_num at hc
  · exact ⟨mkShiftedInt ε 0, h⟩

/-- Every coset `ShiftedInt ε` contains at least two distinct elements. -/
theorem exists_two_shiftedInt (ε : ShiftParam) : ∃ m n : ShiftedInt ε, m ≠ n :=
  ⟨mkShiftedInt ε 0, mkShiftedInt ε 1, fun h ↦ by have := mkShiftedInt_injective ε h; omega⟩

/-- For any `r : ShiftedInt ε`, there exists `n : ShiftedInt ε` with `(r : ℂ) ≠ 3 * (n : ℂ)`. -/
theorem exists_shiftedInt_three_mul_ne {ε : ShiftParam} (r : ShiftedInt ε) :
    ∃ n : ShiftedInt ε, (r : ℂ) ≠ 3 * (n : ℂ) := by
  by_cases h : (r : ℂ) = 3 * (mkShiftedInt ε 0 : ℂ)
  · refine ⟨mkShiftedInt ε 1, fun h1 ↦ ?_⟩
    have hc : 3 * ((ε : ℂ) + 0) = 3 * ((ε : ℂ) + 1) := by simpa using h.symm.trans h1
    have h0 : (0 : ℂ) = 3 := by
      calc (0 : ℂ) = 3 * ((ε : ℂ) + 0) - 3 * (ε : ℂ) := by ring
        _ = 3 * ((ε : ℂ) + 1) - 3 * (ε : ℂ) := by rw [hc]
        _ = 3 := by ring
    norm_num at h0
  · exact ⟨mkShiftedInt ε 0, h⟩

/-- Any two elements `r, n : ShiftedInt ε` differ by an integer shift. -/
theorem exists_int_add_shiftedInt_eq {ε : ShiftParam} (r n : ShiftedInt ε) :
    ∃ m : ℤ, shiftByInt m n = r := ⟨addShiftedInt r (-n), shiftByInt_addShiftedInt_neg r n⟩

/-- Every integer `k : ℤ` is `addShiftedInt m n` for two distinct `m, n : ShiftedInt ε`. -/
theorem exists_pair_shiftedInt_sum_eq (ε : ShiftParam) (k : ℤ) :
    ∃ m n : ShiftedInt ε, m ≠ n ∧ addShiftedInt m n = k := by
  let t : ℤ := if (ε : ℂ) = 0 then 0 else 1
  let a : ℤ := if k - t = 0 then 1 else 0; let b : ℤ := k - t - a
  have hab : a ≠ b := by dsimp [a, b]; split_ifs <;> omega
  refine ⟨mkShiftedInt ε a, mkShiftedInt ε b, fun h ↦ hab (mkShiftedInt_injective ε h), ?_⟩
  apply Int.cast_injective (α := ℂ); rw [cast_addShiftedInt, val_mkShiftedInt, val_mkShiftedInt]
  have hab_sum : (a : ℂ) + (b : ℂ) = (k : ℂ) - (t : ℂ) := by
    exact_mod_cast (show a + b = k - t by dsimp [b]; ring)
  have ht : (t : ℂ) = 2 * (ε : ℂ) := by
    rcases shiftParam_eq_zero_or_half ε with rfl | rfl <;> simp [t]
  calc (ε : ℂ) + (a : ℂ) + ((ε : ℂ) + (b : ℂ)) = 2 * (ε : ℂ) + ((a : ℂ) + (b : ℂ)) := by ring
    _ = (t : ℂ) + ((k : ℂ) - (t : ℂ)) := by rw [← ht, hab_sum]
    _ = (k : ℂ) := by ring

/-- The additive subgroup $\tfrac{1}{2}\mathbb{Z} \subset \mathbb{C}$. -/
abbrev HalfInt : Type := ↥(AddSubgroup.zmultiples (1 / 2 : ℂ))
/-- The grading group $G = \tfrac{1}{2}\mathbb{Z} \times \mathbb{Z}_2$. -/
abbrev GradingGroup : Type := HalfInt × ZMod 2

/-- Canonical additive embedding $\mathbb{Z} \hookrightarrow \tfrac{1}{2}\mathbb{Z}$. -/
noncomputable def intToHalfInt : ℤ →+ HalfInt where
  toFun m := ⟨(m : ℂ), AddSubgroup.mem_zmultiples_iff.mpr ⟨2 * m, by
    rw [zsmul_eq_mul]; push_cast; ring⟩⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; push_cast; rfl
/-- Complex value of `intToHalfInt m` is `(m : ℂ)`. -/
@[simp] theorem val_intToHalfInt (m : ℤ) : ((intToHalfInt m : HalfInt) : ℂ) = (m : ℂ) := rfl
/-- `intToHalfInt` is injective. -/
theorem intToHalfInt_injective : Function.Injective intToHalfInt :=
  fun _ _ h ↦ Int.cast_injective (congrArg Subtype.val h)

/-- Inclusion of $\varepsilon + \mathbb{Z}$ into $\tfrac{1}{2}\mathbb{Z}$. -/
noncomputable def shiftedToHalfInt {ε : ShiftParam} (s : ShiftedInt ε) : HalfInt :=
  ⟨(s : ℂ), by
    rcases s.2 with ⟨k, hk⟩; rcases shiftParam_eq_zero_or_half ε with rfl | rfl
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨2 * k, by
        rw [zsmul_eq_mul, hk, coe_shiftZero]; push_cast; ring⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1 + 2 * k, by
        rw [zsmul_eq_mul, hk, coe_shiftHalf]; push_cast; ring⟩⟩
/-- Complex value of `shiftedToHalfInt s` is `(s : ℂ)`. -/
@[simp] theorem val_shiftedToHalfInt {ε : ShiftParam} (s : ShiftedInt ε) :
    ((shiftedToHalfInt s : HalfInt) : ℂ) = (s : ℂ) := rfl
/-- `shiftedToHalfInt` is injective. -/
theorem shiftedToHalfInt_injective {ε : ShiftParam} :
    Function.Injective (shiftedToHalfInt (ε := ε)) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
/-- `shiftedToHalfInt` intertwines `shiftByInt` with addition by `intToHalfInt`. -/
@[simp] theorem shiftedToHalfInt_shiftByInt {ε : ShiftParam} (m : ℤ) (s : ShiftedInt ε) :
    shiftedToHalfInt (shiftByInt m s) = intToHalfInt m + shiftedToHalfInt s := by ext; simp
/-- Adding two `shiftedToHalfInt` elements yields `intToHalfInt` of their `addShiftedInt`. -/
@[simp] theorem shiftedToHalfInt_add_shiftedToHalfInt {ε : ShiftParam} (m n : ShiftedInt ε) :
    shiftedToHalfInt m + shiftedToHalfInt n = intToHalfInt (addShiftedInt m n) := by ext; simp

/-- Even degree $(j, \bar{0}) \in G$ for $j \in \mathbb{Z}$. -/
noncomputable def evenDeg (j : ℤ) : GradingGroup := (intToHalfInt j, 0)

/-- Odd degree $(s, \bar{1}) \in G$ for $s \in \varepsilon + \mathbb{Z}$. -/
noncomputable def oddDeg {ε : ShiftParam} (s : ShiftedInt ε) : GradingGroup :=
  (shiftedToHalfInt s, 1)

/-- Sum of two even degrees in `GradingGroup`. -/
@[simp] theorem evenDeg_add_evenDeg (i j : ℤ) : evenDeg i + evenDeg j = evenDeg (i + j) := by
  ext <;> simp [evenDeg]
/-- Sum of an even degree and an odd degree in `GradingGroup`. -/
@[simp] theorem evenDeg_add_oddDeg {ε : ShiftParam} (m : ℤ) (s : ShiftedInt ε) :
    evenDeg m + oddDeg s = oddDeg (shiftByInt m s) := by ext <;> simp [evenDeg, oddDeg]
/-- Sum of an odd degree and an even degree in `GradingGroup`. -/
@[simp] theorem oddDeg_add_evenDeg {ε : ShiftParam} (s : ShiftedInt ε) (m : ℤ) :
    oddDeg s + evenDeg m = oddDeg (shiftByInt m s) := by ext <;> simp [evenDeg, oddDeg, add_comm]
/-- Sum of two odd degrees in `GradingGroup` is the even degree of `addShiftedInt m n`. -/
@[simp] theorem oddDeg_add_oddDeg {ε : ShiftParam} (m n : ShiftedInt ε) :
    oddDeg m + oddDeg n = evenDeg (addShiftedInt m n) := by
  refine Prod.ext (by simp [oddDeg, evenDeg]) ?_; change (1 : ZMod 2) + 1 = 0; decide

/-- `evenDeg` is injective. -/
theorem evenDeg_injective : Function.Injective evenDeg :=
  fun _ _ h ↦ intToHalfInt_injective (congrArg Prod.fst h)
/-- `oddDeg` is injective. -/
theorem oddDeg_injective {ε : ShiftParam} : Function.Injective (oddDeg (ε := ε)) :=
  fun _ _ h ↦ shiftedToHalfInt_injective (congrArg Prod.fst h)
/-- No even degree equals an odd degree in `GradingGroup`. -/
theorem evenDeg_ne_oddDeg {ε : ShiftParam} (j : ℤ) (s : ShiftedInt ε) : evenDeg j ≠ oddDeg s :=
  fun h ↦ zero_ne_one (congrArg Prod.snd h)

/-! ### 2. Extended Schrödinger–Witt Algebra `ESV(ε)` -/

/-- Canonical basis index set of $\mathrm{ESV}(\varepsilon)$: $L_m, M_m, N_m$ and $Y_n$. -/
inductive ESVBasisIdx (ε : ShiftParam) : Type
  | L (m : ℤ) | M (m : ℤ) | N (m : ℤ) | Y (n : ShiftedInt ε)

/-- The extended Schrödinger–Witt Lie algebra $\mathrm{ESV}(\varepsilon)$ over $\mathbb{C}$. -/
@[ext]
structure ExtSchrodingerWitt (ε : ShiftParam) : Type where
  /-- Underlying finitely supported coordinates on the canonical basis. -/
  toFinsupp : ESVBasisIdx ε →₀ ℂ

/-- Zero element of `ExtSchrodingerWitt ε`. -/
instance instZeroExtSchrodingerWitt {ε : ShiftParam} : Zero (ExtSchrodingerWitt ε) := ⟨⟨0⟩⟩
/-- Addition on `ExtSchrodingerWitt ε`. -/
noncomputable instance instAddExtSchrodingerWitt {ε : ShiftParam} :
    Add (ExtSchrodingerWitt ε) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
/-- Negation on `ExtSchrodingerWitt ε`. -/
noncomputable instance instNegExtSchrodingerWitt {ε : ShiftParam} :
    Neg (ExtSchrodingerWitt ε) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
/-- Subtraction on `ExtSchrodingerWitt ε`. -/
noncomputable instance instSubExtSchrodingerWitt {ε : ShiftParam} :
    Sub (ExtSchrodingerWitt ε) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
/-- Complex scalar multiplication on `ExtSchrodingerWitt ε`. -/
noncomputable instance instSMulComplexExtSchrodingerWitt {ε : ShiftParam} :
    SMul ℂ (ExtSchrodingerWitt ε) := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩

/-- Abelian group structure on `ExtSchrodingerWitt ε`. -/
noncomputable instance instAddCommGroupExtSchrodingerWitt {ε : ShiftParam} :
    AddCommGroup (ExtSchrodingerWitt ε) :=
  { add_assoc := fun a b c ↦ by exact ExtSchrodingerWitt.ext (add_assoc a.1 b.1 c.1),
    zero_add := fun a ↦ by exact ExtSchrodingerWitt.ext (zero_add a.1),
    add_zero := fun a ↦ by exact ExtSchrodingerWitt.ext (add_zero a.1),
    nsmul := fun n a ↦ ⟨n • a.1⟩, zsmul := fun n a ↦ ⟨n • a.1⟩,
    nsmul_zero := fun a ↦ by exact ExtSchrodingerWitt.ext (zero_nsmul a.1),
    nsmul_succ := fun n a ↦ by exact ExtSchrodingerWitt.ext (succ_nsmul a.1 n),
    zsmul_zero' := fun a ↦ by exact ExtSchrodingerWitt.ext (zero_zsmul a.1),
    zsmul_succ' := fun n a ↦ by exact ExtSchrodingerWitt.ext (SubNegMonoid.zsmul_succ' n a.1),
    zsmul_neg' := fun n a ↦ by exact ExtSchrodingerWitt.ext (SubNegMonoid.zsmul_neg' n a.1),
    sub_eq_add_neg := fun a b ↦ by exact ExtSchrodingerWitt.ext (sub_eq_add_neg a.1 b.1),
    neg_add_cancel := fun a ↦ by exact ExtSchrodingerWitt.ext (neg_add_cancel a.1),
    add_comm := fun a b ↦ by exact ExtSchrodingerWitt.ext (add_comm a.1 b.1) }
/-- Complex vector space structure on `ExtSchrodingerWitt ε`. -/
noncomputable instance instModuleComplexExtSchrodingerWitt {ε : ShiftParam} :
    Module ℂ (ExtSchrodingerWitt ε) :=
  { one_smul := fun a ↦ by exact ExtSchrodingerWitt.ext (one_smul ℂ a.1),
    mul_smul := fun c d a ↦ by exact ExtSchrodingerWitt.ext (mul_smul c d a.1),
    smul_zero := fun c ↦ by exact ExtSchrodingerWitt.ext (smul_zero c),
    smul_add := fun c a b ↦ by exact ExtSchrodingerWitt.ext (smul_add c a.1 b.1),
    add_smul := fun c d a ↦ by exact ExtSchrodingerWitt.ext (add_smul c d a.1),
    zero_smul := fun a ↦ by exact ExtSchrodingerWitt.ext (zero_smul ℂ a.1) }

/-- Coordinate linear equivalence `ExtSchrodingerWitt ε ≃ₗ[ℂ] (ESVBasisIdx ε →₀ ℂ)`. -/
noncomputable def esvToFinsuppEquiv (ε : ShiftParam) :
    ExtSchrodingerWitt ε ≃ₗ[ℂ] (ESVBasisIdx ε →₀ ℂ) :=
  { toFun := ExtSchrodingerWitt.toFinsupp, invFun := fun f ↦ ⟨f⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Canonical basis $\{L_m, M_m, N_m, Y_n\}$ of `ExtSchrodingerWitt ε`. -/
noncomputable def esvBasis (ε : ShiftParam) :
    Module.Basis (ESVBasisIdx ε) ℂ (ExtSchrodingerWitt ε) :=
  Module.Basis.ofRepr (esvToFinsuppEquiv ε)

/-- Basis generator $L_m \in \mathrm{ESV}(\varepsilon)$ for $m \in \mathbb{Z}$. -/
noncomputable def esvL {ε : ShiftParam} (m : ℤ) : ExtSchrodingerWitt ε := esvBasis ε (.L m)
/-- Basis generator $M_m \in \mathrm{ESV}(\varepsilon)$ for $m \in \mathbb{Z}$. -/
noncomputable def esvM {ε : ShiftParam} (m : ℤ) : ExtSchrodingerWitt ε := esvBasis ε (.M m)
/-- Basis generator $N_m \in \mathrm{ESV}(\varepsilon)$ for $m \in \mathbb{Z}$. -/
noncomputable def esvN {ε : ShiftParam} (m : ℤ) : ExtSchrodingerWitt ε := esvBasis ε (.N m)
/-- Odd basis generator $Y_n \in \mathrm{ESV}(\varepsilon)$ for $n \in \varepsilon + \mathbb{Z}$. -/
noncomputable def esvY {ε : ShiftParam} (n : ShiftedInt ε) : ExtSchrodingerWitt ε :=
  esvBasis ε (.Y n)

/-- The original extended Schrödinger–Witt Lie algebra $\mathrm{ESV}(\tfrac{1}{2})$. -/
abbrev OriginalExtSchrodingerWitt : Type := ExtSchrodingerWitt shiftHalf
/-- The twisted extended Schrödinger–Witt Lie algebra $\mathrm{ESV}(0)$. -/
abbrev TwistedExtSchrodingerWitt : Type := ExtSchrodingerWitt shiftZero

/-- Coordinates of `esvL m` in `esvBasis ε`. -/
@[simp] theorem esvBasis_repr_esvL {ε : ShiftParam} (m : ℤ) :
    (esvBasis ε).repr (esvL m) = Finsupp.single (.L m) 1 := (esvBasis ε).repr_self (.L m)
/-- Coordinates of `esvM m` in `esvBasis ε`. -/
@[simp] theorem esvBasis_repr_esvM {ε : ShiftParam} (m : ℤ) :
    (esvBasis ε).repr (esvM m) = Finsupp.single (.M m) 1 := (esvBasis ε).repr_self (.M m)
/-- Coordinates of `esvN m` in `esvBasis ε`. -/
@[simp] theorem esvBasis_repr_esvN {ε : ShiftParam} (m : ℤ) :
    (esvBasis ε).repr (esvN m) = Finsupp.single (.N m) 1 := (esvBasis ε).repr_self (.N m)
/-- Coordinates of `esvY n` in `esvBasis ε`. -/
@[simp] theorem esvBasis_repr_esvY {ε : ShiftParam} (n : ShiftedInt ε) :
    (esvBasis ε).repr (esvY n) = Finsupp.single (.Y n) 1 := (esvBasis ε).repr_self (.Y n)

/-- Every basis element `esvL m` is nonzero. -/
theorem esvL_ne_zero {ε : ShiftParam} (m : ℤ) : esvL (ε := ε) m ≠ 0 := (esvBasis ε).ne_zero (.L m)
/-- Every basis element `esvM m` is nonzero. -/
theorem esvM_ne_zero {ε : ShiftParam} (m : ℤ) : esvM (ε := ε) m ≠ 0 := (esvBasis ε).ne_zero (.M m)
/-- Every basis element `esvN m` is nonzero. -/
theorem esvN_ne_zero {ε : ShiftParam} (m : ℤ) : esvN (ε := ε) m ≠ 0 := (esvBasis ε).ne_zero (.N m)
/-- Every basis element `esvY n` is nonzero. -/
theorem esvY_ne_zero {ε : ShiftParam} (n : ShiftedInt ε) : esvY n ≠ 0 :=
  (esvBasis ε).ne_zero (.Y n)

/-- Defining values of the Lie bracket of `ExtSchrodingerWitt ε` on canonical basis indices. -/
noncomputable def esvBracketOnBasis {ε : ShiftParam} :
    ESVBasisIdx ε → ESVBasisIdx ε → ExtSchrodingerWitt ε
  | .L m, .L n => ((m : ℂ) - (n : ℂ)) • esvL (m + n)
  | .L m, .Y n => ((m : ℂ) / 2 - (n : ℂ)) • esvY (shiftByInt m n)
  | .Y n, .L m => ((n : ℂ) - (m : ℂ) / 2) • esvY (shiftByInt m n)
  | .L m, .M n => -(n : ℂ) • esvM (m + n)
  | .M n, .L m => (n : ℂ) • esvM (n + m)
  | .Y m, .Y n => ((m : ℂ) - (n : ℂ)) • esvM (addShiftedInt m n)
  | .L m, .N n => -(n : ℂ) • esvN (m + n)
  | .N n, .L m => (n : ℂ) • esvN (n + m)
  | .N m, .Y n => esvY (shiftByInt m n)
  | .Y n, .N m => -esvY (shiftByInt m n)
  | .N m, .M n => (2 : ℂ) • esvM (m + n)
  | .M n, .N m => -(2 : ℂ) • esvM (n + m)
  | _, _ => 0

/-- Complex-bilinear Lie bracket map on `ExtSchrodingerWitt ε`. -/
noncomputable def esvBracketBilin (ε : ShiftParam) :
    ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε :=
  (esvBasis ε).constr ℂ fun i ↦ (esvBasis ε).constr ℂ fun j ↦ esvBracketOnBasis i j

@[simp] private theorem esvBracketBilin_basis {ε : ShiftParam} (i j : ESVBasisIdx ε) :
    esvBracketBilin ε (esvBasis ε i) (esvBasis ε j) = esvBracketOnBasis i j := by
  simp [esvBracketBilin]
/-- Lie bracket on `ExtSchrodingerWitt ε`. -/
noncomputable instance instBracketExtSchrodingerWitt {ε : ShiftParam} :
    Bracket (ExtSchrodingerWitt ε) (ExtSchrodingerWitt ε) := ⟨fun x y ↦ esvBracketBilin ε x y⟩
private theorem esvBracket_def {ε : ShiftParam} (x y : ExtSchrodingerWitt ε) :
    ⁅x, y⁆ = esvBracketBilin ε x y := rfl

private theorem esvBracketOnBasis_skew {ε : ShiftParam} (i j : ESVBasisIdx ε) :
    esvBracketOnBasis i j + esvBracketOnBasis j i = 0 := by
  have hsmul {v : ExtSchrodingerWitt ε} {a b : ℂ} (h : a + b = 0) : a • v + b • v = 0 := by
    rw [← add_smul, h, zero_smul]
  rcases i with m | m | m | m <;> rcases j with n | n | n | n <;>
    simp only [esvBracketOnBasis, add_zero, add_neg_cancel, neg_add_cancel]
  · rw [Int.add_comm n m]; exact hsmul (by ring)
  · rw [Int.add_comm m n]; exact hsmul (by ring)
  · rw [Int.add_comm m n]; exact hsmul (by ring)
  · exact hsmul (by ring)
  · rw [Int.add_comm m n]; exact hsmul (by ring)
  · rw [Int.add_comm m n]; exact hsmul (by ring)
  · rw [Int.add_comm m n]; exact hsmul (by ring)
  · rw [Int.add_comm n m]; exact hsmul (by ring)
  · exact hsmul (by ring)
  · rw [addShiftedInt_comm n m]; exact hsmul (by ring)

private theorem esvBracket_add_swap {ε : ShiftParam} (x y : ExtSchrodingerWitt ε) :
    ⁅x, y⁆ + ⁅y, x⁆ = 0 := by
  let F := esvBracketBilin ε + (esvBracketBilin ε).flip
  have hF : F = 0 := (esvBasis ε).ext fun i ↦ (esvBasis ε).ext fun j ↦ by
    simp [F, esvBracketOnBasis_skew]
  simpa [F, esvBracket_def] using DFunLike.congr_fun (DFunLike.congr_fun hF x) y
private theorem esvBracket_skew {ε : ShiftParam} (x y : ExtSchrodingerWitt ε) : ⁅y, x⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_right (esvBracket_add_swap x y)
private noncomputable def esvJacobi {ε : ShiftParam} (x y z : ExtSchrodingerWitt ε) :
    ExtSchrodingerWitt ε := ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆
private theorem esvJacobi_cycle {ε : ShiftParam} (x y z : ExtSchrodingerWitt ε) :
    esvJacobi x y z = esvJacobi y z x := by simp only [esvJacobi]; abel
private theorem esvJacobi_swap {ε : ShiftParam} (x y z : ExtSchrodingerWitt ε) :
    esvJacobi y x z = -esvJacobi x y z := by
  simp only [esvJacobi]; rw [esvBracket_skew x z, esvBracket_skew z y, esvBracket_skew y x]
  simp only [esvBracket_def, map_neg]; abel
private def esvRank {ε : ShiftParam} : ESVBasisIdx ε → ℕ
  | .L _ => 0 | .M _ => 1 | .N _ => 2 | .Y _ => 3
private theorem esvSmul_triple_zero {ε : ShiftParam} (v : ExtSchrodingerWitt ε)
    {a b c : ℂ} (h : a + b + c = 0) : a • v + b • v + c • v = 0 := by
  rw [← add_smul, ← add_smul, h, zero_smul]
private theorem esvSmul_int_triple {ε : ShiftParam} (f : ℤ → ExtSchrodingerWitt ε) (a b c : ℤ)
    {x y z : ℂ} (h : x + y + z = 0) :
    x • f (a + (b + c)) + y • f (b + (c + a)) + z • f (c + (a + b)) = 0 := by
  rw [show a + (b + c) = a + b + c by ring, show b + (c + a) = a + b + c by ring,
      show c + (a + b) = a + b + c by ring]; exact esvSmul_triple_zero _ h

private theorem esvJacobi_basis_sorted {ε : ShiftParam} (i j k : ESVBasisIdx ε)
    (hij : esvRank i ≤ esvRank j) (hjk : esvRank j ≤ esvRank k) :
    esvJacobi (esvBasis ε i) (esvBasis ε j) (esvBasis ε k) = 0 := by
  rcases i with a | a | a | a <;> rcases j with b | b | b | b <;> rcases k with c | c | c | c <;>
    try (simp [esvRank] at hij hjk; done)
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      esvL, smul_smul]
    exact esvSmul_int_triple (fun m ↦ esvBasis ε (.L m)) a b c (by push_cast; ring)
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      esvL, esvM, smul_smul]
    exact esvSmul_int_triple (fun m ↦ esvBasis ε (.M m)) a b c (by push_cast; ring)
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      esvL, esvN, smul_smul]
    exact esvSmul_int_triple (fun m ↦ esvBasis ε (.N m)) a b c (by push_cast; ring)
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      esvL, esvY, smul_smul, shiftByInt_shiftByInt, val_shiftByInt]
    rw [show b + a = a + b by ring]; exact esvSmul_triple_zero _ (by push_cast; ring)
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis, esvM]
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      esvM, esvN, smul_smul]
    exact esvSmul_int_triple (fun m ↦ esvBasis ε (.M m)) a b c (by push_cast; ring)
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis, esvM, esvY]
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis, esvN]
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      esvN, esvY, shiftByInt_shiftByInt, val_shiftByInt]
    rw [show b + a = a + b by ring, ← neg_one_smul ℂ (esvBasis ε _), smul_smul]
    exact esvSmul_triple_zero _ (by ring)
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      esvM, esvY, smul_smul, addShiftedInt_shiftByInt_right, val_shiftByInt]
    rw [addShiftedInt_comm c b]; exact esvSmul_triple_zero _ (by simp [cast_addShiftedInt]; ring)
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis]
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis, esvM]
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis]
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      map_zero, esvM, smul_smul]
    rw [zero_add, show b + (c + a) = a + b + c by ring, show c + (a + b) = a + b + c by ring,
      ← add_smul]
    norm_num
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis, esvM, esvY]
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis, esvM]
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis]
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_neg,
      map_zero, esvY, shiftByInt_shiftByInt]
    rw [show b + a = a + b by ring]; abel
  · simp only [esvJacobi, esvBracket_def, esvBracketBilin_basis, esvBracketOnBasis, map_smul,
      map_neg, esvM, esvY, smul_smul, addShiftedInt_shiftByInt_right, val_shiftByInt]
    rw [← neg_smul, addShiftedInt_comm c b]
    exact esvSmul_triple_zero _ (by ring)
  · simp [esvJacobi, esvBracket_def, esvBracketOnBasis, esvM]

private theorem esvJacobi_basis {ε : ShiftParam} (i j k : ESVBasisIdx ε) :
    esvJacobi (esvBasis ε i) (esvBasis ε j) (esvBasis ε k) = 0 := by
  rcases le_total (esvRank i) (esvRank j) with hij | hji
  · rcases le_total (esvRank j) (esvRank k) with hjk | hkj
    · exact esvJacobi_basis_sorted i j k hij hjk
    · rcases le_total (esvRank i) (esvRank k) with hik | hki
      · rw [esvJacobi_cycle, esvJacobi_swap, esvJacobi_cycle, esvJacobi_cycle,
            esvJacobi_basis_sorted i k j hik hkj, neg_zero]
      · rw [esvJacobi_cycle, esvJacobi_cycle, esvJacobi_basis_sorted k i j hki hij]
  · rw [esvJacobi_swap, neg_eq_zero]
    rcases le_total (esvRank i) (esvRank k) with hik | hki
    · exact esvJacobi_basis_sorted j i k hji hik
    · rcases le_total (esvRank j) (esvRank k) with hjk | hkj
      · rw [esvJacobi_cycle, esvJacobi_swap, esvJacobi_cycle, esvJacobi_cycle,
            esvJacobi_basis_sorted j k i hjk hki, neg_zero]
      · rw [esvJacobi_cycle, esvJacobi_cycle, esvJacobi_basis_sorted k j i hkj hji]

private theorem esvJacobi_eq_zero {ε : ShiftParam} (x y z : ExtSchrodingerWitt ε) :
    esvJacobi x y z = 0 := by
  have stepZ (i j : ESVBasisIdx ε) (w : ExtSchrodingerWitt ε) :
      esvJacobi (esvBasis ε i) (esvBasis ε j) w = 0 := by
    let Lz := (esvBracketBilin ε (esvBasis ε i)).comp (esvBracketBilin ε (esvBasis ε j)) +
      (esvBracketBilin ε (esvBasis ε j)).comp ((esvBracketBilin ε).flip (esvBasis ε i)) +
      (esvBracketBilin ε).flip (esvBracketBilin ε (esvBasis ε i) (esvBasis ε j))
    have hLz : Lz = 0 := (esvBasis ε).ext fun k ↦ by
      simpa [Lz, esvJacobi, esvBracket_def] using esvJacobi_basis i j k
    simpa [Lz, esvJacobi, esvBracket_def] using DFunLike.congr_fun hLz w
  have stepY (i : ESVBasisIdx ε) (v w : ExtSchrodingerWitt ε) :
      esvJacobi (esvBasis ε i) v w = 0 := by
    let Ly := (esvBracketBilin ε (esvBasis ε i)).comp ((esvBracketBilin ε).flip w) +
      (esvBracketBilin ε).flip (esvBracketBilin ε w (esvBasis ε i)) +
      (esvBracketBilin ε w).comp (esvBracketBilin ε (esvBasis ε i))
    have hLy : Ly = 0 := (esvBasis ε).ext fun j ↦ by
      simpa [Ly, esvJacobi, esvBracket_def] using stepZ i j w
    simpa [Ly, esvJacobi, esvBracket_def] using DFunLike.congr_fun hLy v
  let Lx := (esvBracketBilin ε).flip (esvBracketBilin ε y z) +
    (esvBracketBilin ε y).comp (esvBracketBilin ε z) +
    (esvBracketBilin ε z).comp ((esvBracketBilin ε).flip y)
  have hLx : Lx = 0 := (esvBasis ε).ext fun i ↦ by
    simpa [Lx, esvJacobi, esvBracket_def] using stepY i y z
  simpa [Lx, esvJacobi, esvBracket_def] using DFunLike.congr_fun hLx x

/-- Lie ring structure on `ExtSchrodingerWitt ε`. -/
noncomputable instance instLieRingExtSchrodingerWitt {ε : ShiftParam} :
    LieRing (ExtSchrodingerWitt ε) where
  add_lie _ _ _ := by simp [esvBracket_def]
  lie_add _ _ _ := by simp [esvBracket_def]
  lie_self x := by
    have h2 : (2 : ℂ) • ⁅x, x⁆ = 0 := by rw [two_smul]; exact esvBracket_add_swap x x
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  leibniz_lie x y z := by
    have hj := esvJacobi_eq_zero x y z; simp only [esvJacobi] at hj
    have h1 : ⁅y, ⁅z, x⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by
      rw [esvBracket_skew x z]; exact map_neg (esvBracketBilin ε y) ⁅x, z⁆
    rw [h1, esvBracket_skew ⁅x, y⁆ z] at hj; exact eq_of_sub_eq_zero (by rw [← hj]; abel)
/-- Complex Lie algebra structure on `ExtSchrodingerWitt ε`. -/
noncomputable instance instLieAlgebraExtSchrodingerWitt {ε : ShiftParam} :
    LieAlgebra ℂ (ExtSchrodingerWitt ε) where lie_smul _ _ _ := by simp [esvBracket_def]

/-- Bracket `[L_m, L_n] = (m - n) L_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_L_L {ε : ShiftParam} (m n : ℤ) :
    ⁅esvL (ε := ε) m, esvL (ε := ε) n⁆ = ((m : ℂ) - (n : ℂ)) • esvL (m + n) :=
  esvBracketBilin_basis (.L m) (.L n)
/-- Bracket `[L_m, Y_n] = (m/2 - n) Y_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_L_Y {ε : ShiftParam} (m : ℤ) (n : ShiftedInt ε) :
    ⁅esvL (ε := ε) m, esvY n⁆ = ((m : ℂ) / 2 - (n : ℂ)) • esvY (shiftByInt m n) :=
  esvBracketBilin_basis (.L m) (.Y n)
/-- Bracket `[Y_n, L_m] = (n - m/2) Y_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_Y_L {ε : ShiftParam} (n : ShiftedInt ε) (m : ℤ) :
    ⁅esvY n, esvL (ε := ε) m⁆ = ((n : ℂ) - (m : ℂ) / 2) • esvY (shiftByInt m n) :=
  esvBracketBilin_basis (.Y n) (.L m)
/-- Bracket `[L_m, M_n] = -n M_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_L_M {ε : ShiftParam} (m n : ℤ) :
    ⁅esvL (ε := ε) m, esvM (ε := ε) n⁆ = -(n : ℂ) • esvM (m + n) :=
  esvBracketBilin_basis (.L m) (.M n)
/-- Bracket `[M_n, L_m] = n M_{n+m}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_M_L {ε : ShiftParam} (n m : ℤ) :
    ⁅esvM (ε := ε) n, esvL (ε := ε) m⁆ = (n : ℂ) • esvM (n + m) :=
  esvBracketBilin_basis (.M n) (.L m)
/-- Bracket `[Y_m, Y_n] = (m - n) M_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_Y_Y {ε : ShiftParam} (m n : ShiftedInt ε) :
    ⁅esvY m, esvY n⁆ = ((m : ℂ) - (n : ℂ)) • esvM (addShiftedInt m n) :=
  esvBracketBilin_basis (.Y m) (.Y n)
/-- Bracket `[L_m, N_n] = -n N_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_L_N {ε : ShiftParam} (m n : ℤ) :
    ⁅esvL (ε := ε) m, esvN (ε := ε) n⁆ = -(n : ℂ) • esvN (m + n) :=
  esvBracketBilin_basis (.L m) (.N n)
/-- Bracket `[N_n, L_m] = n N_{n+m}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_N_L {ε : ShiftParam} (n m : ℤ) :
    ⁅esvN (ε := ε) n, esvL (ε := ε) m⁆ = (n : ℂ) • esvN (n + m) :=
  esvBracketBilin_basis (.N n) (.L m)
/-- Bracket `[N_m, Y_n] = Y_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_N_Y {ε : ShiftParam} (m : ℤ) (n : ShiftedInt ε) :
    ⁅esvN (ε := ε) m, esvY n⁆ = esvY (shiftByInt m n) :=
  esvBracketBilin_basis (.N m) (.Y n)
/-- Bracket `[Y_n, N_m] = -Y_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_Y_N {ε : ShiftParam} (n : ShiftedInt ε) (m : ℤ) :
    ⁅esvY n, esvN (ε := ε) m⁆ = -esvY (shiftByInt m n) :=
  esvBracketBilin_basis (.Y n) (.N m)
/-- Bracket `[N_m, M_n] = 2 M_{m+n}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_N_M {ε : ShiftParam} (m n : ℤ) :
    ⁅esvN (ε := ε) m, esvM (ε := ε) n⁆ = (2 : ℂ) • esvM (m + n) :=
  esvBracketBilin_basis (.N m) (.M n)
/-- Bracket `[M_n, N_m] = -2 M_{n+m}` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_M_N {ε : ShiftParam} (n m : ℤ) :
    ⁅esvM (ε := ε) n, esvN (ε := ε) m⁆ = -(2 : ℂ) • esvM (n + m) :=
  esvBracketBilin_basis (.M n) (.N m)
/-- Bracket `[M_m, M_n] = 0` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_M_M {ε : ShiftParam} (m n : ℤ) :
    ⁅esvM (ε := ε) m, esvM (ε := ε) n⁆ = 0 := esvBracketBilin_basis (.M m) (.M n)
/-- Bracket `[M_m, Y_n] = 0` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_M_Y {ε : ShiftParam} (m : ℤ) (n : ShiftedInt ε) :
    ⁅esvM (ε := ε) m, esvY n⁆ = 0 := esvBracketBilin_basis (.M m) (.Y n)
/-- Bracket `[Y_n, M_m] = 0` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_Y_M {ε : ShiftParam} (n : ShiftedInt ε) (m : ℤ) :
    ⁅esvY n, esvM (ε := ε) m⁆ = 0 := esvBracketBilin_basis (.Y n) (.M m)
/-- Bracket `[N_m, N_n] = 0` in `ExtSchrodingerWitt ε`. -/
@[simp] theorem esv_lie_N_N {ε : ShiftParam} (m n : ℤ) :
    ⁅esvN (ε := ε) m, esvN (ε := ε) n⁆ = 0 := esvBracketBilin_basis (.N m) (.N n)

/-- Inner derivation action $\mathrm{ad}_{L_t}(N_m) = -m N_{m+t}$ on `ExtSchrodingerWitt ε`. -/
theorem esv_ad_L_N {ε : ShiftParam} (t m : ℤ) :
    LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL t) (esvN m) = -(m : ℂ) • esvN (m + t) := by
  simp [Int.add_comm]
/-- Inner derivation action $\mathrm{ad}_{M_t}(N_m) = -2 M_{m+t}$ on `ExtSchrodingerWitt ε`. -/
theorem esv_ad_M_N {ε : ShiftParam} (t m : ℤ) :
    LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM t) (esvN m) = -(2 : ℂ) • esvM (m + t) := by
  simp [Int.add_comm]
/-- Inner derivation action $\mathrm{ad}_{Y_s}(N_m) = -Y_{m+s}$ on `ExtSchrodingerWitt ε`. -/
theorem esv_ad_Y_N {ε : ShiftParam} (s : ShiftedInt ε) (m : ℤ) :
    LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s) (esvN m) = -esvY (shiftByInt m s) := by simp
/-- Inner derivation action $\mathrm{ad}_{N_t}(L_m) = t N_{m+t}$ on `ExtSchrodingerWitt ε`. -/
theorem esv_ad_N_L {ε : ShiftParam} (t m : ℤ) :
    LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN t) (esvL m) = (t : ℂ) • esvN (m + t) := by
  simp [Int.add_comm]
/-- Inner derivation action $\mathrm{ad}_{N_t}(Y_n) = Y_{n+t}$ on `ExtSchrodingerWitt ε`. -/
theorem esv_ad_N_Y {ε : ShiftParam} (t : ℤ) (n : ShiftedInt ε) :
    LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN t) (esvY n) = esvY (shiftByInt t n) := by simp
/-- Inner derivation action $\mathrm{ad}_{N_t}(M_m) = 2 M_{m+t}$ on `ExtSchrodingerWitt ε`. -/
theorem esv_ad_N_M {ε : ShiftParam} (t m : ℤ) :
    LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN t) (esvM m) = (2 : ℂ) • esvM (m + t) := by
  simp [Int.add_comm]

/-! #### Grading of `ESV(ε)` over $G = \tfrac{1}{2}\mathbb{Z} \times \mathbb{Z}_2$ -/

/-- Homogeneous components of `ExtSchrodingerWitt ε` indexed by `GradingGroup`. -/
noncomputable def esvGrading (ε : ShiftParam) (g : GradingGroup) :
    Submodule ℂ (ExtSchrodingerWitt ε) :=
  Submodule.span ℂ {x |
    (∃ j : ℤ, g = evenDeg j ∧ (x = esvL j ∨ x = esvM j ∨ x = esvN j)) ∨
    (∃ s : ShiftedInt ε, g = oddDeg s ∧ x = esvY s)}

/-- Even homogeneous component of `ExtSchrodingerWitt ε` of degree `j : ℤ`. -/
@[simp] theorem esvGrading_evenDeg (ε : ShiftParam) (j : ℤ) :
    esvGrading ε (evenDeg j) = Submodule.span ℂ {esvL j, esvM j, esvN j} := by
  unfold esvGrading; congr 1; ext x; simp [evenDeg_injective.eq_iff, evenDeg_ne_oddDeg]

/-- Odd homogeneous component of `ExtSchrodingerWitt ε` of degree `s : ShiftedInt ε`. -/
@[simp] theorem esvGrading_oddDeg (ε : ShiftParam) (s : ShiftedInt ε) :
    esvGrading ε (oddDeg s) = Submodule.span ℂ {esvY s} := by
  unfold esvGrading; congr 1; ext x
  have hne : ∀ j : ℤ, oddDeg s ≠ evenDeg j := fun j h ↦ evenDeg_ne_oddDeg j s h.symm
  simp [oddDeg_injective.eq_iff, hne]

/-- Any component of `esvGrading ε` outside the ranges of `evenDeg` and `oddDeg` is `⊥`. -/
theorem esvGrading_eq_bot_of_ne (ε : ShiftParam) (g : GradingGroup)
    (he : ∀ j : ℤ, g ≠ evenDeg j) (ho : ∀ s : ShiftedInt ε, g ≠ oddDeg s) :
    esvGrading ε g = ⊥ := by
  suffices h : {x : ExtSchrodingerWitt ε |
      (∃ j : ℤ, g = evenDeg j ∧ (x = esvL j ∨ x = esvM j ∨ x = esvN j)) ∨
      (∃ s : ShiftedInt ε, g = oddDeg s ∧ x = esvY s)} = ∅ by
    rw [esvGrading, h, Submodule.span_empty]
  ext x; simp [he, ho]

/-- Membership characterization for even homogeneous components of `ExtSchrodingerWitt ε`. -/
theorem mem_esvGrading_evenDeg {ε : ShiftParam} (j : ℤ) (x : ExtSchrodingerWitt ε) :
    x ∈ esvGrading ε (evenDeg j) ↔
      ∃ a b c : ℂ, x = a • esvL j + b • esvM j + c • esvN j := by
  rw [esvGrading_evenDeg]; constructor
  · intro hx; induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨a₁, b₁, c₁, rfl⟩; rcases ih2 with ⟨a₂, b₂, c₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by simp [add_smul]; abel⟩
    | smul r _ _ ih =>
      rcases ih with ⟨a, b, c, rfl⟩; exact ⟨r * a, r * b, r * c, by simp [mul_smul]⟩
  · rintro ⟨a, b, c, rfl⟩
    refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
      (Submodule.smul_mem _ _ ?_) <;> exact Submodule.subset_span (by simp)

/-- Membership characterization for odd homogeneous components of `ExtSchrodingerWitt ε`. -/
theorem mem_esvGrading_oddDeg {ε : ShiftParam} (s : ShiftedInt ε) (x : ExtSchrodingerWitt ε) :
    x ∈ esvGrading ε (oddDeg s) ↔ ∃ c : ℂ, x = c • esvY s := by
  rw [esvGrading_oddDeg, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

private theorem esvL_mem_grading (ε : ShiftParam) (j : ℤ) : esvL j ∈ esvGrading ε (evenDeg j) :=
  (mem_esvGrading_evenDeg j _).mpr ⟨1, 0, 0, by simp⟩
private theorem esvM_mem_grading (ε : ShiftParam) (j : ℤ) : esvM j ∈ esvGrading ε (evenDeg j) :=
  (mem_esvGrading_evenDeg j _).mpr ⟨0, 1, 0, by simp⟩
private theorem esvN_mem_grading (ε : ShiftParam) (j : ℤ) : esvN j ∈ esvGrading ε (evenDeg j) :=
  (mem_esvGrading_evenDeg j _).mpr ⟨0, 0, 1, by simp⟩
private theorem esvY_mem_grading (ε : ShiftParam) (s : ShiftedInt ε) :
    esvY s ∈ esvGrading ε (oddDeg s) := (mem_esvGrading_oddDeg s _).mpr ⟨1, by simp⟩

/-- Explicit linear decomposition of `ExtSchrodingerWitt ε` into homogeneous submodules. -/
noncomputable def esvDecompose (ε : ShiftParam) :
    ExtSchrodingerWitt ε →ₗ[ℂ] DirectSum GradingGroup fun g ↦ esvGrading ε g :=
  (esvBasis ε).constr ℂ fun
    | .L j => DirectSum.lof ℂ GradingGroup (fun g ↦ esvGrading ε g) (evenDeg j)
        ⟨esvL j, by exact esvL_mem_grading ε j⟩
    | .M j => DirectSum.lof ℂ GradingGroup (fun g ↦ esvGrading ε g) (evenDeg j)
        ⟨esvM j, by exact esvM_mem_grading ε j⟩
    | .N j => DirectSum.lof ℂ GradingGroup (fun g ↦ esvGrading ε g) (evenDeg j)
        ⟨esvN j, by exact esvN_mem_grading ε j⟩
    | .Y s => DirectSum.lof ℂ GradingGroup (fun g ↦ esvGrading ε g) (oddDeg s)
        ⟨esvY s, by exact esvY_mem_grading ε s⟩

/-- Direct-sum decomposition instance for `esvGrading ε`. -/
noncomputable instance instDecompositionESVGrading (ε : ShiftParam) :
    DirectSum.Decomposition (esvGrading ε) :=
  DirectSum.Decomposition.ofLinearMap (esvGrading ε) (esvDecompose ε)
    (by
      refine (esvBasis ε).ext fun idx ↦ ?_
      rcases idx with j | j | j | s
      · simp [esvDecompose, esvL]
      · simp [esvDecompose, esvM]
      · simp [esvDecompose, esvN]
      · simp [esvDecompose, esvY])
    (by
      refine DirectSum.linearMap_ext ℂ fun g ↦ LinearMap.ext fun x ↦ ?_
      by_cases hj : ∃ j : ℤ, g = evenDeg j
      · rcases hj with ⟨j, rfl⟩
        rcases (mem_esvGrading_evenDeg j x.1).mp x.2 with ⟨a, b, c, hx⟩
        have hx' : x = a • ⟨esvL j, esvL_mem_grading ε j⟩ +
            b • ⟨esvM j, esvM_mem_grading ε j⟩ + c • ⟨esvN j, esvN_mem_grading ε j⟩ :=
          Subtype.ext hx
        rw [hx']; simp only [map_add, map_smul]; simp [esvDecompose, esvL, esvM, esvN]
      · by_cases hs : ∃ s : ShiftedInt ε, g = oddDeg s
        · rcases hs with ⟨s, rfl⟩
          rcases (mem_esvGrading_oddDeg s x.1).mp x.2 with ⟨c, hx⟩
          rw [show x = c • ⟨esvY s, esvY_mem_grading ε s⟩ from Subtype.ext hx]
          simp only [map_smul]; simp [esvDecompose, esvY]
        · push Not at hj hs
          have hbot := esvGrading_eq_bot_of_ne ε g hj hs
          rw [show x = 0 from Subtype.ext ((Submodule.mem_bot ℂ).mp (hbot ▸ x.2))]; simp)

/-- Compatibility of the Lie bracket on `ExtSchrodingerWitt ε` with `esvGrading ε`. -/
instance instGradedBracketESVGrading (ε : ShiftParam) :
    SetLike.GradedBracket (esvGrading ε) (esvGrading ε) where
  bracket_mem {g₁ g₂ x y} hx hy := by
    change ⁅x, y⁆ ∈ esvGrading ε (g₁ + g₂)
    have sm2 {g v} (hv : v ∈ esvGrading ε g) (a b : ℂ) : a • b • v ∈ esvGrading ε g :=
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv)
    by_cases h1 : (∃ i : ℤ, g₁ = evenDeg i) ∨ (∃ s : ShiftedInt ε, g₁ = oddDeg s)
    · by_cases h2 : (∃ j : ℤ, g₂ = evenDeg j) ∨ (∃ t : ShiftedInt ε, g₂ = oddDeg t)
      · rcases h1 with ⟨i, rfl⟩ | ⟨s, rfl⟩ <;> rcases h2 with ⟨j, rfl⟩ | ⟨t, rfl⟩
        · rcases (mem_esvGrading_evenDeg i x).mp hx with ⟨a₁, b₁, c₁, rfl⟩
          rcases (mem_esvGrading_evenDeg j y).mp hy with ⟨a₂, b₂, c₂, rfl⟩
          rw [evenDeg_add_evenDeg]
          simp only [add_lie, lie_add, smul_lie, lie_smul, esv_lie_L_L, esv_lie_L_M, esv_lie_L_N,
            esv_lie_M_L, esv_lie_M_M, esv_lie_M_N, esv_lie_N_L, esv_lie_N_M, esv_lie_N_N,
            smul_zero, add_zero, smul_add]
          repeat' refine add_mem ?_ ?_
          all_goals exact sm2 (Submodule.smul_mem _ _ (by
            first
            | exact esvL_mem_grading ε (i + j)
            | exact esvM_mem_grading ε (i + j)
            | exact esvN_mem_grading ε (i + j))) _ _
        · rcases (mem_esvGrading_evenDeg i x).mp hx with ⟨a, b, c, rfl⟩
          rcases (mem_esvGrading_oddDeg t y).mp hy with ⟨d, rfl⟩
          rw [evenDeg_add_oddDeg]
          simp only [add_lie, smul_lie, lie_smul, esv_lie_L_Y, esv_lie_M_Y, esv_lie_N_Y,
            smul_zero, add_zero, smul_add]
          exact add_mem (sm2 (Submodule.smul_mem _ _ (esvY_mem_grading ε _)) _ _)
            (sm2 (esvY_mem_grading ε _) _ _)
        · rcases (mem_esvGrading_oddDeg s x).mp hx with ⟨d, rfl⟩
          rcases (mem_esvGrading_evenDeg j y).mp hy with ⟨a, b, c, rfl⟩
          rw [oddDeg_add_evenDeg]
          simp only [lie_add, smul_lie, lie_smul, esv_lie_Y_L, esv_lie_Y_M, esv_lie_Y_N,
            smul_zero, add_zero]
          exact add_mem (sm2 (Submodule.smul_mem _ _ (esvY_mem_grading ε _)) _ _)
            (sm2 (neg_mem (esvY_mem_grading ε _)) _ _)
        · rcases (mem_esvGrading_oddDeg s x).mp hx with ⟨c₁, rfl⟩
          rcases (mem_esvGrading_oddDeg t y).mp hy with ⟨c₂, rfl⟩
          rw [oddDeg_add_oddDeg]; simp only [smul_lie, lie_smul, esv_lie_Y_Y]
          exact sm2 (Submodule.smul_mem _ _ (esvM_mem_grading ε _)) _ _
      · push Not at h2
        have hy0 : y = 0 :=
          (Submodule.mem_bot ℂ).mp (by rwa [esvGrading_eq_bot_of_ne ε g₂ h2.1 h2.2] at hy)
        rw [hy0, lie_zero]; exact zero_mem _
    · push Not at h1
      have hx0 : x = 0 :=
        (Submodule.mem_bot ℂ).mp (by rwa [esvGrading_eq_bot_of_ne ε g₁ h1.1 h1.2] at hx)
      rw [hx0, zero_lie]; exact zero_mem _

/-- `ExtSchrodingerWitt ε` is a `GradingGroup`-graded Lie algebra over `ℂ`. -/
noncomputable instance instGradedLieAlgebraESV (ε : ShiftParam) :
    GradedLieAlgebra (esvGrading ε) where

/-! #### Perfectness and Center of `ESV(ε)` -/

/-- The extended Schrödinger–Witt Lie algebra $\mathrm{ESV}(\varepsilon)$ is perfect. -/
theorem esv_derivedSeries_one_eq_top (ε : ShiftParam) :
    LieAlgebra.derivedSeries ℂ (ExtSchrodingerWitt ε) 1 = ⊤ := by
  rw [eq_top_iff]
  suffices hsub : (⊤ : Submodule ℂ (ExtSchrodingerWitt ε)) ≤
      (LieAlgebra.derivedSeries ℂ (ExtSchrodingerWitt ε) 1).toSubmodule from fun x _ ↦ hsub trivial
  rw [← (esvBasis ε).span_eq, Submodule.span_le]
  rintro _ ⟨idx, rfl⟩
  have hmem (u v : ExtSchrodingerWitt ε) :
      ⁅u, v⁆ ∈ (LieAlgebra.derivedSeries ℂ (ExtSchrodingerWitt ε) 1).toSubmodule :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
  rcases idx with m | m | m | n
  · change esvL m ∈ _
    by_cases hm : m = 0
    · subst hm
      have h := Submodule.smul_mem _ (2 : ℂ)⁻¹ (hmem (esvL 1) (esvL (-1)))
      rw [esv_lie_L_L, smul_smul] at h; norm_num at h; exact h
    · have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      simpa [esv_lie_L_L, hm'] using Submodule.smul_mem _ (m : ℂ)⁻¹ (hmem (esvL m) (esvL 0))
  · change esvM m ∈ _
    simpa [esv_lie_N_M] using Submodule.smul_mem _ (2 : ℂ)⁻¹ (hmem (esvN 0) (esvM m))
  · change esvN m ∈ _; simpa [esv_lie_L_N] using hmem (esvL (m + 1)) (esvN (-1))
  · change esvY n ∈ _; simpa [esv_lie_N_Y] using hmem (esvN 0) (esvY n)

private def esvWeight {ε : ShiftParam} : ESVBasisIdx ε → ℂ
  | .L m => m | .M m => m | .N m => m | .Y n => n

private theorem esv_repr_ad_L_zero {ε : ShiftParam} (z : ExtSchrodingerWitt ε)
    (i : ESVBasisIdx ε) :
    (esvBasis ε).repr ⁅esvL (ε := ε) 0, z⁆ i = -esvWeight i * (esvBasis ε).repr z i := by
  let lhs := ((esvBasis ε).coord i).comp (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL 0))
  let rhs := -esvWeight i • (esvBasis ε).coord i
  have heq : lhs = rhs := (esvBasis ε).ext fun k ↦ by
    have hk : ⁅esvL (ε := ε) 0, esvBasis ε k⁆ = -esvWeight k • esvBasis ε k := by
      rcases k with m | m | m | n
      · change ⁅esvL 0, esvL m⁆ = -esvWeight (.L m) • esvL m; simp [esvWeight, neg_smul]
      · change ⁅esvL 0, esvM m⁆ = -esvWeight (.M m) • esvM m; simp [esvWeight, neg_smul]
      · change ⁅esvL 0, esvN m⁆ = -esvWeight (.N m) • esvN m; simp [esvWeight, neg_smul]
      · change ⁅esvL 0, esvY n⁆ = -esvWeight (.Y n) • esvY n; simp [esvWeight, neg_smul]
    classical
    by_cases hki : k = i
    · subst hki; simp [lhs, rhs, hk]
    · simp [lhs, rhs, hk, hki]
  simpa [lhs, rhs] using DFunLike.congr_fun heq z

private theorem shiftedInt_val_ne_zero_of_ne_mkZero {ε : ShiftParam} {n : ShiftedInt ε}
    (hn : n ≠ mkShiftedInt ε 0) : (n : ℂ) ≠ 0 := by
  rcases n with ⟨_, k, rfl⟩
  have hk : k ≠ 0 := fun hk0 ↦ hn (by ext; simp [hk0])
  rcases shiftParam_eq_zero_or_half ε with rfl | rfl
  · simp [Int.cast_ne_zero.mpr hk]
  · intro h0
    change (shiftHalf : ℂ) + (k : ℂ) = 0 at h0
    have h2 : ((1 + 2 * k : ℤ) : ℂ) = 0 := by
      calc ((1 + 2 * k : ℤ) : ℂ) = 2 * ((shiftHalf : ℂ) + (k : ℂ)) := by
            rw [coe_shiftHalf]; push_cast; ring
        _ = 2 * 0 := by rw [h0]
        _ = 0 := by ring
    exact absurd (Int.cast_eq_zero.mp h2) (by omega)

/-- The center of $\mathrm{ESV}(\varepsilon)$ is trivial: $Z(\mathrm{ESV}(\varepsilon)) = 0$. -/
theorem esv_center_eq_bot (ε : ShiftParam) :
    LieAlgebra.center ℂ (ExtSchrodingerWitt ε) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]; intro z hz; rw [LieModule.mem_maxTrivSubmodule] at hz
  let n₀ : ShiftedInt ε := mkShiftedInt ε 0
  let a := (esvBasis ε).repr z (.L 0); let b := (esvBasis ε).repr z (.M 0)
  let c := (esvBasis ε).repr z (.N 0); let d := (esvBasis ε).repr z (.Y n₀)
  have hz_zero {i : ESVBasisIdx ε} (hw : esvWeight i ≠ 0) : (esvBasis ε).repr z i = 0 := by
    have hi0 : -esvWeight i * (esvBasis ε).repr z i = 0 := by
      rw [← esv_repr_ad_L_zero z i, hz (esvL 0), map_zero, Finsupp.zero_apply]
    exact (mul_eq_zero.mp hi0).resolve_left (neg_ne_zero.mpr hw)
  have hz_decomp : z = a • esvL 0 + b • esvM 0 + c • esvN 0 + d • esvY n₀ := by
    apply (esvBasis ε).repr.injective; ext i; rcases i with m | m | m | n
    · by_cases hm : m = 0
      · subst hm; simp [a]
      · simp [hz_zero (i := .L m) (Int.cast_ne_zero.mpr hm), hm]
    · by_cases hm : m = 0
      · subst hm; simp [b]
      · simp [hz_zero (i := .M m) (Int.cast_ne_zero.mpr hm), hm]
    · by_cases hm : m = 0
      · subst hm; simp [c]
      · simp [hz_zero (i := .N m) (Int.cast_ne_zero.mpr hm), hm]
    · by_cases hn : n = n₀
      · subst hn; simp [d]
      · simp [hz_zero (i := .Y n) (shiftedInt_val_ne_zero_of_ne_mkZero hn), hn]
  have hN1 : a • esvN 1 + (b * 2) • esvM 1 + d • esvY (shiftByInt 1 n₀) = 0 := by
    have h := hz (esvN 1); rw [hz_decomp] at h; simpa [lie_add, lie_smul, smul_smul] using h
  have ha : a = 0 := by
    simpa [Finsupp.single_apply] using congrArg (fun x ↦ (esvBasis ε).repr x (.N 1)) hN1
  have hb : b = 0 := (mul_eq_zero.mp (by
    simpa [Finsupp.single_apply] using
      congrArg (fun x ↦ (esvBasis ε).repr x (.M 1)) hN1)).resolve_right two_ne_zero
  have hd : d = 0 := by
    simpa [Finsupp.single_apply] using
      congrArg (fun x ↦ (esvBasis ε).repr x (.Y (shiftByInt 1 n₀))) hN1
  have hz_c : z = c • esvN 0 := by simp [hz_decomp, ha, hb, hd]
  have hY : -c • esvY n₀ = 0 := by have h := hz (esvY n₀); rw [hz_c] at h; simpa [lie_smul] using h
  have hc : c = 0 := neg_eq_zero.mp <| by
    simpa using congrArg (fun x ↦ (esvBasis ε).repr x (.Y n₀)) hY
  simp [hz_c, hc]

/-! ### 3. Schrödinger–Witt Algebra `SV(ε)` and Outer Derivations `D_1, D_2, D_3` -/

/-- Canonical basis index set of $\mathrm{SV}(\varepsilon)$: $L_m$, $Y_n$, and $M_m$. -/
inductive SVBasisIdx (ε : ShiftParam) : Type
  | L (m : ℤ) | Y (n : ShiftedInt ε) | M (m : ℤ)

/-- The Schrödinger–Witt Lie algebra $\mathrm{SV}(\varepsilon)$ over $\mathbb{C}$. -/
@[ext]
structure SchrodingerWitt (ε : ShiftParam) : Type where
  /-- Underlying finitely supported coordinates on the canonical basis. -/
  toFinsupp : SVBasisIdx ε →₀ ℂ

/-- Zero element of `SchrodingerWitt ε`. -/
instance instZeroSchrodingerWitt {ε : ShiftParam} : Zero (SchrodingerWitt ε) := ⟨⟨0⟩⟩
/-- Addition on `SchrodingerWitt ε`. -/
noncomputable instance instAddSchrodingerWitt {ε : ShiftParam} :
    Add (SchrodingerWitt ε) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
/-- Negation on `SchrodingerWitt ε`. -/
noncomputable instance instNegSchrodingerWitt {ε : ShiftParam} :
    Neg (SchrodingerWitt ε) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
/-- Subtraction on `SchrodingerWitt ε`. -/
noncomputable instance instSubSchrodingerWitt {ε : ShiftParam} :
    Sub (SchrodingerWitt ε) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
/-- Complex scalar multiplication on `SchrodingerWitt ε`. -/
noncomputable instance instSMulComplexSchrodingerWitt {ε : ShiftParam} :
    SMul ℂ (SchrodingerWitt ε) := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩

/-- Abelian group structure on `SchrodingerWitt ε`. -/
noncomputable instance instAddCommGroupSchrodingerWitt {ε : ShiftParam} :
    AddCommGroup (SchrodingerWitt ε) :=
  { add_assoc := fun a b c ↦ by exact SchrodingerWitt.ext (add_assoc a.1 b.1 c.1),
    zero_add := fun a ↦ by exact SchrodingerWitt.ext (zero_add a.1),
    add_zero := fun a ↦ by exact SchrodingerWitt.ext (add_zero a.1),
    nsmul := fun n a ↦ ⟨n • a.1⟩, zsmul := fun n a ↦ ⟨n • a.1⟩,
    nsmul_zero := fun a ↦ by exact SchrodingerWitt.ext (zero_nsmul a.1),
    nsmul_succ := fun n a ↦ by exact SchrodingerWitt.ext (succ_nsmul a.1 n),
    zsmul_zero' := fun a ↦ by exact SchrodingerWitt.ext (zero_zsmul a.1),
    zsmul_succ' := fun n a ↦ by exact SchrodingerWitt.ext (SubNegMonoid.zsmul_succ' n a.1),
    zsmul_neg' := fun n a ↦ by exact SchrodingerWitt.ext (SubNegMonoid.zsmul_neg' n a.1),
    sub_eq_add_neg := fun a b ↦ by exact SchrodingerWitt.ext (sub_eq_add_neg a.1 b.1),
    neg_add_cancel := fun a ↦ by exact SchrodingerWitt.ext (neg_add_cancel a.1),
    add_comm := fun a b ↦ by exact SchrodingerWitt.ext (add_comm a.1 b.1) }
/-- Complex vector space structure on `SchrodingerWitt ε`. -/
noncomputable instance instModuleComplexSchrodingerWitt {ε : ShiftParam} :
    Module ℂ (SchrodingerWitt ε) :=
  { one_smul := fun a ↦ by exact SchrodingerWitt.ext (one_smul ℂ a.1),
    mul_smul := fun c d a ↦ by exact SchrodingerWitt.ext (mul_smul c d a.1),
    smul_zero := fun c ↦ by exact SchrodingerWitt.ext (smul_zero c),
    smul_add := fun c a b ↦ by exact SchrodingerWitt.ext (smul_add c a.1 b.1),
    add_smul := fun c d a ↦ by exact SchrodingerWitt.ext (add_smul c d a.1),
    zero_smul := fun a ↦ by exact SchrodingerWitt.ext (zero_smul ℂ a.1) }

/-- Coordinate linear equivalence `SchrodingerWitt ε ≃ₗ[ℂ] (SVBasisIdx ε →₀ ℂ)`. -/
noncomputable def svToFinsuppEquiv (ε : ShiftParam) :
    SchrodingerWitt ε ≃ₗ[ℂ] (SVBasisIdx ε →₀ ℂ) :=
  { toFun := SchrodingerWitt.toFinsupp, invFun := fun f ↦ ⟨f⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Canonical basis $\{L_m, Y_n, M_m\}$ of `SchrodingerWitt ε`. -/
noncomputable def svBasis (ε : ShiftParam) :
    Module.Basis (SVBasisIdx ε) ℂ (SchrodingerWitt ε) :=
  Module.Basis.ofRepr (svToFinsuppEquiv ε)

/-- Basis generator $L_m \in \mathrm{SV}(\varepsilon)$ for $m \in \mathbb{Z}$. -/
noncomputable def svL {ε : ShiftParam} (m : ℤ) : SchrodingerWitt ε := svBasis ε (.L m)
/-- Odd basis generator $Y_n \in \mathrm{SV}(\varepsilon)$ for $n \in \varepsilon + \mathbb{Z}$. -/
noncomputable def svY {ε : ShiftParam} (n : ShiftedInt ε) : SchrodingerWitt ε :=
  svBasis ε (.Y n)
/-- Basis generator $M_m \in \mathrm{SV}(\varepsilon)$ for $m \in \mathbb{Z}$. -/
noncomputable def svM {ε : ShiftParam} (m : ℤ) : SchrodingerWitt ε := svBasis ε (.M m)

/-- The original Schrödinger–Witt Lie algebra $\mathrm{SV}(\tfrac{1}{2})$. -/
abbrev OriginalSchrodingerWitt : Type := SchrodingerWitt shiftHalf
/-- The twisted Schrödinger–Witt Lie algebra $\mathrm{SV}(0)$. -/
abbrev TwistedSchrodingerWitt : Type := SchrodingerWitt shiftZero

/-- Coordinates of `svL m` in `svBasis ε`. -/
@[simp] theorem svBasis_repr_svL {ε : ShiftParam} (m : ℤ) :
    (svBasis ε).repr (svL m) = Finsupp.single (.L m) 1 := (svBasis ε).repr_self (.L m)
/-- Coordinates of `svY n` in `svBasis ε`. -/
@[simp] theorem svBasis_repr_svY {ε : ShiftParam} (n : ShiftedInt ε) :
    (svBasis ε).repr (svY n) = Finsupp.single (.Y n) 1 := (svBasis ε).repr_self (.Y n)
/-- Coordinates of `svM m` in `svBasis ε`. -/
@[simp] theorem svBasis_repr_svM {ε : ShiftParam} (m : ℤ) :
    (svBasis ε).repr (svM m) = Finsupp.single (.M m) 1 := (svBasis ε).repr_self (.M m)

/-- Every basis element `svL m` is nonzero. -/
theorem svL_ne_zero {ε : ShiftParam} (m : ℤ) : svL (ε := ε) m ≠ 0 := (svBasis ε).ne_zero (.L m)
/-- Every basis element `svY n` is nonzero. -/
theorem svY_ne_zero {ε : ShiftParam} (n : ShiftedInt ε) : svY n ≠ 0 := (svBasis ε).ne_zero (.Y n)
/-- Every basis element `svM m` is nonzero. -/
theorem svM_ne_zero {ε : ShiftParam} (m : ℤ) : svM (ε := ε) m ≠ 0 := (svBasis ε).ne_zero (.M m)

/-- Defining values of the Lie bracket of `SchrodingerWitt ε` on canonical basis indices. -/
noncomputable def svBracketOnBasis {ε : ShiftParam} :
    SVBasisIdx ε → SVBasisIdx ε → SchrodingerWitt ε
  | .L m, .L n => ((m : ℂ) - (n : ℂ)) • svL (m + n)
  | .L m, .Y n => ((m : ℂ) / 2 - (n : ℂ)) • svY (shiftByInt m n)
  | .Y n, .L m => ((n : ℂ) - (m : ℂ) / 2) • svY (shiftByInt m n)
  | .L m, .M n => -(n : ℂ) • svM (m + n)
  | .M n, .L m => (n : ℂ) • svM (n + m)
  | .Y m, .Y n => ((m : ℂ) - (n : ℂ)) • svM (addShiftedInt m n)
  | _, _ => 0

/-- Complex-bilinear Lie bracket map on `SchrodingerWitt ε`. -/
noncomputable def svBracketBilin (ε : ShiftParam) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun i ↦ (svBasis ε).constr ℂ fun j ↦ svBracketOnBasis i j

@[simp] private theorem svBracketBilin_basis {ε : ShiftParam} (i j : SVBasisIdx ε) :
    svBracketBilin ε (svBasis ε i) (svBasis ε j) = svBracketOnBasis i j := by
  simp [svBracketBilin]
/-- Lie bracket on `SchrodingerWitt ε`. -/
noncomputable instance instBracketSchrodingerWitt {ε : ShiftParam} :
    Bracket (SchrodingerWitt ε) (SchrodingerWitt ε) := ⟨fun x y ↦ svBracketBilin ε x y⟩
private theorem svBracket_def {ε : ShiftParam} (x y : SchrodingerWitt ε) :
    ⁅x, y⁆ = svBracketBilin ε x y := rfl
/-- Canonical injective $\mathbb{C}$-linear embedding $\mathrm{SV}(\varepsilon) \hookrightarrow
\mathrm{ESV}(\varepsilon)$. -/
noncomputable def svToESVLinear (ε : ShiftParam) :
    SchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun | .L m => esvL m | .Y n => esvY n | .M m => esvM m
private noncomputable def esvToSVProj (ε : ShiftParam) :
    ExtSchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (esvBasis ε).constr ℂ fun | .L m => svL m | .M m => svM m | .N _ => 0 | .Y n => svY n

/-- `svToESVLinear ε` is injective. -/
theorem svToESVLinear_injective (ε : ShiftParam) : Function.Injective (svToESVLinear ε) := by
  have hleft : (esvToSVProj ε).comp (svToESVLinear ε) = LinearMap.id :=
    (svBasis ε).ext fun idx ↦ by
      rcases idx with m | n | m <;>
        simp [svToESVLinear, esvToSVProj, esvL, esvM, esvY, svL, svY, svM]
  exact Function.LeftInverse.injective (g := esvToSVProj ε) fun x ↦ by
    simpa using DFunLike.congr_fun hleft x

private theorem svToESVLinear_map_bracket {ε : ShiftParam} (x y : SchrodingerWitt ε) :
    svToESVLinear ε ⁅x, y⁆ = ⁅svToESVLinear ε x, svToESVLinear ε y⁆ := by
  let lhs := (LinearMap.compl₂ (svBracketBilin ε) (.id)).compr₂ (svToESVLinear ε)
  let rhs := ((esvBracketBilin ε).comp (svToESVLinear ε)).compl₂ (svToESVLinear ε)
  have heq : lhs = rhs := (svBasis ε).ext fun i ↦ (svBasis ε).ext fun j ↦ by
    rcases i with m | m | m <;> rcases j with n | n | n <;>
      simp [lhs, rhs, svBracketOnBasis, svToESVLinear, svL, svY, svM, ← esvBracket_def]
  simpa [lhs, rhs, svBracket_def, esvBracket_def] using
    DFunLike.congr_fun (DFunLike.congr_fun heq x) y

/-- Lie ring structure on `SchrodingerWitt ε`, inherited via `svToESVLinear`. -/
noncomputable instance instLieRingSchrodingerWitt {ε : ShiftParam} :
    LieRing (SchrodingerWitt ε) where
  add_lie _ _ _ := by simp [svBracket_def]
  lie_add _ _ _ := by simp [svBracket_def]
  lie_self x := by
    exact svToESVLinear_injective ε (by rw [svToESVLinear_map_bracket, lie_self, map_zero])
  leibniz_lie x y z := by
    refine svToESVLinear_injective ε ?_
    simp only [map_add, svToESVLinear_map_bracket]; exact leibniz_lie _ _ _

/-- Complex Lie algebra structure on `SchrodingerWitt ε`. -/
noncomputable instance instLieAlgebraSchrodingerWitt {ε : ShiftParam} :
    LieAlgebra ℂ (SchrodingerWitt ε) where lie_smul _ _ _ := by simp [svBracket_def]

/-- Canonical injective Lie algebra homomorphism
$\mathrm{SV}(\varepsilon) \hookrightarrow \mathrm{ESV}(\varepsilon)$. -/
noncomputable def svToESV (ε : ShiftParam) : SchrodingerWitt ε →ₗ⁅ℂ⁆ ExtSchrodingerWitt ε :=
  { svToESVLinear ε with map_lie' := by intro x y; exact svToESVLinear_map_bracket x y }

private theorem svToESV_apply {ε : ShiftParam} (x : SchrodingerWitt ε) :
    svToESV ε x = svToESVLinear ε x := rfl

/-- `svToESV ε` is injective. -/
theorem svToESV_injective (ε : ShiftParam) : Function.Injective (svToESV ε) :=
  svToESVLinear_injective ε
/-- `svToESV ε` maps `svL m` to `esvL m`. -/
@[simp] theorem svToESV_svL {ε : ShiftParam} (m : ℤ) : svToESV ε (svL m) = esvL m := by
  simp [svToESV_apply, svToESVLinear, svL]
/-- `svToESV ε` maps `svY n` to `esvY n`. -/
@[simp] theorem svToESV_svY {ε : ShiftParam} (n : ShiftedInt ε) : svToESV ε (svY n) = esvY n := by
  simp [svToESV_apply, svToESVLinear, svY]
/-- `svToESV ε` maps `svM m` to `esvM m`. -/
@[simp] theorem svToESV_svM {ε : ShiftParam} (m : ℤ) : svToESV ε (svM m) = esvM m := by
  simp [svToESV_apply, svToESVLinear, svM]

/-- Bracket `[L_m, L_n] = (m - n) L_{m+n}` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_L_L {ε : ShiftParam} (m n : ℤ) :
    ⁅svL (ε := ε) m, svL (ε := ε) n⁆ = ((m : ℂ) - (n : ℂ)) • svL (m + n) :=
  svBracketBilin_basis (.L m) (.L n)
/-- Bracket `[L_m, Y_n] = (m/2 - n) Y_{m+n}` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_L_Y {ε : ShiftParam} (m : ℤ) (n : ShiftedInt ε) :
    ⁅svL (ε := ε) m, svY n⁆ = ((m : ℂ) / 2 - (n : ℂ)) • svY (shiftByInt m n) :=
  svBracketBilin_basis (.L m) (.Y n)
/-- Bracket `[Y_n, L_m] = (n - m/2) Y_{m+n}` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_Y_L {ε : ShiftParam} (n : ShiftedInt ε) (m : ℤ) :
    ⁅svY n, svL (ε := ε) m⁆ = ((n : ℂ) - (m : ℂ) / 2) • svY (shiftByInt m n) :=
  svBracketBilin_basis (.Y n) (.L m)
/-- Bracket `[L_m, M_n] = -n M_{m+n}` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_L_M {ε : ShiftParam} (m n : ℤ) :
    ⁅svL (ε := ε) m, svM (ε := ε) n⁆ = -(n : ℂ) • svM (m + n) :=
  svBracketBilin_basis (.L m) (.M n)
/-- Bracket `[M_n, L_m] = n M_{n+m}` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_M_L {ε : ShiftParam} (n m : ℤ) :
    ⁅svM (ε := ε) n, svL (ε := ε) m⁆ = (n : ℂ) • svM (n + m) :=
  svBracketBilin_basis (.M n) (.L m)
/-- Bracket `[Y_m, Y_n] = (m - n) M_{m+n}` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_Y_Y {ε : ShiftParam} (m n : ShiftedInt ε) :
    ⁅svY m, svY n⁆ = ((m : ℂ) - (n : ℂ)) • svM (addShiftedInt m n) :=
  svBracketBilin_basis (.Y m) (.Y n)
/-- Bracket `[M_m, M_n] = 0` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_M_M {ε : ShiftParam} (m n : ℤ) :
    ⁅svM (ε := ε) m, svM (ε := ε) n⁆ = 0 := svBracketBilin_basis (.M m) (.M n)
/-- Bracket `[M_m, Y_n] = 0` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_M_Y {ε : ShiftParam} (m : ℤ) (n : ShiftedInt ε) :
    ⁅svM (ε := ε) m, svY n⁆ = 0 := svBracketBilin_basis (.M m) (.Y n)
/-- Bracket `[Y_n, M_m] = 0` in `SchrodingerWitt ε`. -/
@[simp] theorem sv_lie_Y_M {ε : ShiftParam} (n : ShiftedInt ε) (m : ℤ) :
    ⁅svY n, svM (ε := ε) m⁆ = 0 := svBracketBilin_basis (.Y n) (.M m)

/-! #### Grading of `SV(ε)` over $G = \tfrac{1}{2}\mathbb{Z} \times \mathbb{Z}_2$ -/

/-- Homogeneous components of `SchrodingerWitt ε` indexed by `GradingGroup`. -/
noncomputable def svGrading (ε : ShiftParam) (g : GradingGroup) :
    Submodule ℂ (SchrodingerWitt ε) :=
  Submodule.span ℂ {x |
    (∃ j : ℤ, g = evenDeg j ∧ (x = svL j ∨ x = svM j)) ∨
    (∃ s : ShiftedInt ε, g = oddDeg s ∧ x = svY s)}

/-- Even homogeneous component of `SchrodingerWitt ε` of degree `j : ℤ`. -/
@[simp] theorem svGrading_evenDeg (ε : ShiftParam) (j : ℤ) :
    svGrading ε (evenDeg j) = Submodule.span ℂ {svL j, svM j} := by
  unfold svGrading; congr 1; ext x; simp [evenDeg_injective.eq_iff, evenDeg_ne_oddDeg]
/-- Odd homogeneous component of `SchrodingerWitt ε` of degree `s : ShiftedInt ε`. -/
@[simp] theorem svGrading_oddDeg (ε : ShiftParam) (s : ShiftedInt ε) :
    svGrading ε (oddDeg s) = Submodule.span ℂ {svY s} := by
  unfold svGrading; congr 1; ext x
  have hne : ∀ j : ℤ, oddDeg s ≠ evenDeg j := fun j h ↦ evenDeg_ne_oddDeg j s h.symm
  simp [oddDeg_injective.eq_iff, hne]
/-- Any component of `svGrading ε` outside the ranges of `evenDeg` and `oddDeg` is `⊥`. -/
theorem svGrading_eq_bot_of_ne (ε : ShiftParam) (g : GradingGroup)
    (he : ∀ j : ℤ, g ≠ evenDeg j) (ho : ∀ s : ShiftedInt ε, g ≠ oddDeg s) :
    svGrading ε g = ⊥ := by
  suffices h : {x : SchrodingerWitt ε |
      (∃ j : ℤ, g = evenDeg j ∧ (x = svL j ∨ x = svM j)) ∨
      (∃ s : ShiftedInt ε, g = oddDeg s ∧ x = svY s)} = ∅ by
    rw [svGrading, h, Submodule.span_empty]
  ext x; simp [he, ho]

/-- Membership characterization for even homogeneous components of `SchrodingerWitt ε`. -/
theorem mem_svGrading_evenDeg {ε : ShiftParam} (j : ℤ) (x : SchrodingerWitt ε) :
    x ∈ svGrading ε (evenDeg j) ↔ ∃ a b : ℂ, x = a • svL j + b • svM j := by
  rw [svGrading_evenDeg]; constructor
  · intro hx; induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨a₁, b₁, rfl⟩; rcases ih2 with ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by simp [add_smul]; abel⟩
    | smul r _ _ ih =>
      rcases ih with ⟨a, b, rfl⟩; exact ⟨r * a, r * b, by simp [mul_smul]⟩
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Membership characterization for odd homogeneous components of `SchrodingerWitt ε`. -/
theorem mem_svGrading_oddDeg {ε : ShiftParam} (s : ShiftedInt ε) (x : SchrodingerWitt ε) :
    x ∈ svGrading ε (oddDeg s) ↔ ∃ c : ℂ, x = c • svY s := by
  rw [svGrading_oddDeg, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

private theorem svL_mem_grading (ε : ShiftParam) (j : ℤ) : svL j ∈ svGrading ε (evenDeg j) :=
  (mem_svGrading_evenDeg j _).mpr ⟨1, 0, by simp⟩
private theorem svM_mem_grading (ε : ShiftParam) (j : ℤ) : svM j ∈ svGrading ε (evenDeg j) :=
  (mem_svGrading_evenDeg j _).mpr ⟨0, 1, by simp⟩
private theorem svY_mem_grading (ε : ShiftParam) (s : ShiftedInt ε) :
    svY s ∈ svGrading ε (oddDeg s) := (mem_svGrading_oddDeg s _).mpr ⟨1, by simp⟩

/-- Explicit linear decomposition of `SchrodingerWitt ε` into homogeneous submodules. -/
noncomputable def svDecompose (ε : ShiftParam) :
    SchrodingerWitt ε →ₗ[ℂ] DirectSum GradingGroup fun g ↦ svGrading ε g :=
  (svBasis ε).constr ℂ fun
    | .L j => DirectSum.lof ℂ GradingGroup (fun g ↦ svGrading ε g) (evenDeg j)
        ⟨svL j, by exact svL_mem_grading ε j⟩
    | .Y s => DirectSum.lof ℂ GradingGroup (fun g ↦ svGrading ε g) (oddDeg s)
        ⟨svY s, by exact svY_mem_grading ε s⟩
    | .M j => DirectSum.lof ℂ GradingGroup (fun g ↦ svGrading ε g) (evenDeg j)
        ⟨svM j, by exact svM_mem_grading ε j⟩

/-- Direct-sum decomposition instance for `svGrading ε`. -/
noncomputable instance instDecompositionSVGrading (ε : ShiftParam) :
    DirectSum.Decomposition (svGrading ε) :=
  DirectSum.Decomposition.ofLinearMap (svGrading ε) (svDecompose ε)
    (by
      refine (svBasis ε).ext fun idx ↦ ?_
      rcases idx with j | s | j
      · simp [svDecompose, svL]
      · simp [svDecompose, svY]
      · simp [svDecompose, svM])
    (by
      refine DirectSum.linearMap_ext ℂ fun g ↦ LinearMap.ext fun x ↦ ?_
      by_cases hj : ∃ j : ℤ, g = evenDeg j
      · rcases hj with ⟨j, rfl⟩
        rcases (mem_svGrading_evenDeg j x.1).mp x.2 with ⟨a, b, hx⟩
        have hx' : x = a • ⟨svL j, svL_mem_grading ε j⟩ + b • ⟨svM j, svM_mem_grading ε j⟩ :=
          Subtype.ext hx
        rw [hx']; simp only [map_add, map_smul]; simp [svDecompose, svL, svM]
      · by_cases hs : ∃ s : ShiftedInt ε, g = oddDeg s
        · rcases hs with ⟨s, rfl⟩
          rcases (mem_svGrading_oddDeg s x.1).mp x.2 with ⟨c, hx⟩
          rw [show x = c • ⟨svY s, svY_mem_grading ε s⟩ from Subtype.ext hx]
          simp only [map_smul]; simp [svDecompose, svY]
        · push Not at hj hs
          have hbot := svGrading_eq_bot_of_ne ε g hj hs
          rw [show x = 0 from Subtype.ext ((Submodule.mem_bot ℂ).mp (hbot ▸ x.2))]; simp)

private theorem repr_svToESV_N {ε : ShiftParam} (x : SchrodingerWitt ε) (j : ℤ) :
    (esvBasis ε).repr (svToESV ε x) (.N j) = 0 := by
  let f := ((esvBasis ε).coord (.N j)).comp (svToESVLinear ε)
  have hf : f = 0 := (svBasis ε).ext fun idx ↦ by
    rcases idx with m | n | m <;> simp [f, svToESVLinear]
  simpa [f, svToESV_apply] using DFunLike.congr_fun hf x

/-- `svToESV ε` reflects and preserves `GradingGroup` degrees between `svGrading` and
`esvGrading`. -/
theorem mem_svGrading_iff_svToESV {ε : ShiftParam} (g : GradingGroup) (x : SchrodingerWitt ε) :
    x ∈ svGrading ε g ↔ svToESV ε x ∈ esvGrading ε g := by
  by_cases hj : ∃ j : ℤ, g = evenDeg j
  · rcases hj with ⟨j, rfl⟩; rw [mem_svGrading_evenDeg, mem_esvGrading_evenDeg]; constructor
    · rintro ⟨a, b, rfl⟩; exact ⟨a, b, 0, by simp⟩
    · rintro ⟨a, b, c, h⟩
      have hc : c = 0 := by
        simpa [repr_svToESV_N] using (congrArg (fun u ↦ (esvBasis ε).repr u (.N j)) h).symm
      exact ⟨a, b, svToESV_injective ε (by simpa [hc] using h)⟩
  · by_cases hs : ∃ s : ShiftedInt ε, g = oddDeg s
    · rcases hs with ⟨s, rfl⟩; rw [mem_svGrading_oddDeg, mem_esvGrading_oddDeg]
      exact ⟨fun ⟨c, h⟩ ↦ ⟨c, by simp [h]⟩,
        fun ⟨c, h⟩ ↦ ⟨c, svToESV_injective ε (by simpa using h)⟩⟩
    · push Not at hj hs
      rw [svGrading_eq_bot_of_ne ε g hj hs, esvGrading_eq_bot_of_ne ε g hj hs,
        Submodule.mem_bot, Submodule.mem_bot]
      exact ⟨fun h ↦ by simp [h], fun h ↦ svToESV_injective ε (by simpa using h)⟩

/-- Compatibility of the Lie bracket on `SchrodingerWitt ε` with `svGrading ε`. -/
instance instGradedBracketSVGrading (ε : ShiftParam) :
    SetLike.GradedBracket (svGrading ε) (svGrading ε) where
  bracket_mem {g₁ g₂ x y} hx hy := (mem_svGrading_iff_svToESV _ _).mpr <| by
    rw [LieHom.map_lie]
    exact SetLike.GradedBracket.bracket_mem
      ((mem_svGrading_iff_svToESV _ _).mp hx) ((mem_svGrading_iff_svToESV _ _).mp hy)

/-- `SchrodingerWitt ε` is a `GradingGroup`-graded Lie algebra over `ℂ`. -/
noncomputable instance instGradedLieAlgebraSV (ε : ShiftParam) :
    GradedLieAlgebra (svGrading ε) where

/-! #### Outer Derivations `D_1, D_2, D_3` of `SV(ε)` -/

private theorem mkSVDerivation_leibniz {ε : ShiftParam}
    (D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε)
    (hbasis : ∀ i j : SVBasisIdx ε,
      D ⁅svBasis ε i, svBasis ε j⁆ =
        ⁅svBasis ε i, D (svBasis ε j)⁆ - ⁅svBasis ε j, D (svBasis ε i)⁆)
    (a b : SchrodingerWitt ε) :
    D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆ := by
  let lhs := (LinearMap.compl₂ (svBracketBilin ε) (.id)).compr₂ D
  let rhs := (svBracketBilin ε).compl₂ D - ((svBracketBilin ε).compl₂ D).flip
  have heq : lhs = rhs := (svBasis ε).ext fun i ↦ (svBasis ε).ext fun j ↦ by
    simpa [lhs, rhs, svBracket_def] using hbasis i j
  simpa [lhs, rhs, svBracket_def] using DFunLike.congr_fun (DFunLike.congr_fun heq a) b

/-- First outer derivation $D_1$ of $\mathrm{SV}(\varepsilon)$: $D_1(L_m) = M_m$, $0$ else. -/
noncomputable def svD1 (ε : ShiftParam) :
    LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε) where
  toLinearMap := (svBasis ε).constr ℂ fun | .L m => svM m | .Y _ => 0 | .M _ => 0
  leibniz' a b := by
    refine mkSVDerivation_leibniz _ (fun i j ↦ ?_) a b
    rcases i with m | m | m <;> rcases j with n | n | n <;>
      simp only [svBracket_def, svBracketBilin_basis, svBracketOnBasis, map_smul, map_zero,
        Module.Basis.constr_basis, svL, svY, svM, lie_zero, sub_zero, smul_zero]
    rw [Int.add_comm n m, ← sub_smul]; congr 1; ring

/-- Evaluation of `svD1 ε` on `svL m`. -/
@[simp] theorem svD1_svL {ε : ShiftParam} (m : ℤ) : svD1 ε (svL m) = svM m := by simp [svD1, svL]
/-- Evaluation of `svD1 ε` on `svY n`. -/
@[simp] theorem svD1_svY {ε : ShiftParam} (n : ShiftedInt ε) : svD1 ε (svY n) = 0 := by
  simp [svD1, svY]
/-- Evaluation of `svD1 ε` on `svM m`. -/
@[simp] theorem svD1_svM {ε : ShiftParam} (m : ℤ) : svD1 ε (svM m) = 0 := by simp [svD1, svM]

/-- Second outer derivation $D_2$ of $\mathrm{SV}(\varepsilon)$: $D_2(L_m) = m M_m$, $0$ else. -/
noncomputable def svD2 (ε : ShiftParam) :
    LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε) where
  toLinearMap := (svBasis ε).constr ℂ fun | .L m => (m : ℂ) • svM m | .Y _ => 0 | .M _ => 0
  leibniz' a b := by
    refine mkSVDerivation_leibniz _ (fun i j ↦ ?_) a b
    rcases i with m | m | m <;> rcases j with n | n | n <;>
      simp only [svBracket_def, svBracketBilin_basis, svBracketOnBasis, map_smul, map_zero,
        Module.Basis.constr_basis, svL, svY, svM, lie_zero, sub_zero, lie_smul, smul_zero]
    simp only [smul_smul, Int.add_comm n m, ← sub_smul]; congr 1; push_cast; ring

/-- Evaluation of `svD2 ε` on `svL m`. -/
@[simp] theorem svD2_svL {ε : ShiftParam} (m : ℤ) : svD2 ε (svL m) = (m : ℂ) • svM m := by
  simp [svD2, svL]
/-- Evaluation of `svD2 ε` on `svY n`. -/
@[simp] theorem svD2_svY {ε : ShiftParam} (n : ShiftedInt ε) : svD2 ε (svY n) = 0 := by
  simp [svD2, svY]
/-- Evaluation of `svD2 ε` on `svM m`. -/
@[simp] theorem svD2_svM {ε : ShiftParam} (m : ℤ) : svD2 ε (svM m) = 0 := by simp [svD2, svM]

/-- Underlying linear map of the third outer derivation $D_3$ of $\mathrm{SV}(\varepsilon)$. -/
noncomputable def svD3Linear (ε : ShiftParam) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (svBasis ε).constr ℂ fun | .L _ => 0 | .Y n => svY n | .M m => (2 : ℂ) • svM m

private theorem svToESV_svD3Linear {ε : ShiftParam} (x : SchrodingerWitt ε) :
    svToESV ε (svD3Linear ε x) = ⁅esvN (ε := ε) 0, svToESV ε x⁆ := by
  let lhs := (svToESVLinear ε).comp (svD3Linear ε)
  let rhs := (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN 0)).comp (svToESVLinear ε)
  have heq : lhs = rhs := (svBasis ε).ext fun idx ↦ by
    rcases idx with m | n | m <;> simp [lhs, rhs, svD3Linear, svToESVLinear, svY, svM]
  simpa [lhs, rhs, svToESV_apply] using DFunLike.congr_fun heq x

/-- Third outer derivation $D_3$ of $\mathrm{SV}(\varepsilon)$: $D_3(L_m) = 0$, $D_3(Y_n) = Y_n$,
$D_3(M_m) = 2 M_m$. -/
noncomputable def svD3 (ε : ShiftParam) :
    LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε) where
  toLinearMap := svD3Linear ε
  leibniz' a b := by
    refine svToESV_injective ε ?_
    rw [svToESV_svD3Linear, LieHom.map_lie, map_sub, LieHom.map_lie, LieHom.map_lie,
      svToESV_svD3Linear, svToESV_svD3Linear, leibniz_lie, ← lie_skew (svToESV ε b)]
    abel

/-- Evaluation of `svD3 ε` on `svL m`. -/
@[simp] theorem svD3_svL {ε : ShiftParam} (m : ℤ) : svD3 ε (svL m) = 0 := by
  change svD3Linear ε (svL m) = 0; simp [svD3Linear, svL]
/-- Evaluation of `svD3 ε` on `svY n`. -/
@[simp] theorem svD3_svY {ε : ShiftParam} (n : ShiftedInt ε) : svD3 ε (svY n) = svY n := by
  change svD3Linear ε (svY n) = svY n; simp [svD3Linear, svY]
/-- Evaluation of `svD3 ε` on `svM m`. -/
@[simp] theorem svD3_svM {ε : ShiftParam} (m : ℤ) : svD3 ε (svM m) = (2 : ℂ) • svM m := by
  change svD3Linear ε (svM m) = (2 : ℂ) • svM m; simp [svD3Linear, svM]
/-- Under $\mathrm{SV}(\varepsilon) \hookrightarrow \mathrm{ESV}(\varepsilon)$, the outer
derivation $D_3$ coincides with the restriction of $\mathrm{ad}_{N_0}$. -/
@[simp] theorem svToESV_svD3 {ε : ShiftParam} (x : SchrodingerWitt ε) :
    svToESV ε (svD3 ε x) = ⁅esvN (ε := ε) 0, svToESV ε x⁆ :=
  svToESV_svD3Linear x

/-! #### Perfectness and Center of `SV(ε)` -/

/-- The Schrödinger–Witt Lie algebra $\mathrm{SV}(\varepsilon)$ is perfect. -/
theorem sv_derivedSeries_one_eq_top (ε : ShiftParam) :
    LieAlgebra.derivedSeries ℂ (SchrodingerWitt ε) 1 = ⊤ := by
  rw [eq_top_iff]
  suffices hsub : (⊤ : Submodule ℂ (SchrodingerWitt ε)) ≤
      (LieAlgebra.derivedSeries ℂ (SchrodingerWitt ε) 1).toSubmodule from fun x _ ↦ hsub trivial
  rw [← (svBasis ε).span_eq, Submodule.span_le]
  rintro _ ⟨idx, rfl⟩
  have hmem (u v : SchrodingerWitt ε) :
      ⁅u, v⁆ ∈ (LieAlgebra.derivedSeries ℂ (SchrodingerWitt ε) 1).toSubmodule :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
  rcases idx with m | n | m
  · change svL m ∈ _
    by_cases hm : m = 0
    · subst hm
      have h := Submodule.smul_mem _ (2 : ℂ)⁻¹ (hmem (svL 1) (svL (-1)))
      rw [sv_lie_L_L, smul_smul] at h; norm_num at h; exact h
    · have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      simpa [sv_lie_L_L, hm'] using Submodule.smul_mem _ (m : ℂ)⁻¹ (hmem (svL m) (svL 0))
  · change svY n ∈ _
    by_cases hn : (n : ℂ) = 0
    · have h1 := Submodule.smul_mem _ (3 : ℂ)⁻¹ (hmem (svL 2) (svY (shiftByInt (-2) n)))
      rw [sv_lie_L_Y, val_shiftByInt, shiftByInt_shiftByInt,
        show (2 : ℤ) + -2 = 0 by omega, shiftByInt_zero, hn, smul_smul] at h1
      push_cast at h1; norm_num at h1; exact h1
    · simpa [sv_lie_L_Y, hn] using Submodule.smul_mem _ (-(n : ℂ))⁻¹ (hmem (svL 0) (svY n))
  · change svM m ∈ _; simpa [sv_lie_L_M] using hmem (svL (m + 1)) (svM (-1))

private def svWeight {ε : ShiftParam} : SVBasisIdx ε → ℂ
  | .L m => m | .Y n => n | .M m => m

private theorem sv_repr_ad_L_zero {ε : ShiftParam} (z : SchrodingerWitt ε) (i : SVBasisIdx ε) :
    (svBasis ε).repr ⁅svL (ε := ε) 0, z⁆ i = -svWeight i * (svBasis ε).repr z i := by
  let lhs := ((svBasis ε).coord i).comp (LieAlgebra.ad ℂ (SchrodingerWitt ε) (svL 0))
  let rhs := -svWeight i • (svBasis ε).coord i
  have heq : lhs = rhs := (svBasis ε).ext fun k ↦ by
    have hk : ⁅svL (ε := ε) 0, svBasis ε k⁆ = -svWeight k • svBasis ε k := by
      rcases k with m | n | m
      · change ⁅svL 0, svL m⁆ = -svWeight (.L m) • svL m; simp [svWeight, neg_smul]
      · change ⁅svL 0, svY n⁆ = -svWeight (.Y n) • svY n; simp [svWeight, neg_smul]
      · change ⁅svL 0, svM m⁆ = -svWeight (.M m) • svM m; simp [svWeight, neg_smul]
    classical
    by_cases hki : k = i
    · subst hki; simp [lhs, rhs, hk]
    · simp [lhs, rhs, hk, hki]
  simpa [lhs, rhs] using DFunLike.congr_fun heq z

private theorem sv_lie_svM_zero_right {ε : ShiftParam} (y : SchrodingerWitt ε) :
    ⁅y, svM (ε := ε) 0⁆ = 0 := by
  let f := (svBracketBilin ε).flip (svM 0)
  have hf : f = 0 := (svBasis ε).ext fun idx ↦ by
    simp only [f, LinearMap.flip_apply, LinearMap.zero_apply, ← svBracket_def]
    rcases idx with m | n | m
    · change ⁅svL (ε := ε) m, svM 0⁆ = 0; simp
    · change ⁅svY n, svM 0⁆ = 0; simp
    · change ⁅svM (ε := ε) m, svM 0⁆ = 0; simp
  simpa [f, svBracket_def] using DFunLike.congr_fun hf y

/-- An element of `SchrodingerWitt ε` is central iff it is a scalar multiple of $M_0$. -/
theorem mem_sv_center_iff {ε : ShiftParam} (x : SchrodingerWitt ε) :
    x ∈ LieAlgebra.center ℂ (SchrodingerWitt ε) ↔ ∃ c : ℂ, x = c • svM 0 := by
  rw [LieModule.mem_maxTrivSubmodule]; constructor
  · intro hx
    let n₀ : ShiftedInt ε := mkShiftedInt ε 0
    let a := (svBasis ε).repr x (.L 0); let b := (svBasis ε).repr x (.Y n₀)
    let c := (svBasis ε).repr x (.M 0)
    have hx_zero {i : SVBasisIdx ε} (hw : svWeight i ≠ 0) : (svBasis ε).repr x i = 0 := by
      have hi0 : -svWeight i * (svBasis ε).repr x i = 0 := by
        rw [← sv_repr_ad_L_zero x i, hx (svL 0), map_zero, Finsupp.zero_apply]
      exact (mul_eq_zero.mp hi0).resolve_left (neg_ne_zero.mpr hw)
    have hx_decomp : x = a • svL 0 + b • svY n₀ + c • svM 0 := by
      apply (svBasis ε).repr.injective; ext i; rcases i with m | n | m
      · by_cases hm : m = 0
        · subst hm; simp [a]
        · simp [hx_zero (i := .L m) (Int.cast_ne_zero.mpr hm), hm]
      · by_cases hn : n = n₀
        · subst hn; simp [b]
        · simp [hx_zero (i := .Y n) (shiftedInt_val_ne_zero_of_ne_mkZero hn), hn]
      · by_cases hm : m = 0
        · subst hm; simp [c]
        · simp [hx_zero (i := .M m) (Int.cast_ne_zero.mpr hm), hm]
    have hL2 : (a * 2) • svL 2 + (b * ((2 : ℂ) / 2 - (n₀ : ℂ))) • svY (shiftByInt 2 n₀) = 0 := by
      have h := hx (svL 2); rw [hx_decomp] at h; simpa [lie_add, lie_smul, smul_smul] using h
    have ha : a = 0 := (mul_eq_zero.mp (by
      simpa [Finsupp.single_apply] using
        congrArg (fun u ↦ (svBasis ε).repr u (.L 2)) hL2)).resolve_right two_ne_zero
    have hb_coeff : (2 : ℂ) / 2 - (n₀ : ℂ) ≠ 0 := by
      rcases shiftParam_eq_zero_or_half ε with rfl | rfl
      · simp [n₀]
      · simp [n₀]; norm_num
    have hb : b = 0 := (mul_eq_zero.mp (by
      simpa [Finsupp.single_apply] using
        congrArg (fun u ↦ (svBasis ε).repr u (.Y (shiftByInt 2 n₀))) hL2)).resolve_right hb_coeff
    exact ⟨c, by simp [hx_decomp, ha, hb]⟩
  · rintro ⟨c, rfl⟩ y; rw [lie_smul, sv_lie_svM_zero_right, smul_zero]

/-- The center of $\mathrm{SV}(\varepsilon)$ is $\mathrm{Span}_{\mathbb{C}}\{M_0\}$. -/
theorem sv_center_eq_span_svM_zero (ε : ShiftParam) :
    (LieAlgebra.center ℂ (SchrodingerWitt ε)).toSubmodule =
      Submodule.span ℂ {svM (ε := ε) 0} := by
  ext x; change x ∈ LieAlgebra.center ℂ (SchrodingerWitt ε) ↔ _
  rw [mem_sv_center_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

end Papers.arxiv_2610_23382
