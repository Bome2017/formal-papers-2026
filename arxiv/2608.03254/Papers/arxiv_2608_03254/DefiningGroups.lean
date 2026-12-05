module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.RingUnits.GroupBasis
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Defining Groups and Derived Subgroup for Verbeken's Counterexamples

This module constructs the finite groups, normal subgroups, centralizers, and derived subgroup
structure from Section 2 (plus the outer `W`-involution `δ` from Section 3) of Brecht F.
Verbeken's paper (`arXiv:2608.03254v1`) on cyclic-by-abelian counterexamples to the second and
third Zassenhaus conjectures.

## Main declarations

- `Papers.«arxiv-2608.03254».wAction`, `Papers.«arxiv-2608.03254».W`,
  `Papers.«arxiv-2608.03254».wGen`, `Papers.«arxiv-2608.03254».bGen`,
  `Papers.«arxiv-2608.03254».cGen`, `Papers.«arxiv-2608.03254».zGen`,
  `Papers.«arxiv-2608.03254».wNormalFormEquiv`, `Papers.«arxiv-2608.03254».delta`.
- `Papers.«arxiv-2608.03254».MGroup`, `Papers.«arxiv-2608.03254».NGroup`,
  `Papers.«arxiv-2608.03254».QGroup`, `Papers.«arxiv-2608.03254».FGroup`,
  `Papers.«arxiv-2608.03254».fAction`, `Papers.«arxiv-2608.03254».VerbekenGroup`,
  `Papers.«arxiv-2608.03254».mSubgroup`, `Papers.«arxiv-2608.03254».nSubgroup`,
  `Papers.«arxiv-2608.03254».qSubgroup`, `Papers.«arxiv-2608.03254».mnSubgroup`,
  `Papers.«arxiv-2608.03254».fSubgroup`, `Papers.«arxiv-2608.03254».wSubgroup`,
  `Papers.«arxiv-2608.03254».projMHom`, `Papers.«arxiv-2608.03254».projNHom`,
  `Papers.«arxiv-2608.03254».natCard_subgroup_of_retract`.
- `Papers.«arxiv-2608.03254».centralizerM`, `Papers.«arxiv-2608.03254».centralizerN`,
  `Papers.«arxiv-2608.03254».centralizerQ`,
  `Papers.«arxiv-2608.03254».commutatorWEqCyclicFour`,
  `Papers.«arxiv-2608.03254».commutatorEquivCyclic`,
  `Papers.«arxiv-2608.03254».abelianizationQuotientEquiv`,
  `Papers.«arxiv-2608.03254».isCyclicByAbelian_verbekenGroup`.

## Source correspondence (`arXiv:2608.03254v1`)

- `\eqref{eq:Wpresentation}`: `W`, `wAction`, `wGen`, `bGen`, `cGen`, `zGen`, `wNormalFormEquiv`.
- `\eqref{eq:delta}`: `delta`.
- `\eqref{eq:actions}`, `\eqref{eq:Gdef}`: `MGroup`, `NGroup`, `QGroup`, `FGroup`, `fAction`,
  `VerbekenGroup`, `mElem`, `nElem`, `qElem`, `wElem`, `bElem`, `cElem`, `zElem`, `mSubgroup`,
  `nSubgroup`, `qSubgroup`, `mnSubgroup`, `fSubgroup`, `wSubgroup`, `projMHom`, `projNHom`.
- `\eqref{eq:actioncentralizers}`: `centralizerM_eq`, `centralizerN_eq`, `centralizerQ_eq`.
- `\label{lem:Wcalculations}`, `\eqref{eq:cy}`, `\eqref{eq:wcy}`: `commutator_W_eq`,
  `commutatorWEqCyclicFour`, `centralizer_wGen`, `centralizer_bGen`, `centralizer_cGen`,
  `centralizer_wGen_mul_cGen`, `conj_cGen_normalForm`, `conj_wGen_mul_cGen_normalForm`,
  `odd_of_conj_cGen_eq_zGen_mul_cGen`, `conj_nElem_of_conj_cGen_eq_zGen_mul_cGen`,
  `conj_mElem_of_conj_wGen_mul_cGen_eq`, `centralizerQ_inf_centralizer_bGen`,
  `closure_zGen_bGen_le_centralizerM`.
- `\label{prop:derived}`: `commutator_verbekenGroup_eq`, `commutatorEquivCyclic`,
  `abelianizationQuotientEquiv`, `isCyclicByAbelian_verbekenGroup`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2608_03254

/-! ### 1. The 2-group `W` (`\eqref{eq:Wpresentation}`) and outer involution `delta` -/

/-- Inversion automorphism of a commutative group `A`. -/
def commInvAut (A : Type*) [CommGroup A] : MulAut A where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

@[simp] theorem commInvAut_apply {A : Type*} [CommGroup A] (x : A) :
    commInvAut A x = x⁻¹ := by rfl

/-- Product of two group automorphisms on `A × B`. -/
def prodAut {A B : Type*} [Group A] [Group B] (ea : MulAut A) (eb : MulAut B) :
    MulAut (A × B) where
  toFun x := (ea x.1, eb x.2)
  invFun x := (ea.symm x.1, eb.symm x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] theorem prodAut_apply {A B : Type*} [Group A] [Group B]
    (ea : MulAut A) (eb : MulAut B) (x : A × B) : prodAut ea eb x = (ea x.1, eb x.2) := by rfl

private def zmod8FiveAut : MulAut (Multiplicative (ZMod 8)) where
  toFun x := x ^ 5
  invFun x := x ^ 5
  left_inv := by decide
  right_inv := by decide
  map_mul' x y := mul_pow x y 5

/-- Action of `C₂ × C₂` on `C₈` by inversion on the first factor and `5`-th powers on the second. -/
def wAction :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 8)) where
  toFun u := (if u.1 = 1 then 1 else commInvAut (Multiplicative (ZMod 8))) *
    (if u.2 = 1 then 1 else zmod8FiveAut)
  map_one' := rfl
  map_mul' u v := by ext x; revert u v x; decide

@[simp] theorem wAction_b_apply (x : Multiplicative (ZMod 8)) :
    wAction (Multiplicative.ofAdd 1, 1) x = x⁻¹ := by revert x; decide
@[simp] theorem wAction_c_apply (x : Multiplicative (ZMod 8)) :
    wAction (1, Multiplicative.ofAdd 1) x = x ^ 5 := by revert x; decide

/-- The 2-group `W = C₈ ⋊ (C₂ × C₂)` of order `32` with presentation `\eqref{eq:Wpresentation}`. -/
@[reducible, expose] def W : Type :=
  Multiplicative (ZMod 8) ⋊[wAction] (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))

/-- Finite enumeration on `W`. -/
instance instFintypeW : Fintype W := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
/-- Finiteness instance on `W`. -/
instance instFiniteW : Finite W := Finite.of_fintype W

/-- Generator `w` of order `8` in `W`. -/
def wGen : W := SemidirectProduct.inl (Multiplicative.ofAdd 1)
theorem wGen_def : wGen = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by rfl
/-- Generator `b` of order `2` in `W`, inverting `w`. -/
def bGen : W := SemidirectProduct.inr (Multiplicative.ofAdd 1, 1)
theorem bGen_def : bGen = SemidirectProduct.inr (Multiplicative.ofAdd 1, 1) := by rfl
/-- Generator `c` of order `2` in `W`, raising `w` to the `5`-th power. -/
def cGen : W := SemidirectProduct.inr (1, Multiplicative.ofAdd 1)
theorem cGen_def : cGen = SemidirectProduct.inr (1, Multiplicative.ofAdd 1) := by rfl
/-- Central involution `z = w ^ 4` of `W`. -/
def zGen : W := wGen ^ 4
theorem zGen_def : zGen = wGen ^ 4 := by rfl

@[simp] theorem wGen_pow_eight : wGen ^ 8 = 1 := by decide
@[simp] theorem bGen_sq : bGen ^ 2 = 1 := by decide
@[simp] theorem cGen_sq : cGen ^ 2 = 1 := by decide
@[simp] theorem bGen_mul_bGen : bGen * bGen = 1 := by decide
@[simp] theorem cGen_mul_cGen : cGen * cGen = 1 := by decide
@[simp] theorem bGen_inv : bGen⁻¹ = bGen := by decide
@[simp] theorem cGen_inv : cGen⁻¹ = cGen := by decide
/-- `b` and `c` commute in `W`. -/
theorem commute_bGen_cGen : Commute bGen cGen := by rw [commute_iff_eq]; decide
/-- Conjugating `w` by `b` inverts `w`. -/
theorem bGen_conj_wGen : bGen⁻¹ * wGen * bGen = wGen⁻¹ := by decide
@[simp] theorem bGen_mul_wGen_mul_bGen : bGen * wGen * bGen = wGen⁻¹ := by decide
/-- Conjugating `w` by `c` sends `w` to `w ^ 5`. -/
theorem cGen_conj_wGen : cGen⁻¹ * wGen * cGen = wGen ^ 5 := by decide
@[simp] theorem cGen_mul_wGen_mul_cGen : cGen * wGen * cGen = wGen ^ 5 := by decide
/-- `w ^ 4 = z` in `W`. -/
theorem wGen_pow_four : wGen ^ 4 = zGen := by rfl
/-- `z` lies in the center of `W`. -/
theorem zGen_mem_center : zGen ∈ Subgroup.center W := by rw [Subgroup.mem_center_iff]; decide
@[simp] theorem zGen_sq : zGen ^ 2 = 1 := by decide
/-- `z ≠ 1` in `W`. -/
theorem zGen_ne_one : zGen ≠ 1 := by decide

/-- Normal form bijection `(i, j, k) ↦ w ^ i * b ^ j * c ^ k` from `Fin 8 × Fin 2 × Fin 2` to `W`.
-/
def wNormalFormEquiv : Fin 8 × Fin 2 × Fin 2 ≃ W where
  toFun p := wGen ^ (p.1 : ℕ) * bGen ^ (p.2.1 : ℕ) * cGen ^ (p.2.2 : ℕ)
  invFun y := (Multiplicative.toAdd y.left,
    (Multiplicative.toAdd y.right.1, Multiplicative.toAdd y.right.2))
  left_inv := by decide
  right_inv := by decide

@[simp, grind =] theorem wNormalFormEquiv_apply (p : Fin 8 × Fin 2 × Fin 2) :
    wNormalFormEquiv p = wGen ^ (p.1 : ℕ) * bGen ^ (p.2.1 : ℕ) * cGen ^ (p.2.2 : ℕ) := by rfl
@[simp] theorem wNormalFormEquiv_symm_apply (y : W) :
    wNormalFormEquiv.symm y = (Multiplicative.toAdd y.left,
      (Multiplicative.toAdd y.right.1, Multiplicative.toAdd y.right.2)) := by rfl

/-- Every `y : W` has the normal form `w ^ i * b ^ j * c ^ k`. -/
theorem exists_wNormalForm (y : W) :
    ∃ (i : Fin 8) (j k : Fin 2), y = wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ) :=
  ⟨(wNormalFormEquiv.symm y).1, (wNormalFormEquiv.symm y).2.1, (wNormalFormEquiv.symm y).2.2,
    (wNormalFormEquiv.apply_symm_apply y).symm⟩

@[simp] theorem card_W : Fintype.card W = 32 := by decide
/-- `W` has `Nat.card W = 32`. -/
theorem natCard_W : Nat.card W = 32 := by rw [Nat.card_eq_fintype_card, card_W]

private lemma pow_mod_two {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1) (n : ℕ) :
    g ^ n = g ^ (n % 2) := by
  nth_rw 1 [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul, hg, one_pow, one_mul]

/-- Homomorphism out of `W` specified by three commuting involutions `gw`, `gb`, `gc`. -/
def liftFromW {G : Type*} [Group G] (gw gb gc : G) (hw : gw ^ 2 = 1) (hb : gb ^ 2 = 1)
    (hc : gc ^ 2 = 1) (hwb : Commute gw gb) (hwc : Commute gw gc) (hbc : Commute gb gc) :
    W →* G where
  toFun y := gw ^ (Multiplicative.toAdd y.left).val * gb ^ (Multiplicative.toAdd y.right.1).val *
    gc ^ (Multiplicative.toAdd y.right.2).val
  map_one' := by simp
  map_mul' x y := by
    have hl : (Multiplicative.toAdd (x * y).left).val % 2 =
        ((Multiplicative.toAdd x.left).val + (Multiplicative.toAdd y.left).val) % 2 := by
      revert x y; decide
    have hr1 : (Multiplicative.toAdd (x * y).right.1).val % 2 =
        ((Multiplicative.toAdd x.right.1).val + (Multiplicative.toAdd y.right.1).val) % 2 := by
      revert x y; decide
    have hr2 : (Multiplicative.toAdd (x * y).right.2).val % 2 =
        ((Multiplicative.toAdd x.right.2).val + (Multiplicative.toAdd y.right.2).val) % 2 := by
      revert x y; decide
    have hw_mul : gw ^ (Multiplicative.toAdd (x * y).left).val =
        gw ^ (Multiplicative.toAdd x.left).val * gw ^ (Multiplicative.toAdd y.left).val := by
      rw [pow_mod_two hw, hl, ← pow_mod_two hw, pow_add]
    have hb_mul : gb ^ (Multiplicative.toAdd (x * y).right.1).val =
        gb ^ (Multiplicative.toAdd x.right.1).val * gb ^ (Multiplicative.toAdd y.right.1).val := by
      rw [pow_mod_two hb, hr1, ← pow_mod_two hb, pow_add]
    have hc_mul : gc ^ (Multiplicative.toAdd (x * y).right.2).val =
        gc ^ (Multiplicative.toAdd x.right.2).val * gc ^ (Multiplicative.toAdd y.right.2).val := by
      rw [pow_mod_two hc, hr2, ← pow_mod_two hc, pow_add]
    rw [hw_mul, hb_mul, hc_mul]
    let wx := gw ^ (Multiplicative.toAdd x.left).val
    let wy := gw ^ (Multiplicative.toAdd y.left).val
    let bx := gb ^ (Multiplicative.toAdd x.right.1).val
    let by_ := gb ^ (Multiplicative.toAdd y.right.1).val
    let cx := gc ^ (Multiplicative.toAdd x.right.2).val
    let cy := gc ^ (Multiplicative.toAdd y.right.2).val
    have hc1 : (bx * cx) * wy = wy * (bx * cx) :=
      ((hwb.symm.pow_pow _ _).mul_left (hwc.symm.pow_pow _ _)).eq
    have hc2 : cx * by_ = by_ * cx := (hbc.symm.pow_pow _ _).eq
    calc wx * wy * (bx * by_) * (cx * cy) = wx * (wy * (bx * cx)) * by_ * cy := by
          simp only [mul_assoc]; congr 3; rw [← mul_assoc, ← hc2, mul_assoc]
      _ = wx * bx * cx * (wy * by_ * cy) := by rw [← hc1]; group

/-- Evaluation of `liftFromW` on `wGen`. -/
theorem liftFromW_wGen {G : Type*} [Group G] (gw gb gc : G) (hw : gw ^ 2 = 1)
    (hb : gb ^ 2 = 1) (hc : gc ^ 2 = 1) (hwb : Commute gw gb) (hwc : Commute gw gc)
    (hbc : Commute gb gc) : liftFromW gw gb gc hw hb hc hwb hwc hbc wGen = gw := by
  have h1 : (Multiplicative.toAdd wGen.left).val = 1 := by decide
  have h2 : wGen.right = 1 := rfl
  change gw ^ _ * gb ^ _ * gc ^ _ = gw; rw [h1, h2]; simp

/-- Evaluation of `liftFromW` on `bGen`. -/
theorem liftFromW_bGen {G : Type*} [Group G] (gw gb gc : G) (hw : gw ^ 2 = 1)
    (hb : gb ^ 2 = 1) (hc : gc ^ 2 = 1) (hwb : Commute gw gb) (hwc : Commute gw gc)
    (hbc : Commute gb gc) : liftFromW gw gb gc hw hb hc hwb hwc hbc bGen = gb := by
  have h1 : bGen.left = 1 := rfl
  have h2 : (Multiplicative.toAdd bGen.right.1).val = 1 ∧ bGen.right.2 = 1 := by decide
  change gw ^ _ * gb ^ _ * gc ^ _ = gb; rw [h1, h2.1, h2.2]; simp

/-- Evaluation of `liftFromW` on `cGen`. -/
theorem liftFromW_cGen {G : Type*} [Group G] (gw gb gc : G) (hw : gw ^ 2 = 1)
    (hb : gb ^ 2 = 1) (hc : gc ^ 2 = 1) (hwb : Commute gw gb) (hwc : Commute gw gc)
    (hbc : Commute gb gc) : liftFromW gw gb gc hw hb hc hwb hwc hbc cGen = gc := by
  have h1 : cGen.left = 1 ∧ cGen.right.1 = 1 := ⟨rfl, rfl⟩
  have h2 : (Multiplicative.toAdd cGen.right.2).val = 1 := by decide
  change gw ^ _ * gb ^ _ * gc ^ _ = gc; rw [h1.1, h1.2, h2]; simp

/-- Every image of `liftFromW` is equal to its own inverse. -/
theorem liftFromW_inv_eq {G : Type*} [Group G] (gw gb gc : G) (hw : gw ^ 2 = 1)
    (hb : gb ^ 2 = 1) (hc : gc ^ 2 = 1) (hwb : Commute gw gb) (hwc : Commute gw gc)
    (hbc : Commute gb gc) (y : W) :
    (liftFromW gw gb gc hw hb hc hwb hwc hbc y)⁻¹ = liftFromW gw gb gc hw hb hc hwb hwc hbc y := by
  refine inv_eq_of_mul_eq_one_right ?_; rw [← map_mul]
  have hy2 : ∀ x : W, (Multiplicative.toAdd (x * x).left).val % 2 = 0 ∧
      (x * x).right = 1 := by decide
  rcases hy2 y with ⟨hl, hr⟩
  change gw ^ _ * gb ^ _ * gc ^ _ = 1; rw [pow_mod_two hw, hl, hr]; simp

/-- Involutive automorphism `δ` of `W` sending `c ↦ zc`, `w ↦ w`, and `b ↦ b`. -/
def delta : MulAut W where
  toFun y := zGen ^ (Multiplicative.toAdd y.right.2).val * y
  invFun y := zGen ^ (Multiplicative.toAdd y.right.2).val * y
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

@[simp] theorem delta_wGen : delta wGen = wGen := by decide
@[simp] theorem delta_bGen : delta bGen = bGen := by decide
@[simp] theorem delta_cGen : delta cGen = zGen * cGen := by decide
@[simp] theorem delta_zGen : delta zGen = zGen := by decide
@[simp] theorem delta_apply_delta (y : W) : delta (delta y) = y := by revert y; decide
@[simp] theorem delta_mul_self : delta * delta = 1 := by ext y : 1; exact delta_apply_delta y
@[simp] theorem delta_symm : delta.symm = delta := by rfl

/-- Invariance of `liftFromW` under the outer involution `delta` of `W`. -/
theorem liftFromW_delta {G : Type*} [Group G] (gw gb gc : G) (hw : gw ^ 2 = 1)
    (hb : gb ^ 2 = 1) (hc : gc ^ 2 = 1) (hwb : Commute gw gb) (hwc : Commute gw gc)
    (hbc : Commute gb gc) (y : W) :
    liftFromW gw gb gc hw hb hc hwb hwc hbc (delta y) =
      liftFromW gw gb gc hw hb hc hwb hwc hbc y := by
  have hd : ∀ x : W, (Multiplicative.toAdd (delta x).left).val % 2 =
      (Multiplicative.toAdd x.left).val % 2 ∧ (delta x).right = x.right := by decide
  rcases hd y with ⟨hl, hr⟩
  change gw ^ _ * gb ^ _ * gc ^ _ = gw ^ _ * gb ^ _ * gc ^ _
  rw [pow_mod_two hw, hl, ← pow_mod_two hw, hr]

/-! ### 2. Factors `M, N, Q`, diagonal action `\eqref{eq:actions}`, and `VerbekenGroup r` -/

/-- Cyclic factor `M = C₅` (`Multiplicative (ZMod 5)`). -/
abbrev MGroup : Type := Multiplicative (ZMod 5)
/-- Cyclic factor `N = C₃` (`Multiplicative (ZMod 3)`). -/
abbrev NGroup : Type := Multiplicative (ZMod 3)
/-- Auxiliary cyclic factor `Q = Cᵣ` (`Multiplicative (ZMod r)`). -/
abbrev QGroup (r : ℕ) : Type := Multiplicative (ZMod r)
/-- Direct product `F = M × N × Q` (`MGroup × NGroup × QGroup r`). -/
abbrev FGroup (r : ℕ) : Type := MGroup × NGroup × QGroup r

/-- Canonical generator `m` of `MGroup` (`Multiplicative.ofAdd 1`). -/
def mGen : MGroup := Multiplicative.ofAdd 1
theorem mGen_def : mGen = Multiplicative.ofAdd 1 := by rfl
@[simp] theorem mGen_pow_five : mGen ^ 5 = 1 := by decide
theorem mGen_ne_inv : mGen ≠ mGen⁻¹ := by decide

/-- Canonical generator `n` of `NGroup` (`Multiplicative.ofAdd 1`). -/
def nGen : NGroup := Multiplicative.ofAdd 1
theorem nGen_def : nGen = Multiplicative.ofAdd 1 := by rfl
@[simp] theorem nGen_pow_three : nGen ^ 3 = 1 := by decide
theorem nGen_ne_inv : nGen ≠ nGen⁻¹ := by decide

/-- Canonical generator `q` of `QGroup r` (`Multiplicative.ofAdd 1`). -/
def qGen (r : ℕ) : QGroup r := Multiplicative.ofAdd 1
theorem qGen_def (r : ℕ) : qGen r = Multiplicative.ofAdd 1 := by rfl

private lemma qGroup_pow_self {r : ℕ} (q : QGroup r) : q ^ r = 1 := by
  change Multiplicative.ofAdd (r • Multiplicative.toAdd q) = Multiplicative.ofAdd 0; simp

@[simp] theorem qGen_pow (r : ℕ) : qGen r ^ r = 1 := qGroup_pow_self (qGen r)

@[simp] theorem zpowers_qGen (r : ℕ) : Subgroup.zpowers (qGen r) = ⊤ := by
  rw [eq_top_iff]; rintro x -; rw [Subgroup.mem_zpowers_iff]
  rcases eq_or_ne r 0 with rfl | hr
  · let z : ℤ := Multiplicative.toAdd (x : Multiplicative ℤ)
    exact ⟨z, by change Multiplicative.ofAdd (z * (1 : ℤ)) = _; rw [mul_one]; rfl⟩
  · have : NeZero r := ⟨hr⟩
    exact ⟨(Multiplicative.toAdd x).val, by
      change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod r)) = x; simp⟩

@[simp] theorem zpowers_mGen : Subgroup.zpowers mGen = ⊤ := zpowers_qGen 5
@[simp] theorem zpowers_nGen : Subgroup.zpowers nGen = ⊤ := zpowers_qGen 3

/-- For `1 < r`, `qGen r ≠ 1`. -/
theorem qGen_ne_one {r : ℕ} (hr : 1 < r) : qGen r ≠ 1 := fun h ↦ by
  have h0 : ((1 : ℕ) : ZMod r) = 0 := by simpa [qGen_def] using congrArg Multiplicative.toAdd h
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 r).mp h0); omega

/-- For `1 < r` and `Nat.Coprime r 30`, `qGen r ≠ (qGen r)⁻¹`. -/
theorem qGen_ne_inv {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) : qGen r ≠ (qGen r)⁻¹ := by
  intro h
  have h2r : 2 < r := by
    by_contra hle; obtain rfl : r = 2 := by omega
    exact absurd hcop (by decide)
  have hadd : (1 : ZMod r) = -1 := Multiplicative.toAdd.injective h
  have htwo : ((2 : ℕ) : ZMod r) = 0 := by
    calc ((2 : ℕ) : ZMod r) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [← hadd]
      _ = 0 := neg_add_cancel 1
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp htwo); omega

private def fwAut (r : ℕ) : MulAut (FGroup r) :=
  prodAut (commInvAut MGroup) (prodAut (commInvAut NGroup) (MulEquiv.refl (QGroup r)))
private def fcAut (r : ℕ) : MulAut (FGroup r) :=
  prodAut (commInvAut MGroup) (prodAut (MulEquiv.refl NGroup) (commInvAut (QGroup r)))

/-- Diagonal action of `W` on `FGroup r` from `\eqref{eq:actions}`. -/
def fAction (r : ℕ) : W →* MulAut (FGroup r) :=
  liftFromW (fwAut r) 1 (fcAut r)
    (by ext x : 1; simp [sq, MulAut.mul_apply, fwAut]) (one_pow 2)
    (by ext x : 1; simp [sq, MulAut.mul_apply, fcAut]) (Commute.one_right _)
    (by rw [commute_iff_eq]; ext x : 1; simp [MulAut.mul_apply, fwAut, fcAut]) (Commute.one_left _)

@[simp] theorem fAction_wGen_apply (r : ℕ) (f : FGroup r) :
    fAction r wGen f = (f.1⁻¹, f.2.1⁻¹, f.2.2) := by rw [fAction, liftFromW_wGen]; rfl
@[simp] theorem fAction_bGen (r : ℕ) : fAction r bGen = 1 := liftFromW_bGen _ _ _ _ _ _ _ _ _
@[simp] theorem fAction_cGen_apply (r : ℕ) (f : FGroup r) :
    fAction r cGen f = (f.1⁻¹, f.2.1, f.2.2⁻¹) := by rw [fAction, liftFromW_cGen]; rfl
@[simp] theorem fAction_wGen_sq (r : ℕ) : fAction r (wGen ^ 2) = 1 := by
  rw [sq, map_mul]; ext x : 1; simp [MulAut.mul_apply]
@[simp] theorem fAction_zGen (r : ℕ) : fAction r zGen = 1 := by
  rw [show zGen = (wGen ^ 2) ^ 2 by decide, map_pow, fAction_wGen_sq, one_pow]
@[simp] theorem fAction_apply_inv (r : ℕ) (y : W) : (fAction r y)⁻¹ = fAction r y :=
  liftFromW_inv_eq _ _ _ _ _ _ _ _ _ y
@[simp] theorem fAction_inv (r : ℕ) (y : W) : fAction r y⁻¹ = fAction r y := by
  rw [map_inv, fAction_apply_inv]
@[simp] theorem fAction_delta (r : ℕ) (y : W) : fAction r (delta y) = fAction r y :=
  liftFromW_delta _ _ _ _ _ _ _ _ _ y

private lemma mulAut_involutive_pow_apply {A : Type*} [Mul A] {e : MulAut A}
    (he : ∀ a, e (e a) = a) (t : ℕ) (a : A) : ((e ^ t) a) = if Even t then a else e a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', MulAut.mul_apply, ih]; rcases Nat.even_or_odd t with ht | ht
    · simp [ht, show ¬ Even (t + 1) by simpa [Nat.even_add_one] using ht]
    · have hnt := Nat.not_even_iff_odd.mpr ht
      simp [hnt, show Even (t + 1) by simpa [Nat.even_add_one] using hnt, he]

/-- Explicit coordinate formula for `fAction r` on `wGen ^ i * bGen ^ j * cGen ^ k`. -/
theorem fAction_normalForm_apply (r i j k : ℕ) (f : FGroup r) :
    fAction r (wGen ^ i * bGen ^ j * cGen ^ k) f =
      (if Even (i + k) then f.1 else f.1⁻¹, if Even i then f.2.1 else f.2.1⁻¹,
       if Even k then f.2.2 else f.2.2⁻¹) := by
  have hw := mulAut_involutive_pow_apply (e := fAction r wGen) (fun a ↦ by simp) i
  have hc := mulAut_involutive_pow_apply (e := fAction r cGen) (fun a ↦ by simp) k
  simp only [map_mul, map_pow, fAction_bGen, one_pow, mul_one, MulAut.mul_apply, hw, hc]
  rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd k with hk | hk
  · simp [hi, hk, hi.add hk]
  · have hnk := Nat.not_even_iff_odd.mpr hk
    have hnik : ¬ Even (i + k) := fun h ↦ hnk ((Nat.even_add.mp h).mp hi); simp [hi, hnk, hnik]
  · have hni := Nat.not_even_iff_odd.mpr hi
    have hnik : ¬ Even (i + k) := fun h ↦ hni ((Nat.even_add.mp h).mpr hk); simp [hni, hk, hnik]
  · simp [Nat.not_even_iff_odd.mpr hi, Nat.not_even_iff_odd.mpr hk, hi.add_odd hk]

/-- Verbeken's group `G_r = (C₅ × C₃ × Cᵣ) ⋊ W` (`FGroup r ⋊[fAction r] W`). -/
@[reducible, expose] def VerbekenGroup (r : ℕ) : Type := FGroup r ⋊[fAction r] W
/-- Finite enumeration on `VerbekenGroup r` for `[NeZero r]`. -/
instance instFintypeVerbekenGroup (r : ℕ) [NeZero r] : Fintype (VerbekenGroup r) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
/-- Finiteness instance on `VerbekenGroup r` for `[NeZero r]`. -/
instance instFiniteVerbekenGroup (r : ℕ) [NeZero r] : Finite (VerbekenGroup r) :=
  Finite.of_fintype (VerbekenGroup r)

/-- Order formula `Nat.card (VerbekenGroup r) = 480 * r` under `[NeZero r]`. -/
theorem natCard_verbekenGroup (r : ℕ) [NeZero r] : Nat.card (VerbekenGroup r) = 480 * r := by
  rw [SemidirectProduct.card, natCard_W, Nat.card_eq_fintype_card]; simp; ring

/-- Order formula `Nat.card (VerbekenGroup r) = 480 * r` for `0 < r`. -/
theorem natCard_verbekenGroup_of_pos {r : ℕ} (hr : 0 < r) :
    Nat.card (VerbekenGroup r) = 480 * r := by
  have : NeZero r := ⟨by omega⟩; exact natCard_verbekenGroup r

/-- Embedded generator `m` of `M` in `VerbekenGroup r`. -/
def mElem (r : ℕ) : VerbekenGroup r := SemidirectProduct.inl (mGen, 1, 1)
theorem mElem_def (r : ℕ) : mElem r = SemidirectProduct.inl (mGen, 1, 1) := by rfl
/-- Embedded generator `n` of `N` in `VerbekenGroup r`. -/
def nElem (r : ℕ) : VerbekenGroup r := SemidirectProduct.inl (1, nGen, 1)
theorem nElem_def (r : ℕ) : nElem r = SemidirectProduct.inl (1, nGen, 1) := by rfl
/-- Embedded generator `q` of `Q` in `VerbekenGroup r`. -/
def qElem (r : ℕ) : VerbekenGroup r := SemidirectProduct.inl (1, 1, qGen r)
theorem qElem_def (r : ℕ) : qElem r = SemidirectProduct.inl (1, 1, qGen r) := by rfl
/-- Embedded generator `w` of `W` in `VerbekenGroup r`. -/
def wElem (r : ℕ) : VerbekenGroup r := SemidirectProduct.inr wGen
theorem wElem_def (r : ℕ) : wElem r = SemidirectProduct.inr wGen := by rfl
/-- Embedded generator `b` of `W` in `VerbekenGroup r`. -/
def bElem (r : ℕ) : VerbekenGroup r := SemidirectProduct.inr bGen
theorem bElem_def (r : ℕ) : bElem r = SemidirectProduct.inr bGen := by rfl
/-- Embedded generator `c` of `W` in `VerbekenGroup r`. -/
def cElem (r : ℕ) : VerbekenGroup r := SemidirectProduct.inr cGen
theorem cElem_def (r : ℕ) : cElem r = SemidirectProduct.inr cGen := by rfl
/-- Embedded central involution `z = w ^ 4` in `VerbekenGroup r`. -/
def zElem (r : ℕ) : VerbekenGroup r := SemidirectProduct.inr zGen
theorem zElem_def (r : ℕ) : zElem r = SemidirectProduct.inr zGen := by rfl

@[simp] theorem wElem_pow_four (r : ℕ) : wElem r ^ 4 = zElem r := by
  rw [wElem_def, zElem_def, ← map_pow, wGen_pow_four]
@[simp] theorem zElem_sq (r : ℕ) : zElem r ^ 2 = 1 := by
  rw [zElem_def, ← map_pow, zGen_sq, map_one]
/-- `zElem r ≠ 1` in `VerbekenGroup r`. -/
theorem zElem_ne_one (r : ℕ) : zElem r ≠ 1 := fun h ↦
  zGen_ne_one (SemidirectProduct.inr_injective h)
@[simp] theorem mElem_pow_five (r : ℕ) : mElem r ^ 5 = 1 := by
  rw [mElem_def, ← map_pow]; ext <;> simp
@[simp] theorem nElem_pow_three (r : ℕ) : nElem r ^ 3 = 1 := by
  rw [nElem_def, ← map_pow]; ext <;> simp
@[simp] theorem qElem_pow (r : ℕ) : qElem r ^ r = 1 := by rw [qElem_def, ← map_pow]; ext <;> simp

/-- `zElem r` lies in the center of `VerbekenGroup r`. -/
theorem zElem_mem_center (r : ℕ) : zElem r ∈ Subgroup.center (VerbekenGroup r) := by
  rw [Subgroup.mem_center_iff]; intro g
  exact SemidirectProduct.ext (by simp [zElem_def])
    (by simpa [zElem_def] using Subgroup.mem_center_iff.mp zGen_mem_center g.right)

@[simp] theorem wElem_conj_mElem (r : ℕ) : (wElem r)⁻¹ * mElem r * wElem r = (mElem r)⁻¹ := by
  rw [wElem_def, mElem_def]; ext <;> simp
@[simp] theorem bElem_conj_mElem (r : ℕ) : (bElem r)⁻¹ * mElem r * bElem r = mElem r := by
  rw [bElem_def, mElem_def]; ext <;> simp
@[simp] theorem cElem_conj_mElem (r : ℕ) : (cElem r)⁻¹ * mElem r * cElem r = (mElem r)⁻¹ := by
  rw [cElem_def, mElem_def]; ext <;> simp
@[simp] theorem wElem_conj_nElem (r : ℕ) : (wElem r)⁻¹ * nElem r * wElem r = (nElem r)⁻¹ := by
  rw [wElem_def, nElem_def]; ext <;> simp
@[simp] theorem bElem_conj_nElem (r : ℕ) : (bElem r)⁻¹ * nElem r * bElem r = nElem r := by
  rw [bElem_def, nElem_def]; ext <;> simp
@[simp] theorem cElem_conj_nElem (r : ℕ) : (cElem r)⁻¹ * nElem r * cElem r = nElem r := by
  rw [cElem_def, nElem_def]; ext <;> simp
@[simp] theorem wElem_conj_qElem (r : ℕ) : (wElem r)⁻¹ * qElem r * wElem r = qElem r := by
  rw [wElem_def, qElem_def]; ext <;> simp
@[simp] theorem bElem_conj_qElem (r : ℕ) : (bElem r)⁻¹ * qElem r * bElem r = qElem r := by
  rw [bElem_def, qElem_def]; ext <;> simp
@[simp] theorem cElem_conj_qElem (r : ℕ) : (cElem r)⁻¹ * qElem r * cElem r = (qElem r)⁻¹ := by
  rw [cElem_def, qElem_def]; ext <;> simp

/-! ### 3. Normal subgroups and retraction endomorphisms of `VerbekenGroup r` -/

/-- Intertwining criterion on `W`-actions checked on the generators `wGen`, `bGen`, `cGen`. -/
theorem w_hom_eq_of_gens {A B : Type*} [Group A] [Group B]
    {φ₁ : W →* MulAut A} {φ₂ : W →* MulAut B} (fn : A →* B)
    (hw : ∀ a, fn (φ₁ wGen a) = φ₂ wGen (fn a)) (hb : ∀ a, fn (φ₁ bGen a) = φ₂ bGen (fn a))
    (hc : ∀ a, fn (φ₁ cGen a) = φ₂ cGen (fn a)) (y : W) :
    fn.comp (φ₁ y).toMonoidHom = (φ₂ y).toMonoidHom.comp fn := by
  have hpow : ∀ {g : W}, (∀ a, fn (φ₁ g a) = φ₂ g (fn a)) →
      ∀ (t : ℕ) (a : A), fn (((φ₁ g) ^ t) a) = ((φ₂ g) ^ t) (fn a) := by
    intro g hg t; induction t with
    | zero => intro a; rfl
    | succ t ih => intro a; simp [pow_succ', MulAut.mul_apply, ih, hg]
  obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm y; ext a
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_pow, MulAut.mul_apply]
  rw [hpow hw, hpow hb, hpow hc]

/-- Group retraction endomorphism `((m, n, q), y) ↦ ((1, n, q), y)` of `VerbekenGroup r`. -/
def projMHom (r : ℕ) : VerbekenGroup r →* VerbekenGroup r :=
  SemidirectProduct.map
    { toFun := fun f ↦ (1, f.2.1, f.2.2), map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp }
    (MonoidHom.id W) (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
@[simp] theorem projMHom_left (r : ℕ) (x : VerbekenGroup r) :
    (projMHom r x).left = (1, x.left.2.1, x.left.2.2) := by rfl
@[simp] theorem projMHom_right (r : ℕ) (x : VerbekenGroup r) :
    (projMHom r x).right = x.right := by rfl
@[simp] theorem projMHom_idempotent (r : ℕ) : (projMHom r).comp (projMHom r) = projMHom r := by
  ext x <;> simp

/-- Group retraction endomorphism `((m, n, q), y) ↦ ((m, 1, q), y)` of `VerbekenGroup r`. -/
def projNHom (r : ℕ) : VerbekenGroup r →* VerbekenGroup r :=
  SemidirectProduct.map
    { toFun := fun f ↦ (f.1, 1, f.2.2), map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp }
    (MonoidHom.id W) (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
@[simp] theorem projNHom_left (r : ℕ) (x : VerbekenGroup r) :
    (projNHom r x).left = (x.left.1, 1, x.left.2.2) := by rfl
@[simp] theorem projNHom_right (r : ℕ) (x : VerbekenGroup r) :
    (projNHom r x).right = x.right := by rfl
@[simp] theorem projNHom_idempotent (r : ℕ) : (projNHom r).comp (projNHom r) = projNHom r := by
  ext x <;> simp
/-- `projMHom r` and `projNHom r` commute. -/
theorem projMHom_comp_projNHom (r : ℕ) :
    (projMHom r).comp (projNHom r) = (projNHom r).comp (projMHom r) := by ext x <;> simp

private def projQHom (r : ℕ) : VerbekenGroup r →* VerbekenGroup r :=
  SemidirectProduct.map
    { toFun := fun f ↦ (f.1, f.2.1, 1), map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp }
    (MonoidHom.id W) (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Normal cyclic subgroup `M = ⟨m⟩` of order `5` inside `VerbekenGroup r`. -/
def mSubgroup (r : ℕ) : Subgroup (VerbekenGroup r) := Subgroup.zpowers (mElem r)
theorem mSubgroup_def (r : ℕ) : mSubgroup r = Subgroup.zpowers (mElem r) := by rfl
/-- Normal cyclic subgroup `N = ⟨n⟩` of order `3` inside `VerbekenGroup r`. -/
def nSubgroup (r : ℕ) : Subgroup (VerbekenGroup r) := Subgroup.zpowers (nElem r)
theorem nSubgroup_def (r : ℕ) : nSubgroup r = Subgroup.zpowers (nElem r) := by rfl
/-- Normal cyclic subgroup `Q = ⟨q⟩` of order `r` inside `VerbekenGroup r`. -/
def qSubgroup (r : ℕ) : Subgroup (VerbekenGroup r) := Subgroup.zpowers (qElem r)
theorem qSubgroup_def (r : ℕ) : qSubgroup r = Subgroup.zpowers (qElem r) := by rfl
/-- Normal subgroup `M × N = M ⊔ N` of order `15` inside `VerbekenGroup r`. -/
def mnSubgroup (r : ℕ) : Subgroup (VerbekenGroup r) := mSubgroup r ⊔ nSubgroup r
theorem mnSubgroup_def (r : ℕ) : mnSubgroup r = mSubgroup r ⊔ nSubgroup r := by rfl
/-- Normal abelian subgroup `F = M × N × Q` inside `VerbekenGroup r`. -/
def fSubgroup (r : ℕ) : Subgroup (VerbekenGroup r) :=
  (SemidirectProduct.inl : FGroup r →* VerbekenGroup r).range
theorem fSubgroup_def (r : ℕ) :
    fSubgroup r = (SemidirectProduct.inl : FGroup r →* VerbekenGroup r).range := by rfl
/-- Complement subgroup `W` inside `VerbekenGroup r`. -/
def wSubgroup (r : ℕ) : Subgroup (VerbekenGroup r) :=
  (SemidirectProduct.inr : W →* VerbekenGroup r).range
theorem wSubgroup_def (r : ℕ) :
    wSubgroup r = (SemidirectProduct.inr : W →* VerbekenGroup r).range := by rfl

@[simp, grind =] theorem mem_mSubgroup_iff (r : ℕ) (x : VerbekenGroup r) :
    x ∈ mSubgroup r ↔ x.left.2.1 = 1 ∧ x.left.2.2 = 1 ∧ x.right = 1 := by
  rw [mSubgroup_def, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, mElem_def, ← map_zpow]; simp, fun ⟨hn, hq, hr⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_mGen ▸ Subgroup.mem_top x.left.1)
  exact ⟨k, by rw [mElem_def, ← map_zpow]; ext <;> simp [hk, hn, hq, hr]⟩

@[simp, grind =] theorem mem_nSubgroup_iff (r : ℕ) (x : VerbekenGroup r) :
    x ∈ nSubgroup r ↔ x.left.1 = 1 ∧ x.left.2.2 = 1 ∧ x.right = 1 := by
  rw [nSubgroup_def, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, nElem_def, ← map_zpow]; simp, fun ⟨hm, hq, hr⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_nGen ▸ Subgroup.mem_top x.left.2.1)
  exact ⟨k, by rw [nElem_def, ← map_zpow]; ext <;> simp [hm, hk, hq, hr]⟩

@[simp, grind =] theorem mem_qSubgroup_iff (r : ℕ) (x : VerbekenGroup r) :
    x ∈ qSubgroup r ↔ x.left.1 = 1 ∧ x.left.2.1 = 1 ∧ x.right = 1 := by
  rw [qSubgroup_def, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, qElem_def, ← map_zpow]; simp, fun ⟨hm, hn, hr⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_qGen r ▸ Subgroup.mem_top x.left.2.2)
  exact ⟨k, by rw [qElem_def, ← map_zpow]; ext <;> simp [hm, hn, hk, hr]⟩

@[simp, grind =] theorem mem_fSubgroup_iff (r : ℕ) (x : VerbekenGroup r) :
    x ∈ fSubgroup r ↔ x.right = 1 := by
  rw [fSubgroup_def, SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    SemidirectProduct.rightHom_eq_right]

@[simp, grind =] theorem mem_wSubgroup_iff (r : ℕ) (x : VerbekenGroup r) :
    x ∈ wSubgroup r ↔ x.left = 1 := by
  rw [wSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy]; rfl, fun hx ↦ ⟨x.right, by ext <;> simp [hx]⟩⟩

@[simp] theorem ker_projMHom_eq_mSubgroup (r : ℕ) : (projMHom r).ker = mSubgroup r := by
  ext x; simp [MonoidHom.mem_ker, SemidirectProduct.ext_iff, Prod.ext_iff, and_assoc]
@[simp] theorem ker_projNHom_eq_nSubgroup (r : ℕ) : (projNHom r).ker = nSubgroup r := by
  ext x; simp [MonoidHom.mem_ker, SemidirectProduct.ext_iff, Prod.ext_iff, and_assoc]
private lemma ker_projQHom_eq_qSubgroup (r : ℕ) : (projQHom r).ker = qSubgroup r := by
  ext x; simp [projQHom, MonoidHom.mem_ker, SemidirectProduct.ext_iff, Prod.ext_iff, and_assoc]

/-- `mSubgroup r` is normal in `VerbekenGroup r`. -/
instance instNormalMSubgroup (r : ℕ) : (mSubgroup r).Normal :=
  ker_projMHom_eq_mSubgroup r ▸ (projMHom r).normal_ker
/-- `nSubgroup r` is normal in `VerbekenGroup r`. -/
instance instNormalNSubgroup (r : ℕ) : (nSubgroup r).Normal :=
  ker_projNHom_eq_nSubgroup r ▸ (projNHom r).normal_ker
/-- `qSubgroup r` is normal in `VerbekenGroup r`. -/
instance instNormalQSubgroup (r : ℕ) : (qSubgroup r).Normal :=
  ker_projQHom_eq_qSubgroup r ▸ (projQHom r).normal_ker
/-- `mnSubgroup r` is normal in `VerbekenGroup r`. -/
instance instNormalMNSubgroup (r : ℕ) : (mnSubgroup r).Normal := by
  rw [mnSubgroup_def]; infer_instance
/-- `fSubgroup r` is normal in `VerbekenGroup r`. -/
instance instNormalFSubgroup (r : ℕ) : (fSubgroup r).Normal := by
  rw [fSubgroup_def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance

@[simp, grind =] theorem mem_mnSubgroup_iff (r : ℕ) (x : VerbekenGroup r) :
    x ∈ mnSubgroup r ↔ x.left.2.2 = 1 ∧ x.right = 1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hq, hr⟩ ↦ ?_⟩
  · have hle : mnSubgroup r ≤ ((projMHom r).comp (projNHom r)).ker :=
      sup_le (fun a ha ↦ by rcases (mem_mSubgroup_iff r a).mp ha with ⟨_, h2, h3⟩
                            rw [MonoidHom.mem_ker]; ext <;> simp [h2, h3])
             (fun a ha ↦ by rcases (mem_nSubgroup_iff r a).mp ha with ⟨_, h2, h3⟩
                            rw [MonoidHom.mem_ker]; ext <;> simp [h2, h3])
    have hker := MonoidHom.mem_ker.mp (hle hx)
    exact ⟨by simpa using congrArg (fun z ↦ z.left.2.2) hker,
      by simpa using congrArg SemidirectProduct.right hker⟩
  · rw [show x = SemidirectProduct.inl (x.left.1, 1, 1) *
      SemidirectProduct.inl (1, x.left.2.1, 1) by ext <;> simp [hq, hr], mnSubgroup_def]
    exact Subgroup.mul_mem_sup (by simp) (by simp)

/-- `fSubgroup r` equals `mSubgroup r ⊔ nSubgroup r ⊔ qSubgroup r`. -/
theorem fSubgroup_eq_sup (r : ℕ) : fSubgroup r = mSubgroup r ⊔ nSubgroup r ⊔ qSubgroup r := by
  apply le_antisymm
  · intro x hx
    rw [show x = (SemidirectProduct.inl (x.left.1, 1, 1) *
        SemidirectProduct.inl (1, x.left.2.1, 1)) * SemidirectProduct.inl (1, 1, x.left.2.2) by
      ext <;> simp [(mem_fSubgroup_iff r x).mp hx]]
    exact Subgroup.mul_mem_sup (Subgroup.mul_mem_sup (by simp) (by simp)) (by simp)
  · exact sup_le
      (sup_le (fun a ha ↦ (mem_fSubgroup_iff r a).mpr ((mem_mSubgroup_iff r a).mp ha).2.2)
        (fun a ha ↦ (mem_fSubgroup_iff r a).mpr ((mem_nSubgroup_iff r a).mp ha).2.2))
      (fun a ha ↦ (mem_fSubgroup_iff r a).mpr ((mem_qSubgroup_iff r a).mp ha).2.2)

/-- Cardinality of a subgroup equipped with a section-retraction bijection to `A`. -/
theorem natCard_subgroup_of_retract {A G : Type*} [Group G] (K : Subgroup G)
    (i : A → G) (p : G → A) (hi : ∀ a, i a ∈ K) (hpi : ∀ a, p (i a) = a)
    (hip : ∀ x ∈ K, i (p x) = x) : Nat.card K = Nat.card A :=
  Nat.card_congr { toFun := fun x ↦ p x.1, invFun := fun a ↦ ⟨i a, hi a⟩
                   left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (hip x hx), right_inv := hpi }

/-- `M ≤ G_r` has cardinality `5`. -/
theorem natCard_mSubgroup (r : ℕ) : Nat.card (mSubgroup r) = 5 := by
  rw [natCard_subgroup_of_retract (mSubgroup r) (fun m : MGroup ↦ SemidirectProduct.inl (m, 1, 1))
    (fun x ↦ x.left.1) (by simp) (fun _ ↦ rfl) (fun x hx ↦ by
      rcases (mem_mSubgroup_iff r x).mp hx with ⟨h1, h2, h3⟩; ext <;> simp [h1, h2, h3]),
    Nat.card_eq_fintype_card]; decide

/-- `N ≤ G_r` has cardinality `3`. -/
theorem natCard_nSubgroup (r : ℕ) : Nat.card (nSubgroup r) = 3 := by
  rw [natCard_subgroup_of_retract (nSubgroup r) (fun n : NGroup ↦ SemidirectProduct.inl (1, n, 1))
    (fun x ↦ x.left.2.1) (by simp) (fun _ ↦ rfl) (fun x hx ↦ by
      rcases (mem_nSubgroup_iff r x).mp hx with ⟨h1, h2, h3⟩; ext <;> simp [h1, h2, h3]),
    Nat.card_eq_fintype_card]; decide

/-- `Q ≤ G_r` has cardinality `r` when `r ≠ 0`. -/
theorem natCard_qSubgroup (r : ℕ) [NeZero r] : Nat.card (qSubgroup r) = r := by
  rw [natCard_subgroup_of_retract (qSubgroup r) (fun q : QGroup r ↦ SemidirectProduct.inl (1, 1, q))
    (fun x ↦ x.left.2.2) (by simp) (fun _ ↦ rfl) (fun x hx ↦ by
      rcases (mem_qSubgroup_iff r x).mp hx with ⟨h1, h2, h3⟩; ext <;> simp [h1, h2, h3]),
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma eq_one_of_pow_coprime {G : Type*} [Monoid G] {x : G} {a b : ℕ}
    (ha : x ^ a = 1) (hb : x ^ b = 1) (hcop : Nat.Coprime a b) : x = 1 := by
  have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd; exact orderOf_eq_one_iff.mp hdvd

private lemma pow_odd_prime_inl {r k : ℕ} {x : VerbekenGroup r} (hx : x ^ k = 1)
    (hw : ∀ y : W, y ^ k = 1 → y = 1) (hcop : Nat.Coprime k r) :
    x.left ^ k = 1 ∧ x.left.2.2 = 1 ∧ x.right = 1 := by
  have hr := congrArg SemidirectProduct.rightHom hx; rw [map_pow, map_one] at hr
  have hy1 : x.right = 1 := hw x.right hr
  rw [show x = SemidirectProduct.inl x.left by ext <;> simp [hy1], ← map_pow,
    map_eq_one_iff _ SemidirectProduct.inl_injective] at hx
  exact ⟨hx, eq_one_of_pow_coprime (by simpa using congrArg (fun p ↦ p.2.2) hx)
    (qGroup_pow_self _) hcop, hy1⟩

/-- For `Nat.Coprime r 30`, `mSubgroup r` consists of all elements `x` with `x ^ 5 = 1`. -/
theorem mem_mSubgroup_iff_pow_five_eq_one {r : ℕ} (hcop : Nat.Coprime r 30)
    (x : VerbekenGroup r) : x ∈ mSubgroup r ↔ x ^ 5 = 1 := by
  have hm5 : ∀ m : MGroup, m ^ 5 = 1 := by decide
  have hn3 : ∀ n : NGroup, n ^ 3 = 1 := by decide
  refine ⟨fun hx ↦ ?_, fun hx5 ↦ ?_⟩
  · rcases (mem_mSubgroup_iff r x).mp hx with ⟨h1, h2, h3⟩
    rw [show x = SemidirectProduct.inl (x.left.1, 1, 1) by ext <;> simp [h1, h2, h3], ← map_pow]
    ext <;> simp [hm5]
  · rcases pow_odd_prime_inl hx5 (by decide)
      (hcop.coprime_dvd_right (by decide : 5 ∣ 30)).symm with ⟨hl, hq, hy⟩
    exact (mem_mSubgroup_iff r x).mpr
      ⟨eq_one_of_pow_coprime (congrArg (fun p ↦ p.2.1) hl) (hn3 _) (by decide), hq, hy⟩

/-- For `Nat.Coprime r 30`, `nSubgroup r` consists of all elements `x` with `x ^ 3 = 1`. -/
theorem mem_nSubgroup_iff_pow_three_eq_one {r : ℕ} (hcop : Nat.Coprime r 30)
    (x : VerbekenGroup r) : x ∈ nSubgroup r ↔ x ^ 3 = 1 := by
  have hm5 : ∀ m : MGroup, m ^ 5 = 1 := by decide
  have hn3 : ∀ n : NGroup, n ^ 3 = 1 := by decide
  refine ⟨fun hx ↦ ?_, fun hx3 ↦ ?_⟩
  · rcases (mem_nSubgroup_iff r x).mp hx with ⟨h1, h2, h3⟩
    rw [show x = SemidirectProduct.inl (1, x.left.2.1, 1) by ext <;> simp [h1, h2, h3], ← map_pow]
    ext <;> simp [hn3]
  · rcases pow_odd_prime_inl hx3 (by decide)
      (hcop.coprime_dvd_right (by decide : 3 ∣ 30)).symm with ⟨hl, hq, hy⟩
    exact (mem_nSubgroup_iff r x).mpr
      ⟨eq_one_of_pow_coprime (congrArg Prod.fst hl) (hm5 _) (by decide), hq, hy⟩

/-- For `Nat.Coprime r 30`, `mSubgroup r` (`O₅(G_r)`) is characteristic in `VerbekenGroup r`. -/
theorem characteristic_mSubgroup {r : ℕ} (hcop : Nat.Coprime r 30) :
    (mSubgroup r).Characteristic := by
  rw [Subgroup.characteristic_iff_comap_eq]; intro φ; ext x
  simp [Subgroup.mem_comap, mem_mSubgroup_iff_pow_five_eq_one hcop, ← map_pow]

/-- Typeclass instance for `(mSubgroup r).Characteristic` under `[Fact (Nat.Coprime r 30)]`. -/
instance instCharacteristicMSubgroup (r : ℕ) [Fact (Nat.Coprime r 30)] :
    (mSubgroup r).Characteristic := characteristic_mSubgroup Fact.out

/-- For `Nat.Coprime r 30`, `nSubgroup r` (`O₃(G_r)`) is characteristic in `VerbekenGroup r`. -/
theorem characteristic_nSubgroup {r : ℕ} (hcop : Nat.Coprime r 30) :
    (nSubgroup r).Characteristic := by
  rw [Subgroup.characteristic_iff_comap_eq]; intro φ; ext x
  simp [Subgroup.mem_comap, mem_nSubgroup_iff_pow_three_eq_one hcop, ← map_pow]

/-- Typeclass instance for `(nSubgroup r).Characteristic` under `[Fact (Nat.Coprime r 30)]`. -/
instance instCharacteristicNSubgroup (r : ℕ) [Fact (Nat.Coprime r 30)] :
    (nSubgroup r).Characteristic := characteristic_nSubgroup Fact.out

/-! ### 4. Centralizers `\eqref{eq:actioncentralizers}` and calculations in `W` -/

/-- Centralizer `C_W(m)` of `m` in `W`. -/
def centralizerM : Subgroup W := (Subgroup.centralizer {mElem 1}).comap SemidirectProduct.inr
theorem centralizerM_def :
    centralizerM = (Subgroup.centralizer {mElem 1}).comap SemidirectProduct.inr := by rfl
/-- Centralizer `C_W(n)` of `n` in `W`. -/
def centralizerN : Subgroup W := (Subgroup.centralizer {nElem 1}).comap SemidirectProduct.inr
theorem centralizerN_def :
    centralizerN = (Subgroup.centralizer {nElem 1}).comap SemidirectProduct.inr := by rfl
/-- Centralizer `C_W(q)` of `q` in `W`. -/
def centralizerQ (r : ℕ) : Subgroup W :=
  (Subgroup.centralizer {qElem r}).comap SemidirectProduct.inr
theorem centralizerQ_def (r : ℕ) :
    centralizerQ r = (Subgroup.centralizer {qElem r}).comap SemidirectProduct.inr := by rfl

@[simp, grind =] theorem mem_centralizerM_iff {y : W} :
    y ∈ centralizerM ↔ fAction 1 y (mGen, 1, 1) = (mGen, 1, 1) := by
  rw [centralizerM_def, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq,
    mElem_def, SemidirectProduct.ext_iff]
  simp
@[simp, grind =] theorem mem_centralizerN_iff {y : W} :
    y ∈ centralizerN ↔ fAction 1 y (1, nGen, 1) = (1, nGen, 1) := by
  rw [centralizerN_def, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq,
    nElem_def, SemidirectProduct.ext_iff]
  simp
@[simp, grind =] theorem mem_centralizerQ_iff {r : ℕ} {y : W} :
    y ∈ centralizerQ r ↔ fAction r y (1, 1, qGen r) = (1, 1, qGen r) := by
  rw [centralizerQ_def, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq,
    qElem_def, SemidirectProduct.ext_iff]
  simp

@[simp] theorem comap_inr_centralizer_mElem (r : ℕ) :
    (Subgroup.centralizer {mElem r}).comap SemidirectProduct.inr = centralizerM := by
  ext y
  have h : y ∈ (Subgroup.centralizer {mElem r}).comap SemidirectProduct.inr ↔
      fAction r y (mGen, 1, 1) = (mGen, 1, 1) := by
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, mElem_def,
      SemidirectProduct.ext_iff]
    simp
  rw [h, mem_centralizerM_iff]; obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm y
  rw [fAction_normalForm_apply, fAction_normalForm_apply]; simp [Prod.ext_iff]

@[simp] theorem comap_inr_centralizer_nElem (r : ℕ) :
    (Subgroup.centralizer {nElem r}).comap SemidirectProduct.inr = centralizerN := by
  ext y
  have h : y ∈ (Subgroup.centralizer {nElem r}).comap SemidirectProduct.inr ↔
      fAction r y (1, nGen, 1) = (1, nGen, 1) := by
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, nElem_def,
      SemidirectProduct.ext_iff]
    simp
  rw [h, mem_centralizerN_iff]; obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm y
  rw [fAction_normalForm_apply, fAction_normalForm_apply]; simp [Prod.ext_iff]

private lemma w_subgroup_eq_closure {K : Subgroup W} {S : Set W} (P : W → Prop)
    (hKP : ∀ y, y ∈ K ↔ P y) (word : W → W) (hw : ∀ y, word y ∈ Subgroup.closure S)
    (heq : ∀ y, P y → y = word y) (hS : ∀ s ∈ S, P s) : K = Subgroup.closure S :=
  le_antisymm (fun y hy ↦ heq y ((hKP y).mp hy) ▸ hw y)
    (Subgroup.closure_le _ |>.mpr fun s hs ↦ (hKP s).mpr (hS s hs))

/-- Centralizer formula `C_W(m) = ⟨wc, b⟩` in `W`. -/
theorem centralizerM_eq : centralizerM = Subgroup.closure {wGen * cGen, bGen} :=
  w_subgroup_eq_closure (fun y ↦ fAction 1 y (mGen, 1, 1) = (mGen, 1, 1))
    (fun _ ↦ mem_centralizerM_iff)
    (fun y ↦ (wGen * cGen) ^ (if y.right.2 = 1 then -Multiplicative.toAdd y.left
      else 2 - Multiplicative.toAdd y.left : ZMod 8).val *
      bGen ^ (Multiplicative.toAdd y.right.1).val)
    (fun _ ↦ mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _))
    (by decide) (by rintro x (rfl | rfl) <;> decide)

/-- Centralizer formula `C_W(w) = ⟨w⟩` in `W`. -/
theorem centralizer_wGen : Subgroup.centralizer {wGen} = Subgroup.zpowers wGen :=
  le_antisymm (fun y hy ↦ by
    have h : ∀ x : W, x * wGen = wGen * x → x = wGen ^ (Multiplicative.toAdd x.left).val := by
      decide
    rw [h y (Subgroup.mem_centralizer_singleton_iff.mp hy)]
    exact pow_mem (Subgroup.mem_zpowers wGen) _)
    (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))

/-- Centralizer formula `C_W(b) = ⟨z, b, c⟩` in `W`. -/
theorem centralizer_bGen : Subgroup.centralizer {bGen} = Subgroup.closure {zGen, bGen, cGen} :=
  w_subgroup_eq_closure (fun y ↦ y * bGen = bGen * y)
    (fun _ ↦ Subgroup.mem_centralizer_singleton_iff)
    (fun y ↦ zGen ^ ((Multiplicative.toAdd y.left).val / 4) *
      bGen ^ (Multiplicative.toAdd y.right.1).val * cGen ^ (Multiplicative.toAdd y.right.2).val)
    (fun _ ↦ mul_mem (mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _))
      (pow_mem (Subgroup.subset_closure (by simp)) _))
    (by decide) (by rintro x (rfl | rfl | rfl) <;> decide)

/-- Centralizer formula `C_W(c) = ⟨w^2, b, c⟩` in `W`. -/
theorem centralizer_cGen : Subgroup.centralizer {cGen} = Subgroup.closure {wGen ^ 2, bGen, cGen} :=
  w_subgroup_eq_closure (fun y ↦ y * cGen = cGen * y)
    (fun _ ↦ Subgroup.mem_centralizer_singleton_iff)
    (fun y ↦ (wGen ^ 2) ^ ((Multiplicative.toAdd y.left).val / 2) *
      bGen ^ (Multiplicative.toAdd y.right.1).val * cGen ^ (Multiplicative.toAdd y.right.2).val)
    (fun _ ↦ mul_mem (mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _))
      (pow_mem (Subgroup.subset_closure (by simp)) _))
    (by decide) (by rintro x (rfl | rfl | rfl) <;> decide)

/-- Centralizer formula `C_W(n) = ⟨w^2, b, c⟩` in `W`. -/
theorem centralizerN_eq : centralizerN = Subgroup.closure {wGen ^ 2, bGen, cGen} := by
  rw [← centralizer_cGen]; ext y
  rw [mem_centralizerN_iff, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  revert y; decide

/-- Centralizer formula `C_W(wc) = ⟨wc⟩` in `W`. -/
theorem centralizer_wGen_mul_cGen :
    Subgroup.centralizer {wGen * cGen} = Subgroup.zpowers (wGen * cGen) :=
  le_antisymm (fun y hy ↦ by
    have h : ∀ x : W, x * (wGen * cGen) = (wGen * cGen) * x →
        x = (wGen * cGen) ^ (if x.right.2 = 1 then -Multiplicative.toAdd x.left
          else 2 - Multiplicative.toAdd x.left : ZMod 8).val := by decide
    rw [h y (Subgroup.mem_centralizer_singleton_iff.mp hy)]
    exact pow_mem (Subgroup.mem_zpowers (wGen * cGen)) _)
    (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))

/-- For `1 < r` with `Nat.Coprime r 30`, `C_W(q) = ⟨w, b⟩` in `W`. -/
theorem centralizerQ_eq {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    centralizerQ r = Subgroup.closure {wGen, bGen} := by
  have hk_zero : ∀ k : Fin 2, Even (k : ℕ) → (k : ℕ) = 0 := by decide
  apply le_antisymm
  · intro y hy; obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm y
    rw [mem_centralizerQ_iff, fAction_normalForm_apply, Prod.ext_iff, Prod.ext_iff] at hy
    have hev : Even (k : ℕ) := by
      by_contra hno; exact qGen_ne_inv hr hcop (by simpa [hno] using hy.2.2.symm)
    rw [hk_zero k hev, pow_zero, mul_one]
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _)
  · rw [Subgroup.closure_le]; rintro x (rfl | rfl) <;> simp [mem_centralizerQ_iff]

private abbrev B2Group : Type :=
  Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

private def wAbelianizationHom : W →* B2Group :=
  liftFromW (Multiplicative.ofAdd 1, 1, 1) (1, Multiplicative.ofAdd 1, 1)
    (1, 1, Multiplicative.ofAdd 1) (by decide) (by decide) (by decide)
    (Commute.all _ _) (Commute.all _ _) (Commute.all _ _)

private lemma ker_wAbelianizationHom : wAbelianizationHom.ker = Subgroup.zpowers (wGen ^ 2) := by
  apply le_antisymm
  · intro y hy; rw [MonoidHom.mem_ker] at hy
    have hmem : ∃ s : Fin 4, y = (wGen ^ 2) ^ (s : ℕ) := by revert y hy; decide
    rcases hmem with ⟨s, rfl⟩; exact pow_mem (Subgroup.mem_zpowers (wGen ^ 2)) (s : ℕ)
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]; decide

/-- The derived subgroup of `W` is `⟨w^2⟩`. -/
theorem commutator_W_eq : _root_.commutator W = Subgroup.zpowers (wGen ^ 2) := by
  apply le_antisymm
  · rw [← ker_wAbelianizationHom, _root_.commutator_def, Subgroup.commutator_le]
    rintro x - y -; rw [MonoidHom.mem_ker, map_commutatorElement]
    exact Commute.commutator_eq (Commute.all _ _)
  · rw [Subgroup.zpowers_le, show wGen ^ 2 = ⁅wGen, bGen⁆ by decide, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma mem_commutator_W_iff (y : W) :
    y ∈ _root_.commutator W ↔ wAbelianizationHom y = 1 := by
  rw [commutator_W_eq, ← ker_wAbelianizationHom, MonoidHom.mem_ker]

private def wEvenLog (y : W) : Multiplicative (ZMod 4) :=
  Multiplicative.ofAdd (((Multiplicative.toAdd y.left).val / 2 : ℕ) : ZMod 4)
private lemma wEvenLog_wGen_sq_pow (s : Multiplicative (ZMod 4)) :
    wEvenLog ((wGen ^ 2) ^ (Multiplicative.toAdd s).val) = s := by revert s; decide
private lemma wGen_sq_pow_wEvenLog {y : W} (hy : wAbelianizationHom y = 1) :
    (wGen ^ 2) ^ (Multiplicative.toAdd (wEvenLog y)).val = y := by revert y hy; decide
private lemma wEvenLog_mul {y₁ y₂ : W} (h₁ : wAbelianizationHom y₁ = 1)
    (h₂ : wAbelianizationHom y₂ = 1) : wEvenLog (y₁ * y₂) = wEvenLog y₁ * wEvenLog y₂ := by
  have h4 : ∀ a b : Multiplicative (ZMod 4),
      wEvenLog ((wGen ^ 2) ^ (Multiplicative.toAdd a).val *
        (wGen ^ 2) ^ (Multiplicative.toAdd b).val) = a * b := by decide
  nth_rw 1 [← wGen_sq_pow_wEvenLog h₁, ← wGen_sq_pow_wEvenLog h₂]
  exact h4 (wEvenLog y₁) (wEvenLog y₂)

/-- Explicit isomorphism `W' ≃* C₄` sending `(w^2)^s` to `Multiplicative.ofAdd s`. -/
def commutatorWEqCyclicFour : (_root_.commutator W) ≃* Multiplicative (ZMod 4) where
  toFun x := wEvenLog x.1
  invFun s := ⟨(wGen ^ 2) ^ (Multiplicative.toAdd s).val, by
    rw [commutator_W_eq]; exact pow_mem (Subgroup.mem_zpowers (wGen ^ 2)) _⟩
  left_inv x := Subtype.ext (wGen_sq_pow_wEvenLog ((mem_commutator_W_iff x.1).mp x.2))
  right_inv := wEvenLog_wGen_sq_pow
  map_mul' x₁ x₂ :=
    wEvenLog_mul ((mem_commutator_W_iff _).mp x₁.2) ((mem_commutator_W_iff _).mp x₂.2)

@[simp] theorem commutatorWEqCyclicFour_symm_apply (s : Multiplicative (ZMod 4)) :
    (commutatorWEqCyclicFour.symm s : W) = (wGen ^ 2) ^ (Multiplicative.toAdd s).val := by
  rw [commutatorWEqCyclicFour]; rfl

private lemma wGen_pow_conj_cGen (i : ℕ) :
    (wGen ^ i)⁻¹ * cGen * wGen ^ i = wGen ^ (4 * i) * cGen := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : wGen⁻¹ * cGen * wGen = wGen ^ 4 * cGen := by decide
    have hcomm : Commute wGen⁻¹ (wGen ^ (4 * i)) := (Commute.refl wGen).inv_left.pow_right _
    calc (wGen ^ (i + 1))⁻¹ * cGen * wGen ^ (i + 1)
        = wGen ^ (4 * i) * (wGen⁻¹ * cGen * wGen) := by
          rw [pow_succ, show (wGen ^ i * wGen)⁻¹ * cGen * (wGen ^ i * wGen) =
            wGen⁻¹ * ((wGen ^ i)⁻¹ * cGen * wGen ^ i) * wGen by group, ih, ← mul_assoc,
            hcomm.eq]; group
      _ = wGen ^ (4 * (i + 1)) * cGen := by rw [hstep, ← mul_assoc, ← pow_add, Nat.mul_succ]

private lemma bGen_pow_conj_wGen_zpow (j : ℕ) (m : ℤ) :
    (bGen ^ j)⁻¹ * wGen ^ m * bGen ^ j = wGen ^ ((-1 : ℤ) ^ j * m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let f : MulAut W := MulAut.conj bGen⁻¹
    calc (bGen ^ (j + 1))⁻¹ * wGen ^ m * bGen ^ (j + 1)
        = f (wGen ^ ((-1 : ℤ) ^ j * m)) := by rw [pow_succ, ← ih]; simp [f]; group
      _ = wGen ^ ((-1 : ℤ) ^ (j + 1) * m) := by
          rw [map_zpow, show f wGen = wGen⁻¹ by decide, inv_zpow, ← zpow_neg, pow_succ',
            neg_one_mul, neg_mul]

private lemma cGen_pow_conj_wGen_zpow (k : ℕ) (m : ℤ) :
    (cGen ^ k)⁻¹ * wGen ^ m * cGen ^ k = wGen ^ ((5 : ℤ) ^ k * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f : MulAut W := MulAut.conj cGen⁻¹
    calc (cGen ^ (k + 1))⁻¹ * wGen ^ m * cGen ^ (k + 1)
        = f (wGen ^ ((5 : ℤ) ^ k * m)) := by rw [pow_succ, ← ih]; simp [f]; group
      _ = wGen ^ ((5 : ℤ) ^ (k + 1) * m) := by
          rw [map_zpow, show f wGen = wGen ^ (5 : ℤ) by decide, ← zpow_mul, pow_succ']; ring_nf

private lemma commute_bc_wGen_pow_four_mul_cGen (i j k : ℕ) :
    Commute (bGen ^ j * cGen ^ k) (wGen ^ (4 * i) * cGen) := by
  rw [show wGen ^ (4 * i) = zGen ^ i by rw [zGen_def, pow_mul]]
  exact ((commute_iff_eq _ _).mpr (Subgroup.mem_center_iff.mp (pow_mem zGen_mem_center i)
    _)).mul_right ((commute_bGen_cGen.pow_left j).mul_left ((Commute.refl cGen).pow_left k))

/-- Normal-form conjugation formula `c ^ (w^i b^j c^k) = w^(4i) c` in `W`. -/
theorem conj_cGen_normalForm (i j k : ℕ) :
    (wGen ^ i * bGen ^ j * cGen ^ k)⁻¹ * cGen * (wGen ^ i * bGen ^ j * cGen ^ k) =
      wGen ^ (4 * i) * cGen := by
  rw [show (wGen ^ i * bGen ^ j * cGen ^ k)⁻¹ * cGen * (wGen ^ i * bGen ^ j * cGen ^ k) =
      (bGen ^ j * cGen ^ k)⁻¹ * ((wGen ^ i)⁻¹ * cGen * wGen ^ i) * (bGen ^ j * cGen ^ k) by group,
    wGen_pow_conj_cGen, mul_assoc, ← (commute_bc_wGen_pow_four_mul_cGen i j k).eq,
    inv_mul_cancel_left]

/-- Normal-form conjugation formula `(wc) ^ (w^i b^j c^k) = w^((-1)^j 5^k + 4i) c` in `W`. -/
theorem conj_wGen_mul_cGen_normalForm (i j k : ℕ) :
    (wGen ^ i * bGen ^ j * cGen ^ k)⁻¹ * (wGen * cGen) * (wGen ^ i * bGen ^ j * cGen ^ k) =
      wGen ^ ((-1 : ℤ) ^ j * (5 : ℤ) ^ k + 4 * (i : ℤ)) * cGen := by
  have hwi : (wGen ^ i)⁻¹ * (wGen * cGen) * wGen ^ i = wGen * (wGen ^ (4 * i) * cGen) := by
    rw [show (wGen ^ i)⁻¹ * (wGen * cGen) * wGen ^ i =
      ((wGen ^ i)⁻¹ * wGen * wGen ^ i) * ((wGen ^ i)⁻¹ * cGen * wGen ^ i) by group,
      show (wGen ^ i)⁻¹ * wGen * wGen ^ i = wGen by group, wGen_pow_conj_cGen]
  have hw_conj : (bGen ^ j * cGen ^ k)⁻¹ * wGen * (bGen ^ j * cGen ^ k) =
      wGen ^ ((-1 : ℤ) ^ j * (5 : ℤ) ^ k) := by
    rw [show (bGen ^ j * cGen ^ k)⁻¹ * wGen * (bGen ^ j * cGen ^ k) =
      (cGen ^ k)⁻¹ * ((bGen ^ j)⁻¹ * wGen ^ (1 : ℤ) * bGen ^ j) * cGen ^ k by group,
      bGen_pow_conj_wGen_zpow, cGen_pow_conj_wGen_zpow]; ring_nf
  calc (wGen ^ i * bGen ^ j * cGen ^ k)⁻¹ * (wGen * cGen) * (wGen ^ i * bGen ^ j * cGen ^ k)
      = ((bGen ^ j * cGen ^ k)⁻¹ * wGen * (bGen ^ j * cGen ^ k)) *
          ((bGen ^ j * cGen ^ k)⁻¹ * (wGen ^ (4 * i) * cGen) * (bGen ^ j * cGen ^ k)) := by
        rw [show (wGen ^ i * bGen ^ j * cGen ^ k)⁻¹ * (wGen * cGen) *
            (wGen ^ i * bGen ^ j * cGen ^ k) =
          (bGen ^ j * cGen ^ k)⁻¹ * ((wGen ^ i)⁻¹ * (wGen * cGen) * wGen ^ i) *
            (bGen ^ j * cGen ^ k) by group, hwi]; group
    _ = wGen ^ ((-1 : ℤ) ^ j * (5 : ℤ) ^ k + 4 * (i : ℤ)) * cGen := by
        rw [hw_conj, mul_assoc (bGen ^ j * cGen ^ k)⁻¹,
          ← (commute_bc_wGen_pow_four_mul_cGen i j k).eq, inv_mul_cancel_left, ← mul_assoc,
          ← zpow_natCast wGen (4 * i), ← zpow_add]; push_cast; rfl

/-- If `y⁻¹ * cGen * y = zGen * cGen` in `W`, then the normal-form `w`-exponent of `y` is odd. -/
theorem odd_of_conj_cGen_eq_zGen_mul_cGen {y : W} (hy : y⁻¹ * cGen * y = zGen * cGen) :
    Odd ((wNormalFormEquiv.symm y).1 : ℕ) := by revert y hy; decide

/-- If `y⁻¹ * cGen * y = zGen * cGen` in `W`, then `y` inverts `nElem r` in `VerbekenGroup r`. -/
theorem conj_nElem_of_conj_cGen_eq_zGen_mul_cGen (r : ℕ) {y : W}
    (hy : y⁻¹ * cGen * y = zGen * cGen) :
    (SemidirectProduct.inr y : VerbekenGroup r)⁻¹ * nElem r * SemidirectProduct.inr y =
      (nElem r)⁻¹ := by
  have hne := Nat.not_even_iff_odd.mpr (odd_of_conj_cGen_eq_zGen_mul_cGen hy)
  rw [nElem_def, ← map_inv, ← SemidirectProduct.inl_aut_inv, fAction_apply_inv, ← map_inv]; congr 1
  nth_rw 1 [(wNormalFormEquiv.apply_symm_apply y).symm]
  rw [wNormalFormEquiv_apply, fAction_normalForm_apply]
  simp only [wNormalFormEquiv_symm_apply] at hne; simp [hne]

/-- If `y⁻¹ * (wGen * cGen) * y = wGen ^ 5 * cGen` in `W`, then `y` inverts `mElem r` in
`VerbekenGroup r`. -/
theorem conj_mElem_of_conj_wGen_mul_cGen_eq (r : ℕ) {y : W}
    (hy : y⁻¹ * (wGen * cGen) * y = wGen ^ 5 * cGen) :
    (SemidirectProduct.inr y : VerbekenGroup r)⁻¹ * mElem r * SemidirectProduct.inr y =
      (mElem r)⁻¹ := by
  have hodd : ∀ x : W, x⁻¹ * (wGen * cGen) * x = wGen ^ 5 * cGen →
      Odd (((wNormalFormEquiv.symm x).1 : ℕ) + ((wNormalFormEquiv.symm x).2.2 : ℕ)) := by decide
  have hne := Nat.not_even_iff_odd.mpr (hodd y hy)
  rw [mElem_def, ← map_inv, ← SemidirectProduct.inl_aut_inv, fAction_apply_inv, ← map_inv]; congr 1
  nth_rw 1 [(wNormalFormEquiv.apply_symm_apply y).symm]
  rw [wNormalFormEquiv_apply, fAction_normalForm_apply]
  simp only [wNormalFormEquiv_symm_apply] at hne; simp [hne]

/-- For `1 < r` with `Nat.Coprime r 30`, `C_W(q) ∩ C_W(b) = ⟨z, b⟩`. -/
theorem centralizerQ_inf_centralizer_bGen {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    centralizerQ r ⊓ Subgroup.centralizer {bGen} = Subgroup.closure {zGen, bGen} := by
  have hk_zero : ∀ k : Fin 2, Even (k : ℕ) → (k : ℕ) = 0 := by decide
  apply le_antisymm
  · rintro y ⟨hy1, hy2⟩; obtain ⟨i, j, k, rfl⟩ := exists_wNormalForm y
    change wGen ^ (i : ℕ) * bGen ^ (j : ℕ) * cGen ^ (k : ℕ) ∈ centralizerQ r at hy1
    rw [mem_centralizerQ_iff, fAction_normalForm_apply, Prod.ext_iff, Prod.ext_iff] at hy1
    have hev : Even (k : ℕ) := by
      by_contra hno; exact qGen_ne_inv hr hcop (by simpa [hno] using hy1.2.2.symm)
    have hyb := Subgroup.mem_centralizer_singleton_iff.mp hy2
    rw [hk_zero k hev, pow_zero, mul_one] at hyb ⊢
    have h : ∀ (i : Fin 8) (j : Fin 2),
        (wGen ^ (i : ℕ) * bGen ^ (j : ℕ)) * bGen = bGen * (wGen ^ (i : ℕ) * bGen ^ (j : ℕ)) →
        wGen ^ (i : ℕ) * bGen ^ (j : ℕ) = zGen ^ ((i : ℕ) / 4) * bGen ^ (j : ℕ) := by decide
    rw [h i j hyb]; exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _)
  · rw [le_inf_iff, centralizerQ_eq hr hcop, Subgroup.closure_le, Subgroup.closure_le]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro x (rfl | rfl)
      · rw [← wGen_pow_four]; exact pow_mem (Subgroup.subset_closure (by simp)) 4
      · exact Subgroup.subset_closure (by simp)
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
      rcases hx with rfl | rfl <;> decide

/-- Inclusion `⟨z, b⟩ ≤ C_W(m)` in `W`. -/
theorem closure_zGen_bGen_le_centralizerM : Subgroup.closure {zGen, bGen} ≤ centralizerM := by
  rw [Subgroup.closure_le]; rintro x (rfl | rfl) <;> simp [mem_centralizerM_iff]

/-! ### 5. Derived subgroup and cyclic-by-abelian structure (`\label{prop:derived}`) -/

private def verbekenAbelianizationHom (r : ℕ) : VerbekenGroup r →* B2Group :=
  wAbelianizationHom.comp SemidirectProduct.rightHom

private lemma verbekenAbelianizationHom_surjective (r : ℕ) :
    Function.Surjective (verbekenAbelianizationHom r) := fun u ↦ by
  have hw_surj : Function.Surjective wAbelianizationHom := by decide
  obtain ⟨y, hy⟩ := hw_surj u
  exact ⟨SemidirectProduct.inr y, by simpa [verbekenAbelianizationHom] using hy⟩

private lemma ker_verbekenAbelianizationHom (r : ℕ) :
    (verbekenAbelianizationHom r).ker = fSubgroup r ⊔ Subgroup.zpowers (wElem r ^ 2) := by
  apply le_antisymm
  · intro x hx
    have hmem : x.right ∈ Subgroup.zpowers (wGen ^ 2) :=
      ker_wAbelianizationHom ▸ MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hx)
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [show x = SemidirectProduct.inl x.left * (wElem r ^ 2) ^ s by
      rw [wElem_def, ← map_pow, ← map_zpow, hs, SemidirectProduct.inl_left_mul_inr_right]]
    exact Subgroup.mul_mem_sup (by simp) (Subgroup.zpow_mem_zpowers (wElem r ^ 2) s)
  · refine sup_le (fun x hx ↦ ?_) ?_
    · rw [MonoidHom.mem_ker, verbekenAbelianizationHom, MonoidHom.comp_apply,
        SemidirectProduct.rightHom_eq_right, (mem_fSubgroup_iff r x).mp hx, map_one]
    · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, verbekenAbelianizationHom, MonoidHom.comp_apply,
        wElem_def, ← map_pow, SemidirectProduct.rightHom_inr]
      exact MonoidHom.mem_ker.mp (ker_wAbelianizationHom.symm ▸ Subgroup.mem_zpowers (wGen ^ 2))

private lemma commutator_verbekenGroup_le_ker (r : ℕ) :
    _root_.commutator (VerbekenGroup r) ≤ (verbekenAbelianizationHom r).ker := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  rintro x - y -; rw [MonoidHom.mem_ker, map_commutatorElement]
  exact Commute.commutator_eq (Commute.all _ _)

private lemma zpowers_le_commutator_of_sq {G : Type*} [Group G] {g y : G} {m : ℕ}
    (hc : ⁅g, y⁆ = g ^ 2) (hm : (g ^ 2) ^ m = g) : Subgroup.zpowers g ≤ _root_.commutator G := by
  rw [Subgroup.zpowers_le, ← hm, ← hc]
  exact pow_mem (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) m

/-- For `Nat.Coprime r 30`, the derived subgroup of `VerbekenGroup r` is `F ⊔ ⟨w^2⟩`. -/
theorem commutator_verbekenGroup_eq {r : ℕ} (hcop : Nat.Coprime r 30) :
    _root_.commutator (VerbekenGroup r) = fSubgroup r ⊔ Subgroup.zpowers (wElem r ^ 2) := by
  apply le_antisymm (ker_verbekenAbelianizationHom r ▸ commutator_verbekenGroup_le_ker r)
  rw [fSubgroup_eq_sup]; refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · exact zpowers_le_commutator_of_sq (y := wElem r) (m := 3)
      (by rw [commutatorElement_def, mElem_def, wElem_def]; ext <;> simp [sq, mul_assoc])
      (by rw [← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_add, mElem_pow_five, one_mul, pow_one])
  · exact zpowers_le_commutator_of_sq (y := wElem r) (m := 2)
      (by rw [commutatorElement_def, nElem_def, wElem_def]; ext <;> simp [sq, mul_assoc])
      (by rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, nElem_pow_three, one_mul, pow_one])
  · have hcop2 : Nat.Coprime r 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 30)
    have hodd : r % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · exfalso; have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
        rw [hcop2.gcd_eq_one] at hd; omega
      · exact h1
    exact zpowers_le_commutator_of_sq (y := cElem r) (m := (r + 1) / 2)
      (by rw [commutatorElement_def, qElem_def, cElem_def]; ext <;> simp [sq, mul_assoc])
      (by rw [← pow_mul, show 2 * ((r + 1) / 2) = r + 1 by omega, pow_add, qElem_pow, one_mul,
            pow_one])
  · rw [Subgroup.zpowers_le, show wElem r ^ 2 = ⁅wElem r, bElem r⁆ by
      rw [wElem_def, bElem_def, ← map_pow, ← map_commutatorElement]
      exact congrArg SemidirectProduct.inr (by decide)]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private def crtMultiplicativeEquiv {m n : ℕ} (h : Nat.Coprime m n) :
    Multiplicative (ZMod (m * n)) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
  (AddEquiv.toMultiplicative (ZMod.chineseRemainder h).toAddEquiv).trans
    { toFun := fun x ↦ (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
        Multiplicative.ofAdd (Multiplicative.toAdd x).2)
      invFun := fun p ↦ Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

private lemma commutatorEquivProd_inv_mem {r : ℕ} (hcop : Nat.Coprime r 30)
    (p : MGroup × NGroup × QGroup r × Multiplicative (ZMod 4)) :
    (⟨(p.1, p.2.1, p.2.2.1), (wGen ^ 2) ^ (Multiplicative.toAdd p.2.2.2).val⟩ : VerbekenGroup r) ∈
      _root_.commutator (VerbekenGroup r) := by
  rw [commutator_verbekenGroup_eq hcop, ← ker_verbekenAbelianizationHom, MonoidHom.mem_ker]
  exact (mem_commutator_W_iff _).mp (by
    rw [commutator_W_eq]; exact pow_mem (Subgroup.mem_zpowers (wGen ^ 2)) _)

private def commutatorEquivProd {r : ℕ} (hcop : Nat.Coprime r 30) :
    _root_.commutator (VerbekenGroup r) ≃*
      MGroup × NGroup × QGroup r × Multiplicative (ZMod 4) where
  toFun x := (x.1.left.1, x.1.left.2.1, x.1.left.2.2, wEvenLog x.1.right)
  invFun p := ⟨⟨(p.1, p.2.1, p.2.2.1), (wGen ^ 2) ^ (Multiplicative.toAdd p.2.2.2).val⟩,
    commutatorEquivProd_inv_mem hcop p⟩
  left_inv x := Subtype.ext <| SemidirectProduct.ext rfl
    (wGen_sq_pow_wEvenLog (MonoidHom.mem_ker.mp (commutator_verbekenGroup_le_ker r x.2)))
  right_inv p := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (wEvenLog_wGen_sq_pow p.2.2.2)))
  map_mul' x₁ x₂ := by
    have hx1 : wAbelianizationHom x₁.1.right = 1 :=
      MonoidHom.mem_ker.mp (commutator_verbekenGroup_le_ker r x₁.2)
    have hx2 : wAbelianizationHom x₂.1.right = 1 :=
      MonoidHom.mem_ker.mp (commutator_verbekenGroup_le_ker r x₂.2)
    have hmem1 : x₁.1.right ∈ Subgroup.zpowers (wGen ^ 2) := by
      rw [← ker_wAbelianizationHom, MonoidHom.mem_ker]; exact hx1
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hmem1
    have hact1 : fAction r x₁.1.right = 1 := by rw [← hs, map_zpow, fAction_wGen_sq, one_zpow]
    have hleft : (x₁.1 * x₂.1).left = x₁.1.left * x₂.1.left := by simp [hact1]
    simp only [Subgroup.coe_mul, hleft, Prod.mk_mul_mk]
    exact Prod.ext rfl <| Prod.ext rfl <| Prod.ext rfl <| wEvenLog_mul hx1 hx2

/-- Explicit isomorphism `G_r' ≃* C_{60r}` for `Nat.Coprime r 30`. -/
def commutatorEquivCyclic {r : ℕ} (hcop : Nat.Coprime r 30) :
    _root_.commutator (VerbekenGroup r) ≃* Multiplicative (ZMod (60 * r)) :=
  have hcop60 : Nat.Coprime 60 r :=
    ((hcop.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right hcop).symm
  let e15 := crtMultiplicativeEquiv (by decide : Nat.Coprime 5 3)
  let e60 := (crtMultiplicativeEquiv (by decide : Nat.Coprime 15 4)).trans
    (e15.prodCongr (MulEquiv.refl _))
  let e60r := (crtMultiplicativeEquiv hcop60).trans (e60.prodCongr (MulEquiv.refl (QGroup r)))
  let rearrange : ((MGroup × NGroup) × Multiplicative (ZMod 4)) × QGroup r ≃*
      MGroup × NGroup × QGroup r × Multiplicative (ZMod 4) :=
    { toFun := fun p ↦ (p.1.1.1, p.1.1.2, p.2, p.1.2)
      invFun := fun q ↦ (((q.1, q.2.1), q.2.2.2), q.2.2.1)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  (commutatorEquivProd hcop).trans (e60r.trans rearrange).symm

/-- Canonical isomorphism `(A ⧸ K) ≃* B` induced by surjective `f : A →* B` with `f.ker = K`. -/
noncomputable def quotientEquivOfKerEq {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (K : Subgroup A) [K.Normal] (hK : f.ker = K) :
    (A ⧸ K) ≃* B :=
  (QuotientGroup.congr K f.ker (MulEquiv.refl A) (by ext x; simp [hK])).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

@[simp] theorem quotientEquivOfKerEq_mk {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (K : Subgroup A) [K.Normal] (hK : f.ker = K)
    (a : A) : quotientEquivOfKerEq f hf K hK (QuotientGroup.mk a) = f a := by rfl

/-- Isomorphism `(G_r ⧸ G_r') ≃* C₂ × C₂ × C₂` for `Nat.Coprime r 30`. -/
noncomputable def abelianizationQuotientEquiv {r : ℕ} (hcop : Nat.Coprime r 30) :
    (VerbekenGroup r ⧸ _root_.commutator (VerbekenGroup r)) ≃*
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  quotientEquivOfKerEq (verbekenAbelianizationHom r) (verbekenAbelianizationHom_surjective r)
    (_root_.commutator (VerbekenGroup r))
    ((ker_verbekenAbelianizationHom r).trans (commutator_verbekenGroup_eq hcop).symm)

/-- For `Nat.Coprime r 30`, `VerbekenGroup r` is cyclic-by-abelian. -/
theorem isCyclicByAbelian_verbekenGroup {r : ℕ} (hcop : Nat.Coprime r 30) :
    Group.IsCyclicByAbelian (VerbekenGroup r) := by
  rw [Group.isCyclicByAbelian_iff_isCyclic_commutator]
  have : IsCyclic (Multiplicative (ZMod (60 * r))) :=
    ⟨Multiplicative.ofAdd 1, fun x ↦
      Subgroup.mem_zpowers_iff.mp (zpowers_qGen (60 * r) ▸ Subgroup.mem_top x)⟩
  exact isCyclic_of_surjective (commutatorEquivCyclic hcop).symm
    (commutatorEquivCyclic hcop).symm.surjective

end Papers.arxiv_2608_03254
