module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Dlugie, "Braid groups and Burnside
   groups", arXiv:2607.13316, https://arxiv.org/abs/2607.13316. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13316.Defs
public import Mathlib.GroupTheory.PresentedGroup
import PaperLib.GroupTheory.AsymptoticRigidity.BurnsideQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Small Exponent Free and Primitive Burnside Groups ($d = 2, 3$)

This module formalizes the finite presentations, primitive-to-free Burnside identifications, and
exact group orders for rank-$2$ Burnside groups of exponents $d = 2$ and $d = 3$:

1. **Exponent $2$**: `FreeBurnsideGroup 2 2` is presented by
   $\langle x, y \mid x^2 = y^2 = (xy)^2 = 1 \rangle$, whose defining relators are powers of
   primitive words, yielding `PrimitiveBurnsideGroup 2 2 ≃* FreeBurnsideGroup 2 2` of order $4$.
2. **Exponent $3$**: `FreeBurnsideGroup 2 3` is presented by
   $\langle x, y \mid x^3 = y^3 = (xy)^3 = (xy^{-1})^3 = (x^{-1}y)^3 = 1 \rangle$, shown via an
   elementary commutator centrality argument to satisfy $g^3 = 1$ for all $g$ and have cardinality
   at most $27$, together with a surjection onto the order-$27$ Heisenberg group over
   $\mathbb{Z}/3\mathbb{Z}$. Since all five defining relators are powers of primitive words, this
   yields `PrimitiveBurnsideGroup 2 3 ≃* FreeBurnsideGroup 2 3` of order $27$.

## Main declarations

* `Papers.arxiv_2607_13316.burnside22Relators`
* `Papers.arxiv_2607_13316.freeBurnside22EquivPresented`
* `Papers.arxiv_2607_13316.primitiveBurnside22Equiv`
* `Papers.arxiv_2607_13316.finite_primitiveBurnside_two_two`
* `Papers.arxiv_2607_13316.natCard_primitiveBurnside_two_two`
* `Papers.arxiv_2607_13316.burnside23Relators`
* `Papers.arxiv_2607_13316.freeBurnside23EquivPresented`
* `Papers.arxiv_2607_13316.finite_freeBurnside_two_three`
* `Papers.arxiv_2607_13316.natCard_freeBurnside_two_three`
* `Papers.arxiv_2607_13316.primitiveBurnside23Equiv`
* `Papers.arxiv_2607_13316.finite_primitiveBurnside_two_three`
* `Papers.arxiv_2607_13316.natCard_primitiveBurnside_two_three`

## Source correspondence

Corresponds to `arXiv:2607.13316v1` (`v1_arXiv.tex`):
* Introduction, , items 1–2 (lines 67–71)
* Section 2, proof of  (lines 234–253)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13316

private lemma lift_primitiveOf_eq_mk (d : ℕ) :
    FreeGroup.lift (PrimitiveBurnsideGroup.of (n := 2) (d := d)) =
      PrimitiveBurnsideGroup.mk 2 d :=
  FreeGroup.ext_hom _ _ fun _ ↦ by simp

/-! ### 1. Rank-2 Burnside Groups of Exponent 2 -/

section ExponentTwo

/-- Defining relators `{x^2, y^2, (xy)^2}` for the rank-2 exponent-2 Burnside group. -/
def burnside22Relators : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2, (FreeGroup.of 0 * FreeGroup.of 1) ^ 2}

/-- Definitional unfolding of `burnside22Relators`. -/
theorem burnside22Relators_def :
    burnside22Relators =
      {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2, (FreeGroup.of 0 * FreeGroup.of 1) ^ 2} := by
  rfl

private lemma forall_sq_eq_one_of_closure_pair {G : Type*} [Group G] {a b : G}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hab : (a * b) ^ 2 = 1)
    (hcl : Subgroup.closure ({a, b} : Set G) = ⊤) : ∀ g : G, g ^ 2 = 1 := by
  have hinv_a : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)
  have hinv_b : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb)
  have hinv_ab : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hab)
  have hcomm : a * b = b * a := by
    calc a * b = (a * b)⁻¹ := hinv_ab.symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv_b, hinv_a]
  have ha_center : a ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.closure ({a, b} : Set G) := hcl ▸ Subgroup.mem_top g
    have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer {a} := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Subgroup.mem_centralizer_iff.mpr fun _ hz ↦ by simp_all
      · exact Subgroup.mem_centralizer_iff.mpr fun _ hz ↦ by
          rw [Set.mem_singleton_iff.mp hz, hcomm]
    exact (Subgroup.mem_centralizer_iff.mp (hle hg) a rfl).symm
  have hb_center : b ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.closure ({a, b} : Set G) := hcl ▸ Subgroup.mem_top g
    have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer {b} := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Subgroup.mem_centralizer_iff.mpr fun _ hz ↦ by
          rw [Set.mem_singleton_iff.mp hz, hcomm]
      · exact Subgroup.mem_centralizer_iff.mpr fun _ hz ↦ by simp_all
    exact (Subgroup.mem_centralizer_iff.mp (hle hg) b rfl).symm
  have hcenter : Subgroup.center G = ⊤ := by
    refine top_unique ?_
    rw [← hcl, Subgroup.closure_le]
    rintro z (rfl | rfl)
    · exact ha_center
    · exact hb_center
  let K : Subgroup G :=
    { carrier := {g : G | g ^ 2 = 1}
      one_mem' := one_pow 2
      mul_mem' := fun {g h} hg hh ↦ by
        have hg' : g ^ 2 = 1 := hg
        have hh' : h ^ 2 = 1 := hh
        have hgh : Commute g h := Subgroup.mem_center_iff.mp (hcenter ▸ Subgroup.mem_top h) g
        change (g * h) ^ 2 = 1
        rw [hgh.mul_pow, hg', hh', one_mul]
      inv_mem' := fun {g} hg ↦ by
        have hg' : g ^ 2 = 1 := hg
        change g⁻¹ ^ 2 = 1
        rw [inv_pow, hg', inv_one] }
  intro g
  have hle : Subgroup.closure ({a, b} : Set G) ≤ K := by
    rw [Subgroup.closure_le]
    rintro z (rfl | rfl)
    · exact ha
    · exact hb
  exact hle (hcl ▸ Subgroup.mem_top g)

private lemma presentedBurnside22_pow_sq (g : PresentedGroup burnside22Relators) :
    g ^ 2 = 1 := by
  let a : PresentedGroup burnside22Relators := PresentedGroup.of 0
  let b : PresentedGroup burnside22Relators := PresentedGroup.of 1
  have ha : a ^ 2 = 1 := by
    have hmem : FreeGroup.of (0 : Fin 2) ^ 2 ∈ burnside22Relators := by
      simp [burnside22Relators]
    simpa [a, PresentedGroup.of, map_pow] using PresentedGroup.one_of_mem hmem
  have hb : b ^ 2 = 1 := by
    have hmem : FreeGroup.of (1 : Fin 2) ^ 2 ∈ burnside22Relators := by
      simp [burnside22Relators]
    simpa [b, PresentedGroup.of, map_pow] using PresentedGroup.one_of_mem hmem
  have hab : (a * b) ^ 2 = 1 := by
    have hmem : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) ^ 2 ∈ burnside22Relators := by
      simp [burnside22Relators]
    simpa [a, b, PresentedGroup.of, map_pow, map_mul] using PresentedGroup.one_of_mem hmem
  have hcl : Subgroup.closure ({a, b} : Set (PresentedGroup burnside22Relators)) = ⊤ := by
    have hrange : Set.range (PresentedGroup.of (rels := burnside22Relators)) = {a, b} := by
      ext z
      simp [a, b, Fin.exists_fin_two, eq_comm]
    rw [← hrange, PresentedGroup.closure_range_of]
  exact forall_sq_eq_one_of_closure_pair ha hb hab hcl g

private def freeBurnside22ToPresented :
    FreeBurnsideGroup 2 2 →* PresentedGroup burnside22Relators :=
  FreeBurnsideGroup.lift PresentedGroup.of presentedBurnside22_pow_sq

private def presented22ToFreeBurnside :
    PresentedGroup burnside22Relators →* FreeBurnsideGroup 2 2 :=
  PresentedGroup.toGroup (f := FreeBurnsideGroup.of (m := 2) (n := 2)) fun r hr ↦ by
    rcases hr with rfl | rfl | rfl <;>
      · rw [map_pow]
        exact FreeBurnsideGroup.pow_eq_one 2 2 _

/-- Finite presentation of `FreeBurnsideGroup 2 2` via `burnside22Relators`. -/
def freeBurnside22EquivPresented :
    FreeBurnsideGroup 2 2 ≃* PresentedGroup burnside22Relators where
  toFun := freeBurnside22ToPresented
  invFun := presented22ToFreeBurnside
  left_inv := by
    have h : presented22ToFreeBurnside.comp freeBurnside22ToPresented = MonoidHom.id _ :=
      FreeBurnsideGroup.hom_ext fun i ↦ by
        simp [freeBurnside22ToPresented, presented22ToFreeBurnside]
    exact DFunLike.congr_fun h
  right_inv := by
    have h : freeBurnside22ToPresented.comp presented22ToFreeBurnside = MonoidHom.id _ :=
      PresentedGroup.ext fun i ↦ by
        simp [freeBurnside22ToPresented, presented22ToFreeBurnside]
    exact DFunLike.congr_fun h
  map_mul' := freeBurnside22ToPresented.map_mul'

/-- Evaluating `freeBurnside22EquivPresented` on canonical generators. -/
@[simp, grind =]
theorem freeBurnside22EquivPresented_of (i : Fin 2) :
    freeBurnside22EquivPresented (FreeBurnsideGroup.of i) = PresentedGroup.of i := by
  simp [freeBurnside22EquivPresented, freeBurnside22ToPresented]

/-- Evaluating `freeBurnside22EquivPresented.symm` on presented generators. -/
@[simp, grind =]
theorem freeBurnside22EquivPresented_symm_of (i : Fin 2) :
    freeBurnside22EquivPresented.symm (PresentedGroup.of i) = FreeBurnsideGroup.of i := by
  simp [freeBurnside22EquivPresented, presented22ToFreeBurnside]

private def presented22ToPrimitive :
    PresentedGroup burnside22Relators →* PrimitiveBurnsideGroup 2 2 :=
  PresentedGroup.toGroup (f := PrimitiveBurnsideGroup.of (n := 2) (d := 2)) fun r hr ↦ by
    rw [lift_primitiveOf_eq_mk]
    rcases hr with rfl | rfl | rfl
    · rw [map_pow]
      exact PrimitiveBurnsideGroup.mk_pow_eq_one_of_isPrimitive (FreeGroup.isPrimitive_of 0)
    · rw [map_pow]
      exact PrimitiveBurnsideGroup.mk_pow_eq_one_of_isPrimitive (FreeGroup.isPrimitive_of 1)
    · rw [map_pow]
      exact PrimitiveBurnsideGroup.mk_pow_eq_one_of_isPrimitive
        (FreeGroup.isPrimitive_of_mul_of (0 : Fin 2) 1 (by decide))

/-- Isomorphism `PrimitiveBurnsideGroup 2 2 ≃* FreeBurnsideGroup 2 2` whose forward map is
`PrimitiveBurnsideGroup.toFreeBurnside 2 2`. -/
def primitiveBurnside22Equiv : PrimitiveBurnsideGroup 2 2 ≃* FreeBurnsideGroup 2 2 where
  toFun := PrimitiveBurnsideGroup.toFreeBurnside 2 2
  invFun := presented22ToPrimitive.comp freeBurnside22EquivPresented.toMonoidHom
  left_inv := by
    have h : (presented22ToPrimitive.comp freeBurnside22EquivPresented.toMonoidHom).comp
        (PrimitiveBurnsideGroup.toFreeBurnside 2 2) = MonoidHom.id _ :=
      PrimitiveBurnsideGroup.hom_ext fun i ↦ by
        simp [presented22ToPrimitive]
    exact DFunLike.congr_fun h
  right_inv := by
    have h : (PrimitiveBurnsideGroup.toFreeBurnside 2 2).comp
        (presented22ToPrimitive.comp freeBurnside22EquivPresented.toMonoidHom) =
        MonoidHom.id _ :=
      FreeBurnsideGroup.hom_ext fun i ↦ by
        simp [presented22ToPrimitive]
    exact DFunLike.congr_fun h
  map_mul' := (PrimitiveBurnsideGroup.toFreeBurnside 2 2).map_mul'

/-- The underlying monoid homomorphism of `primitiveBurnside22Equiv` is
`PrimitiveBurnsideGroup.toFreeBurnside 2 2`. -/
theorem primitiveBurnside22Equiv_toMonoidHom :
    primitiveBurnside22Equiv.toMonoidHom = PrimitiveBurnsideGroup.toFreeBurnside 2 2 := by
  rfl

/-- Evaluating `primitiveBurnside22Equiv` matches `PrimitiveBurnsideGroup.toFreeBurnside 2 2`. -/
@[simp, grind =]
theorem primitiveBurnside22Equiv_apply (x : PrimitiveBurnsideGroup 2 2) :
    primitiveBurnside22Equiv x = PrimitiveBurnsideGroup.toFreeBurnside 2 2 x := by
  rfl

/-- Evaluating `primitiveBurnside22Equiv.symm` on canonical generators. -/
@[simp, grind =]
theorem primitiveBurnside22Equiv_symm_of (i : Fin 2) :
    primitiveBurnside22Equiv.symm (FreeBurnsideGroup.of i) = PrimitiveBurnsideGroup.of i := by
  change presented22ToPrimitive (freeBurnside22EquivPresented (FreeBurnsideGroup.of i)) = _
  simp [presented22ToPrimitive]

/-- The primitive Burnside group `PrimitiveBurnsideGroup 2 2` is finite. -/
theorem finite_primitiveBurnside_two_two : Finite (PrimitiveBurnsideGroup 2 2) :=
  Finite.of_equiv _ primitiveBurnside22Equiv.symm.toEquiv

/-- The primitive Burnside group `PrimitiveBurnsideGroup 2 2` has cardinality `4`. -/
theorem natCard_primitiveBurnside_two_two : Nat.card (PrimitiveBurnsideGroup 2 2) = 4 := by
  rw [Nat.card_congr primitiveBurnside22Equiv.toEquiv,
    FreeBurnsideGroup.natCard_freeBurnsideGroup_two 2]
  norm_num

end ExponentTwo

/-! ### 2. Rank-2 Burnside Groups of Exponent 3 -/

section ExponentThree

/-- Defining relators `{x^3, y^3, (xy)^3, (xy^{-1})^3, (x^{-1}y)^3}` for the rank-2
exponent-3 Burnside group. -/
def burnside23Relators : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 3, FreeGroup.of 1 ^ 3, (FreeGroup.of 0 * FreeGroup.of 1) ^ 3,
    (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ^ 3, ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1) ^ 3}

/-- Definitional unfolding of `burnside23Relators`. -/
theorem burnside23Relators_def :
    burnside23Relators =
      {FreeGroup.of 0 ^ 3, FreeGroup.of 1 ^ 3, (FreeGroup.of 0 * FreeGroup.of 1) ^ 3,
        (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ^ 3, ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1) ^ 3} := by
  rfl

private lemma pow_mod_three_eq {G : Type*} [Group G] {g : G} (hg : g ^ 3 = 1) (k : ℕ) :
    g ^ (k % 3) = g ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 3]
  rw [pow_add, pow_mul, hg, one_pow, one_mul]

private lemma commute_commutator_left_of_cube_eq_one {G : Type*} [Group G] {x y : G}
    (hy : y ^ 3 = 1) (hxy : (x * y) ^ 3 = 1) (hxyi : (x * y⁻¹) ^ 3 = 1) :
    Commute (x * y * x⁻¹ * y⁻¹) x := by
  have hy2 : y * y = y⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [pow_succ, mul_assoc] using hy
  have h1 : x⁻¹ * y⁻¹ * x⁻¹ = y * x * y := by
    calc x⁻¹ * y⁻¹ * x⁻¹ = (x⁻¹ * y⁻¹ * x⁻¹) * (x * y) ^ 3 := by rw [hxy, mul_one]
      _ = y * x * y := by simp only [pow_succ, pow_zero, one_mul]; group
  have h2 : x * y⁻¹ * x = y * x⁻¹ * y := by
    calc x * y⁻¹ * x = (x * y⁻¹) ^ 3 * (y * x⁻¹ * y) := by
          simp only [pow_succ, pow_zero, one_mul]; group
      _ = y * x⁻¹ * y := by rw [hxyi, one_mul]
  let c : G := x * y * x⁻¹ * y⁻¹
  have hc1 : c * (x⁻¹ * y⁻¹) = y * x⁻¹ * y := by
    calc c * (x⁻¹ * y⁻¹)
        = x * y * (x⁻¹ * y⁻¹ * x⁻¹) * y⁻¹ := by simp only [c, mul_assoc]
      _ = x * y * (y * x * y) * y⁻¹ := by rw [h1]
      _ = x * (y * y) * x := by group
      _ = x * y⁻¹ * x := by rw [hy2]
      _ = y * x⁻¹ * y := h2
  have hc2 : c = y * x⁻¹ * y⁻¹ * x := by
    calc c = (c * (x⁻¹ * y⁻¹)) * (y * x) := by group
      _ = (y * x⁻¹ * y) * (y * x) := by rw [hc1]
      _ = y * x⁻¹ * (y * y) * x := by simp only [mul_assoc]
      _ = y * x⁻¹ * y⁻¹ * x := by rw [hy2]
  have hconj : x⁻¹ * c * x = c := by
    calc x⁻¹ * c * x = y * x⁻¹ * y⁻¹ * x := by simp only [c]; group
      _ = c := hc2.symm
  calc c * x = x * (x⁻¹ * c * x) := by group
    _ = x * c := by rw [hconj]

private lemma commute_commutator_of_cube_eq_one {G : Type*} [Group G] {x y : G}
    (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) (hxy : (x * y) ^ 3 = 1) (hxyi : (x * y⁻¹) ^ 3 = 1) :
    Commute (x * y * x⁻¹ * y⁻¹) x ∧ Commute (x * y * x⁻¹ * y⁻¹) y := by
  refine ⟨commute_commutator_left_of_cube_eq_one hy hxy hxyi, ?_⟩
  have hyx : (y * x) ^ 3 = 1 := by
    have hconj : y * x = x⁻¹ * (x * y) * (x⁻¹)⁻¹ := by group
    rw [hconj, conj_pow, hxy, mul_one, mul_inv_cancel]
  have hyxi : (y * x⁻¹) ^ 3 = 1 := by
    have hinv : y * x⁻¹ = (x * y⁻¹)⁻¹ := by group
    rw [hinv, inv_pow, hxyi, inv_one]
  have hcy : Commute (y * x * y⁻¹ * x⁻¹) y :=
    commute_commutator_left_of_cube_eq_one hx hyx hyxi
  have hc_inv : (x * y * x⁻¹ * y⁻¹)⁻¹ = y * x * y⁻¹ * x⁻¹ := by group
  exact Commute.inv_left_iff.mp (hc_inv ▸ hcy)

private lemma y_mul_x_pow {G : Type*} [Group G] {x y : G}
    (hcx : Commute (x * y * x⁻¹ * y⁻¹) x) (a : ℕ) :
    y * x ^ a = (x * y * x⁻¹ * y⁻¹)⁻¹ ^ a * x ^ a * y := by
  let d : G := (x * y * x⁻¹ * y⁻¹)⁻¹
  have hdx : Commute d x := hcx.inv_left
  have hyx : y * x = d * x * y := by simp only [d]; group
  induction a with
  | zero => simp
  | succ a ih =>
    calc y * x ^ (a + 1) = (y * x ^ a) * x := by rw [pow_succ, mul_assoc]
      _ = (d ^ a * x ^ a * y) * x := by rw [ih]
      _ = d ^ a * x ^ a * (d * x * y) := by simp only [mul_assoc, hyx]
      _ = d ^ a * (x ^ a * d) * x * y := by simp only [mul_assoc]
      _ = d ^ a * (d * x ^ a) * x * y := by rw [(hdx.pow_right a).eq]
      _ = d ^ (a + 1) * x ^ (a + 1) * y := by simp only [pow_succ, mul_assoc]

private lemma y_pow_mul_x_pow {G : Type*} [Group G] {x y : G}
    (hcx : Commute (x * y * x⁻¹ * y⁻¹) x) (hcy : Commute (x * y * x⁻¹ * y⁻¹) y) (a b : ℕ) :
    y ^ b * x ^ a = (x * y * x⁻¹ * y⁻¹)⁻¹ ^ (a * b) * x ^ a * y ^ b := by
  let d : G := (x * y * x⁻¹ * y⁻¹)⁻¹
  have hdy : Commute d y := hcy.inv_left
  induction b with
  | zero => simp
  | succ b ih =>
    calc y ^ (b + 1) * x ^ a = y * (y ^ b * x ^ a) := by rw [pow_succ', mul_assoc]
      _ = y * (d ^ (a * b) * x ^ a * y ^ b) := by rw [ih]
      _ = (y * d ^ (a * b)) * x ^ a * y ^ b := by simp only [mul_assoc]
      _ = (d ^ (a * b) * y) * x ^ a * y ^ b := by rw [(hdy.pow_left (a * b)).eq]
      _ = d ^ (a * b) * (y * x ^ a) * y ^ b := by simp only [mul_assoc]
      _ = d ^ (a * b) * (d ^ a * x ^ a * y) * y ^ b := by rw [y_mul_x_pow hcx a]
      _ = d ^ (a * b + a) * x ^ a * y ^ (b + 1) := by
          simp only [mul_assoc, pow_add, pow_succ']
      _ = d ^ (a * (b + 1)) * x ^ a * y ^ (b + 1) := by rw [Nat.mul_succ]

private lemma x_pow_mul_y_pow_cube {G : Type*} [Group G] {x y : G}
    (hcx : Commute (x * y * x⁻¹ * y⁻¹) x) (hcy : Commute (x * y * x⁻¹ * y⁻¹) y) (a b : ℕ) :
    (x ^ a * y ^ b) ^ 3 =
      (x * y * x⁻¹ * y⁻¹)⁻¹ ^ (3 * (a * b)) * (x ^ 3) ^ a * (y ^ 3) ^ b := by
  let d : G := (x * y * x⁻¹ * y⁻¹)⁻¹
  have hdx : Commute d x := hcx.inv_left
  have h2 : (x ^ a * y ^ b) ^ 2 = d ^ (a * b) * x ^ (2 * a) * y ^ (2 * b) := by
    calc (x ^ a * y ^ b) ^ 2 = x ^ a * (y ^ b * x ^ a) * y ^ b := by
          simp only [sq, mul_assoc]
      _ = x ^ a * (d ^ (a * b) * x ^ a * y ^ b) * y ^ b := by
          rw [y_pow_mul_x_pow hcx hcy a b]
      _ = (x ^ a * d ^ (a * b)) * x ^ a * (y ^ b * y ^ b) := by simp only [mul_assoc]
      _ = (d ^ (a * b) * x ^ a) * x ^ a * (y ^ b * y ^ b) := by
          rw [(hdx.pow_left (a * b) |>.pow_right a).eq]
      _ = d ^ (a * b) * x ^ (2 * a) * y ^ (2 * b) := by
          simp only [mul_assoc, two_mul, pow_add]
  calc (x ^ a * y ^ b) ^ 3 = (x ^ a * y ^ b) ^ 2 * (x ^ a * y ^ b) := by
        simp only [pow_succ, pow_zero, one_mul]
    _ = d ^ (a * b) * x ^ (2 * a) * (y ^ (2 * b) * x ^ a) * y ^ b := by
        rw [h2]; simp only [mul_assoc]
    _ = d ^ (a * b) * x ^ (2 * a) * (d ^ (a * (2 * b)) * x ^ a * y ^ (2 * b)) * y ^ b := by
        rw [y_pow_mul_x_pow hcx hcy a (2 * b)]
    _ = d ^ (a * b) * (x ^ (2 * a) * d ^ (a * (2 * b))) * x ^ a * (y ^ (2 * b) * y ^ b) := by
        simp only [mul_assoc]
    _ = d ^ (a * b) * (d ^ (a * (2 * b)) * x ^ (2 * a)) * x ^ a * (y ^ (2 * b) * y ^ b) := by
        rw [(hdx.pow_left (a * (2 * b)) |>.pow_right (2 * a)).eq]
    _ = d ^ (a * b + a * (2 * b)) * x ^ (2 * a + a) * y ^ (2 * b + b) := by
        simp only [mul_assoc, pow_add]
    _ = d ^ (3 * (a * b)) * (x ^ 3) ^ a * (y ^ 3) ^ b := by
        rw [show a * b + a * (2 * b) = 3 * (a * b) by ring,
          show 2 * a + a = 3 * a by ring, show 2 * b + b = 3 * b by ring,
          pow_mul x 3 a, pow_mul y 3 b]

private lemma forall_cube_eq_one_and_natCard_le_of_closure_pair {G : Type*} [Group G] {x y : G}
    (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) (hxy : (x * y) ^ 3 = 1) (hxyi : (x * y⁻¹) ^ 3 = 1)
    (hcl : Subgroup.closure ({x, y} : Set G) = ⊤) :
    (∀ g : G, g ^ 3 = 1) ∧ Finite G ∧ Nat.card G ≤ 27 := by
  obtain ⟨hcx, hcy⟩ := commute_commutator_of_cube_eq_one hx hy hxy hxyi
  let c : G := x * y * x⁻¹ * y⁻¹
  have hc3 : c ^ 3 = 1 := by
    have h11 := x_pow_mul_y_pow_cube hcx hcy 1 1
    simp only [pow_one, mul_one, hxy, hx, hy] at h11
    have hinv3 : (c ^ 3)⁻¹ = 1 := by
      rw [← inv_pow]
      exact h11.symm
    exact inv_eq_one.mp hinv3
  have hc2 : c⁻¹ = c ^ 2 := by
    apply inv_eq_of_mul_eq_one_left
    simpa [pow_succ] using hc3
  have hpow_cube : ∀ a b k : ℕ, (x ^ a * y ^ b * c ^ k) ^ 3 = 1 := fun a b k ↦ by
    have hcomm : Commute (x ^ a * y ^ b) (c ^ k) :=
      ((hcx.symm.pow_left a).mul_left (hcy.symm.pow_left b)).pow_right k
    have hxy_ab : (x ^ a * y ^ b) ^ 3 = 1 := by
      rw [x_pow_mul_y_pow_cube hcx hcy a b, inv_pow, pow_mul]
      change ((c ^ 3) ^ (a * b))⁻¹ * (x ^ 3) ^ a * (y ^ 3) ^ b = 1
      rw [hc3, hx, hy]
      simp
    rw [hcomm.mul_pow, hxy_ab, one_mul, ← pow_mul, mul_comm k 3, pow_mul, hc3, one_pow]
  have h_mul : ∀ {a₁ b₁ k₁ a₂ b₂ k₂ : ℕ},
      (x ^ a₁ * y ^ b₁ * c ^ k₁) * (x ^ a₂ * y ^ b₂ * c ^ k₂) =
        x ^ (a₁ + a₂) * y ^ (b₁ + b₂) * c ^ (k₁ + k₂ + 2 * (a₂ * b₁)) := by
    intro a₁ b₁ k₁ a₂ b₂ k₂
    have hc_comm_x : Commute (c ^ k₁) (x ^ a₂) := (hcx.pow_left k₁).pow_right a₂
    have hc_comm_y : Commute (c ^ k₁) (y ^ b₂) := (hcy.pow_left k₁).pow_right b₂
    have hd_comm_x : Commute (c ^ (2 * (a₂ * b₁))) (x ^ a₂) :=
      (hcx.pow_left (2 * (a₂ * b₁))).pow_right a₂
    have hd_comm_y : Commute (c ^ (2 * (a₂ * b₁))) (y ^ (b₁ + b₂)) :=
      (hcy.pow_left (2 * (a₂ * b₁))).pow_right (b₁ + b₂)
    have hstep1 : c ^ k₁ * (x ^ a₂ * y ^ b₂ * c ^ k₂) =
        x ^ a₂ * y ^ b₂ * c ^ (k₁ + k₂) := by
      calc c ^ k₁ * (x ^ a₂ * y ^ b₂ * c ^ k₂)
          = (c ^ k₁ * x ^ a₂) * y ^ b₂ * c ^ k₂ := by simp only [mul_assoc]
        _ = (x ^ a₂ * c ^ k₁) * y ^ b₂ * c ^ k₂ := by rw [hc_comm_x.eq]
        _ = x ^ a₂ * (c ^ k₁ * y ^ b₂) * c ^ k₂ := by simp only [mul_assoc]
        _ = x ^ a₂ * (y ^ b₂ * c ^ k₁) * c ^ k₂ := by rw [hc_comm_y.eq]
        _ = x ^ a₂ * y ^ b₂ * (c ^ k₁ * c ^ k₂) := by simp only [mul_assoc]
        _ = x ^ a₂ * y ^ b₂ * c ^ (k₁ + k₂) := by rw [← pow_add]
    calc (x ^ a₁ * y ^ b₁ * c ^ k₁) * (x ^ a₂ * y ^ b₂ * c ^ k₂)
        = x ^ a₁ * y ^ b₁ * (c ^ k₁ * (x ^ a₂ * y ^ b₂ * c ^ k₂)) := by simp only [mul_assoc]
      _ = x ^ a₁ * y ^ b₁ * (x ^ a₂ * y ^ b₂ * c ^ (k₁ + k₂)) := by rw [hstep1]
      _ = x ^ a₁ * (y ^ b₁ * x ^ a₂) * y ^ b₂ * c ^ (k₁ + k₂) := by simp only [mul_assoc]
      _ = x ^ a₁ * (c ^ (2 * (a₂ * b₁)) * x ^ a₂ * y ^ b₁) * y ^ b₂ * c ^ (k₁ + k₂) := by
            rw [y_pow_mul_x_pow hcx hcy a₂ b₁]
            simp only [c, hc2, ← pow_mul]
      _ = x ^ a₁ * ((c ^ (2 * (a₂ * b₁)) * x ^ a₂) * y ^ (b₁ + b₂)) * c ^ (k₁ + k₂) := by
            simp only [mul_assoc, pow_add]
      _ = x ^ a₁ * ((x ^ a₂ * c ^ (2 * (a₂ * b₁))) * y ^ (b₁ + b₂)) * c ^ (k₁ + k₂) := by
            rw [hd_comm_x.eq]
      _ = x ^ a₁ * (x ^ a₂ * (c ^ (2 * (a₂ * b₁)) * y ^ (b₁ + b₂))) * c ^ (k₁ + k₂) := by
            simp only [mul_assoc]
      _ = x ^ a₁ * (x ^ a₂ * (y ^ (b₁ + b₂) * c ^ (2 * (a₂ * b₁)))) * c ^ (k₁ + k₂) := by
            rw [hd_comm_y.eq]
      _ = x ^ (a₁ + a₂) * y ^ (b₁ + b₂) * (c ^ (2 * (a₂ * b₁)) * c ^ (k₁ + k₂)) := by
            simp only [mul_assoc, pow_add]
      _ = x ^ (a₁ + a₂) * y ^ (b₁ + b₂) * c ^ (k₁ + k₂ + 2 * (a₂ * b₁)) := by
            rw [← pow_add, add_comm (2 * (a₂ * b₁))]
  let H : Subgroup G :=
    { carrier := {g : G | ∃ a b k : ℕ, g = x ^ a * y ^ b * c ^ k}
      one_mem' := ⟨0, 0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, k₁, rfl⟩ ⟨a₂, b₂, k₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, k₁ + k₂ + 2 * (a₂ * b₁), h_mul⟩
      inv_mem' := by
        rintro _ ⟨a, b, k, rfl⟩
        have hinv : (x ^ a * y ^ b * c ^ k)⁻¹ =
            (x ^ a * y ^ b * c ^ k) * (x ^ a * y ^ b * c ^ k) := by
          apply inv_eq_of_mul_eq_one_left
          simpa [pow_succ, mul_assoc] using hpow_cube a b k
        rw [hinv]
        exact ⟨a + a, b + b, k + k + 2 * (a * b), h_mul⟩ }
  have htop : H = ⊤ := by
    refine top_unique ?_
    rw [← hcl, Subgroup.closure_le]
    rintro z (rfl | rfl)
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
  have hmem : ∀ g : G, ∃ a b k : ℕ, g = x ^ a * y ^ b * c ^ k := fun g ↦ by
    change g ∈ H
    rw [htop]
    trivial
  have hcube : ∀ g : G, g ^ 3 = 1 := fun g ↦ by
    obtain ⟨a, b, k, rfl⟩ := hmem g
    exact hpow_cube a b k
  let f : Fin 3 × Fin 3 × Fin 3 → G := fun p ↦ x ^ p.1.val * y ^ p.2.1.val * c ^ p.2.2.val
  have hf : Function.Surjective f := fun g ↦ by
    obtain ⟨a, b, k, rfl⟩ := hmem g
    refine ⟨(⟨a % 3, Nat.mod_lt a (by decide)⟩, ⟨b % 3, Nat.mod_lt b (by decide)⟩,
      ⟨k % 3, Nat.mod_lt k (by decide)⟩), ?_⟩
    dsimp [f]
    rw [pow_mod_three_eq hx a, pow_mod_three_eq hy b, pow_mod_three_eq hc3 k]
  have : Finite G := Finite.of_surjective f hf
  have hcard : Nat.card G ≤ 27 := by
    cases nonempty_fintype G
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f hf
  exact ⟨hcube, ‹Finite G›, hcard⟩

private lemma presentedBurnside23_prop :
    (∀ g : PresentedGroup burnside23Relators, g ^ 3 = 1) ∧
      Finite (PresentedGroup burnside23Relators) ∧
      Nat.card (PresentedGroup burnside23Relators) ≤ 27 := by
  let x : PresentedGroup burnside23Relators := PresentedGroup.of 0
  let y : PresentedGroup burnside23Relators := PresentedGroup.of 1
  have hx : x ^ 3 = 1 := by
    have hmem : FreeGroup.of (0 : Fin 2) ^ 3 ∈ burnside23Relators := by
      simp [burnside23Relators]
    simpa [x, PresentedGroup.of, map_pow] using PresentedGroup.one_of_mem hmem
  have hy : y ^ 3 = 1 := by
    have hmem : FreeGroup.of (1 : Fin 2) ^ 3 ∈ burnside23Relators := by
      simp [burnside23Relators]
    simpa [y, PresentedGroup.of, map_pow] using PresentedGroup.one_of_mem hmem
  have hxy : (x * y) ^ 3 = 1 := by
    have hmem : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) ^ 3 ∈ burnside23Relators := by
      simp [burnside23Relators]
    simpa [x, y, PresentedGroup.of, map_pow, map_mul] using PresentedGroup.one_of_mem hmem
  have hxyi : (x * y⁻¹) ^ 3 = 1 := by
    have hmem :
        (FreeGroup.of (0 : Fin 2) * (FreeGroup.of 1)⁻¹) ^ 3 ∈ burnside23Relators := by
      simp [burnside23Relators]
    simpa [x, y, PresentedGroup.of, map_pow, map_mul, map_inv] using
      PresentedGroup.one_of_mem hmem
  have hcl : Subgroup.closure ({x, y} : Set (PresentedGroup burnside23Relators)) = ⊤ := by
    have hrange : Set.range (PresentedGroup.of (rels := burnside23Relators)) = {x, y} := by
      ext z
      simp [x, y, Fin.exists_fin_two, eq_comm]
    rw [← hrange, PresentedGroup.closure_range_of]
  exact forall_cube_eq_one_and_natCard_le_of_closure_pair hx hy hxy hxyi hcl

private def freeBurnside23ToPresented :
    FreeBurnsideGroup 2 3 →* PresentedGroup burnside23Relators :=
  FreeBurnsideGroup.lift PresentedGroup.of presentedBurnside23_prop.1

private def presented23ToFreeBurnside :
    PresentedGroup burnside23Relators →* FreeBurnsideGroup 2 3 :=
  PresentedGroup.toGroup (f := FreeBurnsideGroup.of (m := 2) (n := 3)) fun r hr ↦ by
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      · rw [map_pow]
        exact FreeBurnsideGroup.pow_eq_one 2 3 _

/-- Finite presentation of `FreeBurnsideGroup 2 3` via `burnside23Relators`. -/
def freeBurnside23EquivPresented :
    FreeBurnsideGroup 2 3 ≃* PresentedGroup burnside23Relators where
  toFun := freeBurnside23ToPresented
  invFun := presented23ToFreeBurnside
  left_inv := by
    have h : presented23ToFreeBurnside.comp freeBurnside23ToPresented = MonoidHom.id _ :=
      FreeBurnsideGroup.hom_ext fun i ↦ by
        simp [freeBurnside23ToPresented, presented23ToFreeBurnside]
    exact DFunLike.congr_fun h
  right_inv := by
    have h : freeBurnside23ToPresented.comp presented23ToFreeBurnside = MonoidHom.id _ :=
      PresentedGroup.ext fun i ↦ by
        simp [freeBurnside23ToPresented, presented23ToFreeBurnside]
    exact DFunLike.congr_fun h
  map_mul' := freeBurnside23ToPresented.map_mul'

/-- Evaluating `freeBurnside23EquivPresented` on canonical generators. -/
@[simp, grind =]
theorem freeBurnside23EquivPresented_of (i : Fin 2) :
    freeBurnside23EquivPresented (FreeBurnsideGroup.of i) = PresentedGroup.of i := by
  simp [freeBurnside23EquivPresented, freeBurnside23ToPresented]

/-- Evaluating `freeBurnside23EquivPresented.symm` on presented generators. -/
@[simp, grind =]
theorem freeBurnside23EquivPresented_symm_of (i : Fin 2) :
    freeBurnside23EquivPresented.symm (PresentedGroup.of i) = FreeBurnsideGroup.of i := by
  simp [freeBurnside23EquivPresented, presented23ToFreeBurnside]

/-- The free Burnside group `FreeBurnsideGroup 2 3` is finite. -/
theorem finite_freeBurnside_two_three : Finite (FreeBurnsideGroup 2 3) :=
  have : Finite (PresentedGroup burnside23Relators) := presentedBurnside23_prop.2.1
  Finite.of_equiv _ freeBurnside23EquivPresented.symm.toEquiv

private structure Heisenberg3 where
  a : ZMod 3
  b : ZMod 3
  k : ZMod 3

private lemma Heisenberg3.ext {p q : Heisenberg3} (ha : p.a = q.a) (hb : p.b = q.b)
    (hk : p.k = q.k) : p = q := by
  cases p
  cases q
  simp_all

private def h3Mul (p q : Heisenberg3) : Heisenberg3 :=
  ⟨p.a + q.a, p.b + q.b, p.k + q.k - p.b * q.a⟩

private def h3One : Heisenberg3 := ⟨0, 0, 0⟩

private def h3Inv (p : Heisenberg3) : Heisenberg3 :=
  ⟨-p.a, -p.b, -p.k - p.a * p.b⟩

private lemma h3_mul_assoc (p q r : Heisenberg3) :
    h3Mul (h3Mul p q) r = h3Mul p (h3Mul q r) := by
  apply Heisenberg3.ext <;> dsimp [h3Mul] <;> ring

private lemma h3_one_mul (p : Heisenberg3) : h3Mul h3One p = p := by
  apply Heisenberg3.ext <;> dsimp [h3Mul, h3One] <;> ring

private lemma h3_mul_one (p : Heisenberg3) : h3Mul p h3One = p := by
  apply Heisenberg3.ext <;> dsimp [h3Mul, h3One] <;> ring

private lemma h3_inv_mul_cancel (p : Heisenberg3) : h3Mul (h3Inv p) p = h3One := by
  apply Heisenberg3.ext <;> dsimp [h3Mul, h3Inv, h3One] <;> ring

private instance instGroupHeisenberg3 : Group Heisenberg3 where
  mul := h3Mul
  one := h3One
  inv := h3Inv
  mul_assoc := h3_mul_assoc
  one_mul := h3_one_mul
  mul_one := h3_mul_one
  inv_mul_cancel := h3_inv_mul_cancel

private lemma heisenberg3_mul_def (p q : Heisenberg3) :
    p * q = ⟨p.a + q.a, p.b + q.b, p.k + q.k - p.b * q.a⟩ := rfl

private lemma heisenberg3_inv_def (p : Heisenberg3) :
    p⁻¹ = ⟨-p.a, -p.b, -p.k - p.a * p.b⟩ := rfl

private def heisenberg3Equiv : Heisenberg3 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun p := (p.a, p.b, p.k)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma heisenberg3_pow_three (g : Heisenberg3) : g ^ 3 = 1 := by
  have h3 : ∀ x : ZMod 3, x + x + x = 0 := by decide
  change g ^ 3 = ⟨0, 0, 0⟩
  rw [show g ^ 3 = g * g * g by simp [pow_succ], heisenberg3_mul_def, heisenberg3_mul_def]
  apply Heisenberg3.ext
  · exact h3 g.a
  · exact h3 g.b
  · calc g.k + g.k - g.b * g.a + g.k - (g.b + g.b) * g.a
        = (g.k + g.k + g.k) - (g.b + g.b + g.b) * g.a := by ring
      _ = 0 := by rw [h3 g.k, h3 g.b]; ring

private def heisenberg3X : Heisenberg3 := ⟨1, 0, 0⟩
private def heisenberg3Y : Heisenberg3 := ⟨0, 1, 0⟩
private def heisenberg3Z : Heisenberg3 := ⟨0, 0, 1⟩

private lemma heisenberg3_commutator :
    heisenberg3X * heisenberg3Y * heisenberg3X⁻¹ * heisenberg3Y⁻¹ = heisenberg3Z := by
  rw [heisenberg3_mul_def, heisenberg3_inv_def, heisenberg3_inv_def, heisenberg3_mul_def,
    heisenberg3_mul_def]
  apply Heisenberg3.ext <;> dsimp [heisenberg3X, heisenberg3Y, heisenberg3Z] <;> ring

private lemma heisenberg3X_pow (n : ℕ) : heisenberg3X ^ n = ⟨(n : ZMod 3), 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, heisenberg3_mul_def, Nat.cast_succ]
    apply Heisenberg3.ext <;> dsimp [heisenberg3X] <;> ring

private lemma heisenberg3Y_pow (n : ℕ) : heisenberg3Y ^ n = ⟨0, (n : ZMod 3), 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, heisenberg3_mul_def, Nat.cast_succ]
    apply Heisenberg3.ext <;> dsimp [heisenberg3Y] <;> ring

private lemma heisenberg3Z_pow (n : ℕ) : heisenberg3Z ^ n = ⟨0, 0, (n : ZMod 3)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, heisenberg3_mul_def, Nat.cast_succ]
    apply Heisenberg3.ext <;> dsimp [heisenberg3Z] <;> ring

private lemma freeBurnside23_to_heisenberg3_surjective :
    ∃ π : FreeBurnsideGroup 2 3 →* Heisenberg3, Function.Surjective π := by
  let π : FreeBurnsideGroup 2 3 →* Heisenberg3 :=
    FreeBurnsideGroup.lift (fun i : Fin 2 ↦ if i = 0 then heisenberg3X else heisenberg3Y)
      heisenberg3_pow_three
  refine ⟨π, fun g ↦ ?_⟩
  let x := FreeBurnsideGroup.of (m := 2) (n := 3) 0
  let y := FreeBurnsideGroup.of (m := 2) (n := 3) 1
  refine ⟨x ^ g.a.val * y ^ g.b.val * (x * y * x⁻¹ * y⁻¹) ^ g.k.val, ?_⟩
  have hπx : π x = heisenberg3X := by simp [π, x]
  have hπy : π y = heisenberg3Y := by simp [π, y]
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_mul, map_mul, map_mul, map_inv, map_inv,
    hπx, hπy, heisenberg3_commutator, heisenberg3X_pow, heisenberg3Y_pow, heisenberg3Z_pow,
    heisenberg3_mul_def, heisenberg3_mul_def]
  apply Heisenberg3.ext <;> simp

/-- The free Burnside group `FreeBurnsideGroup 2 3` has cardinality `27`. -/
theorem natCard_freeBurnside_two_three : Nat.card (FreeBurnsideGroup 2 3) = 27 := by
  have hle : Nat.card (FreeBurnsideGroup 2 3) ≤ 27 := by
    rw [Nat.card_congr freeBurnside23EquivPresented.toEquiv]
    exact presentedBurnside23_prop.2.2
  have hge : 27 ≤ Nat.card (FreeBurnsideGroup 2 3) := by
    obtain ⟨π, hπ⟩ := freeBurnside23_to_heisenberg3_surjective
    have : Finite (FreeBurnsideGroup 2 3) := finite_freeBurnside_two_three
    have : Finite Heisenberg3 := Finite.of_equiv _ heisenberg3Equiv.symm
    cases nonempty_fintype (FreeBurnsideGroup 2 3)
    cases nonempty_fintype Heisenberg3
    have hcard_h : Fintype.card Heisenberg3 = 27 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr heisenberg3Equiv]
      simp
    rw [Nat.card_eq_fintype_card, ← hcard_h]
    exact Fintype.card_le_of_surjective π hπ
  exact le_antisymm hle hge

private def presented23ToPrimitive :
    PresentedGroup burnside23Relators →* PrimitiveBurnsideGroup 2 3 :=
  PresentedGroup.toGroup (f := PrimitiveBurnsideGroup.of (n := 2) (d := 3)) fun r hr ↦ by
    rw [lift_primitiveOf_eq_mk]
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [map_pow]
      exact PrimitiveBurnsideGroup.mk_pow_eq_one_of_isPrimitive (FreeGroup.isPrimitive_of 0)
    · rw [map_pow]
      exact PrimitiveBurnsideGroup.mk_pow_eq_one_of_isPrimitive (FreeGroup.isPrimitive_of 1)
    · rw [map_pow]
      exact PrimitiveBurnsideGroup.mk_pow_eq_one_of_isPrimitive
        (FreeGroup.isPrimitive_of_mul_of (0 : Fin 2) 1 (by decide))
    · rw [map_pow]
      have hp : Group.IsPrimitive (FreeGroup.of (0 : Fin 2) * (FreeGroup.of 1)⁻¹) := by
        simpa using FreeGroup.isPrimitive_of_mul_of_zpow (0 : Fin 2) 1 (by decide) (-1)
      exact PrimitiveBurnsideGroup.mk_pow_eq_one_of_isPrimitive hp
    · rw [map_pow]
      have hp : Group.IsPrimitive ((FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1) := by
        have h10 : Group.IsPrimitive (FreeGroup.of (1 : Fin 2) * (FreeGroup.of 0)⁻¹) := by
          simpa using FreeGroup.isPrimitive_of_mul_of_zpow (1 : Fin 2) 0 (by decide) (-1)
        have hconj : (FreeGroup.of (0 : Fin 2))⁻¹ *
            (FreeGroup.of (1 : Fin 2) * (FreeGroup.of 0)⁻¹) *
            ((FreeGroup.of (0 : Fin 2))⁻¹)⁻¹ =
            (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 := by
          group
        rw [← hconj]
        exact (Group.isPrimitive_conj_iff _ _).mpr h10
      exact PrimitiveBurnsideGroup.mk_pow_eq_one_of_isPrimitive hp

/-- Isomorphism `PrimitiveBurnsideGroup 2 3 ≃* FreeBurnsideGroup 2 3` whose forward map is
`PrimitiveBurnsideGroup.toFreeBurnside 2 3`. -/
def primitiveBurnside23Equiv : PrimitiveBurnsideGroup 2 3 ≃* FreeBurnsideGroup 2 3 where
  toFun := PrimitiveBurnsideGroup.toFreeBurnside 2 3
  invFun := presented23ToPrimitive.comp freeBurnside23EquivPresented.toMonoidHom
  left_inv := by
    have h : (presented23ToPrimitive.comp freeBurnside23EquivPresented.toMonoidHom).comp
        (PrimitiveBurnsideGroup.toFreeBurnside 2 3) = MonoidHom.id _ :=
      PrimitiveBurnsideGroup.hom_ext fun i ↦ by
        simp [presented23ToPrimitive]
    exact DFunLike.congr_fun h
  right_inv := by
    have h : (PrimitiveBurnsideGroup.toFreeBurnside 2 3).comp
        (presented23ToPrimitive.comp freeBurnside23EquivPresented.toMonoidHom) =
        MonoidHom.id _ :=
      FreeBurnsideGroup.hom_ext fun i ↦ by
        simp [presented23ToPrimitive]
    exact DFunLike.congr_fun h
  map_mul' := (PrimitiveBurnsideGroup.toFreeBurnside 2 3).map_mul'

/-- The underlying monoid homomorphism of `primitiveBurnside23Equiv` is
`PrimitiveBurnsideGroup.toFreeBurnside 2 3`. -/
theorem primitiveBurnside23Equiv_toMonoidHom :
    primitiveBurnside23Equiv.toMonoidHom = PrimitiveBurnsideGroup.toFreeBurnside 2 3 := by
  rfl

/-- Evaluating `primitiveBurnside23Equiv` matches `PrimitiveBurnsideGroup.toFreeBurnside 2 3`. -/
@[simp, grind =]
theorem primitiveBurnside23Equiv_apply (x : PrimitiveBurnsideGroup 2 3) :
    primitiveBurnside23Equiv x = PrimitiveBurnsideGroup.toFreeBurnside 2 3 x := by
  rfl

/-- Evaluating `primitiveBurnside23Equiv.symm` on canonical generators. -/
@[simp, grind =]
theorem primitiveBurnside23Equiv_symm_of (i : Fin 2) :
    primitiveBurnside23Equiv.symm (FreeBurnsideGroup.of i) = PrimitiveBurnsideGroup.of i := by
  change presented23ToPrimitive (freeBurnside23EquivPresented (FreeBurnsideGroup.of i)) = _
  simp [presented23ToPrimitive]

/-- The primitive Burnside group `PrimitiveBurnsideGroup 2 3` is finite. -/
theorem finite_primitiveBurnside_two_three : Finite (PrimitiveBurnsideGroup 2 3) :=
  have : Finite (FreeBurnsideGroup 2 3) := finite_freeBurnside_two_three
  Finite.of_equiv _ primitiveBurnside23Equiv.symm.toEquiv

/-- The primitive Burnside group `PrimitiveBurnsideGroup 2 3` has cardinality `27`. -/
theorem natCard_primitiveBurnside_two_three : Nat.card (PrimitiveBurnsideGroup 2 3) = 27 := by
  rw [Nat.card_congr primitiveBurnside23Equiv.toEquiv, natCard_freeBurnside_two_three]

end ExponentThree

end Papers.arxiv_2607_13316
