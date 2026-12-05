module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2608_22424/README.md. -/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2608_22424.FryingPan
public import Papers.arxiv_2608_22424.GeneralLattices
public import Papers.arxiv_2608_22424.ResiduallyFiniteMalcev

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Congruences, Recognizability, and Preimage Lattices on $\mathbb{Z}$ and Principal Rings
Section 5 (`FuturTCSrevArxiv.tex`, lines 2199–2505) of Cégielski–Guessarian, `arXiv:2608.22424v1`,
under standard Lean axioms.

## Formalization Notes
- `\label{+CPimpliesXCP}` (line 2236): `addLanguage` and `addMulLanguage` lack the same morphisms
  `ℤ → ℤ` (`twoMulIntAddHom`, `not_exists_addMulLanguage_hom_twoMul`).
- `\label{l:lattice L Z}` (line 2378): for `L = ∅, Set.univ`, the bounded preimage lattices
  equal `{∅, Set.univ}`, not `{L}` (`preimageLattice_empty_ne_singleton`).
- `\label{rem prod}` (line 2464): congruences on `Fin 2 → ℤ` in `addLanguage` and
  `addGroupLanguage` need not be product congruences (`not_exists_prod_diagDiffAddCong`), unlike
  `addMulLanguage`. -/

public section
universe u
namespace Papers.arxiv_2608_22424
open FirstOrder FirstOrder.Language

/-! ### Principal commutative rings -/
/-- Divisibility congruence `u ~_k v ↔ k ∣ u - v` on a commutative ring `R`. -/
def idealDivCong {R : Type u} [CommRing R] (k : R) : addMulLanguage.Congruence R :=
  congruenceOfEquivStable (r := fun u v : R ↦ k ∣ u - v) ⟨fun _ ↦ by simp, fun h ↦ dvd_neg.mp
    (by rwa [neg_sub]), fun h₁ h₂ ↦ by simpa [sub_add_sub_cancel] using dvd_add h₁ h₂⟩
    (isAlgStable_iff.mpr fun f x y h ↦ by cases f with
      | add => exact add_sub_add_comm (x 0) (x 1) (y 0) (y 1) ▸ dvd_add (h 0) (h 1)
      | mul => simpa [sub_mul, mul_sub, sub_add_sub_cancel] using
                 dvd_add (dvd_mul_of_dvd_left (h 0) (x 1)) (dvd_mul_of_dvd_right (h 1) (y 0)))
@[simp, grind =] theorem idealDivCong_rel {R : Type u} [CommRing R] (k u v : R) :
    idealDivCong k u v ↔ k ∣ u - v := by rw [idealDivCong, congruenceOfEquivStable_rel]
/-- Every `addMulLanguage`-congruence on a PIR comes from a principal ideal. -/
theorem addMulLanguage_congruence_exists_span {R : Type u} [CommRing R] [IsPrincipalIdealRing R]
    (c : addMulLanguage.Congruence R) : ∃ k : R, ∀ u v : R, c u v ↔ u - v ∈ Ideal.span {k} := by
  let I : Ideal R := ⟨⟨⟨{ x : R | c x 0 }, fun {x y} hx hy ↦ by simpa using (c.fun_equiv
    AddMulFunc.add (x := ![x, y]) (y := ![0, 0]) (Fin.forall_fin_two.mpr ⟨hx, hy⟩))⟩, c.refl 0⟩,
    fun r {x} hx ↦ by simpa using (c.fun_equiv AddMulFunc.mul (x := ![r, x]) (y := ![r, 0])
      (Fin.forall_fin_two.mpr ⟨c.refl r, hx⟩))⟩
  have _ := IsPrincipalIdealRing.principal I
  refine ⟨Submodule.IsPrincipal.generator I, fun u v ↦ ?_⟩
  rw [show c u v ↔ c (u - v) 0 from ⟨fun h ↦ by simpa [← sub_eq_add_neg] using (c.fun_equiv
    AddMulFunc.add (x := ![u, -v]) (y := ![v, -v]) (Fin.forall_fin_two.mpr ⟨h, c.refl (-v)⟩)),
    fun h ↦ by simpa using (c.fun_equiv AddMulFunc.add (x := ![u - v, v]) (y := ![0, v])
      (Fin.forall_fin_two.mpr ⟨h, c.refl v⟩))⟩, Ideal.mem_span_singleton]
  exact Submodule.IsPrincipal.mem_iff_generator_dvd I
theorem addMulLanguage_congruence_eq_idealDivCong {R : Type u} [CommRing R]
    [IsPrincipalIdealRing R] (c : addMulLanguage.Congruence R) : ∃ k : R, c = idealDivCong k :=
  let ⟨k, hk⟩ := addMulLanguage_congruence_exists_span c
  ⟨k, Congruence.ext fun _ _ ↦ (hk _ _).trans (Ideal.mem_span_singleton.trans
    (idealDivCong_rel _ _ _).symm)⟩
/-- Difference-divisibility characterization of congruence preservation on a PIR. -/
theorem isUnaryCongPreserving_addMulLanguage_of_pir {R : Type u} [CommRing R]
    [IsPrincipalIdealRing R] (f : R → R) : IsUnaryCongPreserving addMulLanguage f ↔
      ∀ x y : R, (x - y) ∣ (f x - f y) := by
  rw [isUnaryCongPreserving_iff]; refine ⟨fun hf x y ↦ (idealDivCong_rel _ _ _).mp
    (hf (idealDivCong (x - y)) ((idealDivCong_rel _ _ _).mpr dvd_rfl)), fun hd c x y hxy ↦ ?_⟩
  obtain ⟨_, rfl⟩ := addMulLanguage_congruence_eq_idealDivCong c
  exact (idealDivCong_rel _ _ _).mpr (dvd_trans ((idealDivCong_rel _ _ _).mp hxy) (hd x y))
theorem isCongPreserving_addMulLanguage_of_pir {R : Type u} [CommRing R]
    [IsPrincipalIdealRing R] {p : ℕ} (f : (Fin p → R) → R) : IsCongPreserving addMulLanguage f ↔
      ∀ (i : Fin p) (v : Fin p → R) (x y : R), (x - y) ∣ (freeze1 f i v x - freeze1 f i v y) := by
  simp only [isCongPreserving_iff_forall_isUnaryCongPreserving_freeze1,
    isUnaryCongPreserving_addMulLanguage_of_pir]
/-- Reflexive `addMulLanguage`-stable relations on commutative rings are symmetric. -/
theorem symm_of_refl_isAlgStable_addMulLanguage {R : Type u} [CommRing R] {r : R → R → Prop}
    (hrefl : ∀ x : R, r x x) (hst : IsAlgStable addMulLanguage r) {x y : R} (h : r x y) : r y x :=
  by simpa [show -1 * x + (x + y) = y by ring, show -1 * y + (x + y) = x by ring] using
    isAlgStable_iff.mp hst AddMulFunc.add (x := ![-1 * x, x + y]) (y := ![-1 * y, x + y])
      (Fin.forall_fin_two.mpr ⟨isAlgStable_iff.mp hst AddMulFunc.mul (x := ![-1, x])
        (y := ![-1, y]) (Fin.forall_fin_two.mpr ⟨hrefl (-1), h⟩), hrefl _⟩)
theorem IsStablePreorder.equivalence_addMulLanguage {R : Type u} [CommRing R] {r : R → R → Prop}
    (hr : IsStablePreorder addMulLanguage r) : Equivalence r :=
  let h := isStablePreorder_iff.mp hr
  ⟨h.1, (symm_of_refl_isAlgStable_addMulLanguage h.1 h.2.2 ·), (h.2.1 · ·)⟩
theorem isStablePreorder_addMulLanguage_iff_exists_congruence {R : Type u} [CommRing R]
    {r : R → R → Prop} : IsStablePreorder addMulLanguage r ↔
      ∃ c : addMulLanguage.Congruence R, ∀ x y : R, r x y ↔ c x y :=
  ⟨fun hr ↦ ⟨congruenceOfEquivStable hr.equivalence_addMulLanguage
      (isStablePreorder_iff.mp hr).2.2, fun _ _ ↦ (congruenceOfEquivStable_rel _ _).symm⟩,
   fun ⟨c, hc⟩ ↦ isStablePreorder_iff.mpr ⟨fun x ↦ (hc _ _).mpr (c.refl x), fun {_ _ _} h₁ h₂ ↦
    (hc _ _).mpr (c.trans ((hc _ _).mp h₁) ((hc _ _).mp h₂)), isAlgStable_iff.mpr fun f _ _ h ↦
      (hc _ _).mpr (c.fun_equiv f fun i ↦ (hc _ _).mp (h i))⟩⟩
theorem isUnaryStablePreorderPreserving_addMulLanguage_iff_isUnaryCongPreserving {R : Type u}
    [CommRing R] (f : R → R) : IsUnaryStablePreorderPreserving addMulLanguage f ↔
      IsUnaryCongPreserving addMulLanguage f :=
  ⟨IsUnaryStablePreorderPreserving.isUnaryCongPreserving, fun hf ↦
    isUnaryStablePreorderPreserving_iff.mpr fun _ hr _ _ hxy ↦
      let ⟨c, hc⟩ := isStablePreorder_addMulLanguage_iff_exists_congruence.mp hr
      (hc _ _).mpr (isUnaryCongPreserving_iff.mp hf c ((hc _ _).mp hxy))⟩
/-! ### Congruences, recognizability, and morphisms on $\mathbb{Z}$ -/
/-- Modular congruence `x ≡ y [ZMOD k]` on `ℤ` (`k = 0` is `⊥`, `k = 1` is `⊤`). -/
def intModCong (k : ℕ) : addLanguage.Congruence ℤ := congruenceOfEquivStable (r := fun x y : ℤ ↦
    x ≡ y [ZMOD k]) ⟨fun _ ↦ Int.ModEq.rfl, (·.symm), (·.trans ·)⟩
  (isAlgStable_iff.mpr fun f _ _ h ↦ by cases f; simpa using (h 0).add (h 1))
@[simp, grind =] theorem intModCong_rel (k : ℕ) (x y : ℤ) : intModCong k x y ↔ x ≡ y [ZMOD k] :=
  by rw [intModCong, congruenceOfEquivStable_rel]
@[simp] theorem intModCong_zero : intModCong 0 = ⊥ := by ext; simp [Int.modEq_zero_iff]
@[simp] theorem intModCong_one : intModCong 1 = ⊤ := by ext; simp [Int.modEq_one]
private theorem addCong_int_mul_left (c : addLanguage.Congruence ℤ) (z : ℤ) {u v : ℤ}
    (h : c u v) : c (z * u) (z * v) := by
  have hnat (n : ℕ) : c ((n : ℤ) * u) ((n : ℤ) * v) := by induction n with
    | zero => simpa using c.refl 0
    | succ n ih => simpa [add_mul, one_mul] using (c.fun_equiv AddOpFunc.add
        (x := ![(n : ℤ) * u, u]) (y := ![(n : ℤ) * v, v]) (Fin.forall_fin_two.mpr ⟨ih, h⟩))
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩; · exact hnat n
  · exact neg_mul (n : ℤ) u ▸ neg_mul (n : ℤ) v ▸
      isUnaryCongPreserving_iff.mp neg_isUnaryCongPreserving_addLanguage_int c (hnat n)
/-- Order isomorphism between `addLanguage` and `addMulLanguage` congruences on `ℤ`. -/
def congruenceIntAddEquivAddMul : addLanguage.Congruence ℤ ≃o addMulLanguage.Congruence ℤ :=
  ⟨⟨fun c ↦ ⟨c.toSetoid, fun f x y h ↦ by cases f with
      | add => exact c.fun_equiv AddOpFunc.add h
      | mul => simp only [Congruence.toSetoid_rel, addMulLanguage_funMap_mul] at h ⊢
               exact c.trans (mul_comm (x 0) _ ▸ mul_comm (y 0) _ ▸ addCong_int_mul_left c (x 1)
                 (h 0)) (addCong_int_mul_left c (y 0) (h 1))⟩,
    fun c ↦ ⟨c.toSetoid, fun f _ _ h ↦ by cases f; exact c.fun_equiv AddMulFunc.add h⟩,
    fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩, Iff.rfl⟩
@[simp] theorem congruenceIntAddEquivAddMul_rel (c : addLanguage.Congruence ℤ) {x y : ℤ} :
    congruenceIntAddEquivAddMul c x y ↔ c x y := by rfl
/-- Order isomorphism between `addLanguage` and `addGroupLanguage` congruences on `ℤ`. -/
def congruenceIntAddEquivAddGroup : addLanguage.Congruence ℤ ≃o addGroupLanguage.Congruence ℤ :=
  ⟨⟨fun c ↦ ⟨c.toSetoid, fun f _ _ h ↦ by cases f with
      | zero => exact c.refl 0 | add => exact c.fun_equiv AddOpFunc.add h
      | neg => exact isUnaryCongPreserving_iff.mp neg_isUnaryCongPreserving_addLanguage_int c
                 (h 0)⟩,
    fun c ↦ ⟨c.toSetoid, fun f _ _ h ↦ by cases f; exact c.fun_equiv AddGroupFunc.add h⟩,
    fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩, Iff.rfl⟩
@[simp] theorem congruenceIntAddEquivAddGroup_rel (c : addLanguage.Congruence ℤ) {x y : ℤ} :
    congruenceIntAddEquivAddGroup c x y ↔ c x y := by rfl
/-- Modular congruence `x ≡ y [ZMOD k]` on `ℤ` in `addMulLanguage`. -/
def intModCongAddMul (k : ℕ) : addMulLanguage.Congruence ℤ :=
  congruenceIntAddEquivAddMul (intModCong k)
@[simp, grind =] theorem intModCongAddMul_rel (k : ℕ) (x y : ℤ) : intModCongAddMul k x y ↔
    x ≡ y [ZMOD k] := by rw [intModCongAddMul, congruenceIntAddEquivAddMul_rel, intModCong_rel]
/-- Modular congruence `x ≡ y [ZMOD k]` on `ℤ` in `addGroupLanguage`. -/
def intModCongAddGroup (k : ℕ) : addGroupLanguage.Congruence ℤ :=
  congruenceIntAddEquivAddGroup (intModCong k)
@[simp, grind =] theorem intModCongAddGroup_rel (k : ℕ) (x y : ℤ) :
    intModCongAddGroup k x y ↔ x ≡ y [ZMOD k] := by
  rw [intModCongAddGroup, congruenceIntAddEquivAddGroup_rel, intModCong_rel]
theorem addMulLanguage_congruence_int_eq_intModCong (c : addMulLanguage.Congruence ℤ) :
    ∃! k : ℕ, c = intModCongAddMul k := by
  obtain ⟨k₀, hk₀⟩ := addMulLanguage_congruence_eq_idealDivCong c
  have heq : c = intModCongAddMul k₀.natAbs := by ext x y; rw [hk₀, idealDivCong_rel,
    intModCongAddMul_rel, Int.modEq_iff_dvd, Int.natAbs_dvd, ← neg_sub, dvd_neg]
  refine ⟨k₀.natAbs, heq, fun k₂ hk₂ ↦ Nat.dvd_antisymm ?_ ?_⟩ <;>
  · have h := fun x y ↦ show intModCongAddMul k₂ x y ↔ intModCongAddMul k₀.natAbs x y from
      (hk₂ ▸ heq ▸ Iff.rfl)
    simp only [intModCongAddMul_rel] at h; exact Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp
      (by first | exact (h k₂ 0).mp Int.modulus_modEq_zero
                | exact (h k₀.natAbs 0).mpr Int.modulus_modEq_zero))
theorem addLanguage_congruence_int_eq_intModCong (c : addLanguage.Congruence ℤ) :
    ∃! k : ℕ, c = intModCong k :=
  let ⟨k, hk, hu⟩ := addMulLanguage_congruence_int_eq_intModCong (congruenceIntAddEquivAddMul c)
  ⟨k, congruenceIntAddEquivAddMul.injective hk, fun k₂ hk₂ ↦ hu k₂ (by rw [hk₂]; rfl)⟩
theorem addGroupLanguage_congruence_int_eq_intModCong (c : addGroupLanguage.Congruence ℤ) :
    ∃! k : ℕ, c = intModCongAddGroup k :=
  let ⟨k, hk, hu⟩ := addLanguage_congruence_int_eq_intModCong
    (congruenceIntAddEquivAddGroup.symm c)
  ⟨k, congruenceIntAddEquivAddGroup.toEquiv.symm_apply_eq.mp hk,
    fun _ h ↦ hu _ (by rw [h]; ext; rfl)⟩
private theorem int_cong_iff {L : Language.{0, 0}} [L.Structure ℤ]
    (e : addLanguage.Congruence ℤ ≃o L.Congruence ℤ) (he : ∀ c (x y : ℤ), e c x y ↔ c x y)
    (f : ℤ → ℤ) (X : Set ℤ) : (IsUnaryCongPreserving L f ↔ IsUnaryCongPreserving addLanguage f) ∧
      (IsRecognizable L X ↔ IsRecognizable addLanguage X) := by
  have hes (c : L.Congruence ℤ) (x y : ℤ) : e.symm c x y ↔ c x y := by
    simpa using (he (e.symm c) x y).symm
  simp only [isUnaryCongPreserving_iff, isRecognizable_iff_exists_finiteIndex_saturated,
    isRelSaturated_iff, hasFiniteIndex_iff]
  refine ⟨⟨fun h c _ _ hxy ↦ (he c _ _).mp (h (e c) ((he c _ _).mpr hxy)),
      fun h c _ _ hxy ↦ (hes c _ _).mp (h (e.symm c) ((hes c _ _).mpr hxy))⟩, ⟨?_, ?_⟩⟩
  · exact fun ⟨c, _, hs⟩ ↦ ⟨e.symm c, Finite.of_equiv c.Quotient (Quotient.congr (Equiv.refl ℤ)
      fun _ _ ↦ (hes c _ _).symm), fun _ _ hx hxy ↦ hs hx ((hes c _ _).mp hxy)⟩
  · exact fun ⟨c, _, hs⟩ ↦ ⟨e c, Finite.of_equiv c.Quotient (Quotient.congr (Equiv.refl ℤ)
      fun _ _ ↦ (he c _ _).symm), fun _ _ hx hxy ↦ hs hx ((he c _ _).mp hxy)⟩
theorem isUnaryCongPreserving_addMulLanguage_int_iff_add (f : ℤ → ℤ) : IsUnaryCongPreserving
    addMulLanguage f ↔ IsUnaryCongPreserving addLanguage f :=
  (int_cong_iff congruenceIntAddEquivAddMul (fun _ _ _ ↦ Iff.rfl) f ∅).1
theorem isUnaryCongPreserving_addGroupLanguage_int_iff_add (f : ℤ → ℤ) : IsUnaryCongPreserving
    addGroupLanguage f ↔ IsUnaryCongPreserving addLanguage f :=
  (int_cong_iff congruenceIntAddEquivAddGroup (fun _ _ _ ↦ Iff.rfl) f ∅).1
theorem isUnaryCongPreserving_addMulLanguage_int_iff (f : ℤ → ℤ) : IsUnaryCongPreserving
    addMulLanguage f ↔ ∀ x y : ℤ, (x - y) ∣ (f x - f y) :=
  isUnaryCongPreserving_addMulLanguage_of_pir f
theorem isUnaryCongPreserving_addLanguage_int_iff (f : ℤ → ℤ) : IsUnaryCongPreserving
    addLanguage f ↔ ∀ x y : ℤ, (x - y) ∣ (f x - f y) :=
  (isUnaryCongPreserving_addMulLanguage_int_iff_add f).symm.trans
    (isUnaryCongPreserving_addMulLanguage_of_pir f)
theorem isUnaryCongPreserving_addGroupLanguage_int_iff (f : ℤ → ℤ) : IsUnaryCongPreserving
    addGroupLanguage f ↔ ∀ x y : ℤ, (x - y) ∣ (f x - f y) :=
  (isUnaryCongPreserving_addGroupLanguage_int_iff_add f).trans
    (isUnaryCongPreserving_addLanguage_int_iff f)
theorem isCongPreserving_addMulLanguage_int_iff {p : ℕ} (f : (Fin p → ℤ) → ℤ) :
    IsCongPreserving addMulLanguage f ↔ IsCongPreserving addLanguage f := by simp only
  [isCongPreserving_iff_forall_isUnaryCongPreserving_freeze1,
   isUnaryCongPreserving_addMulLanguage_int_iff_add]
theorem isRecognizable_addMulLanguage_int_iff (X : Set ℤ) : IsRecognizable addMulLanguage X ↔
    IsRecognizable addLanguage X :=
  (int_cong_iff congruenceIntAddEquivAddMul (fun _ _ _ ↦ Iff.rfl) id X).2
theorem isRecognizable_addGroupLanguage_int_iff (X : Set ℤ) : IsRecognizable addGroupLanguage X ↔
    IsRecognizable addLanguage X :=
  (int_cong_iff congruenceIntAddEquivAddGroup (fun _ _ _ ↦ Iff.rfl) id X).2
/-- Doubling `x ↦ 2 * x` separates `addLanguage`-homs on `ℤ` from `addMulLanguage`-homs. -/
def twoMulIntAddHom : ℤ →[addLanguage] ℤ :=
  ⟨(2 * ·), fun f _ ↦ by cases f; simp [mul_add], (·.elim)⟩
@[simp, grind =] theorem twoMulIntAddHom_apply (x : ℤ) : twoMulIntAddHom x = 2 * x := by rfl
theorem not_exists_addMulLanguage_hom_twoMul : ¬ ∃ φ : ℤ →[addMulLanguage] ℤ, ∀ x : ℤ,
    φ x = 2 * x := fun ⟨φ, hφ⟩ ↦ by have := φ.map_fun AddMulFunc.mul ![1, 1]; simp [hφ] at this
/-- `sqIntMulHom`, `absEqMulCong`, `powTwoSignedSet` separate `mulLanguage` from `addLanguage`. -/
def sqIntMulHom : ℤ →[mulLanguage] ℤ := ⟨(· ^ 2), fun f _ ↦ by cases f; simp [mul_pow], (·.elim)⟩
@[simp, grind =] theorem sqIntMulHom_apply (x : ℤ) : sqIntMulHom x = x ^ 2 := by rfl
theorem not_exists_addLanguage_hom_sq : ¬ ∃ φ : ℤ →[addLanguage] ℤ, ∀ x : ℤ, φ x = x ^ 2 :=
  fun ⟨φ, hφ⟩ ↦ by have := φ.map_fun AddOpFunc.add ![1, 1]; simp [hφ] at this
/-- Absolute-value congruence `|x| = |y|` on `ℤ` in `mulLanguage`. -/
def absEqMulCong : mulLanguage.Congruence ℤ := congruenceOfEquivStable (r := fun x y : ℤ ↦
    |x| = |y|) ⟨fun _ ↦ rfl, (·.symm), (·.trans ·)⟩
  (isAlgStable_iff.mpr fun f _ _ h ↦ by cases f; simp [abs_mul, h 0, h 1])
@[simp, grind =] theorem absEqMulCong_rel (x y : ℤ) : absEqMulCong x y ↔ |x| = |y| := by
  rw [absEqMulCong, congruenceOfEquivStable_rel]
theorem not_exists_addLanguage_congruence_absEq : ¬ ∃ c : addLanguage.Congruence ℤ,
    ∀ x y : ℤ, c x y ↔ absEqMulCong x y := fun ⟨c, hc⟩ ↦ by
  have := (hc (1 + 1) (-1 + 1)).mp (c.fun_equiv AddOpFunc.add (x := ![1, 1]) (y := ![-1, 1])
    (Fin.forall_fin_two.mpr ⟨(hc 1 (-1)).mpr (by simp), c.refl 1⟩)); simp at this
/-- Signed powers of two `{ ± 2^n | n : ℕ }` in `ℤ`, recognizable in `mulLanguage` only. -/
def powTwoSignedSet : Set ℤ := { x : ℤ | ∃ n : ℕ, x = (2 : ℤ) ^ n ∨ x = -((2 : ℤ) ^ n) }
theorem powTwoSignedSet_def :
    powTwoSignedSet = { x : ℤ | ∃ n : ℕ, x = (2 : ℤ) ^ n ∨ x = -((2 : ℤ) ^ n) } := by rfl
@[simp, grind =] theorem mem_powTwoSignedSet (x : ℤ) :
    x ∈ powTwoSignedSet ↔ ∃ n : ℕ, x = (2 : ℤ) ^ n ∨ x = -((2 : ℤ) ^ n) := by rfl
theorem isRecognizable_mulLanguage_powTwoSignedSet :
    IsRecognizable mulLanguage powTwoSignedSet := by
  classical
  have hnat {x : ℤ} : x ∈ powTwoSignedSet ↔ ∃ n : ℕ, x.natAbs = 2 ^ n := ⟨fun ⟨n, h⟩ ↦
    ⟨n, by rcases h with rfl | rfl <;> simp⟩, fun ⟨n, h⟩ ↦ ⟨n, by rcases Int.natAbs_eq x with
      hx | hx <;> [left; right] <;> (rw [hx, h]; push_cast; rfl)⟩⟩
  have hpow {a b : ℕ} : (∃ k : ℕ, a * b = 2 ^ k) ↔ (∃ i, a = 2 ^ i) ∧ (∃ j, b = 2 ^ j) :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨((Nat.dvd_prime_pow Nat.prime_two).mp ⟨b, hk.symm⟩).imp fun _ h ↦ h.2,
      ((Nat.dvd_prime_pow Nat.prime_two).mp ⟨a, hk.symm.trans (mul_comm a b)⟩).imp fun _ h ↦ h.2⟩,
     fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨i + j, by rw [hi, hj]; ring⟩⟩
  let _ : mulLanguage.Structure Bool := ⟨fun f p ↦ by cases f; exact p 0 && p 1, (·.elim)⟩
  exact isRecognizable_of_hom (⟨fun x ↦ decide (x ∈ powTwoSignedSet), fun f p ↦ by
    cases f; change decide (p 0 * p 1 ∈ _) = (decide (p 0 ∈ _) && decide (p 1 ∈ _))
    simp only [hnat, Int.natAbs_mul, hpow, Bool.decide_and], (·.elim)⟩ : ℤ →[mulLanguage] Bool)
    (T := {true}) (Set.ext fun x ↦ decide_eq_true_iff.symm)
theorem hasFiniteIndex_intModCong {k : ℕ} (hk : 0 < k) :
    HasFiniteIndex addLanguage (intModCong k) := by
  have : NeZero k := ⟨hk.ne'⟩; rw [hasFiniteIndex_iff]
  let φ : ℤ →[addLanguage] ZMod k := ⟨(·), fun f _ ↦ by cases f; simp, (·.elim)⟩
  exact (show Congruence.ker φ = intModCong k from Congruence.ext fun x y ↦
    (Congruence.ker_rel (φ := φ)).trans ((ZMod.intCast_eq_intCast_iff x y k).trans
      (intModCong_rel k x y).symm)) ▸ Finite.of_injective _ (Congruence.kerLift_injective φ)
theorem not_hasFiniteIndex_intModCong_zero : ¬ HasFiniteIndex addLanguage (intModCong 0) :=
  fun h ↦ by have := @Finite.of_injective ℤ _ (hasFiniteIndex_iff.mp (intModCong_zero ▸ h))
               (Congruence.quotMk ⊥) fun _ _ e ↦ Congruence.bot_rel.mp
                 (Congruence.quotMk_eq_iff.mp e); exact not_finite ℤ
theorem not_isRecognizable_addLanguage_powTwoSignedSet :
    ¬ IsRecognizable addLanguage powTwoSignedSet := fun hrec ↦ by
  obtain ⟨c, hfin, hsat⟩ := isRecognizable_iff_exists_finiteIndex_saturated.mp hrec
  obtain ⟨k, rfl, _⟩ := addLanguage_congruence_int_eq_intModCong c
  have : 0 < k := Nat.pos_of_ne_zero fun h ↦ not_hasFiniteIndex_intModCong_zero (h ▸ hfin)
  obtain ⟨n, hn | hn⟩ := (mem_powTwoSignedSet _).mp (isRelSaturated_iff.mp hsat ⟨0, by norm_num⟩
    ((intModCong_rel k 1 (1 + 2 * k)).mpr (Int.modEq_iff_dvd.mpr ⟨2, by ring⟩)))
  · rcases n with _ | n <;> [simp at hn; rw [pow_succ'] at hn] <;> omega
  · have : (2 : ℤ) ^ n ≥ 1 := one_le_pow₀ (by norm_num); omega
/-! ### Recognizability & residual finiteness -/
private abbrev coset (k : ℕ+) (G : Set ℤ) : Set ℤ := { x | ∃ g ∈ G, ∃ m : ℤ, x = g + k * m }
private theorem mod_decompose {k : ℕ+} (x : ℤ) : x % (k : ℤ) ∈ Set.Ico 0 (k : ℤ) ∧
    x = x % (k : ℤ) + (k : ℤ) * (x / (k : ℤ)) := have hk : (0 : ℤ) < k := by exact_mod_cast k.pos
  ⟨⟨Int.emod_nonneg x hk.ne', Int.emod_lt_of_pos x hk⟩, (Int.emod_add_mul_ediv x k).symm⟩
private theorem zmod_hom_rec (k : ℕ+) (F : Set ℤ) : IsRecognizable addLanguage (coset k F) := by
  have : NeZero k.1 := ⟨k.pos.ne'⟩; refine isRecognizable_of_hom
    (⟨(·), fun f _ ↦ by cases f; simp, (·.elim)⟩ : ℤ →[addLanguage] ZMod k.1)
    (T := ((↑) : ℤ → ZMod k.1) '' F) (Set.ext fun x ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_image, coset, Set.mem_ofPred_eq]
  refine ⟨fun ⟨f, hf, m, hm⟩ ↦ ⟨f, hf, (ZMod.intCast_eq_intCast_iff f x k.1).mpr
    (Int.modEq_iff_dvd.mpr ⟨m, by rw [hm, add_sub_cancel_left]; rfl⟩)⟩, fun ⟨f, hf, hfeq⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff f x k.1).mp hfeq)
  exact ⟨f, hf, m, by change x - f = (k : ℤ) * m at hm; linarith⟩
/-- Three-way characterization of recognizable subsets of `ℤ`. -/
theorem isRecognizable_int_tfae (X : Set ℤ) : List.TFAE
    [IsRecognizable addLanguage X, IsRecognizable addMulLanguage X,
     ∃ (k : ℕ+) (F : Set ℤ), F ⊆ Set.Ico 0 (k : ℤ) ∧
       X = { x : ℤ | ∃ f ∈ F, ∃ m : ℤ, x = f + (k : ℤ) * m }] := by
  tfae_have 1 ↔ 2 := (isRecognizable_addMulLanguage_int_iff X).symm
  tfae_have 1 → 3 := fun hrec ↦ by
    obtain ⟨c, hfin, hsat⟩ := isRecognizable_iff_exists_finiteIndex_saturated.mp hrec
    obtain ⟨k₀, rfl, _⟩ := addLanguage_congruence_int_eq_intModCong c
    let k : ℕ+ := ⟨k₀, Nat.pos_of_ne_zero fun h ↦ not_hasFiniteIndex_intModCong_zero (h ▸ hfin)⟩
    exact ⟨k, X ∩ Set.Ico 0 (k : ℤ), Set.inter_subset_right, Set.ext fun x ↦ ⟨fun hx ↦
      ⟨x % k, ⟨isRelSaturated_iff.mp hsat hx ((intModCong_rel k₀ x (x % k)).mpr
        (Int.mod_modEq x k).symm), (mod_decompose (k := k) x).1⟩, x / k, (mod_decompose x).2⟩,
      fun ⟨f, ⟨hfX, _⟩, m, heq⟩ ↦ heq ▸ isRelSaturated_iff.mp hsat hfX
        ((intModCong_rel k f (f + k * m)).mpr (Int.modEq_iff_dvd.mpr ⟨m, by ring⟩))⟩⟩
  tfae_have 3 → 1 := fun ⟨k, F, _, hX⟩ ↦ hX ▸ zmod_hom_rec k F; tfae_finish
theorem isRecognizable_addLanguage_int_iff (X : Set ℤ) : IsRecognizable addLanguage X ↔
    ∃ (k : ℕ+) (F : Set ℤ), F ⊆ Set.Ico 0 (k : ℤ) ∧
      X = { x : ℤ | ∃ f ∈ F, ∃ m : ℤ, x = f + (k : ℤ) * m } := (isRecognizable_int_tfae X).out 1 3
theorem isRecognizable_addLanguage_int_finite_iff {X : Set ℤ} (hX : X.Finite) :
    IsRecognizable addLanguage X ↔ X = ∅ := ⟨fun hrec ↦ Set.eq_empty_iff_forall_notMem.mpr
  fun _ hx ↦ by
    obtain ⟨k, F, _, hXL⟩ := (isRecognizable_addLanguage_int_iff _).mp hrec
    obtain ⟨f, hf, _, rfl⟩ := hXL ▸ hx; have := hX.to_subtype
    have := Finite.of_injective (fun m : ℤ ↦ (⟨f + k * m, hXL ▸ ⟨f, hf, m, rfl⟩⟩ : X))
      fun _ _ h ↦ mul_left_cancel₀ (by exact_mod_cast k.pos.ne')
        (add_left_cancel (congrArg Subtype.val h))
    exact not_finite ℤ,
  fun h ↦ h ▸ (isRecognizable_addLanguage_int_iff ∅).mpr ⟨1, ∅, Set.empty_subset _, by ext; simp⟩⟩
/-- Residual finiteness of `⟨ℤ; +⟩`, `⟨ℤ; +, ×⟩`, and `⟨ℤ; +, -, 0⟩`. -/
theorem isCResiduallyFinite_addLanguage_int : IsCResiduallyFinite addLanguage ℤ := by
  rw [isCResiduallyFinite_iff]; intro c
  obtain ⟨k, rfl, _⟩ := addLanguage_congruence_int_eq_intModCong c
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isCResiduallyFiniteCong_iff_forall_not_rel]; intro x y hne
    rw [intModCong_zero, Congruence.bot_rel] at hne
    refine ⟨intModCong ((x - y).natAbs + 1), intModCong_zero ▸ bot_le,
      hasFiniteIndex_intModCong (Nat.succ_pos _), fun hdiv ↦ ?_⟩
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) (Int.ofNat_dvd.mp
      (Int.dvd_natAbs.mpr (Int.modEq_iff_dvd.mp ((intModCong_rel _ _ _).mp hdiv))))
    rw [← Int.natAbs_neg, neg_sub] at this; omega
  · exact (isCResiduallyFiniteCong_iff _).mpr ⟨{intModCong k}, fun _ hd ↦
      (Set.mem_singleton_iff.mp hd) ▸ hasFiniteIndex_intModCong hk, sInf_singleton.symm⟩
private theorem isCResiduallyFinite_int_of_equiv {L : Language.{0, 0}} [L.Structure ℤ]
    (e : addLanguage.Congruence ℤ ≃o L.Congruence ℤ)
    (he : ∀ c (x y : ℤ), e c x y ↔ c x y) : IsCResiduallyFinite L ℤ := by
  rw [isCResiduallyFinite_iff]; intro c; rw [isCResiduallyFiniteCong_iff_forall_not_rel]
  intro x y hxy; have hes (q : L.Congruence ℤ) a b : e.symm q a b ↔ q a b := by
    simpa using (he (e.symm q) a b).symm
  obtain ⟨d, hcd, hfin, hdxy⟩ := (isCResiduallyFiniteCong_iff_forall_not_rel addLanguage).mp
    ((isCResiduallyFinite_iff addLanguage ℤ).mp isCResiduallyFinite_addLanguage_int (e.symm c))
    x y (mt (hes c x y).mp hxy)
  refine ⟨e d, e.symm_apply_le.mp hcd, ?_, mt (he d x y).mp hdxy⟩; rw [hasFiniteIndex_iff] at *
  exact Finite.of_equiv d.Quotient (Quotient.congr (Equiv.refl ℤ) fun _ _ ↦ (he d _ _).symm)
theorem isCResiduallyFinite_addMulLanguage_int : IsCResiduallyFinite addMulLanguage ℤ :=
  isCResiduallyFinite_int_of_equiv congruenceIntAddEquivAddMul (fun _ _ _ ↦ Iff.rfl)
theorem isCResiduallyFinite_addGroupLanguage_int : IsCResiduallyFinite addGroupLanguage ℤ :=
  isCResiduallyFinite_int_of_equiv congruenceIntAddEquivAddGroup (fun _ _ _ ↦ Iff.rfl)
theorem isSPResiduallyFinite_addGroupLanguage_int : IsSPResiduallyFinite addGroupLanguage ℤ :=
  (hasMalcevTerm_addGroupLanguage ℤ).isCResiduallyFinite_iff_isSPResiduallyFinite.mp
    isCResiduallyFinite_addGroupLanguage_int
theorem isSPResiduallyFinite_addMulLanguage_int : IsSPResiduallyFinite addMulLanguage ℤ := by
  rw [isSPResiduallyFinite_iff]; intro r hr
  obtain ⟨c, hc⟩ := isStablePreorder_addMulLanguage_iff_exists_congruence.mp hr
  obtain ⟨I, hIfin, hI⟩ := (isSPResiduallyFinitePreorder_iff addMulLanguage).mp
    ((isCResiduallyFiniteCong_iff_isSPResiduallyFinitePreorder c).mp
      ((isCResiduallyFinite_iff addMulLanguage ℤ).mp isCResiduallyFinite_addMulLanguage_int c))
  exact (isSPResiduallyFinitePreorder_iff addMulLanguage).mpr
    ⟨I, hIfin, fun x y ↦ (hc x y).trans (hI x y)⟩
/-! ### Preimage lattices in $\mathbb{Z}$ -/
private theorem freeze1_mem {L : Language.{0, 0}} [L.Structure ℤ] {n : ℕ} (f : L.Functions n)
    (i : Fin n) (c : Fin n → ℤ) (γ : ℤ → ℤ)
    (h : ∀ x, Structure.funMap f (Function.update c i x) = γ x) : γ ∈ algFreezeClosure L ℤ :=
  (show γ = freeze1 (Structure.funMap f (M := ℤ)) i c from
    funext fun x ↦ by rw [freeze1_apply, h x]) ▸ freeze1_funMap_mem_algFreezeClosure f i c
theorem algFreezeClosure_addLanguage_int :
    algFreezeClosure addLanguage ℤ = { γ : ℤ → ℤ | ∃ a : ℤ, γ = fun x ↦ x + a } := by
  ext γ; refine ⟨fun hγ ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ freeze1_mem (L := addLanguage)
    AddOpFunc.add 0 (fun _ ↦ a) _ fun _ ↦ by simp⟩
  rw [mem_algFreezeClosure_iff] at hγ; induction hγ with
  | id => exact ⟨0, by funext x; simp⟩
  | of_mem hg => rcases mem_algFreezeSet_iff.mp hg with ⟨_, f, i, c, rfl⟩; cases f; fin_cases i
                 exacts [⟨c 1, by funext x; simp⟩, ⟨c 0, by funext x; simp [add_comm]⟩]
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨a₁, rfl⟩ := ih₁; obtain ⟨a₂, rfl⟩ := ih₂
    exact ⟨a₂ + a₁, by funext x; simp [add_assoc]⟩
theorem algFreezeClosure_addMulLanguage_int :
    algFreezeClosure addMulLanguage ℤ = { γ : ℤ → ℤ | ∃ a b : ℤ, γ = fun x ↦ a * x + b } := by
  ext γ; simp only [Set.mem_ofPred_eq]; refine ⟨fun hγ ↦ ?_, fun ⟨a, b, ha⟩ ↦ ha ▸
    comp_mem_algFreezeClosure (γ₁ := fun y ↦ y + b) (γ₂ := fun x ↦ a * x)
      (freeze1_mem (L := addMulLanguage) AddMulFunc.add 0 (fun _ ↦ b) _ fun _ ↦ by simp)
      (freeze1_mem (L := addMulLanguage) AddMulFunc.mul 1 (fun _ ↦ a) _ fun _ ↦ by simp)⟩
  rw [mem_algFreezeClosure_iff] at hγ; induction hγ with
  | id => exact ⟨1, 0, by funext x; simp⟩
  | of_mem hg => rcases mem_algFreezeSet_iff.mp hg with ⟨_, f, i, c, rfl⟩; cases f <;> fin_cases i
                 exacts [⟨1, c 1, by funext x; simp⟩, ⟨1, c 0, by funext x; simp [add_comm]⟩,
                   ⟨c 1, 0, by funext x; simp [mul_comm]⟩, ⟨c 0, 0, by funext x; simp⟩]
  | comp _ _ ih₁ ih₂ => obtain ⟨a₁, b₁, rfl⟩ := ih₁; obtain ⟨a₂, b₂, rfl⟩ := ih₂
                        exact ⟨a₁ * a₂, a₁ * b₂ + b₁, by funext x; dsimp; ring⟩
theorem algFreezeClosure_addGroupLanguage_int : algFreezeClosure addGroupLanguage ℤ =
    { γ : ℤ → ℤ | (∃ a : ℤ, γ = fun x ↦ x + a) ∨ (∃ a : ℤ, γ = fun x ↦ -x + a) } := by
  ext γ; simp only [Set.mem_ofPred_eq]; refine ⟨fun hγ ↦ ?_, fun h ↦ by
    have had (a : ℤ) : (fun x : ℤ ↦ x + a) ∈ algFreezeClosure addGroupLanguage ℤ :=
      freeze1_mem (L := addGroupLanguage) AddGroupFunc.add 0 (fun _ ↦ a) _ fun _ ↦ by simp
    rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩; · exact had a
    · exact comp_mem_algFreezeClosure (γ₁ := fun y ↦ y + a) (γ₂ := fun x ↦ -x) (had a)
        (freeze1_mem (L := addGroupLanguage) AddGroupFunc.neg 0 (fun _ ↦ 0) _ fun _ ↦ by simp)⟩
  rw [mem_algFreezeClosure_iff] at hγ; induction hγ with
  | id => exact Or.inl ⟨0, by funext x; simp⟩
  | of_mem hg => rcases mem_algFreezeSet_iff.mp hg with ⟨_, f, i, c, rfl⟩; cases f with
    | zero => exact Fin.elim0 i | neg => rw [Fin.eq_zero i]; exact Or.inr ⟨0, by funext x; simp⟩
    | add => fin_cases i; exacts [Or.inl ⟨c 1, by funext x; simp⟩,
               Or.inl ⟨c 0, by funext x; simp [add_comm]⟩]
  | comp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, rfl⟩ | ⟨a₁, rfl⟩ <;> rcases ih₂ with ⟨a₂, rfl⟩ | ⟨a₂, rfl⟩
    exacts [Or.inl ⟨a₂ + a₁, by funext x; simp [add_assoc]⟩,
      Or.inr ⟨a₂ + a₁, by funext x; simp [add_assoc]⟩,
      Or.inr ⟨-a₂ + a₁, by funext x; dsimp; ring⟩, Or.inl ⟨-a₂ + a₁, by funext x; dsimp; ring⟩]
/-- Minimal positive period `k : ℕ+` of an `addLanguage`-recognizable subset `L : Set ℤ`. -/
def IsMinimalPeriodInt (L : Set ℤ) (k : ℕ+) : Prop := (∃ F ⊆ Set.Ico 0 (k : ℤ), L = coset k F) ∧
  ∀ d : ℕ+, (∃ F ⊆ Set.Ico 0 (d : ℤ), L = coset d F) → k ≤ d
theorem isMinimalPeriodInt_def (L : Set ℤ) (k : ℕ+) : IsMinimalPeriodInt L k =
    ((∃ F ⊆ Set.Ico 0 (k : ℤ), L = { x : ℤ | ∃ f ∈ F, ∃ m : ℤ, x = f + (k : ℤ) * m }) ∧
      ∀ d : ℕ+, (∃ F ⊆ Set.Ico 0 (d : ℤ),
        L = { x : ℤ | ∃ f ∈ F, ∃ m : ℤ, x = f + d * m }) → k ≤ d) := by rfl
@[simp, grind =] theorem isMinimalPeriodInt_iff (L : Set ℤ) (k : ℕ+) : IsMinimalPeriodInt L k ↔
    (∃ F ⊆ Set.Ico 0 (k : ℤ), L = { x : ℤ | ∃ f ∈ F, ∃ m : ℤ, x = f + (k : ℤ) * m }) ∧
      ∀ d : ℕ+, (∃ F ⊆ Set.Ico 0 (d : ℤ),
        L = { x : ℤ | ∃ f ∈ F, ∃ m : ℤ, x = f + d * m }) → k ≤ d := by rfl
theorem exists_isMinimalPeriodInt {L : Set ℤ} (hrec : IsRecognizable addLanguage L) :
    ∃ k : ℕ+, IsMinimalPeriodInt L k := by classical
  have hex : ∃ n : ℕ, ∃ h : 0 < n, ∃ F ⊆ Set.Ico 0 (n : ℤ), L = coset ⟨n, h⟩ F :=
    let ⟨k, F, hF, hL⟩ := (isRecognizable_addLanguage_int_iff L).mp hrec; ⟨k, k.pos, F, hF, hL⟩
  exact ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2,
    fun d hd ↦ Nat.find_min' hex ⟨d.pos, hd⟩⟩
private theorem mem_coset_iff_mod {G : Set ℤ} {k : ℕ+} {x y : ℤ} (h : x ≡ y [ZMOD (k : ℤ)]) :
    x ∈ coset k G ↔ y ∈ coset k G := let ⟨t, _⟩ := Int.modEq_iff_dvd.mp h
  ⟨fun ⟨g, hg, m, _⟩ ↦ ⟨g, hg, m + t, by linarith⟩,
   fun ⟨g, hg, m, _⟩ ↦ ⟨g, hg, m - t, by linarith⟩⟩
private theorem bi_mem (M : BoundedSublattice (Set ℤ)) (s : Finset ℤ) (g : ℤ → Set ℤ)
    (hs : ∀ a ∈ s, g a ∈ M) : (⋂ a ∈ s, g a) ∈ M ∧ (⋃ a ∈ s, g a) ∈ M := by
  classical induction s using Finset.induction with
  | empty => exact ⟨by simpa using M.top_mem, by simpa using M.bot_mem⟩
  | insert a s _ ih =>
    obtain ⟨hi, hu⟩ := ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
    have ha := hs a (Finset.mem_insert_self a s)
    exact ⟨by simpa [Set.biInter_insert] using M.inf_mem ha hi,
      by simpa [Set.biUnion_insert] using M.sup_mem ha hu⟩
private abbrev bsubUniv (P : Set ℤ → Prop) (hb : P ∅)
    (hs : ∀ ⦃a b⦄, P a → P b → P (a ∪ b)) (hi : ∀ ⦃a b⦄, P a → P b → P (a ∩ b)) :
    BoundedSublattice (Set ℤ) :=
  { carrier := { X : Set ℤ | X = Set.univ ∨ P X }, bot_mem' := Or.inr hb, top_mem' := Or.inl rfl
    supClosed' := fun _ hx _ hy ↦ hx.elim (fun h ↦ by subst h; simp) fun ha ↦
      hy.elim (fun h ↦ by subst h; simp) fun hb ↦ Or.inr (hs ha hb)
    infClosed' := fun _ hx _ hy ↦ hx.elim (fun h ↦ by subst h; simpa using hy) fun ha ↦
      hy.elim (fun h ↦ by subst h; simpa using Or.inr ha) fun hb ↦ Or.inr (hi ha hb) }
private theorem coset_lattice_closure {k : ℕ+} {L : Set ℤ}
    (hL : L ∈ { X : Set ℤ | ∃ G ⊆ Set.Ico 0 (k : ℤ), X = coset k G }) :
    (preimageLattice addMulLanguage L : Set (Set ℤ)) ⊆
      { X : Set ℤ | ∃ G ⊆ Set.Ico 0 (k : ℤ), X = coset k G } := by
  let kZ : BoundedSublattice (Set ℤ) :=
    { carrier := { X : Set ℤ | ∃ G ⊆ Set.Ico 0 (k : ℤ), X = coset k G }
      bot_mem' := ⟨∅, Set.empty_subset _, by ext; simp [coset]⟩
      top_mem' := ⟨Set.Ico 0 (k : ℤ), le_rfl, Set.ext fun x ↦ ⟨fun _ ↦
        ⟨x % k, (mod_decompose (k := k) x).1, x / k, (mod_decompose x).2⟩, fun _ ↦ trivial⟩⟩
      supClosed' := fun _ ⟨G₁, h₁, h1⟩ _ ⟨G₂, h₂, h2⟩ ↦ ⟨G₁ ∪ G₂, Set.union_subset h₁ h₂, by
        rw [h1, h2]; ext; simp [coset, or_and_right, exists_or]⟩
      infClosed' := fun _ ⟨G₁, h₁, h1⟩ _ ⟨G₂, h₂, h2⟩ ↦ ⟨G₁ ∩ G₂, Set.inter_subset_left.trans h₁,
        by rw [h1, h2]; ext x; refine ⟨fun ⟨⟨g₁, hg₁, m₁, _⟩, ⟨g₂, hg₂, m₂, _⟩⟩ ↦ ⟨g₁, ⟨hg₁,
             ((by rw [← Int.emod_eq_of_lt (h₁ hg₁).1 (h₁ hg₁).2, ← Int.emod_eq_of_lt
               (h₂ hg₂).1 (h₂ hg₂).2]; exact (Int.modEq_iff_dvd.mpr
                 ⟨m₁ - m₂, by linarith⟩).eq : g₁ = g₂) ▸ hg₂)⟩, m₁, ‹_›⟩,
             fun ⟨g, hg, m, hm⟩ ↦ ⟨⟨g, hg.1, m, hm⟩, ⟨g, hg.2, m, hm⟩⟩⟩⟩ }
  refine preimageLattice_le (M := kZ) hL fun γ hγ ↦ isClosedPreimage_iff.mpr ?_
  obtain ⟨a, b, rfl⟩ := algFreezeClosure_addMulLanguage_int ▸ hγ; rintro _ ⟨G, _, rfl⟩
  exact ⟨{ r ∈ Set.Ico 0 (k : ℤ) | a * r + b ∈ coset k G }, fun _ h ↦ h.1, Set.ext fun x ↦
    ⟨fun hx ↦ ⟨x % k, ⟨(mod_decompose (k := k) x).1, (mem_coset_iff_mod
        (((Int.mod_modEq x k).symm.mul_left a).add_right b)).mp hx⟩, x / k, (mod_decompose x).2⟩,
     fun ⟨_, ⟨_, hr⟩, m, heq⟩ ↦
       heq ▸ (mem_coset_iff_mod (Int.modEq_iff_dvd.mpr ⟨a * m, by ring⟩)).mp hr⟩⟩
private theorem preimageLattice_add_subset_group_mul (L : Set ℤ) :
    (preimageLattice addLanguage L : Set (Set ℤ)) ⊆ preimageLattice addGroupLanguage L ∧
      (preimageLattice addGroupLanguage L : Set (Set ℤ)) ⊆ preimageLattice addMulLanguage L :=
  ⟨preimageLattice_le (self_mem_preimageLattice addGroupLanguage L) fun _ hγ ↦
      let ⟨a, ha⟩ := algFreezeClosure_addLanguage_int ▸ hγ; ha ▸ isClosedPreimage_preimageLattice
        _ _ (algFreezeClosure_addGroupLanguage_int ▸ Or.inl ⟨a, rfl⟩),
   preimageLattice_le (self_mem_preimageLattice addMulLanguage L) fun _ hγ ↦
      isClosedPreimage_preimageLattice _ _ <| algFreezeClosure_addMulLanguage_int ▸ by
        rcases algFreezeClosure_addGroupLanguage_int ▸ hγ with ⟨a, rfl⟩ | ⟨a, rfl⟩
        exacts [⟨1, a, by funext x; simp⟩, ⟨-1, a, by funext x; simp⟩]⟩
/-- Every recognizable `L : Set ℤ` with minimal period `k` has bounded lattice `{ G + kℤ }`. -/
theorem preimageLattice_eq_cosetUnions {L : Set ℤ} {k : ℕ+} (hk : IsMinimalPeriodInt L k) :
    (preimageLattice addLanguage L : Set (Set ℤ)) = { X : Set ℤ | ∃ G ⊆ Set.Ico 0 (k : ℤ),
      X = { x : ℤ | ∃ g ∈ G, ∃ m : ℤ, x = g + (k : ℤ) * m } } := by
  classical obtain ⟨⟨F, hF, hLF⟩, hkmin⟩ := hk; have hFfin := (Set.finite_Ico 0 (k : ℤ)).subset hF
  have hkne : (k : ℤ) ≠ 0 := by exact_mod_cast k.pos.ne'
  have hLmod {x y : ℤ} (h : x ≡ y [ZMOD (k : ℤ)]) : x ∈ L ↔ y ∈ L := hLF ▸ mem_coset_iff_mod h
  refine Set.Subset.antisymm ((preimageLattice_add_subset_group_mul L).1.trans
    ((preimageLattice_add_subset_group_mul L).2.trans (coset_lattice_closure ⟨F, hF, hLF⟩))) ?_
  let S₀ : Set ℤ := ⋂ z ∈ hFfin.toFinset, (fun x : ℤ ↦ x + z) ⁻¹' L
  have hS₀_mem : S₀ ∈ preimageLattice addLanguage L := (bi_mem _ hFfin.toFinset _ fun z _ ↦
    preimage_mem_preimageLattice (algFreezeClosure_addLanguage_int ▸ ⟨z, rfl⟩)
      (self_mem_preimageLattice addLanguage L)).1
  have hS₀_eq : S₀ = { x : ℤ | (k : ℤ) ∣ x } := by
    ext x; simp only [S₀, Set.mem_iInter, hFfin.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun ⟨m, _⟩ z hz ↦ (hLmod (Int.modEq_iff_dvd.mpr ⟨-m, by linarith⟩ :
      x + z ≡ z [ZMOD k])).mpr (hLF ▸ ⟨z, hz, 0, by simp⟩)⟩
    let a : ℤ := x % (k : ℤ); suffices ha0 : a = 0 from Int.dvd_of_emod_eq_zero ha0; by_contra ha
    have hiter (n : ℕ) (y : ℤ) (hy : y ∈ L) : y + (n : ℤ) * a ∈ L := by induction n with
      | zero => simpa using hy
      | succ n ih =>
        obtain ⟨f, hf, m, hm⟩ := hLF ▸ ih; have : y + (n : ℤ) * a + a ∈ L :=
          (hLmod (Int.modEq_iff_dvd.mpr ⟨-m, by rw [hm]; ring⟩)).mpr
            ((hLmod ((Int.mod_modEq x k).symm.add_right f)).mp (hx f hf))
        push_cast; rwa [add_mul, one_mul, ← add_assoc]
    let d : ℕ := Int.gcd (k : ℤ) a; have hdpos : 0 < d := Int.gcd_pos_of_ne_zero_right k ha
    have hd_shift (m y : ℤ) (hy : y ∈ L) : y + (d : ℤ) * m ∈ L := by
      let q : ℕ := ((Int.gcdB (k : ℤ) a * m) % (k : ℤ)).toNat
      have hq : (q : ℤ) = (Int.gcdB (k : ℤ) a * m) % k :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hkne)
      refine (hLmod (((hq ▸ Int.mod_modEq _ k).mul_right a |>.add_left y).trans
        (Int.modEq_iff_dvd.mpr ⟨Int.gcdA (k : ℤ) a * m, ?_⟩))).mp (hiter q y hy)
      dsimp only [d]; rw [Int.gcd_eq_gcd_ab]; ring
    have hle : (k : ℕ) ≤ d := hkmin ⟨d, hdpos⟩ ⟨L ∩ Set.Ico 0 (d : ℤ), Set.inter_subset_right,
      Set.ext fun y ↦ ⟨fun hy ↦ ⟨y % d, ⟨by rw [show y % (d : ℤ) = y + d * (-(y / d)) from by
          have := Int.emod_add_mul_ediv y d; linarith]; exact hd_shift _ y hy,
        (mod_decompose (k := ⟨d, hdpos⟩) y).1⟩, y / d, (mod_decompose (k := ⟨d, hdpos⟩) y).2⟩,
        fun ⟨_, ⟨hfL, _⟩, m, heq⟩ ↦ heq ▸ hd_shift m _ hfL⟩⟩
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr
      (Int.gcd_dvd_right k a))); have ⟨hnon, hlt⟩ := (mod_decompose (k := k) x).1
    have : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hnon
    change x % (k : ℤ) < (k : ℤ) at hlt; omega
  rintro X ⟨G, hG, rfl⟩; have hGfin := (Set.finite_Ico 0 (k : ℤ)).subset hG
  rw [show { x : ℤ | ∃ g ∈ G, ∃ m : ℤ, x = g + (k : ℤ) * m } = ⋃ g ∈ hGfin.toFinset,
      (fun x : ℤ ↦ x + (-g)) ⁻¹' S₀ from by
    rw [hS₀_eq]; ext x; simp only [Set.mem_iUnion, hGfin.mem_toFinset, Set.mem_preimage,
      Set.mem_ofPred_eq, dvd_def]; exact ⟨fun ⟨g, hg, m, _⟩ ↦ ⟨g, hg, m, by linarith⟩,
        fun ⟨g, hg, m, _⟩ ↦ ⟨g, hg, m, by linarith⟩⟩]
  exact (bi_mem _ hGfin.toFinset _ fun g _ ↦
    preimage_mem_preimageLattice (algFreezeClosure_addLanguage_int ▸ ⟨-g, rfl⟩) hS₀_mem).2
private theorem preimageLattice_eq_pair_of_empty_or_univ (L₁ : Language.{0, 0}) [L₁.Structure ℤ]
    {S : Set ℤ} (hS : S = ∅ ∨ S = Set.univ) :
    (preimageLattice L₁ S : Set (Set ℤ)) = {∅, Set.univ} := by
  let P := bsubUniv (fun X ↦ X = ∅) rfl (fun _ _ ha hb ↦ by subst ha hb; simp)
    (fun _ _ ha _ ↦ by subst ha; simp)
  have hsub := preimageLattice_le (L := L₁) (M := P) (hS.elim (Or.inr ·) (Or.inl ·)) fun _ _ ↦
    isClosedPreimage_iff.mpr fun _ hX ↦ by rcases hX with rfl | rfl <;> [left; right] <;> rfl
  exact Set.Subset.antisymm (fun X hX ↦ (hsub hX).elim (Or.inr ·) (Or.inl ·)) fun _ h ↦
    h.elim (· ▸ (preimageLattice L₁ S).bot_mem) (· ▸ (preimageLattice L₁ S).top_mem)
theorem univ_mem_preimageLattice (L : Set ℤ) : Set.univ ∈ preimageLattice addLanguage L :=
  (preimageLattice addLanguage L).top_mem
theorem preimageLattice_empty_eq : (preimageLattice addLanguage (∅ : Set ℤ) : Set (Set ℤ)) =
    {∅, Set.univ} := preimageLattice_eq_pair_of_empty_or_univ addLanguage (Or.inl rfl)
theorem preimageLattice_univ_eq : (preimageLattice addLanguage (Set.univ : Set ℤ) : Set (Set ℤ)) =
    {∅, Set.univ} := preimageLattice_eq_pair_of_empty_or_univ addLanguage (Or.inr rfl)
theorem preimageLattice_empty_ne_singleton :
    (preimageLattice addLanguage (∅ : Set ℤ) : Set (Set ℤ)) ≠ {∅} := fun h ↦ by
  simpa using ((preimageLattice_empty_eq.symm.trans h).subset (Or.inr rfl) :
    Set.univ ∈ ({∅} : Set (Set ℤ)))
theorem preimageLattice_univ_ne_singleton :
    (preimageLattice addLanguage (Set.univ : Set ℤ) : Set (Set ℤ)) ≠ {Set.univ} := fun h ↦
  Set.empty_ne_univ (by simpa using ((preimageLattice_univ_eq.symm.trans h).subset
    (Or.inl rfl) : ∅ ∈ ({Set.univ} : Set (Set ℤ))))
theorem preimageLattice_int_eq_of_isRecognizable {L : Set ℤ}
    (hrec : IsRecognizable addLanguage L) : preimageLattice addLanguage L =
      preimageLattice addGroupLanguage L ∧
        preimageLattice addGroupLanguage L = preimageLattice addMulLanguage L := by
  obtain ⟨k, hk⟩ := exists_isMinimalPeriodInt hrec
  have hadd := preimageLattice_eq_cosetUnions hk
  have hsub := preimageLattice_add_subset_group_mul L
  have htop := coset_lattice_closure (k := k) (L := L) hk.1; rw [← hadd] at htop
  exact ⟨BoundedSublattice.ext fun _ ↦ ⟨(hsub.1 ·), fun h ↦ htop (hsub.2 h)⟩,
    BoundedSublattice.ext fun _ ↦ ⟨(hsub.2 ·), fun h ↦ hsub.1 (htop h)⟩⟩
/-! ### Main theorem, products, and counterexamples (`\label{thm:mainZ1}`+) -/
/-- Full 8-way characterization on `⟨ℤ; +, -, 0⟩`, plus `⟨ℤ; +⟩` and `⟨ℤ; +, ×⟩`. -/
theorem thm_mainZ1_addGroupLanguage_tfae (f : ℤ → ℤ) : List.TFAE
    [IsUnaryStablePreorderPreserving addGroupLanguage f,
     ∀ ⦃r : ℤ → ℤ → Prop⦄ (hr : IsStablePreorder addGroupLanguage r),
       HasFiniteIndexPreorder addGroupLanguage hr → ∀ ⦃x y : ℤ⦄, r x y → r (f x) (f y),
     IsUnaryCongPreserving addGroupLanguage f,
     ∀ (c : addGroupLanguage.Congruence ℤ), HasFiniteIndex addGroupLanguage c →
       ∀ ⦃x y : ℤ⦄, c x y → c (f x) (f y),
     ∀ S, IsRecognizable addGroupLanguage S → f ⁻¹' S ∈ preimageLattice addGroupLanguage S,
     ∀ S, IsRecognizable addGroupLanguage S → f ⁻¹' S ∈ preimageBoolAlg addGroupLanguage S,
     ∀ S : Set ℤ, f ⁻¹' S ∈ preimageCompleteLattice addGroupLanguage S,
     ∀ S : Set ℤ, f ⁻¹' S ∈ preimageCompleteBoolAlg addGroupLanguage S] :=
  tfae_of_isCResiduallyFinite_hasMalcevTerm isCResiduallyFinite_addGroupLanguage_int
    (hasMalcevTerm_addGroupLanguage ℤ) f
theorem thm_mainZ1_addLanguage (f : ℤ → ℤ) : IsUnaryCongPreserving addLanguage f ↔
    ∀ L : Set ℤ, IsRecognizable addLanguage L →
      IsClosedPreimage f (preimageLattice addLanguage L : Set (Set ℤ)) := by
  have hmem : IsUnaryCongPreserving addLanguage f ↔ ∀ L : Set ℤ, IsRecognizable addLanguage L →
      f ⁻¹' L ∈ preimageLattice addLanguage L := by
    have h35 := (thm_mainZ1_addGroupLanguage_tfae f).out 3 5
    rw [← isUnaryCongPreserving_addGroupLanguage_int_iff_add, h35]
    exact ⟨fun h L hr ↦ (preimageLattice_int_eq_of_isRecognizable hr).1 ▸
        h L ((isRecognizable_addGroupLanguage_int_iff L).mpr hr),
      fun h L hr ↦ let h' := (isRecognizable_addGroupLanguage_int_iff L).mp hr
        (preimageLattice_int_eq_of_isRecognizable h').1.symm ▸ h L h'⟩
  rw [hmem]; exact ⟨fun h L hr ↦ isClosedPreimage_iff.mpr fun X hX ↦ preimageLattice_le hX
      (fun _ hγ ↦ isClosedPreimage_preimageLattice addLanguage L hγ)
      (h X (hr.of_mem_preimageLattice hX)),
    fun h L hr ↦ isClosedPreimage_iff.mp (h L hr) (self_mem_preimageLattice _ L)⟩
theorem thm_mainZ1_addMulLanguage (f : ℤ → ℤ) : IsUnaryCongPreserving addMulLanguage f ↔
    ∀ L : Set ℤ, IsRecognizable addMulLanguage L →
      IsClosedPreimage f (preimageLattice addMulLanguage L : Set (Set ℤ)) := by
  rw [isUnaryCongPreserving_addMulLanguage_int_iff_add, thm_mainZ1_addLanguage]
  exact ⟨fun h L hr ↦ let h' := (isRecognizable_addMulLanguage_int_iff L).mp hr
      (preimageLattice_int_eq_of_isRecognizable h').1.trans
        (preimageLattice_int_eq_of_isRecognizable h').2 ▸ h L h',
    fun h L hr ↦ ((preimageLattice_int_eq_of_isRecognizable hr).1.trans
      (preimageLattice_int_eq_of_isRecognizable hr).2).symm ▸
      h L ((isRecognizable_addMulLanguage_int_iff L).mpr hr)⟩
/-- Product congruences on `Fin k → ℤ`. -/
theorem addMulLanguage_congruence_pi_eq_prod {k : ℕ}
    (c : @FirstOrder.Language.Congruence addMulLanguage (Fin k → ℤ) piStructure) :
    ∃ cs : ∀ _ : Fin k, addMulLanguage.Congruence ℤ,
      ∀ x y : Fin k → ℤ, c x y ↔ ∀ i, cs i (x i) (y i) := by
  let S : addMulLanguage.Structure (Fin k → ℤ) := piStructure
  have hpi {n} (f : addMulLanguage.Functions n) (v : Fin n → Fin k → ℤ) (j : Fin k) :
      S.funMap f v j = Structure.funMap f fun m ↦ v m j :=
    @pi_funMap_apply addMulLanguage (Fin k) (fun _ ↦ ℤ) _ n f v j
  let e : Fin k → ℤ → Fin k → ℤ := fun i a j ↦ if j = i then a else 0
  have he {n} (f : addMulLanguage.Functions n) (i : Fin k) (v : Fin n → ℤ) :
      e i (Structure.funMap f v) = S.funMap f fun m ↦ e i (v m) := funext fun j ↦ by
    rw [hpi]; cases f <;> dsimp [e] <;> by_cases hji : j = i <;> simp [hji]
  refine ⟨fun i ↦ ⟨⟨fun a b ↦ c (e i a) (e i b), ⟨fun _ ↦ c.refl _, (c.symm ·), (c.trans · ·)⟩⟩,
    fun f x y h ↦ by change c (e i _) (e i _); rw [he f i x, he f i y]; exact c.fun_equiv' f h⟩,
    fun x y ↦ ⟨fun h i ↦ ?_, fun h ↦ ?_⟩⟩
  · have hm (z : Fin k → ℤ) : S.funMap AddMulFunc.mul ![z, e i 1] = e i (z i) := funext fun j ↦ by
      rw [hpi (AddMulFunc.mul : addMulLanguage.Functions 2)]; dsimp [e]; split_ifs <;> simp_all
    change c (e i (x i)) (e i (y i)); rw [← hm x, ← hm y]
    exact c.fun_equiv' AddMulFunc.mul (Fin.forall_fin_two.mpr ⟨h, c.refl _⟩)
  · have hp (n : ℕ) (hn : n ≤ k) : c (fun j : Fin k ↦ if j.1 < n then x j else 0)
        (fun j : Fin k ↦ if j.1 < n then y j else 0) := by induction n with
      | zero => simpa using c.refl (fun _ ↦ 0)
      | succ n ih =>
        let i : Fin k := ⟨n, hn⟩
        have hs (z : Fin k → ℤ) : (fun j : Fin k ↦ if j.1 < n + 1 then z j else 0) = S.funMap
            AddMulFunc.add ![fun j : Fin k ↦ if j.1 < n then z j else 0, e i (z i)] := funext
          fun j ↦ by rw [hpi (AddMulFunc.add : addMulLanguage.Functions 2)]; dsimp [e]
                     by_cases hji : j = i; · subst hji; simp [i]
                     · have := Fin.ext_iff.ne.mp hji; simp [i] at this
                       simp [hji, show j.1 < n + 1 ↔ j.1 < n by omega]
        rw [hs x, hs y]
        exact c.fun_equiv' AddMulFunc.add (Fin.forall_fin_two.mpr ⟨ih (Nat.le_of_lt hn), h i⟩)
    simpa [Fin.isLt] using hp k le_rfl
private theorem not_exists_prod_of_diagDiff {L : Language.{0, 0}} [S : L.Structure (Fin 2 → ℤ)]
    [L.Structure ℤ] (c : L.Congruence (Fin 2 → ℤ))
    (hc : ∀ x y : Fin 2 → ℤ, c x y ↔ x 0 - x 1 = y 0 - y 1) :
    ¬ ∃ c₀ c₁ : L.Congruence ℤ, ∀ x y : Fin 2 → ℤ, c x y ↔ c₀ (x 0) (y 0) ∧ c₁ (x 1) (y 1) :=
  fun ⟨c₀, c₁, h⟩ ↦ by
    have hbad := (h ![0, 0] ![1, 0]).mpr ⟨((h ![0, 0] ![1, 1]).mp
      ((hc ![0, 0] ![1, 1]).mpr rfl)).1, c₁.refl 0⟩; rw [hc] at hbad; simp at hbad
private theorem diagDiff_add_step {x y : Fin 2 → Fin 2 → ℤ} (h0 : x 0 0 - x 0 1 = y 0 0 - y 0 1)
    (h1 : x 1 0 - x 1 1 = y 1 0 - y 1 1) :
    x 0 0 + x 1 0 - (x 0 1 + x 1 1) = y 0 0 + y 1 0 - (y 0 1 + y 1 1) := by linarith
/-- Non-product diagonal-difference congruence on `Fin 2 → ℤ` in `addLanguage`. -/
def diagDiffAddCong : @FirstOrder.Language.Congruence addLanguage (Fin 2 → ℤ) piStructure :=
  @Congruence.mk addLanguage (Fin 2 → ℤ) piStructure ⟨fun x y ↦ x 0 - x 1 = y 0 - y 1,
    ⟨fun _ ↦ rfl, (·.symm), (·.trans ·)⟩⟩ fun f _ _ h ↦ by
      cases f; exact diagDiff_add_step (h 0) (h 1)
@[simp, grind =] theorem diagDiffAddCong_rel (x y : Fin 2 → ℤ) :
    @DFunLike.coe _ _ _ (@Congruence.instFunLike addLanguage (Fin 2 → ℤ) piStructure)
      diagDiffAddCong x y ↔ x 0 - x 1 = y 0 - y 1 := by rfl
theorem not_exists_prod_diagDiffAddCong : ¬ ∃ c₀ c₁ : addLanguage.Congruence ℤ,
    ∀ x y : Fin 2 → ℤ, diagDiffAddCong x y ↔ c₀ (x 0) (y 0) ∧ c₁ (x 1) (y 1) :=
  not_exists_prod_of_diagDiff (S := piStructure) diagDiffAddCong diagDiffAddCong_rel
/-- Non-product diagonal-difference congruence on `Fin 2 → ℤ` in `addGroupLanguage`. -/
def diagDiffAddGroupCong :
    @FirstOrder.Language.Congruence addGroupLanguage (Fin 2 → ℤ) piStructure :=
  @Congruence.mk addGroupLanguage (Fin 2 → ℤ) piStructure ⟨fun x y ↦ x 0 - x 1 = y 0 - y 1,
    ⟨fun _ ↦ rfl, (·.symm), (·.trans ·)⟩⟩ fun f x y h ↦ by cases f with
    | zero => rfl | add => exact diagDiff_add_step (h 0) (h 1)
    | neg => have h0 : x 0 0 - x 0 1 = y 0 0 - y 0 1 := h 0
             change -x 0 0 - -x 0 1 = -y 0 0 - -y 0 1; linarith
@[simp, grind =] theorem diagDiffAddGroupCong_rel (x y : Fin 2 → ℤ) :
    @DFunLike.coe _ _ _ (@Congruence.instFunLike addGroupLanguage (Fin 2 → ℤ) piStructure)
      diagDiffAddGroupCong x y ↔ x 0 - x 1 = y 0 - y 1 := by rfl
theorem not_exists_prod_diagDiffAddGroupCong : ¬ ∃ c₀ c₁ : addGroupLanguage.Congruence ℤ,
    ∀ x y : Fin 2 → ℤ, diagDiffAddGroupCong x y ↔ c₀ (x 0) (y 0) ∧ c₁ (x 1) (y 1) :=
  not_exists_prod_of_diagDiff (S := piStructure) diagDiffAddGroupCong diagDiffAddGroupCong_rel
theorem hasMalcevTerm_addGroupLanguage_int_pi (k : ℕ) : @HasMalcevTerm addGroupLanguage
    (Fin k → ℤ) piStructure := hasMalcevTerm_addGroupLanguage_piStructure (fun _ : Fin k ↦ ℤ)
/-- Finite-set preimage lattice and `expNonnegId`. -/
theorem preimageLattice_addLanguage_of_nonempty_finite {L : Set ℤ} (hLne : L.Nonempty)
    (hLfin : L.Finite) : (preimageLattice addLanguage L : Set (Set ℤ)) =
      { X : Set ℤ | X.Finite } ∪ {Set.univ} := by
  let F := bsubUniv (fun X ↦ X.Finite) Set.finite_empty (fun _ _ ha hb ↦ ha.union hb)
    fun _ _ ha _ ↦ ha.inter_of_left _
  have hsub := preimageLattice_le (M := F) (Or.inr hLfin) fun _ hγ ↦
    let ⟨a, ha⟩ := algFreezeClosure_addLanguage_int ▸ hγ
    ha ▸ isClosedPreimage_iff.mpr fun _ hX ↦ hX.elim (· ▸ Or.inl rfl)
      fun h ↦ Or.inr (h.preimage (add_left_injective a).injOn)
  refine Set.Subset.antisymm (fun X hX ↦ (hsub hX).elim (Or.inr ·) (Or.inl ·)) ?_
  rintro X (hX | rfl); swap; · exact (preimageLattice addLanguage L).top_mem
  have hneF : hLfin.toFinset.Nonempty := by simpa [Set.Nonempty] using hLne
  let n := hLfin.toFinset.min' hneF; let m := hLfin.toFinset.max' hneF
  have hsing : ({n} : Set ℤ) = L ∩ (fun x : ℤ ↦ x + (m - n)) ⁻¹' L := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by subst h; exact ⟨hLfin.mem_toFinset.mp (Finset.min'_mem _ hneF),
        by simpa using hLfin.mem_toFinset.mp (Finset.max'_mem _ hneF)⟩, fun ⟨h1, h2⟩ ↦ by
      have := Finset.min'_le _ _ (hLfin.mem_toFinset.mpr h1)
      have := Finset.le_max' _ _ (hLfin.mem_toFinset.mpr h2); omega⟩
  have hsing_n : ({n} : Set ℤ) ∈ preimageLattice addLanguage L := hsing ▸ (preimageLattice
    addLanguage L).inf_mem (self_mem_preimageLattice addLanguage L) (preimage_mem_preimageLattice
      (algFreezeClosure_addLanguage_int ▸ ⟨m - n, rfl⟩) (self_mem_preimageLattice addLanguage L))
  rw [show X = ⋃ y ∈ hX.toFinset, ({y} : Set ℤ) from (by ext y; simp [hX.mem_toFinset])]
  exact (bi_mem _ hX.toFinset _ fun y _ ↦ (show (fun x : ℤ ↦ x + (n - y)) ⁻¹' {n} = ({y} :
    Set ℤ) from (by ext x; simp)) ▸ preimage_mem_preimageLattice
      (algFreezeClosure_addLanguage_int ▸ ⟨n - y, rfl⟩) hsing_n).2
/-- Function `2^x` for `x ≥ 0` and `x` for `x < 0`. -/
def expNonnegId (x : ℤ) : ℤ := if 0 ≤ x then (2 : ℤ) ^ x.toNat else x
theorem expNonnegId_def :
    expNonnegId = fun x : ℤ ↦ if 0 ≤ x then (2 : ℤ) ^ x.toNat else x := by rfl
@[simp, grind =] theorem expNonnegId_apply (x : ℤ) :
    expNonnegId x = if 0 ≤ x then (2 : ℤ) ^ x.toNat else x := by rfl
private theorem expNonnegId_preimage_finite {L : Set ℤ} (hL : L.Finite) :
    (expNonnegId ⁻¹' L).Finite := by
  rw [show expNonnegId ⁻¹' L = ⋃ a ∈ L, { x : ℤ | expNonnegId x = a } by ext; simp]
  refine hL.biUnion fun a _ ↦ (Set.finite_Icc (-a.natAbs : ℤ) (a.natAbs : ℤ)).subset fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, expNonnegId_apply] at hx; split_ifs at hx with hx0
  · have : (x.toNat : ℤ) < (2 : ℤ) ^ x.toNat := by exact_mod_cast Nat.lt_two_pow_self
    have := Int.toNat_of_nonneg hx0; have := Int.le_natAbs (a := a); rw [Set.mem_Icc]; omega
  · subst hx; rcases Int.natAbs_eq x with h | h <;> rw [Set.mem_Icc] <;> omega
theorem expNonnegId_isClosedPreimage_preimageLattice {L : Set ℤ} (hL : L.Finite) :
    IsClosedPreimage expNonnegId (preimageLattice addLanguage L : Set (Set ℤ)) := by
  rw [isClosedPreimage_iff]; intro X hX; by_cases hne : L.Nonempty
  · rw [preimageLattice_addLanguage_of_nonempty_finite hne hL] at hX ⊢
    rcases hX with hXf | rfl; exacts [Or.inl (expNonnegId_preimage_finite hXf), Or.inr rfl]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, preimageLattice_empty_eq] at hX ⊢
    rcases hX with rfl | rfl <;> simp
theorem expNonnegId_preimage_mem_preimageLattice {L : Set ℤ} (hL : L.Finite) :
    expNonnegId ⁻¹' L ∈ preimageLattice addLanguage L := isClosedPreimage_iff.mp
  (expNonnegId_isClosedPreimage_preimageLattice hL) (self_mem_preimageLattice addLanguage L)
theorem not_isUnaryCongPreserving_expNonnegId : ¬ IsUnaryCongPreserving addLanguage expNonnegId :=
  fun h ↦ by obtain ⟨_, ht⟩ := (isUnaryCongPreserving_addLanguage_int_iff _).mp h 2 0
             simp only [expNonnegId_apply] at ht; norm_num at ht; omega
/-- Example `\label{ex:contrexRecNonRat}` (1): `(2 - x) ^ 2` on `ℤ` vs `ℕ`. -/
def sqSubTwo (x : ℤ) : ℤ := (2 - x) ^ 2
theorem sqSubTwo_def : sqSubTwo = fun x : ℤ ↦ (2 - x) ^ 2 := by rfl
@[simp, grind =] theorem sqSubTwo_apply (x : ℤ) : sqSubTwo x = (2 - x) ^ 2 := by rfl
theorem sqSubTwo_nonneg (x : ℤ) : 0 ≤ sqSubTwo x := sq_nonneg _
theorem isUnaryCongPreserving_sqSubTwo : IsUnaryCongPreserving addLanguage sqSubTwo :=
  (isUnaryCongPreserving_addLanguage_int_iff _).mpr fun x y ↦ ⟨-(4 - (x + y)), by simp; ring⟩
/-- Restriction of `sqSubTwo` to `ℕ`, failing congruence preservation in `addLanguage`. -/
def sqSubTwoNat (n : ℕ) : ℕ := ((2 : ℤ) - n).natAbs ^ 2
theorem sqSubTwoNat_def : sqSubTwoNat = fun n : ℕ ↦ ((2 : ℤ) - n).natAbs ^ 2 := by rfl
@[simp, grind =] theorem sqSubTwoNat_apply (n : ℕ) : sqSubTwoNat n = ((2 : ℤ) - n).natAbs ^ 2 :=
  by rfl
theorem coe_sqSubTwoNat (n : ℕ) : (sqSubTwoNat n : ℤ) = sqSubTwo n := by
  simp only [sqSubTwoNat_apply, sqSubTwo_apply]; push_cast; rw [sq_abs]
theorem not_isUnaryCongPreserving_sqSubTwoNat : ¬ IsUnaryCongPreserving addLanguage sqSubTwoNat :=
  fun hcp ↦ by
    rcases fryingPanRel_iff.mp (fryingPanCongAdd_rel.mp ((isUnaryCongPreserving_iff.mp hcp)
        (fryingPanCongAdd 2 2) (x := 2) (y := 4) (fryingPanCongAdd_rel.mpr
          (fryingPanRel_iff.mpr (Or.inr ⟨le_rfl, by decide, by decide⟩))))) with
      hf | ⟨_, _, _⟩ <;> norm_num [sqSubTwoNat_apply] at *
/-- Example `\label{ex:contrexRecNonRat}` (2): non-recognizable regular set `6 + 10ℕ`. -/
def sixAddTenMulNat : Set ℤ := { x : ℤ | ∃ n : ℕ, x = 6 + 10 * (n : ℤ) }
theorem sixAddTenMulNat_def :
    sixAddTenMulNat = { x : ℤ | ∃ n : ℕ, x = 6 + 10 * (n : ℤ) } := by rfl
@[simp, grind =] theorem mem_sixAddTenMulNat (x : ℤ) :
    x ∈ sixAddTenMulNat ↔ ∃ n : ℕ, x = 6 + 10 * (n : ℤ) := by rfl
theorem not_isRecognizable_addLanguage_sixAddTenMulNat : ¬ IsRecognizable addLanguage
    sixAddTenMulNat := fun hrec ↦ by
  obtain ⟨k, F, _, hL⟩ := (isRecognizable_addLanguage_int_iff _).mp hrec
  obtain ⟨f, hf, m, _⟩ := (Set.ext_iff.mp hL 6).mp ⟨0, by norm_num⟩
  obtain ⟨_, _⟩ := (Set.ext_iff.mp hL (6 - (k : ℤ))).mpr ⟨f, hf, m - 1, by linarith⟩
  have := k.pos; omega
theorem isUnaryCongPreserving_sq_int : IsUnaryCongPreserving addLanguage (fun x : ℤ ↦ x ^ 2) :=
  (isUnaryCongPreserving_addLanguage_int_iff _).mpr fun x y ↦ ⟨x + y, by ring⟩
theorem sq_preimage_sixAddTenMulNat_not_mem_preimageLattice :
    (fun x : ℤ ↦ x ^ 2) ⁻¹' sixAddTenMulNat ∉ preimageLattice addLanguage sixAddTenMulNat := by
  let B := bsubUniv (fun X ↦ ∃ b : ℤ, ∀ x ∈ X, b ≤ x) ⟨0, fun _ ↦ False.elim⟩ (fun _ _ ⟨b₁, h₁⟩
    ⟨b₂, h₂⟩ ↦ ⟨min b₁ b₂, fun x h ↦ h.elim (fun h ↦ (min_le_left _ _).trans (h₁ x h))
      (fun h ↦ (min_le_right _ _).trans (h₂ x h))⟩) fun _ _ ⟨b₁, h₁⟩ _ ↦ ⟨b₁, fun _ h ↦ h₁ _ h.1⟩
  have hsub := preimageLattice_le (M := B) (Or.inr ⟨6, fun x hx ↦ by
      obtain ⟨_, rfl⟩ := (mem_sixAddTenMulNat x).mp hx; omega⟩)
    fun γ hγ ↦ by obtain ⟨a, rfl⟩ := algFreezeClosure_addLanguage_int ▸ hγ
                  exact isClosedPreimage_iff.mpr fun _ hX ↦ hX.elim (· ▸ Or.inl rfl)
                    fun ⟨b, hb⟩ ↦ Or.inr ⟨b - a, fun x hx ↦ by have := hb (x + a) hx; omega⟩
  intro hmem; rcases hsub hmem with heq | ⟨b, hb⟩
  · have h0 : (0 : ℤ) ∈ (fun x : ℤ ↦ x ^ 2) ⁻¹' sixAddTenMulNat := heq ▸ Set.mem_univ 0
    obtain ⟨n, hn⟩ := (mem_sixAddTenMulNat _).mp h0; norm_num at hn; omega
  · let x : ℤ := -(4 + 10 * (b.natAbs : ℤ)); have hxb := hb x ⟨1 + 8 * b.natAbs +
      10 * b.natAbs ^ 2, by change x ^ 2 = _; dsimp only [x]; push_cast; ring⟩
    rcases Int.natAbs_eq b with _ | _ <;> dsimp only [x] at hxb <;> omega

end Papers.arxiv_2608_22424
