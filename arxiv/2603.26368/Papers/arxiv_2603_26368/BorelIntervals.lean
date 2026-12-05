module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelSetup
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Interval Functors and Quiver $A_n$ Representation Basics

Interval functors in `BorelFunctorCat Fq n` (`arXiv:2603.26368v1`, Section 5.2, lines 705–720)
under standard Lean axioms:
1. `intervalFunctor Fq n i j hij` (`F_{ij}`): explicit interval functors evaluating to `Fq` on
   `M_k` for `i ≤ k ≤ j` and `0` otherwise, with minimal presentation `(predHom, intervalProj)`
   and `projCoverObj_intervalFunctor_eq`.
2. `intervalHom`, `intervalHomEquiv`, `intervalHom_subsingleton_of_not`,
   `intervalHom_comp_eq_of_mem`, `intervalHom_comp_eq_zero_of_not`: explicit Hom-spaces between
   interval functors, scalar-multiplication composition formula, `End(F_{ij}) ≃+* Fq`,
   `Aut(F_{ij}) ≃* Fqˣ`, indecomposability, and pairwise non-isomorphism.
3. `simple_intervalFunctor_diag` and `socleIntervalIso`: simple functors `F_{ii}` and socle
   identification `socle(F_{ij}) = range(F_{ii} ↪ F_{ij}) ≅ F_{ii}`.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 705–720).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe u

/-! ### 1. Interval functors `F_{ij}` and minimal presentations -/

section IntervalFunctors

/-- Underlying additive functor of the interval functor `F_{ij}` (`i ≤ j`). -/
noncomputable def intervalFunctorRaw (Fq : Type u) [Field Fq] (n : ℕ) (i j : Fin n)
    (_hij : i ≤ j) : BorelAddSpan Fq n ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (∀ m : {m : Fin n // i ≤ m ∧ m ≤ j}, Fin (X.mult m.1) → Fq)
  map {X Y} f := AddCommGrpCat.ofHom
    { toFun := fun x l s ↦
        ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin (X.mult k.1),
          borelCoordScalar f k.1 r l.1 s * x k r
      map_zero' := funext fun _ ↦ funext fun _ ↦ by simp
      map_add' := fun x y ↦ funext fun _ ↦ funext fun _ ↦ by
        simp [mul_add, Finset.sum_add_distrib] }
  map_id X := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ funext fun l ↦ funext fun s ↦ by
    change ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin (X.mult k.1),
        borelCoordScalar (𝟙 X) k.1 r l.1 s * x k r = x l s
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single s]
      · rw [borelCoordScalar_id_same, ite_eq_left rfl, one_mul]
      · intro r _ hrs; rw [borelCoordScalar_id_same, ite_eq_right (fun h ↦ hrs h), zero_mul]
      · intro hs; exact absurd (Finset.mem_univ _) hs
    · intro k _ hkl
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [borelCoordScalar_id_of_ne X (fun heq ↦ hkl (Subtype.ext heq)), zero_mul]
    · intro hl; exact absurd (Finset.mem_univ _) hl
  map_comp {X Y Z} f g :=
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ funext fun p ↦ funext fun u ↦ by
      change ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin (X.mult k.1),
          borelCoordScalar (f ≫ g) k.1 r p.1 u * x k r =
        ∑ m : {m : Fin n // i ≤ m ∧ m ≤ j}, ∑ t : Fin (Y.mult m.1),
          borelCoordScalar g m.1 t p.1 u *
            (∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin (X.mult k.1),
              borelCoordScalar f k.1 r m.1 t * x k r)
      have hlhs : ∀ (k : {k : Fin n // i ≤ k ∧ k ≤ j}) (r : Fin (X.mult k.1)),
          borelCoordScalar (f ≫ g) k.1 r p.1 u * x k r =
            ∑ m : {m : Fin n // i ≤ m ∧ m ≤ j}, ∑ t : Fin (Y.mult m.1),
              borelCoordScalar g m.1 t p.1 u * (borelCoordScalar f k.1 r m.1 t * x k r) :=
        fun k r ↦ by
          rw [borelCoordScalar_comp, Finset.sum_mul]
          have hsub : ∑ m : Fin n,
              (∑ t : Fin (Y.mult m),
                borelCoordScalar f k.1 r m t * borelCoordScalar g m t p.1 u) * x k r =
              ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ i ≤ m ∧ m ≤ j),
                (∑ t : Fin (Y.mult m),
                  borelCoordScalar f k.1 r m t * borelCoordScalar g m t p.1 u) * x k r := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            have h0 : ∑ t : Fin (Y.mult m),
                borelCoordScalar f k.1 r m t * borelCoordScalar g m t p.1 u = 0 := by
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              by_cases him : i ≤ m
              · have hjm : j < m := not_le.mp fun hmj ↦ hm ⟨him, hmj⟩
                rw [borelCoordScalar_eq_zero_of_lt f (lt_of_le_of_lt k.2.2 hjm), zero_mul]
              · rw [borelCoordScalar_eq_zero_of_lt g (lt_of_lt_of_le (not_le.mp him) p.2.1),
                  mul_zero]
            rw [h0, zero_mul]
          rw [hsub]
          calc ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ i ≤ m ∧ m ≤ j),
                  (∑ t : Fin (Y.mult m),
                    borelCoordScalar f k.1 r m t * borelCoordScalar g m t p.1 u) * x k r
              = ∑ m : {m : Fin n // i ≤ m ∧ m ≤ j},
                  (∑ t : Fin (Y.mult m.1),
                    borelCoordScalar f k.1 r m.1 t * borelCoordScalar g m.1 t p.1 u) * x k r :=
                Finset.sum_subtype (Finset.univ.filter _) (fun _ ↦ by simp)
                  fun m ↦ (∑ t : Fin (Y.mult m),
                    borelCoordScalar f k.1 r m t * borelCoordScalar g m t p.1 u) * x k r
            _ = _ := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun t _ ↦ by ring
      simp_rw [hlhs, Finset.mul_sum]
      calc ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin (X.mult k.1),
              ∑ m : {m : Fin n // i ≤ m ∧ m ≤ j}, ∑ t : Fin (Y.mult m.1),
                borelCoordScalar g m.1 t p.1 u * (borelCoordScalar f k.1 r m.1 t * x k r)
          = ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ m : {m : Fin n // i ≤ m ∧ m ≤ j},
              ∑ r : Fin (X.mult k.1), ∑ t : Fin (Y.mult m.1),
                borelCoordScalar g m.1 t p.1 u * (borelCoordScalar f k.1 r m.1 t * x k r) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : {m : Fin n // i ≤ m ∧ m ≤ j}, ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j},
              ∑ r : Fin (X.mult k.1), ∑ t : Fin (Y.mult m.1),
                borelCoordScalar g m.1 t p.1 u * (borelCoordScalar f k.1 r m.1 t * x k r) :=
            Finset.sum_comm
        _ = ∑ m : {m : Fin n // i ≤ m ∧ m ≤ j}, ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j},
              ∑ t : Fin (Y.mult m.1), ∑ r : Fin (X.mult k.1),
                borelCoordScalar g m.1 t p.1 u * (borelCoordScalar f k.1 r m.1 t * x k r) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

instance instAdditiveIntervalFunctorRaw (Fq : Type u) [Field Fq] (n : ℕ) (i j : Fin n)
    (hij : i ≤ j) : (intervalFunctorRaw Fq n i j hij).Additive where
  map_add {_ _ f g} := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    funext fun l ↦ funext fun s ↦ by
      have hL : ((intervalFunctorRaw Fq n i j hij).map (f + g)).hom x l s =
          ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin _,
            borelCoordScalar (f + g) k.1 r l.1 s * x k r := rfl
      have hR1 : ((intervalFunctorRaw Fq n i j hij).map f).hom x l s =
          ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin _,
            borelCoordScalar f k.1 r l.1 s * x k r := rfl
      have hR2 : ((intervalFunctorRaw Fq n i j hij).map g).hom x l s =
          ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin _,
            borelCoordScalar g k.1 r l.1 s * x k r := rfl
      change _ = ((intervalFunctorRaw Fq n i j hij).map f).hom x l s +
        ((intervalFunctorRaw Fq n i j hij).map g).hom x l s
      rw [hL, hR1, hR2]
      simp_rw [borelCoordScalar_add, add_mul, Finset.sum_add_distrib]

/-- The interval functor `F_{ij} : BorelFunctorCat Fq n` (`i ≤ j`), assigning `Fq` to `M_k` for
`i ≤ k ≤ j` and `0` otherwise. -/
noncomputable def intervalFunctor (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    (i j : Fin n) (hij : i ≤ j) : BorelFunctorCat Fq n :=
  AddFunctorCat.mkOf (borelColMod Fq n) (intervalFunctorRaw Fq n i j hij) fun _ ↦
    inferInstanceAs (Finite (∀ _m : {m : Fin n // i ≤ m ∧ m ≤ j}, Fin (_ : ℕ) → Fq))

/-- Explicit coordinate-function equivalence for `(intervalFunctor Fq n i j hij).1.obj X`. -/
noncomputable def intervalObjEquiv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) (X : BorelAddSpan Fq n) :
    ((intervalFunctor Fq n i j hij).1.obj X) ≃+
      (∀ m : {m : Fin n // i ≤ m ∧ m ≤ j}, Fin (X.mult m.1) → Fq) :=
  AddEquiv.refl _

@[simp, grind =] theorem intervalFunctor_map_apply {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) {X Y : BorelAddSpan Fq n} (f : X ⟶ Y)
    (x : (intervalFunctor Fq n i j hij).1.obj X)
    (l : {l : Fin n // i ≤ l ∧ l ≤ j}) (s : Fin (Y.mult l.1)) :
    intervalObjEquiv Fq n hij Y ((intervalFunctor Fq n i j hij).1.map f x) l s =
      ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ r : Fin (X.mult k.1),
        borelCoordScalar f k.1 r l.1 s * intervalObjEquiv Fq n hij X x k r := by rfl

@[ext] theorem intervalFunctor_obj_ext {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} {hij : i ≤ j} {X : BorelAddSpan Fq n}
    {x y : (intervalFunctor Fq n i j hij).1.obj X}
    (h : ∀ m s, intervalObjEquiv Fq n hij X x m s = intervalObjEquiv Fq n hij X y m s) :
    x = y :=
  (intervalObjEquiv Fq n hij X).injective (funext fun m ↦ funext fun s ↦ h m s)

/-- Additive isomorphism `F_{ij}(M_k) ≃+ Fq` when `i ≤ k ≤ j`. -/
noncomputable def intervalSingleEquivOfMem (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j k : Fin n} (hij : i ≤ j) (hk : i ≤ k ∧ k ≤ j) :
    ((intervalFunctor Fq n i j hij).1.obj (borelSingle Fq n k)) ≃+ Fq where
  toFun x := intervalObjEquiv Fq n hij _ x ⟨k, hk⟩ ⟨0, by simp⟩
  invFun c := (intervalObjEquiv Fq n hij _).symm fun m r ↦
    if hm : m.1 = k then c
    else Fin.elim0 (by simpa [mult_singleObj_of_ne _ hm] using r)
  left_inv x := intervalFunctor_obj_ext fun m r ↦ by
    by_cases hm : m.1 = k
    · have hm' : m = ⟨k, hk⟩ := Subtype.ext hm
      subst hm'
      have hr : r = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))
      subst hr; simp
    · exact Fin.elim0 (by simpa [mult_singleObj_of_ne _ hm] using r)
  right_inv c := by simp
  map_add' _ _ := rfl

@[simp, grind =] theorem intervalSingleEquivOfMem_apply {Fq : Type u} [Field Fq] [Finite Fq]
    {n : ℕ} {i j k : Fin n} (hij : i ≤ j) (hk : i ≤ k ∧ k ≤ j)
    (x : (intervalFunctor Fq n i j hij).1.obj (borelSingle Fq n k)) :
    intervalSingleEquivOfMem Fq n hij hk x = intervalObjEquiv Fq n hij _ x ⟨k, hk⟩ ⟨0, by simp⟩ :=
  by rfl

@[simp, grind =] theorem intervalSingleEquivOfMem_symm_apply {Fq : Type u} [Field Fq] [Finite Fq]
    {n : ℕ} {i j k : Fin n} (hij : i ≤ j) (hk : i ≤ k ∧ k ≤ j) (c : Fq)
    (m : {m : Fin n // i ≤ m ∧ m ≤ j}) (r : Fin ((borelSingle Fq n k).mult m.1)) :
    intervalObjEquiv Fq n hij _ ((intervalSingleEquivOfMem Fq n hij hk).symm c) m r =
      if hm : m.1 = k then c
      else Fin.elim0 (by simpa [mult_singleObj_of_ne _ hm] using r) := by rfl

/-- When `¬(i ≤ k ∧ k ≤ j)`, `F_{ij}(M_k)` is trivial (`Subsingleton`). -/
theorem intervalFunctor_obj_single_subsingleton (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j k : Fin n} (hij : i ≤ j) (hk : ¬(i ≤ k ∧ k ≤ j)) :
    Subsingleton ((intervalFunctor Fq n i j hij).1.obj (borelSingle Fq n k)) :=
  ⟨fun _ _ ↦ intervalFunctor_obj_ext fun m r ↦
    Fin.elim0 (by
      have hm : m.1 ≠ k := fun h ↦ hk (h ▸ m.2)
      simpa [mult_singleObj_of_ne _ hm] using r)⟩

/-- Action of `F_{ij}` on `borelSingleScaledHom hlk c` when `i ≤ l` and `k ≤ j`: scalar
multiplication by `c` under `intervalSingleEquivOfMem`. -/
theorem intervalFunctor_map_borelSingleScaledHom_of_mem {Fq : Type u} [Field Fq] [Finite Fq]
    {n : ℕ} {i j k l : Fin n} (hij : i ≤ j) (hlk : l ≤ k) (hil : i ≤ l) (hkj : k ≤ j)
    (c a : Fq) :
    intervalSingleEquivOfMem Fq n hij ⟨hil, hlk.trans hkj⟩
      ((intervalFunctor Fq n i j hij).1.map (borelSingleScaledHom Fq n hlk c)
        ((intervalSingleEquivOfMem Fq n hij ⟨hil.trans hlk, hkj⟩).symm a)) = c * a := by
  rw [intervalSingleEquivOfMem_apply, intervalFunctor_map_apply]
  rw [Finset.sum_eq_single ⟨k, ⟨hil.trans hlk, hkj⟩⟩]
  · rw [Finset.sum_eq_single ⟨0, by simp⟩]
    · rw [borelCoordScalar_borelSingleScaledHom, intervalSingleEquivOfMem_symm_apply,
        dite_eq_left rfl]
    · intro r _ hr
      exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))) hr
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    have hmk : m.1 ≠ k := fun h ↦ hm (Subtype.ext h)
    refine Finset.sum_eq_zero fun r _ ↦
      Fin.elim0 (by simpa [mult_singleObj_of_ne _ hmk] using r)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `F_{ij}` on `borelSingleHom hlk`: acts as `id` on `Fq` when `i ≤ l` and `k ≤ j`,
and vanishes when `¬(i ≤ l ∧ k ≤ j)`. -/
theorem intervalFunctor_map_borelSingleHom_of_mem {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l : Fin n} (hij : i ≤ j) (hlk : l ≤ k) (hil : i ≤ l) (hkj : k ≤ j) (a : Fq) :
    intervalSingleEquivOfMem Fq n hij ⟨hil, hlk.trans hkj⟩
      ((intervalFunctor Fq n i j hij).1.map (borelSingleHom Fq n hlk)
        ((intervalSingleEquivOfMem Fq n hij ⟨hil.trans hlk, hkj⟩).symm a)) = a := by
  simpa [borelSingleHom_def] using
    intervalFunctor_map_borelSingleScaledHom_of_mem hij hlk hil hkj (1 : Fq) a

theorem intervalFunctor_map_borelSingleHom_eq_zero_of_not_mem {Fq : Type u} [Field Fq]
    [Finite Fq] {n : ℕ} {i j k l : Fin n} (hij : i ≤ j) (hlk : l ≤ k)
    (hnot : ¬(i ≤ l ∧ k ≤ j)) :
    (intervalFunctor Fq n i j hij).1.map (borelSingleHom Fq n hlk) = 0 := by
  by_cases hil : i ≤ l
  · have hnotk : ¬(i ≤ k ∧ k ≤ j) := fun hk ↦ hnot ⟨hil, hk.2⟩
    have := intervalFunctor_obj_single_subsingleton Fq n hij hnotk
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
    rw [Subsingleton.elim x 0, map_zero]; rfl
  · have hnotl : ¬(i ≤ l ∧ l ≤ j) := fun hl ↦ hil hl.1
    have := intervalFunctor_obj_single_subsingleton Fq n hij hnotl
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
    exact Subsingleton.elim _ _

private lemma intervalFunctor_map_borelSingleHom_val {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l : Fin n} (hij : i ≤ j) (hlk : l ≤ k) (hil : i ≤ l) (hkj : k ≤ j)
    (x : (intervalFunctor Fq n i j hij).1.obj (borelSingle Fq n k)) :
    intervalSingleEquivOfMem Fq n hij ⟨hil, hlk.trans hkj⟩
      ((intervalFunctor Fq n i j hij).1.map (borelSingleHom Fq n hlk) x) =
      intervalSingleEquivOfMem Fq n hij ⟨hil.trans hlk, hkj⟩ x := by
  obtain ⟨a, rfl⟩ := (intervalSingleEquivOfMem Fq n hij ⟨hil.trans hlk, hkj⟩).symm.surjective x
  simpa using intervalFunctor_map_borelSingleHom_of_mem hij hlk hil hkj a

/-- Predecessor object `M_{i-1}` in `BorelAddSpan Fq n` (`zeroObj` when `i = 0`). -/
noncomputable def predObj (Fq : Type u) [Field Fq] (n : ℕ) (i : Fin n) : BorelAddSpan Fq n :=
  if hi : 0 < i.1 then borelSingle Fq n ⟨i.1 - 1, by omega⟩ else zeroObj (borelColMod Fq n)

theorem predObj_of_pos {Fq : Type u} [Field Fq] {n : ℕ} {i : Fin n} (hi : 0 < i.1) :
    predObj Fq n i = borelSingle Fq n ⟨i.1 - 1, by omega⟩ :=
  dite_eq_left hi

theorem predObj_of_not_pos {Fq : Type u} [Field Fq] {n : ℕ} {i : Fin n} (hi : ¬ 0 < i.1) :
    predObj Fq n i = zeroObj (borelColMod Fq n) :=
  dite_eq_right hi

/-- Predecessor morphism `f_{j, i-1} : M_j ⟶ predObj i` (`0` when `i = 0`). -/
noncomputable def predHom (Fq : Type u) [Field Fq] (n : ℕ) (i j : Fin n) (hij : i ≤ j) :
    borelSingle Fq n j ⟶ predObj Fq n i :=
  if hi : 0 < i.1 then
    borelSingleHom Fq n
      (show (⟨i.1 - 1, by omega⟩ : Fin n) ≤ j from
        Nat.le_trans (Nat.sub_le i.1 1) (Fin.le_def.mp hij)) ≫
      eqToHom (predObj_of_pos hi).symm
  else 0

theorem predHom_of_pos {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n} (hij : i ≤ j)
    (hi : 0 < i.1) :
    predHom Fq n i j hij =
      borelSingleHom Fq n
        (show (⟨i.1 - 1, by omega⟩ : Fin n) ≤ j from
          Nat.le_trans (Nat.sub_le i.1 1) (Fin.le_def.mp hij)) ≫
        eqToHom (predObj_of_pos hi).symm :=
  dite_eq_left hi

theorem predHom_of_not_pos {Fq : Type u} [Field Fq] {n : ℕ} {i j : Fin n} (hij : i ≤ j)
    (hi : ¬ 0 < i.1) : predHom Fq n i j hij = 0 :=
  dite_eq_right hi

/-- Canonical generator of `F_{ij}(M_j)` corresponding to `1 : Fq`. -/
noncomputable def intervalGen (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) (i j : Fin n)
    (hij : i ≤ j) : (intervalFunctor Fq n i j hij).1.obj (borelSingle Fq n j) :=
  (intervalSingleEquivOfMem Fq n hij ⟨hij, le_rfl⟩).symm 1

theorem intervalSingleEquivOfMem_intervalGen {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) :
    intervalSingleEquivOfMem Fq n hij ⟨hij, le_rfl⟩ (intervalGen Fq n i j hij) = 1 :=
  (intervalSingleEquivOfMem Fq n hij ⟨hij, le_rfl⟩).apply_symm_apply 1

/-- Projective cover epimorphism `Hom_R(M_j, -) ⟶ F_{ij}` classifying `intervalGen`. -/
noncomputable def intervalProj (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) (i j : Fin n)
    (hij : i ≤ j) :
    homFunctor (borelColMod Fq n) (borelSingle Fq n j) ⟶ intervalFunctor Fq n i j hij :=
  (homFunctorHomEquiv (borelColMod Fq n) (borelSingle Fq n j)
    (intervalFunctor Fq n i j hij)).symm (intervalGen Fq n i j hij)

@[simp] theorem intervalProj_app_apply {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) (N : BorelAddSpan Fq n) (φ : borelSingle Fq n j ⟶ N)
    (k : {k : Fin n // i ≤ k ∧ k ≤ j}) (s : Fin (N.mult k.1)) :
    intervalObjEquiv Fq n hij N ((intervalProj Fq n i j hij).hom.app N φ) k s =
      borelCoordScalar φ j ⟨0, by simp⟩ k.1 s := by
  have happ : (intervalProj Fq n i j hij).hom.app N φ =
      (intervalFunctor Fq n i j hij).1.map φ (intervalGen Fq n i j hij) := by
    dsimp only [intervalProj]; rw [homFunctorHomEquiv_symm_app_apply]
  rw [happ, intervalFunctor_map_apply, Finset.sum_eq_single ⟨j, ⟨hij, le_rfl⟩⟩]
  · rw [Finset.sum_eq_single ⟨0, by simp⟩]
    · simp [intervalGen, intervalSingleEquivOfMem_symm_apply]
    · intro r _ hr; exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))) hr
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    have hmj : m.1 ≠ j := fun h ↦ hm (Subtype.ext h)
    refine Finset.sum_eq_zero fun r _ ↦
      Fin.elim0 (by simpa [mult_singleObj_of_ne _ hmj] using r)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Minimal presentation of `F_{ij}`**: `(predHom Fq n i j hij, intervalProj Fq n i j hij)` is a
minimal presentation of `intervalFunctor Fq n i j hij`. -/
theorem isMinimalPresentation_intervalFunctor (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    (i j : Fin n) (hij : i ≤ j) :
    IsMinimalPresentation (predHom Fq n i j hij) (intervalProj Fq n i j hij) := by
  have hEpi : Epi (intervalProj Fq n i j hij) := by
    rw [AddFunctorCat.epi_iff_surjective_app]; intro N y
    let φ : borelSingle Fq n j ⟶ N :=
      ∑ k : {k : Fin n // i ≤ k ∧ k ≤ j}, ∑ s : Fin (N.mult k.1),
        borelSingleScaledHom Fq n k.2.2 (intervalObjEquiv Fq n hij N y k s) ≫ bιCoord N k.1 s
    refine ⟨φ, intervalFunctor_obj_ext fun l t ↦ ?_⟩
    rw [intervalProj_app_apply]
    have hcomp : bιCoord (borelSingle Fq n j) j ⟨0, by simp⟩ ≫ φ ≫ bπCoord N l.1 t =
        borelSingleScaledHom Fq n l.2.2 (intervalObjEquiv Fq n hij N y l t) := by
      rw [bιCoord_single, Category.id_comp]
      dsimp only [φ]
      rw [Preadditive.sum_comp, Finset.sum_eq_single l]
      · rw [Preadditive.sum_comp, Finset.sum_eq_single t]
        · rw [Category.assoc, bιCoord_bπCoord_same, Category.comp_id]
        · intro s _ hst
          have hne : (⟨l.1, s⟩ : Σ m : Fin n, Fin (N.mult m)) ≠ ⟨l.1, t⟩ :=
            fun h ↦ hst (eq_of_heq (Sigma.mk.inj h).2)
          rw [Category.assoc, bιCoord_bπCoord_of_ne N hne, comp_zero]
        · intro ht; exact absurd (Finset.mem_univ _) ht
      · intro k _ hkl
        rw [Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : (⟨k.1, s⟩ : Σ m : Fin n, Fin (N.mult m)) ≠ ⟨l.1, t⟩ :=
          fun h ↦ hkl (Subtype.ext (congrArg Sigma.fst h))
        rw [Category.assoc, bιCoord_bπCoord_of_ne N hne, comp_zero]
      · intro hl; exact absurd (Finset.mem_univ _) hl
    exact borelCoordScalar_eq_of_comp_eq_borelSingleScaledHom l.2.2 hcomp
  have hPres : IsPresentation (predHom Fq n i j hij) (intervalProj Fq n i j hij) := by
    rw [isPresentation_def]
    refine ⟨hEpi, fun N φ ↦ ⟨fun hφ0 ↦ ?_, ?_⟩⟩
    · have hdecomp : φ = ∑ k : Fin n, ∑ s : Fin (N.mult k),
          (φ ≫ bπCoord N k s) ≫ bιCoord N k s := by
        conv_lhs => rw [← Category.comp_id φ, id_eq_sum_bCoord N]
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun s _ ↦ (Category.assoc _ _ _).symm
      have hvan : ∀ (k : Fin n), i ≤ k → ∀ s : Fin (N.mult k), φ ≫ bπCoord N k s = 0 :=
        fun k hik s ↦ by
          by_cases hkj : k ≤ j
          · have hcs : borelCoordScalar φ j ⟨0, by simp⟩ k s = 0 := by
              rw [← intervalProj_app_apply hij N φ ⟨k, ⟨hik, hkj⟩⟩ s, hφ0]; rfl
            have h1 := bιCoord_comp_bπCoord_eq φ hkj ⟨0, by simp⟩ s
            rw [bιCoord_single, Category.id_comp, hcs, borelSingleScaledHom_zero] at h1
            exact h1
          · exact @Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt (not_le.mp hkj)) _ 0
      by_cases hi : 0 < i.1
      · let i' : Fin n := ⟨i.1 - 1, by omega⟩
        have hi'j : i' ≤ j := Nat.le_trans (Nat.sub_le i.1 1) (Fin.le_def.mp hij)
        let ρ' : borelSingle Fq n i' ⟶ N :=
          ∑ k : {k : Fin n // k ≤ i'}, ∑ s : Fin (N.mult k.1),
            borelSingleScaledHom Fq n k.2 (borelCoordScalar φ j ⟨0, by simp⟩ k.1 s) ≫
              bιCoord N k.1 s
        refine ⟨eqToHom (predObj_of_pos hi) ≫ ρ', ?_⟩
        rw [predHom_of_pos hij hi, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        dsimp only [ρ']
        rw [Preadditive.comp_sum]
        conv_rhs => rw [hdecomp]
        have hsub : ∑ k : Fin n, ∑ s : Fin (N.mult k), (φ ≫ bπCoord N k s) ≫ bιCoord N k s =
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ i'),
              ∑ s : Fin (N.mult k), (φ ≫ bπCoord N k s) ≫ bιCoord N k s := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hik : i ≤ k := Fin.le_def.mpr (by have : ¬ k.1 ≤ i.1 - 1 := hk; omega)
          exact Finset.sum_eq_zero fun s _ ↦ by rw [hvan k hik s, zero_comp]
        rw [hsub]
        calc ∑ k : {k : Fin n // k ≤ i'},
                borelSingleHom Fq n hi'j ≫
                  ∑ s : Fin (N.mult k.1),
                    borelSingleScaledHom Fq n k.2
                      (borelCoordScalar φ j ⟨0, by simp⟩ k.1 s) ≫ bιCoord N k.1 s
            = ∑ k : {k : Fin n // k ≤ i'},
                ∑ s : Fin (N.mult k.1), (φ ≫ bπCoord N k.1 s) ≫ bιCoord N k.1 s := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Preadditive.comp_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hkj : k.1 ≤ j := k.2.trans hi'j
              have h1 := bιCoord_comp_bπCoord_eq φ hkj ⟨0, by simp⟩ s
              rw [bιCoord_single, Category.id_comp] at h1
              rw [h1, ← Category.assoc, borelSingleHom_def, borelSingleScaledHom_comp, one_mul]
          _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ i'),
                ∑ s : Fin (N.mult k), (φ ≫ bπCoord N k s) ≫ bιCoord N k s :=
              (Finset.sum_subtype (Finset.univ.filter _) (fun _ ↦ by simp)
                fun k ↦ ∑ s : Fin (N.mult k), (φ ≫ bπCoord N k s) ≫ bιCoord N k s).symm
      · have hφzero : φ = 0 := by
          rw [hdecomp]
          exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦ by
            rw [hvan k (Fin.le_def.mpr (by omega)) s, zero_comp]
        exact ⟨0, by simp [predHom_of_not_pos hij hi, hφzero]⟩
    · rintro ⟨ρ, rfl⟩
      refine intervalFunctor_obj_ext fun k s ↦ ?_
      rw [intervalProj_app_apply, map_zero]
      change borelCoordScalar (predHom Fq n i j hij ≫ ρ) j ⟨0, by simp⟩ k.1 s = (0 : Fq)
      by_cases hi : 0 < i.1
      · let i' : Fin n := ⟨i.1 - 1, by omega⟩
        have hi'k : i' < k.1 := Fin.lt_def.mpr (by
          have hik : i.1 ≤ k.1.1 := Fin.le_def.mp k.2.1
          change i.1 - 1 < k.1.1
          omega)
        have h0 : eqToHom (predObj_of_pos hi).symm ≫ ρ ≫ bπCoord N k.1 s = 0 :=
          @Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt hi'k) _ 0
        have htot : bιCoord (borelSingle Fq n j) j ⟨0, by simp⟩ ≫
            (predHom Fq n i j hij ≫ ρ) ≫ bπCoord N k.1 s = 0 := by
          rw [predHom_of_pos hij hi, Category.assoc, Category.assoc, h0, comp_zero, comp_zero]
        exact borelCoordScalar_eq_of_comp_eq_zero htot
      · exact borelCoordScalar_eq_of_comp_eq_zero (by simp [predHom_of_not_pos hij hi])
  have hCov : IsProjectiveCover (intervalProj Fq n i j hij) := by
    rw [isProjectiveCover_def]
    refine ⟨hEpi, fun ψ hψ ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (borelSingleHomEquiv Fq n (le_refl j)).surjective ψ
    have happ := congrArg
      (fun η : homFunctor (borelColMod Fq n) (borelSingle Fq n j) ⟶ intervalFunctor Fq n i j hij ↦
        intervalObjEquiv Fq n hij (borelSingle Fq n j)
          (η.hom.app (borelSingle Fq n j) (𝟙 _)) ⟨j, ⟨hij, le_rfl⟩⟩ ⟨0, by simp⟩) hψ
    have happ' :
        intervalObjEquiv Fq n hij (borelSingle Fq n j)
          ((intervalProj Fq n i j hij).hom.app (borelSingle Fq n j)
            (borelSingleHomEquiv Fq n (le_refl j) c ≫ 𝟙 _)) ⟨j, ⟨hij, le_rfl⟩⟩ ⟨0, by simp⟩ =
        intervalObjEquiv Fq n hij (borelSingle Fq n j)
          ((intervalProj Fq n i j hij).hom.app (borelSingle Fq n j) (𝟙 _))
          ⟨j, ⟨hij, le_rfl⟩⟩ ⟨0, by simp⟩ := happ
    rw [Category.comp_id, intervalProj_app_apply, intervalProj_app_apply,
      borelCoordScalar_id_same, ite_eq_left rfl] at happ'
    have hc : c = 1 := by
      simpa [borelSingleHomEquiv_apply, borelCoordScalar_borelSingleScaledHom] using happ'
    subst hc
    rw [borelSingleHomEquiv_apply, ← borelSingleHom_def, borelSingleHom_refl]
    infer_instance
  rw [isMinimalPresentation_def]
  refine ⟨hPres, hCov, fun ψ hψ ↦ ?_⟩
  by_cases hi : 0 < i.1
  · let i' : Fin n := ⟨i.1 - 1, by omega⟩
    have hi'j : i' ≤ j := Nat.le_trans (Nat.sub_le i.1 1) (Fin.le_def.mp hij)
    let eIso : borelSingle Fq n i' ≅ predObj Fq n i := eqToIso (predObj_of_pos hi).symm
    let ψ' : borelSingle Fq n i' ⟶ borelSingle Fq n i' := eIso.hom ≫ ψ ≫ eIso.inv
    obtain ⟨c, hc⟩ := (borelSingleHomEquiv Fq n (le_refl i')).surjective ψ'
    have hcomp : borelSingleHom Fq n hi'j ≫ ψ' = borelSingleHom Fq n hi'j := by
      have h1 : (borelSingleHom Fq n hi'j ≫ eIso.hom) ≫ ψ =
          borelSingleHom Fq n hi'j ≫ eIso.hom := by
        simpa [predHom_of_pos hij hi, eIso] using hψ
      dsimp only [ψ']
      rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, eIso.hom_inv_id,
        Category.comp_id]
    have hc1 : c = 1 := by
      rw [← hc] at hcomp
      rw [borelSingleHomEquiv_apply, borelSingleHom_def, borelSingleScaledHom_comp, one_mul,
        ← borelSingleHomEquiv_apply, ← borelSingleHomEquiv_apply hi'j 1] at hcomp
      exact (borelSingleHomEquiv Fq n hi'j).injective hcomp
    have hψ' : ψ' = 𝟙 _ := by
      rw [← hc, hc1, borelSingleHomEquiv_apply, ← borelSingleHom_def]
      exact borelSingleHom_refl Fq n i'
    have hψid : ψ = 𝟙 _ := by
      calc ψ = eIso.inv ≫ ψ' ≫ eIso.hom := by simp [ψ']
        _ = 𝟙 _ := by rw [hψ', Category.id_comp, eIso.inv_hom_id]
    rw [hψid]; infer_instance
  · have hZ : IsZero (predObj Fq n i) := by
      rw [predObj_of_not_pos hi]; exact isZero_zeroObj (borelColMod Fq n)
    rw [hZ.eq_of_src ψ (𝟙 _)]; infer_instance

/-- The chosen projective cover object `projCoverObj` of `intervalFunctor Fq n i j hij` equals
`borelSingle Fq n j`. -/
theorem projCoverObj_intervalFunctor_eq (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    (i j : Fin n) (hij : i ≤ j) :
    projCoverObj (borelColMod Fq n) (borelColMod_indecomposable Fq n)
      (intervalFunctor Fq n i j hij) = borelSingle Fq n j :=
  (nonempty_iso_iff_eq (borelColMod Fq n) (borelColMod_indecomposable Fq n)
    (borelColMod_nonIso Fq n)).mp <|
    (isProjectiveCover_projCover (borelColMod Fq n) (borelColMod_indecomposable Fq n)
      (intervalFunctor Fq n i j hij)).exists_iso
      ((isMinimalPresentation_def _ _).mp
        (isMinimalPresentation_intervalFunctor Fq n i j hij)).2.1

end IntervalFunctors

/-! ### 2. Hom-spaces, composition, endomorphism rings, and automorphism groups -/

section IntervalHoms

/-- Standard morphism `c : F_{ij} ⟶ F_{kl}` when `i ≤ k ∧ k ≤ j ∧ j ≤ l`, acting as scalar
multiplication by `c` on coordinates `m ∈ [k, j]` and `0` outside `[k, j]`. -/
noncomputable def intervalHom (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (h : i ≤ k ∧ k ≤ j ∧ j ≤ l) (c : Fq) :
    intervalFunctor Fq n i j hij ⟶ intervalFunctor Fq n k l hkl :=
  ObjectProperty.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ (intervalObjEquiv Fq n hkl X).symm fun m s ↦
            if hm : m.1 ≤ j then
              c * intervalObjEquiv Fq n hij X x ⟨m.1, ⟨h.1.trans m.2.1, hm⟩⟩ s
            else 0
          map_zero' := intervalFunctor_obj_ext fun m s ↦ by
            change (if hm : m.1 ≤ j then c * 0 else 0) = (0 : Fq)
            split_ifs <;> simp
          map_add' := fun x y ↦ intervalFunctor_obj_ext fun m s ↦ by
            change (if hm : m.1 ≤ j then
                c * (intervalObjEquiv Fq n hij X x ⟨m.1, _⟩ s +
                  intervalObjEquiv Fq n hij X y ⟨m.1, _⟩ s) else 0) =
              (if hm : m.1 ≤ j then c * intervalObjEquiv Fq n hij X x ⟨m.1, _⟩ s else 0) +
              (if hm : m.1 ≤ j then c * intervalObjEquiv Fq n hij X y ⟨m.1, _⟩ s else 0)
            split_ifs <;> simp [mul_add] }
      naturality := fun X Y f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
        intervalFunctor_obj_ext fun m s ↦ by
          change (if hm : m.1 ≤ j then
              c * ∑ p : {p : Fin n // i ≤ p ∧ p ≤ j}, ∑ r : Fin (X.mult p.1),
                borelCoordScalar f p.1 r m.1 s * intervalObjEquiv Fq n hij X x p r
            else 0) =
            ∑ q : {q : Fin n // k ≤ q ∧ q ≤ l}, ∑ r : Fin (X.mult q.1),
              borelCoordScalar f q.1 r m.1 s *
                (if hq : q.1 ≤ j then
                  c * intervalObjEquiv Fq n hij X x ⟨q.1, ⟨h.1.trans q.2.1, hq⟩⟩ r
                else 0)
          split_ifs with hm
          · rw [Finset.mul_sum]
            have hsub1 : ∑ p : {p : Fin n // i ≤ p ∧ p ≤ j},
                c * ∑ r : Fin (X.mult p.1),
                  borelCoordScalar f p.1 r m.1 s * intervalObjEquiv Fq n hij X x p r =
                ∑ p ∈ Finset.univ.filter (fun p : {p : Fin n // i ≤ p ∧ p ≤ j} ↦ k ≤ p.1),
                  c * ∑ r : Fin (X.mult p.1),
                    borelCoordScalar f p.1 r m.1 s * intervalObjEquiv Fq n hij X x p r := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hpm : p.1 < m.1 := lt_of_lt_of_le (not_le.mp hp) m.2.1
              have h0 : ∑ r : Fin (X.mult p.1),
                  borelCoordScalar f p.1 r m.1 s * intervalObjEquiv Fq n hij X x p r = 0 :=
                Finset.sum_eq_zero fun r _ ↦ by
                  rw [borelCoordScalar_eq_zero_of_lt f hpm, zero_mul]
              rw [h0, mul_zero]
            have hsub2 : ∑ q : {q : Fin n // k ≤ q ∧ q ≤ l}, ∑ r : Fin (X.mult q.1),
                borelCoordScalar f q.1 r m.1 s *
                  (if hq : q.1 ≤ j then
                    c * intervalObjEquiv Fq n hij X x ⟨q.1, ⟨h.1.trans q.2.1, hq⟩⟩ r
                  else 0) =
                ∑ q ∈ Finset.univ.filter (fun q : {q : Fin n // k ≤ q ∧ q ≤ l} ↦ q.1 ≤ j),
                  ∑ r : Fin (X.mult q.1),
                    borelCoordScalar f q.1 r m.1 s *
                      (if hq : q.1 ≤ j then
                        c * intervalObjEquiv Fq n hij X x ⟨q.1, ⟨h.1.trans q.2.1, hq⟩⟩ r
                      else 0) := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_).symm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
              exact Finset.sum_eq_zero fun r _ ↦ by rw [dite_eq_right hq, mul_zero]
            rw [hsub1, hsub2]
            refine Finset.sum_bij
              (fun p hp ↦ ⟨p.1, ⟨(Finset.mem_filter.mp hp).2, p.2.2.trans h.2.2⟩⟩)
              (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2⟩)
              (fun _ _ _ _ heq ↦ Subtype.ext
                (congrArg (Subtype.val : {q : Fin n // k ≤ q ∧ q ≤ l} → Fin n) heq))
              (fun q hq ↦ ⟨⟨q.1, ⟨h.1.trans q.2.1, (Finset.mem_filter.mp hq).2⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2.1⟩, Subtype.ext rfl⟩)
              (fun p _ ↦ ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only
            rw [dite_eq_left p.2.2]
            ring
          · symm
            refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
            split_ifs with hq
            · have hqm : q.1 < m.1 := lt_of_le_of_lt hq (not_le.mp hm)
              rw [borelCoordScalar_eq_zero_of_lt f hqm, zero_mul]
            · rw [mul_zero] }

@[simp, grind =] theorem intervalHom_app_apply {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (h : i ≤ k ∧ k ≤ j ∧ j ≤ l) (c : Fq)
    (X : BorelAddSpan Fq n) (x : (intervalFunctor Fq n i j hij).1.obj X)
    (m : {m : Fin n // k ≤ m ∧ m ≤ l}) (s : Fin (X.mult m.1)) :
    intervalObjEquiv Fq n hkl X ((intervalHom Fq n hij hkl h c).hom.app X x) m s =
      if hm : m.1 ≤ j then c * intervalObjEquiv Fq n hij X x ⟨m.1, ⟨h.1.trans m.2.1, hm⟩⟩ s
      else 0 := by
  dsimp [intervalHom, intervalObjEquiv]
  rfl

@[simp] theorem intervalHom_zero {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (h : i ≤ k ∧ k ≤ j ∧ j ≤ l) :
    intervalHom Fq n hij hkl h 0 = 0 := by
  refine AddFunctorCat.hom_ext_basicGen (AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_)
  refine intervalFunctor_obj_ext fun m s ↦ ?_
  rw [intervalHom_app_apply, AddFunctorCat.hom_zero_app_apply]
  split_ifs <;> simp

@[simp] theorem intervalHom_add {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (h : i ≤ k ∧ k ≤ j ∧ j ≤ l) (c₁ c₂ : Fq) :
    intervalHom Fq n hij hkl h (c₁ + c₂) =
      intervalHom Fq n hij hkl h c₁ + intervalHom Fq n hij hkl h c₂ := by
  refine AddFunctorCat.hom_ext_basicGen (AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_)
  refine intervalFunctor_obj_ext fun m s ↦ ?_
  rw [AddFunctorCat.hom_add_app_apply]
  change (if hm : m.1 ≤ j then (c₁ + c₂) * _ else 0) =
    (if hm : m.1 ≤ j then c₁ * _ else 0) + (if hm : m.1 ≤ j then c₂ * _ else 0)
  split_ifs <;> simp [add_mul]

@[simp] theorem intervalHom_one_self {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) :
    intervalHom Fq n hij hij ⟨le_rfl, hij, le_rfl⟩ 1 = 𝟙 (intervalFunctor Fq n i j hij) := by
  refine AddFunctorCat.hom_ext_basicGen (AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_)
  refine intervalFunctor_obj_ext fun m s ↦ ?_
  rw [intervalHom_app_apply, dite_eq_left m.2.2, one_mul]; rfl

theorem intervalHom_comp_eq_of_mem {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l r s : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (hrs : r ≤ s)
    (h₁ : i ≤ k ∧ k ≤ j ∧ j ≤ l) (h₂ : k ≤ r ∧ r ≤ l ∧ l ≤ s)
    (h₃ : i ≤ r ∧ r ≤ j ∧ j ≤ s) (c₁ c₂ : Fq) :
    intervalHom Fq n hij hkl h₁ c₁ ≫ intervalHom Fq n hkl hrs h₂ c₂ =
      intervalHom Fq n hij hrs h₃ (c₁ * c₂) := by
  refine AddFunctorCat.hom_ext_basicGen (AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_)
  refine intervalFunctor_obj_ext fun m t ↦ ?_
  rw [AddFunctorCat.hom_comp_app_apply, intervalHom_app_apply, intervalHom_app_apply]
  by_cases hml : m.1 ≤ l
  · rw [dite_eq_left hml, intervalHom_app_apply]
    by_cases hmj : m.1 ≤ j
    · rw [dite_eq_left hmj, dite_eq_left hmj]; ring
    · rw [dite_eq_right hmj, dite_eq_right hmj, mul_zero]
  · rw [dite_eq_right hml]
    by_cases hmj : m.1 ≤ j
    · exact absurd (hmj.trans h₁.2.2) hml
    · rw [dite_eq_right hmj]

theorem intervalHom_ext {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l : Fin n} {hij : i ≤ j} {hkl : k ≤ l}
    {η₁ η₂ : intervalFunctor Fq n i j hij ⟶ intervalFunctor Fq n k l hkl}
    (h : η₁.hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij) =
      η₂.hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij)) : η₁ = η₂ := by
  have hp := (isMinimalPresentation_def _ _).mp
    (isMinimalPresentation_intervalFunctor Fq n i j hij)
  have hEpi : Epi (intervalProj Fq n i j hij) := ((isPresentation_def _ _).mp hp.1).1
  rw [← cancel_epi (intervalProj Fq n i j hij)]
  apply (homFunctorHomEquiv (borelColMod Fq n) (borelSingle Fq n j)
    (intervalFunctor Fq n k l hkl)).injective
  rw [homFunctorHomEquiv_apply, homFunctorHomEquiv_apply]
  change η₁.hom.app (borelSingle Fq n j)
      ((intervalProj Fq n i j hij).hom.app (borelSingle Fq n j) (𝟙 (borelSingle Fq n j))) =
    η₂.hom.app (borelSingle Fq n j)
      ((intervalProj Fq n i j hij).hom.app (borelSingle Fq n j) (𝟙 (borelSingle Fq n j)))
  have hid : (intervalProj Fq n i j hij).hom.app (borelSingle Fq n j) (𝟙 (borelSingle Fq n j)) =
      intervalGen Fq n i j hij := by
    rw [← homFunctorHomEquiv_apply]
    exact (homFunctorHomEquiv (borelColMod Fq n) (borelSingle Fq n j)
      (intervalFunctor Fq n i j hij)).apply_symm_apply (intervalGen Fq n i j hij)
  rw [hid, h]

private lemma intervalHom_gen_scalar_eq_zero_of_lt {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l : Fin n} {hij : i ≤ j} {hkl : k ≤ l}
    (η : intervalFunctor Fq n i j hij ⟶ intervalFunctor Fq n k l hkl)
    (hkjl : k ≤ j ∧ j ≤ l) (hki : k < i) :
    intervalSingleEquivOfMem Fq n hkl hkjl
      (η.hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij)) = 0 := by
  have hi : 0 < i.1 := by have : k.1 < i.1 := hki; omega
  let i' : Fin n := ⟨i.1 - 1, by omega⟩
  have hki' : k ≤ i' := Fin.le_def.mpr (by
    have hki1 : k.1 < i.1 := Fin.lt_def.mp hki
    change k.1 ≤ i.1 - 1
    omega)
  have hi'j : i' ≤ j := Nat.le_trans (Nat.sub_le i.1 1) (Fin.le_def.mp hij)
  have hi'l : i' ≤ l := hi'j.trans hkjl.2
  have hnot_mem : ¬ (i ≤ i' ∧ j ≤ j) := fun h ↦ by have : i.1 ≤ i.1 - 1 := h.1; omega
  have hkill : (intervalFunctor Fq n i j hij).1.map (borelSingleHom Fq n hi'j)
      (intervalGen Fq n i j hij) = 0 := by
    rw [intervalFunctor_map_borelSingleHom_eq_zero_of_not_mem hij hi'j hnot_mem]; rfl
  have hnat := congrArg (fun φ ↦ intervalSingleEquivOfMem Fq n hkl ⟨hki', hi'l⟩
      (φ (intervalGen Fq n i j hij))) (η.hom.naturality (borelSingleHom Fq n hi'j))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  change intervalSingleEquivOfMem Fq n hkl ⟨hki', hi'l⟩
      (η.hom.app (borelSingle Fq n i')
        ((intervalFunctor Fq n i j hij).1.map (borelSingleHom Fq n hi'j)
          (intervalGen Fq n i j hij))) =
    intervalSingleEquivOfMem Fq n hkl ⟨hki', hi'l⟩
      ((intervalFunctor Fq n k l hkl).1.map (borelSingleHom Fq n hi'j)
        (η.hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij))) at hnat
  rw [hkill, map_zero, map_zero] at hnat
  have hval := intervalFunctor_map_borelSingleHom_val hkl hi'j hki' hkjl.2
    (η.hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij))
  exact hval.symm.trans hnat.symm

/-- When `¬(i ≤ k ∧ k ≤ j ∧ j ≤ l)`, `Hom(F_{ij}, F_{kl}) = 0` (`Subsingleton`). -/
theorem intervalHom_subsingleton_of_not (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (hnot : ¬(i ≤ k ∧ k ≤ j ∧ j ≤ l)) :
    Subsingleton (intervalFunctor Fq n i j hij ⟶ intervalFunctor Fq n k l hkl) := by
  refine ⟨fun η₁ η₂ ↦ ?_⟩
  suffices hzero : ∀ η : intervalFunctor Fq n i j hij ⟶ intervalFunctor Fq n k l hkl, η = 0 by
    rw [hzero η₁, hzero η₂]
  intro η
  refine intervalHom_ext ?_
  rw [AddFunctorCat.hom_zero_app_apply]
  by_cases hkjl : k ≤ j ∧ j ≤ l
  · have hki : k < i := not_le.mp fun hik ↦ hnot ⟨hik, hkjl.1, hkjl.2⟩
    exact (intervalSingleEquivOfMem Fq n hkl hkjl).injective
      ((intervalHom_gen_scalar_eq_zero_of_lt η hkjl hki).trans (map_zero _).symm)
  · have := intervalFunctor_obj_single_subsingleton Fq n hkl hkjl
    exact Subsingleton.elim _ _

/-- Additive equivalence `Fq ≃+ (F_{ij} ⟶ F_{kl})` when `i ≤ k ∧ k ≤ j ∧ j ≤ l`. -/
noncomputable def intervalHomEquiv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (h : i ≤ k ∧ k ≤ j ∧ j ≤ l) :
    Fq ≃+ (intervalFunctor Fq n i j hij ⟶ intervalFunctor Fq n k l hkl) where
  toFun := intervalHom Fq n hij hkl h
  invFun η :=
    intervalSingleEquivOfMem Fq n hkl ⟨h.2.1, h.2.2⟩
      (η.hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij))
  left_inv c := by
    change intervalSingleEquivOfMem Fq n hkl ⟨h.2.1, h.2.2⟩
      ((intervalHom Fq n hij hkl h c).hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij)) = c
    rw [intervalSingleEquivOfMem_apply, intervalHom_app_apply, dite_eq_left le_rfl,
      ← intervalSingleEquivOfMem_apply hij ⟨hij, le_rfl⟩, intervalSingleEquivOfMem_intervalGen,
      mul_one]
  right_inv η := by
    refine intervalHom_ext ?_
    apply (intervalSingleEquivOfMem Fq n hkl ⟨h.2.1, h.2.2⟩).injective
    rw [intervalSingleEquivOfMem_apply, intervalHom_app_apply, dite_eq_left le_rfl,
      ← intervalSingleEquivOfMem_apply hij ⟨hij, le_rfl⟩, intervalSingleEquivOfMem_intervalGen,
      mul_one]
  map_add' := intervalHom_add hij hkl h

@[simp, grind =] theorem intervalHomEquiv_apply {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (h : i ≤ k ∧ k ≤ j ∧ j ≤ l) (c : Fq) :
    intervalHomEquiv Fq n hij hkl h c = intervalHom Fq n hij hkl h c := by rfl

/-- Composition of `intervalHom` morphisms vanishes whenever `¬(i ≤ r ∧ r ≤ j ∧ j ≤ s)`. -/
theorem intervalHom_comp_eq_zero_of_not {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k l r s : Fin n} (hij : i ≤ j) (hkl : k ≤ l) (hrs : r ≤ s)
    (h₁ : i ≤ k ∧ k ≤ j ∧ j ≤ l) (h₂ : k ≤ r ∧ r ≤ l ∧ l ≤ s)
    (hnot : ¬(i ≤ r ∧ r ≤ j ∧ j ≤ s)) (c₁ c₂ : Fq) :
    intervalHom Fq n hij hkl h₁ c₁ ≫ intervalHom Fq n hkl hrs h₂ c₂ = 0 :=
  @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n hij hrs hnot) _ 0

/-- Ring isomorphism `End (intervalFunctor Fq n i j hij) ≃+* Fq`. -/
noncomputable def intervalEndRingEquiv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) : End (intervalFunctor Fq n i j hij) ≃+* Fq :=
  RingEquiv.symm
    { toFun := fun c ↦ End.of (intervalHom Fq n hij hij ⟨le_rfl, hij, le_rfl⟩ c)
      invFun := fun η ↦
        (intervalHomEquiv Fq n hij hij ⟨le_rfl, hij, le_rfl⟩).symm η.asHom
      left_inv := fun c ↦ (intervalHomEquiv Fq n hij hij ⟨le_rfl, hij, le_rfl⟩).symm_apply_apply c
      right_inv := fun η ↦
        End.ext ((intervalHomEquiv Fq n hij hij ⟨le_rfl, hij, le_rfl⟩).apply_symm_apply η.asHom)
      map_mul' := fun c₁ c₂ ↦ End.ext <| by
        change intervalHom Fq n hij hij ⟨le_rfl, hij, le_rfl⟩ (c₁ * c₂) =
          intervalHom Fq n hij hij ⟨le_rfl, hij, le_rfl⟩ c₂ ≫
            intervalHom Fq n hij hij ⟨le_rfl, hij, le_rfl⟩ c₁
        rw [intervalHom_comp_eq_of_mem, mul_comm]
      map_add' := fun c₁ c₂ ↦ End.ext (intervalHom_add hij hij ⟨le_rfl, hij, le_rfl⟩ c₁ c₂) }

/-- Group isomorphism `Aut (intervalFunctor Fq n i j hij) ≃* Fqˣ`. -/
noncomputable def intervalAutMulEquiv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) : Aut (intervalFunctor Fq n i j hij) ≃* Fqˣ :=
  (Aut.unitsEndEquivAut (intervalFunctor Fq n i j hij)).symm.trans
    (Units.mapEquiv (intervalEndRingEquiv Fq n hij).toMulEquiv)

@[simp] theorem intervalAutMulEquiv_symm_asIso_hom {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) (u : Fqˣ) :
    ((intervalAutMulEquiv Fq n hij).symm u).asIso.hom =
      intervalHom Fq n hij hij ⟨le_rfl, hij, le_rfl⟩ u.1 := by
  rfl

@[simp] theorem intervalAutMulEquiv_symm_asIso_inv {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) (u : Fqˣ) :
    ((intervalAutMulEquiv Fq n hij).symm u).asIso.inv =
      intervalHom Fq n hij hij ⟨le_rfl, hij, le_rfl⟩ u⁻¹.1 := by
  rfl

theorem intervalAutMulEquiv_apply {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) (φ : Aut (intervalFunctor Fq n i j hij)) :
    ((intervalAutMulEquiv Fq n hij φ : Fqˣ) : Fq) =
      (intervalHomEquiv Fq n hij hij ⟨le_rfl, hij, le_rfl⟩).symm φ.asIso.hom := by
  rfl

/-- Every interval functor `F_{ij}` is indecomposable. -/
theorem indecomposable_intervalFunctor (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) : Indecomposable (intervalFunctor Fq n i j hij) := by
  have : IsLocalRing (End (intervalFunctor Fq n i j hij)) :=
    (intervalEndRingEquiv Fq n hij).symm.isLocalRing
  exact TauCeti.indecomposable_of_isLocalRing_end

/-- Two interval functors `F_{ij}` and `F_{kl}` are isomorphic if and only if `i = k ∧ j = l`. -/
theorem nonempty_intervalFunctor_iso_iff (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j k l : Fin n} (hij : i ≤ j) (hkl : k ≤ l) :
    Nonempty (intervalFunctor Fq n i j hij ≅ intervalFunctor Fq n k l hkl) ↔ i = k ∧ j = l := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hik, hjl⟩ ↦ by subst hik; subst hjl; exact ⟨Iso.refl _⟩⟩
  have h1 : i ≤ k ∧ k ≤ j ∧ j ≤ l := by
    by_contra hnot
    have he0 : e.hom = 0 :=
      @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n hij hkl hnot) e.hom 0
    have hid : 𝟙 (intervalFunctor Fq n i j hij) = 0 := by rw [← e.hom_inv_id, he0, zero_comp]
    have h10 : (1 : Fq) = 0 := by
      have harg := congrArg
        (fun η : intervalFunctor Fq n i j hij ⟶ intervalFunctor Fq n i j hij ↦
          (intervalHomEquiv Fq n hij hij ⟨le_rfl, hij, le_rfl⟩).symm η) hid
      rw [← intervalHom_one_self, ← intervalHomEquiv_apply, AddEquiv.symm_apply_apply, map_zero]
        at harg
      exact harg
    exact one_ne_zero h10
  have h2 : k ≤ i ∧ i ≤ l ∧ l ≤ j := by
    by_contra hnot
    have he0 : e.inv = 0 :=
      @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n hkl hij hnot) e.inv 0
    have hid : 𝟙 (intervalFunctor Fq n k l hkl) = 0 := by rw [← e.inv_hom_id, he0, zero_comp]
    have h10 : (1 : Fq) = 0 := by
      have harg := congrArg
        (fun η : intervalFunctor Fq n k l hkl ⟶ intervalFunctor Fq n k l hkl ↦
          (intervalHomEquiv Fq n hkl hkl ⟨le_rfl, hkl, le_rfl⟩).symm η) hid
      rw [← intervalHom_one_self, ← intervalHomEquiv_apply, AddEquiv.symm_apply_apply, map_zero]
        at harg
      exact harg
    exact one_ne_zero h10
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2.2 h2.2.2⟩

end IntervalHoms

/-! ### 3. Simple functors `F_{ii}` and socle of `F_{ij}` -/

section SimpleAndSocle

private lemma intervalObj_apply_borelSingle_eq_zero_of_ne {Fq : Type u} [Field Fq] [Finite Fq]
    {n : ℕ} {i j : Fin n} {hij : i ≤ j}
    {k : Fin n} (hki : ¬(i ≤ k ∧ k ≤ j))
    (x : (intervalFunctor Fq n i j hij).1.obj (borelSingle Fq n k)) :
    x = 0 := by
  have := intervalFunctor_obj_single_subsingleton Fq n hij hki
  exact Subsingleton.elim x 0

private lemma intervalSubfunctor_mem_of_single_eq_top {Fq : Type u} [Field Fq] [Finite Fq]
    {n : ℕ} {i j : Fin n} {hij : i ≤ j} (H : AddSubfunctor (intervalFunctor Fq n i j hij))
    (k : Fin n) (hk : i ≤ k ∧ k ≤ j)
    (hfull : H.obj (borelSingle Fq n k) = ⊤) :
    ∀ x : (intervalFunctor Fq n i j hij).1.obj (borelMod Fq n),
      ∀ s : Fin ((borelMod Fq n).mult k),
        (intervalObjEquiv Fq n hij (borelMod Fq n) x ⟨k, hk⟩ s : Fq) ∈
          {c : Fq | (intervalSingleEquivOfMem Fq n hij hk).symm c ∈ H.obj (borelSingle Fq n k)} :=
  fun _ _ ↦ by rw [hfull]; trivial

private lemma intervalFunctor_coord_mem_subfunctor {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} {hij : i ≤ j} (H : AddSubfunctor (intervalFunctor Fq n i j hij))
    {X : BorelAddSpan Fq n} {x : (intervalFunctor Fq n i j hij).1.obj X} (hx : x ∈ H.obj X)
    (m : {m : Fin n // i ≤ m ∧ m ≤ j}) (s : Fin (X.mult m.1)) :
    (intervalSingleEquivOfMem Fq n hij m.2).symm (intervalObjEquiv Fq n hij X x m s) ∈
      H.obj (borelSingle Fq n m.1) := by
  have hmap := H.map_mem (bπCoord X m.1 s) hx
  have heq : (intervalFunctor Fq n i j hij).1.map (bπCoord X m.1 s) x =
      (intervalSingleEquivOfMem Fq n hij m.2).symm (intervalObjEquiv Fq n hij X x m s) := by
    apply intervalFunctor_obj_ext fun l t ↦ ?_
    rw [intervalFunctor_map_apply]
    by_cases hlm : l = m
    · subst hlm
      have ht : t = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using t.2))
      subst ht
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single s]
        · rw [borelCoordScalar_bπCoord, dite_eq_left rfl, ite_eq_left rfl, one_mul]
          simp [intervalSingleEquivOfMem]
        · intro r _ hrs
          rw [borelCoordScalar_bπCoord, dite_eq_left rfl,
            ite_eq_right (fun h ↦ hrs (by simpa using h)), zero_mul]
        · intro hs; exact absurd (Finset.mem_univ _) hs
      · intro k _ hkl
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : k.1 ≠ l.1 := fun h ↦ hkl (Subtype.ext h)
        rw [borelCoordScalar_bπCoord, dite_eq_right hne, zero_mul]
      · intro hl; exact absurd (Finset.mem_univ _) hl
    · have hne : l.1 ≠ m.1 := fun h ↦ hlm (Subtype.ext h)
      exact Fin.elim0 (by simpa [mult_singleObj_of_ne _ hne] using t)
  rwa [← heq]

/-- Scalar multiplication on `intervalFunctor` via `borelScalarEnd`: `c • x` in `F_{ij}(X)` lies
in every subfunctor `H.obj X` whenever `x ∈ H.obj X`. -/
private lemma intervalFunctor_map_borelScalarEnd {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) (X : BorelAddSpan Fq n) (c : Fq)
    (x : (intervalFunctor Fq n i j hij).1.obj X) (m : {m : Fin n // i ≤ m ∧ m ≤ j})
    (s : Fin (X.mult m.1)) :
    intervalObjEquiv Fq n hij X ((intervalFunctor Fq n i j hij).1.map (borelScalarEnd Fq n X c) x)
      m s = c * intervalObjEquiv Fq n hij X x m s := by
  rw [intervalFunctor_map_apply, Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single s]
    · have heq : bιCoord X m.1 s ≫ borelScalarEnd Fq n X c ≫ bπCoord X m.1 s =
          borelSingleScaledHom Fq n (le_refl m.1) c := by
        rw [← Category.assoc, ← borelScalarEnd_comm, Category.assoc, bιCoord_bπCoord_same,
          Category.comp_id, borelScalarEnd_borelSingle]
      rw [borelCoordScalar_eq_of_comp_eq_borelSingleScaledHom (le_refl m.1) heq]
    · intro r _ hrs
      have hne : (⟨m.1, r⟩ : Σ k : Fin n, Fin (X.mult k)) ≠ ⟨m.1, s⟩ :=
        fun h ↦ hrs (eq_of_heq (Sigma.mk.inj h).2)
      have heq0 : bιCoord X m.1 r ≫ borelScalarEnd Fq n X c ≫ bπCoord X m.1 s = 0 := by
        rw [← Category.assoc, ← borelScalarEnd_comm, Category.assoc,
          bιCoord_bπCoord_of_ne X hne, comp_zero]
      rw [borelCoordScalar_eq_of_comp_eq_zero heq0, zero_mul]
    · intro hs; exact absurd (Finset.mem_univ _) hs
  · intro k _ hkm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (⟨k.1, r⟩ : Σ p : Fin n, Fin (X.mult p)) ≠ ⟨m.1, s⟩ :=
      fun h ↦ hkm (Subtype.ext (congrArg Sigma.fst h))
    have heq0 : bιCoord X k.1 r ≫ borelScalarEnd Fq n X c ≫ bπCoord X m.1 s = 0 := by
      rw [← Category.assoc, ← borelScalarEnd_comm, Category.assoc,
        bιCoord_bπCoord_of_ne X hne, comp_zero]
    rw [borelCoordScalar_eq_of_comp_eq_zero heq0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma intervalSubfunctor_single_eq_bot_or_top {Fq : Type u} [Field Fq] [Finite Fq]
    {n : ℕ} {i j : Fin n} {hij : i ≤ j} (H : AddSubfunctor (intervalFunctor Fq n i j hij))
    (k : Fin n) (hk : i ≤ k ∧ k ≤ j) :
    H.obj (borelSingle Fq n k) = ⊥ ∨ H.obj (borelSingle Fq n k) = ⊤ := by
  by_cases hne : ∃ x ∈ H.obj (borelSingle Fq n k), x ≠ 0
  · right; ext x; simp only [AddSubgroup.mem_top, iff_true]
    obtain ⟨x₀, hx₀, hx₀ne⟩ := hne
    let a : Fq := intervalSingleEquivOfMem Fq n hij hk x₀
    have ha : a ≠ 0 := fun ha0 ↦ hx₀ne ((intervalSingleEquivOfMem Fq n hij hk).injective
      (ha0.trans (map_zero _).symm))
    let b : Fq := intervalSingleEquivOfMem Fq n hij hk x
    let c : Fq := b * a⁻¹
    have hcx₀ : (intervalFunctor Fq n i j hij).1.map
        (borelScalarEnd Fq n (borelSingle Fq n k) c) x₀ = x := by
      apply (intervalSingleEquivOfMem Fq n hij hk).injective
      change intervalObjEquiv Fq n hij _
        ((intervalFunctor Fq n i j hij).1.map (borelScalarEnd Fq n (borelSingle Fq n k) c) x₀)
        ⟨k, hk⟩ ⟨0, by simp⟩ = b
      rw [intervalFunctor_map_borelScalarEnd]
      change c * a = b
      simp [c, mul_assoc, inv_mul_cancel₀ ha]
    rw [← hcx₀]
    exact H.map_mem _ hx₀
  · left; ext x; simp only [AddSubgroup.mem_bot]
    exact ⟨fun hx ↦ by by_contra h0; exact hne ⟨x, hx, h0⟩, fun hx ↦ hx ▸ (H.obj _).zero_mem⟩

/-- The diagonal interval functor `F_{ii}` is simple in `BorelFunctorCat Fq n`. -/
theorem simple_intervalFunctor_diag (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) (i : Fin n) :
    Simple (intervalFunctor Fq n i i le_rfl) := by
  rw [simple_iff_isSimpleOrder_addSubfunctor]
  have hNT : Nontrivial (AddSubfunctor (intervalFunctor Fq n i i le_rfl)) :=
    ⟨⟨⊥, ⊤, fun hbot ↦ by
      have h1 : intervalGen Fq n i i le_rfl ∈
          (⊤ : AddSubfunctor (intervalFunctor Fq n i i le_rfl)).obj (borelSingle Fq n i) := trivial
      rw [← hbot, AddSubfunctor.bot_obj, AddSubgroup.mem_bot] at h1
      have h10 := congrArg (intervalSingleEquivOfMem Fq n le_rfl ⟨le_rfl, le_rfl⟩) h1
      simp [intervalGen] at h10⟩⟩
  refine @IsSimpleOrder.mk _ _ _ hNT fun H ↦ ?_
  rcases intervalSubfunctor_single_eq_bot_or_top H i ⟨le_rfl, le_rfl⟩ with hbot | htop
  · left
    apply AddSubfunctor.ext_basicGen
    ext x; simp only [AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
    refine ⟨fun hx ↦ intervalFunctor_obj_ext fun m s ↦ ?_, fun hx ↦ hx ▸ (H.obj _).zero_mem⟩
    obtain rfl : m = ⟨i, ⟨le_rfl, le_rfl⟩⟩ := Subtype.ext (le_antisymm m.2.2 m.2.1)
    have hmem := intervalFunctor_coord_mem_subfunctor H hx ⟨i, ⟨le_rfl, le_rfl⟩⟩ s
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact (intervalSingleEquivOfMem Fq n le_rfl ⟨le_rfl, le_rfl⟩).symm.injective
      (hmem.trans (map_zero _).symm)
  · right
    apply AddSubfunctor.ext_basicGen
    ext x; simp only [AddSubfunctor.top_obj, AddSubgroup.mem_top, iff_true]
    have hx : x = ∑ s : Fin ((borelMod Fq n).mult i),
        (intervalFunctor Fq n i i le_rfl).1.map (bιCoord (borelMod Fq n) i s)
          ((intervalSingleEquivOfMem Fq n le_rfl ⟨le_rfl, le_rfl⟩).symm
            (intervalObjEquiv Fq n le_rfl (borelMod Fq n) x ⟨i, ⟨le_rfl, le_rfl⟩⟩ s)) := by
      apply intervalFunctor_obj_ext fun m t ↦ ?_
      obtain rfl : m = ⟨i, ⟨le_rfl, le_rfl⟩⟩ := Subtype.ext (le_antisymm m.2.2 m.2.1)
      have happly : ∀ (u : Finset (Fin ((borelMod Fq n).mult i)))
          (g : Fin ((borelMod Fq n).mult i) →
            (intervalFunctor Fq n i i le_rfl).1.obj (borelMod Fq n)),
          intervalObjEquiv Fq n le_rfl (borelMod Fq n) (∑ s ∈ u, g s) ⟨i, ⟨le_rfl, le_rfl⟩⟩ t =
            ∑ s ∈ u, intervalObjEquiv Fq n le_rfl (borelMod Fq n) (g s)
              ⟨i, ⟨le_rfl, le_rfl⟩⟩ t := by
        intro u g; induction u using Finset.induction_on with
        | empty => rfl
        | insert a u ha ih =>
          simp only [Finset.sum_insert ha, map_add, Pi.add_apply, ih]
      rw [happly, Finset.sum_eq_single t]
      · rw [intervalFunctor_map_apply, Finset.sum_eq_single ⟨i, ⟨le_rfl, le_rfl⟩⟩]
        · rw [Finset.sum_eq_single ⟨0, by simp⟩]
          · rw [borelCoordScalar_bιCoord, dite_eq_left rfl, ite_eq_left rfl, one_mul]
            simp [intervalSingleEquivOfMem]
          · intro r _ hr; exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))) hr
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; exact absurd (Subtype.ext (le_antisymm k.2.2 k.2.1)) hk
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hst
        rw [intervalFunctor_map_apply, Finset.sum_eq_single ⟨i, ⟨le_rfl, le_rfl⟩⟩]
        · rw [Finset.sum_eq_single ⟨0, by simp⟩]
          · rw [borelCoordScalar_bιCoord, dite_eq_left rfl]
            split_ifs with h
            · exact absurd (by simpa using h.symm) hst
            · rw [zero_mul]
          · intro r _ hr; exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))) hr
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; exact absurd (Subtype.ext (le_antisymm k.2.2 k.2.1)) hk
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ht; exact absurd (Finset.mem_univ _) ht
    rw [hx]
    refine sum_mem fun s _ ↦ H.map_mem _ ?_
    rw [htop]; trivial

/-- Canonical embedding `F_{ii} ⟶ F_{ij}` for `i ≤ j`. -/
noncomputable def intervalSocleHom (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) :
    intervalFunctor Fq n i i le_rfl ⟶ intervalFunctor Fq n i j hij :=
  intervalHom Fq n le_rfl hij ⟨le_rfl, le_rfl, hij⟩ 1

/-- Definitional equation for `intervalSocleHom`. -/
theorem intervalSocleHom_def (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) :
    intervalSocleHom Fq n hij = intervalHom Fq n le_rfl hij ⟨le_rfl, le_rfl, hij⟩ 1 := by
  dsimp only [intervalSocleHom]

instance instMonoIntervalSocleHom (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) : Mono (intervalSocleHom Fq n hij) := by
  have := simple_intervalFunctor_diag Fq n i
  refine CategoryTheory.mono_of_ne_zero_from_simple fun h0 ↦ one_ne_zero (α := Fq) ?_
  have h1 := congrArg (fun η : intervalFunctor Fq n i i le_rfl ⟶ intervalFunctor Fq n i j hij ↦
      (intervalHomEquiv Fq n le_rfl hij ⟨le_rfl, le_rfl, hij⟩).symm η) h0
  rw [intervalSocleHom, ← intervalHomEquiv_apply, AddEquiv.symm_apply_apply, map_zero] at h1
  exact h1

/-- Every nonzero subfunctor `H` of `F_{ij}` contains `range (intervalSocleHom Fq n hij)`. -/
private lemma intervalSocle_range_le_of_ne_bot {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j : Fin n} (hij : i ≤ j) {H : AddSubfunctor (intervalFunctor Fq n i j hij)}
    (hH : H ≠ ⊥) : AddSubfunctor.range (intervalSocleHom Fq n hij) ≤ H := by
  have hEx : ∃ m : {m : Fin n // i ≤ m ∧ m ≤ j}, H.obj (borelSingle Fq n m.1) = ⊤ := by
    by_contra hnone; push Not at hnone
    have hall : ∀ m : {m : Fin n // i ≤ m ∧ m ≤ j}, H.obj (borelSingle Fq n m.1) = ⊥ :=
      fun m ↦ (intervalSubfunctor_single_eq_bot_or_top H m.1 m.2).resolve_right (hnone m)
    apply hH; apply AddSubfunctor.ext_basicGen; ext x
    simp only [AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
    refine ⟨fun hx ↦ intervalFunctor_obj_ext fun m s ↦ ?_, fun hx ↦ hx ▸ (H.obj _).zero_mem⟩
    have hmem := intervalFunctor_coord_mem_subfunctor H hx m s
    rw [hall m, AddSubgroup.mem_bot] at hmem
    exact (intervalSingleEquivOfMem Fq n hij m.2).symm.injective (hmem.trans (map_zero _).symm)
  obtain ⟨m, hm⟩ := hEx
  have hTopI : H.obj (borelSingle Fq n i) = ⊤ := by
    rcases intervalSubfunctor_single_eq_bot_or_top H i ⟨le_rfl, hij⟩ with hbot | htop
    · exfalso
      have hgen : (intervalSingleEquivOfMem Fq n hij m.2).symm 1 ∈
          H.obj (borelSingle Fq n m.1) := by
        rw [hm]; trivial
      have hmap := H.map_mem (borelSingleHom Fq n m.2.1) hgen
      rw [hbot, AddSubgroup.mem_bot] at hmap
      have h10 : (1 : Fq) = 0 := by
        have hv := congrArg (intervalSingleEquivOfMem Fq n hij ⟨le_rfl, hij⟩) hmap
        rw [intervalFunctor_map_borelSingleHom_of_mem hij m.2.1 le_rfl m.2.2 1, map_zero] at hv
        exact hv
      exact one_ne_zero h10
    · exact htop
  intro X y hy
  obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
  have hx : (intervalSocleHom Fq n hij).hom.app X x =
      ∑ s : Fin (X.mult i), (intervalFunctor Fq n i j hij).1.map (bιCoord X i s)
        ((intervalSingleEquivOfMem Fq n hij ⟨le_rfl, hij⟩).symm
          (intervalObjEquiv Fq n le_rfl X x ⟨i, ⟨le_rfl, le_rfl⟩⟩ s)) := by
    apply intervalFunctor_obj_ext fun l t ↦ ?_
    have happly : ∀ (u : Finset (Fin (X.mult i)))
        (g : Fin (X.mult i) → (intervalFunctor Fq n i j hij).1.obj X),
        intervalObjEquiv Fq n hij X (∑ s ∈ u, g s) l t =
          ∑ s ∈ u, intervalObjEquiv Fq n hij X (g s) l t := by
      intro u g; induction u using Finset.induction_on with
      | empty => rfl
      | insert a u ha ih =>
        simp only [Finset.sum_insert ha, map_add, Pi.add_apply, ih]
    rw [happly, intervalSocleHom, intervalHom_app_apply]
    split_ifs with hli
    · obtain rfl : l = ⟨i, ⟨le_rfl, hij⟩⟩ := Subtype.ext (le_antisymm hli l.2.1)
      rw [one_mul, Finset.sum_eq_single t]
      · rw [intervalFunctor_map_apply, Finset.sum_eq_single ⟨i, ⟨le_rfl, hij⟩⟩]
        · rw [Finset.sum_eq_single ⟨0, by simp⟩]
          · rw [borelCoordScalar_bιCoord, dite_eq_left rfl, ite_eq_left rfl, one_mul]
            simp [intervalSingleEquivOfMem]
          · intro r _ hr; exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))) hr
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hki : k.1 ≠ i := fun h ↦ hk (Subtype.ext h)
          exact Fin.elim0 (by simpa [mult_singleObj_of_ne _ hki] using r)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hst
        rw [intervalFunctor_map_apply, Finset.sum_eq_single ⟨i, ⟨le_rfl, hij⟩⟩]
        · rw [Finset.sum_eq_single ⟨0, by simp⟩]
          · rw [borelCoordScalar_bιCoord, dite_eq_left rfl]
            split_ifs with h
            · exact absurd (by simpa using h.symm) hst
            · rw [zero_mul]
          · intro r _ hr; exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))) hr
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hki : k.1 ≠ i := fun h ↦ hk (Subtype.ext h)
          exact Fin.elim0 (by simpa [mult_singleObj_of_ne _ hki] using r)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ht; exact absurd (Finset.mem_univ _) ht
    · symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [intervalFunctor_map_apply, Finset.sum_eq_single ⟨i, ⟨le_rfl, hij⟩⟩]
      · rw [Finset.sum_eq_single ⟨0, by simp⟩]
        · have hne : l.1 ≠ i := fun h ↦ hli (le_of_eq h)
          rw [borelCoordScalar_bιCoord, dite_eq_right hne, zero_mul]
        · intro r _ hr; exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))) hr
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hki : k.1 ≠ i := fun h ↦ hk (Subtype.ext h)
        exact Fin.elim0 (by simpa [mult_singleObj_of_ne _ hki] using r)
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hx]
  refine sum_mem fun s _ ↦ H.map_mem _ ?_
  rw [hTopI]; trivial

/-- **Socle of an interval functor**:
`socle (intervalFunctor Fq n i j hij) = range (intervalSocleHom Fq n hij)`. -/
theorem socle_intervalFunctor_eq_range (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) :
    socle (intervalFunctor Fq n i j hij) = AddSubfunctor.range (intervalSocleHom Fq n hij) := by
  have hS : Simple (AddSubfunctor.range (intervalSocleHom Fq n hij)).toFunctor := by
    have := simple_intervalFunctor_diag Fq n i
    exact Simple.of_iso (AddSubfunctor.rangeIsoOfMono (intervalSocleHom Fq n hij)).symm
  have hAtom : IsAtom (AddSubfunctor.range (intervalSocleHom Fq n hij)) :=
    (AddSubfunctor.isAtom_iff_simple_toFunctor _).mpr hS
  rw [socle_eq_sSup_atoms]
  refine le_antisymm (sSup_le fun A hA ↦ ?_) (le_sSup hAtom)
  have hle := intervalSocle_range_le_of_ne_bot hij hA.1
  exact (hA.le_iff.mp hle).resolve_left hAtom.1 |>.ge

/-- Canonical isomorphism `(socle (intervalFunctor Fq n i j hij)).toFunctor ≅ F_{ii}`. -/
noncomputable def socleIntervalIso (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {i j : Fin n} (hij : i ≤ j) :
    (socle (intervalFunctor Fq n i j hij)).toFunctor ≅ intervalFunctor Fq n i i le_rfl :=
  eqToIso (congrArg AddSubfunctor.toFunctor (socle_intervalFunctor_eq_range Fq n hij)) ≪≫
    (AddSubfunctor.rangeIsoOfMono (intervalSocleHom Fq n hij)).symm

end SimpleAndSocle

end Papers.arxiv_2603_26368
