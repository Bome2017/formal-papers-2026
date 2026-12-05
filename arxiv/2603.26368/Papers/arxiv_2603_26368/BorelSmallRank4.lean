module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelSmallRank3
import Mathlib.Data.Fin.VecNotation

/-!
# Small-Rank Functor Morphing Classification for $B_4(\mathbb{F}_q)$ (`n = 4`, Pairs)

Partial formalization of Section 5.2 (`n = 4`, line 796) of Ehud Meir,
*The Image of Functor Morphing* (`arXiv:2603.26368v1`) under standard Lean axioms:
1. `n4_no_singleton_classification`: every non-singleton `intervalBiprod` in `BorelFunctorCat Fq 4`
   with injective endpoints either factors through an order-preserving embedding `Fin 3 ↪o Fin 4`
   or permutes to `F_{0,1} ⊕ F_{2,3}`, `F_{0,2} ⊕ F_{1,3}`, `F_{0,3} ⊕ F_{1,2}`, or
   `F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}`.
2. Unrestricted two-interval classifications and non-extendability by singletons (line 796):
   `n4_F01_F23_no_singletons`, `n4_F03_F12_no_singletons`, `n4_F02_F13_no_singletons`,
   `n4_F01_F23_simple_equiv`, `n4_F03_F12_simple_equiv`, `n4_F02_F13_simple_equiv`.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, line 796).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe u v

/-! ### 1. Combinatorial classification of non-singleton `B_4` interval functors -/

section Classification4

private lemma fin4_pigeonhole_lt3 {l : ℕ} (a : Fin l → Fin 4) (ha : Function.Injective a)
    (hlt : ∀ t : Fin l, (a t).1 < 3) : l ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ l := by omega
  let t0 : Fin l := ⟨0, by omega⟩
  let t1 : Fin l := ⟨1, by omega⟩
  let t2 : Fin l := ⟨2, by omega⟩
  let t3 : Fin l := ⟨3, by omega⟩
  have h0 := hlt t0; have h1 := hlt t1; have h2 := hlt t2; have h3 := hlt t3
  have n01 : (a t0).1 ≠ (a t1).1 := fun h ↦ by
    have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t0, t1] at hv
  have n02 : (a t0).1 ≠ (a t2).1 := fun h ↦ by
    have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t0, t2] at hv
  have n03 : (a t0).1 ≠ (a t3).1 := fun h ↦ by
    have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t0, t3] at hv
  have n12 : (a t1).1 ≠ (a t2).1 := fun h ↦ by
    have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t1, t2] at hv
  have n13 : (a t1).1 ≠ (a t3).1 := fun h ↦ by
    have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t1, t3] at hv
  have n23 : (a t2).1 ≠ (a t3).1 := fun h ↦ by
    have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t2, t3] at hv
  omega

/-- **Classification for `n = 4` (line 796)**: any collection of non-singleton intervals `a t < b t`
in `Fin 4` with injective endpoints either factors through an order-preserving embedding
`Fin 3 ↪o Fin 4` or permutes to `F_{0,1} ⊕ F_{2,3}`, `F_{0,2} ⊕ F_{1,3}`, `F_{0,3} ⊕ F_{1,2}`, or
`F_{0,1} ⊕ F_{1,2} ⊕ F_{2,3}`. -/
theorem n4_no_singleton_classification {l : ℕ} (a b : Fin l → Fin 4)
    (hlt : ∀ t : Fin l, a t < b t) (ha : Function.Injective a) (hb : Function.Injective b) :
    (∃ ι : Fin 3 ↪o Fin 4, ∀ t : Fin l, a t ∈ Set.range ι ∧ b t ∈ Set.range ι) ∨
      (l = 2 ∧ ∃ σ : Fin 2 ≃ Fin l,
        (a (σ 0) = 0 ∧ b (σ 0) = 1 ∧ a (σ 1) = 2 ∧ b (σ 1) = 3) ∨
        (a (σ 0) = 0 ∧ b (σ 0) = 2 ∧ a (σ 1) = 1 ∧ b (σ 1) = 3) ∨
        (a (σ 0) = 0 ∧ b (σ 0) = 3 ∧ a (σ 1) = 1 ∧ b (σ 1) = 2)) ∨
      (l = 3 ∧ ∃ σ : Fin 3 ≃ Fin l,
        a (σ 0) = 0 ∧ b (σ 0) = 1 ∧ a (σ 1) = 1 ∧ b (σ 1) = 2 ∧
        a (σ 2) = 2 ∧ b (σ 2) = 3) := by
  by_cases hmiss : ∃ p : Fin 4, ∀ t : Fin l, a t ≠ p ∧ b t ≠ p
  · obtain ⟨p, hp⟩ := hmiss
    refine Or.inl ⟨Fin.succAboveOrderEmb p, fun t ↦ ?_⟩
    rw [Fin.range_succAboveOrderEmb]
    exact hp t
  · push Not at hmiss
    have ha_lt3 : ∀ t : Fin l, (a t).1 < 3 := fun t ↦ by
      have h1 : (a t).1 < (b t).1 := hlt t
      have h2 : (b t).1 < 4 := (b t).2
      omega
    have hl_le : l ≤ 3 := fin4_pigeonhole_lt3 a ha ha_lt3
    rcases Nat.lt_trichotomy l 2 with hl_lt2 | rfl | hl_gt2
    · exfalso
      rcases Nat.eq_zero_or_pos l with rfl | _hl1
      · obtain ⟨t, _⟩ := hmiss 0
        exact Fin.elim0 t
      · obtain rfl : l = 1 := by omega
        have hab0 : (a 0).1 < (b 0).1 := hlt 0
        have hb0 : (b 0).1 < 4 := (b 0).2
        have hp : ∃ p : Fin 4, a 0 ≠ p ∧ b 0 ≠ p := by
          by_cases ha0 : (a 0).1 = 0
          · by_cases hb1 : (b 0).1 = 1
            · exact ⟨2, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
            · exact ⟨1, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
          · exact ⟨0, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
        obtain ⟨p, hp⟩ := hp
        obtain ⟨t, ht⟩ := hmiss p
        obtain rfl : t = 0 := Subsingleton.elim t 0
        exact absurd (ht hp.1) hp.2
    · right; left
      refine ⟨rfl, ?_⟩
      let σ0 : Fin 2 ≃ Fin 2 := if (a 0).1 ≤ (a 1).1 then Equiv.refl _ else Equiv.swap 0 1
      have ha_ord : (a (σ0 0)).1 < (a (σ0 1)).1 := by
        have hne : (a 0).1 ≠ (a 1).1 := fun h ↦ absurd (ha (Fin.ext h)) (by decide)
        dsimp only [σ0]
        split_ifs with h <;> simp <;> omega
      have ha0_eq : a (σ0 0) = 0 := by
        obtain ⟨t, ht⟩ := hmiss 0
        have hb0 (s : Fin 2) : b s ≠ 0 := fun h ↦ by
          have := hlt s; rw [h] at this; exact absurd this (Fin.not_lt_zero _)
        by_cases h : a t = 0
        · have ht0 : t = σ0 0 := by
            by_contra hne
            have ht1 : t = σ0 1 := by
              revert hne; dsimp only [σ0]; split_ifs <;> fin_cases t <;> decide
            rw [← ht1, h] at ha_ord
            exact Nat.not_lt_zero _ ha_ord
          rwa [← ht0]
        · exact absurd (ht h) (hb0 t)
      have hhit (k : Fin 4) (hk : 0 < k.1) :
          a (σ0 1) = k ∨ b (σ0 0) = k ∨ b (σ0 1) = k := by
        obtain ⟨t, ht⟩ := hmiss k
        have ht01 : t = σ0 0 ∨ t = σ0 1 := by
          dsimp only [σ0]; split_ifs <;> fin_cases t <;> decide
        rcases ht01 with rfl | rfl
        · by_cases h : a (σ0 0) = k
          · exact absurd (ha0_eq.symm.trans h) (Fin.ne_of_val_ne (Nat.ne_of_lt hk))
          · exact Or.inr (Or.inl (ht h))
        · by_cases h : a (σ0 1) = k
          · exact Or.inl h
          · exact Or.inr (Or.inr (ht h))
      have hmem1 := hhit 1 (by decide)
      have hmem2 := hhit 2 (by decide)
      have hmem3 := hhit 3 (by decide)
      have h01 : (a (σ0 0)).1 < (b (σ0 0)).1 := hlt (σ0 0)
      have h11 : (a (σ0 1)).1 < (b (σ0 1)).1 := hlt (σ0 1)
      have hb_ne : (b (σ0 0)).1 ≠ (b (σ0 1)).1 := fun h ↦
        absurd (σ0.injective (hb (Fin.ext h))) (by decide)
      have h3a : (a (σ0 1)).1 < 3 := ha_lt3 (σ0 1)
      have hb0_bd : (b (σ0 0)).1 < 4 := (b (σ0 0)).2
      have hb1_bd : (b (σ0 1)).1 < 4 := (b (σ0 1)).2
      have ha0v : (a (σ0 0)).1 = 0 := congrArg Fin.val ha0_eq
      rw [Fin.ext_iff] at hmem1 hmem2 hmem3
      refine ⟨σ0, ?_⟩
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).1 = 3 from rfl] at *
      omega
    · right; right
      have rfl_l : l = 3 := by omega
      subst rfl_l
      let a₀ : Fin 3 → Fin 3 := fun t ↦ ⟨(a t).1, ha_lt3 t⟩
      have ha₀_inj : Function.Injective a₀ := fun x y h ↦
        ha (Fin.ext (congrArg (fun z : Fin 3 ↦ z.1) h))
      let eA : Fin 3 ≃ Fin 3 :=
        Equiv.ofBijective a₀ ((Fintype.bijective_iff_injective_and_card a₀).mpr ⟨ha₀_inj, rfl⟩)
      let σ := eA.symm
      have ha_eq (k : Fin 3) : (a (σ k)).1 = k.1 :=
        congrArg Fin.val (eA.apply_symm_apply k)
      have ha0 : a (σ 0) = 0 := Fin.ext (ha_eq 0)
      have ha1 : a (σ 1) = 1 := Fin.ext (ha_eq 1)
      have ha2 : a (σ 2) = 2 := Fin.ext (ha_eq 2)
      have hb2 : b (σ 2) = 3 := by
        have hlt2 : (a (σ 2)).1 < (b (σ 2)).1 := hlt (σ 2)
        have hlt4 : (b (σ 2)).1 < 4 := (b (σ 2)).2
        rw [ha_eq 2] at hlt2
        exact Fin.ext (by omega)
      have hne12 : (b (σ 1)).1 ≠ (b (σ 2)).1 := fun h ↦
        absurd (σ.injective (hb (Fin.ext h))) (by decide)
      have hb1 : b (σ 1) = 2 := by
        have hlt1 : (a (σ 1)).1 < (b (σ 1)).1 := hlt (σ 1)
        have hlt4 : (b (σ 1)).1 < 4 := (b (σ 1)).2
        have h2v : (b (σ 2)).1 = 3 := congrArg Fin.val hb2
        rw [ha_eq 1] at hlt1
        exact Fin.ext (by omega)
      have hne01 : (b (σ 0)).1 ≠ (b (σ 1)).1 := fun h ↦
        absurd (σ.injective (hb (Fin.ext h))) (by decide)
      have hne02 : (b (σ 0)).1 ≠ (b (σ 2)).1 := fun h ↦
        absurd (σ.injective (hb (Fin.ext h))) (by decide)
      have hb0 : b (σ 0) = 1 := by
        have hlt0 : (a (σ 0)).1 < (b (σ 0)).1 := hlt (σ 0)
        have hlt4 : (b (σ 0)).1 < 4 := (b (σ 0)).2
        have h1v : (b (σ 1)).1 = 2 := congrArg Fin.val hb1
        have h2v : (b (σ 2)).1 = 3 := congrArg Fin.val hb2
        rw [ha_eq 0] at hlt0
        exact Fin.ext (by omega)
      exact ⟨rfl, σ, ha0, hb0, ha1, hb1, ha2, hb2⟩

end Classification4

/-! ### 2. Unrestricted two-interval examples in `B_4(Fq)` (line 796) -/

section Rank4Pairs

/-- Left endpoints for `F_{0,1} ⊕ F_{2,3}` in `Fin 4`. -/
def pair01_23Left : Fin 2 → Fin 4 := ![0, 2]

/-- Right endpoints for `F_{0,1} ⊕ F_{2,3}` in `Fin 4`. -/
def pair01_23Right : Fin 2 → Fin 4 := ![1, 3]

/-- Order condition `pair01_23Left t ≤ pair01_23Right t`. -/
lemma pair01_23_le : ∀ t : Fin 2, pair01_23Left t ≤ pair01_23Right t := fun t ↦ by
  fin_cases t <;> decide

/-- Left endpoints for `F_{0,3} ⊕ F_{1,2}` in `Fin 4`. -/
def pair03_12Left : Fin 2 → Fin 4 := ![0, 1]

/-- Right endpoints for `F_{0,3} ⊕ F_{1,2}` in `Fin 4`. -/
def pair03_12Right : Fin 2 → Fin 4 := ![3, 2]

/-- Order condition `pair03_12Left t ≤ pair03_12Right t`. -/
lemma pair03_12_le : ∀ t : Fin 2, pair03_12Left t ≤ pair03_12Right t := fun t ↦ by
  fin_cases t <;> decide

/-- Left endpoints for `F_{0,2} ⊕ F_{1,3}` in `Fin 4`. -/
def pair02_13Left : Fin 2 → Fin 4 := ![0, 1]

/-- Right endpoints for `F_{0,2} ⊕ F_{1,3}` in `Fin 4`. -/
def pair02_13Right : Fin 2 → Fin 4 := ![2, 3]

/-- Order condition `pair02_13Left t ≤ pair02_13Right t`. -/
lemma pair02_13_le : ∀ t : Fin 2, pair02_13Left t ≤ pair02_13Right t := fun t ↦ by
  fin_cases t <;> decide

/-- No singleton summands can be added to `F_{0,1} ⊕ F_{2,3}` in `Fin 4`. -/
theorem n4_F01_F23_no_singletons :
    IsEmpty { s : Fin 4 // s ∉ Set.range pair01_23Left ∧ s ∉ Set.range pair01_23Right } :=
  ⟨fun ⟨s, hs0, hs1⟩ ↦ by
    fin_cases s
    · exact hs0 ⟨0, rfl⟩
    · exact hs1 ⟨0, rfl⟩
    · exact hs0 ⟨1, rfl⟩
    · exact hs1 ⟨1, rfl⟩⟩

/-- No singleton summands can be added to `F_{0,3} ⊕ F_{1,2}` in `Fin 4`. -/
theorem n4_F03_F12_no_singletons :
    IsEmpty { s : Fin 4 // s ∉ Set.range pair03_12Left ∧ s ∉ Set.range pair03_12Right } :=
  ⟨fun ⟨s, hs0, hs1⟩ ↦ by
    fin_cases s
    · exact hs0 ⟨0, rfl⟩
    · exact hs0 ⟨1, rfl⟩
    · exact hs1 ⟨1, rfl⟩
    · exact hs1 ⟨0, rfl⟩⟩

/-- No singleton summands can be added to `F_{0,2} ⊕ F_{1,3}` in `Fin 4`. -/
theorem n4_F02_F13_no_singletons :
    IsEmpty { s : Fin 4 // s ∉ Set.range pair02_13Left ∧ s ∉ Set.range pair02_13Right } :=
  ⟨fun ⟨s, hs0, hs1⟩ ↦ by
    fin_cases s
    · exact hs0 ⟨0, rfl⟩
    · exact hs0 ⟨1, rfl⟩
    · exact hs1 ⟨0, rfl⟩
    · exact hs1 ⟨1, rfl⟩⟩

/-- **Line 796 (`F_{0,1} ⊕ F_{2,3}`)**:
`Irr^{M,fm}(Aut(F_{0,1} ⊕ F_{2,3})) ≃ Irr(Fqˣ × Fqˣ)`. -/
noncomputable def n4_F01_F23_simple_equiv (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    { U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 4
        pair01_23Left pair01_23Right pair01_23_le))) //
      IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 pair01_23Left pair01_23Right pair01_23_le) U.repr } ≃
      TauCeti.SimpleClasses (FDRep K (Fqˣ × Fqˣ)) :=
  let hAll (U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 4
      pair01_23Left pair01_23Right pair01_23_le)))) :
      IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 pair01_23Left pair01_23Right pair01_23_le) U.repr := by
    rw [proposition_5_5_rep_criterion_nontrivial pair01_23_le
      (by decide : Function.Injective pair01_23Left)
      (by decide : Function.Injective pair01_23Right) U.repr]
    intro i j hbj
    fin_cases i <;> fin_cases j <;> simp_all [pair01_23Left, pair01_23Right]
  (Equiv.subtypeUnivEquiv hAll).trans
    (simpleClasses_congr_mulEquiv K (disjointTwoIntervalAutMulEquiv Fq
      pair01_23Left pair01_23Right pair01_23_le (by decide) (by decide))).symm

/-- **Line 796 (`F_{0,3} ⊕ F_{1,2}`)**:
`Irr^{M,fm}(Aut(F_{0,3} ⊕ F_{1,2})) ≃ Irr(Fqˣ × Fqˣ)`. -/
noncomputable def n4_F03_F12_simple_equiv (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    { U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 4
        pair03_12Left pair03_12Right pair03_12_le))) //
      IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 pair03_12Left pair03_12Right pair03_12_le) U.repr } ≃
      TauCeti.SimpleClasses (FDRep K (Fqˣ × Fqˣ)) :=
  let hAll (U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 4
      pair03_12Left pair03_12Right pair03_12_le)))) :
      IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 pair03_12Left pair03_12Right pair03_12_le) U.repr := by
    rw [proposition_5_5_rep_criterion_nontrivial pair03_12_le
      (by decide : Function.Injective pair03_12Left)
      (by decide : Function.Injective pair03_12Right) U.repr]
    intro i j hbj
    fin_cases i <;> fin_cases j <;> simp_all [pair03_12Left, pair03_12Right]
  (Equiv.subtypeUnivEquiv hAll).trans
    (simpleClasses_congr_mulEquiv K (disjointTwoIntervalAutMulEquiv Fq
      pair03_12Left pair03_12Right pair03_12_le (by decide) (by decide))).symm

/-- **Line 796 (`F_{0,2} ⊕ F_{1,3}`)**:
`Irr^{M,fm}(Aut(F_{0,2} ⊕ F_{1,3})) ≃ Irr(TauCeti.upperTriangularGroup (Fin 2) Fq)`. -/
noncomputable def n4_F02_F13_simple_equiv (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    { U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 4
        pair02_13Left pair02_13Right pair02_13_le))) //
      IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 pair02_13Left pair02_13Right pair02_13_le) U.repr } ≃
      TauCeti.SimpleClasses (FDRep K (TauCeti.upperTriangularGroup (Fin 2) Fq)) :=
  let hAll (U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 4
      pair02_13Left pair02_13Right pair02_13_le)))) :
      IsFunctorMorphing K (borelMod Fq 4)
        (intervalBiprod Fq 4 pair02_13Left pair02_13Right pair02_13_le) U.repr := by
    rw [proposition_5_5_rep_criterion_nontrivial pair02_13_le
      (by decide : Function.Injective pair02_13Left)
      (by decide : Function.Injective pair02_13Right) U.repr]
    intro i j hbj
    fin_cases i <;> fin_cases j <;> simp_all [pair02_13Left, pair02_13Right]
  (Equiv.subtypeUnivEquiv hAll).trans
    (simpleClasses_congr_mulEquiv K (triTwoIntervalAutMulEquiv Fq
      pair02_13Left pair02_13Right pair02_13_le (by decide) (by decide))).symm

end Rank4Pairs

end Papers.arxiv_2603_26368
