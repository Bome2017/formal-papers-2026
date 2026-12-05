module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelSmallRank2
import Mathlib.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Functor Morphing Classification for $B_3(\mathbb{F}_q)$ (`n = 3`)

Complete formalization of Section 5.2 (`n = 3`, lines 792–794) of Ehud Meir,
*The Image of Functor Morphing* (`arXiv:2603.26368v1`) under standard Lean axioms:
1. `chain3Left`, `chain3Right`, `chain3_le`: interval endpoints for `F_{0,1} ⊕ F_{1,2}` in `Fin 3`.
2. `n3_no_singleton_classification` and `n3_F01_F12_no_singletons`: every non-singleton
   `intervalBiprod` in `BorelFunctorCat Fq 3` with injective endpoints either factors through an
   order-preserving embedding `Fin 2 ↪o Fin 3` or permutes to `F_{0,1} ⊕ F_{1,2}`, which admits
   no singleton extensions.
3. `n3_F01_F12_autMulEquiv` and `n3_F01_F12_isFunctorMorphing_iff`: `Aut (F_{0,1} ⊕ F_{1,2}) ≃*
   TauCeti.upperTriangularGroup (Fin 2) Fq` and the normal-subgroup criterion on `P_{F_{1,1}} ≅ Fq`.
4. **Line 794 (Clifford theory for `n = 3`)**: `n3_chain_simple_equiv`, giving
   `Irr^{M,fm}(Aut(F_{0,1} ⊕ F_{1,2})) ≃ Irr(Fqˣ)`.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 792–794).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe u v

/-! ### Case `n = 3` (arXiv:2603.26368v1 lines 792–794) -/

section Rank3

/-- Left endpoints of `F_{0,1} ⊕ F_{1,2}` in `Fin 3`. -/
def chain3Left : Fin 2 → Fin 3 := ![0, 1]

/-- Right endpoints of `F_{0,1} ⊕ F_{1,2}` in `Fin 3`. -/
def chain3Right : Fin 2 → Fin 3 := ![1, 2]

/-- Order condition `chain3Left t ≤ chain3Right t`. -/
lemma chain3_le : ∀ t : Fin 2, chain3Left t ≤ chain3Right t := by
  intro t; fin_cases t <;> decide

private lemma fin2_cases3 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private def mkUpperBorel2 {Fq : Type u} [Field Fq] (d c : Fqˣ) (x : Fq) :
    TauCeti.upperTriangularGroup (Fin 2) Fq :=
  ⟨TauCeti.GL2Borel.mk d c x, TauCeti.GL2Borel.mk_mem d c x⟩

private lemma mkUpperBorel2_00 {Fq : Type u} [Field Fq] (d c : Fqˣ) (x : Fq) :
    (mkUpperBorel2 d c x).1.1 0 0 = d.1 := by
  change ((TauCeti.GL2Borel.mk d c x : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    Matrix (Fin 2) (Fin 2) Fq) 0 0 = d.1
  simp

private lemma mkUpperBorel2_01 {Fq : Type u} [Field Fq] (d c : Fqˣ) (x : Fq) :
    (mkUpperBorel2 d c x).1.1 0 1 = x := by
  change ((TauCeti.GL2Borel.mk d c x : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    Matrix (Fin 2) (Fin 2) Fq) 0 1 = x
  simp

private lemma mkUpperBorel2_11 {Fq : Type u} [Field Fq] (d c : Fqˣ) (x : Fq) :
    (mkUpperBorel2 d c x).1.1 1 1 = c.1 := by
  change ((TauCeti.GL2Borel.mk d c x : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    Matrix (Fin 2) (Fin 2) Fq) 1 1 = c.1
  simp

/-- **Classification for `n = 3` (lines 792–793)**: any collection of non-singleton intervals
`a t < b t` in `Fin 3` with injective endpoints either factors through an order-preserving embedding
`Fin 2 ↪o Fin 3` or has `l = 2` and permutes to `F_{0,1} ⊕ F_{1,2}`. -/
theorem n3_no_singleton_classification {l : ℕ} (a b : Fin l → Fin 3)
    (hlt : ∀ t : Fin l, a t < b t) (ha : Function.Injective a) (hb : Function.Injective b) :
    (∃ ι : Fin 2 ↪o Fin 3, ∀ t : Fin l, a t ∈ Set.range ι ∧ b t ∈ Set.range ι) ∨
      (l = 2 ∧ ∃ σ : Fin 2 ≃ Fin l,
        a (σ 0) = 0 ∧ b (σ 0) = 1 ∧ a (σ 1) = 1 ∧ b (σ 1) = 2) := by
  by_cases hmiss : ∃ p : Fin 3, ∀ t : Fin l, a t ≠ p ∧ b t ≠ p
  · obtain ⟨p, hp⟩ := hmiss
    refine Or.inl ⟨Fin.succAboveOrderEmb p, fun t ↦ ?_⟩
    rw [Fin.range_succAboveOrderEmb]
    exact hp t
  · push Not at hmiss
    have hl_le : l ≤ 2 := by
      by_contra hlt2
      have hge3 : 3 ≤ l := by omega
      let t0 : Fin l := ⟨0, by omega⟩
      let t1 : Fin l := ⟨1, by omega⟩
      let t2 : Fin l := ⟨2, by omega⟩
      have ha_lt : ∀ t : Fin l, (a t).1 ≤ 1 := fun t ↦ by
        have h1 : (a t).1 < (b t).1 := hlt t
        have h2 : (b t).1 < 3 := (b t).2
        omega
      have ha0 : (a t0).1 ≤ 1 := ha_lt t0
      have ha1 : (a t1).1 ≤ 1 := ha_lt t1
      have ha2 : (a t2).1 ≤ 1 := ha_lt t2
      have h01 : (a t0).1 ≠ (a t1).1 := fun h ↦ by
        have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t0, t1] at hv
      have h02 : (a t0).1 ≠ (a t2).1 := fun h ↦ by
        have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t0, t2] at hv
      have h12 : (a t1).1 ≠ (a t2).1 := fun h ↦ by
        have hv := congrArg Fin.val (ha (Fin.ext h)); simp [t1, t2] at hv
      omega
    rcases Nat.eq_or_lt_of_le hl_le with rfl | hl_lt2
    · right
      have ha_lt (t : Fin 2) : a t = 0 ∨ a t = 1 := by
        have h1 : (a t).1 < (b t).1 := hlt t
        have h2 : (b t).1 < 3 := (b t).2
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : (a t).1 < 2) with h | h
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext h
      have hb_gt (t : Fin 2) : b t = 1 ∨ b t = 2 := by
        have h1 : (a t).1 < (b t).1 := hlt t
        have h2 : (b t).1 < 3 := (b t).2
        rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ (b t).1) with h | h
        · left; exact Fin.ext h.symm
        · right; exact Fin.ext (by omega)
      have ha_ne : a 0 ≠ a 1 := ha.ne (by decide)
      have hb_ne : b 0 ≠ b 1 := hb.ne (by decide)
      rcases ha_lt 0 with h0 | h0
      · have ha1 : a 1 = 1 := (ha_lt 1).resolve_left (fun h ↦ ha_ne (h0.trans h.symm))
        have hb1 : b 1 = 2 := by
          have h1 : (a 1).1 < (b 1).1 := hlt 1
          rw [ha1] at h1
          exact Fin.ext (by have := (b 1).2; omega)
        have hb0 : b 0 = 1 := (hb_gt 0).resolve_right (fun h ↦ hb_ne (h.trans hb1.symm))
        exact ⟨rfl, Equiv.refl _, h0, hb0, ha1, hb1⟩
      · have ha1 : a 1 = 0 := (ha_lt 1).resolve_right (fun h ↦ ha_ne (h0.trans h.symm))
        have hb0 : b 0 = 2 := by
          have h1 : (a 0).1 < (b 0).1 := hlt 0
          rw [h0] at h1
          exact Fin.ext (by have := (b 0).2; omega)
        have hb1 : b 1 = 1 := (hb_gt 1).resolve_right (fun h ↦ hb_ne (hb0.trans h.symm))
        exact ⟨rfl, Equiv.swap 0 1, ha1, hb1, h0, hb0⟩
    · exfalso
      rcases Nat.eq_zero_or_pos l with rfl | _hl1
      · obtain ⟨t, _⟩ := hmiss 0
        exact Fin.elim0 t
      · obtain rfl : l = 1 := by omega
        have ha0 : (a 0).1 < (b 0).1 := hlt 0
        have hb0' : (b 0).1 < 3 := (b 0).2
        have hp : ∃ p : Fin 3, a 0 ≠ p ∧ b 0 ≠ p := by
          rcases Nat.lt_trichotomy (a 0).1 0 with h | h | h
          · exact absurd h (Nat.not_lt_zero _)
          · by_cases hb1 : (b 0).1 = 1
            · exact ⟨2, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
            · exact ⟨1, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
          · exact ⟨0, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
        obtain ⟨p, hp⟩ := hp
        obtain ⟨t, ht⟩ := hmiss p
        obtain rfl : t = 0 := Subsingleton.elim t 0
        exact absurd (ht hp.1) hp.2

/-- No singleton summands can be added to `F_{0,1} ⊕ F_{1,2}` in `Fin 3`. -/
theorem n3_F01_F12_no_singletons :
    IsEmpty { s : Fin 3 // s ∉ Set.range chain3Left ∧ s ∉ Set.range chain3Right } :=
  ⟨fun ⟨s, hs0, hs1⟩ ↦ by
    fin_cases s
    · exact hs0 ⟨0, rfl⟩
    · exact hs0 ⟨1, rfl⟩
    · exact hs1 ⟨1, rfl⟩⟩

/-- **Line 793**: `Aut (F_{0,1} ⊕ F_{1,2}) ≃* TauCeti.upperTriangularGroup (Fin 2) Fq`. -/
noncomputable def n3_F01_F12_autMulEquiv (Fq : Type u) [Field Fq] [Finite Fq] :
    Aut (intervalBiprod Fq 3 chain3Left chain3Right chain3_le) ≃*
      TauCeti.upperTriangularGroup (Fin 2) Fq :=
  triTwoIntervalAutMulEquiv Fq chain3Left chain3Right chain3_le (by decide) (by decide)

/-- **Line 794 (normal subgroup criterion)**: a simple representation of
`Aut (F_{0,1} ⊕ F_{1,2})` arises by functor morphing iff the normal parabolic subgroup
`P_{F_{1,1}} ≅ Fq` acts nontrivially on it. -/
theorem n3_F01_F12_isFunctorMorphing_iff (Fq : Type u) [Field Fq] [Finite Fq]
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (U : FDRep K (Aut (intervalBiprod Fq 3 chain3Left chain3Right chain3_le))) [Simple U] :
    IsFunctorMorphing K (borelMod Fq 3)
        (intervalBiprod Fq 3 chain3Left chain3Right chain3_le) U ↔
      ¬ ∀ γ ∈ parabolicSubgroup
          (borelIntervalSocle Fq 3 chain3Left chain3Right chain3_le 1),
        ∀ v : U, U.ρ γ v = v := by
  rw [proposition_5_5_rep_criterion_nontrivial chain3_le
    (by decide : Function.Injective chain3Left)
    (by decide : Function.Injective chain3Right) U]
  constructor
  · intro h; exact h 1 0 rfl
  · intro h i j hbj
    have hij : i = 1 ∧ j = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [chain3Left, chain3Right]
    rw [hij.1]
    exact h

private lemma upperTriangular2_conj (Fq : Type u) [Field Fq]
    (g : TauCeti.upperTriangularGroup (Fin 2) Fq) (d : Fqˣ) (x : Fq) :
    let h : TauCeti.upperTriangularGroup (Fin 2) Fq := mkUpperBorel2 d d x
    let u : Fq := (g.1.1 0 0)⁻¹ * (g.1.1 1 1)
    ((g⁻¹ * h * g).1.1 0 0 = d.1 ∧ (g⁻¹ * h * g).1.1 1 1 = d.1 ∧
      (g⁻¹ * h * g).1.1 0 1 = u * x) := by
  intro h u
  have hg_mul : g.1.1 * (g⁻¹).1.1 = 1 := by
    change (g * g⁻¹).1.1 = (1 : TauCeti.upperTriangularGroup (Fin 2) Fq).1.1
    rw [mul_inv_cancel]
  have hgi_mul : (g⁻¹).1.1 * g.1.1 = 1 := by
    change (g⁻¹ * g).1.1 = (1 : TauCeti.upperTriangularGroup (Fin 2) Fq).1.1
    rw [inv_mul_cancel]
  have hg10 : g.1.1 1 0 = 0 :=
    TauCeti.UpperTriangularGroup.isUpperTriangular g (by decide : (0 : Fin 2) < 1)
  have hgi10 : (g⁻¹).1.1 1 0 = 0 :=
    TauCeti.UpperTriangularGroup.isUpperTriangular g⁻¹ (by decide : (0 : Fin 2) < 1)
  have hh10 : h.1.1 1 0 = 0 :=
    TauCeti.UpperTriangularGroup.isUpperTriangular h (by decide : (0 : Fin 2) < 1)
  have hg0 : g.1.1 0 0 * (g⁻¹).1.1 0 0 = 1 := by
    have hm := congrFun (congrFun hg_mul 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hgi10, mul_zero, add_zero] at hm
    exact hm
  have hg0' : (g⁻¹).1.1 0 0 = (g.1.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hg0
  have hg1 : g.1.1 1 1 * (g⁻¹).1.1 1 1 = 1 := by
    have hm := congrFun (congrFun hg_mul 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hg10, zero_mul, zero_add] at hm
    exact hm
  have hg1' : (g⁻¹).1.1 1 1 = (g.1.1 1 1)⁻¹ := eq_inv_of_mul_eq_one_right hg1
  have hg01 : (g⁻¹).1.1 0 0 * g.1.1 0 1 + (g⁻¹).1.1 0 1 * g.1.1 1 1 = 0 := by
    have hm := congrFun (congrFun hgi_mul 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hm
    exact hm
  have hh00 : h.1.1 0 0 = d.1 := mkUpperBorel2_00 d d x
  have hh01 : h.1.1 0 1 = x := mkUpperBorel2_01 d d x
  have hh11 : h.1.1 1 1 = d.1 := mkUpperBorel2_11 d d x
  have h1 : (g⁻¹ * h * g).1.1 0 0 = d.1 := by
    change (((g⁻¹).1.1 * h.1.1) * g.1.1) 0 0 = d.1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg10, hh10, hh00, mul_zero, add_zero]
    rw [hg0', mul_comm (g.1.1 0 0)⁻¹ d.1, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero_iff.mp (by rw [hg0]; exact one_ne_zero)).1, mul_one]
  have h2 : (g⁻¹ * h * g).1.1 1 1 = d.1 := by
    change (((g⁻¹).1.1 * h.1.1) * g.1.1) 1 1 = d.1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hgi10, hh10, hh11, mul_zero, zero_mul,
      zero_add]
    rw [hg1', mul_comm (g.1.1 1 1)⁻¹ d.1, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero_iff.mp (by rw [hg1]; exact one_ne_zero)).1, mul_one]
  have h3 : (g⁻¹ * h * g).1.1 0 1 = u * x := by
    change (((g⁻¹).1.1 * h.1.1) * g.1.1) 0 1 = u * x
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hh10, hh00, hh01, hh11, mul_zero, add_zero]
    have hkill : (g⁻¹).1.1 0 0 * d.1 * g.1.1 0 1 + (g⁻¹).1.1 0 1 * d.1 * g.1.1 1 1 = 0 := by
      calc _ = d.1 * ((g⁻¹).1.1 0 0 * g.1.1 0 1 + (g⁻¹).1.1 0 1 * g.1.1 1 1) := by ring
        _ = 0 := by rw [hg01, mul_zero]
    rw [show ((g⁻¹).1.1 0 0 * d.1) * g.1.1 0 1 +
          ((g⁻¹).1.1 0 0 * x + (g⁻¹).1.1 0 1 * d.1) * g.1.1 1 1 =
        ((g⁻¹).1.1 0 0 * d.1 * g.1.1 0 1 + (g⁻¹).1.1 0 1 * d.1 * g.1.1 1 1) +
          (g⁻¹).1.1 0 0 * x * g.1.1 1 1 by ring, hkill, zero_add, hg0']
    dsimp only [u]; ring
  exact ⟨h1, h2, h3⟩

private def n3Det0 {Fq : Type u} [Field Fq]
    (g : TauCeti.upperTriangularGroup (Fin 2) Fq) : Fqˣ :=
  Units.mk0 (g.1.1 0 0) <| by
    have hm : g.1.1 * (g⁻¹).1.1 = 1 := by
      change (g * g⁻¹).1.1 = (1 : TauCeti.upperTriangularGroup (Fin 2) Fq).1.1
      rw [mul_inv_cancel]
    have h00 := congrFun (congrFun hm 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two,
      TauCeti.UpperTriangularGroup.isUpperTriangular g⁻¹ (by decide : (0 : Fin 2) < 1),
      mul_zero, add_zero] at h00
    exact left_ne_zero_of_mul_eq_one h00

private def n3Det1 {Fq : Type u} [Field Fq]
    (g : TauCeti.upperTriangularGroup (Fin 2) Fq) : Fqˣ :=
  Units.mk0 (g.1.1 1 1) <| by
    have hm : g.1.1 * (g⁻¹).1.1 = 1 := by
      change (g * g⁻¹).1.1 = (1 : TauCeti.upperTriangularGroup (Fin 2) Fq).1.1
      rw [mul_inv_cancel]
    have h11 := congrFun (congrFun hm 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two,
      TauCeti.UpperTriangularGroup.isUpperTriangular g (by decide : (0 : Fin 2) < 1),
      zero_mul, zero_add] at h11
    exact left_ne_zero_of_mul_eq_one h11

private def n3Det0Hom (Fq : Type u) [Field Fq] :
    TauCeti.upperTriangularGroup (Fin 2) Fq →* Fqˣ where
  toFun := n3Det0
  map_one' := Units.ext rfl
  map_mul' g₁ g₂ := Units.ext <| by
    change (g₁.1.1 * g₂.1.1) 0 0 = g₁.1.1 0 0 * g₂.1.1 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two,
      TauCeti.UpperTriangularGroup.isUpperTriangular g₂ (by decide : (0 : Fin 2) < 1),
      mul_zero, add_zero]

private def n3Det1Hom (Fq : Type u) [Field Fq] :
    TauCeti.upperTriangularGroup (Fin 2) Fq →* Fqˣ where
  toFun := n3Det1
  map_one' := Units.ext rfl
  map_mul' g₁ g₂ := Units.ext <| by
    change (g₁.1.1 * g₂.1.1) 1 1 = g₁.1.1 1 1 * g₂.1.1 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two,
      TauCeti.UpperTriangularGroup.isUpperTriangular g₁ (by decide : (0 : Fin 2) < 1),
      zero_mul, zero_add]

private def n3RatioHom (Fq : Type u) [Field Fq] :
    TauCeti.upperTriangularGroup (Fin 2) Fq →* Fqˣ where
  toFun g := (n3Det0Hom Fq g)⁻¹ * n3Det1Hom Fq g
  map_one' := by simp
  map_mul' g₁ g₂ := by simp only [map_mul, mul_inv]; ac_rfl

private def n3H (Fq : Type u) [Field Fq] :
    Subgroup (TauCeti.upperTriangularGroup (Fin 2) Fq) :=
  (n3RatioHom Fq).ker

private instance instNormalN3H (Fq : Type u) [Field Fq] : (n3H Fq).Normal :=
  inferInstanceAs ((n3RatioHom Fq).ker.Normal)

private lemma n3H_mem {Fq : Type u} [Field Fq] (g : TauCeti.upperTriangularGroup (Fin 2) Fq) :
    g ∈ n3H Fq ↔ g.1.1 0 0 = g.1.1 1 1 := by
  change n3RatioHom Fq g = 1 ↔ _
  simp only [n3RatioHom, MonoidHom.coe_mk, OneHom.coe_mk, inv_mul_eq_one, Units.ext_iff]
  rfl

private def n3ToH {Fq : Type u} [Field Fq] (d : Fqˣ) (x : Fq) : n3H Fq :=
  ⟨mkUpperBorel2 d d x,
    (n3H_mem _).mpr ((mkUpperBorel2_00 d d x).trans (mkUpperBorel2_11 d d x).symm)⟩

private def n3HEquiv (Fq : Type u) [Field Fq] :
    n3H Fq ≃* Fqˣ × Multiplicative Fq where
  toFun h := (n3Det0Hom Fq h.1, Multiplicative.ofAdd ((h.1.1.1 0 0)⁻¹ * h.1.1.1 0 1))
  invFun p := n3ToH p.1 (p.1.1 * p.2.toAdd)
  left_inv h := Subtype.ext <| Subtype.ext <| Units.ext <| by
    have hd : h.1.1.1 0 0 = h.1.1.1 1 1 := (n3H_mem h.1).mp h.2
    have h00ne : h.1.1.1 0 0 ≠ 0 := (n3Det0Hom Fq h.1).ne_zero
    have h10 : h.1.1.1 1 0 = 0 :=
      TauCeti.UpperTriangularGroup.isUpperTriangular h.1 (by decide : (0 : Fin 2) < 1)
    ext i j; rcases fin2_cases3 i with rfl | rfl <;> rcases fin2_cases3 j with rfl | rfl
    · change (mkUpperBorel2 (n3Det0Hom Fq h.1) (n3Det0Hom Fq h.1)
          ((n3Det0Hom Fq h.1).1 * ((h.1.1.1 0 0)⁻¹ * h.1.1.1 0 1))).1.1 0 0 = h.1.1.1 0 0
      rw [mkUpperBorel2_00]; rfl
    · change (mkUpperBorel2 (n3Det0Hom Fq h.1) (n3Det0Hom Fq h.1)
          ((n3Det0Hom Fq h.1).1 * ((h.1.1.1 0 0)⁻¹ * h.1.1.1 0 1))).1.1 0 1 = h.1.1.1 0 1
      rw [mkUpperBorel2_01]
      change h.1.1.1 0 0 * ((h.1.1.1 0 0)⁻¹ * h.1.1.1 0 1) = h.1.1.1 0 1
      rw [mul_inv_cancel_left₀ h00ne]
    · change (mkUpperBorel2 (n3Det0Hom Fq h.1) (n3Det0Hom Fq h.1)
          ((n3Det0Hom Fq h.1).1 * ((h.1.1.1 0 0)⁻¹ * h.1.1.1 0 1))).1.1 1 0 = h.1.1.1 1 0
      rw [TauCeti.UpperTriangularGroup.isUpperTriangular _ (by decide : (0 : Fin 2) < 1), h10]
    · change (mkUpperBorel2 (n3Det0Hom Fq h.1) (n3Det0Hom Fq h.1)
          ((n3Det0Hom Fq h.1).1 * ((h.1.1.1 0 0)⁻¹ * h.1.1.1 0 1))).1.1 1 1 = h.1.1.1 1 1
      rw [mkUpperBorel2_11]
      change h.1.1.1 0 0 = h.1.1.1 1 1
      exact hd
  right_inv p := Prod.ext (Units.ext <| by
    change (mkUpperBorel2 p.1 p.1 (p.1.1 * p.2.toAdd)).1.1 0 0 = p.1.1
    rw [mkUpperBorel2_00]) <| by
    apply Multiplicative.toAdd.injective
    change ((mkUpperBorel2 p.1 p.1 (p.1.1 * p.2.toAdd)).1.1 0 0)⁻¹ *
        (mkUpperBorel2 p.1 p.1 (p.1.1 * p.2.toAdd)).1.1 0 1 = p.2.toAdd
    rw [mkUpperBorel2_00, mkUpperBorel2_01, inv_mul_cancel_left₀ p.1.ne_zero]
  map_mul' h₁ h₂ := Prod.ext (map_mul (n3Det0Hom Fq) h₁.1 h₂.1) <| by
    apply Multiplicative.toAdd.injective
    change ((h₁.1.1.1 * h₂.1.1.1) 0 0)⁻¹ * (h₁.1.1.1 * h₂.1.1.1) 0 1 =
      (h₁.1.1.1 0 0)⁻¹ * h₁.1.1.1 0 1 + (h₂.1.1.1 0 0)⁻¹ * h₂.1.1.1 0 1
    have h2_10 : h₂.1.1.1 1 0 = 0 :=
      TauCeti.UpperTriangularGroup.isUpperTriangular h₂.1 (by decide : (0 : Fin 2) < 1)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h2_10,
      mul_zero, add_zero]
    have h2d : h₂.1.1.1 0 0 = h₂.1.1.1 1 1 := (n3H_mem h₂.1).mp h₂.2
    have h1ne : h₁.1.1.1 0 0 ≠ 0 := (n3Det0Hom Fq h₁.1).ne_zero
    have h2ne : h₂.1.1.1 0 0 ≠ 0 := (n3Det0Hom Fq h₂.1).ne_zero
    rw [← h2d]
    field_simp [h1ne, h2ne]
    ring

private lemma n3HEquiv_conj {Fq : Type u} [Field Fq]
    (g : TauCeti.upperTriangularGroup (Fin 2) Fq) (h : n3H Fq) :
    n3HEquiv Fq ⟨g⁻¹ * h.1 * g, (inferInstance : (n3H Fq).Normal).conj_mem' h.1 h.2 g⟩ =
      ((n3HEquiv Fq h).1,
        Multiplicative.ofAdd (((g.1.1 0 0)⁻¹ * g.1.1 1 1) * (n3HEquiv Fq h).2.toAdd)) := by
  have heq : h = n3ToH (n3HEquiv Fq h).1 ((n3HEquiv Fq h).1.1 * (n3HEquiv Fq h).2.toAdd) :=
    ((n3HEquiv Fq).left_inv h).symm
  have h1 : (g⁻¹ * h.1 * g).1.1 0 0 = (n3HEquiv Fq h).1.1 := by
    have hc := (upperTriangular2_conj Fq g (n3HEquiv Fq h).1
      ((n3HEquiv Fq h).1.1 * (n3HEquiv Fq h).2.toAdd)).1
    rwa [show h.1 = (n3ToH (n3HEquiv Fq h).1
      ((n3HEquiv Fq h).1.1 * (n3HEquiv Fq h).2.toAdd)).1 from congrArg Subtype.val heq]
  have h3 : (g⁻¹ * h.1 * g).1.1 0 1 =
      ((g.1.1 0 0)⁻¹ * g.1.1 1 1) * ((n3HEquiv Fq h).1.1 * (n3HEquiv Fq h).2.toAdd) := by
    have hc := (upperTriangular2_conj Fq g (n3HEquiv Fq h).1
      ((n3HEquiv Fq h).1.1 * (n3HEquiv Fq h).2.toAdd)).2.2
    rwa [show h.1 = (n3ToH (n3HEquiv Fq h).1
      ((n3HEquiv Fq h).1.1 * (n3HEquiv Fq h).2.toAdd)).1 from congrArg Subtype.val heq]
  refine Prod.ext (Units.ext h1) ?_
  apply Multiplicative.toAdd.injective
  change ((g⁻¹ * h.1 * g).1.1 0 0)⁻¹ * (g⁻¹ * h.1 * g).1.1 0 1 = _
  rw [h1, h3, toAdd_ofAdd]
  have hne : ((n3HEquiv Fq h).1 : Fq) ≠ 0 := (n3HEquiv Fq h).1.ne_zero
  field_simp [hne]

private noncomputable def n3AddChar (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] : Multiplicative Fq →* Kˣ :=
  let _ := Fintype.ofFinite Fq
  (exists_nontrivial_char_of_nontrivial K (Multiplicative Fq) <| by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative Fq ≃ Fq), Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card).choose

private lemma n3AddChar_ne_one (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] : n3AddChar Fq K ≠ 1 :=
  let _ := Fintype.ofFinite Fq
  (exists_nontrivial_char_of_nontrivial K (Multiplicative Fq) <| by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative Fq ≃ Fq), Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card).choose_spec

private noncomputable def n3Lam (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (α : Fqˣ →* Kˣ) : n3H Fq →* Kˣ where
  toFun h := α (n3HEquiv Fq h).1 * n3AddChar Fq K (n3HEquiv Fq h).2
  map_one' := by simp
  map_mul' h₁ h₂ := by simp only [map_mul, Prod.fst_mul, Prod.snd_mul]; ac_rfl

private lemma n3Lam_stab (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (α β : Fqˣ →* Kˣ) (g : TauCeti.upperTriangularGroup (Fin 2) Fq)
    (hg : TauCeti.conjLinearChar g (n3Lam Fq K α) = n3Lam Fq K β) :
    α = β ∧ g ∈ n3H Fq := by
  have hαβ : α = β := MonoidHom.ext fun d ↦ by
    have h' := congrArg (fun f : n3H Fq →* Kˣ ↦ f ((n3HEquiv Fq).symm (d, 1))) hg
    rw [TauCeti.conjLinearChar_apply] at h'
    change n3Lam Fq K α ⟨g⁻¹ * ((n3HEquiv Fq).symm (d, 1)).1 * g, _⟩ =
      n3Lam Fq K β ((n3HEquiv Fq).symm (d, 1)) at h'
    dsimp only [n3Lam, MonoidHom.coe_mk, OneHom.coe_mk] at h'
    rw [n3HEquiv_conj, (n3HEquiv Fq).apply_symm_apply] at h'
    simpa using h'
  have hgH : g ∈ n3H Fq := by
    rw [n3H_mem]
    by_contra hne
    let u : Fq := (g.1.1 0 0)⁻¹ * g.1.1 1 1
    have hg0ne : g.1.1 0 0 ≠ 0 := (n3Det0Hom Fq g).ne_zero
    have hu1 : u - 1 ≠ 0 := fun h0 ↦ hne <| by
      have h1 : (g.1.1 0 0)⁻¹ * g.1.1 1 1 = 1 := sub_eq_zero.mp h0
      calc g.1.1 0 0 = g.1.1 0 0 * 1 := (mul_one _).symm
        _ = g.1.1 0 0 * ((g.1.1 0 0)⁻¹ * g.1.1 1 1) := by rw [h1]
        _ = g.1.1 1 1 := mul_inv_cancel_left₀ hg0ne _
    apply n3AddChar_ne_one Fq K
    refine MonoidHom.ext fun y ↦ ?_
    let a : Fq := (u - 1)⁻¹ * y.toAdd
    have h' := congrArg
      (fun f : n3H Fq →* Kˣ ↦ f ((n3HEquiv Fq).symm (1, Multiplicative.ofAdd a))) hg
    rw [TauCeti.conjLinearChar_apply] at h'
    change n3Lam Fq K α ⟨g⁻¹ * ((n3HEquiv Fq).symm (1, Multiplicative.ofAdd a)).1 * g, _⟩ =
      n3Lam Fq K β ((n3HEquiv Fq).symm (1, Multiplicative.ofAdd a)) at h'
    dsimp only [n3Lam, MonoidHom.coe_mk, OneHom.coe_mk] at h'
    rw [n3HEquiv_conj, (n3HEquiv Fq).apply_symm_apply, hαβ, map_one, one_mul, one_mul,
      toAdd_ofAdd] at h'
    have hua : u * a - a = y.toAdd := by
      calc u * a - a = (u - 1) * ((u - 1)⁻¹ * y.toAdd) := by ring
        _ = y.toAdd := mul_inv_cancel_left₀ hu1 _
    calc n3AddChar Fq K y
        = n3AddChar Fq K (Multiplicative.ofAdd (u * a - a)) := by rw [hua, ofAdd_toAdd]
      _ = n3AddChar Fq K (Multiplicative.ofAdd (u * a)) *
            (n3AddChar Fq K (Multiplicative.ofAdd a))⁻¹ := by
          rw [sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv]
      _ = 1 := by rw [h', mul_inv_cancel]
  exact ⟨hαβ, hgH⟩

private lemma n3_he3_of_elem {Fq : Type u} [Field Fq] [Finite Fq]
    (γ : Aut (intervalBiprod Fq 3 chain3Left chain3Right chain3_le))
    (y : Multiplicative Fq) (h301 : chain3Right 0 = chain3Left 1)
    (hhom : γ.asIso.hom = 𝟙 _ +
      borelElemEnd Fq chain3Left chain3Right chain3_le h301 y.toAdd) :
    n3_F01_F12_autMulEquiv Fq γ = ((n3HEquiv Fq).symm (1, y)).1 := by
  have h01 : chain3Left 0 ≤ chain3Left 1 ∧ chain3Left 1 ≤ chain3Right 0 ∧
      chain3Right 0 ≤ chain3Right 1 := by decide
  have hd0 : biprodScalar ⟨le_rfl, chain3_le 0, le_rfl⟩ γ.asIso.hom = 1 :=
    biprodScalar_intervalHom ⟨le_rfl, chain3_le 0, le_rfl⟩ <| by
      rw [hhom, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        intervalBiprodι_π_self, borelElemEnd_def]
      simp only [Category.assoc]
      rw [intervalBiprodι_π_ne Fq chain3Left chain3Right chain3_le (by decide : (1 : Fin 2) ≠ 0),
        comp_zero, comp_zero, comp_zero, add_zero, intervalHom_one_self]
  have hd1 : biprodScalar ⟨le_rfl, chain3_le 1, le_rfl⟩ γ.asIso.hom = 1 :=
    biprodScalar_intervalHom ⟨le_rfl, chain3_le 1, le_rfl⟩ <| by
      rw [hhom, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        intervalBiprodι_π_self, borelElemEnd_def]
      simp only [Category.assoc]
      rw [← Category.assoc (intervalBiprodι Fq chain3Left chain3Right chain3_le 1),
        intervalBiprodι_π_ne Fq chain3Left chain3Right chain3_le (by decide : (1 : Fin 2) ≠ 0),
        zero_comp, add_zero, intervalHom_one_self]
  have hx : biprodScalar (a := chain3Left) (b := chain3Right) (hab := chain3_le)
      (i := 0) (j := 1) h01 γ.asIso.hom = y.toAdd :=
    biprodScalar_intervalHom h01 <| by
      rw [hhom, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        intervalBiprodι_π_ne Fq chain3Left chain3Right chain3_le (by decide : (0 : Fin 2) ≠ 1),
        zero_add, borelElemEnd_def]
      simp only [Category.assoc, intervalBiprodι_π_self, Category.comp_id]
      rw [← Category.assoc, intervalBiprodι_π_self, Category.id_comp]
  refine Subtype.ext <| Units.ext ?_
  ext i j
  rcases fin2_cases3 i with rfl | rfl <;> rcases fin2_cases3 j with rfl | rfl
  · dsimp only [n3_F01_F12_autMulEquiv]
    rw [triTwoIntervalAutMulEquiv_apply_00, hd1]
    change (1 : Fq) = (mkUpperBorel2 (1 : Fqˣ) (1 : Fqˣ) ((1 : Fqˣ).1 * y.toAdd)).1.1 0 0
    rw [mkUpperBorel2_00]; rfl
  · dsimp only [n3_F01_F12_autMulEquiv]
    rw [triTwoIntervalAutMulEquiv_apply_01, hx]
    change y.toAdd = (mkUpperBorel2 (1 : Fqˣ) (1 : Fqˣ) ((1 : Fqˣ).1 * y.toAdd)).1.1 0 1
    rw [mkUpperBorel2_01, Units.val_one, one_mul]
  · rw [TauCeti.UpperTriangularGroup.isUpperTriangular
        (n3_F01_F12_autMulEquiv Fq γ) (by decide : (0 : Fin 2) < 1),
      TauCeti.UpperTriangularGroup.isUpperTriangular
        ((n3HEquiv Fq).symm (1, y)).1 (by decide : (0 : Fin 2) < 1)]
  · dsimp only [n3_F01_F12_autMulEquiv]
    rw [triTwoIntervalAutMulEquiv_apply_11, hd0]
    change (1 : Fq) = (mkUpperBorel2 (1 : Fqˣ) (1 : Fqˣ) ((1 : Fqˣ).1 * y.toAdd)).1.1 1 1
    rw [mkUpperBorel2_11]; rfl

private lemma n3_simple_ind (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (α : Fqˣ →* Kˣ) :
    Simple (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n3Lam Fq K α))) :=
  simple_indFDRep_ofLinearCharacter_of_stab_le (n3Lam Fq K α)
    fun g hg ↦ (n3Lam_stab Fq K α α g hg).2

private noncomputable def n3W (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (α : Fqˣ →* Kˣ) :
    TauCeti.SimpleClasses (FDRep K (TauCeti.upperTriangularGroup (Fin 2) Fq)) :=
  let _ := n3_simple_ind Fq K α
  TauCeti.SimpleClasses.classOf
    (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n3Lam Fq K α)))

private lemma n3W_inj (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    Function.Injective (n3W Fq K) := fun α β h ↦ by
  let _ := n3_simple_ind Fq K α
  let _ := n3_simple_ind Fq K β
  change TauCeti.SimpleClasses.classOf _ = TauCeti.SimpleClasses.classOf _ at h
  rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso] at h
  obtain ⟨e⟩ := h
  have hch :
      (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n3Lam Fq K α))).character =
        (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n3Lam Fq K β))).character :=
    FDRep.char_iso e
  obtain ⟨g, hg⟩ :=
    (TauCeti.character_indFDRep_ofLinearCharacter_eq_iff (n3Lam Fq K α) (n3Lam Fq K β)).mp hch
  exact (n3Lam_stab Fq K α β g hg).1

private lemma n3_hFM_W (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (α : Fqˣ →* Kˣ) :
    IsFunctorMorphing K (borelMod Fq 3)
        (intervalBiprod Fq 3 chain3Left chain3Right chain3_le)
        (simpleClasses_congr_mulEquiv K (n3_F01_F12_autMulEquiv Fq) (n3W Fq K α)).repr := by
  let _ := n3_simple_ind Fq K α
  let e3 := n3_F01_F12_autMulEquiv Fq
  rw [n3_F01_F12_isFunctorMorphing_iff]
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Multiplicative Fq, n3AddChar Fq K y₀ ≠ 1 := by
    by_contra h1; push Not at h1; exact n3AddChar_ne_one Fq K (MonoidHom.ext h1)
  have h301 : chain3Right 0 = chain3Left 1 := by decide
  let τ := (borelOffDiagParabolicEquiv chain3Left chain3Right chain3_le
    (by decide : Function.Injective chain3Right) (by decide : (1 : Fin 2) ≠ 0)
    h301).symm y₀
  have he3_τ : e3 τ.1 = ((n3HEquiv Fq).symm (1, y₀)).1 :=
    n3_he3_of_elem τ.1 y₀ h301 (borelOffDiagParabolicEquiv_symm_asIso_hom chain3Left chain3Right
      chain3_le (by decide) (by decide) h301 y₀)
  have hlam_y₀ : n3Lam Fq K α ((n3HEquiv Fq).symm (1, y₀)) ≠ 1 := by
    dsimp only [n3Lam, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [(n3HEquiv Fq).apply_symm_apply, map_one, one_mul]
    exact hy₀
  have hntB := not_trivial_action_indFDRep_ofLinearCharacter (n3Lam Fq K α)
    ((n3HEquiv Fq).symm (1, y₀)).2 hlam_y₀
  have hntU := not_trivial_action_congr_classOf e3
    (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) (n3Lam Fq K α))) he3_τ hntB
  exact fun htriv ↦ hntU (htriv τ.1 τ.2)

private lemma n3_hsurj (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (U : TauCeti.SimpleClasses
      (FDRep K (Aut (intervalBiprod Fq 3 chain3Left chain3Right chain3_le))))
    (hFM : IsFunctorMorphing K (borelMod Fq 3)
      (intervalBiprod Fq 3 chain3Left chain3Right chain3_le) U.repr) :
    ∃ α : Fqˣ →* Kˣ,
      simpleClasses_congr_mulEquiv K (n3_F01_F12_autMulEquiv Fq) (n3W Fq K α) = U := by
  let _ := Fintype.ofFinite Fq
  let e3 := n3_F01_F12_autMulEquiv Fq
  let S := (simpleClasses_congr_mulEquiv K e3).symm U
  obtain ⟨isoS⟩ := simpleClasses_congr_mulEquiv_symm_repr_iso K e3 U
  let _ : CommGroup (n3H Fq) :=
    { mul_comm := fun h₁ h₂ ↦
        (n3HEquiv Fq).injective (by simp only [map_mul]; exact mul_comm _ _) }
  obtain ⟨v₀, χ, hv₀, hv₀_act⟩ := exists_linearChar_eigenvector (n3H Fq).subtype S.repr
  let α : Fqˣ →* Kˣ :=
    { toFun := fun d ↦ χ ((n3HEquiv Fq).symm (d, 1))
      map_one' := by
        change χ ((n3HEquiv Fq).symm 1) = 1
        rw [map_one, map_one]
      map_mul' := fun d₁ d₂ ↦ by
        rw [show (d₁ * d₂, (1 : Multiplicative Fq)) = (d₁, 1) * (d₂, 1) from
          Prod.ext rfl (mul_one _).symm, map_mul, map_mul] }
  let ψ : Multiplicative Fq →* Kˣ :=
    { toFun := fun y ↦ χ ((n3HEquiv Fq).symm (1, y))
      map_one' := by
        change χ ((n3HEquiv Fq).symm 1) = 1
        rw [map_one, map_one]
      map_mul' := fun y₁ y₂ ↦ by
        rw [show ((1 : Fqˣ), y₁ * y₂) = (1, y₁) * (1, y₂) from
          Prod.ext (mul_one _).symm rfl, map_mul, map_mul] }
  have hψ_ne : ψ ≠ 1 := fun hψ1 ↦ by
    have _ : (parabolicSubgroup (borelIntervalSocle Fq 3 chain3Left
        chain3Right chain3_le 1)).Normal :=
      normal_parabolicSubgroup_borelIntervalSocle chain3_le (by decide) 1
    have hcrit := (n3_F01_F12_isFunctorMorphing_iff Fq U.repr).mp hFM
    refine false_of_normal_res_fixed e3 U.repr S.repr isoS _ hcrit hv₀ fun γ hγ ↦ ?_
    have h301 : chain3Right 0 = chain3Left 1 := by decide
    let eP := borelOffDiagParabolicEquiv (Fq := Fq) chain3Left chain3Right chain3_le
      (by decide : Function.Injective chain3Right) (by decide : (1 : Fin 2) ≠ 0) h301
    let y := eP ⟨γ, hγ⟩
    have hγ_eq : (⟨γ, hγ⟩ : parabolicSubgroup _) = eP.symm y := (eP.symm_apply_apply _).symm
    have he3_γ : e3 γ = ((n3HEquiv Fq).symm (1, y)).1 := by
      have hγ_val : γ = (eP.symm y).1 := congrArg Subtype.val hγ_eq
      rw [hγ_val]
      exact n3_he3_of_elem (eP.symm y).1 y h301
        (borelOffDiagParabolicEquiv_symm_asIso_hom chain3Left chain3Right chain3_le
          (by decide) (by decide) h301 y)
    have hv' := hv₀_act ((n3HEquiv Fq).symm (1, y))
    have h1 : ψ y = 1 := by rw [hψ1]; rfl
    change S.repr.ρ ((n3HEquiv Fq).symm (1, y)).1 v₀ = (ψ y : K) • v₀ at hv'
    rwa [h1, Units.val_one, one_smul, ← he3_γ] at hv'
  obtain ⟨x₀, hx₀⟩ := exists_addChar_factor (n3AddChar Fq K) (n3AddChar_ne_one Fq K) ψ
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hψ_ne <| MonoidHom.ext fun y ↦ by
    rw [← ofAdd_toAdd y, hx₀ y.toAdd, h0, zero_mul, ofAdd_zero, map_one]; rfl
  let g₀ : TauCeti.upperTriangularGroup (Fin 2) Fq :=
    mkUpperBorel2 (Units.mk0 x₀ hx₀_ne) 1 0
  let w₀ : S.repr := S.repr.ρ g₀ v₀
  have hw₀ : w₀ ≠ 0 := fdRep_ρ_ne_zero S.repr g₀ hv₀
  have hw₀_act (h : n3H Fq) : S.repr.ρ h w₀ = (n3Lam Fq K α h : K) • w₀ := by
    let h' : n3H Fq :=
      ⟨g₀⁻¹ * h.1 * g₀, (inferInstance : (n3H Fq).Normal).conj_mem' h.1 h.2 g₀⟩
    have heqh : h.1 * g₀ = g₀ * h'.1 := by
      change h.1 * g₀ = g₀ * (g₀⁻¹ * h.1 * g₀); group
    have hmul : S.repr.ρ h w₀ = S.repr.ρ g₀ (S.repr.ρ h' v₀) := by
      dsimp only [w₀]
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, heqh]
    rw [hmul, show (S.repr.ρ h'.1) v₀ = S.repr.ρ ((n3H Fq).subtype h') v₀ from rfl,
      hv₀_act h', map_smul]
    congr 1
    have hχ_eq : χ h' = n3Lam Fq K α h := by
      have hh_dec : h' = (n3HEquiv Fq).symm
          ((n3HEquiv Fq h).1, Multiplicative.ofAdd (x₀⁻¹ * (n3HEquiv Fq h).2.toAdd)) := by
        apply (n3HEquiv Fq).injective
        rw [(n3HEquiv Fq).apply_symm_apply, n3HEquiv_conj g₀ h,
          show (g₀.1.1 0 0)⁻¹ * g₀.1.1 1 1 = x₀⁻¹ by
            dsimp only [g₀]; rw [mkUpperBorel2_00, mkUpperBorel2_11]; exact mul_one x₀⁻¹]
      have hsplit : (n3HEquiv Fq).symm
            ((n3HEquiv Fq h).1, Multiplicative.ofAdd (x₀⁻¹ * (n3HEquiv Fq h).2.toAdd)) =
          (n3HEquiv Fq).symm ((n3HEquiv Fq h).1, 1) *
            (n3HEquiv Fq).symm (1, Multiplicative.ofAdd (x₀⁻¹ * (n3HEquiv Fq h).2.toAdd)) := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      rw [hh_dec, hsplit, map_mul]
      change α (n3HEquiv Fq h).1 * ψ (Multiplicative.ofAdd (x₀⁻¹ * (n3HEquiv Fq h).2.toAdd)) =
        α (n3HEquiv Fq h).1 * n3AddChar Fq K (n3HEquiv Fq h).2
      rw [hx₀ (x₀⁻¹ * (n3HEquiv Fq h).2.toAdd), ← mul_assoc, mul_inv_cancel₀ hx₀_ne, one_mul,
        ofAdd_toAdd]
    rw [hχ_eq]
  let _ := n3_simple_ind Fq K α
  have hWS : n3W Fq K α = S := by
    have hce := classOf_indFDRep_ofLinearCharacter_eq (n3Lam Fq K α) S.repr hw₀ hw₀_act
    rwa [TauCeti.SimpleClasses.classOf_repr] at hce
  refine ⟨α, ?_⟩
  change simpleClasses_congr_mulEquiv K e3 (n3W Fq K α) = U
  rw [hWS]
  exact (simpleClasses_congr_mulEquiv K e3).apply_symm_apply U

/-- **Line 794 (Clifford theory for `n = 3`)**:
`Irr^{M,fm}(Aut(F_{0,1} ⊕ F_{1,2})) ≃ Irr(Fqˣ)`. -/
noncomputable def n3_chain_simple_equiv (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    { U : TauCeti.SimpleClasses
        (FDRep K (Aut (intervalBiprod Fq 3 chain3Left chain3Right chain3_le))) //
      IsFunctorMorphing K (borelMod Fq 3)
        (intervalBiprod Fq 3 chain3Left chain3Right chain3_le) U.repr } ≃
      TauCeti.SimpleClasses (FDRep K Fqˣ) :=
  let e3 := n3_F01_F12_autMulEquiv Fq
  let eB_to_F₃ := simpleClasses_congr_mulEquiv K e3
  let mapSub : TauCeti.SimpleClasses (FDRep K Fqˣ) →
      { U : TauCeti.SimpleClasses
          (FDRep K (Aut (intervalBiprod Fq 3 chain3Left chain3Right chain3_le))) //
        IsFunctorMorphing K (borelMod Fq 3)
          (intervalBiprod Fq 3 chain3Left chain3Right chain3_le) U.repr } := fun C ↦
    let α := (simpleClassesCommGroupEquiv K Fqˣ) C
    ⟨eB_to_F₃ (n3W Fq K α), n3_hFM_W Fq K α⟩
  have hBij : Function.Bijective mapSub :=
    ⟨fun _ _ h ↦ (simpleClassesCommGroupEquiv K Fqˣ).injective <| n3W_inj Fq K <|
        eB_to_F₃.injective <| congrArg Subtype.val h,
     fun ⟨U, hU⟩ ↦ by
        obtain ⟨α, hα⟩ := n3_hsurj Fq K U hU
        refine ⟨(simpleClassesCommGroupEquiv K Fqˣ).symm α, Subtype.ext ?_⟩
        dsimp only [mapSub]
        rw [Equiv.apply_symm_apply]
        exact hα⟩
  (Equiv.ofBijective mapSub hBij).symm

end Rank3

end Papers.arxiv_2603_26368
