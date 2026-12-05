module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelSocle

/-!
# Parabolic Subgroups of Borel Socle Summands (Lemma 5.4)

Partial formalization of Section 5.2 (lines 752–764) of Ehud Meir,
*The Image of Functor Morphing* (`arXiv:2603.26368v1`) under standard Lean axioms:
1. Explicit parabolic subgroup isomorphisms `borelDiagParabolicEquiv` (`P_{G_i} ≃* Fqˣ` when
   `b i = a i`) and `borelOffDiagParabolicEquiv` (`P_{G_i} ≃* Multiplicative Fq` when `b k = a i`
   with `i ≠ k`), plus the conjugation relation `borelDiag_conj_offDiag`.
2. **Lemma 5.4** (`normal_parabolicSubgroup_borelIntervalSocle`,
   `parabolicSubgroup_borelIntervalSocle_eq_mulEquiv`,
   `parabolicSubgroup_borelIntervalSocle_ne_mulEquiv`,
   `parabolicSubgroup_borelIntervalSocle_eq_bot_of_notMem`).

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 752–764).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe u

private noncomputable def borelDiagAut {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {i : Fin l} (hii : b i = a i)
    (u : Fqˣ) : Aut (intervalBiprod Fq n a b hab) :=
  Aut.of
    { hom := 𝟙 _ + borelElemEnd Fq a b hab hii (u.1 - 1)
      inv := 𝟙 _ + borelElemEnd Fq a b hab hii (u⁻¹.1 - 1)
      hom_inv_id := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
          Category.comp_id, borelElemEnd_comp_same, add_assoc, ← borelElemEnd_add]
        rw [show (u.1 - 1) + ((u⁻¹.1 - 1) + (u.1 - 1) * (u⁻¹.1 - 1)) = 0 by
          calc _ = u.1 * u⁻¹.1 - 1 := by ring
            _ = 0 := by simp]
        simp
      inv_hom_id := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
          Category.comp_id, borelElemEnd_comp_same, add_assoc, ← borelElemEnd_add]
        rw [show (u⁻¹.1 - 1) + ((u.1 - 1) + (u⁻¹.1 - 1) * (u.1 - 1)) = 0 by
          calc _ = u⁻¹.1 * u.1 - 1 := by ring
            _ = 0 := by simp]
        simp }

private lemma borelDiagAut_asIso_hom {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {i : Fin l} (hii : b i = a i)
    (u : Fqˣ) :
    (borelDiagAut a b hab hii u).asIso.hom = 𝟙 _ + borelElemEnd Fq a b hab hii (u.1 - 1) :=
  rfl

private noncomputable def borelDiagParabolicHom {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {i : Fin l} (hii : b i = a i) :
    Fqˣ →* parabolicSubgroup (borelIntervalSocle Fq n a b hab i) where
  toFun u := ⟨borelDiagAut a b hab hii u, by
    rw [mem_parabolicSubgroup_iff, borelDiagAut_asIso_hom, add_sub_cancel_left]
    exact range_borelElemEnd_le Fq a b hab hii _⟩
  map_one' := Subtype.ext <| Aut.ext <| Iso.ext <| by
    change (borelDiagAut a b hab hii 1).asIso.hom = (1 : Aut _).asIso.hom
    rw [borelDiagAut_asIso_hom, aut_one_asIso_hom, Units.val_one, sub_self, borelElemEnd_zero,
      add_zero]
  map_mul' u₁ u₂ := Subtype.ext <| Aut.ext <| Iso.ext <| by
    change (borelDiagAut a b hab hii (u₁ * u₂)).asIso.hom =
      (borelDiagAut a b hab hii u₁ * borelDiagAut a b hab hii u₂).asIso.hom
    rw [aut_mul_asIso_hom, borelDiagAut_asIso_hom, borelDiagAut_asIso_hom,
      borelDiagAut_asIso_hom]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp, Category.comp_id,
      borelElemEnd_comp_same, add_assoc, ← borelElemEnd_add, Units.val_mul]
    congr 2; ring

/-- **Lemma 5.4 isomorphism (diagonal case `b i = a i`)**:
`P_{G_i} ≃* Fqˣ` when `b` is injective and `b i = a i`. -/
noncomputable def borelDiagParabolicEquiv {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {i : Fin l} (hii : b i = a i) :
    parabolicSubgroup (borelIntervalSocle Fq n a b hab i) ≃* Fqˣ := by
  refine MulEquiv.symm (MulEquiv.ofBijective (borelDiagParabolicHom a b hab hii) ⟨?_, ?_⟩)
  · intro u₁ u₂ h
    have h' : (borelDiagAut a b hab hii u₁).asIso.hom - 𝟙 _ =
        (borelDiagAut a b hab hii u₂).asIso.hom - 𝟙 _ :=
      congrArg (fun g : parabolicSubgroup (borelIntervalSocle Fq n a b hab i) ↦
        g.1.asIso.hom - 𝟙 _) h
    rw [borelDiagAut_asIso_hom, borelDiagAut_asIso_hom, add_sub_cancel_left,
      add_sub_cancel_left] at h'
    exact Units.ext (sub_left_inj.mp (borelElemEnd_injective Fq a b hab hii h'))
  · intro ⟨φ, hφ⟩
    obtain ⟨c, hc⟩ := exists_borelElemEnd_of_mem_parabolic Fq a b hab hb hii hφ
    obtain ⟨c', hc'⟩ := exists_borelElemEnd_of_mem_parabolic Fq a b hab hb hii
      ((parabolicSubgroup _).inv_mem hφ)
    have hmul : (1 + c) * (1 + c') = 1 := by
      have hid := congrArg (· - 𝟙 (intervalBiprod Fq n a b hab)) φ.asIso.hom_inv_id
      have h1 : φ.asIso.hom = 𝟙 _ + borelElemEnd Fq a b hab hii c := eq_add_of_sub_eq' hc
      have h2 : φ.asIso.inv = 𝟙 _ + borelElemEnd Fq a b hab hii c' := by
        rw [← aut_inv_asIso_hom]; exact eq_add_of_sub_eq' hc'
      rw [h1, h2] at hid
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp, Category.comp_id,
        borelElemEnd_comp_same, add_assoc, ← borelElemEnd_add, add_sub_cancel_left,
        sub_self] at hid
      have hz := borelElemEnd_injective Fq a b hab hii
        (hid.trans (borelElemEnd_zero Fq a b hab hii).symm)
      linear_combination hz
    refine ⟨⟨1 + c, 1 + c', hmul, mul_comm (1 + c) (1 + c') ▸ hmul⟩,
      Subtype.ext (Aut.ext (Iso.ext ?_))⟩
    change (borelDiagAut a b hab hii ⟨1 + c, 1 + c', hmul, _⟩).asIso.hom = φ.asIso.hom
    rw [borelDiagAut_asIso_hom, Units.val_mk, add_sub_cancel_left]
    exact (eq_add_of_sub_eq' hc).symm

theorem borelDiagParabolicEquiv_symm_asIso_hom {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {i : Fin l} (hii : b i = a i) (u : Fqˣ) :
    ((borelDiagParabolicEquiv a b hab hb hii).symm u :
        Aut (intervalBiprod Fq n a b hab)).asIso.hom =
      𝟙 _ + borelElemEnd Fq a b hab hii (u.1 - 1) := by
  dsimp only [borelDiagParabolicEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply]
  exact borelDiagAut_asIso_hom a b hab hii u

private noncomputable def borelOffDiagAut {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hne : i ≠ k)
    (hki : b k = a i) (y : Multiplicative Fq) : Aut (intervalBiprod Fq n a b hab) :=
  Aut.of
    { hom := 𝟙 _ + borelElemEnd Fq a b hab hki y.toAdd
      inv := 𝟙 _ + borelElemEnd Fq a b hab hki (-y.toAdd)
      hom_inv_id := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
          Category.comp_id, borelElemEnd_comp_of_ne Fq a b hab hki hki hne, add_zero,
          add_assoc, ← borelElemEnd_add, add_neg_cancel, borelElemEnd_zero]
      inv_hom_id := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
          Category.comp_id, borelElemEnd_comp_of_ne Fq a b hab hki hki hne, add_zero,
          add_assoc, ← borelElemEnd_add, neg_add_cancel, borelElemEnd_zero] }

private lemma borelOffDiagAut_asIso_hom {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hne : i ≠ k)
    (hki : b k = a i) (y : Multiplicative Fq) :
    (borelOffDiagAut a b hab hne hki y).asIso.hom =
      𝟙 _ + borelElemEnd Fq a b hab hki y.toAdd :=
  rfl

private noncomputable def borelOffDiagParabolicHom {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hne : i ≠ k)
    (hki : b k = a i) :
    Multiplicative Fq →* parabolicSubgroup (borelIntervalSocle Fq n a b hab i) where
  toFun y := ⟨borelOffDiagAut a b hab hne hki y, by
    rw [mem_parabolicSubgroup_iff, borelOffDiagAut_asIso_hom, add_sub_cancel_left]
    exact range_borelElemEnd_le Fq a b hab hki _⟩
  map_one' := Subtype.ext <| Aut.ext <| Iso.ext <| by
    change (borelOffDiagAut a b hab hne hki 1).asIso.hom = (1 : Aut _).asIso.hom
    rw [borelOffDiagAut_asIso_hom, aut_one_asIso_hom, toAdd_one, borelElemEnd_zero, add_zero]
  map_mul' y₁ y₂ := Subtype.ext <| Aut.ext <| Iso.ext <| by
    change (borelOffDiagAut a b hab hne hki (y₁ * y₂)).asIso.hom =
      (borelOffDiagAut a b hab hne hki y₁ * borelOffDiagAut a b hab hne hki y₂).asIso.hom
    rw [aut_mul_asIso_hom, borelOffDiagAut_asIso_hom, borelOffDiagAut_asIso_hom,
      borelOffDiagAut_asIso_hom]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp, Category.comp_id,
      borelElemEnd_comp_of_ne Fq a b hab hki hki hne, add_zero, add_assoc,
      ← borelElemEnd_add, toAdd_mul, add_comm y₁.toAdd y₂.toAdd]

/-- **Lemma 5.4 isomorphism (off-diagonal case `b k = a i` with `i ≠ k`)**:
`P_{G_i} ≃* Multiplicative Fq`. -/
noncomputable def borelOffDiagParabolicEquiv {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {k i : Fin l} (hne : i ≠ k) (hki : b k = a i) :
    parabolicSubgroup (borelIntervalSocle Fq n a b hab i) ≃* Multiplicative Fq := by
  refine MulEquiv.symm
    (MulEquiv.ofBijective (borelOffDiagParabolicHom a b hab hne hki) ⟨?_, ?_⟩)
  · intro y₁ y₂ h
    have h' : (borelOffDiagAut a b hab hne hki y₁).asIso.hom - 𝟙 _ =
        (borelOffDiagAut a b hab hne hki y₂).asIso.hom - 𝟙 _ :=
      congrArg (fun g : parabolicSubgroup (borelIntervalSocle Fq n a b hab i) ↦
        g.1.asIso.hom - 𝟙 _) h
    rw [borelOffDiagAut_asIso_hom, borelOffDiagAut_asIso_hom, add_sub_cancel_left,
      add_sub_cancel_left] at h'
    exact Multiplicative.toAdd.injective (borelElemEnd_injective Fq a b hab hki h')
  · intro ⟨φ, hφ⟩
    obtain ⟨c, hc⟩ := exists_borelElemEnd_of_mem_parabolic Fq a b hab hb hki hφ
    refine ⟨Multiplicative.ofAdd c, Subtype.ext (Aut.ext (Iso.ext ?_))⟩
    change (borelOffDiagAut a b hab hne hki (Multiplicative.ofAdd c)).asIso.hom = φ.asIso.hom
    rw [borelOffDiagAut_asIso_hom, toAdd_ofAdd]
    exact (eq_add_of_sub_eq' hc).symm

theorem borelOffDiagParabolicEquiv_symm_asIso_hom {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {k i : Fin l} (hne : i ≠ k) (hki : b k = a i) (y : Multiplicative Fq) :
    ((borelOffDiagParabolicEquiv a b hab hb hne hki).symm y :
        Aut (intervalBiprod Fq n a b hab)).asIso.hom =
      𝟙 _ + borelElemEnd Fq a b hab hki y.toAdd := by
  dsimp only [borelOffDiagParabolicEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply]
  exact borelOffDiagAut_asIso_hom a b hab hne hki y

/-- Conjugation action of the diagonal parabolic subgroup `P_{G_i}` (`b i = a i`) on the
off-diagonal parabolic subgroup `P_{G_j}` (`b i = a j`, `i ≠ j`) scales the additive coordinate by
`u`. -/
theorem borelDiag_conj_offDiag {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {i j : Fin l} (hij : i ≠ j) (hii : b i = a i) (hij' : b i = a j)
    (u : Fqˣ) (y : Multiplicative Fq) :
    let δ := (borelDiagParabolicEquiv a b hab hb hii).symm
    let τ := (borelOffDiagParabolicEquiv a b hab hb hij.symm hij').symm
    ((δ u : Aut (intervalBiprod Fq n a b hab))⁻¹ * (τ y : Aut _) * (δ u : Aut _)) =
      (τ (Multiplicative.ofAdd (u.1 * y.toAdd)) : Aut _) := by
  apply Aut.ext; apply Iso.ext
  have hinv : ((borelDiagParabolicEquiv a b hab hb hii).symm u :
        Aut (intervalBiprod Fq n a b hab))⁻¹.asIso.hom =
      ((borelDiagParabolicEquiv a b hab hb hii).symm u⁻¹ :
        Aut (intervalBiprod Fq n a b hab)).asIso.hom := by
    rw [← Subgroup.coe_inv, ← map_inv]
  rw [aut_mul_asIso_hom, aut_mul_asIso_hom, hinv,
    borelDiagParabolicEquiv_symm_asIso_hom a b hab hb hii u,
    borelOffDiagParabolicEquiv_symm_asIso_hom a b hab hb hij.symm hij' y,
    borelDiagParabolicEquiv_symm_asIso_hom a b hab hb hii u⁻¹,
    borelOffDiagParabolicEquiv_symm_asIso_hom a b hab hb hij.symm hij'
      (Multiplicative.ofAdd (u.1 * y.toAdd)),
    toAdd_ofAdd]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp, Category.comp_id,
    borelElemEnd_comp_of_ne Fq a b hab hij' hii hij.symm, add_zero, borelElemEnd_comp_same]
  have h1' : borelElemEnd Fq a b hab hii (u.1 - 1) ≫ borelElemEnd Fq a b hab hij' y.toAdd =
      borelElemEnd Fq a b hab hij' ((u.1 - 1) * y.toAdd) := by
    rw [borelElemEnd_def Fq a b hab hii, borelElemEnd_def Fq a b hab hij',
      borelElemEnd_def Fq a b hab hij']
    simp only [Category.assoc]
    rw [← Category.assoc (intervalBiprodι Fq a b hab i), intervalBiprodι_π_self, Category.id_comp,
      ← Category.assoc _ (intervalHom _ _ _ _ _ y.toAdd), intervalHom_comp_eq_of_mem]
  have h1 : borelElemEnd Fq a b hab hij' y.toAdd +
      borelElemEnd Fq a b hab hii (u.1 - 1) ≫ borelElemEnd Fq a b hab hij' y.toAdd =
      borelElemEnd Fq a b hab hij' (u.1 * y.toAdd) := by
    rw [h1', ← borelElemEnd_add, show y.toAdd + (u.1 - 1) * y.toAdd = u.1 * y.toAdd by ring]
  have h2 : borelElemEnd Fq a b hab hii (u.1 - 1) + borelElemEnd Fq a b hab hii (u⁻¹.1 - 1) +
      borelElemEnd Fq a b hab hii ((u.1 - 1) * (u⁻¹.1 - 1)) = 0 := by
    rw [← borelElemEnd_add, ← borelElemEnd_add]
    rw [show (u.1 - 1) + (u⁻¹.1 - 1) + (u.1 - 1) * (u⁻¹.1 - 1) = u.1 * u⁻¹.1 - 1 by ring]
    simp
  calc 𝟙 _ + borelElemEnd Fq a b hab hii (u.1 - 1) +
          (borelElemEnd Fq a b hab hij' y.toAdd +
            borelElemEnd Fq a b hab hii (u.1 - 1) ≫ borelElemEnd Fq a b hab hij' y.toAdd) +
          (borelElemEnd Fq a b hab hii (u⁻¹.1 - 1) +
            borelElemEnd Fq a b hab hii ((u.1 - 1) * (u⁻¹.1 - 1)))
      = 𝟙 _ + (borelElemEnd Fq a b hab hij' y.toAdd +
            borelElemEnd Fq a b hab hii (u.1 - 1) ≫ borelElemEnd Fq a b hab hij' y.toAdd) +
          (borelElemEnd Fq a b hab hii (u.1 - 1) + borelElemEnd Fq a b hab hii (u⁻¹.1 - 1) +
            borelElemEnd Fq a b hab hii ((u.1 - 1) * (u⁻¹.1 - 1))) := by abel
    _ = 𝟙 _ + borelElemEnd Fq a b hab hij' (u.1 * y.toAdd) := by rw [h1, h2, add_zero]

/-- **Lemma 5.4 (normality)**: when `a` is injective, the parabolic subgroup `P_{G_i}` of each
socle summand `G_i ≅ F_{a_i, a_i}` is a normal subgroup of `Aut F`. -/
theorem normal_parabolicSubgroup_borelIntervalSocle {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) (ha : Function.Injective a) (i : Fin l) :
    (parabolicSubgroup (borelIntervalSocle Fq n a b hab i)).Normal := by
  refine ⟨fun φ hφ g ↦ ?_⟩
  let G := borelIntervalSocle Fq n a b hab i
  have hRange : AddSubfunctor.range (G.ι ≫ g.asIso.hom) = AddSubfunctor.map g.asIso.hom G := by
    ext N y
    simp only [AddSubfunctor.mem_range, AddFunctorCat.hom_comp_app_apply, AddSubfunctor.mem_map]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩⟩
  have heMap : G.toFunctor ≅ (AddSubfunctor.map g.asIso.hom G).toFunctor :=
    AddSubfunctor.rangeIsoOfMono (G.ι ≫ g.asIso.hom) ≪≫
      eqToIso (congrArg AddSubfunctor.toFunctor hRange)
  have hAtom : IsAtom (AddSubfunctor.map g.asIso.hom G) := by
    rw [AddSubfunctor.isAtom_iff_simple_toFunctor]
    have := simple_intervalFunctor_diag Fq n (a i)
    exact Simple.of_iso (heMap.symm ≪≫ borelIntervalSocleIso Fq n a b hab i)
  obtain ⟨k, hk⟩ := eq_borelIntervalSocle_of_isAtom hab ha hAtom
  have heEq : (AddSubfunctor.map g.asIso.hom G).toFunctor ≅
      (borelIntervalSocle Fq n a b hab k).toFunctor :=
    eqToIso (congrArg AddSubfunctor.toFunctor hk)
  have hIso : intervalFunctor Fq n (a i) (a i) le_rfl ≅
      intervalFunctor Fq n (a k) (a k) le_rfl :=
    (borelIntervalSocleIso Fq n a b hab i).symm ≪≫ heMap ≪≫ heEq ≪≫
      borelIntervalSocleIso Fq n a b hab k
  have hki : i = k := ha ((nonempty_intervalFunctor_iso_iff Fq n le_rfl le_rfl).mp ⟨hIso⟩).1
  subst hki
  exact hk ▸ (conj_parabolicSubgroup g G φ).mpr hφ

/-- **Lemma 5.4 (diagonal case `i = j`)**: if `b` is injective and `b i = a i`, then
`parabolicSubgroup (borelIntervalSocle Fq n a b hab i) ≃* Fqˣ`. -/
noncomputable def parabolicSubgroup_borelIntervalSocle_eq_mulEquiv
    {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ} {a b : Fin l → Fin n}
    (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b) {i : Fin l} (hii : b i = a i) :
    parabolicSubgroup (borelIntervalSocle Fq n a b hab i) ≃* Fqˣ :=
  borelDiagParabolicEquiv a b hab hb hii

/-- **Lemma 5.4 (off-diagonal case `i ≠ j`)**: if `b` is injective, `i ≠ j`, and `b j = a i`, then
`parabolicSubgroup (borelIntervalSocle Fq n a b hab i) ≃* Multiplicative Fq`. -/
noncomputable def parabolicSubgroup_borelIntervalSocle_ne_mulEquiv
    {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ} {a b : Fin l → Fin n}
    (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b) {i j : Fin l}
    (hij : i ≠ j) (hji : b j = a i) :
    parabolicSubgroup (borelIntervalSocle Fq n a b hab i) ≃* Multiplicative Fq :=
  borelOffDiagParabolicEquiv a b hab hb hij hji

/-- When `a i ∉ Set.range b`, `parabolicSubgroup (borelIntervalSocle Fq n a b hab i) = ⊥`. -/
theorem parabolicSubgroup_borelIntervalSocle_eq_bot_of_notMem
    {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ} {a b : Fin l → Fin n}
    (hab : ∀ t : Fin l, a t ≤ b t) {i : Fin l} (hnot : ∀ k : Fin l, b k ≠ a i) :
    parabolicSubgroup (borelIntervalSocle Fq n a b hab i) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Subgroup.mem_bot]
  apply Aut.ext; apply Iso.ext
  rw [aut_one_asIso_hom, ← sub_eq_zero]
  let m := intervalSocleHom Fq n (hab i) ≫ intervalBiprodι Fq a b hab i
  have : Mono m := mono_comp _ _
  let G := AddSubfunctor.range m
  have hle : AddSubfunctor.range (φ.asIso.hom - 𝟙 (intervalBiprod Fq n a b hab)) ≤ G := by
    dsimp only [G]
    rw [← borelIntervalSocle_def Fq n a b hab i]
    exact hφ
  let θ := G.lift (φ.asIso.hom - 𝟙 (intervalBiprod Fq n a b hab)) hle ≫
    (AddSubfunctor.rangeIsoOfMono m).inv
  have hθ0 := intervalBiprod_hom_to_diag_of_notMem hab hnot θ
  have hm : (AddSubfunctor.rangeIsoOfMono m).inv ≫ m = G.ι := by
    rw [Iso.inv_comp_eq]; exact (AddSubfunctor.rangeIsoOfMono_hom_ι m).symm
  calc φ.asIso.hom - 𝟙 (intervalBiprod Fq n a b hab) = θ ≫ m := by
        dsimp only [θ]; rw [Category.assoc, hm, G.lift_ι]
    _ = 0 := by rw [hθ0, zero_comp]

end Papers.arxiv_2603_26368
