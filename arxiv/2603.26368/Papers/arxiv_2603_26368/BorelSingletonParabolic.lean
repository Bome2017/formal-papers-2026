module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelSingletonSplit

/-!
# Parabolic Subgroup Splitting for Singleton Extensions

Parabolic subgroup characterizations `parabolic_castAdd_iff` and `parabolic_natAdd_iff` under
`borelSingletonSplitMulEquiv` (`arXiv:2603.26368v1`, Section 5.2, lines 772–778) under standard
Lean axioms.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 772–778).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe u

section SingletonParabolic

private lemma extInjSing_eq_intervalSocle_natAdd {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) (j : Fin r) :
    intervalSocleHom Fq n (singletonExtLE hab' c (Fin.natAdd k j)) ≫
        intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) =
      eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j)
          (singletonExtLeft_natAdd a' c j) le_rfl le_rfl) ≫
        extInjSing Fq a' b' hab' c j := by
  rw [extInjSing_def]
  have hcell : ∀ {G : BorelFunctorCat Fq n} {x₁ x₂ y₁ y₂ : Fin n} (hx : x₁ = x₂) (hy : y₁ = y₂)
      (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) (ι : intervalFunctor Fq n x₁ y₁ h₁ ⟶ G),
      intervalSocleHom Fq n h₁ ≫ ι =
        eqToHom (intervalFunctor_eq n hx hx le_rfl le_rfl) ≫
          intervalSocleHom Fq n h₂ ≫ eqToHom (intervalFunctor_eq n hx.symm hy.symm h₂ h₁) ≫ ι := by
    intro G x₁ x₂ y₁ y₂ hx hy h₁ h₂ ι; cases hx; cases hy; simp
  have h1 := hcell (singletonExtLeft_natAdd a' c j) (singletonExtRight_natAdd b' c j)
    (singletonExtLE hab' c (Fin.natAdd k j)) le_rfl
    (intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) (Fin.natAdd k j))
  have hid : intervalSocleHom Fq n (le_refl (c j)) =
      𝟙 (intervalFunctor Fq n (c j) (c j) le_rfl) := by
    rw [intervalSocleHom_def, intervalHom_one_self]
  simpa [hid, Category.assoc] using h1

private lemma borelSingletonSplitMulEquiv_symm_fst {Fq : Type u} [Field Fq] [Finite Fq]
    {n k r : ℕ} {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (g : Aut (intervalBiprod Fq n a' b' hab')) :
    ((borelSingletonSplitMulEquiv a' b' hab' c hc hdisj).symm (g, 1)).asIso.hom =
      extProjMain Fq a' b' hab' c ≫ g.asIso.hom ≫ extInjMain Fq a' b' hab' c +
        ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j := by
  rw [borelSingletonSplitMulEquiv_symm_asIso_hom]
  simp [map_one]

private lemma borelSingletonSplitMulEquiv_symm_mulSingle {Fq : Type u} [Field Fq] [Finite Fq]
    {n k r : ℕ} {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (j : Fin r) (u : Fqˣ) :
    ((borelSingletonSplitMulEquiv a' b' hab' c hc hdisj).symm (1, Pi.mulSingle j u)).asIso.hom -
        𝟙 _ =
      borelElemEnd Fq (singletonExtLeft a' c) (singletonExtRight b' c) (singletonExtLE hab' c)
        (show singletonExtRight b' c (Fin.natAdd k j) = singletonExtLeft a' c (Fin.natAdd k j) by
          rw [singletonExtLeft_natAdd, singletonExtRight_natAdd]) (u.1 - 1) := by
  classical
  have hL : ((borelSingletonSplitMulEquiv a' b' hab' c hc hdisj).symm
      (1, Pi.mulSingle j u)).asIso.hom - 𝟙 _ =
      extProjSing Fq a' b' hab' c j ≫
        (((intervalAutMulEquiv Fq n (le_refl (c j))).symm u).asIso.hom - 𝟙 _) ≫
        extInjSing Fq a' b' hab' c j := by
    rw [borelSingletonSplitMulEquiv_symm_asIso_hom]
    conv_lhs => arg 2; rw [← ext_id_decomp Fq a' b' hab' c]
    rw [aut_one_asIso_hom, Category.id_comp]
    have hsum : ∑ j' : Fin r, extProjSing Fq a' b' hab' c j' ≫
        ((intervalAutMulEquiv Fq n (le_refl (c j'))).symm
          (Pi.mulSingle (M := fun _ : Fin r ↦ Fqˣ) j u j')).asIso.hom ≫
        extInjSing Fq a' b' hab' c j' -
        ∑ j' : Fin r, extProjSing Fq a' b' hab' c j' ≫ extInjSing Fq a' b' hab' c j' =
        ∑ j' : Fin r, extProjSing Fq a' b' hab' c j' ≫
          (((intervalAutMulEquiv Fq n (le_refl (c j'))).symm
            (Pi.mulSingle (M := fun _ : Fin r ↦ Fqˣ) j u j')).asIso.hom - 𝟙 _) ≫
          extInjSing Fq a' b' hab' c j' := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      simp [Preadditive.sub_comp, Preadditive.comp_sub]
    have hsub_eq (x y z : singletonExtFunctor Fq n a' b' hab' c ⟶
        singletonExtFunctor Fq n a' b' hab' c) : (x + y) - (x + z) = y - z := by abel
    rw [hsub_eq, hsum, Finset.sum_eq_single j]
    · rw [Pi.mulSingle_eq_same]
    · intro j' _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one, aut_one_asIso_hom, sub_self, zero_comp, comp_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hL, intervalAutMulEquiv_symm_asIso_hom (le_refl (c j)) u,
    ← intervalHom_one_self (le_refl (c j)), ← intervalHomEquiv_apply, ← intervalHomEquiv_apply,
    ← map_sub, intervalHomEquiv_apply, borelElemEnd_def, extProjSing_def, extInjSing_def]
  let πj := intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
    (singletonExtLE hab' c) (Fin.natAdd k j)
  let ιj := intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
    (singletonExtLE hab' c) (Fin.natAdd k j)
  have hcell : ∀ {G : BorelFunctorCat Fq n} {x₁ y₁ x₂ : Fin n} (hx : x₁ = x₂) (hy : y₁ = x₂)
      (h₁ : x₁ ≤ y₁) (hmem₁ : x₁ ≤ x₁ ∧ x₁ ≤ y₁ ∧ y₁ ≤ y₁) (c₀ : Fq)
      (π : G ⟶ intervalFunctor Fq n x₁ y₁ h₁) (ι : intervalFunctor Fq n x₁ y₁ h₁ ⟶ G),
      (π ≫ eqToHom (intervalFunctor_eq n hx hy h₁ le_rfl)) ≫
        intervalHom Fq n le_rfl le_rfl ⟨le_rfl, le_rfl, le_rfl⟩ c₀ ≫
        (eqToHom (intervalFunctor_eq n hx.symm hy.symm le_rfl h₁) ≫ ι) =
      π ≫ intervalHom Fq n h₁ h₁ hmem₁ c₀ ≫ ι := by
    intro G x₁ y₁ x₂ hx hy h₁ hmem₁ c₀ π ι; cases hx; cases hy; simp
  have hmem₁ : singletonExtLeft a' c (Fin.natAdd k j) ≤
        singletonExtLeft a' c (Fin.natAdd k j) ∧
      singletonExtLeft a' c (Fin.natAdd k j) ≤ singletonExtRight b' c (Fin.natAdd k j) ∧
      singletonExtRight b' c (Fin.natAdd k j) ≤ singletonExtRight b' c (Fin.natAdd k j) :=
    ⟨le_rfl, singletonExtLE hab' c (Fin.natAdd k j), le_rfl⟩
  exact hcell (singletonExtLeft_natAdd a' c j) (singletonExtRight_natAdd b' c j)
    (singletonExtLE hab' c (Fin.natAdd k j)) hmem₁ (u.1 - 1) πj ιj

private lemma extInjSing_eq_one_of_parabolic_vanish {Fq : Type u} [Field Fq] [Finite Fq]
    {n k r : ℕ} {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    {φ : Aut (singletonExtFunctor Fq n a' b' hab' c)}
    {t : Fin (k + r)}
    (hφ : φ ∈ parabolicSubgroup
      (borelIntervalSocle Fq n (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) t))
    (j : Fin r)
    (hm : (intervalSocleHom Fq n (singletonExtLE hab' c t) ≫
      intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) t) ≫ extProjSing Fq a' b' hab' c j = 0) :
    (borelSingletonSplitMulEquiv a' b' hab' c hc hdisj φ).2 j = 1 := by
  apply (intervalAutMulEquiv Fq n (le_refl (c j))).symm.injective
  apply Aut.ext; apply Iso.ext
  rw [borelSingletonSplitMulEquiv_snd_asIso_hom, map_one, aut_one_asIso_hom, ← sub_eq_zero]
  have hsub : extInjSing Fq a' b' hab' c j ≫ φ.asIso.hom ≫ extProjSing Fq a' b' hab' c j -
      𝟙 (intervalFunctor Fq n (c j) (c j) le_rfl) =
      extInjSing Fq a' b' hab' c j ≫ (φ.asIso.hom - 𝟙 _) ≫ extProjSing Fq a' b' hab' c j := by
    simp [Preadditive.sub_comp, Preadditive.comp_sub, extInjSing_projSing_self]
  rw [hsub]
  apply AddFunctorCat.hom_ext_basicGen; apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext; intro x
  rw [AddFunctorCat.hom_zero_app_apply, AddFunctorCat.hom_comp_app_apply,
    AddFunctorCat.hom_comp_app_apply]
  have hx : ((φ.asIso.hom - 𝟙 _).hom.app _) ((extInjSing Fq a' b' hab' c j).hom.app _ x) ∈
      (borelIntervalSocle Fq n (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) t).obj _ :=
    hφ _ (AddSubfunctor.mem_range.mpr ⟨_, rfl⟩)
  rw [borelIntervalSocle_def] at hx
  obtain ⟨z, hz⟩ := AddSubfunctor.mem_range.mp hx
  rw [← hz, ← AddFunctorCat.hom_comp_app_apply, hm, AddFunctorCat.hom_zero_app_apply]

/-- Parabolic subgroup membership for a main-summand index `Fin.castAdd r i` under
`borelSingletonSplitMulEquiv`. -/
theorem parabolic_castAdd_iff {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (i : Fin k) (φ : Aut (singletonExtFunctor Fq n a' b' hab' c)) :
    φ ∈ parabolicSubgroup
        (borelIntervalSocle Fq n (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.castAdd r i)) ↔
      (borelSingletonSplitMulEquiv a' b' hab' c hc hdisj φ).1 ∈
          parabolicSubgroup (borelIntervalSocle Fq n a' b' hab' i) ∧
        (borelSingletonSplitMulEquiv a' b' hab' c hc hdisj φ).2 = 1 := by
  let e := borelSingletonSplitMulEquiv (Fq := Fq) a' b' hab' c hc hdisj
  let m := intervalSocleHom Fq n (singletonExtLE hab' c (Fin.castAdd r i)) ≫
    intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) (Fin.castAdd r i)
  let m' := intervalSocleHom Fq n (hab' i) ≫ intervalBiprodι Fq a' b' hab' i
  have ha : singletonExtLeft a' c (Fin.castAdd r i) = a' i := singletonExtLeft_castAdd a' c i
  have hb : singletonExtRight b' c (Fin.castAdd r i) = b' i := singletonExtRight_castAdd b' c i
  have hm_eq : m =
      eqToHom (intervalFunctor_eq n ha ha le_rfl le_rfl) ≫ m' ≫ extInjMain Fq a' b' hab' c := by
    dsimp only [m, m']
    rw [Category.assoc, intervalBiprodι_extInjMain]
    have hcell : ∀ {G : BorelFunctorCat Fq n} {x₁ x₂ y₁ y₂ : Fin n} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) (ι : intervalFunctor Fq n x₁ y₁ h₁ ⟶ G),
        intervalSocleHom Fq n h₁ ≫ ι =
          eqToHom (intervalFunctor_eq n hx hx le_rfl le_rfl) ≫
            intervalSocleHom Fq n h₂ ≫
              eqToHom (intervalFunctor_eq n hx.symm hy.symm h₂ h₁) ≫ ι := by
      intro G x₁ x₂ y₁ y₂ hx hy h₁ h₂ ι; cases hx; cases hy; simp
    simpa [Category.assoc] using
      hcell ha hb (singletonExtLE hab' c (Fin.castAdd r i)) (hab' i)
        (intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.castAdd r i))
  have hm_projMain : m ≫ extProjMain Fq a' b' hab' c =
      eqToHom (intervalFunctor_eq n ha ha le_rfl le_rfl) ≫ m' := by
    rw [hm_eq, Category.assoc, Category.assoc, extInjMain_projMain, Category.comp_id]
  have hm_projSing (j : Fin r) : m ≫ extProjSing Fq a' b' hab' c j = 0 := by
    rw [hm_eq, Category.assoc, Category.assoc, extInjMain_projSing, comp_zero, comp_zero]
  constructor
  · intro hφ
    refine ⟨fun M y hy ↦ ?_, funext fun j ↦
      extInjSing_eq_one_of_parabolic_vanish hab' hc hdisj hφ j (hm_projSing j)⟩
    obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    have hx : ((φ.asIso.hom - 𝟙 _).hom.app M) ((extInjMain Fq a' b' hab' c).hom.app M x) ∈
        (borelIntervalSocle Fq n (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.castAdd r i)).obj M :=
      hφ M (AddSubfunctor.mem_range.mpr ⟨_, rfl⟩)
    rw [borelIntervalSocle_def] at hx ⊢
    obtain ⟨z, hz⟩ := AddSubfunctor.mem_range.mp hx
    have heq : (extInjMain Fq a' b' hab' c ≫ (φ.asIso.hom - 𝟙 _) ≫
        extProjMain Fq a' b' hab' c).hom.app M x =
        m'.hom.app M ((eqToHom (intervalFunctor_eq n ha ha le_rfl le_rfl)).hom.app M z) := by
      rw [AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_comp_app_apply]
      change (extProjMain Fq a' b' hab' c).hom.app M
          ((φ.asIso.hom - 𝟙 _).hom.app M ((extInjMain Fq a' b' hab' c).hom.app M x)) = _
      rw [← hz, ← AddFunctorCat.hom_comp_app_apply, hm_projMain, AddFunctorCat.hom_comp_app_apply]
    have hid : extInjMain Fq a' b' hab' c ≫ (φ.asIso.hom - 𝟙 _) ≫ extProjMain Fq a' b' hab' c =
        (e φ).1.asIso.hom - 𝟙 _ := by
      simp [Preadditive.comp_sub, Preadditive.sub_comp, extInjMain_projMain, e,
        borelSingletonSplitMulEquiv_fst_asIso_hom]
    rw [← hid, heq]
    exact AddSubfunctor.mem_range.mpr ⟨_, rfl⟩
  · rintro ⟨hφ1, hφ2⟩ M y hy
    obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    have hsplit : φ.asIso.hom - 𝟙 _ =
        extProjMain Fq a' b' hab' c ≫ ((e φ).1.asIso.hom - 𝟙 _) ≫ extInjMain Fq a' b' hab' c := by
      let ψ := (e φ).1
      have hsymm : φ = e.symm (ψ, 1) := by
        rw [← hφ2]
        exact (e.symm_apply_apply φ).symm
      rw [hsymm, borelSingletonSplitMulEquiv_symm_fst]
      change _ = extProjMain Fq a' b' hab' c ≫ ((e (e.symm (ψ, 1))).1.asIso.hom - 𝟙 _) ≫
        extInjMain Fq a' b' hab' c
      rw [e.apply_symm_apply]
      conv_lhs => arg 2; rw [← ext_id_decomp Fq a' b' hab' c]
      simp only [Preadditive.comp_sub, Preadditive.sub_comp]
      abel
    have hx : ((e φ).1.asIso.hom - 𝟙 _).hom.app M ((extProjMain Fq a' b' hab' c).hom.app M x) ∈
        (borelIntervalSocle Fq n a' b' hab' i).obj M :=
      hφ1 M (AddSubfunctor.mem_range.mpr ⟨_, rfl⟩)
    rw [borelIntervalSocle_def] at hx ⊢
    obtain ⟨z, hz⟩ := AddSubfunctor.mem_range.mp hx
    rw [hsplit, AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_comp_app_apply, ← hz,
      ← AddFunctorCat.hom_comp_app_apply]
    have hm_eq' : m' ≫ extInjMain Fq a' b' hab' c =
        eqToHom (intervalFunctor_eq n ha.symm ha.symm le_rfl le_rfl) ≫ m := by
      rw [hm_eq, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hm_eq', AddFunctorCat.hom_comp_app_apply]
    exact AddSubfunctor.mem_range.mpr ⟨_, rfl⟩

/-- Parabolic subgroup membership for a singleton-summand index `Fin.natAdd k j` under
`borelSingletonSplitMulEquiv`. -/
theorem parabolic_natAdd_iff {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (j : Fin r) (φ : Aut (singletonExtFunctor Fq n a' b' hab' c)) :
    φ ∈ parabolicSubgroup
        (borelIntervalSocle Fq n (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j)) ↔
      (borelSingletonSplitMulEquiv a' b' hab' c hc hdisj φ).1 = 1 ∧
        ∀ j' : Fin r, j' ≠ j →
          (borelSingletonSplitMulEquiv a' b' hab' c hc hdisj φ).2 j' = 1 := by
  let e := borelSingletonSplitMulEquiv (Fq := Fq) a' b' hab' c hc hdisj
  let m := intervalSocleHom Fq n (singletonExtLE hab' c (Fin.natAdd k j)) ≫
    intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) (Fin.natAdd k j)
  have hm_eq : m =
      eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j)
          (singletonExtLeft_natAdd a' c j) le_rfl le_rfl) ≫
        extInjSing Fq a' b' hab' c j :=
    extInjSing_eq_intervalSocle_natAdd a' b' hab' c j
  have hm_projMain : m ≫ extProjMain Fq a' b' hab' c = 0 := by
    rw [hm_eq, Category.assoc, extInjSing_projMain, comp_zero]
  have hm_projSing (j' : Fin r) (hne : j' ≠ j) : m ≫ extProjSing Fq a' b' hab' c j' = 0 := by
    rw [hm_eq, Category.assoc, extInjSing_projSing_ne Fq a' b' hab' c hne.symm, comp_zero]
  constructor
  · intro hφ
    refine ⟨Aut.ext <| Iso.ext ?_, fun j' hj' ↦
      extInjSing_eq_one_of_parabolic_vanish hab' hc hdisj hφ j' (hm_projSing j' hj')⟩
    rw [aut_one_asIso_hom, ← sub_eq_zero]
    have hsub : (e φ).1.asIso.hom - 𝟙 (intervalBiprod Fq n a' b' hab') =
        extInjMain Fq a' b' hab' c ≫ (φ.asIso.hom - 𝟙 _) ≫ extProjMain Fq a' b' hab' c := by
      simp [Preadditive.sub_comp, Preadditive.comp_sub, extInjMain_projMain, e,
        borelSingletonSplitMulEquiv_fst_asIso_hom]
    rw [hsub]
    apply AddFunctorCat.hom_ext_basicGen; apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext; intro x
    rw [AddFunctorCat.hom_zero_app_apply, AddFunctorCat.hom_comp_app_apply,
      AddFunctorCat.hom_comp_app_apply]
    have hx : ((φ.asIso.hom - 𝟙 _).hom.app _) ((extInjMain Fq a' b' hab' c).hom.app _ x) ∈
        (borelIntervalSocle Fq n (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j)).obj _ :=
      hφ _ (AddSubfunctor.mem_range.mpr ⟨_, rfl⟩)
    rw [borelIntervalSocle_def] at hx
    obtain ⟨z, hz⟩ := AddSubfunctor.mem_range.mp hx
    rw [← hz, ← AddFunctorCat.hom_comp_app_apply, hm_projMain, AddFunctorCat.hom_zero_app_apply]
  · rintro ⟨h1, h2⟩
    have hu : e φ = (1, Pi.mulSingle j ((e φ).2 j)) := Prod.ext h1 <| funext fun j' ↦ by
      by_cases hjj : j' = j
      · subst hjj; simp only [Pi.mulSingle_eq_same]
      · simp only [Pi.mulSingle_eq_of_ne hjj]; exact h2 j' hjj
    have hφ : φ = e.symm (1, Pi.mulSingle j ((e φ).2 j)) := e.eq_symm_apply.mpr hu
    rw [hφ, mem_parabolicSubgroup_iff,
      borelSingletonSplitMulEquiv_symm_mulSingle hab' hc hdisj j ((e φ).2 j)]
    exact range_borelElemEnd_le Fq _ _ _ _ _

end SingletonParabolic

end Papers.arxiv_2603_26368
