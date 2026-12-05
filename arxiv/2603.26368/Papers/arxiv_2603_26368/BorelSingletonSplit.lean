module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelCriterion

/-!
# Automorphism Splitting for Singleton Extensions in `BorelFunctorCat`

Infrastructure for Corollary 5.6 (`arXiv:2603.26368v1`, Section 5.2, lines 772–778) under
standard Lean axioms:
1. `singletonExtFunctor Fq n a' b' hab' c`: the extended interval biproduct
   `F' ⊕ ⨁_{j : Fin r} F_{c_j, c_j}`.
2. Projection/inclusion block maps `extProjMain`, `extInjMain`, `extProjSing`, `extInjSing`.
3. `borelSingletonSplitMulEquiv`: canonical group isomorphism
   `Aut (F' ⊕ ⨁_{j : Fin r} F_{c_j, c_j}) ≃* Aut F' × (Fin r → Fqˣ)` when `c` is injective and
   disjoint from `range a' ∪ range b'`.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 772–778).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe u

section SingletonExtSetup

/-- Dependent equality helper for `intervalFunctor` endpoints. -/
theorem intervalFunctor_eq {Fq : Type u} [Field Fq] [Finite Fq] (n : ℕ)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ = i₂) (hj : j₁ = j₂) (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂) :
    intervalFunctor Fq n i₁ j₁ h₁ = intervalFunctor Fq n i₂ j₂ h₂ := by
  cases hi; cases hj; rfl

/-- Left endpoint tuple extending `a' : Fin k → Fin n` by singletons `c : Fin r → Fin n`. -/
def singletonExtLeft {n k r : ℕ} (a' : Fin k → Fin n) (c : Fin r → Fin n) :
    Fin (k + r) → Fin n :=
  Fin.addCases a' c

/-- Right endpoint tuple extending `b' : Fin k → Fin n` by singletons `c : Fin r → Fin n`. -/
def singletonExtRight {n k r : ℕ} (b' : Fin k → Fin n) (c : Fin r → Fin n) :
    Fin (k + r) → Fin n :=
  Fin.addCases b' c

lemma singletonExtLeft_castAdd {n k r : ℕ} (a' : Fin k → Fin n) (c : Fin r → Fin n) (i : Fin k) :
    singletonExtLeft a' c (Fin.castAdd r i) = a' i := by
  simp [singletonExtLeft]

lemma singletonExtLeft_natAdd {n k r : ℕ} (a' : Fin k → Fin n) (c : Fin r → Fin n) (j : Fin r) :
    singletonExtLeft a' c (Fin.natAdd k j) = c j := by
  simp [singletonExtLeft]

lemma singletonExtRight_castAdd {n k r : ℕ} (b' : Fin k → Fin n) (c : Fin r → Fin n) (i : Fin k) :
    singletonExtRight b' c (Fin.castAdd r i) = b' i := by
  simp [singletonExtRight]

lemma singletonExtRight_natAdd {n k r : ℕ} (b' : Fin k → Fin n) (c : Fin r → Fin n) (j : Fin r) :
    singletonExtRight b' c (Fin.natAdd k j) = c j := by
  simp [singletonExtRight]

/-- Order inequality `singletonExtLeft a' c t ≤ singletonExtRight b' c t`. -/
theorem singletonExtLE {n k r : ℕ} {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i)
    (c : Fin r → Fin n) :
    ∀ t : Fin (k + r), singletonExtLeft a' c t ≤ singletonExtRight b' c t :=
  Fin.addCases
    (fun i ↦ by rw [singletonExtLeft_castAdd, singletonExtRight_castAdd]; exact hab' i)
    (fun j ↦ by rw [singletonExtLeft_natAdd, singletonExtRight_natAdd])

/-- Interval biproduct `F' ⊕ ⨁_{j : Fin r} F_{c_j, c_j}`. -/
noncomputable abbrev singletonExtFunctor (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) :
    BorelFunctorCat Fq n :=
  intervalBiprod Fq n (singletonExtLeft a' c) (singletonExtRight b' c) (singletonExtLE hab' c)

theorem injective_singletonExtLeft {n k r : ℕ} {a' : Fin k → Fin n} {c : Fin r → Fin n}
    (ha' : Function.Injective a') (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i) :
    Function.Injective (singletonExtLeft a' c) := by
  intro t₁ t₂ h
  induction t₁ using Fin.addCases with
  | left i₁ =>
    induction t₂ using Fin.addCases with
    | left i₂ =>
      simp only [singletonExtLeft_castAdd] at h
      exact congrArg (Fin.castAdd r) (ha' h)
    | right j₂ =>
      simp only [singletonExtLeft_castAdd, singletonExtLeft_natAdd] at h
      exact absurd h.symm (hdisj i₁ j₂)
  | right j₁ =>
    induction t₂ using Fin.addCases with
    | left i₂ =>
      simp only [singletonExtLeft_natAdd, singletonExtLeft_castAdd] at h
      exact absurd h (hdisj i₂ j₁)
    | right j₂ =>
      simp only [singletonExtLeft_natAdd] at h
      exact congrArg (Fin.natAdd k) (hc h)

theorem injective_singletonExtRight {n k r : ℕ} {b' : Fin k → Fin n} {c : Fin r → Fin n}
    (hb' : Function.Injective b') (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ b' i) :
    Function.Injective (singletonExtRight b' c) :=
  injective_singletonExtLeft hb' hc hdisj

end SingletonExtSetup

section SingletonSplit

/-- Canonical projection from `singletonExtFunctor` onto `intervalBiprod Fq n a' b' hab'`. -/
noncomputable def extProjMain (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) :
    singletonExtFunctor Fq n a' b' hab' c ⟶ intervalBiprod Fq n a' b' hab' :=
  ∑ i : Fin k,
    intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.castAdd r i) ≫
      eqToHom (intervalFunctor_eq n (singletonExtLeft_castAdd a' c i)
        (singletonExtRight_castAdd b' c i) (singletonExtLE hab' c (Fin.castAdd r i)) (hab' i)) ≫
      intervalBiprodι Fq a' b' hab' i

/-- Canonical inclusion of `intervalBiprod Fq n a' b' hab'` into `singletonExtFunctor`. -/
noncomputable def extInjMain (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) :
    intervalBiprod Fq n a' b' hab' ⟶ singletonExtFunctor Fq n a' b' hab' c :=
  ∑ i : Fin k,
    intervalBiprodπ Fq a' b' hab' i ≫
      eqToHom (intervalFunctor_eq n (singletonExtLeft_castAdd a' c i).symm
        (singletonExtRight_castAdd b' c i).symm (hab' i)
        (singletonExtLE hab' c (Fin.castAdd r i))) ≫
      intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.castAdd r i)

/-- Canonical projection from `singletonExtFunctor` onto the `j`-th singleton summand. -/
noncomputable def extProjSing (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (j : Fin r) :
    singletonExtFunctor Fq n a' b' hab' c ⟶ intervalFunctor Fq n (c j) (c j) le_rfl :=
  intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) (Fin.natAdd k j) ≫
    eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j)
      (singletonExtRight_natAdd b' c j) (singletonExtLE hab' c (Fin.natAdd k j)) le_rfl)

/-- Canonical inclusion of the `j`-th singleton summand into `singletonExtFunctor`. -/
noncomputable def extInjSing (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (j : Fin r) :
    intervalFunctor Fq n (c j) (c j) le_rfl ⟶ singletonExtFunctor Fq n a' b' hab' c :=
  eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j).symm
      (singletonExtRight_natAdd b' c j).symm le_rfl (singletonExtLE hab' c (Fin.natAdd k j))) ≫
    intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) (Fin.natAdd k j)

theorem extProjSing_def (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (j : Fin r) :
    extProjSing Fq a' b' hab' c j =
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) ≫
        eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j)
          (singletonExtRight_natAdd b' c j) (singletonExtLE hab' c (Fin.natAdd k j))
          le_rfl) := by
  dsimp only [extProjSing]

theorem extInjSing_def (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (j : Fin r) :
    extInjSing Fq a' b' hab' c j =
      eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j).symm
          (singletonExtRight_natAdd b' c j).symm le_rfl (singletonExtLE hab' c (Fin.natAdd k j))) ≫
        intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) := by
  dsimp only [extInjSing]

private lemma extProjSing_comp_extInjSing (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) (j : Fin r) :
    extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j =
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) ≫
        intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) := by
  dsimp only [extProjSing, extInjSing]
  rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem intervalBiprodι_extInjMain (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) (i : Fin k) :
    intervalBiprodι Fq a' b' hab' i ≫ extInjMain Fq a' b' hab' c =
      eqToHom (intervalFunctor_eq n (singletonExtLeft_castAdd a' c i).symm
          (singletonExtRight_castAdd b' c i).symm (hab' i)
          (singletonExtLE hab' c (Fin.castAdd r i))) ≫
        intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.castAdd r i) := by
  dsimp only [extInjMain]
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Category.assoc, intervalBiprodι_π_self, Category.id_comp]
  · intro i' _ hi'
    rw [← Category.assoc, intervalBiprodι_π_ne Fq a' b' hab' hi'.symm, zero_comp]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem extProjMain_intervalBiprodπ (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) (i : Fin k) :
    extProjMain Fq a' b' hab' c ≫ intervalBiprodπ Fq a' b' hab' i =
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.castAdd r i) ≫
      eqToHom (intervalFunctor_eq n (singletonExtLeft_castAdd a' c i)
        (singletonExtRight_castAdd b' c i) (singletonExtLE hab' c (Fin.castAdd r i)) (hab' i)) := by
  dsimp only [extProjMain]
  rw [Preadditive.sum_comp, Finset.sum_eq_single i]
  · rw [Category.assoc, Category.assoc, intervalBiprodι_π_self, Category.comp_id]
  · intro i' _ hi'
    rw [Category.assoc, Category.assoc, intervalBiprodι_π_ne Fq a' b' hab' hi', comp_zero,
      comp_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem extInjMain_projMain (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) :
    extInjMain Fq a' b' hab' c ≫ extProjMain Fq a' b' hab' c =
      𝟙 (intervalBiprod Fq n a' b' hab') := by
  apply intervalBiprod_hom_ext'; intro i₁
  apply intervalBiprod_hom_ext; intro i₂
  rw [Category.assoc, Category.assoc, extProjMain_intervalBiprodπ,
    ← Category.assoc (intervalBiprodι Fq a' b' hab' i₁), intervalBiprodι_extInjMain,
    Category.comp_id, Category.assoc,
    ← Category.assoc (intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) (Fin.castAdd r i₁))]
  by_cases h : i₁ = i₂
  · subst h
    rw [intervalBiprodι_π_self, Category.id_comp, eqToHom_trans, eqToHom_refl,
      intervalBiprodι_π_self]
  · have hne : Fin.castAdd r i₁ ≠ Fin.castAdd r i₂ :=
      fun h' ↦ h (Fin.ext (by simpa using congrArg Fin.val h'))
    rw [intervalBiprodι_π_ne Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) hne, zero_comp, comp_zero, intervalBiprodι_π_ne Fq a' b' hab' h]

theorem extInjSing_projSing_self (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (j : Fin r) :
    extInjSing Fq a' b' hab' c j ≫ extProjSing Fq a' b' hab' c j =
      𝟙 (intervalFunctor Fq n (c j) (c j) le_rfl) := by
  dsimp only [extInjSing, extProjSing]
  rw [Category.assoc, ← Category.assoc (intervalBiprodι Fq (singletonExtLeft a' c)
      (singletonExtRight b' c) (singletonExtLE hab' c) (Fin.natAdd k j)),
    intervalBiprodι_π_self, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem extInjSing_projSing_ne (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) :
    extInjSing Fq a' b' hab' c j₁ ≫ extProjSing Fq a' b' hab' c j₂ = 0 := by
  dsimp only [extInjSing, extProjSing]
  have hne' : Fin.natAdd k j₁ ≠ Fin.natAdd k j₂ := fun h ↦
    hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
  rw [Category.assoc, ← Category.assoc (intervalBiprodι Fq (singletonExtLeft a' c)
      (singletonExtRight b' c) (singletonExtLE hab' c) (Fin.natAdd k j₁)),
    intervalBiprodι_π_ne Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) hne',
    zero_comp, comp_zero]

theorem extInjMain_projSing (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (j : Fin r) :
    extInjMain Fq a' b' hab' c ≫ extProjSing Fq a' b' hab' c j = 0 := by
  apply intervalBiprod_hom_ext'; intro i
  rw [comp_zero, ← Category.assoc, intervalBiprodι_extInjMain]
  dsimp only [extProjSing]
  have hne : Fin.castAdd r i ≠ Fin.natAdd k j :=
    Fin.ext_iff.ne.mpr (by simp; omega)
  rw [Category.assoc, ← Category.assoc (intervalBiprodι Fq (singletonExtLeft a' c)
      (singletonExtRight b' c) (singletonExtLE hab' c) (Fin.castAdd r i)),
    intervalBiprodι_π_ne Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) hne,
    zero_comp, comp_zero]

theorem extInjSing_projMain (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (j : Fin r) :
    extInjSing Fq a' b' hab' c j ≫ extProjMain Fq a' b' hab' c = 0 := by
  apply intervalBiprod_hom_ext; intro i
  rw [zero_comp, Category.assoc, extProjMain_intervalBiprodπ]
  dsimp only [extInjSing]
  have hne : Fin.natAdd k j ≠ Fin.castAdd r i :=
    Fin.ext_iff.ne.mpr (by simp; omega)
  rw [Category.assoc, ← Category.assoc (intervalBiprodι Fq (singletonExtLeft a' c)
      (singletonExtRight b' c) (singletonExtLE hab' c) (Fin.natAdd k j)),
    intervalBiprodι_π_ne Fq (singletonExtLeft a' c) (singletonExtRight b' c)
      (singletonExtLE hab' c) hne,
    zero_comp, comp_zero]

theorem ext_id_decomp (Fq : Type u) [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n) :
    extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c +
        ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j =
      𝟙 (singletonExtFunctor Fq n a' b' hab' c) := by
  simp_rw [extProjSing_comp_extInjSing]
  apply intervalBiprod_hom_ext'; intro t
  rw [Preadditive.comp_add, Category.comp_id, Preadditive.comp_sum]
  induction t using Fin.addCases with
  | left i =>
    have hL : intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.castAdd r i) ≫
        extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c =
        intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.castAdd r i) := by
      have hPM : intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
            (singletonExtLE hab' c) (Fin.castAdd r i) ≫ extProjMain Fq a' b' hab' c =
          eqToHom (intervalFunctor_eq n (singletonExtLeft_castAdd a' c i)
            (singletonExtRight_castAdd b' c i) (singletonExtLE hab' c (Fin.castAdd r i)) (hab' i)) ≫
            intervalBiprodι Fq a' b' hab' i := by
        apply intervalBiprod_hom_ext; intro i'
        rw [Category.assoc, extProjMain_intervalBiprodπ, ← Category.assoc]
        by_cases h : i = i'
        · subst h
          rw [intervalBiprodι_π_self, Category.id_comp, Category.assoc, intervalBiprodι_π_self,
            Category.comp_id]
        · have hne : Fin.castAdd r i ≠ Fin.castAdd r i' :=
            fun h' ↦ h (Fin.ext (by simpa using congrArg Fin.val h'))
          rw [intervalBiprodι_π_ne Fq (singletonExtLeft a' c) (singletonExtRight b' c)
              (singletonExtLE hab' c) hne,
            zero_comp, Category.assoc, intervalBiprodι_π_ne Fq a' b' hab' h, comp_zero]
      rw [← Category.assoc, hPM, Category.assoc, intervalBiprodι_extInjMain, ← Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp]
    have hR : ∑ j : Fin r, intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.castAdd r i) ≫
        intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) ≫
        intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hne : Fin.castAdd r i ≠ Fin.natAdd k j := Fin.ext_iff.ne.mpr (by simp; omega)
        rw [← Category.assoc, intervalBiprodι_π_ne Fq (singletonExtLeft a' c)
            (singletonExtRight b' c) (singletonExtLE hab' c) hne, zero_comp]
    rw [hL, hR, add_zero]
  | right j =>
    have hL : intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) ≫
        extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c = 0 := by
      have hPM : intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
            (singletonExtLE hab' c) (Fin.natAdd k j) ≫ extProjMain Fq a' b' hab' c = 0 := by
        apply intervalBiprod_hom_ext; intro i
        have hne : Fin.natAdd k j ≠ Fin.castAdd r i := Fin.ext_iff.ne.mpr (by simp; omega)
        rw [zero_comp, Category.assoc, extProjMain_intervalBiprodπ, ← Category.assoc,
          intervalBiprodι_π_ne Fq (singletonExtLeft a' c) (singletonExtRight b' c)
            (singletonExtLE hab' c) hne,
          zero_comp]
      rw [← Category.assoc, hPM, zero_comp]
    have hR : ∑ j' : Fin r, intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) ≫
        intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j') ≫
        intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j') =
        intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
          (singletonExtLE hab' c) (Fin.natAdd k j) := by
      rw [Finset.sum_eq_single j]
      · rw [← Category.assoc, intervalBiprodι_π_self, Category.id_comp]
      · intro j' _ hj
        have hne : Fin.natAdd k j ≠ Fin.natAdd k j' := fun h ↦
          hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)).symm
        rw [← Category.assoc, intervalBiprodι_π_ne Fq (singletonExtLeft a' c)
            (singletonExtRight b' c) (singletonExtLE hab' c) hne, zero_comp]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hL, hR, zero_add]

private lemma extInjMain_hom_projSing_eq_zero {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (η : singletonExtFunctor Fq n a' b' hab' c ⟶ singletonExtFunctor Fq n a' b' hab' c)
    (j : Fin r) :
    extInjMain Fq a' b' hab' c ≫ η ≫ extProjSing Fq a' b' hab' c j = 0 := by
  apply intervalBiprod_hom_ext'; intro i
  rw [comp_zero, ← Category.assoc, intervalBiprodι_extInjMain]
  dsimp only [extProjSing]
  have hnot : ¬ (singletonExtLeft a' c (Fin.castAdd r i) ≤ singletonExtLeft a' c (Fin.natAdd k j) ∧
      singletonExtLeft a' c (Fin.natAdd k j) ≤ singletonExtRight b' c (Fin.castAdd r i) ∧
      singletonExtRight b' c (Fin.castAdd r i) ≤ singletonExtRight b' c (Fin.natAdd k j)) := by
    rw [singletonExtLeft_castAdd, singletonExtLeft_natAdd, singletonExtRight_castAdd,
      singletonExtRight_natAdd]
    exact fun ⟨_, h1, h2⟩ ↦ (hdisj i j).2 (le_antisymm h2 h1).symm
  have h0 : intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.castAdd r i) ≫ η ≫
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.natAdd k j) = 0 :=
    @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n
      (singletonExtLE hab' c (Fin.castAdd r i)) (singletonExtLE hab' c (Fin.natAdd k j)) hnot) _ 0
  have h1 : eqToHom (intervalFunctor_eq n (singletonExtLeft_castAdd a' c i).symm
        (singletonExtRight_castAdd b' c i).symm (hab' i)
        (singletonExtLE hab' c (Fin.castAdd r i))) ≫
      (intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.castAdd r i) ≫ η ≫
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.natAdd k j)) ≫
      eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j)
        (singletonExtRight_natAdd b' c j) (singletonExtLE hab' c (Fin.natAdd k j)) le_rfl) = 0 := by
    rw [h0, zero_comp, comp_zero]
  simpa only [Category.assoc] using h1

private lemma extInjSing_hom_projMain_eq_zero {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (η : singletonExtFunctor Fq n a' b' hab' c ⟶ singletonExtFunctor Fq n a' b' hab' c)
    (j : Fin r) :
    extInjSing Fq a' b' hab' c j ≫ η ≫ extProjMain Fq a' b' hab' c = 0 := by
  apply intervalBiprod_hom_ext; intro i
  rw [zero_comp, Category.assoc, Category.assoc, extProjMain_intervalBiprodπ]
  dsimp only [extInjSing]
  have hnot : ¬ (singletonExtLeft a' c (Fin.natAdd k j) ≤ singletonExtLeft a' c (Fin.castAdd r i) ∧
      singletonExtLeft a' c (Fin.castAdd r i) ≤ singletonExtRight b' c (Fin.natAdd k j) ∧
      singletonExtRight b' c (Fin.natAdd k j) ≤ singletonExtRight b' c (Fin.castAdd r i)) := by
    rw [singletonExtLeft_castAdd, singletonExtLeft_natAdd, singletonExtRight_castAdd,
      singletonExtRight_natAdd]
    exact fun ⟨h1, h2, _⟩ ↦ (hdisj i j).1 (le_antisymm h1 h2)
  have h0 : intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.natAdd k j) ≫ η ≫
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.castAdd r i) = 0 :=
    @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n
      (singletonExtLE hab' c (Fin.natAdd k j)) (singletonExtLE hab' c (Fin.castAdd r i)) hnot) _ 0
  have h1 : eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j).symm
        (singletonExtRight_natAdd b' c j).symm le_rfl (singletonExtLE hab' c (Fin.natAdd k j))) ≫
      (intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.natAdd k j) ≫ η ≫
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.castAdd r i)) ≫
      eqToHom (intervalFunctor_eq n (singletonExtLeft_castAdd a' c i)
        (singletonExtRight_castAdd b' c i) (singletonExtLE hab' c (Fin.castAdd r i)) (hab' i)) =
      0 := by
    rw [h0, zero_comp, comp_zero]
  simpa only [Category.assoc] using h1

private lemma extInjSing_hom_projSing_of_ne {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (η : singletonExtFunctor Fq n a' b' hab' c ⟶ singletonExtFunctor Fq n a' b' hab' c)
    {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) :
    extInjSing Fq a' b' hab' c j₁ ≫ η ≫ extProjSing Fq a' b' hab' c j₂ = 0 := by
  dsimp only [extInjSing, extProjSing]
  have hnot : ¬ (singletonExtLeft a' c (Fin.natAdd k j₁) ≤
        singletonExtLeft a' c (Fin.natAdd k j₂) ∧
      singletonExtLeft a' c (Fin.natAdd k j₂) ≤
        singletonExtRight b' c (Fin.natAdd k j₁) ∧
      singletonExtRight b' c (Fin.natAdd k j₁) ≤
        singletonExtRight b' c (Fin.natAdd k j₂)) := by
    rw [singletonExtLeft_natAdd, singletonExtLeft_natAdd, singletonExtRight_natAdd,
      singletonExtRight_natAdd]
    exact fun ⟨h1, h2, _⟩ ↦ hne (hc (le_antisymm h1 h2))
  have h0 : intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.natAdd k j₁) ≫ η ≫
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.natAdd k j₂) = 0 :=
    @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n
      (singletonExtLE hab' c (Fin.natAdd k j₁)) (singletonExtLE hab' c (Fin.natAdd k j₂)) hnot) _ 0
  have h1 : eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j₁).symm
        (singletonExtRight_natAdd b' c j₁).symm le_rfl (singletonExtLE hab' c (Fin.natAdd k j₁))) ≫
      (intervalBiprodι Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.natAdd k j₁) ≫ η ≫
      intervalBiprodπ Fq (singletonExtLeft a' c) (singletonExtRight b' c)
        (singletonExtLE hab' c) (Fin.natAdd k j₂)) ≫
      eqToHom (intervalFunctor_eq n (singletonExtLeft_natAdd a' c j₂)
        (singletonExtRight_natAdd b' c j₂) (singletonExtLE hab' c (Fin.natAdd k j₂))
        le_rfl) = 0 := by
    rw [h0, zero_comp, comp_zero]
  simpa only [Category.assoc] using h1

private lemma ext_end_expand {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (η : singletonExtFunctor Fq n a' b' hab' c ⟶ singletonExtFunctor Fq n a' b' hab' c) :
    η = extProjMain Fq a' b' hab' c ≫
          (extInjMain Fq a' b' hab' c ≫ η ≫ extProjMain Fq a' b' hab' c) ≫
          extInjMain Fq a' b' hab' c +
        ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫
          (extInjSing Fq a' b' hab' c j ≫ η ≫ extProjSing Fq a' b' hab' c j) ≫
          extInjSing Fq a' b' hab' c j := by
  calc η = 𝟙 _ ≫ η ≫ 𝟙 _ := by simp
    _ = (extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c +
          ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j) ≫ η ≫
        (extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c +
          ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j) := by
        rw [ext_id_decomp]
    _ = _ := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
          Preadditive.comp_sum, Category.assoc]
        have hcross1 : ∑ j : Fin r, extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c ≫
            η ≫ extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hz := extInjMain_hom_projSing_eq_zero hab' hdisj η j
            rw [show extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c ≫ η ≫
                extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j =
              extProjMain Fq a' b' hab' c ≫
                (extInjMain Fq a' b' hab' c ≫ η ≫ extProjSing Fq a' b' hab' c j) ≫
                extInjSing Fq a' b' hab' c j from by simp only [Category.assoc],
              hz, zero_comp, comp_zero]
        have hcross2 : ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫
            extInjSing Fq a' b' hab' c j ≫ η ≫ extProjMain Fq a' b' hab' c ≫
            extInjMain Fq a' b' hab' c = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hz := extInjSing_hom_projMain_eq_zero hab' hdisj η j
            rw [show extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j ≫ η ≫
                extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c =
              extProjSing Fq a' b' hab' c j ≫
                (extInjSing Fq a' b' hab' c j ≫ η ≫ extProjMain Fq a' b' hab' c) ≫
                extInjMain Fq a' b' hab' c from by simp only [Category.assoc],
              hz, zero_comp, comp_zero]
        have hdiag (j : Fin r) : ∑ j' : Fin r, extProjSing Fq a' b' hab' c j ≫
            extInjSing Fq a' b' hab' c j ≫ η ≫ extProjSing Fq a' b' hab' c j' ≫
            extInjSing Fq a' b' hab' c j' =
            extProjSing Fq a' b' hab' c j ≫
              (extInjSing Fq a' b' hab' c j ≫ η ≫ extProjSing Fq a' b' hab' c j) ≫
              extInjSing Fq a' b' hab' c j := by
          rw [Finset.sum_eq_single j]
          · simp only [Category.assoc]
          · intro j' _ hj
            have hz := extInjSing_hom_projSing_of_ne hab' hc η hj.symm
            rw [show extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j ≫ η ≫
                extProjSing Fq a' b' hab' c j' ≫ extInjSing Fq a' b' hab' c j' =
              extProjSing Fq a' b' hab' c j ≫
                (extInjSing Fq a' b' hab' c j ≫ η ≫ extProjSing Fq a' b' hab' c j') ≫
                extInjSing Fq a' b' hab' c j' from by simp only [Category.assoc],
              hz, zero_comp, comp_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hcross2, add_zero, Finset.sum_add_distrib, hcross1, zero_add, Finset.sum_comm]
        have hsum : ∑ j : Fin r, ∑ j' : Fin r, extProjSing Fq a' b' hab' c j ≫
            extInjSing Fq a' b' hab' c j ≫ η ≫ extProjSing Fq a' b' hab' c j' ≫
            extInjSing Fq a' b' hab' c j' =
            ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫
              (extInjSing Fq a' b' hab' c j ≫ η ≫ extProjSing Fq a' b' hab' c j) ≫
              extInjSing Fq a' b' hab' c j :=
          Finset.sum_congr rfl fun j _ ↦ hdiag j
        rw [hsum]
        simp only [Category.assoc]

private lemma ext_comp_block {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (η₁ η₂ : singletonExtFunctor Fq n a' b' hab' c ⟶ singletonExtFunctor Fq n a' b' hab' c) :
    (extInjMain Fq a' b' hab' c ≫ (η₁ ≫ η₂) ≫ extProjMain Fq a' b' hab' c =
        (extInjMain Fq a' b' hab' c ≫ η₁ ≫ extProjMain Fq a' b' hab' c) ≫
          (extInjMain Fq a' b' hab' c ≫ η₂ ≫ extProjMain Fq a' b' hab' c)) ∧
      (∀ j : Fin r,
        extInjSing Fq a' b' hab' c j ≫ (η₁ ≫ η₂) ≫ extProjSing Fq a' b' hab' c j =
          (extInjSing Fq a' b' hab' c j ≫ η₁ ≫ extProjSing Fq a' b' hab' c j) ≫
            (extInjSing Fq a' b' hab' c j ≫ η₂ ≫ extProjSing Fq a' b' hab' c j)) := by
  constructor
  · calc extInjMain Fq a' b' hab' c ≫ (η₁ ≫ η₂) ≫ extProjMain Fq a' b' hab' c
        = extInjMain Fq a' b' hab' c ≫ η₁ ≫ 𝟙 _ ≫ η₂ ≫ extProjMain Fq a' b' hab' c := by
          simp only [Category.assoc, Category.id_comp]
      _ = extInjMain Fq a' b' hab' c ≫ η₁ ≫
          (extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c +
            ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j) ≫
          η₂ ≫ extProjMain Fq a' b' hab' c := by rw [ext_id_decomp]
      _ = _ := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
            Preadditive.comp_sum, Category.assoc]
          have h0 : ∑ j : Fin r, extInjMain Fq a' b' hab' c ≫ η₁ ≫
              extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j ≫
              η₂ ≫ extProjMain Fq a' b' hab' c = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hz := extInjMain_hom_projSing_eq_zero hab' hdisj η₁ j
              rw [show extInjMain Fq a' b' hab' c ≫ η₁ ≫ extProjSing Fq a' b' hab' c j ≫
                  extInjSing Fq a' b' hab' c j ≫ η₂ ≫ extProjMain Fq a' b' hab' c =
                (extInjMain Fq a' b' hab' c ≫ η₁ ≫ extProjSing Fq a' b' hab' c j) ≫
                  extInjSing Fq a' b' hab' c j ≫ η₂ ≫ extProjMain Fq a' b' hab' c from by
                simp only [Category.assoc], hz, zero_comp]
          rw [h0, add_zero]
  · intro j
    calc extInjSing Fq a' b' hab' c j ≫ (η₁ ≫ η₂) ≫ extProjSing Fq a' b' hab' c j
        = extInjSing Fq a' b' hab' c j ≫ η₁ ≫ 𝟙 _ ≫ η₂ ≫ extProjSing Fq a' b' hab' c j := by
          simp only [Category.assoc, Category.id_comp]
      _ = extInjSing Fq a' b' hab' c j ≫ η₁ ≫
          (extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c +
            ∑ j' : Fin r, extProjSing Fq a' b' hab' c j' ≫ extInjSing Fq a' b' hab' c j') ≫
          η₂ ≫ extProjSing Fq a' b' hab' c j := by rw [ext_id_decomp]
      _ = _ := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
            Preadditive.comp_sum, Category.assoc]
          have h0 : extInjSing Fq a' b' hab' c j ≫ η₁ ≫ extProjMain Fq a' b' hab' c ≫
              extInjMain Fq a' b' hab' c ≫ η₂ ≫ extProjSing Fq a' b' hab' c j = 0 := by
            have hz := extInjSing_hom_projMain_eq_zero hab' hdisj η₁ j
            rw [show extInjSing Fq a' b' hab' c j ≫ η₁ ≫ extProjMain Fq a' b' hab' c ≫
                extInjMain Fq a' b' hab' c ≫ η₂ ≫ extProjSing Fq a' b' hab' c j =
              (extInjSing Fq a' b' hab' c j ≫ η₁ ≫ extProjMain Fq a' b' hab' c) ≫
                extInjMain Fq a' b' hab' c ≫ η₂ ≫ extProjSing Fq a' b' hab' c j from by
              simp only [Category.assoc], hz, zero_comp]
          rw [h0, zero_add, Finset.sum_eq_single j]
          · intro j' _ hj
            have hz := extInjSing_hom_projSing_of_ne hab' hc η₁ hj.symm
            rw [show extInjSing Fq a' b' hab' c j ≫ η₁ ≫ extProjSing Fq a' b' hab' c j' ≫
                extInjSing Fq a' b' hab' c j' ≫ η₂ ≫ extProjSing Fq a' b' hab' c j =
              (extInjSing Fq a' b' hab' c j ≫ η₁ ≫ extProjSing Fq a' b' hab' c j') ≫
                extInjSing Fq a' b' hab' c j' ≫ η₂ ≫ extProjSing Fq a' b' hab' c j from by
              simp only [Category.assoc], hz, zero_comp]
          · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma ext_block_comp_block {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (g₁ g₂ : intervalBiprod Fq n a' b' hab' ⟶ intervalBiprod Fq n a' b' hab')
    (u₁ u₂ : ∀ j : Fin r, intervalFunctor Fq n (c j) (c j) le_rfl ⟶
      intervalFunctor Fq n (c j) (c j) le_rfl)
    (hg : g₁ ≫ g₂ = 𝟙 _) (hu : ∀ j : Fin r, u₁ j ≫ u₂ j = 𝟙 _) :
    (extProjMain Fq a' b' hab' c ≫ g₁ ≫ extInjMain Fq a' b' hab' c +
      ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ u₁ j ≫ extInjSing Fq a' b' hab' c j) ≫
    (extProjMain Fq a' b' hab' c ≫ g₂ ≫ extInjMain Fq a' b' hab' c +
      ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ u₂ j ≫ extInjSing Fq a' b' hab' c j) =
      𝟙 (singletonExtFunctor Fq n a' b' hab' c) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
    Preadditive.comp_sum, Category.assoc]
  have hm : extProjMain Fq a' b' hab' c ≫ g₁ ≫ extInjMain Fq a' b' hab' c ≫
      extProjMain Fq a' b' hab' c ≫ g₂ ≫ extInjMain Fq a' b' hab' c =
      extProjMain Fq a' b' hab' c ≫ extInjMain Fq a' b' hab' c := by
    rw [← Category.assoc (extInjMain Fq a' b' hab' c), extInjMain_projMain, Category.id_comp,
      ← Category.assoc g₁, hg, Category.id_comp]
  have hc1 : ∑ j : Fin r, extProjMain Fq a' b' hab' c ≫ g₁ ≫ extInjMain Fq a' b' hab' c ≫
      extProjSing Fq a' b' hab' c j ≫ u₂ j ≫ extInjSing Fq a' b' hab' c j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← Category.assoc (extInjMain Fq a' b' hab' c), extInjMain_projSing, zero_comp, comp_zero,
        comp_zero]
  have hc2 : ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ u₁ j ≫ extInjSing Fq a' b' hab' c j ≫
      extProjMain Fq a' b' hab' c ≫ g₂ ≫ extInjMain Fq a' b' hab' c = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← Category.assoc (extInjSing Fq a' b' hab' c j), extInjSing_projMain, zero_comp,
        comp_zero, comp_zero]
  have hs (j : Fin r) : ∑ j' : Fin r, extProjSing Fq a' b' hab' c j ≫ u₁ j ≫
      extInjSing Fq a' b' hab' c j ≫ extProjSing Fq a' b' hab' c j' ≫ u₂ j' ≫
      extInjSing Fq a' b' hab' c j' =
      extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j := by
    rw [Finset.sum_eq_single j]
    · rw [← Category.assoc (extInjSing Fq a' b' hab' c j), extInjSing_projSing_self,
        Category.id_comp, ← Category.assoc (u₁ j), hu j, Category.id_comp]
    · intro j' _ hj
      rw [← Category.assoc (extInjSing Fq a' b' hab' c j),
        extInjSing_projSing_ne Fq a' b' hab' c hj.symm, zero_comp, comp_zero, comp_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hm, hc2, add_zero, Finset.sum_add_distrib, hc1, zero_add, Finset.sum_comm]
  have hsum : ∑ j : Fin r, ∑ j' : Fin r, extProjSing Fq a' b' hab' c j ≫ u₁ j ≫
      extInjSing Fq a' b' hab' c j ≫ extProjSing Fq a' b' hab' c j' ≫ u₂ j' ≫
      extInjSing Fq a' b' hab' c j' =
      ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫ extInjSing Fq a' b' hab' c j :=
    Finset.sum_congr rfl fun j _ ↦ hs j
  rw [hsum]
  exact ext_id_decomp Fq a' b' hab' c

/-- Canonical group isomorphism `Aut (F' ⊕ ⨁_{j : Fin r} F_{c_j, c_j}) ≃* Aut F' × (Fin r → Fqˣ)`
when `c` is injective and disjoint from `range a' ∪ range b'`. -/
noncomputable def borelSingletonSplitMulEquiv {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i) :
    Aut (singletonExtFunctor Fq n a' b' hab' c) ≃*
      Aut (intervalBiprod Fq n a' b' hab') × (Fin r → Fqˣ) where
  toFun φ :=
    (Aut.of
      { hom := extInjMain Fq a' b' hab' c ≫ φ.asIso.hom ≫ extProjMain Fq a' b' hab' c
        inv := extInjMain Fq a' b' hab' c ≫ φ.asIso.inv ≫ extProjMain Fq a' b' hab' c
        hom_inv_id := by
          rw [← (ext_comp_block hab' hc hdisj φ.asIso.hom φ.asIso.inv).1, φ.asIso.hom_inv_id,
            Category.id_comp, extInjMain_projMain]
        inv_hom_id := by
          rw [← (ext_comp_block hab' hc hdisj φ.asIso.inv φ.asIso.hom).1, φ.asIso.inv_hom_id,
            Category.id_comp, extInjMain_projMain] },
     fun j ↦ intervalAutMulEquiv Fq n (le_refl (c j)) (Aut.of
      { hom := extInjSing Fq a' b' hab' c j ≫ φ.asIso.hom ≫ extProjSing Fq a' b' hab' c j
        inv := extInjSing Fq a' b' hab' c j ≫ φ.asIso.inv ≫ extProjSing Fq a' b' hab' c j
        hom_inv_id := by
          rw [← (ext_comp_block hab' hc hdisj φ.asIso.hom φ.asIso.inv).2 j, φ.asIso.hom_inv_id,
            Category.id_comp, extInjSing_projSing_self]
        inv_hom_id := by
          rw [← (ext_comp_block hab' hc hdisj φ.asIso.inv φ.asIso.hom).2 j, φ.asIso.inv_hom_id,
            Category.id_comp, extInjSing_projSing_self] }))
  invFun p :=
    Aut.of
      { hom := extProjMain Fq a' b' hab' c ≫ p.1.asIso.hom ≫ extInjMain Fq a' b' hab' c +
          ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫
            ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.hom ≫
            extInjSing Fq a' b' hab' c j
        inv := extProjMain Fq a' b' hab' c ≫ p.1.asIso.inv ≫ extInjMain Fq a' b' hab' c +
          ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫
            ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.inv ≫
            extInjSing Fq a' b' hab' c j
        hom_inv_id := ext_block_comp_block a' b' hab' c p.1.asIso.hom p.1.asIso.inv
          (fun j ↦ ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.hom)
          (fun j ↦ ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.inv)
          p.1.asIso.hom_inv_id (fun j ↦ Iso.hom_inv_id _)
        inv_hom_id := ext_block_comp_block a' b' hab' c p.1.asIso.inv p.1.asIso.hom
          (fun j ↦ ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.inv)
          (fun j ↦ ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.hom)
          p.1.asIso.inv_hom_id (fun j ↦ Iso.inv_hom_id _) }
  left_inv φ := Aut.ext <| Iso.ext <| by
    dsimp only
    simp_rw [MulEquiv.symm_apply_apply]
    exact (ext_end_expand hab' hc hdisj φ.asIso.hom).symm
  right_inv p := Prod.ext (Aut.ext <| Iso.ext <| by
    change extInjMain Fq a' b' hab' c ≫
        (extProjMain Fq a' b' hab' c ≫ p.1.asIso.hom ≫ extInjMain Fq a' b' hab' c +
          ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫
            ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.hom ≫
            extInjSing Fq a' b' hab' c j) ≫
        extProjMain Fq a' b' hab' c = p.1.asIso.hom
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc]
    have h0 : ∑ j : Fin r, extInjMain Fq a' b' hab' c ≫ extProjSing Fq a' b' hab' c j ≫
        ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.hom ≫
        extInjSing Fq a' b' hab' c j ≫ extProjMain Fq a' b' hab' c = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [← Category.assoc (extInjMain Fq a' b' hab' c), extInjMain_projSing Fq a' b' hab' c j,
          zero_comp]
    rw [h0, add_zero, ← Category.assoc (extInjMain Fq a' b' hab' c), extInjMain_projMain,
      Category.id_comp, Category.comp_id])
    (funext fun j ↦ by
      apply (intervalAutMulEquiv Fq n (le_refl (c j))).symm.injective
      apply Aut.ext; apply Iso.ext
      rw [MulEquiv.symm_apply_apply]
      change extInjSing Fq a' b' hab' c j ≫
          (extProjMain Fq a' b' hab' c ≫ p.1.asIso.hom ≫ extInjMain Fq a' b' hab' c +
            ∑ j' : Fin r, extProjSing Fq a' b' hab' c j' ≫
              ((intervalAutMulEquiv Fq n (le_refl (c j'))).symm (p.2 j')).asIso.hom ≫
              extInjSing Fq a' b' hab' c j') ≫
          extProjSing Fq a' b' hab' c j =
        ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.hom
      simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
        Preadditive.comp_sum, Category.assoc]
      have h0 : extInjSing Fq a' b' hab' c j ≫ extProjMain Fq a' b' hab' c ≫ p.1.asIso.hom ≫
          extInjMain Fq a' b' hab' c ≫ extProjSing Fq a' b' hab' c j = 0 := by
        rw [← Category.assoc (extInjSing Fq a' b' hab' c j),
          extInjSing_projMain Fq a' b' hab' c j, zero_comp]
      rw [h0, zero_add, Finset.sum_eq_single j]
      · rw [← Category.assoc (extInjSing Fq a' b' hab' c j), extInjSing_projSing_self,
          Category.id_comp, Category.comp_id]
      · intro j' _ hj
        rw [← Category.assoc (extInjSing Fq a' b' hab' c j),
          extInjSing_projSing_ne Fq a' b' hab' c hj.symm, zero_comp]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
  map_mul' φ₁ φ₂ := Prod.ext
    (Aut.ext <| Iso.ext <| by
      dsimp only
      rw [Prod.fst_mul, aut_mul_asIso_hom, aut_mul_asIso_hom]
      exact (ext_comp_block hab' hc hdisj φ₂.asIso.hom φ₁.asIso.hom).1)
    (funext fun j ↦ by
      dsimp only
      rw [Prod.snd_mul, Pi.mul_apply, ← map_mul]
      refine congrArg (intervalAutMulEquiv Fq n (le_refl (c j))) (Aut.ext <| Iso.ext ?_)
      dsimp only
      rw [aut_mul_asIso_hom, aut_mul_asIso_hom]
      exact (ext_comp_block hab' hc hdisj φ₂.asIso.hom φ₁.asIso.hom).2 j)

theorem borelSingletonSplitMulEquiv_fst_asIso_hom {Fq : Type u} [Field Fq] [Finite Fq]
    {n k r : ℕ} {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (φ : Aut (singletonExtFunctor Fq n a' b' hab' c)) :
    (borelSingletonSplitMulEquiv a' b' hab' c hc hdisj φ).1.asIso.hom =
      extInjMain Fq a' b' hab' c ≫ φ.asIso.hom ≫ extProjMain Fq a' b' hab' c := by
  dsimp only [borelSingletonSplitMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]

theorem borelSingletonSplitMulEquiv_snd_asIso_hom {Fq : Type u} [Field Fq] [Finite Fq]
    {n k r : ℕ} {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (φ : Aut (singletonExtFunctor Fq n a' b' hab' c)) (j : Fin r) :
    ((intervalAutMulEquiv Fq n (le_refl (c j))).symm
        ((borelSingletonSplitMulEquiv a' b' hab' c hc hdisj φ).2 j)).asIso.hom =
      extInjSing Fq a' b' hab' c j ≫ φ.asIso.hom ≫ extProjSing Fq a' b' hab' c j := by
  dsimp only [borelSingletonSplitMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [MulEquiv.symm_apply_apply]

theorem borelSingletonSplitMulEquiv_symm_asIso_hom {Fq : Type u} [Field Fq] [Finite Fq]
    {n k r : ℕ} {a' b' : Fin k → Fin n} (hab' : ∀ i : Fin k, a' i ≤ b' i) {c : Fin r → Fin n}
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    (p : Aut (intervalBiprod Fq n a' b' hab') × (Fin r → Fqˣ)) :
    ((borelSingletonSplitMulEquiv a' b' hab' c hc hdisj).symm p).asIso.hom =
      extProjMain Fq a' b' hab' c ≫ p.1.asIso.hom ≫ extInjMain Fq a' b' hab' c +
        ∑ j : Fin r, extProjSing Fq a' b' hab' c j ≫
          ((intervalAutMulEquiv Fq n (le_refl (c j))).symm (p.2 j)).asIso.hom ≫
          extInjSing Fq a' b' hab' c j := by
  simp [borelSingletonSplitMulEquiv]

end SingletonSplit

end Papers.arxiv_2603_26368
