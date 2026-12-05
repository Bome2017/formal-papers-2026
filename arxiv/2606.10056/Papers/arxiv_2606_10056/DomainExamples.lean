module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scozzari, Gianluca Amato,
   "Experimental evaluation of optimal abstract operators for sharing and linearity analysis",
   arXiv:2606.10056, https://arxiv.org/abs/2606.10056. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10056.Domains

/-!
# Worked Domain Examples and Strict Refinement (`arXiv:2606.10056`, Sections 2.1, 2.2, 2.4)

Formalizes every concrete substitution example in Sections 2.1, 2.2, and 2.4
(`main.tex:299, 314, 347, 350, 358`) of Scozzari and Amato (`arXiv:2606.10056`), including
the counterexample and sharp repair for the Section 2.1 prose example (`main.tex:299`) and
the strict precision separation of `ShLin²` over `ShLin` (`main.tex:358`).

## Main results

* `Papers.arxiv_2606_10056.example_section21_sharing`: verifies `{x/y, w/a}` (accepted),
  `{x/z, w/a}` (rejected), groundness of `w`, and that `{w/a}` is rejected by
  `[{{x,y}, {z}, ∅}, {w,x,y,z}]` due to the omitted singleton `{x}`.
* `Papers.arxiv_2606_10056.example_section21_sharing_repaired`: adding `{x}` and `{y}`
  yields `[{{x}, {y}, {x,y}, {z}, ∅}, {w,x,y,z}]`, which accepts both `{x/y, w/a}` and
  `{w/a}` while rejecting `{x/z, w/a}` and enforcing groundness of `w`.
* `Papers.arxiv_2606_10056.example_section22_shLin`: verifies all three substitutions
  in Section 2.2 (`main.tex:314`).
* `Papers.arxiv_2606_10056.example_section24_twoSharingGroup`: verifies the 2-sharing
  group `x y^ω z` and downward-closure examples (`main.tex:347, 350` footnote 3).
* `Papers.arxiv_2606_10056.shLin2_strictly_refines_shLin`: verifies the Section 2.4
  example (`main.tex:358`) and proves `ShLin²` strictly distinguishes substitutions
  collapsed by `ShLin`.
-/

public section

namespace Papers.arxiv_2606_10056

open FirstOrder

section DomainExamples

/-- Substitution `{x/y, w/a}` (with `w=0, x=1, y=2, z=3`) from Section 2.1 (`main.tex:299`). -/
def sec21SubXYWA : Subst paperLang ℕ := fun n ↦
  match n with
  | 0 => paperConst
  | 1 => .var 2
  | k => .var k

/-- Substitution `{w/a}` (with `w=0, x=1, y=2, z=3`) from Section 2.1 (`main.tex:299`). -/
def sec21SubWA : Subst paperLang ℕ := fun n ↦
  match n with
  | 0 => paperConst
  | k => .var k

/-- Substitution `{x/z, w/a}` (with `w=0, x=1, y=2, z=3`) from Section 2.1 (`main.tex:299`). -/
def sec21SubXZWA : Subst paperLang ℕ := fun n ↦
  match n with
  | 0 => paperConst
  | 1 => .var 3
  | k => .var k

private lemma occ_sec21SubXZWA_three :
    occ sec21SubXZWA ({0, 1, 2, 3} : Finset ℕ) 3 = {1, 3} := by
  ext k
  simp only [mem_occ_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hk⟩
    · simp [sec21SubXZWA] at hk
    · exact Or.inl rfl
    · simp [sec21SubXZWA, Language.Term.varFinset] at hk
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> simp [sec21SubXZWA, Language.Term.varFinset]

private lemma occ_sec21SubWA_one :
    occ sec21SubWA ({0, 1, 2, 3} : Finset ℕ) 1 = {1} := by
  ext k
  simp only [mem_occ_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hk⟩
    · simp [sec21SubWA] at hk
    · rfl
    · simp [sec21SubWA, Language.Term.varFinset] at hk
    · simp [sec21SubWA, Language.Term.varFinset] at hk
  · rintro rfl; simp [sec21SubWA, Language.Term.varFinset]

/-- Section 2.1 worked example (`main.tex:299`): for `d = [{{x,y}, {z}, ∅}, {w,x,y,z}]`
(with `w=0, x=1, y=2, z=3`), `{x/y, w/a}` is represented, `{x/z, w/a}` is not represented,
and `w` is necessarily ground. In addition, the substitution `{w/a}` mentioned in prose at
`main.tex:299` is NOT represented by `d` because `occ {w/a} U x = {x} ∉ {{x,y}, {z}, ∅}`;
see `example_section21_sharing_repaired` for the enlarged element including singletons
`{x}` and `{y}`. -/
theorem example_section21_sharing :
    let U : Finset ℕ := {0, 1, 2, 3}
    let d : SharingElem ℕ :=
      ⟨{{1, 2}, {3}, ∅}, U, by decide, by decide⟩
    sharingApprox d sec21SubXYWA ∧ ¬ sharingApprox d sec21SubWA ∧
      ¬ sharingApprox d sec21SubXZWA ∧
      ∀ θ : Subst paperLang ℕ, sharingApprox d θ → IsGroundVar θ 0 := by
  intro U d
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sharingApprox_iff]
    intro v
    by_cases hv2 : v = 2
    · subst hv2
      have hocc : occ sec21SubXYWA U 2 = {1, 2} := by
        ext k
        simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hk⟩
          · simp [sec21SubXYWA] at hk
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [sec21SubXYWA, Language.Term.varFinset] at hk
        · rintro (rfl | rfl) <;> simp [sec21SubXYWA, Language.Term.varFinset]
      change occ sec21SubXYWA U 2 ∈ d.groups
      rw [hocc]; decide
    · by_cases hv3 : v = 3
      · subst hv3
        have hocc : occ sec21SubXYWA U 3 = {3} := by
          ext k
          simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hk⟩
            · simp [sec21SubXYWA] at hk
            · simp [sec21SubXYWA, Language.Term.varFinset] at hk
            · simp [sec21SubXYWA, Language.Term.varFinset] at hk
            · rfl
          · rintro rfl; simp [sec21SubXYWA, Language.Term.varFinset]
        change occ sec21SubXYWA U 3 ∈ d.groups
        rw [hocc]; decide
      · have hocc : occ sec21SubXYWA U v = ∅ := by
          ext k
          simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl | rfl | rfl) hk
          · simp [sec21SubXYWA] at hk
          · exact hv2 (by simpa [sec21SubXYWA, Language.Term.varFinset] using hk)
          · exact hv2 (by simpa [sec21SubXYWA, Language.Term.varFinset] using hk)
          · exact hv3 (by simpa [sec21SubXYWA, Language.Term.varFinset] using hk)
        change occ sec21SubXYWA U v ∈ d.groups
        rw [hocc]; decide
  · intro h
    have h1 := (sharingApprox_iff.1 h) 1
    change occ sec21SubWA U 1 ∈ d.groups at h1
    rw [occ_sec21SubWA_one] at h1
    exact absurd h1 (by decide)
  · intro h
    have h3 := (sharingApprox_iff.1 h) 3
    change occ sec21SubXZWA U 3 ∈ d.groups at h3
    rw [occ_sec21SubXZWA_three] at h3
    exact absurd h3 (by decide)
  · intro θ hθ
    refine sharingApprox_ground hθ (by decide) ?_
    intro hmem
    rcases mem_varsOf_iff.1 hmem with ⟨g, hg, h0g⟩
    have hcases : g = {1, 2} ∨ g = {3} ∨ g = ∅ := by simpa [d] using hg
    rcases hcases with rfl | rfl | rfl <;> simp at h0g

/-- Repaired Section 2.1 example (`main.tex:299`): including the singleton groups `{x}`
and `{y}` yields `d' = [{{x}, {y}, {x,y}, {z}, ∅}, {w,x,y,z}]`, which represents both
`{x/y, w/a}` and `{w/a}`, still rejects `{x/z, w/a}`, and still enforces groundness of
`w`. -/
theorem example_section21_sharing_repaired :
    let U : Finset ℕ := {0, 1, 2, 3}
    let d' : SharingElem ℕ :=
      ⟨{{1}, {2}, {1, 2}, {3}, ∅}, U, by decide, by decide⟩
    sharingApprox d' sec21SubXYWA ∧ sharingApprox d' sec21SubWA ∧
      ¬ sharingApprox d' sec21SubXZWA ∧
      ∀ θ : Subst paperLang ℕ, sharingApprox d' θ → IsGroundVar θ 0 := by
  intro U d'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sharingApprox_iff]
    intro v
    have hsub : ({{1, 2}, {3}, ∅} : Finset (Finset ℕ)) ⊆ d'.groups := by decide
    exact hsub ((sharingApprox_iff.1 example_section21_sharing.1) v)
  · rw [sharingApprox_iff]
    intro v
    by_cases hv1 : v = 1
    · subst hv1
      change occ sec21SubWA U 1 ∈ d'.groups
      rw [occ_sec21SubWA_one]; decide
    · by_cases hv2 : v = 2
      · subst hv2
        have hocc : occ sec21SubWA U 2 = {2} := by
          ext k
          simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hk⟩
            · simp [sec21SubWA] at hk
            · simp [sec21SubWA, Language.Term.varFinset] at hk
            · rfl
            · simp [sec21SubWA, Language.Term.varFinset] at hk
          · rintro rfl; simp [sec21SubWA, Language.Term.varFinset]
        change occ sec21SubWA U 2 ∈ d'.groups
        rw [hocc]; decide
      · by_cases hv3 : v = 3
        · subst hv3
          have hocc : occ sec21SubWA U 3 = {3} := by
            ext k
            simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hk⟩
              · simp [sec21SubWA] at hk
              · simp [sec21SubWA, Language.Term.varFinset] at hk
              · simp [sec21SubWA, Language.Term.varFinset] at hk
              · rfl
            · rintro rfl; simp [sec21SubWA, Language.Term.varFinset]
          change occ sec21SubWA U 3 ∈ d'.groups
          rw [hocc]; decide
        · have hocc : occ sec21SubWA U v = ∅ := by
            ext k
            simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl | rfl | rfl) hk
            · simp [sec21SubWA] at hk
            · exact hv1 (by simpa [sec21SubWA, Language.Term.varFinset] using hk)
            · exact hv2 (by simpa [sec21SubWA, Language.Term.varFinset] using hk)
            · exact hv3 (by simpa [sec21SubWA, Language.Term.varFinset] using hk)
          change occ sec21SubWA U v ∈ d'.groups
          rw [hocc]; decide
  · intro h
    have h3 := (sharingApprox_iff.1 h) 3
    change occ sec21SubXZWA U 3 ∈ d'.groups at h3
    rw [occ_sec21SubXZWA_three] at h3
    exact absurd h3 (by decide)
  · intro θ hθ
    refine sharingApprox_ground hθ (by decide) ?_
    intro hmem
    rcases mem_varsOf_iff.1 hmem with ⟨g, hg, h0g⟩
    have hcases : g = {1} ∨ g = {2} ∨ g = {1, 2} ∨ g = {3} ∨ g = ∅ := by simpa [d'] using hg
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp at h0g

/-- Section 2.2 worked example (`main.tex:314`): for
`d = [{{x,y}, ∅}, {x,z}, {x,y,z}]` (with `x=0, y=1, z=2, u=3`),
`{x/t(u,a), y/t(u,u), z/a}` and `{x/y, z/a}` are represented, whereas
`{x/t(u,u), y/t(u,u), z/a}` is not because `t(u,u)` is not linear. -/
theorem example_section22_shLin :
    let U : Finset ℕ := {0, 1, 2}
    let d : ShLinElem ℕ :=
      ⟨{{0, 1}, ∅}, {0, 2}, U, by decide, by decide, by decide,
        by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [U] using hx.1
          rcases hcases with rfl | rfl | rfl
          · decide
          · exfalso
            exact hx.2 (mem_varsOf_iff.2 ⟨{0, 1}, by decide, by decide⟩)
          · decide⟩
    let θ₁ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => paperApp2 (.var 3) paperConst
      | 1 => paperApp2 (.var 3) (.var 3)
      | 2 => paperConst
      | k => .var k
    let θ₂ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => .var 1
      | 2 => paperConst
      | k => .var k
    let θ₃ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => paperApp2 (.var 3) (.var 3)
      | 1 => paperApp2 (.var 3) (.var 3)
      | 2 => paperConst
      | k => .var k
    shLinApprox d θ₁ ∧ shLinApprox d θ₂ ∧ ¬ shLinApprox d θ₃ := by
  intro U d θ₁ θ₂ θ₃
  refine ⟨shLinApprox_iff.2 ⟨?_, ?_⟩, shLinApprox_iff.2 ⟨?_, ?_⟩, ?_⟩
  · intro v
    by_cases hv : v = 3
    · subst hv
      have hocc : occ θ₁ U 3 = {0, 1} := by
        ext k
        simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hk⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [θ₁] at hk
        · rintro (rfl | rfl) <;> simp [θ₁, Language.Term.varFinset]
      change occ θ₁ U 3 ∈ d.groups
      rw [hocc]; decide
    · have hocc : occ θ₁ U v = ∅ := by
        ext k
        simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl) hk
        · exact hv (by simpa [θ₁, Language.Term.varFinset] using hk)
        · exact hv (by simpa [θ₁, Language.Term.varFinset] using hk)
        · simp [θ₁] at hk
      change occ θ₁ U v ∈ d.groups
      rw [hocc]; decide
  · intro x hx
    have hx' : x = 0 ∨ x = 2 := by simpa [d] using hx
    rw [isLinearVar_iff, isLinearTerm_iff]
    rcases hx' with rfl | rfl
    · intro v
      simp only [θ₁, varCount_paperApp2, varCount_var, varCount_paperConst, add_zero]
      split_ifs <;> omega
    · intro v
      simp [θ₁]
  · intro v
    by_cases hv : v = 1
    · subst hv
      have hocc : occ θ₂ U 1 = {0, 1} := by
        ext k
        simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hk⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [θ₂] at hk
        · rintro (rfl | rfl) <;> simp [θ₂, Language.Term.varFinset]
      change occ θ₂ U 1 ∈ d.groups
      rw [hocc]; decide
    · have hocc : occ θ₂ U v = ∅ := by
        ext k
        simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl) hk
        · exact hv (by simpa [θ₂, Language.Term.varFinset] using hk)
        · exact hv (by simpa [θ₂, Language.Term.varFinset] using hk)
        · simp [θ₂] at hk
      change occ θ₂ U v ∈ d.groups
      rw [hocc]; decide
  · intro x hx
    have hx' : x = 0 ∨ x = 2 := by simpa [d] using hx
    rw [isLinearVar_iff]
    rcases hx' with rfl | rfl
    · exact isLinearTerm_var 1
    · rw [isLinearTerm_iff]
      intro v; simp [θ₂]
  · intro h
    have h0 := (shLinApprox_iff.1 h).2 0 (by decide) |>.varCount_le_one 3
    simp only [θ₃, varCount_paperApp2, varCount_var, ↓reduceIte] at h0
    omega

/-- Section 2.4 worked examples (`main.tex:347, 350` footnote 3):
1. In `{x/f(u,v,v), y/g(u,u,w), z/u}`, the 2-sharing group of `u` is `x y^ω z`.
2. `{x y^ω z}` is not downward closed w.r.t. linearity, while `{xyz, x y^ω z}` is. -/
theorem example_section24_twoSharingGroup :
    let U : Finset ℕ := {0, 1, 2}
    let θ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => paperApp3 (.var 3) (.var 4) (.var 4)
      | 1 => paperApp3 (.var 3) (.var 3) (.var 5)
      | 2 => .var 3
      | k => .var k
    let gNonlin : TwoSharingGroup ℕ := ⟨{0, 1, 2}, {1}, by decide⟩
    let gLin : TwoSharingGroup ℕ := ⟨{0, 1, 2}, ∅, by decide⟩
    occ2 θ U 3 = gNonlin ∧
      ¬ IsDownwardClosed ({gNonlin} : Finset (TwoSharingGroup ℕ)) ∧
      IsDownwardClosed ({gLin, gNonlin} : Finset (TwoSharingGroup ℕ)) := by
  intro U θ gNonlin gLin
  refine ⟨?_, ?_, ?_⟩
  · apply TwoSharingGroup.ext
    · ext k
      simp only [occ2_support, mem_occ_iff, U, gNonlin, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl) <;> simp [θ, Language.Term.varFinset]
    · ext k
      simp only [mem_occ2_nonlin_iff, U, gNonlin, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hcnt⟩
        · simp [θ] at hcnt
        · rfl
        · simp [θ] at hcnt
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), by simp [θ]⟩
  · intro hdc
    have hmem := (isDownwardClosed_iff.1 hdc) gNonlin (Finset.mem_singleton_self _) gLin
      (TwoSharingGroup.le_iff.2 ⟨rfl, Finset.empty_subset _⟩)
    have heq : gLin = gNonlin := Finset.mem_singleton.1 hmem
    have hne : gLin.nonlin ≠ gNonlin.nonlin := by decide
    exact hne (congrArg TwoSharingGroup.nonlin heq)
  · rw [isDownwardClosed_iff]
    intro g hg g' hle
    rw [TwoSharingGroup.le_iff] at hle
    rcases Finset.mem_insert.1 hg with rfl | hg1
    · have hn : g'.nonlin = ∅ := Finset.subset_empty.1 hle.2
      have heq : g' = gLin := TwoSharingGroup.ext hle.1 hn
      subst heq
      exact Finset.mem_insert_self _ _
    · have hgEq : g = gNonlin := Finset.mem_singleton.1 hg1
      subst hgEq
      have hcases : g'.nonlin = ∅ ∨ g'.nonlin = {1} :=
        Finset.subset_singleton_iff.1 hle.2
      rcases hcases with hn | hn
      · have heq : g' = gLin := TwoSharingGroup.ext hle.1 hn
        subst heq
        exact Finset.mem_insert_self _ _
      · have heq : g' = gNonlin := TwoSharingGroup.ext hle.1 hn
        subst heq
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Section 2.4 precision example and strict refinement of `ShLin²` over `ShLin`
(`main.tex:358`): `d = [{xy, y^ω z, ∅}, {x,y,z}]` accepts `θ₁ = {x/u, y/t(u,v,v), z/v}`
and rejects `θ₂ = {x/u, y/t(u,u,v), z/v}`, whereas `ShLin` assigns both substitutions the
exact same best abstraction `alphaShLin`. -/
theorem shLin2_strictly_refines_shLin :
    let U : Finset ℕ := {0, 1, 2}
    let gXY : TwoSharingGroup ℕ := ⟨{0, 1}, ∅, by decide⟩
    let gYwZ : TwoSharingGroup ℕ := ⟨{1, 2}, {1}, by decide⟩
    let d : ShLin2Elem ℕ :=
      ⟨{gXY, gYwZ, TwoSharingGroup.empty}, U,
        by
          intro g hg
          have hcases : g = gXY ∨ g = gYwZ ∨ g = TwoSharingGroup.empty := by simpa using hg
          rcases hcases with rfl | rfl | rfl
          · decide
          · decide
          · rw [TwoSharingGroup.empty_support]; exact Finset.empty_subset U,
        fun _ ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    let θ₁ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => .var 3
      | 1 => paperApp3 (.var 3) (.var 4) (.var 4)
      | 2 => .var 4
      | k => .var k
    let θ₂ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => .var 3
      | 1 => paperApp3 (.var 3) (.var 3) (.var 4)
      | 2 => .var 4
      | k => .var k
    shLin2Approx d θ₁ ∧ ¬ shLin2Approx d θ₂ ∧
      alphaShLin U θ₁ = alphaShLin U θ₂ ∧
      alphaShLin2 U θ₁ ≠ alphaShLin2 U θ₂ := by
  intro U gXY gYwZ d θ₁ θ₂
  have hocc1_3 : occ θ₁ U 3 = {0, 1} := by
    ext k
    simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hk⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [θ₁, Language.Term.varFinset] at hk
    · rintro (rfl | rfl) <;> simp [θ₁, Language.Term.varFinset]
  have hocc1_4 : occ θ₁ U 4 = {1, 2} := by
    ext k
    simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hk⟩
      · simp [θ₁, Language.Term.varFinset] at hk
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> simp [θ₁, Language.Term.varFinset]
  have hocc1_other : ∀ v, v ≠ 3 → v ≠ 4 → occ θ₁ U v = ∅ := by
    intro v hv3 hv4
    ext k
    simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl) hk
    · exact hv3 (by simpa [θ₁, Language.Term.varFinset] using hk)
    · have h : v = 3 ∨ v = 4 := by simpa [θ₁, Language.Term.varFinset] using hk
      rcases h with rfl | rfl <;> contradiction
    · exact hv4 (by simpa [θ₁, Language.Term.varFinset] using hk)
  have hocc2_3 : occ θ₂ U 3 = {0, 1} := by
    ext k
    simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hk⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [θ₂, Language.Term.varFinset] at hk
    · rintro (rfl | rfl) <;> simp [θ₂, Language.Term.varFinset]
  have hocc2_4 : occ θ₂ U 4 = {1, 2} := by
    ext k
    simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hk⟩
      · simp [θ₂, Language.Term.varFinset] at hk
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> simp [θ₂, Language.Term.varFinset]
  have hocc2_other : ∀ v, v ≠ 3 → v ≠ 4 → occ θ₂ U v = ∅ := by
    intro v hv3 hv4
    ext k
    simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl) hk
    · exact hv3 (by simpa [θ₂, Language.Term.varFinset] using hk)
    · have h : v = 3 ∨ v = 4 := by simpa [θ₂, Language.Term.varFinset] using hk
      rcases h with rfl | rfl <;> contradiction
    · exact hv4 (by simpa [θ₂, Language.Term.varFinset] using hk)
  have happrox1 : shLin2Approx d θ₁ := by
    rw [shLin2Approx_iff]
    intro v
    by_cases hv3 : v = 3
    · subst hv3
      refine ⟨gXY, Finset.mem_insert_self _ _, TwoSharingGroup.le_iff.2 ⟨?_, ?_⟩⟩
      · rw [occ2_support]; exact hocc1_3
      · intro x hx
        rcases mem_occ2_nonlin_iff.1 hx with ⟨hxU, hcnt⟩
        have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [d, U] using hxU
        rcases hcases with rfl | rfl | rfl <;> simp [θ₁] at hcnt
    · by_cases hv4 : v = 4
      · subst hv4
        refine ⟨gYwZ, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          TwoSharingGroup.le_iff.2 ⟨?_, ?_⟩⟩
        · rw [occ2_support]; exact hocc1_4
        · intro x hx
          rcases mem_occ2_nonlin_iff.1 hx with ⟨hxU, hcnt⟩
          have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [d, U] using hxU
          rcases hcases with rfl | rfl | rfl
          · simp [θ₁] at hcnt
          · exact Finset.mem_singleton_self 1
          · simp [θ₁] at hcnt
      · refine ⟨TwoSharingGroup.empty,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          TwoSharingGroup.le_iff.2 ⟨?_, ?_⟩⟩
        · rw [occ2_support, TwoSharingGroup.empty_support]
          exact hocc1_other v hv3 hv4
        · intro x hx
          have hsub : x ∈ (occ2 θ₁ d.vars v).support := (occ2 θ₁ d.vars v).nonlin_subset hx
          rw [occ2_support] at hsub
          have hsub' : x ∈ occ θ₁ U v := hsub
          rw [hocc1_other v hv3 hv4] at hsub'
          exact absurd hsub' (Finset.notMem_empty x)
  have hnot2 : ¬ shLin2Approx d θ₂ := by
    intro h
    rcases (shLin2Approx_iff.1 h) 3 with ⟨g, hg, hle⟩
    rcases TwoSharingGroup.le_iff.1 hle with ⟨hs, hn⟩
    have h1n : 1 ∈ (occ2 θ₂ d.vars 3).nonlin := by
      refine mem_occ2_nonlin_iff.2 ⟨by decide, ?_⟩
      simp [θ₂]
    have h1g : 1 ∈ g.nonlin := hn h1n
    have hsg : g.support = {0, 1} := by
      rw [← hs, occ2_support]
      exact hocc2_3
    have hcases : g = gXY ∨ g = gYwZ ∨ g = TwoSharingGroup.empty := by simpa [d] using hg
    rcases hcases with rfl | rfl | rfl
    · exact absurd h1g (Finset.notMem_empty 1)
    · exact absurd hsg (by decide)
    · rw [TwoSharingGroup.empty_nonlin] at h1g
      exact absurd h1g (Finset.notMem_empty 1)
  refine ⟨happrox1, hnot2, ?_, ?_⟩
  · apply ShLinDomain.ext
    · ext g
      rw [alphaShLin_groups, alphaShLin_groups, mem_alphaSharing_iff, mem_alphaSharing_iff]
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨v, ?_⟩
        by_cases hv3 : v = 3
        · subst hv3; rw [hocc1_3, hocc2_3]
        · by_cases hv4 : v = 4
          · subst hv4; rw [hocc1_4, hocc2_4]
          · rw [hocc1_other v hv3 hv4, hocc2_other v hv3 hv4]
      · rintro ⟨v, rfl⟩
        refine ⟨v, ?_⟩
        by_cases hv3 : v = 3
        · subst hv3; rw [hocc1_3, hocc2_3]
        · by_cases hv4 : v = 4
          · subst hv4; rw [hocc1_4, hocc2_4]
          · rw [hocc1_other v hv3 hv4, hocc2_other v hv3 hv4]
    · ext x
      rw [mem_alphaShLin_lin_iff, mem_alphaShLin_lin_iff]
      constructor
      · rintro ⟨hxU, hlin⟩
        refine ⟨hxU, ?_⟩
        have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [U] using hxU
        rcases hcases with rfl | rfl | rfl
        · rw [isLinearVar_iff]; exact isLinearTerm_var 3
        · exfalso
          have h4 := hlin.varCount_le_one 4
          simp only [θ₁, varCount_paperApp3, varCount_var, ↓reduceIte] at h4
          omega
        · rw [isLinearVar_iff]; exact isLinearTerm_var 4
      · rintro ⟨hxU, hlin⟩
        refine ⟨hxU, ?_⟩
        have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [U] using hxU
        rcases hcases with rfl | rfl | rfl
        · rw [isLinearVar_iff]; exact isLinearTerm_var 3
        · exfalso
          have h3 := hlin.varCount_le_one 3
          simp only [θ₂, varCount_paperApp3, varCount_var, ↓reduceIte] at h3
          omega
        · rw [isLinearVar_iff]; exact isLinearTerm_var 4
  · intro heq
    have hmem : occ2 θ₂ U 3 ∈ (alphaShLin2 U θ₂).groups :=
      (mem_alphaShLin2_iff U θ₂ _).2 ⟨3, le_rfl⟩
    rw [← heq] at hmem
    rcases (mem_alphaShLin2_iff U θ₁ _).1 hmem with ⟨v, hle⟩
    rcases TwoSharingGroup.le_iff.1 hle with ⟨hs, hn⟩
    have h1n : 1 ∈ (occ2 θ₂ U 3).nonlin := by
      refine mem_occ2_nonlin_iff.2 ⟨by decide, ?_⟩
      simp [θ₂]
    have h1v : 1 ∈ (occ2 θ₁ U v).nonlin := hn h1n
    have hsv : (occ2 θ₁ U v).support = {0, 1} := by
      rw [← hs, occ2_support]
      exact hocc2_3
    by_cases hv3 : v = 3
    · subst hv3
      have hcnt := (mem_occ2_nonlin_iff.1 h1v).2
      simp [θ₁] at hcnt
    · by_cases hv4 : v = 4
      · subst hv4
        rw [occ2_support, hocc1_4] at hsv
        exact absurd hsv (by decide)
      · rw [occ2_support, hocc1_other v hv3 hv4] at hsv
        exact absurd hsv (by decide)

end DomainExamples

end Papers.arxiv_2606_10056
