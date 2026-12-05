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
# Linearity and Its Impact on Sharing Precision (`arXiv:2606.10056`, Section 2.3)

Formalizes the precision comparison between `Sharing` and `ShLin` under unification with
`E = { x = f(y, z) }` from Section 2.3 (`main.tex:317-340`) of Scozzari and Amato
(`arXiv:2606.10056`).

## Main definitions

* `Papers.arxiv_2606_10056.mguXEqFyz`: exact concrete most-general unifier of a
  substitution `θ` with the equation `x = f(y, z)` (for fresh variables `y, z`).

## Main results

* `Papers.arxiv_2606_10056.mguXEqFyz_unifies`: whenever `mguXEqFyz` succeeds on fresh
  `y, z`, the resulting substitution unifies `{ x = f(y, z) }`.
* `Papers.arxiv_2606_10056.mguXEqFyz_shLin_linear_sound`: unifying any substitution
  abstracted by `S₁ = [{{x}, ∅}, {x}, {x}]` with `x = f(y, z)` is soundly abstracted by
  `R₁ = [{{x,y}, {x,z}, ∅}, {x,y,z}, {x,y,z}]` (excluding `{x, y, z}`).
* `Papers.arxiv_2606_10056.section23_precision_separation`: proves all claims of
  Section 2.3 (`main.tex:325-339`):
  1. `θ₁ = {x/f(u,v)}` and `θ₂ = {x/f(u,u)}` have the identical `Sharing` abstraction
     `S = [{{x}, ∅}, {x}]`, but distinct `ShLin` abstractions `S₁ < S₂`.
  2. Every sound `Sharing` abstraction of unifying `S` with `{x = f(y, z)}` must include
     the spurious sharing group `{x, y, z}` (witnessed by `θ₂`).
  3. `R₁` is both sound and exact (attained by `θ₁`) for unifying `S₁` with `{x = f(y, z)}`
     in `ShLin`, and strictly refines `R₂ = [{{x,y}, {x,z}, {x,y,z}, ∅}, ∅, {x,y,z}]`.
-/

public section

namespace Papers.arxiv_2606_10056

open FirstOrder

section ConcreteUnifyF2

variable {V : Type*} [DecidableEq V]

/-- Exact concrete most-general unifier of a substitution `θ` with the equation
`x = f₂(y, z)` when `y` and `z` are fresh with respect to `θ x` (`main.tex:325-339`).
Returns `none` if `θ x` has a non-`f₂` top-level function symbol. -/
def mguXEqFyz (x y z : V) (θ : Subst paperLang V) : Option (Subst paperLang V) :=
  match θ x with
  | .var w =>
    let δ : Subst paperLang V := fun u ↦
      if u = w then paperApp2 (.var y) (.var z) else .var u
    some (substComp δ θ)
  | .func PaperFunc.f2 ts =>
    some fun v ↦
      if v = y then ts 0
      else if v = z then ts 1
      else θ v
  | .func _ _ => none

/-- Equation lemma for `mguXEqFyz` when `θ x = f₂(t₁, t₂)`. -/
theorem mguXEqFyz_paperApp2 {x y z : V} {θ : Subst paperLang V}
    {t₁ t₂ : paperLang.Term V} (h : θ x = paperApp2 t₁ t₂) :
    mguXEqFyz x y z θ =
      some (fun v ↦ if v = y then t₁ else if v = z then t₂ else θ v) := by
  unfold mguXEqFyz
  rw [h, paperApp2_eq_func]
  rfl

/-- When `y, z` are distinct from `x` and fresh with respect to `θ` (`θ y = var y`,
`θ z = var z`, `y, z ∉ vars(θ x)`), every successful `mguXEqFyz x y z θ` unifies the
equation `x = f₂(y, z)`. -/
theorem mguXEqFyz_unifies {x y z : V} {θ σ : Subst paperLang V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hθy : θ y = .var y) (hθz : θ z = .var z)
    (hyfresh : y ∉ (θ x).varFinset) (hzfresh : z ∉ (θ x).varFinset)
    (hmgu : mguXEqFyz x y z θ = some σ) :
    Unifies σ {(.var x, paperApp2 (.var y) (.var z))} := by
  rw [unifies_iff]
  intro e he
  rcases Set.mem_singleton_iff.1 he with rfl
  simp only [Language.Term.subst, subst_paperApp2]
  unfold mguXEqFyz at hmgu
  cases hθx : θ x with
  | var w =>
    rw [hθx] at hmgu
    injection hmgu with hσ
    subst hσ
    have hwy : y ≠ w := by
      intro h
      subst h
      rw [hθx] at hyfresh
      exact hyfresh (by simp [Language.Term.varFinset])
    have hwz : z ≠ w := by
      intro h
      subst h
      rw [hθx] at hzfresh
      exact hzfresh (by simp [Language.Term.varFinset])
    simp only [substComp_apply, hθx, hθy, hθz, Language.Term.subst, ↓reduceIte, hwy, hwz]
  | func f ts =>
    cases f with
    | a => rw [hθx] at hmgu; cases hmgu
    | f1 => rw [hθx] at hmgu; cases hmgu
    | g3 => rw [hθx] at hmgu; cases hmgu
    | f2 =>
      rw [hθx] at hmgu
      injection hmgu with hσ
      subst hσ
      simp only [hxy, hxz, ↓reduceIte, hθx, Ne.symm hyz]
      rw [paperApp2_eq_func]
      congr 1
      ext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl

/-- Any unifier `σ` of `x = f₂(y, z)` induces only sharing groups in
`{{x, y}, {x, z}, {x, y, z}, ∅}` over `{x, y, z}`. -/
theorem unifier_f2_sharingApprox {x y z : V} {σ : Subst paperLang V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hunif : Unifies σ {(.var x, paperApp2 (.var y) (.var z))}) :
    ∀ v : V,
      occ σ ({x, y, z} : Finset V) v ∈
        ({({x, y} : Finset V), {x, z}, {x, y, z}, ∅} : Finset (Finset V)) := by
  have heq : σ x = paperApp2 (σ y) (σ z) := by
    have h := (unifies_iff.1 hunif) _ (Set.mem_singleton _)
    simpa [Language.Term.subst, subst_paperApp2] using h
  have hvars : (σ x).varFinset = (σ y).varFinset ∪ (σ z).varFinset := by
    rw [heq, varFinset_paperApp2]
  intro v
  by_cases hvy : v ∈ (σ y).varFinset <;> by_cases hvz : v ∈ (σ z).varFinset
  · have hocc : occ σ {x, y, z} v = {x, y, z} := by
      ext k
      simp only [mem_occ_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, by rw [hvars]; exact Finset.mem_union_left _ hvy⟩
        · exact ⟨Or.inr (Or.inl rfl), hvy⟩
        · exact ⟨Or.inr (Or.inr rfl), hvz⟩
    rw [hocc]
    simp
  · have hocc : occ σ {x, y, z} v = {x, y} := by
      ext k
      simp only [mem_occ_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hk⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hk hvz
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by rw [hvars]; exact Finset.mem_union_left _ hvy⟩
        · exact ⟨Or.inr (Or.inl rfl), hvy⟩
    rw [hocc]
    simp
  · have hocc : occ σ {x, y, z} v = {x, z} := by
      ext k
      simp only [mem_occ_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hk⟩
        · exact Or.inl rfl
        · exact absurd hk hvy
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by rw [hvars]; exact Finset.mem_union_right _ hvz⟩
        · exact ⟨Or.inr (Or.inr rfl), hvz⟩
    rw [hocc]
    simp
  · have hocc : occ σ {x, y, z} v = ∅ := by
      ext k
      simp only [mem_occ_iff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl | rfl) hk
      · rw [hvars, Finset.mem_union] at hk
        exact hk.elim hvy hvz
      · exact hvy hk
      · exact hvz hk
    rw [hocc]
    simp

/-- Soundness of `mgu(S₁, {x = f(y, z)}) = [{{x,y}, {x,z}, ∅}, {x,y,z}, {x,y,z}]` in
`ShLin` (`main.tex:335-336`): whenever `θ x` is linear and `mguXEqFyz x y z θ = some σ`
with fresh `y, z`, `σ` makes `x, y, z` all linear and never produces the sharing group
`{x, y, z}`. -/
theorem mguXEqFyz_shLin_linear_sound {x y z : V} {θ σ : Subst paperLang V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hθy : θ y = .var y) (hθz : θ z = .var z)
    (hyfresh : y ∉ (θ x).varFinset) (hzfresh : z ∉ (θ x).varFinset)
    (hlin : IsLinearVar θ x)
    (hmgu : mguXEqFyz x y z θ = some σ) :
    (∀ v : V,
      occ σ ({x, y, z} : Finset V) v ∈
        ({({x, y} : Finset V), {x, z}, ∅} : Finset (Finset V))) ∧
      (∀ k ∈ ({x, y, z} : Finset V), IsLinearVar σ k) := by
  have hunif : Unifies σ {(.var x, paperApp2 (.var y) (.var z))} :=
    mguXEqFyz_unifies hxy hxz hyz hθy hθz hyfresh hzfresh hmgu
  have heq : σ x = paperApp2 (σ y) (σ z) := by
    have h := (unifies_iff.1 hunif) _ (Set.mem_singleton _)
    simpa [Language.Term.subst, subst_paperApp2] using h
  have hlinX : IsLinearVar σ x := by
    unfold mguXEqFyz at hmgu
    cases hθx : θ x with
    | var w =>
      rw [hθx] at hmgu
      injection hmgu with hσ
      subst hσ
      rw [isLinearVar_iff, isLinearTerm_iff]
      intro v
      simp only [substComp_apply, hθx, Language.Term.subst, ↓reduceIte, varCount_paperApp2,
        varCount_var]
      split_ifs <;> simp_all
    | func f ts =>
      cases f with
      | a => rw [hθx] at hmgu; cases hmgu
      | f1 => rw [hθx] at hmgu; cases hmgu
      | g3 => rw [hθx] at hmgu; cases hmgu
      | f2 =>
        rw [hθx] at hmgu
        injection hmgu with hσ
        subst hσ
        rw [isLinearVar_iff]
        simp only [hxy, hxz, ↓reduceIte]
        exact isLinearVar_iff.1 hlin
  have hlinY : IsLinearVar σ y := by
    rw [isLinearVar_iff, isLinearTerm_iff]
    intro v
    have hx := hlinX.varCount_le_one v
    rw [heq, varCount_paperApp2] at hx
    omega
  have hlinZ : IsLinearVar σ z := by
    rw [isLinearVar_iff, isLinearTerm_iff]
    intro v
    have hx := hlinX.varCount_le_one v
    rw [heq, varCount_paperApp2] at hx
    omega
  have hdisj : Disjoint (σ y).varFinset (σ z).varFinset := by
    rw [Finset.disjoint_left]
    intro v hvy hvz
    have hy1 : 1 ≤ varCount v (σ y) := (varCount_pos_iff_mem_varFinset v (σ y)).2 hvy
    have hz1 : 1 ≤ varCount v (σ z) := (varCount_pos_iff_mem_varFinset v (σ z)).2 hvz
    have hx := hlinX.varCount_le_one v
    rw [heq, varCount_paperApp2] at hx
    omega
  refine ⟨fun v ↦ ?_, fun k hk ↦ ?_⟩
  · have hall := unifier_f2_sharingApprox hxy hxz hyz hunif v
    rcases Finset.mem_insert.1 hall with h1 | hall
    · rw [h1]; simp
    · rcases Finset.mem_insert.1 hall with h2 | hall
      · rw [h2]; simp
      · rcases Finset.mem_insert.1 hall with h3 | h4
        · exfalso
          have hyMem : y ∈ occ σ {x, y, z} v := by rw [h3]; simp
          have hzMem : z ∈ occ σ {x, y, z} v := by rw [h3]; simp
          exact Finset.disjoint_left.1 hdisj (mem_occ_iff.1 hyMem).2 (mem_occ_iff.1 hzMem).2
        · rw [Finset.mem_singleton.1 h4]; simp
  · rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hlinX
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hlinY
      · rw [Finset.mem_singleton.1 hk]
        exact hlinZ

end ConcreteUnifyF2

section Section23Comparison

/-- Section 2.3 precision separation theorem (`main.tex:325-339`, with `x=0, y=1, z=2,
u=3, v=4`):
1. `θ₁ = {x/f(u,v)}` and `θ₂ = {x/f(u,u)}` collapse to the same `Sharing` element
   `S = [{{x}, ∅}, {x}]`, but separate strictly in `ShLin` as `S₁ < S₂`.
2. Unifying `θ₂` with `{x = f(y, z)}` yields a unifier `σ₂` with `occ σ₂ {x,y,z} u = {x,y,z}`,
   forcing every sound `Sharing` abstract unification of `S` with `{x = f(y, z)}` (and
   every sound `ShLin` abstract unification of `S₂`) to include `{x, y, z}`.
3. Unifying `θ₁` with `{x = f(y, z)}` yields `σ₁` whose exact `ShLin` abstraction is
   `R₁ = [{{x,y}, {x,z}, ∅}, {x,y,z}, {x,y,z}]`, which excludes `{x, y, z}` and satisfies
   `R₁ < R₂` in `ShLinDomain {x, y, z}`. -/
theorem section23_precision_separation :
    let Ux : Finset ℕ := {0}
    let Uxyz : Finset ℕ := {0, 1, 2}
    let θ₁ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => paperApp2 (.var 3) (.var 4)
      | k => .var k
    let θ₂ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => paperApp2 (.var 3) (.var 3)
      | k => .var k
    let Ssh : SharingDomain Ux := ⟨{{0}, ∅}, by decide, by decide⟩
    let S₁ : ShLinDomain Ux := ⟨{{0}, ∅}, {0}, by decide, by decide, by decide,
      fun x hx ↦ by
        rw [Finset.mem_sdiff] at hx
        exact hx.1⟩
    let S₂ : ShLinDomain Ux := ⟨{{0}, ∅}, ∅, by decide, by decide, by decide,
      fun x hx ↦ by
        rw [Finset.mem_sdiff] at hx
        have hx0 : x = 0 := by simpa [Ux] using hx.1
        subst hx0
        exact absurd (mem_varsOf_iff.2 ⟨{0}, by decide, by decide⟩) hx.2⟩
    let R₁ : ShLinDomain Uxyz :=
      ⟨{{0, 1}, {0, 2}, ∅}, {0, 1, 2}, by decide, by decide, by decide,
        fun x hx ↦ (Finset.mem_sdiff.1 hx).1⟩
    let R₂ : ShLinDomain Uxyz :=
      ⟨{{0, 1}, {0, 2}, {0, 1, 2}, ∅}, ∅, by decide, by decide, by decide,
        fun x hx ↦ by
          rw [Finset.mem_sdiff] at hx
          have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [Uxyz] using hx.1
          exfalso
          rcases hcases with rfl | rfl | rfl
          · exact hx.2 (mem_varsOf_iff.2 ⟨{0, 1}, by decide, by decide⟩)
          · exact hx.2 (mem_varsOf_iff.2 ⟨{0, 1}, by decide, by decide⟩)
          · exact hx.2 (mem_varsOf_iff.2 ⟨{0, 2}, by decide, by decide⟩)⟩
    alphaSharing Ux θ₁ = Ssh ∧
      alphaSharing Ux θ₂ = Ssh ∧
      alphaShLin Ux θ₁ = S₁ ∧
      alphaShLin Ux θ₂ = S₂ ∧
      S₁ < S₂ ∧
      R₁ < R₂ ∧
      (∀ d : SharingDomain Uxyz,
        (∀ θ σ, sharingApprox Ssh.toElem θ → mguXEqFyz 0 1 2 θ = some σ →
          sharingApprox d.toElem σ) →
        ({0, 1, 2} : Finset ℕ) ∈ d.groups) ∧
      (∃ σ₁, mguXEqFyz 0 1 2 θ₁ = some σ₁ ∧ alphaShLin Uxyz σ₁ = R₁) ∧
      (∀ θ σ,
        θ 1 = .var 1 → θ 2 = .var 2 →
        1 ∉ (θ 0).varFinset → 2 ∉ (θ 0).varFinset →
        shLinApprox S₁.toElem θ → mguXEqFyz 0 1 2 θ = some σ →
        shLinApprox R₁.toElem σ) := by
  intro Ux Uxyz θ₁ θ₂ Ssh S₁ S₂ R₁ R₂
  have hocc1 : ∀ v : ℕ, occ θ₁ Ux v = if v = 3 ∨ v = 4 then {0} else ∅ := by
    intro v
    ext k
    simp only [mem_occ_iff, Ux, Finset.mem_singleton]
    split_ifs with hv
    · simp only [Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        refine ⟨rfl, ?_⟩
        rcases hv with rfl | rfl <;> simp [θ₁, Language.Term.varFinset]
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro rfl hk
      have h : v = 3 ∨ v = 4 := by simpa [θ₁, Language.Term.varFinset] using hk
      exact hv h
  have hocc2 : ∀ v : ℕ, occ θ₂ Ux v = if v = 3 then {0} else ∅ := by
    intro v
    ext k
    simp only [mem_occ_iff, Ux, Finset.mem_singleton]
    split_ifs with hv
    · subst hv
      simp only [Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl; exact ⟨rfl, by simp [θ₂, Language.Term.varFinset]⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro rfl hk
      have h : v = 3 := by simpa [θ₂, Language.Term.varFinset] using hk
      exact hv h
  have hsh1 : alphaSharing Ux θ₁ = Ssh := by
    apply SharingDomain.ext
    ext g
    rw [mem_alphaSharing_iff]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hocc1 v]
      split_ifs <;> decide
    · intro hg
      have hcases : g = {0} ∨ g = ∅ := by simpa [Ssh] using hg
      rcases hcases with rfl | rfl
      · exact ⟨3, by rw [hocc1 3]; simp⟩
      · exact ⟨0, by rw [hocc1 0]; simp⟩
  have hsh2 : alphaSharing Ux θ₂ = Ssh := by
    apply SharingDomain.ext
    ext g
    rw [mem_alphaSharing_iff]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hocc2 v]
      split_ifs <;> decide
    · intro hg
      have hcases : g = {0} ∨ g = ∅ := by simpa [Ssh] using hg
      rcases hcases with rfl | rfl
      · exact ⟨3, by rw [hocc2 3]; simp⟩
      · exact ⟨0, by rw [hocc2 0]; simp⟩
  have hlin1 : IsLinearVar θ₁ 0 := by
    rw [isLinearVar_iff, isLinearTerm_iff]
    intro v
    simp only [θ₁, varCount_paperApp2, varCount_var]
    split_ifs <;> omega
  have hnotlin2 : ¬ IsLinearVar θ₂ 0 := by
    intro h
    have h3 := h.varCount_le_one 3
    simp only [θ₂, varCount_paperApp2, varCount_var, ↓reduceIte] at h3
    omega
  have hsl1 : alphaShLin Ux θ₁ = S₁ := by
    apply ShLinDomain.ext
    · rw [alphaShLin_groups]
      exact congrArg SharingDomain.groups hsh1
    · ext k
      rw [mem_alphaShLin_lin_iff]
      simp only [Ux, S₁, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl; exact ⟨rfl, hlin1⟩
  have hsl2 : alphaShLin Ux θ₂ = S₂ := by
    apply ShLinDomain.ext
    · rw [alphaShLin_groups]
      exact congrArg SharingDomain.groups hsh2
    · ext k
      rw [mem_alphaShLin_lin_iff]
      simp only [Ux, S₂, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact hnotlin2
  have hS1_lt_S2 : S₁ < S₂ := by
    rw [lt_iff_le_and_ne]
    refine ⟨ShLinDomain.le_iff.2 ⟨by decide, by decide⟩, fun h ↦ ?_⟩
    have hlinEq := congrArg ShLinDomain.lin h
    exact absurd hlinEq (by decide)
  have hR1_lt_R2 : R₁ < R₂ := by
    rw [lt_iff_le_and_ne]
    refine ⟨ShLinDomain.le_iff.2 ⟨by decide, by decide⟩, fun h ↦ ?_⟩
    have hlinEq := congrArg ShLinDomain.lin h
    exact absurd hlinEq (by decide)
  refine ⟨hsh1, hsh2, hsl1, hsl2, hS1_lt_S2, hR1_lt_R2, ?_, ?_, ?_⟩
  · intro d hd
    let σ₂ : Subst paperLang ℕ := fun v ↦
      if v = 1 then .var 3
      else if v = 2 then .var 3
      else θ₂ v
    have hmgu2 : mguXEqFyz 0 1 2 θ₂ = some σ₂ := by
      unfold mguXEqFyz
      have h0 : θ₂ 0 = Language.Term.func PaperFunc.f2 ![.var 3, .var 3] := paperApp2_eq_func _ _
      rw [h0]
      rfl
    have happrox2 : sharingApprox Ssh.toElem θ₂ := by
      rw [← hsh2, sharingApprox_iff]
      intro v
      rw [SharingDomain.toElem_groups, SharingDomain.toElem_vars, mem_alphaSharing_iff]
      exact ⟨v, rfl⟩
    have hdσ₂ := (sharingApprox_iff.1 (hd θ₂ σ₂ happrox2 hmgu2)) 3
    have hocc : occ σ₂ Uxyz 3 = {0, 1, 2} := by
      ext k
      simp only [mem_occ_iff, Uxyz, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl | rfl) <;> simp [σ₂, θ₂, Language.Term.varFinset]
    simpa [hocc] using hdσ₂
  · let σ₁ : Subst paperLang ℕ := fun v ↦
      if v = 1 then .var 3
      else if v = 2 then .var 4
      else θ₁ v
    have hmgu1 : mguXEqFyz 0 1 2 θ₁ = some σ₁ := by
      unfold mguXEqFyz
      have h0 : θ₁ 0 = Language.Term.func PaperFunc.f2 ![.var 3, .var 4] := paperApp2_eq_func _ _
      rw [h0]
      rfl
    refine ⟨σ₁, hmgu1, ?_⟩
    apply ShLinDomain.ext
    · ext g
      rw [alphaShLin_groups, mem_alphaSharing_iff]
      have hocc_σ₁ : ∀ v : ℕ,
          occ σ₁ Uxyz v = if v = 3 then {0, 1} else if v = 4 then {0, 2} else ∅ := by
        intro v
        ext k
        simp only [mem_occ_iff, Uxyz, Finset.mem_insert, Finset.mem_singleton]
        split_ifs with hv3 hv4
        · subst hv3
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hk⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp [σ₁, Language.Term.varFinset] at hk
          · rintro (rfl | rfl) <;> simp [σ₁, θ₁, Language.Term.varFinset]
        · subst hv4
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hk⟩
            · exact Or.inl rfl
            · simp [σ₁, Language.Term.varFinset] at hk
            · exact Or.inr rfl
          · rintro (rfl | rfl) <;> simp [σ₁, θ₁, Language.Term.varFinset]
        · simp only [Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl | rfl) hk
          · have h : v = 3 ∨ v = 4 := by
              simpa [σ₁, θ₁, Language.Term.varFinset] using hk
            rcases h with rfl | rfl <;> contradiction
          · exact hv3 (by simpa [σ₁, Language.Term.varFinset] using hk)
          · exact hv4 (by simpa [σ₁, Language.Term.varFinset] using hk)
      constructor
      · rintro ⟨v, rfl⟩
        rw [hocc_σ₁ v]
        split_ifs <;> decide
      · intro hg
        have hcases : g = {0, 1} ∨ g = {0, 2} ∨ g = ∅ := by simpa [R₁] using hg
        rcases hcases with rfl | rfl | rfl
        · exact ⟨3, by rw [hocc_σ₁ 3]; simp⟩
        · exact ⟨4, by rw [hocc_σ₁ 4]; simp⟩
        · exact ⟨0, by rw [hocc_σ₁ 0]; simp⟩
    · ext k
      rw [mem_alphaShLin_lin_iff]
      simp only [Uxyz, R₁]
      constructor
      · exact And.left
      · intro hk
        refine ⟨hk, ?_⟩
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using hk
        rcases hcases with rfl | rfl | rfl
        · rw [isLinearVar_iff]
          have hσ10 : σ₁ 0 = θ₁ 0 := rfl
          rw [hσ10]
          exact isLinearVar_iff.1 hlin1
        · rw [isLinearVar_iff]; exact isLinearTerm_var (L := paperLang) 3
        · rw [isLinearVar_iff]; exact isLinearTerm_var (L := paperLang) 4
  · intro θ σ hθ1 hθ2 h1f h2f happrox hmgu
    have h0lin : IsLinearVar θ 0 :=
      (shLinApprox_iff.1 happrox).2 0 (by rw [ShLinDomain.toElem_lin]; decide)
    rw [shLinApprox_iff, ShLinDomain.toElem_vars, ShLinDomain.toElem_groups, ShLinDomain.toElem_lin]
    exact mguXEqFyz_shLin_linear_sound (by decide) (by decide) (by decide)
      hθ1 hθ2 h1f h2f h0lin hmgu

end Section23Comparison

end Papers.arxiv_2606_10056
