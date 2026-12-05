module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexa Gopaulsingh, "When are Two Subgroups
   Independent?", arXiv:2603.11309 (v2), https://arxiv.org/abs/2603.11309v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2603_11309.Defs

/-!
# Normal-Closure Separation and Alternating-Word Characterizations

Formalizes the first half of Section 2.2 (lines 204–324) of Alexa Gopaulsingh,
*When are Two Subgroups Independent?* (`arXiv:2603.11309v2`,
`When_are_Two_Subgroups_Independent.tex`), developing the
factorwise evaluation of join extensions on alternating words, necessity of normal-closure
separation and almost disjointness for subgroup independence, the relation characterization of
incompatibility, the equivalence between `B`-separation and `(id, triv)` compatibility via
telescoping conjugation, the endomorphism-rigidity criterion used in Examples `\label{mainEg}`
and `\label{ZalansFavourite}`, and separate factor cancellation in alternating relations.

## Main declarations

- `Papers.arxiv_2603_11309.joinExtension_eval_list_prod`: any join extension
  `γ` acts factorwise on alternating products `∏ (aᵢ * bᵢ)`.
- `Papers.arxiv_2603_11309.isSeparatedFrom_of_isJoinCompatible_id_one`:
  `(id, 1)` compatibility implies `A` is `B`-separated.
- `Papers.arxiv_2603_11309.isSeparatedFrom_and_symm_of_isIndependent`,
  `inf_normalClosureOfIn_eq_bot_of_isIndependent`: subgroup independence implies mutual
  normal-closure separation.
- `Papers.arxiv_2603_11309.disjoint_of_isIndependent`: subgroup independence
  implies almost disjointness `A ⊓ B = ⊥`.
- `not_isIndependent_of_exists_not_isPairSeparatedInJoin`: any non-separated pair `(a, b) ∈ A ×
  B` certifies dependence.
- `Papers.arxiv_2603_11309.isJoinCompatible_iff_forall_list_prod_eq_one`,
  `Papers.arxiv_2603_11309.exists_hom_list_prod_of_not_isIndependent`:
  alternating-relation characterization of compatibility and non-independence.
- `Papers.arxiv_2603_11309.isSeparatedFrom_iff_isJoinCompatible_id_one`:
  `A` is `B`-separated if and only if `(id, 1)` is compatible with `(A, B)`.
- `Papers.arxiv_2603_11309.isIndependent_iff_separated_of_end_eq_id_or_one`,
  `Papers.arxiv_2603_11309.end_eq_id_or_one_of_natCard_eq_two`: endomorphism-rigidity
  criterion used in Examples `\label{mainEg}` (line 460) and `\label{ZalansFavourite}`
  (line 474) of `arXiv:2603.11309v2`.
- `list_prod_fst_and_snd_eq_one_of_separated`: mutual separation forces `∏ aᵢ = 1` and `∏ bᵢ =
  1` in every
  trivial alternating product `∏ (aᵢ * bᵢ) = 1`.

## Source correspondence

- `When_are_Two_Subgroups_Independent.tex`, Section 2.2:
  - Proposition `\label{P2.1}` (lines 208–215): `joinExtension_eval_list_prod`,
    `joinExtension_eval_joinListEval`.
  - Lemma `\label{L2.1}` (lines 219–226): `isSeparatedFrom_of_isJoinCompatible_id_one`.
  - Theorem `\label{mainTheorem}` (lines 234–242):
    `inf_normalClosureOfIn_eq_bot_of_isIndependent`,
    `isSeparatedFrom_and_symm_of_isIndependent`.
  - Corollary `\label{C2.1}` (lines 246–252): `disjoint_of_isIndependent`.
  - Corollary `\label{useful-form}` (lines 254–260):
    `not_isIndependent_of_exists_not_isPairSeparatedInJoin`.
  - Proposition `\label{notIndep}` (lines 272–286):
    `exists_hom_list_prod_of_not_isIndependent`.
  - Theorem `\label{T2.2}` (lines 290–307): `isSeparatedFrom_iff_isJoinCompatible_id_one`.
  - Lemma `\label{productsInJoin}` (lines 314–324):
    `list_prod_fst_and_snd_eq_one_of_separated`.
  - Endomorphism-rigidity criterion used in Examples `\label{mainEg}` (line 460) and
    `\label{ZalansFavourite}` (line 474):
    `isIndependent_iff_separated_of_end_eq_id_or_one`, `end_eq_id_or_one_of_natCard_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11309

open Subgroup

variable {G : Type*} [Group G]

/-- Any endomorphism `γ` of `↥(A ⊔ B)` extending `(α, β)` acts factorwise on alternating finite
products `∏ (aᵢ * bᵢ)` inside `↥(A ⊔ B)`. -/
theorem joinExtension_eval_list_prod {A B : Subgroup G} {α : A →* A} {β : B →* B}
    {γ : ↥(A ⊔ B) →* ↥(A ⊔ B)}
    (hA : γ.comp (inclusion le_sup_left) = (inclusion le_sup_left).comp α)
    (hB : γ.comp (inclusion le_sup_right) = (inclusion le_sup_right).comp β)
    (l : List (A × B)) :
    γ ((l.map fun p ↦ inclusion le_sup_left p.1 * inclusion le_sup_right p.2).prod) =
      (l.map fun p ↦ inclusion le_sup_left (α p.1) * inclusion le_sup_right (β p.2)).prod := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [ih]
    congr 1
    have ha : γ (inclusion le_sup_left p.1) = inclusion le_sup_left (α p.1) :=
      DFunLike.congr_fun hA p.1
    have hb : γ (inclusion le_sup_right p.2) = inclusion le_sup_right (β p.2) :=
      DFunLike.congr_fun hB p.2
    rw [ha, hb]

/-- `joinListEval` reformulation of `joinExtension_eval_list_prod`. -/
theorem joinExtension_eval_joinListEval {A B : Subgroup G} {α : A →* A} {β : B →* B}
    {γ : ↥(A ⊔ B) →* ↥(A ⊔ B)}
    (hA : γ.comp (inclusion le_sup_left) = (inclusion le_sup_left).comp α)
    (hB : γ.comp (inclusion le_sup_right) = (inclusion le_sup_right).comp β)
    (l : List (A × B)) :
    γ (joinListEval A B (MonoidHom.id A) (MonoidHom.id B) l) = joinListEval A B α β l := by
  simpa [joinListEval_def] using joinExtension_eval_list_prod hA hB l

/-- If `(id, 1)` is compatible with `(A, B)`, then `A` is `B`-separated. -/
theorem isSeparatedFrom_of_isJoinCompatible_id_one {A B : Subgroup G}
    (h : IsJoinCompatible A B (MonoidHom.id A) 1) : IsSeparatedFrom A B := by
  rw [isJoinCompatible_iff] at h
  rcases h with ⟨γ, hA, hB⟩
  rw [isSeparatedFrom_iff, eq_bot_iff]
  rintro x ⟨hxA, hxNC⟩
  have hNC_ker : normalClosureOfIn B (A ⊔ B) ≤ γ.ker := by
    rw [normalClosureOfIn_le_iff]
    intro b hb
    have hb' := DFunLike.congr_fun hB ⟨b.1, hb⟩
    have hinc : inclusion (le_sup_right : B ≤ A ⊔ B) ⟨b.1, hb⟩ = b := Subtype.ext rfl
    simpa [hinc] using hb'
  have hγx : γ x = 1 := hNC_ker hxNC
  have hx_id : γ x = x := by
    have ha' := DFunLike.congr_fun hA ⟨x.1, hxA⟩
    have hinc : inclusion (le_sup_left : A ≤ A ⊔ B) ⟨x.1, hxA⟩ = x := Subtype.ext rfl
    simpa [hinc] using ha'
  exact hx_id.symm.trans hγx

/-- Subgroup independence of `A` and `B` implies `A` is `B`-separated. -/
theorem IsIndependent.isSeparatedFrom {A B : Subgroup G} (h : IsIndependent A B) :
    IsSeparatedFrom A B := by
  rw [isIndependent_iff] at h
  exact isSeparatedFrom_of_isJoinCompatible_id_one (h (MonoidHom.id A) 1)

/-- Subgroup independence of `A` and `B` implies `B` is `A`-separated. -/
theorem IsIndependent.isSeparatedFrom_symm {A B : Subgroup G} (h : IsIndependent A B) :
    IsSeparatedFrom B A :=
  ((isIndependent_comm A B).mp h).isSeparatedFrom

/-- If `A` and `B` are independent subgroups, then both `A ∩ ⟨Conj(B)⟩ = {e}` and
`B ∩ ⟨Conj(A)⟩ = {e}` hold inside `↥(A ⊔ B)`. -/
theorem inf_normalClosureOfIn_eq_bot_of_isIndependent {A B : Subgroup G}
    (h : IsIndependent A B) :
    A.subgroupOf (A ⊔ B) ⊓ normalClosureOfIn B (A ⊔ B) = ⊥ ∧
      B.subgroupOf (A ⊔ B) ⊓ normalClosureOfIn A (A ⊔ B) = ⊥ :=
  ⟨isSeparatedFrom_iff A B |>.mp h.isSeparatedFrom,
   (inf_normalClosureOfIn_left_eq_bot_iff A B).mpr h.isSeparatedFrom_symm⟩

/-- Equivalent separation form: if `A` and `B` are independent subgroups, then `A` is
`B`-separated and `B` is `A`-separated. -/
theorem isSeparatedFrom_and_symm_of_isIndependent {A B : Subgroup G} (h : IsIndependent A B) :
    IsSeparatedFrom A B ∧ IsSeparatedFrom B A :=
  ⟨h.isSeparatedFrom, h.isSeparatedFrom_symm⟩

/-- Independent subgroups are disjoint in the subgroup lattice (`Disjoint A B`). -/
theorem IsIndependent.disjoint {A B : Subgroup G} (h : IsIndependent A B) : Disjoint A B := by
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hxA, hxB⟩
  have hmem : (⟨x, (le_sup_left : A ≤ A ⊔ B) hxA⟩ : ↥(A ⊔ B)) ∈
      A.subgroupOf (A ⊔ B) ⊓ normalClosureOfIn B (A ⊔ B) :=
    ⟨hxA, subset_normalClosureOfIn hxB⟩
  have hsep := (isSeparatedFrom_iff A B).mp h.isSeparatedFrom
  rw [hsep, mem_bot] at hmem
  exact congrArg (fun z : ↥(A ⊔ B) ↦ (z : G)) hmem

/-- Independent subgroups are almost disjoint (`A ⊓ B = ⊥`). -/
theorem disjoint_of_isIndependent {A B : Subgroup G} (h : IsIndependent A B) : A ⊓ B = ⊥ :=
  disjoint_iff.mp h.disjoint

/-- Independent subgroups satisfy `IsPairSeparatedInJoin` for every `(a, b) ∈ A × B`. -/
theorem IsIndependent.isPairSeparatedInJoin {A B : Subgroup G} (h : IsIndependent A B)
    (a : A) (b : B) : IsPairSeparatedInJoin A B a b :=
  h.isSeparatedFrom.isPairSeparatedInJoin h.isSeparatedFrom_symm a b

/-- If there exists a non-separated pair `(a, b) ∈ A × B` inside `A ⊔ B`, then `A` and `B` are not
independent. -/
theorem not_isIndependent_of_exists_not_isPairSeparatedInJoin {A B : Subgroup G}
    (h : ∃ (a : A) (b : B), ¬ IsPairSeparatedInJoin A B a b) : ¬ IsIndependent A B := by
  rcases h with ⟨a, b, hnot⟩
  intro hind
  exact hnot (hind.isPairSeparatedInJoin a b)

/-- A pair `(α, β)` is compatible with `(A, B)` if and only if every alternating word evaluating to
`1` in `G` also evaluates to `1` after applying `α` and `β`. -/
theorem isJoinCompatible_iff_forall_list_prod_eq_one (A B : Subgroup G)
    (α : A →* A) (β : B →* B) :
    IsJoinCompatible A B α β ↔
      ∀ l : List (A × B),
        (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1 →
        (l.map fun p ↦ ((α p.1 : A) : G) * ((β p.2 : B) : G)).prod = 1 := by
  rw [isJoinCompatible_iff]
  constructor
  · rintro ⟨γ, hA, hB⟩ l hl
    have h1 : joinListEval A B (MonoidHom.id A) (MonoidHom.id B) l = 1 := by
      apply Subtype.ext
      rw [coe_joinListEval]
      simpa using hl
    have hγ := congrArg γ h1
    rw [map_one, joinExtension_eval_joinListEval hA hB] at hγ
    rw [← coe_joinListEval, hγ, OneMemClass.coe_one]
  · intro hker
    have hwell : ∀ l₁ l₂ : List (A × B),
        (l₁.map fun p ↦ (p.1 : G) * (p.2 : G)).prod =
        (l₂.map fun p ↦ (p.1 : G) * (p.2 : G)).prod →
        joinListEval A B α β l₁ = joinListEval A B α β l₂ := by
      intro l₁ l₂ heq
      let l_inv := l₂.reverse.flatMap (fun p ↦ [((1 : A), p.2⁻¹), (p.1⁻¹, (1 : B))])
      have hprod : ((l₁ ++ l_inv).map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1 := by
        rw [List.map_append, List.prod_append, list_prod_reverse_inv A B l₂, heq, mul_inv_cancel]
      have heval1 := hker (l₁ ++ l_inv) hprod
      have heval2 : joinListEval A B α β (l₁ ++ l_inv) = 1 := by
        apply Subtype.ext
        rw [coe_joinListEval, heval1, OneMemClass.coe_one]
      rw [joinListEval_append, joinListEval_reverse_inv] at heval2
      exact eq_of_mul_inv_eq_one heval2
    let γfun : ↥(A ⊔ B) → ↥(A ⊔ B) := fun x ↦
      joinListEval A B α β (Classical.choose ((mem_sup_iff_exists_list_prod A B x.1).mp x.2))
    have hγeval : ∀ (l : List (A × B)) (hx : (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod ∈ A ⊔ B),
        γfun ⟨(l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod, hx⟩ = joinListEval A B α β l :=
      fun l hx ↦ hwell _ _ (Classical.choose_spec ((mem_sup_iff_exists_list_prod A B _).mp hx))
    refine ⟨{ toFun := γfun, map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
    · change γfun ⟨(([] : List (A × B)).map fun p ↦ (p.1 : G) * (p.2 : G)).prod, one_mem _⟩ = 1
      rw [hγeval [] (one_mem _)]
      simp
    · intro x y
      obtain ⟨lx, hx⟩ := (mem_sup_iff_exists_list_prod A B x.1).mp x.2
      obtain ⟨ly, hy⟩ := (mem_sup_iff_exists_list_prod A B y.1).mp y.2
      have h1 : x = ⟨(lx.map fun p ↦ (p.1 : G) * (p.2 : G)).prod, hx.symm ▸ x.2⟩ :=
        Subtype.ext hx.symm
      have h2 : y = ⟨(ly.map fun p ↦ (p.1 : G) * (p.2 : G)).prod, hy.symm ▸ y.2⟩ :=
        Subtype.ext hy.symm
      have hxy_mem : ((lx ++ ly).map fun p ↦ (p.1 : G) * (p.2 : G)).prod ∈ A ⊔ B := by
        simp only [List.map_append, List.prod_append, hx, hy]
        exact (x * y).2
      have h12 : x * y = ⟨((lx ++ ly).map fun p ↦ (p.1 : G) * (p.2 : G)).prod, hxy_mem⟩ := by
        apply Subtype.ext
        simp [List.map_append, List.prod_append, hx, hy]
      rw [h12, hγeval (lx ++ ly) hxy_mem, joinListEval_append]
      congr 1
      · rw [h1, hγeval lx (hx.symm ▸ x.2)]
      · rw [h2, hγeval ly (hy.symm ▸ y.2)]
    · ext a
      have ha_mem : (([(a, (1 : B))].map fun p ↦ (p.1 : G) * (p.2 : G)).prod) ∈ A ⊔ B := by
        simpa using (le_sup_left : A ≤ A ⊔ B) a.2
      have ha : inclusion (le_sup_left : A ≤ A ⊔ B) a = ⟨_, ha_mem⟩ := by
        apply Subtype.ext; simp
      change (γfun (inclusion le_sup_left a) : G) = (α a : G)
      rw [ha, hγeval [(a, (1 : B))] ha_mem, joinListEval_cons, joinListEval_nil]
      simp
    · ext b
      have hb_mem : (([((1 : A), b)].map fun p ↦ (p.1 : G) * (p.2 : G)).prod) ∈ A ⊔ B := by
        simpa using (le_sup_right : B ≤ A ⊔ B) b.2
      have hb : inclusion (le_sup_right : B ≤ A ⊔ B) b = ⟨_, hb_mem⟩ := by
        apply Subtype.ext; simp
      change (γfun (inclusion le_sup_right b) : G) = (β b : G)
      rw [hb, hγeval [((1 : A), b)] hb_mem, joinListEval_cons, joinListEval_nil]
      simp

/-- `(α, β)` fails to be compatible with `(A, B)` if and only if some alternating relation
`∏ (aᵢ * bᵢ) = 1` has nontrivial image `∏ (α aᵢ * β bᵢ) ≠ 1`. -/
theorem not_isJoinCompatible_iff_exists_list_prod (A B : Subgroup G)
    (α : A →* A) (β : B →* B) :
    ¬ IsJoinCompatible A B α β ↔
      ∃ l : List (A × B),
        l ≠ [] ∧
        (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1 ∧
        (l.map fun p ↦ ((α p.1 : A) : G) * ((β p.2 : B) : G)).prod ≠ 1 := by
  rw [isJoinCompatible_iff_forall_list_prod_eq_one]
  push Not
  refine ⟨fun ⟨l, h1, hne⟩ ↦ ⟨l, ?_, h1, hne⟩, fun ⟨l, _, h1, hne⟩ ↦ ⟨l, h1, hne⟩⟩
  rintro rfl
  exact hne (by simp)

/-- Two subgroups fail to be independent if and only if there exist endomorphisms `(α, β)` and a
nonempty alternating word `∏ (aᵢ * bᵢ) = 1` with `∏ (α aᵢ * β bᵢ) ≠ 1`. -/
theorem not_isIndependent_iff_exists_list_prod (A B : Subgroup G) :
    ¬ IsIndependent A B ↔
      ∃ (α : A →* A) (β : B →* B) (l : List (A × B)),
        l ≠ [] ∧
        (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1 ∧
        (l.map fun p ↦ ((α p.1 : A) : G) * ((β p.2 : B) : G)).prod ≠ 1 := by
  rw [isIndependent_iff]
  push Not
  simp only [not_isJoinCompatible_iff_exists_list_prod]

/-- If `A` and `B` are not independent, then there exist endomorphisms `α : A →* A`, `β : B →* B`,
and a nonempty alternating product `∏ (aᵢ * bᵢ) = 1` such that `∏ (α aᵢ * β bᵢ) ≠ 1`. -/
theorem exists_hom_list_prod_of_not_isIndependent {A B : Subgroup G}
    (h : ¬ IsIndependent A B) :
    ∃ (α : A →* A) (β : B →* B) (l : List (A × B)),
      l ≠ [] ∧
      (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1 ∧
      (l.map fun p ↦ ((α p.1 : A) : G) * ((β p.2 : B) : G)).prod ≠ 1 :=
  (not_isIndependent_iff_exists_list_prod A B).mp h

/-- Telescoping conjugation identity inside `↥(A ⊔ B)`: for any alternating word `l`, the product
`(∏ (aᵢ * bᵢ)) * (∏ aᵢ)⁻¹` can be written as nested conjugates `(a₁(b₁(...(aₙ bₙ aₙ⁻¹)...)a₁⁻¹))`
and therefore belongs to `normalClosureOfIn B (A ⊔ B)`. -/
private theorem list_prod_mul_fst_prod_inv_mem_normalClosureOfIn (A B : Subgroup G)
    (l : List (A × B)) :
    (l.map fun p ↦ inclusion (le_sup_left : A ≤ A ⊔ B) p.1 *
        inclusion (le_sup_right : B ≤ A ⊔ B) p.2).prod *
      (inclusion (le_sup_left : A ≤ A ⊔ B) (l.map Prod.fst).prod)⁻¹ ∈
      normalClosureOfIn B (A ⊔ B) := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    let a : ↥(A ⊔ B) := inclusion le_sup_left p.1
    let b : ↥(A ⊔ B) := inclusion le_sup_right p.2
    let u : ↥(A ⊔ B) :=
      (ps.map fun q ↦ inclusion (le_sup_left : A ≤ A ⊔ B) q.1 *
        inclusion (le_sup_right : B ≤ A ⊔ B) q.2).prod
    let v : ↥(A ⊔ B) := inclusion le_sup_left (ps.map Prod.fst).prod
    have hcalc :
        (a * b * u) * (a * v)⁻¹ = a * (b * (u * v⁻¹)) * a⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    simp only [List.map_cons, List.prod_cons, map_mul]
    change (a * b * u) * (a * v)⁻¹ ∈ normalClosureOfIn B (A ⊔ B)
    rw [hcalc]
    have hb : b ∈ normalClosureOfIn B (A ⊔ B) := subset_normalClosureOfIn p.2.2
    exact (instNormalNormalClosureOfIn B (A ⊔ B)).conj_mem _ (mul_mem hb ih) a

private theorem coe_list_prod_A (A : Subgroup G) (m : List A) :
    (m.map fun a : A ↦ (a : G)).prod = ((m.prod : A) : G) := by
  induction m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul]
    rw [ih]

/-- `A` is `B`-separated if and only if `(id, 1)` is compatible with `(A, B)`, proved via the
contrapositive telescoping conjugation argument on alternating words. -/
theorem isSeparatedFrom_iff_isJoinCompatible_id_one (A B : Subgroup G) :
    IsSeparatedFrom A B ↔ IsJoinCompatible A B (MonoidHom.id A) 1 := by
  refine ⟨?_, isSeparatedFrom_of_isJoinCompatible_id_one⟩
  intro hsep
  by_contra hnot
  obtain ⟨l, _, hl1, hlne⟩ := (not_isJoinCompatible_iff_exists_list_prod A B _ _).mp hnot
  have hprodA_ne : (l.map Prod.fst).prod ≠ 1 := by
    intro hA1
    apply hlne
    have hm :
        (l.map fun p : A × B ↦ (((MonoidHom.id A p.1 : A) : G) * (((1 : B →* B) p.2 : B) : G))) =
          (l.map Prod.fst).map (fun a : A ↦ (a : G)) := by
      simp [List.map_map, Function.comp_def]
    rw [hm, coe_list_prod_A, hA1, OneMemClass.coe_one]
  let ak : A := ((l.map Prod.fst).prod)⁻¹
  have hak_ne : ak ≠ 1 := inv_ne_one.mpr hprodA_ne
  have hlJ :
      (l.map fun p ↦ inclusion (le_sup_left : A ≤ A ⊔ B) p.1 *
        inclusion (le_sup_right : B ≤ A ⊔ B) p.2).prod = 1 := by
    apply Subtype.ext
    have hc := coe_joinListEval A B (MonoidHom.id A) (MonoidHom.id B) l
    have hjd := joinListEval_def A B (MonoidHom.id A) (MonoidHom.id B) l
    simp only [MonoidHom.id_apply] at hc hjd
    rw [← hjd, hc]
    exact hl1
  have hmemNC := list_prod_mul_fst_prod_inv_mem_normalClosureOfIn A B l
  rw [hlJ, one_mul, ← map_inv] at hmemNC
  exact ((isSeparatedFrom_iff_forall_ne_one A B).mp hsep) ak hak_ne hmemNC

/-- Symmetric form: `B` is `A`-separated if and only if `(1, id)` is compatible with `(A, B)`. -/
theorem isSeparatedFrom_symm_iff_isJoinCompatible_one_id (A B : Subgroup G) :
    IsSeparatedFrom B A ↔ IsJoinCompatible A B 1 (MonoidHom.id B) :=
  (isSeparatedFrom_iff_isJoinCompatible_id_one B A).trans
    (isJoinCompatible_comm B A (MonoidHom.id B) 1)

/-- If every endomorphism of `A` and every endomorphism of `B` is either `id` or `1`, then `A` and
`B` are independent if and only if `A` is `B`-separated and `B` is `A`-separated. -/
theorem isIndependent_iff_separated_of_end_eq_id_or_one {A B : Subgroup G}
    (hA : ∀ α : A →* A, α = MonoidHom.id A ∨ α = 1)
    (hB : ∀ β : B →* B, β = MonoidHom.id B ∨ β = 1) :
    IsIndependent A B ↔ IsSeparatedFrom A B ∧ IsSeparatedFrom B A := by
  refine ⟨isSeparatedFrom_and_symm_of_isIndependent, fun ⟨hAB, hBA⟩ ↦ ?_⟩
  rw [isIndependent_iff]
  intro α β
  rcases hA α with rfl | rfl <;> rcases hB β with rfl | rfl
  · exact isJoinCompatible_id_id A B
  · exact (isSeparatedFrom_iff_isJoinCompatible_id_one A B).mp hAB
  · exact (isSeparatedFrom_symm_iff_isJoinCompatible_one_id A B).mp hBA
  · exact isJoinCompatible_one_one A B

/-- Any group of cardinality `2` admits only the identity and trivial endomorphisms. -/
theorem end_eq_id_or_one_of_natCard_eq_two {H : Type*} [Group H] (hcard : Nat.card H = 2)
    (α : H →* H) : α = MonoidHom.id H ∨ α = 1 := by
  classical
  have hfin : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H := Fintype.ofFinite H
  have hfc : Fintype.card H = 2 := (Nat.card_eq_fintype_card (α := H)).symm.trans hcard
  have hnt : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  have hall : ∀ y : H, y = 1 ∨ y = x := by
    intro y
    by_contra hy
    push Not at hy
    have hcard3 : 3 ≤ Fintype.card H := by
      have hsub : ({1, x, y} : Finset H).card ≤ Fintype.card H := Finset.card_le_univ _
      have h3 : ({1, x, y} : Finset H).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hy.2.symm
        · simp [hx.symm, hy.1.symm]
      omega
    omega
  rcases hall (α x) with hx1 | hxx
  · right
    ext y
    rcases hall y with rfl | rfl
    · simp
    · simpa using hx1
  · left
    ext y
    rcases hall y with rfl | rfl
    · simp
    · simpa using hxx

/-- If `A` is `B`-separated, then every alternating word evaluating to `1` has trivial `A`-factor
product `∏ aᵢ = 1`. -/
theorem IsSeparatedFrom.list_prod_fst_eq_one {A B : Subgroup G}
    (hAB : IsSeparatedFrom A B) (l : List (A × B))
    (hl : (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1) :
    (l.map Prod.fst).prod = 1 := by
  have h1 := (isJoinCompatible_iff_forall_list_prod_eq_one A B (MonoidHom.id A) 1).mp
    ((isSeparatedFrom_iff_isJoinCompatible_id_one A B).mp hAB) l hl
  have h1' : (l.map fun p ↦ (p.1 : G)).prod = 1 := by simpa using h1
  have hm : (l.map fun p ↦ (p.1 : G)) = (l.map Prod.fst).map (fun a : A ↦ (a : G)) := by
    simp [List.map_map, Function.comp_def]
  rw [hm, coe_list_prod_A] at h1'
  exact Subtype.ext h1'

/-- If `B` is `A`-separated, then every alternating word evaluating to `1` has trivial `B`-factor
product `∏ bᵢ = 1`. -/
theorem IsSeparatedFrom.list_prod_snd_eq_one {A B : Subgroup G}
    (hBA : IsSeparatedFrom B A) (l : List (A × B))
    (hl : (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1) :
    (l.map Prod.snd).prod = 1 := by
  have h1 := (isJoinCompatible_iff_forall_list_prod_eq_one A B 1 (MonoidHom.id B)).mp
    ((isSeparatedFrom_symm_iff_isJoinCompatible_one_id A B).mp hBA) l hl
  have h1' : (l.map fun p ↦ (p.2 : G)).prod = 1 := by simpa using h1
  have hm : (l.map fun p ↦ (p.2 : G)) = (l.map Prod.snd).map (fun b : B ↦ (b : G)) := by
    simp [List.map_map, Function.comp_def]
  rw [hm, coe_list_prod_A] at h1'
  exact Subtype.ext h1'

/-- If `A` is `B`-separated and `B` is `A`-separated, then every alternating product
`∏ (aᵢ * bᵢ) = 1` satisfies `∏ aᵢ = 1` and `∏ bᵢ = 1`. -/
theorem list_prod_fst_and_snd_eq_one_of_separated {A B : Subgroup G}
    (hAB : IsSeparatedFrom A B) (hBA : IsSeparatedFrom B A) (l : List (A × B))
    (hl : (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1) :
    (l.map Prod.fst).prod = 1 ∧ (l.map Prod.snd).prod = 1 :=
  ⟨hAB.list_prod_fst_eq_one l hl, hBA.list_prod_snd_eq_one l hl⟩

end Papers.arxiv_2603_11309
