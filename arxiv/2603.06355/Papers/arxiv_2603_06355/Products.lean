module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Fløystad, "The five-sequence of
   adjoints for combinatorial simplicial complexes", arXiv:2603.06355,
   https://arxiv.org/abs/2603.06355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06355.AlexanderAndOps

/-!
# Products of Simplicial Complexes on Disjoint Unions and Cartesian Products

Formalization of Section 9 (together with Errata #6 and #7) of Gunnar Fløystad, *"The
five-sequence of adjoints for combinatorial simplicial complexes"* (`arXiv:2603.06355`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Products on the disjoint union `A ⊕ B` (Section 9.1, Errata #6 & #7)**:
   - Disjoint union `scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y` and intersection `{∅}` when
     `X ≠ ⊥` and `Y ≠ ⊥` (`mem_sup_scBangBang_sumInl_sumInr_iff`,
     `inf_scBangBang_sumInl_sumInr_eq_iic_empty`).
   - External join `scStarStar Sum.inl X ⊓ scStarStar Sum.inr Y = X.sumJoin Y` and cojoin
     `scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y = X.sumCojoin Y`.
   - Unconditional four-clause characterization of
     `scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y` (`mem_inf_scIBangIBang_sumInl_sumInr_iff`),
     the guarded three-clause characterization when `X ≠ ⊤` and `Y ≠ ⊤`
     (`mem_inf_scIBangIBang_sumInl_sumInr_of_ne_top`), the full-simplex boundary join
     (`sup_scIBangIBang_sumInl_sumInr_eq_simplexBoundary`), and the Erratum #6 counterexample
     (`erratum6_inf_scIBangIBang_ne_three_clause`).
   - Stanley–Reisner ideals of all four union products: the repaired `scBangBang` join ideal when
     `X ≠ ⊥` and `Y ≠ ⊥` (`stanleyReisnerIdeal_sup_scBangBang_sumInl_sumInr`), the coordinate
     variable product identity (`coordVarIdeal_range_sumInl_mul_coordVarIdeal_range_sumInr`), the
     Erratum #7 counterexample (`erratum7_sup_scBangBang_ideal_empty_complex`), the `sumJoin` sum
     (`stanleyReisnerIdeal_inf_scStarStar_sumInl_sumInr`), the `sumCojoin` intersection and product
     (`stanleyReisnerIdeal_sup_scStarStar_sumInl_sumInr`,
     `stanleyReisnerIdeal_sup_scStarStar_sumInl_sumInr_eq_mul`), and the `scIBangIBang` meet ideal
     (`stanleyReisnerIdeal_inf_scIBangIBang_sumInl_sumInr`).
2. **Products on the cartesian product `A × B` (Section 9.2)**:
   - Generating-face lower-closure descriptions of `scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y`
     and `scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y`
     (`inf_scStarBang_fst_snd_eq_lowerClosure`, `sup_scStarBang_fst_snd_eq_lowerClosure`).
   - Generating non-face-complement lower-closure descriptions of
     `scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y` and
     `scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y` via Alexander duality
     (`alexanderDual_inf_scStarIBang_fst_snd_eq_lowerClosure`,
     `alexanderDual_sup_scStarIBang_fst_snd_eq_lowerClosure`,
     `notMem_inf_scStarIBang_fst_snd_iff`, `notMem_sup_scStarIBang_fst_snd_iff`).
   - Stanley–Reisner ideals of all four cartesian product constructions over `[Finite A] [Finite B]`
     (`stanleyReisnerIdeal_inf_scStarBang_fst_snd`, `stanleyReisnerIdeal_sup_scStarBang_fst_snd`,
     `stanleyReisnerIdeal_inf_scStarIBang_fst_snd`, `stanleyReisnerIdeal_sup_scStarIBang_fst_snd`).

## Main declarations

- Section 9.1 (complexes): `mem_sup_scBangBang_sumInl_sumInr_iff`,
  `mem_sup_scBangBang_sumInl_sumInr_iff_exists`, `inf_scBangBang_sumInl_sumInr_eq_iic_empty`,
  `inf_scStarStar_sumInl_sumInr_eq_sumJoin`, `mem_inf_scStarStar_sumInl_sumInr_iff`,
  `sup_scStarStar_sumInl_sumInr_eq_sumCojoin`, `mem_sup_scStarStar_sumInl_sumInr_iff`,
  `mem_inf_scIBangIBang_sumInl_sumInr_iff`, `mem_inf_scIBangIBang_sumInl_sumInr_of_ne_top`,
  `sup_scIBangIBang_sumInl_sumInr_eq_simplexBoundary`, `erratum6_inf_scIBangIBang_ne_three_clause`
- Section 9.1 (ideals): `coordVarIdeal_range_sumInl_mul_coordVarIdeal_range_sumInr`,
  `stanleyReisnerIdeal_sup_scBangBang_sumInl_sumInr`, `erratum7_sup_scBangBang_ideal_empty_complex`,
  `stanleyReisnerIdeal_inf_scStarStar_sumInl_sumInr`, `stanleyReisnerIdeal_sumJoin`,
  `stanleyReisnerIdeal_sup_scStarStar_sumInl_sumInr`,
  `stanleyReisnerIdeal_sup_scStarStar_sumInl_sumInr_eq_mul`,
  `map_rename_sumInl_inf_map_rename_sumInr_eq_mul`, `stanleyReisnerIdeal_sumCojoin`,
  `stanleyReisnerIdeal_sumCojoin_eq_mul`, `stanleyReisnerIdeal_inf_scIBangIBang_sumInl_sumInr`,
  `stanleyReisnerIdeal_sup_scIBangIBang_sumInl_sumInr`
- Section 9.2 (complexes): `scStarBang_fst_eq_lowerClosure`, `scStarBang_snd_eq_lowerClosure`,
  `mem_inf_scStarBang_fst_snd_iff`, `inf_scStarBang_fst_snd_eq_lowerClosure`,
  `mem_sup_scStarBang_fst_snd_iff`, `sup_scStarBang_fst_snd_eq_lowerClosure`,
  `alexanderDual_scStarIBang_fst_eq_lowerClosure`,
  `alexanderDual_scStarIBang_snd_eq_lowerClosure`,
  `alexanderDual_inf_scStarIBang_fst_snd_eq_lowerClosure`, `notMem_inf_scStarIBang_fst_snd_iff`,
  `alexanderDual_sup_scStarIBang_fst_snd_eq_lowerClosure`, `notMem_sup_scStarIBang_fst_snd_iff`
- Section 9.2 (ideals): `stanleyReisnerIdeal_inf_scStarBang_fst_snd`,
  `stanleyReisnerIdeal_sup_scStarBang_fst_snd`, `stanleyReisnerIdeal_inf_scStarIBang_fst_snd`,
  `stanleyReisnerIdeal_sup_scStarIBang_fst_snd`,
  `squarefreeMonomial_mem_stanleyReisnerIdeal_inf_scStarBang_fst_snd_iff`,
  `squarefreeMonomial_mem_stanleyReisnerIdeal_sup_scStarBang_fst_snd_iff`,
  `squarefreeMonomial_mem_stanleyReisnerIdeal_inf_scStarIBang_fst_snd_iff`,
  `squarefreeMonomial_mem_stanleyReisnerIdeal_sup_scStarIBang_fst_snd_iff`

## Source correspondence

- `AdjSC.tex` (`arXiv:2603.06355`), `\label{sec:prod}`:
  - Section 9.1 (Theorem and Corollary on $A \cup B$):
    `mem_sup_scBangBang_sumInl_sumInr_iff` through
    `stanleyReisnerIdeal_inf_scIBangIBang_sumInl_sumInr`.
  - Section 9.2 (Theorem and Corollary on $A \times B$):
    `scStarBang_fst_eq_lowerClosure` through
    `squarefreeMonomial_mem_stanleyReisnerIdeal_sup_scStarIBang_fst_snd_iff`.

## Formalization Notes

- Erratum #6 (Section 9.1, Theorem on $A \cup B$, part d of
  `AdjSC.tex`, `arXiv:2603.06355`): the printed characterization of
  $i_A^{¡¡}(X) \sqcap i_B^{¡¡}(Y)$ lists three clauses: (i) $C \cap A \subsetneq A$ and
  $C \cap B \subsetneq B$, (ii) $C \cap B = B$ and $C \cap A \in X$, and (iii) $C \cap A = A$
  and $C \cap B \in Y$. When $X = \Delta(A) = \top$ and $Y \neq \Delta(B) = \top$, the full set
  $C = A \cup B$ satisfies clause (ii) (since $C \cap B = B$ and $C \cap A = A \in X$), yet
  $C \notin i_B^{¡¡}(Y)$ and hence $C \notin i_A^{¡¡}(X) \sqcap i_B^{¡¡}(Y)$.
  Unconditionally, membership requires either $C \cap A \subsetneq A$ in clause (ii) and
  $C \cap B \subsetneq B$ in clause (iii) together with the fourth clause $C = A \cup B \land
  A \in X \land B \in Y$ (`mem_inf_scIBangIBang_sumInl_sumInr_iff`), while the three-clause
  equivalence holds whenever $X \neq \Delta(A)$ and $Y \neq \Delta(B)$
  (`mem_inf_scIBangIBang_sumInl_sumInr_of_ne_top`); `erratum6_inf_scIBangIBang_ne_three_clause`
  exhibits the failure on $A = B = \mathrm{Fin}\; 1$, $X = \top$, $Y = \{\emptyset\}$, and
  $C = \mathrm{Set.univ}$.
- Erratum #7 (Section 9.1, Corollary on $k[x_{A \cup B}]$, part a of
  `AdjSC.tex`, `arXiv:2603.06355`): the Stanley–Reisner ideal of
  $i_A^{!!}(X) \sqcup i_B^{!!}(Y)$ is stated unconditionally as
  $(I_X) + (I_Y) + (x_A^+) \cdot (y_B^+)$. When $X = \emptyset$ ($\bot$) and $Y \neq \emptyset$
  (for instance $Y = \{\emptyset\}$ on $B = \mathrm{Fin}\; 1$), $I_X = (1) = \top$ makes the
  right-hand side equal to $\top$, whereas $\emptyset \in i_B^{!!}(Y)$ keeps the left-hand
  side proper over any nontrivial semiring $k$ (`erratum7_sup_scBangBang_ideal_empty_complex`).
  Assuming $X \neq \emptyset$ and $Y \neq \emptyset$ (`X ≠ ⊥` and `Y ≠ ⊥`), the stated ideal
  identity holds in full generality (`stanleyReisnerIdeal_sup_scBangBang_sumInl_sumInr`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06355

/-! ### Section 9.1: Products on the union `A ⊕ B` -/

section UnionProducts

section Complexes

variable {A B : Type*}

private theorem compl_range_inl_subset_iff {C : Set (A ⊕ B)} :
    (Set.range (Sum.inl : A → A ⊕ B))ᶜ ⊆ C ↔ Sum.inr ⁻¹' C = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h b
    exact h (by rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha)
  · intro h x hx
    rcases x with a | b
    · exact absurd ⟨a, rfl⟩ hx
    · exact h b

private theorem compl_range_inr_subset_iff {C : Set (A ⊕ B)} :
    (Set.range (Sum.inr : B → A ⊕ B))ᶜ ⊆ C ↔ Sum.inl ⁻¹' C = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h a
    exact h (by rintro ⟨b, hb⟩; exact Sum.inr_ne_inl hb)
  · intro h x hx
    rcases x with a | b
    · exact h a
    · exact absurd ⟨b, rfl⟩ hx

/-- Membership in `scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y`: `C` belongs to the join iff
either `C ⊆ Set.range Sum.inl` with `Sum.inl ⁻¹' C ∈ X` or `C ⊆ Set.range Sum.inr` with
`Sum.inr ⁻¹' C ∈ Y`. -/
theorem mem_sup_scBangBang_sumInl_sumInr_iff (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (C : Set (A ⊕ B)) :
    C ∈ scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y ↔
      (C ⊆ Set.range Sum.inl ∧ Sum.inl ⁻¹' C ∈ X) ∨
        (C ⊆ Set.range Sum.inr ∧ Sum.inr ⁻¹' C ∈ Y) := by
  rw [LowerSet.mem_sup_iff, mem_scBangBang_of_injective Sum.inl_injective,
    mem_scBangBang_of_injective Sum.inr_injective]

/-- Exact-image form of membership in `scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y`. -/
theorem mem_sup_scBangBang_sumInl_sumInr_iff_exists (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (C : Set (A ⊕ B)) :
    C ∈ scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y ↔
      (∃ D ∈ X, Sum.inl '' D = C) ∨ (∃ E ∈ Y, Sum.inr '' E = C) := by
  rw [LowerSet.mem_sup_iff, mem_scBangBang_iff_eq, mem_scBangBang_iff_eq]

/-- When `X ≠ ⊥` and `Y ≠ ⊥`, the meet `scBangBang Sum.inl X ⊓ scBangBang Sum.inr Y` is
`LowerSet.Iic ∅`. -/
theorem inf_scBangBang_sumInl_sumInr_eq_iic_empty {X : LowerSet (Set A)} {Y : LowerSet (Set B)}
    (hX : X ≠ ⊥) (hY : Y ≠ ⊥) :
    scBangBang Sum.inl X ⊓ scBangBang Sum.inr Y = LowerSet.Iic (∅ : Set (A ⊕ B)) := by
  refine SetLike.ext fun C ↦ ?_
  rw [LowerSet.mem_inf_iff, mem_scBangBang_of_injective Sum.inl_injective,
    mem_scBangBang_of_injective Sum.inr_injective, LowerSet.mem_Iic_iff, Set.subset_empty_iff]
  constructor
  · rintro ⟨⟨hL, _⟩, ⟨hR, _⟩⟩
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    rcases hL hx with ⟨a, ha⟩
    rcases hR hx with ⟨b, hb⟩
    exact absurd (ha.trans hb.symm) Sum.inl_ne_inr
  · rintro rfl
    refine ⟨⟨Set.empty_subset _, ?_⟩, ⟨Set.empty_subset _, ?_⟩⟩
    · simpa [LowerSet.empty_mem_iff_ne_bot] using hX
    · simpa [LowerSet.empty_mem_iff_ne_bot] using hY

/-- The meet `scStarStar Sum.inl X ⊓ scStarStar Sum.inr Y` equals the external join
`X.sumJoin Y`. -/
theorem inf_scStarStar_sumInl_sumInr_eq_sumJoin (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarStar Sum.inl X ⊓ scStarStar Sum.inr Y = X.sumJoin Y := by
  refine SetLike.ext fun C ↦ ?_
  rw [LowerSet.mem_inf_iff, mem_scStarStar_iff, mem_scStarStar_iff, LowerSet.mem_sumJoin_iff]

/-- Membership criterion for `scStarStar Sum.inl X ⊓ scStarStar Sum.inr Y`:
`Sum.inl ⁻¹' C ∈ X ∧ Sum.inr ⁻¹' C ∈ Y`. -/
theorem mem_inf_scStarStar_sumInl_sumInr_iff (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (C : Set (A ⊕ B)) :
    C ∈ scStarStar Sum.inl X ⊓ scStarStar Sum.inr Y ↔
      Sum.inl ⁻¹' C ∈ X ∧ Sum.inr ⁻¹' C ∈ Y := by
  rw [inf_scStarStar_sumInl_sumInr_eq_sumJoin, LowerSet.mem_sumJoin_iff]

/-- The join `scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y` equals `X.sumCojoin Y`. -/
theorem sup_scStarStar_sumInl_sumInr_eq_sumCojoin (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y = X.sumCojoin Y := by
  refine SetLike.ext fun C ↦ ?_
  rw [LowerSet.mem_sup_iff, mem_scStarStar_iff, mem_scStarStar_iff, LowerSet.mem_sumCojoin_iff]

/-- Membership criterion for `scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y`:
`Sum.inl ⁻¹' C ∈ X ∨ Sum.inr ⁻¹' C ∈ Y`. -/
theorem mem_sup_scStarStar_sumInl_sumInr_iff (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (C : Set (A ⊕ B)) :
    C ∈ scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y ↔
      Sum.inl ⁻¹' C ∈ X ∨ Sum.inr ⁻¹' C ∈ Y := by
  rw [sup_scStarStar_sumInl_sumInr_eq_sumCojoin, LowerSet.mem_sumCojoin_iff]

/-- Unconditional repaired membership criterion for
`scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y` (Erratum #6): separates the case where both
summands are full (`Sum.inl ⁻¹' C = Set.univ ∧ Sum.inr ⁻¹' C = Set.univ`), which additionally
requires `(Set.univ : Set A) ∈ X ∧ (Set.univ : Set B) ∈ Y`. -/
theorem mem_inf_scIBangIBang_sumInl_sumInr_iff (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (C : Set (A ⊕ B)) :
    C ∈ scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y ↔
      (Sum.inl ⁻¹' C ≠ Set.univ ∧ Sum.inr ⁻¹' C ≠ Set.univ) ∨
        (Sum.inr ⁻¹' C = Set.univ ∧ Sum.inl ⁻¹' C ≠ Set.univ ∧ Sum.inl ⁻¹' C ∈ X) ∨
        (Sum.inl ⁻¹' C = Set.univ ∧ Sum.inr ⁻¹' C ≠ Set.univ ∧ Sum.inr ⁻¹' C ∈ Y) ∨
        (Sum.inl ⁻¹' C = Set.univ ∧ Sum.inr ⁻¹' C = Set.univ ∧
          (Set.univ : Set A) ∈ X ∧ (Set.univ : Set B) ∈ Y) := by
  rw [LowerSet.mem_inf_iff, mem_scIBangIBang_of_injective Sum.inl_injective,
    mem_scIBangIBang_of_injective Sum.inr_injective,
    compl_range_inl_subset_iff, compl_range_inr_subset_iff]
  by_cases hA : Sum.inl ⁻¹' C = Set.univ <;> by_cases hB : Sum.inr ⁻¹' C = Set.univ <;>
    simp [hA, hB]

/-- Guarded three-clause membership criterion for `scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y`
under `X ≠ ⊤` and `Y ≠ ⊤`. -/
theorem mem_inf_scIBangIBang_sumInl_sumInr_of_ne_top {X : LowerSet (Set A)} {Y : LowerSet (Set B)}
    (hX : X ≠ ⊤) (hY : Y ≠ ⊤) (C : Set (A ⊕ B)) :
    C ∈ scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y ↔
      (Sum.inl ⁻¹' C ≠ Set.univ ∧ Sum.inr ⁻¹' C ≠ Set.univ) ∨
        (Sum.inr ⁻¹' C = Set.univ ∧ Sum.inl ⁻¹' C ∈ X) ∨
        (Sum.inl ⁻¹' C = Set.univ ∧ Sum.inr ⁻¹' C ∈ Y) := by
  have hXu : (Set.univ : Set A) ∉ X := mt LowerSet.univ_mem_iff_eq_top.mp hX
  have hYu : (Set.univ : Set B) ∉ Y := mt LowerSet.univ_mem_iff_eq_top.mp hY
  rw [mem_inf_scIBangIBang_sumInl_sumInr_iff]
  constructor
  · rintro (h | ⟨hB, _, hCX⟩ | ⟨hA, _, hCY⟩ | ⟨_, _, huX, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hB, hCX⟩)
    · exact Or.inr (Or.inr ⟨hA, hCY⟩)
    · exact absurd huX hXu
  · rintro (h | ⟨hB, hCX⟩ | ⟨hA, hCY⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hB, fun hAu ↦ hXu (hAu ▸ hCX), hCX⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hA, fun hBu ↦ hYu (hBu ▸ hCY), hCY⟩))

/-- When `X ≠ ⊤` and `Y ≠ ⊤`, the join `scIBangIBang Sum.inl X ⊔ scIBangIBang Sum.inr Y` equals
the boundary `simplexBoundary (A ⊕ B)`. -/
theorem sup_scIBangIBang_sumInl_sumInr_eq_simplexBoundary {X : LowerSet (Set A)}
    {Y : LowerSet (Set B)} (hX : X ≠ ⊤) (hY : Y ≠ ⊤) :
    scIBangIBang Sum.inl X ⊔ scIBangIBang Sum.inr Y = simplexBoundary (A ⊕ B) := by
  apply LowerSet.alexanderDual_inj.mp
  rw [LowerSet.alexanderDual_sup, ← scBangBang_alexanderDual, ← scBangBang_alexanderDual,
    alexanderDual_simplexBoundary]
  exact inf_scBangBang_sumInl_sumInr_eq_iic_empty
    (mt LowerSet.alexanderDual_eq_bot_iff.mp hX)
    (mt LowerSet.alexanderDual_eq_bot_iff.mp hY)

/-- Erratum #6 counterexample: for `X = (⊤ : LowerSet (Set (Fin 1)))` and
`Y = LowerSet.Iic (∅ : Set (Fin 1))`, the full set `C = (Set.univ : Set (Fin 1 ⊕ Fin 1))`
satisfies the second printed clause (`Sum.inr ⁻¹' C = Set.univ ∧ Sum.inl ⁻¹' C ∈ X`) yet
does not lie in `scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y`. -/
theorem erratum6_inf_scIBangIBang_ne_three_clause :
    let X : LowerSet (Set (Fin 1)) := ⊤
    let Y : LowerSet (Set (Fin 1)) := LowerSet.Iic (∅ : Set (Fin 1))
    let C : Set (Fin 1 ⊕ Fin 1) := Set.univ
    ((Sum.inl ⁻¹' C ≠ Set.univ ∧ Sum.inr ⁻¹' C ≠ Set.univ) ∨
        (Sum.inr ⁻¹' C = Set.univ ∧ Sum.inl ⁻¹' C ∈ X) ∨
        (Sum.inl ⁻¹' C = Set.univ ∧ Sum.inr ⁻¹' C ∈ Y)) ∧
      C ∉ scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y := by
  intro X Y C
  refine ⟨Or.inr (Or.inl ⟨Set.preimage_univ, LowerSet.mem_top⟩), ?_⟩
  rw [mem_inf_scIBangIBang_sumInl_sumInr_iff]
  rintro (⟨hA, _⟩ | ⟨_, hA, _⟩ | ⟨_, hB, _⟩ | ⟨_, _, _, huY⟩)
  · exact hA Set.preimage_univ
  · exact hA Set.preimage_univ
  · exact hB Set.preimage_univ
  · have hmem : (0 : Fin 1) ∈ (Set.univ : Set (Fin 1)) := Set.mem_univ 0
    exact huY hmem

end Complexes

section Ideals

variable {A B : Type*}

private theorem rename_squarefreeMonomial_apply {k : Type*} [CommSemiring k]
    {f : A → B} (hf : Function.Injective f) (S : Finset A) :
    MvPolynomial.rename (R := k) f (MvPolynomial.squarefreeMonomial k S) =
      MvPolynomial.squarefreeMonomial k (S.map ⟨f, hf⟩) := by
  rw [MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def, map_prod,
    Finset.prod_map]
  simp

private theorem squarefreeMonomial_support_dvd_monomial {ι k : Type*} [CommSemiring k]
    (m : ι →₀ ℕ) :
    MvPolynomial.squarefreeMonomial k m.support ∣ MvPolynomial.monomial m (1 : k) := by
  have hle : m.support.sum (fun i ↦ Finsupp.single i 1) ≤ m :=
    MvPolynomial.finset_sum_single_one_le_iff.mpr Set.Subset.rfl
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle
  refine ⟨MvPolynomial.monomial d (1 : k), ?_⟩
  rw [MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    ← hd]

/-- The product of the coordinate variable ideals on `Set.range Sum.inl` and `Set.range Sum.inr`
equals the ideal generated by all mixed quadratic monomials `X (Sum.inl a) * X (Sum.inr b)`. -/
theorem coordVarIdeal_range_sumInl_mul_coordVarIdeal_range_sumInr (k : Type*) [CommSemiring k]
    (A B : Type*) :
    MvPolynomial.coordVarIdeal k (Set.range (Sum.inl : A → A ⊕ B)) *
        MvPolynomial.coordVarIdeal k (Set.range (Sum.inr : B → A ⊕ B)) =
      Ideal.span
        {MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b) | (a : A) (b : B)} := by
  rw [MvPolynomial.coordVarIdeal_def, MvPolynomial.coordVarIdeal_def, Ideal.span_mul_span]
  congr 1
  ext p
  simp only [Set.mem_mul, Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, _, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨Sum.inl a, ⟨a, rfl⟩, rfl⟩, _, ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩, rfl⟩

/-- Repaired Stanley–Reisner ideal of `scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y` (Erratum #7):
when `X ≠ ⊥` and `Y ≠ ⊥`, the ideal equals `(I_X) + (I_Y) + (x^+_A) * (y^+_B)`. -/
theorem stanleyReisnerIdeal_sup_scBangBang_sumInl_sumInr (k : Type*) [CommSemiring k]
    {X : LowerSet (Set A)} {Y : LowerSet (Set B)} (hX : X ≠ ⊥) (hY : Y ≠ ⊥) :
    MvPolynomial.stanleyReisnerIdeal k (scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y) =
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
            (MvPolynomial.stanleyReisnerIdeal k X) ⊔
          Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
            (MvPolynomial.stanleyReisnerIdeal k Y) ⊔
        MvPolynomial.coordVarIdeal k (Set.range Sum.inl) *
          MvPolynomial.coordVarIdeal k (Set.range Sum.inr) := by
  classical
  have hL : scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y ≤ scStarStar Sum.inl X := by
    intro C hC
    change C ∈ scStarStar Sum.inl X
    rw [mem_scStarStar_iff]
    rcases (mem_sup_scBangBang_sumInl_sumInr_iff X Y C).mp hC with ⟨_, hCX⟩ | ⟨hCR, _⟩
    · exact hCX
    · have hpre : Sum.inl ⁻¹' C = ∅ := by
        ext a
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro ha
        rcases hCR ha with ⟨b, hb⟩
        exact Sum.inr_ne_inl hb
      rw [hpre]
      exact LowerSet.empty_mem_iff_ne_bot.mpr hX
  have hR : scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y ≤ scStarStar Sum.inr Y := by
    intro C hC
    change C ∈ scStarStar Sum.inr Y
    rw [mem_scStarStar_iff]
    rcases (mem_sup_scBangBang_sumInl_sumInr_iff X Y C).mp hC with ⟨hCL, _⟩ | ⟨_, hCY⟩
    · have hpre : Sum.inr ⁻¹' C = ∅ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hb
        rcases hCL hb with ⟨a, ha⟩
        exact Sum.inl_ne_inr ha
      rw [hpre]
      exact LowerSet.empty_mem_iff_ne_bot.mpr hY
    · exact hCY
  refine le_antisymm ?_ (sup_le (sup_le ?_ ?_) ?_)
  · intro p hp
    rw [MvPolynomial.mem_stanleyReisnerIdeal_iff] at hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hcm : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m (1 : k) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hcm]
    refine Ideal.mul_mem_left _ _ ?_
    have hm_not := hp m hm
    rw [mem_sup_scBangBang_sumInl_sumInr_iff] at hm_not
    by_cases hA : m.support.toLeft.Nonempty
    · by_cases hB : m.support.toRight.Nonempty
      · obtain ⟨a, ha⟩ := hA
        obtain ⟨b, hb⟩ := hB
        have ha' : Sum.inl a ∈ m.support := Finset.mem_toLeft.mp ha
        have hb' : Sum.inr b ∈ m.support := Finset.mem_toRight.mp hb
        have h1a : 1 ≤ m (Sum.inl a) :=
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha')
        have h1b : 1 ≤ m (Sum.inr b) :=
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb')
        have hle : Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1 ≤ m := by
          intro x
          rcases x with a' | b'
          · by_cases haa : a' = a
            · subst haa; simp [h1a]
            · simp [haa]
          · by_cases hbb : b' = b
            · subst hbb; simp [h1b]
            · simp [hbb]
        obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle
        have hmul : MvPolynomial.monomial m (1 : k) =
            MvPolynomial.monomial d 1 *
              (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)) := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, one_mul, add_comm d, ← hd]
        rw [hmul]
        refine Ideal.mul_mem_left _ _ (Ideal.mem_sup_right ?_)
        rw [coordVarIdeal_range_sumInl_mul_coordVarIdeal_range_sumInr]
        exact Ideal.subset_span ⟨a, b, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        have hsub : (m.support : Set (A ⊕ B)) ⊆ Set.range Sum.inl := by
          rintro (a | b) hx
          · exact ⟨a, rfl⟩
          · have hb : b ∈ m.support.toRight := Finset.mem_toRight.mpr hx
            rw [hB] at hb
            exact False.elim (Finset.notMem_empty b hb)
        have hpre : Sum.inl ⁻¹' (m.support : Set (A ⊕ B)) = (m.support.toLeft : Set A) := by
          ext a; simp [Finset.mem_toLeft]
        have hnotX : (m.support.toLeft : Set A) ∉ X := by
          intro hmem
          exact hm_not (Or.inl ⟨hsub, hpre ▸ hmem⟩)
        have hmap : m.support.toLeft.map ⟨Sum.inl, Sum.inl_injective⟩ = m.support := by
          ext (a | b)
          · simp [Finset.mem_toLeft]
          · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
              exists_false, false_iff]
            intro hb
            have hb' : b ∈ m.support.toRight := Finset.mem_toRight.mpr hb
            rw [hB] at hb'
            exact Finset.notMem_empty b hb'
        have hdvd := squarefreeMonomial_support_dvd_monomial (k := k) m
        obtain ⟨g, hg⟩ := hdvd
        rw [hg]
        refine Ideal.mul_mem_right g _ (Ideal.mem_sup_left (Ideal.mem_sup_left ?_))
        rw [← hmap, ← rename_squarefreeMonomial_apply Sum.inl_injective]
        exact Ideal.mem_map_of_mem _
          (MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k hnotX)
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hsub : (m.support : Set (A ⊕ B)) ⊆ Set.range Sum.inr := by
        rintro (a | b) hx
        · have ha : a ∈ m.support.toLeft := Finset.mem_toLeft.mpr hx
          rw [hA] at ha
          exact False.elim (Finset.notMem_empty a ha)
        · exact ⟨b, rfl⟩
      have hpre : Sum.inr ⁻¹' (m.support : Set (A ⊕ B)) = (m.support.toRight : Set B) := by
        ext b; simp [Finset.mem_toRight]
      have hnotY : (m.support.toRight : Set B) ∉ Y := by
        intro hmem
        exact hm_not (Or.inr ⟨hsub, hpre ▸ hmem⟩)
      have hmap : m.support.toRight.map ⟨Sum.inr, Sum.inr_injective⟩ = m.support := by
        ext (a | b)
        · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
            exists_false, false_iff]
          intro ha
          have ha' : a ∈ m.support.toLeft := Finset.mem_toLeft.mpr ha
          rw [hA] at ha'
          exact Finset.notMem_empty a ha'
        · simp [Finset.mem_toRight]
      have hdvd := squarefreeMonomial_support_dvd_monomial (k := k) m
      obtain ⟨g, hg⟩ := hdvd
      rw [hg]
      refine Ideal.mul_mem_right g _ (Ideal.mem_sup_left (Ideal.mem_sup_right ?_))
      rw [← hmap, ← rename_squarefreeMonomial_apply Sum.inr_injective]
      exact Ideal.mem_map_of_mem _ (MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k hnotY)
  · rw [← stanleyReisnerIdeal_scStarStar_of_injective k Sum.inl_injective X]
    exact MvPolynomial.stanleyReisnerIdeal_anti k hL
  · rw [← stanleyReisnerIdeal_scStarStar_of_injective k Sum.inr_injective Y]
    exact MvPolynomial.stanleyReisnerIdeal_anti k hR
  · rw [coordVarIdeal_range_sumInl_mul_coordVarIdeal_range_sumInr, Ideal.span_le]
    rintro _ ⟨a, b, rfl⟩
    have hmul :
        (MvPolynomial.X (Sum.inl a) : MvPolynomial (A ⊕ B) k) * MvPolynomial.X (Sum.inr b) =
          MvPolynomial.squarefreeMonomial k ({Sum.inl a, Sum.inr b} : Finset (A ⊕ B)) := by
      rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair Sum.inl_ne_inr]
    rw [SetLike.mem_coe, hmul]
    refine MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k ?_
    rw [mem_sup_scBangBang_sumInl_sumInr_iff]
    rintro (⟨hL', _⟩ | ⟨hR', _⟩)
    · have : Sum.inr b ∈ Set.range (Sum.inl : A → A ⊕ B) :=
        hL' (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases this with ⟨a', ha'⟩
      exact Sum.inl_ne_inr ha'
    · have : Sum.inl a ∈ Set.range (Sum.inr : B → A ⊕ B) :=
        hR' (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      rcases this with ⟨b', hb'⟩
      exact Sum.inr_ne_inl hb'

/-- Erratum #7 counterexample: over any nontrivial commutative semiring `k`, when
`X = (⊥ : LowerSet (Set (Fin 1)))` and `Y = LowerSet.Iic (∅ : Set (Fin 1))`, the Stanley–Reisner
ideal of `scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y` is proper (since `∅` is a face), whereas
`(I_X) + (I_Y) + (x^+_A) * (y^+_B) = ⊤` because `1 ∈ I_X`. -/
theorem erratum7_sup_scBangBang_ideal_empty_complex (k : Type*) [CommSemiring k] [Nontrivial k] :
    let X : LowerSet (Set (Fin 1)) := ⊥
    let Y : LowerSet (Set (Fin 1)) := LowerSet.Iic (∅ : Set (Fin 1))
    MvPolynomial.stanleyReisnerIdeal k (scBangBang Sum.inl X ⊔ scBangBang Sum.inr Y) ≠
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
            (MvPolynomial.stanleyReisnerIdeal k X) ⊔
          Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
            (MvPolynomial.stanleyReisnerIdeal k Y) ⊔
        MvPolynomial.coordVarIdeal k (Set.range Sum.inl) *
          MvPolynomial.coordVarIdeal k (Set.range Sum.inr) := by
  intro X Y heq
  have h1_rhs : (1 : MvPolynomial (Fin 1 ⊕ Fin 1) k) ∈
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
            (MvPolynomial.stanleyReisnerIdeal k X) ⊔
          Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
            (MvPolynomial.stanleyReisnerIdeal k Y) ⊔
        MvPolynomial.coordVarIdeal k (Set.range Sum.inl) *
          MvPolynomial.coordVarIdeal k (Set.range Sum.inr) := by
    refine Ideal.mem_sup_left (Ideal.mem_sup_left ?_)
    have htop : MvPolynomial.stanleyReisnerIdeal k X = ⊤ := MvPolynomial.stanleyReisnerIdeal_bot k
    rw [htop]
    simpa only [map_one] using
      Ideal.mem_map_of_mem (MvPolynomial.rename (R := k) Sum.inl).toRingHom
        (Submodule.mem_top : (1 : MvPolynomial (Fin 1) k) ∈ ⊤)
  rw [← heq, ← MvPolynomial.squarefreeMonomial_empty k,
    MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, Finset.coe_empty,
    mem_sup_scBangBang_sumInl_sumInr_iff] at h1_rhs
  refine h1_rhs (Or.inr ⟨Set.empty_subset _, ?_⟩)
  change Sum.inr ⁻¹' (∅ : Set (Fin 1 ⊕ Fin 1)) ∈ LowerSet.Iic (∅ : Set (Fin 1))
  rw [Set.preimage_empty, LowerSet.mem_Iic_iff]

/-- The Stanley–Reisner ideal of `scStarStar Sum.inl X ⊓ scStarStar Sum.inr Y` equals
`(I_X) + (I_Y)`. -/
theorem stanleyReisnerIdeal_inf_scStarStar_sumInl_sumInr (k : Type*) [CommSemiring k]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarStar Sum.inl X ⊓ scStarStar Sum.inr Y) =
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊔
        Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k Y) := by
  rw [MvPolynomial.stanleyReisnerIdeal_inf,
    stanleyReisnerIdeal_scStarStar_of_injective k Sum.inl_injective X,
    stanleyReisnerIdeal_scStarStar_of_injective k Sum.inr_injective Y]

/-- The Stanley–Reisner ideal of `X.sumJoin Y` equals `(I_X) + (I_Y)`. -/
theorem stanleyReisnerIdeal_sumJoin (k : Type*) [CommSemiring k]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (X.sumJoin Y) =
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊔
        Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k Y) := by
  rw [← inf_scStarStar_sumInl_sumInr_eq_sumJoin, stanleyReisnerIdeal_inf_scStarStar_sumInl_sumInr]

/-- Intersection form of the Stanley–Reisner ideal of `scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y`:
equals `(I_X) ⊓ (I_Y)`. -/
theorem stanleyReisnerIdeal_sup_scStarStar_sumInl_sumInr (k : Type*) [CommSemiring k]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y) =
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊓
        Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k Y) := by
  rw [MvPolynomial.stanleyReisnerIdeal_sup,
    stanleyReisnerIdeal_scStarStar_of_injective k Sum.inl_injective X,
    stanleyReisnerIdeal_scStarStar_of_injective k Sum.inr_injective Y]

/-- For Stanley–Reisner ideals in disjoint variable sets `Sum.inl` and `Sum.inr`, intersection
equals ideal product: `(I_X) ⊓ (I_Y) = (I_X) * (I_Y)`. -/
theorem map_rename_sumInl_inf_map_rename_sumInr_eq_mul (k : Type*) [CommSemiring k]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊓
        Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k Y) =
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) *
        Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k Y) := by
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro q ⟨hqX, hqY⟩
  rw [← stanleyReisnerIdeal_scStarStar_of_injective k Sum.inl_injective X] at hqX
  change q ∈ MvPolynomial.stanleyReisnerIdeal k (scStarStar Sum.inl X) at hqX
  rw [MvPolynomial.mem_stanleyReisnerIdeal_iff] at hqX
  rw [← stanleyReisnerIdeal_scStarStar_of_injective k Sum.inr_injective Y] at hqY
  change q ∈ MvPolynomial.stanleyReisnerIdeal k (scStarStar Sum.inr Y) at hqY
  rw [MvPolynomial.mem_stanleyReisnerIdeal_iff] at hqY
  rw [q.as_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hcm : MvPolynomial.monomial m (q.coeff m) =
      MvPolynomial.C (q.coeff m) * MvPolynomial.monomial m (1 : k) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hcm]
  refine Ideal.mul_mem_left _ _ ?_
  have hnotX : (m.support.toLeft : Set A) ∉ X := by
    have h := hqX m hm
    rw [mem_scStarStar_iff] at h
    simpa [show Sum.inl ⁻¹' (m.support : Set (A ⊕ B)) = (m.support.toLeft : Set A) by
      ext a; simp [Finset.mem_toLeft]] using h
  have hnotY : (m.support.toRight : Set B) ∉ Y := by
    have h := hqY m hm
    rw [mem_scStarStar_iff] at h
    simpa [show Sum.inr ⁻¹' (m.support : Set (A ⊕ B)) = (m.support.toRight : Set B) by
      ext b; simp [Finset.mem_toRight]] using h
  have hdisj : Disjoint (m.support.toLeft.map ⟨Sum.inl, Sum.inl_injective⟩)
      (m.support.toRight.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_map] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, hba⟩
    exact Sum.inr_ne_inl hba
  have hunion :
      (m.support.toLeft.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
          (m.support.toRight.map ⟨Sum.inr, Sum.inr_injective⟩) hdisj =
        m.support := by
    ext (a | b) <;> simp [Finset.mem_toLeft, Finset.mem_toRight]
  obtain ⟨g, hg⟩ := squarefreeMonomial_support_dvd_monomial (k := k) m
  rw [hg, ← hunion, MvPolynomial.squarefreeMonomial_disjUnion k hdisj,
    ← rename_squarefreeMonomial_apply Sum.inl_injective,
    ← rename_squarefreeMonomial_apply Sum.inr_injective]
  refine Ideal.mul_mem_right g _ (Ideal.mul_mem_mul ?_ ?_)
  · exact Ideal.mem_map_of_mem _ (MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k hnotX)
  · exact Ideal.mem_map_of_mem _ (MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k hnotY)

/-- Product form of the Stanley–Reisner ideal of `scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y`:
equals `(I_X) * (I_Y)`. -/
theorem stanleyReisnerIdeal_sup_scStarStar_sumInl_sumInr_eq_mul (k : Type*) [CommSemiring k]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarStar Sum.inl X ⊔ scStarStar Sum.inr Y) =
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) *
        Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k Y) := by
  rw [stanleyReisnerIdeal_sup_scStarStar_sumInl_sumInr,
    map_rename_sumInl_inf_map_rename_sumInr_eq_mul]

/-- The Stanley–Reisner ideal of `X.sumCojoin Y` equals `(I_X) ⊓ (I_Y)`. -/
theorem stanleyReisnerIdeal_sumCojoin (k : Type*) [CommSemiring k]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (X.sumCojoin Y) =
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) ⊓
        Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k Y) := by
  rw [← sup_scStarStar_sumInl_sumInr_eq_sumCojoin, stanleyReisnerIdeal_sup_scStarStar_sumInl_sumInr]

/-- Product form of the Stanley–Reisner ideal of `X.sumCojoin Y`: equals `(I_X) * (I_Y)`. -/
theorem stanleyReisnerIdeal_sumCojoin_eq_mul (k : Type*) [CommSemiring k]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (X.sumCojoin Y) =
      Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k X) *
        Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
          (MvPolynomial.stanleyReisnerIdeal k Y) := by
  rw [stanleyReisnerIdeal_sumCojoin, map_rename_sumInl_inf_map_rename_sumInr_eq_mul]

/-- Over `[Fintype A] [Fintype B]`, the Stanley–Reisner ideal of
`scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y` equals
`(I_X * y^\bullet_B) + (x^\bullet_A * I_Y)`. -/
theorem stanleyReisnerIdeal_inf_scIBangIBang_sumInl_sumInr (k : Type*) [CommSemiring k]
    [Fintype A] [Fintype B] (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scIBangIBang Sum.inl X ⊓ scIBangIBang Sum.inr Y) =
      (Ideal.map (MvPolynomial.rename (R := k) Sum.inl).toRingHom
            (MvPolynomial.stanleyReisnerIdeal k X) *
          varProductIdeal k (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)) ⊔
        (varProductIdeal k (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) *
          Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom
            (MvPolynomial.stanleyReisnerIdeal k Y)) := by
  have hL : ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (A ⊕ B)) : Set (A ⊕ B)) =
      (Set.range (Sum.inl : A → A ⊕ B))ᶜ := by
    ext (a | b) <;> simp
  have hR : ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (A ⊕ B)) : Set (A ⊕ B)) =
      (Set.range (Sum.inr : B → A ⊕ B))ᶜ := by
    ext (a | b) <;> simp
  rw [MvPolynomial.stanleyReisnerIdeal_inf,
    stanleyReisnerIdeal_scIBangIBang_of_injective_finset k Sum.inl_injective _ hL X,
    stanleyReisnerIdeal_scIBangIBang_of_injective_finset k Sum.inr_injective _ hR Y,
    mul_comm (Ideal.map (MvPolynomial.rename (R := k) Sum.inr).toRingHom _)]

/-- Over `[Fintype A] [Fintype B]`, when `X ≠ ⊤` and `Y ≠ ⊤`, the Stanley–Reisner ideal of
`scIBangIBang Sum.inl X ⊔ scIBangIBang Sum.inr Y` equals `varProductIdeal k Finset.univ`. -/
theorem stanleyReisnerIdeal_sup_scIBangIBang_sumInl_sumInr (k : Type*) [CommSemiring k]
    [Fintype A] [Fintype B] {X : LowerSet (Set A)} {Y : LowerSet (Set B)}
    (hX : X ≠ ⊤) (hY : Y ≠ ⊤) :
    MvPolynomial.stanleyReisnerIdeal k (scIBangIBang Sum.inl X ⊔ scIBangIBang Sum.inr Y) =
      varProductIdeal k (Finset.univ : Finset (A ⊕ B)) := by
  rw [sup_scIBangIBang_sumInl_sumInr_eq_simplexBoundary hX hY]
  ext p
  rw [MvPolynomial.mem_stanleyReisnerIdeal_iff, mem_varProductIdeal_iff]
  refine forall₂_congr fun m _ ↦ ?_
  rw [mem_simplexBoundary_iff, not_not, Finset.coe_univ, Set.eq_univ_iff_forall, Set.subset_def]
  exact ⟨fun h x _ ↦ h x, fun h x ↦ h x (Set.mem_univ x)⟩

end Ideals

end UnionProducts

/-! ### Section 9.2: Products on the cartesian product `A × B` -/

section CartesianProducts

section Complexes

variable {A B : Type*}

/-- `scStarBang Prod.fst X` is the lower closure generated by `{D ×ˢ Set.univ | D ∈ X}`. -/
theorem scStarBang_fst_eq_lowerClosure (X : LowerSet (Set A)) :
    scStarBang (Prod.fst : A × B → A) X =
      lowerClosure {S : Set (A × B) | ∃ D ∈ X, S = D ×ˢ Set.univ} := by
  refine SetLike.ext fun S ↦ ?_
  rw [mem_scStarBang_iff, mem_lowerClosure]
  constructor
  · intro hS
    exact ⟨(Prod.fst '' S) ×ˢ Set.univ, ⟨Prod.fst '' S, hS, rfl⟩,
      fun ⟨a, b⟩ hab ↦ ⟨⟨(a, b), hab, rfl⟩, Set.mem_univ b⟩⟩
  · rintro ⟨_, ⟨D, hD, rfl⟩, hS⟩
    exact X.lower (fun _ ⟨_, hp, hpa⟩ ↦ hpa ▸ (hS hp).1) hD

/-- `scStarBang Prod.snd Y` is the lower closure generated by `{Set.univ ×ˢ C | C ∈ Y}`. -/
theorem scStarBang_snd_eq_lowerClosure (Y : LowerSet (Set B)) :
    scStarBang (Prod.snd : A × B → B) Y =
      lowerClosure {S : Set (A × B) | ∃ C ∈ Y, S = Set.univ ×ˢ C} := by
  refine SetLike.ext fun S ↦ ?_
  rw [mem_scStarBang_iff, mem_lowerClosure]
  constructor
  · intro hS
    exact ⟨Set.univ ×ˢ (Prod.snd '' S), ⟨Prod.snd '' S, hS, rfl⟩,
      fun ⟨a, b⟩ hab ↦ ⟨Set.mem_univ a, ⟨(a, b), hab, rfl⟩⟩⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, hS⟩
    exact Y.lower (fun _ ⟨_, hp, hpb⟩ ↦ hpb ▸ (hS hp).2) hC

/-- Membership criterion in `scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y`:
`S` is contained in `D ×ˢ C` for some `D ∈ X` and `C ∈ Y`. -/
theorem mem_inf_scStarBang_fst_snd_iff (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (S : Set (A × B)) :
    S ∈ scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y ↔
      ∃ D ∈ X, ∃ C ∈ Y, S ⊆ D ×ˢ C := by
  rw [LowerSet.mem_inf_iff, mem_scStarBang_iff, mem_scStarBang_iff]
  constructor
  · rintro ⟨hX, hY⟩
    exact ⟨Prod.fst '' S, hX, Prod.snd '' S, hY,
      fun ⟨a, b⟩ hab ↦ ⟨⟨(a, b), hab, rfl⟩, ⟨(a, b), hab, rfl⟩⟩⟩
  · rintro ⟨D, hD, C, hC, hS⟩
    refine ⟨X.lower ?_ hD, Y.lower ?_ hC⟩
    · rintro a ⟨⟨x, y⟩, hxy, rfl⟩; exact (hS hxy).1
    · rintro b ⟨⟨x, y⟩, hxy, rfl⟩; exact (hS hxy).2

/-- `scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y` is the lower closure generated by
`{S | ∃ D ∈ X, ∃ C ∈ Y, S = D ×ˢ C}`. -/
theorem inf_scStarBang_fst_snd_eq_lowerClosure (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y =
      lowerClosure {S : Set (A × B) | ∃ D ∈ X, ∃ C ∈ Y, S = D ×ˢ C} := by
  refine SetLike.ext fun S ↦ ?_
  rw [mem_inf_scStarBang_fst_snd_iff, mem_lowerClosure]
  constructor
  · rintro ⟨D, hD, C, hC, hS⟩; exact ⟨D ×ˢ C, ⟨D, hD, C, hC, rfl⟩, hS⟩
  · rintro ⟨_, ⟨D, hD, C, hC, rfl⟩, hS⟩; exact ⟨D, hD, C, hC, hS⟩

/-- Membership criterion in `scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y`:
`S ⊆ D ×ˢ C` for some `(D : Set A)` and `(C : Set B)` with `D ∈ X ∨ C ∈ Y`. -/
theorem mem_sup_scStarBang_fst_snd_iff (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (S : Set (A × B)) :
    S ∈ scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y ↔
      ∃ (D : Set A) (C : Set B), (D ∈ X ∨ C ∈ Y) ∧ S ⊆ D ×ˢ C := by
  rw [LowerSet.mem_sup_iff, mem_scStarBang_iff, mem_scStarBang_iff]
  constructor
  · rintro (hX | hY)
    · exact ⟨Prod.fst '' S, Set.univ, Or.inl hX,
        fun ⟨a, b⟩ hab ↦ ⟨⟨(a, b), hab, rfl⟩, Set.mem_univ b⟩⟩
    · exact ⟨Set.univ, Prod.snd '' S, Or.inr hY,
        fun ⟨a, b⟩ hab ↦ ⟨Set.mem_univ a, ⟨(a, b), hab, rfl⟩⟩⟩
  · rintro ⟨D, C, hDC, hS⟩
    rcases hDC with hD | hC
    · exact Or.inl (X.lower (fun _ ⟨_, hp, hpa⟩ ↦ hpa ▸ (hS hp).1) hD)
    · exact Or.inr (Y.lower (fun _ ⟨_, hp, hpb⟩ ↦ hpb ▸ (hS hp).2) hC)

/-- `scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y` is the lower closure generated by
`{S | ∃ D C, (D ∈ X ∨ C ∈ Y) ∧ S = D ×ˢ C}`. -/
theorem sup_scStarBang_fst_snd_eq_lowerClosure (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y =
      lowerClosure
        {S : Set (A × B) | ∃ (D : Set A) (C : Set B), (D ∈ X ∨ C ∈ Y) ∧ S = D ×ˢ C} := by
  refine SetLike.ext fun S ↦ ?_
  rw [mem_sup_scStarBang_fst_snd_iff, mem_lowerClosure]
  constructor
  · rintro ⟨D, C, hDC, hS⟩; exact ⟨D ×ˢ C, ⟨D, C, hDC, rfl⟩, hS⟩
  · rintro ⟨_, ⟨D, C, hDC, rfl⟩, hS⟩; exact ⟨D, C, hDC, hS⟩

/-- Non-face complements of `scStarIBang Prod.fst X` are generated as a lower closure by
`{U ×ˢ Set.univ | IsNonFaceComplement X U}`. -/
theorem alexanderDual_scStarIBang_fst_eq_lowerClosure (X : LowerSet (Set A)) :
    (scStarIBang (Prod.fst : A × B → A) X).alexanderDual =
      lowerClosure
        {S : Set (A × B) | ∃ U : Set A, IsNonFaceComplement X U ∧ S = U ×ˢ Set.univ} := by
  rw [← scStarBang_alexanderDual, scStarBang_fst_eq_lowerClosure]
  refine congrArg lowerClosure (Set.ext fun S ↦ ?_)
  simp only [Set.mem_ofPred_eq, LowerSet.mem_alexanderDual_iff, isNonFaceComplement_iff]

/-- Non-face complements of `scStarIBang Prod.snd Y` are generated as a lower closure by
`{Set.univ ×ˢ V | IsNonFaceComplement Y V}`. -/
theorem alexanderDual_scStarIBang_snd_eq_lowerClosure (Y : LowerSet (Set B)) :
    (scStarIBang (Prod.snd : A × B → B) Y).alexanderDual =
      lowerClosure
        {S : Set (A × B) | ∃ V : Set B, IsNonFaceComplement Y V ∧ S = Set.univ ×ˢ V} := by
  rw [← scStarBang_alexanderDual, scStarBang_snd_eq_lowerClosure]
  refine congrArg lowerClosure (Set.ext fun S ↦ ?_)
  simp only [Set.mem_ofPred_eq, LowerSet.mem_alexanderDual_iff, isNonFaceComplement_iff]

/-- Non-face complements of `scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y` are generated as a
lower closure by `{S | ∃ U V, (IsNonFaceComplement X U ∨ IsNonFaceComplement Y V) ∧ S = U ×ˢ V}`.
-/
theorem alexanderDual_inf_scStarIBang_fst_snd_eq_lowerClosure (X : LowerSet (Set A))
    (Y : LowerSet (Set B)) :
    (scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y).alexanderDual =
      lowerClosure {S : Set (A × B) |
        ∃ (U : Set A) (V : Set B),
          (IsNonFaceComplement X U ∨ IsNonFaceComplement Y V) ∧ S = U ×ˢ V} := by
  rw [LowerSet.alexanderDual_inf, ← scStarBang_alexanderDual, ← scStarBang_alexanderDual,
    sup_scStarBang_fst_snd_eq_lowerClosure]
  refine congrArg lowerClosure (Set.ext fun S ↦ ?_)
  simp only [Set.mem_ofPred_eq, LowerSet.mem_alexanderDual_iff, isNonFaceComplement_iff]

/-- Non-face equivalence for `scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y`:
`S ∉ scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y` iff `Sᶜ ⊆ U ×ˢ V` for some `U, V` with
`IsNonFaceComplement X U ∨ IsNonFaceComplement Y V`. -/
theorem notMem_inf_scStarIBang_fst_snd_iff (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (S : Set (A × B)) :
    S ∉ scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y ↔
      ∃ (U : Set A) (V : Set B),
        (IsNonFaceComplement X U ∨ IsNonFaceComplement Y V) ∧ Sᶜ ⊆ U ×ˢ V := by
  have hdual : S ∉ scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y ↔
      Sᶜ ∈ (scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y).alexanderDual := by
    rw [LowerSet.mem_alexanderDual_iff, compl_compl]
  rw [hdual, alexanderDual_inf_scStarIBang_fst_snd_eq_lowerClosure, mem_lowerClosure]
  constructor
  · rintro ⟨_, ⟨U, V, hUV, rfl⟩, hS⟩; exact ⟨U, V, hUV, hS⟩
  · rintro ⟨U, V, hUV, hS⟩; exact ⟨U ×ˢ V, ⟨U, V, hUV, rfl⟩, hS⟩

/-- Non-face complements of `scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y` are generated as a
lower closure by `{S | ∃ U V, IsNonFaceComplement X U ∧ IsNonFaceComplement Y V ∧ S = U ×ˢ V}`.
-/
theorem alexanderDual_sup_scStarIBang_fst_snd_eq_lowerClosure (X : LowerSet (Set A))
    (Y : LowerSet (Set B)) :
    (scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y).alexanderDual =
      lowerClosure {S : Set (A × B) |
        ∃ (U : Set A) (V : Set B),
          IsNonFaceComplement X U ∧ IsNonFaceComplement Y V ∧ S = U ×ˢ V} := by
  rw [LowerSet.alexanderDual_sup, ← scStarBang_alexanderDual, ← scStarBang_alexanderDual,
    inf_scStarBang_fst_snd_eq_lowerClosure]
  congr 1; ext S
  simp only [Set.mem_ofPred_eq, LowerSet.mem_alexanderDual_iff, isNonFaceComplement_iff]
  constructor
  · rintro ⟨U, hU, V, hV, rfl⟩; exact ⟨U, V, hU, hV, rfl⟩
  · rintro ⟨U, V, hU, hV, rfl⟩; exact ⟨U, hU, V, hV, rfl⟩

/-- Non-face equivalence for `scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y`:
`S ∉ scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y` iff `Sᶜ ⊆ U ×ˢ V` for some `U, V` with
`IsNonFaceComplement X U ∧ IsNonFaceComplement Y V`. -/
theorem notMem_sup_scStarIBang_fst_snd_iff (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (S : Set (A × B)) :
    S ∉ scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y ↔
      ∃ (U : Set A) (V : Set B),
        IsNonFaceComplement X U ∧ IsNonFaceComplement Y V ∧ Sᶜ ⊆ U ×ˢ V := by
  have hdual : S ∉ scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y ↔
      Sᶜ ∈ (scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y).alexanderDual := by
    rw [LowerSet.mem_alexanderDual_iff, compl_compl]
  rw [hdual, alexanderDual_sup_scStarIBang_fst_snd_eq_lowerClosure, mem_lowerClosure]
  constructor
  · rintro ⟨_, ⟨U, V, hU, hV, rfl⟩, hS⟩; exact ⟨U, V, hU, hV, hS⟩
  · rintro ⟨U, V, hU, hV, hS⟩; exact ⟨U ×ˢ V, ⟨U, V, hU, hV, rfl⟩, hS⟩

end Complexes

section Ideals

variable {A B : Type*}

private theorem ideal_eq_of_subsingleton {ι R : Type*} [CommSemiring R] [Subsingleton R]
    (I J : Ideal (MvPolynomial ι R)) : I = J := by
  ext p
  have hp : p = 0 := MvPolynomial.ext_iff.mpr fun _ ↦ Subsingleton.elim _ _
  rw [hp]
  simp only [Ideal.zero_mem]

/-- Over `[Finite A] [Finite B]`, the Stanley–Reisner ideal of
`scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y` is generated by `squarefreeMonomial k S` for
subsets `S : Finset (A × B)` whose `Prod.fst` or `Prod.snd` projection yields a monomial in
`stanleyReisnerIdeal k X` or `stanleyReisnerIdeal k Y`. -/
theorem stanleyReisnerIdeal_inf_scStarBang_fst_snd (k : Type*) [CommSemiring k]
    [Finite A] [Finite B] (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y) =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        {S : Finset (A × B) |
          MvPolynomial.squarefreeMonomial k
              (Prod.fst '' (S : Set (A × B))).toFinite.toFinset ∈
            MvPolynomial.stanleyReisnerIdeal k X ∨
          MvPolynomial.squarefreeMonomial k
              (Prod.snd '' (S : Set (A × B))).toFinite.toFinset ∈
            MvPolynomial.stanleyReisnerIdeal k Y}) := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact ideal_eq_of_subsingleton _ _
  · rw [MvPolynomial.stanleyReisnerIdeal_def]
    congr 2; ext S
    simp only [Set.mem_ofPred_eq, LowerSet.mem_inf_iff, mem_scStarBang_iff, not_and_or,
      MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, Set.Finite.coe_toFinset]

/-- Over `[Finite A] [Finite B]`, the Stanley–Reisner ideal of
`scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y` is generated by `squarefreeMonomial k S` for
subsets `S : Finset (A × B)` whose `Prod.fst` and `Prod.snd` projections both yield monomials in
`stanleyReisnerIdeal k X` and `stanleyReisnerIdeal k Y`. -/
theorem stanleyReisnerIdeal_sup_scStarBang_fst_snd (k : Type*) [CommSemiring k]
    [Finite A] [Finite B] (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y) =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        {S : Finset (A × B) |
          MvPolynomial.squarefreeMonomial k
              (Prod.fst '' (S : Set (A × B))).toFinite.toFinset ∈
            MvPolynomial.stanleyReisnerIdeal k X ∧
          MvPolynomial.squarefreeMonomial k
              (Prod.snd '' (S : Set (A × B))).toFinite.toFinset ∈
            MvPolynomial.stanleyReisnerIdeal k Y}) := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact ideal_eq_of_subsingleton _ _
  · rw [MvPolynomial.stanleyReisnerIdeal_def]
    congr 2; ext S
    simp only [Set.mem_ofPred_eq, LowerSet.mem_sup_iff, mem_scStarBang_iff, not_or,
      MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, Set.Finite.coe_toFinset]

/-- Over `[Finite A] [Finite B]`, the Stanley–Reisner ideal of
`scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y` is generated by `squarefreeMonomial k S` for
subsets `S : Finset (A × B)` with `(Prod.fst '' Sᶜ)ᶜ` in `stanleyReisnerIdeal k X` or
`(Prod.snd '' Sᶜ)ᶜ` in `stanleyReisnerIdeal k Y`. -/
theorem stanleyReisnerIdeal_inf_scStarIBang_fst_snd (k : Type*) [CommSemiring k]
    [Finite A] [Finite B] (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y) =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        {S : Finset (A × B) |
          MvPolynomial.squarefreeMonomial k
              ((Prod.fst '' (S : Set (A × B))ᶜ)ᶜ).toFinite.toFinset ∈
            MvPolynomial.stanleyReisnerIdeal k X ∨
          MvPolynomial.squarefreeMonomial k
              ((Prod.snd '' (S : Set (A × B))ᶜ)ᶜ).toFinite.toFinset ∈
            MvPolynomial.stanleyReisnerIdeal k Y}) := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact ideal_eq_of_subsingleton _ _
  · rw [MvPolynomial.stanleyReisnerIdeal_def]
    congr 2; ext S
    simp only [Set.mem_ofPred_eq, LowerSet.mem_inf_iff, mem_scStarIBang_iff,
      setCore_eq_compl_image_compl, not_and_or,
      MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, Set.Finite.coe_toFinset]

/-- Over `[Finite A] [Finite B]`, the Stanley–Reisner ideal of
`scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y` is generated by `squarefreeMonomial k S` for
subsets `S : Finset (A × B)` with `(Prod.fst '' Sᶜ)ᶜ` in `stanleyReisnerIdeal k X` and
`(Prod.snd '' Sᶜ)ᶜ` in `stanleyReisnerIdeal k Y`. -/
theorem stanleyReisnerIdeal_sup_scStarIBang_fst_snd (k : Type*) [CommSemiring k]
    [Finite A] [Finite B] (X : LowerSet (Set A)) (Y : LowerSet (Set B)) :
    MvPolynomial.stanleyReisnerIdeal k (scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y) =
      Ideal.span ((MvPolynomial.squarefreeMonomial k) ''
        {S : Finset (A × B) |
          MvPolynomial.squarefreeMonomial k
              ((Prod.fst '' (S : Set (A × B))ᶜ)ᶜ).toFinite.toFinset ∈
            MvPolynomial.stanleyReisnerIdeal k X ∧
          MvPolynomial.squarefreeMonomial k
              ((Prod.snd '' (S : Set (A × B))ᶜ)ᶜ).toFinite.toFinset ∈
            MvPolynomial.stanleyReisnerIdeal k Y}) := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact ideal_eq_of_subsingleton _ _
  · rw [MvPolynomial.stanleyReisnerIdeal_def]
    congr 2; ext S
    simp only [Set.mem_ofPred_eq, LowerSet.mem_sup_iff, mem_scStarIBang_iff,
      setCore_eq_compl_image_compl, not_or,
      MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, Set.Finite.coe_toFinset]

/-- Over `[Nontrivial k]` and `[Finite A] [Finite B]`, `squarefreeMonomial k S` lies in
`stanleyReisnerIdeal k (scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y)` iff the `Prod.fst` or
`Prod.snd` projection monomial lies in `stanleyReisnerIdeal k X` or `stanleyReisnerIdeal k Y`. -/
theorem squarefreeMonomial_mem_stanleyReisnerIdeal_inf_scStarBang_fst_snd_iff (k : Type*)
    [CommSemiring k] [Nontrivial k] [Finite A] [Finite B]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) (S : Finset (A × B)) :
    MvPolynomial.squarefreeMonomial k S ∈
        MvPolynomial.stanleyReisnerIdeal k (scStarBang Prod.fst X ⊓ scStarBang Prod.snd Y) ↔
      MvPolynomial.squarefreeMonomial k (Prod.fst '' (S : Set (A × B))).toFinite.toFinset ∈
          MvPolynomial.stanleyReisnerIdeal k X ∨
        MvPolynomial.squarefreeMonomial k (Prod.snd '' (S : Set (A × B))).toFinite.toFinset ∈
          MvPolynomial.stanleyReisnerIdeal k Y := by
  simp only [MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, LowerSet.mem_inf_iff,
    mem_scStarBang_iff, not_and_or, Set.Finite.coe_toFinset]

/-- Over `[Nontrivial k]` and `[Finite A] [Finite B]`, `squarefreeMonomial k S` lies in
`stanleyReisnerIdeal k (scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y)` iff both the `Prod.fst`
and `Prod.snd` projection monomials lie in `stanleyReisnerIdeal k X` and
`stanleyReisnerIdeal k Y`. -/
theorem squarefreeMonomial_mem_stanleyReisnerIdeal_sup_scStarBang_fst_snd_iff (k : Type*)
    [CommSemiring k] [Nontrivial k] [Finite A] [Finite B]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) (S : Finset (A × B)) :
    MvPolynomial.squarefreeMonomial k S ∈
        MvPolynomial.stanleyReisnerIdeal k (scStarBang Prod.fst X ⊔ scStarBang Prod.snd Y) ↔
      MvPolynomial.squarefreeMonomial k (Prod.fst '' (S : Set (A × B))).toFinite.toFinset ∈
          MvPolynomial.stanleyReisnerIdeal k X ∧
        MvPolynomial.squarefreeMonomial k (Prod.snd '' (S : Set (A × B))).toFinite.toFinset ∈
          MvPolynomial.stanleyReisnerIdeal k Y := by
  simp only [MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, LowerSet.mem_sup_iff,
    mem_scStarBang_iff, not_or, Set.Finite.coe_toFinset]

/-- Over `[Nontrivial k]` and `[Finite A] [Finite B]`, `squarefreeMonomial k S` lies in
`stanleyReisnerIdeal k (scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y)` iff either
`(Prod.fst '' Sᶜ)ᶜ` or `(Prod.snd '' Sᶜ)ᶜ` yields a monomial in `stanleyReisnerIdeal k X` or
`stanleyReisnerIdeal k Y`. -/
theorem squarefreeMonomial_mem_stanleyReisnerIdeal_inf_scStarIBang_fst_snd_iff (k : Type*)
    [CommSemiring k] [Nontrivial k] [Finite A] [Finite B]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) (S : Finset (A × B)) :
    MvPolynomial.squarefreeMonomial k S ∈
        MvPolynomial.stanleyReisnerIdeal k (scStarIBang Prod.fst X ⊓ scStarIBang Prod.snd Y) ↔
      MvPolynomial.squarefreeMonomial k ((Prod.fst '' (S : Set (A × B))ᶜ)ᶜ).toFinite.toFinset ∈
          MvPolynomial.stanleyReisnerIdeal k X ∨
        MvPolynomial.squarefreeMonomial k ((Prod.snd '' (S : Set (A × B))ᶜ)ᶜ).toFinite.toFinset ∈
          MvPolynomial.stanleyReisnerIdeal k Y := by
  simp only [MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, LowerSet.mem_inf_iff,
    mem_scStarIBang_iff, setCore_eq_compl_image_compl, not_and_or, Set.Finite.coe_toFinset]

/-- Over `[Nontrivial k]` and `[Finite A] [Finite B]`, `squarefreeMonomial k S` lies in
`stanleyReisnerIdeal k (scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y)` iff both
`(Prod.fst '' Sᶜ)ᶜ` and `(Prod.snd '' Sᶜ)ᶜ` yield monomials in `stanleyReisnerIdeal k X` and
`stanleyReisnerIdeal k Y`. -/
theorem squarefreeMonomial_mem_stanleyReisnerIdeal_sup_scStarIBang_fst_snd_iff (k : Type*)
    [CommSemiring k] [Nontrivial k] [Finite A] [Finite B]
    (X : LowerSet (Set A)) (Y : LowerSet (Set B)) (S : Finset (A × B)) :
    MvPolynomial.squarefreeMonomial k S ∈
        MvPolynomial.stanleyReisnerIdeal k (scStarIBang Prod.fst X ⊔ scStarIBang Prod.snd Y) ↔
      MvPolynomial.squarefreeMonomial k ((Prod.fst '' (S : Set (A × B))ᶜ)ᶜ).toFinite.toFinset ∈
          MvPolynomial.stanleyReisnerIdeal k X ∧
        MvPolynomial.squarefreeMonomial k ((Prod.snd '' (S : Set (A × B))ᶜ)ᶜ).toFinite.toFinset ∈
          MvPolynomial.stanleyReisnerIdeal k Y := by
  simp only [MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, LowerSet.mem_sup_iff,
    mem_scStarIBang_iff, setCore_eq_compl_image_compl, not_or, Set.Finite.coe_toFinset]

end Ideals

end CartesianProducts

end Papers.arxiv_2603_06355
