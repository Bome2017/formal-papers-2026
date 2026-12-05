module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Some new results on
   well-filteredness of $T_0$-spaces", arXiv:2606.18796, https://arxiv.org/abs/2606.18796.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu,
"Some new results on well-filteredness of $T_0$-spaces",
arXiv:2606.18796 (v1), https://arxiv.org/abs/2606.18796.
Original paper copyright © 2026 Xiaoquan Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(disclaimer of warranties in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See Papers/arxiv_2606_18796/README.md.
-/

public import PaperLib.Topology.DomainTopology.SmythPower

/-!
# Property Q, Well-Filteredness of $d$-Spaces, and the Smyth Power Space

This module formalizes Section 3 ("Property Q and well-filteredness") of Xiaoquan Xu,
*Some new results on well-filteredness of $T_0$-spaces*, `arXiv:2606.18796v1`
(https://arxiv.org/abs/2606.18796), under standard Lean axioms.

For a topological space $X$, let $\Omega X$ (`Specialization X`) denote $X$ equipped with its
specialization preorder $x \le_X y \iff x \in \overline{\{y\}} \iff y \leadsto x$, and let
$\mathcal{Q}^*(X)$ (`TopologicalSpace.nonemptyCompactSaturateds X`) denote the family of nonempty
compact saturated subsets of $X$. Xu introduces *$Q$-semilattices* (spaces in which every
$G \in \mathcal{Q}^*(X)$ has a greatest lower bound in $\Omega X$) and *property Q* (a choice and
upper-bound separation axiom for directed suprema of infima of filtered families in
$\mathcal{Q}^*(X)$), proves that every $T_0$ $d$-space with property Q is well-filtered, shows that
the Smyth power space $P_S(X)$ always has property Q, and deduces an affirmative solution to
Heckmann's problem: $X$ is well-filtered if and only if $P_S(X)$ is well-filtered.

## Main declarations

Inside `namespace Papers.arxiv_2606_18796`:

- `IsQSemilattice`, `isQSemilattice_iff`,
  `IsQSemilattice.glb`,
  `IsQSemilattice.isGLB_glb`,
  `IsQSemilattice.eq_glb_of_isGLB`,
  `IsQSemilattice.existsUnique_isGLB_of_mem_nonemptyCompactSaturateds`.
- `lowerBounds_specialization_nhdsKer`,
  `isGLB_specialization_nhdsKer_iff`,
  `exists_isGLB_specialization_iff_nhdsKer`,
  `isGLB_eq_of_nhdsKer`,
  `isQSemilattice_iff_forall_nonempty_isCompact`,
  `IsQSemilattice.exists_isGLB_pair`,
  `IsQSemilattice.semilatticeInf`: invariance of specialization lower bounds and
  infima under upward saturation `nhdsKer`, characterization of $Q$-semilattices via arbitrary
  nonempty compact subsets, and the induced binary inf-semilattice structure on `Specialization X`.
- `HasPropertyQ`, `hasPropertyQ_iff`,
  `HasPropertyQ.exists_choice_upperBound_not_le_indexed`,
  `hasPropertyQ_iff_indexed`,
  `directedOn_range_of_isFilteredFamily_isGLB`,
  `directedOn_setOf_isGLB_of_isFilteredFamily`: property Q (both unindexed family
  form and universe-polymorphic indexed forms $\{K_d : d \in D\} \subseteq \mathcal{Q}^*(X)$) and
  upward-directedness of infima of filtered families.
- `IsDSpace.isWellFilteredSpace_of_hasPropertyQ`: every $T_0$ $d$-space with
  property Q is well-filtered.
- `instIsQSemilatticeSmythPower`,
  `instHasPropertyQSmythPower`,
  `hasPropertyQ_smythPower`: the Smyth power space `SmythPower X` is
  always a $Q$-semilattice and always has property Q.
- `isWellFilteredSpace_iff_smythPower`,
  `instIsWellFilteredSpaceSmythPower`: $X$ is well-filtered if and only if
  `SmythPower X` is well-filtered.
- `infinite_smythPower_cocountableSetNat`,
  `nontrivial_smythPower_cocountableSetNat`,
  `not_t1Space_smythPower_cocountableSetNat`,
  `isWellFilteredSpace_smythPower_cocountableSetNat`,
  `smythPower_cocountableSetNat_propertyQ_witness`,
  `not_isQSemilattice_cofinite_nat`,
  `not_hasPropertyQ_cofinite_nat`,
  `not_isWellFilteredSpace_smythPower_cofinite_nat`,
  `smythPower_cofinite_nat_sharpness_witness`: intended-domain non-vacuity
  witness on `SmythPower CocountableSetNat` (infinite, $T_0$, non-$T_1$, non-sober $d$-space
  with property Q) and hypothesis-sharpness counterexamples showing neither `HasPropertyQ` nor
  `IsDSpace` can be dropped.

## Source correspondence

Cites Xiaoquan Xu, `arXiv:2606.18796v1`, Section 3 (`Property Q and well-filteredness`, all
local declarations in `Papers.arxiv_2606_18796`):

-  (Definition 3.1): `IsQSemilattice`,
  `isQSemilattice_iff`, `IsQSemilattice.glb`,
  `IsQSemilattice.isGLB_glb`,
  `IsQSemilattice.eq_glb_of_isGLB`,
  `IsQSemilattice.existsUnique_isGLB_of_mem_nonemptyCompactSaturateds`.
-  (Remark 3.2):
  `lowerBounds_specialization_nhdsKer`,
  `isGLB_specialization_nhdsKer_iff`,
  `exists_isGLB_specialization_iff_nhdsKer`,
  `isGLB_eq_of_nhdsKer`,
  `isQSemilattice_iff_forall_nonempty_isCompact`,
  `IsQSemilattice.exists_isGLB_pair`,
  `IsQSemilattice.semilatticeInf`,
  `IsQSemilattice.toPartialOrder_semilatticeInf`,
  `IsQSemilattice.isGLB_semilatticeInf_inf`.
-  (Definition 3.3): `HasPropertyQ`,
  `hasPropertyQ_iff`,
  `HasPropertyQ.exists_choice_upperBound_not_le_indexed`,
  `hasPropertyQ_iff_indexed`,
  `directedOn_range_of_isFilteredFamily_isGLB`,
  `directedOn_setOf_isGLB_of_isFilteredFamily`.
-  (Theorem 3.4):
  `IsDSpace.isWellFilteredSpace_of_hasPropertyQ`.
-  (Proposition 3.5):
  `instIsQSemilatticeSmythPower`,
  `instHasPropertyQSmythPower`,
  `hasPropertyQ_smythPower`.
-  (Theorem 3.6):
  `isWellFilteredSpace_iff_smythPower`,
  `instIsWellFilteredSpaceSmythPower`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_18796

open Set Topology TopologicalSpace

/-! ### $Q$-semilattices and saturation invariance of specialization infima -/

section QSemilattice

/-- A topological space $X$ is a *$Q$-semilattice* if every nonempty compact saturated subset
$G \in \mathcal{Q}^*(X)$ admits a greatest lower bound in the specialization preorder
`Specialization X`. -/
class IsQSemilattice (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every nonempty compact saturated subset has a greatest lower bound in `Specialization X`. -/
  exists_isGLB_of_mem_nonemptyCompactSaturateds :
    ∀ ⦃G : Set X⦄, G ∈ SmythPower.nonemptyCompactSaturateds X →
      ∃ m : Specialization X, IsGLB (Specialization.ofEquiv ⁻¹' G) m

/-- Unfolding equivalence for `TopologicalSpace.IsQSemilattice`. -/
@[simp, grind =]
theorem isQSemilattice_iff (X : Type*) [TopologicalSpace X] :
    IsQSemilattice X ↔
      ∀ ⦃G : Set X⦄, G ∈ SmythPower.nonemptyCompactSaturateds X →
        ∃ m : Specialization X, IsGLB (Specialization.ofEquiv ⁻¹' G) m :=
  ⟨fun h ↦ h.exists_isGLB_of_mem_nonemptyCompactSaturateds, fun h ↦ ⟨h⟩⟩

section Topological
variable {X : Type*} [TopologicalSpace X]

/-- Chosen greatest lower bound in `Specialization X` of a nonempty compact saturated subset
`G ∈ SmythPower.nonemptyCompactSaturateds X` when $X$ is a $Q$-semilattice. -/
noncomputable def IsQSemilattice.glb [IsQSemilattice X] (G : Set X)
    (hG : G ∈ SmythPower.nonemptyCompactSaturateds X) : Specialization X :=
  (IsQSemilattice.exists_isGLB_of_mem_nonemptyCompactSaturateds hG).choose

/-- `IsQSemilattice.glb G hG` is a greatest lower bound of `Specialization.ofEquiv ⁻¹' G`. -/
theorem IsQSemilattice.isGLB_glb [IsQSemilattice X] {G : Set X}
    (hG : G ∈ SmythPower.nonemptyCompactSaturateds X) :
    IsGLB (Specialization.ofEquiv ⁻¹' G) (IsQSemilattice.glb G hG) :=
  (IsQSemilattice.exists_isGLB_of_mem_nonemptyCompactSaturateds hG).choose_spec

/-- In any topological space $X$, the set of specialization lower bounds of the upward saturation
`nhdsKer A` coincides with the set of specialization lower bounds of `A`. -/
theorem lowerBounds_specialization_nhdsKer (A : Set X) :
    lowerBounds (Specialization.ofEquiv ⁻¹' nhdsKer A) =
      lowerBounds (Specialization.ofEquiv ⁻¹' A) := by
  refine Subset.antisymm (lowerBounds_mono_set (preimage_mono subset_nhdsKer)) ?_
  intro b hb y hy
  induction y using Specialization.rec with
  | h y =>
    obtain ⟨a, haA, hya⟩ := mem_nhdsKer_iff_specializes.mp (mem_preimage.mp hy)
    exact (hb (mem_preimage.mpr haA)).trans (Specialization.toEquiv_le_toEquiv.mpr hya)

/-- An element $m \in \Omega X$ is a greatest lower bound of the upward saturation `nhdsKer A` in
`Specialization X` if and only if it is a greatest lower bound of `A`. -/
theorem isGLB_specialization_nhdsKer_iff {A : Set X} {m : Specialization X} :
    IsGLB (Specialization.ofEquiv ⁻¹' nhdsKer A) m ↔
      IsGLB (Specialization.ofEquiv ⁻¹' A) m := by
  simp only [IsGLB, lowerBounds_specialization_nhdsKer]

/-- A subset $A \subseteq X$ admits a greatest lower bound in `Specialization X` if and only if its
upward saturation `nhdsKer A` admits a greatest lower bound in `Specialization X`. -/
theorem exists_isGLB_specialization_iff_nhdsKer {A : Set X} :
    (∃ m : Specialization X, IsGLB (Specialization.ofEquiv ⁻¹' A) m) ↔
      ∃ m : Specialization X, IsGLB (Specialization.ofEquiv ⁻¹' nhdsKer A) m :=
  exists_congr fun _ ↦ isGLB_specialization_nhdsKer_iff.symm

end Topological

section T0
variable {X : Type*} [TopologicalSpace X] [T0Space X]

/-- In a $T_0$ space $X$, any greatest lower bound of $A$ in `Specialization X` is equal to any
greatest lower bound of its upward saturation `nhdsKer A`. -/
theorem isGLB_eq_of_nhdsKer {A : Set X} {m₁ m₂ : Specialization X}
    (h₁ : IsGLB (Specialization.ofEquiv ⁻¹' A) m₁)
    (h₂ : IsGLB (Specialization.ofEquiv ⁻¹' nhdsKer A) m₂) :
    m₁ = m₂ :=
  h₁.unique (isGLB_specialization_nhdsKer_iff.mp h₂)

/-- In a $T_0$ $Q$-semilattice, the greatest lower bound of
`G ∈ SmythPower.nonemptyCompactSaturateds X` in `Specialization X` is uniquely determined and
equal to `IsQSemilattice.glb G hG`. -/
theorem IsQSemilattice.eq_glb_of_isGLB [IsQSemilattice X] {G : Set X}
    (hG : G ∈ SmythPower.nonemptyCompactSaturateds X) {m : Specialization X}
    (hm : IsGLB (Specialization.ofEquiv ⁻¹' G) m) :
    m = IsQSemilattice.glb G hG :=
  hm.unique (IsQSemilattice.isGLB_glb hG)

/-- In a $T_0$ $Q$-semilattice, every nonempty compact saturated subset admits a unique greatest
lower bound in `Specialization X`. -/
theorem IsQSemilattice.existsUnique_isGLB_of_mem_nonemptyCompactSaturateds [IsQSemilattice X]
    {G : Set X} (hG : G ∈ SmythPower.nonemptyCompactSaturateds X) :
    ∃! m : Specialization X, IsGLB (Specialization.ofEquiv ⁻¹' G) m :=
  ⟨IsQSemilattice.glb G hG, IsQSemilattice.isGLB_glb hG,
    fun _ hm ↦ IsQSemilattice.eq_glb_of_isGLB hG hm⟩

end T0

/-- A topological space $X$ is a $Q$-semilattice if and only if every nonempty compact subset
$H \subseteq X$ (not necessarily saturated) admits a greatest lower bound in `Specialization X`. -/
theorem isQSemilattice_iff_forall_nonempty_isCompact (X : Type*) [TopologicalSpace X] :
    IsQSemilattice X ↔
      ∀ ⦃H : Set X⦄, H.Nonempty → IsCompact H →
        ∃ m : Specialization X, IsGLB (Specialization.ofEquiv ⁻¹' H) m := by
  rw [isQSemilattice_iff]
  constructor
  · intro h H hHne hHcomp
    obtain ⟨m, hm⟩ := h (SmythPower.nhdsKer_mem_nonemptyCompactSaturateds hHne hHcomp)
    exact ⟨m, isGLB_specialization_nhdsKer_iff.mp hm⟩
  · intro h G hG
    obtain ⟨hGne, hGcs⟩ := SmythPower.mem_nonemptyCompactSaturateds_iff.mp hG
    exact h hGne hGcs.isCompact

/-- In a $Q$-semilattice $X$, every pair of elements `x y : Specialization X` admits a greatest
lower bound in `Specialization X`. -/
theorem IsQSemilattice.exists_isGLB_pair {X : Type*} [TopologicalSpace X] [IsQSemilattice X]
    (x y : Specialization X) :
    ∃ m : Specialization X, IsGLB ({x, y} : Set (Specialization X)) m := by
  let H : Set X := {Specialization.ofEquiv x, Specialization.ofEquiv y}
  have hHne : H.Nonempty := insert_nonempty _ _
  have hHcomp : IsCompact H := isCompact_singleton.insert (Specialization.ofEquiv x)
  obtain ⟨m, hm⟩ :=
    (isQSemilattice_iff_forall_nonempty_isCompact X).mp ‹IsQSemilattice X› hHne hHcomp
  have hpre : Specialization.ofEquiv ⁻¹' H = ({x, y} : Set (Specialization X)) := by
    ext z
    simp [H]
  exact ⟨m, hpre ▸ hm⟩

/-- The binary inf-semilattice structure on `Specialization X` induced by `[T0Space X]` and
`[IsQSemilattice X]`, extending the canonical specialization partial order. Defined as an explicit
`def` rather than a global `instance` to avoid lattice diamonds on spaces whose specialization
order already carries a `SemilatticeInf` instance. -/
@[instance_reducible]
noncomputable def IsQSemilattice.semilatticeInf (X : Type*) [TopologicalSpace X] [T0Space X]
    [IsQSemilattice X] : SemilatticeInf (Specialization X) where
  __ := (inferInstance : PartialOrder (Specialization X))
  inf x y := (IsQSemilattice.exists_isGLB_pair x y).choose
  inf_le_left x y := (IsQSemilattice.exists_isGLB_pair x y).choose_spec.1 (Or.inl rfl)
  inf_le_right x y := (IsQSemilattice.exists_isGLB_pair x y).choose_spec.1 (Or.inr rfl)
  le_inf _ x y hx hy := (IsQSemilattice.exists_isGLB_pair x y).choose_spec.2 (by
    rintro _ (rfl | rfl)
    · exact hx
    · exact hy)

/-- The underlying `PartialOrder` of `IsQSemilattice.semilatticeInf X` is definitionally the
canonical specialization partial order on `Specialization X`. -/
theorem IsQSemilattice.toPartialOrder_semilatticeInf (X : Type*) [TopologicalSpace X] [T0Space X]
    [IsQSemilattice X] :
    @SemilatticeInf.toPartialOrder (Specialization X) (IsQSemilattice.semilatticeInf X) =
      Specialization.instPartialOrder :=
  rfl

/-- Binary meet in `IsQSemilattice.semilatticeInf X` computes the greatest lower bound of `{x, y}`
in `Specialization X`. -/
theorem IsQSemilattice.isGLB_semilatticeInf_inf {X : Type*} [TopologicalSpace X] [T0Space X]
    [IsQSemilattice X] (x y : Specialization X) :
    IsGLB ({x, y} : Set (Specialization X))
      (@SemilatticeInf.inf (Specialization X) (IsQSemilattice.semilatticeInf X) x y) :=
  (IsQSemilattice.exists_isGLB_pair x y).choose_spec

end QSemilattice

/-! ### Property Q and directedness of filtered compact-saturated infima -/

section PropertyQ

/-- A topological space $X$ has *property Q* if it is a $Q$-semilattice and, for every filtered
family $\mathcal{K} \subseteq \mathcal{Q}^*(X)$ whose greatest lower bounds admit a least upper
bound $s$ in `Specialization X`, any point $x \in X$ with $x \not\le_X s$ is separated from some
specialization upper bound $u \in X$ of a choice function $\varphi \in \prod_{K \in \mathcal{K}} K$.
-/
class HasPropertyQ (X : Type*) [TopologicalSpace X] : Prop extends IsQSemilattice X where
  /-- Choice-and-upper-bound separation for suprema of filtered families of compact-saturated
  infima. -/
  exists_choice_upperBound_not_le :
    ∀ ⦃𝒦 : Set (Set X)⦄, IsFilteredFamily 𝒦 → 𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X →
      ∀ (m : 𝒦 → Specialization X),
        (∀ K : 𝒦, IsGLB (Specialization.ofEquiv ⁻¹' K.1) (m K)) →
        ∀ ⦃s : Specialization X⦄, IsLUB (Set.range m) s →
          ∀ ⦃x : X⦄, ¬ Specialization.toEquiv x ≤ s →
            ∃ (φ : ∀ K : 𝒦, K.1) (u : X),
              (∀ K : 𝒦, Specialization.toEquiv (φ K).1 ≤ Specialization.toEquiv u) ∧
                ¬ Specialization.toEquiv x ≤ Specialization.toEquiv u

/-- Unfolding equivalence for `TopologicalSpace.HasPropertyQ`. -/
theorem hasPropertyQ_iff (X : Type*) [TopologicalSpace X] :
    HasPropertyQ X ↔
      IsQSemilattice X ∧
        ∀ ⦃𝒦 : Set (Set X)⦄, IsFilteredFamily 𝒦 → 𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X →
          ∀ (m : 𝒦 → Specialization X),
            (∀ K : 𝒦, IsGLB (Specialization.ofEquiv ⁻¹' K.1) (m K)) →
            ∀ ⦃s : Specialization X⦄, IsLUB (Set.range m) s →
              ∀ ⦃x : X⦄, ¬ Specialization.toEquiv x ≤ s →
                ∃ (φ : ∀ K : 𝒦, K.1) (u : X),
                  (∀ K : 𝒦, Specialization.toEquiv (φ K).1 ≤ Specialization.toEquiv u) ∧
                    ¬ Specialization.toEquiv x ≤ Specialization.toEquiv u :=
  ⟨fun h ↦ ⟨h.toIsQSemilattice, h.exists_choice_upperBound_not_le⟩,
    fun ⟨h₁, h₂⟩ ↦ @HasPropertyQ.mk X _ h₁ h₂⟩

/-- **Universe-polymorphic indexed elimination for property Q**: on any $T_0$ space $X$ with
property Q and any index type `D : Type v` (in an arbitrary universe `v`), if
$\{K_d : d \in D\} \subseteq \mathcal{Q}^*(X)$ is a filtered family whose greatest lower bounds
`m d` admit a least upper bound `s` in `Specialization X`, then every $x \in X$ with $x \not\le_X s$
is separated from some specialization upper bound $u \in X$ of a choice function
$\varphi \in \prod_{d \in D} K_d$. -/
theorem HasPropertyQ.exists_choice_upperBound_not_le_indexed.{u, v} {X : Type u}
    [TopologicalSpace X] [T0Space X] [HasPropertyQ X] {D : Type v} (K : D → Set X)
    (hfilt : IsFilteredFamily (Set.range K))
    (hmem : ∀ d : D, K d ∈ SmythPower.nonemptyCompactSaturateds X)
    (m : D → Specialization X) (hm : ∀ d : D, IsGLB (Specialization.ofEquiv ⁻¹' K d) (m d))
    {s : Specialization X} (hs : IsLUB (Set.range m) s)
    {x : X} (hx : ¬ Specialization.toEquiv x ≤ s) :
    ∃ (φ : ∀ d : D, K d) (u : X),
      (∀ d : D, Specialization.toEquiv (φ d).1 ≤ Specialization.toEquiv u) ∧
        ¬ Specialization.toEquiv x ≤ Specialization.toEquiv u := by
  let 𝒦 : Set (Set X) := Set.range K
  have hsub : 𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X := by
    rintro _ ⟨d, rfl⟩
    exact hmem d
  let m' : 𝒦 → Specialization X := fun S ↦ m S.2.choose
  have hm' : ∀ S : 𝒦, IsGLB (Specialization.ofEquiv ⁻¹' S.1) (m' S) := fun S ↦
    S.2.choose_spec ▸ hm S.2.choose
  have hrange : Set.range m' = Set.range m := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨S, rfl⟩
      exact ⟨S.2.choose, rfl⟩
    · rintro _ ⟨d, rfl⟩
      let S : 𝒦 := ⟨K d, ⟨d, rfl⟩⟩
      exact ⟨S, (hm' S).unique (hm d)⟩
  obtain ⟨φ', u, hφ', hxu⟩ :=
    HasPropertyQ.exists_choice_upperBound_not_le hfilt hsub m' hm' (hrange.symm ▸ hs) hx
  exact ⟨fun d ↦ φ' ⟨K d, ⟨d, rfl⟩⟩, u, fun d ↦ hφ' ⟨K d, ⟨d, rfl⟩⟩, hxu⟩

/-- **Universe-polymorphic indexed characterization of property Q**: on any $T_0$ space
`X : Type u`, `HasPropertyQ X` is equivalent to `IsQSemilattice X` together with the indexed
condition over any nonempty index type `D : Type (max u v)` and filtered family
$\{K_d : d \in D\} \subseteq \mathcal{Q}^*(X)$. -/
theorem hasPropertyQ_iff_indexed.{u, v} (X : Type u) [TopologicalSpace X] [T0Space X] :
    HasPropertyQ X ↔
      IsQSemilattice X ∧
        ∀ {D : Type (max u v)} [Nonempty D] (K : D → Set X),
          IsFilteredFamily (Set.range K) →
          (∀ d : D, K d ∈ SmythPower.nonemptyCompactSaturateds X) →
          ∀ (m : D → Specialization X),
            (∀ d : D, IsGLB (Specialization.ofEquiv ⁻¹' K d) (m d)) →
            ∀ ⦃s : Specialization X⦄, IsLUB (Set.range m) s →
              ∀ ⦃x : X⦄, ¬ Specialization.toEquiv x ≤ s →
                ∃ (φ : ∀ d : D, K d) (u : X),
                  (∀ d : D, Specialization.toEquiv (φ d).1 ≤ Specialization.toEquiv u) ∧
                    ¬ Specialization.toEquiv x ≤ Specialization.toEquiv u := by
  refine ⟨fun hQ ↦ ⟨hQ.toIsQSemilattice, fun {D} _ K hfilt hmem m hm s hs x hx ↦
    @HasPropertyQ.exists_choice_upperBound_not_le_indexed.{u, max u v} X _ _ hQ D K hfilt hmem m hm
      s hs x hx⟩, ?_⟩
  rw [hasPropertyQ_iff]
  rintro ⟨hsem, hind⟩
  refine ⟨hsem, fun 𝒦 hfilt hsub m hm s hs x hx ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := hfilt.nonempty
  let _ : Nonempty (ULift.{v, u} 𝒦) := ⟨ULift.up ⟨K₀, hK₀⟩⟩
  let K : ULift.{v, u} 𝒦 → Set X := fun d ↦ d.down.1
  let mD : ULift.{v, u} 𝒦 → Specialization X := fun d ↦ m d.down
  have hrangeK : Set.range K = 𝒦 := by
    ext S
    exact ⟨fun ⟨d, hd⟩ ↦ hd ▸ d.down.2, fun hS ↦ ⟨ULift.up ⟨S, hS⟩, rfl⟩⟩
  have hrangem : Set.range mD = Set.range m := by
    ext a
    exact ⟨fun ⟨d, hd⟩ ↦ ⟨d.down, hd⟩, fun ⟨S, hS⟩ ↦ ⟨ULift.up S, hS⟩⟩
  obtain ⟨φD, u, hφD, hxu⟩ :=
    hind K (hrangeK.symm ▸ hfilt) (fun d ↦ hsub d.down.2) mD (fun d ↦ hm d.down)
      (hrangem.symm ▸ hs) hx
  exact ⟨fun S ↦ φD (ULift.up S), u, fun S ↦ hφD (ULift.up S), hxu⟩

/-- For any filtered family `𝒦` of subsets of a topological space $X$ and any selection `m` of
greatest lower bounds in `Specialization X`, `Set.range m` is nonempty and upward-directed in
`Specialization X`. -/
theorem directedOn_range_of_isFilteredFamily_isGLB {X : Type*} [TopologicalSpace X]
    {𝒦 : Set (Set X)} (h𝒦 : IsFilteredFamily 𝒦) {m : 𝒦 → Specialization X}
    (hm : ∀ K : 𝒦, IsGLB (Specialization.ofEquiv ⁻¹' K.1) (m K)) :
    (Set.range m).Nonempty ∧ DirectedOn (· ≤ ·) (Set.range m) := by
  obtain ⟨K₀, hK₀⟩ := h𝒦.nonempty
  refine ⟨⟨m ⟨K₀, hK₀⟩, ⟨K₀, hK₀⟩, rfl⟩, ?_⟩
  rintro _ ⟨K₁, rfl⟩ _ ⟨K₂, rfl⟩
  obtain ⟨K₃, hK₃, h₃₁, h₃₂⟩ := h𝒦.directedOn K₁.1 K₁.2 K₂.1 K₂.2
  refine ⟨m ⟨K₃, hK₃⟩, ⟨⟨K₃, hK₃⟩, rfl⟩, ?_, ?_⟩
  · exact (hm ⟨K₃, hK₃⟩).2 fun z hz ↦ (hm K₁).1 (h₃₁ hz)
  · exact (hm ⟨K₃, hK₃⟩).2 fun z hz ↦ (hm K₂).1 (h₃₂ hz)

/-- In a $T_0$ $Q$-semilattice $X$, for any filtered family
`𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X`, the set of greatest lower bounds of members of
`𝒦` in `Specialization X` is nonempty and upward-directed. -/
theorem directedOn_setOf_isGLB_of_isFilteredFamily {X : Type*} [TopologicalSpace X] [T0Space X]
    [IsQSemilattice X] {𝒦 : Set (Set X)} (h𝒦 : IsFilteredFamily 𝒦)
    (hsub : 𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X) :
    {a : Specialization X | ∃ K ∈ 𝒦, IsGLB (Specialization.ofEquiv ⁻¹' K) a}.Nonempty ∧
      DirectedOn (· ≤ ·)
        {a : Specialization X | ∃ K ∈ 𝒦, IsGLB (Specialization.ofEquiv ⁻¹' K) a} := by
  let m : 𝒦 → Specialization X := fun K ↦ IsQSemilattice.glb K.1 (hsub K.2)
  have hm : ∀ K : 𝒦, IsGLB (Specialization.ofEquiv ⁻¹' K.1) (m K) :=
    fun K ↦ IsQSemilattice.isGLB_glb (hsub K.2)
  have heq : {a : Specialization X | ∃ K ∈ 𝒦, IsGLB (Specialization.ofEquiv ⁻¹' K) a} =
      Set.range m := by
    ext a
    constructor
    · rintro ⟨K, hK, ha⟩
      exact ⟨⟨K, hK⟩, (IsQSemilattice.eq_glb_of_isGLB (hsub hK) ha).symm⟩
    · rintro ⟨K, rfl⟩
      exact ⟨K.1, K.2, hm K⟩
  rw [heq]
  exact directedOn_range_of_isFilteredFamily_isGLB h𝒦 hm

end PropertyQ

/-! ### Well-filteredness of $T_0$ $d$-spaces with property Q -/

section MainTheorem

/-- **Every $T_0$ $d$-space with property Q is well-filtered**: if $X$ is a $T_0$ $d$-space
satisfying `HasPropertyQ X`, then $X$ is well-filtered. -/
theorem IsDSpace.isWellFilteredSpace_of_hasPropertyQ (X : Type*) [TopologicalSpace X]
    [T0Space X] [IsDSpace X] [HasPropertyQ X] : IsWellFilteredSpace X := by
  rw [isWellFilteredSpace_iff_nonemptyCompactSaturateds]
  intro 𝒦 h𝒦 h𝒦sub U hU hsInter
  by_contra! hnot
  have hUchit : Uᶜ ∈ hitCloseds 𝒦 := by
    rw [mem_hitCloseds_iff]
    refine ⟨hU.isClosed_compl, fun K hK ↦ ?_⟩
    rw [Set.inter_comm]
    exact inter_compl_nonempty_iff.mpr (hnot K hK)
  have hKcomp : ∀ K ∈ 𝒦, IsCompact K :=
    fun K hK ↦ (SmythPower.mem_nonemptyCompactSaturateds_iff.mp (h𝒦sub hK)).2.isCompact
  obtain ⟨A, hAmin, hAUc⟩ := exists_minimalHitCloseds_subset hKcomp hUchit
  have hAhit : A ∈ hitCloseds 𝒦 := mem_hitCloseds_of_mem_minimalHitCloseds hAmin
  have hAcl : IsClosed A := isClosed_of_mem_minimalHitCloseds hAmin
  have hAinter : ∀ K ∈ 𝒦, (K ∩ A).Nonempty := fun K hK ↦ by
    rw [Set.inter_comm]
    exact (mem_hitCloseds_iff.mp hAhit).2 K hK
  let ψ : Set X → Set X := fun K ↦ nhdsKer (K ∩ A)
  let 𝒦' : Set (Set X) := ψ '' 𝒦
  have h𝒦' : IsFilteredFamily 𝒦' :=
    h𝒦.image_of_monotone fun _ _ h ↦ nhdsKer_mono (inter_subset_inter_left A h)
  have h𝒦'sub : 𝒦' ⊆ SmythPower.nonemptyCompactSaturateds X := by
    rintro _ ⟨K, hK, rfl⟩
    exact SmythPower.nhdsKer_mem_nonemptyCompactSaturateds
      (hAinter K hK) ((hKcomp K hK).inter_right hAcl)
  let m : 𝒦' → Specialization X := fun K' ↦ IsQSemilattice.glb K'.1 (h𝒦'sub K'.2)
  have hm : ∀ K' : 𝒦', IsGLB (Specialization.ofEquiv ⁻¹' K'.1) (m K') :=
    fun K' ↦ IsQSemilattice.isGLB_glb (h𝒦'sub K'.2)
  -- Claim 1: every infimum `m K'` lies in `A`, and `Set.range m` is directed in `Specialization X`.
  have hmA : ∀ K' : 𝒦', Specialization.ofEquiv (m K') ∈ A := by
    intro K'
    obtain ⟨K, hK, hK'eq⟩ := K'.2
    obtain ⟨y, hyK, hyA⟩ := hAinter K hK
    have hyK' : Specialization.toEquiv y ∈ Specialization.ofEquiv ⁻¹' K'.1 := by
      change y ∈ K'.1
      rw [← hK'eq]
      exact subset_nhdsKer ⟨hyK, hyA⟩
    have hle : m K' ≤ Specialization.toEquiv y := (hm K').1 hyK'
    have hsp : y ⤳ Specialization.ofEquiv (m K') :=
      Specialization.ofEquiv_specializes_ofEquiv.mpr hle
    exact hAcl.stableUnderSpecialization hsp hyA
  obtain ⟨hm_ne, hm_dir⟩ := directedOn_range_of_isFilteredFamily_isGLB h𝒦' hm
  -- Claim 2: `Set.range m` admits a unique supremum `k` in `Specialization X`, and `k` lies in `A`.
  obtain ⟨hdc, hscott⟩ := isDSpace_iff_isDirectedComplete_and_isOpen_scott.mp ‹IsDSpace X›
  obtain ⟨k, hk, -⟩ :=
    @Order.existsUnique_isLUB_of_directedOn (Specialization X) _ hdc (Set.range m) hm_ne hm_dir
  have hkA : Specialization.ofEquiv k ∈ A := by
    by_contra hknotA
    let tScott : TopologicalSpace (Specialization X) := Topology.scott (Specialization X) Set.univ
    have hIsScott : @Topology.IsScott (Specialization X) Set.univ _ tScott := ⟨rfl⟩
    have hAc_scott : @IsOpen (Specialization X) tScott (Specialization.ofEquiv ⁻¹' Aᶜ) :=
      hscott Aᶜ hAcl.isOpen_compl
    rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (Specialization X) Set.univ _ tScott _ hIsScott, dirSupInaccOn_univ] at hAc_scott
    obtain ⟨_, ⟨K', rfl⟩, hK'notA⟩ := hAc_scott.2 hm_ne hm_dir hk hknotA
    exact hK'notA (hmA K')
  -- Claim 3: `k` belongs to `nhdsKer (K ∩ A)` for every `K ∈ 𝒦`.
  have hk_mem : ∀ K ∈ 𝒦, Specialization.ofEquiv k ∈ nhdsKer (K ∩ A) := by
    intro K₀ hK₀
    by_contra hk_not
    obtain ⟨g, hgK₀, hgA⟩ := hAinter K₀ hK₀
    have hg_not_le : ¬ Specialization.toEquiv g ≤ k := by
      intro hgk
      have hkg : Specialization.ofEquiv k ⤳ g :=
        Specialization.ofEquiv_specializes_ofEquiv.mpr hgk
      exact hk_not (mem_nhdsKer_iff_specializes.mpr ⟨g, ⟨hgK₀, hgA⟩, hkg⟩)
    obtain ⟨φ, u, hφ, hgu⟩ :=
      HasPropertyQ.exists_choice_upperBound_not_le h𝒦' h𝒦'sub m hm hk hg_not_le
    have hhit_u : A ∩ closure ({u} : Set X) ∈ hitCloseds 𝒦 := by
      rw [mem_hitCloseds_iff]
      refine ⟨hAcl.inter isClosed_closure, fun K hK ↦ ?_⟩
      let K' : 𝒦' := ⟨ψ K, ⟨K, hK, rfl⟩⟩
      obtain ⟨z, ⟨hzK, hzA⟩, hφz⟩ := mem_nhdsKer_iff_specializes.mp (φ K').2
      have huφ : u ⤳ (φ K').1 := Specialization.toEquiv_le_toEquiv.mp (hφ K')
      have huz : z ∈ closure ({u} : Set X) :=
        specializes_iff_mem_closure.mp (huφ.trans hφz)
      exact ⟨z, ⟨hzA, huz⟩, hzK⟩
    have hAsub_u : A ⊆ A ∩ closure ({u} : Set X) :=
      (mem_minimalHitCloseds_iff.mp hAmin).2 hhit_u inter_subset_left
    have hgu_cl : g ∈ closure ({u} : Set X) := (hAsub_u hgA).2
    exact hgu (Specialization.toEquiv_le_toEquiv.mpr (specializes_iff_mem_closure.mpr hgu_cl))
  -- Contradiction: `k` lies in `⋂₀ 𝒦 ⊆ U`, contradicting `k ∈ A ⊆ Uᶜ`.
  have hk_sInter : Specialization.ofEquiv k ∈ ⋂₀ 𝒦 := by
    intro K hK
    have hsat : StableUnderGeneralization K :=
      (SmythPower.mem_nonemptyCompactSaturateds_iff.mp (h𝒦sub hK)).2.stableUnderGeneralization
    obtain ⟨a, ⟨haK, _⟩, hka⟩ := mem_nhdsKer_iff_specializes.mp (hk_mem K hK)
    exact hsat hka haK
  exact hAUc hkA (hsInter hk_sInter)

end MainTheorem

/-! ### Property Q and well-filteredness of the Smyth power space -/

section SmythPower

/-- For any topological space $X$, the Smyth power space `SmythPower X` is a
$Q$-semilattice, with greatest lower bounds in the Smyth order computed by set-theoretic unions. -/
instance instIsQSemilatticeSmythPower (X : Type*) [TopologicalSpace X] :
    IsQSemilattice (SmythPower X) where
  exists_isGLB_of_mem_nonemptyCompactSaturateds _ h𝒜 :=
    ⟨_, SmythPower.isGLB_biUnion_carrier h𝒜⟩

/-- For any topological space $X$, the Smyth power space `SmythPower X` has property Q. -/
instance instHasPropertyQSmythPower (X : Type*) [TopologicalSpace X] :
    HasPropertyQ (SmythPower X) where
  exists_choice_upperBound_not_le 𝒦 _ h𝒦sub m hm s hs K hK := by
    let L : SmythPower X := Specialization.ofEquiv s
    let M : 𝒦 → SmythPower X := fun 𝒜 ↦ Specialization.ofEquiv (m 𝒜)
    have hM_carrier : ∀ 𝒜 : 𝒦, (M 𝒜).carrier = ⋃ P ∈ 𝒜.1, P.carrier := fun 𝒜 ↦ by
      have hglb := SmythPower.isGLB_biUnion_carrier (h𝒦sub 𝒜.2)
      have heq : m 𝒜 = Specialization.toEquiv
          ⟨⋃ P ∈ 𝒜.1, P.carrier,
            SmythPower.biUnion_carrier_mem_nonemptyCompactSaturateds (h𝒦sub 𝒜.2)⟩ :=
        (hm 𝒜).unique hglb
      exact congr_arg UpperVietorisSpace.carrier (congr_arg Specialization.ofEquiv heq)
    have hs' : IsLUB (Set.range (fun 𝒜 : 𝒦 ↦ Specialization.toEquiv (M 𝒜)))
        (Specialization.toEquiv L) := by
      simpa [M, L] using hs
    have hL_carrier : L.carrier = ⋂ 𝒜 : 𝒦, (M 𝒜).carrier :=
      SmythPower.carrier_eq_iInter_of_isLUB_range M hs'
    have hnot_sub : ¬ L.carrier ⊆ K.carrier := by
      intro hsub
      apply hK
      change Specialization.toEquiv K ≤ Specialization.toEquiv L
      exact SmythPower.specialization_le_iff_subset.mpr hsub
    obtain ⟨q, hqL, hqnotK⟩ := not_subset.mp hnot_sub
    have hq_all : ∀ 𝒜 : 𝒦, ∃ P : 𝒜.1, q ∈ P.1.carrier := fun 𝒜 ↦ by
      have hqM : q ∈ (M 𝒜).carrier := mem_iInter.mp (hL_carrier ▸ hqL) 𝒜
      rw [hM_carrier 𝒜] at hqM
      obtain ⟨P, hP, hqP⟩ := mem_iUnion₂.mp hqM
      exact ⟨⟨P, hP⟩, hqP⟩
    choose φ hφ using hq_all
    refine ⟨φ, SmythPower.principalUpper q, fun 𝒜 ↦ ?_, ?_⟩
    · rw [SmythPower.specialization_le_iff_subset, SmythPower.carrier_principalUpper]
      intro y hy
      exact SmythPower.stableUnderGeneralization_carrier (φ 𝒜).1
        (mem_nhdsKer_singleton.mp hy) (hφ 𝒜)
    · rw [SmythPower.specialization_le_iff_subset, SmythPower.carrier_principalUpper]
      intro hsub
      exact hqnotK (hsub (subset_nhdsKer (mem_singleton q)))

/-- For any topological space $X$ (and in particular any $T_0$ space), its Smyth power space
`SmythPower X` has property Q. -/
theorem hasPropertyQ_smythPower (X : Type*) [TopologicalSpace X] :
    HasPropertyQ (SmythPower X) :=
  inferInstance

/-- **Well-filteredness of the Smyth power space (solution to Heckmann's problem)**: a topological
space $X$ is well-filtered if and only if its Smyth power space `SmythPower X` is
well-filtered. -/
theorem isWellFilteredSpace_iff_smythPower (X : Type*) [TopologicalSpace X] :
    IsWellFilteredSpace X ↔ IsWellFilteredSpace (SmythPower X) := by
  constructor
  · intro hWF
    have _ : IsDSpace (SmythPower X) :=
      isWellFilteredSpace_iff_isDSpace_smythPower.mp hWF
    exact IsDSpace.isWellFilteredSpace_of_hasPropertyQ (SmythPower X)
  · intro hWF
    have hD : IsDSpace (SmythPower X) :=
      @IsDSpace.of_isWellFilteredSpace (SmythPower X) _ hWF
    exact isWellFilteredSpace_iff_isDSpace_smythPower.mpr hD

/-- Whenever $X$ is well-filtered, its Smyth power space `SmythPower X` is well-filtered. -/
instance instIsWellFilteredSpaceSmythPower (X : Type*) [TopologicalSpace X]
    [IsWellFilteredSpace X] : IsWellFilteredSpace (SmythPower X) :=
  (isWellFilteredSpace_iff_smythPower X).mp ‹IsWellFilteredSpace X›

end SmythPower

/-! ### Intended-domain non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- `SmythPower CocountableSetNat` is infinite, witnessed by the principal upper sets of
singletons `{n} ⊆ ℕ`. -/
theorem infinite_smythPower_cocountableSetNat :
    Infinite (SmythPower CocountableSetNat) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ SmythPower.principalUpper (CocountableSetNat.mk {n})) fun m n h ↦ ?_
  have hinj : Function.Injective (SmythPower.principalUpper (X := CocountableSetNat)) :=
    SmythPower.injective_principalUpper_iff.mpr inferInstance
  have hval : ({m} : Set ℕ) = {n} := by
    simpa [CocountableSetNat.val_mk] using congr_arg CocountableSetNat.val (hinj h)
  exact singleton_eq_singleton_iff.mp hval

/-- `SmythPower CocountableSetNat` is nontrivial. -/
theorem nontrivial_smythPower_cocountableSetNat :
    Nontrivial (SmythPower CocountableSetNat) :=
  @Infinite.instNontrivial _ infinite_smythPower_cocountableSetNat

/-- `SmythPower CocountableSetNat` is not a $T_1$ space, because strict subset inclusion
between nonempty compact saturated subsets induces non-symmetric specialization in the Smyth order.
-/
theorem not_t1Space_smythPower_cocountableSetNat :
    ¬ T1Space (SmythPower CocountableSetNat) := by
  intro hT1
  let x₀ : CocountableSetNat := CocountableSetNat.mk ∅
  let x₁ : CocountableSetNat := CocountableSetNat.mk Set.univ
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have hval : (∅ : Set ℕ) = Set.univ := by
      simpa [x₀, x₁, CocountableSetNat.val_mk] using congr_arg CocountableSetNat.val h
    exact empty_ne_univ hval
  let K₁ : SmythPower CocountableSetNat := SmythPower.principalUpper x₀
  let K₂ : SmythPower CocountableSetNat :=
    ⟨nhdsKer {x₀} ∪ nhdsKer {x₁},
      SmythPower.union_mem_nonemptyCompactSaturateds
        (SmythPower.nhdsKer_singleton_mem_nonemptyCompactSaturateds x₀)
        (SmythPower.nhdsKer_singleton_mem_nonemptyCompactSaturateds x₁)⟩
  have hsp : K₁ ⤳ K₂ := by
    rw [SmythPower.specializes_iff_subset, SmythPower.carrier_principalUpper]
    exact subset_union_left
  have hKeq : K₁ = K₂ := hsp.eq
  have hx₁mem : x₁ ∈ K₁.carrier := by
    rw [hKeq]
    exact subset_union_right (subset_nhdsKer (mem_singleton x₁))
  rw [SmythPower.carrier_principalUpper, mem_nhdsKer_singleton] at hx₁mem
  exact hx₀₁ hx₁mem.eq.symm

/-- `SmythPower CocountableSetNat` is well-filtered, since `CocountableSetNat` is
well-filtered. -/
theorem isWellFilteredSpace_smythPower_cocountableSetNat :
    IsWellFilteredSpace (SmythPower CocountableSetNat) :=
  (isWellFilteredSpace_iff_smythPower CocountableSetNat).mp
    isWellFilteredSpace_cocountableSetNat

/-- **Intended-domain non-vacuity witness**: `SmythPower CocountableSetNat` is simultaneously
infinite, $T_0$, non-$T_1$, non-sober (`¬ QuasiSober`), a $d$-space, and a space with property Q,
hence well-filtered by `IsDSpace.isWellFilteredSpace_of_hasPropertyQ`. -/
theorem smythPower_cocountableSetNat_propertyQ_witness :
    Infinite (SmythPower CocountableSetNat) ∧
      T0Space (SmythPower CocountableSetNat) ∧
      ¬ T1Space (SmythPower CocountableSetNat) ∧
      ¬ QuasiSober (SmythPower CocountableSetNat) ∧
      IsDSpace (SmythPower CocountableSetNat) ∧
      HasPropertyQ (SmythPower CocountableSetNat) ∧
      IsWellFilteredSpace (SmythPower CocountableSetNat) :=
  ⟨infinite_smythPower_cocountableSetNat,
    inferInstance,
    not_t1Space_smythPower_cocountableSetNat,
    not_quasiSober_smythPower_cocountableSetNat,
    isDSpace_smythPower_cocountableSetNat,
    inferInstance,
    isWellFilteredSpace_smythPower_cocountableSetNat⟩

/-- `CofiniteTopology ℕ` is not a $Q$-semilattice: as a $T_1$ space its specialization order is
discrete, so a two-point compact subset has no lower bound. -/
theorem not_isQSemilattice_cofinite_nat : ¬ IsQSemilattice (CofiniteTopology ℕ) := by
  intro hQ
  obtain ⟨m, hm⟩ := @IsQSemilattice.exists_isGLB_pair (CofiniteTopology ℕ) _ hQ
    (Specialization.toEquiv (CofiniteTopology.of 0))
    (Specialization.toEquiv (CofiniteTopology.of 1))
  have hm0 : CofiniteTopology.of 0 = Specialization.ofEquiv m :=
    (Specialization.ofEquiv_specializes_ofEquiv.mpr (hm.1 (Or.inl rfl))).eq
  have hm1 : CofiniteTopology.of 1 = Specialization.ofEquiv m :=
    (Specialization.ofEquiv_specializes_ofEquiv.mpr (hm.1 (Or.inr rfl))).eq
  exact zero_ne_one (CofiniteTopology.of.injective (hm0.trans hm1.symm))

/-- **Sharpness of `[HasPropertyQ X]`**: `CofiniteTopology ℕ` is a $T_0$ $d$-space that fails to
have property Q (and is not well-filtered). -/
theorem not_hasPropertyQ_cofinite_nat : ¬ HasPropertyQ (CofiniteTopology ℕ) := fun hQ ↦
  not_isWellFilteredSpace_cofinite_nat
    (@IsDSpace.isWellFilteredSpace_of_hasPropertyQ (CofiniteTopology ℕ) _ inferInstance
      isDSpace_cofinite_nat hQ)

/-- `SmythPower (CofiniteTopology ℕ)` is not well-filtered, because `CofiniteTopology ℕ` is not
well-filtered. -/
theorem not_isWellFilteredSpace_smythPower_cofinite_nat :
    ¬ IsWellFilteredSpace (SmythPower (CofiniteTopology ℕ)) :=
  mt (isWellFilteredSpace_iff_smythPower (CofiniteTopology ℕ)).mpr
    not_isWellFilteredSpace_cofinite_nat

/-- **Sharpness of `[IsDSpace X]`**: `SmythPower (CofiniteTopology ℕ)` is a nontrivial $T_0$
space satisfying `HasPropertyQ`, yet is neither a $d$-space nor well-filtered. -/
theorem smythPower_cofinite_nat_sharpness_witness :
    Nontrivial (SmythPower (CofiniteTopology ℕ)) ∧
      T0Space (SmythPower (CofiniteTopology ℕ)) ∧
      HasPropertyQ (SmythPower (CofiniteTopology ℕ)) ∧
      ¬ IsDSpace (SmythPower (CofiniteTopology ℕ)) ∧
      ¬ IsWellFilteredSpace (SmythPower (CofiniteTopology ℕ)) := by
  have hnontriv : Nontrivial (SmythPower (CofiniteTopology ℕ)) := by
    refine ⟨⟨SmythPower.principalUpper (CofiniteTopology.of 0),
      SmythPower.principalUpper (CofiniteTopology.of 1), fun h ↦ ?_⟩⟩
    have hinj :
        Function.Injective (SmythPower.principalUpper (X := CofiniteTopology ℕ)) :=
      SmythPower.injective_principalUpper_iff.mpr inferInstance
    exact zero_ne_one (CofiniteTopology.of.injective (hinj h))
  exact ⟨hnontriv, inferInstance, inferInstance,
    not_isDSpace_smythPower_cofinite_nat,
    not_isWellFilteredSpace_smythPower_cofinite_nat⟩

end Witnesses

end Papers.arxiv_2606_18796
