module
/- Source paper attribution (adapted work):
   Authors: Xiaoquan Xu, Wei Ji.
   Title: "Products of co-sober spaces need not be co-sober", arXiv:2610.14434v1,
   https://arxiv.org/abs/2610.14434v1.
   Copyright (c) 2026 Xiaoquan Xu, Wei Ji; retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per
   Section 5 of CC BY 4.0).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import PaperLib.Topology.DomainTopology.CoSober

/-!
# Co-Finite Modification of $T_1$ Topologies and the Product Non-Co-Sobriety Criterion

Given a $T_1$ topological space $(X, \tau)$ and a subset $A \subseteq X$, this module constructs
the co-finite modification topology
$$\tau_A = \tau_{\mathrm{cof}} \cup \{U \in \tau : U \cap A = \varnothing\},$$
along with a dedicated type synonym `TopologicalSpace.CofiniteMod A`, and establishes its
compactness, subspace, $k$-irreducibility, co-sobriety, Fréchet–Urysohn, and anti-Hausdorff
properties together with the general criterion producing two compact $T_1$ co-sober spaces whose
binary product fails to be co-sober.

## Main declarations

- `TopologicalSpace.cofiniteMod`, `TopologicalSpace.CofiniteMod`: the co-finite modification
  topology $\tau_A$ on a $T_1$ space $X$ relative to $A \subseteq X$, and the type synonym
  `CofiniteMod A` carrying $\tau_A$ as its canonical `TopologicalSpace` instance.
- `TopologicalSpace.le_cofiniteMod`, `TopologicalSpace.t1Space_cofiniteMod`,
  `TopologicalSpace.compactSpace_cofiniteMod`,
  `TopologicalSpace.isCompact_cofiniteMod_of_inter_nonempty`,
  `TopologicalSpace.induced_compl_cofiniteMod_eq`, `TopologicalSpace.isCompact_cofiniteMod_iff`:
  coarseness $\tau_A \subseteq \tau$, the $T_1$ property, compactness when $A \neq \varnothing$,
  agreement with $\tau$ on $X \setminus A$ when $A$ is closed, and characterization of
  $\tau_A$-compact subsets.
- `TopologicalSpace.isKIrreducible_cofiniteMod_iff`,
  `TopologicalSpace.kIrreducibles_cofiniteMod_eq`, `TopologicalSpace.coSoberSpace_cofiniteMod_iff`:
  classification of $\mathrm{K\text{-}Irr}(X, \tau_A)$ and the co-sobriety criterion for
  $(X, \tau_A)$.
- `TopologicalSpace.frechetUrysohnSpace_cofiniteMod`,
  `TopologicalSpace.antiHausdorffSpace_cofiniteMod`: preservation of `FrechetUrysohnSpace` (for $A$
  closed) and `AntiHausdorffSpace` under $\tau \mapsto \tau_A$.
- `TopologicalSpace.cofiniteMod_inf_cofiniteMod_eq`, `TopologicalSpace.CofiniteMod.prodDiag`,
  `TopologicalSpace.isKIrreducible_and_ne_nhdsKer_diagonal_cofiniteMod`,
  `TopologicalSpace.coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod`,
  `TopologicalSpace.coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod_explicit`: recovery of
  $\tau = \tau_A \vee \tau_B$ for disjoint closed sets $A, B$, the $k$-irreducible non-singleton
  diagonal witness, and the binary product non-co-sobriety criterion.

## Source correspondence

Cites `Products_of_co-sober_spaces_need_not_be_co-sober.tex`:

- `\label{sec:modification}` (Equation (3.1)): `cofiniteMod`, `isOpen_cofiniteMod_def`,
  `isOpen_cofiniteMod_iff`, `isOpen_cofiniteMod_iff'`, `CofiniteMod`, `CofiniteMod.toEquiv`,
  `CofiniteMod.ofEquiv`, `instTopologicalSpaceCofiniteMod`, `CofiniteMod.homeomorph`.
- `\label{lem:basic}`: `le_cofiniteMod`, `cofiniteMod_le_cofinite`, `t1Space_cofiniteMod`,
  `instT1SpaceCofiniteMod`, `isCompact_cofiniteMod_of_inter_nonempty`,
  `CofiniteMod.isCompact_of_inter_nonempty`, `compactSpace_cofiniteMod`,
  `CofiniteMod.compactSpace`, `instCompactSpaceCofiniteMod`, `induced_compl_cofiniteMod_eq`,
  `induced_subtype_cofiniteMod_eq_of_inter_eq_empty`, `isCompact_cofiniteMod_iff`,
  `CofiniteMod.isCompact_iff`.
- `\label{thm:classification}` (Equation (3.2)): `isKIrreducible_cofiniteMod_iff`,
  `kIrreducibles_cofiniteMod_eq`, `CofiniteMod.kIrreducibles_eq`, `coSoberSpace_cofiniteMod_iff`,
  `CofiniteMod.coSoberSpace_iff`.
- `\label{lem:preservation}`: `frechetUrysohnSpace_cofiniteMod`,
  `CofiniteMod.frechetUrysohnSpace`, `antiHausdorffSpace_cofiniteMod`,
  `instAntiHausdorffSpaceCofiniteMod`.
- `\label{thm:criterion}` (Section `\label{sec:criterion}`, Equation (4.1)):
  `cofiniteMod_inf_cofiniteMod_eq`, `CofiniteMod.prodDiag`,
  `CofiniteMod.isEmbedding_prodDiag`, `isKIrreducible_and_ne_nhdsKer_diagonal_cofiniteMod`,
  `coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod`,
  `coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod_explicit`.
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace

namespace Papers.«arxiv_2610_14434»

namespace TopologicalSpace

/-! ### 1. Co-Finite Modification Topology $\tau_A$ and Type Synonym `CofiniteMod` -/

section Definition

variable {X : Type*}

private lemma isOpen_of_isOpen_cofinite [TopologicalSpace X] [T1Space X] {U : Set X}
    (hU : IsOpen[TopologicalSpace.cofinite] U) : IsOpen U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact isOpen_empty
  · exact compl_compl U ▸ (hU hne).isClosed.isOpen_compl

/-- Given a $T_1$ space `(X, τ)` and a subset `A : Set X`, `TopologicalSpace.cofiniteMod A` is the
co-finite modification topology $\tau_A = \tau_{\mathrm{cof}} \cup \{U \in \tau : U \cap A =
\varnothing\}$, in which a subset $U \subseteq X$ is open if and only if either $U$ is open in the
co-finite topology or $U$ is open in `X` and disjoint from `A`. -/
@[instance_reducible]
def cofiniteMod [TopologicalSpace X] [T1Space X] (A : Set X) : TopologicalSpace X where
  IsOpen U := IsOpen[TopologicalSpace.cofinite] U ∨ (IsOpen U ∧ U ∩ A = ∅)
  isOpen_univ := Or.inl (@isOpen_univ X TopologicalSpace.cofinite)
  isOpen_inter U₁ U₂ h₁ h₂ := by
    rcases h₁ with hc₁ | ⟨ho₁, hd₁⟩
    · rcases h₂ with hc₂ | ⟨ho₂, hd₂⟩
      · exact Or.inl (@IsOpen.inter X TopologicalSpace.cofinite U₁ U₂ hc₁ hc₂)
      · refine Or.inr ⟨(isOpen_of_isOpen_cofinite hc₁).inter ho₂, subset_empty_iff.mp ?_⟩
        exact (inter_subset_inter_left A inter_subset_right).trans hd₂.subset
    · have ho₂ : IsOpen U₂ := h₂.elim isOpen_of_isOpen_cofinite And.left
      refine Or.inr ⟨ho₁.inter ho₂, subset_empty_iff.mp ?_⟩
      exact (inter_subset_inter_left A inter_subset_left).trans hd₁.subset
  isOpen_sUnion S hS := by
    by_cases hex : ∃ U ∈ S, U.Nonempty ∧ IsOpen[TopologicalSpace.cofinite] U
    · obtain ⟨U, hUS, hUne, hUcof⟩ := hex
      refine Or.inl fun _ ↦ (hUcof hUne).subset ?_
      exact compl_subset_compl.mpr (subset_sUnion_of_mem hUS)
    · have hall : ∀ U ∈ S, IsOpen U ∧ U ∩ A = ∅ := by
        intro U hUS
        rcases U.eq_empty_or_nonempty with rfl | hUne
        · exact ⟨isOpen_empty, empty_inter A⟩
        · rcases hS U hUS with hUcof | hUdisj
          · exact False.elim (hex ⟨U, hUS, hUne, hUcof⟩)
          · exact hUdisj
      refine Or.inr ⟨isOpen_sUnion fun U hUS ↦ (hall U hUS).1, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_sUnion, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨U, hUS, hxU⟩ hxA
      have hmem : x ∈ (∅ : Set X) := (hall U hUS).2 ▸ ⟨hxU, hxA⟩
      exact hmem

/-- Explicit openness formula for `TopologicalSpace.cofiniteMod`. -/
theorem isOpen_cofiniteMod_def [TopologicalSpace X] [T1Space X] (A : Set X) (U : Set X) :
    IsOpen[cofiniteMod A] U =
      (IsOpen[TopologicalSpace.cofinite] U ∨ (IsOpen U ∧ U ∩ A = ∅)) :=
  rfl

/-- Openness characterization for `TopologicalSpace.cofiniteMod`. -/
@[simp]
theorem isOpen_cofiniteMod_iff [TopologicalSpace X] [T1Space X] {A U : Set X} :
    IsOpen[cofiniteMod A] U ↔
      IsOpen[TopologicalSpace.cofinite] U ∨ (IsOpen U ∧ U ∩ A = ∅) :=
  Iff.rfl

/-- Expanded openness characterization for `TopologicalSpace.cofiniteMod` in terms of `U = ∅`,
finite complement `Uᶜ.Finite`, or openness disjoint from `A`. -/
theorem isOpen_cofiniteMod_iff' [TopologicalSpace X] [T1Space X] {A U : Set X} :
    IsOpen[cofiniteMod A] U ↔ U = ∅ ∨ Uᶜ.Finite ∨ (IsOpen U ∧ Disjoint U A) := by
  have hcof : IsOpen[TopologicalSpace.cofinite] U ↔ U = ∅ ∨ Uᶜ.Finite := by
    change (U.Nonempty → Uᶜ.Finite) ↔ U = ∅ ∨ Uᶜ.Finite
    rw [nonempty_iff_ne_empty, or_iff_not_imp_left]
  rw [isOpen_cofiniteMod_iff, hcof, disjoint_iff_inter_eq_empty, or_assoc]

/-- Closedness characterization for `TopologicalSpace.cofiniteMod`: a subset $F \subseteq X$ is
closed in $\tau_A$ if and only if $F = \mathrm{univ}$, $F$ is finite, or $F$ is closed in $X$ with
$A \subseteq F$. -/
theorem isClosed_cofiniteMod_iff [TopologicalSpace X] [T1Space X] {A F : Set X} :
    IsClosed[cofiniteMod A] F ↔ F = univ ∨ F.Finite ∨ (IsClosed F ∧ A ⊆ F) := by
  rw [← @isOpen_compl_iff X F (cofiniteMod A), isOpen_cofiniteMod_iff', compl_empty_iff,
    compl_compl, isOpen_compl_iff, disjoint_compl_left_iff_subset]

/-- Type synonym for `X` equipped with the co-finite modification topology
`TopologicalSpace.cofiniteMod A` relative to `A : Set X`. -/
@[ext]
structure CofiniteMod {X : Type*} (A : Set X) where
  /-- Wraps a point of `X` as a point of `CofiniteMod A`. -/
  ofVal ::
  /-- Extracts the underlying point of `X` from `CofiniteMod A`. -/
  val : X

namespace CofiniteMod

/-- Canonical bijection from `X` to `CofiniteMod A`. -/
def toEquiv (A : Set X) : X ≃ CofiniteMod A where
  toFun := ofVal
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bijection from `CofiniteMod A` to `X`. -/
def ofEquiv (A : Set X) : CofiniteMod A ≃ X := (toEquiv A).symm

@[simp, grind =]
theorem toEquiv_symm (A : Set X) : (toEquiv A).symm = ofEquiv A := rfl

@[simp, grind =]
theorem ofEquiv_symm (A : Set X) : (ofEquiv A).symm = toEquiv A := rfl

@[simp, grind =]
theorem val_toEquiv (A : Set X) (x : X) : (toEquiv A x).val = x := rfl

@[simp, grind =]
theorem toEquiv_val (A : Set X) (x : CofiniteMod A) : toEquiv A x.val = x := rfl

@[simp, grind =]
theorem ofEquiv_apply (A : Set X) (x : CofiniteMod A) : ofEquiv A x = x.val := rfl

@[simp, grind =]
theorem ofEquiv_toEquiv (A : Set X) (x : X) : ofEquiv A (toEquiv A x) = x := rfl

@[simp, grind =]
theorem toEquiv_ofEquiv (A : Set X) (x : CofiniteMod A) : toEquiv A (ofEquiv A x) = x := rfl

@[simp]
theorem val_inj {A : Set X} {x y : CofiniteMod A} : x.val = y.val ↔ x = y :=
  (ofEquiv A).injective.eq_iff

@[simp]
theorem image_toEquiv (A : Set X) (s : Set X) : toEquiv A '' s = ofEquiv A ⁻¹' s :=
  (toEquiv A).image_eq_preimage_symm s

@[simp]
theorem image_ofEquiv (A : Set X) (s : Set (CofiniteMod A)) : ofEquiv A '' s = toEquiv A ⁻¹' s :=
  (ofEquiv A).image_eq_preimage_symm s

/-- `CofiniteMod A` inherits `Nonempty` from `X`. -/
instance instNonempty [Nonempty X] (A : Set X) : Nonempty (CofiniteMod A) :=
  (toEquiv A).symm.nonempty

/-- `CofiniteMod A` inherits `Subsingleton` from `X`. -/
instance instSubsingleton [Subsingleton X] (A : Set X) : Subsingleton (CofiniteMod A) :=
  (ofEquiv A).injective.subsingleton

/-- `CofiniteMod A` inherits `Nontrivial` from `X`. -/
instance instNontrivial [Nontrivial X] (A : Set X) : Nontrivial (CofiniteMod A) :=
  (toEquiv A).symm.nontrivial

/-- `CofiniteMod A` inherits `Finite` from `X`. -/
instance instFinite [Finite X] (A : Set X) : Finite (CofiniteMod A) :=
  Finite.of_equiv X (toEquiv A)

/-- `CofiniteMod A` inherits `Infinite` from `X`. -/
instance instInfinite [Infinite X] (A : Set X) : Infinite (CofiniteMod A) :=
  Infinite.of_injective (toEquiv A) (toEquiv A).injective

/-- `CofiniteMod A` inherits `Countable` from `X`. -/
instance instCountable [Countable X] (A : Set X) : Countable (CofiniteMod A) :=
  (ofEquiv A).injective.countable

/-- Canonical co-finite modification topology on `CofiniteMod A`. -/
instance instTopologicalSpaceCofiniteMod [TopologicalSpace X] [T1Space X]
    (A : Set X) : TopologicalSpace (CofiniteMod A) :=
  TopologicalSpace.coinduced (toEquiv A) (cofiniteMod A)

/-- Openness in `CofiniteMod A` reduces to openness of the preimage under `toEquiv A` in
`cofiniteMod A`. -/
theorem isOpen_iff [TopologicalSpace X] [T1Space X] {A : Set X} {U : Set (CofiniteMod A)} :
    IsOpen U ↔ IsOpen[cofiniteMod A] (toEquiv A ⁻¹' U) :=
  Iff.rfl

/-- Closedness in `CofiniteMod A` reduces to closedness of the preimage under `toEquiv A` in
`cofiniteMod A`. -/
theorem isClosed_iff [TopologicalSpace X] [T1Space X] {A : Set X} {F : Set (CofiniteMod A)} :
    IsClosed F ↔ IsClosed[cofiniteMod A] (toEquiv A ⁻¹' F) := by
  rw [← isOpen_compl_iff, isOpen_iff, preimage_compl]
  exact @isOpen_compl_iff X (toEquiv A ⁻¹' F) (cofiniteMod A)

/-- Tautological homeomorphism from `(X, cofiniteMod A)` onto `CofiniteMod A`. -/
def homeomorph [TopologicalSpace X] [T1Space X] (A : Set X) :
    @Homeomorph X (CofiniteMod A) (cofiniteMod A) inferInstance :=
  @Homeomorph.mk X (CofiniteMod A) (cofiniteMod A) inferInstance (toEquiv A)
    (@Continuous.mk X (CofiniteMod A) (cofiniteMod A) inferInstance (toEquiv A) fun _ h ↦ h)
    (@Continuous.mk (CofiniteMod A) X inferInstance (cofiniteMod A) (ofEquiv A) fun _ h ↦ h)

@[simp]
theorem homeomorph_apply [TopologicalSpace X] [T1Space X] (A : Set X) (x : X) :
    homeomorph A x = toEquiv A x :=
  rfl

@[simp]
theorem homeomorph_symm_apply [TopologicalSpace X] [T1Space X] (A : Set X) (x : CofiniteMod A) :
    (@Homeomorph.symm X (CofiniteMod A) (cofiniteMod A) inferInstance (homeomorph A)) x =
      ofEquiv A x :=
  rfl

end CofiniteMod

end Definition

/-! ### 2. Basic Properties: Coarseness, $T_1$, Compactness, and Complement Subspace -/

section BasicProperties

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- Every set open in `cofiniteMod A` is open in the original $T_1$ topology on `X`
($\tau_A \subseteq \tau$). -/
theorem isOpen_of_isOpen_cofiniteMod {A U : Set X} (hU : IsOpen[cofiniteMod A] U) : IsOpen U :=
  hU.elim isOpen_of_isOpen_cofinite And.left

/-- In Mathlib's refinement order on `TopologicalSpace X` (`t₁ ≤ t₂` means every `t₂`-open set is
`t₁`-open), the original $T_1$ topology on `X` is finer than `cofiniteMod A`
($\tau_A \subseteq \tau$). -/
theorem le_cofiniteMod (A : Set X) : ‹TopologicalSpace X› ≤ cofiniteMod A :=
  fun _ hU ↦ isOpen_of_isOpen_cofiniteMod hU

/-- Every co-finite open set is open in `cofiniteMod A` ($\tau_{\mathrm{cof}} \subseteq \tau_A$). -/
theorem cofiniteMod_le_cofinite (A : Set X) : cofiniteMod A ≤ TopologicalSpace.cofinite :=
  fun _ hU ↦ Or.inl hU

/-- The identity equivalence `CofiniteMod.toEquiv A : X → CofiniteMod A` is continuous from the
original $T_1$ topology on `X` to `CofiniteMod A`. -/
theorem CofiniteMod.continuous_toEquiv (A : Set X) : Continuous (CofiniteMod.toEquiv A) :=
  ⟨fun _ hU ↦ isOpen_of_isOpen_cofiniteMod (CofiniteMod.isOpen_iff.mp hU)⟩

/-- For any $T_1$ space `X` and `A : Set X`, `CofiniteMod A` is a $T_1$ space. -/
instance instT1SpaceCofiniteMod (A : Set X) : T1Space (CofiniteMod A) where
  t1 x := by
    rw [CofiniteMod.isClosed_iff, isClosed_cofiniteMod_iff]
    refine Or.inr (Or.inl ?_)
    have hpre : CofiniteMod.toEquiv A ⁻¹' ({x} : Set (CofiniteMod A)) = {x.val} := by
      ext y
      simp [← CofiniteMod.val_inj]
    rw [hpre]
    exact finite_singleton x.val

/-- For any $T_1$ space `X` and `A : Set X`, `(X, cofiniteMod A)` is a $T_1$ space. -/
theorem t1Space_cofiniteMod (A : Set X) : @T1Space X (cofiniteMod A) :=
  @Homeomorph.t1Space (CofiniteMod A) X inferInstance (cofiniteMod A) inferInstance
    (@Homeomorph.symm X (CofiniteMod A) (cofiniteMod A) inferInstance (CofiniteMod.homeomorph A))

/-- In `CofiniteMod A`, every subset `K` whose underlying set in `X` meets `A` is compact. -/
theorem CofiniteMod.isCompact_of_inter_nonempty {A : Set X} {K : Set (CofiniteMod A)}
    (hKA : (CofiniteMod.toEquiv A ⁻¹' K ∩ A).Nonempty) : IsCompact K := by
  obtain ⟨a, haK, haA⟩ := hKA
  refine isCompact_of_finite_subcover fun {ι} U hUopen hcov ↦ ?_
  obtain ⟨i₀, hai₀⟩ := mem_iUnion.mp (hcov haK)
  have hnotdisj : CofiniteMod.toEquiv A ⁻¹' U i₀ ∩ A ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨a, hai₀, haA⟩
  have hcof : IsOpen[TopologicalSpace.cofinite] (CofiniteMod.toEquiv A ⁻¹' U i₀) := by
    rcases isOpen_cofiniteMod_iff.mp (CofiniteMod.isOpen_iff.mp (hUopen i₀)) with hc | ⟨_, hdisj⟩
    · exact hc
    · exact False.elim (hnotdisj hdisj)
  have hfin_pre : (CofiniteMod.toEquiv A ⁻¹' (U i₀)ᶜ).Finite := hcof ⟨a, hai₀⟩
  have hfin_compl : (U i₀)ᶜ.Finite := by
    simpa only [CofiniteMod.image_toEquiv, CofiniteMod.ofEquiv_symm,
      Equiv.image_preimage] using hfin_pre.image (CofiniteMod.toEquiv A)
  have hfin_diff : (K \ U i₀).Finite := hfin_compl.subset fun _ hx ↦ hx.2
  classical
  obtain ⟨t, ht⟩ := hfin_diff.isCompact.elim_finite_subcover U hUopen
    (sdiff_subset.trans hcov)
  refine ⟨insert i₀ t, fun x hxK ↦ ?_⟩
  by_cases hxi₀ : x ∈ U i₀
  · exact mem_biUnion (Finset.mem_insert_self i₀ t) hxi₀
  · exact (biUnion_mono (Finset.subset_insert i₀ t) fun _ _ ↦ Subset.rfl) (ht ⟨hxK, hxi₀⟩)

/-- Every subset $K \subseteq X$ meeting $A$ is compact in `(X, cofiniteMod A)`. -/
theorem isCompact_cofiniteMod_of_inter_nonempty {A K : Set X} (hKA : (K ∩ A).Nonempty) :
    @IsCompact X (cofiniteMod A) K := by
  let e := CofiniteMod.homeomorph A
  have himg : IsCompact (CofiniteMod.toEquiv A '' K) := by
    refine CofiniteMod.isCompact_of_inter_nonempty ?_
    simpa only [preimage_image_eq K (CofiniteMod.toEquiv A).injective] using hKA
  exact (@Homeomorph.isCompact_image X (CofiniteMod A) (cofiniteMod A) inferInstance K e).mp himg

/-- When $A \subseteq X$ is nonempty, `CofiniteMod A` is a compact space. -/
theorem CofiniteMod.compactSpace {A : Set X} (hAne : A.Nonempty) :
    CompactSpace (CofiniteMod A) where
  isCompact_univ := CofiniteMod.isCompact_of_inter_nonempty (by simpa using hAne)

/-- Canonical instance: for any nonempty subset `A : Set X`, `CofiniteMod A` is compact. -/
instance instCompactSpaceCofiniteMod (A : Set X) [Nonempty A] :
    CompactSpace (CofiniteMod A) :=
  CofiniteMod.compactSpace (nonempty_coe_sort.mp ‹_›)

/-- When $A \subseteq X$ is nonempty, `(X, cofiniteMod A)` is a compact space. -/
theorem compactSpace_cofiniteMod {A : Set X} (hAne : A.Nonempty) :
    @CompactSpace X (cofiniteMod A) :=
  have : CompactSpace (CofiniteMod A) := CofiniteMod.compactSpace hAne
  @Homeomorph.compactSpace (CofiniteMod A) X inferInstance (cofiniteMod A) inferInstance
    (@Homeomorph.symm X (CofiniteMod A) (cofiniteMod A) inferInstance (CofiniteMod.homeomorph A))

/-- When $A \subseteq X$ is closed, the subspace topologies induced by `cofiniteMod A` and by the
original topology on the complement `Aᶜ` coincide. -/
theorem induced_compl_cofiniteMod_eq {A : Set X} (hAcl : IsClosed A) :
    TopologicalSpace.induced (Subtype.val : ↥(Aᶜ) → X) (cofiniteMod A) =
      TopologicalSpace.induced (Subtype.val : ↥(Aᶜ) → X) ‹TopologicalSpace X› := by
  ext s
  simp only [isOpen_induced_iff]
  refine ⟨fun ⟨U, hU, hs⟩ ↦ ⟨U, isOpen_of_isOpen_cofiniteMod hU, hs⟩, fun ⟨U, hU, hs⟩ ↦ ?_⟩
  refine ⟨U \ A, Or.inr ⟨hU.sdiff hAcl, ?_⟩, ?_⟩
  · ext x
    simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    exact fun hx hxA ↦ hx.2 hxA
  · rw [← hs]
    ext ⟨x, hxAc⟩
    exact ⟨fun hx ↦ hx.1, fun hxU ↦ ⟨hxU, hxAc⟩⟩

/-- When $A \subseteq X$ is closed and $S \cap A = \varnothing$, the subspace topologies induced by
`cofiniteMod A` and by the original topology on `S` coincide. -/
theorem induced_subtype_cofiniteMod_eq_of_inter_eq_empty {A S : Set X} (hAcl : IsClosed A)
    (hSA : S ∩ A = ∅) :
    TopologicalSpace.induced (Subtype.val : ↥S → X) (cofiniteMod A) =
      TopologicalSpace.induced (Subtype.val : ↥S → X) ‹TopologicalSpace X› := by
  have hsub : S ⊆ Aᶜ := subset_compl_iff_disjoint_right.mpr (disjoint_iff_inter_eq_empty.mpr hSA)
  have hval : (Subtype.val : ↥S → X) = (Subtype.val : ↥(Aᶜ) → X) ∘ inclusion hsub := rfl
  rw [hval, ← induced_compose, ← induced_compose, induced_compl_cofiniteMod_eq hAcl]

/-- When $A \subseteq X$ is closed, a subset $K \subseteq X$ is compact in `(X, cofiniteMod A)` if
and only if either $K$ meets $A$, or $K$ is disjoint from $A$ and compact in `X`. -/
theorem isCompact_cofiniteMod_iff {A K : Set X} (hAcl : IsClosed A) :
    @IsCompact X (cofiniteMod A) K ↔ (K ∩ A).Nonempty ∨ (K ∩ A = ∅ ∧ IsCompact K) := by
  rcases (K ∩ A).eq_empty_or_nonempty with hKA | hKA
  · have hind := induced_subtype_cofiniteMod_eq_of_inter_eq_empty hAcl hKA
    rw [@isCompact_iff_compactSpace X (cofiniteMod A) K, isCompact_iff_compactSpace]
    change @CompactSpace (↥K) (TopologicalSpace.induced Subtype.val (cofiniteMod A)) ↔ _
    rw [hind]
    simp [hKA, Set.not_nonempty_empty]
  · exact ⟨fun _ ↦ Or.inl hKA, fun _ ↦ isCompact_cofiniteMod_of_inter_nonempty hKA⟩

/-- Characterization of compact subsets of `CofiniteMod A` when `A` is closed in `X`. -/
theorem CofiniteMod.isCompact_iff {A : Set X} (hAcl : IsClosed A) {K : Set (CofiniteMod A)} :
    IsCompact K ↔
      (CofiniteMod.toEquiv A ⁻¹' K ∩ A).Nonempty ∨
        (CofiniteMod.toEquiv A ⁻¹' K ∩ A = ∅ ∧ IsCompact (CofiniteMod.toEquiv A ⁻¹' K)) := by
  let e := CofiniteMod.homeomorph A
  have heq : K = e '' (CofiniteMod.toEquiv A ⁻¹' K) :=
    (image_preimage_eq K (CofiniteMod.toEquiv A).surjective).symm
  conv_lhs => rw [heq]
  rw [@Homeomorph.isCompact_image X (CofiniteMod A) (cofiniteMod A) inferInstance
    (CofiniteMod.toEquiv A ⁻¹' K) e, isCompact_cofiniteMod_iff hAcl]

end BasicProperties

/-! ### 3. Classification of $k$-Irreducible Subsets and Co-Sobriety Criterion -/

section Classification

variable {X : Type*} [TopologicalSpace X] [T1Space X]

private lemma isKIrreducible_cofiniteMod_iff_of_inter_nonempty {A : Set X}
    {K : Set (CofiniteMod A)} (hKA : (CofiniteMod.toEquiv A ⁻¹' K ∩ A).Nonempty) :
    IsKIrreducible K ↔ ∃ a ∈ A, K = {CofiniteMod.toEquiv A a} := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · obtain ⟨a, haK, haA⟩ := hKA
    refine ⟨a, haA, Subset.antisymm (fun x hxK ↦ mem_singleton_iff.mpr ?_)
      (singleton_subset_iff.mpr haK)⟩
    by_contra hxa
    have h₁ : ({x} : Set (CofiniteMod A)) ∈ nonemptyCompactSaturateds (CofiniteMod A) :=
      singleton_mem_nonemptyCompactSaturateds x
    have ha_diff : a ∈ CofiniteMod.toEquiv A ⁻¹' (K \ {x}) ∩ A :=
      ⟨⟨haK, fun hax ↦ hxa (mem_singleton_iff.mp hax).symm⟩, haA⟩
    have h₂ : K \ {x} ∈ nonemptyCompactSaturateds (CofiniteMod A) :=
      mem_nonemptyCompactSaturateds_iff_isCompact.mpr
        ⟨⟨CofiniteMod.toEquiv A a, ha_diff.1⟩, CofiniteMod.isCompact_of_inter_nonempty ⟨a, ha_diff⟩⟩
    have hunion : K = {x} ∪ (K \ {x}) := (union_sdiff_cancel (singleton_subset_iff.mpr hxK)).symm
    rcases hK.2 h₁ h₂ hunion with heq₁ | heq₂
    · exact hxa (mem_singleton_iff.mp (heq₁ ▸ haK)).symm
    · exact (heq₂ ▸ hxK).2 (mem_singleton x)
  · rintro ⟨a, _, rfl⟩
    exact isKIrreducible_singleton (CofiniteMod.toEquiv A a)

private lemma isKIrreducible_cofiniteMod_iff_of_inter_eq_empty {A : Set X} (hAcl : IsClosed A)
    {K : Set (CofiniteMod A)} (hKA : CofiniteMod.toEquiv A ⁻¹' K ∩ A = ∅) :
    IsKIrreducible K ↔ IsKIrreducible (CofiniteMod.toEquiv A ⁻¹' K) := by
  rw [isKIrreducible_iff_isCompact, isKIrreducible_iff_isCompact]
  have hne_iff : K.Nonempty ↔ (CofiniteMod.toEquiv A ⁻¹' K).Nonempty := by
    rw [← CofiniteMod.image_ofEquiv]
    exact ⟨fun h ↦ h.image _, fun h ↦ h.of_image⟩
  have hKcomp : IsCompact K ↔ IsCompact (CofiniteMod.toEquiv A ⁻¹' K) := by
    rw [CofiniteMod.isCompact_iff hAcl]
    simp [hKA, Set.not_nonempty_empty]
  refine and_congr hne_iff (and_congr hKcomp ⟨fun hall L₁ L₂ hL₁ hc₁ hL₂ hc₂ heq ↦ ?_,
    fun hall M₁ M₂ hM₁ hc₁ hM₂ hc₂ heq ↦ ?_⟩)
  · have hL₁A : L₁ ∩ A = ∅ := subset_empty_iff.mp
      ((inter_subset_inter_left A (subset_union_left.trans heq.symm.subset)).trans hKA.subset)
    have hL₂A : L₂ ∩ A = ∅ := subset_empty_iff.mp
      ((inter_subset_inter_left A (subset_union_right.trans heq.symm.subset)).trans hKA.subset)
    have hc₁' : IsCompact (CofiniteMod.toEquiv A '' L₁) := by
      rw [CofiniteMod.isCompact_iff hAcl, preimage_image_eq L₁ (CofiniteMod.toEquiv A).injective]
      exact Or.inr ⟨hL₁A, hc₁⟩
    have hc₂' : IsCompact (CofiniteMod.toEquiv A '' L₂) := by
      rw [CofiniteMod.isCompact_iff hAcl, preimage_image_eq L₂ (CofiniteMod.toEquiv A).injective]
      exact Or.inr ⟨hL₂A, hc₂⟩
    have hunion : K = CofiniteMod.toEquiv A '' L₁ ∪ CofiniteMod.toEquiv A '' L₂ := by
      rw [← image_union, ← heq, image_preimage_eq K (CofiniteMod.toEquiv A).surjective]
    rcases hall (hL₁.image _) hc₁' (hL₂.image _) hc₂' hunion with h₁ | h₂
    · left
      rw [h₁, preimage_image_eq L₁ (CofiniteMod.toEquiv A).injective]
    · right
      rw [h₂, preimage_image_eq L₂ (CofiniteMod.toEquiv A).injective]
  · have hM₁A : CofiniteMod.toEquiv A ⁻¹' M₁ ∩ A = ∅ := subset_empty_iff.mp
      ((inter_subset_inter_left A
        (preimage_mono (subset_union_left.trans heq.symm.subset))).trans hKA.subset)
    have hM₂A : CofiniteMod.toEquiv A ⁻¹' M₂ ∩ A = ∅ := subset_empty_iff.mp
      ((inter_subset_inter_left A
        (preimage_mono (subset_union_right.trans heq.symm.subset))).trans hKA.subset)
    have hc₁' : IsCompact (CofiniteMod.toEquiv A ⁻¹' M₁) := by
      rcases (CofiniteMod.isCompact_iff hAcl).mp hc₁ with hne | ⟨_, hc⟩
      · exact False.elim (Set.not_nonempty_empty (hM₁A ▸ hne))
      · exact hc
    have hc₂' : IsCompact (CofiniteMod.toEquiv A ⁻¹' M₂) := by
      rcases (CofiniteMod.isCompact_iff hAcl).mp hc₂ with hne | ⟨_, hc⟩
      · exact False.elim (Set.not_nonempty_empty (hM₂A ▸ hne))
      · exact hc
    have hM₁ne : (CofiniteMod.toEquiv A ⁻¹' M₁).Nonempty := by
      rw [← CofiniteMod.image_ofEquiv]; exact hM₁.image _
    have hM₂ne : (CofiniteMod.toEquiv A ⁻¹' M₂).Nonempty := by
      rw [← CofiniteMod.image_ofEquiv]; exact hM₂.image _
    have hpre : CofiniteMod.toEquiv A ⁻¹' K =
        CofiniteMod.toEquiv A ⁻¹' M₁ ∪ CofiniteMod.toEquiv A ⁻¹' M₂ := by
      rw [← preimage_union, heq]
    rcases hall hM₁ne hc₁' hM₂ne hc₂' hpre with h₁ | h₂
    · exact Or.inl ((CofiniteMod.toEquiv A).surjective.preimage_injective h₁)
    · exact Or.inr ((CofiniteMod.toEquiv A).surjective.preimage_injective h₂)

/-- Membership characterization for $k$-irreducible subsets of `CofiniteMod A` when `A` is closed
in `X`. -/
theorem CofiniteMod.isKIrreducible_iff {A : Set X} (hAcl : IsClosed A)
    {K : Set (CofiniteMod A)} :
    IsKIrreducible K ↔
      (∃ a ∈ A, K = {CofiniteMod.toEquiv A a}) ∨
        (IsKIrreducible (CofiniteMod.toEquiv A ⁻¹' K) ∧
          CofiniteMod.toEquiv A ⁻¹' K ∩ A = ∅) := by
  rcases (CofiniteMod.toEquiv A ⁻¹' K ∩ A).eq_empty_or_nonempty with hKA | hKA
  · rw [isKIrreducible_cofiniteMod_iff_of_inter_eq_empty hAcl hKA]
    refine ⟨fun hK ↦ Or.inr ⟨hK, hKA⟩, ?_⟩
    rintro (⟨a, haA, rfl⟩ | ⟨hK, _⟩)
    · exfalso
      have hne : (CofiniteMod.toEquiv A ⁻¹' {CofiniteMod.toEquiv A a} ∩ A).Nonempty :=
        ⟨a, rfl, haA⟩
      rw [hKA] at hne
      exact Set.not_nonempty_empty hne
    · exact hK
  · rw [isKIrreducible_cofiniteMod_iff_of_inter_nonempty hKA]
    refine ⟨fun h ↦ Or.inl h, ?_⟩
    rintro (h | ⟨_, hKA'⟩)
    · exact h
    · exact False.elim (Set.not_nonempty_empty (hKA' ▸ hKA))

/-- Explicit classification of $\mathrm{K\text{-}Irr}(\mathrm{CofiniteMod}(A))$ when $A \subseteq X$
is closed. -/
theorem CofiniteMod.kIrreducibles_eq {A : Set X} (hAcl : IsClosed A) :
    kIrreducibles (CofiniteMod A) =
      (fun a : X ↦ ({CofiniteMod.toEquiv A a} : Set (CofiniteMod A))) '' A ∪
        {K : Set (CofiniteMod A) |
          CofiniteMod.toEquiv A ⁻¹' K ∈ kIrreducibles X ∧
            CofiniteMod.toEquiv A ⁻¹' K ∩ A = ∅} := by
  ext K
  simp only [mem_kIrreducibles_iff, CofiniteMod.isKIrreducible_iff hAcl, mem_union, mem_image,
    mem_ofPred_eq, eq_comm (b := K)]

/-- When $A \subseteq X$ is closed in a $T_1$ space `X`, a subset $K \subseteq X$ is
$k$-irreducible in `(X, cofiniteMod A)` if and only if either $K = \{a\}$ for some $a \in A$, or
$K$ is $k$-irreducible in `X` and disjoint from `A`. -/
theorem isKIrreducible_cofiniteMod_iff {A K : Set X} (hAcl : IsClosed A) :
    @IsKIrreducible X (cofiniteMod A) K ↔
      (∃ a ∈ A, K = {a}) ∨ (IsKIrreducible K ∧ K ∩ A = ∅) := by
  let e := CofiniteMod.homeomorph A
  rw [← @Homeomorph.isKIrreducible_image X (CofiniteMod A) (cofiniteMod A) inferInstance e K,
    CofiniteMod.isKIrreducible_iff hAcl]
  have hpre : CofiniteMod.toEquiv A ⁻¹' (e '' K) = K :=
    preimage_image_eq K (CofiniteMod.toEquiv A).injective
  rw [hpre]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨a, haA, heq⟩
    refine ⟨a, haA, ?_⟩
    have hcongr := congrArg (CofiniteMod.toEquiv A ⁻¹' ·) heq
    rw [hpre, ← image_singleton, preimage_image_eq _ (CofiniteMod.toEquiv A).injective] at hcongr
    exact hcongr
  · rintro ⟨a, haA, rfl⟩
    exact ⟨a, haA, image_singleton⟩

/-- **Classification of $k$-irreducible subsets of $(X, \tau_A)$**: for any closed subset $A$ of a
$T_1$ space $(X, \tau)$,
$$\mathrm{K\text{-}Irr}(X, \tau_A) = \{\{a\} : a \in A\} \cup
\{K \in \mathrm{K\text{-}Irr}(X, \tau) : K \cap A = \varnothing\}.$$ -/
theorem kIrreducibles_cofiniteMod_eq {A : Set X} (hAcl : IsClosed A) :
    @kIrreducibles X (cofiniteMod A) =
      (fun a : X ↦ ({a} : Set X)) '' A ∪ {K ∈ kIrreducibles X | K ∩ A = ∅} := by
  ext K
  change @IsKIrreducible X (cofiniteMod A) K ↔ _
  rw [isKIrreducible_cofiniteMod_iff hAcl]
  simp only [mem_union, mem_image, mem_ofPred_eq, mem_kIrreducibles_iff, eq_comm (b := K)]

/-- For any closed subset $A$ of a $T_1$ space `X`, `CofiniteMod A` is co-sober if and only if $A$
meets every non-singleton member of `kIrreducibles X`. -/
theorem CofiniteMod.coSoberSpace_iff {A : Set X} (hAcl : IsClosed A) :
    CoSoberSpace (CofiniteMod A) ↔
      ∀ K ∈ kIrreducibles X, ¬ K.Subsingleton → (K ∩ A).Nonempty := by
  rw [coSoberSpace_iff_forall_isKIrreducible_eq_singleton]
  refine ⟨fun hcosob K hK hKns ↦ ?_, fun hmeet K hK ↦ ?_⟩
  · by_contra hdisj
    have hKA : K ∩ A = ∅ := not_nonempty_iff_eq_empty.mp hdisj
    have hKirr_mod : IsKIrreducible (CofiniteMod.toEquiv A '' K) := by
      rw [CofiniteMod.isKIrreducible_iff hAcl,
        preimage_image_eq K (CofiniteMod.toEquiv A).injective]
      exact Or.inr ⟨mem_kIrreducibles_iff.mp hK, hKA⟩
    obtain ⟨p, hp⟩ := hcosob hKirr_mod
    refine hKns fun x hx y hy ↦ ?_
    have hxp : CofiniteMod.toEquiv A x = p :=
      mem_singleton_iff.mp (hp ▸ mem_image_of_mem _ hx)
    have hyp : CofiniteMod.toEquiv A y = p :=
      mem_singleton_iff.mp (hp ▸ mem_image_of_mem _ hy)
    exact (CofiniteMod.toEquiv A).injective (hxp.trans hyp.symm)
  · rcases (CofiniteMod.isKIrreducible_iff hAcl).mp hK with ⟨a, _, rfl⟩ | ⟨hKorig, hKA⟩
    · exact ⟨CofiniteMod.toEquiv A a, rfl⟩
    · have hsub : (CofiniteMod.toEquiv A ⁻¹' K).Subsingleton := by
        by_contra hns
        exact Set.not_nonempty_empty (hKA ▸ hmeet _ hKorig hns)
      obtain ⟨x, hx⟩ := hKorig.nonempty
      refine ⟨CofiniteMod.toEquiv A x, Subset.antisymm (fun y hy ↦ ?_) ?_⟩
      · have hyx : y.val = x := hsub hy hx
        exact mem_singleton_iff.mpr (CofiniteMod.val_inj.mp hyx)
      · exact singleton_subset_iff.mpr (by simpa using hx)

/-- For any closed subset $A$ of a $T_1$ space $(X, \tau)$, $(X, \tau_A)$ is co-sober if and only if
$A$ meets every non-singleton member of $\mathrm{K\text{-}Irr}(X, \tau)$. -/
theorem coSoberSpace_cofiniteMod_iff {A : Set X} (hAcl : IsClosed A) :
    @CoSoberSpace X (cofiniteMod A) ↔
      ∀ K ∈ kIrreducibles X, ¬ K.Subsingleton → (K ∩ A).Nonempty := by
  rw [@Homeomorph.coSoberSpace_iff X (CofiniteMod A) (cofiniteMod A) inferInstance
    (CofiniteMod.homeomorph A), CofiniteMod.coSoberSpace_iff hAcl]

/-- Equivalent `Set.Nontrivial` formulation of `coSoberSpace_cofiniteMod_iff`. -/
theorem coSoberSpace_cofiniteMod_iff_nontrivial {A : Set X} (hAcl : IsClosed A) :
    @CoSoberSpace X (cofiniteMod A) ↔
      ∀ K ∈ kIrreducibles X, K.Nontrivial → (K ∩ A).Nonempty := by
  simpa only [not_subsingleton_iff] using coSoberSpace_cofiniteMod_iff hAcl

end Classification

/-! ### 4. Preservation of `FrechetUrysohnSpace` and `AntiHausdorffSpace` -/

section Preservation

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- If `X` is Fréchet–Urysohn and $A \subseteq X$ is closed, then `CofiniteMod A` is
Fréchet–Urysohn. -/
theorem CofiniteMod.frechetUrysohnSpace [FrechetUrysohnSpace X] {A : Set X} (hAcl : IsClosed A) :
    FrechetUrysohnSpace (CofiniteMod A) where
  closure_subset_seqClosure C x hxcl := by
    by_cases hxC : x ∈ C
    · exact subset_seqClosure hxC
    · by_cases hxA : x.val ∈ A
      · have hCinf : C.Infinite := by
          intro hCfin
          have hCcl : IsClosed C := by
            rw [CofiniteMod.isClosed_iff, isClosed_cofiniteMod_iff]
            refine Or.inr (Or.inl ?_)
            rw [← CofiniteMod.image_ofEquiv]
            exact hCfin.image _
          exact hxC (hCcl.closure_eq ▸ hxcl)
        let f : ℕ ↪ C := hCinf.natEmbedding
        refine ⟨fun n ↦ (f n).1, fun n ↦ (f n).2, ?_⟩
        refine (nhds_basis_opens x).tendsto_right_iff.mpr fun U ⟨hxU, hUopen⟩ ↦ ?_
        have hnotdisj : CofiniteMod.toEquiv A ⁻¹' U ∩ A ≠ ∅ :=
          nonempty_iff_ne_empty.mp ⟨x.val, hxU, hxA⟩
        have hcof : IsOpen[TopologicalSpace.cofinite] (CofiniteMod.toEquiv A ⁻¹' U) := by
          rcases isOpen_cofiniteMod_iff.mp (CofiniteMod.isOpen_iff.mp hUopen) with hc | ⟨_, hd⟩
          · exact hc
          · exact False.elim (hnotdisj hd)
        have hUcompl_fin : Uᶜ.Finite := by
          have hpre_fin : (CofiniteMod.toEquiv A ⁻¹' Uᶜ).Finite := hcof ⟨x.val, hxU⟩
          simpa only [CofiniteMod.image_toEquiv, CofiniteMod.ofEquiv_symm,
            Equiv.image_preimage] using hpre_fin.image (CofiniteMod.toEquiv A)
        have hinj : Injective (fun n : ℕ ↦ (f n).1) := Subtype.val_injective.comp f.injective
        exact eventually_cofinite.mp (hUcompl_fin.preimage hinj.injOn) |>
          fun h ↦ Nat.cofinite_eq_atTop ▸ h
      · have hxcl_orig : x.val ∈ closure (CofiniteMod.toEquiv A ⁻¹' C \ A) := by
          refine mem_closure_iff.mpr fun U hUopen hxU ↦ ?_
          have hVopen : IsOpen (CofiniteMod.ofEquiv A ⁻¹' (U \ A)) := by
            rw [CofiniteMod.isOpen_iff, isOpen_cofiniteMod_iff]
            refine Or.inr ⟨hUopen.sdiff hAcl, ?_⟩
            ext y
            simp only [CofiniteMod.ofEquiv_apply, mem_inter_iff, mem_preimage,
              CofiniteMod.val_toEquiv, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
            exact fun hy hyA ↦ hy.2 hyA
          have hxV : x ∈ CofiniteMod.ofEquiv A ⁻¹' (U \ A) := ⟨hxU, hxA⟩
          obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hxcl _ hVopen hxV
          exact ⟨z.val, hzV.1, hzC, hzV.2⟩
        obtain ⟨u, humem, hux⟩ :=
          FrechetUrysohnSpace.closure_subset_seqClosure _ hxcl_orig
        refine ⟨fun n ↦ CofiniteMod.toEquiv A (u n), fun n ↦ (humem n).1, ?_⟩
        simpa only [Function.comp_def, CofiniteMod.toEquiv_val] using
          (CofiniteMod.continuous_toEquiv A).continuousAt.tendsto.comp hux

/-- If $(X, \tau)$ is Fréchet–Urysohn and $A \subseteq X$ is closed, then $(X, \tau_A)$ is
Fréchet–Urysohn. -/
theorem frechetUrysohnSpace_cofiniteMod [FrechetUrysohnSpace X] {A : Set X} (hAcl : IsClosed A) :
    @FrechetUrysohnSpace X (cofiniteMod A) := by
  have : FrechetUrysohnSpace (CofiniteMod A) := CofiniteMod.frechetUrysohnSpace hAcl
  let e := @Homeomorph.symm X (CofiniteMod A) (cofiniteMod A) inferInstance
    (CofiniteMod.homeomorph A)
  refine @FrechetUrysohnSpace.mk X (cofiniteMod A) fun C x hxcl ↦ ?_
  have hxcl' : CofiniteMod.toEquiv A x ∈ closure (CofiniteMod.toEquiv A '' C) := by
    have heq : CofiniteMod.toEquiv A '' C = e ⁻¹' C := by
      ext y; simp [e]
    rw [heq, ← (@Homeomorph.preimage_closure (CofiniteMod A) X inferInstance (cofiniteMod A) e C)]
    exact hxcl
  obtain ⟨u, huC, hux⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _ hxcl'
  refine ⟨fun n ↦ e (u n), fun n ↦ ?_, ?_⟩
  · obtain ⟨c, hcC, hcu⟩ := huC n
    simpa [e, ← hcu] using hcC
  · have hcont : @Continuous (CofiniteMod A) X inferInstance (cofiniteMod A) e :=
      @Homeomorph.continuous (CofiniteMod A) X inferInstance (cofiniteMod A) e
    have hnhds : Tendsto (e ∘ u) atTop (@nhds X (cofiniteMod A) (e (CofiniteMod.toEquiv A x))) :=
      (@Continuous.tendsto (CofiniteMod A) X inferInstance (cofiniteMod A) e hcont _).comp hux
    exact hnhds

/-- If `X` is anti-Hausdorff, then `CofiniteMod A` is anti-Hausdorff for every `A : Set X`. -/
instance instAntiHausdorffSpaceCofiniteMod [AntiHausdorffSpace X] (A : Set X) :
    AntiHausdorffSpace (CofiniteMod A) where
  inter_nonempty := fun U V hU hV ⟨x, hxU⟩ ⟨y, hyV⟩ ↦ by
    obtain ⟨z, hzU, hzV⟩ := AntiHausdorffSpace.inter_nonempty
      (isOpen_of_isOpen_cofiniteMod (CofiniteMod.isOpen_iff.mp hU))
      (isOpen_of_isOpen_cofiniteMod (CofiniteMod.isOpen_iff.mp hV)) ⟨x.val, hxU⟩ ⟨y.val, hyV⟩
    exact ⟨CofiniteMod.toEquiv A z, hzU, hzV⟩

/-- If $(X, \tau)$ is anti-Hausdorff, then $(X, \tau_A)$ is anti-Hausdorff for every
$A \subseteq X$. -/
theorem antiHausdorffSpace_cofiniteMod [AntiHausdorffSpace X] (A : Set X) :
    @AntiHausdorffSpace X (cofiniteMod A) :=
  @AntiHausdorffSpace.mk X (cofiniteMod A) fun _ _ hU hV hUne hVne ↦
    AntiHausdorffSpace.inter_nonempty (isOpen_of_isOpen_cofiniteMod hU)
      (isOpen_of_isOpen_cofiniteMod hV) hUne hVne

end Preservation

/-! ### 5. Join Recovery $\tau_A \vee \tau_B = \tau$ and the Product Non-Co-Sobriety Criterion -/

section ProductDiag

variable {X : Type*}

/-- Diagonal map sending $x \in X$ to `(CofiniteMod.toEquiv A x, CofiniteMod.toEquiv B x)` in the
product `CofiniteMod A × CofiniteMod B`. -/
def CofiniteMod.prodDiag (A B : Set X) (x : X) : CofiniteMod A × CofiniteMod B :=
  (CofiniteMod.toEquiv A x, CofiniteMod.toEquiv B x)

/-- Explicit formula for `TopologicalSpace.CofiniteMod.prodDiag`. -/
theorem CofiniteMod.prodDiag_def (A B : Set X) :
    CofiniteMod.prodDiag A B = fun x ↦ (CofiniteMod.toEquiv A x, CofiniteMod.toEquiv B x) :=
  rfl

@[simp, grind =]
theorem CofiniteMod.prodDiag_apply (A B : Set X) (x : X) :
    CofiniteMod.prodDiag A B x = (CofiniteMod.toEquiv A x, CofiniteMod.toEquiv B x) :=
  rfl

/-- `CofiniteMod.prodDiag A B` is injective. -/
theorem CofiniteMod.injective_prodDiag (A B : Set X) :
    Injective (CofiniteMod.prodDiag A B) :=
  fun _ _ h ↦ (CofiniteMod.toEquiv A).injective (congrArg Prod.fst h)

end ProductDiag

section ProductCriterion

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- **Join recovery ($\tau_A \vee \tau_B = \tau$)**: for disjoint closed subsets $A, B \subseteq X$
of a $T_1$ space $(X, \tau)$, the infimum `cofiniteMod A ⊓ cofiniteMod B` in Mathlib's refinement
lattice on `TopologicalSpace X` (which is the join $\tau_A \vee \tau_B$ of open-set families) equals
the original topology $\tau$. -/
theorem cofiniteMod_inf_cofiniteMod_eq {A B : Set X} (hdisj : Disjoint A B) (hAcl : IsClosed A)
    (hBcl : IsClosed B) :
    cofiniteMod A ⊓ cofiniteMod B = ‹TopologicalSpace X› := by
  refine le_antisymm (fun U hU ↦ ?_) (le_inf (le_cofiniteMod A) (le_cofiniteMod B))
  have hleA : cofiniteMod A ⊓ cofiniteMod B ≤ cofiniteMod A := inf_le_left
  have hleB : cofiniteMod A ⊓ cofiniteMod B ≤ cofiniteMod B := inf_le_right
  have hUA : IsOpen[cofiniteMod A ⊓ cofiniteMod B] (U \ A) := by
    refine hleA _ (Or.inr ⟨hU.sdiff hAcl, ?_⟩)
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    exact fun hx hxA ↦ hx.2 hxA
  have hUB : IsOpen[cofiniteMod A ⊓ cofiniteMod B] (U \ B) := by
    refine hleB _ (Or.inr ⟨hU.sdiff hBcl, ?_⟩)
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    exact fun hx hxB ↦ hx.2 hxB
  have hunion : (U \ A) ∪ (U \ B) = U := by
    rw [Set.sdiff_eq, Set.sdiff_eq, ← inter_union_distrib_left, ← compl_inter, hdisj.inter_eq,
      compl_empty, inter_univ]
  exact hunion ▸ @IsOpen.union X (U \ A) (U \ B) (cofiniteMod A ⊓ cofiniteMod B) hUA hUB

/-- When $A, B \subseteq X$ are disjoint closed sets, the diagonal map
`CofiniteMod.prodDiag A B : X → CofiniteMod A × CofiniteMod B` is a topological embedding. -/
theorem CofiniteMod.isEmbedding_prodDiag {A B : Set X} (hdisj : Disjoint A B) (hAcl : IsClosed A)
    (hBcl : IsClosed B) :
    IsEmbedding (CofiniteMod.prodDiag A B) := by
  refine ⟨⟨?_⟩, CofiniteMod.injective_prodDiag A B⟩
  change ‹TopologicalSpace X› =
    TopologicalSpace.induced (CofiniteMod.prodDiag A B)
      (TopologicalSpace.induced Prod.fst inferInstance ⊓
        TopologicalSpace.induced Prod.snd inferInstance)
  rw [induced_inf, induced_compose, induced_compose]
  have hA : TopologicalSpace.induced (Prod.fst ∘ CofiniteMod.prodDiag A B)
      (CofiniteMod.instTopologicalSpaceCofiniteMod A) = cofiniteMod A := by
    ext U
    simp only [isOpen_induced_iff]
    refine ⟨fun ⟨V, hV, hpre⟩ ↦ hpre ▸ CofiniteMod.isOpen_iff.mp hV,
      fun hU ↦ ⟨CofiniteMod.ofEquiv A ⁻¹' U, hU, rfl⟩⟩
  have hB : TopologicalSpace.induced (Prod.snd ∘ CofiniteMod.prodDiag A B)
      (CofiniteMod.instTopologicalSpaceCofiniteMod B) = cofiniteMod B := by
    ext U
    simp only [isOpen_induced_iff]
    refine ⟨fun ⟨V, hV, hpre⟩ ↦ hpre ▸ CofiniteMod.isOpen_iff.mp hV,
      fun hU ↦ ⟨CofiniteMod.ofEquiv B ⁻¹' U, hU, rfl⟩⟩
  rw [hA, hB, cofiniteMod_inf_cofiniteMod_eq hdisj hAcl hBcl]

/-- **Diagonal witness lemma**: for disjoint closed subsets $A, B \subseteq X$ and any
non-singleton $k$-irreducible subset $C \in \mathrm{K\text{-}Irr}(X)$, the diagonal copy
`{(CofiniteMod.toEquiv A x, CofiniteMod.toEquiv B x) | x ∈ C}` is $k$-irreducible in
`CofiniteMod A × CofiniteMod B` and is not equal to `nhdsKer {p}` for any point $p$. -/
theorem isKIrreducible_and_ne_nhdsKer_diagonal_cofiniteMod {A B C : Set X}
    (hdisj : Disjoint A B) (hAcl : IsClosed A) (hBcl : IsClosed B)
    (hC : C ∈ kIrreducibles X) (hCns : ¬ C.Subsingleton) :
    IsKIrreducible {(CofiniteMod.toEquiv A x, CofiniteMod.toEquiv B x) | x ∈ C} ∧
      ∀ p : CofiniteMod A × CofiniteMod B,
        {(CofiniteMod.toEquiv A x, CofiniteMod.toEquiv B x) | x ∈ C} ≠ nhdsKer {p} := by
  have hemb := CofiniteMod.isEmbedding_prodDiag hdisj hAcl hBcl
  have himg_eq : {(CofiniteMod.toEquiv A x, CofiniteMod.toEquiv B x) | x ∈ C} =
      CofiniteMod.prodDiag A B '' C := rfl
  rw [himg_eq]
  refine ⟨hemb.isKIrreducible_image_iff.mpr (mem_kIrreducibles_iff.mp hC), fun p heq ↦ hCns ?_⟩
  intro x hx y hy
  have hxp : CofiniteMod.prodDiag A B x = p := by
    have hxmem : CofiniteMod.prodDiag A B x ∈ nhdsKer ({p} : Set _) :=
      heq ▸ mem_image_of_mem _ hx
    exact specializes_iff_eq.mp (mem_nhdsKer_singleton.mp hxmem)
  have hyp : CofiniteMod.prodDiag A B y = p := by
    have hymem : CofiniteMod.prodDiag A B y ∈ nhdsKer ({p} : Set _) :=
      heq ▸ mem_image_of_mem _ hy
    exact specializes_iff_eq.mp (mem_nhdsKer_singleton.mp hymem)
  exact CofiniteMod.injective_prodDiag A B (hxp.trans hyp.symm)

/-- **Product non-co-sobriety criterion**: if $(X, \tau)$ is a $T_1$ space possessing a
non-singleton $k$-irreducible subset, and $A, B \subseteq X$ are disjoint nonempty closed subsets
such that every non-singleton member of $\mathrm{K\text{-}Irr}(X)$ meets both $A$ and $B$, then
`CofiniteMod A` and `CofiniteMod B` are compact $T_1$ co-sober spaces whose product
`CofiniteMod A × CofiniteMod B` is not co-sober. -/
theorem coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod
    (hC : ∃ C ∈ kIrreducibles X, ¬ C.Subsingleton) {A B : Set X}
    (hdisj : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAcl : IsClosed A) (hBcl : IsClosed B)
    (hmeet : ∀ K ∈ kIrreducibles X, ¬ K.Subsingleton → (K ∩ A).Nonempty ∧ (K ∩ B).Nonempty) :
    CompactSpace (CofiniteMod A) ∧ T1Space (CofiniteMod A) ∧ CoSoberSpace (CofiniteMod A) ∧
      CompactSpace (CofiniteMod B) ∧ T1Space (CofiniteMod B) ∧ CoSoberSpace (CofiniteMod B) ∧
      ¬ CoSoberSpace (CofiniteMod A × CofiniteMod B) := by
  refine ⟨CofiniteMod.compactSpace hAne, inferInstance,
    (CofiniteMod.coSoberSpace_iff hAcl).mpr fun K hK hKns ↦ (hmeet K hK hKns).1,
    CofiniteMod.compactSpace hBne, inferInstance,
    (CofiniteMod.coSoberSpace_iff hBcl).mpr fun K hK hKns ↦ (hmeet K hK hKns).2, ?_⟩
  intro hprod
  obtain ⟨C, hCk, hCns⟩ := hC
  obtain ⟨hΔk, hΔne⟩ :=
    isKIrreducible_and_ne_nhdsKer_diagonal_cofiniteMod hdisj hAcl hBcl hCk hCns
  obtain ⟨p, hp⟩ := hprod.exists_eq_nhdsKer_singleton hΔk
  exact hΔne p hp

/-- Explicit-topology formulation of `coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod` directly
on `(X, cofiniteMod A)`, `(X, cofiniteMod B)`, and their product topology on `X × X`. -/
theorem coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod_explicit
    (hC : ∃ C ∈ kIrreducibles X, ¬ C.Subsingleton) {A B : Set X}
    (hdisj : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAcl : IsClosed A) (hBcl : IsClosed B)
    (hmeet : ∀ K ∈ kIrreducibles X, ¬ K.Subsingleton → (K ∩ A).Nonempty ∧ (K ∩ B).Nonempty) :
    @CompactSpace X (cofiniteMod A) ∧ @T1Space X (cofiniteMod A) ∧
      @CoSoberSpace X (cofiniteMod A) ∧
      @CompactSpace X (cofiniteMod B) ∧ @T1Space X (cofiniteMod B) ∧
      @CoSoberSpace X (cofiniteMod B) ∧
      ¬ @CoSoberSpace (X × X) (@instTopologicalSpaceProd X X (cofiniteMod A) (cofiniteMod B)) := by
  obtain ⟨_, _, hcosobA, _, _, hcosobB, hnotprod⟩ :=
    coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod hC hdisj hAne hBne hAcl hBcl hmeet
  refine ⟨compactSpace_cofiniteMod hAne, t1Space_cofiniteMod A,
    (@Homeomorph.coSoberSpace_iff X (CofiniteMod A) (cofiniteMod A) inferInstance
      (CofiniteMod.homeomorph A)).mpr hcosobA,
    compactSpace_cofiniteMod hBne, t1Space_cofiniteMod B,
    (@Homeomorph.coSoberSpace_iff X (CofiniteMod B) (cofiniteMod B) inferInstance
      (CofiniteMod.homeomorph B)).mpr hcosobB, ?_⟩
  let eProd : @Homeomorph (X × X) (CofiniteMod A × CofiniteMod B)
      (@instTopologicalSpaceProd X X (cofiniteMod A) (cofiniteMod B)) inferInstance :=
    @Homeomorph.prodCongr X X (cofiniteMod A) (cofiniteMod B)
      (CofiniteMod A) (CofiniteMod B) inferInstance inferInstance
      (CofiniteMod.homeomorph A) (CofiniteMod.homeomorph B)
  exact fun h ↦ hnotprod ((@Homeomorph.coSoberSpace_iff (X × X) (CofiniteMod A × CofiniteMod B)
    (@instTopologicalSpaceProd X X (cofiniteMod A) (cofiniteMod B)) inferInstance eProd).mp h)

end ProductCriterion

/-! ### 6. Concrete Compactness and Co-Sobriety Examples on `ℝ` -/

section BenchmarkWitnesses

/-- In `CofiniteMod ({0} : Set ℝ)`, the unbounded ray `[0, ∞)` is
compact because it meets `{0}`, even though `[0, ∞)` is not compact in the Euclidean topology on
`ℝ`. -/
theorem isCompact_Ici_cofiniteMod_real :
    IsCompact (CofiniteMod.toEquiv ({0} : Set ℝ) '' Ici (0 : ℝ)) := by
  refine CofiniteMod.isCompact_of_inter_nonempty ?_
  rw [preimage_image_eq _ (CofiniteMod.toEquiv _).injective]
  exact ⟨0, le_rfl, mem_singleton 0⟩

/-- In `CofiniteMod ({0} : Set ℝ)`, the open ray `(0, ∞)` is not
compact because it misses `{0}` and is not compact in the Euclidean topology on `ℝ`. -/
theorem not_isCompact_Ioi_cofiniteMod_real :
    ¬ IsCompact (CofiniteMod.toEquiv ({0} : Set ℝ) '' Ioi (0 : ℝ)) := by
  rw [CofiniteMod.isCompact_iff isClosed_singleton,
    preimage_image_eq _ (CofiniteMod.toEquiv _).injective]
  have hdisj : Ioi (0 : ℝ) ∩ {0} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro hpos rfl
    exact lt_irrefl 0 hpos
  rw [hdisj]
  rintro (hne | ⟨_, hcomp⟩)
  · exact Set.not_nonempty_empty hne
  · have hclosed : IsClosed (Ioi (0 : ℝ)) := hcomp.isClosed
    have h0 : (0 : ℝ) ∈ Ioi (0 : ℝ) := by
      rw [← hclosed.closure_eq, closure_Ioi]
      exact le_rfl
    exact lt_irrefl 0 h0

/-- `CofiniteMod ({0} : Set ℝ)` is compact, Fréchet–Urysohn, and
co-sober. -/
theorem coSoberSpace_cofiniteMod_singleton_real :
    CompactSpace (CofiniteMod ({0} : Set ℝ)) ∧
      FrechetUrysohnSpace (CofiniteMod ({0} : Set ℝ)) ∧
      CoSoberSpace (CofiniteMod ({0} : Set ℝ)) := by
  refine ⟨inferInstance, CofiniteMod.frechetUrysohnSpace isClosed_singleton,
    (CofiniteMod.coSoberSpace_iff isClosed_singleton).mpr fun K hK hKns ↦ ?_⟩
  obtain ⟨x, rfl⟩ := coSoberSpace_iff_forall_isKIrreducible_eq_singleton.mp
    (inferInstance : CoSoberSpace ℝ) (mem_kIrreducibles_iff.mp hK)
  exact False.elim (hKns subsingleton_singleton)

end BenchmarkWitnesses

end TopologicalSpace

end Papers.«arxiv_2610_14434»
