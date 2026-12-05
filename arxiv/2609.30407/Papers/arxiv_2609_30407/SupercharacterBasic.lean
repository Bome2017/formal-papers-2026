module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, Enrique
   Treviño, "Supercharacter theory and applications to Ramanujan sums over a finite Frobenius
   ring", arXiv:2609.30407, https://arxiv.org/abs/2609.30407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Order.Setoid.Partition

/-!
# Supercharacter Theory and Superclass Functions of a Finite Abelian Group

Let $G$ be a finite abelian group with dual group $\widehat{G} = \mathrm{Hom}(G, \mathbb{C}^\times)$
identified with complex additive characters `AddChar G ℂ` via `addCharUnitsEquivComplex` and
`addCharUnitsMonoidHomEquivComplex`. A **supercharacter theory** (`AddSupercharacterTheory G`) on
$G$ consists of a partition `superclasses` of $G$ and a partition `supercharBlocks` of
`AddChar G ℂ` of the same cardinality such that $\{0\}$ is a superclass and every block character
sum
$$\sigma_X(g) = \sum_{\chi \in X} \chi(g)$$
is constant on each superclass $K \in \mathcal{K}$.

This module formalizes the foundational definitions and linear-algebraic structure of supercharacter
theories on finite abelian groups: the dual-constancy (`AddSupercharacterTheory.IsDualConstant`)
and negation-symmetry (`AddSupercharacterTheory.IsSymmetric`) conditions, the supercharacter table
$S = (\sigma_X(K))_{X, K}$, the normalized Hermitian inner product
$\langle f_1, f_2 \rangle = \frac{1}{|G|} \sum_{g \in G} f_1(g) \overline{f_2(g)}$ and its
reduction to superclasses, and the orthogonal basis of block supercharacters for the space
$\mathcal{S}$ of superclass functions (`AddSupercharacterTheory.basisSupercharacter`).

## Main declarations

* `Papers.arxiv_2609_30407.addCharUnitsEquivComplex`,
  `Papers.arxiv_2609_30407.addCharUnitsMonoidHomEquivComplex`: canonical identifications
  `AddChar G ℂˣ ≃+ AddChar G ℂ` and `(Multiplicative G →* ℂˣ) ≃* AddChar G ℂ`.
* `Papers.arxiv_2609_30407.addSupercharacter`, `Papers.arxiv_2609_30407.addGroupInner`:
  block character sums $\sigma_X(g) = \sum_{\chi \in X} \chi(g)$ and the normalized Hermitian
  pairing $\langle f_1, f_2 \rangle$ on $G \to \mathbb{C}$.
* `Papers.arxiv_2609_30407.AddSupercharacterTheory`: supercharacter theory $(\mathcal{K},
  \mathcal{X})$ on a finite abelian group $G$, together with `IsDualConstant` and `IsSymmetric`.
* `Papers.arxiv_2609_30407.AddSupercharacterTheory.evalSupercharacter`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.table`: evaluation of supercharacters on
  superclasses and the supercharacter table $S$.
* `Papers.arxiv_2609_30407.AddSupercharacterTheory.superclassFunctions`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.evalSuperclassFunction`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.basisSupercharacter`: superclass functions
  $\mathcal{S}$ and their orthogonal supercharacter basis.
* `Papers.arxiv_2609_30407.AddSupercharacterTheory.addGroupInner_eq_sum_superclasses`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.addGroupInner_addSupercharacter`:
  superclass inner-product formula and orthogonality $\langle \sigma_X, \sigma_Y \rangle =
  |X| \delta_{X, Y}$.

## Source correspondence

`arXiv:2609.30407v1`, Section 2.1 (, lines 284–329 of
`main_arxiv.tex`):
* Dual group $\widehat{G} = \mathrm{Hom}(G, \mathbb{C}^\times)$: `addCharUnitsEquivComplex`,
  `addCharUnitsMonoidHomEquivComplex`.
* Definition of supercharacter theory (lines 286–300): `addSupercharacter`,
  `AddSupercharacterTheory`, `AddSupercharacterTheory.IsDualConstant`,
  `AddSupercharacterTheory.IsSymmetric`.
* Supercharacter table $S$ (lines 303–313): `AddSupercharacterTheory.evalSupercharacter`,
  `AddSupercharacterTheory.table`.
*  (line 316): `addGroupInner`.
*  (line 321):
  `AddSupercharacterTheory.addGroupInner_eq_sum_superclasses`.
*  (line 326) and orthogonal basis of $\mathcal{S}$ (line 325):
  `AddSupercharacterTheory.addGroupInner_addSupercharacter`,
  `AddSupercharacterTheory.linearIndependent_addSupercharacter`,
  `AddSupercharacterTheory.basisSupercharacter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30407

open scoped Matrix Pointwise

section UnitsEquiv

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Canonical additive equivalence between `ℂˣ`-valued additive characters `AddChar G ℂˣ` and
`ℂ`-valued additive characters `AddChar G ℂ` of a finite abelian group `G`. -/
noncomputable def addCharUnitsEquivComplex : AddChar G ℂˣ ≃+ AddChar G ℂ where
  toFun ψ := (Units.coeHom ℂ).compAddChar ψ
  invFun χ :=
    { toFun := fun g ↦ (χ.val_isUnit g).unit
      map_zero_eq_one' := by ext; simp
      map_add_eq_mul' := fun g h ↦ by ext; simp [AddChar.map_add_eq_mul] }
  left_inv ψ := by ext g : 2; simp
  right_inv χ := by ext g; simp
  map_add' ψ φ := by ext g; simp

/-- Definitional formula for `addCharUnitsEquivComplex` via `Units.coeHom`. -/
theorem addCharUnitsEquivComplex_def (ψ : AddChar G ℂˣ) :
    addCharUnitsEquivComplex ψ = (Units.coeHom ℂ).compAddChar ψ := by
  let _ : Finite G := ‹Finite G›
  rfl

/-- Evaluating `addCharUnitsEquivComplex ψ` at `g : G` coerces `ψ g : ℂˣ` to `ℂ`. -/
@[simp]
theorem addCharUnitsEquivComplex_apply (ψ : AddChar G ℂˣ) (g : G) :
    addCharUnitsEquivComplex ψ g = (ψ g : ℂ) := by
  let _ : Finite G := ‹Finite G›
  rfl

/-- Coercing `(addCharUnitsEquivComplex.symm χ) g : ℂˣ` back to `ℂ` recovers `χ g`. -/
@[simp]
theorem coe_addCharUnitsEquivComplex_symm_apply (χ : AddChar G ℂ) (g : G) :
    ((addCharUnitsEquivComplex.symm χ g : ℂˣ) : ℂ) = χ g := by
  let _ : Finite G := ‹Finite G›
  exact IsUnit.unit_spec (χ.val_isUnit g)

/-- Multiplicative equivalence identifying the dual group `Multiplicative G →* ℂˣ` with
`AddChar G ℂ` via `AddChar.toMonoidHomMulEquiv` and `addCharUnitsEquivComplex`. -/
noncomputable def addCharUnitsMonoidHomEquivComplex :
    (Multiplicative G →* ℂˣ) ≃* AddChar G ℂ :=
  AddChar.toMonoidHomMulEquiv.symm.trans
    { addCharUnitsEquivComplex with map_mul' := addCharUnitsEquivComplex.map_add' }

/-- Definitional formula for `addCharUnitsMonoidHomEquivComplex`. -/
theorem addCharUnitsMonoidHomEquivComplex_def (f : Multiplicative G →* ℂˣ) :
    addCharUnitsMonoidHomEquivComplex f =
      addCharUnitsEquivComplex (AddChar.toMonoidHomEquiv.symm f) := by
  let _ : Finite G := ‹Finite G›
  rfl

/-- Evaluating `addCharUnitsMonoidHomEquivComplex f` at `g : G` coerces `f (ofAdd g)` to `ℂ`. -/
@[simp]
theorem addCharUnitsMonoidHomEquivComplex_apply (f : Multiplicative G →* ℂˣ) (g : G) :
    addCharUnitsMonoidHomEquivComplex f g = (f (Multiplicative.ofAdd g) : ℂ) := by
  rw [addCharUnitsMonoidHomEquivComplex_def, addCharUnitsEquivComplex_apply,
    AddChar.toMonoidHomEquiv_symm_apply]

/-- Evaluating `addCharUnitsMonoidHomEquivComplex.symm χ` at `x` coerces to `χ x.toAdd`. -/
@[simp]
theorem coe_addCharUnitsMonoidHomEquivComplex_symm_apply (χ : AddChar G ℂ)
    (x : Multiplicative G) :
    ((addCharUnitsMonoidHomEquivComplex.symm χ x : ℂˣ) : ℂ) = χ x.toAdd := by
  change ((AddChar.toMonoidHomEquiv (addCharUnitsEquivComplex.symm χ) x : ℂˣ) : ℂ) = χ x.toAdd
  rw [AddChar.toMonoidHomEquiv_apply, coe_addCharUnitsEquivComplex_symm_apply]

end UnitsEquiv

section BlockSupercharacterAndInner

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The **block supercharacter** attached to a subset `X` of complex additive characters of `G`:
`σ_X(g) = ∑ χ ∈ X, χ(g)`. -/
noncomputable def addSupercharacter (X : Set (AddChar G ℂ)) (g : G) : ℂ :=
  ∑ χ ∈ (Set.toFinite X).toFinset, χ g

/-- Definitional sum formula for `addSupercharacter` using `(Set.toFinite X).toFinset`. -/
theorem addSupercharacter_eq_sum (X : Set (AddChar G ℂ)) (g : G) :
    addSupercharacter X g = ∑ χ ∈ (Set.toFinite X).toFinset, χ g :=
  (rfl)

/-- Formula for `addSupercharacter` with respect to an arbitrary `Fintype` instance on `X`. -/
theorem addSupercharacter_def (X : Set (AddChar G ℂ)) [Fintype X] (g : G) :
    addSupercharacter X g = ∑ χ ∈ X.toFinset, χ g := by
  unfold addSupercharacter
  exact Finset.sum_congr (by ext χ; simp) fun _ _ ↦ rfl

@[simp]
theorem addSupercharacter_empty (g : G) :
    addSupercharacter (∅ : Set (AddChar G ℂ)) g = 0 := by
  simp [addSupercharacter]

@[simp]
theorem addSupercharacter_singleton (χ : AddChar G ℂ) (g : G) :
    addSupercharacter ({χ} : Set (AddChar G ℂ)) g = χ g := by
  classical
  rw [addSupercharacter_def]
  simp

/-- At `0 : G`, `addSupercharacter X` evaluates to the cardinality `|X|`. -/
@[simp]
theorem addSupercharacter_zero (X : Set (AddChar G ℂ)) :
    addSupercharacter X (0 : G) = (Nat.card X : ℂ) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [addSupercharacter_def]
  simp [Nat.card_eq_fintype_card, Set.toFinset_card]

/-- Complex conjugation of `addSupercharacter X g` evaluates `addSupercharacter X` at `-g`. -/
@[simp]
theorem conj_addSupercharacter (X : Set (AddChar G ℂ)) (g : G) :
    starRingEnd ℂ (addSupercharacter X g) = addSupercharacter X (-g) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [addSupercharacter_def, addSupercharacter_def, map_sum]
  exact Finset.sum_congr rfl fun χ _ ↦ (AddChar.map_neg_eq_conj χ g).symm

end BlockSupercharacterAndInner

section FiniteInner

variable {G : Type*} [Finite G]

/-- The normalized Hermitian inner product on complex-valued functions `G → ℂ`:
`⟨f₁, f₂⟩ = |G|⁻¹ * ∑ g ∈ G, f₁(g) * conj(f₂(g))`. -/
noncomputable def addGroupInner (f₁ f₂ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ *
    ∑ g ∈ (Set.toFinite (Set.univ : Set G)).toFinset, f₁ g * starRingEnd ℂ (f₂ g)

/-- Formula for `addGroupInner` when `G` carries a `Fintype` instance. -/
theorem addGroupInner_def {H : Type*} [Fintype H] (f₁ f₂ : H → ℂ) :
    addGroupInner f₁ f₂ =
      (Nat.card H : ℂ)⁻¹ * ∑ g : H, f₁ g * starRingEnd ℂ (f₂ g) := by
  unfold addGroupInner
  congr 1
  exact Finset.sum_congr (by ext g; simp) fun _ _ ↦ rfl

@[simp]
theorem addGroupInner_zero_left (f : G → ℂ) : addGroupInner 0 f = 0 := by
  simp [addGroupInner]

@[simp]
theorem addGroupInner_zero_right (f : G → ℂ) : addGroupInner f 0 = 0 := by
  simp [addGroupInner]

/-- Linearity of `addGroupInner` in the first argument under scalar multiplication. -/
theorem addGroupInner_smul_left (c : ℂ) (f₁ f₂ : G → ℂ) :
    addGroupInner (c • f₁) f₂ = c * addGroupInner f₁ f₂ := by
  unfold addGroupInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Additivity of `addGroupInner` in the first argument. -/
theorem addGroupInner_add_left (f₁ f₂ g : G → ℂ) :
    addGroupInner (f₁ + f₂) g = addGroupInner f₁ g + addGroupInner f₂ g := by
  unfold addGroupInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Conjugate symmetry of `addGroupInner`. -/
@[simp]
theorem conj_addGroupInner (f₁ f₂ : G → ℂ) :
    starRingEnd ℂ (addGroupInner f₁ f₂) = addGroupInner f₂ f₁ := by
  unfold addGroupInner
  rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

end FiniteInner

section AddCharOrthogonality

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Orthogonality of individual complex additive characters under `addGroupInner`. -/
theorem addGroupInner_addChar [DecidableEq (AddChar G ℂ)] (χ₁ χ₂ : AddChar G ℂ) :
    addGroupInner (χ₁ : G → ℂ) (χ₂ : G → ℂ) = if χ₁ = χ₂ then 1 else 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [addGroupInner_def]
  have hterm : ∀ g : G, χ₁ g * starRingEnd ℂ (χ₂ g) = (χ₁ - χ₂) g := fun g ↦ by
    rw [AddChar.sub_apply, AddChar.map_neg_eq_conj]
  simp_rw [hterm]
  rw [AddChar.sum_eq_ite]
  by_cases h : χ₁ = χ₂
  · subst h
    simp only [sub_self, ite_true, Nat.card_eq_fintype_card]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · have hsub : χ₁ - χ₂ ≠ 0 := sub_ne_zero.mpr h
    simp [h, hsub]

private theorem addGroupInner_addSupercharacter_eq_sum (X Y : Set (AddChar G ℂ)) :
    addGroupInner (addSupercharacter X) (addSupercharacter Y) =
      ∑ χ₁ ∈ (Set.toFinite X).toFinset, ∑ χ₂ ∈ (Set.toFinite Y).toFinset,
        if χ₁ = χ₂ then (1 : ℂ) else 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [addGroupInner_def]
  have h1 : ∀ g : G, addSupercharacter X g * starRingEnd ℂ (addSupercharacter Y g) =
      ∑ χ₁ ∈ (Set.toFinite X).toFinset, ∑ χ₂ ∈ (Set.toFinite Y).toFinset,
        χ₁ g * starRingEnd ℂ (χ₂ g) := fun g ↦ by
    rw [addSupercharacter, addSupercharacter, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ₁ _ ↦ Finset.mul_sum _ _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ₂ _ ↦ ?_
  rw [← addGroupInner_def, addGroupInner_addChar]

/-- Disjoint character blocks have orthogonal block supercharacters under `addGroupInner`. -/
theorem addGroupInner_addSupercharacter_of_disjoint {X Y : Set (AddChar G ℂ)}
    (hXY : Disjoint X Y) :
    addGroupInner (addSupercharacter X) (addSupercharacter Y) = 0 := by
  rw [addGroupInner_addSupercharacter_eq_sum]
  refine Finset.sum_eq_zero fun χ₁ hχ₁ ↦ Finset.sum_eq_zero fun χ₂ hχ₂ ↦ ?_
  have hne : χ₁ ≠ χ₂ := by
    rintro rfl
    exact Set.disjoint_left.mp hXY ((Set.Finite.mem_toFinset _).mp hχ₁)
      ((Set.Finite.mem_toFinset _).mp hχ₂)
  simp [hne]

/-- Self-pairing of a block supercharacter under `addGroupInner` equals the block size `|X|`. -/
@[simp]
theorem addGroupInner_addSupercharacter_self (X : Set (AddChar G ℂ)) :
    addGroupInner (addSupercharacter X) (addSupercharacter X) = (Nat.card X : ℂ) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [addGroupInner_addSupercharacter_eq_sum]
  have hsum : (∑ χ₁ ∈ (Set.toFinite X).toFinset, ∑ χ₂ ∈ (Set.toFinite X).toFinset,
      if χ₁ = χ₂ then (1 : ℂ) else 0) =
      ∑ _χ₁ ∈ (Set.toFinite X).toFinset, (1 : ℂ) := by
    refine Finset.sum_congr rfl fun χ₁ hχ₁ ↦ ?_
    rw [Finset.sum_eq_single χ₁]
    · simp
    · intro χ₂ _ hne
      simp [hne.symm]
    · intro hn
      exact absurd hχ₁ hn
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  exact congrArg Finset.card (by ext χ; simp)

end AddCharOrthogonality

section PartitionHelpers

private theorem sum_eq_sum_partition {α : Type*} [Fintype α]
    {P : Set (Set α)} (hP : Setoid.IsPartition P) [Fintype P]
    (f : α → ℂ) (c : P → ℂ) (hconst : ∀ K : P, ∀ x ∈ K.1, f x = c K) :
    ∑ x : α, f x = ∑ K : P, (Nat.card K.1 : ℂ) * c K := by
  classical
  let φ : α → P := fun x ↦ ⟨(hP.2 x).choose, (hP.2 x).choose_spec.1.1⟩
  have hφ : ∀ x : α, ∀ K : P, φ x = K ↔ x ∈ K.1 := fun x K ↦
    ⟨fun h ↦ h ▸ (hP.2 x).choose_spec.1.2,
     fun hx ↦ Subtype.ext ((hP.2 x).unique (hP.2 x).choose_spec.1 ⟨K.2, hx⟩)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := φ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hfilt : (Finset.univ.filter fun x : α ↦ φ x = K) = Finset.univ.filter (· ∈ K.1) := by
    ext x; simp [hφ]
  rw [hfilt]
  calc
    ∑ x ∈ Finset.univ.filter (· ∈ K.1), f x
      = ∑ _x ∈ Finset.univ.filter (· ∈ K.1), c K :=
        Finset.sum_congr rfl fun x hx ↦ hconst K x (Finset.mem_filter.mp hx).2
    _ = ((Finset.univ.filter (· ∈ K.1)).card : ℂ) * c K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.card K.1 : ℂ) * c K := by
        congr 2; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private def partitionFunctions {α : Type*} (P : Set (Set α)) : Submodule ℂ (α → ℂ) where
  carrier := {f | ∀ K ∈ P, ∀ x ∈ K, ∀ y ∈ K, f x = f y}
  zero_mem' _ _ _ _ _ _ := rfl
  add_mem' hf₁ hf₂ K hK x hx y hy := by
    rw [Pi.add_apply, Pi.add_apply, hf₁ K hK x hx y hy, hf₂ K hK x hx y hy]
  smul_mem' c f hf K hK x hx y hy := by
    rw [Pi.smul_apply, Pi.smul_apply, hf K hK x hx y hy]

private noncomputable def partitionFunctionsEquiv {α : Type*} {P : Set (Set α)}
    (hP : Setoid.IsPartition P) :
    partitionFunctions P ≃ₗ[ℂ] (P → ℂ) where
  toFun f K := f.1 (Setoid.nonempty_of_mem_partition hP K.2).some
  invFun c :=
    ⟨fun x ↦ c ⟨(hP.2 x).choose, (hP.2 x).choose_spec.1.1⟩, fun K hK x hx y hy ↦ by
      have h1 : (hP.2 x).choose = K := (hP.2 x).unique (hP.2 x).choose_spec.1 ⟨hK, hx⟩
      have h2 : (hP.2 y).choose = K := (hP.2 y).unique (hP.2 y).choose_spec.1 ⟨hK, hy⟩
      exact congrArg c (Subtype.ext (h1.trans h2.symm))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    have hK := (hP.2 x).choose_spec.1
    exact f.2 _ hK.1 _ (Setoid.nonempty_of_mem_partition hP hK.1).some_mem x hK.2
  right_inv c := by
    ext K
    have hmem := (Setoid.nonempty_of_mem_partition hP K.2).some_mem
    have heq := (hP.2 _).unique (hP.2 _).choose_spec.1 ⟨K.2, hmem⟩
    exact congrArg c (Subtype.ext heq)

end PartitionHelpers

/-- A **supercharacter theory** on a finite abelian group `G`: a partition `superclasses` of `G`
and a partition `supercharBlocks` of the dual character group `AddChar G ℂ` of equal cardinality
such that `{0}` is a superclass and for every `X ∈ supercharBlocks`, the character sum
`σ_X = ∑ χ ∈ X, χ` is constant on each `K ∈ superclasses`. -/
@[ext]
structure AddSupercharacterTheory (G : Type*) [AddCommGroup G] [Finite G] where
  /-- The partition `mathcal{K}` of `G` into superclasses. -/
  superclasses : Set (Set G)
  /-- The partition `mathcal{X}` of `AddChar G ℂ` into supercharacter blocks. -/
  supercharBlocks : Set (Set (AddChar G ℂ))
  /-- `superclasses` partitions `G`. -/
  isPartition_superclasses : Setoid.IsPartition superclasses
  /-- `supercharBlocks` partitions `AddChar G ℂ`. -/
  isPartition_supercharBlocks : Setoid.IsPartition supercharBlocks
  /-- The singleton `{0}` is a superclass. -/
  singleton_zero_mem_superclasses : ({0} : Set G) ∈ superclasses
  /-- Equally many supercharacter blocks and superclasses (`|mathcal{X}| = |mathcal{K}|`). -/
  card_supercharBlocks_eq_card_superclasses :
    Nat.card supercharBlocks = Nat.card superclasses
  /-- Every block supercharacter `addSupercharacter X` is constant on each superclass `K`. -/
  constant_on_superclasses :
    ∀ X ∈ supercharBlocks, ∀ K ∈ superclasses, ∀ g ∈ K, ∀ h ∈ K,
      addSupercharacter X g = addSupercharacter X h

namespace AddSupercharacterTheory

section Basic

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The set of superclasses of a finite abelian group is finite. -/
instance instFiniteSuperclasses (𝒯 : AddSupercharacterTheory G) :
    Finite 𝒯.superclasses :=
  Subtype.finite

/-- The set of supercharacter blocks of a finite abelian group is finite. -/
instance instFiniteSupercharBlocks (𝒯 : AddSupercharacterTheory G) :
    Finite 𝒯.supercharBlocks :=
  Subtype.finite

/-- Every superclass in `𝒯.superclasses` is nonempty. -/
theorem nonempty_of_mem_superclasses (𝒯 : AddSupercharacterTheory G)
    {K : Set G} (hK : K ∈ 𝒯.superclasses) :
    K.Nonempty :=
  Setoid.nonempty_of_mem_partition 𝒯.isPartition_superclasses hK

/-- Every supercharacter block in `𝒯.supercharBlocks` is nonempty. -/
theorem nonempty_of_mem_supercharBlocks (𝒯 : AddSupercharacterTheory G)
    {X : Set (AddChar G ℂ)} (hX : X ∈ 𝒯.supercharBlocks) :
    X.Nonempty :=
  Setoid.nonempty_of_mem_partition 𝒯.isPartition_supercharBlocks hX

/-- Every superclass in `𝒯.superclasses` has strictly positive cardinality. -/
theorem card_superclass_pos (𝒯 : AddSupercharacterTheory G)
    {K : Set G} (hK : K ∈ 𝒯.superclasses) :
    0 < Nat.card K := by
  have : Nonempty K := (𝒯.nonempty_of_mem_superclasses hK).to_subtype
  exact Nat.card_pos

/-- Every supercharacter block in `𝒯.supercharBlocks` has strictly positive cardinality. -/
theorem card_supercharBlock_pos (𝒯 : AddSupercharacterTheory G)
    {X : Set (AddChar G ℂ)} (hX : X ∈ 𝒯.supercharBlocks) :
    0 < Nat.card X := by
  have : Nonempty X := (𝒯.nonempty_of_mem_supercharBlocks hX).to_subtype
  exact Nat.card_pos

/-- The supercharacter blocks and superclasses of `𝒯` are in bijection. -/
theorem nonempty_equiv_supercharBlocks_superclasses (𝒯 : AddSupercharacterTheory G) :
    Nonempty (𝒯.supercharBlocks ≃ 𝒯.superclasses) :=
  Finite.card_eq.mp 𝒯.card_supercharBlocks_eq_card_superclasses

/-- Dual constancy condition on an additive supercharacter theory: for every block
`X ∈ 𝒯.supercharBlocks` and every superclass `K ∈ 𝒯.superclasses`, the superclass sum
`∑ k ∈ K, χ(k)` is independent of the choice of character `χ ∈ X`. -/
def IsDualConstant (𝒯 : AddSupercharacterTheory G) : Prop :=
  ∀ X ∈ 𝒯.supercharBlocks, ∀ K ∈ 𝒯.superclasses, ∀ χ₁ ∈ X, ∀ χ₂ ∈ X,
    ∑ k ∈ (Set.toFinite K).toFinset, χ₁ k = ∑ k ∈ (Set.toFinite K).toFinset, χ₂ k

@[simp]
theorem isDualConstant_iff (𝒯 : AddSupercharacterTheory G) :
    𝒯.IsDualConstant ↔
      ∀ X ∈ 𝒯.supercharBlocks, ∀ K ∈ 𝒯.superclasses, ∀ χ₁ ∈ X, ∀ χ₂ ∈ X,
        ∑ k ∈ (Set.toFinite K).toFinset, χ₁ k = ∑ k ∈ (Set.toFinite K).toFinset, χ₂ k :=
  Iff.rfl

/-- Symmetry condition on an additive supercharacter theory: every superclass `K ∈ 𝒯.superclasses`
is closed under negation (`-k ∈ K` for all `k ∈ K`, equivalently `-K = K`). -/
def IsSymmetric (𝒯 : AddSupercharacterTheory G) : Prop :=
  ∀ K ∈ 𝒯.superclasses, ∀ k ∈ K, -k ∈ K

@[simp]
theorem isSymmetric_iff (𝒯 : AddSupercharacterTheory G) :
    𝒯.IsSymmetric ↔ ∀ K ∈ 𝒯.superclasses, ∀ k ∈ K, -k ∈ K :=
  Iff.rfl

/-- A supercharacter theory is symmetric if and only if `-K = K` (or `K = -K`) for every superclass
`K ∈ 𝒯.superclasses`. -/
theorem isSymmetric_iff_neg_eq_self (𝒯 : AddSupercharacterTheory G) :
    𝒯.IsSymmetric ↔ ∀ K ∈ 𝒯.superclasses, -K = K := by
  refine ⟨fun h K hK ↦ ?_, fun h K hK k hk ↦ ?_⟩
  · ext x
    simp only [Set.mem_neg]
    exact ⟨fun hx ↦ neg_neg x ▸ h K hK (-x) hx, fun hx ↦ h K hK x hx⟩
  · have hmem : -k ∈ -K := Set.neg_mem_neg.mpr hk
    rwa [h K hK] at hmem

/-! ### Supercharacter evaluation and supercharacter table -/

/-- The constant value `σ_X(K)` of the block supercharacter `addSupercharacter X.1` on the
superclass `K.1`. -/
noncomputable def evalSupercharacter (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) : ℂ :=
  addSupercharacter X.1 (𝒯.nonempty_of_mem_superclasses K.2).some

/-- Definitional formula for `AddSupercharacterTheory.evalSupercharacter`. -/
theorem evalSupercharacter_def (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) :
    𝒯.evalSupercharacter X K =
      addSupercharacter X.1 (𝒯.nonempty_of_mem_superclasses K.2).some :=
  (rfl)

/-- Evaluating `𝒯.evalSupercharacter X K` agrees with `addSupercharacter X.1 g` for every
representative `g ∈ K.1`. -/
theorem evalSupercharacter_eq_of_mem (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) {g : G} (hg : g ∈ K.1) :
    𝒯.evalSupercharacter X K = addSupercharacter X.1 g :=
  𝒯.constant_on_superclasses X.1 X.2 K.1 K.2 _
    (𝒯.nonempty_of_mem_superclasses K.2).some_mem g hg

/-- At the zero superclass `{0}`, `evalSupercharacter X` equals `|X|`. -/
@[simp]
theorem evalSupercharacter_singleton_zero (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) :
    𝒯.evalSupercharacter X ⟨{0}, 𝒯.singleton_zero_mem_superclasses⟩ = (Nat.card X.1 : ℂ) := by
  rw [𝒯.evalSupercharacter_eq_of_mem X ⟨{0}, 𝒯.singleton_zero_mem_superclasses⟩
    (Set.mem_singleton (0 : G)), addSupercharacter_zero]

/-- The **supercharacter table** `S = (σ_X(K))_{X, K}` of `𝒯`. -/
noncomputable def table (𝒯 : AddSupercharacterTheory G) :
    Matrix 𝒯.supercharBlocks 𝒯.superclasses ℂ :=
  Matrix.of fun X K ↦ 𝒯.evalSupercharacter X K

/-- Definitional formula for `AddSupercharacterTheory.table`. -/
theorem table_def (𝒯 : AddSupercharacterTheory G) :
    𝒯.table = Matrix.of fun X K ↦ 𝒯.evalSupercharacter X K :=
  (rfl)

@[simp]
theorem table_apply (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) :
    𝒯.table X K = 𝒯.evalSupercharacter X K :=
  (rfl)

/-! ### Superclass functions, inner product formula, and supercharacter basis -/

/-- The `ℂ`-submodule `mathcal{S}` of **superclass functions** on `G`: complex-valued functions
`f : G → ℂ` that are constant on each superclass `K ∈ 𝒯.superclasses`. -/
def superclassFunctions (𝒯 : AddSupercharacterTheory G) : Submodule ℂ (G → ℂ) :=
  partitionFunctions 𝒯.superclasses

/-- Definitional characterization of `AddSupercharacterTheory.superclassFunctions`. -/
@[simp]
theorem mem_superclassFunctions_iff (𝒯 : AddSupercharacterTheory G) {f : G → ℂ} :
    f ∈ 𝒯.superclassFunctions ↔ ∀ K ∈ 𝒯.superclasses, ∀ g ∈ K, ∀ h ∈ K, f g = f h :=
  Iff.rfl

/-- Evaluation `f(K)` of a function `f : G → ℂ` at the canonical witness of a superclass `K`,
giving the common value of `f` on `K` whenever `f ∈ 𝒯.superclassFunctions`. -/
noncomputable def evalSuperclassFunction (𝒯 : AddSupercharacterTheory G)
    (f : G → ℂ) (K : 𝒯.superclasses) : ℂ :=
  f (𝒯.nonempty_of_mem_superclasses K.2).some

/-- Definitional formula for `AddSupercharacterTheory.evalSuperclassFunction`. -/
theorem evalSuperclassFunction_def (𝒯 : AddSupercharacterTheory G)
    (f : G → ℂ) (K : 𝒯.superclasses) :
    𝒯.evalSuperclassFunction f K = f (𝒯.nonempty_of_mem_superclasses K.2).some :=
  (rfl)

/-- For a superclass function `f ∈ 𝒯.superclassFunctions`, `𝒯.evalSuperclassFunction f K` equals
`f g` for every `g ∈ K.1`. -/
theorem evalSuperclassFunction_eq_of_mem (𝒯 : AddSupercharacterTheory G)
    {f : G → ℂ} (hf : f ∈ 𝒯.superclassFunctions) (K : 𝒯.superclasses) {g : G} (hg : g ∈ K.1) :
    𝒯.evalSuperclassFunction f K = f g :=
  hf K.1 K.2 _ (𝒯.nonempty_of_mem_superclasses K.2).some_mem g hg

/-- Every block supercharacter `addSupercharacter X.1` belongs to `𝒯.superclassFunctions`. -/
theorem addSupercharacter_mem_superclassFunctions (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) :
    addSupercharacter X.1 ∈ 𝒯.superclassFunctions :=
  𝒯.constant_on_superclasses X.1 X.2

@[simp]
theorem evalSuperclassFunction_addSupercharacter (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) :
    𝒯.evalSuperclassFunction (addSupercharacter X.1) K = 𝒯.evalSupercharacter X K :=
  (rfl)

/-- **Superclass inner-product formula**: for superclass functions `f₁, f₂ ∈ 𝒯.superclassFunctions`,
`⟨f₁, f₂⟩ = |G|⁻¹ * ∑ K, |K| * f₁(K) * conj(f₂(K))`. -/
theorem addGroupInner_eq_sum_superclasses (𝒯 : AddSupercharacterTheory G)
    [Fintype 𝒯.superclasses] {f₁ f₂ : G → ℂ}
    (hf₁ : f₁ ∈ 𝒯.superclassFunctions) (hf₂ : f₂ ∈ 𝒯.superclassFunctions) :
    addGroupInner f₁ f₂ =
      (Nat.card G : ℂ)⁻¹ *
        ∑ K : 𝒯.superclasses,
          (Nat.card K.1 : ℂ) * 𝒯.evalSuperclassFunction f₁ K *
            starRingEnd ℂ (𝒯.evalSuperclassFunction f₂ K) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [addGroupInner_def]
  congr 1
  have hsum := sum_eq_sum_partition 𝒯.isPartition_superclasses
    (fun g ↦ f₁ g * starRingEnd ℂ (f₂ g))
    (fun K ↦ 𝒯.evalSuperclassFunction f₁ K * starRingEnd ℂ (𝒯.evalSuperclassFunction f₂ K))
    (fun K g hg ↦ by
      rw [𝒯.evalSuperclassFunction_eq_of_mem hf₁ K hg,
        𝒯.evalSuperclassFunction_eq_of_mem hf₂ K hg])
  rw [hsum]
  exact Finset.sum_congr rfl fun K _ ↦ (mul_assoc _ _ _).symm

/-- **Orthogonality of block supercharacters**: for `X, Y : 𝒯.supercharBlocks`,
`⟨σ_X, σ_Y⟩ = |X| * δ_{X, Y}`. -/
theorem addGroupInner_addSupercharacter (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.supercharBlocks] (X Y : 𝒯.supercharBlocks) :
    addGroupInner (addSupercharacter X.1) (addSupercharacter Y.1) =
      if X = Y then (Nat.card X.1 : ℂ) else 0 := by
  by_cases hXY : X = Y
  · subst hXY
    rw [ite_eq_left rfl]
    exact addGroupInner_addSupercharacter_self X.1
  · rw [ite_eq_right hXY]
    have hdisj : Disjoint X.1 Y.1 :=
      𝒯.isPartition_supercharBlocks.pairwiseDisjoint X.2 Y.2 fun h ↦ hXY (Subtype.ext h)
    exact addGroupInner_addSupercharacter_of_disjoint hdisj

/-- The block supercharacters `{σ_X}_{X ∈ 𝒯.supercharBlocks}` are linearly independent over `ℂ`. -/
theorem linearIndependent_addSupercharacter (𝒯 : AddSupercharacterTheory G) :
    LinearIndependent ℂ (fun X : 𝒯.supercharBlocks ↦ addSupercharacter X.1) := by
  classical
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  rw [Fintype.linearIndependent_iff]
  intro c hc Y
  have hzero : addGroupInner (∑ X : 𝒯.supercharBlocks, c X • addSupercharacter X.1)
      (addSupercharacter Y.1) = 0 := by
    rw [hc, addGroupInner_zero_left]
  have hexp : addGroupInner (∑ X : 𝒯.supercharBlocks, c X • addSupercharacter X.1)
      (addSupercharacter Y.1) =
      ∑ X : 𝒯.supercharBlocks,
        c X * addGroupInner (addSupercharacter X.1) (addSupercharacter Y.1) := by
    let _ : Fintype G := Fintype.ofFinite G
    rw [addGroupInner_def]
    have hpt : ∀ g : G, (∑ X : 𝒯.supercharBlocks, c X • addSupercharacter X.1) g *
        starRingEnd ℂ (addSupercharacter Y.1 g) =
        ∑ X : 𝒯.supercharBlocks,
          c X * (addSupercharacter X.1 g * starRingEnd ℂ (addSupercharacter Y.1 g)) := fun g ↦ by
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun X _ ↦ by simp [mul_assoc]
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Nat.card G : ℂ)⁻¹, mul_assoc, ← addGroupInner_def]
  rw [hexp, Finset.sum_eq_single Y] at hzero
  · rw [𝒯.addGroupInner_addSupercharacter Y Y, ite_eq_left rfl] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right
      (Nat.cast_ne_zero.mpr (𝒯.card_supercharBlock_pos Y.2).ne')
  · intro X _ hXY
    rw [𝒯.addGroupInner_addSupercharacter X Y, ite_eq_right hXY, mul_zero]
  · intro hY
    exact absurd (Finset.mem_univ Y) hY

/-- Linear equivalence between `𝒯.superclassFunctions` and arbitrary functions
`𝒯.superclasses → ℂ`. -/
noncomputable def superclassFunctionsEquiv (𝒯 : AddSupercharacterTheory G) :
    𝒯.superclassFunctions ≃ₗ[ℂ] (𝒯.superclasses → ℂ) :=
  partitionFunctionsEquiv 𝒯.isPartition_superclasses

/-- Evaluating `𝒯.superclassFunctionsEquiv f` at `K` returns `f g` for any `g ∈ K.1`. -/
theorem superclassFunctionsEquiv_apply_of_mem (𝒯 : AddSupercharacterTheory G)
    (f : 𝒯.superclassFunctions) (K : 𝒯.superclasses) {g : G} (hg : g ∈ K.1) :
    𝒯.superclassFunctionsEquiv f K = f.1 g :=
  f.2 K.1 K.2 _ (𝒯.nonempty_of_mem_superclasses K.2).some_mem g hg

/-- Evaluating `𝒯.superclassFunctionsEquiv.symm c` at `g ∈ K.1` returns `c K`. -/
theorem superclassFunctionsEquiv_symm_apply_of_mem (𝒯 : AddSupercharacterTheory G)
    (c : 𝒯.superclasses → ℂ) (K : 𝒯.superclasses) {g : G} (hg : g ∈ K.1) :
    (𝒯.superclassFunctionsEquiv.symm c).1 g = c K := by
  have heq : (𝒯.isPartition_superclasses.2 g).choose = K.1 :=
    (𝒯.isPartition_superclasses.2 g).unique
      (𝒯.isPartition_superclasses.2 g).choose_spec.1 ⟨K.2, hg⟩
  exact congrArg c (Subtype.ext heq)

/-- The `ℂ`-dimension of the space `𝒯.superclassFunctions` equals the number of superclasses. -/
theorem finrank_superclassFunctions (𝒯 : AddSupercharacterTheory G) :
    Module.finrank ℂ 𝒯.superclassFunctions = Nat.card 𝒯.superclasses := by
  let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
  rw [LinearEquiv.finrank_eq 𝒯.superclassFunctionsEquiv, Module.finrank_pi_fintype]
  simp

/-- The supercharacters `{σ_X}_{X ∈ 𝒯.supercharBlocks}` form a `ℂ`-basis of the space
`𝒯.superclassFunctions` of superclass functions. -/
noncomputable def basisSupercharacter (𝒯 : AddSupercharacterTheory G) :
    Module.Basis 𝒯.supercharBlocks ℂ 𝒯.superclassFunctions :=
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  basisOfLinearIndependentOfCardEqFinrank'
    (fun X : 𝒯.supercharBlocks ↦
      ⟨addSupercharacter X.1, 𝒯.addSupercharacter_mem_superclassFunctions X⟩)
    (LinearIndependent.of_comp 𝒯.superclassFunctions.subtype 𝒯.linearIndependent_addSupercharacter)
    ((Nat.card_eq_fintype_card.symm.trans 𝒯.card_supercharBlocks_eq_card_superclasses).trans
      𝒯.finrank_superclassFunctions.symm)

@[simp]
theorem basisSupercharacter_apply (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (g : G) :
    (𝒯.basisSupercharacter X).1 g = addSupercharacter X.1 g := by
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  have h : ⇑𝒯.basisSupercharacter = fun Y : 𝒯.supercharBlocks ↦
      (⟨addSupercharacter Y.1, 𝒯.addSupercharacter_mem_superclassFunctions Y⟩ :
        𝒯.superclassFunctions) := by
    unfold basisSupercharacter
    exact coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  exact congrFun (congrArg Subtype.val (congrFun h X)) g

end Basic

end AddSupercharacterTheory

end Papers.arxiv_2609_30407
