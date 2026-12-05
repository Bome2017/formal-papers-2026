module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "Classification of binary,
   ternary and quaternary Hermitian LCD codes", arXiv:2610.30561 (v1),
   https://arxiv.org/abs/2610.30561. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Papers.arxiv_2610_30561.Projector

import Mathlib.FieldTheory.Finite.Basic

/-!
# Closure of a Linear Code and Monomial Equivalence via Graph Isomorphism

This file formalizes the closure construction `\widetilde{C}` and the reduction of monomial
equivalence of LCD codes over `𝔽_3` and `𝔽_4` to coloured digraph isomorphism from Section 3.1 of
Ishizuka (arXiv:2610.30561v1), including Lemma 3.1 (`lem:closure`, citing Sendrier–Simos 2013,
Propositions 6 and 7) and Example 3.2.

## Main definitions

* `Papers.«arxiv-2610.30561».closureLinearMap`, `Papers.«arxiv-2610.30561».closureCode`: the
  injective closure embedding `x ↦ (a x_i)_{(i, a) ∈ ι × Fˣ}` and the closure code `\widetilde{C}`.
* `Papers.«arxiv-2610.30561».closurePerm`, `Papers.«arxiv-2610.30561».IsBlockScalarPerm`,
  `Papers.«arxiv-2610.30561».blockScalarPermGroup`: coordinate permutations of `ι × Fˣ` induced by
  monomial maps, mapping blocks to blocks and acting by scalar multiplication on each block.
* `Papers.«arxiv-2610.30561».IsBlockScalarDigraphIso`,
  `Papers.«arxiv-2610.30561».ternaryClosureDigraph`,
  `Papers.«arxiv-2610.30561».quaternaryClosureDigraph`: block-scalar isomorphisms and the
  block-decorated closure projector digraphs for `q = 3` (block edges) and `q = 4` (directed
  3-cycles).
* `Papers.«arxiv-2610.30561».exampleC`, `Papers.«arxiv-2610.30561».exampleD`: the ternary `[3, 1]`
  LCD codes of Example 3.2.

## Main results

* `Papers.«arxiv-2610.30561».isBlockScalarPerm_iff`: intrinsic characterization of block-scalar
  permutations, together with the explicit graph-encoding characterizations for `ZMod 3`
  (`isBlockScalarPerm_zmod_three_iff`) and `𝔽_4` (`isBlockScalarPerm_quaternary_iff`).
* `Papers.«arxiv-2610.30561».closureCode_map_monomialEquiv` and
  `Papers.«arxiv-2610.30561».monomialGroupEquivBlockScalarPermGroup`: equivariance of the closure
  under the monomial group and the group isomorphism `Mon(n, q) ≃* blockScalarPermGroup`.
* `Papers.«arxiv-2610.30561».sesquilinearForm_closureVec_euclidean`,
  `Papers.«arxiv-2610.30561».sum_units_sq_ne_zero_iff`,
  `Papers.«arxiv-2610.30561».sesquilinearForm_closureVec_hermitian`,
  `Papers.«arxiv-2610.30561».sum_units_norm_ne_zero_iff`,
  `Papers.«arxiv-2610.30561».galoisHull_closureCode`,
  `Papers.«arxiv-2610.30561».isGaloisLCD_closureCode_iff`,
  `Papers.«arxiv-2610.30561».closureCode_le_galoisDual`: **Lemma 3.1 (`lem:closure`)**.
* `Papers.«arxiv-2610.30561».isMonomialEquivalent_iff_closureProjectorDigraph_blockScalarIso` and
  `Papers.«arxiv-2610.30561».monomialAutEquivClosureDigraphAut`: reduction of monomial equivalence
  and `Aut(C)` to the closure projector digraph.
* **Example 3.2**: verification that `exampleC` and `exampleD` are monomially equivalent but not
  permutation equivalent ternary `[3, 1]` LCD codes, their exact projectors `Π_C` and `Π_D`, and
  the explicit transposition equating their closures.
-/

public section

noncomputable section

open Matrix Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Closure linear map and closure code -/

section ClosureDef

variable (F ι : Type*) [Field F]

/-- The closure linear map `(ι → F) →ₗ[F] (ι × Fˣ → F)` sending a vector `x` to
`\widetilde{x} = (a * x_i)_{(i, a) ∈ ι × Fˣ}` (Section 3.1). -/
def closureLinearMap : (ι → F) →ₗ[F] (ι × Fˣ → F) where
  toFun x p := (p.2 : F) * x p.1
  map_add' x y := by ext p; simp [mul_add]
  map_smul' c x := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable {F ι}

@[simp]
theorem closureLinearMap_apply (x : ι → F) (p : ι × Fˣ) :
    closureLinearMap F ι x p = (p.2 : F) * x p.1 := by rfl

/-- The closure linear map is injective (recovering `x i` at coordinate `(i, 1)`). -/
theorem closureLinearMap_injective : Function.Injective (closureLinearMap F ι) := by
  intro x y h
  ext i
  simpa using congrFun h (i, 1)

/-- The closure code `\widetilde{C} ⊆ F^{ι × Fˣ}` of a linear code `C ⊆ F^ι` (Section 3.1). -/
def closureCode (C : LinearCode F ι) : LinearCode F (ι × Fˣ) :=
  C.map (closureLinearMap F ι)

@[simp]
theorem mem_closureCode {C : LinearCode F ι} {y : ι × Fˣ → F} :
    y ∈ closureCode C ↔ ∃ x ∈ C, closureLinearMap F ι x = y := Iff.rfl

theorem closureLinearMap_mem_closureCode_iff {C : LinearCode F ι} {x : ι → F} :
    closureLinearMap F ι x ∈ closureCode C ↔ x ∈ C :=
  ⟨fun ⟨_, hx', hx⟩ ↦ closureLinearMap_injective hx ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Taking the closure is injective on linear codes. -/
theorem closureCode_injective : Function.Injective (closureCode (F := F) (ι := ι)) := by
  intro C D h
  ext x
  rw [← closureLinearMap_mem_closureCode_iff, h, closureLinearMap_mem_closureCode_iff]

/-- The closure code has the same dimension as the original code. -/
theorem finrank_closureCode (C : LinearCode F ι) :
    Module.finrank F (closureCode C) = Module.finrank F C :=
  (Submodule.equivMapOfInjective (closureLinearMap F ι)
    closureLinearMap_injective C).finrank_eq.symm

end ClosureDef

/-! ### 2. Block-scalar permutations and monomial action on closures -/

section BlockScalarPerm

variable {F ι : Type*} [Field F]

/-- The coordinate permutation `(i, a) ↦ (e i, (u i)⁻¹ * a)` of `ι × Fˣ` induced by a monomial
map `(u, e)`: it sends `(i, u i * b)` to `(e i, b)`. -/
def closurePerm (u : ι → Fˣ) (e : Equiv.Perm ι) : Equiv.Perm (ι × Fˣ) where
  toFun p := (e p.1, (u p.1)⁻¹ * p.2)
  invFun q := (e.symm q.1, u (e.symm q.1) * q.2)
  left_inv p := by simp
  right_inv q := by simp

@[simp]
theorem closurePerm_apply (u : ι → Fˣ) (e : Equiv.Perm ι) (i : ι) (a : Fˣ) :
    closurePerm u e (i, a) = (e i, (u i)⁻¹ * a) := by rfl

@[simp]
theorem closurePerm_symm_apply (u : ι → Fˣ) (e : Equiv.Perm ι) (j : ι) (b : Fˣ) :
    (closurePerm u e).symm (j, b) = (e.symm j, u (e.symm j) * b) := by rfl

@[simp]
theorem closurePerm_one_refl : closurePerm (1 : ι → Fˣ) (Equiv.refl ι) = 1 := by
  ext ⟨i, a⟩ <;> simp

theorem closurePerm_mul (u v : ι → Fˣ) (e d : Equiv.Perm ι) :
    closurePerm u e * closurePerm v d =
      closurePerm (fun i ↦ v i * u (d i)) (d.trans e) := by
  ext ⟨i, a⟩
  · rfl
  · simp [Equiv.Perm.mul_apply, mul_assoc, mul_comm]

theorem closurePerm_inv (u : ι → Fˣ) (e : Equiv.Perm ι) :
    (closurePerm u e)⁻¹ = closurePerm (fun j ↦ (u (e.symm j))⁻¹) e.symm := by
  ext ⟨j, b⟩ <;> simp [Equiv.Perm.inv_def]

/-- `closurePerm` recovers `(u, e)` uniquely. -/
theorem closurePerm_injective {u₁ u₂ : ι → Fˣ} {e₁ e₂ : Equiv.Perm ι}
    (h : closurePerm u₁ e₁ = closurePerm u₂ e₂) :
    u₁ = u₂ ∧ e₁ = e₂ := by
  refine ⟨funext fun i ↦ ?_, Equiv.ext fun i ↦ ?_⟩
  · simpa using congrArg Prod.snd (congrFun (congrArg DFunLike.coe h) (i, 1))
  · exact congrArg Prod.fst (congrFun (congrArg DFunLike.coe h) (i, 1))

/-- A permutation of `ι × Fˣ` is a *block-scalar permutation* if it has the form
`(i, a) ↦ (e i, (u i)⁻¹ * a)` for some `u : ι → Fˣ` and `e : Equiv.Perm ι`. -/
def IsBlockScalarPerm (π : Equiv.Perm (ι × Fˣ)) : Prop :=
  ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ i a, π (i, a) = (e i, (u i)⁻¹ * a)

theorem isBlockScalarPerm_iff_exists_closurePerm (π : Equiv.Perm (ι × Fˣ)) :
    IsBlockScalarPerm π ↔ ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), closurePerm u e = π := by
  constructor
  · rintro ⟨u, e, h⟩
    exact ⟨u, e, Equiv.ext fun ⟨i, a⟩ ↦ (h i a).symm⟩
  · rintro ⟨u, e, rfl⟩
    exact ⟨u, e, fun _ _ ↦ rfl⟩

theorem isBlockScalarPerm_closurePerm (u : ι → Fˣ) (e : Equiv.Perm ι) :
    IsBlockScalarPerm (closurePerm u e) :=
  ⟨u, e, fun _ _ ↦ rfl⟩

/-- **Intrinsic characterization of block-scalar permutations** (Section 3.1): a permutation `π`
of `ι × Fˣ` is block-scalar if and only if it maps blocks `{(i, a) : a ∈ Fˣ}` to blocks and acts on
each block by multiplication by a scalar. -/
theorem isBlockScalarPerm_iff (π : Equiv.Perm (ι × Fˣ)) :
    IsBlockScalarPerm π ↔
      (∀ i a b, (π (i, a)).1 = (π (i, b)).1) ∧
      (∀ i a b, (π (i, a * b)).2 = (π (i, a)).2 * b) := by
  constructor
  · rintro ⟨u, e, h⟩
    exact ⟨fun i a b ↦ by simp [h], fun i a b ↦ by simp [h, mul_assoc]⟩
  · rintro ⟨hblock, hscal⟩
    let f : ι → ι := fun i ↦ (π (i, 1)).1
    have hf_bij : Function.Bijective f := by
      refine ⟨fun i₁ i₂ hEq ↦ ?_, fun j ↦ ⟨(π.symm (j, 1)).1, ?_⟩⟩
      · have hunit : ∀ i : ι, π (i, (π (i, 1)).2⁻¹) = (f i, 1) := fun i ↦
          Prod.ext (hblock i _ 1) (by simpa using hscal i 1 (π (i, 1)).2⁻¹)
        have h12 : π (i₁, (π (i₁, 1)).2⁻¹) = π (i₂, (π (i₂, 1)).2⁻¹) := by
          rw [hunit i₁, hunit i₂, hEq]
        exact congrArg Prod.fst (π.injective h12)
      · change (π ((π.symm (j, 1)).1, 1)).1 = j
        rw [hblock _ 1 (π.symm (j, 1)).2, Prod.mk.eta, Equiv.apply_symm_apply]
    refine ⟨fun i ↦ (π (i, 1)).2⁻¹, Equiv.ofBijective f hf_bij, fun i a ↦ ?_⟩
    exact Prod.ext (hblock i a 1) (by simpa using hscal i 1 a)

/-- Equivariance of `closureLinearMap` under monomial maps: applying `monomialEquiv u e` before
taking the closure equals permuting the closure coordinates by `closurePerm u e`. -/
theorem closureLinearMap_monomialEquiv (u : ι → Fˣ) (e : Equiv.Perm ι) (x : ι → F) :
    closureLinearMap F ι (monomialEquiv u e x) =
      LinearEquiv.funCongrLeft F F (closurePerm u e).symm (closureLinearMap F ι x) := by
  ext ⟨j, b⟩
  simp only [closureLinearMap_apply, monomialEquiv_apply, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, closurePerm_symm_apply, Units.val_mul]
  ring

/-- **Monomial action on closure codes** (Section 3.1): `\widetilde{Cg}` is obtained from
`\widetilde{C}` by the block-scalar coordinate permutation `closurePerm u e`. -/
theorem closureCode_map_monomialEquiv (C : LinearCode F ι) (u : ι → Fˣ) (e : Equiv.Perm ι) :
    closureCode (C.map (monomialEquiv u e : (ι → F) →ₗ[F] (ι → F))) =
      (closureCode C).map
        (LinearEquiv.funCongrLeft F F (closurePerm u e).symm :
          (ι × Fˣ → F) →ₗ[F] (ι × Fˣ → F)) := by
  ext y
  simp only [mem_closureCode, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨closureLinearMap F ι x, ⟨x, hx, rfl⟩, (closureLinearMap_monomialEquiv u e x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨monomialEquiv u e x, ⟨x, hx, rfl⟩, closureLinearMap_monomialEquiv u e x⟩

end BlockScalarPerm

section BlockScalarPermGroup

/-- The subgroup of block-scalar permutations in `Equiv.Perm (ι × Fˣ)`. -/
def blockScalarPermGroup (F ι : Type*) [Field F] : Subgroup (Equiv.Perm (ι × Fˣ)) where
  carrier := {π | IsBlockScalarPerm π}
  one_mem' := ⟨1, Equiv.refl ι, fun _ _ ↦ by simp⟩
  mul_mem' := by
    rintro π₁ π₂ h₁ h₂
    change IsBlockScalarPerm π₁ at h₁
    change IsBlockScalarPerm π₂ at h₂
    change IsBlockScalarPerm (π₁ * π₂)
    rw [isBlockScalarPerm_iff_exists_closurePerm] at h₁ h₂ ⊢
    rcases h₁ with ⟨u, e, rfl⟩
    rcases h₂ with ⟨v, d, rfl⟩
    exact ⟨fun i ↦ v i * u (d i), d.trans e, (closurePerm_mul u v e d).symm⟩
  inv_mem' := by
    rintro π h
    change IsBlockScalarPerm π at h
    change IsBlockScalarPerm π⁻¹
    rw [isBlockScalarPerm_iff_exists_closurePerm] at h ⊢
    rcases h with ⟨u, e, rfl⟩
    exact ⟨fun j ↦ (u (e.symm j))⁻¹, e.symm, (closurePerm_inv u e).symm⟩

variable {F ι : Type*} [Field F]

@[simp]
theorem mem_blockScalarPermGroup {π : Equiv.Perm (ι × Fˣ)} :
    π ∈ blockScalarPermGroup F ι ↔ IsBlockScalarPerm π := Iff.rfl

theorem closurePerm_mem_blockScalarPermGroup (u : ι → Fˣ) (e : Equiv.Perm ι) :
    closurePerm u e ∈ blockScalarPermGroup F ι :=
  isBlockScalarPerm_closurePerm u e

private theorem monomialEquiv_injective {u₁ u₂ : ι → Fˣ} {e₁ e₂ : Equiv.Perm ι}
    (h : monomialEquiv u₁ e₁ = monomialEquiv u₂ e₂) :
    u₁ = u₂ ∧ e₁ = e₂ := by
  classical
  have he : e₁ = e₂ := by
    ext i
    have hi := congrFun (congrArg (fun f : (ι → F) ≃ₗ[F] (ι → F) ↦ f (Pi.single i 1)) h) (e₁ i)
    simp only [monomialEquiv_apply, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one] at hi
    by_contra hne
    have hne' : e₂.symm (e₁ i) ≠ i := fun heq ↦ hne (by simpa using congrArg e₂ heq)
    rw [Pi.single_eq_of_ne hne', mul_zero] at hi
    exact (u₁ i).ne_zero hi
  subst he
  refine ⟨funext fun i ↦ Units.ext ?_, rfl⟩
  have hi := congrFun (congrArg (fun f : (ι → F) ≃ₗ[F] (ι → F) ↦ f (Pi.single i 1)) h) (e₁ i)
  simpa [monomialEquiv_apply] using hi

private def monomialToBlockScalar (f : monomialGroup F ι) : blockScalarPermGroup F ι :=
  let h := mem_monomialGroup.mp f.2
  ⟨closurePerm (Classical.choose h) (Classical.choose (Classical.choose_spec h)),
    closurePerm_mem_blockScalarPermGroup _ _⟩

private def blockScalarToMonomial (π : blockScalarPermGroup F ι) : monomialGroup F ι :=
  let h := (isBlockScalarPerm_iff_exists_closurePerm π.1).mp π.2
  ⟨monomialEquiv (Classical.choose h) (Classical.choose (Classical.choose_spec h)),
    monomialEquiv_mem_monomialGroup _ _⟩

private theorem monomialToBlockScalar_eq (u : ι → Fˣ) (e : Equiv.Perm ι) :
    monomialToBlockScalar ⟨monomialEquiv u e, monomialEquiv_mem_monomialGroup u e⟩ =
      ⟨closurePerm u e, closurePerm_mem_blockScalarPermGroup u e⟩ := by
  apply Subtype.ext
  change closurePerm _ _ = closurePerm u e
  have hspec := Classical.choose_spec
    (Classical.choose_spec (mem_monomialGroup.mp (monomialEquiv_mem_monomialGroup u e)))
  obtain ⟨hu, he⟩ := monomialEquiv_injective hspec
  exact congrArg₂ closurePerm hu he

private theorem blockScalarToMonomial_eq (u : ι → Fˣ) (e : Equiv.Perm ι) :
    blockScalarToMonomial ⟨closurePerm u e, closurePerm_mem_blockScalarPermGroup u e⟩ =
      ⟨monomialEquiv u e, monomialEquiv_mem_monomialGroup u e⟩ := by
  apply Subtype.ext
  change monomialEquiv _ _ = monomialEquiv u e
  have hspec := Classical.choose_spec
    (Classical.choose_spec ((isBlockScalarPerm_iff_exists_closurePerm (closurePerm u e)).mp
      (closurePerm_mem_blockScalarPermGroup u e)))
  obtain ⟨hu, he⟩ := closurePerm_injective hspec
  exact congrArg₂ monomialEquiv hu he

/-- The canonical group isomorphism between `monomialGroup F ι` and `blockScalarPermGroup F ι`,
sending `monomialEquiv u e` to `closurePerm u e`. -/
def monomialGroupEquivBlockScalarPermGroup :
    monomialGroup F ι ≃* blockScalarPermGroup F ι where
  toFun := monomialToBlockScalar
  invFun := blockScalarToMonomial
  left_inv f := by
    rcases f with ⟨f, hf⟩
    obtain ⟨u, e, rfl⟩ := mem_monomialGroup.mp hf
    rw [monomialToBlockScalar_eq, blockScalarToMonomial_eq]
  right_inv π := by
    rcases π with ⟨π, hπ⟩
    obtain ⟨u, e, rfl⟩ := (isBlockScalarPerm_iff_exists_closurePerm π).mp hπ
    rw [blockScalarToMonomial_eq, monomialToBlockScalar_eq]
  map_mul' f g := by
    rcases f with ⟨f, hf⟩
    rcases g with ⟨g, hg⟩
    obtain ⟨u, e, rfl⟩ := mem_monomialGroup.mp hf
    obtain ⟨v, d, rfl⟩ := mem_monomialGroup.mp hg
    have hmul : (⟨monomialEquiv u e, hf⟩ : monomialGroup F ι) * ⟨monomialEquiv v d, hg⟩ =
        ⟨monomialEquiv (fun i ↦ v i * u (d i)) (d.trans e),
          monomialEquiv_mem_monomialGroup _ _⟩ :=
      Subtype.ext (by rw [Subgroup.coe_mul, LinearEquiv.mul_eq_trans, monomialEquiv_trans])
    rw [hmul, monomialToBlockScalar_eq, monomialToBlockScalar_eq, monomialToBlockScalar_eq]
    exact Subtype.ext (closurePerm_mul u v e d).symm

@[simp]
theorem monomialGroupEquivBlockScalarPermGroup_apply (u : ι → Fˣ) (e : Equiv.Perm ι) :
    (monomialGroupEquivBlockScalarPermGroup
      ⟨monomialEquiv u e, monomialEquiv_mem_monomialGroup u e⟩ : Equiv.Perm (ι × Fˣ)) =
      closurePerm u e :=
  congrArg Subtype.val (monomialToBlockScalar_eq u e)

@[simp]
theorem monomialGroupEquivBlockScalarPermGroup_symm_apply (u : ι → Fˣ) (e : Equiv.Perm ι) :
    (monomialGroupEquivBlockScalarPermGroup.symm
      ⟨closurePerm u e, closurePerm_mem_blockScalarPermGroup u e⟩ : (ι → F) ≃ₗ[F] (ι → F)) =
      monomialEquiv u e :=
  congrArg Subtype.val (blockScalarToMonomial_eq u e)

private theorem zmod_three_units_eq_one_or_neg_one (x : (ZMod 3)ˣ) : x = 1 ∨ x = -1 := by
  have h : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = -1 := by decide
  rcases h (x : ZMod 3) x.ne_zero with h1 | h2
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext h2)

/-- **Graph-encoding characterization for `q = 3`** (Section 3.1): over `𝔽_3`, a permutation of
`ι × (ZMod 3)ˣ` is block-scalar if and only if it preserves blocks, i.e. joining the two vertices
of each block by an edge suffices. -/
theorem isBlockScalarPerm_zmod_three_iff (π : Equiv.Perm (ι × (ZMod 3)ˣ)) :
    IsBlockScalarPerm π ↔ ∀ i a b, (π (i, a)).1 = (π (i, b)).1 := by
  rw [isBlockScalarPerm_iff]
  refine ⟨fun h ↦ h.1, fun hblock ↦ ⟨hblock, fun i a b ↦ ?_⟩⟩
  rcases zmod_three_units_eq_one_or_neg_one b with rfl | rfl
  · simp
  · have hne : (i, a * -1) ≠ (i, a) := fun heq ↦ by
      have ha : a * -1 = a := congrArg Prod.snd heq
      have hneg : (-1 : (ZMod 3)ˣ) = 1 := by simpa using congrArg (fun t ↦ a⁻¹ * t) ha
      exact absurd (congrArg Units.val hneg) (by decide)
    have hsnd : (π (i, a * -1)).2 ≠ (π (i, a)).2 := fun heq ↦
      hne (π.injective (Prod.ext (hblock i (a * -1) a) heq))
    rcases zmod_three_units_eq_one_or_neg_one (π (i, a * -1)).2 with h1 | h1 <;>
      rcases zmod_three_units_eq_one_or_neg_one (π (i, a)).2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hsnd
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp
    · exact absurd (h1.trans h2.symm) hsnd

/-- **Graph-encoding characterization for `q = 4`** (Section 3.1): over `𝔽_4` with primitive element
`ω` (`ω² + ω + 1 = 0`), a permutation of `ι × Fˣ` is block-scalar if and only if it preserves the
directed 3-cycles `(i, a) → (i, ω a)` in every block. -/
theorem isBlockScalarPerm_quaternary_iff [Finite F] [CharP F 2] (hF : Nat.card F = 4)
    (ω : Fˣ) (hω : (ω : F) ^ 2 + (ω : F) + 1 = 0) (π : Equiv.Perm (ι × Fˣ)) :
    IsBlockScalarPerm π ↔ ∀ i a, π (i, ω * a) = ((π (i, a)).1, ω * (π (i, a)).2) := by
  classical
  let _ := Fintype.ofFinite F
  have hcardF : Fintype.card F = 4 := by simpa [Nat.card_eq_fintype_card] using hF
  have hcardU : Fintype.card Fˣ = 3 := by rw [Fintype.card_units, hcardF]
  have h11 : (1 : F) + 1 = 0 := by
    simpa [one_add_one_eq_two] using CharP.cast_eq_zero F 2
  have hωne1 : ω ≠ 1 := fun h ↦ by
    have hval : (ω : F) = 1 := congrArg Units.val h
    rw [hval] at hω
    exact one_ne_zero (by linear_combination hω - h11)
  have hω2ne1 : ω ^ 2 ≠ 1 := fun h ↦ by
    have hval : (ω : F) ^ 2 = 1 := by simpa using congrArg Units.val h
    rw [hval] at hω
    exact ω.ne_zero (by linear_combination hω - h11)
  have hω2neω : ω ^ 2 ≠ ω := fun h ↦
    hωne1 (by simpa [sq] using congrArg (fun t ↦ ω⁻¹ * t) h)
  have hmem : ∀ b : Fˣ, b = 1 ∨ b = ω ∨ b = ω ^ 2 := by
    have hsub : ({1, ω, ω ^ 2} : Finset Fˣ) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
        hcardU]
      · simp [hω2neω.symm]
      · simp [hωne1.symm, hω2ne1.symm]
    intro b
    simpa using (hsub.symm ▸ Finset.mem_univ b : b ∈ ({1, ω, ω ^ 2} : Finset Fˣ))
  rw [isBlockScalarPerm_iff]
  constructor
  · rintro ⟨hblock, hscal⟩ i a
    exact Prod.ext (hblock i (ω * a) a) (by rw [mul_comm ω a, hscal i a ω, mul_comm])
  · intro hcyc
    have hgen : ∀ i a b, π (i, b * a) = ((π (i, a)).1, b * (π (i, a)).2) := by
      intro i a b
      rcases hmem b with rfl | rfl | rfl
      · simp
      · exact hcyc i a
      · rw [sq, mul_assoc, hcyc i (ω * a), hcyc i a]
        simp [mul_assoc]
    refine ⟨fun i a b ↦ ?_, fun i a b ↦ by simpa [mul_comm] using congrArg Prod.snd (hgen i a b)⟩
    have ha := congrArg Prod.fst (hgen i 1 a)
    have hb := congrArg Prod.fst (hgen i 1 b)
    simp only [mul_one] at ha hb
    exact ha.trans hb.symm

end BlockScalarPermGroup

/-! ### 3. Lemma 3.1 (`lem:closure`, Sendrier–Simos Props. 6 and 7) -/

section Lemma31

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- General inner-product scaling formula for the closure under any field automorphism `σ`:
`⟨\widetilde{x}, \widetilde{y}⟩_σ = (∑_{a ∈ Fˣ} a * σ(a)) * ⟨x, y⟩_σ`. -/
theorem sesquilinearForm_closureLinearMap [Fintype ι] (σ : F ≃+* F) (x y : ι → F) :
    (σ : F →+* F).sesquilinearForm (closureLinearMap F ι x) (closureLinearMap F ι y) =
      (∑ a : Fˣ, (a : F) * σ (a : F)) * (σ : F →+* F).sesquilinearForm x y := by
  simp only [RingHom.sesquilinearForm_apply, RingEquiv.coe_toRingHom, closureLinearMap_apply,
    map_mul, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- If `IsUnitaryMonomial σ` fails over a finite field `F`, then `∑_{a ∈ Fˣ} a * σ(a) = 0`. -/
theorem sum_units_mul_map_eq_zero_of_not_isUnitaryMonomial {σ : F ≃+* F}
    (h : ¬ IsUnitaryMonomial σ) :
    ∑ a : Fˣ, (a : F) * σ (a : F) = 0 := by
  rw [isUnitaryMonomial_def, not_forall] at h
  obtain ⟨b, hb⟩ := h
  set s : F := ∑ a : Fˣ, (a : F) * σ (a : F)
  have hmul : ((b : F) * σ (b : F)) * s = s := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun a ↦ ?_
    simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul]
    ring
  have hsub : ((b : F) * σ (b : F) - 1) * s = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hb)

/-- **Lemma 3.1 (1), inner-product formula**: for the Euclidean inner product on `F^ι`,
`⟨\widetilde{x}, \widetilde{y}⟩_E = (∑_{a ∈ Fˣ} a^2) * ⟨x, y⟩_E`. -/
theorem sesquilinearForm_closureVec_euclidean [Fintype ι] (x y : ι → F) :
    ∑ p : ι × Fˣ, closureLinearMap F ι x p * closureLinearMap F ι y p =
      (∑ a : Fˣ, (a : F) ^ 2) * ∑ i : ι, x i * y i := by
  have h := sesquilinearForm_closureLinearMap (RingEquiv.refl F) x y
  rw [RingHom.sesquilinearForm_apply, RingHom.sesquilinearForm_apply] at h
  simpa [sq] using h

/-- **Lemma 3.1 (1), non-vanishing criterion**: over a finite field `F`,
`∑_{a ∈ Fˣ} a^2 ≠ 0` if and only if `|F| = 2` or `|F| = 3`. -/
theorem sum_units_sq_ne_zero_iff :
    (∑ a : Fˣ, (a : F) ^ 2) ≠ 0 ↔ Fintype.card F = 2 ∨ Fintype.card F = 3 := by
  constructor
  · intro hne
    by_contra h
    have h0 := sum_units_mul_map_eq_zero_of_not_isUnitaryMonomial
      (mt isUnitaryMonomial_refl_iff_card.mp h)
    simp only [RingEquiv.refl_apply, ← sq] at h0
    exact hne h0
  · intro hcard
    have hU : IsUnitaryMonomial (RingEquiv.refl F) :=
      isUnitaryMonomial_refl_iff_card.mpr hcard
    have hsum : ∑ a : Fˣ, (a : F) ^ 2 = (Fintype.card Fˣ : F) := by
      have h1 : ∀ a : Fˣ, (a : F) ^ 2 = 1 := fun a ↦ by
        simpa [sq] using (isUnitaryMonomial_def _).mp hU a
      simp [h1]
    rw [hsum, Fintype.card_units]
    rcases hcard with h2 | h3
    · rw [h2]; simp
    · rw [h3]
      intro h2zero
      obtain ⟨n, hp, hcardp⟩ := FiniteField.card F (ringChar F)
      have hdvd : ringChar F ∣ 2 :=
        (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa using h2zero)
      have hp2 : ringChar F = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
      rw [hp2, h3] at hcardp
      have h2dvd : 2 ∣ 3 := hcardp ▸ dvd_pow_self 2 n.ne_zero
      omega

/-- **Lemma 3.1 (2), inner-product formula**: for the Hermitian inner product on `F^ι` (`|F| = p²`),
`⟨\widetilde{x}, \widetilde{y}⟩_H = (∑_{a ∈ Fˣ} a^{p+1}) * ⟨x, y⟩_H`. -/
theorem sesquilinearForm_closureVec_hermitian [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP F p]
    (x y : ι → F) :
    ∑ q : ι × Fˣ, closureLinearMap F ι x q * frobeniusEquiv F p (closureLinearMap F ι y q) =
      (∑ a : Fˣ, (a : F) ^ (p + 1)) * ∑ i : ι, x i * frobeniusEquiv F p (y i) := by
  have h := sesquilinearForm_closureLinearMap (frobeniusEquiv F p) x y
  rw [RingHom.sesquilinearForm_apply, RingHom.sesquilinearForm_apply] at h
  have hpow : ∀ a : Fˣ, (a : F) * frobeniusEquiv F p (a : F) = (a : F) ^ (p + 1) := fun a ↦ by
    change (a : F) * (a : F) ^ p = (a : F) ^ (p + 1)
    rw [pow_succ']
  simp only [RingEquiv.coe_toRingHom, hpow] at h
  exact h

/-- **Lemma 3.1 (2), non-vanishing criterion**: over a finite field `F` of cardinality `p²`,
`∑_{a ∈ Fˣ} a^{p+1} ≠ 0` if and only if `p = 2`. -/
theorem sum_units_norm_ne_zero_iff {p : ℕ} [Fact p.Prime] [CharP F p]
    (hF : Fintype.card F = p ^ 2) :
    (∑ a : Fˣ, (a : F) ^ (p + 1)) ≠ 0 ↔ p = 2 := by
  have hpow : ∀ a : Fˣ, (a : F) * frobeniusEquiv F p (a : F) = (a : F) ^ (p + 1) := fun a ↦ by
    change (a : F) * (a : F) ^ p = (a : F) ^ (p + 1)
    rw [pow_succ']
  constructor
  · intro hne
    by_contra hp
    have h0 := sum_units_mul_map_eq_zero_of_not_isUnitaryMonomial
      (mt (isUnitaryMonomial_frobenius_iff_eq_two hF).mp hp)
    simp only [hpow] at h0
    exact hne h0
  · rintro rfl
    have hU : IsUnitaryMonomial (frobeniusEquiv F 2) :=
      isUnitaryMonomial_quaternary (by simpa [Nat.card_eq_fintype_card] using hF)
    have hsum : ∑ a : Fˣ, (a : F) ^ (2 + 1) = (Fintype.card Fˣ : F) := by
      have h1 : ∀ a : Fˣ, (a : F) ^ (2 + 1) = 1 := fun a ↦ by
        rw [← hpow a]
        exact (isUnitaryMonomial_def _).mp hU a
      simp [h1]
    rw [hsum, Fintype.card_units, hF]
    have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hthree : ((2 ^ 2 - 1 : ℕ) : F) = 1 := by
      have h3 : ((2 ^ 2 - 1 : ℕ) : F) = 2 + 1 := by norm_num
      rw [h3, htwo, zero_add]
    rw [hthree]
    exact one_ne_zero

/-- **Lemma 3.1, hull preservation**: whenever `∑_{a ∈ Fˣ} a * σ(a) ≠ 0` (i.e. binary and ternary
Euclidean and quaternary Hermitian codes), `Hull_σ(\widetilde{C}) = \widetilde{Hull_σ(C)}`. -/
theorem galoisHull_closureCode [Fintype ι] {σ : F ≃+* F}
    (hs : ∑ a : Fˣ, (a : F) * σ (a : F) ≠ 0) (C : LinearCode F ι) :
    galoisHull σ (closureCode C) = closureCode (galoisHull σ C) := by
  ext y
  rw [mem_galoisHull, mem_closureCode, mem_closureCode]
  constructor
  · rintro ⟨⟨x, hxC, rfl⟩, hdual⟩
    refine ⟨x, mem_galoisHull.mpr ⟨hxC, ?_⟩, rfl⟩
    rw [RingEquiv.mem_galoisDual] at hdual ⊢
    intro w hwC
    have h0 : ∑ p, closureLinearMap F ι w p * σ (closureLinearMap F ι x p) = 0 :=
      hdual (closureLinearMap F ι w) ⟨w, hwC, rfl⟩
    have h1 :
        (σ : F →+* F).sesquilinearForm (closureLinearMap F ι w) (closureLinearMap F ι x) = 0 := by
      simpa [RingHom.sesquilinearForm_apply] using h0
    rw [sesquilinearForm_closureLinearMap] at h1
    simpa [RingHom.sesquilinearForm_apply] using (mul_eq_zero.mp h1).resolve_left hs
  · rintro ⟨x, hxHull, rfl⟩
    obtain ⟨hxC, hxDual⟩ := mem_galoisHull.mp hxHull
    refine ⟨⟨x, hxC, rfl⟩, ?_⟩
    rw [RingEquiv.mem_galoisDual] at hxDual ⊢
    rintro _ ⟨w, hwC, rfl⟩
    have hw0 : (σ : F →+* F).sesquilinearForm w x = 0 := by
      simpa [RingHom.sesquilinearForm_apply] using hxDual w hwC
    have h1 := sesquilinearForm_closureLinearMap σ w x
    rw [hw0, mul_zero] at h1
    simpa [RingHom.sesquilinearForm_apply] using h1

/-- **Lemma 3.1, LCD preservation**: whenever `∑_{a ∈ Fˣ} a * σ(a) ≠ 0`, `\widetilde{C}` is `σ`-LCD
if and only if `C` is `σ`-LCD. -/
theorem isGaloisLCD_closureCode_iff [Fintype ι] {σ : F ≃+* F}
    (hs : ∑ a : Fˣ, (a : F) * σ (a : F) ≠ 0) (C : LinearCode F ι) :
    IsGaloisLCD σ (closureCode C) ↔ IsGaloisLCD σ C := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, isGaloisLCD_iff_galoisHull_eq_bot,
    galoisHull_closureCode hs, closureCode, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h x hx
    exact closureLinearMap_injective (by simpa using h _ (Submodule.mem_map_of_mem hx))
  · intro h y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [h x hx, map_zero]

/-- **Lemma 3.1, self-orthogonality in all other cases**: whenever `∑_{a ∈ Fˣ} a * σ(a) = 0`
(Euclidean with `q ≥ 4`, Hermitian with `p ≥ 3`), the closure `\widetilde{C}` of every code `C`
is self-orthogonal (`\widetilde{C} ≤ \widetilde{C}^⊥`). -/
theorem closureCode_le_galoisDual [Fintype ι] {σ : F ≃+* F}
    (hs : ∑ a : Fˣ, (a : F) * σ (a : F) = 0) (C : LinearCode F ι) :
    closureCode C ≤ σ.galoisDual (closureCode C) := by
  rintro _ ⟨x, _, rfl⟩
  rw [RingEquiv.mem_galoisDual]
  rintro _ ⟨w, _, rfl⟩
  have h1 := sesquilinearForm_closureLinearMap σ w x
  rw [hs, zero_mul] at h1
  simpa [RingHom.sesquilinearForm_apply] using h1

end Lemma31

/-! ### 4. Closure projector digraph and monomial equivalence reduction -/

section ClosureDigraph

private theorem colouredDigraph_isIso_iff {V W α : Type*}
    (Γ₁ : ColouredDigraph V α) (Γ₂ : ColouredDigraph W α) (e : V ≃ W) :
    Γ₁.IsIso Γ₂ e ↔ ∀ i j : V, Γ₂.color (e i) (e j) = Γ₁.color i j := by
  rw [ColouredDigraph.isIso_iff_relabel_eq]
  constructor
  · rintro rfl i j
    simp
  · intro h
    ext i j
    simpa using (h (e.symm i) (e.symm j)).symm

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]

/-- A block-scalar isomorphism between two coloured digraphs on `ι × Fˣ`: a permutation `π` that is
both a block-scalar permutation and an isomorphism of coloured digraphs. -/
def IsBlockScalarDigraphIso {α : Type*}
    (Γ₁ Γ₂ : ColouredDigraph (ι × Fˣ) α) (π : Equiv.Perm (ι × Fˣ)) : Prop :=
  IsBlockScalarPerm π ∧ Γ₁.IsIso Γ₂ π

omit [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] in
theorem isBlockScalarDigraphIso_iff {α : Type*}
    (Γ₁ Γ₂ : ColouredDigraph (ι × Fˣ) α) (π : Equiv.Perm (ι × Fˣ)) :
    IsBlockScalarDigraphIso Γ₁ Γ₂ π ↔ IsBlockScalarPerm π ∧ Γ₁.IsIso Γ₂ π :=
  Iff.rfl

/-- **Monomial equivalence via closure projector digraph** (Section 3.1): when
`∑_{a ∈ Fˣ} a * σ(a) ≠ 0`, two `σ`-LCD codes `C` and `D` are monomially equivalent if and only if
there is a block-scalar permutation that is an isomorphism from `projectorDigraph σ (closureCode C)`
to `projectorDigraph σ (closureCode D)`. -/
theorem isMonomialEquivalent_iff_closureProjectorDigraph_blockScalarIso {σ : F ≃+* F}
    (hs : ∑ a : Fˣ, (a : F) * σ (a : F) ≠ 0) {C D : LinearCode F ι}
    (hC : IsGaloisLCD σ C) (hD : IsGaloisLCD σ D) :
    IsMonomialEquivalent C D ↔
      ∃ π : Equiv.Perm (ι × Fˣ),
        IsBlockScalarDigraphIso
          (projectorDigraph σ (closureCode C)) (projectorDigraph σ (closureCode D)) π := by
  have hC' : IsGaloisLCD σ (closureCode C) := (isGaloisLCD_closureCode_iff hs C).mpr hC
  have hD' : IsGaloisLCD σ (closureCode D) := (isGaloisLCD_closureCode_iff hs D).mpr hD
  rw [isMonomialEquivalent_iff]
  constructor
  · rintro ⟨u, e, hmap⟩
    refine ⟨closurePerm u e, isBlockScalarPerm_closurePerm u e, ?_⟩
    rw [← map_funCongrLeft_eq_iff_projectorDigraph_isIso hC' hD',
      ← closureCode_map_monomialEquiv, hmap]
  · rintro ⟨π, hπ, hiso⟩
    obtain ⟨u, e, rfl⟩ := (isBlockScalarPerm_iff_exists_closurePerm π).mp hπ
    refine ⟨u, e, closureCode_injective ?_⟩
    rw [closureCode_map_monomialEquiv, map_funCongrLeft_eq_iff_projectorDigraph_isIso hC' hD']
    exact hiso

/-- **Automorphism group via closure projector digraph** (Section 3.1): when
`∑_{a ∈ Fˣ} a * σ(a) ≠ 0` and `C` is `σ`-LCD, `monomialAut C` is canonically isomorphic to the
subgroup `(projectorDigraph σ (closureCode C)).autGroup ⊓ blockScalarPermGroup F ι` of
block-scalar automorphisms of the closure projector digraph. -/
def monomialAutEquivClosureDigraphAut {σ : F ≃+* F}
    (hs : ∑ a : Fˣ, (a : F) * σ (a : F) ≠ 0) {C : LinearCode F ι} (hC : IsGaloisLCD σ C) :
    monomialAut C ≃*
      ↥((projectorDigraph σ (closureCode C)).autGroup ⊓ blockScalarPermGroup F ι) := by
  have hC' : IsGaloisLCD σ (closureCode C) := (isGaloisLCD_closureCode_iff hs C).mpr hC
  have hiff : ∀ f : monomialGroup F ι,
      f.1 ∈ monomialAut C ↔
        (monomialGroupEquivBlockScalarPermGroup f).1 ∈
          (projectorDigraph σ (closureCode C)).autGroup := by
    rintro ⟨f, hf⟩
    obtain ⟨u, e, rfl⟩ := mem_monomialGroup.mp hf
    rw [mem_monomialAut, monomialGroupEquivBlockScalarPermGroup_apply,
      ColouredDigraph.mem_autGroup, ← colouredDigraph_isIso_iff,
      ← map_funCongrLeft_eq_iff_projectorDigraph_isIso hC' hC',
      ← closureCode_map_monomialEquiv]
    exact ⟨fun h ↦ congrArg closureCode h.2,
      fun h ↦ ⟨monomialEquiv_mem_monomialGroup u e, closureCode_injective h⟩⟩
  refine
    { toFun := fun f ↦
        let g := monomialGroupEquivBlockScalarPermGroup ⟨f.1, monomialAut_le_monomialGroup f.2⟩
        ⟨g.1, ⟨(hiff ⟨f.1, monomialAut_le_monomialGroup f.2⟩).mp f.2, g.2⟩⟩
      invFun := fun π ↦
        let f := monomialGroupEquivBlockScalarPermGroup.symm ⟨π.1, π.2.2⟩
        ⟨f.1, (hiff f).mpr (by simpa [f] using π.2.1)⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        simp
      right_inv := fun π ↦ by
        apply Subtype.ext
        simp
      map_mul' := fun f g ↦ by
        apply Subtype.ext
        simpa using congrArg Subtype.val
          (map_mul monomialGroupEquivBlockScalarPermGroup
            ⟨f.1, monomialAut_le_monomialGroup f.2⟩ ⟨g.1, monomialAut_le_monomialGroup g.2⟩) }

/-- The block-decorated closure projector digraph for ternary LCD codes (`q = 3`): vertex and arc
colours record `(Π_{\widetilde{C}})_{p, q}` together with the block-edge bit
`p.1 = q.1 ∧ p.2 ≠ q.2` joining the two vertices of each block (Section 3.1). -/
def ternaryClosureDigraph (C : LinearCode (ZMod 3) ι) :
    ColouredDigraph (ι × (ZMod 3)ˣ) (ZMod 3 × Bool) where
  color p q :=
    (projector (RingEquiv.refl (ZMod 3)) (closureCode C) p q,
      decide (p.1 = q.1 ∧ p.2 ≠ q.2))

/-- For ternary codes, isomorphisms of `ternaryClosureDigraph` are exactly block-scalar
isomorphisms of the closure projector digraph. -/
theorem ternaryClosureDigraph_isIso_iff (C D : LinearCode (ZMod 3) ι)
    (π : Equiv.Perm (ι × (ZMod 3)ˣ)) :
    (ternaryClosureDigraph C).IsIso (ternaryClosureDigraph D) π ↔
      IsBlockScalarDigraphIso
        (projectorDigraph (RingEquiv.refl (ZMod 3)) (closureCode C))
        (projectorDigraph (RingEquiv.refl (ZMod 3)) (closureCode D)) π := by
  rw [IsBlockScalarDigraphIso, isBlockScalarPerm_zmod_three_iff,
    colouredDigraph_isIso_iff, colouredDigraph_isIso_iff]
  constructor
  · intro hiso
    refine ⟨fun i a b ↦ ?_, fun p q ↦ ?_⟩
    · by_cases hab : a = b
      · rw [hab]
      · have hbit := congrArg Prod.snd (hiso (i, a) (i, b))
        simp only [ternaryClosureDigraph, decide_eq_decide] at hbit
        exact (hbit.mpr ⟨trivial, hab⟩).1
    · simpa only [projectorDigraph_color, ternaryClosureDigraph] using congrArg Prod.fst (hiso p q)
  · rintro ⟨hblock, hiso⟩ p q
    refine Prod.ext
      (by simpa only [projectorDigraph_color, ternaryClosureDigraph] using hiso p q) ?_
    simp only [ternaryClosureDigraph, decide_eq_decide]
    obtain ⟨u, e, he⟩ := (isBlockScalarPerm_zmod_three_iff π).mpr hblock
    rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl, he p.1 p.2, he q.1 q.2]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hab ↦ h2 (by rw [h1, hab])⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (mul_left_cancel (h1 ▸ heq))⟩⟩

/-- Ternary LCD codes are monomially equivalent if and only if their block-decorated closure
projector digraphs admit an isomorphism. -/
theorem isMonomialEquivalent_ternary_iff_exists_isIso {C D : LinearCode (ZMod 3) ι}
    (hC : IsGaloisLCD (RingEquiv.refl (ZMod 3)) C)
    (hD : IsGaloisLCD (RingEquiv.refl (ZMod 3)) D) :
    IsMonomialEquivalent C D ↔
      ∃ π : Equiv.Perm (ι × (ZMod 3)ˣ),
        (ternaryClosureDigraph C).IsIso (ternaryClosureDigraph D) π := by
  have hs : ∑ a : (ZMod 3)ˣ, (a : ZMod 3) * (RingEquiv.refl (ZMod 3)) (a : ZMod 3) ≠ 0 := by
    simpa [sq] using sum_units_sq_ne_zero_iff (F := ZMod 3).mpr (Or.inr (ZMod.card 3))
  rw [isMonomialEquivalent_iff_closureProjectorDigraph_blockScalarIso hs hC hD]
  exact exists_congr fun π ↦ (ternaryClosureDigraph_isIso_iff C D π).symm

/-- The block-decorated closure projector digraph for quaternary Hermitian LCD codes (`q = 4`):
vertex and arc colours record `(Π_{\widetilde{C}})_{p, q}` together with the directed 3-cycle arc
bit `p.1 = q.1 ∧ q.2 = ω * p.2` (Section 3.1). -/
def quaternaryClosureDigraph [CharP F 2] (ω : Fˣ) (C : LinearCode F ι) :
    ColouredDigraph (ι × Fˣ) (F × Bool) where
  color p q :=
    (projector (frobeniusEquiv F 2) (closureCode C) p q,
      decide (p.1 = q.1 ∧ q.2 = ω * p.2))

/-- For quaternary codes with `ω² + ω + 1 = 0`, isomorphisms of `quaternaryClosureDigraph` are
exactly block-scalar isomorphisms of the closure projector digraph. -/
theorem quaternaryClosureDigraph_isIso_iff [CharP F 2] (hF : Nat.card F = 4)
    (ω : Fˣ) (hω : (ω : F) ^ 2 + (ω : F) + 1 = 0)
    (C D : LinearCode F ι) (π : Equiv.Perm (ι × Fˣ)) :
    (quaternaryClosureDigraph ω C).IsIso (quaternaryClosureDigraph ω D) π ↔
      IsBlockScalarDigraphIso
        (projectorDigraph (frobeniusEquiv F 2) (closureCode C))
        (projectorDigraph (frobeniusEquiv F 2) (closureCode D)) π := by
  rw [IsBlockScalarDigraphIso, isBlockScalarPerm_quaternary_iff hF ω hω,
    colouredDigraph_isIso_iff, colouredDigraph_isIso_iff]
  constructor
  · intro hiso
    refine ⟨fun i a ↦ ?_, fun p q ↦ ?_⟩
    · have hbit := congrArg Prod.snd (hiso (i, a) (i, ω * a))
      simp only [quaternaryClosureDigraph, decide_eq_decide] at hbit
      have hpair := hbit.mpr ⟨trivial, trivial⟩
      exact Prod.ext hpair.1.symm hpair.2
    · simpa only [projectorDigraph_color, quaternaryClosureDigraph] using
        congrArg Prod.fst (hiso p q)
  · rintro ⟨hcyc, hiso⟩ p q
    refine Prod.ext
      (by simpa only [projectorDigraph_color, quaternaryClosureDigraph] using hiso p q) ?_
    simp only [quaternaryClosureDigraph, decide_eq_decide]
    obtain ⟨u, e, he⟩ := (isBlockScalarPerm_quaternary_iff hF ω hω π).mpr hcyc
    rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl, he p.1 p.2, he q.1 q.2]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1, mul_left_comm] at h2
      exact mul_left_cancel h2
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2, mul_left_comm]⟩

/-- Quaternary Hermitian LCD codes are monomially equivalent if and only if their block-decorated
closure projector digraphs admit an isomorphism. -/
theorem isMonomialEquivalent_quaternary_iff_exists_isIso [CharP F 2] (hF : Nat.card F = 4)
    (ω : Fˣ) (hω : (ω : F) ^ 2 + (ω : F) + 1 = 0) {C D : LinearCode F ι}
    (hC : IsGaloisLCD (frobeniusEquiv F 2) C)
    (hD : IsGaloisLCD (frobeniusEquiv F 2) D) :
    IsMonomialEquivalent C D ↔
      ∃ π : Equiv.Perm (ι × Fˣ),
        (quaternaryClosureDigraph ω C).IsIso (quaternaryClosureDigraph ω D) π := by
  have hcard : Fintype.card F = 2 ^ 2 := by simpa [Nat.card_eq_fintype_card] using hF
  have hs : ∑ a : Fˣ, (a : F) * frobeniusEquiv F 2 (a : F) ≠ 0 := by
    have hpow : ∀ a : Fˣ, (a : F) * frobeniusEquiv F 2 (a : F) = (a : F) ^ (2 + 1) := fun a ↦ by
      change (a : F) * (a : F) ^ 2 = (a : F) ^ (2 + 1)
      ring
    have hne := (sum_units_norm_ne_zero_iff (F := F) (p := 2) hcard).mpr rfl
    rwa [show (∑ a : Fˣ, (a : F) * frobeniusEquiv F 2 (a : F)) =
      ∑ a : Fˣ, (a : F) ^ (2 + 1) from Finset.sum_congr rfl fun a _ ↦ hpow a]
  rw [isMonomialEquivalent_iff_closureProjectorDigraph_blockScalarIso hs hC hD]
  exact exists_congr fun π ↦ (quaternaryClosureDigraph_isIso_iff hF ω hω C D π).symm

end ClosureDigraph

/-! ### 5. Example 3.2 -/

section Example32

/-- The ternary `[3, 1]` code `C = ⟨(1, 1, 0)⟩` of Example 3.2. -/
def exampleC : LinearCode (ZMod 3) (Fin 3) :=
  Submodule.span (ZMod 3) {![(1 : ZMod 3), 1, 0]}

/-- The ternary `[3, 1]` code `D = ⟨(1, 2, 0)⟩` of Example 3.2. -/
def exampleD : LinearCode (ZMod 3) (Fin 3) :=
  Submodule.span (ZMod 3) {![(1 : ZMod 3), 2, 0]}

/-- The coordinate transposition swapping `(1, 1)` and `(1, -1)` (the second block of the ternary
closure of length 6) from Example 3.2. -/
def exampleClosureSwap : Equiv.Perm (Fin 3 × (ZMod 3)ˣ) :=
  Equiv.swap (1, (1 : (ZMod 3)ˣ)) (1, (-1 : (ZMod 3)ˣ))

/-- `exampleC` has dimension `1`. -/
theorem finrank_exampleC : Module.finrank (ZMod 3) exampleC = 1 :=
  finrank_span_singleton (by decide : ![(1 : ZMod 3), 1, 0] ≠ 0)

/-- `exampleD` has dimension `1`. -/
theorem finrank_exampleD : Module.finrank (ZMod 3) exampleD = 1 :=
  finrank_span_singleton (by decide : ![(1 : ZMod 3), 2, 0] ≠ 0)

/-- `exampleC` is Euclidean LCD (`⟨(1,1,0), (1,1,0)⟩ = 2 ≠ 0`). -/
theorem isGaloisLCD_exampleC : IsGaloisLCD (RingEquiv.refl (ZMod 3)) exampleC := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [mem_galoisHull, exampleC, Submodule.mem_span_singleton, RingEquiv.mem_galoisDual] at hx
  rcases hx with ⟨⟨c, rfl⟩, hdual⟩
  have h0 := hdual ![(1 : ZMod 3), 1, 0] (Submodule.subset_span rfl)
  simp only [RingEquiv.refl_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0
  have hc : c = 0 := by
    clear hdual
    revert c h0
    decide
  rw [hc, zero_smul]

/-- `exampleD` is Euclidean LCD (`⟨(1,2,0), (1,2,0)⟩ = 2 ≠ 0`). -/
theorem isGaloisLCD_exampleD : IsGaloisLCD (RingEquiv.refl (ZMod 3)) exampleD := by
  rw [isGaloisLCD_iff_galoisHull_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [mem_galoisHull, exampleD, Submodule.mem_span_singleton, RingEquiv.mem_galoisDual] at hx
  rcases hx with ⟨⟨c, rfl⟩, hdual⟩
  have h0 := hdual ![(1 : ZMod 3), 2, 0] (Submodule.subset_span rfl)
  simp only [RingEquiv.refl_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0
  have hc : c = 0 := by
    clear hdual
    revert c h0
    decide
  rw [hc, zero_smul]

private def exampleMonomialUnits : Fin 3 → (ZMod 3)ˣ := ![1, -1, 1]

private theorem exampleC_map_exampleMonomial :
    exampleC.map (monomialEquiv exampleMonomialUnits (Equiv.refl (Fin 3)) :
        (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3)) = exampleD := by
  rw [exampleC, exampleD, Submodule.map_span, Set.image_singleton]
  have hvec : (monomialEquiv exampleMonomialUnits (Equiv.refl (Fin 3)) :
      (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3)) ![(1 : ZMod 3), 1, 0] =
      ![(1 : ZMod 3), 2, 0] := by
    ext i
    fin_cases i
    · simp [exampleMonomialUnits]
    · simp only [Fin.mk_one, Fin.isValue, LinearEquiv.coe_coe, monomialEquiv_apply,
        Equiv.refl_symm, Equiv.refl_apply, exampleMonomialUnits, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one]
      decide
    · simp [exampleMonomialUnits]
  rw [hvec]

/-- `exampleC` and `exampleD` are monomially equivalent (rescaling the second coordinate by `2`). -/
theorem isMonomialEquivalent_exampleC_exampleD : IsMonomialEquivalent exampleC exampleD :=
  isMonomialEquivalent_iff.mpr
    ⟨exampleMonomialUnits, Equiv.refl (Fin 3), exampleC_map_exampleMonomial⟩

/-- `exampleC` and `exampleD` are not permutation equivalent. -/
theorem not_isPermutationEquivalent_exampleC_exampleD :
    ¬ IsPermutationEquivalent exampleC exampleD := by
  rw [isPermutationEquivalent_iff]
  rintro ⟨e, he⟩
  have hmem : LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) e.symm ![(1 : ZMod 3), 1, 0] ∈
      exampleD := he ▸ Submodule.mem_map_of_mem (Submodule.subset_span rfl)
  rw [exampleD, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hcoord : ∀ j : Fin 3, (c • ![(1 : ZMod 3), 2, 0]) j = 0 ∨
      (c • ![(1 : ZMod 3), 2, 0]) j = 1 := fun j ↦ by
    rw [hc]
    change ![(1 : ZMod 3), 1, 0] (e.symm j) = 0 ∨ ![(1 : ZMod 3), 1, 0] (e.symm j) = 1
    generalize e.symm j = k
    fin_cases k <;> decide
  have hnz : c • ![(1 : ZMod 3), 2, 0] ≠ 0 := fun h0 ↦ by
    rw [h0] at hc
    have h1 := congrFun hc (e 0)
    simp [LinearEquiv.funCongrLeft_apply] at h1
  have h0 := hcoord 0
  have h1 := hcoord 1
  fin_cases c
  · exact hnz (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h0 (by decide)

/-- Exact orthogonal projector `Π_C` of `exampleC` (Example 3.2). -/
theorem projector_exampleC :
    projector (RingEquiv.refl (ZMod 3)) exampleC =
      !![(2 : ZMod 3), 2, 0; 2, 2, 0; 0, 0, 0] := by
  refine ((eq_projector_iff isGaloisLCD_exampleC _).mpr ⟨?_, ?_⟩).symm
  · intro v hv
    rw [exampleC, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    rw [Matrix.smul_vecMul]
    congr 1
    decide
  · intro v hv
    rw [RingEquiv.mem_galoisDual] at hv
    have h0 := hv ![(1 : ZMod 3), 1, 0] (Submodule.subset_span rfl)
    simp only [RingEquiv.refl_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      one_mul, zero_mul, add_zero] at h0
    ext j
    fin_cases j
    · change (v ᵥ* !![(2 : ZMod 3), 2, 0; 2, 2, 0; 0, 0, 0]) 0 = 0
      simp only [vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
        add_zero]
      linear_combination (2 : ZMod 3) * h0
    · change (v ᵥ* !![(2 : ZMod 3), 2, 0; 2, 2, 0; 0, 0, 0]) 1 = 0
      simp only [vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
        add_zero]
      linear_combination (2 : ZMod 3) * h0
    · simp [vecMul, dotProduct, Fin.sum_univ_three]

/-- Exact orthogonal projector `Π_D` of `exampleD` (Example 3.2). -/
theorem projector_exampleD :
    projector (RingEquiv.refl (ZMod 3)) exampleD =
      !![(2 : ZMod 3), 1, 0; 1, 2, 0; 0, 0, 0] := by
  refine ((eq_projector_iff isGaloisLCD_exampleD _).mpr ⟨?_, ?_⟩).symm
  · intro v hv
    rw [exampleD, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    rw [Matrix.smul_vecMul]
    congr 1
    decide
  · intro v hv
    rw [RingEquiv.mem_galoisDual] at hv
    have h0 := hv ![(1 : ZMod 3), 2, 0] (Submodule.subset_span rfl)
    simp only [RingEquiv.refl_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      one_mul, zero_mul, add_zero] at h0
    ext j
    fin_cases j
    · change (v ᵥ* !![(2 : ZMod 3), 1, 0; 1, 2, 0; 0, 0, 0]) 0 = 0
      simp only [vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
        add_zero]
      have h4 : (4 : ZMod 3) = 1 := by decide
      calc
        v 0 * 2 + v 1 * 1 = 2 * (v 0 + 2 * v 1) := by
          have : (2 : ZMod 3) * (v 0 + 2 * v 1) = v 0 * 2 + v 1 * 4 := by ring
          rw [this, h4]
        _ = 0 := by rw [h0, mul_zero]
    · change (v ᵥ* !![(2 : ZMod 3), 1, 0; 1, 2, 0; 0, 0, 0]) 1 = 0
      simp only [vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
        add_zero]
      linear_combination h0
    · simp [vecMul, dotProduct, Fin.sum_univ_three]

/-- The projector digraphs of `exampleC` and `exampleD` are non-isomorphic. -/
theorem not_projectorDigraph_areIso_exampleC_exampleD :
    ¬ (projectorDigraph (RingEquiv.refl (ZMod 3)) exampleC).AreIso
        (projectorDigraph (RingEquiv.refl (ZMod 3)) exampleD) := by
  rw [← isPermutationEquivalent_iff_projectorDigraph_areIso isGaloisLCD_exampleC
    isGaloisLCD_exampleD]
  exact not_isPermutationEquivalent_exampleC_exampleD

private theorem closurePerm_exampleMonomial_eq_swap :
    closurePerm exampleMonomialUnits (Equiv.refl (Fin 3)) = exampleClosureSwap := by
  refine Equiv.ext fun ⟨i, a⟩ ↦ ?_
  fin_cases i
  · simp [exampleMonomialUnits, exampleClosureSwap, Equiv.swap_apply_of_ne_of_ne]
  · rcases zmod_three_units_eq_one_or_neg_one a with rfl | rfl <;>
      simp [exampleMonomialUnits, exampleClosureSwap]
  · simp [exampleMonomialUnits, exampleClosureSwap, Equiv.swap_apply_of_ne_of_ne]

/-- The closure of `exampleC` is Euclidean LCD. -/
theorem isGaloisLCD_closureCode_exampleC :
    IsGaloisLCD (RingEquiv.refl (ZMod 3)) (closureCode exampleC) := by
  have hs : ∑ a : (ZMod 3)ˣ, (a : ZMod 3) * (RingEquiv.refl (ZMod 3)) (a : ZMod 3) ≠ 0 := by
    simpa [sq] using sum_units_sq_ne_zero_iff (F := ZMod 3).mpr (Or.inr (ZMod.card 3))
  exact (isGaloisLCD_closureCode_iff hs exampleC).mpr isGaloisLCD_exampleC

/-- The closure of `exampleD` is Euclidean LCD. -/
theorem isGaloisLCD_closureCode_exampleD :
    IsGaloisLCD (RingEquiv.refl (ZMod 3)) (closureCode exampleD) := by
  have hs : ∑ a : (ZMod 3)ˣ, (a : ZMod 3) * (RingEquiv.refl (ZMod 3)) (a : ZMod 3) ≠ 0 := by
    simpa [sq] using sum_units_sq_ne_zero_iff (F := ZMod 3).mpr (Or.inr (ZMod.card 3))
  exact (isGaloisLCD_closureCode_iff hs exampleD).mpr isGaloisLCD_exampleD

/-- The transposition `exampleClosureSwap` of `(1, 1)` and `(1, -1)` maps `closureCode exampleC` to
`closureCode exampleD`. -/
theorem closureCode_exampleC_map_swap :
    (closureCode exampleC).map
      (LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) exampleClosureSwap.symm :
        (Fin 3 × (ZMod 3)ˣ → ZMod 3) →ₗ[ZMod 3] (Fin 3 × (ZMod 3)ˣ → ZMod 3)) =
      closureCode exampleD := by
  rw [← closurePerm_exampleMonomial_eq_swap, ← closureCode_map_monomialEquiv,
    exampleC_map_exampleMonomial]

/-- The closures of `exampleC` and `exampleD` are permutation equivalent (Example 3.2). -/
theorem isPermutationEquivalent_closureCode_exampleC_exampleD :
    IsPermutationEquivalent (closureCode exampleC) (closureCode exampleD) :=
  isPermutationEquivalent_iff.mpr ⟨exampleClosureSwap, closureCode_exampleC_map_swap⟩

/-- `exampleClosureSwap` is an isomorphism between the projector digraphs of `closureCode exampleC`
and `closureCode exampleD` (Example 3.2). -/
theorem projectorDigraph_closureCode_exampleC_exampleD_isIso :
    (projectorDigraph (RingEquiv.refl (ZMod 3)) (closureCode exampleC)).IsIso
      (projectorDigraph (RingEquiv.refl (ZMod 3)) (closureCode exampleD)) exampleClosureSwap :=
  (map_funCongrLeft_eq_iff_projectorDigraph_isIso
    isGaloisLCD_closureCode_exampleC isGaloisLCD_closureCode_exampleD exampleClosureSwap).mp
    closureCode_exampleC_map_swap

end Example32

end Papers.arxiv_2610_30561
