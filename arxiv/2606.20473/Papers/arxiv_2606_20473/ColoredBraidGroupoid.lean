module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# The Colored Braid Groupoid `ColB(n)`

Formalization of the colored braid groupoid `ColB(n)` on strand permutations, its
`CategoryTheory.Groupoid` structure, elementary Artin generators and inverses, vertex
automorphism identification with the pure braid group `PB_n`, and equivalence with the
generalized injective-labeling groupoid `ColoredBraidOn`
(`main-en.tex` Section 1.2, `L86`, `L115--125`).

## Main declarations

- `Papers.arxiv_2606_20473.ColoredBraidGroupoid`,
  `Papers.arxiv_2606_20473.ColoredBraidGroupoid.Hom`,
  `Papers.arxiv_2606_20473.ColoredBraidGroupoid.instGroupoid`: the colored braid groupoid
  `ColB(n)` on `Equiv.Perm (Fin n)` colorings.
- `Papers.arxiv_2606_20473.ColoredBraidGroupoid.gen`,
  `Papers.arxiv_2606_20473.ColoredBraidGroupoid.gen_inv`,
  `Papers.arxiv_2606_20473.ColoredBraidGroupoid.hom_induction_on`: elementary Artin crossing
  morphisms, their inverses, and generator-word induction on morphisms in `ColB(n)`.
- `Papers.arxiv_2606_20473.ColoredBraidGroupoid.autEquivPureSubgroup`,
  `Papers.arxiv_2606_20473.ColoredBraidGroupoid.autOneEquivPureSubgroup`,
  `Papers.arxiv_2606_20473.ColoredBraidGroupoid.pureSubgroupInclusion`,
  `Papers.arxiv_2606_20473.ColoredBraidGroupoid.pureSubgroupInclusion_fullyFaithful`:
  identification of vertex automorphism groups with `TauCeti.BraidGroup.pureSubgroup n` and
  fully faithful inclusion of `SingleObj (pureSubgroup n)`.
- `Papers.arxiv_2606_20473.ColoredBraidOn`,
  `Papers.arxiv_2606_20473.ColoredBraidOn.equivColoredBraidGroupoid`: generalized colored
  braid groupoid on injective colorings `Fin n ↪ C` and equivalence at `C = Fin n`.

## Source correspondence

- `main-en.tex` Section 1 (`L86`) and Section 1.2 (`L115--125`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory

/-! ### 1. The Colored Braid Groupoid `ColB(n)` -/

/-- Objects of the colored braid groupoid `ColB(n)` (`main-en.tex` Section 1.2): permutations
`Equiv.Perm (Fin n)` labeling the `n` basepoints `1, ..., n` by unique colors in `Fin n`. -/
@[ext]
structure ColoredBraidGroupoid (n : ℕ) where
  /-- The bijective color assignment `Fin n ≃ Fin n` on the `n` basepoints. -/
  coloring : Equiv.Perm (Fin n)

namespace ColoredBraidGroupoid

variable {n : ℕ}

/-- Identity coloring `1` on `ColoredBraidGroupoid n`. -/
instance instOne : One (ColoredBraidGroupoid n) := ⟨⟨1⟩⟩

@[simp] lemma one_coloring : (1 : ColoredBraidGroupoid n).coloring = 1 := rfl

/-- Morphisms in `ColB(n)` from `c₁` to `c₂`: braids `b : TauCeti.BraidGroup n` transporting the
initial basepoint coloring `c₁` along strand endpoints to `c₂ = c₁ ∘ (permHom n b)⁻¹`. -/
@[ext]
structure Hom {n : ℕ} (c₁ c₂ : ColoredBraidGroupoid n) where
  /-- The underlying Artin braid on `n` strands. -/
  braid : TauCeti.BraidGroup n
  /-- Matching condition: labels at the terminal endpoints of `braid` coincide with `c₂`. -/
  coloring_eq : c₂.coloring = c₁.coloring * (TauCeti.BraidGroup.permHom n braid)⁻¹

/-- Groupoid structure on `ColoredBraidGroupoid n`. -/
instance instGroupoid (n : ℕ) : Groupoid (ColoredBraidGroupoid n) where
  Hom := Hom
  id c := ⟨1, by simp⟩
  comp f g := ⟨g.braid * f.braid, by
    rw [map_mul, mul_inv_rev, ← mul_assoc, ← f.coloring_eq, ← g.coloring_eq]⟩
  id_comp f := by apply Hom.ext; simp
  comp_id f := by apply Hom.ext; simp
  assoc f g h := by apply Hom.ext; simp [mul_assoc]
  inv f := ⟨f.braid⁻¹, by
    rw [map_inv, inv_inv, f.coloring_eq, mul_assoc, inv_mul_cancel, mul_one]⟩
  inv_comp f := by apply Hom.ext; simp
  comp_inv f := by apply Hom.ext; simp

/-- Extensionality for morphisms in `ColoredBraidGroupoid n`. -/
@[ext] lemma hom_ext {c₁ c₂ : ColoredBraidGroupoid n} {f g : c₁ ⟶ c₂} (h : f.braid = g.braid) :
    f = g := Hom.ext h

@[simp] lemma id_braid (c : ColoredBraidGroupoid n) : (𝟙 c : c ⟶ c).braid = 1 := rfl
@[simp] lemma comp_braid {c₁ c₂ c₃ : ColoredBraidGroupoid n} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃) :
    (f ≫ g).braid = g.braid * f.braid := rfl
@[simp] lemma inv_braid {c₁ c₂ : ColoredBraidGroupoid n} (f : c₁ ⟶ c₂) :
    (CategoryTheory.inv f).braid = f.braid⁻¹ := by rw [← Groupoid.inv_eq_inv]; rfl

@[simp] private lemma transposition_inv (i : Fin (n - 1)) :
    (TauCeti.BraidGroup.transposition i)⁻¹ = TauCeti.BraidGroup.transposition i :=
  inv_eq_iff_mul_eq_one.mpr (TauCeti.BraidGroup.transposition_mul_self i)

/-- Elementary colored braid generator starting at `c` and crossing positions `i` and `i + 1`. -/
def gen (c : ColoredBraidGroupoid n) (i : Fin (n - 1)) :
    c ⟶ ⟨c.coloring * TauCeti.BraidGroup.transposition i⟩ :=
  ⟨TauCeti.BraidGroup.sigma i, by simp [TauCeti.BraidGroup.permHom_sigma]⟩

@[simp] lemma gen_braid (c : ColoredBraidGroupoid n) (i : Fin (n - 1)) :
    (gen c i).braid = TauCeti.BraidGroup.sigma i := by unfold gen; rfl

/-- Elementary inverse colored braid generator `⟨c.coloring * transposition i⟩ ⟶ c`
corresponding to `(σ_i)⁻¹`. -/
def gen_inv (c : ColoredBraidGroupoid n) (i : Fin (n - 1)) :
    ⟨c.coloring * TauCeti.BraidGroup.transposition i⟩ ⟶ c :=
  ⟨(TauCeti.BraidGroup.sigma i)⁻¹, by
    simp [TauCeti.BraidGroup.permHom_sigma, mul_assoc,
      TauCeti.BraidGroup.transposition_mul_self]⟩

@[simp] lemma gen_inv_braid (c : ColoredBraidGroupoid n) (i : Fin (n - 1)) :
    (gen_inv c i).braid = (TauCeti.BraidGroup.sigma i)⁻¹ := by unfold gen_inv; rfl

/-- `gen_inv c i` equals the categorical inverse `CategoryTheory.inv (gen c i)`. -/
lemma gen_inv_eq_inv_gen (c : ColoredBraidGroupoid n) (i : Fin (n - 1)) :
    gen_inv c i = CategoryTheory.inv (gen c i) := by
  ext; simp

@[simp] lemma gen_comp_gen_inv (c : ColoredBraidGroupoid n) (i : Fin (n - 1)) :
    gen c i ≫ gen_inv c i = 𝟙 c := by
  ext; simp

@[simp] lemma gen_inv_comp_gen (c : ColoredBraidGroupoid n) (i : Fin (n - 1)) :
    gen_inv c i ≫ gen c i =
      𝟙 ({ coloring := c.coloring * TauCeti.BraidGroup.transposition i } :
        ColoredBraidGroupoid n) := by
  ext; simp

/-- Every morphism in `ColoredBraidGroupoid n` factors as a composition of identities,
elementary generators `gen`, and inverse generators `gen_inv`. -/
theorem hom_induction_on
    {P : ∀ {c₁ c₂ : ColoredBraidGroupoid n}, (c₁ ⟶ c₂) → Prop}
    (h_id : ∀ c : ColoredBraidGroupoid n, P (𝟙 c))
    (h_gen : ∀ (c : ColoredBraidGroupoid n) (i : Fin (n - 1)), P (gen c i))
    (h_gen_inv : ∀ (c : ColoredBraidGroupoid n) (i : Fin (n - 1)), P (gen_inv c i))
    (h_comp : ∀ {c₁ c₂ c₃ : ColoredBraidGroupoid n} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃),
      P f → P g → P (f ≫ g))
    {c₁ c₂ : ColoredBraidGroupoid n} (f : c₁ ⟶ c₂) : P f := by
  have hmain : ∀ b : TauCeti.BraidGroup n,
      (∀ (a b' : ColoredBraidGroupoid n) (g : a ⟶ b'), g.braid = b → P g) ∧
      (∀ (a b' : ColoredBraidGroupoid n) (g : a ⟶ b'), g.braid = b⁻¹ → P g) := by
    intro b
    refine TauCeti.BraidGroup.sigma_induction_on
      (p := fun b ↦
        (∀ (a b' : ColoredBraidGroupoid n) (g : a ⟶ b'), g.braid = b → P g) ∧
        (∀ (a b' : ColoredBraidGroupoid n) (g : a ⟶ b'), g.braid = b⁻¹ → P g))
      b ?_ ?_ ?_ ?_
    · intro i
      refine ⟨?_, ?_⟩
      · intro a b' g hg
        have hc : b' = ⟨a.coloring * TauCeti.BraidGroup.transposition i⟩ := by
          ext : 1; rw [g.coloring_eq, hg, TauCeti.BraidGroup.permHom_sigma, transposition_inv]
        subst hc
        have hgeq : g = gen a i := hom_ext (by simp [hg])
        rw [hgeq]; exact h_gen a i
      · intro a b' g hg
        have hc : a = ⟨b'.coloring * TauCeti.BraidGroup.transposition i⟩ := by
          ext : 1
          have hcol := g.coloring_eq
          rw [hg, map_inv, inv_inv, TauCeti.BraidGroup.permHom_sigma] at hcol
          rw [hcol, mul_assoc, TauCeti.BraidGroup.transposition_mul_self, mul_one]
        subst hc
        have hgeq : g = gen_inv b' i := hom_ext (by simp [hg])
        rw [hgeq]; exact h_gen_inv b' i
    · have hid : ∀ (a b' : ColoredBraidGroupoid n) (g : a ⟶ b'), g.braid = 1 → P g := by
        intro a b' g hg
        have hc : a = b' := by ext : 1; rw [g.coloring_eq, hg, map_one, inv_one, mul_one]
        subst hc
        have hgeq : g = 𝟙 a := hom_ext (by simp [hg])
        rw [hgeq]; exact h_id a
      exact ⟨hid, fun a b' g hg ↦ hid a b' g (by simpa using hg)⟩
    · intro b₁ b₂ ih₁ ih₂
      refine ⟨?_, ?_⟩
      · intro a c g hg
        let mid : ColoredBraidGroupoid n :=
          ⟨a.coloring * (TauCeti.BraidGroup.permHom n b₂)⁻¹⟩
        let g₁ : a ⟶ mid := ⟨b₂, rfl⟩
        let g₂ : mid ⟶ c := ⟨b₁, by
          rw [g.coloring_eq, hg, map_mul, mul_inv_rev, mul_assoc]⟩
        have hgeq : g = g₁ ≫ g₂ := hom_ext (by simp [g₁, g₂, hg])
        rw [hgeq]
        exact h_comp g₁ g₂ (ih₂.1 a mid g₁ rfl) (ih₁.1 mid c g₂ rfl)
      · intro a c g hg
        let mid : ColoredBraidGroupoid n :=
          ⟨a.coloring * (TauCeti.BraidGroup.permHom n b₁⁻¹)⁻¹⟩
        let g₁ : a ⟶ mid := ⟨b₁⁻¹, rfl⟩
        let g₂ : mid ⟶ c := ⟨b₂⁻¹, by
          rw [g.coloring_eq, hg, mul_inv_rev, map_mul, mul_inv_rev, mul_assoc]⟩
        have hgeq : g = g₁ ≫ g₂ := hom_ext (by simp [g₁, g₂, hg, mul_inv_rev])
        rw [hgeq]
        exact h_comp g₁ g₂ (ih₁.2 a mid g₁ rfl) (ih₂.2 mid c g₂ rfl)
    · intro b' ih
      exact ⟨ih.2, fun a b'' g hg ↦ ih.1 a b'' g (by simpa using hg)⟩
  exact (hmain f.braid).1 c₁ c₂ f rfl

/-- `ColB(n)` is a connected groupoid: any two colorings are joined by a colored braid. -/
theorem nonempty_hom (c₁ c₂ : ColoredBraidGroupoid n) : Nonempty (c₁ ⟶ c₂) := by
  obtain ⟨b, hb⟩ := TauCeti.BraidGroup.permHom_surjective n (c₂.coloring⁻¹ * c₁.coloring)
  exact ⟨⟨b, by rw [hb, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]⟩⟩

/-- Canonical group isomorphism between the vertex automorphism group `Aut c` in `ColB(n)` and
the pure braid group `TauCeti.BraidGroup.pureSubgroup n`. -/
def autEquivPureSubgroup (c : ColoredBraidGroupoid n) :
    Aut c ≃* TauCeti.BraidGroup.pureSubgroup n where
  toFun x := ⟨x.asIso.hom.braid, TauCeti.BraidGroup.mem_pureSubgroup.mpr <| inv_eq_one.mp <|
    mul_left_cancel (a := c.coloring) (by simpa using x.asIso.hom.coloring_eq.symm)⟩
  invFun b := ⟨(Groupoid.isoEquivHom c c).symm
    ⟨b.1, by simp [TauCeti.BraidGroup.mem_pureSubgroup.mp b.2]⟩⟩
  left_inv x := by ext : 1; apply Iso.ext; ext; rfl
  right_inv b := by ext; rfl
  map_mul' x y := by
    ext; change (y.asIso.hom ≫ x.asIso.hom).braid = x.asIso.hom.braid * y.asIso.hom.braid; simp

/-- At the identity coloring `1`, `Aut (1 : ColoredBraidGroupoid n)` is canonically isomorphic to
`TauCeti.BraidGroup.pureSubgroup n` (`main-en.tex` L86). -/
abbrev autOneEquivPureSubgroup (n : ℕ) :
    Aut (1 : ColoredBraidGroupoid n) ≃* TauCeti.BraidGroup.pureSubgroup n :=
  autEquivPureSubgroup (1 : ColoredBraidGroupoid n)

/-- Canonical inclusion of `PB_n` (as a one-object groupoid) into `ColB(n)` at coloring `c`. -/
def pureSubgroupInclusion (c : ColoredBraidGroupoid n) :
    SingleObj (TauCeti.BraidGroup.pureSubgroup n) ⥤ ColoredBraidGroupoid n where
  obj _ := c
  map b := ⟨b.1, by simp [TauCeti.BraidGroup.mem_pureSubgroup.mp b.2]⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp] lemma pureSubgroupInclusion_obj (c : ColoredBraidGroupoid n)
    (x : SingleObj (TauCeti.BraidGroup.pureSubgroup n)) :
    (pureSubgroupInclusion c).obj x = c := by
  unfold pureSubgroupInclusion; rfl

@[simp] lemma pureSubgroupInclusion_map_braid (c : ColoredBraidGroupoid n)
    {x y : SingleObj (TauCeti.BraidGroup.pureSubgroup n)} (b : x ⟶ y) :
    ((pureSubgroupInclusion c).map b).braid = b.1 := by
  unfold pureSubgroupInclusion; rfl

/-- The inclusion of `SingleObj (pureSubgroup n)` into `ColB(n)` at `c` is fully faithful. -/
def pureSubgroupInclusion_fullyFaithful (c : ColoredBraidGroupoid n) :
    (pureSubgroupInclusion c).FullyFaithful where
  preimage f := ⟨f.braid, TauCeti.BraidGroup.mem_pureSubgroup.mpr <| inv_eq_one.mp <|
    mul_left_cancel (a := c.coloring) (by simpa using f.coloring_eq.symm)⟩
  map_preimage f := by ext; simp
  preimage_map f := Subtype.ext (by simp)

end ColoredBraidGroupoid

/-! ### 2. Generalized Colored Braid Groupoid on Injective Colorings -/

/-- Generalized colored braid groupoid on injective labelings `Fin n ↪ C` into color type `C`. -/
@[ext]
structure ColoredBraidOn (n : ℕ) (C : Type*) where
  /-- Injectively assigned color labels for the `n` basepoints. -/
  labeling : Fin n ↪ C

namespace ColoredBraidOn

variable {n : ℕ} {C : Type*}

/-- Morphisms in `ColoredBraidOn n C`: braids matching terminal and initial strand labels. -/
@[ext]
structure Hom {n : ℕ} {C : Type*} (c₁ c₂ : ColoredBraidOn n C) where
  /-- The underlying Artin braid on `n` strands. -/
  braid : TauCeti.BraidGroup n
  /-- Matching condition on injective color labelings. -/
  labeling_eq : c₂.labeling =
    ((TauCeti.BraidGroup.permHom n braid)⁻¹).toEmbedding.trans c₁.labeling

/-- Groupoid structure on `ColoredBraidOn n C`. -/
instance instGroupoid (n : ℕ) (C : Type*) : Groupoid (ColoredBraidOn n C) where
  Hom := Hom
  id c := ⟨1, by ext i; simp⟩
  comp f g := ⟨g.braid * f.braid, by ext i; simp [g.labeling_eq, f.labeling_eq, map_mul]⟩
  id_comp f := by apply Hom.ext; simp
  comp_id f := by apply Hom.ext; simp
  assoc f g h := by apply Hom.ext; simp [mul_assoc]
  inv f := ⟨f.braid⁻¹, by ext i; simp [f.labeling_eq]⟩
  inv_comp f := by apply Hom.ext; simp
  comp_inv f := by apply Hom.ext; simp

/-- Extensionality for morphisms in `ColoredBraidOn n C`. -/
@[ext] lemma hom_ext {c₁ c₂ : ColoredBraidOn n C} {f g : c₁ ⟶ c₂} (h : f.braid = g.braid) :
    f = g := Hom.ext h

@[simp] lemma id_braid (c : ColoredBraidOn n C) : (𝟙 c : c ⟶ c).braid = 1 := rfl
@[simp] lemma comp_braid {c₁ c₂ c₃ : ColoredBraidOn n C} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃) :
    (f ≫ g).braid = g.braid * f.braid := rfl
@[simp] lemma inv_braid {c₁ c₂ : ColoredBraidOn n C} (f : c₁ ⟶ c₂) :
    (CategoryTheory.inv f).braid = f.braid⁻¹ := by rw [← Groupoid.inv_eq_inv]; rfl

private noncomputable def labelingToPerm (c : ColoredBraidOn n (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective c.labeling
    ((Fintype.bijective_iff_injective_and_card c.labeling).mpr ⟨c.labeling.injective, rfl⟩)

@[simp] private lemma labelingToPerm_apply (c : ColoredBraidOn n (Fin n)) (i : Fin n) :
    labelingToPerm c i = c.labeling i := Equiv.ofBijective_apply _ _ i

/-- Equivalence of groupoids between `ColoredBraidGroupoid n` and `ColoredBraidOn n (Fin n)`. -/
noncomputable def equivColoredBraidGroupoid (n : ℕ) :
    ColoredBraidGroupoid n ≌ ColoredBraidOn n (Fin n) where
  functor :=
    { obj := fun c ↦ ⟨c.coloring.toEmbedding⟩
      map := fun f ↦ ⟨f.braid, by ext i; simp [f.coloring_eq]⟩
      map_id := fun _ ↦ by ext; rfl
      map_comp := fun _ _ ↦ by ext; rfl }
  inverse :=
    { obj := fun c ↦ ⟨labelingToPerm c⟩
      map := fun f ↦ ⟨f.braid, Equiv.Perm.ext fun i ↦ by
        simpa [Equiv.Perm.coe_mul] using congrArg (fun e : Fin n ↪ Fin n ↦ e i) f.labeling_eq⟩
      map_id := fun _ ↦ by ext; rfl
      map_comp := fun _ _ ↦ by ext; rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ (Groupoid.isoEquivHom _ _).symm ⟨1, by ext i; simp⟩)
    (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ (Groupoid.isoEquivHom _ _).symm ⟨1, by ext i; simp⟩)
    (fun _ ↦ by ext; simp)

end ColoredBraidOn

end Papers.arxiv_2606_20473
