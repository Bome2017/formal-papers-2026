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

public import Papers.arxiv_2610_30561.Closure
public import Papers.arxiv_2610_30561.PunctureDeletion

/-!
# Canonical Augmentation for LCD Codes

This file formalizes the canonical augmentation framework of Section 3.4 of Ishizuka
(arXiv:2610.30561v1): canonical labellings of coloured digraphs, Definition 3.6 (`c*(X)` and the
canonical parent `p(X) = δ(X, c*(X))`), Lemma 3.7 (`lem:cstar`), Lemma 3.8 (`lem:parent`), and
Theorem 3.9 (`thm:ca`).

## Main definitions

* `Papers.«arxiv-2610.30561».CanonicalLabelling`: a canonical labelling `λ_Γ : V ≃ Fin |V|` of
  coloured digraphs on `V` such that isomorphic digraphs become equal after relabelling, proved
  inhabited (`nonempty_canonicalLabelling`).
* `Papers.«arxiv-2610.30561».canonCoordPerm`,
  `Papers.«arxiv-2610.30561».canonCoordTernary`,
  `Papers.«arxiv-2610.30561».canonCoordQuaternary`: Definition 3.6 (`def:canonical`), the canonical
  coordinate `c*(X)` from the first vertex in the canonical labelling of the projector digraph (for
  permutation equivalence / binary codes) or block-decorated closure projector digraph (for ternary
  and quaternary Hermitian codes).
* `Papers.«arxiv-2610.30561».canonParent`: the canonical parent `p(X) = δ(X, c*(X))`
  (Definition 3.6).
* `Papers.«arxiv-2610.30561».IsCanonicalCoordEquivariant`: the orbit equivariance property of
  Lemma 3.7.
* `Papers.«arxiv-2610.30561».IsParentTransversal`, `Papers.«arxiv-2610.30561».acceptedExtensions`:
  the parent representative set `ℛ_{n-1}` and accepted extension set `𝒜(P)` of Section 3.4.

## Main results

* `Papers.«arxiv-2610.30561».nonempty_canonicalLabelling`: every finite vertex type admits a
  canonical labelling of coloured digraphs.
* `Papers.«arxiv-2610.30561».canonCoordPerm_equivariant`,
  `Papers.«arxiv-2610.30561».canonCoordBinary_equivariant`,
  `Papers.«arxiv-2610.30561».canonCoordTernary_equivariant`,
  `Papers.«arxiv-2610.30561».canonCoordQuaternary_equivariant`: **Lemma 3.7 (`lem:cstar`)** in all
  cases of the paper (general permutation equivalence, binary, ternary, and quaternary Hermitian).
* `Papers.«arxiv-2610.30561».canonParent_equiv`: **Lemma 3.8 (`lem:parent`)**, equivalent LCD codes
  have equivalent canonical parents.
* `Papers.«arxiv-2610.30561».canonical_augmentation_exact_representatives` (plus specializations
  `canonical_augmentation_binary`, `canonical_augmentation_ternary`,
  `canonical_augmentation_quaternary`): **Theorem 3.9 (`thm:ca`)**, choosing one representative per
  equivalence class in each `𝒜(P)` produces exactly one representative of every equivalence class
  of LCD `[n + 1, k]` codes.
-/

public section

noncomputable section

open Matrix Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Canonical labellings of coloured digraphs -/

section CanonicalLabelling

/-- A canonical labelling of coloured digraphs on a finite vertex set `V` assigns to each digraph
`Γ` a bijection `label Γ : V ≃ Fin (Fintype.card V)` such that isomorphic digraphs become equal
after relabelling (McKay 1998; McKay–Piperno 2014; Section 3.4, lines 448–450). -/
structure CanonicalLabelling (V α : Type*) [Fintype V] where
  /-- The canonical vertex numbering `λ_Γ : V ≃ Fin |V|`. -/
  label : ColouredDigraph V α → (V ≃ Fin (Fintype.card V))
  /-- Isomorphic coloured digraphs have identical relabelled canonical forms. -/
  canonical : ∀ {Γ₁ Γ₂ : ColouredDigraph V α}, Γ₁.AreIso Γ₂ →
    Γ₁.relabel (label Γ₁) = Γ₂.relabel (label Γ₂)

/-- If `Γ₁` and `Γ₂` are isomorphic coloured digraphs, then `ψ = λ_{Γ₂}⁻¹ ∘ λ_{Γ₁}` is an
isomorphism from `Γ₁` to `Γ₂`. -/
theorem CanonicalLabelling.isIso_symm_comp {V α : Type*} [Fintype V]
    (L : CanonicalLabelling V α) {Γ₁ Γ₂ : ColouredDigraph V α} (h : Γ₁.AreIso Γ₂) :
    Γ₁.IsIso Γ₂ ((L.label Γ₁).trans (L.label Γ₂).symm) := by
  have heq := L.canonical h
  rw [ColouredDigraph.isIso_iff_relabel_eq]
  ext i j
  have hij := congrArg (fun Γ : ColouredDigraph (Fin (Fintype.card V)) α ↦
    Γ.color (L.label Γ₂ i) (L.label Γ₂ j)) heq
  simpa only [ColouredDigraph.relabel_color, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply] using hij

/-- Every finite vertex set `V` and colour type `α` admit a canonical labelling. -/
theorem nonempty_canonicalLabelling (V α : Type*) [Fintype V] :
    Nonempty (CanonicalLabelling V α) := by
  let S : Setoid (ColouredDigraph V α) :=
    { r := ColouredDigraph.AreIso
      iseqv :=
        ⟨fun Γ ↦ (ColouredDigraph.areIso_iff Γ Γ).mpr
            ⟨Equiv.refl V, ColouredDigraph.isIso_refl Γ⟩,
         fun h ↦ by
           obtain ⟨e, he⟩ := (ColouredDigraph.areIso_iff _ _).mp h
           exact (ColouredDigraph.areIso_iff _ _).mpr ⟨e.symm, ColouredDigraph.isIso_symm he⟩,
         fun h₁ h₂ ↦ by
           obtain ⟨e₁, he₁⟩ := (ColouredDigraph.areIso_iff _ _).mp h₁
           obtain ⟨e₂, he₂⟩ := (ColouredDigraph.areIso_iff _ _).mp h₂
           exact (ColouredDigraph.areIso_iff _ _).mpr
             ⟨e₁.trans e₂, ColouredDigraph.isIso_trans he₁ he₂⟩⟩ }
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hrep : ∀ Γ : ColouredDigraph V α,
      ∃ e : V ≃ V, Γ.IsIso (Quotient.out (Quotient.mk S Γ)) e := fun Γ ↦
    (ColouredDigraph.areIso_iff _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk S Γ)).symm)
  let φ : ∀ Γ : ColouredDigraph V α, V ≃ V := fun Γ ↦ Classical.choose (hrep Γ)
  have hφ : ∀ Γ : ColouredDigraph V α, Γ.IsIso (Quotient.out (Quotient.mk S Γ)) (φ Γ) :=
    fun Γ ↦ Classical.choose_spec (hrep Γ)
  refine ⟨⟨fun Γ ↦ (φ Γ).trans e₀, fun {Γ₁ Γ₂} hiso ↦ ?_⟩⟩
  have hq : Quotient.out (Quotient.mk S Γ₁) = Quotient.out (Quotient.mk S Γ₂) := by
    rw [Quotient.sound hiso]
  ext a b
  simp only [ColouredDigraph.relabel_color, Equiv.symm_trans_apply]
  have h1 := (ColouredDigraph.isIso_iff _ _ _).mp (hφ Γ₁)
    ((φ Γ₁).symm (e₀.symm a)) ((φ Γ₁).symm (e₀.symm b))
  have h2 := (ColouredDigraph.isIso_iff _ _ _).mp (hφ Γ₂)
    ((φ Γ₂).symm (e₀.symm a)) ((φ Γ₂).symm (e₀.symm b))
  simp only [Equiv.apply_symm_apply] at h1 h2
  rw [← h1, ← h2, hq]

end CanonicalLabelling

/-! ### 2. Definition 3.6 and Lemma 3.7 (`lem:cstar`) for all projector digraphs -/

section CanonicalCoordinate

variable {F : Type*} [Field F] {n : ℕ}

private theorem coordPerm_eq_of_eq_monomialEquiv {ι : Type*} {g : (ι → F) ≃ₗ[F] (ι → F)}
    (hg : g ∈ monomialGroup F ι) {u : ι → Fˣ} {e : Equiv.Perm ι}
    (h : monomialEquiv u e = g) : coordPerm hg = e := by
  subst h
  exact coordPerm_monomialEquiv u e

private theorem coordUnits_eq_of_eq_monomialEquiv {ι : Type*} {g : (ι → F) ≃ₗ[F] (ι → F)}
    (hg : g ∈ monomialGroup F ι) {u : ι → Fˣ} {e : Equiv.Perm ι}
    (h : monomialEquiv u e = g) : coordUnits hg = u := by
  subst h
  exact coordUnits_monomialEquiv u e

/-- The orbit equivariance property of **Lemma 3.7 (`lem:cstar`)**: for every `σ`-LCD code `X` of
length `n + 1` and every `g ∈ 𝒢_{n+1}`, `c*(X) g` lies in the `Aut(Xg)`-orbit of `c*(Xg)`. -/
def IsCanonicalCoordEquivariant (σ : F ≃+* F)
    (cStar : LinearCode F (Fin (n + 1)) → Fin (n + 1)) : Prop :=
  ∀ {X : LinearCode F (Fin (n + 1))}, IsGaloisLCD σ X →
    ∀ {g : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)}
      (hg : g ∈ codeEquivGroup σ (Fin (n + 1))),
      ∃ (h : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F))
        (hh : h ∈ codeAut σ (X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)))),
        coordPerm (codeEquivGroup_le_monomialGroup σ _ (mem_codeAut.mp hh).1)
          (coordPerm (codeEquivGroup_le_monomialGroup σ _ hg) (cStar X)) =
          cStar (X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)))

/-- **Definition 3.6 (`def:canonical`), canonical parent**: `p(X) = δ(X, c*(X))`. -/
def canonParent (σ : F ≃+* F) (cStar : LinearCode F (Fin (n + 1)) → Fin (n + 1))
    (X : LinearCode F (Fin (n + 1))) : LinearCode F (Fin n) :=
  deletion σ X (cStar X)

theorem canonParent_def (σ : F ≃+* F) (cStar : LinearCode F (Fin (n + 1)) → Fin (n + 1))
    (X : LinearCode F (Fin (n + 1))) :
    canonParent σ cStar X = deletion σ X (cStar X) := by rfl

/-- **Definition 3.6 (`def:canonical`), permutation / binary case**: `c*(X)` is the coordinate
coming first (label `0`) in the canonical labelling `L` of `projectorDigraph σ X`. -/
def canonCoordPerm (L : CanonicalLabelling (Fin (n + 1)) F) (σ : F ≃+* F)
    (X : LinearCode F (Fin (n + 1))) : Fin (n + 1) :=
  (L.label (projectorDigraph σ X)).symm (Fin.cast (Fintype.card_fin (n + 1)).symm 0)

/-- **Lemma 3.7 (`lem:cstar`), permutation-group case**: whenever `codeEquivGroup σ (Fin (n + 1))`
equals `permutationGroup F (Fin (n + 1))` (which covers `𝔽_2` and all non-unitary-monomial fields),
`canonCoordPerm L σ` satisfies the orbit equivariance property of Lemma 3.7. -/
theorem canonCoordPerm_equivariant (L : CanonicalLabelling (Fin (n + 1)) F) {σ : F ≃+* F}
    (hperm : codeEquivGroup σ (Fin (n + 1)) = permutationGroup F (Fin (n + 1))) :
    IsCanonicalCoordEquivariant σ (canonCoordPerm L σ) := by
  unfold IsCanonicalCoordEquivariant
  intro X hX g hg
  set Y := X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))
  have hY : IsGaloisLCD σ Y := (isGaloisLCD_map_iff_of_mem_codeEquivGroup hg X).mpr hX
  have hgP : g ∈ permutationGroup F (Fin (n + 1)) := hperm ▸ hg
  obtain ⟨φ, hφg⟩ := mem_permutationGroup.mp hgP
  have hφ_eq : coordPerm (codeEquivGroup_le_monomialGroup σ _ hg) = φ :=
    coordPerm_eq_of_eq_monomialEquiv _ (by rw [monomialEquiv_one]; exact hφg)
  have hYφ : X.map (LinearEquiv.funCongrLeft F F φ.symm :
      (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) = Y := by
    rw [hφg]
  have hφIso : (projectorDigraph σ X).IsIso (projectorDigraph σ Y) φ :=
    (map_funCongrLeft_eq_iff_projectorDigraph_isIso hX hY φ).mp hYφ
  have hψIso := L.isIso_symm_comp ((ColouredDigraph.areIso_iff _ _).mpr ⟨φ, hφIso⟩)
  let ψ : Equiv.Perm (Fin (n + 1)) :=
    (L.label (projectorDigraph σ X)).trans (L.label (projectorDigraph σ Y)).symm
  let α : Equiv.Perm (Fin (n + 1)) := φ.symm.trans ψ
  have hαIso : (projectorDigraph σ Y).IsIso (projectorDigraph σ Y) α :=
    ColouredDigraph.isIso_trans (ColouredDigraph.isIso_symm hφIso) hψIso
  let h : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) := LinearEquiv.funCongrLeft F F α.symm
  have hhAut : h ∈ codeAut σ Y := by
    rw [mem_codeAut]
    refine ⟨permutationGroup_le_codeEquivGroup σ _ (funCongrLeft_mem_permutationGroup α), ?_⟩
    exact (map_funCongrLeft_eq_iff_projectorDigraph_isIso hY hY α).mpr hαIso
  refine ⟨h, hhAut, ?_⟩
  have hh_perm : coordPerm (codeEquivGroup_le_monomialGroup σ _ (mem_codeAut.mp hhAut).1) = α :=
    coordPerm_eq_of_eq_monomialEquiv _ (monomialEquiv_one α)
  rw [hh_perm, hφ_eq]
  change ψ (φ.symm (φ (canonCoordPerm L σ X))) = canonCoordPerm L σ Y
  simp [ψ, canonCoordPerm]

/-- **Lemma 3.7 (`lem:cstar`), binary case (`q = 2`)**. -/
theorem canonCoordBinary_equivariant (L : CanonicalLabelling (Fin (n + 1)) (ZMod 2)) :
    IsCanonicalCoordEquivariant (RingEquiv.refl (ZMod 2))
      (canonCoordPerm L (RingEquiv.refl (ZMod 2))) := by
  refine canonCoordPerm_equivariant L ?_
  rw [codeEquivGroup_of_isUnitaryMonomial isUnitaryMonomial_zmod_two,
    monomialGroup_eq_permutationGroup]

private local instance instFactPrimeThreeCA : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Definition 3.6 (`def:canonical`), ternary case (`q = 3`)**: `c*(X)` is the coordinate whose
closure block contains the first vertex (label `0`) in the canonical labelling `L` of
`ternaryClosureDigraph X`. -/
def canonCoordTernary
    (L : CanonicalLabelling (Fin (n + 1) × (ZMod 3)ˣ) (ZMod 3 × Bool))
    (X : LinearCode (ZMod 3) (Fin (n + 1))) : Fin (n + 1) :=
  ((L.label (ternaryClosureDigraph X)).symm
    (⟨0, Fintype.card_pos_iff.mpr ⟨(0, 1)⟩⟩ : Fin (Fintype.card (Fin (n + 1) × (ZMod 3)ˣ)))).1

/-- **Lemma 3.7 (`lem:cstar`), ternary case (`q = 3`)**: `canonCoordTernary L` satisfies the orbit
equivariance property of Lemma 3.7. -/
theorem canonCoordTernary_equivariant
    (L : CanonicalLabelling (Fin (n + 1) × (ZMod 3)ˣ) (ZMod 3 × Bool)) :
    IsCanonicalCoordEquivariant (RingEquiv.refl (ZMod 3)) (canonCoordTernary L) := by
  unfold IsCanonicalCoordEquivariant
  intro X hX g hg
  set σ := RingEquiv.refl (ZMod 3)
  set Y := X.map (g : (Fin (n + 1) → ZMod 3) →ₗ[ZMod 3] (Fin (n + 1) → ZMod 3))
  have hY : IsGaloisLCD σ Y := (isGaloisLCD_map_iff_of_mem_codeEquivGroup hg X).mpr hX
  have hgM : g ∈ monomialGroup (ZMod 3) (Fin (n + 1)) := codeEquivGroup_le_monomialGroup σ _ hg
  let u := coordUnits hgM
  let e := coordPerm hgM
  have hgue : monomialEquiv u e = g := monomialEquiv_coordUnits_coordPerm hgM
  have hs : ∑ a : (ZMod 3)ˣ, (a : ZMod 3) * σ (a : ZMod 3) ≠ 0 := by
    simpa [σ, sq] using sum_units_sq_ne_zero_iff (F := ZMod 3).mpr (Or.inr (ZMod.card 3))
  have hX' : IsGaloisLCD σ (closureCode X) := (isGaloisLCD_closureCode_iff hs X).mpr hX
  have hY' : IsGaloisLCD σ (closureCode Y) := (isGaloisLCD_closureCode_iff hs Y).mpr hY
  let φ : Equiv.Perm (Fin (n + 1) × (ZMod 3)ˣ) := closurePerm u e
  have hφIso : (ternaryClosureDigraph X).IsIso (ternaryClosureDigraph Y) φ := by
    rw [ternaryClosureDigraph_isIso_iff, isBlockScalarDigraphIso_iff]
    refine ⟨isBlockScalarPerm_closurePerm u e, ?_⟩
    rw [← map_funCongrLeft_eq_iff_projectorDigraph_isIso hX' hY', ← closureCode_map_monomialEquiv,
      hgue]
  let ψ : Equiv.Perm (Fin (n + 1) × (ZMod 3)ˣ) :=
    (L.label (ternaryClosureDigraph X)).trans (L.label (ternaryClosureDigraph Y)).symm
  have hψIso : (ternaryClosureDigraph X).IsIso (ternaryClosureDigraph Y) ψ :=
    L.isIso_symm_comp ((ColouredDigraph.areIso_iff _ _).mpr ⟨φ, hφIso⟩)
  let α : Equiv.Perm (Fin (n + 1) × (ZMod 3)ˣ) := φ.symm.trans ψ
  have hαIso : (ternaryClosureDigraph Y).IsIso (ternaryClosureDigraph Y) α :=
    ColouredDigraph.isIso_trans (ColouredDigraph.isIso_symm hφIso) hψIso
  have hαBS : IsBlockScalarPerm α ∧
      (projectorDigraph σ (closureCode Y)).IsIso (projectorDigraph σ (closureCode Y)) α :=
    (isBlockScalarDigraphIso_iff _ _ _).mp ((ternaryClosureDigraph_isIso_iff Y Y α).mp hαIso)
  obtain ⟨v, d, hαEq⟩ := (isBlockScalarPerm_iff_exists_closurePerm α).mp hαBS.1
  let h : (Fin (n + 1) → ZMod 3) ≃ₗ[ZMod 3] (Fin (n + 1) → ZMod 3) := monomialEquiv v d
  have hhAut : h ∈ codeAut σ Y := by
    rw [codeAut_of_isUnitaryMonomial isUnitaryMonomial_zmod_three, mem_monomialAut]
    refine ⟨monomialEquiv_mem_monomialGroup v d, closureCode_injective ?_⟩
    rw [closureCode_map_monomialEquiv, map_funCongrLeft_eq_iff_projectorDigraph_isIso hY' hY']
    exact hαEq ▸ hαBS.2
  refine ⟨h, hhAut, ?_⟩
  have hhPerm : coordPerm (codeEquivGroup_le_monomialGroup σ _ (mem_codeAut.mp hhAut).1) = d :=
    coordPerm_monomialEquiv v d
  rw [hhPerm]
  let z0 : Fin (Fintype.card (Fin (n + 1) × (ZMod 3)ˣ)) :=
    ⟨0, Fintype.card_pos_iff.mpr ⟨(0, 1)⟩⟩
  let pX : Fin (n + 1) × (ZMod 3)ˣ := (L.label (ternaryClosureDigraph X)).symm z0
  have hψp : ψ pX = (L.label (ternaryClosureDigraph Y)).symm z0 := by
    simp [ψ, pX]
  have hαφ : α (φ pX) = ψ pX := by
    simp [α]
  have hfst : (α (φ pX)).1 = d (e pX.1) := by
    rw [← hαEq]
    change ((closurePerm v d) ((closurePerm u e) (pX.1, pX.2))).1 = d (e pX.1)
    rw [closurePerm_apply, closurePerm_apply]
  change d (e pX.1) = ((L.label (ternaryClosureDigraph Y)).symm z0).1
  rw [← hfst, hαφ, hψp]

/-- **Definition 3.6 (`def:canonical`), quaternary Hermitian case (`q = 4`)**: `c*(X)` is the
coordinate whose closure block contains the first vertex (label `0`) in the canonical labelling `L`
of `quaternaryClosureDigraph ω X`. -/
def canonCoordQuaternary [Fintype F] [DecidableEq F] [CharP F 2]
    (L : CanonicalLabelling (Fin (n + 1) × Fˣ) (F × Bool)) (ω : Fˣ)
    (X : LinearCode F (Fin (n + 1))) : Fin (n + 1) :=
  ((L.label (quaternaryClosureDigraph ω X)).symm
    (⟨0, Fintype.card_pos_iff.mpr ⟨(0, 1)⟩⟩ : Fin (Fintype.card (Fin (n + 1) × Fˣ)))).1

/-- **Lemma 3.7 (`lem:cstar`), quaternary Hermitian case (`q = 4`)**: `canonCoordQuaternary L ω`
satisfies the orbit equivariance property of Lemma 3.7. -/
theorem canonCoordQuaternary_equivariant [Fintype F] [DecidableEq F] [CharP F 2]
    (hF : Nat.card F = 4) (ω : Fˣ) (hω : (ω : F) ^ 2 + (ω : F) + 1 = 0)
    (L : CanonicalLabelling (Fin (n + 1) × Fˣ) (F × Bool)) :
    IsCanonicalCoordEquivariant (frobeniusEquiv F 2) (canonCoordQuaternary L ω) := by
  unfold IsCanonicalCoordEquivariant
  intro X hX g hg
  set σ := frobeniusEquiv F 2
  set Y := X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))
  have hY : IsGaloisLCD σ Y := (isGaloisLCD_map_iff_of_mem_codeEquivGroup hg X).mpr hX
  have hgM : g ∈ monomialGroup F (Fin (n + 1)) := codeEquivGroup_le_monomialGroup σ _ hg
  let u := coordUnits hgM
  let e := coordPerm hgM
  have hgue : monomialEquiv u e = g := monomialEquiv_coordUnits_coordPerm hgM
  have hcard : Fintype.card F = 2 ^ 2 := by simpa [Nat.card_eq_fintype_card] using hF
  have hs : ∑ a : Fˣ, (a : F) * σ (a : F) ≠ 0 := by
    have hpow : ∀ a : Fˣ, (a : F) * σ (a : F) = (a : F) ^ (2 + 1) := fun a ↦ by
      change (a : F) * (a : F) ^ 2 = (a : F) ^ (2 + 1)
      ring
    have hne := (sum_units_norm_ne_zero_iff (F := F) (p := 2) hcard).mpr rfl
    rwa [show (∑ a : Fˣ, (a : F) * σ (a : F)) = ∑ a : Fˣ, (a : F) ^ (2 + 1) from
      Finset.sum_congr rfl fun a _ ↦ hpow a]
  have hX' : IsGaloisLCD σ (closureCode X) := (isGaloisLCD_closureCode_iff hs X).mpr hX
  have hY' : IsGaloisLCD σ (closureCode Y) := (isGaloisLCD_closureCode_iff hs Y).mpr hY
  let φ : Equiv.Perm (Fin (n + 1) × Fˣ) := closurePerm u e
  have hφIso : (quaternaryClosureDigraph ω X).IsIso (quaternaryClosureDigraph ω Y) φ := by
    rw [quaternaryClosureDigraph_isIso_iff hF ω hω, isBlockScalarDigraphIso_iff]
    refine ⟨isBlockScalarPerm_closurePerm u e, ?_⟩
    rw [← map_funCongrLeft_eq_iff_projectorDigraph_isIso hX' hY', ← closureCode_map_monomialEquiv,
      hgue]
  let ψ : Equiv.Perm (Fin (n + 1) × Fˣ) :=
    (L.label (quaternaryClosureDigraph ω X)).trans (L.label (quaternaryClosureDigraph ω Y)).symm
  have hψIso : (quaternaryClosureDigraph ω X).IsIso (quaternaryClosureDigraph ω Y) ψ :=
    L.isIso_symm_comp ((ColouredDigraph.areIso_iff _ _).mpr ⟨φ, hφIso⟩)
  let α : Equiv.Perm (Fin (n + 1) × Fˣ) := φ.symm.trans ψ
  have hαIso : (quaternaryClosureDigraph ω Y).IsIso (quaternaryClosureDigraph ω Y) α :=
    ColouredDigraph.isIso_trans (ColouredDigraph.isIso_symm hφIso) hψIso
  have hαBS : IsBlockScalarPerm α ∧
      (projectorDigraph σ (closureCode Y)).IsIso (projectorDigraph σ (closureCode Y)) α :=
    (isBlockScalarDigraphIso_iff _ _ _).mp
      ((quaternaryClosureDigraph_isIso_iff hF ω hω Y Y α).mp hαIso)
  obtain ⟨v, d, hαEq⟩ := (isBlockScalarPerm_iff_exists_closurePerm α).mp hαBS.1
  let h : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) := monomialEquiv v d
  have hhAut : h ∈ codeAut σ Y := by
    rw [codeAut_of_isUnitaryMonomial (isUnitaryMonomial_quaternary hF), mem_monomialAut]
    refine ⟨monomialEquiv_mem_monomialGroup v d, closureCode_injective ?_⟩
    rw [closureCode_map_monomialEquiv, map_funCongrLeft_eq_iff_projectorDigraph_isIso hY' hY']
    exact hαEq ▸ hαBS.2
  refine ⟨h, hhAut, ?_⟩
  have hhPerm : coordPerm (codeEquivGroup_le_monomialGroup σ _ (mem_codeAut.mp hhAut).1) = d :=
    coordPerm_monomialEquiv v d
  rw [hhPerm]
  let z0 : Fin (Fintype.card (Fin (n + 1) × Fˣ)) :=
    ⟨0, Fintype.card_pos_iff.mpr ⟨(0, 1)⟩⟩
  let pX : Fin (n + 1) × Fˣ := (L.label (quaternaryClosureDigraph ω X)).symm z0
  have hψp : ψ pX = (L.label (quaternaryClosureDigraph ω Y)).symm z0 := by
    simp [ψ, pX]
  have hαφ : α (φ pX) = ψ pX := by
    simp [α]
  have hfst : (α (φ pX)).1 = d (e pX.1) := by
    rw [← hαEq]
    change ((closurePerm v d) ((closurePerm u e) (pX.1, pX.2))).1 = d (e pX.1)
    rw [closurePerm_apply, closurePerm_apply]
  change d (e pX.1) = ((L.label (quaternaryClosureDigraph ω Y)).symm z0).1
  rw [← hfst, hαφ, hψp]

end CanonicalCoordinate

/-! ### 3. Lemma 3.8 (`lem:parent`) and Theorem 3.9 (`thm:ca`) -/

section CanonicalAugmentationTheorem

variable {F : Type*} [Field F] {n k : ℕ}

/-- **Lemma 3.8 (`lem:parent`)**: if `X` and `Y` are equivalent `σ`-LCD codes of length `n + 1`,
then their canonical parents `p(X)` and `p(Y)` are equivalent. -/
theorem canonParent_equiv {σ : F ≃+* F}
    {cStar : LinearCode F (Fin (n + 1)) → Fin (n + 1)}
    (hcStar : IsCanonicalCoordEquivariant σ cStar)
    {X Y : LinearCode F (Fin (n + 1))} (hX : IsGaloisLCD σ X)
    (hXY : AreCodeEquivalent σ X Y) :
    AreCodeEquivalent σ (canonParent σ cStar X) (canonParent σ cStar Y) := by
  obtain ⟨g, hg, rfl⟩ := (areCodeEquivalent_def _ _ _).mp hXY
  obtain ⟨h, hhAut, hhEq⟩ := hcStar hX hg
  have hhG : h ∈ codeEquivGroup σ (Fin (n + 1)) := (mem_codeAut.mp hhAut).1
  have hhMap : (X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))).map
      (h : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) =
      X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) := (mem_codeAut.mp hhAut).2
  let g' : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) := h * g
  have hg'Mem : g' ∈ codeEquivGroup σ (Fin (n + 1)) := mul_mem hhG hg
  have hg'Map : X.map (g' : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) =
      X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) := by
    change X.map ((g.trans h : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) :
      (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) = _
    rw [LinearEquiv.coe_trans, Submodule.map_comp, hhMap]
  have hg'Coord : coordPerm (codeEquivGroup_le_monomialGroup σ _ hg'Mem) (cStar X) =
      cStar (X.map (g : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))) := by
    have hmul := coordPerm_mul (codeEquivGroup_le_monomialGroup σ _ hhG)
      (codeEquivGroup_le_monomialGroup σ _ hg)
    simpa [g', hmul, Equiv.trans_apply] using hhEq
  have hdel := deletion_map_eq hX hg'Mem (cStar X)
  rw [hg'Map, hg'Coord] at hdel
  exact (areCodeEquivalent_def _ _ _).mpr
    ⟨deleteCoordMap (codeEquivGroup_le_monomialGroup σ _ hg'Mem) (cStar X),
      deleteCoordMap_mem_codeEquivGroup hg'Mem (cStar X), hdel.symm⟩

private def liftFixLastPerm (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun k ↦ (e k).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun k ↦ (e.symm k).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp
    · simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp
    · simp

/-- Lifting a monomial equivalence `f ∈ 𝒢_n` on `Fin n` to `f̂ ∈ 𝒢_{n+1}` acting as `f` on the
first `n` coordinates and fixing `Fin.last n` (proof of Theorem 3.9, line 489). -/
def liftFixLast {f : (Fin n → F) ≃ₗ[F] (Fin n → F)} (hf : f ∈ monomialGroup F (Fin n)) :
    (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) :=
  monomialEquiv
    (Fin.lastCases (motive := fun _ ↦ Fˣ) 1 (coordUnits hf))
    (liftFixLastPerm (coordPerm hf))

theorem liftFixLast_mem_monomialGroup {f : (Fin n → F) ≃ₗ[F] (Fin n → F)}
    (hf : f ∈ monomialGroup F (Fin n)) :
    liftFixLast hf ∈ monomialGroup F (Fin (n + 1)) :=
  monomialEquiv_mem_monomialGroup _ _

theorem liftFixLast_mem_codeEquivGroup {σ : F ≃+* F} {f : (Fin n → F) ≃ₗ[F] (Fin n → F)}
    (hf : f ∈ codeEquivGroup σ (Fin n)) :
    liftFixLast (codeEquivGroup_le_monomialGroup σ _ hf) ∈ codeEquivGroup σ (Fin (n + 1)) := by
  by_cases hU : IsUnitaryMonomial σ
  · rw [codeEquivGroup_of_isUnitaryMonomial hU]
    exact liftFixLast_mem_monomialGroup _
  · have hfM := codeEquivGroup_le_monomialGroup σ _ hf
    rw [codeEquivGroup_of_not_isUnitaryMonomial hU] at hf ⊢
    obtain ⟨e, he⟩ := mem_permutationGroup.mp hf
    have hu1 : coordUnits hfM = 1 :=
      coordUnits_eq_of_eq_monomialEquiv hfM (by rw [monomialEquiv_one]; exact he)
    have hunit1 : Fin.lastCases (motive := fun _ ↦ Fˣ) 1 (coordUnits hfM) = 1 := by
      ext j
      refine Fin.lastCases (by simp) (fun k ↦ by simp [hu1]) j
    have hmap : liftFixLast hfM =
        LinearEquiv.funCongrLeft F F (liftFixLastPerm (coordPerm hfM)).symm := by
      rw [liftFixLast, hunit1, monomialEquiv_one]
    exact hmap ▸ funCongrLeft_mem_permutationGroup _

theorem coordPerm_liftFixLast_last {f : (Fin n → F) ≃ₗ[F] (Fin n → F)}
    (hf : f ∈ monomialGroup F (Fin n)) :
    coordPerm (liftFixLast_mem_monomialGroup hf) (Fin.last n) = Fin.last n := by
  change coordPerm (monomialEquiv_mem_monomialGroup _ _) (Fin.last n) = Fin.last n
  rw [coordPerm_monomialEquiv]
  simp [liftFixLastPerm]

theorem deleteCoordMap_liftFixLast {f : (Fin n → F) ≃ₗ[F] (Fin n → F)}
    (hf : f ∈ monomialGroup F (Fin n)) :
    deleteCoordMap (liftFixLast_mem_monomialGroup hf) (Fin.last n) = f := by
  refine LinearEquiv.ext fun x ↦ funext fun k ↦ ?_
  have hperm : coordPerm (liftFixLast_mem_monomialGroup hf) = liftFixLastPerm (coordPerm hf) :=
    coordPerm_monomialEquiv _ _
  have hunits : coordUnits (liftFixLast_mem_monomialGroup hf) =
      Fin.lastCases (motive := fun _ ↦ Fˣ) 1 (coordUnits hf) :=
    coordUnits_monomialEquiv _ _
  have hdel : deleteCoordPerm (coordPerm (liftFixLast_mem_monomialGroup hf)) (Fin.last n) =
      coordPerm hf := by
    ext j
    have h1 := succAbove_deleteCoordPerm
      (coordPerm (liftFixLast_mem_monomialGroup hf)) (Fin.last n) j
    have hlast : coordPerm (liftFixLast_mem_monomialGroup hf) (Fin.last n) = Fin.last n :=
      coordPerm_liftFixLast_last hf
    have hrhs : coordPerm (liftFixLast_mem_monomialGroup hf) j.castSucc =
        ((coordPerm hf) j).castSucc := by
      rw [hperm]
      simp [liftFixLastPerm]
    rw [hlast, Fin.succAbove_last, hrhs] at h1
    exact congrArg Fin.val (Fin.castSucc_injective n h1)
  conv_rhs => rw [← monomialEquiv_coordUnits_coordPerm hf]
  simp only [deleteCoordMap_def, hdel, hunits, monomialEquiv_apply, Fin.succAbove_last,
    Fin.lastCases_castSucc]

/-- A set `R` of codes of length `n` is a *parent transversal* (`ℛ_{n-1}` in Section 3.4) for
target dimension `k` if its elements are pairwise inequivalent `σ`-LCD codes of dimension `k` or
`k - 1`, and every `σ`-LCD code of length `n` and dimension `k` or `k - 1` is equivalent to some
code in `R`. -/
def IsParentTransversal (σ : F ≃+* F) (n k : ℕ) (R : Set (LinearCode F (Fin n))) : Prop :=
  (∀ P ∈ R, IsGaloisLCD σ P ∧ (Module.finrank F P = k ∨ Module.finrank F P + 1 = k)) ∧
  (∀ P ∈ R, ∀ Q ∈ R, AreCodeEquivalent σ P Q → P = Q) ∧
  (∀ P : LinearCode F (Fin n),
    IsGaloisLCD σ P → (Module.finrank F P = k ∨ Module.finrank F P + 1 = k) →
      ∃ Q ∈ R, AreCodeEquivalent σ P Q)

/-- The set `𝒜(P)` of accepted LCD `[n + 1, k]` extensions of a parent code `P` (Section 3.4,
lines 469–475): `X` is a `σ`-LCD `[n + 1, k]` extension of `P` satisfying
(i) `δ(X, last n) = P` and
(ii) `last n` lies in the `Aut(X)`-orbit of `c*(X)`. -/
def acceptedExtensions (σ : F ≃+* F) (cStar : LinearCode F (Fin (n + 1)) → Fin (n + 1))
    (k : ℕ) (P : LinearCode F (Fin n)) : Set (LinearCode F (Fin (n + 1))) :=
  {X | IsGaloisLCD σ X ∧ Module.finrank F X = k ∧ IsExtension P X ∧
    deletion σ X (Fin.last n) = P ∧
    ∃ (a : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) (ha : a ∈ codeAut σ X),
      coordPerm (codeEquivGroup_le_monomialGroup σ _ (mem_codeAut.mp ha).1) (cStar X) = Fin.last n}

/-- **Theorem 3.9 (`thm:ca`)**: let `R` be a parent transversal `ℛ_{n-1}` of `σ`-LCD codes of
length `n` and dimensions `k - 1` and `k`. For each `P ∈ R`, let `S P ⊆ 𝒜(P)` choose exactly one
representative from each equivalence class of codes in `𝒜(P)`. Then `⋃ P ∈ R, S P` contains
**exactly one** representative of every equivalence class of `σ`-LCD `[n + 1, k]` codes. -/
theorem canonical_augmentation_exact_representatives {σ : F ≃+* F} (hσ : Function.Involutive σ)
    {cStar : LinearCode F (Fin (n + 1)) → Fin (n + 1)}
    (hcStar : IsCanonicalCoordEquivariant σ cStar)
    {R : Set (LinearCode F (Fin n))} (hR : IsParentTransversal σ n k R)
    {S : LinearCode F (Fin n) → Set (LinearCode F (Fin (n + 1)))}
    (hS_sub : ∀ P ∈ R, S P ⊆ acceptedExtensions σ cStar k P)
    (hS_cover : ∀ P ∈ R, ∀ X ∈ acceptedExtensions σ cStar k P,
      ∃ Y ∈ S P, AreCodeEquivalent σ X Y)
    (hS_uniq : ∀ P ∈ R, ∀ X ∈ S P, ∀ Y ∈ S P, AreCodeEquivalent σ X Y → X = Y) :
    let U := ⋃ P ∈ R, S P
    (∀ X ∈ U, IsGaloisLCD σ X ∧ Module.finrank F X = k) ∧
    (∀ X : LinearCode F (Fin (n + 1)), IsGaloisLCD σ X → Module.finrank F X = k →
      ∃ Y ∈ U, AreCodeEquivalent σ X Y) ∧
    (∀ X ∈ U, ∀ Y ∈ U, AreCodeEquivalent σ X Y → X = Y) := by
  intro U
  refine ⟨?_, ?_, ?_⟩
  · -- Every code in `U` is a `σ`-LCD `[n + 1, k]` code.
    intro X hXU
    obtain ⟨P, hPR, hXSP⟩ := Set.mem_iUnion₂.mp hXU
    have hXA := hS_sub P hPR hXSP
    dsimp only [acceptedExtensions, Set.mem_ofPred_eq] at hXA
    exact ⟨hXA.1, hXA.2.1⟩
  · -- *Every class occurs.*
    intro X hX hdimX
    let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap (cStar X) (Fin.last n)
    let gπ : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) := LinearEquiv.funCongrLeft F F π.symm
    have hgπ : gπ ∈ codeEquivGroup σ (Fin (n + 1)) :=
      permutationGroup_le_codeEquivGroup σ _ (funCongrLeft_mem_permutationGroup π)
    have hgπ_perm : coordPerm (codeEquivGroup_le_monomialGroup σ _ hgπ) = π :=
      coordPerm_eq_of_eq_monomialEquiv _ (monomialEquiv_one π)
    let X' := X.map (gπ : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))
    have hX' : IsGaloisLCD σ X' := (isGaloisLCD_map_iff_of_mem_codeEquivGroup hgπ X).mpr hX
    have hX'dim : Module.finrank F X' = k := (LinearEquiv.finrank_map_eq gπ X).trans hdimX
    obtain ⟨a₀, ha₀Aut, ha₀Eq⟩ := hcStar hX hgπ
    have ha₀G : a₀ ∈ codeEquivGroup σ (Fin (n + 1)) := (mem_codeAut.mp ha₀Aut).1
    have ha₀' : coordPerm (codeEquivGroup_le_monomialGroup σ _ (inv_mem ha₀G)) (cStar X') =
        Fin.last n := by
      rw [coordPerm_inv (codeEquivGroup_le_monomialGroup σ _ ha₀G), ← ha₀Eq,
        Equiv.symm_apply_apply, hgπ_perm]
      exact Equiv.swap_apply_left _ _
    have hdelX' : IsGaloisLCD σ (deletion σ X' (Fin.last n)) ∧
        (Module.finrank F (deletion σ X' (Fin.last n)) = k ∨
          Module.finrank F (deletion σ X' (Fin.last n)) + 1 = k) := by
      simpa [hX'dim] using isGaloisLCD_deletion hσ hX' (Fin.last n)
    obtain ⟨P, hPR, hPeq⟩ := hR.2.2 (deletion σ X' (Fin.last n)) hdelX'.1 hdelX'.2
    obtain ⟨f, hfG, hfMap⟩ := (areCodeEquivalent_def _ _ _).mp hPeq
    have hfM : f ∈ monomialGroup F (Fin n) := codeEquivGroup_le_monomialGroup σ _ hfG
    let fhat : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) := liftFixLast hfM
    have hfhatG : fhat ∈ codeEquivGroup σ (Fin (n + 1)) := liftFixLast_mem_codeEquivGroup hfG
    have hfhat_last : coordPerm (codeEquivGroup_le_monomialGroup σ _ hfhatG) (Fin.last n) =
        Fin.last n := coordPerm_liftFixLast_last hfM
    let X'' := X'.map (fhat : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))
    have hX'' : IsGaloisLCD σ X'' := (isGaloisLCD_map_iff_of_mem_codeEquivGroup hfhatG X').mpr hX'
    have hX''dim : Module.finrank F X'' = k := (LinearEquiv.finrank_map_eq fhat X').trans hX'dim
    have hX''del : deletion σ X'' (Fin.last n) = P := by
      have h1 := deletion_map_eq hX' hfhatG (Fin.last n)
      rw [hfhat_last, deleteCoordMap_liftFixLast hfM, hfMap] at h1
      exact h1
    have hX''ext : IsExtension P X'' := hX''del ▸ isExtension_of_deletion_last hσ hX''
    -- Condition (ii) for `X''`: `Fin.last n` is in the `Aut(X'')`-orbit of `c*(X'')`.
    obtain ⟨b, hbAut, hbEq⟩ := hcStar hX' hfhatG
    have hbG : b ∈ codeEquivGroup σ (Fin (n + 1)) := (mem_codeAut.mp hbAut).1
    let a : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) := fhat * a₀⁻¹ * fhat⁻¹ * b⁻¹
    have haAut : a ∈ codeAut σ X'' := by
      have hconj : fhat * a₀⁻¹ * fhat⁻¹ ∈ codeAut σ X'' := by
        rw [mem_codeAut]
        refine ⟨mul_mem (mul_mem hfhatG (inv_mem ha₀G)) (inv_mem hfhatG), ?_⟩
        have ha₀inv : X'.map ((a₀⁻¹ : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) :
            (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) = X' :=
          (mem_codeAut.mp (inv_mem ha₀Aut)).2
        have hfinv : X''.map ((fhat⁻¹ : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) :
            (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) = X' := by
          have : (fhat⁻¹ : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) = fhat.symm := rfl
          rw [this]
          exact (Submodule.map_symm_eq_iff _).mpr rfl
        calc
          X''.map ((fhat * a₀⁻¹ * fhat⁻¹ : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) :
              (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))
              = (X''.map ((fhat⁻¹ : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) :
                  (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))).map
                  ((fhat * a₀⁻¹ : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) :
                    (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) := by
                rw [LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans, Submodule.map_comp]
          _ = (X'.map ((a₀⁻¹ : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F)) :
                  (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F))).map
                  (fhat : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F)) := by
                rw [hfinv, LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans, Submodule.map_comp]
          _ = X'' := by rw [ha₀inv]
      exact mul_mem hconj (inv_mem hbAut)
    have haCoord : coordPerm (codeEquivGroup_le_monomialGroup σ _ (mem_codeAut.mp haAut).1)
        (cStar X'') = Fin.last n := by
      have hm1 := coordPerm_mul
        (codeEquivGroup_le_monomialGroup σ _
          (mul_mem (mul_mem hfhatG (inv_mem ha₀G)) (inv_mem hfhatG)))
        (codeEquivGroup_le_monomialGroup σ _ (inv_mem hbG))
      have hm2 := coordPerm_mul
        (codeEquivGroup_le_monomialGroup σ _ (mul_mem hfhatG (inv_mem ha₀G)))
        (codeEquivGroup_le_monomialGroup σ _ (inv_mem hfhatG))
      have hm3 := coordPerm_mul
        (codeEquivGroup_le_monomialGroup σ _ hfhatG)
        (codeEquivGroup_le_monomialGroup σ _ (inv_mem ha₀G))
      change coordPerm (mul_mem (mul_mem (mul_mem (codeEquivGroup_le_monomialGroup σ _ hfhatG)
        (codeEquivGroup_le_monomialGroup σ _ (inv_mem ha₀G)))
        (codeEquivGroup_le_monomialGroup σ _ (inv_mem hfhatG)))
        (codeEquivGroup_le_monomialGroup σ _ (inv_mem hbG))) (cStar X'') = Fin.last n
      rw [hm1, Equiv.trans_apply, coordPerm_inv (codeEquivGroup_le_monomialGroup σ _ hbG),
        ← hbEq, Equiv.symm_apply_apply,
        hm2, Equiv.trans_apply, coordPerm_inv (codeEquivGroup_le_monomialGroup σ _ hfhatG),
        Equiv.symm_apply_apply,
        hm3, Equiv.trans_apply, ha₀', hfhat_last]
    have hX''A : X'' ∈ acceptedExtensions σ cStar k P :=
      ⟨hX'', hX''dim, hX''ext, hX''del, a, haAut, haCoord⟩
    obtain ⟨Y, hYSP, hX''Y⟩ := hS_cover P hPR X'' hX''A
    refine ⟨Y, Set.mem_iUnion₂.mpr ⟨P, hPR, hYSP⟩, ?_⟩
    exact AreCodeEquivalent.trans ((areCodeEquivalent_def _ _ _).mpr ⟨gπ, hgπ, rfl⟩)
      (AreCodeEquivalent.trans ((areCodeEquivalent_def _ _ _).mpr ⟨fhat, hfhatG, rfl⟩) hX''Y)
  · -- *No class occurs twice.*
    intro X hXU Y hYU hXY
    obtain ⟨P, hPR, hXSP⟩ := Set.mem_iUnion₂.mp hXU
    obtain ⟨P', hP'R, hYSP'⟩ := Set.mem_iUnion₂.mp hYU
    have hXA := hS_sub P hPR hXSP
    have hYA := hS_sub P' hP'R hYSP'
    dsimp only [acceptedExtensions, Set.mem_ofPred_eq] at hXA hYA
    have hP_equiv : AreCodeEquivalent σ (canonParent σ cStar X) P := by
      obtain ⟨a, haAut, haCoord⟩ := hXA.2.2.2.2
      have haG := (mem_codeAut.mp haAut).1
      have haMap := (mem_codeAut.mp haAut).2
      have hdel := deletion_map_eq hXA.1 haG (cStar X)
      rw [haMap, haCoord, hXA.2.2.2.1] at hdel
      exact (areCodeEquivalent_def _ _ _).mpr
        ⟨deleteCoordMap (codeEquivGroup_le_monomialGroup σ _ haG) (cStar X),
          deleteCoordMap_mem_codeEquivGroup haG (cStar X), hdel.symm⟩
    have hP'_equiv : AreCodeEquivalent σ (canonParent σ cStar Y) P' := by
      obtain ⟨b, hbAut, hbCoord⟩ := hYA.2.2.2.2
      have hbG := (mem_codeAut.mp hbAut).1
      have hbMap := (mem_codeAut.mp hbAut).2
      have hdel := deletion_map_eq hYA.1 hbG (cStar Y)
      rw [hbMap, hbCoord, hYA.2.2.2.1] at hdel
      exact (areCodeEquivalent_def _ _ _).mpr
        ⟨deleteCoordMap (codeEquivGroup_le_monomialGroup σ _ hbG) (cStar Y),
          deleteCoordMap_mem_codeEquivGroup hbG (cStar Y), hdel.symm⟩
    have hpXY : AreCodeEquivalent σ (canonParent σ cStar X) (canonParent σ cStar Y) :=
      canonParent_equiv hcStar hXA.1 hXY
    have hPP' : AreCodeEquivalent σ P P' :=
      AreCodeEquivalent.trans (AreCodeEquivalent.symm hP_equiv)
        (AreCodeEquivalent.trans hpXY hP'_equiv)
    have hPeq : P = P' := hR.2.1 P hPR P' hP'R hPP'
    subst hPeq
    exact hS_uniq P hPR X hXSP Y hYSP' hXY

/-- **Theorem 3.9 (`thm:ca`), binary specialization (`q = 2`)** from any canonical labelling of the
binary projector digraph. -/
theorem canonical_augmentation_binary (L : CanonicalLabelling (Fin (n + 1)) (ZMod 2))
    {R : Set (LinearCode (ZMod 2) (Fin n))}
    (hR : IsParentTransversal (RingEquiv.refl (ZMod 2)) n k R)
    {S : LinearCode (ZMod 2) (Fin n) → Set (LinearCode (ZMod 2) (Fin (n + 1)))}
    (hS_sub : ∀ P ∈ R, S P ⊆ acceptedExtensions (RingEquiv.refl (ZMod 2))
      (canonCoordPerm L (RingEquiv.refl (ZMod 2))) k P)
    (hS_cover : ∀ P ∈ R, ∀ X ∈ acceptedExtensions (RingEquiv.refl (ZMod 2))
      (canonCoordPerm L (RingEquiv.refl (ZMod 2))) k P,
      ∃ Y ∈ S P, AreCodeEquivalent (RingEquiv.refl (ZMod 2)) X Y)
    (hS_uniq : ∀ P ∈ R, ∀ X ∈ S P, ∀ Y ∈ S P,
      AreCodeEquivalent (RingEquiv.refl (ZMod 2)) X Y → X = Y) :
    let U := ⋃ P ∈ R, S P
    (∀ X ∈ U, IsGaloisLCD (RingEquiv.refl (ZMod 2)) X ∧ Module.finrank (ZMod 2) X = k) ∧
    (∀ X : LinearCode (ZMod 2) (Fin (n + 1)),
      IsGaloisLCD (RingEquiv.refl (ZMod 2)) X → Module.finrank (ZMod 2) X = k →
        ∃ Y ∈ U, AreCodeEquivalent (RingEquiv.refl (ZMod 2)) X Y) ∧
    (∀ X ∈ U, ∀ Y ∈ U, AreCodeEquivalent (RingEquiv.refl (ZMod 2)) X Y → X = Y) :=
  canonical_augmentation_exact_representatives (fun _ ↦ rfl) (canonCoordBinary_equivariant L)
    hR hS_sub hS_cover hS_uniq

private local instance instFactPrimeThreeCA2 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Theorem 3.9 (`thm:ca`), ternary specialization (`q = 3`)** directly from any canonical
labelling of the ternary closure projector digraph. -/
theorem canonical_augmentation_ternary
    (L : CanonicalLabelling (Fin (n + 1) × (ZMod 3)ˣ) (ZMod 3 × Bool))
    {R : Set (LinearCode (ZMod 3) (Fin n))}
    (hR : IsParentTransversal (RingEquiv.refl (ZMod 3)) n k R)
    {S : LinearCode (ZMod 3) (Fin n) → Set (LinearCode (ZMod 3) (Fin (n + 1)))}
    (hS_sub : ∀ P ∈ R, S P ⊆ acceptedExtensions (RingEquiv.refl (ZMod 3))
      (canonCoordTernary L) k P)
    (hS_cover : ∀ P ∈ R, ∀ X ∈ acceptedExtensions (RingEquiv.refl (ZMod 3))
      (canonCoordTernary L) k P,
      ∃ Y ∈ S P, AreCodeEquivalent (RingEquiv.refl (ZMod 3)) X Y)
    (hS_uniq : ∀ P ∈ R, ∀ X ∈ S P, ∀ Y ∈ S P,
      AreCodeEquivalent (RingEquiv.refl (ZMod 3)) X Y → X = Y) :
    let U := ⋃ P ∈ R, S P
    (∀ X ∈ U, IsGaloisLCD (RingEquiv.refl (ZMod 3)) X ∧ Module.finrank (ZMod 3) X = k) ∧
    (∀ X : LinearCode (ZMod 3) (Fin (n + 1)),
      IsGaloisLCD (RingEquiv.refl (ZMod 3)) X → Module.finrank (ZMod 3) X = k →
        ∃ Y ∈ U, AreCodeEquivalent (RingEquiv.refl (ZMod 3)) X Y) ∧
    (∀ X ∈ U, ∀ Y ∈ U, AreCodeEquivalent (RingEquiv.refl (ZMod 3)) X Y → X = Y) :=
  canonical_augmentation_exact_representatives (fun _ ↦ rfl) (canonCoordTernary_equivariant L)
    hR hS_sub hS_cover hS_uniq

/-- **Theorem 3.9 (`thm:ca`), quaternary Hermitian specialization (`q = 4`)** directly from any
canonical labelling of the quaternary closure projector digraph. -/
theorem canonical_augmentation_quaternary [Fintype F] [DecidableEq F] [CharP F 2]
    (hF : Nat.card F = 4) (ω : Fˣ) (hω : (ω : F) ^ 2 + (ω : F) + 1 = 0)
    (L : CanonicalLabelling (Fin (n + 1) × Fˣ) (F × Bool))
    {R : Set (LinearCode F (Fin n))}
    (hR : IsParentTransversal (frobeniusEquiv F 2) n k R)
    {S : LinearCode F (Fin n) → Set (LinearCode F (Fin (n + 1)))}
    (hS_sub : ∀ P ∈ R, S P ⊆ acceptedExtensions (frobeniusEquiv F 2)
      (canonCoordQuaternary L ω) k P)
    (hS_cover : ∀ P ∈ R, ∀ X ∈ acceptedExtensions (frobeniusEquiv F 2)
      (canonCoordQuaternary L ω) k P,
      ∃ Y ∈ S P, AreCodeEquivalent (frobeniusEquiv F 2) X Y)
    (hS_uniq : ∀ P ∈ R, ∀ X ∈ S P, ∀ Y ∈ S P,
      AreCodeEquivalent (frobeniusEquiv F 2) X Y → X = Y) :
    let U := ⋃ P ∈ R, S P
    (∀ X ∈ U, IsGaloisLCD (frobeniusEquiv F 2) X ∧ Module.finrank F X = k) ∧
    (∀ X : LinearCode F (Fin (n + 1)),
      IsGaloisLCD (frobeniusEquiv F 2) X → Module.finrank F X = k →
        ∃ Y ∈ U, AreCodeEquivalent (frobeniusEquiv F 2) X Y) ∧
    (∀ X ∈ U, ∀ Y ∈ U, AreCodeEquivalent (frobeniusEquiv F 2) X Y → X = Y) :=
  canonical_augmentation_exact_representatives
    (TauCeti.FiniteField.frobeniusEquiv_involutive (p := 2) (by simpa using hF))
    (canonCoordQuaternary_equivariant hF ω hω L) hR hS_sub hS_cover hS_uniq

/-- **Non-vacuity of Theorem 3.9**: for every finite field `F` with involutive `σ`, lengths
`n + 1`, and dimension `k`, a parent transversal `R` and per-parent extension transversals `S`
always exist, so the hypotheses of Theorem 3.9 are jointly inhabited (in particular for binary,
ternary, and quaternary Hermitian LCD codes of every non-degenerate length and dimension). -/
theorem exists_parentTransversal_and_choices (n k : ℕ) (σ : F ≃+* F)
    (cStar : LinearCode F (Fin (n + 1)) → Fin (n + 1)) :
    ∃ (R : Set (LinearCode F (Fin n)))
      (S : LinearCode F (Fin n) → Set (LinearCode F (Fin (n + 1)))),
      IsParentTransversal σ n k R ∧
      (∀ P ∈ R, S P ⊆ acceptedExtensions σ cStar k P) ∧
      (∀ P ∈ R, ∀ X ∈ acceptedExtensions σ cStar k P, ∃ Y ∈ S P, AreCodeEquivalent σ X Y) ∧
      (∀ P ∈ R, ∀ X ∈ S P, ∀ Y ∈ S P, AreCodeEquivalent σ X Y → X = Y) := by
  let PType := {P : LinearCode F (Fin n) //
    IsGaloisLCD σ P ∧ (Module.finrank F P = k ∨ Module.finrank F P + 1 = k)}
  let PS : Setoid PType :=
    { r A B := AreCodeEquivalent σ A.1 B.1
      iseqv := ⟨fun A ↦ AreCodeEquivalent.refl σ A.1, fun h ↦ AreCodeEquivalent.symm h,
        fun h₁ h₂ ↦ AreCodeEquivalent.trans h₁ h₂⟩ }
  let R : Set (LinearCode F (Fin n)) := Set.range fun q : Quotient PS ↦ (Quotient.out q).1
  have hR : IsParentTransversal σ n k R := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact (Quotient.out q).2
    · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ heq
      have hq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound heq
      rw [hq]
    · intro P hPlcd hPdim
      refine ⟨(Quotient.out (Quotient.mk PS ⟨P, hPlcd, hPdim⟩)).1, ⟨_, rfl⟩, ?_⟩
      exact Quotient.exact (Quotient.out_eq (Quotient.mk PS ⟨P, hPlcd, hPdim⟩)).symm
  let S : LinearCode F (Fin n) → Set (LinearCode F (Fin (n + 1))) := fun P ↦
    let AS : Setoid (acceptedExtensions σ cStar k P) :=
      { r A B := AreCodeEquivalent σ A.1 B.1
        iseqv := ⟨fun A ↦ AreCodeEquivalent.refl σ A.1, fun h ↦ AreCodeEquivalent.symm h,
          fun h₁ h₂ ↦ AreCodeEquivalent.trans h₁ h₂⟩ }
    Set.range fun q : Quotient AS ↦ (Quotient.out q).1
  refine ⟨R, S, hR, ?_, ?_, ?_⟩
  · rintro P _ _ ⟨q, rfl⟩
    exact (Quotient.out q).2
  · intro P _ X hX
    let AS : Setoid (acceptedExtensions σ cStar k P) :=
      { r A B := AreCodeEquivalent σ A.1 B.1
        iseqv := ⟨fun A ↦ AreCodeEquivalent.refl σ A.1, fun h ↦ AreCodeEquivalent.symm h,
          fun h₁ h₂ ↦ AreCodeEquivalent.trans h₁ h₂⟩ }
    refine ⟨(Quotient.out (Quotient.mk AS ⟨X, hX⟩)).1, ⟨Quotient.mk AS ⟨X, hX⟩, rfl⟩, ?_⟩
    exact Quotient.exact (Quotient.out_eq (Quotient.mk AS ⟨X, hX⟩)).symm
  · rintro P _ _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ heq
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound heq
    rw [hq]

end CanonicalAugmentationTheorem

end Papers.arxiv_2610_30561
