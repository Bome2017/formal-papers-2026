module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2602_19057.LayoutCosetTheorem

import Mathlib.Tactic.FinCases

/-!
# Enumeration, Symmetries, and Canonicalization of Coset-Constant Layouts

Formalizes the ancilla-coset quotient, raw and global-swap layout counts, two- and four-coset
benchmark counts (with finite-torus collapse counterexample when `4 ∤ Lx` or `4 ∤ Ly`),
translation equivalence, and canonical layout representatives under standard Lean axioms, following
Rowshan (`arXiv:2602.19057v1`, Section VIII and Appendices L–M):

1. **Ancilla cosets and bijection**: `ancillaCosetSetoid`, `AncillaCoset`, `mkAncillaCoset`,
   `ancillaCosetCount`, `ancillaCosetCount_pos`, and `cosetConstantTorusLayoutEquiv`.
2. **Raw and global-swap counts (`prop:raw-layout-count`)**: `card_cosetConstantTorusLayout`
   (`2^c`), `card_commutingCosetConstantTorusLayout` (`2^c`), `swapTorusLayoutCSSPermEquiv`, and
   `card_cosetLayoutModSwap` (`2^(c - 1)`).
3. **Two- and four-coset counts (`ex:layout-counts`)**: `ancillaCosetCount_evenSquareLattice`
   (`2` cosets), `ancillaCosetCount_shearedFourTwoLattice` (`4` cosets, `8` mod swap when
   `4 ∣ Lx, 4 ∣ Ly`), and `counterexample_shearedFourTwoLattice_torus_collapse` (`12 × 6`, `6 × 6`).
4. **Translation equivalence (`prop:layout-translation-equivalence`)**: `ParityPreservingShift`,
   `parityPreservingAddSubgroup`, `evenTranslationAddSubgroup`, and `translationLayoutCSSPermEquiv`.
5. **Canonical layout (`def:canonical-layout`)**: lexicographic orders, `cosetLabelingOrbit`,
   `canonicalCosetLabeling`, `canonicalTorusLayout`, and invariant preservation.

## Main declarations

* `Papers.arxiv_2602_19057.ancillaCosetSetoid`, `Papers.arxiv_2602_19057.AncillaCoset`,
  `Papers.arxiv_2602_19057.ancillaCosetCount`,
  `Papers.arxiv_2602_19057.cosetConstantTorusLayoutEquiv`,
  `Papers.arxiv_2602_19057.card_cosetConstantTorusLayout`,
  `Papers.arxiv_2602_19057.swapTorusLayoutCSSPermEquiv`,
  `Papers.arxiv_2602_19057.CosetLayoutModSwap`,
  `Papers.arxiv_2602_19057.card_cosetLayoutModSwap`.
* `Papers.arxiv_2602_19057.ancillaCosetCount_evenSquareLattice`,
  `Papers.arxiv_2602_19057.ancillaCosetCount_shearedFourTwoLattice`,
  `Papers.arxiv_2602_19057.counterexample_shearedFourTwoLattice_torus_collapse`,
  `Papers.arxiv_2602_19057.translationLayoutCSSPermEquiv`,
  `Papers.arxiv_2602_19057.canonicalCosetLabeling`,
  `Papers.arxiv_2602_19057.canonicalTorusLayout`.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

* In Example 5, `shearedFourTwoLattice` yields `4` cosets (`8` mod
  swap) only when `4 ∣ Lx` and `4 ∣ Ly`; when `4 ∤ Ly` (`12 × 6`, `6 × 6`), `(-10, 6)` or `(2, 6)`
  projects to `(2, 0)` and collapses the subgroup to `evenSquareLattice` (`c = 2`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset Matrix InformationTheory

/-! ### Ancilla coset quotient and coset-constant layout bijection -/

noncomputable instance instDecidableIsCosetConstantTorusLayout (Lx Ly : ℕ)
    (L : Submodule ℤ (ℤ × ℤ)) (α : TorusLayout Lx Ly) :
    Decidable (IsCosetConstantTorusLayout Lx Ly L α) :=
  Classical.dec _

/-- Equivalence relation on `AncillaSite Lx Ly` identifying two ancillas whose torus displacement
lies in `torusLatticeSubgroup Lx Ly L`. -/
def ancillaCosetSetoid (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) : Setoid (AncillaSite Lx Ly) where
  r a b := a.1 - b.1 ∈ torusLatticeSubgroup Lx Ly L
  iseqv :=
    { refl := fun a ↦ by rw [sub_self]; exact zero_mem _
      symm := fun hab ↦ by simpa [neg_sub] using neg_mem hab
      trans := fun hab hbc ↦ by simpa [sub_add_sub_cancel] using add_mem hab hbc }

@[simp]
theorem ancillaCosetSetoid_rel {Lx Ly : ℕ} {L : Submodule ℤ (ℤ × ℤ)}
    {a b : AncillaSite Lx Ly} :
    (ancillaCosetSetoid Lx Ly L).r a b ↔ a.1 - b.1 ∈ torusLatticeSubgroup Lx Ly L := by rfl

noncomputable instance instDecidableRelAncillaCosetSetoid (Lx Ly : ℕ)
    (L : Submodule ℤ (ℤ × ℤ)) : DecidableRel (ancillaCosetSetoid Lx Ly L).r :=
  Classical.decRel _

/-- Quotient of torus ancilla sites modulo the torus image of an integer lattice `L`. -/
@[expose]
def AncillaCoset (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) : Type :=
  Quotient (ancillaCosetSetoid Lx Ly L)

/-- Canonical projection from `AncillaSite Lx Ly` to `AncillaCoset Lx Ly L`. -/
@[expose]
def mkAncillaCoset (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) (a : AncillaSite Lx Ly) :
    AncillaCoset Lx Ly L :=
  Quotient.mk (ancillaCosetSetoid Lx Ly L) a

@[simp, grind =]
theorem mkAncillaCoset_eq_iff {Lx Ly : ℕ} {L : Submodule ℤ (ℤ × ℤ)}
    {a b : AncillaSite Lx Ly} :
    mkAncillaCoset Lx Ly L a = mkAncillaCoset Lx Ly L b ↔
      a.1 - b.1 ∈ torusLatticeSubgroup Lx Ly L :=
  Quotient.eq (r := ancillaCosetSetoid Lx Ly L)

theorem mkAncillaCoset_surjective (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) :
    Function.Surjective (mkAncillaCoset Lx Ly L) :=
  Quotient.mk_surjective

noncomputable instance instDecidableEqAncillaCoset (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) :
    DecidableEq (AncillaCoset Lx Ly L) :=
  @Quotient.decidableEq _ (ancillaCosetSetoid Lx Ly L)
    (instDecidableRelAncillaCosetSetoid Lx Ly L)

noncomputable instance instFintypeAncillaCoset (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) : Fintype (AncillaCoset Lx Ly L) :=
  @Quotient.fintype _ _ (ancillaCosetSetoid Lx Ly L)
    (instDecidableRelAncillaCosetSetoid Lx Ly L)

theorem nonempty_ancillaSite (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) : Nonempty (AncillaSite Lx Ly) := by
  rw [← Fintype.card_pos_iff, card_ancillaSite Lx Ly hLx hLy]
  obtain ⟨mx, hmx⟩ := even_iff_exists_two_mul.mp hLx
  obtain ⟨my, hmy⟩ := even_iff_exists_two_mul.mp hLy
  have hx : Lx ≠ 0 := NeZero.ne Lx
  have hy : Ly ≠ 0 := NeZero.ne Ly
  have hprod : Lx * Ly = 4 * (mx * my) := by rw [hmx, hmy]; ring
  have hmx0 : 0 < mx := by omega
  have hmy0 : 0 < my := by omega
  have hpos : 0 < mx * my := Nat.mul_pos hmx0 hmy0
  omega

theorem nonempty_ancillaCoset (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ)) :
    Nonempty (AncillaCoset Lx Ly L) := by
  obtain ⟨a⟩ := nonempty_ancillaSite Lx Ly hLx hLy
  exact ⟨mkAncillaCoset Lx Ly L a⟩

/-- Number of ancilla cosets `c = |Λ_A / L|` on `ZMod Lx × ZMod Ly`. -/
noncomputable def ancillaCosetCount (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) : ℕ :=
  Fintype.card (AncillaCoset Lx Ly L)

theorem ancillaCosetCount_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) :
    ancillaCosetCount Lx Ly L = Fintype.card (AncillaCoset Lx Ly L) := by rfl

theorem ancillaCosetCount_pos (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ)) :
    0 < ancillaCosetCount Lx Ly L := by
  rw [ancillaCosetCount_def]
  have := nonempty_ancillaCoset Lx Ly hLx hLy L
  exact Fintype.card_pos

/-- Bijection between coset-constant torus layouts for `L` and `{X, Z}`-labelings of
`AncillaCoset Lx Ly L`. -/
def cosetConstantTorusLayoutEquiv (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) :
    {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α} ≃
      (AncillaCoset Lx Ly L → PauliType) where
  toFun α := Quotient.lift α.1 fun a b hab ↦
    (isCosetConstantTorusLayout_def Lx Ly L α.1).mp α.2 a b hab
  invFun β := ⟨fun a ↦ β (mkAncillaCoset Lx Ly L a), by
    rw [isCosetConstantTorusLayout_def]
    intro a b hab
    exact congrArg β (mkAncillaCoset_eq_iff.mpr hab)⟩
  left_inv α := by ext a; rfl
  right_inv β := by
    ext c
    obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly L c
    rfl

@[simp, grind =]
theorem cosetConstantTorusLayoutEquiv_apply (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ))
    (α : {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α})
    (a : AncillaSite Lx Ly) :
    cosetConstantTorusLayoutEquiv Lx Ly L α (mkAncillaCoset Lx Ly L a) = α.1 a := by rfl

@[simp, grind =]
theorem cosetConstantTorusLayoutEquiv_symm_apply (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ))
    (β : AncillaCoset Lx Ly L → PauliType) (a : AncillaSite Lx Ly) :
    ((cosetConstantTorusLayoutEquiv Lx Ly L).symm β).1 a = β (mkAncillaCoset Lx Ly L a) := by rfl

/-! ### Proposition 6: raw and global-swap-quotient layout counts -/

/-- The number of coset-constant layouts for `L` on `AncillaSite Lx Ly` equals `2^c`. -/
theorem card_cosetConstantTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) :
    Fintype.card {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α} =
      2 ^ ancillaCosetCount Lx Ly L := by
  rw [Fintype.card_congr (cosetConstantTorusLayoutEquiv Lx Ly L), Fintype.card_fun,
    (show Fintype.card PauliType = 2 by decide), ancillaCosetCount_def]

/-- The number of commutation-compatible coset-constant layouts for `oddDiffLattice W` on an even
torus equals `2^c`. -/
theorem card_commutingCosetConstantTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) :
    Fintype.card {α : TorusLayout Lx Ly //
        IsCosetConstantTorusLayout Lx Ly (oddDiffLattice W) α ∧
          IsCommutingTorusLayout Lx Ly hLx hLy W α} =
      2 ^ ancillaCosetCount Lx Ly (oddDiffLattice W) := by
  rw [← card_cosetConstantTorusLayout Lx Ly (oddDiffLattice W)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun α ↦
    ⟨And.left, fun h ↦ ⟨h, isCommutingTorusLayout_of_cosetConstant Lx Ly hLx hLy W α h⟩⟩)

/-- Global `X ↔ Z` swap on torus layouts. -/
def swapTorusLayout {Lx Ly : ℕ} (α : TorusLayout Lx Ly) : TorusLayout Lx Ly :=
  fun a ↦ (α a).swap

theorem swapTorusLayout_def {Lx Ly : ℕ} (α : TorusLayout Lx Ly) :
    swapTorusLayout α = fun a ↦ (α a).swap := by rfl

@[simp, grind =]
theorem swapTorusLayout_apply {Lx Ly : ℕ} (α : TorusLayout Lx Ly) (a : AncillaSite Lx Ly) :
    swapTorusLayout α a = (α a).swap := by rfl

@[simp, grind =]
theorem swapTorusLayout_swapTorusLayout {Lx Ly : ℕ} (α : TorusLayout Lx Ly) :
    swapTorusLayout (swapTorusLayout α) = α := by
  ext a; simp

theorem swapTorusLayout_involutive (Lx Ly : ℕ) :
    Function.Involutive (swapTorusLayout (Lx := Lx) (Ly := Ly)) :=
  swapTorusLayout_swapTorusLayout

theorem swapTorusLayout_ne_self {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (α : TorusLayout Lx Ly) :
    swapTorusLayout α ≠ α := by
  obtain ⟨a⟩ := nonempty_ancillaSite Lx Ly hLx hLy
  intro h
  have ha := congrFun h a
  rw [swapTorusLayout_apply] at ha
  cases hpa : α a <;> simp [hpa] at ha

theorem isCosetConstantTorusLayout_swapTorusLayout {Lx Ly : ℕ} {L : Submodule ℤ (ℤ × ℤ)}
    {α : TorusLayout Lx Ly} (h : IsCosetConstantTorusLayout Lx Ly L α) :
    IsCosetConstantTorusLayout Lx Ly L (swapTorusLayout α) := by
  rw [isCosetConstantTorusLayout_def] at h ⊢
  intro a b hab
  simp [h a b hab]

@[simp]
theorem isCosetConstantTorusLayout_swapTorusLayout_iff {Lx Ly : ℕ} {L : Submodule ℤ (ℤ × ℤ)}
    {α : TorusLayout Lx Ly} :
    IsCosetConstantTorusLayout Lx Ly L (swapTorusLayout α) ↔
      IsCosetConstantTorusLayout Lx Ly L α :=
  ⟨fun h ↦ swapTorusLayout_swapTorusLayout α ▸ isCosetConstantTorusLayout_swapTorusLayout h,
    isCosetConstantTorusLayout_swapTorusLayout⟩

/-- Equivalence identifying `X`-ancillas of `swapTorusLayout α` with `Z`-ancillas of `α`. -/
def ancillaXSwapEquiv {Lx Ly : ℕ} (α : TorusLayout Lx Ly) :
    AncillaXSite Lx Ly (swapTorusLayout α) ≃ AncillaZSite Lx Ly α where
  toFun a := ⟨a.1, by
    have h := a.2; rw [swapTorusLayout_apply] at h; cases hpa : α a.1 <;> simp_all⟩
  invFun b := ⟨b.1, by simp [b.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence identifying `Z`-ancillas of `swapTorusLayout α` with `X`-ancillas of `α`. -/
def ancillaZSwapEquiv {Lx Ly : ℕ} (α : TorusLayout Lx Ly) :
    AncillaZSite Lx Ly (swapTorusLayout α) ≃ AncillaXSite Lx Ly α where
  toFun b := ⟨b.1, by
    have h := b.2; rw [swapTorusLayout_apply] at h; cases hpb : α b.1 <;> simp_all⟩
  invFun a := ⟨a.1, by simp [a.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem isCommutingTorusLayout_swapTorusLayout {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) {W : DirectionWord} {α : TorusLayout Lx Ly}
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    IsCommutingTorusLayout Lx Ly hLx hLy W (swapTorusLayout α) := by
  rw [isCommutingTorusLayout_iff_dotProduct] at hcomm ⊢
  intro a b
  rw [dotProduct_comm]
  exact hcomm (ancillaZSwapEquiv α b) (ancillaXSwapEquiv α a)

@[simp]
theorem isCommutingTorusLayout_swapTorusLayout_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) {W : DirectionWord} {α : TorusLayout Lx Ly} :
    IsCommutingTorusLayout Lx Ly hLx hLy W (swapTorusLayout α) ↔
      IsCommutingTorusLayout Lx Ly hLx hLy W α :=
  ⟨fun h ↦ swapTorusLayout_swapTorusLayout α ▸
      isCommutingTorusLayout_swapTorusLayout hLx hLy h,
    isCommutingTorusLayout_swapTorusLayout hLx hLy⟩

/-- Global `X ↔ Z` layout swap induces a `CSSCode.PermEquiv` with `(directionalCSSCode ...).swapXZ`
using the identity permutation on data qubits. -/
def swapTorusLayoutCSSPermEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    CSSCode.PermEquiv
      (directionalCSSCode Lx Ly hLx hLy W (swapTorusLayout α)
        (isCommutingTorusLayout_swapTorusLayout hLx hLy hcomm))
      (directionalCSSCode Lx Ly hLx hLy W α hcomm).swapXZ where
  eX := ancillaXSwapEquiv α
  eZ := ancillaZSwapEquiv α
  eQ := Equiv.refl (DataSite Lx Ly)
  hX_eq := by ext a d; simp [ancillaXSwapEquiv]
  hZ_eq := by ext b d; simp [ancillaZSwapEquiv]

theorem logicalDim_directionalCSSCode_swapTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    (directionalCSSCode Lx Ly hLx hLy W (swapTorusLayout α)
      (isCommutingTorusLayout_swapTorusLayout hLx hLy hcomm)).logicalDim =
      (directionalCSSCode Lx Ly hLx hLy W α hcomm).logicalDim :=
  (swapTorusLayoutCSSPermEquiv Lx Ly hLx hLy W α hcomm).logicalDim_eq.trans
    (CSSCode.logicalDim_swapXZ _)

theorem minDistance_directionalCSSCode_swapTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    (directionalCSSCode Lx Ly hLx hLy W (swapTorusLayout α)
      (isCommutingTorusLayout_swapTorusLayout hLx hLy hcomm)).minDistance =
      (directionalCSSCode Lx Ly hLx hLy W α hcomm).minDistance :=
  (swapTorusLayoutCSSPermEquiv Lx Ly hLx hLy W α hcomm).minDistance_eq.trans
    (CSSCode.minDistance_swapXZ _)

theorem xMinDistance_directionalCSSCode_swapTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    (directionalCSSCode Lx Ly hLx hLy W (swapTorusLayout α)
      (isCommutingTorusLayout_swapTorusLayout hLx hLy hcomm)).xMinDistance =
      (directionalCSSCode Lx Ly hLx hLy W α hcomm).zMinDistance :=
  (swapTorusLayoutCSSPermEquiv Lx Ly hLx hLy W α hcomm).xMinDistance_eq.trans
    (CSSCode.xMinDistance_swapXZ _)

theorem zMinDistance_directionalCSSCode_swapTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    (directionalCSSCode Lx Ly hLx hLy W (swapTorusLayout α)
      (isCommutingTorusLayout_swapTorusLayout hLx hLy hcomm)).zMinDistance =
      (directionalCSSCode Lx Ly hLx hLy W α hcomm).xMinDistance :=
  (swapTorusLayoutCSSPermEquiv Lx Ly hLx hLy W α hcomm).zMinDistance_eq.trans
    (CSSCode.zMinDistance_swapXZ _)

/-- Setoid on coset-constant layouts identifying `α₁` and `α₂` when equal or globally swapped. -/
def cosetLayoutSwapSetoid (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) :
    Setoid {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α} where
  r α₁ α₂ := α₁ = α₂ ∨ α₁.1 = swapTorusLayout α₂.1
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro α₁ α₂ (rfl | h)
        · exact Or.inl rfl
        · right; rw [h, swapTorusLayout_swapTorusLayout]
      trans := by
        rintro α₁ α₂ α₃ (rfl | h12) (rfl | h23)
        · exact Or.inl rfl
        · exact Or.inr h23
        · exact Or.inr h12
        · left; apply Subtype.ext; rw [h12, h23, swapTorusLayout_swapTorusLayout] }

/-- Quotient of coset-constant torus layouts modulo global `X ↔ Z` swap. -/
@[expose]
def CosetLayoutModSwap (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ)) : Type :=
  Quotient (cosetLayoutSwapSetoid Lx Ly L)

noncomputable instance instDecidableEqCosetLayoutModSwap (Lx Ly : ℕ)
    (L : Submodule ℤ (ℤ × ℤ)) : DecidableEq (CosetLayoutModSwap Lx Ly L) :=
  @Quotient.decidableEq _ (cosetLayoutSwapSetoid Lx Ly L) (Classical.decRel _)

noncomputable instance instFintypeCosetLayoutModSwap (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) : Fintype (CosetLayoutModSwap Lx Ly L) :=
  @Quotient.fintype _ _ (cosetLayoutSwapSetoid Lx Ly L) (Classical.decRel _)

private def pinCosetLabeling {Lx Ly : ℕ} {L : Submodule ℤ (ℤ × ℤ)}
    (c₀ : AncillaCoset Lx Ly L) (β : AncillaCoset Lx Ly L → PauliType) :
    {γ : AncillaCoset Lx Ly L → PauliType // γ c₀ = PauliType.X} :=
  if h : β c₀ = PauliType.X then ⟨β, h⟩
  else ⟨fun c ↦ (β c).swap, by
    have hZ : β c₀ = PauliType.Z := (PauliType.ne_X_iff_eq_Z _).mp h
    simp [hZ]⟩

private lemma pinCosetLabeling_swap {Lx Ly : ℕ} {L : Submodule ℤ (ℤ × ℤ)}
    (c₀ : AncillaCoset Lx Ly L) (β : AncillaCoset Lx Ly L → PauliType) :
    pinCosetLabeling c₀ (fun c ↦ (β c).swap) = pinCosetLabeling c₀ β := by
  ext c; rcases h : β c₀ with _ | _ <;> simp [pinCosetLabeling, h]

private def cosetLayoutModSwapEquivPinned (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ))
    (c₀ : AncillaCoset Lx Ly L) :
    CosetLayoutModSwap Lx Ly L ≃
      {β : AncillaCoset Lx Ly L → PauliType // β c₀ = PauliType.X} where
  toFun := Quotient.lift
    (fun α ↦ pinCosetLabeling c₀ (cosetConstantTorusLayoutEquiv Lx Ly L α))
    (by
      rintro α₁ α₂ (rfl | hswap)
      · rfl
      · have hβ : cosetConstantTorusLayoutEquiv Lx Ly L α₁ =
            fun c ↦ (cosetConstantTorusLayoutEquiv Lx Ly L α₂ c).swap := by
          ext c; obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly L c; simp [hswap]
        rw [hβ, pinCosetLabeling_swap])
  invFun β := Quotient.mk (cosetLayoutSwapSetoid Lx Ly L)
    ((cosetConstantTorusLayoutEquiv Lx Ly L).symm β.1)
  left_inv q := by
    obtain ⟨α, rfl⟩ := Quotient.mk_surjective q
    change Quotient.mk (cosetLayoutSwapSetoid Lx Ly L)
      ((cosetConstantTorusLayoutEquiv Lx Ly L).symm
        (pinCosetLabeling c₀ (cosetConstantTorusLayoutEquiv Lx Ly L α)).1) = _
    dsimp only [pinCosetLabeling]
    split_ifs with h
    · simp
    · apply Quotient.sound; right; ext a; simp
  right_inv β := by
    ext c
    change (pinCosetLabeling c₀
      (cosetConstantTorusLayoutEquiv Lx Ly L
        ((cosetConstantTorusLayoutEquiv Lx Ly L).symm β.1))).1 c = β.1 c
    rw [Equiv.apply_symm_apply]; dsimp only [pinCosetLabeling]
    split_ifs with h
    · rfl
    · exact absurd β.2 h

private noncomputable def pinnedLabelingEquivRest (Lx Ly : ℕ) (L : Submodule ℤ (ℤ × ℤ))
    (c₀ : AncillaCoset Lx Ly L) :
    {β : AncillaCoset Lx Ly L → PauliType // β c₀ = PauliType.X} ≃
      ({c : AncillaCoset Lx Ly L // c ≠ c₀} → PauliType) where
  toFun β c := β.1 c.1
  invFun γ := ⟨fun c ↦ if h : c = c₀ then PauliType.X else γ ⟨c, h⟩, by simp⟩
  left_inv β := by
    ext c; dsimp only; by_cases h : c = c₀
    · subst h; simp [β.2]
    · simp [h]
  right_inv γ := by ext c; dsimp only; simp [c.2]

/-- Modulo global `X ↔ Z` swap, the number of distinct coset-constant layouts on a nonempty even
torus equals `2^(c - 1)`. -/
theorem card_cosetLayoutModSwap (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ)) :
    Fintype.card (CosetLayoutModSwap Lx Ly L) = 2 ^ (ancillaCosetCount Lx Ly L - 1) := by
  obtain ⟨c₀⟩ := nonempty_ancillaCoset Lx Ly hLx hLy L
  rw [Fintype.card_congr (cosetLayoutModSwapEquivPinned Lx Ly L c₀),
    Fintype.card_congr (pinnedLabelingEquivRest Lx Ly L c₀), Fintype.card_fun,
    (show Fintype.card PauliType = 2 by decide)]
  have hcompl := Fintype.card_subtype_compl (fun c : AncillaCoset Lx Ly L ↦ c = c₀)
  have hsing : Fintype.card {c : AncillaCoset Lx Ly L // c = c₀} = 1 := Fintype.card_unique
  rw [hsing, ← ancillaCosetCount_def] at hcompl; rw [hcompl]

/-! ### Example 5: two-coset and four-coset words -/

/-- Ancilla coset invariant `y mod 2 ∈ Fin 2` on `AncillaSite Lx Ly` for `evenSquareLattice`. -/
def torusEvenSquareAncillaClass {Lx Ly : ℕ} (a : AncillaSite Lx Ly) : Fin 2 :=
  ⟨a.1.2.val % 2, Nat.mod_lt _ (by decide)⟩

theorem torusEvenSquareLattice_ancilla_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLy : Even Ly) (a b : AncillaSite Lx Ly) :
    a.1 - b.1 ∈ torusLatticeSubgroup Lx Ly evenSquareLattice ↔
      torusEvenSquareAncillaClass a = torusEvenSquareAncillaClass b := by
  rw [mem_torusLatticeSubgroup_iff, Fin.ext_iff]
  dsimp only [torusEvenSquareAncillaClass]
  constructor
  · rintro ⟨v, hv, hproj⟩
    rw [intToTorusAddMonoidHom_apply] at hproj
    have hv2 : v.2 % 2 = 0 := Int.emod_eq_zero_of_dvd (mem_evenSquareLattice_iff.mp hv).2
    have hy : a.1.2 = b.1.2 + (v.2 : ZMod Ly) := eq_add_of_sub_eq' (congrArg Prod.snd hproj).symm
    have := zmod_val_add_mod_two hLy b.1.2 (v.2 : ZMod Ly)
    have := zmod_val_intCast_mod_two hLy v.2
    rw [hy]; omega
  · intro hy_mod
    let dx : ℤ := (a.1.1.val : ℤ) - (b.1.1.val : ℤ)
    let dy : ℤ := (a.1.2.val : ℤ) - (b.1.2.val : ℤ)
    refine ⟨(dx, dy), ?_, ?_⟩
    · rw [mem_evenSquareLattice_iff]
      have ha := Nat.odd_iff.mp a.2; have hb := Nat.odd_iff.mp b.2
      dsimp only [dx, dy]; omega
    · rw [intToTorusAddMonoidHom_apply]; ext <;> simp [dx, dy]

/-- Explicit bijection `AncillaCoset Lx Ly evenSquareLattice ≃ Fin 2` on any nonempty even torus. -/
noncomputable def ancillaCosetEvenSquareEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    AncillaCoset Lx Ly evenSquareLattice ≃ Fin 2 :=
  Equiv.ofBijective
    (Quotient.lift torusEvenSquareAncillaClass fun a b hab ↦
      (torusEvenSquareLattice_ancilla_iff hLy a b).mp hab)
    ⟨fun c₁ c₂ h ↦ by
      obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly evenSquareLattice c₁
      obtain ⟨b, rfl⟩ := mkAncillaCoset_surjective Lx Ly evenSquareLattice c₂
      exact mkAncillaCoset_eq_iff.mpr ((torusEvenSquareLattice_ancilla_iff hLy a b).mpr h),
    fun i ↦ by
      fin_cases i
      · refine ⟨mkAncillaCoset Lx Ly evenSquareLattice ⟨(1, 0), ?_⟩, ?_⟩
        · rw [isAncillaSite_def, Nat.odd_iff]
          dsimp only; rw [ZMod.val_zero, add_zero]; exact zmod_val_one_mod_two hLx
        · change torusEvenSquareAncillaClass _ = 0
          ext; dsimp [torusEvenSquareAncillaClass]; rw [ZMod.val_zero]
      · refine ⟨mkAncillaCoset Lx Ly evenSquareLattice ⟨(0, 1), ?_⟩, ?_⟩
        · rw [isAncillaSite_def, Nat.odd_iff]
          dsimp only; rw [ZMod.val_zero, zero_add]; exact zmod_val_one_mod_two hLy
        · change torusEvenSquareAncillaClass _ = 1
          ext; dsimp [torusEvenSquareAncillaClass]; exact zmod_val_one_mod_two hLy⟩

theorem ancillaCosetCount_evenSquareLattice (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    ancillaCosetCount Lx Ly evenSquareLattice = 2 := by
  rw [ancillaCosetCount_def, Fintype.card_congr (ancillaCosetEvenSquareEquiv Lx Ly hLx hLy),
    Fintype.card_fin]

theorem ancillaCosetCount_wordNE2N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    ancillaCosetCount Lx Ly (oddDiffLattice wordNE2N) = 2 ∧
      Fintype.card {α : TorusLayout Lx Ly //
        IsCosetConstantTorusLayout Lx Ly (oddDiffLattice wordNE2N) α} = 4 ∧
      Fintype.card (CosetLayoutModSwap Lx Ly (oddDiffLattice wordNE2N)) = 2 := by
  have hc : ancillaCosetCount Lx Ly (oddDiffLattice wordNE2N) = 2 := by
    rw [oddDiffLattice_wordNE2N]; exact ancillaCosetCount_evenSquareLattice Lx Ly hLx hLy
  refine ⟨hc, ?_, ?_⟩
  · rw [card_cosetConstantTorusLayout, hc]; decide
  · rw [card_cosetLayoutModSwap Lx Ly hLx hLy, hc]; decide

theorem ancillaCosetCount_wordN2E2N2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    ancillaCosetCount Lx Ly (oddDiffLattice wordN2E2N2) = 2 ∧
      Fintype.card {α : TorusLayout Lx Ly //
        IsCosetConstantTorusLayout Lx Ly (oddDiffLattice wordN2E2N2) α} = 4 ∧
      Fintype.card (CosetLayoutModSwap Lx Ly (oddDiffLattice wordN2E2N2)) = 2 := by
  have hc : ancillaCosetCount Lx Ly (oddDiffLattice wordN2E2N2) = 2 := by
    rw [oddDiffLattice_wordN2E2N2]; exact ancillaCosetCount_evenSquareLattice Lx Ly hLx hLy
  refine ⟨hc, ?_, ?_⟩
  · rw [card_cosetConstantTorusLayout, hc]; decide
  · rw [card_cosetLayoutModSwap Lx Ly hLx hLy, hc]; decide

private lemma zmod_val_sub_intCast_dvd_four {n : ℕ} [NeZero n] (hn : 4 ∣ n)
    (a b : ZMod n) (z : ℤ) (hab : a - b = (z : ZMod n)) :
    (4 : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ) - z) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨k, rfl⟩ := hn
  have : NeZero (4 * k) := ⟨hn0⟩
  have hmod : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod (4 * k)) = (z : ZMod (4 * k)) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, hab]
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ (4 * k)).mp hmod
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcast.symm
  refine ⟨(k : ℤ) * t, ?_⟩
  push_cast at ht
  linarith

/-- Four-class ancilla invariant `(y mod 2, ((x - y - 1) / 2) mod 2) ∈ Fin 2 × Fin 2` on
`AncillaSite Lx Ly` for `shearedFourTwoLattice`. -/
def torusShearedAncillaClass {Lx Ly : ℕ} (a : AncillaSite Lx Ly) : Fin 2 × Fin 2 :=
  (⟨a.1.2.val % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨((((a.1.1.val : ℤ) - (a.1.2.val : ℤ) - 1) / 2) % 2).toNat, by omega⟩)

theorem torusShearedFourTwoLattice_ancilla_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx4 : 4 ∣ Lx) (hLy4 : 4 ∣ Ly) (a b : AncillaSite Lx Ly) :
    a.1 - b.1 ∈ torusLatticeSubgroup Lx Ly shearedFourTwoLattice ↔
      torusShearedAncillaClass a = torusShearedAncillaClass b := by
  rw [mem_torusLatticeSubgroup_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  dsimp only [torusShearedAncillaClass]
  have ha := Nat.odd_iff.mp a.2
  have hb := Nat.odd_iff.mp b.2
  constructor
  · rintro ⟨v, hv, hproj⟩
    rw [intToTorusAddMonoidHom_apply] at hproj
    obtain ⟨hv2, hv4⟩ := mem_shearedFourTwoLattice_iff.mp hv
    have hx4 := zmod_val_sub_intCast_dvd_four hLx4 a.1.1 b.1.1 v.1 (congrArg Prod.fst hproj).symm
    have hy4 := zmod_val_sub_intCast_dvd_four hLy4 a.1.2 b.1.2 v.2 (congrArg Prod.snd hproj).symm
    omega
  · rintro ⟨hy_mod, hdiff_mod⟩
    let dx : ℤ := (a.1.1.val : ℤ) - (b.1.1.val : ℤ)
    let dy : ℤ := (a.1.2.val : ℤ) - (b.1.2.val : ℤ)
    refine ⟨(dx, dy), ?_, ?_⟩
    · rw [mem_shearedFourTwoLattice_iff]; dsimp only [dx, dy]; omega
    · rw [intToTorusAddMonoidHom_apply]; ext <;> simp [dx, dy]

private lemma exists_ancilla_with_shearedClass {Lx Ly : ℕ}
    (hLx_ge : 4 ≤ Lx) (hLy_ge : 4 ≤ Ly) (x y : ℕ) (hx : x < 4) (hy : y < 4)
    (hodd : (x + y) % 2 = 1) :
    ∃ a : AncillaSite Lx Ly, (torusShearedAncillaClass a).1.1 = y % 2 ∧
      (torusShearedAncillaClass a).2.1 = ((((x : ℤ) - (y : ℤ) - 1) / 2) % 2).toNat := by
  have hx' : x < Lx := lt_of_lt_of_le hx hLx_ge
  have hy' : y < Ly := lt_of_lt_of_le hy hLy_ge
  refine ⟨⟨((x : ZMod Lx), (y : ZMod Ly)), ?_⟩, ?_, ?_⟩
  · rw [isAncillaSite_def, Nat.odd_iff]; dsimp only
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy']
  · dsimp only [torusShearedAncillaClass]; rw [ZMod.val_natCast_of_lt hy']
  · dsimp only [torusShearedAncillaClass]
    rw [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy']

/-- Explicit bijection `AncillaCoset Lx Ly shearedFourTwoLattice ≃ Fin 2 × Fin 2` when `4 ∣ Lx`
and `4 ∣ Ly`. -/
noncomputable def ancillaCosetShearedEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx4 : 4 ∣ Lx) (hLy4 : 4 ∣ Ly) :
    AncillaCoset Lx Ly shearedFourTwoLattice ≃ Fin 2 × Fin 2 :=
  Equiv.ofBijective
    (Quotient.lift torusShearedAncillaClass fun a b hab ↦
      (torusShearedFourTwoLattice_ancilla_iff hLx4 hLy4 a b).mp hab)
    ⟨fun c₁ c₂ h ↦ by
      obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly shearedFourTwoLattice c₁
      obtain ⟨b, rfl⟩ := mkAncillaCoset_surjective Lx Ly shearedFourTwoLattice c₂
      exact mkAncillaCoset_eq_iff.mpr
        ((torusShearedFourTwoLattice_ancilla_iff hLx4 hLy4 a b).mpr h),
    fun ⟨i, j⟩ ↦ by
      have hLx_ge : 4 ≤ Lx := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Lx)) hLx4
      have hLy_ge : 4 ≤ Ly := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Ly)) hLy4
      fin_cases i <;> fin_cases j
      · obtain ⟨a, h1, h2⟩ := exists_ancilla_with_shearedClass hLx_ge hLy_ge 1 0
          (by decide) (by decide) (by decide)
        exact ⟨mkAncillaCoset Lx Ly shearedFourTwoLattice a,
          Prod.ext (Fin.ext (h1.trans (by decide))) (Fin.ext (h2.trans (by decide)))⟩
      · obtain ⟨a, h1, h2⟩ := exists_ancilla_with_shearedClass hLx_ge hLy_ge 3 0
          (by decide) (by decide) (by decide)
        exact ⟨mkAncillaCoset Lx Ly shearedFourTwoLattice a,
          Prod.ext (Fin.ext (h1.trans (by decide))) (Fin.ext (h2.trans (by decide)))⟩
      · obtain ⟨a, h1, h2⟩ := exists_ancilla_with_shearedClass hLx_ge hLy_ge 2 1
          (by decide) (by decide) (by decide)
        exact ⟨mkAncillaCoset Lx Ly shearedFourTwoLattice a,
          Prod.ext (Fin.ext (h1.trans (by decide))) (Fin.ext (h2.trans (by decide)))⟩
      · obtain ⟨a, h1, h2⟩ := exists_ancilla_with_shearedClass hLx_ge hLy_ge 0 1
          (by decide) (by decide) (by decide)
        exact ⟨mkAncillaCoset Lx Ly shearedFourTwoLattice a,
          Prod.ext (Fin.ext (h1.trans (by decide))) (Fin.ext (h2.trans (by decide)))⟩⟩

theorem ancillaCosetCount_shearedFourTwoLattice (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx4 : 4 ∣ Lx) (hLy4 : 4 ∣ Ly) :
    ancillaCosetCount Lx Ly shearedFourTwoLattice = 4 := by
  rw [ancillaCosetCount_def, Fintype.card_congr (ancillaCosetShearedEquiv Lx Ly hLx4 hLy4),
    Fintype.card_prod, Fintype.card_fin]

private lemma even_of_four_dvd {n : ℕ} (h : 4 ∣ n) : Even n := by
  obtain ⟨k, rfl⟩ := h; exact ⟨2 * k, by ring⟩

theorem ancillaCosetCount_wordNE3N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx4 : 4 ∣ Lx) (hLy4 : 4 ∣ Ly) :
    ancillaCosetCount Lx Ly (oddDiffLattice wordNE3N) = 4 ∧
      Fintype.card {α : TorusLayout Lx Ly //
        IsCosetConstantTorusLayout Lx Ly (oddDiffLattice wordNE3N) α} = 16 ∧
      Fintype.card (CosetLayoutModSwap Lx Ly (oddDiffLattice wordNE3N)) = 8 := by
  have hc : ancillaCosetCount Lx Ly (oddDiffLattice wordNE3N) = 4 := by
    rw [oddDiffLattice_wordNE3N]; exact ancillaCosetCount_shearedFourTwoLattice Lx Ly hLx4 hLy4
  refine ⟨hc, ?_, ?_⟩
  · rw [card_cosetConstantTorusLayout, hc]; decide
  · rw [card_cosetLayoutModSwap Lx Ly (even_of_four_dvd hLx4) (even_of_four_dvd hLy4), hc]; decide

theorem ancillaCosetCount_wordN2E3N2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx4 : 4 ∣ Lx) (hLy4 : 4 ∣ Ly) :
    ancillaCosetCount Lx Ly (oddDiffLattice wordN2E3N2) = 4 ∧
      Fintype.card {α : TorusLayout Lx Ly //
        IsCosetConstantTorusLayout Lx Ly (oddDiffLattice wordN2E3N2) α} = 16 ∧
      Fintype.card (CosetLayoutModSwap Lx Ly (oddDiffLattice wordN2E3N2)) = 8 := by
  have hc : ancillaCosetCount Lx Ly (oddDiffLattice wordN2E3N2) = 4 := by
    rw [oddDiffLattice_wordN2E3N2]; exact ancillaCosetCount_shearedFourTwoLattice Lx Ly hLx4 hLy4
  refine ⟨hc, ?_, ?_⟩
  · rw [card_cosetConstantTorusLayout, hc]; decide
  · rw [card_cosetLayoutModSwap Lx Ly (even_of_four_dvd hLx4) (even_of_four_dvd hLy4), hc]; decide

theorem ancillaCosetCount_wordNE2NE2N (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx4 : 4 ∣ Lx) (hLy4 : 4 ∣ Ly) :
    ancillaCosetCount Lx Ly (oddDiffLattice wordNE2NE2N) = 4 ∧
      Fintype.card {α : TorusLayout Lx Ly //
        IsCosetConstantTorusLayout Lx Ly (oddDiffLattice wordNE2NE2N) α} = 16 ∧
      Fintype.card (CosetLayoutModSwap Lx Ly (oddDiffLattice wordNE2NE2N)) = 8 := by
  have hc : ancillaCosetCount Lx Ly (oddDiffLattice wordNE2NE2N) = 4 := by
    rw [oddDiffLattice_wordNE2NE2N]; exact ancillaCosetCount_shearedFourTwoLattice Lx Ly hLx4 hLy4
  refine ⟨hc, ?_, ?_⟩
  · rw [card_cosetConstantTorusLayout, hc]; decide
  · rw [card_cosetLayoutModSwap Lx Ly (even_of_four_dvd hLx4) (even_of_four_dvd hLy4), hc]; decide

theorem ancillaCosetCount_wordNE2NE2N_16_8 :
    ancillaCosetCount 16 8 (oddDiffLattice wordNE2NE2N) = 4 ∧
      Fintype.card (CosetLayoutModSwap 16 8 (oddDiffLattice wordNE2NE2N)) = 8 := by
  obtain ⟨hc, _, hmod⟩ := ancillaCosetCount_wordNE2NE2N 16 8 (by decide) (by decide)
  exact ⟨hc, hmod⟩

private lemma torusLatticeSubgroup_sheared_eq_evenSquare_of_two_zero {Lx Ly : ℕ}
    (h20 : ((2 : ZMod Lx), (0 : ZMod Ly)) ∈ torusLatticeSubgroup Lx Ly shearedFourTwoLattice) :
    torusLatticeSubgroup Lx Ly shearedFourTwoLattice =
      torusLatticeSubgroup Lx Ly evenSquareLattice := by
  refine le_antisymm ?_ ?_
  · intro p hp; obtain ⟨v, hv, rfl⟩ := mem_torusLatticeSubgroup_iff.mp hp
    obtain ⟨hv2, _⟩ := mem_shearedFourTwoLattice_iff.mp hv
    exact mem_torusLatticeSubgroup_iff.mpr ⟨v, mem_evenSquareLattice_iff.mpr ⟨by omega, hv2⟩, rfl⟩
  · intro p hp; obtain ⟨v, hv, rfl⟩ := mem_torusLatticeSubgroup_iff.mp hp
    obtain ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩ := mem_evenSquareLattice_iff.mp hv
    have hv' : intToTorusAddMonoidHom Lx Ly v =
        (kx - ky) • ((2 : ZMod Lx), (0 : ZMod Ly)) +
          intToTorusAddMonoidHom Lx Ly ((2 * ky, 2 * ky) : ℤ × ℤ) := by
      ext <;> simp [hkx, hky]; ring
    refine hv' ▸ add_mem (zsmul_mem h20 (kx - ky)) (mem_torusLatticeSubgroup_iff.mpr ?_)
    exact ⟨(2 * ky, 2 * ky), mem_shearedFourTwoLattice_iff.mpr (by omega), rfl⟩

/-- Collapse counterexample on finite even tori with `4 ∤ Ly`: on `12 × 6` and `6 × 6`,
`shearedFourTwoLattice` projects onto `torusLatticeSubgroup Lx Ly evenSquareLattice` via `(2, 0)`,
collapsing `oddDiffLattice wordNE2NE2N` from `4` ancilla cosets (`8` layouts modulo swap) to `2`
cosets and `2` layouts modulo swap. -/
theorem counterexample_shearedFourTwoLattice_torus_collapse :
    torusLatticeSubgroup 12 6 shearedFourTwoLattice =
      torusLatticeSubgroup 12 6 evenSquareLattice ∧
    ancillaCosetCount 12 6 shearedFourTwoLattice = 2 ∧
    Fintype.card (CosetLayoutModSwap 12 6 (oddDiffLattice wordNE2NE2N)) = 2 ∧
    torusLatticeSubgroup 6 6 shearedFourTwoLattice =
      torusLatticeSubgroup 6 6 evenSquareLattice ∧
    ancillaCosetCount 6 6 shearedFourTwoLattice = 2 ∧
    Fintype.card (CosetLayoutModSwap 6 6 (oddDiffLattice wordNE2NE2N)) = 2 := by
  have h12 : torusLatticeSubgroup 12 6 shearedFourTwoLattice =
      torusLatticeSubgroup 12 6 evenSquareLattice :=
    torusLatticeSubgroup_sheared_eq_evenSquare_of_two_zero (mem_torusLatticeSubgroup_iff.mpr
      ⟨(-10, 6), (mem_shearedFourTwoLattice_iff.mpr (by decide)), by
        rw [intToTorusAddMonoidHom_apply]; ext <;> decide⟩)
  have h6 : torusLatticeSubgroup 6 6 shearedFourTwoLattice =
      torusLatticeSubgroup 6 6 evenSquareLattice :=
    torusLatticeSubgroup_sheared_eq_evenSquare_of_two_zero (mem_torusLatticeSubgroup_iff.mpr
      ⟨(2, 6), (mem_shearedFourTwoLattice_iff.mpr (by decide)), by
        rw [intToTorusAddMonoidHom_apply]; ext <;> decide⟩)
  have hcnt : ∀ Lx Ly : ℕ, [NeZero Lx] → [NeZero Ly] → Even Lx → Even Ly →
      torusLatticeSubgroup Lx Ly shearedFourTwoLattice =
        torusLatticeSubgroup Lx Ly evenSquareLattice →
      ancillaCosetCount Lx Ly shearedFourTwoLattice = 2 ∧
        Fintype.card (CosetLayoutModSwap Lx Ly (oddDiffLattice wordNE2NE2N)) = 2 := by
    intro Lx Ly _ _ hLx hLy heq
    have hc : ancillaCosetCount Lx Ly shearedFourTwoLattice = 2 := by
      let e : AncillaCoset Lx Ly shearedFourTwoLattice ≃ AncillaCoset Lx Ly evenSquareLattice :=
        Quotient.congr (Equiv.refl _) fun a b ↦ by simp [ancillaCosetSetoid_rel, heq]
      rw [ancillaCosetCount_def, Fintype.card_congr e, ← ancillaCosetCount_def]
      exact ancillaCosetCount_evenSquareLattice Lx Ly hLx hLy
    refine ⟨hc, ?_⟩
    rw [card_cosetLayoutModSwap Lx Ly hLx hLy, oddDiffLattice_wordNE2NE2N, hc]; decide
  obtain ⟨hc12, hm12⟩ := hcnt 12 6 (by decide) (by decide) h12
  obtain ⟨hc6, hm6⟩ := hcnt 6 6 (by decide) (by decide) h6
  exact ⟨h12, hc12, hm12, h6, hc6, hm6⟩

/-! ### Proposition 7: translation equivalence yields CSS permutation equivalence -/

/-- Parity-preserving torus translations `τ : TorusSite Lx Ly` with `τ_x + τ_y` even. -/
abbrev ParityPreservingShift (Lx Ly : ℕ) :=
  {τ : TorusSite Lx Ly // Even (τ.1.val + τ.2.val)}

/-- Subgroup of parity-preserving translations on an even torus `ZMod Lx × ZMod Ly`. -/
def parityPreservingAddSubgroup (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) : AddSubgroup (TorusSite Lx Ly) where
  carrier := {τ : TorusSite Lx Ly | Even (τ.1.val + τ.2.val)}
  zero_mem' := by simp [ZMod.val_zero]
  add_mem' {τ₁ τ₂} h₁ h₂ := by
    change Even (τ₁.1.val + τ₁.2.val) at h₁
    change Even (τ₂.1.val + τ₂.2.val) at h₂
    change Even ((τ₁.1 + τ₂.1).val + (τ₁.2 + τ₂.2).val)
    rw [Nat.even_iff] at h₁ h₂ ⊢
    have hx := zmod_val_add_mod_two hLx τ₁.1 τ₂.1
    have hy := zmod_val_add_mod_two hLy τ₁.2 τ₂.2
    omega
  neg_mem' {τ} h := by
    change Even (τ.1.val + τ.2.val) at h
    change Even ((-τ.1).val + (-τ.2).val)
    rw [Nat.even_iff] at h ⊢
    have hx : (-τ.1).val % 2 = τ.1.val % 2 := by
      simpa [ZMod.val_zero] using zmod_val_sub_mod_two hLx 0 τ.1
    have hy : (-τ.2).val % 2 = τ.2.val % 2 := by
      simpa [ZMod.val_zero] using zmod_val_sub_mod_two hLy 0 τ.2
    omega

@[simp, grind =]
theorem mem_parityPreservingAddSubgroup_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {hLx : Even Lx} {hLy : Even Ly} {τ : TorusSite Lx Ly} :
    τ ∈ parityPreservingAddSubgroup Lx Ly hLx hLy ↔ Even (τ.1.val + τ.2.val) := by rfl

/-- Subgroup `2G` of coordinatewise-even torus translations `(2 * u.1, 2 * u.2)`. -/
def evenTranslationAddSubgroup (Lx Ly : ℕ) : AddSubgroup (TorusSite Lx Ly) where
  carrier := {τ : TorusSite Lx Ly | ∃ u : TorusSite Lx Ly, (2 * u.1, 2 * u.2) = τ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, by ext <;> simp [mul_add]⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨-u, by ext <;> simp⟩

@[simp, grind =]
theorem mem_evenTranslationAddSubgroup_iff {Lx Ly : ℕ} {τ : TorusSite Lx Ly} :
    τ ∈ evenTranslationAddSubgroup Lx Ly ↔ ∃ u : TorusSite Lx Ly, (2 * u.1, 2 * u.2) = τ := by
  rfl

/-- Every coordinatewise-even translation `(2 * u.1, 2 * u.2)` preserves checkerboard parity. -/
theorem even_sum_two_mul_torusSite {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (u : TorusSite Lx Ly) :
    Even ((2 * u.1).val + (2 * u.2).val) := by
  rw [Nat.even_iff, two_mul, two_mul]
  have hx := zmod_val_add_mod_two hLx u.1 u.1
  have hy := zmod_val_add_mod_two hLy u.2 u.2
  omega

theorem evenTranslationAddSubgroup_le_parityPreserving (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    evenTranslationAddSubgroup Lx Ly ≤ parityPreservingAddSubgroup Lx Ly hLx hLy := by
  rintro _ ⟨u, rfl⟩
  exact even_sum_two_mul_torusSite hLx hLy u

/-- Permutation of `DataSite Lx Ly` induced by translating by `τ : ParityPreservingShift Lx Ly`. -/
def shiftDataByParityEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (τ : ParityPreservingShift Lx Ly) :
    DataSite Lx Ly ≃ DataSite Lx Ly where
  toFun d := ⟨d.1 + τ.1, by
    rw [isDataSite_def]; change Even ((d.1.1 + τ.1.1).val + (d.1.2 + τ.1.2).val); rw [Nat.even_iff]
    have := Nat.even_iff.mp d.2; have := Nat.even_iff.mp τ.2
    have := zmod_val_add_mod_two hLx d.1.1 τ.1.1; have := zmod_val_add_mod_two hLy d.1.2 τ.1.2
    omega⟩
  invFun d := ⟨d.1 - τ.1, by
    rw [isDataSite_def]; change Even ((d.1.1 - τ.1.1).val + (d.1.2 - τ.1.2).val); rw [Nat.even_iff]
    have := Nat.even_iff.mp d.2; have := Nat.even_iff.mp τ.2
    have := zmod_val_sub_mod_two hLx d.1.1 τ.1.1; have := zmod_val_sub_mod_two hLy d.1.2 τ.1.2
    omega⟩
  left_inv d := Subtype.ext (add_sub_cancel_right d.1 τ.1)
  right_inv d := Subtype.ext (sub_add_cancel d.1 τ.1)

@[simp, grind =]
theorem coe_shiftDataByParityEquiv {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (τ : ParityPreservingShift Lx Ly) (d : DataSite Lx Ly) :
    (shiftDataByParityEquiv Lx Ly hLx hLy τ d).1 = d.1 + τ.1 := by rfl

@[simp, grind =]
theorem coe_shiftDataByParityEquiv_symm {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (τ : ParityPreservingShift Lx Ly) (d : DataSite Lx Ly) :
    ((shiftDataByParityEquiv Lx Ly hLx hLy τ).symm d).1 = d.1 - τ.1 := by rfl

/-- Permutation of `AncillaSite Lx Ly` induced by translating by
`τ : ParityPreservingShift Lx Ly`. -/
def shiftAncillaByParityEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (τ : ParityPreservingShift Lx Ly) :
    AncillaSite Lx Ly ≃ AncillaSite Lx Ly where
  toFun a := ⟨a.1 + τ.1, by
    rw [isAncillaSite_def]; change Odd ((a.1.1 + τ.1.1).val + (a.1.2 + τ.1.2).val); rw [Nat.odd_iff]
    have := Nat.odd_iff.mp a.2; have := Nat.even_iff.mp τ.2
    have := zmod_val_add_mod_two hLx a.1.1 τ.1.1; have := zmod_val_add_mod_two hLy a.1.2 τ.1.2
    omega⟩
  invFun a := ⟨a.1 - τ.1, by
    rw [isAncillaSite_def]; change Odd ((a.1.1 - τ.1.1).val + (a.1.2 - τ.1.2).val); rw [Nat.odd_iff]
    have := Nat.odd_iff.mp a.2; have := Nat.even_iff.mp τ.2
    have := zmod_val_sub_mod_two hLx a.1.1 τ.1.1; have := zmod_val_sub_mod_two hLy a.1.2 τ.1.2
    omega⟩
  left_inv a := Subtype.ext (add_sub_cancel_right a.1 τ.1)
  right_inv a := Subtype.ext (sub_add_cancel a.1 τ.1)

@[simp, grind =]
theorem coe_shiftAncillaByParityEquiv {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (τ : ParityPreservingShift Lx Ly) (a : AncillaSite Lx Ly) :
    (shiftAncillaByParityEquiv Lx Ly hLx hLy τ a).1 = a.1 + τ.1 := by rfl

@[simp, grind =]
theorem coe_shiftAncillaByParityEquiv_symm {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (τ : ParityPreservingShift Lx Ly) (a : AncillaSite Lx Ly) :
    ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm a).1 = a.1 - τ.1 := by rfl

/-- Coset permutation `⟦a⟧ ↦ ⟦a + τ⟧` on `AncillaCoset Lx Ly L` induced by a parity-preserving
torus translation `τ`. -/
def shiftAncillaCosetEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (τ : ParityPreservingShift Lx Ly) :
    AncillaCoset Lx Ly L ≃ AncillaCoset Lx Ly L where
  toFun := Quotient.map (shiftAncillaByParityEquiv Lx Ly hLx hLy τ) fun a b hab ↦ by
    change (a.1 + τ.1) - (b.1 + τ.1) ∈ torusLatticeSubgroup Lx Ly L
    rwa [add_sub_add_right_eq_sub]
  invFun := Quotient.map (shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm fun a b hab ↦ by
    change (a.1 - τ.1) - (b.1 - τ.1) ∈ torusLatticeSubgroup Lx Ly L
    rwa [sub_sub_sub_cancel_right]
  left_inv c := by
    obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly L c
    exact congrArg (mkAncillaCoset Lx Ly L)
      ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).left_inv a)
  right_inv c := by
    obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly L c
    exact congrArg (mkAncillaCoset Lx Ly L)
      ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).right_inv a)

@[simp, grind =]
theorem shiftAncillaCosetEquiv_mkAncillaCoset (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (τ : ParityPreservingShift Lx Ly) (a : AncillaSite Lx Ly) :
    shiftAncillaCosetEquiv Lx Ly hLx hLy L τ (mkAncillaCoset Lx Ly L a) =
      mkAncillaCoset Lx Ly L (shiftAncillaByParityEquiv Lx Ly hLx hLy τ a) := by rfl

theorem routeCheckRow_shiftByParity (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (τ : ParityPreservingShift Lx Ly)
    (a : AncillaSite Lx Ly) (d : DataSite Lx Ly) :
    routeCheckRow Lx Ly hLx hLy W (shiftAncillaByParityEquiv Lx Ly hLx hLy τ a)
        (shiftDataByParityEquiv Lx Ly hLx hLy τ d) =
      routeCheckRow Lx Ly hLx hLy W a d := by
  rw [routeCheckRow_apply, routeCheckRow_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq :
      ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ a).1.1 + ((routeOffset W j).1 : ZMod Lx),
        (shiftAncillaByParityEquiv Lx Ly hLx hLy τ a).1.2 + ((routeOffset W j).2 : ZMod Ly)) =
        (shiftDataByParityEquiv Lx Ly hLx hLy τ d).1 ↔
      (a.1.1 + ((routeOffset W j).1 : ZMod Lx),
        a.1.2 + ((routeOffset W j).2 : ZMod Ly)) = d.1 := by
    simp only [coe_shiftAncillaByParityEquiv, coe_shiftDataByParityEquiv, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨add_right_cancel (b := τ.1.1) ?_, add_right_cancel (b := τ.1.2) ?_⟩
      · calc a.1.1 + ((routeOffset W j).1 : ZMod Lx) + τ.1.1
            = a.1.1 + τ.1.1 + ((routeOffset W j).1 : ZMod Lx) := by abel
          _ = d.1.1 + τ.1.1 := hx
      · calc a.1.2 + ((routeOffset W j).2 : ZMod Ly) + τ.1.2
            = a.1.2 + τ.1.2 + ((routeOffset W j).2 : ZMod Ly) := by abel
          _ = d.1.2 + τ.1.2 := hy
    · rintro ⟨hx, hy⟩
      exact ⟨by rw [← hx]; abel, by rw [← hy]; abel⟩
  simp only [heq]

theorem isCosetConstantTorusLayout_comp_shift (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) {L : Submodule ℤ (ℤ × ℤ)} {α : TorusLayout Lx Ly}
    (hcoset : IsCosetConstantTorusLayout Lx Ly L α) (τ : ParityPreservingShift Lx Ly) :
    IsCosetConstantTorusLayout Lx Ly L (α ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy τ) := by
  rw [isCosetConstantTorusLayout_def] at hcoset ⊢
  intro a b hab
  refine hcoset (shiftAncillaByParityEquiv Lx Ly hLx hLy τ a)
    (shiftAncillaByParityEquiv Lx Ly hLx hLy τ b) ?_
  simpa [coe_shiftAncillaByParityEquiv, add_sub_add_right_eq_sub] using hab

theorem cosetConstantTorusLayoutEquiv_comp_shift (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (α : {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α})
    (τ : ParityPreservingShift Lx Ly) :
    cosetConstantTorusLayoutEquiv Lx Ly L
        ⟨α.1 ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy τ,
          isCosetConstantTorusLayout_comp_shift Lx Ly hLx hLy α.2 τ⟩ =
      cosetConstantTorusLayoutEquiv Lx Ly L α ∘
        shiftAncillaCosetEquiv Lx Ly hLx hLy L τ := by
  ext c
  obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly L c
  rfl

theorem isCommutingTorusLayout_comp_shift_iff (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (τ : ParityPreservingShift Lx Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy W
        (α ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy τ) ↔
      IsCommutingTorusLayout Lx Ly hLx hLy W α := by
  let σA := shiftAncillaByParityEquiv Lx Ly hLx hLy τ
  let σD := shiftDataByParityEquiv Lx Ly hLx hLy τ
  have hdot : ∀ a b : AncillaSite Lx Ly,
      routeCheckRow Lx Ly hLx hLy W (σA a) ⬝ᵥ routeCheckRow Lx Ly hLx hLy W (σA b) =
        routeCheckRow Lx Ly hLx hLy W a ⬝ᵥ routeCheckRow Lx Ly hLx hLy W b := by
    intro a b
    simp only [dotProduct]
    rw [← Equiv.sum_comp σD]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [routeCheckRow_shiftByParity Lx Ly hLx hLy W τ a d,
      routeCheckRow_shiftByParity Lx Ly hLx hLy W τ b d]
  rw [isCommutingTorusLayout_iff_dotProduct, isCommutingTorusLayout_iff_dotProduct]
  constructor
  · intro h a b
    have h' : routeCheckRow Lx Ly hLx hLy W (σA.symm a.1) ⬝ᵥ
        routeCheckRow Lx Ly hLx hLy W (σA.symm b.1) = 0 :=
      h ⟨σA.symm a.1, by dsimp [Function.comp]; rw [σA.apply_symm_apply]; exact a.2⟩
        ⟨σA.symm b.1, by dsimp [Function.comp]; rw [σA.apply_symm_apply]; exact b.2⟩
    have hda := hdot (σA.symm a.1) (σA.symm b.1)
    rw [σA.apply_symm_apply, σA.apply_symm_apply] at hda
    exact hda.trans h'
  · intro h a b
    have h' : routeCheckRow Lx Ly hLx hLy W (σA a.1) ⬝ᵥ
        routeCheckRow Lx Ly hLx hLy W (σA b.1) = 0 := h ⟨σA a.1, a.2⟩ ⟨σA b.1, b.2⟩
    exact (hdot a.1 b.1).symm.trans h'

/-- Explicit `CSSCode.PermEquiv` induced by a parity-preserving torus translation `τ`, proving that
translation-equivalent layouts yield permutation-isomorphic directional CSS codes. -/
def translationLayoutCSSPermEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (τ : ParityPreservingShift Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    CSSCode.PermEquiv
      (directionalCSSCode Lx Ly hLx hLy W α hcomm)
      (directionalCSSCode Lx Ly hLx hLy W
        (α ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy τ)
        ((isCommutingTorusLayout_comp_shift_iff Lx Ly hLx hLy W α τ).mpr hcomm)) where
  eX :=
    { toFun := fun a ↦ ⟨(shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm a.1, by
        dsimp [Function.comp]; rw [Equiv.apply_symm_apply]; exact a.2⟩
      invFun := fun a ↦ ⟨shiftAncillaByParityEquiv Lx Ly hLx hLy τ a.1, a.2⟩
      left_inv := fun a ↦
        Subtype.ext ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).apply_symm_apply a.1)
      right_inv := fun a ↦
        Subtype.ext ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm_apply_apply a.1) }
  eZ :=
    { toFun := fun b ↦ ⟨(shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm b.1, by
        dsimp [Function.comp]; rw [Equiv.apply_symm_apply]; exact b.2⟩
      invFun := fun b ↦ ⟨shiftAncillaByParityEquiv Lx Ly hLx hLy τ b.1, b.2⟩
      left_inv := fun b ↦
        Subtype.ext ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).apply_symm_apply b.1)
      right_inv := fun b ↦
        Subtype.ext ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm_apply_apply b.1) }
  eQ := (shiftDataByParityEquiv Lx Ly hLx hLy τ).symm
  hX_eq := by
    ext a d
    simp only [directionalCSSCode_hX, Matrix.submatrix_apply, hxMatrix_apply]
    change routeCheckRow Lx Ly hLx hLy W
      ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm a.1)
      ((shiftDataByParityEquiv Lx Ly hLx hLy τ).symm d) =
      routeCheckRow Lx Ly hLx hLy W a.1 d
    have h := routeCheckRow_shiftByParity Lx Ly hLx hLy W τ
      ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm a.1)
      ((shiftDataByParityEquiv Lx Ly hLx hLy τ).symm d)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  hZ_eq := by
    ext b d
    simp only [directionalCSSCode_hZ, Matrix.submatrix_apply, hzMatrix_apply]
    change routeCheckRow Lx Ly hLx hLy W
      ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm b.1)
      ((shiftDataByParityEquiv Lx Ly hLx hLy τ).symm d) =
      routeCheckRow Lx Ly hLx hLy W b.1 d
    have h := routeCheckRow_shiftByParity Lx Ly hLx hLy W τ
      ((shiftAncillaByParityEquiv Lx Ly hLx hLy τ).symm b.1)
      ((shiftDataByParityEquiv Lx Ly hLx hLy τ).symm d)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

theorem translationLayout_invariants_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (τ : ParityPreservingShift Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    let Q := directionalCSSCode Lx Ly hLx hLy W α hcomm
    let Q' := directionalCSSCode Lx Ly hLx hLy W
      (α ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy τ)
      ((isCommutingTorusLayout_comp_shift_iff Lx Ly hLx hLy W α τ).mpr hcomm)
    Q'.logicalDim = Q.logicalDim ∧ Q'.xMinDistance = Q.xMinDistance ∧
      Q'.zMinDistance = Q.zMinDistance ∧ Q'.minDistance = Q.minDistance := by
  let e := (translationLayoutCSSPermEquiv Lx Ly hLx hLy W α τ hcomm).symm
  exact ⟨e.logicalDim_eq, e.xMinDistance_eq, e.zMinDistance_eq, e.minDistance_eq⟩

/-! ### Definition 6: canonical layout representative -/

/-- Transfers `LinearOrder ℕ` along an injective map `f : α → ℕ` while preserving the existing
`DecidableEq α` instance. -/
abbrev linearOrderOfInjectiveNat {α : Type*} [DecidableEq α] (f : α → ℕ)
    (hf : Function.Injective f) : LinearOrder α :=
  let _ : LE α := ⟨fun x y ↦ f x ≤ f y⟩
  let _ : LT α := ⟨fun x y ↦ f x < f y⟩
  let _ : Max α := ⟨fun x y ↦ if f x ≤ f y then y else x⟩
  let _ : Min α := ⟨fun x y ↦ if f x ≤ f y then x else y⟩
  let _ : DecidableLE α := fun x y ↦ inferInstanceAs (Decidable (f x ≤ f y))
  let _ : DecidableLT α := fun x y ↦ inferInstanceAs (Decidable (f x < f y))
  let _ : Ord α := ⟨fun x y ↦ compareOfLessAndEq x y⟩
  hf.linearOrder f .rfl .rfl
    (fun x y ↦ (apply_ite f _ _ _).trans (min_def _ _).symm)
    (fun x y ↦ (apply_ite f _ _ _).trans (max_def _ _).symm)
    (fun x y ↦ by
      rw [LinearOrder.compare_eq_compareOfLessAndEq]
      simp only [compareOfLessAndEq, hf.eq_iff]
      rfl)

/-- Row-major lexicographic rank `y * Lx + x` on `AncillaSite Lx Ly`. -/
@[expose]
def ancillaLexRank {Lx Ly : ℕ} (a : AncillaSite Lx Ly) : ℕ :=
  a.1.2.val * Lx + a.1.1.val

theorem ancillaLexRank_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Function.Injective (ancillaLexRank (Lx := Lx) (Ly := Ly)) := by
  intro a b h
  have hLx : 0 < Lx := Nat.pos_of_ne_zero (NeZero.ne Lx)
  have hax : a.1.1.val < Lx := ZMod.val_lt a.1.1
  have hbx : b.1.1.val < Lx := ZMod.val_lt b.1.1
  have hy : a.1.2.val = b.1.2.val := by
    have hdiv := congrArg (· / Lx) h
    dsimp only [ancillaLexRank] at hdiv
    rwa [add_comm, Nat.add_mul_div_right _ _ hLx, Nat.div_eq_of_lt hax, zero_add,
      add_comm (b.1.2.val * Lx), Nat.add_mul_div_right _ _ hLx, Nat.div_eq_of_lt hbx,
      zero_add] at hdiv
  have hx : a.1.1.val = b.1.1.val := by
    dsimp only [ancillaLexRank] at h
    rw [hy] at h
    exact add_left_cancel h
  ext
  · exact ZMod.val_injective Lx hx
  · exact ZMod.val_injective Ly hy

/-- Computable lexicographic `LinearOrder` on `AncillaSite Lx Ly`. -/
instance instLinearOrderAncillaSite (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    LinearOrder (AncillaSite Lx Ly) :=
  linearOrderOfInjectiveNat (ancillaLexRank (Lx := Lx) (Ly := Ly))
    (ancillaLexRank_injective Lx Ly)

theorem ancillaSite_le_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (a b : AncillaSite Lx Ly) :
    a ≤ b ↔ ancillaLexRank a ≤ ancillaLexRank b := by rfl

private noncomputable def ancillaCosetFiber (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) (c : AncillaCoset Lx Ly L) : Finset (AncillaSite Lx Ly) :=
  Finset.univ.filter fun a ↦ mkAncillaCoset Lx Ly L a = c

private lemma ancillaCosetFiber_nonempty (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) (c : AncillaCoset Lx Ly L) :
    (ancillaCosetFiber Lx Ly L c).Nonempty := by
  obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly L c
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩

/-- Lexicographically smallest ancilla representative of a coset `c : AncillaCoset Lx Ly L`. -/
noncomputable def minAncillaRep (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) (c : AncillaCoset Lx Ly L) : AncillaSite Lx Ly :=
  (ancillaCosetFiber Lx Ly L c).min' (ancillaCosetFiber_nonempty Lx Ly L c)

@[simp, grind =]
theorem mkAncillaCoset_minAncillaRep (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) (c : AncillaCoset Lx Ly L) :
    mkAncillaCoset Lx Ly L (minAncillaRep Lx Ly L c) = c :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (ancillaCosetFiber Lx Ly L c) (ancillaCosetFiber_nonempty Lx Ly L c))).2

theorem minAncillaRep_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) : Function.Injective (minAncillaRep Lx Ly L) :=
  Function.LeftInverse.injective (mkAncillaCoset_minAncillaRep Lx Ly L)

/-- Linear order on `AncillaCoset Lx Ly L` ordered by each coset's minimum representative. -/
noncomputable instance instLinearOrderAncillaCoset (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) : LinearOrder (AncillaCoset Lx Ly L) :=
  linearOrderOfInjectiveNat (fun c ↦ ancillaLexRank (minAncillaRep Lx Ly L c))
    ((ancillaLexRank_injective Lx Ly).comp (minAncillaRep_injective Lx Ly L))

theorem ancillaCoset_le_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {L : Submodule ℤ (ℤ × ℤ)} (c₁ c₂ : AncillaCoset Lx Ly L) :
    c₁ ≤ c₂ ↔ minAncillaRep Lx Ly L c₁ ≤ minAncillaRep Lx Ly L c₂ := by rfl

/-- Ordered list of all ancilla cosets in increasing order. -/
noncomputable def orderedAncillaCosets (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) : List (AncillaCoset Lx Ly L) :=
  (Finset.univ : Finset (AncillaCoset Lx Ly L)).sort (· ≤ ·)

/-- Binary bit encoding `X ↦ 0`, `Z ↦ 1` on `PauliType`. -/
@[expose]
def PauliType.toBit : PauliType → ℕ
  | .X => 0
  | .Z => 1

/-- Big-endian integer value of a `List PauliType` (`X < Z` lexicographically on equal lengths). -/
@[expose]
def pauliListRank : List PauliType → ℕ
  | [] => 0
  | p :: ps => p.toBit * 2 ^ ps.length + pauliListRank ps

private lemma pauliListRank_lt_two_pow (ps : List PauliType) :
    pauliListRank ps < 2 ^ ps.length := by
  induction ps with
  | nil => simp [pauliListRank]
  | cons p ps ih =>
    cases p <;> simp only [pauliListRank, PauliType.toBit, List.length_cons, pow_succ] <;> omega

private lemma pauliListRank_injective_of_length_eq {l₁ l₂ : List PauliType}
    (hlen : l₁.length = l₂.length) (hrank : pauliListRank l₁ = pauliListRank l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p₁ ps₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons p₂ ps₂ =>
      have hlen' : ps₁.length = ps₂.length := Nat.succ.inj hlen
      have h1 := pauliListRank_lt_two_pow ps₁
      have h2 := pauliListRank_lt_two_pow ps₂
      rw [hlen'] at h1
      dsimp only [pauliListRank] at hrank
      rw [hlen'] at hrank
      cases p₁ <;> cases p₂ <;> simp only [PauliType.toBit, zero_mul, one_mul, zero_add] at hrank
      · exact congrArg (PauliType.X :: ·) (ih hlen' hrank)
      · omega
      · omega
      · exact congrArg (PauliType.Z :: ·) (ih hlen' (by omega))

/-- Lexicographic integer rank of a coset labeling `β : AncillaCoset Lx Ly L → PauliType`. -/
noncomputable def cosetLabelingRank (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) (β : AncillaCoset Lx Ly L → PauliType) : ℕ :=
  pauliListRank ((orderedAncillaCosets Lx Ly L).map β)

theorem cosetLabelingRank_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) : Function.Injective (cosetLabelingRank Lx Ly L) := by
  intro β₁ β₂ h
  have hmap := pauliListRank_injective_of_length_eq (by simp) h
  ext c
  have hc : c ∈ orderedAncillaCosets Lx Ly L :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ c)
  exact (List.map_eq_map_iff.mp hmap) c hc

/-- Lexicographic `LinearOrder` (`X < Z`) on coset labelings `AncillaCoset Lx Ly L → PauliType`. -/
noncomputable instance instLinearOrderCosetLabeling (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (L : Submodule ℤ (ℤ × ℤ)) : LinearOrder (AncillaCoset Lx Ly L → PauliType) :=
  linearOrderOfInjectiveNat (cosetLabelingRank Lx Ly L) (cosetLabelingRank_injective Lx Ly L)

theorem cosetLabeling_le_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {L : Submodule ℤ (ℤ × ℤ)} (β₁ β₂ : AncillaCoset Lx Ly L → PauliType) :
    β₁ ≤ β₂ ↔ cosetLabelingRank Lx Ly L β₁ ≤ cosetLabelingRank Lx Ly L β₂ := by rfl

/-- Action of a parity-preserving translation `τ` and optional global swap `b : Bool` on a coset
labeling `β`. -/
def actCosetLabeling (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (τ : ParityPreservingShift Lx Ly) (b : Bool)
    (β : AncillaCoset Lx Ly L → PauliType) : AncillaCoset Lx Ly L → PauliType :=
  fun c ↦ cond b (β (shiftAncillaCosetEquiv Lx Ly hLx hLy L τ c)).swap
    (β (shiftAncillaCosetEquiv Lx Ly hLx hLy L τ c))

private lemma shiftAncillaCosetEquiv_zero (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (h0 : Even ((0 : TorusSite Lx Ly).1.val + (0 : TorusSite Lx Ly).2.val))
    (c : AncillaCoset Lx Ly L) :
    shiftAncillaCosetEquiv Lx Ly hLx hLy L ⟨0, h0⟩ c = c := by
  obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly L c
  exact congrArg (mkAncillaCoset Lx Ly L) (Subtype.ext (add_zero a.1))

private lemma shiftAncillaCosetEquiv_comp (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (τ₁ τ₂ : ParityPreservingShift Lx Ly)
    (hadd : Even ((τ₁.1 + τ₂.1).1.val + (τ₁.1 + τ₂.1).2.val))
    (c : AncillaCoset Lx Ly L) :
    shiftAncillaCosetEquiv Lx Ly hLx hLy L τ₂
        (shiftAncillaCosetEquiv Lx Ly hLx hLy L τ₁ c) =
      shiftAncillaCosetEquiv Lx Ly hLx hLy L ⟨τ₁.1 + τ₂.1, hadd⟩ c := by
  obtain ⟨a, rfl⟩ := mkAncillaCoset_surjective Lx Ly L c
  exact congrArg (mkAncillaCoset Lx Ly L) (Subtype.ext (add_assoc a.1 τ₁.1 τ₂.1))

private lemma actCosetLabeling_comp (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (τ₁ τ₂ : ParityPreservingShift Lx Ly)
    (hadd : Even ((τ₁.1 + τ₂.1).1.val + (τ₁.1 + τ₂.1).2.val))
    (b₁ b₂ : Bool) (β : AncillaCoset Lx Ly L → PauliType) :
    actCosetLabeling Lx Ly hLx hLy L τ₁ b₁ (actCosetLabeling Lx Ly hLx hLy L τ₂ b₂ β) =
      actCosetLabeling Lx Ly hLx hLy L ⟨τ₁.1 + τ₂.1, hadd⟩ (xor b₁ b₂) β := by
  ext c
  dsimp only [actCosetLabeling]
  rw [shiftAncillaCosetEquiv_comp Lx Ly hLx hLy L τ₁ τ₂ hadd c]
  cases b₁ <;> cases b₂ <;> simp

private noncomputable def subgroupFinset {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (T : AddSubgroup (TorusSite Lx Ly)) : Finset {τ : TorusSite Lx Ly // τ ∈ T} :=
  @Finset.subtype _ (· ∈ T) (Classical.decPred _) Finset.univ

private lemma mem_subgroupFinset {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {T : AddSubgroup (TorusSite Lx Ly)} (x : {τ : TorusSite Lx Ly // τ ∈ T}) :
    x ∈ subgroupFinset T := by simp [subgroupFinset]

/-- Finite `(T × Bool)`-orbit of a coset labeling `β` under translations in a parity-preserving
subgroup `T ≤ TorusSite Lx Ly` and optional global `X ↔ Z` swap. -/
noncomputable def cosetLabelingOrbit (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (β : AncillaCoset Lx Ly L → PauliType) :
    Finset (AncillaCoset Lx Ly L → PauliType) :=
  (subgroupFinset T ×ˢ (Finset.univ : Finset Bool)).image
    fun p ↦ actCosetLabeling Lx Ly hLx hLy L ⟨p.1.1, hT p.1.1 p.1.2⟩ p.2 β

@[simp, grind =]
theorem mem_cosetLabelingOrbit_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {hLx : Even Lx} {hLy : Even Ly} {L : Submodule ℤ (ℤ × ℤ)}
    {T : AddSubgroup (TorusSite Lx Ly)} {hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val)}
    {β γ : AncillaCoset Lx Ly L → PauliType} :
    γ ∈ cosetLabelingOrbit Lx Ly hLx hLy L T hT β ↔
      ∃ (τ : TorusSite Lx Ly) (hτ : τ ∈ T) (b : Bool),
        actCosetLabeling Lx Ly hLx hLy L ⟨τ, hT τ hτ⟩ b β = γ := by
  simp only [cosetLabelingOrbit, Finset.mem_image, Finset.mem_product, mem_subgroupFinset,
    Finset.mem_univ, and_true, true_and, Prod.exists, Subtype.exists]

theorem self_mem_cosetLabelingOrbit (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (β : AncillaCoset Lx Ly L → PauliType) :
    β ∈ cosetLabelingOrbit Lx Ly hLx hLy L T hT β := by
  rw [mem_cosetLabelingOrbit_iff]; refine ⟨0, T.zero_mem, false, ?_⟩; ext c
  simp [actCosetLabeling, shiftAncillaCosetEquiv_zero Lx Ly hLx hLy L (hT 0 T.zero_mem) c]

theorem cosetLabelingOrbit_nonempty (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (β : AncillaCoset Lx Ly L → PauliType) :
    (cosetLabelingOrbit Lx Ly hLx hLy L T hT β).Nonempty :=
  ⟨β, self_mem_cosetLabelingOrbit Lx Ly hLx hLy L T hT β⟩

/-- Canonical coset labeling representative `can(β)`: the lexicographically smallest labeling in
the `(T × Bool)`-orbit of `β`. -/
noncomputable def canonicalCosetLabeling (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (β : AncillaCoset Lx Ly L → PauliType) : AncillaCoset Lx Ly L → PauliType :=
  (cosetLabelingOrbit Lx Ly hLx hLy L T hT β).min'
    (cosetLabelingOrbit_nonempty Lx Ly hLx hLy L T hT β)

/-- Canonical coset-constant torus layout representative lifted from `canonicalCosetLabeling`. -/
noncomputable def canonicalTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (α : {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α}) :
    {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α} :=
  (cosetConstantTorusLayoutEquiv Lx Ly L).symm
    (canonicalCosetLabeling Lx Ly hLx hLy L T hT
      (cosetConstantTorusLayoutEquiv Lx Ly L α))

/-- Canonical layout instantiated on the full subgroup of parity-preserving translations. -/
noncomputable def canonicalTorusLayoutAllParity (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (α : {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α}) :
    {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α} :=
  canonicalTorusLayout Lx Ly hLx hLy L (parityPreservingAddSubgroup Lx Ly hLx hLy)
    (fun _ h ↦ h) α

/-- Canonical layout instantiated on the subgroup `2G` of coordinatewise-even translations. -/
noncomputable def canonicalTorusLayoutEvenShifts (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (α : {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α}) :
    {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly L α} :=
  canonicalTorusLayout Lx Ly hLx hLy L (evenTranslationAddSubgroup Lx Ly)
    (fun _ hτ ↦ evenTranslationAddSubgroup_le_parityPreserving Lx Ly hLx hLy hτ) α

theorem canonicalCosetLabeling_mem_orbit (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (β : AncillaCoset Lx Ly L → PauliType) :
    canonicalCosetLabeling Lx Ly hLx hLy L T hT β ∈
      cosetLabelingOrbit Lx Ly hLx hLy L T hT β :=
  Finset.min'_mem _ _

/-- Minimum ancilla coset on a nonempty even torus. -/
noncomputable def minAncillaCoset (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ)) : AncillaCoset Lx Ly L :=
  have := nonempty_ancillaCoset Lx Ly hLx hLy L
  (Finset.univ : Finset (AncillaCoset Lx Ly L)).min' Finset.univ_nonempty

private lemma orderedAncillaCosets_eq_cons_min (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ)) :
    ∃ cs : List (AncillaCoset Lx Ly L),
      orderedAncillaCosets Lx Ly L = minAncillaCoset Lx Ly hLx hLy L :: cs := by
  have := nonempty_ancillaCoset Lx Ly hLx hLy L
  cases hsort : orderedAncillaCosets Lx Ly L with
  | nil =>
    have hmem : minAncillaCoset Lx Ly hLx hLy L ∈ orderedAncillaCosets Lx Ly L :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ _)
    rw [hsort] at hmem; simp at hmem
  | cons c₀ cs =>
    refine ⟨cs, ?_⟩
    have hsorted : List.Pairwise (· ≤ ·) (c₀ :: cs) := by
      rw [← hsort]; exact Finset.pairwise_sort Finset.univ (· ≤ ·)
    have hmem : minAncillaCoset Lx Ly hLx hLy L ∈ c₀ :: cs := by
      rw [← hsort]; exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ _)
    have hc₀_le : c₀ ≤ minAncillaCoset Lx Ly hLx hLy L := by
      rcases List.mem_cons.mp hmem with rfl | htail <;>
        [exact le_rfl; exact (List.pairwise_cons.mp hsorted).1 _ htail]
    have hmin_le : minAncillaCoset Lx Ly hLx hLy L ≤ c₀ :=
      Finset.min'_le Finset.univ c₀ (Finset.mem_univ c₀)
    rw [le_antisymm hc₀_le hmin_le]

/-- On any nonempty even torus, `canonicalCosetLabeling` assigns `PauliType.X` to the minimum
ancilla coset. -/
theorem canonicalCosetLabeling_minAncillaCoset_eq_X (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (β : AncillaCoset Lx Ly L → PauliType) :
    canonicalCosetLabeling Lx Ly hLx hLy L T hT β (minAncillaCoset Lx Ly hLx hLy L) =
      PauliType.X := by
  let β_can := canonicalCosetLabeling Lx Ly hLx hLy L T hT β
  obtain ⟨τ, hτ, b, hb⟩ := mem_cosetLabelingOrbit_iff.mp
    (canonicalCosetLabeling_mem_orbit Lx Ly hLx hLy L T hT β)
  let β_flip : AncillaCoset Lx Ly L → PauliType := fun c ↦ (β_can c).swap
  have hflip_mem : β_flip ∈ cosetLabelingOrbit Lx Ly hLx hLy L T hT β := by
    rw [mem_cosetLabelingOrbit_iff]; refine ⟨τ, hτ, !b, ?_⟩; ext c
    have hc := congrFun hb c; dsimp only [β_flip, β_can] at hc ⊢
    rw [← hc]; dsimp only [actCosetLabeling]; cases b <;> simp
  have hle_ord : β_can ≤ β_flip := Finset.min'_le _ _ hflip_mem
  have hle : cosetLabelingRank Lx Ly L β_can ≤ cosetLabelingRank Lx Ly L β_flip :=
    (cosetLabeling_le_iff β_can β_flip).mp hle_ord
  obtain ⟨cs, hcs⟩ := orderedAncillaCosets_eq_cons_min Lx Ly hLx hLy L
  dsimp only [cosetLabelingRank] at hle
  rw [hcs, List.map_cons, List.map_cons, pauliListRank, pauliListRank] at hle
  by_contra hne
  have hZ : β_can (minAncillaCoset Lx Ly hLx hLy L) = PauliType.Z :=
    (PauliType.ne_X_iff_eq_Z _).mp hne
  have hX : β_flip (minAncillaCoset Lx Ly hLx hLy L) = PauliType.X := by simp [β_flip, hZ]
  rw [hZ, hX] at hle
  simp only [PauliType.toBit, one_mul, zero_mul, zero_add, List.length_map] at hle
  have hlt := pauliListRank_lt_two_pow (cs.map β_flip)
  rw [List.length_map] at hlt; omega

private lemma cosetLabelingOrbit_eq_of_mem {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {hLx : Even Lx} {hLy : Even Ly} {L : Submodule ℤ (ℤ × ℤ)}
    {T : AddSubgroup (TorusSite Lx Ly)} {hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val)}
    {β₁ β₂ : AncillaCoset Lx Ly L → PauliType}
    (hmem : β₁ ∈ cosetLabelingOrbit Lx Ly hLx hLy L T hT β₂) :
    cosetLabelingOrbit Lx Ly hLx hLy L T hT β₁ =
      cosetLabelingOrbit Lx Ly hLx hLy L T hT β₂ := by
  obtain ⟨τ₀, hτ₀, b₀, rfl⟩ := mem_cosetLabelingOrbit_iff.mp hmem
  ext γ; simp only [mem_cosetLabelingOrbit_iff]; constructor
  · rintro ⟨τ, hτ, b, rfl⟩
    refine ⟨τ + τ₀, T.add_mem hτ hτ₀, xor b b₀, ?_⟩
    exact (actCosetLabeling_comp Lx Ly hLx hLy L ⟨τ, hT τ hτ⟩ ⟨τ₀, hT τ₀ hτ₀⟩
      (hT _ (T.add_mem hτ hτ₀)) b b₀ β₂).symm
  · rintro ⟨τ, hτ, b, rfl⟩
    refine ⟨τ - τ₀, T.sub_mem hτ hτ₀, xor b b₀, ?_⟩
    rw [actCosetLabeling_comp Lx Ly hLx hLy L ⟨τ - τ₀, hT _ (T.sub_mem hτ hτ₀)⟩
      ⟨τ₀, hT τ₀ hτ₀⟩ (hT _ (T.add_mem (T.sub_mem hτ hτ₀) hτ₀)) (xor b b₀) b₀ β₂]
    have hsub : (⟨(τ - τ₀) + τ₀, hT _ (T.add_mem (T.sub_mem hτ hτ₀) hτ₀)⟩ :
        ParityPreservingShift Lx Ly) = ⟨τ, hT τ hτ⟩ := Subtype.ext (sub_add_cancel τ τ₀)
    have hbool : xor (xor b b₀) b₀ = b := by cases b <;> cases b₀ <;> rfl
    rw [hsub, hbool]

/-- Two coset labelings lie in the same `(T × Bool)`-orbit if and only if they have the same
canonical representative `canonicalCosetLabeling`. -/
theorem mem_cosetLabelingOrbit_iff_canonicalCosetLabeling_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (L : Submodule ℤ (ℤ × ℤ))
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (β₁ β₂ : AncillaCoset Lx Ly L → PauliType) :
    β₁ ∈ cosetLabelingOrbit Lx Ly hLx hLy L T hT β₂ ↔
      canonicalCosetLabeling Lx Ly hLx hLy L T hT β₁ =
        canonicalCosetLabeling Lx Ly hLx hLy L T hT β₂ := by
  constructor
  · intro hmem; simp only [canonicalCosetLabeling, cosetLabelingOrbit_eq_of_mem hmem]
  · intro heq
    have hm1 := canonicalCosetLabeling_mem_orbit Lx Ly hLx hLy L T hT β₁
    have hm2 := canonicalCosetLabeling_mem_orbit Lx Ly hLx hLy L T hT β₂
    rw [heq] at hm1
    have horb := (cosetLabelingOrbit_eq_of_mem hm1).symm.trans (cosetLabelingOrbit_eq_of_mem hm2)
    rw [← horb]; exact self_mem_cosetLabelingOrbit Lx Ly hLx hLy L T hT β₁

private lemma directionalCSSCode_congr_layout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord)
    {α₁ α₂ : TorusLayout Lx Ly} (h : α₁ = α₂)
    (hcomm₁ : IsCommutingTorusLayout Lx Ly hLx hLy W α₁)
    (hcomm₂ : IsCommutingTorusLayout Lx Ly hLx hLy W α₂) :
    (directionalCSSCode Lx Ly hLx hLy W α₁ hcomm₁).logicalDim =
      (directionalCSSCode Lx Ly hLx hLy W α₂ hcomm₂).logicalDim ∧
      (directionalCSSCode Lx Ly hLx hLy W α₁ hcomm₁).minDistance =
        (directionalCSSCode Lx Ly hLx hLy W α₂ hcomm₂).minDistance := by
  subst h; exact ⟨rfl, rfl⟩

/-- For any coset-constant layout `α` of `oddDiffLattice W`, its canonical representative
`canonicalTorusLayout` is coset-constant and CSS-commuting, and its `directionalCSSCode` preserves
`logicalDim` and `minDistance`. -/
theorem canonicalTorusLayout_commutes_and_invariants_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord)
    (T : AddSubgroup (TorusSite Lx Ly)) (hT : ∀ τ ∈ T, Even (τ.1.val + τ.2.val))
    (α : {α : TorusLayout Lx Ly // IsCosetConstantTorusLayout Lx Ly (oddDiffLattice W) α}) :
    let α_can := canonicalTorusLayout Lx Ly hLx hLy (oddDiffLattice W) T hT α
    let hcomm := isCommutingTorusLayout_of_cosetConstant Lx Ly hLx hLy W α.1 α.2
    let hcomm_can := isCommutingTorusLayout_of_cosetConstant Lx Ly hLx hLy W α_can.1 α_can.2
    (directionalCSSCode Lx Ly hLx hLy W α_can.1 hcomm_can).logicalDim =
      (directionalCSSCode Lx Ly hLx hLy W α.1 hcomm).logicalDim ∧
      (directionalCSSCode Lx Ly hLx hLy W α_can.1 hcomm_can).minDistance =
        (directionalCSSCode Lx Ly hLx hLy W α.1 hcomm).minDistance := by
  intro α_can hcomm hcomm_can
  obtain ⟨τ, hτ, b, hb⟩ := mem_cosetLabelingOrbit_iff.mp
    (canonicalCosetLabeling_mem_orbit Lx Ly hLx hLy (oddDiffLattice W) T hT
      (cosetConstantTorusLayoutEquiv Lx Ly (oddDiffLattice W) α))
  let σ : ParityPreservingShift Lx Ly := ⟨τ, hT τ hτ⟩
  have hcan_eq : α_can.1 =
      if b then swapTorusLayout (α.1 ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy σ)
      else α.1 ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy σ := by
    ext a
    change canonicalCosetLabeling Lx Ly hLx hLy (oddDiffLattice W) T hT
      (cosetConstantTorusLayoutEquiv Lx Ly (oddDiffLattice W) α)
      (mkAncillaCoset Lx Ly (oddDiffLattice W) a) = _
    rw [← hb]; cases b <;> rfl
  have hcomm_shift : IsCommutingTorusLayout Lx Ly hLx hLy W
      (α.1 ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy σ) :=
    (isCommutingTorusLayout_comp_shift_iff Lx Ly hLx hLy W α.1 σ).mpr hcomm
  obtain ⟨hdim_tr, _, _, hdist_tr⟩ :=
    translationLayout_invariants_eq Lx Ly hLx hLy W α.1 σ hcomm
  cases b
  · have hα : α_can.1 = α.1 ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy σ := by simpa using hcan_eq
    obtain ⟨hd, hm⟩ := directionalCSSCode_congr_layout Lx Ly hLx hLy W hα hcomm_can hcomm_shift
    exact ⟨hd.trans hdim_tr, hm.trans hdist_tr⟩
  · have hα : α_can.1 = swapTorusLayout (α.1 ∘ shiftAncillaByParityEquiv Lx Ly hLx hLy σ) := by
      simpa using hcan_eq
    obtain ⟨hd, hm⟩ := directionalCSSCode_congr_layout Lx Ly hLx hLy W hα hcomm_can
      (isCommutingTorusLayout_swapTorusLayout hLx hLy hcomm_shift)
    exact ⟨hd.trans ((logicalDim_directionalCSSCode_swapTorusLayout Lx Ly hLx hLy W _
        hcomm_shift).trans hdim_tr),
      hm.trans ((minDistance_directionalCSSCode_swapTorusLayout Lx Ly hLx hLy W _
        hcomm_shift).trans hdist_tr)⟩

end Papers.arxiv_2602_19057
