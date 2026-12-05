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

public import PaperLib.Order.UpperLower.Functoriality
public import PaperLib.Order.UpperLower.NoetherianPoset
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Posets, Cuts, and the Five-Sequence of Adjoints for Simplicial Complexes

Formalization of Sections 1–3 of Gunnar Fløystad, *"The five-sequence of adjoints for
combinatorial simplicial complexes"* (`arXiv:2603.06355`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Galois correspondences, cuts, set-level triple, and Kan extensions (Section 1)**:
   - Unique maximal and minimal elements in fiber inequalities (`galois_maximal_le`,
     `galois_existsUnique_maximal_le`, `galois_isGreatest_le`, `galois_minimal_ge`,
     `galois_existsUnique_minimal_ge`, `galois_isLeast_ge`).
   - Order isomorphism `lowerSetOrderIsoOrderHomFinTwo` between `LowerSet P` and `Pᵒᵈ →o Fin 2`,
     complementary cut pairs `cutPair`, fiber interval characterization `adj_fiber_iff` and
     `lowerSet_comap_eq_iff`, the set-level adjoint triple `setBang ⊣ setStar ⊣ setCore` with
     `Order.DiscreteAntichain` bridge `lowerSetDiscreteOrderIso`, and Kan extension adjunctions
     `kanExtension_adjunctions`.
2. **Simplicial complexes and the five-sequence of adjoints (Section 2)**:
   - Boolean power-set identification `setOrderIsoFunFinTwo`, double-dual complex identification
     `simplicialComplexOrderIsoOrderHomFinTwo`, face/non-face/complement terminology (`IsFace`,
     `IsFaceComplement`, `IsNonFace`, `IsNonFaceComplement`, `faceDim`).
   - General Galois-lifting uniqueness theorems (`comap_eq_existsMap_of_gc`,
     `forallMap_eq_comap_of_gc`), the four double-functor equalities for any monotone map
     (`posetBangStar_eq_posetStarBang`, `posetIBangStar_eq_posetStarIBang`,
     `posetStarStar_eq_posetIBangBang`, `posetStarStar_eq_posetBangIBang`), and the five-sequence
     of functors `scBangBang ⊣ scStarBang ⊣ scStarStar ⊣ scStarIBang ⊣ scIBangIBang` on
     simplicial complexes with full `id` and `comp` functoriality.
3. **Explicit descriptions on simplicial complexes and Erratum #1 (Section 3)**:
   - Combinatorial equivalences (`forall_image_eq_notMem_iff`, `forall_setCore_eq_mem_iff`,
     `image_mem_iff_exists_subset_preimage`, `setCore_notMem_iff_exists_preimage_subset`),
     explicit membership and extremality descriptions for `scStarBang`, `scStarIBang`,
     `scBangBang`, `scStarStar`, and `scIBangIBang`, together with the sharp correction and
     counterexample for the `f`-core face characterization of `scStarStar`.

## Main declarations

- Section 1.1: `galois_isGreatest_le`, `galois_maximal_le`, `galois_existsUnique_maximal_le`,
  `galois_isLeast_ge`, `galois_minimal_ge`, `galois_existsUnique_minimal_ge`
- Section 1.2: `lowerSetOrderIsoOrderHomFinTwo`, `cutPair`, `cutPair_mem_iff`, `adj_fiber_iff`,
  `lowerSet_comap_eq_iff`, `setBang`, `setStar`, `setCore`, `gc_setBang_setStar`,
  `gc_setStar_setCore`, `setCore_isGreatest`, `setCore_preimage`,
  `setCore_preimage_eq_of_surjective`, `setCore_eq_of_injective`, `discreteAntichainMap`,
  `lowerSetDiscreteOrderIso`
- Section 1.3: `kanExtension_adjunctions`
- Section 2.1: `setOrderIsoFunFinTwo`, `simplicialComplexOrderIsoOrderHomFinTwo`, `IsFace`,
  `IsFaceComplement`, `IsNonFace`, `IsNonFaceComplement`, `faceDim`
- Section 2.2: `comap_eq_existsMap_of_gc`, `forallMap_eq_comap_of_gc`,
  `posetBangStar_eq_posetStarBang`, `posetIBangStar_eq_posetStarIBang`,
  `posetStarStar_eq_posetIBangBang`, `posetStarStar_eq_posetBangIBang`, `scBangBang`, `scStarBang`,
  `scStarStar`, `scStarIBang`, `scIBangIBang`, `scBangStar`, `scIBangStar`, `scIBangBang'`,
  `scBangIBang`, `gc_scBangBang_scStarBang`, `gc_scStarBang_scStarStar`,
  `gc_scStarStar_scStarIBang`, `gc_scStarIBang_scIBangIBang`
- Section 3: `forall_image_eq_notMem_iff`, `forall_setCore_eq_mem_iff`,
  `image_mem_iff_exists_subset_preimage`, `setCore_notMem_iff_exists_preimage_subset`,
  `mem_scStarBang_iff`, `scStarBang_isGreatest`, `scStarBang_isLeast`, `mem_scStarIBang_iff`,
  `scStarIBang_isGreatest`, `scStarIBang_isLeast`, `mem_scBangBang_iff`,
  `mem_scBangBang_iff_eq`, `scBangBang_eq_lowerClosure`, `scBangBang_isLeast`,
  `mem_scStarStar_iff`, `scStarStar_isGreatest`, `scStarStar_isLeast`,
  `scStarStar_eq_lowerClosure_image_setCore`, `coe_scStarStar_eq_image_setCore_of_surjective`,
  `erratum1_scStarStar_not_image_setCore`, `mem_scIBangIBang_iff`, `scIBangIBang_isGreatest`

## Source correspondence

- `AdjSC.tex` (`arXiv:2603.06355`):
  - `\label{sec:poset}`:
    - `\label{subsec:adj-maxmin}`, `\label{lem:poset-maxmin}`: `galois_isGreatest_le`,
      `galois_maximal_le`, `galois_existsUnique_maximal_le`, `galois_isLeast_ge`,
      `galois_minimal_ge`, `galois_existsUnique_minimal_ge`
    - `\label{subsec:ds-adj}`: `lowerSetOrderIsoOrderHomFinTwo`, `cutPair`, `cutPair_mem_iff`,
      `setBang`, `setStar`, `setCore`, `gc_setBang_setStar`, `gc_setStar_setCore`,
      `setCore_isGreatest`, `lowerSetDiscreteOrderIso`
    - `\label{lem:adj-fiber}`: `adj_fiber_iff`, `lowerSet_comap_eq_iff`
    - `\label{pro:adj-existence}`: `kanExtension_adjunctions`
  - `\label{sec:sicx}`:
    - `\label{subsec:adj-term}`: `setOrderIsoFunFinTwo`,
      `simplicialComplexOrderIsoOrderHomFinTwo`, `IsFace`, `IsFaceComplement`, `IsNonFace`,
      `IsNonFaceComplement`, `faceDim`
    - Five-sequence proposition and set-map corollary (Section 2.2):
      `comap_eq_existsMap_of_gc`, `forallMap_eq_comap_of_gc`, `posetBangStar_eq_posetStarBang`,
      `posetIBangStar_eq_posetStarIBang`, `posetStarStar_eq_posetIBangBang`,
      `posetStarStar_eq_posetBangIBang`, `scBangBang`, `scStarBang`, `scStarStar`, `scStarIBang`,
      `scIBangIBang`, `gc_scBangBang_scStarBang`, `gc_scStarBang_scStarStar`,
      `gc_scStarStar_scStarIBang`, `gc_scStarIBang_scIBangIBang`
  - `\label{sec:AB}`:
    - `\label{lem:AB-X}`: `forall_image_eq_notMem_iff`, `forall_setCore_eq_mem_iff`
    - `\label{lem:AB-Y}`: `image_mem_iff_exists_subset_preimage`,
      `setCore_notMem_iff_exists_preimage_subset`
    - `\label{thm:AB-fp*}`: `mem_scStarBang_iff`, `scStarBang_isGreatest`, `scStarBang_isLeast`,
      `mem_scStarIBang_iff`, `scStarIBang_isGreatest`, `scStarIBang_isLeast`
    - `\label{thm:AB-fpp}`: `mem_scBangBang_iff`, `mem_scBangBang_iff_eq`,
      `scBangBang_eq_lowerClosure`, `scBangBang_isLeast`, `mem_scStarStar_iff`,
      `scStarStar_isGreatest`, `scStarStar_isLeast`,
      `scStarStar_eq_lowerClosure_image_setCore`,
      `coe_scStarStar_eq_image_setCore_of_surjective`,
      `erratum1_scStarStar_not_image_setCore`, `mem_scIBangIBang_iff`, `scIBangIBang_isGreatest`

## Formalization Notes

- In Theorem `\label{thm:AB-fpp}` (part b) of `AdjSC.tex`, it is
  claimed that for any function $f : A \to B$ and simplicial complex $X$ on $A$, the faces of
  $f^{**}(X)$ are alternatively the sets $\mathrm{core}_f(D)$ for faces $D \in X$. While
  $\mathrm{core}_f(D) \in f^{**}(X)$ holds for every $D \in X$, the converse fails whenever $f$ is
  not surjective: every $\mathrm{core}_f(D)$ contains $B \setminus f(A) \neq \emptyset$, so
  $\emptyset$ belongs to $f^{**}(X)$ (for every nonempty $X$) yet is not of the form
  $\mathrm{core}_f(D)$. Unconditionally, $f^{**}(X)$ is the lower closure generated by
  $\{\mathrm{core}_f(D) \mid D \in X\}$ (`scStarStar_eq_lowerClosure_image_setCore`), direct
  set-image equality holds when $f$ is surjective
  (`coe_scStarStar_eq_image_setCore_of_surjective`), and `erratum1_scStarStar_not_image_setCore`
  witnesses the failure on $f = \mathrm{Fin.castSucc} : \mathrm{Fin}\; 1 \to \mathrm{Fin}\; 2$ and
  $X = \top$.
-/

@[expose] public section

namespace Papers.arxiv_2603_06355

/-! ### Section 1.1: Galois correspondences and maximal / minimal elements -/

section GaloisMaxMin

variable {P Q : Type*}

section Preorder

variable [Preorder P] [Preorder Q] {F : P → Q} {G : Q → P}

/-- For a Galois connection `F ⊣ G`, `G q₀` is the greatest element of `{p | F p ≤ q₀}`. -/
theorem galois_isGreatest_le (hgc : GaloisConnection F G) (q₀ : Q) :
    IsGreatest {p : P | F p ≤ q₀} (G q₀) :=
  ⟨hgc.l_u_le q₀, fun _ hp ↦ (hgc _ _).mp hp⟩

/-- For a Galois connection `F ⊣ G`, `G q₀` is a maximal element of `{p | F p ≤ q₀}`. -/
theorem galois_maximal_le (hgc : GaloisConnection F G) (q₀ : Q) :
    Maximal (fun p ↦ F p ≤ q₀) (G q₀) :=
  (galois_isGreatest_le hgc q₀).maximal

/-- For a Galois connection `F ⊣ G`, `F p₀` is the least element of `{q | p₀ ≤ G q}`. -/
theorem galois_isLeast_ge (hgc : GaloisConnection F G) (p₀ : P) :
    IsLeast {q : Q | p₀ ≤ G q} (F p₀) :=
  ⟨hgc.le_u_l p₀, fun _ hq ↦ (hgc _ _).mpr hq⟩

/-- For a Galois connection `F ⊣ G`, `F p₀` is a minimal element of `{q | p₀ ≤ G q}`. -/
theorem galois_minimal_ge (hgc : GaloisConnection F G) (p₀ : P) :
    Minimal (fun q ↦ p₀ ≤ G q) (F p₀) :=
  (galois_isLeast_ge hgc p₀).minimal

end Preorder

/-- On a partial order domain `P`, `G q₀` is the unique maximal element satisfying `F p ≤ q₀`. -/
theorem galois_existsUnique_maximal_le [PartialOrder P] [Preorder Q] {F : P → Q} {G : Q → P}
    (hgc : GaloisConnection F G) (q₀ : Q) :
    ∃! p : P, Maximal (fun x ↦ F x ≤ q₀) p :=
  ⟨G q₀, galois_maximal_le hgc q₀, fun _ hp ↦
    le_antisymm ((hgc _ _).mp hp.prop) (hp.le_of_ge (hgc.l_u_le q₀) ((hgc _ _).mp hp.prop))⟩

/-- On a partial order codomain `Q`, `F p₀` is the unique minimal element satisfying `p₀ ≤ G q`. -/
theorem galois_existsUnique_minimal_ge [Preorder P] [PartialOrder Q] {F : P → Q} {G : Q → P}
    (hgc : GaloisConnection F G) (p₀ : P) :
    ∃! q : Q, Minimal (fun y ↦ p₀ ≤ G y) q :=
  ⟨F p₀, galois_minimal_ge hgc p₀, fun _ hq ↦
    le_antisymm (hq.le_of_le (hgc.le_u_l p₀) ((hgc _ _).mpr hq.prop)) ((hgc _ _).mpr hq.prop)⟩

end GaloisMaxMin

/-! ### Section 1.2: Lattice of cuts, fibers, set-level adjoint triple, and `f`-core -/

section CutsAndFibers

/-- Identification of down-sets `LowerSet P` with monotone maps `Pᵒᵈ →o Fin 2`, sending a down-set
`D` to its `{0, 1}`-valued indicator function (`1` on `D`, `0` off `D`). -/
noncomputable def lowerSetOrderIsoOrderHomFinTwo (P : Type*) [Preorder P] :
    LowerSet P ≃o (Pᵒᵈ →o Fin 2) where
  toFun D :=
    { toFun := fun p ↦ @ite _ (OrderDual.ofDual p ∈ D) (Classical.propDecidable _) 1 0
      monotone' := fun p q hpq ↦ by
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact False.elim (h₂ (D.lower hpq h₁))
        · exact Fin.zero_le _
        · exact le_rfl }
  invFun φ := ⟨{p : P | φ (OrderDual.toDual p) = 1}, fun p q hpq hq ↦ by
    have hle : (1 : Fin 2) ≤ φ (OrderDual.toDual q) :=
      hq ▸ φ.monotone (OrderDual.toDual_le_toDual.mpr hpq)
    have hlt := (φ (OrderDual.toDual q)).isLt
    have hle' : 1 ≤ (φ (OrderDual.toDual q)).val := hle
    exact Fin.ext (by change (φ (OrderDual.toDual q)).val = 1; omega)⟩
  left_inv D := by
    ext p
    classical
    change (@ite _ (p ∈ D) (Classical.propDecidable _) (1 : Fin 2) 0) = 1 ↔ p ∈ D
    split_ifs with h <;> simp [h]
  right_inv φ := by
    apply OrderHom.ext
    funext p
    classical
    change (@ite _ (φ p = 1) (Classical.propDecidable _) (1 : Fin 2) 0) = φ p
    split_ifs with h
    · exact h.symm
    · have hlt := (φ p).isLt
      have hne : (φ p).val ≠ 1 := fun h1 ↦ h (Fin.ext h1)
      exact Fin.ext (by change (0 : ℕ) = (φ p).val; omega)
  map_rel_iff' {D₁ D₂} := by
    rw [OrderHom.le_def, ← LowerSet.coe_subset_coe, Set.subset_def]
    classical
    constructor
    · intro h p hp
      have hp' := h (OrderDual.toDual p)
      change (@ite _ (p ∈ D₁) (Classical.propDecidable _) (1 : Fin 2) 0) ≤
        (@ite _ (p ∈ D₂) (Classical.propDecidable _) (1 : Fin 2) 0) at hp'
      split_ifs at hp' with h1 h2 h2
      · exact h2
      · exact absurd hp' (by decide)
      · exact absurd hp h1
      · exact absurd hp h1
    · intro h p
      change (@ite _ (OrderDual.ofDual p ∈ D₁) (Classical.propDecidable _) (1 : Fin 2) 0) ≤
        (@ite _ (OrderDual.ofDual p ∈ D₂) (Classical.propDecidable _) (1 : Fin 2) 0)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 (h _ h1))
      · exact Fin.zero_le _
      · exact le_rfl

/-- Explicit defining formula for `lowerSetOrderIsoOrderHomFinTwo`. -/
theorem lowerSetOrderIsoOrderHomFinTwo_def (P : Type*) [Preorder P] (D : LowerSet P) (p : Pᵒᵈ) :
    lowerSetOrderIsoOrderHomFinTwo P D p =
      @ite _ (OrderDual.ofDual p ∈ D) (Classical.propDecidable _) 1 0 := rfl

/-- Evaluation of `lowerSetOrderIsoOrderHomFinTwo P D` using any decidable membership instance. -/
@[simp, grind =] theorem lowerSetOrderIsoOrderHomFinTwo_apply {P : Type*} [Preorder P]
    (D : LowerSet P) (p : Pᵒᵈ) [Decidable (OrderDual.ofDual p ∈ D)] :
    lowerSetOrderIsoOrderHomFinTwo P D p = if OrderDual.ofDual p ∈ D then 1 else 0 := by
  change @ite _ (OrderDual.ofDual p ∈ D) (Classical.propDecidable _) (1 : Fin 2) 0 = _
  split_ifs <;> rfl

/-- Value of `lowerSetOrderIsoOrderHomFinTwo P D` on members of `D`. -/
theorem lowerSetOrderIsoOrderHomFinTwo_apply_of_mem {P : Type*} [Preorder P] {D : LowerSet P}
    {p : Pᵒᵈ} (hp : OrderDual.ofDual p ∈ D) :
    lowerSetOrderIsoOrderHomFinTwo P D p = 1 := by
  classical simp [hp]

/-- Value of `lowerSetOrderIsoOrderHomFinTwo P D` outside `D`. -/
theorem lowerSetOrderIsoOrderHomFinTwo_apply_of_notMem {P : Type*} [Preorder P] {D : LowerSet P}
    {p : Pᵒᵈ} (hp : OrderDual.ofDual p ∉ D) :
    lowerSetOrderIsoOrderHomFinTwo P D p = 0 := by
  classical simp [hp]

/-- `lowerSetOrderIsoOrderHomFinTwo P D p = 1` holds iff `OrderDual.ofDual p ∈ D`. -/
theorem lowerSetOrderIsoOrderHomFinTwo_apply_eq_one_iff {P : Type*} [Preorder P]
    {D : LowerSet P} {p : Pᵒᵈ} :
    lowerSetOrderIsoOrderHomFinTwo P D p = 1 ↔ OrderDual.ofDual p ∈ D := by
  classical
  rw [lowerSetOrderIsoOrderHomFinTwo_apply]
  split_ifs with h <;> simp [h]

/-- `lowerSetOrderIsoOrderHomFinTwo P D p = 0` holds iff `OrderDual.ofDual p ∉ D`. -/
theorem lowerSetOrderIsoOrderHomFinTwo_apply_eq_zero_iff {P : Type*} [Preorder P]
    {D : LowerSet P} {p : Pᵒᵈ} :
    lowerSetOrderIsoOrderHomFinTwo P D p = 0 ↔ OrderDual.ofDual p ∉ D := by
  classical
  rw [lowerSetOrderIsoOrderHomFinTwo_apply]
  split_ifs with h <;> simp [h]

/-- Underlying carrier set of `(lowerSetOrderIsoOrderHomFinTwo P).symm φ`. -/
theorem lowerSetOrderIsoOrderHomFinTwo_symm_apply {P : Type*} [Preorder P] (φ : Pᵒᵈ →o Fin 2) :
    ((lowerSetOrderIsoOrderHomFinTwo P).symm φ : Set P) =
      {p : P | φ (OrderDual.toDual p) = 1} := rfl

/-- Membership criterion for `(lowerSetOrderIsoOrderHomFinTwo P).symm φ`. -/
@[simp, grind =] theorem mem_lowerSetOrderIsoOrderHomFinTwo_symm_iff {P : Type*} [Preorder P]
    (φ : Pᵒᵈ →o Fin 2) (p : P) :
    p ∈ (lowerSetOrderIsoOrderHomFinTwo P).symm φ ↔ φ (OrderDual.toDual p) = 1 := Iff.rfl

section CutPairs

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Complementary cut pair `(D, Dᶜ)` associated to a down-set `D : LowerSet P`. -/
def cutPair (D : LowerSet P) : LowerSet P × UpperSet P :=
  (D, D.compl)

/-- Definitional formula for `cutPair`. -/
theorem cutPair_def (D : LowerSet P) : cutPair D = (D, D.compl) := rfl

/-- First projection of `cutPair D` is `D`. -/
@[simp, grind =] theorem cutPair_fst (D : LowerSet P) : (cutPair D).1 = D := rfl

/-- Second projection of `cutPair D` is `D.compl`. -/
@[simp, grind =] theorem cutPair_snd (D : LowerSet P) : (cutPair D).2 = D.compl := rfl

/-- `cutPair` is injective on `LowerSet P`. -/
theorem cutPair_injective : Function.Injective (cutPair (P := P)) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- Characterization of pairs `(D, U)` that are complementary cuts in `LowerSet P × UpperSet P`. -/
theorem cutPair_mem_iff {D : LowerSet P} {U : UpperSet P} :
    (D, U) ∈ Set.range (cutPair (P := P)) ↔ ∀ p : P, p ∈ U ↔ p ∉ D := by
  constructor
  · rintro ⟨D', hD'⟩ p
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hD'
    exact LowerSet.mem_compl_iff
  · intro h
    refine ⟨D, Prod.ext rfl ?_⟩
    ext p
    exact (h p).symm

/-- A pair `(D, U)` is a cut iff `U = D.compl`. -/
theorem cutPair_range_iff_compl {D : LowerSet P} {U : UpperSet P} :
    (D, U) ∈ Set.range (cutPair (P := P)) ↔ U = D.compl := by
  rw [cutPair_mem_iff, UpperSet.ext_iff, Set.ext_iff]
  simp only [SetLike.mem_coe, LowerSet.mem_compl_iff]

/-- A pair `(D, U)` is a cut iff `D` and `U` partition `P`. -/
theorem cutPair_range_iff_disjoint_union {D : LowerSet P} {U : UpperSet P} :
    (D, U) ∈ Set.range (cutPair (P := P)) ↔
      Disjoint (D : Set P) (U : Set P) ∧ (D : Set P) ∪ (U : Set P) = Set.univ := by
  rw [cutPair_mem_iff, Set.disjoint_left, Set.eq_univ_iff_forall]
  constructor
  · intro h
    refine ⟨fun p hpD hpU ↦ (h p).mp hpU hpD, fun p ↦ ?_⟩
    by_cases hp : p ∈ D
    · exact Or.inl hp
    · exact Or.inr ((h p).mpr hp)
  · rintro ⟨hdisj, huniv⟩ p
    refine ⟨fun hpU hpD ↦ hdisj hpD hpU, fun hpD ↦ ?_⟩
    rcases huniv p with hp | hp
    · exact False.elim (hpD hp)
    · exact hp

/-- Pullback `f^*` acts componentwise on cuts `(D, U)`. -/
theorem cutPair_comap (f : P →o Q) (D : LowerSet Q) :
    cutPair (LowerSet.comap f D) = (LowerSet.comap f D, UpperSet.comap f D.compl) := rfl

/-- Left Kan pushforward `f^!` acts on cuts as `(f_! D, f_∀ D.compl)`. -/
theorem cutPair_existsMap (f : P →o Q) (D : LowerSet P) :
    cutPair (LowerSet.existsMap f D) =
      (LowerSet.existsMap f D, UpperSet.forallMap f D.compl) := by
  rw [cutPair_def, LowerSet.compl_existsMap]

/-- Right Kan pushforward `f^¡` acts on cuts as `(f_* D, f_∃ D.compl)`. -/
theorem cutPair_forallMap (f : P →o Q) (D : LowerSet P) :
    cutPair (LowerSet.forallMap f D) =
      (LowerSet.forallMap f D, UpperSet.existsMap f D.compl) := by
  rw [cutPair_def, LowerSet.compl_forallMap]

end CutPairs

/-- Fiber characterization for an adjoint triple `fl ⊣ fm ⊣ fr`: `fm q = p` holds if and only
if `fl p ≤ q` and `q ≤ fr p`. -/
theorem adj_fiber_iff {P Q : Type*} [PartialOrder P] [Preorder Q]
    {fl fr : P → Q} {fm : Q → P} (h1 : GaloisConnection fl fm) (h2 : GaloisConnection fm fr)
    {p : P} {q : Q} :
    fm q = p ↔ fl p ≤ q ∧ q ≤ fr p := by
  constructor
  · rintro rfl
    exact ⟨h1.l_u_le q, h2.le_u_l q⟩
  · rintro ⟨hfl, hfr⟩
    exact le_antisymm ((h2 q p).mpr hfr) ((h1 p q).mp hfl)

/-- Specialization of the adjoint-triple fiber characterization to `LowerSet.comap f`. -/
theorem lowerSet_comap_eq_iff {P Q : Type*} [Preorder P] [Preorder Q] (f : P →o Q)
    (p : LowerSet P) (q : LowerSet Q) :
    LowerSet.comap f q = p ↔ LowerSet.existsMap f p ≤ q ∧ q ≤ LowerSet.forallMap f p :=
  adj_fiber_iff (LowerSet.gc_existsMap_comap f) (LowerSet.gc_comap_forallMap f)

section SetTriple

variable {A B C : Type*}

/-- Direct-image monotone map `f^! : Set A →o Set B` sending `D ↦ f '' D`. -/
def setBang (f : A → B) : Set A →o Set B where
  toFun D := f '' D
  monotone' _ _ h := Set.image_mono h
/-- Explicit formula for `setBang`. -/
theorem setBang_def (f : A → B) (D : Set A) : setBang f D = f '' D := rfl
/-- Evaluation of `setBang f` at `D : Set A`. -/
@[simp, grind =] theorem setBang_apply (f : A → B) (D : Set A) : setBang f D = f '' D := rfl
/-- Membership criterion for `setBang f D`. -/
theorem mem_setBang_iff (f : A → B) (D : Set A) (b : B) :
    b ∈ setBang f D ↔ ∃ a ∈ D, f a = b := Iff.rfl

/-- Preimage monotone map `f^* : Set B →o Set A` sending `C ↦ f ⁻¹' C`. -/
def setStar (f : A → B) : Set B →o Set A where
  toFun C := f ⁻¹' C
  monotone' _ _ h := Set.preimage_mono h
/-- Explicit formula for `setStar`. -/
theorem setStar_def (f : A → B) (C : Set B) : setStar f C = f ⁻¹' C := rfl
/-- Evaluation of `setStar f` at `C : Set B`. -/
@[simp, grind =] theorem setStar_apply (f : A → B) (C : Set B) : setStar f C = f ⁻¹' C := rfl
/-- Membership criterion for `setStar f C`. -/
theorem mem_setStar_iff (f : A → B) (C : Set B) (a : A) : a ∈ setStar f C ↔ f a ∈ C := Iff.rfl

/-- The `f`-core monotone map `f^¡ : Set A →o Set B` sending `D` to `{b | ∀ a, f a = b → a ∈ D}`
(all `b` whose full fiber `f ⁻¹' {b}` lies in `D`). -/
def setCore (f : A → B) : Set A →o Set B where
  toFun D := {b : B | ∀ a : A, f a = b → a ∈ D}
  monotone' _ _ h _ hb a ha := h (hb a ha)
/-- Explicit formula for `setCore`. -/
theorem setCore_def (f : A → B) (D : Set A) :
    setCore f D = {b : B | ∀ a : A, f a = b → a ∈ D} := rfl
/-- Evaluation of `setCore f` at `D : Set A`. -/
@[simp, grind =] theorem setCore_apply (f : A → B) (D : Set A) :
    setCore f D = {b : B | ∀ a : A, f a = b → a ∈ D} := rfl
/-- Pointwise membership criterion for `setCore f D`. -/
theorem mem_setCore_iff (f : A → B) (D : Set A) (b : B) :
    b ∈ setCore f D ↔ ∀ a : A, f a = b → a ∈ D := Iff.rfl
/-- Fiber-inclusion characterization of membership in `setCore f D`. -/
theorem mem_setCore_iff_preimage (f : A → B) (D : Set A) (b : B) :
    b ∈ setCore f D ↔ f ⁻¹' {b} ⊆ D := by
  simp only [mem_setCore_iff, Set.subset_def, Set.mem_preimage, Set.mem_singleton_iff]

/-- Complement characterization `setCore f D = (f '' Dᶜ)ᶜ`. -/
theorem setCore_eq_compl_image_compl (f : A → B) (D : Set A) :
    setCore f D = (f '' Dᶜ)ᶜ := by
  ext b
  simp only [mem_setCore_iff, Set.mem_compl_iff, Set.mem_image]
  constructor
  · rintro hb ⟨a, haD, rfl⟩
    exact haD (hb a rfl)
  · intro hb a rfl
    by_contra ha
    exact hb ⟨a, ha, rfl⟩

/-- Complement duality `(setBang f D)ᶜ = setCore f Dᶜ`. -/
theorem compl_setBang (f : A → B) (D : Set A) : (setBang f D)ᶜ = setCore f Dᶜ := by
  rw [setBang_apply, setCore_eq_compl_image_compl, compl_compl]
/-- Complement duality `(setCore f D)ᶜ = setBang f Dᶜ`. -/
theorem compl_setCore (f : A → B) (D : Set A) : (setCore f D)ᶜ = setBang f Dᶜ := by
  rw [setCore_eq_compl_image_compl, compl_compl, setBang_apply]
/-- Complement preservation `(setStar f C)ᶜ = setStar f Cᶜ`. -/
theorem compl_setStar (f : A → B) (C : Set B) : (setStar f C)ᶜ = setStar f Cᶜ := rfl

/-- `setBang` on `id` is the identity order homomorphism on `Set A`. -/
@[simp, grind =] theorem setBang_id : setBang (id : A → A) = OrderHom.id := by
  ext D b; simp
/-- `setBang` is covariant under function composition. -/
theorem setBang_comp (g : B → C) (f : A → B) :
    setBang (g ∘ f) = (setBang g).comp (setBang f) := by
  ext D c; simp [Set.image_image]
/-- Pointwise covariant composition for `setBang`. -/
theorem setBang_comp_apply (g : B → C) (f : A → B) (D : Set A) :
    setBang (g ∘ f) D = setBang g (setBang f D) := by
  simp [Set.image_image]

/-- `setStar` on `id` is the identity order homomorphism on `Set A`. -/
@[simp, grind =] theorem setStar_id : setStar (id : A → A) = OrderHom.id := rfl
/-- `setStar` is contravariant under function composition. -/
theorem setStar_comp (g : B → C) (f : A → B) :
    setStar (g ∘ f) = (setStar f).comp (setStar g) := rfl
/-- Pointwise contravariant composition for `setStar`. -/
theorem setStar_comp_apply (g : B → C) (f : A → B) (S : Set C) :
    setStar (g ∘ f) S = setStar f (setStar g S) := rfl

/-- `setCore` on `id` is the identity order homomorphism on `Set A`. -/
@[simp, grind =] theorem setCore_id : setCore (id : A → A) = OrderHom.id := by
  ext D b
  simp only [setCore_apply, id_eq, Set.mem_ofPred_eq, OrderHom.id_coe]
  exact ⟨fun h ↦ h b rfl, fun hb _ h ↦ h ▸ hb⟩
/-- `setCore` is covariant under function composition. -/
theorem setCore_comp (g : B → C) (f : A → B) :
    setCore (g ∘ f) = (setCore g).comp (setCore f) := by
  ext D c
  simp only [setCore_apply, Function.comp_apply, OrderHom.comp_coe, Set.mem_ofPred_eq]
  exact ⟨fun h b hgb a hfa ↦ h a (hfa ▸ hgb), fun h a hgf ↦ h (f a) hgf a rfl⟩
/-- Pointwise covariant composition for `setCore`. -/
theorem setCore_comp_apply (g : B → C) (f : A → B) (D : Set A) :
    setCore (g ∘ f) D = setCore g (setCore f D) :=
  congrArg (fun φ ↦ φ D) (setCore_comp g f)

/-- Every point outside `Set.range f` belongs vacuously to `setCore f D`. -/
theorem compl_range_subset_setCore (f : A → B) (D : Set A) :
    (Set.range f)ᶜ ⊆ setCore f D :=
  fun _ hb a ha ↦ False.elim (hb ⟨a, ha⟩)

/-- Left Galois connection `setBang f ⊣ setStar f`. -/
theorem gc_setBang_setStar (f : A → B) : GaloisConnection (setBang f) (setStar f) :=
  fun _ _ ↦ Set.image_subset_iff

/-- Right Galois connection `setStar f ⊣ setCore f`. -/
theorem gc_setStar_setCore (f : A → B) : GaloisConnection (setStar f) (setCore f) := by
  intro S D
  change f ⁻¹' S ⊆ D ↔ S ⊆ {b : B | ∀ a : A, f a = b → a ∈ D}
  refine ⟨fun h b hb a ha ↦ h (Set.mem_preimage.mpr (ha.symm ▸ hb)), fun h a ha ↦ h ha a rfl⟩

/-- `setCore f D` is the largest subset `S ⊆ B` such that `f ⁻¹' S ⊆ D`. -/
theorem setCore_isGreatest (f : A → B) (D : Set A) :
    IsGreatest {S : Set B | f ⁻¹' S ⊆ D} (setCore f D) :=
  galois_isGreatest_le (gc_setStar_setCore f) D

/-- `setCore f (f ⁻¹' S)` adds the complement of `Set.range f` to `S`. -/
theorem setCore_preimage (f : A → B) (S : Set B) :
    setCore f (f ⁻¹' S) = S ∪ (Set.range f)ᶜ := by
  ext b
  simp only [mem_setCore_iff, Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_range]
  constructor
  · intro h
    by_cases hb : ∃ a : A, f a = b
    · rcases hb with ⟨a, rfl⟩
      exact Or.inl (h a rfl)
    · exact Or.inr hb
  · rintro (hb | hb) a rfl
    · exact hb
    · exact False.elim (hb ⟨a, rfl⟩)

/-- When `f` is surjective, `setCore f (f ⁻¹' S) = S`. -/
theorem setCore_preimage_eq_of_surjective {f : A → B} (hf : Function.Surjective f) (S : Set B) :
    setCore f (f ⁻¹' S) = S := by
  rw [setCore_preimage, hf.range_eq, Set.compl_univ, Set.union_empty]

/-- When `f` is injective, `setCore f D = f '' D ∪ (Set.range f)ᶜ`. -/
theorem setCore_eq_of_injective {f : A → B} (hf : Function.Injective f) (D : Set A) :
    setCore f D = f '' D ∪ (Set.range f)ᶜ := by
  ext b
  simp only [mem_setCore_iff, Set.mem_union, Set.mem_image, Set.mem_compl_iff, Set.mem_range]
  constructor
  · intro h
    by_cases hb : ∃ a : A, f a = b
    · rcases hb with ⟨a, rfl⟩
      exact Or.inl ⟨a, h a rfl, rfl⟩
    · exact Or.inr hb
  · rintro (⟨a, ha, rfl⟩ | hb) a' ha'
    · exact hf ha' ▸ ha
    · exact False.elim (hb ⟨a', ha'⟩)

end SetTriple

section DiscreteBridge

variable {A B C : Type*}

/-- Lift a function `f : A → B` to a monotone map on the discrete antichain order
`Order.DiscreteAntichain A →o Order.DiscreteAntichain B`. -/
def discreteAntichainMap (f : A → B) :
    Order.DiscreteAntichain A →o Order.DiscreteAntichain B where
  toFun x := Order.DiscreteAntichain.ofVal (f x.val)
  monotone' _ _ h := by
    rw [Order.DiscreteAntichain.le_iff_eq] at h ⊢
    rw [h]

/-- Explicit defining formula for `discreteAntichainMap`. -/
theorem discreteAntichainMap_def (f : A → B) (x : Order.DiscreteAntichain A) :
    discreteAntichainMap f x = Order.DiscreteAntichain.ofVal (f x.val) := rfl

/-- Evaluation of `discreteAntichainMap f` at `Order.DiscreteAntichain.ofVal a`. -/
@[simp, grind =] theorem discreteAntichainMap_apply (f : A → B) (a : A) :
    discreteAntichainMap f (Order.DiscreteAntichain.ofVal a) =
      Order.DiscreteAntichain.ofVal (f a) := rfl

/-- `discreteAntichainMap id` is the identity order homomorphism. -/
@[simp, grind =] theorem discreteAntichainMap_id :
    discreteAntichainMap (id : A → A) = OrderHom.id := by
  ext x; rfl

/-- `discreteAntichainMap` respects function composition. -/
theorem discreteAntichainMap_comp (g : B → C) (f : A → B) :
    discreteAntichainMap (g ∘ f) = (discreteAntichainMap g).comp (discreteAntichainMap f) := by
  ext x; rfl

/-- Order isomorphism identifying `LowerSet (Order.DiscreteAntichain A)` with `Set A`. -/
def lowerSetDiscreteOrderIso (A : Type*) :
    LowerSet (Order.DiscreteAntichain A) ≃o Set A where
  toFun I := {a : A | Order.DiscreteAntichain.ofVal a ∈ I}
  invFun D := ⟨{x : Order.DiscreteAntichain A | x.val ∈ D}, fun x y hxy hy ↦ by
    rw [Order.DiscreteAntichain.le_iff_eq] at hxy
    exact hxy ▸ hy⟩
  left_inv I := by ext x; rfl
  right_inv D := by ext a; rfl
  map_rel_iff' {I₁ I₂} := by
    simp only [← LowerSet.coe_subset_coe, Set.subset_def]
    exact ⟨fun h x hx ↦ h x.val hx, fun h a ha ↦ h (Order.DiscreteAntichain.ofVal a) ha⟩

/-- Explicit defining formula for `lowerSetDiscreteOrderIso`. -/
theorem lowerSetDiscreteOrderIso_def (A : Type*) (I : LowerSet (Order.DiscreteAntichain A)) :
    lowerSetDiscreteOrderIso A I = {a : A | Order.DiscreteAntichain.ofVal a ∈ I} := rfl

/-- Evaluation of `lowerSetDiscreteOrderIso A` at `I`. -/
@[simp, grind =] theorem lowerSetDiscreteOrderIso_apply (A : Type*)
    (I : LowerSet (Order.DiscreteAntichain A)) :
    lowerSetDiscreteOrderIso A I = {a : A | Order.DiscreteAntichain.ofVal a ∈ I} := rfl

/-- Membership criterion for `(lowerSetDiscreteOrderIso A).symm D`. -/
@[simp, grind =] theorem mem_lowerSetDiscreteOrderIso_symm_iff (A : Type*) (D : Set A)
    (x : Order.DiscreteAntichain A) :
    x ∈ (lowerSetDiscreteOrderIso A).symm D ↔ x.val ∈ D := Iff.rfl

/-- Underlying carrier set of `(lowerSetDiscreteOrderIso A).symm D`. -/
theorem lowerSetDiscreteOrderIso_symm_apply (A : Type*) (D : Set A) :
    ((lowerSetDiscreteOrderIso A).symm D : Set (Order.DiscreteAntichain A)) =
      {x : Order.DiscreteAntichain A | x.val ∈ D} := rfl

/-- `LowerSet.existsMap` on `Order.DiscreteAntichain` agrees with `setBang` under
`lowerSetDiscreteOrderIso`. -/
theorem lowerSetDiscreteOrderIso_existsMap (f : A → B)
    (I : LowerSet (Order.DiscreteAntichain A)) :
    lowerSetDiscreteOrderIso B (LowerSet.existsMap (discreteAntichainMap f) I) =
      setBang f (lowerSetDiscreteOrderIso A I) := by
  ext b
  simp only [lowerSetDiscreteOrderIso_apply, Set.mem_ofPred_eq, LowerSet.mem_existsMap,
    Order.DiscreteAntichain.le_iff_eq, setBang_apply, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hfx⟩
    refine ⟨x.val, hx, ?_⟩
    exact (congrArg Order.DiscreteAntichain.val hfx).symm
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Order.DiscreteAntichain.ofVal a, ha, rfl⟩

/-- `LowerSet.comap` on `Order.DiscreteAntichain` agrees with `setStar` under
`lowerSetDiscreteOrderIso`. -/
theorem lowerSetDiscreteOrderIso_comap (f : A → B)
    (J : LowerSet (Order.DiscreteAntichain B)) :
    lowerSetDiscreteOrderIso A (LowerSet.comap (discreteAntichainMap f) J) =
      setStar f (lowerSetDiscreteOrderIso B J) := rfl

/-- `LowerSet.forallMap` on `Order.DiscreteAntichain` agrees with `setCore` under
`lowerSetDiscreteOrderIso`. -/
theorem lowerSetDiscreteOrderIso_forallMap (f : A → B)
    (I : LowerSet (Order.DiscreteAntichain A)) :
    lowerSetDiscreteOrderIso B (LowerSet.forallMap (discreteAntichainMap f) I) =
      setCore f (lowerSetDiscreteOrderIso A I) := by
  ext b
  simp only [lowerSetDiscreteOrderIso_apply, Set.mem_ofPred_eq, LowerSet.mem_forallMap,
    Order.DiscreteAntichain.le_iff_eq, setCore_apply]
  constructor
  · intro h a ha
    exact h (Order.DiscreteAntichain.ofVal a) (congrArg Order.DiscreteAntichain.ofVal ha)
  · intro h x hx
    exact h x.val (congrArg Order.DiscreteAntichain.val hx)

end DiscreteBridge

end CutsAndFibers

/-! ### Section 1.3: Kan extensions for presheaf categories -/

section KanExtensions

open CategoryTheory

universe u₁ u₂ v w

/-- For small categories `C`, `D`, a functor `F : C ⥤ D`, and a complete and cocomplete category
`Z`, the precomposition functor along `F.op` has left adjoint `F.op.lan` and right adjoint
`F.op.ran`. -/
theorem kanExtension_adjunctions {C : Type u₁} {D : Type u₂}
    [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (Z : Type w) [Category.{v} Z]
    [Limits.HasLimitsOfSize.{u₁, max u₁ u₂} Z]
    [Limits.HasColimitsOfSize.{u₁, max u₁ u₂} Z] :
    Nonempty (F.op.lan ⊣ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ Z).obj F.op) ∧
      Nonempty ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ Z).obj F.op ⊣ F.op.ran) :=
  ⟨⟨F.op.lanAdjunction Z⟩, ⟨F.op.ranAdjunction Z⟩⟩

end KanExtensions

/-! ### Section 2.1: Simplicial complexes and terminology -/

section SimplicialComplexes

/-- Identification of `Set A` with `{0, 1}`-valued functions `A → Fin 2` (`1` on `D`, `0` off
`D`). -/
noncomputable def setOrderIsoFunFinTwo (A : Type*) : Set A ≃o (A → Fin 2) where
  toFun D a := @ite _ (a ∈ D) (Classical.propDecidable _) 1 0
  invFun φ := {a : A | φ a = 1}
  left_inv D := by
    ext a
    classical
    change (@ite _ (a ∈ D) (Classical.propDecidable _) (1 : Fin 2) 0) = 1 ↔ a ∈ D
    split_ifs with h <;> simp [h]
  right_inv φ := by
    funext a
    classical
    change (@ite _ (φ a = 1) (Classical.propDecidable _) (1 : Fin 2) 0) = φ a
    split_ifs with h
    · exact h.symm
    · have hlt := (φ a).isLt
      have hne : (φ a).val ≠ 1 := fun h1 ↦ h (Fin.ext h1)
      exact Fin.ext (by change (0 : ℕ) = (φ a).val; omega)
  map_rel_iff' {D₁ D₂} := by
    classical
    constructor
    · intro h a ha
      have ha' := h a
      change (@ite _ (a ∈ D₁) (Classical.propDecidable _) (1 : Fin 2) 0) ≤
        (@ite _ (a ∈ D₂) (Classical.propDecidable _) (1 : Fin 2) 0) at ha'
      by_cases h2 : a ∈ D₂
      · exact h2
      · simp only [ite_eq_left ha, ite_eq_right h2] at ha'
        exact absurd ha' (by decide)
    · intro h a
      change (@ite _ (a ∈ D₁) (Classical.propDecidable _) (1 : Fin 2) 0) ≤
        (@ite _ (a ∈ D₂) (Classical.propDecidable _) (1 : Fin 2) 0)
      by_cases h1 : a ∈ D₁
      · simp only [ite_eq_left h1, ite_eq_left (h h1), le_rfl]
      · simp only [ite_eq_right h1, Fin.zero_le]

/-- Explicit defining formula for `setOrderIsoFunFinTwo`. -/
theorem setOrderIsoFunFinTwo_def (A : Type*) (D : Set A) (a : A) :
    setOrderIsoFunFinTwo A D a = @ite _ (a ∈ D) (Classical.propDecidable _) 1 0 := rfl

/-- Evaluation of `setOrderIsoFunFinTwo A D` using any decidable membership instance. -/
@[simp, grind =] theorem setOrderIsoFunFinTwo_apply {A : Type*} (D : Set A) (a : A)
    [Decidable (a ∈ D)] :
    setOrderIsoFunFinTwo A D a = if a ∈ D then 1 else 0 := by
  change @ite _ (a ∈ D) (Classical.propDecidable _) (1 : Fin 2) 0 = _
  split_ifs <;> rfl

/-- `setOrderIsoFunFinTwo A D a = 1` iff `a ∈ D`. -/
theorem setOrderIsoFunFinTwo_apply_eq_one_iff {A : Type*} {D : Set A} {a : A} :
    setOrderIsoFunFinTwo A D a = 1 ↔ a ∈ D := by
  classical
  rw [setOrderIsoFunFinTwo_apply]
  split_ifs with h <;> simp [h]

/-- `setOrderIsoFunFinTwo A D a = 0` iff `a ∉ D`. -/
theorem setOrderIsoFunFinTwo_apply_eq_zero_iff {A : Type*} {D : Set A} {a : A} :
    setOrderIsoFunFinTwo A D a = 0 ↔ a ∉ D := by
  classical
  rw [setOrderIsoFunFinTwo_apply]
  split_ifs with h <;> simp [h]

/-- Inverse of `setOrderIsoFunFinTwo` applied to `φ : A → Fin 2`. -/
theorem setOrderIsoFunFinTwo_symm_apply {A : Type*} (φ : A → Fin 2) :
    (setOrderIsoFunFinTwo A).symm φ = {a : A | φ a = 1} := rfl

/-- Membership criterion for `(setOrderIsoFunFinTwo A).symm φ`. -/
@[simp, grind =] theorem mem_setOrderIsoFunFinTwo_symm_iff {A : Type*} (φ : A → Fin 2) (a : A) :
    a ∈ (setOrderIsoFunFinTwo A).symm φ ↔ φ a = 1 := Iff.rfl

/-- Identification of combinatorial simplicial complexes `LowerSet (Set A)` with order-preserving
maps `(Set A)ᵒᵈ →o Fin 2`. -/
noncomputable def simplicialComplexOrderIsoOrderHomFinTwo (A : Type*) :
    LowerSet (Set A) ≃o ((Set A)ᵒᵈ →o Fin 2) :=
  lowerSetOrderIsoOrderHomFinTwo (Set A)

/-- Explicit definition of `simplicialComplexOrderIsoOrderHomFinTwo`. -/
theorem simplicialComplexOrderIsoOrderHomFinTwo_def (A : Type*) :
    simplicialComplexOrderIsoOrderHomFinTwo A = lowerSetOrderIsoOrderHomFinTwo (Set A) := rfl

/-- Evaluation of `simplicialComplexOrderIsoOrderHomFinTwo A X` at `D : (Set A)ᵒᵈ`. -/
@[simp, grind =] theorem simplicialComplexOrderIsoOrderHomFinTwo_apply {A : Type*}
    (X : LowerSet (Set A)) (D : (Set A)ᵒᵈ) [Decidable (OrderDual.ofDual D ∈ X)] :
    simplicialComplexOrderIsoOrderHomFinTwo A X D =
      if OrderDual.ofDual D ∈ X then 1 else 0 := by
  rw [simplicialComplexOrderIsoOrderHomFinTwo_def, lowerSetOrderIsoOrderHomFinTwo_apply]

/-- Underlying carrier set of `(simplicialComplexOrderIsoOrderHomFinTwo A).symm ψ`. -/
theorem simplicialComplexOrderIsoOrderHomFinTwo_symm_apply {A : Type*}
    (ψ : (Set A)ᵒᵈ →o Fin 2) :
    ((simplicialComplexOrderIsoOrderHomFinTwo A).symm ψ : Set (Set A)) =
      {D : Set A | ψ (OrderDual.toDual D) = 1} := rfl

/-- Membership criterion for `(simplicialComplexOrderIsoOrderHomFinTwo A).symm ψ`. -/
@[simp, grind =] theorem mem_simplicialComplexOrderIsoOrderHomFinTwo_symm_iff {A : Type*}
    (ψ : (Set A)ᵒᵈ →o Fin 2) (D : Set A) :
    D ∈ (simplicialComplexOrderIsoOrderHomFinTwo A).symm ψ ↔ ψ (OrderDual.toDual D) = 1 :=
  Iff.rfl

section Terminology

variable {A : Type*}

/-- `D ⊆ A` is a face of a simplicial complex `X : LowerSet (Set A)` when `D ∈ X`. -/
def IsFace (X : LowerSet (Set A)) (D : Set A) : Prop := D ∈ X
/-- Definitional equality for `IsFace`. -/
theorem isFace_def (X : LowerSet (Set A)) (D : Set A) : IsFace X D = (D ∈ X) := rfl
/-- Membership equivalence for `IsFace`. -/
@[simp, grind =] theorem isFace_iff (X : LowerSet (Set A)) (D : Set A) :
    IsFace X D ↔ D ∈ X := Iff.rfl
/-- Subsets of faces of a simplicial complex are faces. -/
theorem isFace_of_subset {X : LowerSet (Set A)} {D E : Set A} (hED : E ⊆ D) (hD : IsFace X D) :
    IsFace X E :=
  X.lower hED hD

/-- `U ⊆ A` is a face complement of `X` when `Uᶜ ∈ X`. -/
def IsFaceComplement (X : LowerSet (Set A)) (U : Set A) : Prop := Uᶜ ∈ X
/-- Definitional equality for `IsFaceComplement`. -/
theorem isFaceComplement_def (X : LowerSet (Set A)) (U : Set A) :
    IsFaceComplement X U = (Uᶜ ∈ X) := rfl
/-- Membership equivalence for `IsFaceComplement`. -/
@[simp, grind =] theorem isFaceComplement_iff (X : LowerSet (Set A)) (U : Set A) :
    IsFaceComplement X U ↔ Uᶜ ∈ X := Iff.rfl

/-- `D ⊆ A` is a non-face of `X` when `D ∉ X`. -/
def IsNonFace (X : LowerSet (Set A)) (D : Set A) : Prop := D ∉ X
/-- Definitional equality for `IsNonFace`. -/
theorem isNonFace_def (X : LowerSet (Set A)) (D : Set A) : IsNonFace X D = (D ∉ X) := rfl
/-- Membership equivalence for `IsNonFace`. -/
@[simp, grind =] theorem isNonFace_iff (X : LowerSet (Set A)) (D : Set A) :
    IsNonFace X D ↔ D ∉ X := Iff.rfl

/-- `U ⊆ A` is a non-face complement of `X` when `Uᶜ ∉ X`. -/
def IsNonFaceComplement (X : LowerSet (Set A)) (U : Set A) : Prop := Uᶜ ∉ X
/-- Definitional equality for `IsNonFaceComplement`. -/
theorem isNonFaceComplement_def (X : LowerSet (Set A)) (U : Set A) :
    IsNonFaceComplement X U = (Uᶜ ∉ X) := rfl
/-- Membership equivalence for `IsNonFaceComplement`. -/
@[simp, grind =] theorem isNonFaceComplement_iff (X : LowerSet (Set A)) (U : Set A) :
    IsNonFaceComplement X U ↔ Uᶜ ∉ X := Iff.rfl

/-- Combinatorial dimension `|D| - 1` of a finite subset `D : Finset A`. -/
def faceDim (D : Finset A) : ℤ := (D.card : ℤ) - 1
/-- Definitional formula for `faceDim`. -/
theorem faceDim_def (D : Finset A) : faceDim D = (D.card : ℤ) - 1 := rfl
/-- Evaluation formula for `faceDim`. -/
@[simp, grind =] theorem faceDim_apply (D : Finset A) : faceDim D = (D.card : ℤ) - 1 := rfl
/-- The empty face has dimension `-1`. -/
theorem faceDim_empty : faceDim (∅ : Finset A) = -1 := by simp
/-- Any singleton face `{a}` has dimension `0`. -/
theorem faceDim_singleton (a : A) : faceDim ({a} : Finset A) = 0 := by simp
/-- Dimension `faceDim` is monotone with respect to subset inclusion. -/
theorem faceDim_mono {D₁ D₂ : Finset A} (h : D₁ ⊆ D₂) : faceDim D₁ ≤ faceDim D₂ := by
  rw [faceDim_def, faceDim_def]
  have hc : D₁.card ≤ D₂.card := Finset.card_le_card h
  omega

end Terminology

end SimplicialComplexes

/-! ### Section 2.2: Double-dual identities and the five-sequence of adjoints -/

section FiveSequence

section PosetDoubleDual

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Pointwise Galois uniqueness on lower sets: if `L ⊣ R`, then `LowerSet.comap L` agrees with
`LowerSet.existsMap R`. -/
theorem comap_apply_eq_existsMap_of_gc {L : P →o Q} {R : Q →o P} (hgc : GaloisConnection L R)
    (J : LowerSet Q) :
    LowerSet.comap L J = LowerSet.existsMap R J := by
  ext p
  simp only [SetLike.mem_coe, LowerSet.mem_comap, LowerSet.mem_existsMap]
  exact ⟨fun hp ↦ ⟨L p, hp, hgc.le_u_l p⟩, fun ⟨q, hq, hpq⟩ ↦ J.lower ((hgc p q).mpr hpq) hq⟩

/-- Order-homomorphism equality `LowerSet.comap L = LowerSet.existsMap R` whenever `L ⊣ R`. -/
theorem comap_eq_existsMap_of_gc {L : P →o Q} {R : Q →o P} (hgc : GaloisConnection L R) :
    (LowerSet.comap L : LowerSet Q →o LowerSet P) =
      (LowerSet.existsMap R : LowerSet Q →o LowerSet P) := by
  ext J p
  exact SetLike.ext_iff.mp (comap_apply_eq_existsMap_of_gc hgc J) p

/-- Pointwise Galois uniqueness on lower sets: if `L ⊣ R`, then `LowerSet.forallMap L` agrees with
`LowerSet.comap R`. -/
theorem forallMap_apply_eq_comap_of_gc {L : P →o Q} {R : Q →o P} (hgc : GaloisConnection L R)
    (I : LowerSet P) :
    LowerSet.forallMap L I = LowerSet.comap R I := by
  ext q
  simp only [SetLike.mem_coe, LowerSet.mem_forallMap, LowerSet.mem_comap]
  exact ⟨fun h ↦ h (R q) (hgc.l_u_le q), fun hq p hpq ↦ I.lower ((hgc p q).mp hpq) hq⟩

/-- Order-homomorphism equality `LowerSet.forallMap L = LowerSet.comap R` whenever `L ⊣ R`. -/
theorem forallMap_eq_comap_of_gc {L : P →o Q} {R : Q →o P} (hgc : GaloisConnection L R) :
    (LowerSet.forallMap L : LowerSet P →o LowerSet Q) =
      (LowerSet.comap R : LowerSet P →o LowerSet Q) := by
  ext I q
  exact SetLike.ext_iff.mp (forallMap_apply_eq_comap_of_gc hgc I) q

/-- Lifting a Galois connection `L ⊣ R` to contravariant pullbacks `L^* ⊣ R^*` on lower sets. -/
theorem gc_comap_comap {L : P →o Q} {R : Q →o P} (hgc : GaloisConnection L R) :
    GaloisConnection (LowerSet.comap L) (LowerSet.comap R) := by
  intro J I
  rw [comap_apply_eq_existsMap_of_gc hgc J]
  exact LowerSet.gc_existsMap_comap R J I

/-- Double-dual identity `(f^!)^* = (f^*)^!` for a monotone map `f : P →o Q`. -/
theorem posetBangStar_eq_posetStarBang (f : P →o Q) :
    (LowerSet.comap (LowerSet.existsMap f : LowerSet P →o LowerSet Q) :
        LowerSet (LowerSet Q) →o LowerSet (LowerSet P)) =
      (LowerSet.existsMap (LowerSet.comap f : LowerSet Q →o LowerSet P) :
        LowerSet (LowerSet Q) →o LowerSet (LowerSet P)) :=
  comap_eq_existsMap_of_gc (LowerSet.gc_existsMap_comap f)

/-- Pointwise double-dual identity `(f^!)^*(Y) = (f^*)^!(Y)`. -/
theorem posetBangStar_apply_eq_posetStarBang (f : P →o Q) (Y : LowerSet (LowerSet Q)) :
    LowerSet.comap (LowerSet.existsMap f : LowerSet P →o LowerSet Q) Y =
      LowerSet.existsMap (LowerSet.comap f : LowerSet Q →o LowerSet P) Y :=
  comap_apply_eq_existsMap_of_gc (LowerSet.gc_existsMap_comap f) Y

/-- Double-dual identity `(f^¡)^* = (f^*)^¡` for a monotone map `f : P →o Q`. -/
theorem posetIBangStar_eq_posetStarIBang (f : P →o Q) :
    (LowerSet.comap (LowerSet.forallMap f : LowerSet P →o LowerSet Q) :
        LowerSet (LowerSet Q) →o LowerSet (LowerSet P)) =
      (LowerSet.forallMap (LowerSet.comap f : LowerSet Q →o LowerSet P) :
        LowerSet (LowerSet Q) →o LowerSet (LowerSet P)) :=
  (forallMap_eq_comap_of_gc (LowerSet.gc_comap_forallMap f)).symm

/-- Pointwise double-dual identity `(f^¡)^*(Y) = (f^*)^¡(Y)`. -/
theorem posetIBangStar_apply_eq_posetStarIBang (f : P →o Q) (Y : LowerSet (LowerSet Q)) :
    LowerSet.comap (LowerSet.forallMap f : LowerSet P →o LowerSet Q) Y =
      LowerSet.forallMap (LowerSet.comap f : LowerSet Q →o LowerSet P) Y :=
  (forallMap_apply_eq_comap_of_gc (LowerSet.gc_comap_forallMap f) Y).symm

/-- Double-dual identity `(f^*)^* = (f^¡)^!` for a monotone map `f : P →o Q`. -/
theorem posetStarStar_eq_posetIBangBang (f : P →o Q) :
    (LowerSet.comap (LowerSet.comap f : LowerSet Q →o LowerSet P) :
        LowerSet (LowerSet P) →o LowerSet (LowerSet Q)) =
      (LowerSet.existsMap (LowerSet.forallMap f : LowerSet P →o LowerSet Q) :
        LowerSet (LowerSet P) →o LowerSet (LowerSet Q)) :=
  comap_eq_existsMap_of_gc (LowerSet.gc_comap_forallMap f)

/-- Pointwise double-dual identity `(f^*)^*(X) = (f^¡)^!(X)`. -/
theorem posetStarStar_apply_eq_posetIBangBang (f : P →o Q) (X : LowerSet (LowerSet P)) :
    LowerSet.comap (LowerSet.comap f : LowerSet Q →o LowerSet P) X =
      LowerSet.existsMap (LowerSet.forallMap f : LowerSet P →o LowerSet Q) X :=
  comap_apply_eq_existsMap_of_gc (LowerSet.gc_comap_forallMap f) X

/-- Double-dual identity `(f^*)^* = (f^!)^¡` for a monotone map `f : P →o Q`. -/
theorem posetStarStar_eq_posetBangIBang (f : P →o Q) :
    (LowerSet.comap (LowerSet.comap f : LowerSet Q →o LowerSet P) :
        LowerSet (LowerSet P) →o LowerSet (LowerSet Q)) =
      (LowerSet.forallMap (LowerSet.existsMap f : LowerSet P →o LowerSet Q) :
        LowerSet (LowerSet P) →o LowerSet (LowerSet Q)) :=
  (forallMap_eq_comap_of_gc (LowerSet.gc_existsMap_comap f)).symm

/-- Pointwise double-dual identity `(f^*)^*(X) = (f^!)^¡(X)`. -/
theorem posetStarStar_apply_eq_posetBangIBang (f : P →o Q) (X : LowerSet (LowerSet P)) :
    LowerSet.comap (LowerSet.comap f : LowerSet Q →o LowerSet P) X =
      LowerSet.forallMap (LowerSet.existsMap f : LowerSet P →o LowerSet Q) X :=
  (forallMap_apply_eq_comap_of_gc (LowerSet.gc_existsMap_comap f) X).symm

/-- First Galois connection `f^{!!} ⊣ f^{*!}` in the poset five-sequence. -/
theorem gc_posetBangBang_posetStarBang (f : P →o Q) :
    GaloisConnection
      (LowerSet.existsMap (LowerSet.existsMap f : LowerSet P →o LowerSet Q))
      (LowerSet.existsMap (LowerSet.comap f : LowerSet Q →o LowerSet P)) := by
  intro X Y
  rw [← posetBangStar_apply_eq_posetStarBang f Y]
  exact LowerSet.gc_existsMap_comap (LowerSet.existsMap f : LowerSet P →o LowerSet Q) X Y

/-- Second Galois connection `f^{*!} ⊣ f^{**}` in the poset five-sequence. -/
theorem gc_posetStarBang_posetStarStar (f : P →o Q) :
    GaloisConnection
      (LowerSet.existsMap (LowerSet.comap f : LowerSet Q →o LowerSet P))
      (LowerSet.comap (LowerSet.comap f : LowerSet Q →o LowerSet P)) :=
  LowerSet.gc_existsMap_comap (LowerSet.comap f : LowerSet Q →o LowerSet P)

/-- Third Galois connection `f^{**} ⊣ f^{*¡}` in the poset five-sequence. -/
theorem gc_posetStarStar_posetStarIBang (f : P →o Q) :
    GaloisConnection
      (LowerSet.comap (LowerSet.comap f : LowerSet Q →o LowerSet P))
      (LowerSet.forallMap (LowerSet.comap f : LowerSet Q →o LowerSet P)) :=
  LowerSet.gc_comap_forallMap (LowerSet.comap f : LowerSet Q →o LowerSet P)

/-- Fourth Galois connection `f^{*¡} ⊣ f^{¡¡}` in the poset five-sequence. -/
theorem gc_posetStarIBang_posetIBangIBang (f : P →o Q) :
    GaloisConnection
      (LowerSet.forallMap (LowerSet.comap f : LowerSet Q →o LowerSet P))
      (LowerSet.forallMap (LowerSet.forallMap f : LowerSet P →o LowerSet Q)) := by
  intro Y X
  rw [← posetIBangStar_apply_eq_posetStarIBang f Y]
  exact LowerSet.gc_comap_forallMap (LowerSet.forallMap f : LowerSet P →o LowerSet Q) Y X

end PosetDoubleDual

section SimplicialFiveSequence

variable {A B C : Type*}

/-- Simplicial complex functor `f^{!!} : sSupHom (LowerSet (Set A)) (LowerSet (Set B))` induced
by `setBang f`. -/
def scBangBang (f : A → B) : sSupHom (LowerSet (Set A)) (LowerSet (Set B)) :=
  LowerSet.existsMap (setBang f)
/-- Definitional formula for `scBangBang`. -/
theorem scBangBang_def (f : A → B) : scBangBang f = LowerSet.existsMap (setBang f) := rfl
/-- Pointwise evaluation formula for `scBangBang`. -/
theorem scBangBang_apply (f : A → B) (X : LowerSet (Set A)) :
    scBangBang f X = LowerSet.existsMap (setBang f) X := rfl

/-- Simplicial complex functor `f^{*!} : sSupHom (LowerSet (Set B)) (LowerSet (Set A))` induced
by `setStar f`. -/
def scStarBang (f : A → B) : sSupHom (LowerSet (Set B)) (LowerSet (Set A)) :=
  LowerSet.existsMap (setStar f)
/-- Definitional formula for `scStarBang`. -/
theorem scStarBang_def (f : A → B) : scStarBang f = LowerSet.existsMap (setStar f) := rfl
/-- Pointwise evaluation formula for `scStarBang`. -/
theorem scStarBang_apply (f : A → B) (Y : LowerSet (Set B)) :
    scStarBang f Y = LowerSet.existsMap (setStar f) Y := rfl

/-- Simplicial complex functor `f^{**} : CompleteLatticeHom (LowerSet (Set A)) (LowerSet (Set B))`
induced by `setStar f`. -/
def scStarStar (f : A → B) : CompleteLatticeHom (LowerSet (Set A)) (LowerSet (Set B)) :=
  LowerSet.comap (setStar f)
/-- Definitional formula for `scStarStar`. -/
theorem scStarStar_def (f : A → B) : scStarStar f = LowerSet.comap (setStar f) := rfl
/-- Pointwise evaluation formula for `scStarStar`. -/
theorem scStarStar_apply (f : A → B) (X : LowerSet (Set A)) :
    scStarStar f X = LowerSet.comap (setStar f) X := rfl

/-- Simplicial complex functor `f^{*¡} : sInfHom (LowerSet (Set B)) (LowerSet (Set A))` induced
by `setStar f`. -/
def scStarIBang (f : A → B) : sInfHom (LowerSet (Set B)) (LowerSet (Set A)) :=
  LowerSet.forallMap (setStar f)
/-- Definitional formula for `scStarIBang`. -/
theorem scStarIBang_def (f : A → B) : scStarIBang f = LowerSet.forallMap (setStar f) := rfl
/-- Pointwise evaluation formula for `scStarIBang`. -/
theorem scStarIBang_apply (f : A → B) (Y : LowerSet (Set B)) :
    scStarIBang f Y = LowerSet.forallMap (setStar f) Y := rfl

/-- Simplicial complex functor `f^{¡¡} : sInfHom (LowerSet (Set A)) (LowerSet (Set B))` induced
by `setCore f`. -/
def scIBangIBang (f : A → B) : sInfHom (LowerSet (Set A)) (LowerSet (Set B)) :=
  LowerSet.forallMap (setCore f)
/-- Definitional formula for `scIBangIBang`. -/
theorem scIBangIBang_def (f : A → B) : scIBangIBang f = LowerSet.forallMap (setCore f) := rfl
/-- Pointwise evaluation formula for `scIBangIBang`. -/
theorem scIBangIBang_apply (f : A → B) (X : LowerSet (Set A)) :
    scIBangIBang f X = LowerSet.forallMap (setCore f) X := rfl

/-- Redundant presentation `f^{!*}` defined as `LowerSet.comap (setBang f)`. -/
def scBangStar (f : A → B) : CompleteLatticeHom (LowerSet (Set B)) (LowerSet (Set A)) :=
  LowerSet.comap (setBang f)
/-- Definitional formula for `scBangStar`. -/
theorem scBangStar_def (f : A → B) : scBangStar f = LowerSet.comap (setBang f) := rfl
/-- Pointwise evaluation formula for `scBangStar`. -/
theorem scBangStar_apply (f : A → B) (Y : LowerSet (Set B)) :
    scBangStar f Y = LowerSet.comap (setBang f) Y := rfl

/-- Redundant presentation `f^{¡*}` defined as `LowerSet.comap (setCore f)`. -/
def scIBangStar (f : A → B) : CompleteLatticeHom (LowerSet (Set B)) (LowerSet (Set A)) :=
  LowerSet.comap (setCore f)
/-- Definitional formula for `scIBangStar`. -/
theorem scIBangStar_def (f : A → B) : scIBangStar f = LowerSet.comap (setCore f) := rfl
/-- Pointwise evaluation formula for `scIBangStar`. -/
theorem scIBangStar_apply (f : A → B) (Y : LowerSet (Set B)) :
    scIBangStar f Y = LowerSet.comap (setCore f) Y := rfl

/-- Redundant presentation `f^{¡!}` defined as `LowerSet.existsMap (setCore f)`. -/
def scIBangBang' (f : A → B) : sSupHom (LowerSet (Set A)) (LowerSet (Set B)) :=
  LowerSet.existsMap (setCore f)
/-- Definitional formula for `scIBangBang'`. -/
theorem scIBangBang'_def (f : A → B) : scIBangBang' f = LowerSet.existsMap (setCore f) := rfl
/-- Pointwise evaluation formula for `scIBangBang'`. -/
theorem scIBangBang'_apply (f : A → B) (X : LowerSet (Set A)) :
    scIBangBang' f X = LowerSet.existsMap (setCore f) X := rfl

/-- Redundant presentation `f^{!¡}` defined as `LowerSet.forallMap (setBang f)`. -/
def scBangIBang (f : A → B) : sInfHom (LowerSet (Set A)) (LowerSet (Set B)) :=
  LowerSet.forallMap (setBang f)
/-- Definitional formula for `scBangIBang`. -/
theorem scBangIBang_def (f : A → B) : scBangIBang f = LowerSet.forallMap (setBang f) := rfl
/-- Pointwise evaluation formula for `scBangIBang`. -/
theorem scBangIBang_apply (f : A → B) (X : LowerSet (Set A)) :
    scBangIBang f X = LowerSet.forallMap (setBang f) X := rfl

/-- Equality `f^{!*} = f^{*!}` as order homomorphisms on simplicial complexes. -/
theorem scBangStar_eq_scStarBang (f : A → B) :
    (scBangStar f : LowerSet (Set B) →o LowerSet (Set A)) =
      (scStarBang f : LowerSet (Set B) →o LowerSet (Set A)) :=
  comap_eq_existsMap_of_gc (gc_setBang_setStar f)
/-- Pointwise equality `scBangStar f Y = scStarBang f Y`. -/
theorem scBangStar_apply_eq_scStarBang (f : A → B) (Y : LowerSet (Set B)) :
    scBangStar f Y = scStarBang f Y :=
  comap_apply_eq_existsMap_of_gc (gc_setBang_setStar f) Y

/-- Equality `f^{¡*} = f^{*¡}` as order homomorphisms on simplicial complexes. -/
theorem scIBangStar_eq_scStarIBang (f : A → B) :
    (scIBangStar f : LowerSet (Set B) →o LowerSet (Set A)) =
      (scStarIBang f : LowerSet (Set B) →o LowerSet (Set A)) :=
  (forallMap_eq_comap_of_gc (gc_setStar_setCore f)).symm
/-- Pointwise equality `scIBangStar f Y = scStarIBang f Y`. -/
theorem scIBangStar_apply_eq_scStarIBang (f : A → B) (Y : LowerSet (Set B)) :
    scIBangStar f Y = scStarIBang f Y :=
  (forallMap_apply_eq_comap_of_gc (gc_setStar_setCore f) Y).symm

/-- Equality `f^{**} = f^{¡!}` as order homomorphisms on simplicial complexes. -/
theorem scStarStar_eq_scIBangBang' (f : A → B) :
    (scStarStar f : LowerSet (Set A) →o LowerSet (Set B)) =
      (scIBangBang' f : LowerSet (Set A) →o LowerSet (Set B)) :=
  comap_eq_existsMap_of_gc (gc_setStar_setCore f)
/-- Pointwise equality `scStarStar f X = scIBangBang' f X`. -/
theorem scStarStar_apply_eq_scIBangBang' (f : A → B) (X : LowerSet (Set A)) :
    scStarStar f X = scIBangBang' f X :=
  comap_apply_eq_existsMap_of_gc (gc_setStar_setCore f) X

/-- Equality `f^{**} = f^{!¡}` as order homomorphisms on simplicial complexes. -/
theorem scStarStar_eq_scBangIBang (f : A → B) :
    (scStarStar f : LowerSet (Set A) →o LowerSet (Set B)) =
      (scBangIBang f : LowerSet (Set A) →o LowerSet (Set B)) :=
  (forallMap_eq_comap_of_gc (gc_setBang_setStar f)).symm
/-- Pointwise equality `scStarStar f X = scBangIBang f X`. -/
theorem scStarStar_apply_eq_scBangIBang (f : A → B) (X : LowerSet (Set A)) :
    scStarStar f X = scBangIBang f X :=
  (forallMap_apply_eq_comap_of_gc (gc_setBang_setStar f) X).symm

/-- First Galois connection `scBangBang f ⊣ scStarBang f` in the five-sequence. -/
theorem gc_scBangBang_scStarBang (f : A → B) :
    GaloisConnection (scBangBang f) (scStarBang f) := by
  intro X Y
  rw [← scBangStar_apply_eq_scStarBang f Y]
  exact LowerSet.gc_existsMap_comap (setBang f) X Y
/-- Second Galois connection `scStarBang f ⊣ scStarStar f` in the five-sequence. -/
theorem gc_scStarBang_scStarStar (f : A → B) :
    GaloisConnection (scStarBang f) (scStarStar f) :=
  LowerSet.gc_existsMap_comap (setStar f)
/-- Third Galois connection `scStarStar f ⊣ scStarIBang f` in the five-sequence. -/
theorem gc_scStarStar_scStarIBang (f : A → B) :
    GaloisConnection (scStarStar f) (scStarIBang f) :=
  LowerSet.gc_comap_forallMap (setStar f)
/-- Fourth Galois connection `scStarIBang f ⊣ scIBangIBang f` in the five-sequence. -/
theorem gc_scStarIBang_scIBangIBang (f : A → B) :
    GaloisConnection (scStarIBang f) (scIBangIBang f) := by
  intro Y X
  rw [← scIBangStar_apply_eq_scStarIBang f Y]
  exact LowerSet.gc_comap_forallMap (setCore f) Y X

/-- Functoriality on identity: `scBangBang id = id`. -/
@[simp, grind =] theorem scBangBang_id :
    scBangBang (id : A → A) = sSupHom.id (LowerSet (Set A)) := by
  rw [scBangBang_def, setBang_id, LowerSet.existsMap_id]
/-- Covariant composition for `scBangBang`: `(g ∘ f)^{!!} = g^{!!} ∘ f^{!!}`. -/
theorem scBangBang_comp (g : B → C) (f : A → B) :
    scBangBang (g ∘ f) = (scBangBang g).comp (scBangBang f) := by
  rw [scBangBang_def, setBang_comp, LowerSet.existsMap_comp]; rfl
/-- Pointwise covariant composition for `scBangBang`. -/
@[simp, grind =] theorem scBangBang_comp_apply (g : B → C) (f : A → B)
    (X : LowerSet (Set A)) :
    scBangBang (g ∘ f) X = scBangBang g (scBangBang f X) :=
  congrArg (fun φ ↦ φ X) (scBangBang_comp g f)

/-- Functoriality on identity: `scStarBang id = id`. -/
@[simp, grind =] theorem scStarBang_id :
    scStarBang (id : A → A) = sSupHom.id (LowerSet (Set A)) := by
  rw [scStarBang_def, setStar_id, LowerSet.existsMap_id]
/-- Contravariant composition for `scStarBang`: `(g ∘ f)^{*!} = f^{*!} ∘ g^{*!}`. -/
theorem scStarBang_comp (g : B → C) (f : A → B) :
    scStarBang (g ∘ f) = (scStarBang f).comp (scStarBang g) := by
  rw [scStarBang_def, setStar_comp, LowerSet.existsMap_comp]; rfl
/-- Pointwise contravariant composition for `scStarBang`. -/
@[simp, grind =] theorem scStarBang_comp_apply (g : B → C) (f : A → B)
    (Y : LowerSet (Set C)) :
    scStarBang (g ∘ f) Y = scStarBang f (scStarBang g Y) :=
  congrArg (fun φ ↦ φ Y) (scStarBang_comp g f)

/-- Functoriality on identity: `scStarStar id = id`. -/
@[simp, grind =] theorem scStarStar_id :
    scStarStar (id : A → A) = CompleteLatticeHom.id (LowerSet (Set A)) := by
  rw [scStarStar_def, setStar_id, LowerSet.comap_id]
/-- Covariant composition for `scStarStar`: `(g ∘ f)^{**} = g^{**} ∘ f^{**}`. -/
theorem scStarStar_comp (g : B → C) (f : A → B) :
    scStarStar (g ∘ f) = (scStarStar g).comp (scStarStar f) := by
  rw [scStarStar_def, setStar_comp, LowerSet.comap_comp]; rfl
/-- Pointwise covariant composition for `scStarStar`. -/
@[simp, grind =] theorem scStarStar_comp_apply (g : B → C) (f : A → B)
    (X : LowerSet (Set A)) :
    scStarStar (g ∘ f) X = scStarStar g (scStarStar f X) := rfl

/-- Functoriality on identity: `scStarIBang id = id`. -/
@[simp, grind =] theorem scStarIBang_id :
    scStarIBang (id : A → A) = sInfHom.id (LowerSet (Set A)) := by
  rw [scStarIBang_def, setStar_id, LowerSet.forallMap_id]
/-- Contravariant composition for `scStarIBang`: `(g ∘ f)^{*¡} = f^{*¡} ∘ g^{*¡}`. -/
theorem scStarIBang_comp (g : B → C) (f : A → B) :
    scStarIBang (g ∘ f) = (scStarIBang f).comp (scStarIBang g) := by
  rw [scStarIBang_def, setStar_comp, LowerSet.forallMap_comp]; rfl
/-- Pointwise contravariant composition for `scStarIBang`. -/
@[simp, grind =] theorem scStarIBang_comp_apply (g : B → C) (f : A → B)
    (Y : LowerSet (Set C)) :
    scStarIBang (g ∘ f) Y = scStarIBang f (scStarIBang g Y) :=
  congrArg (fun φ ↦ φ Y) (scStarIBang_comp g f)

/-- Functoriality on identity: `scIBangIBang id = id`. -/
@[simp, grind =] theorem scIBangIBang_id :
    scIBangIBang (id : A → A) = sInfHom.id (LowerSet (Set A)) := by
  rw [scIBangIBang_def, setCore_id, LowerSet.forallMap_id]
/-- Covariant composition for `scIBangIBang`: `(g ∘ f)^{¡¡} = g^{¡¡} ∘ f^{¡¡}`. -/
theorem scIBangIBang_comp (g : B → C) (f : A → B) :
    scIBangIBang (g ∘ f) = (scIBangIBang g).comp (scIBangIBang f) := by
  rw [scIBangIBang_def, setCore_comp, LowerSet.forallMap_comp]; rfl
/-- Pointwise covariant composition for `scIBangIBang`. -/
@[simp, grind =] theorem scIBangIBang_comp_apply (g : B → C) (f : A → B)
    (X : LowerSet (Set A)) :
    scIBangIBang (g ∘ f) X = scIBangIBang g (scIBangIBang f X) :=
  congrArg (fun φ ↦ φ X) (scIBangIBang_comp g f)

end SimplicialFiveSequence

end FiveSequence

/-! ### Section 3: Explicit descriptions of the five functors and Erratum #1 -/

section ExplicitDescriptions

variable {A B : Type*}

/-- Every `D ⊆ A` with `f '' D = C` is a non-face of `X` iff no face `D ∈ X` satisfies
`C ⊆ f '' D`. -/
theorem forall_image_eq_notMem_iff (f : A → B) (X : LowerSet (Set A)) (C : Set B) :
    (∀ D : Set A, f '' D = C → D ∉ X) ↔ ∀ D ∈ X, ¬ C ⊆ f '' D := by
  constructor
  · intro h D hD hC
    refine h (D ∩ f ⁻¹' C) ?_ (X.lower Set.inter_subset_left hD)
    ext b
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨_, hb⟩, rfl⟩
      exact hb
    · intro hb
      rcases hC hb with ⟨a, ha, rfl⟩
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · intro h D hDC hD
    exact h D hD (hDC ▸ subset_rfl)

/-- Every `D ⊆ A` with `setCore f D = C` is a face of `X` iff no non-face `D ∉ X` satisfies
`setCore f D ⊆ C`. -/
theorem forall_setCore_eq_mem_iff (f : A → B) (X : LowerSet (Set A)) (C : Set B) :
    (∀ D : Set A, setCore f D = C → D ∈ X) ↔ ∀ D : Set A, D ∉ X → ¬ setCore f D ⊆ C := by
  constructor
  · intro h D hDX hsub
    refine hDX (X.lower Set.subset_union_left (h (D ∪ f ⁻¹' C) ?_))
    ext b
    simp only [mem_setCore_iff, Set.mem_union, Set.mem_preimage]
    constructor
    · intro hb
      by_cases hex : ∃ a : A, f a = b ∧ a ∉ D
      · rcases hex with ⟨a, rfl, haD⟩
        rcases hb a rfl with h1 | h2
        · exact False.elim (haD h1)
        · exact h2
      · push Not at hex
        exact hsub hex
    · intro hb a rfl
      exact Or.inr hb
  · intro h D hDC
    by_contra hDX
    exact h D hDX (hDC ▸ subset_rfl)

/-- `f '' D` is a face of `Y` iff `D ⊆ f ⁻¹' C` for some face `C ∈ Y`. -/
theorem image_mem_iff_exists_subset_preimage (f : A → B) (Y : LowerSet (Set B)) (D : Set A) :
    f '' D ∈ Y ↔ ∃ C ∈ Y, D ⊆ f ⁻¹' C :=
  ⟨fun h ↦ ⟨f '' D, h, Set.subset_preimage_image f D⟩,
    fun ⟨_, hCY, hDC⟩ ↦ Y.lower (Set.image_subset_iff.mpr hDC) hCY⟩

/-- `setCore f D` is a non-face of `Y` iff `f ⁻¹' C ⊆ D` for some non-face `C ∉ Y`. -/
theorem setCore_notMem_iff_exists_preimage_subset (f : A → B) (Y : LowerSet (Set B)) (D : Set A) :
    setCore f D ∉ Y ↔ ∃ C : Set B, C ∉ Y ∧ f ⁻¹' C ⊆ D := by
  constructor
  · intro h
    exact ⟨setCore f D, h, (gc_setStar_setCore f (setCore f D) D).mpr subset_rfl⟩
  · rintro ⟨C, hCY, hCD⟩ hcore
    exact hCY (Y.lower ((gc_setStar_setCore f C D).mp hCD) hcore)

/-- Membership in `scStarBang f Y`: `D ∈ scStarBang f Y ↔ f '' D ∈ Y`. -/
@[simp, grind =] theorem mem_scStarBang_iff (f : A → B) (Y : LowerSet (Set B)) (D : Set A) :
    D ∈ scStarBang f Y ↔ f '' D ∈ Y := by
  rw [scStarBang_apply, LowerSet.mem_existsMap]
  simpa only [setStar_apply] using (image_mem_iff_exists_subset_preimage f Y D).symm

/-- `scStarBang f Y` is the greatest simplicial complex `X` with `scBangBang f X ≤ Y`. -/
theorem scStarBang_isGreatest (f : A → B) (Y : LowerSet (Set B)) :
    IsGreatest {X : LowerSet (Set A) | scBangBang f X ≤ Y} (scStarBang f Y) :=
  galois_isGreatest_le (gc_scBangBang_scStarBang f) Y

/-- `scStarBang f Y` is the least simplicial complex `X` with `Y ≤ scStarStar f X`. -/
theorem scStarBang_isLeast (f : A → B) (Y : LowerSet (Set B)) :
    IsLeast {X : LowerSet (Set A) | Y ≤ scStarStar f X} (scStarBang f Y) :=
  galois_isLeast_ge (gc_scStarBang_scStarStar f) Y

/-- Membership in `scStarIBang f Y`: `D ∈ scStarIBang f Y ↔ setCore f D ∈ Y`. -/
@[simp, grind =] theorem mem_scStarIBang_iff (f : A → B) (Y : LowerSet (Set B)) (D : Set A) :
    D ∈ scStarIBang f Y ↔ setCore f D ∈ Y := by
  rw [scStarIBang_apply, LowerSet.mem_forallMap]
  constructor
  · intro h
    by_contra hnot
    obtain ⟨C, hCY, hCD⟩ := (setCore_notMem_iff_exists_preimage_subset f Y D).mp hnot
    exact hCY (h C hCD)
  · intro h C hCD
    exact Y.lower ((gc_setStar_setCore f C D).mp hCD) h

/-- `scStarIBang f Y` is the greatest simplicial complex `X` with `scStarStar f X ≤ Y`. -/
theorem scStarIBang_isGreatest (f : A → B) (Y : LowerSet (Set B)) :
    IsGreatest {X : LowerSet (Set A) | scStarStar f X ≤ Y} (scStarIBang f Y) :=
  galois_isGreatest_le (gc_scStarStar_scStarIBang f) Y

/-- `scStarIBang f Y` is the least simplicial complex `X` with `Y ≤ scIBangIBang f X`. -/
theorem scStarIBang_isLeast (f : A → B) (Y : LowerSet (Set B)) :
    IsLeast {X : LowerSet (Set A) | Y ≤ scIBangIBang f X} (scStarIBang f Y) :=
  galois_isLeast_ge (gc_scStarIBang_scIBangIBang f) Y

/-- Membership in `scBangBang f X`: `C ∈ scBangBang f X ↔ ∃ D ∈ X, C ⊆ f '' D`. -/
@[simp, grind =] theorem mem_scBangBang_iff (f : A → B) (X : LowerSet (Set A)) (C : Set B) :
    C ∈ scBangBang f X ↔ ∃ D ∈ X, C ⊆ f '' D := by
  rw [scBangBang_apply, LowerSet.mem_existsMap]
  rfl

/-- Exact-image membership criterion in `scBangBang f X`:
`C ∈ scBangBang f X ↔ ∃ D ∈ X, f '' D = C`. -/
theorem mem_scBangBang_iff_eq (f : A → B) (X : LowerSet (Set A)) (C : Set B) :
    C ∈ scBangBang f X ↔ ∃ D ∈ X, f '' D = C := by
  rw [mem_scBangBang_iff]
  constructor
  · rintro ⟨D, hD, hCD⟩
    refine ⟨D ∩ f ⁻¹' C, X.lower Set.inter_subset_left hD, ?_⟩
    ext b
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨_, hb⟩, rfl⟩
      exact hb
    · intro hb
      rcases hCD hb with ⟨a, ha, rfl⟩
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨D, hD, subset_rfl⟩

/-- `scBangBang f X` is the lower closure generated by `{f '' D | D ∈ X}`. -/
theorem scBangBang_eq_lowerClosure (f : A → B) (X : LowerSet (Set A)) :
    scBangBang f X = lowerClosure ((fun D : Set A ↦ f '' D) '' (X : Set (Set A))) := by
  rw [scBangBang_apply, LowerSet.existsMap_def]
  rfl

/-- `scBangBang f X` is the least simplicial complex `Y` with `X ≤ scStarBang f Y`. -/
theorem scBangBang_isLeast (f : A → B) (X : LowerSet (Set A)) :
    IsLeast {Y : LowerSet (Set B) | X ≤ scStarBang f Y} (scBangBang f X) :=
  galois_isLeast_ge (gc_scBangBang_scStarBang f) X

/-- Membership in `scStarStar f X`: `C ∈ scStarStar f X ↔ f ⁻¹' C ∈ X`. -/
@[simp, grind =] theorem mem_scStarStar_iff (f : A → B) (X : LowerSet (Set A)) (C : Set B) :
    C ∈ scStarStar f X ↔ f ⁻¹' C ∈ X := Iff.rfl

/-- `scStarStar f X` is the greatest simplicial complex `Y` with `scStarBang f Y ≤ X`. -/
theorem scStarStar_isGreatest (f : A → B) (X : LowerSet (Set A)) :
    IsGreatest {Y : LowerSet (Set B) | scStarBang f Y ≤ X} (scStarStar f X) :=
  galois_isGreatest_le (gc_scStarBang_scStarStar f) X

/-- `scStarStar f X` is the least simplicial complex `Y` with `X ≤ scStarIBang f Y`. -/
theorem scStarStar_isLeast (f : A → B) (X : LowerSet (Set A)) :
    IsLeast {Y : LowerSet (Set B) | X ≤ scStarIBang f Y} (scStarStar f X) :=
  galois_isLeast_ge (gc_scStarStar_scStarIBang f) X

/-- Unconditional lower-closure presentation of `scStarStar f X` via `setCore` (repairing the
surjectivity omission in the second clause of the `f^{**}` characterization): `scStarStar f X` is
the lower closure generated by `setCore f '' X`. -/
theorem scStarStar_eq_lowerClosure_image_setCore (f : A → B) (X : LowerSet (Set A)) :
    scStarStar f X = lowerClosure (setCore f '' (X : Set (Set A))) := by
  rw [scStarStar_apply_eq_scIBangBang', scIBangBang'_apply, LowerSet.existsMap_def]

/-- When `f` is surjective, the carrier of `scStarStar f X` literally equals the direct image
`setCore f '' (X : Set (Set A))`. -/
theorem coe_scStarStar_eq_image_setCore_of_surjective {f : A → B} (hf : Function.Surjective f)
    (X : LowerSet (Set A)) :
    (scStarStar f X : Set (Set B)) = setCore f '' (X : Set (Set A)) := by
  ext C
  simp only [SetLike.mem_coe, mem_scStarStar_iff, Set.mem_image]
  constructor
  · intro hC
    exact ⟨f ⁻¹' C, hC, setCore_preimage_eq_of_surjective hf C⟩
  · rintro ⟨D, hD, rfl⟩
    exact X.lower ((gc_setStar_setCore f (setCore f D) D).mpr subset_rfl) hD

/-- Counterexample witnessing the missing surjectivity hypothesis in the `f`-core face
characterization of `scStarStar`: for `f := Fin.castSucc : Fin 1 → Fin 2` and
`X := (⊤ : LowerSet (Set (Fin 1)))`, `∅` is a face of `scStarStar f X` yet `∅ ∉ setCore f '' X`,
so `(scStarStar f X : Set (Set (Fin 2))) ≠ setCore f '' (X : Set (Set (Fin 1)))`. -/
theorem erratum1_scStarStar_not_image_setCore :
    let f : Fin 1 → Fin 2 := Fin.castSucc
    let X : LowerSet (Set (Fin 1)) := ⊤
    (∅ : Set (Fin 2)) ∈ scStarStar f X ∧
      (∅ : Set (Fin 2)) ∉ setCore f '' (X : Set (Set (Fin 1))) ∧
      (scStarStar f X : Set (Set (Fin 2))) ≠ setCore f '' (X : Set (Set (Fin 1))) := by
  intro f X
  have hmem : (∅ : Set (Fin 2)) ∈ scStarStar f X := by
    rw [mem_scStarStar_iff]
    exact trivial
  have hnotmem : (∅ : Set (Fin 2)) ∉ setCore f '' (X : Set (Set (Fin 1))) := by
    rintro ⟨D, _, hD⟩
    have h1 : (1 : Fin 2) ∈ setCore f D := by
      intro a ha
      have hval : (a : ℕ) = 1 := (Fin.val_castSucc a).symm.trans (congrArg Fin.val ha)
      exact absurd a.isLt (by omega)
    rw [hD] at h1
    exact h1
  refine ⟨hmem, hnotmem, fun heq ↦ hnotmem ?_⟩
  rw [← heq]
  exact hmem

/-- Membership in `scIBangIBang f X`:
`C ∈ scIBangIBang f X ↔ ∀ D : Set A, setCore f D = C → D ∈ X`. -/
@[simp, grind =] theorem mem_scIBangIBang_iff (f : A → B) (X : LowerSet (Set A)) (C : Set B) :
    C ∈ scIBangIBang f X ↔ ∀ D : Set A, setCore f D = C → D ∈ X := by
  rw [scIBangIBang_apply, LowerSet.mem_forallMap]
  constructor
  · intro h D hD
    exact h D hD.le
  · intro h D hDC
    by_contra hDX
    exact (forall_setCore_eq_mem_iff f X C).mp h D hDX hDC

/-- `scIBangIBang f X` is the greatest simplicial complex `Y` with `scStarIBang f Y ≤ X`. -/
theorem scIBangIBang_isGreatest (f : A → B) (X : LowerSet (Set A)) :
    IsGreatest {Y : LowerSet (Set B) | scStarIBang f Y ≤ X} (scIBangIBang f X) :=
  galois_isGreatest_le (gc_scStarIBang_scIBangIBang f) X

end ExplicitDescriptions

end Papers.arxiv_2603_06355
