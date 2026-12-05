module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Botur, Ivan Chajda, Helmut Länger,
   "Orthogonal adjointness in posets with $0$", arXiv:2608.29732,
   https://arxiv.org/abs/2608.29732. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.CompactPoset
public import Mathlib.Order.Concept
public import Mathlib.Order.Disjoint

/-!
# Orthogonality, Operators, and Orthogonal Adjointness in Posets with 0

Basic definitions and elementary theory of set orthogonality, orthogonal complements,
$\perp$-closed subsets, operators `PosetOp P := P → Set P`, and orthogonal adjointness in a
partially ordered set with bottom element (`[PartialOrder P] [OrderBot P]`), proven under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29732.SetOrth`, `Papers.arxiv_2608_29732.orthCompl`,
  `Papers.arxiv_2608_29732.orthCompl_eq_lowerPolar`, `Papers.arxiv_2608_29732.IsOrthClosed`,
  `Papers.arxiv_2608_29732.isOrthClosed_iff_isExtent`,
  `Papers.arxiv_2608_29732.orthCompl_maximalElements_eq`.
- `Papers.arxiv_2608_29732.PosetOp`, `Papers.arxiv_2608_29732.singletonOp`,
  `Papers.arxiv_2608_29732.zeroOp`, `Papers.arxiv_2608_29732.maxOp`,
  `Papers.arxiv_2608_29732.opImage`, `Papers.arxiv_2608_29732.opComp`,
  `Papers.arxiv_2608_29732.opPow`, `Papers.arxiv_2608_29732.opPreimage`.
- `Papers.arxiv_2608_29732.OrthogonallyAdjoint`,
  `Papers.arxiv_2608_29732.OrthogonallyAdjointMap`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_iff_opPreimage_orthCompl_eq`,
  `Papers.arxiv_2608_29732.exists_orthogonallyAdjointMap_iff`,
  `Papers.arxiv_2608_29732.existsUnique_orthogonallyAdjointMap_iff`,
  `Papers.arxiv_2608_29732.exists_orthogonallyAdjoint_iff`,
  `Papers.arxiv_2608_29732.OrthogonallyAdjoint.symm`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_chain4`,
  `Papers.arxiv_2608_29732.OrthogonallyAdjoint.comp`,
  `Papers.arxiv_2608_29732.OrthogonallyAdjoint.pow`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_of_le_of_le`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_maxOp_iff`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_doubleOrthCompl`.

## Source correspondence

`Bot_Cha_Lae_Orthogonal_adjointness.tex` (`arXiv:2608.29732`),
lines 99–209:

- Lines 99–111: `SetOrth`, `orthCompl`, `Order.maximalElements`, `PosetOp`, `singletonOp`, `maxOp`.
- Lines 113–124: `OrthogonallyAdjoint`, `orthogonallyAdjoint_iff_subset_orthCompl`, and
  `orthogonallyAdjoint_iff_singleton_subset_orthCompl` (equation `(1)`).
- Line 125: `orthogonallyAdjoint_zeroOp_self`, `eq_const_bot_of_orthogonallyAdjointMap_zero`, and
  `subset_singleton_bot_of_orthogonallyAdjoint_zeroOp`.
- Lines 127–131: `opPreimage` and `opPreimage_singletonOp`.
- Lines 135–152: `orthogonallyAdjoint_iff_opPreimage_orthCompl_eq`.
- Lines 156–162: `exists_orthogonallyAdjointMap_iff`, `existsUnique_orthogonallyAdjointMap_iff`,
  `exists_orthogonallyAdjoint_iff`.
- Lines 166–172: `orthCompl_maximalElements_eq`.
- Lines 176–209 (`\label{lem6}`, parts (i)–(vii)): `OrthogonallyAdjoint.symm`,
  `orthogonallyAdjoint_chain4`, `OrthogonallyAdjoint.comp`, `OrthogonallyAdjoint.pow`,
  `orthogonallyAdjoint_of_le_of_le`, `orthogonallyAdjoint_maxOp_iff`, and
  `orthogonallyAdjoint_doubleOrthCompl`.

## Formalization notes

In the existence and uniqueness theorem (lines 156–162), the statement writes $g \in Op(P)$ while
quantifying over $y \in P$ with $f^{-1}(x^\perp) = y^\perp$, whereas the preceding paragraph
(line 133) states that $g$ is a mapping $P \to P$. As written for $g \in Op(P)$, part (i) does not
match $\{y\}^\perp$ vs. general $Y^\perp$ (`exists_orthogonallyAdjoint_iff`), and part (ii) fails
unconditionally on every poset with $0$ (`not_existsUnique_orthogonallyAdjoint`) because changing
whether $0 \in g(x)$ leaves $(g(x))^\perp$ unchanged. Both `exists_orthogonallyAdjointMap_iff` and
`existsUnique_orthogonallyAdjointMap_iff` formalize the mapping version (`g : P → P`).
-/

public section

namespace Papers.arxiv_2608_29732

open Set

/-! ### Set orthogonality and orthogonal complements -/

section Orthogonality

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- Two subsets `A` and `B` of a poset with bottom are orthogonal (`A ⊥ B`) if every `x ∈ A` is
disjoint from every `y ∈ B`. -/
def SetOrth (A B : Set P) : Prop := ∀ x ∈ A, ∀ y ∈ B, Disjoint x y

theorem setOrth_def (A B : Set P) :
    SetOrth A B ↔ ∀ x ∈ A, ∀ y ∈ B, Disjoint x y := Iff.rfl

theorem setOrth_iff (A B : Set P) :
    SetOrth A B ↔ ∀ x ∈ A, ∀ y ∈ B, Disjoint x y := Iff.rfl

/-- In a poset with bottom `⊥`, two elements `x` and `y` are disjoint if and only if `⊥` is the
greatest lower bound of `{x, y}` (expressing `$x \wedge y = 0$` without assuming general meets). -/
theorem disjoint_iff_isGLB_bot (x y : P) :
    Disjoint x y ↔ IsGLB ({x, y} : Set P) ⊥ := by
  rw [isGLB_iff_le_iff]
  simp only [lowerBounds, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    mem_ofPred_eq, le_bot_iff]
  exact ⟨fun h z ↦ ⟨fun hz ↦ hz ▸ ⟨bot_le, bot_le⟩,
      fun ⟨hzx, hzy⟩ ↦ le_bot_iff.mp (h hzx hzy)⟩,
    fun h z hzx hzy ↦ le_bot_iff.mpr ((h z).mpr ⟨hzx, hzy⟩)⟩

/-- Characterization of `SetOrth A B` via greatest lower bounds `IsGLB {x, y} ⊥`. -/
theorem setOrth_iff_forall_isGLB_bot (A B : Set P) :
    SetOrth A B ↔ ∀ x ∈ A, ∀ y ∈ B, IsGLB ({x, y} : Set P) ⊥ := by
  simp only [setOrth_def, disjoint_iff_isGLB_bot]

/-- Set orthogonality is symmetric. -/
theorem SetOrth.symm {A B : Set P} (h : SetOrth A B) : SetOrth B A :=
  fun y hy x hx ↦ (h x hx y hy).symm

theorem setOrth_comm {A B : Set P} : SetOrth A B ↔ SetOrth B A :=
  ⟨SetOrth.symm, SetOrth.symm⟩

/-- Set orthogonality is antitone in both arguments. -/
theorem SetOrth.mono {A A' B B' : Set P} (hA : A' ⊆ A) (hB : B' ⊆ B) (h : SetOrth A B) :
    SetOrth A' B' :=
  fun x hx y hy ↦ h x (hA hx) y (hB hy)

theorem SetOrth.mono_left {A A' B : Set P} (hA : A' ⊆ A) (h : SetOrth A B) : SetOrth A' B :=
  h.mono hA Subset.rfl

theorem SetOrth.mono_right {A B B' : Set P} (hB : B' ⊆ B) (h : SetOrth A B) : SetOrth A B' :=
  h.mono Subset.rfl hB

@[simp, grind =] lemma setOrth_singleton_iff {x y : P} :
    SetOrth ({x} : Set P) {y} ↔ Disjoint x y := by
  simp [setOrth_def]

lemma setOrth_singleton_left {x : P} {B : Set P} :
    SetOrth ({x} : Set P) B ↔ ∀ y ∈ B, Disjoint x y := by
  simp [setOrth_def]

lemma setOrth_singleton_right {A : Set P} {y : P} :
    SetOrth A ({y} : Set P) ↔ ∀ x ∈ A, Disjoint x y := by
  simp [setOrth_def]

@[simp] lemma setOrth_empty_left (B : Set P) : SetOrth (∅ : Set P) B := by
  simp [setOrth_def]

@[simp] lemma setOrth_empty_right (A : Set P) : SetOrth A (∅ : Set P) := by
  simp [setOrth_def]

@[simp] lemma setOrth_bot_left (B : Set P) : SetOrth ({⊥} : Set P) B := by
  simp [setOrth_def]

@[simp] lemma setOrth_bot_right (A : Set P) : SetOrth A ({⊥} : Set P) := by
  simp [setOrth_def]

@[simp, grind =] lemma setOrth_iUnion_left {ι : Sort*} (A : ι → Set P) (B : Set P) :
    SetOrth (⋃ i, A i) B ↔ ∀ i, SetOrth (A i) B := by
  simp only [setOrth_def, mem_iUnion, forall_exists_index]
  exact ⟨fun h i x hx y hy ↦ h x i hx y hy, fun h x i hx y hy ↦ h i x hx y hy⟩

@[simp, grind =] lemma setOrth_iUnion_right {ι : Sort*} (A : Set P) (B : ι → Set P) :
    SetOrth A (⋃ i, B i) ↔ ∀ i, SetOrth A (B i) := by
  simp only [setOrth_comm (A := A), setOrth_iUnion_left]

lemma setOrth_biUnion_left {ι : Type*} (S : Set ι) (A : ι → Set P) (B : Set P) :
    SetOrth (⋃ i ∈ S, A i) B ↔ ∀ i ∈ S, SetOrth (A i) B := by
  simp

lemma setOrth_biUnion_right {ι : Type*} (A : Set P) (S : Set ι) (B : ι → Set P) :
    SetOrth A (⋃ i ∈ S, B i) ↔ ∀ i ∈ S, SetOrth A (B i) := by
  simp

/-- The orthogonal complement `A^⊥` of a subset `A` of a poset with bottom. -/
def orthCompl (A : Set P) : Set P := {x : P | SetOrth {x} A}

theorem orthCompl_def (A : Set P) : orthCompl A = {x : P | SetOrth {x} A} := by rfl

@[simp, grind =] lemma mem_orthCompl_iff {A : Set P} {x : P} :
    x ∈ orthCompl A ↔ ∀ y ∈ A, Disjoint x y := by
  simp [orthCompl_def, setOrth_def]

theorem mem_orthCompl_iff_setOrth {A : Set P} {x : P} :
    x ∈ orthCompl A ↔ SetOrth {x} A := Iff.rfl

/-- Bridge to Mathlib's formal concept analysis: `orthCompl A` equals `lowerPolar Disjoint A`. -/
theorem orthCompl_eq_lowerPolar (A : Set P) :
    orthCompl A = lowerPolar (Disjoint : P → P → Prop) A := by
  ext x
  simp [mem_lowerPolar_iff]

theorem subset_orthCompl_iff {A B : Set P} : A ⊆ orthCompl B ↔ SetOrth A B :=
  ⟨fun h _ hx y hy ↦ mem_orthCompl_iff.mp (h hx) y hy,
    fun h _ hx ↦ mem_orthCompl_iff.mpr fun y hy ↦ h _ hx y hy⟩

theorem subset_orthCompl_comm {A B : Set P} : A ⊆ orthCompl B ↔ B ⊆ orthCompl A := by
  simp only [subset_orthCompl_iff, setOrth_comm]

@[simp, grind =] lemma orthCompl_empty : orthCompl (∅ : Set P) = Set.univ := by
  ext; simp

@[simp, grind =] lemma orthCompl_singleton_bot : orthCompl ({⊥} : Set P) = Set.univ := by
  ext; simp

@[simp] lemma orthCompl_univ : orthCompl (Set.univ : Set P) = {⊥} := by
  ext x
  simp only [mem_orthCompl_iff, mem_univ, forall_true_left, mem_singleton_iff]
  exact ⟨fun h ↦ disjoint_self.mp (h x), fun hx y ↦ hx ▸ disjoint_bot_left⟩

theorem orthCompl_insert_bot (A : Set P) : orthCompl (insert ⊥ A) = orthCompl A := by
  ext; simp

theorem orthCompl_sdiff_singleton_bot (A : Set P) : orthCompl (A \ {⊥}) = orthCompl A := by
  ext x
  simp only [mem_orthCompl_iff, mem_sdiff, mem_singleton_iff]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ h y hy.1⟩
  by_cases hy0 : y = ⊥
  · simp [hy0]
  · exact h y ⟨hy, hy0⟩

/-- Orthogonal complementation is antitone with respect to set inclusion. -/
theorem orthCompl_anti : Antitone (orthCompl : Set P → Set P) :=
  fun _ _ h _ hx ↦ mem_orthCompl_iff.mpr fun y hy ↦ mem_orthCompl_iff.mp hx y (h hy)

/-- Every subset is contained in its double orthogonal complement. -/
theorem subset_orthCompl_orthCompl (A : Set P) : A ⊆ orthCompl (orthCompl A) :=
  subset_orthCompl_comm.mp Subset.rfl

@[simp, grind =] lemma orthCompl_orthCompl_orthCompl (A : Set P) :
    orthCompl (orthCompl (orthCompl A)) = orthCompl A :=
  Subset.antisymm (orthCompl_anti (subset_orthCompl_orthCompl A))
    (subset_orthCompl_orthCompl (orthCompl A))

/-- Every orthogonal complement is a lower set. -/
theorem isLowerSet_orthCompl (A : Set P) : IsLowerSet (orthCompl A) :=
  fun _ _ hxy hy ↦ mem_orthCompl_iff.mpr fun z hz ↦ (mem_orthCompl_iff.mp hy z hz).mono_left hxy

/-- The bottom element belongs to every orthogonal complement. -/
theorem bot_mem_orthCompl (A : Set P) : ⊥ ∈ orthCompl A := by
  simp

/-- A subset `A` of a poset with bottom is `⊥`-closed if `orthCompl (orthCompl A) = A`. -/
def IsOrthClosed (A : Set P) : Prop := orthCompl (orthCompl A) = A

theorem isOrthClosed_def (A : Set P) :
    IsOrthClosed A ↔ orthCompl (orthCompl A) = A := Iff.rfl

theorem isOrthClosed_iff (A : Set P) :
    IsOrthClosed A ↔ orthCompl (orthCompl A) = A := Iff.rfl

/-- Bridge to Mathlib's concept extents: `IsOrthClosed A` iff `A` is an extent of `Disjoint`. -/
theorem isOrthClosed_iff_isExtent (A : Set P) :
    IsOrthClosed A ↔ Order.IsExtent (Disjoint : P → P → Prop) A := by
  have hswap : Function.swap (Disjoint : P → P → Prop) = Disjoint := by
    funext x y; exact propext disjoint_comm
  have hup : upperPolar (Disjoint : P → P → Prop) A = orthCompl A := by
    rw [← lowerPolar_swap, hswap, orthCompl_eq_lowerPolar]
  rw [Order.isExtent_iff, hup, ← orthCompl_eq_lowerPolar, isOrthClosed_def]

/-- A subset is `⊥`-closed if and only if it is the orthogonal complement of some subset. -/
theorem isOrthClosed_iff_exists_orthCompl (A : Set P) :
    IsOrthClosed A ↔ ∃ B : Set P, orthCompl B = A := by
  refine ⟨fun h ↦ ⟨orthCompl A, h⟩, ?_⟩
  rintro ⟨B, rfl⟩
  exact orthCompl_orthCompl_orthCompl B

@[simp] lemma isOrthClosed_orthCompl (A : Set P) : IsOrthClosed (orthCompl A) :=
  orthCompl_orthCompl_orthCompl A

/-- Under the ascending chain condition, the orthogonal complement of the maximal elements of `A`
equals the orthogonal complement of `A`. -/
theorem orthCompl_maximalElements_eq [WellFoundedGT P] (A : Set P) :
    orthCompl (Order.maximalElements A) = orthCompl A := by
  refine Subset.antisymm (fun b hb ↦ mem_orthCompl_iff.mpr fun a ha ↦ ?_)
    (orthCompl_anti fun _ h ↦ h.1)
  obtain ⟨c, hc, hac⟩ := Order.exists_le_mem_maximalElements_of_wellFoundedGT ha
  exact (mem_orthCompl_iff.mp hb c hc).mono_right hac

theorem setOrth_maximalElements_left_iff [WellFoundedGT P] {A B : Set P} :
    SetOrth (Order.maximalElements A) B ↔ SetOrth A B := by
  rw [setOrth_comm, setOrth_comm (A := A), ← subset_orthCompl_iff, ← subset_orthCompl_iff,
    orthCompl_maximalElements_eq]

theorem setOrth_maximalElements_right_iff [WellFoundedGT P] {A B : Set P} :
    SetOrth A (Order.maximalElements B) ↔ SetOrth A B := by
  rw [← subset_orthCompl_iff, orthCompl_maximalElements_eq, subset_orthCompl_iff]

end Orthogonality

/-! ### Operators on a poset with 0 -/

section Operators

/-- Set-valued operators on a poset `P`, ordered pointwise by subset inclusion
(`Pi.instPartialOrder`). -/
abbrev PosetOp (P : Type*) := P → Set P

theorem posetOp_le_iff {P : Type*} {f g : PosetOp P} :
    f ≤ g ↔ ∀ x : P, f x ⊆ g x := Iff.rfl

/-- Embed a single-valued mapping `P → P` as a singleton-valued operator in `PosetOp P`. -/
def singletonOp {P : Type*} (f : P → P) : PosetOp P := fun x ↦ {f x}

theorem singletonOp_def {P : Type*} (f : P → P) :
    singletonOp f = fun x ↦ {f x} := by rfl

@[simp, grind =] lemma singletonOp_apply {P : Type*} (f : P → P) (x : P) :
    singletonOp f x = {f x} := by rfl

theorem singletonOp_injective {P : Type*} :
    Function.Injective (singletonOp : (P → P) → PosetOp P) := by
  intro f g h
  funext x
  exact singleton_injective (congrFun h x)

/-- The constant zero operator `x ↦ {⊥}` on a poset with bottom. -/
def zeroOp (P : Type*) [LE P] [OrderBot P] : PosetOp P := fun _ ↦ {⊥}

theorem zeroOp_def (P : Type*) [LE P] [OrderBot P] :
    zeroOp P = fun _ ↦ ({⊥} : Set P) := by rfl

@[simp, grind =] lemma zeroOp_apply (P : Type*) [LE P] [OrderBot P] (x : P) :
    zeroOp P x = ({⊥} : Set P) := by rfl

/-- The operator sending `x` to the maximal elements of `f x`. -/
def maxOp {P : Type*} [PartialOrder P] (f : PosetOp P) : PosetOp P :=
  fun x ↦ Order.maximalElements (f x)

theorem maxOp_def {P : Type*} [PartialOrder P] (f : PosetOp P) :
    maxOp f = fun x ↦ Order.maximalElements (f x) := by rfl

@[simp, grind =] lemma maxOp_apply {P : Type*} [PartialOrder P] (f : PosetOp P) (x : P) :
    maxOp f x = Order.maximalElements (f x) := by rfl

/-- Image of a subset `S` under an operator `f : PosetOp P`, given by `⋃ x ∈ S, f x`. -/
def opImage {P : Type*} (f : PosetOp P) (S : Set P) : Set P := ⋃ x ∈ S, f x

theorem opImage_def {P : Type*} (f : PosetOp P) (S : Set P) :
    opImage f S = ⋃ x ∈ S, f x := by rfl

@[simp, grind =] lemma mem_opImage_iff {P : Type*} {f : PosetOp P} {S : Set P} {y : P} :
    y ∈ opImage f S ↔ ∃ x ∈ S, y ∈ f x := by
  simp [opImage_def]

@[simp] lemma opImage_singleton {P : Type*} (f : PosetOp P) (x : P) :
    opImage f {x} = f x := by
  ext y; simp

@[simp] lemma opImage_empty {P : Type*} (f : PosetOp P) :
    opImage f ∅ = ∅ := by
  ext y; simp

/-- Composition of operators on `P`: `(opComp f g) x = ⋃ y ∈ g x, f y`. -/
def opComp {P : Type*} (f g : PosetOp P) : PosetOp P := fun x ↦ opImage f (g x)

theorem opComp_def {P : Type*} (f g : PosetOp P) :
    opComp f g = fun x ↦ opImage f (g x) := by rfl

@[simp, grind =] lemma opComp_apply {P : Type*} (f g : PosetOp P) (x : P) :
    opComp f g x = opImage f (g x) := by rfl

theorem opComp_assoc {P : Type*} (f g h : PosetOp P) :
    opComp (opComp f g) h = opComp f (opComp g h) := by
  funext x
  ext z
  simp only [opComp_apply, mem_opImage_iff]
  exact ⟨fun ⟨y, hy, w, hw, hz⟩ ↦ ⟨w, ⟨y, hy, hw⟩, hz⟩,
    fun ⟨w, ⟨y, hy, hw⟩, hz⟩ ↦ ⟨y, hy, w, hw, hz⟩⟩

@[simp] lemma opComp_singletonOp_id {P : Type*} (f : PosetOp P) :
    opComp f (singletonOp id) = f := by
  funext x; simp

@[simp] lemma singletonOp_id_opComp {P : Type*} (f : PosetOp P) :
    opComp (singletonOp id) f = f := by
  funext x; ext y; simp

theorem opComp_singletonOp {P : Type*} (f g : P → P) :
    opComp (singletonOp f) (singletonOp g) = singletonOp (f ∘ g) := by
  funext x; simp

/-- Natural-number powers of an operator `f : PosetOp P`, with `opPow f 0 = singletonOp id` and
`opPow f (n + 1) = opComp f (opPow f n)`. -/
def opPow {P : Type*} (f : PosetOp P) : ℕ → PosetOp P
  | 0 => singletonOp id
  | n + 1 => opComp f (opPow f n)

@[simp, grind =] lemma opPow_zero {P : Type*} (f : PosetOp P) :
    opPow f 0 = singletonOp id := by rfl

lemma opPow_succ {P : Type*} (f : PosetOp P) (n : ℕ) :
    opPow f (n + 1) = opComp f (opPow f n) := by rfl

@[simp, grind =] lemma opPow_one {P : Type*} (f : PosetOp P) : opPow f 1 = f := by
  rw [opPow_succ, opPow_zero, opComp_singletonOp_id]

theorem opComp_opPow_comm {P : Type*} (f : PosetOp P) (n : ℕ) :
    opComp f (opPow f n) = opComp (opPow f n) f := by
  induction n with
  | zero => simp
  | succ n ih => rw [opPow_succ, opComp_assoc, ← ih, ← opComp_assoc]

/-- Preimage of a subset `A` under an operator `f : PosetOp P`: `{x | f x ⊆ A}`. -/
def opPreimage {P : Type*} (f : PosetOp P) (A : Set P) : Set P := {x | f x ⊆ A}

theorem opPreimage_def {P : Type*} (f : PosetOp P) (A : Set P) :
    opPreimage f A = {x | f x ⊆ A} := by rfl

@[simp, grind =] lemma mem_opPreimage_iff {P : Type*} {f : PosetOp P} {A : Set P} {x : P} :
    x ∈ opPreimage f A ↔ f x ⊆ A := Iff.rfl

@[simp, grind =] lemma opPreimage_singletonOp {P : Type*} (f : P → P) (A : Set P) :
    opPreimage (singletonOp f) A = f ⁻¹' A := by
  ext x; simp

end Operators

/-! ### Orthogonal adjointness -/

section OrthogonalAdjointness

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- Two operators `f` and `g` on a poset with bottom are orthogonally adjoint if
`SetOrth (f x) {y} ↔ SetOrth {x} (g y)` for all `x, y : P`. -/
def OrthogonallyAdjoint (f g : PosetOp P) : Prop :=
  ∀ x y : P, SetOrth (f x) {y} ↔ SetOrth {x} (g y)

theorem orthogonallyAdjoint_def (f g : PosetOp P) :
    OrthogonallyAdjoint f g ↔ ∀ x y : P, SetOrth (f x) {y} ↔ SetOrth {x} (g y) := Iff.rfl

theorem orthogonallyAdjoint_iff (f g : PosetOp P) :
    OrthogonallyAdjoint f g ↔ ∀ x y : P, SetOrth (f x) {y} ↔ SetOrth {x} (g y) := Iff.rfl

theorem orthogonallyAdjoint_iff_subset_orthCompl (f g : PosetOp P) :
    OrthogonallyAdjoint f g ↔ ∀ x y : P, f x ⊆ orthCompl {y} ↔ g y ⊆ orthCompl {x} := by
  simp only [orthogonallyAdjoint_def, subset_orthCompl_iff, setOrth_comm (A := g _)]

theorem orthogonallyAdjoint_iff_singleton_subset_orthCompl (f g : PosetOp P) :
    OrthogonallyAdjoint f g ↔ ∀ x y : P, {y} ⊆ orthCompl (f x) ↔ {x} ⊆ orthCompl (g y) := by
  simp only [orthogonallyAdjoint_def, subset_orthCompl_iff, setOrth_comm (B := f _)]

theorem orthogonallyAdjoint_iff_mem_orthCompl (f g : PosetOp P) :
    OrthogonallyAdjoint f g ↔ ∀ x y : P, y ∈ orthCompl (f x) ↔ x ∈ orthCompl (g y) := by
  simp only [orthogonallyAdjoint_iff_singleton_subset_orthCompl, singleton_subset_iff]

/-- Single-valued mappings `f, g : P → P` are orthogonally adjoint if their associated singleton
operators are orthogonally adjoint. -/
abbrev OrthogonallyAdjointMap (f g : P → P) : Prop :=
  OrthogonallyAdjoint (singletonOp f) (singletonOp g)

theorem orthogonallyAdjointMap_iff (f g : P → P) :
    OrthogonallyAdjointMap f g ↔ ∀ x y : P, Disjoint (f x) y ↔ Disjoint x (g y) := by
  simp [OrthogonallyAdjointMap, orthogonallyAdjoint_def]

/-- The constant zero operator is orthogonally adjoint to itself. -/
theorem orthogonallyAdjoint_zeroOp_self :
    OrthogonallyAdjoint (zeroOp P) (zeroOp P) := by
  intro x y
  simp

/-- The constant bottom mapping `x ↦ ⊥` is orthogonally adjoint to itself. -/
theorem orthogonallyAdjointMap_const_bot_self :
    OrthogonallyAdjointMap (fun _ : P ↦ ⊥) (fun _ : P ↦ ⊥) :=
  orthogonallyAdjoint_zeroOp_self

/-- Any mapping `f : P → P` orthogonally adjoint to the constant bottom mapping is identically
bottom. -/
theorem eq_const_bot_of_orthogonallyAdjointMap_zero {f : P → P}
    (h : OrthogonallyAdjointMap f (fun _ ↦ ⊥)) : f = fun _ ↦ ⊥ := by
  funext x
  have hx : Disjoint (f x) (f x) ↔ Disjoint x ⊥ :=
    (orthogonallyAdjointMap_iff f (fun _ ↦ ⊥)).mp h x (f x)
  exact disjoint_self.mp (hx.mpr disjoint_bot_right)

/-- Any operator `f : PosetOp P` orthogonally adjoint to `zeroOp P` takes values inside `{⊥}`. -/
theorem subset_singleton_bot_of_orthogonallyAdjoint_zeroOp {f : PosetOp P}
    (h : OrthogonallyAdjoint f (zeroOp P)) (x : P) : f x ⊆ {⊥} := by
  intro y hy
  have hyx : SetOrth (f x) {y} := (h x y).mpr (by simp)
  exact mem_singleton_iff.mpr (disjoint_self.mp (hyx y hy y rfl))

/-- Preimage characterization of orthogonal adjointness: `OrthogonallyAdjoint f g` holds iff
`opPreimage f (orthCompl {x}) = orthCompl (g x)` for all `x : P`. -/
theorem orthogonallyAdjoint_iff_opPreimage_orthCompl_eq (f g : PosetOp P) :
    OrthogonallyAdjoint f g ↔ ∀ x : P, opPreimage f (orthCompl {x}) = orthCompl (g x) := by
  rw [orthogonallyAdjoint_iff_subset_orthCompl]
  refine ⟨fun h x ↦ ?_, fun h x y ↦ ?_⟩
  · ext y
    simpa [subset_orthCompl_comm] using h y x
  · have hx : x ∈ opPreimage f (orthCompl {y}) ↔ x ∈ orthCompl (g y) := by rw [h y]
    simpa [subset_orthCompl_comm] using hx

/-- Existence of a single-valued mapping `g : P → P` orthogonally adjoint to a given operator
`f`. -/
theorem exists_orthogonallyAdjointMap_iff (f : PosetOp P) :
    (∃ g : P → P, OrthogonallyAdjoint f (singletonOp g)) ↔
      ∀ x : P, ∃ y : P, opPreimage f (orthCompl {x}) = orthCompl {y} := by
  constructor
  · rintro ⟨g, hg⟩ x
    exact ⟨g x, by simpa using (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f _).mp hg x⟩
  · intro h
    refine ⟨fun x ↦ (h x).choose,
      (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f _).mpr fun x ↦ ?_⟩
    simpa using (h x).choose_spec

/-- Uniqueness of a single-valued mapping `g : P → P` orthogonally adjoint to a given operator
`f`. -/
theorem existsUnique_orthogonallyAdjointMap_iff (f : PosetOp P) :
    (∃! g : P → P, OrthogonallyAdjoint f (singletonOp g)) ↔
      ∀ x : P, ∃! y : P, opPreimage f (orthCompl {x}) = orthCompl {y} := by
  constructor
  · rintro ⟨g, hg, huniq⟩ x
    refine ⟨g x, ?_, fun y hy ↦ ?_⟩
    · simpa using (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f (singletonOp g)).mp hg x
    · classical
      let g' : P → P := fun z ↦ if z = x then y else g z
      have hg' : OrthogonallyAdjoint f (singletonOp g') := by
        rw [orthogonallyAdjoint_iff_opPreimage_orthCompl_eq]
        intro z
        by_cases hzx : z = x
        · subst hzx
          simpa [g'] using hy
        · simpa [g', hzx] using
            (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f (singletonOp g)).mp hg z
      have heq : g' = g := huniq g' hg'
      simpa [g'] using congrFun heq x
  · intro h
    refine ⟨fun x ↦ (h x).choose,
      (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f _).mpr fun x ↦ ?_,
      fun g' hg' ↦ funext fun x ↦ ?_⟩
    · simpa using (h x).choose_spec.1
    · refine (h x).choose_spec.2 (g' x) ?_
      simpa using
        (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f (singletonOp g')).mp hg' x

/-- Existence of a single-valued mapping `g : P → P` orthogonally adjoint to a mapping
`f : P → P`. -/
theorem exists_orthogonallyAdjointMap_of_fun_iff (f : P → P) :
    (∃ g : P → P, OrthogonallyAdjointMap f g) ↔
      ∀ x : P, ∃ y : P, f ⁻¹' orthCompl {x} = orthCompl {y} := by
  simpa only [OrthogonallyAdjointMap, opPreimage_singletonOp] using
    exists_orthogonallyAdjointMap_iff (singletonOp f)

/-- Uniqueness of a single-valued mapping `g : P → P` orthogonally adjoint to a mapping
`f : P → P`. -/
theorem existsUnique_orthogonallyAdjointMap_of_fun_iff (f : P → P) :
    (∃! g : P → P, OrthogonallyAdjointMap f g) ↔
      ∀ x : P, ∃! y : P, f ⁻¹' orthCompl {x} = orthCompl {y} := by
  simpa only [OrthogonallyAdjointMap, opPreimage_singletonOp] using
    existsUnique_orthogonallyAdjointMap_iff (singletonOp f)

/-- Existence of a set-valued operator `g : PosetOp P` orthogonally adjoint to `f : PosetOp P`. -/
theorem exists_orthogonallyAdjoint_iff (f : PosetOp P) :
    (∃ g : PosetOp P, OrthogonallyAdjoint f g) ↔
      ∀ x : P, ∃ Y : Set P, opPreimage f (orthCompl {x}) = orthCompl Y := by
  constructor
  · rintro ⟨g, hg⟩ x
    exact ⟨g x, (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f g).mp hg x⟩
  · intro h
    exact ⟨fun x ↦ (h x).choose,
      (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f _).mpr fun x ↦ (h x).choose_spec⟩

/-- No operator `f : PosetOp P` admits a unique orthogonally adjoint operator in `PosetOp P`,
since toggling membership of `⊥` in `g x` preserves `orthCompl (g x)`. -/
theorem not_existsUnique_orthogonallyAdjoint (f : PosetOp P) :
    ¬ ∃! g : PosetOp P, OrthogonallyAdjoint f g := by
  classical
  rintro ⟨g, hg, huniq⟩
  let g' : PosetOp P := fun x ↦ if ⊥ ∈ g x then g x \ {⊥} else insert ⊥ (g x)
  have hcompl : ∀ x : P, orthCompl (g' x) = orthCompl (g x) := fun x ↦ by
    by_cases h0 : ⊥ ∈ g x
    · simp only [g', h0, ↓reduceIte, orthCompl_sdiff_singleton_bot]
    · simp only [g', h0, ↓reduceIte, orthCompl_insert_bot]
  have hg' : OrthogonallyAdjoint f g' := by
    rw [orthogonallyAdjoint_iff_opPreimage_orthCompl_eq]
    intro x
    rw [hcompl x]
    exact (orthogonallyAdjoint_iff_opPreimage_orthCompl_eq f g).mp hg x
  have heq : g' ⊥ = g ⊥ := congrFun (huniq g' hg') ⊥
  by_cases h0 : ⊥ ∈ g ⊥
  · have hmem : ⊥ ∈ g' ⊥ := heq ▸ h0
    simp [g', h0] at hmem
  · have hmem : ⊥ ∈ g' ⊥ := by simp [g', h0]
    exact h0 (heq ▸ hmem)

/-- Symmetry of orthogonal adjointness. -/
theorem OrthogonallyAdjoint.symm {f g : PosetOp P} (h : OrthogonallyAdjoint f g) :
    OrthogonallyAdjoint g f :=
  fun x y ↦ (setOrth_comm.trans (h y x).symm).trans setOrth_comm

theorem orthogonallyAdjoint_comm {f g : PosetOp P} :
    OrthogonallyAdjoint f g ↔ OrthogonallyAdjoint g f :=
  ⟨OrthogonallyAdjoint.symm, OrthogonallyAdjoint.symm⟩

/-- Length-3 alternating chain property for orthogonal adjointness:
`f ~ g ~ h ~ F` implies `f ~ F`. -/
theorem orthogonallyAdjoint_chain4 {f g h F : PosetOp P}
    (hfg : OrthogonallyAdjoint f g) (hgh : OrthogonallyAdjoint g h)
    (hhF : OrthogonallyAdjoint h F) : OrthogonallyAdjoint f F := by
  intro a b
  calc SetOrth (f a) {b}
      ↔ SetOrth {a} (g b) := hfg a b
    _ ↔ SetOrth (g b) {a} := setOrth_comm
    _ ↔ SetOrth {b} (h a) := hgh b a
    _ ↔ SetOrth (h a) {b} := setOrth_comm
    _ ↔ SetOrth {a} (F b) := hhF a b

/-- Contravariant composition of orthogonally adjoint operators:
`f ~ g` and `F ~ G` imply `opComp f F ~ opComp G g`. -/
theorem OrthogonallyAdjoint.comp {f g F G : PosetOp P}
    (hfg : OrthogonallyAdjoint f g) (hFG : OrthogonallyAdjoint F G) :
    OrthogonallyAdjoint (opComp f F) (opComp G g) := by
  intro a b
  calc SetOrth (opComp f F a) {b}
      ↔ ∀ y ∈ F a, SetOrth (f y) {b} := by
        simp [opComp_apply, opImage_def]
    _ ↔ ∀ y ∈ F a, SetOrth {y} (g b) :=
        forall₂_congr fun y _ ↦ hfg y b
    _ ↔ SetOrth (F a) (g b) := by
        simp [setOrth_def]
    _ ↔ ∀ z ∈ g b, SetOrth (F a) {z} := by
        simp only [setOrth_def, mem_singleton_iff, forall_eq]
        exact ⟨fun h z hz x hx ↦ h x hx z hz, fun h x hx z hz ↦ h z hz x hx⟩
    _ ↔ ∀ z ∈ g b, SetOrth {a} (G z) :=
        forall₂_congr fun z _ ↦ hFG a z
    _ ↔ SetOrth {a} (opComp G g b) := by
        simp [opComp_apply, opImage_def]

/-- Positive powers preserve orthogonal adjointness. -/
theorem OrthogonallyAdjoint.pow {f g : PosetOp P} (h : OrthogonallyAdjoint f g) :
    ∀ n : ℕ, 1 ≤ n → OrthogonallyAdjoint (opPow f n) (opPow g n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [opPow_succ, opPow_succ, opComp_opPow_comm g k]
    exact h.comp ih

/-- Sandwiching property: if `f ≤ g ≤ h` with `f ~ F` and `h ~ F`, then `g ~ F`. -/
theorem orthogonallyAdjoint_of_le_of_le {f g h F : PosetOp P}
    (hfg : f ≤ g) (hgh : g ≤ h) (hfF : OrthogonallyAdjoint f F)
    (hhF : OrthogonallyAdjoint h F) : OrthogonallyAdjoint g F := by
  intro a b
  refine ⟨fun hga ↦ ?_, fun haF ↦ ?_⟩
  · exact (hfF a b).mp (hga.mono_left (hfg a))
  · exact ((hhF a b).mpr haF).mono_left (hgh a)

/-- Under the ascending chain condition, `f` is orthogonally adjoint to `g` if and only if
`maxOp f` is orthogonally adjoint to `g`. -/
theorem orthogonallyAdjoint_maxOp_iff [WellFoundedGT P] (f g : PosetOp P) :
    OrthogonallyAdjoint f g ↔ OrthogonallyAdjoint (maxOp f) g := by
  simp only [orthogonallyAdjoint_iff_opPreimage_orthCompl_eq]
  refine forall_congr' fun x ↦ ?_
  have hpre : opPreimage (maxOp f) (orthCompl {x}) = opPreimage f (orthCompl {x}) := by
    ext y
    simp only [mem_opPreimage_iff, maxOp_apply, subset_orthCompl_iff,
      setOrth_maximalElements_left_iff]
  rw [hpre]

/-- The double orthogonal complement operator `x ↦ orthCompl (orthCompl {x})` is orthogonally
adjoint to itself. -/
theorem orthogonallyAdjoint_doubleOrthCompl :
    OrthogonallyAdjoint (fun x : P ↦ orthCompl (orthCompl {x}))
      (fun x : P ↦ orthCompl (orthCompl {x})) := by
  rw [orthogonallyAdjoint_iff_subset_orthCompl]
  intro a b
  conv_lhs => rw [subset_orthCompl_comm, orthCompl_orthCompl_orthCompl, subset_orthCompl_comm]
  conv_rhs => rw [subset_orthCompl_comm, orthCompl_orthCompl_orthCompl]

end OrthogonalAdjointness

end Papers.arxiv_2608_29732
