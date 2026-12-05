module

public import Papers.arxiv_2608_08992.FreeNearring
public import Papers.arxiv_2608_08992.FreeUnitalNearring
public import Papers.arxiv_2608_08992.SemigroupLeftZeroCoprod

/-!
# Free Product (Coproduct) of Right Nearrings

Construction and universal property of the free product (categorical coproduct)
`NearringCoprod A B` of two (not necessarily zero-symmetric or additively commutative) right
nearrings `A` and `B`, formalizing Section 3 (`lines 565–706`) of Stefan Veldsman, *Free nearrings*
(`arXiv:2608.08992v1`, `Free_nearrings.tex`).

Given right nearrings `A` and `B`, Section 3 first forms the coproduct $R = A *_0 B$
(`SemigroupLeftZeroCoprod A B`) in the category of semigroups with left zero, equips $R$ with the
partial addition inherited from $A$ and $B$, and builds the free product of $A$ and $B$ over $R$.
We establish both the concrete statement-discrepancy counterexamples for the unquotiented
formulation of `lines 615–652` and the repaired quotient construction `NearringCoprod A B` on
`FreeNearring (SemigroupLeftZeroCoprod A B)`, proving its universal property, injectivity and
zero-intersection of the canonical embeddings `inl` and `inr`, induced subnearring equivalences,
symmetry `NearringCoprod A B ≃ₙᵣ NearringCoprod B A`, and a joint intended-domain benchmark on
non-abelian, non-zero-symmetric right nearrings over `Additive (Equiv.Perm (Fin 3))`.

## Main declarations

- **Statement-discrepancy witnesses on unquotiented $R^-$, $B_0$, and $B_1$** (`lines 615–652`):
  - `NearringCoprod.MixedWord`, `NearringCoprod.UnamendedCoprodB0`, `NearringCoprod.rToCoprodB0`,
    `NearringCoprod.rToCoprodB0_injective`, `NearringCoprod.UnamendedCoprodC0`,
    `NearringCoprod.UnamendedCoprodD0`, `NearringCoprod.UnamendedCoprodB1`: unquotiented
    $B_0 = (A *_+ B) *_+ \mathrm{Fg}(R \setminus (A \cup B))$ and $B_1 = B_0 *_+ \mathrm{Fg}(D_0)$.
  - `NearringCoprod.unamended_neg_overlap_zmod3`,
    `NearringCoprod.unamended_right_distrib_B0_int`,
    `NearringCoprod.unamended_right_distrib_B1_int`: concrete counterexamples on `ZMod 3` and `ℤ`.
- **Repaired free product `NearringCoprod A B`** (`lines 626–706`):
  - `NearringCoprod.CoprodRel`, `NearringCoprod.coprodRingCon`, `NearringCoprod`,
    `NearringCoprod.instNearring`: congruence quotient of
    `FreeNearring (SemigroupLeftZeroCoprod A B)` imposing $0_R = 0$, $R$-multiplication, and
    summand additions of $A$ and $B$.
  - `NearringCoprod.ofR`, `NearringCoprod.inl`, `NearringCoprod.inr`: canonical morphisms from $R$,
    $A$, and $B$ into `NearringCoprod A B`.
  - `NearringCoprod.lift`, `NearringCoprod.lift_inl`, `NearringCoprod.lift_inr`,
    `NearringCoprod.lift_comp_inl`, `NearringCoprod.lift_comp_inr`, `NearringCoprod.hom_ext`,
    `NearringCoprod.lift_unique`, `NearringCoprod.liftEquiv`: categorical coproduct universal
    property in the variety of right nearrings.
  - `NearringCoprod.inl_injective`, `NearringCoprod.inr_injective`,
    `NearringCoprod.range_inl_inter_range_inr`, `NearringCoprod.leftSubnearring`,
    `NearringCoprod.equivLeftSubnearring`, `NearringCoprod.rightSubnearring`,
    `NearringCoprod.equivRightSubnearring`, `NearringCoprod.commEquiv`: injectivity, `{0}`-overlap,
    subnearring embeddings, and symmetry equivalence.
- **Intended-domain benchmark on `Additive (Equiv.Perm (Fin 3))`**:
  - `NearringCoprod.Perm3Add`, `NearringCoprod.noncomm_add_perm3_coprod`,
    `NearringCoprod.not_isZeroSymmetric_perm3_coprod`,
    `NearringCoprod.not_leftDistribClass_perm3_coprod`,
    `NearringCoprod.intended_domain_benchmark_perm3`: joint inhabitation and non-vacuity on
    non-abelian, non-zero-symmetric, non-left-distributive right nearrings.

## Source correspondence

- `Free_nearrings.tex` (`arXiv:2608.08992v1`):
  - Section 3 (`lines 598–652`, partial addition on $R = A *_0 B$, formal negatives $R^-$, base
    group $B_0 = \mathrm{Fg}(R, +)$, and nearring structure on the resulting coproduct):
    `NearringCoprod.UnamendedCoprodB0`, `NearringCoprod.rToCoprodB0`,
    `NearringCoprod.UnamendedCoprodB1`, `NearringCoprod.CoprodRel`, `NearringCoprod.coprodRingCon`,
    `NearringCoprod`, `NearringCoprod.instNearring`.
  - Section 3 (`lines 654–659`, canonical injective nearring homomorphisms $\iota_A : A \to A * B$
    and $\iota_B : B \to A * B$): `NearringCoprod.ofR`, `NearringCoprod.inl`, `NearringCoprod.inr`,
    `NearringCoprod.inl_injective`, `NearringCoprod.inr_injective`,
    `NearringCoprod.range_inl_inter_range_inr`, `NearringCoprod.leftSubnearring`,
    `NearringCoprod.equivLeftSubnearring`, `NearringCoprod.rightSubnearring`,
    `NearringCoprod.equivRightSubnearring`, `NearringCoprod.commEquiv`.
  - Section 3 (`lines 659–706`, unique nearring homomorphism $f : A * B \to N$ extending
    $f_A : A \to N$ and $f_B : B \to N$ with $f \circ \iota_A = f_A$ and $f \circ \iota_B = f_B$):
    `NearringCoprod.lift`, `NearringCoprod.lift_inl`, `NearringCoprod.lift_inr`,
    `NearringCoprod.lift_comp_inl`, `NearringCoprod.lift_comp_inr`, `NearringCoprod.hom_ext`,
    `NearringCoprod.lift_unique`, `NearringCoprod.liftEquiv`.
-/

@[expose] public section

universe u v w

open scoped Nearring
open scoped Papers.arxiv_2608_08992

namespace Papers.arxiv_2608_08992

/-! ### 1. Discrepancy Witnesses for Unquotiented $R^-$, $B_0$, and $B_1$ (`lines 615–652`) -/

namespace NearringCoprod

section UnamendedDiscrepancies

/-- Mixed reduced words $R \setminus (A \cup B)$ in `SemigroupLeftZeroCoprod A B` having length at
least $2$ (Section 3, line 620). -/
abbrev MixedWord (A : Type u) (B : Type v) [Nearring A] [Nearring B] : Type (max u v) :=
  { r : SemigroupLeftZeroCoprod A B //
    r ∉ Set.range SemigroupLeftZeroCoprod.inl ∪ Set.range SemigroupLeftZeroCoprod.inr }

/-- Unquotiented stage-0 additive group $B_0 = \mathrm{Fg}(R, +) = (A *_+ B) *_+
\mathrm{Fg}(R \setminus (A \cup B))$ extending the partial addition on $R = A *_0 B$
(Section 3, lines 628–644). -/
abbrev UnamendedCoprodB0 (A : Type u) (B : Type v) [Nearring A] [Nearring B] : Type (max u v) :=
  AddMonoid.Coprod (AddMonoid.Coprod A B) (FreeAddGroup (MixedWord A B))

/-- Every alternating word of length at least $2$ in `SemigroupLeftZeroCoprod A B` lies outside
`Set.range inl ∪ Set.range inr`. -/
theorem word_cons_notMem_inl_union_inr {A : Type u} {B : Type v} [Nearring A] [Nearring B]
    {s : Bool} {x : CoprodFactor A B s} {hx : x ≠ 0} {hx0 : x * 0 ≠ x}
    {rest : CoprodReducedWord (CoprodFactor A B) (!s)} :
    (SemigroupLeftZeroCoprod.word s (.cons x hx hx0 rest)) ∉
      Set.range (SemigroupLeftZeroCoprod.inl (A := A) (B := B)) ∪
        Set.range (SemigroupLeftZeroCoprod.inr (A := A) (B := B)) := by
  rintro (⟨a, ha⟩ | ⟨b, hb⟩)
  · by_cases ha0 : a = 0
    · subst ha0; rw [map_zero] at ha; cases ha
    · rw [SemigroupLeftZeroCoprod.inl_of_ne_zero ha0] at ha; cases ha
  · by_cases hb0 : b = 0
    · subst hb0; rw [map_zero] at hb; cases hb
    · rw [SemigroupLeftZeroCoprod.inr_of_ne_zero hb0] at hb; cases hb

/-- Canonical injection $R \hookrightarrow B_0 = \mathrm{Fg}(R, +)$ sending $0 \mapsto 0$, single
letters in $A$ or $B$ into $A *_+ B$, and mixed words $R \setminus (A \cup B)$ to their free
additive generators (lines 628–644). -/
def rToCoprodB0 {A : Type u} {B : Type v} [Nearring A] [Nearring B] :
    SemigroupLeftZeroCoprod A B → UnamendedCoprodB0 A B
  | .zero => 0
  | .word false (.single a _) => AddMonoid.Coprod.inl (AddMonoid.Coprod.inl a.down)
  | .word true (.single b _) => AddMonoid.Coprod.inl (AddMonoid.Coprod.inr b.down)
  | .word s (.cons x hx hx0 rest) =>
    AddMonoid.Coprod.inr
      (FreeAddGroup.of ⟨.word s (.cons x hx hx0 rest), word_cons_notMem_inl_union_inr⟩)

/-- `rToCoprodB0` maps `0` to `0`. -/
@[simp, grind =]
theorem rToCoprodB0_zero {A : Type u} {B : Type v} [Nearring A] [Nearring B] :
    rToCoprodB0 (0 : SemigroupLeftZeroCoprod A B) = 0 := rfl

/-- `rToCoprodB0` embeds `SemigroupLeftZeroCoprod.inl a` as `inl (inl a)` in `UnamendedCoprodB0`. -/
@[simp, grind =]
theorem rToCoprodB0_inl {A : Type u} {B : Type v} [Nearring A] [Nearring B] (a : A) :
    rToCoprodB0 (SemigroupLeftZeroCoprod.inl (B := B) a) =
      AddMonoid.Coprod.inl (AddMonoid.Coprod.inl a) := by
  by_cases ha : a = 0
  · subst ha; rw [map_zero, rToCoprodB0_zero, map_zero, map_zero]
  · rw [SemigroupLeftZeroCoprod.inl_of_ne_zero ha]; rfl

/-- `rToCoprodB0` embeds `SemigroupLeftZeroCoprod.inr b` as `inl (inr b)` in `UnamendedCoprodB0`. -/
@[simp, grind =]
theorem rToCoprodB0_inr {A : Type u} {B : Type v} [Nearring A] [Nearring B] (b : B) :
    rToCoprodB0 (SemigroupLeftZeroCoprod.inr (A := A) b) =
      AddMonoid.Coprod.inl (AddMonoid.Coprod.inr b) := by
  by_cases hb : b = 0
  · subst hb; rw [map_zero, rToCoprodB0_zero, map_zero, map_zero]
  · rw [SemigroupLeftZeroCoprod.inr_of_ne_zero hb]; rfl

/-- On any mixed word `r : MixedWord A B`, `rToCoprodB0 r.1` is the free generator
`inr (FreeAddGroup.of r)`. -/
@[simp, grind =]
theorem rToCoprodB0_mixed {A : Type u} {B : Type v} [Nearring A] [Nearring B]
    (r : MixedWord A B) :
    rToCoprodB0 r.1 = AddMonoid.Coprod.inr (FreeAddGroup.of r) := by
  rcases r with ⟨r, hr⟩
  cases r with
  | zero => exact absurd (Or.inl ⟨0, map_zero _⟩) hr
  | word s w =>
    cases s with
    | false =>
      cases w with
      | single x hx =>
        exact absurd (Or.inl ⟨x.down, SemigroupLeftZeroCoprod.inl_of_ne_zero
          fun h ↦ hx (congrArg ULift.up h)⟩) hr
      | cons _ _ _ _ => rfl
    | true =>
      cases w with
      | single x hx =>
        exact absurd (Or.inr ⟨x.down, SemigroupLeftZeroCoprod.inr_of_ne_zero
          fun h ↦ hx (congrArg ULift.up h)⟩) hr
      | cons _ _ _ _ => rfl

private def b0ToProd (A : Type u) (B : Type v) [Nearring A] [Nearring B] :
    UnamendedCoprodB0 A B →+ A × B :=
  AddMonoid.Coprod.lift AddMonoid.Coprod.toProd 0

private def b0MixedAug (A : Type u) (B : Type v) [Nearring A] [Nearring B] :
    UnamendedCoprodB0 A B →+ ℤ :=
  AddMonoid.Coprod.lift 0 (FreeAddGroup.lift fun _ : MixedWord A B ↦ (1 : ℤ))

private theorem b0MixedAug_eval {A : Type u} {B : Type v} [Nearring A] [Nearring B] :
    ∀ r : SemigroupLeftZeroCoprod A B,
      b0MixedAug A B (rToCoprodB0 r) =
        match r with
        | .zero => 0
        | .word _ (.single _ _) => 0
        | .word _ (.cons _ _ _ _) => 1
  | .zero => map_zero _
  | .word false (.single _ _) => by simp [b0MixedAug, rToCoprodB0]
  | .word true (.single _ _) => by simp [b0MixedAug, rToCoprodB0]
  | .word false (.cons _ _ _ _) => by simp [b0MixedAug, rToCoprodB0]
  | .word true (.cons _ _ _ _) => by simp [b0MixedAug, rToCoprodB0]

private theorem b0ToProd_eval {A : Type u} {B : Type v} [Nearring A] [Nearring B] :
    ∀ r : SemigroupLeftZeroCoprod A B,
      b0ToProd A B (rToCoprodB0 r) =
        match r with
        | .zero => (0, 0)
        | .word false (.single a _) => (a.down, 0)
        | .word true (.single b _) => (0, b.down)
        | .word _ (.cons _ _ _ _) => (0, 0)
  | .zero => map_zero _
  | .word false (.single _ _) => by simp [b0ToProd, rToCoprodB0]
  | .word true (.single _ _) => by simp [b0ToProd, rToCoprodB0]
  | .word false (.cons _ _ _ _) => by simp [b0ToProd, rToCoprodB0]; rfl
  | .word true (.cons _ _ _ _) => by simp [b0ToProd, rToCoprodB0]; rfl

/-- `rToCoprodB0` is injective for all right nearrings `A` and `B`. -/
theorem rToCoprodB0_injective {A : Type u} {B : Type v} [Nearring A] [Nearring B] :
    Function.Injective (rToCoprodB0 (A := A) (B := B)) := by
  intro r₁ r₂ h
  have haug := congrArg (b0MixedAug A B) h
  rw [b0MixedAug_eval, b0MixedAug_eval] at haug
  have hπ := congrArg (b0ToProd A B) h
  rw [b0ToProd_eval, b0ToProd_eval] at hπ
  cases r₁ with
  | zero =>
    cases r₂ with
    | zero => rfl
    | word s₂ w₂ =>
      cases s₂ <;> cases w₂ with
      | single x hx =>
        first
        | exact absurd (congrArg Prod.fst hπ).symm fun h0 ↦ hx (ULift.ext h0)
        | exact absurd (congrArg Prod.snd hπ).symm fun h0 ↦ hx (ULift.ext h0)
      | cons _ _ _ _ => nomatch haug
  | word s₁ w₁ =>
    cases s₁ with
    | false =>
      cases w₁ with
      | single x₁ hx₁ =>
        cases r₂ with
        | zero => exact absurd (congrArg Prod.fst hπ) fun h0 ↦ hx₁ (ULift.ext h0)
        | word s₂ w₂ =>
          cases s₂ with
          | false =>
            cases w₂ with
            | single x₂ _ =>
              have heq : x₁ = x₂ := ULift.ext (congrArg Prod.fst hπ)
              subst heq; rfl
            | cons _ _ _ _ => nomatch haug
          | true =>
            cases w₂ with
            | single _ _ => exact absurd (congrArg Prod.fst hπ) fun h0 ↦ hx₁ (ULift.ext h0)
            | cons _ _ _ _ => nomatch haug
      | cons _ _ _ _ =>
        cases r₂ with
        | zero => nomatch haug
        | word s₂ w₂ =>
          cases s₂ <;> cases w₂ with
          | single _ _ => nomatch haug
          | cons _ _ _ _ =>
            dsimp only [rToCoprodB0] at h
            exact congrArg Subtype.val
              (FreeAddGroup.of_injective (AddMonoid.Coprod.inr_injective h))
    | true =>
      cases w₁ with
      | single x₁ hx₁ =>
        cases r₂ with
        | zero => exact absurd (congrArg Prod.snd hπ) fun h0 ↦ hx₁ (ULift.ext h0)
        | word s₂ w₂ =>
          cases s₂ with
          | false =>
            cases w₂ with
            | single _ _ => exact absurd (congrArg Prod.snd hπ) fun h0 ↦ hx₁ (ULift.ext h0)
            | cons _ _ _ _ => nomatch haug
          | true =>
            cases w₂ with
            | single x₂ _ =>
              have heq : x₁ = x₂ := ULift.ext (congrArg Prod.snd hπ)
              subst heq; rfl
            | cons _ _ _ _ => nomatch haug
      | cons _ _ _ _ =>
        cases r₂ with
        | zero => nomatch haug
        | word s₂ w₂ =>
          cases s₂ <;> cases w₂ with
          | single _ _ => nomatch haug
          | cons _ _ _ _ =>
            dsimp only [rToCoprodB0] at h
            exact congrArg Subtype.val
              (FreeAddGroup.of_injective (AddMonoid.Coprod.inr_injective h))

/-- Unquotiented complement $C_0 = B_0 \setminus R$ inside `UnamendedCoprodB0 A B`. -/
abbrev UnamendedCoprodC0 (A : Type u) (B : Type v) [Nearring A] [Nearring B] :
    Set (UnamendedCoprodB0 A B) :=
  (Set.range (rToCoprodB0 (A := A) (B := B)))ᶜ

/-- Unquotiented stage-0 formal product type $D_0 = R \times C_0$ on `UnamendedCoprodB0 A B`. -/
abbrev UnamendedCoprodD0 (A : Type u) (B : Type v) [Nearring A] [Nearring B] : Type (max u v) :=
  SemigroupLeftZeroCoprod A B × ↥(UnamendedCoprodC0 A B)

/-- Unquotiented stage-1 group $B_1 = B_0 *_+ \mathrm{Fg}(D_0)$ on `UnamendedCoprodB0 A B`. -/
abbrev UnamendedCoprodB1 (A : Type u) (B : Type v) [Nearring A] [Nearring B] : Type (max u v) :=
  AddMonoid.Coprod (UnamendedCoprodB0 A B) (FreeAddGroup (UnamendedCoprodD0 A B))

/-- For any nonzero $a \in A$ and nonzero $b \in B$, the formal sum $a + b \in B_0$ lies in
$C_0 = B_0 \setminus R$. -/
theorem inl_add_inr_mem_unamendedCoprodC0 {A : Type u} {B : Type v} [Nearring A] [Nearring B]
    {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) :
    rToCoprodB0 (.inl a) + rToCoprodB0 (.inr b) ∈ UnamendedCoprodC0 A B := by
  rintro ⟨r, hr⟩
  have hπ := congrArg (b0ToProd A B) hr
  have hsum : b0ToProd A B (rToCoprodB0 (.inl a) + rToCoprodB0 (.inr b)) = (a, b) := by
    rw [map_add, rToCoprodB0_inl, rToCoprodB0_inr]
    change (a, (0 : B)) + ((0 : A), b) = (a, b)
    simp
  rw [hsum] at hπ
  cases r with
  | zero => exact ha (congrArg Prod.fst hπ).symm
  | word s w =>
    cases s with
    | false =>
      cases w with
      | single x _ => exact hb (congrArg Prod.snd hπ).symm
      | cons _ _ _ _ => exact ha (congrArg Prod.fst hπ).symm
    | true =>
      cases w with
      | single x _ => exact ha (congrArg Prod.fst hπ).symm
      | cons _ _ _ _ => exact ha (congrArg Prod.fst hπ).symm

/-- Canonical witness in `UnamendedCoprodC0 (ZMod 3) (ZMod 3)` given by `1_A + 1_B`. -/
noncomputable def zmod3CoprodC0Witness : UnamendedCoprodC0 (ZMod 3) (ZMod 3) :=
  ⟨rToCoprodB0 (.inl 1) + rToCoprodB0 (.inr 1),
    inl_add_inr_mem_unamendedCoprodC0 (by decide) (by decide)⟩

/-- Counterexample 1(a) (`lines 615–624`): on `A = B = ZMod 3`, `.inl 2 = .inl (-1)` is nonzero in
$R$ (lying in $R \cap R^-$), yet for `c = zmod3CoprodC0Witness`, the Step 1(c) generator
$\mathrm{inr}(\mathrm{of}(\mathrm{inl}\,2, c))$ and the Step 2 negative
$-\mathrm{inr}(\mathrm{of}(\mathrm{inl}\,1, c))$ are distinct in
`UnamendedCoprodB1 (ZMod 3) (ZMod 3)`. -/
theorem unamended_neg_overlap_zmod3 :
    (SemigroupLeftZeroCoprod.inl (2 : ZMod 3) :
        SemigroupLeftZeroCoprod (ZMod 3) (ZMod 3)) =
      SemigroupLeftZeroCoprod.inl (-(1 : ZMod 3)) ∧
    (SemigroupLeftZeroCoprod.inl (2 : ZMod 3) :
        SemigroupLeftZeroCoprod (ZMod 3) (ZMod 3)) ≠ 0 ∧
    (AddMonoid.Coprod.inr (FreeAddGroup.of (.inl 2, zmod3CoprodC0Witness)) :
        UnamendedCoprodB1 (ZMod 3) (ZMod 3)) ≠
      -AddMonoid.Coprod.inr (FreeAddGroup.of (.inl 1, zmod3CoprodC0Witness)) := by
  refine ⟨congrArg SemigroupLeftZeroCoprod.inl (by decide), ?_, ?_⟩
  · simp only [ne_eq, SemigroupLeftZeroCoprod.inl_eq_zero_iff]
    decide
  · intro h
    let φ := AddMonoid.Coprod.lift (0 : UnamendedCoprodB0 (ZMod 3) (ZMod 3) →+ ℤ)
      (FreeAddGroup.lift fun _ : UnamendedCoprodD0 (ZMod 3) (ZMod 3) ↦ (1 : ℤ))
    have hφ := congrArg φ h
    rw [map_neg φ] at hφ
    dsimp only [φ] at hφ
    rw [AddMonoid.Coprod.lift_apply_inr, AddMonoid.Coprod.lift_apply_inr,
      FreeAddGroup.lift_apply_of, FreeAddGroup.lift_apply_of] at hφ
    omega

private theorem int_inl_mul_inr_notMem {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (SemigroupLeftZeroCoprod.inl a * SemigroupLeftZeroCoprod.inr b :
        SemigroupLeftZeroCoprod ℤ ℤ) ∉
      Set.range SemigroupLeftZeroCoprod.inl ∪ Set.range SemigroupLeftZeroCoprod.inr := by
  let fA : ℤ →ₙ*₀ Nearring.Transf (ℤ × ℤ) :=
    { toFun := fun n ↦ ⟨fun p ↦ (n * (p.1 + p.2), 0)⟩
      map_zero' := Nearring.Transf.ext fun _ ↦ by simp
      map_mul' := fun m n ↦ Nearring.Transf.ext fun p ↦ by simp [mul_assoc] }
  let fB : ℤ →ₙ*₀ Nearring.Transf (ℤ × ℤ) :=
    { toFun := fun n ↦ ⟨fun p ↦ (0, n * p.2)⟩
      map_zero' := Nearring.Transf.ext fun _ ↦ by simp
      map_mul' := fun m n ↦ Nearring.Transf.ext fun p ↦ by simp [mul_assoc] }
  let ψ := SemigroupLeftZeroCoprod.lift fA fB
  rintro (⟨k, hk⟩ | ⟨k, hk⟩)
  · have h10 := DFunLike.congr_fun (congrArg ψ hk) (1, 0)
    have h01 := DFunLike.congr_fun (congrArg ψ hk) (0, 1)
    simp only [ψ, map_mul, SemigroupLeftZeroCoprod.lift_inl,
      SemigroupLeftZeroCoprod.lift_inr] at h10 h01
    have hfst10 : k * (1 + 0) = a * (0 + b * 0) := congrArg Prod.fst h10
    have hfst01 : k * (0 + 1) = a * (0 + b * 1) := congrArg Prod.fst h01
    simp only [add_zero, zero_add, mul_zero, mul_one] at hfst10 hfst01
    rcases Int.mul_eq_zero.mp (hfst01.symm.trans hfst10) with rfl | rfl <;> contradiction
  · have h01 := DFunLike.congr_fun (congrArg ψ hk) (0, 1)
    simp only [ψ, map_mul, SemigroupLeftZeroCoprod.lift_inl,
      SemigroupLeftZeroCoprod.lift_inr] at h01
    have hfst01 : (0 : ℤ) = a * (0 + b * 1) := congrArg Prod.fst h01
    simp only [zero_add, mul_one] at hfst01
    rcases Int.mul_eq_zero.mp hfst01.symm with rfl | rfl <;> contradiction

/-- Counterexample 1(b) (`lines 631–650`): on `A = B = ℤ`, right distributivity fails already in
the unquotiented base group `UnamendedCoprodB0 ℤ ℤ` for `(1 + 1) * 3` versus `1 * 3 + 1 * 3`. -/
theorem unamended_right_distrib_B0_int :
    rToCoprodB0 (SemigroupLeftZeroCoprod.inl ((1 : ℤ) + 1) *
        SemigroupLeftZeroCoprod.inr (3 : ℤ)) ≠
      rToCoprodB0 (SemigroupLeftZeroCoprod.inl (1 : ℤ) * SemigroupLeftZeroCoprod.inr (3 : ℤ)) +
        rToCoprodB0 (SemigroupLeftZeroCoprod.inl (1 : ℤ) *
          SemigroupLeftZeroCoprod.inr (3 : ℤ)) := by
  intro h
  have hm2 : SemigroupLeftZeroCoprod.inl ((1 : ℤ) + 1) * SemigroupLeftZeroCoprod.inr (3 : ℤ) ∉
      Set.range SemigroupLeftZeroCoprod.inl ∪ Set.range SemigroupLeftZeroCoprod.inr :=
    int_inl_mul_inr_notMem (by decide) (by decide)
  have hm1 : SemigroupLeftZeroCoprod.inl (1 : ℤ) * SemigroupLeftZeroCoprod.inr (3 : ℤ) ∉
      Set.range SemigroupLeftZeroCoprod.inl ∪ Set.range SemigroupLeftZeroCoprod.inr :=
    int_inl_mul_inr_notMem (by decide) (by decide)
  rw [show rToCoprodB0 (SemigroupLeftZeroCoprod.inl ((1 : ℤ) + 1) *
        SemigroupLeftZeroCoprod.inr (3 : ℤ)) =
      rToCoprodB0 (⟨_, hm2⟩ : MixedWord ℤ ℤ).1 from rfl,
    show rToCoprodB0 (SemigroupLeftZeroCoprod.inl (1 : ℤ) *
        SemigroupLeftZeroCoprod.inr (3 : ℤ)) =
      rToCoprodB0 (⟨_, hm1⟩ : MixedWord ℤ ℤ).1 from rfl,
    rToCoprodB0_mixed, rToCoprodB0_mixed] at h
  let φ := AddMonoid.Coprod.lift (0 : AddMonoid.Coprod ℤ ℤ →+ ℤ)
    (FreeAddGroup.lift fun _ : MixedWord ℤ ℤ ↦ (1 : ℤ))
  have hφ := congrArg φ h
  rw [map_add φ] at hφ
  dsimp only [φ] at hφ
  rw [AddMonoid.Coprod.lift_apply_inr, AddMonoid.Coprod.lift_apply_inr,
    FreeAddGroup.lift_apply_of, FreeAddGroup.lift_apply_of] at hφ
  omega

/-- Canonical witness in `UnamendedCoprodC0 ℤ ℤ` given by `1_A + 1_B`. -/
noncomputable def intCoprodC0Witness : UnamendedCoprodC0 ℤ ℤ :=
  ⟨rToCoprodB0 (.inl 1) + rToCoprodB0 (.inr 1),
    inl_add_inr_mem_unamendedCoprodC0 (by decide) (by decide)⟩

/-- Counterexample 1(c) (`lines 648–650`): on `A = B = ℤ` and `c = intCoprodC0Witness`, right
distributivity fails in `UnamendedCoprodB1 ℤ ℤ`:
`inr (of (.inl 2, c)) ≠ inr (of (.inl 1, c)) + inr (of (.inl 1, c))`. -/
theorem unamended_right_distrib_B1_int :
    (AddMonoid.Coprod.inr (FreeAddGroup.of (.inl 2, intCoprodC0Witness)) :
        UnamendedCoprodB1 ℤ ℤ) ≠
      AddMonoid.Coprod.inr (FreeAddGroup.of (.inl 1, intCoprodC0Witness)) +
        AddMonoid.Coprod.inr (FreeAddGroup.of (.inl 1, intCoprodC0Witness)) := by
  intro h
  let φ := AddMonoid.Coprod.lift (0 : UnamendedCoprodB0 ℤ ℤ →+ ℤ)
    (FreeAddGroup.lift fun _ : UnamendedCoprodD0 ℤ ℤ ↦ (1 : ℤ))
  have hφ := congrArg φ h
  rw [map_add φ] at hφ
  dsimp only [φ] at hφ
  rw [AddMonoid.Coprod.lift_apply_inr, AddMonoid.Coprod.lift_apply_inr,
    FreeAddGroup.lift_apply_of, FreeAddGroup.lift_apply_of] at hφ
  omega

end UnamendedDiscrepancies

/-! ### 2. Repaired Free Product (Coproduct) of Two Right Nearrings (Section 3, lines 626–706) -/

/-- Generating relations on `FreeNearring (SemigroupLeftZeroCoprod A B)` amalgamating `0_R` with
`0`, identifying formal products of elements of $R$ with their product in $R = A *_0 B$, and
imposing the summand additions of $A$ and $B$ (Section 3, lines 598–652). -/
inductive CoprodRel (A : Type u) (B : Type v) [Nearring A] [Nearring B] :
    FreeNearring (SemigroupLeftZeroCoprod A B) →
      FreeNearring (SemigroupLeftZeroCoprod A B) → Prop
  /-- Amalgamates `0 ∈ R` with the additive identity `0 ∈ F(R)`. -/
  | of_zero : CoprodRel A B (FreeNearring.of 0) 0
  /-- Identifies multiplication of elements of `R` inside `F(R)` with multiplication in `R`. -/
  | of_mul (r₁ r₂ : SemigroupLeftZeroCoprod A B) :
      CoprodRel A B (FreeNearring.of (r₁ * r₂)) (FreeNearring.of r₁ * FreeNearring.of r₂)
  /-- Imposes the addition of `A` on `inl '' A ⊆ R`. -/
  | of_inl_add (a₁ a₂ : A) :
      CoprodRel A B (FreeNearring.of (.inl (a₁ + a₂)))
        (FreeNearring.of (.inl a₁) + FreeNearring.of (.inl a₂))
  /-- Imposes the addition of `B` on `inr '' B ⊆ R`. -/
  | of_inr_add (b₁ b₂ : B) :
      CoprodRel A B (FreeNearring.of (.inr (b₁ + b₂)))
        (FreeNearring.of (.inr b₁) + FreeNearring.of (.inr b₂))

/-- Nearring congruence generated by `CoprodRel A B` on
`FreeNearring (SemigroupLeftZeroCoprod A B)`. -/
noncomputable def coprodRingCon (A : Type u) (B : Type v) [Nearring A] [Nearring B] :
    RingCon (FreeNearring (SemigroupLeftZeroCoprod A B)) :=
  ringConGen (CoprodRel A B)

/-- Explicit definition of `NearringCoprod.coprodRingCon`. -/
theorem coprodRingCon_def (A : Type u) (B : Type v) [Nearring A] [Nearring B] :
    coprodRingCon A B = ringConGen (CoprodRel A B) := rfl

end NearringCoprod

/-- The free product (categorical coproduct) $A * B$ of two right nearrings `A` and `B` in the
variety of all right nearrings (Section 3, lines 626–706). -/
def NearringCoprod (A : Type u) (B : Type v) [Nearring A] [Nearring B] : Type (max u v) :=
  (NearringCoprod.coprodRingCon A B).Quotient

namespace NearringCoprod

section CoproductTheory

variable {A : Type u} {B : Type v} {N : Type w} [Nearring A] [Nearring B]

/-- Right nearring structure on `NearringCoprod A B` inherited from the congruence quotient of
`FreeNearring (SemigroupLeftZeroCoprod A B)`. -/
noncomputable instance instNearring : Nearring (NearringCoprod A B) :=
  inferInstanceAs <| Nearring (coprodRingCon A B).Quotient

/-- Canonical morphism of semigroups with left zero $R = A *_0 B \to A * B$ into
`NearringCoprod A B`. -/
noncomputable def ofR : SemigroupLeftZeroCoprod A B →ₙ*₀ NearringCoprod A B where
  toFun r := (coprodRingCon A B).nearringQuotientMk (FreeNearring.of r)
  map_zero' :=
    ((coprodRingCon A B).eq.mpr (RingConGen.Rel.of _ _ .of_zero)).trans
      (map_zero (coprodRingCon A B).nearringQuotientMk)
  map_mul' r₁ r₂ :=
    ((coprodRingCon A B).eq.mpr (RingConGen.Rel.of _ _ (.of_mul r₁ r₂))).trans
      (map_mul (coprodRingCon A B).nearringQuotientMk _ _)

/-- Explicit formula for `NearringCoprod.ofR`. -/
theorem ofR_def (r : SemigroupLeftZeroCoprod A B) :
    ofR r = (coprodRingCon A B).nearringQuotientMk (FreeNearring.of r) := rfl

/-- Canonical left nearring inclusion $\iota_A : A \to A * B$ (Section 3, line 654). -/
noncomputable def inl : A →ₙᵣ NearringCoprod A B :=
  NearringHom.mk' (fun a ↦ ofR (.inl a))
    (fun a₁ a₂ ↦
      ((coprodRingCon A B).eq.mpr (RingConGen.Rel.of _ _ (.of_inl_add a₁ a₂))).trans
        (map_add (coprodRingCon A B).nearringQuotientMk _ _))
    (fun a₁ a₂ ↦ by rw [map_mul SemigroupLeftZeroCoprod.inl, map_mul ofR])

/-- Explicit formula for `NearringCoprod.inl`. -/
theorem inl_def (a : A) : inl (B := B) a = ofR (.inl a) := rfl

/-- `ofR` applied to `SemigroupLeftZeroCoprod.inl a` equals `inl a`. -/
@[simp, grind =]
theorem ofR_inl (a : A) : ofR (SemigroupLeftZeroCoprod.inl (B := B) a) = inl a := rfl

/-- Canonical right nearring inclusion $\iota_B : B \to A * B$ (Section 3, line 655). -/
noncomputable def inr : B →ₙᵣ NearringCoprod A B :=
  NearringHom.mk' (fun b ↦ ofR (.inr b))
    (fun b₁ b₂ ↦
      ((coprodRingCon A B).eq.mpr (RingConGen.Rel.of _ _ (.of_inr_add b₁ b₂))).trans
        (map_add (coprodRingCon A B).nearringQuotientMk _ _))
    (fun b₁ b₂ ↦ by rw [map_mul SemigroupLeftZeroCoprod.inr, map_mul ofR])

/-- Explicit formula for `NearringCoprod.inr`. -/
theorem inr_def (b : B) : inr (A := A) b = ofR (.inr b) := rfl

/-- `ofR` applied to `SemigroupLeftZeroCoprod.inr b` equals `inr b`. -/
@[simp, grind =]
theorem ofR_inr (b : B) : ofR (SemigroupLeftZeroCoprod.inr (A := A) b) = inr b := rfl

/-- Coproduct universal nearring homomorphism `NearringCoprod A B →ₙᵣ N` extending nearring
homomorphisms `fA : A →ₙᵣ N` and `fB : B →ₙᵣ N` (Section 3, lines 659–705). -/
noncomputable def lift [Nearring N] (fA : A →ₙᵣ N) (fB : B →ₙᵣ N) :
    NearringCoprod A B →ₙᵣ N :=
  let gR := SemigroupLeftZeroCoprod.lift (NearringHom.toSemigroupWithLeftZeroHom fA)
    (NearringHom.toSemigroupWithLeftZeroHom fB)
  let F : FreeNearring (SemigroupLeftZeroCoprod A B) →ₙᵣ N := FreeNearring.lift gR
  (coprodRingCon A B).nearringLift F fun _ _ h ↦ by
    induction h with
    | of _ _ hrel =>
      cases hrel with
      | of_zero => simp [F, gR]
      | of_mul r₁ r₂ => simp [F, gR, map_mul]
      | of_inl_add a₁ a₂ => simp [F, gR, map_add]
      | of_inr_add b₁ b₂ => simp [F, gR, map_add]
    | refl _ => rfl
    | symm h ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul _ _ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂]

/-- Evaluating `lift fA fB` on `ofR r` agrees with `SemigroupLeftZeroCoprod.lift` on `r`. -/
@[simp, grind =]
theorem lift_ofR [Nearring N] (fA : A →ₙᵣ N) (fB : B →ₙᵣ N)
    (r : SemigroupLeftZeroCoprod A B) :
    lift fA fB (ofR r) =
      SemigroupLeftZeroCoprod.lift (NearringHom.toSemigroupWithLeftZeroHom fA)
        (NearringHom.toSemigroupWithLeftZeroHom fB) r :=
  FreeNearring.lift_of _ r

/-- Universal property on the left summand: `lift fA fB (inl a) = fA a` (line 700). -/
@[simp, grind =]
theorem lift_inl [Nearring N] (fA : A →ₙᵣ N) (fB : B →ₙᵣ N) (a : A) :
    lift fA fB (inl a) = fA a := by
  rw [← ofR_inl, lift_ofR, SemigroupLeftZeroCoprod.lift_inl]
  rfl

/-- Universal property on the right summand: `lift fA fB (inr b) = fB b` (line 700). -/
@[simp, grind =]
theorem lift_inr [Nearring N] (fA : A →ₙᵣ N) (fB : B →ₙᵣ N) (b : B) :
    lift fA fB (inr b) = fB b := by
  rw [← ofR_inr, lift_ofR, SemigroupLeftZeroCoprod.lift_inr]
  rfl

/-- `(lift fA fB).comp inl = fA`. -/
@[simp, grind =]
theorem lift_comp_inl [Nearring N] (fA : A →ₙᵣ N) (fB : B →ₙᵣ N) :
    (lift fA fB).comp inl = fA :=
  NearringHom.ext (lift_inl fA fB)

/-- `(lift fA fB).comp inr = fB`. -/
@[simp, grind =]
theorem lift_comp_inr [Nearring N] (fA : A →ₙᵣ N) (fB : B →ₙᵣ N) :
    (lift fA fB).comp inr = fB :=
  NearringHom.ext (lift_inr fA fB)

/-- Two nearring homomorphisms out of `NearringCoprod A B` are equal if they agree on `inl` and
`inr` (lines 701–704). -/
@[ext 1100]
theorem hom_ext [Nearring N] {g₁ g₂ : NearringCoprod A B →ₙᵣ N}
    (hA : ∀ a : A, g₁ (inl a) = g₂ (inl a)) (hB : ∀ b : B, g₁ (inr b) = g₂ (inr b)) :
    g₁ = g₂ := by
  apply (coprodRingCon A B).nearringQuotient_hom_ext
  apply FreeNearring.hom_ext
  intro r
  have hR : (NearringHom.toSemigroupWithLeftZeroHom g₁).comp ofR =
      (NearringHom.toSemigroupWithLeftZeroHom g₂).comp ofR :=
    SemigroupLeftZeroCoprod.hom_ext hA hB
  change g₁ (ofR r) = g₂ (ofR r)
  exact DFunLike.congr_fun hR r

/-- Uniqueness of the coproduct lift: any `g : NearringCoprod A B →ₙᵣ N` agreeing with `fA` on `inl`
and `fB` on `inr` equals `lift fA fB`. -/
theorem lift_unique [Nearring N] {fA : A →ₙᵣ N} {fB : B →ₙᵣ N}
    {g : NearringCoprod A B →ₙᵣ N}
    (hA : ∀ a : A, g (inl a) = fA a) (hB : ∀ b : B, g (inr b) = fB b) :
    g = lift fA fB :=
  hom_ext (fun a ↦ (hA a).trans (lift_inl fA fB a).symm)
    (fun b ↦ (hB b).trans (lift_inr fA fB b).symm)

/-- Coproduct universal property as an equivalence
`(NearringCoprod A B →ₙᵣ N) ≃ (A →ₙᵣ N) × (B →ₙᵣ N)`. -/
noncomputable def liftEquiv [Nearring N] :
    (NearringCoprod A B →ₙᵣ N) ≃ (A →ₙᵣ N) × (B →ₙᵣ N) where
  toFun g := (g.comp inl, g.comp inr)
  invFun p := lift p.1 p.2
  left_inv _ := (lift_unique (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
  right_inv p := Prod.ext (lift_comp_inl p.1 p.2) (lift_comp_inr p.1 p.2)

/-- Explicit formula for `NearringCoprod.liftEquiv`. -/
theorem liftEquiv_def [Nearring N] :
    (liftEquiv : (NearringCoprod A B →ₙᵣ N) ≃ (A →ₙᵣ N) × (B →ₙᵣ N)) =
      { toFun := fun g ↦ (g.comp inl, g.comp inr)
        invFun := fun p ↦ lift p.1 p.2
        left_inv := fun _ ↦ (lift_unique (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
        right_inv := fun p ↦ Prod.ext (lift_comp_inl p.1 p.2) (lift_comp_inr p.1 p.2) } := rfl

/-- Applying `liftEquiv` restricts a morphism out of `NearringCoprod A B` to `(inl, inr)`. -/
@[simp, grind =]
theorem liftEquiv_apply [Nearring N] (g : NearringCoprod A B →ₙᵣ N) :
    liftEquiv g = (g.comp inl, g.comp inr) := rfl

/-- Applying `liftEquiv.symm` lifts a pair `(fA, fB)` via `NearringCoprod.lift`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply [Nearring N] (p : (A →ₙᵣ N) × (B →ₙᵣ N)) :
    liftEquiv.symm p = lift p.1 p.2 := rfl

/-- Canonical projection `NearringCoprod A B →ₙᵣ A` sending `B` to `0`. -/
noncomputable def fst : NearringCoprod A B →ₙᵣ A :=
  lift (.id A) 0

/-- `fst` acts as the identity on `inl a`. -/
@[simp, grind =]
theorem fst_inl (a : A) : fst (inl (B := B) a) = a := by
  simp [fst]

/-- `fst` annihilates `inr b`. -/
@[simp, grind =]
theorem fst_inr (b : B) : fst (inr (A := A) b) = 0 := by
  simp [fst]

/-- Canonical projection `NearringCoprod A B →ₙᵣ B` sending `A` to `0`. -/
noncomputable def snd : NearringCoprod A B →ₙᵣ B :=
  lift 0 (.id B)

/-- `snd` annihilates `inl a`. -/
@[simp, grind =]
theorem snd_inl (a : A) : snd (inl (B := B) a) = 0 := by
  simp [snd]

/-- `snd` acts as the identity on `inr b`. -/
@[simp, grind =]
theorem snd_inr (b : B) : snd (inr (A := A) b) = b := by
  simp [snd]

/-- The left nearring inclusion `inl : A →ₙᵣ NearringCoprod A B` is injective (line 656). -/
theorem inl_injective : Function.Injective (inl (A := A) (B := B)) :=
  Function.LeftInverse.injective fst_inl

/-- The right nearring inclusion `inr : B →ₙᵣ NearringCoprod A B` is injective (line 656). -/
theorem inr_injective : Function.Injective (inr (A := A) (B := B)) :=
  Function.LeftInverse.injective snd_inr

/-- Injectivity equivalence for `NearringCoprod.inl`. -/
@[simp, grind =]
theorem inl_inj {a₁ a₂ : A} : inl (B := B) a₁ = inl a₂ ↔ a₁ = a₂ :=
  inl_injective.eq_iff

/-- Injectivity equivalence for `NearringCoprod.inr`. -/
@[simp, grind =]
theorem inr_inj {b₁ b₂ : B} : inr (A := A) b₁ = inr b₂ ↔ b₁ = b₂ :=
  inr_injective.eq_iff

/-- `inl a = 0` holds if and only if `a = 0`. -/
@[simp, grind =]
theorem inl_eq_zero_iff {a : A} : inl (B := B) a = 0 ↔ a = 0 := by
  rw [← map_zero inl, inl_inj]

/-- `inr b = 0` holds if and only if `b = 0`. -/
@[simp, grind =]
theorem inr_eq_zero_iff {b : B} : inr (A := A) b = 0 ↔ b = 0 := by
  rw [← map_zero inr, inr_inj]

/-- `inl a = inr b` holds in `NearringCoprod A B` if and only if `a = 0 ∧ b = 0` (line 658). -/
@[simp, grind =]
theorem inl_eq_inr_iff {a : A} {b : B} : inl a = inr b ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, map_zero, map_zero]⟩
  have ha : a = 0 := by simpa using congrArg fst h
  have hb : b = 0 := by simpa using (congrArg snd h).symm
  exact ⟨ha, hb⟩

/-- The images of `inl` and `inr` in `NearringCoprod A B` intersect exclusively in `{0}`. -/
theorem range_inl_inter_range_inr :
    Set.range (inl (A := A) (B := B)) ∩ Set.range (inr (A := A) (B := B)) = {0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_,
    fun hx ↦ hx ▸ ⟨⟨0, map_zero inl⟩, ⟨0, map_zero inr⟩⟩⟩
  subst ha
  exact (inl_eq_inr_iff.mp hb.symm).1 ▸ map_zero inl

variable (A B) in
/-- Image of `A` inside `NearringCoprod A B` bundled as a `Subnearring`. -/
noncomputable def leftSubnearring : Subnearring (NearringCoprod A B) :=
  (inl (A := A) (B := B)).range

variable (A B) in
/-- `A` is isomorphic as a right nearring to `leftSubnearring A B`. -/
noncomputable def equivLeftSubnearring : A ≃ₙᵣ leftSubnearring A B :=
  NearringEquiv.ofInjective inl_injective

variable (A B) in
/-- Image of `B` inside `NearringCoprod A B` bundled as a `Subnearring`. -/
noncomputable def rightSubnearring : Subnearring (NearringCoprod A B) :=
  (inr (A := A) (B := B)).range

variable (A B) in
/-- `B` is isomorphic as a right nearring to `rightSubnearring A B`. -/
noncomputable def equivRightSubnearring : B ≃ₙᵣ rightSubnearring A B :=
  NearringEquiv.ofInjective inr_injective

variable (A B) in
/-- Canonical symmetry nearring equivalence `NearringCoprod A B ≃ₙᵣ NearringCoprod B A` swapping
the two summands. -/
noncomputable def commEquiv : NearringCoprod A B ≃ₙᵣ NearringCoprod B A where
  toFun := lift inr inl
  invFun := lift inr inl
  left_inv x := DFunLike.congr_fun
    (show (lift inr inl).comp (lift (A := A) (B := B) inr inl) = .id _ by ext <;> simp) x
  right_inv y := DFunLike.congr_fun
    (show (lift inr inl).comp (lift (A := B) (B := A) inr inl) = .id _ by ext <;> simp) y
  map_mul' := map_mul (lift inr inl)
  map_add' := map_add (lift inr inl)

variable (A B) in
/-- Explicit underlying homomorphism of `NearringCoprod.commEquiv`. -/
theorem commEquiv_def :
    (commEquiv A B : NearringCoprod A B → NearringCoprod B A) = lift inr inl := rfl

/-- `commEquiv A B` maps `inl a` to `inr a`. -/
@[simp, grind =]
theorem commEquiv_inl (a : A) : commEquiv A B (inl a) = inr a :=
  lift_inl (inr (A := B) (B := A)) (inl (A := B) (B := A)) a

/-- `commEquiv A B` maps `inr b` to `inl b`. -/
@[simp, grind =]
theorem commEquiv_inr (b : B) : commEquiv A B (inr b) = inl b :=
  lift_inr (inr (A := B) (B := A)) (inl (A := B) (B := A)) b

/-- The inverse of `commEquiv A B` is `commEquiv B A`. -/
@[simp, grind =]
theorem commEquiv_symm : (commEquiv A B).symm = commEquiv B A := rfl

end CoproductTheory

/-! ### 3. Joint Non-Abelian, Non-Zero-Symmetric Intended-Domain Benchmark -/

section IntendedDomainBenchmark

/-- Additive group wrapper on the symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$, providing
a concrete finite non-abelian additive group for intended-domain nearring benchmarks. -/
abbrev Perm3Add : Type := Additive (Equiv.Perm (Fin 3))

private def swap01 : Perm3Add :=
  Additive.ofMul (Equiv.swap (0 : Fin 3) 1)

private def swap12 : Perm3Add :=
  Additive.ofMul (Equiv.swap (1 : Fin 3) 2)

private theorem swap01_ne_zero : swap01 ≠ 0 := by
  intro h
  have h0 : (Additive.toMul swap01) (0 : Fin 3) = (Additive.toMul (0 : Perm3Add)) 0 :=
    congrFun (congrArg (⇑) (congrArg Additive.toMul h)) 0
  revert h0
  decide

private theorem swap01_add_swap12_ne : swap01 + swap12 ≠ swap12 + swap01 := by
  intro h
  have h0 : (Additive.toMul (swap01 + swap12)) (0 : Fin 3) =
      (Additive.toMul (swap12 + swap01)) 0 :=
    congrFun (congrArg (⇑) (congrArg Additive.toMul h)) 0
  revert h0
  decide

/-- `Perm3Add` (`Additive (Equiv.Perm (Fin 3))`) is nontrivial. -/
instance instNontrivialPerm3Add : Nontrivial Perm3Add :=
  ⟨⟨swap01, 0, swap01_ne_zero⟩⟩

/-- `Nearring.Transf Perm3Add` is nontrivial. -/
instance instNontrivialTransfPerm3Add : Nontrivial (Nearring.Transf Perm3Add) :=
  ⟨⟨1, 0, fun h ↦ swap01_ne_zero (DFunLike.congr_fun h swap01)⟩⟩

/-- Addition in `NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)` is
non-abelian. -/
theorem noncomm_add_perm3_coprod :
    ∃ x y : NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add),
      x + y ≠ y + x := by
  refine ⟨inl ⟨swap01⟩, inl ⟨swap12⟩, fun h ↦ swap01_add_swap12_ne ?_⟩
  rw [← map_add, ← map_add, inl_inj] at h
  exact congrArg Nearring.LeftConst.val h

/-- `NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)` is not
zero-symmetric. -/
theorem not_isZeroSymmetric_perm3_coprod :
    ¬ Nearring.IsZeroSymmetric
      (NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)) := by
  intro _
  have h0 : (inl (⟨swap01⟩ : Nearring.LeftConst Perm3Add) :
      NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)) * 0 = 0 :=
    Nearring.mul_zero_of_isZeroSymmetric _
  rw [← map_zero inl, ← map_mul, Nearring.LeftConst.mul_apply, inl_inj] at h0
  exact swap01_ne_zero (congrArg Nearring.LeftConst.val h0)

/-- `NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)` does not satisfy
`LeftDistribClass`. -/
theorem not_leftDistribClass_perm3_coprod :
    ¬ LeftDistribClass
      (NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)) := by
  intro h
  let _ : DistributiveNearring
      (NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)) :=
    DistributiveNearring.ofLeftDistribClass _
  exact not_isZeroSymmetric_perm3_coprod inferInstance

/-- Joint intended-domain benchmark on `G = Additive (Equiv.Perm (Fin 3))`,
`A = Nearring.LeftConst G`, and `B = Nearring.Transf G`: both summands are nontrivial, embed
injectively into `NearringCoprod A B`, and `NearringCoprod A B` is simultaneously non-abelian in
addition, not zero-symmetric, and not left-distributive. -/
theorem intended_domain_benchmark_perm3 :
    (∃ x y : NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add),
      x + y ≠ y + x) ∧
    ¬ Nearring.IsZeroSymmetric
      (NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)) ∧
    ¬ LeftDistribClass
      (NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)) ∧
    Nontrivial (Nearring.LeftConst Perm3Add) ∧
    Nontrivial (Nearring.Transf Perm3Add) ∧
    Function.Injective
      (inl : Nearring.LeftConst Perm3Add →
        NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)) ∧
    Function.Injective
      (inr : Nearring.Transf Perm3Add →
        NearringCoprod (Nearring.LeftConst Perm3Add) (Nearring.Transf Perm3Add)) :=
  ⟨noncomm_add_perm3_coprod, not_isZeroSymmetric_perm3_coprod,
    not_leftDistribClass_perm3_coprod, inferInstance, inferInstance,
    inl_injective, inr_injective⟩

end IntendedDomainBenchmark

end NearringCoprod

end Papers.arxiv_2608_08992
