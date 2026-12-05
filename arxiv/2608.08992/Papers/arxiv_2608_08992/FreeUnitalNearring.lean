module

public import PaperLib.Algebra.Nearring.Hom
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_2608_08992.SemigroupLeftZero

/-!
# Explicit Construction of the Free Unital Right Nearring

Explicit Meldrum inductive tower construction of the free right nearring with multiplicative
identity `FreeUnitalNearring X` over an arbitrary generating type `X`, formalizing the Section 2
Example (`lines 519–561`, following the inductive tower of Sections 2.2–2.8, `lines 138–510`) of
Stefan Veldsman, *Free nearrings* (`arXiv:2608.08992v1`,
`Free_nearrings.tex`).

Starting from the explicit free monoid with left zero $R = R_w \sqcup R_0 \sqcup \{1_R\}$
(`FreeMonoidLeftZero X`), we construct the countable directed tower of additive groups
$B_0 = Fg(R \setminus \{0_R\})$ and $B_{n+1} = B_n * Fg(D_n)$ with $C_n = B_n \setminus A_n$ and
$D_n = R_w \times C_n$, form the direct limit $F_1(X) = \varinjlim_n B_n$, define multiplication
recursively using canonical minimum-level classification, verify right distributivity, two-sided
multiplicative identity $1$, and associativity via the Laxton–Lockheart generator criterion
(`Nearring.ofMulAssocOnAddGenerators`), and establish the universal property in the category of
unital right nearrings (`UnitalNearring`).

## Main declarations

- **Multiplicative-reduct bridge**:
  - `UnitalNearring.toMonoidWithLeftZero`, `UnitalNearring.toSemigroupWithLeftZero_eq`,
    `Ring.unitalNearring_toMonoidWithLeftZero_eq`: diamond-free `MonoidWithLeftZero` instance on
    every `UnitalNearring`.
  - `UnitalNearringHom.toMonoidWithLeftZeroHom`, `NearringHom.toSemigroupWithLeftZeroHom`:
    forgetful morphisms to `M →*ₗ₀ N` and `M →ₙ*₀ N`.
- **Discrepancy witnesses for unamended $D_0 = (R \setminus \{1\}) \times C_0$**:
  - `FreeUnitalNearring.rToLevelB0`, `FreeUnitalNearring.one_add_one_mem_levelC_zero`,
    `FreeUnitalNearring.UnamendedUnitalD0`, `FreeUnitalNearring.UnamendedUnitalB1`.
  - `FreeUnitalNearring.unamendedUnitalD0_zero_factor_discrepancy`,
    `FreeUnitalNearring.unamendedUnitalD0_wordZero_assoc_discrepancy`: concrete witnesses showing
    why $0_R$ and $w 0_R$ must be excluded from $D_n$.
- **Repaired Meldrum inductive tower & direct-limit additive group**:
  - `FreeUnitalNearring.levelB`, `FreeUnitalNearring.levelA`, `FreeUnitalNearring.levelC`,
    `FreeUnitalNearring.levelD`, `FreeUnitalNearring.stepEmb`,
    `FreeUnitalNearring.stepEmb_injective`, `FreeUnitalNearring.dToLevelB`,
    `FreeUnitalNearring.emb`.
  - `FreeUnitalNearring`, `FreeUnitalNearring.ofLevel`, `FreeUnitalNearring.ofLevel_injective`,
    `FreeUnitalNearring.ofR`, `FreeUnitalNearring.ofR_injective`, `FreeUnitalNearring.instOne`,
    `FreeUnitalNearring.instNontrivial`, `FreeUnitalNearring.ofD`,
    `FreeUnitalNearring.ofD_injective`,
    `FreeUnitalNearring.addSubgroup_closure_generators_eq_top`.
- **Unital nearring structure & universal property**:
  - `FreeUnitalNearring.ElemClass`, `FreeUnitalNearring.classify`,
    `FreeUnitalNearring.mulR`, `FreeUnitalNearring.mulRight`, `FreeUnitalNearring.instMul`,
    `FreeUnitalNearring.one_mul`, `FreeUnitalNearring.mul_one`,
    `FreeUnitalNearring.instNearring`, `FreeUnitalNearring.instUnitalNearring`,
    `FreeUnitalNearring.ofRHom`.
  - `FreeUnitalNearring.of`, `FreeUnitalNearring.of_injective`, `FreeUnitalNearring.lift`,
    `FreeUnitalNearring.lift_of`, `FreeUnitalNearring.lift_ofR`, `FreeUnitalNearring.lift_unique`,
    `FreeUnitalNearring.hom_ext`, `FreeUnitalNearring.liftEquiv`.

## Source correspondence

- `Free_nearrings.tex` (`arXiv:2608.08992v1`):
  - Section 2 Example (`lines 519–561`, free nearring with identity over $X$ built from the free
    monoid with left zero $R = R_w \cup R_0 \cup \{1_R\}$ via the inductive steps of Sections
    2.2–2.8): `UnitalNearring.toMonoidWithLeftZero`, `FreeUnitalNearring.levelB`,
    `FreeUnitalNearring.levelA`, `FreeUnitalNearring.levelC`, `FreeUnitalNearring.levelD`,
    `FreeUnitalNearring`, `FreeUnitalNearring.mulR`, `FreeUnitalNearring.mulRight`,
    `FreeUnitalNearring.one_mul`, `FreeUnitalNearring.mul_one`,
    `FreeUnitalNearring.instUnitalNearring`, `FreeUnitalNearring.of`, `FreeUnitalNearring.lift`,
    `FreeUnitalNearring.liftEquiv`.
-/

@[expose] public section

universe u v

open scoped Nearring
open scoped Papers.arxiv_2608_08992

namespace Papers.arxiv_2608_08992

/-! ### 1. Bridge Between Unital Nearrings and Monoids with Left Zero -/

namespace UnitalNearring

/-- Every unital right nearring is canonically a monoid with left zero under its multiplication,
multiplicative identity `1`, and additive identity `0`. -/
instance toMonoidWithLeftZero {N : Type*} [UnitalNearring N] : MonoidWithLeftZero N where
  zero_mul := Nearring.zero_mul

/-- The `SemigroupWithLeftZero` structure induced via `UnitalNearring.toMonoidWithLeftZero`
coincides definitionally with `Nearring.toSemigroupWithLeftZero`. -/
theorem toSemigroupWithLeftZero_eq {N : Type*} [UnitalNearring N] :
    (UnitalNearring.toMonoidWithLeftZero : MonoidWithLeftZero N).toSemigroupWithLeftZero =
      Nearring.toSemigroupWithLeftZero := rfl

end UnitalNearring

namespace Ring

/-- On any associative unital ring `R`, `Ring.toMonoidWithLeftZero` coincides definitionally with
the `MonoidWithLeftZero` instance inherited via `Ring.toUnitalNearring`. -/
theorem unitalNearring_toMonoidWithLeftZero_eq {R : Type*} [Ring R] :
    (Ring.toMonoidWithLeftZero : MonoidWithLeftZero R) = UnitalNearring.toMonoidWithLeftZero := rfl

end Ring

namespace NearringHom

/-- Forget addition to view a nearring homomorphism `f : M →ₙᵣ N` as a morphism of semigroups
with left zero `M →ₙ*₀ N`. -/
@[coe]
def toSemigroupWithLeftZeroHom {M N : Type*} [Nearring M] [Nearring N] (f : M →ₙᵣ N) :
    M →ₙ*₀ N where
  toFun := f
  map_zero' := map_zero f
  map_mul' := map_mul f

/-- Explicit formula for `NearringHom.toSemigroupWithLeftZeroHom`. -/
theorem toSemigroupWithLeftZeroHom_def {M N : Type*} [Nearring M] [Nearring N] (f : M →ₙᵣ N) :
    toSemigroupWithLeftZeroHom f =
      { toFun := f, map_zero' := map_zero f, map_mul' := map_mul f } := rfl

@[simp, grind =]
theorem toSemigroupWithLeftZeroHom_apply {M N : Type*} [Nearring M] [Nearring N]
    (f : M →ₙᵣ N) (x : M) : toSemigroupWithLeftZeroHom f x = f x := rfl

end NearringHom

namespace UnitalNearringHom

/-- Forget addition to view a unital nearring homomorphism `f : M →ₙᵣ₁ N` as a morphism of
monoids with left zero `M →*ₗ₀ N`. -/
@[coe]
def toMonoidWithLeftZeroHom {M N : Type*} [UnitalNearring M] [UnitalNearring N]
    (f : M →ₙᵣ₁ N) : M →*ₗ₀ N where
  toFun := f
  map_zero' := map_zero f
  map_one' := map_one f
  map_mul' := map_mul f

/-- Explicit formula for `UnitalNearringHom.toMonoidWithLeftZeroHom`. -/
theorem toMonoidWithLeftZeroHom_def {M N : Type*} [UnitalNearring M] [UnitalNearring N]
    (f : M →ₙᵣ₁ N) :
    toMonoidWithLeftZeroHom f =
      { toFun := f, map_zero' := map_zero f, map_one' := map_one f, map_mul' := map_mul f } := rfl

@[simp, grind =]
theorem toMonoidWithLeftZeroHom_apply {M N : Type*} [UnitalNearring M] [UnitalNearring N]
    (f : M →ₙᵣ₁ N) (x : M) : toMonoidWithLeftZeroHom f x = f x := rfl

end UnitalNearringHom

/-! ### 2. Meldrum Inductive Tower and Unamended $D_0$ Discrepancy Witnesses -/

namespace FreeUnitalNearring

section TowerAndDiscrepancy

/-- Inclusion of `FreeMonoidLeftZero X` into the base free additive group
`FreeAddGroup { r : FreeMonoidLeftZero X // r ≠ 0 }`, sending `0` to `0` and nonzero elements `r`
to their corresponding free additive generator. -/
noncomputable def rToLevelB0 {X : Type u} (r : FreeMonoidLeftZero X) :
    FreeAddGroup { r : FreeMonoidLeftZero X // r ≠ 0 } := by
  classical
  exact if hr : r = 0 then 0 else .of ⟨r, hr⟩

@[simp, grind =]
theorem rToLevelB0_zero (X : Type u) : rToLevelB0 (0 : FreeMonoidLeftZero X) = 0 := by
  unfold rToLevelB0; simp

/-- Evaluation of `rToLevelB0` on a nonzero element `r : FreeMonoidLeftZero X`. -/
theorem rToLevelB0_of_ne_zero {X : Type u} {r : FreeMonoidLeftZero X} (hr : r ≠ 0) :
    rToLevelB0 r = .of ⟨r, hr⟩ := by unfold rToLevelB0; simp [hr]

/-- Every free additive generator `FreeAddGroup.of a` is nonzero. -/
theorem freeAddGroup_of_ne_zero {α : Type*} (a : α) : (FreeAddGroup.of a : FreeAddGroup α) ≠ 0 := by
  intro h
  have h1 : FreeAddGroup.lift (fun _ : α ↦ (1 : ℤ)) (.of a) = 0 := by rw [h, map_zero]
  simp at h1

/-- The map `rToLevelB0 : FreeMonoidLeftZero X → FreeAddGroup { r // r ≠ 0 }` is injective. -/
theorem rToLevelB0_injective (X : Type u) : Function.Injective (rToLevelB0 (X := X)) := by
  intro r₁ r₂ h
  by_cases h₁ : r₁ = 0 <;> by_cases h₂ : r₂ = 0
  · rw [h₁, h₂]
  · subst h₁; rw [rToLevelB0_zero, rToLevelB0_of_ne_zero h₂] at h
    exact (freeAddGroup_of_ne_zero _ h.symm).elim
  · subst h₂; rw [rToLevelB0_of_ne_zero h₁, rToLevelB0_zero] at h
    exact (freeAddGroup_of_ne_zero _ h).elim
  · rw [rToLevelB0_of_ne_zero h₁, rToLevelB0_of_ne_zero h₂] at h
    exact congrArg Subtype.val (FreeAddGroup.of_injective h)

/-- Recursive stage bundle `(B_n, AddGroup B_n, A_n)` for the repaired unital Meldrum tower. -/
protected noncomputable def towerAux (X : Type u) : ℕ → Σ B : Type u, AddGroup B × Set B
  | 0 => ⟨FreeAddGroup { r : FreeMonoidLeftZero X // r ≠ 0 }, inferInstance, Set.range rToLevelB0⟩
  | n + 1 =>
    let prev := FreeUnitalNearring.towerAux X n
    let B_prev := prev.1
    let grp_prev : AddGroup B_prev := prev.2.1
    let C_prev : Set B_prev := prev.2.2ᶜ
    let D_prev : Type u := FreeSemigroup X × ↥C_prev
    let B_next : Type u :=
      @AddMonoid.Coprod B_prev (FreeAddGroup D_prev) grp_prev.toAddZeroClass inferInstance
    let grp_next : AddGroup B_next :=
      @AddMonoid.Coprod.instAddGroup B_prev (FreeAddGroup D_prev) grp_prev inferInstance
    let inl_hom :=
      @AddMonoid.Coprod.inl B_prev (FreeAddGroup D_prev) grp_prev.toAddZeroClass inferInstance
    let inr_hom :=
      @AddMonoid.Coprod.inr B_prev (FreeAddGroup D_prev) grp_prev.toAddZeroClass inferInstance
    ⟨B_next, grp_next,
      Set.range inl_hom ∪ Set.range (fun d : D_prev ↦ inr_hom (FreeAddGroup.of d))⟩

/-- Underlying additive group instance on `(towerAux X n).1`. -/
noncomputable instance instAddGroupTowerAux (X : Type u) (n : ℕ) :
    AddGroup (FreeUnitalNearring.towerAux X n).1 :=
  (FreeUnitalNearring.towerAux X n).2.1

/-- Additive group carrier $B_n$ at stage $n$ of the Meldrum tower for `FreeUnitalNearring X`. -/
abbrev levelB (X : Type u) (n : ℕ) : Type u := (FreeUnitalNearring.towerAux X n).1

/-- Subset $A_n \subseteq B_n$ of elements whose products are already defined prior to stage $n$. -/
noncomputable abbrev levelA (X : Type u) (n : ℕ) : Set (levelB X n) :=
  (FreeUnitalNearring.towerAux X n).2.2

/-- Complement $C_n = B_n \setminus A_n$ of new additive combinations arising at stage $n$. -/
noncomputable abbrev levelC (X : Type u) (n : ℕ) : Set (levelB X n) := (levelA X n)ᶜ

/-- Formal product generators $D_n = R_w \times C_n$ (`FreeSemigroup X × ↥(levelC X n)`) adjoined
at stage $n + 1$. -/
abbrev levelD (X : Type u) (n : ℕ) : Type u := FreeSemigroup X × ↥(levelC X n)

/-- For every generating type `X`, the sum `1 + 1` in $B_0(X)$ lies in $C_0(X) = B_0 \setminus A_0$,
so $C_0(X)$ is unconditionally nonempty even when `X` is empty. -/
theorem one_add_one_mem_levelC_zero (X : Type u) :
    (rToLevelB0 (1 : FreeMonoidLeftZero X) + rToLevelB0 (1 : FreeMonoidLeftZero X) :
      levelB X 0) ∈ levelC X 0 := by
  rintro ⟨r, hr⟩
  let aug : FreeAddGroup { r : FreeMonoidLeftZero X // r ≠ 0 } →+ ℤ :=
    FreeAddGroup.lift fun _ ↦ 1
  have h1 : rToLevelB0 (1 : FreeMonoidLeftZero X) = .of ⟨1, FreeMonoidLeftZero.one_ne_zero⟩ :=
    rToLevelB0_of_ne_zero FreeMonoidLeftZero.one_ne_zero
  have rhs : aug (rToLevelB0 1 + rToLevelB0 1) = 2 := by rw [map_add, h1]; simp [aug]
  have lhs : aug (rToLevelB0 r) = 0 ∨ aug (rToLevelB0 r) = 1 := by
    by_cases h0 : r = 0
    · subst h0; left; simp [aug]
    · right; rw [rToLevelB0_of_ne_zero h0]; simp [aug]
  change rToLevelB0 r = rToLevelB0 1 + rToLevelB0 1 at hr
  rw [hr, rhs] at lhs
  lia

/-- The unamended stage-0 product set $(R \setminus \{1\}) \times C_0(X)$ from lines 559–560. -/
def UnamendedUnitalD0 (X : Type u) : Type u :=
  { r : FreeMonoidLeftZero X // r ≠ 1 } × ↥(levelC X 0)

/-- The unamended stage-1 group $B_0(X) * Fg((R \setminus \{1\}) \times C_0(X))$. -/
def UnamendedUnitalB1 (X : Type u) : Type u :=
  AddMonoid.Coprod (levelB X 0) (FreeAddGroup (UnamendedUnitalD0 X))

/-- Zero-factor discrepancy for unamended $D_0 = (R \setminus \{1\}) \times C_0$: `0 ≠ 1` lies in
`{ r : FreeMonoidLeftZero X // r ≠ 1 }`, making `(0, c)` a nonzero generator in
`UnamendedUnitalB1 X`, whereas `0 * y = 0` in every unital nearring. -/
theorem unamendedUnitalD0_zero_factor_discrepancy (X : Type u) :
    let c : ↥(levelC X 0) := ⟨rToLevelB0 1 + rToLevelB0 1, one_add_one_mem_levelC_zero X⟩
    (AddMonoid.Coprod.inr (.of (⟨0, FreeMonoidLeftZero.zero_ne_one⟩, c)) : UnamendedUnitalB1 X) ≠
        0 ∧
      ∀ {N : Type} [UnitalNearring N] (y : N), (0 : N) * y = 0 := by
  refine ⟨fun h ↦ ?_, fun y ↦ Nearring.zero_mul y⟩
  have hsnd := congrArg AddMonoid.Coprod.snd h
  simp only [AddMonoid.Coprod.snd_apply_inr, map_zero] at hsnd
  exact freeAddGroup_of_ne_zero _ hsnd

/-- Constant-element associativity discrepancy for unamended $D_0 = (R \setminus \{1\}) \times
C_0$: for any `x : X`, `wordZero (.of x) ≠ 1`, and in `UnamendedUnitalB1 X` the formal generator
`((x * 0_R), c)` is distinct from `x * 0_R`, whereas `(a * 0) * y = a * (0 * y)` in every unital
nearring. -/
theorem unamendedUnitalD0_wordZero_assoc_discrepancy {X : Type u} (x : X)
    (c : ↥(levelC X 0)) :
    (AddMonoid.Coprod.inl (rToLevelB0 (.wordZero (.of x))) : UnamendedUnitalB1 X) ≠
        AddMonoid.Coprod.inr
          (.of (⟨.wordZero (.of x), FreeMonoidLeftZero.wordZero_ne_one _⟩, c)) ∧
      ∀ {N : Type} [UnitalNearring N] (a y : N), (a * 0) * y = a * (0 * y) := by
  refine ⟨fun h ↦ ?_, fun a y ↦ by rw [Nearring.zero_mul, SemigroupWithLeftZero.mul_zero_mul]⟩
  have hsnd := congrArg AddMonoid.Coprod.snd h
  simp only [AddMonoid.Coprod.snd_apply_inr] at hsnd
  exact freeAddGroup_of_ne_zero _ hsnd.symm

/-- Canonical additive-group embedding $B_n \hookrightarrow B_{n+1} = B_n * Fg(D_n)$. -/
noncomputable def stepEmb (X : Type u) (n : ℕ) : levelB X n →+ levelB X (n + 1) :=
  AddMonoid.Coprod.inl

/-- The step embedding `stepEmb X n : levelB X n →+ levelB X (n + 1)` is injective. -/
theorem stepEmb_injective (X : Type u) (n : ℕ) : Function.Injective (stepEmb X n) :=
  AddMonoid.Coprod.inl_injective

/-- Right coproduct inclusion $Fg(D_n) \hookrightarrow B_{n+1}$. -/
noncomputable def dGroupEmb (X : Type u) (n : ℕ) :
    FreeAddGroup (levelD X n) →+ levelB X (n + 1) :=
  AddMonoid.Coprod.inr

/-- Inclusion of formal products $D_n \hookrightarrow B_{n+1}$ via free additive generators. -/
noncomputable def dToLevelB (X : Type u) (n : ℕ) (d : levelD X n) : levelB X (n + 1) :=
  dGroupEmb X n (.of d)

/-- The generator map `dToLevelB X n : levelD X n → levelB X (n + 1)` is injective. -/
theorem dToLevelB_injective (X : Type u) (n : ℕ) : Function.Injective (dToLevelB X n) :=
  AddMonoid.Coprod.inr_injective.comp FreeAddGroup.of_injective

/-- Images of `stepEmb X n` and `dToLevelB X n` in `levelB X (n + 1)` are disjoint. -/
theorem stepEmb_ne_dToLevelB {X : Type u} {n : ℕ} (x : levelB X n) (d : levelD X n) :
    stepEmb X n x ≠ dToLevelB X n d := by
  intro h
  have hsnd := congrArg AddMonoid.Coprod.snd h
  change (0 : FreeAddGroup (levelD X n)) = FreeAddGroup.of d at hsnd
  exact freeAddGroup_of_ne_zero d hsnd.symm

/-- Explicit characterization of `levelA X (n + 1)`. -/
theorem levelA_succ_eq (X : Type u) (n : ℕ) :
    levelA X (n + 1) = Set.range (stepEmb X n) ∪ Set.range (dToLevelB X n) := rfl

/-- Transition additive homomorphism `levelB X i →+ levelB X j` for `i ≤ j`. -/
noncomputable def emb (X : Type u) (i : ℕ) : ∀ (j : ℕ), i ≤ j → (levelB X i →+ levelB X j)
  | j, h =>
    if hij : i = j then hij ▸ AddMonoidHom.id (levelB X i)
    else
      match j, lt_of_le_of_ne h hij with
      | k + 1, hk => (stepEmb X k).comp (emb X i k (Nat.lt_succ_iff.mp hk))

@[simp, grind =]
theorem emb_self (X : Type u) (i : ℕ) : emb X i i le_rfl = AddMonoidHom.id (levelB X i) := by
  rw [emb, dite_eq_left_iff]; intro h; exact (h rfl).elim

/-- Step unfolding of `emb X i (j + 1)` when `i ≤ j`. -/
theorem emb_succ {X : Type u} {i j : ℕ} (h : i ≤ j) :
    emb X i (j + 1) (Nat.le_succ_of_le h) = (stepEmb X j).comp (emb X i j h) := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  conv_lhs => unfold emb
  split_ifs with hij
  · exact (hne hij).elim
  · rfl

@[simp, grind =]
theorem emb_step (X : Type u) (n : ℕ) : emb X n (n + 1) (Nat.le_succ n) = stepEmb X n := by
  rw [emb_succ le_rfl, emb_self, AddMonoidHom.comp_id]

/-- Composition law for transition homomorphisms `emb`. -/
theorem emb_comp_emb {X : Type u} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (emb X j k hjk).comp (emb X i j hij) = emb X i k (hij.trans hjk) := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (hij.trans hjk)
    subst hj0; subst hi0; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
      rw [emb_succ hjk', emb_succ (hij.trans hjk'), AddMonoidHom.comp_assoc, ih hjk']

/-- `levelB X` with transition maps `emb X` forms a `DirectedSystem`. -/
instance instDirectedSystemLevelB (X : Type u) :
    DirectedSystem (levelB X) (fun i j h ↦ emb X i j h) where
  map_self i x := by simp
  map_map {k j i} hij hjk x := by
    simpa using DFunLike.congr_fun (emb_comp_emb hij hjk) x

/-- Every transition map `emb X i j h` in the Meldrum tower is injective. -/
theorem emb_injective (X : Type u) (i j : ℕ) (h : i ≤ j) : Function.Injective (emb X i j h) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi0; rw [emb_self]; exact Function.injective_id
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [emb_self]; exact Function.injective_id
    · rw [emb_succ (Nat.lt_succ_iff.mp hlt)]
      exact (stepEmb_injective X k).comp (ih (Nat.lt_succ_iff.mp hlt))

end TowerAndDiscrepancy

end FreeUnitalNearring

/-- The explicit free unital right nearring $F_1(X) = \varinjlim_n B_n$ over a generating type `X`,
defined as the direct limit of the repaired Meldrum additive-group tower over
`FreeMonoidLeftZero X`. -/
def FreeUnitalNearring (X : Type u) : Type u :=
  DirectLimit (FreeUnitalNearring.levelB X) (fun i j h ↦ FreeUnitalNearring.emb X i j h)

namespace FreeUnitalNearring

section DirectLimitEmbeddings

variable {X : Type u}

/-- Direct-limit additive group structure on `FreeUnitalNearring X`. -/
noncomputable instance instAddGroup : AddGroup (FreeUnitalNearring X) :=
  inferInstanceAs <| AddGroup (DirectLimit (levelB X) (fun i j h ↦ emb X i j h))

/-- Default inhabitant `0` of `FreeUnitalNearring X`. -/
noncomputable instance instInhabited : Inhabited (FreeUnitalNearring X) := ⟨0⟩

/-- Canonical additive-group embedding $B_n \hookrightarrow F_1(X)$ into the direct limit. -/
noncomputable def ofLevel (X : Type u) (n : ℕ) : levelB X n →+ FreeUnitalNearring X where
  toFun x := (⟦⟨n, x⟩⟧ : DirectLimit (levelB X) (fun i j h ↦ emb X i j h))
  map_zero' := (DirectLimit.zero_def (f := fun i j h ↦ emb X i j h) n).symm
  map_add' x y := (DirectLimit.add_def (f := fun i j h ↦ emb X i j h) n x y).symm

/-- Compatibility of `ofLevel` with `emb`. -/
@[simp, grind =]
theorem ofLevel_emb {i j : ℕ} (h : i ≤ j) (x : levelB X i) :
    ofLevel X j (emb X i j h x) = ofLevel X i x :=
  DirectLimit.mk_apply i j x h

/-- Compatibility of `ofLevel` with one-step embedding `stepEmb`. -/
@[simp, grind =]
theorem ofLevel_stepEmb (n : ℕ) (x : levelB X n) :
    ofLevel X (n + 1) (stepEmb X n x) = ofLevel X n x := by
  rw [← emb_step, ofLevel_emb]

/-- Every stage embedding `ofLevel X n : levelB X n →+ FreeUnitalNearring X` is injective. -/
theorem ofLevel_injective (X : Type u) (n : ℕ) : Function.Injective (ofLevel X n) :=
  DirectLimit.mk_injective (fun i j h ↦ emb X i j h)
    (fun i j hij ↦ emb_injective X i j hij) n

/-- Every element of `FreeUnitalNearring X` lies in `ofLevel X n` for some stage `n : ℕ`. -/
theorem exists_ofLevel (b : FreeUnitalNearring X) : ∃ n : ℕ, b ∈ Set.range (ofLevel X n) := by
  obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk (f := fun i j h ↦ emb X i j h) b
  exact ⟨n, x, rfl⟩

/-- Canonical inclusion of `FreeMonoidLeftZero X` into `FreeUnitalNearring X` via stage `0`. -/
noncomputable def ofR (r : FreeMonoidLeftZero X) : FreeUnitalNearring X :=
  ofLevel X 0 (rToLevelB0 r)

/-- Explicit formula for `FreeUnitalNearring.ofR`. -/
theorem ofR_def (r : FreeMonoidLeftZero X) : ofR r = ofLevel X 0 (rToLevelB0 r) := rfl

@[simp, grind =]
theorem ofR_zero : ofR (0 : FreeMonoidLeftZero X) = 0 := by
  rw [ofR, rToLevelB0_zero]; exact map_zero (ofLevel X 0)

/-- The inclusion `ofR : FreeMonoidLeftZero X → FreeUnitalNearring X` is injective. -/
theorem ofR_injective : Function.Injective (ofR (X := X)) :=
  (ofLevel_injective X 0).comp (rToLevelB0_injective X)

@[simp, grind =] theorem ofR_inj {r₁ r₂ : FreeMonoidLeftZero X} :
    (ofR r₁ : FreeUnitalNearring X) = ofR r₂ ↔ r₁ = r₂ := ofR_injective.eq_iff

@[simp, grind =] theorem ofR_eq_zero_iff {r : FreeMonoidLeftZero X} :
    (ofR r : FreeUnitalNearring X) = 0 ↔ r = 0 := by rw [← ofR_zero, ofR_inj]

/-- Multiplicative identity `1 := ofR 1` of `FreeUnitalNearring X`. -/
noncomputable instance instOne : One (FreeUnitalNearring X) where one := ofR 1

/-- Explicit definition of `1` in `FreeUnitalNearring X`. -/
theorem one_def : (1 : FreeUnitalNearring X) = ofR 1 := rfl

@[simp] theorem zero_ne_one : (0 : FreeUnitalNearring X) ≠ 1 := by
  rw [one_def, ← ofR_zero, ne_eq, ofR_inj]; exact FreeMonoidLeftZero.zero_ne_one

@[simp] theorem one_ne_zero : (1 : FreeUnitalNearring X) ≠ 0 := zero_ne_one.symm

/-- `FreeUnitalNearring X` is unconditionally nontrivial for every type `X`, since `0 ≠ 1`. -/
noncomputable instance instNontrivial : Nontrivial (FreeUnitalNearring X) := ⟨⟨0, 1, zero_ne_one⟩⟩

/-- Canonical inclusion of formal stage-$n$ products $D_n \hookrightarrow F_1(X)$ via stage
$n + 1$. -/
noncomputable def ofD (X : Type u) (n : ℕ) (d : levelD X n) : FreeUnitalNearring X :=
  ofLevel X (n + 1) (dToLevelB X n d)

/-- Explicit formula for `FreeUnitalNearring.ofD`. -/
theorem ofD_def (X : Type u) (n : ℕ) (d : levelD X n) :
    ofD X n d = ofLevel X (n + 1) (dToLevelB X n d) := rfl

/-- The inclusion `ofD X n : levelD X n → FreeUnitalNearring X` is injective. -/
theorem ofD_injective (X : Type u) (n : ℕ) : Function.Injective (ofD X n) :=
  (ofLevel_injective X (n + 1)).comp (dToLevelB_injective X n)

private theorem ofLevel_mem_closure_lt (n : ℕ) (x : levelB X n) :
    ofLevel X n x ∈
      AddSubgroup.closure
        (Set.range (ofR (X := X)) ∪ ⋃ k, ⋃ (_ : k < n), Set.range (ofD X k)) := by
  induction n with
  | zero =>
    let H := AddSubgroup.closure
      (Set.range (ofR (X := X)) ∪ ⋃ k, ⋃ (_ : k < 0), Set.range (ofD X k))
    change ofLevel X 0 x ∈ H
    change FreeAddGroup { r : FreeMonoidLeftZero X // r ≠ 0 } at x
    induction x using FreeAddGroup.induction_on with
    | zero => exact (map_zero (ofLevel X 0)).symm ▸ H.zero_mem
    | of r =>
      have hr : ofLevel X 0 (.of r) = ofR r.1 := by rw [ofR, rToLevelB0_of_ne_zero r.2]
      rw [hr]; exact AddSubgroup.subset_closure (Or.inl ⟨r.1, rfl⟩)
    | neg_of r h => exact (map_neg (ofLevel X 0) _).symm ▸ H.neg_mem h
    | add x y hx hy => exact (map_add (ofLevel X 0) x y).symm ▸ H.add_mem hx hy
  | succ n ih =>
    let H := AddSubgroup.closure
      (Set.range (ofR (X := X)) ∪ ⋃ k, ⋃ (_ : k < n + 1), Set.range (ofD X k))
    change ofLevel X (n + 1) x ∈ H
    induction x using AddMonoid.Coprod.induction_on with
    | inl y =>
      change ofLevel X (n + 1) (stepEmb X n y) ∈ H
      rw [ofLevel_stepEmb]
      refine AddSubgroup.closure_mono (Set.union_subset_union_right _ ?_) (ih y)
      exact Set.iUnion₂_mono' fun k hk ↦ ⟨k, Nat.lt_succ_of_lt hk, Set.Subset.rfl⟩
    | inr z =>
      change ofLevel X (n + 1) (dGroupEmb X n z) ∈ H
      induction z using FreeAddGroup.induction_on with
      | zero => exact (map_zero ((ofLevel X (n + 1)).comp (dGroupEmb X n))).symm ▸ H.zero_mem
      | of d =>
        refine AddSubgroup.subset_closure (Or.inr ?_)
        exact Set.mem_iUnion₂.mpr ⟨n, Nat.lt_succ_self n, d, rfl⟩
      | neg_of d hd =>
        exact (map_neg ((ofLevel X (n + 1)).comp (dGroupEmb X n)) _).symm ▸ H.neg_mem hd
      | add u v hu hv =>
        exact (map_add ((ofLevel X (n + 1)).comp (dGroupEmb X n)) u v).symm ▸ H.add_mem hu hv
    | add u v hu hv => exact (map_add (ofLevel X (n + 1)) u v).symm ▸ H.add_mem hu hv

/-- The subsets `Set.range ofR` and `⋃ n, Set.range (ofD X n)` generate `FreeUnitalNearring X`
as an additive group (`D_{-1} ∪ ⋃_{n ≥ 0} D_n` in Section 2.2, line 184). -/
theorem addSubgroup_closure_generators_eq_top :
    AddSubgroup.closure (Set.range (ofR (X := X)) ∪ ⋃ n, Set.range (ofD X n)) = ⊤ := by
  rw [eq_top_iff]
  rintro b -
  obtain ⟨n, x, rfl⟩ := exists_ofLevel b
  refine AddSubgroup.closure_mono (Set.union_subset_union_right _ ?_) (ofLevel_mem_closure_lt n x)
  exact Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion (fun m ↦ Set.range (ofD X m)) k

end DirectLimitEmbeddings

/-! ### 3. Canonical Classification, Multiplication, and Unital Nearring Structure -/

section MultiplicationAndNearring

variable {X : Type u}

/-- Canonical trichotomy class of an element of `FreeUnitalNearring X` according to its minimum
stage of appearance (`R`, `C_n`, or `D_n`). -/
inductive ElemClass (X : Type u) : Type u
  /-- Element coming from $R = \mathrm{FreeMonoidLeftZero}\; X$. -/
  | inR (r : FreeMonoidLeftZero X) : ElemClass X
  /-- Element belonging to $C_n = B_n \setminus A_n$ at stage $n$. -/
  | inC (n : ℕ) (c : ↥(levelC X n)) : ElemClass X
  /-- Formal product element belonging to $D_n = R_w \times C_n$. -/
  | inD (n : ℕ) (d : levelD X n) : ElemClass X

/-- Minimum stage `n : ℕ` such that `b ∈ Set.range (ofLevel X n)`. -/
protected noncomputable def minLevel (b : FreeUnitalNearring X) : ℕ := by
  classical exact Nat.find (exists_ofLevel b)

/-- Membership witness at stage `minLevel b`. -/
protected theorem minLevel_spec (b : FreeUnitalNearring X) :
    b ∈ Set.range (ofLevel X (FreeUnitalNearring.minLevel b)) := by
  classical exact Nat.find_spec (exists_ofLevel b)

/-- Minimality of `minLevel b`. -/
protected theorem minLevel_min {b : FreeUnitalNearring X} {m : ℕ}
    (hm : m < FreeUnitalNearring.minLevel b) : b ∉ Set.range (ofLevel X m) := by
  classical exact Nat.find_min (exists_ofLevel b) hm

/-- Unique stage-`minLevel b` representative of `b`. -/
protected noncomputable def minLevelElem (b : FreeUnitalNearring X) :
    levelB X (FreeUnitalNearring.minLevel b) :=
  Classical.choose (FreeUnitalNearring.minLevel_spec b)

/-- Applying `ofLevel` to `minLevelElem b` recovers `b`. -/
protected theorem ofLevel_minLevelElem (b : FreeUnitalNearring X) :
    ofLevel X (FreeUnitalNearring.minLevel b) (FreeUnitalNearring.minLevelElem b) = b :=
  Classical.choose_spec (FreeUnitalNearring.minLevel_spec b)

/-- Membership in `levelC X (m + 1)` when `x` has minimum stage `m + 1` and is outside `D_m`. -/
protected theorem mem_levelC_succ_of_min {m : ℕ} {x : levelB X (m + 1)}
    (hmin : ∀ k < m + 1, ofLevel X (m + 1) x ∉ Set.range (ofLevel X k))
    (hd : x ∉ Set.range (dToLevelB X m)) : x ∈ levelC X (m + 1) := by
  rintro (⟨y, rfl⟩ | hd')
  · exact hmin m (Nat.lt_succ_self m) ⟨y, (ofLevel_stepEmb m y).symm⟩
  · exact hd hd'

/-- Stage-indexed classifier on a minimum-level representative `x : levelB X n`. -/
protected noncomputable def classifyAux :
    ∀ (n : ℕ) (x : levelB X n),
      (∀ m < n, ofLevel X n x ∉ Set.range (ofLevel X m)) → ElemClass X
  | 0, x, _ =>
    @dite _ (x ∈ Set.range (rToLevelB0 (X := X))) (Classical.dec _)
      (fun hr ↦ .inR (Classical.choose hr))
      (fun hr ↦ .inC 0 ⟨x, hr⟩)
  | m + 1, x, hmin =>
    @dite _ (x ∈ Set.range (dToLevelB X m)) (Classical.dec _)
      (fun hd ↦ .inD m (Classical.choose hd))
      (fun hd ↦ .inC (m + 1) ⟨x, FreeUnitalNearring.mem_levelC_succ_of_min hmin hd⟩)

/-- Canonical classification of any element `b : FreeUnitalNearring X` into `ElemClass X`. -/
noncomputable def classify (b : FreeUnitalNearring X) : ElemClass X :=
  FreeUnitalNearring.classifyAux (FreeUnitalNearring.minLevel b)
    (FreeUnitalNearring.minLevelElem b) fun _ hm ↦ by
      rw [FreeUnitalNearring.ofLevel_minLevelElem]
      exact FreeUnitalNearring.minLevel_min hm

/-- Reconstruct the element of `FreeUnitalNearring X` represented by an `ElemClass X`. -/
noncomputable def ElemClass.toElem : ElemClass X → FreeUnitalNearring X
  | .inR r => ofR r
  | .inC n c => ofLevel X n c.1
  | .inD n d => ofD X n d

private theorem classify_eq_classifyAux {b : FreeUnitalNearring X} {n : ℕ} {x : levelB X n}
    (hn : FreeUnitalNearring.minLevel b = n) (hx : ofLevel X n x = b)
    (hmin : ∀ m < n, ofLevel X n x ∉ Set.range (ofLevel X m)) :
    classify b = FreeUnitalNearring.classifyAux n x hmin := by
  subst hn
  have hxeq : x = FreeUnitalNearring.minLevelElem b :=
    ofLevel_injective X _ (hx.trans (FreeUnitalNearring.ofLevel_minLevelElem b).symm)
  subst hxeq
  rfl

private theorem minLevel_ofR (r : FreeMonoidLeftZero X) :
    FreeUnitalNearring.minLevel (ofR r) = 0 :=
  Nat.eq_zero_of_le_zero (by classical exact Nat.find_min' (exists_ofLevel (ofR r)) ⟨_, rfl⟩)

private theorem minLevel_ofC (n : ℕ) (c : ↥(levelC X n)) :
    FreeUnitalNearring.minLevel (ofLevel X n c.1) = n := by
  apply le_antisymm
  · classical exact Nat.find_min' (exists_ofLevel _) ⟨c.1, rfl⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hlt))
    obtain ⟨y, hy⟩ := FreeUnitalNearring.minLevel_spec (ofLevel X (m + 1) c.1)
    have hle : FreeUnitalNearring.minLevel (ofLevel X (m + 1) c.1) ≤ m := Nat.lt_succ_iff.mp hlt
    rw [← ofLevel_emb hle, ← ofLevel_stepEmb] at hy
    have hxeq : stepEmb X m (emb X _ m hle y) = c.1 := ofLevel_injective X (m + 1) hy
    exact c.2 ((levelA_succ_eq X m).symm ▸ Or.inl ⟨_, hxeq⟩)

private theorem minLevel_ofD (n : ℕ) (d : levelD X n) :
    FreeUnitalNearring.minLevel (ofD X n d) = n + 1 := by
  apply le_antisymm
  · classical exact Nat.find_min' (exists_ofLevel _) ⟨dToLevelB X n d, rfl⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨y, hy⟩ := FreeUnitalNearring.minLevel_spec (ofD X n d)
    have hle : FreeUnitalNearring.minLevel (ofD X n d) ≤ n := Nat.lt_succ_iff.mp hlt
    rw [← ofLevel_emb hle, ← ofLevel_stepEmb] at hy
    exact stepEmb_ne_dToLevelB (emb X _ n hle y) d (ofLevel_injective X (n + 1) hy)

@[simp, grind =]
theorem classify_ofR (r : FreeMonoidLeftZero X) : classify (ofR r) = .inR r := by
  rw [classify_eq_classifyAux (minLevel_ofR r) rfl (fun _ hm ↦ (Nat.not_lt_zero _ hm).elim)]
  dsimp only [FreeUnitalNearring.classifyAux]
  have hmem : (rToLevelB0 r : levelB X 0) ∈ Set.range (rToLevelB0 (X := X)) := ⟨r, rfl⟩
  split_ifs with hr
  · exact congrArg ElemClass.inR (rToLevelB0_injective X (Classical.choose_spec hr))
  · exact (hr hmem).elim

@[simp, grind =]
theorem classify_ofC (n : ℕ) (c : ↥(levelC X n)) : classify (ofLevel X n c.1) = .inC n c := by
  have hm := minLevel_ofC n c
  rw [classify_eq_classifyAux hm rfl (fun m hlt ↦ FreeUnitalNearring.minLevel_min (hm.symm ▸ hlt))]
  cases n with
  | zero =>
    dsimp only [FreeUnitalNearring.classifyAux]
    split_ifs with hr
    · exact (c.2 hr).elim
    · rfl
  | succ m =>
    dsimp only [FreeUnitalNearring.classifyAux]
    split_ifs with hd
    · exact (c.2 ((levelA_succ_eq X m).symm ▸ Or.inr hd)).elim
    · rfl

@[simp, grind =]
theorem classify_ofD (n : ℕ) (d : levelD X n) : classify (ofD X n d) = .inD n d := by
  have hm := minLevel_ofD n d
  rw [classify_eq_classifyAux hm rfl (fun m hlt ↦ FreeUnitalNearring.minLevel_min (hm.symm ▸ hlt))]
  dsimp only [FreeUnitalNearring.classifyAux]
  have hmem : dToLevelB X n d ∈ Set.range (dToLevelB X n) := ⟨d, rfl⟩
  split_ifs
  exact congrArg (ElemClass.inD n) (dToLevelB_injective X n (Classical.choose_spec hmem))

/-- Every element `b : FreeUnitalNearring X` is reconstructed by `(classify b).toElem`. -/
@[simp, grind =]
theorem toElem_classify (b : FreeUnitalNearring X) : (classify b).toElem = b := by
  have haux : ∀ (n : ℕ) (x : levelB X n) (hmin),
      (FreeUnitalNearring.classifyAux n x hmin).toElem = ofLevel X n x := by
    intro n x hmin
    cases n with
    | zero =>
      dsimp only [FreeUnitalNearring.classifyAux]
      split_ifs with hr
      · simp only [ElemClass.toElem, ofR, Classical.choose_spec hr]
      · rfl
    | succ m =>
      dsimp only [FreeUnitalNearring.classifyAux]
      split_ifs with hd
      · simp only [ElemClass.toElem, ofD, Classical.choose_spec hd]
      · rfl
  rw [classify, haux, FreeUnitalNearring.ofLevel_minLevelElem]

/-- Exhaustive decomposition of any element `b : FreeUnitalNearring X` into `ofR`, `levelC`, or
`ofD`. -/
theorem eq_ofR_or_ofC_or_ofD (b : FreeUnitalNearring X) :
    (∃ r, b = ofR r) ∨ (∃ n, ∃ c : ↥(levelC X n), b = ofLevel X n c.1) ∨
      ∃ n d, b = ofD X n d := by
  rw [← toElem_classify b]
  cases classify b with
  | inR r => exact Or.inl ⟨r, rfl⟩
  | inC n c => exact Or.inr (Or.inl ⟨n, c, rfl⟩)
  | inD n d => exact Or.inr (Or.inr ⟨n, d, rfl⟩)

/-- Left multiplication action of $R = \mathrm{FreeMonoidLeftZero}\; X$ on `FreeUnitalNearring X`
(Section 2.4 Step 1 with $1 \cdot b = b$ and $u \cdot b = u$ for $u \in R_0$). -/
noncomputable def mulR (r : FreeMonoidLeftZero X) (b : FreeUnitalNearring X) :
    FreeUnitalNearring X :=
  match r with
  | .one => b
  | .zero => 0
  | .wordZero u => ofR (.wordZero u)
  | .word u =>
    match classify b with
    | .inR s => ofR (.word u * s)
    | .inC n c => ofD X n (u, c)
    | .inD n (v, c) => ofD X n (u * v, c)

@[simp, grind =] theorem mulR_one (b : FreeUnitalNearring X) : mulR 1 b = b := rfl
@[simp, grind =] theorem mulR_zero (b : FreeUnitalNearring X) : mulR 0 b = 0 := rfl
@[simp, grind =] theorem mulR_wordZero (u : FreeSemigroup X) (b : FreeUnitalNearring X) :
    mulR (.wordZero u) b = ofR (.wordZero u) := rfl

@[simp, grind =]
theorem mulR_ofR (r s : FreeMonoidLeftZero X) : mulR r (ofR s) = ofR (r * s) := by
  cases r <;> simp [mulR]

/-- Evaluation of `mulR (.word u)` on `ofR s`. -/
theorem mulR_word_ofR (u : FreeSemigroup X) (s : FreeMonoidLeftZero X) :
    mulR (.word u) (ofR s) = ofR (.word u * s) := mulR_ofR (.word u) s

@[simp, grind =]
theorem mulR_word_ofC (u : FreeSemigroup X) (n : ℕ) (c : ↥(levelC X n)) :
    mulR (.word u) (ofLevel X n c.1) = ofD X n (u, c) := by simp [mulR]

@[simp, grind =]
theorem mulR_word_ofD (u : FreeSemigroup X) (n : ℕ) (v : FreeSemigroup X) (c : ↥(levelC X n)) :
    mulR (.word u) (ofD X n (v, c)) = ofD X n (u * v, c) := by
  rw [mulR, classify_ofD]

/-- Action law `mulR (r₁ * r₂) b = mulR r₁ (mulR r₂ b)` on `FreeUnitalNearring X`. -/
theorem mulR_mul (r₁ r₂ : FreeMonoidLeftZero X) (b : FreeUnitalNearring X) :
    mulR (r₁ * r₂) b = mulR r₁ (mulR r₂ b) := by
  cases r₁ with
  | one => simp
  | zero => simp
  | wordZero u => simp
  | word u =>
    cases r₂ with
    | one => simp
    | zero => simp [← ofR_zero]
    | wordZero v => simp
    | word v =>
      rcases eq_ofR_or_ofC_or_ofD b with ⟨s, rfl⟩ | ⟨n, c, rfl⟩ | ⟨n, ⟨w, c⟩, rfl⟩
      · simp only [mulR_ofR, mul_assoc]
      · simp
      · simp [mul_assoc]

/-- Stage-$n$ right-multiplication additive homomorphism `levelB X n →+ FreeUnitalNearring X`
for a fixed right factor `b`. -/
noncomputable def mulRightLevel (b : FreeUnitalNearring X) (n : ℕ) :
    levelB X n →+ FreeUnitalNearring X :=
  Nat.rec (motive := fun k ↦ levelB X k →+ FreeUnitalNearring X)
    (FreeAddGroup.lift fun r : { r : FreeMonoidLeftZero X // r ≠ 0 } ↦ mulR r.1 b)
    (fun k ih ↦ AddMonoid.Coprod.lift ih
      (FreeAddGroup.lift fun d : levelD X k ↦ mulR (.word d.1) (ih d.2.1)))
    n

/-- Compatibility of `mulRightLevel` with transition homomorphisms `emb`. -/
protected theorem mulRightLevel_emb (b : FreeUnitalNearring X) {i j : ℕ} (h : i ≤ j)
    (x : levelB X i) : mulRightLevel b i x = mulRightLevel b j (emb X i j h x) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi0; simp
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      rw [emb_succ hik, AddMonoidHom.comp_apply, ih hik]
      rfl

/-- Right-multiplication additive endomorphism `a ↦ a * b` on `FreeUnitalNearring X`. -/
noncomputable def mulRight (b : FreeUnitalNearring X) :
    FreeUnitalNearring X →+ FreeUnitalNearring X where
  toFun := DirectLimit.lift (fun i j h ↦ emb X i j h) (fun n ↦ mulRightLevel b n)
    (fun _ _ h x ↦ FreeUnitalNearring.mulRightLevel_emb b h x)
  map_zero' := DirectLimit.lift_zero (f := fun i j h ↦ emb X i j h) (fun n ↦ mulRightLevel b n) _
  map_add' := DirectLimit.lift_add (f := fun i j h ↦ emb X i j h) (fun n ↦ mulRightLevel b n) _

@[simp, grind =]
theorem mulRight_ofLevel (b : FreeUnitalNearring X) (n : ℕ) (x : levelB X n) :
    mulRight b (ofLevel X n x) = mulRightLevel b n x := rfl

/-- Multiplication on `FreeUnitalNearring X` defined via `mulRight`. -/
noncomputable instance instMul : Mul (FreeUnitalNearring X) where
  mul a b := mulRight b a

/-- Explicit formula for multiplication on `FreeUnitalNearring X`. -/
theorem mul_def (a b : FreeUnitalNearring X) : a * b = mulRight b a := rfl

/-- Right distributivity `(a₁ + a₂) * b = a₁ * b + a₂ * b` holds on `FreeUnitalNearring X`
because `mulRight b` is an additive group homomorphism. -/
noncomputable instance instRightDistribClass : RightDistribClass (FreeUnitalNearring X) where
  right_distrib a₁ a₂ b := map_add (mulRight b) a₁ a₂

@[simp, grind =]
theorem ofR_mul (r : FreeMonoidLeftZero X) (b : FreeUnitalNearring X) :
    ofR r * b = mulR r b := by
  change mulRightLevel b 0 (rToLevelB0 r) = mulR r b
  by_cases hr : r = 0
  · subst hr
    rw [rToLevelB0_zero]
    exact map_zero (mulRightLevel b 0)
  · rw [rToLevelB0_of_ne_zero hr]
    exact FreeAddGroup.lift_apply_of

@[simp, grind =]
theorem ofD_mul (n : ℕ) (u : FreeSemigroup X) (c : ↥(levelC X n)) (b : FreeUnitalNearring X) :
    ofD X n (u, c) * b = mulR (.word u) (ofLevel X n c.1 * b) := by
  change AddMonoid.Coprod.lift (mulRightLevel b n)
    (FreeAddGroup.lift fun d : levelD X n ↦ mulR (.word d.1) (mulRightLevel b n d.2.1))
    (AddMonoid.Coprod.inr (FreeAddGroup.of ((u, c) : levelD X n))) = _
  rw [AddMonoid.Coprod.lift_apply_inr, FreeAddGroup.lift_apply_of]; rfl

/-- Left multiplicative identity law `1 * b = b` on `FreeUnitalNearring X`. -/
protected theorem one_mul (b : FreeUnitalNearring X) : (1 : FreeUnitalNearring X) * b = b := by
  rw [one_def, ofR_mul, mulR_one]

private theorem mulRightLevel_one_eq_ofLevel (n : ℕ) :
    mulRightLevel (1 : FreeUnitalNearring X) n = ofLevel X n := by
  induction n with
  | zero =>
    apply FreeAddGroup.ext_hom; rintro ⟨r, hr⟩
    have h1 : FreeAddGroup.of ⟨r, hr⟩ = rToLevelB0 r := (rToLevelB0_of_ne_zero hr).symm
    change FreeAddGroup.lift (fun r : { r : FreeMonoidLeftZero X // r ≠ 0 } ↦ mulR r.1 (ofR 1))
      (FreeAddGroup.of ⟨r, hr⟩) = ofLevel X 0 (FreeAddGroup.of ⟨r, hr⟩)
    rw [FreeAddGroup.lift_apply_of, mulR_ofR, mul_one, h1, ofR]
  | succ n ih =>
    apply AddMonoid.Coprod.hom_ext
    · ext y
      change mulRightLevel 1 n y = ofLevel X (n + 1) (stepEmb X n y)
      rw [ih, ofLevel_stepEmb]
    · apply FreeAddGroup.ext_hom; rintro ⟨u, c⟩
      change FreeAddGroup.lift (fun d : levelD X n ↦ mulR (.word d.1) (mulRightLevel 1 n d.2.1))
        (FreeAddGroup.of ((u, c) : levelD X n)) = ofD X n (u, c)
      rw [FreeAddGroup.lift_apply_of, ih, mulR_word_ofC]

/-- Right multiplicative identity law `a * 1 = a` on `FreeUnitalNearring X`. -/
protected theorem mul_one (a : FreeUnitalNearring X) : a * (1 : FreeUnitalNearring X) = a := by
  obtain ⟨n, x, rfl⟩ := exists_ofLevel a
  change mulRightLevel 1 n x = ofLevel X n x
  rw [mulRightLevel_one_eq_ofLevel]

private theorem ofR_mem_leftAssocAddSubgroup (r : FreeMonoidLeftZero X) :
    ofR r ∈ Nearring.leftAssocAddSubgroup (FreeUnitalNearring X) := by
  rw [Nearring.mem_leftAssocAddSubgroup_iff]
  intro b c
  cases r with
  | one => simp [ofR_mul]
  | zero => simp [RightDistribClass.zero_mul]
  | wordZero u => simp
  | word u =>
    rcases eq_ofR_or_ofC_or_ofD b with ⟨s, rfl⟩ | ⟨k, c₀, rfl⟩ | ⟨k, ⟨v, c₀⟩, rfl⟩
    · simp [mulR_mul]
    · simp
    · simp only [ofR_mul, mulR_word_ofD, ofD_mul, ← mulR_mul, FreeMonoidLeftZero.word_mul_word]

private theorem ofD_mem_leftAssocAddSubgroup :
    ∀ (n : ℕ) (d : levelD X n), ofD X n d ∈ Nearring.leftAssocAddSubgroup (FreeUnitalNearring X) :=
  fun n ↦
    Nat.strong_induction_on n fun n ih ⟨u, c₀⟩ ↦ by
      have hc₀ : ofLevel X n c₀.1 ∈ Nearring.leftAssocAddSubgroup (FreeUnitalNearring X) := by
        refine (AddSubgroup.closure_le _).mpr ?_ (ofLevel_mem_closure_lt n c₀.1)
        rintro _ (⟨r, rfl⟩ | hU)
        · exact ofR_mem_leftAssocAddSubgroup r
        · obtain ⟨k, hk, d', rfl⟩ := Set.mem_iUnion₂.mp hU
          exact ih k hk d'
      rw [Nearring.mem_leftAssocAddSubgroup_iff]
      intro b c
      have h_u := Nearring.mem_leftAssocAddSubgroup_iff.mp (ofR_mem_leftAssocAddSubgroup (.word u))
      have h_c := Nearring.mem_leftAssocAddSubgroup_iff.mp hc₀ b c
      calc
        ofD X n (u, c₀) * (b * c)
          = ofR (.word u) * (ofLevel X n c₀.1 * (b * c)) := by rw [ofD_mul, ofR_mul]
        _ = ofR (.word u) * (ofLevel X n c₀.1 * b * c) := by rw [h_c]
        _ = ofR (.word u) * (ofLevel X n c₀.1 * b) * c := h_u _ c
        _ = ofD X n (u, c₀) * b * c := by rw [ofD_mul, ofR_mul]

/-- Right nearring structure on `FreeUnitalNearring X` established via the Laxton–Lockheart
generator associativity criterion. -/
noncomputable instance instNearring : Nearring (FreeUnitalNearring X) :=
  Nearring.ofMulAssocOnAddGenerators addSubgroup_closure_generators_eq_top <| by
    rintro _ (⟨r, rfl⟩ | hU) b c
    · exact Nearring.mem_leftAssocAddSubgroup_iff.mp (ofR_mem_leftAssocAddSubgroup r) b c
    · obtain ⟨n, d, rfl⟩ := Set.mem_iUnion.mp hU
      exact Nearring.mem_leftAssocAddSubgroup_iff.mp (ofD_mem_leftAssocAddSubgroup n d) b c

/-- Unital right nearring structure on `FreeUnitalNearring X` (also providing
`Monoid (FreeUnitalNearring X)`). -/
noncomputable instance instUnitalNearring : UnitalNearring (FreeUnitalNearring X) where
  toNearring := instNearring
  one_mul := FreeUnitalNearring.one_mul
  mul_one := FreeUnitalNearring.mul_one

/-- Multiplicativity of `FreeUnitalNearring.ofR`. -/
protected theorem ofR_map_mul (r s : FreeMonoidLeftZero X) : ofR (r * s) = ofR r * ofR s := by
  rw [ofR_mul, mulR_ofR]

/-- Bundled `MonoidWithLeftZeroHom` embedding `FreeMonoidLeftZero X →*ₗ₀ FreeUnitalNearring X`. -/
noncomputable def ofRHom : FreeMonoidLeftZero X →*ₗ₀ FreeUnitalNearring X where
  toFun := ofR
  map_zero' := ofR_zero
  map_one' := rfl
  map_mul' := FreeUnitalNearring.ofR_map_mul

/-- Explicit formula for `FreeUnitalNearring.ofRHom`. -/
theorem ofRHom_def :
    (ofRHom : FreeMonoidLeftZero X →*ₗ₀ FreeUnitalNearring X) =
      { toFun := ofR
        map_zero' := ofR_zero
        map_one' := rfl
        map_mul' := FreeUnitalNearring.ofR_map_mul } := rfl

@[simp, grind =] theorem ofRHom_apply (r : FreeMonoidLeftZero X) : ofRHom r = ofR r := rfl

end MultiplicationAndNearring

/-! ### 4. Generator Inclusion and Universal Property -/

section UniversalProperty

variable {X : Type u} {N : Type v} [UnitalNearring N]

/-- Canonical generator inclusion `X → FreeUnitalNearring X`. -/
noncomputable def of (x : X) : FreeUnitalNearring X := ofR (.of x)

/-- Explicit formula for `FreeUnitalNearring.of`. -/
theorem of_def (x : X) : of x = ofR (.of x) := rfl

/-- The canonical generator inclusion `of : X → FreeUnitalNearring X` is injective. -/
theorem of_injective : Function.Injective (of : X → FreeUnitalNearring X) :=
  ofR_injective.comp FreeMonoidLeftZero.of_injective

@[simp, grind =] theorem of_inj {x y : X} : (of x : FreeUnitalNearring X) = of y ↔ x = y :=
  of_injective.eq_iff

@[simp] theorem of_ne_zero (x : X) : (of x : FreeUnitalNearring X) ≠ 0 := by
  rw [of, ne_eq, ofR_eq_zero_iff]; exact FreeMonoidLeftZero.of_ne_zero x

@[simp] theorem of_ne_one (x : X) : (of x : FreeUnitalNearring X) ≠ 1 := by
  rw [of, one_def, ne_eq, ofR_inj]; exact FreeMonoidLeftZero.of_ne_one x

/-- Right multiplication by `0` on a generator `of x` is nonzero, witnessing that
`FreeUnitalNearring X` is not zero-symmetric whenever `X` is nonempty. -/
theorem of_mul_zero_ne_zero (x : X) : (of x : FreeUnitalNearring X) * 0 ≠ 0 := by
  rw [of, ← ofR_zero, ofR_mul, mulR_ofR, ne_eq, ofR_inj]
  exact FreeMonoidLeftZero.of_mul_zero_ne_zero x

/-- Stage-$n$ additive lift `levelB X n →+ N` extending `g : X → N`. -/
protected noncomputable def liftLevel (g : X → N) (n : ℕ) : levelB X n →+ N :=
  Nat.rec (motive := fun k ↦ levelB X k →+ N)
    (FreeAddGroup.lift fun r : { r : FreeMonoidLeftZero X // r ≠ 0 } ↦
      FreeMonoidLeftZero.lift g r.1)
    (fun k ih ↦ AddMonoid.Coprod.lift ih
      (FreeAddGroup.lift fun d : levelD X k ↦
        FreeMonoidLeftZero.lift g (.word d.1) * ih d.2.1))
    n

/-- Compatibility of `liftLevel` with transition homomorphisms `emb`. -/
protected theorem liftLevel_emb (g : X → N) {i j : ℕ} (h : i ≤ j) (x : levelB X i) :
    FreeUnitalNearring.liftLevel g i x =
      FreeUnitalNearring.liftLevel g j (emb X i j h x) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi0; simp
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      rw [emb_succ hik, AddMonoidHom.comp_apply, ih hik]
      rfl

/-- Additive homomorphism underlying `FreeUnitalNearring.lift`. -/
noncomputable def liftAddHom (g : X → N) : FreeUnitalNearring X →+ N where
  toFun := DirectLimit.lift (fun i j h ↦ emb X i j h) (fun n ↦ FreeUnitalNearring.liftLevel g n)
    (fun _ _ h x ↦ FreeUnitalNearring.liftLevel_emb g h x)
  map_zero' := DirectLimit.lift_zero (f := fun i j h ↦ emb X i j h)
    (fun n ↦ FreeUnitalNearring.liftLevel g n) _
  map_add' := DirectLimit.lift_add (f := fun i j h ↦ emb X i j h)
    (fun n ↦ FreeUnitalNearring.liftLevel g n) _

private theorem liftAddHom_ofR (g : X → N) (r : FreeMonoidLeftZero X) :
    liftAddHom g (ofR r) = FreeMonoidLeftZero.lift g r := by
  change FreeUnitalNearring.liftLevel g 0 (rToLevelB0 r) = FreeMonoidLeftZero.lift g r
  by_cases hr : r = 0
  · subst hr
    rw [rToLevelB0_zero, map_zero]
    exact map_zero (FreeUnitalNearring.liftLevel g 0)
  · rw [rToLevelB0_of_ne_zero hr]
    exact FreeAddGroup.lift_apply_of

private theorem liftAddHom_ofD (g : X → N) (n : ℕ) (u : FreeSemigroup X) (c : ↥(levelC X n)) :
    liftAddHom g (ofD X n (u, c)) =
      FreeMonoidLeftZero.lift g (.word u) * liftAddHom g (ofLevel X n c.1) := by
  change AddMonoid.Coprod.lift (FreeUnitalNearring.liftLevel g n)
    (FreeAddGroup.lift fun d : levelD X n ↦
      FreeMonoidLeftZero.lift g (.word d.1) * FreeUnitalNearring.liftLevel g n d.2.1)
    (AddMonoid.Coprod.inr (FreeAddGroup.of ((u, c) : levelD X n))) =
      FreeMonoidLeftZero.lift g (.word u) * FreeUnitalNearring.liftLevel g n c.1
  rw [AddMonoid.Coprod.lift_apply_inr, FreeAddGroup.lift_apply_of]

private theorem liftAddHom_mulR (g : X → N) (r : FreeMonoidLeftZero X)
    (b : FreeUnitalNearring X) :
    liftAddHom g (mulR r b) = FreeMonoidLeftZero.lift g r * liftAddHom g b := by
  cases r with
  | one => simp [map_one]
  | zero => simp [map_zero]
  | wordZero u =>
    rw [mulR_wordZero, liftAddHom_ofR, ← FreeMonoidLeftZero.word_mul_zero, map_mul, map_zero,
      SemigroupWithLeftZero.mul_zero_mul]
  | word u =>
    rcases eq_ofR_or_ofC_or_ofD b with ⟨s, rfl⟩ | ⟨n, c, rfl⟩ | ⟨n, ⟨v, c⟩, rfl⟩
    · rw [mulR_ofR, liftAddHom_ofR, liftAddHom_ofR, map_mul]
    · rw [mulR_word_ofC, liftAddHom_ofD]
    · rw [mulR_word_ofD, liftAddHom_ofD, liftAddHom_ofD, ← FreeMonoidLeftZero.word_mul_word,
        map_mul, mul_assoc]

private def rightMulAddHom (φ : FreeUnitalNearring X →+ N) (y : N) :
    FreeUnitalNearring X →+ N where
  toFun a := φ a * y
  map_zero' := by rw [map_zero, Nearring.zero_mul]
  map_add' a₁ a₂ := by rw [map_add, Nearring.add_mul]

/-- Multiplicativity of `FreeUnitalNearring.liftAddHom`. -/
protected theorem liftAddHom_map_mul (g : X → N) (a b : FreeUnitalNearring X) :
    liftAddHom g (a * b) = liftAddHom g a * liftAddHom g b := by
  let lhsHom : FreeUnitalNearring X →+ N := (liftAddHom g).comp (mulRight b)
  let rhsHom : FreeUnitalNearring X →+ N := rightMulAddHom (liftAddHom g) (liftAddHom g b)
  have hofR : ∀ r, ofR r ∈ lhsHom.eqLocus rhsHom := fun r ↦ by
    change liftAddHom g (ofR r * b) = liftAddHom g (ofR r) * liftAddHom g b
    rw [ofR_mul, liftAddHom_mulR, liftAddHom_ofR]
  have hofD : ∀ n d, ofD X n d ∈ lhsHom.eqLocus rhsHom := fun n ↦
    Nat.strong_induction_on n fun n ih ⟨u, c⟩ ↦ by
      have hc : ofLevel X n c.1 ∈ lhsHom.eqLocus rhsHom := by
        refine (AddSubgroup.closure_le _).mpr ?_ (ofLevel_mem_closure_lt n c.1)
        rintro _ (⟨r, rfl⟩ | hU)
        · exact hofR r
        · obtain ⟨k, hk, d', rfl⟩ := Set.mem_iUnion₂.mp hU
          exact ih k hk d'
      have hc' : liftAddHom g (ofLevel X n c.1 * b) =
          liftAddHom g (ofLevel X n c.1) * liftAddHom g b := hc
      change liftAddHom g (ofD X n (u, c) * b) = liftAddHom g (ofD X n (u, c)) * liftAddHom g b
      rw [ofD_mul, liftAddHom_mulR, hc', liftAddHom_ofD, mul_assoc]
  have htop : lhsHom.eqLocus rhsHom = ⊤ := by
    rw [eq_top_iff, ← addSubgroup_closure_generators_eq_top, AddSubgroup.closure_le]
    rintro _ (⟨r, rfl⟩ | hU)
    · exact hofR r
    · obtain ⟨n, d, rfl⟩ := Set.mem_iUnion.mp hU
      exact hofD n d
  exact (htop ▸ AddSubgroup.mem_top a : a ∈ lhsHom.eqLocus rhsHom)

/-- Preservation of `1` by `FreeUnitalNearring.liftAddHom`. -/
protected theorem liftAddHom_map_one (g : X → N) : liftAddHom g 1 = 1 := by
  change liftAddHom g (ofR 1) = 1
  rw [liftAddHom_ofR, map_one]

/-- Universal lift of a function `g : X → N` into any unital right nearring `N` to a bundled
unital nearring homomorphism `FreeUnitalNearring X →ₙᵣ₁ N`. -/
noncomputable def lift (g : X → N) : FreeUnitalNearring X →ₙᵣ₁ N :=
  UnitalNearringHom.mk' (liftAddHom g)
    (FreeUnitalNearring.liftAddHom_map_one g)
    (map_add (liftAddHom g))
    (FreeUnitalNearring.liftAddHom_map_mul g)

/-- Explicit characterization of `FreeUnitalNearring.lift`. -/
theorem lift_def (g : X → N) : (lift g : FreeUnitalNearring X → N) = liftAddHom g := rfl

@[simp, grind =]
theorem lift_ofR (g : X → N) (r : FreeMonoidLeftZero X) :
    lift g (ofR r) = FreeMonoidLeftZero.lift g r :=
  liftAddHom_ofR g r

@[simp, grind =]
theorem lift_of (g : X → N) (x : X) : lift g (of x) = g x := by
  rw [of, lift_ofR, FreeMonoidLeftZero.lift_of]

@[simp, grind =]
theorem lift_comp_of (g : X → N) : lift g ∘ of = g := funext (lift_of g)

/-- Uniqueness of the universal lift out of `FreeUnitalNearring X`: any unital nearring
homomorphism `f` agreeing with `g` on `of x` for all `x : X` equals `lift g`. -/
theorem lift_unique {g : X → N} {f : FreeUnitalNearring X →ₙᵣ₁ N}
    (hf : ∀ x : X, f (of x) = g x) : f = lift g := by
  have hR : (UnitalNearringHom.toMonoidWithLeftZeroHom f).comp ofRHom =
      FreeMonoidLeftZero.lift g :=
    FreeMonoidLeftZero.lift_unique fun x ↦ hf x
  have hofR : ∀ r, ofR r ∈ f.toNearringHom.toAddMonoidHom.eqLocus
      (lift g).toNearringHom.toAddMonoidHom := fun r ↦ by
    change f (ofR r) = lift g (ofR r)
    rw [lift_ofR, ← hR]; rfl
  have hofD : ∀ n d, ofD X n d ∈ f.toNearringHom.toAddMonoidHom.eqLocus
      (lift g).toNearringHom.toAddMonoidHom := fun n ↦
    Nat.strong_induction_on n fun n ih ⟨u, c⟩ ↦ by
      have hc : ofLevel X n c.1 ∈ f.toNearringHom.toAddMonoidHom.eqLocus
          (lift g).toNearringHom.toAddMonoidHom := by
        refine (AddSubgroup.closure_le _).mpr ?_ (ofLevel_mem_closure_lt n c.1)
        rintro _ (⟨r, rfl⟩ | hU)
        · exact hofR r
        · obtain ⟨k, hk, d', rfl⟩ := Set.mem_iUnion₂.mp hU
          exact ih k hk d'
      have hprod : ofD X n (u, c) = ofR (.word u) * ofLevel X n c.1 := by
        rw [ofR_mul, mulR_word_ofC]
      change f (ofD X n (u, c)) = lift g (ofD X n (u, c))
      have hr : f (ofR (.word u)) = lift g (ofR (.word u)) := hofR (.word u)
      have hc' : f (ofLevel X n c.1) = lift g (ofLevel X n c.1) := hc
      rw [hprod, map_mul, map_mul, hr, hc']
  have htop : f.toNearringHom.toAddMonoidHom.eqLocus
      (lift g).toNearringHom.toAddMonoidHom = ⊤ := by
    rw [eq_top_iff, ← addSubgroup_closure_generators_eq_top, AddSubgroup.closure_le]
    rintro _ (⟨r, rfl⟩ | hU)
    · exact hofR r
    · obtain ⟨n, d, rfl⟩ := Set.mem_iUnion.mp hU
      exact hofD n d
  ext a
  exact (htop ▸ AddSubgroup.mem_top a : a ∈ f.toNearringHom.toAddMonoidHom.eqLocus _)

/-- Two unital nearring homomorphisms out of `FreeUnitalNearring X` are equal if they agree on
every generator `of x`. -/
@[ext 1100]
theorem hom_ext {f₁ f₂ : FreeUnitalNearring X →ₙᵣ₁ N} (h : ∀ x : X, f₁ (of x) = f₂ (of x)) :
    f₁ = f₂ :=
  (lift_unique h).trans (lift_unique fun _ ↦ rfl).symm

@[simp, grind =]
theorem lift_comp_of_eq (f : FreeUnitalNearring X →ₙᵣ₁ N) : lift (f ∘ of) = f :=
  (lift_unique fun _ ↦ rfl).symm

/-- Universal property adjunction equivalence `(FreeUnitalNearring X →ₙᵣ₁ N) ≃ (X → N)` for the
free unital right nearring on `X`. -/
noncomputable def liftEquiv : (FreeUnitalNearring X →ₙᵣ₁ N) ≃ (X → N) where
  toFun f x := f (of x)
  invFun := lift
  left_inv := lift_comp_of_eq
  right_inv := lift_comp_of

/-- Explicit formula for `FreeUnitalNearring.liftEquiv`. -/
theorem liftEquiv_def :
    (liftEquiv : (FreeUnitalNearring X →ₙᵣ₁ N) ≃ (X → N)) =
      { toFun := fun f x ↦ f (of x)
        invFun := lift
        left_inv := lift_comp_of_eq
        right_inv := lift_comp_of } := rfl

@[simp, grind =] theorem liftEquiv_apply (f : FreeUnitalNearring X →ₙᵣ₁ N) (x : X) :
    liftEquiv f x = f (of x) := rfl
@[simp, grind =] theorem liftEquiv_symm_apply (g : X → N) : liftEquiv.symm g = lift g := rfl

end UniversalProperty

end FreeUnitalNearring

end Papers.arxiv_2608_08992
