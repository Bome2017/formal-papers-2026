module

public import PaperLib.Algebra.Nearring.Decomposition
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_2608_08992.SemigroupLeftZero

/-!
# Explicit Construction of the Free Right Nearring

Explicit inductive construction of the free (not necessarily zero-symmetric) right nearring $F(X)$
over a generating type $X$, formalizing Sections 2.2–2.8 (lines 138–515) of Stefan Veldsman,
*Free nearrings* (`arXiv:2608.08992v1`, `Free_nearrings.tex`).

Starting from the explicit free semigroup with left zero $R = R_w \sqcup R_0$
(`FreeSemigroupLeftZero X`) constructed in Section 2.1, Meldrum's inductive tower builds an
ascending chain of additive groups $B_0 \hookrightarrow B_1 \hookrightarrow B_2 \hookrightarrow
\cdots$ by setting $B_0 = \mathrm{Fg}(R \setminus \{0_R\})$ and $B_{n+1} = B_n * \mathrm{Fg}(D_n)$,
where $C_n = B_n \setminus A_n$ consists of elements at stage $n$ that are not single multiplicative
terms from earlier stages and $D_n = R_w \times C_n$ adjoins formal left products $w \cdot c$ by
nonempty words $w \in R_w$. Taking the direct limit $F(X) = \varinjlim_n B_n$ yields an additive
group equipped with an explicit right-distributive, associative multiplication making $F(X)$ the
free right nearring on $X$, which admits no multiplicative identity whenever $X$ is nonempty.

## Main declarations

- **Statement-discrepancy witnesses on the unamended $D_0 = R \times C_0$ formulation**:
  - `FreeNearring.rToLevelB0`, `FreeNearring.levelC0`, `FreeNearring.UnamendedD0`,
    `FreeNearring.UnamendedB1`: base additive group $B_0$, complement $C_0 = B_0 \setminus R$, and
    the unamended stage-1 group $B_0 * \mathrm{Fg}(R \times C_0)$.
  - `FreeNearring.add_self_mem_levelC0`, `FreeNearring.exists_mem_levelC_zero`,
    `FreeNearring.unamended_const_assoc_counterexample`,
    `FreeNearring.unamended_zero_generator_ne_zero`: nonemptiness of $C_0$ for nonempty $X$ and
    witnesses showing that $(x 0_R) \cdot c \neq x (0_R c)$ and $(0_R, c) \neq 0$ in
    `UnamendedB1 X`.
- **Meldrum inductive tower and direct limit** (§2.2–2.3):
  - `FreeNearring.levelB`, `FreeNearring.levelA`, `FreeNearring.levelC`, `FreeNearring.levelD`,
    `FreeNearring.stepEmb`, `FreeNearring.dToLevelB`, `FreeNearring.emb`: inductive groups $B_n$,
    subsets $A_n, C_n$, formal product sets $D_n = R_w \times C_n$, and injective transition homs.
  - `FreeNearring`: direct limit $\varinjlim_n B_n$ carrying `AddGroup (FreeNearring X)`.
  - `FreeNearring.ofLevel`, `FreeNearring.ofR`, `FreeNearring.ofD`,
    `FreeNearring.levelC_union_levelA`,
    `FreeNearring.diff_range_stepEmb_eq_levelC_union_range_dToLevelB`,
    `FreeNearring.addSubgroup_closure_generators_eq_top`: canonical injections and §2.2 structural
    identities.
- **Explicit multiplication, right distributivity, and associativity** (§2.4–2.7):
  - `FreeNearring.ElemClass`, `FreeNearring.elemClassEquiv`: unique classification of every element
    of `FreeNearring X` into $R$, $C_n$, or $D_n$.
  - `FreeNearring.mulR`, `FreeNearring.mulRightB`, `FreeNearring.mulRight`,
    `FreeNearring.instMul`, `FreeNearring.instRightDistribClass`, `FreeNearring.instNearring`,
    `FreeNearring.ofRHom`: explicit multiplication, right distributivity, Laxton–Lockheart
    associativity on additive generators, and bundled morphism $R \to F(X)$.
  - `FreeNearring.ofR_mul_ofR`, `FreeNearring.ofR_word_mul_ofLevel_levelC`,
    `FreeNearring.ofR_word_mul_ofD`, `FreeNearring.ofR_wordZero_mul`, `FreeNearring.ofD_mul`,
    `FreeNearring.neg_ofD_eq_neg_ofR_mul`: explicit Step 1–4 multiplication identities.
- **Universal property and absence of multiplicative identity** (§2.8 and line 513):
  - `FreeNearring.of`, `FreeNearring.of_injective`, `FreeNearring.instNontrivial`,
    `FreeNearring.not_isZeroSymmetric`: generator embedding, nontriviality, and non-zero-symmetry.
  - `FreeNearring.lift`, `FreeNearring.lift_of`, `FreeNearring.lift_ofR`,
    `FreeNearring.lift_unique`, `FreeNearring.hom_ext`, `FreeNearring.liftEquiv`: freeness of
    `FreeNearring X` in the variety of right nearrings.
  - `FreeNearring.not_exists_left_id`, `FreeNearring.not_exists_mul_identity`: absence of a left
    (hence two-sided) multiplicative identity when $X$ is nonempty.

## Source correspondence

- `Free_nearrings.tex` (`arXiv:2608.08992v1`):
  - Section 2.2 (`lines 138–193`, inductive definition of $A_n, B_n, C_n, D_n$, direct-limit union
    $F(X) = \bigcup_{n=0}^\infty B_n$, $B_n = C_n \cup A_n$, $B_n \setminus B_{n-1} = C_n \cup
    D_{n-1}$, and additive generation by $\bigcup_{n=-1}^\infty D_n$):
    `FreeNearring.levelB`, `FreeNearring.levelA`, `FreeNearring.levelC`, `FreeNearring.levelD`,
    `FreeNearring.stepEmb`, `FreeNearring.dToLevelB`, `FreeNearring.emb`, `FreeNearring`,
    `FreeNearring.ofLevel`, `FreeNearring.ofR`, `FreeNearring.ofD`,
    `FreeNearring.levelC_union_levelA`,
    `FreeNearring.diff_range_stepEmb_eq_levelC_union_range_dToLevelB`,
    `FreeNearring.addSubgroup_closure_generators_eq_top`.
  - Section 2.3 (`lines 196–251`, free additive group $B_0 = \mathrm{Fg}(R, +)$ with $0_R = 0$ and
    free group coproducts $B_n * \mathrm{Fg}(D_n)$): `FreeNearring.rToLevelB0`,
    `FreeNearring.instAddGroupTowerNodeB`, `FreeNearring.instAddGroup`.
  - Section 2.4 (`lines 254–324`, trichotomy $b \in R \cup C_n \cup D_n$ and Steps 1–4 defining
    multiplication on $F(X)$): `FreeNearring.ElemClass`, `FreeNearring.elemClassEquiv`,
    `FreeNearring.mulR`, `FreeNearring.mulRightB`, `FreeNearring.mulRight`, `FreeNearring.instMul`,
    `FreeNearring.ofR_mul_ofR`, `FreeNearring.ofR_word_mul_ofLevel_levelC`,
    `FreeNearring.ofR_word_mul_ofD`, `FreeNearring.ofR_wordZero_mul`, `FreeNearring.ofD_mul`,
    `FreeNearring.neg_ofD_eq_neg_ofR_mul`.
  - Sections 2.5–2.6 (`lines 327–361`, right distributivity, $0 b = 0$, and $(-a)b = -(ab)$):
    `FreeNearring.instRightDistribClass`, `FreeNearring.zero_mul`, `FreeNearring.neg_mul`.
  - Section 2.7 (`lines 364–453`, Laxton–Lockheart associativity verification on $D_{-1} = R$ and
    inductively on $D_n$): `FreeNearring.ofR_mem_leftAssocAddSubgroup`,
    `FreeNearring.ofD_mem_leftAssocAddSubgroup`, `FreeNearring.instNearring`,
    `FreeNearring.ofRHom`.
  - Section 2.8 and line 513 (`lines 456–515`, universal extension of $g : X \to N$ to a unique
    nearring homomorphism $f : F(X) \to N$ and non-existence of a multiplicative identity):
    `FreeNearring.of`, `FreeNearring.of_injective`, `FreeNearring.lift`, `FreeNearring.lift_of`,
    `FreeNearring.lift_ofR`, `FreeNearring.lift_unique`, `FreeNearring.hom_ext`,
    `FreeNearring.liftEquiv`, `FreeNearring.not_exists_left_id`,
    `FreeNearring.not_exists_mul_identity`.
-/

@[expose] public section

universe u v

open scoped Nearring
open scoped Papers.arxiv_2608_08992

namespace Papers.arxiv_2608_08992

/-! ### 1. Base Embedding $R \hookrightarrow B_0$ and Unamended $D_0$ Counterexamples -/

namespace FreeNearring

/-- Nonzero elements $R \setminus \{0_R\}$ of `FreeSemigroupLeftZero X`, serving as the free
additive generators of $B_0 = \mathrm{Fg}(R, +)$ after identifying $0_R$ with $0$ (§2.3(a)). -/
abbrev NonzeroR (X : Type u) : Type u :=
  { r : FreeSemigroupLeftZero X // r ≠ 0 }

/-- Canonical map $R \to B_0 = \mathrm{Fg}(R \setminus \{0_R\})$ sending $0_R \mapsto 0$ and every
nonzero $r \in R \setminus \{0_R\}$ to its free additive generator (§2.3(a), lines 199–215). -/
def rToLevelB0 {X : Type u} : FreeSemigroupLeftZero X → FreeAddGroup (NonzeroR X)
  | .zero => 0
  | .word w => FreeAddGroup.of ⟨.word w, FreeSemigroupLeftZero.word_ne_zero w⟩
  | .wordZero w => FreeAddGroup.of ⟨.wordZero w, FreeSemigroupLeftZero.wordZero_ne_zero w⟩

/-- Explicit formula for `FreeNearring.rToLevelB0`. -/
theorem rToLevelB0_def {X : Type u} (r : FreeSemigroupLeftZero X) :
    rToLevelB0 r =
      match r with
      | .zero => 0
      | .word w => FreeAddGroup.of ⟨.word w, FreeSemigroupLeftZero.word_ne_zero w⟩
      | .wordZero w => FreeAddGroup.of ⟨.wordZero w, FreeSemigroupLeftZero.wordZero_ne_zero w⟩ :=
  rfl

/-- `rToLevelB0` maps `0 : FreeSemigroupLeftZero X` to `0`. -/
@[simp, grind =]
theorem rToLevelB0_zero {X : Type u} : rToLevelB0 (0 : FreeSemigroupLeftZero X) = 0 := rfl

/-- On any subtype element `r : NonzeroR X`, `rToLevelB0 r.1` agrees with `FreeAddGroup.of r`. -/
@[simp, grind =]
theorem rToLevelB0_coe {X : Type u} (r : NonzeroR X) :
    rToLevelB0 r.1 = FreeAddGroup.of r := by
  rcases r with ⟨r, hr⟩
  cases r with
  | zero => exact absurd rfl hr
  | word _ => rfl
  | wordZero _ => rfl

private def rAugmentation (X : Type u) : FreeAddGroup (NonzeroR X) →+ ℤ :=
  FreeAddGroup.lift fun _ ↦ (1 : ℤ)

private theorem rAugmentation_rToLevelB0_mem {X : Type u} (r : FreeSemigroupLeftZero X) :
    rAugmentation X (rToLevelB0 r) = 0 ∨ rAugmentation X (rToLevelB0 r) = 1 := by
  cases r <;> [ (right; simp [rAugmentation, rToLevelB0]); (left; rfl);
    (right; simp [rAugmentation, rToLevelB0]) ]

/-- `rToLevelB0` embeds `FreeSemigroupLeftZero X` injectively into `FreeAddGroup (NonzeroR X)`. -/
theorem rToLevelB0_injective {X : Type u} :
    Function.Injective (rToLevelB0 (X := X)) := by
  intro r₁ r₂ h
  cases r₁ with
  | zero =>
    cases r₂ with
    | zero => rfl
    | word w => simpa [rAugmentation, rToLevelB0] using congrArg (rAugmentation X) h
    | wordZero w => simpa [rAugmentation, rToLevelB0] using congrArg (rAugmentation X) h
  | word w₁ =>
    cases r₂ with
    | zero => simpa [rAugmentation, rToLevelB0] using congrArg (rAugmentation X) h
    | word w₂ => exact congrArg Subtype.val (FreeAddGroup.of_injective h)
    | wordZero w₂ => exact congrArg Subtype.val (FreeAddGroup.of_injective h)
  | wordZero w₁ =>
    cases r₂ with
    | zero => simpa [rAugmentation, rToLevelB0] using congrArg (rAugmentation X) h
    | word w₂ => exact congrArg Subtype.val (FreeAddGroup.of_injective h)
    | wordZero w₂ => exact congrArg Subtype.val (FreeAddGroup.of_injective h)

/-- Base complement $C_0 = B_0 \setminus R$ (§2.2, line 150). -/
def levelC0 (X : Type u) : Set (FreeAddGroup (NonzeroR X)) :=
  (Set.range (rToLevelB0 (X := X)))ᶜ

/-- Explicit definition of `FreeNearring.levelC0`. -/
theorem levelC0_def (X : Type u) : levelC0 X = (Set.range (rToLevelB0 (X := X)))ᶜ := rfl

/-- For any generator $x \in X$, the sum $x + x \in B_0$ lies in $C_0 = B_0 \setminus R$ because
its generator-length augmentation is $2 \notin \{0, 1\}$. -/
theorem add_self_mem_levelC0 {X : Type u} (x : X) :
    rToLevelB0 (.of x) + rToLevelB0 (.of x) ∈ levelC0 X := by
  rintro ⟨r, hr⟩
  have haug := congrArg (rAugmentation X) hr
  have htwo : rAugmentation X (rToLevelB0 (.of x) + rToLevelB0 (.of x)) = 2 := by
    simp [rAugmentation, FreeSemigroupLeftZero.of_def, rToLevelB0]
  rcases rAugmentation_rToLevelB0_mem r with h0 | h1 <;> omega

/-- Unamended stage-0 formal product type $R \times C_0$ from the literal text of §2.2 (line 151),
retaining elements of $R_0$ in the left factor. -/
abbrev UnamendedD0 (X : Type u) : Type u :=
  FreeSemigroupLeftZero X × ↥(levelC0 X)

/-- Unamended stage-1 additive group $B_0 * \mathrm{Fg}(R \times C_0)$ corresponding to
`UnamendedD0 X`. -/
abbrev UnamendedB1 (X : Type u) : Type u :=
  AddMonoid.Coprod (FreeAddGroup (NonzeroR X)) (FreeAddGroup (UnamendedD0 X))

/-- Counterexample to §2.7 Step 1(a)(ii) (line 382) under the unamended Step 1(c) rule (line 270):
for $x \in X$ and $c \in C_0$, $x (0_R c) = x 0_R \in B_0$ embeds via `inl`, whereas the unamended
formal product $(x 0_R) \cdot c \in R \times C_0$ embeds via `inr`, and the two elements are
distinct in `UnamendedB1 X`. -/
theorem unamended_const_assoc_counterexample {X : Type u} (x : X) (c : levelC0 X) :
    (AddMonoid.Coprod.inl (rToLevelB0 (.wordZero (.of x))) : UnamendedB1 X) ≠
      AddMonoid.Coprod.inr (FreeAddGroup.of (.wordZero (.of x), c)) := by
  intro h
  let φ : UnamendedB1 X →+ ℤ :=
    AddMonoid.Coprod.lift 0 (FreeAddGroup.lift fun _ : UnamendedD0 X ↦ (1 : ℤ))
  have hφ : φ (AddMonoid.Coprod.inl (rToLevelB0 (.wordZero (.of x)))) =
      φ (AddMonoid.Coprod.inr (FreeAddGroup.of (.wordZero (.of x), c))) := congrArg φ h
  simp [φ, UnamendedB1] at hφ

/-- In `UnamendedB1 X`, a formal pair $(0_R, c) \in R \times C_0$ gives a nonzero generator
$\mathrm{inr}(\mathrm{of}(0_R, c)) \neq 0$, whereas $0 \cdot c = 0$ in every right nearring. -/
theorem unamended_zero_generator_ne_zero {X : Type u} (c : levelC0 X) :
    (AddMonoid.Coprod.inr (FreeAddGroup.of ((0 : FreeSemigroupLeftZero X), c)) :
      UnamendedB1 X) ≠ 0 := by
  intro h
  let φ : UnamendedB1 X →+ ℤ :=
    AddMonoid.Coprod.lift 0 (FreeAddGroup.lift fun _ : UnamendedD0 X ↦ (1 : ℤ))
  have hφ : φ (AddMonoid.Coprod.inr (FreeAddGroup.of ((0 : FreeSemigroupLeftZero X), c))) =
      φ 0 := congrArg φ h
  simp [φ, UnamendedB1] at hφ

/-! ### 2. Explicit Meldrum Inductive Tower and Direct Limit (§2.2–2.3) -/

/-- Bundled stage node `(B_n, instAddGroup, A_n)` used for structural recursion in Meldrum's
inductive tower. -/
structure TowerNode : Type (u + 1) where
  /-- Underlying carrier of $B_n$. -/
  B : Type u
  /-- Additive group structure on $B_n$. -/
  instAddGroup : AddGroup B
  /-- Single-term subset $A_n \subseteq B_n$. -/
  A : Set B

/-- Additive group instance on `(node : TowerNode).B`. -/
instance instAddGroupTowerNodeB (node : TowerNode.{u}) : AddGroup node.B :=
  node.instAddGroup

/-- Structural recursion defining `(B_n, instAddGroup, A_n)` for all `n : ℕ`. -/
@[reducible]
def towerAux (X : Type u) : ℕ → TowerNode.{u}
  | 0 =>
    { B := FreeAddGroup (NonzeroR X)
      instAddGroup := inferInstance
      A := Set.range (rToLevelB0 (X := X)) }
  | n + 1 =>
    let prev := towerAux X n
    let D := FreeSemigroup X × ↥prev.Aᶜ
    { B := AddMonoid.Coprod prev.B (FreeAddGroup D)
      instAddGroup := inferInstance
      A := Set.range AddMonoid.Coprod.inl ∪
        Set.range (AddMonoid.Coprod.inr ∘ (FreeAddGroup.of : D → FreeAddGroup D)) }

/-- Stage-$n$ additive group $B_n$ of Meldrum's inductive tower (§2.2, lines 148 & 164):
$B_0 = \mathrm{Fg}(R \setminus \{0_R\})$ and $B_{n+1} = B_n * \mathrm{Fg}(D_n)$. -/
abbrev levelB (X : Type u) (n : ℕ) : Type u := (towerAux X n).B

/-- Stage-$n$ subset $A_n \subseteq B_n$ (§2.2, lines 147 & 163): $A_0 = R$ and
$A_{n+1} = B_n \cup D_n$. -/
abbrev levelA (X : Type u) (n : ℕ) : Set (levelB X n) := (towerAux X n).A

/-- Stage-$n$ complement $C_n = B_n \setminus A_n$ (§2.2, lines 150 & 167). -/
abbrev levelC (X : Type u) (n : ℕ) : Set (levelB X n) := (levelA X n)ᶜ

/-- Stage-$n$ formal product type $D_n = R_w \times C_n$ of nonempty words over $X$ with elements
of $C_n$ (§2.2, lines 151 & 168, restricted to $R_w$). -/
abbrev levelD (X : Type u) (n : ℕ) : Type u := FreeSemigroup X × ↥(levelC X n)

/-- Definitional characterization of `levelC`. -/
theorem levelC_def (X : Type u) (n : ℕ) : levelC X n = (levelA X n)ᶜ := rfl

/-- Definitional characterization of `levelD`. -/
theorem levelD_def (X : Type u) (n : ℕ) : levelD X n = (FreeSemigroup X × ↥(levelC X n)) := rfl

/-- Whenever `X` is nonempty, `levelC X 0` ($C_0 = B_0 \setminus R$) is nonempty. -/
theorem exists_mem_levelC_zero {X : Type u} [Nonempty X] :
    ∃ c : levelB X 0, c ∈ levelC X 0 :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨rToLevelB0 (.of x) + rToLevelB0 (.of x), add_self_mem_levelC0 x⟩

/-- One-step canonical additive group embedding $B_n \hookrightarrow B_{n+1}$ into the left factor
of $B_{n+1} = B_n * \mathrm{Fg}(D_n)$ (§2.2, line 174). -/
def stepEmb (X : Type u) (n : ℕ) : levelB X n →+ levelB X (n + 1) := AddMonoid.Coprod.inl

/-- Explicit definition of `FreeNearring.stepEmb`. -/
theorem stepEmb_def (X : Type u) (n : ℕ) :
    stepEmb X n = (AddMonoid.Coprod.inl : levelB X n →+ levelB X (n + 1)) := rfl

/-- `stepEmb X n` is injective. -/
theorem stepEmb_injective (X : Type u) (n : ℕ) : Function.Injective (stepEmb X n) :=
  AddMonoid.Coprod.inl_injective

/-- Canonical injection $D_n \hookrightarrow B_{n+1}$ into the free right factor of
$B_{n+1} = B_n * \mathrm{Fg}(D_n)$ (§2.2, line 163). -/
def dToLevelB (X : Type u) (n : ℕ) : levelD X n → levelB X (n + 1) :=
  AddMonoid.Coprod.inr ∘ FreeAddGroup.of

/-- Explicit definition of `FreeNearring.dToLevelB`. -/
theorem dToLevelB_def (X : Type u) (n : ℕ) (d : levelD X n) :
    dToLevelB X n d = AddMonoid.Coprod.inr (FreeAddGroup.of d) := rfl

/-- `dToLevelB X n` is injective. -/
theorem dToLevelB_injective (X : Type u) (n : ℕ) : Function.Injective (dToLevelB X n) :=
  AddMonoid.Coprod.inr_injective.comp FreeAddGroup.of_injective

/-- The images of $B_n$ (`stepEmb`) and $D_n$ (`dToLevelB`) inside $B_{n+1}$ are disjoint. -/
theorem disjoint_range_stepEmb_range_dToLevelB (X : Type u) (n : ℕ) :
    Disjoint (Set.range (stepEmb X n)) (Set.range (dToLevelB X n)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨b, rfl⟩ ⟨d, hd⟩
  let φ := AddMonoid.Coprod.lift (0 : levelB X n →+ ℤ)
    (FreeAddGroup.lift fun _ : levelD X n ↦ (1 : ℤ))
  have hφ : φ (AddMonoid.Coprod.inr (FreeAddGroup.of d)) = φ (AddMonoid.Coprod.inl b) :=
    congrArg φ hd
  rw [AddMonoid.Coprod.lift_apply_inr, AddMonoid.Coprod.lift_apply_inl,
    FreeAddGroup.lift_apply_of, AddMonoidHom.zero_apply] at hφ
  exact absurd hφ (by decide)

/-- Explicit formula for `levelA X (n + 1)` as the union of `stepEmb` and `dToLevelB` ranges. -/
theorem levelA_succ (X : Type u) (n : ℕ) :
    levelA X (n + 1) = Set.range (stepEmb X n) ∪ Set.range (dToLevelB X n) := rfl

/-- Partition $B_n = C_n \cup A_n$ (§2.2, line 183). -/
theorem levelC_union_levelA (X : Type u) (n : ℕ) : levelC X n ∪ levelA X n = Set.univ :=
  Set.compl_union_self (levelA X n)

/-- Decomposition $B_{n+1} \setminus B_n = C_{n+1} \cup D_n$ (§2.2, line 183). -/
theorem diff_range_stepEmb_eq_levelC_union_range_dToLevelB (X : Type u) (n : ℕ) :
    Set.univ \ Set.range (stepEmb X n) =
      levelC X (n + 1) ∪ Set.range (dToLevelB X n) := by
  rw [levelC_def, levelA_succ]
  ext x
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.compl_union, Set.mem_union,
    Set.mem_inter_iff, Set.mem_compl_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hd : x ∈ Set.range (dToLevelB X n)
    · exact Or.inr hd
    · exact Or.inl ⟨hx, hd⟩
  · rintro (⟨hx, _⟩ | hd)
    · exact hx
    · exact Set.disjoint_right.mp (disjoint_range_stepEmb_range_dToLevelB X n) hd

/-- Multi-step transition homomorphism $B_i \to B_j$ ($i \le j$) obtained by iterating `stepEmb`. -/
def emb (X : Type u) (i j : ℕ) (h : i ≤ j) : levelB X i →+ levelB X j :=
  Nat.leRecOn h (@fun k g ↦ (stepEmb X k).comp g) (AddMonoidHom.id _)

/-- `emb X i i le_rfl` is the identity additive homomorphism on `levelB X i`. -/
@[simp, grind =]
theorem emb_self (X : Type u) (i : ℕ) :
    emb X i i le_rfl = AddMonoidHom.id (levelB X i) := by
  simp [emb, Nat.leRecOn_self]

/-- `emb` steps from `j` to `j + 1` by post-composing with `stepEmb X j`. -/
theorem emb_succ (X : Type u) {i j : ℕ} (h : i ≤ j) :
    emb X i (j + 1) (Nat.le_succ_of_le h) = (stepEmb X j).comp (emb X i j h) := by
  simp [emb, Nat.leRecOn_succ h]

/-- One-step `emb X n (n + 1)` coincides with `stepEmb X n`. -/
@[simp, grind =]
theorem emb_step (X : Type u) (n : ℕ) :
    emb X n (n + 1) (Nat.le_succ n) = stepEmb X n := by
  rw [emb_succ X le_rfl, emb_self, AddMonoidHom.comp_id]

/-- Functoriality `(emb X j k hjk).comp (emb X i j hij) = emb X i k (hij.trans hjk)`. -/
theorem emb_comp_emb (X : Type u) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (emb X j k hjk).comp (emb X i j hij) = emb X i k (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih => rw [emb_succ X hjk, emb_succ X (hij.trans hjk), AddMonoidHom.comp_assoc, ih]

/-- The groups `levelB X` and transition maps `emb X` form a `DirectedSystem`. -/
instance instDirectedSystemLevelB (X : Type u) :
    DirectedSystem (levelB X) (fun i j h ↦ emb X i j h) where
  map_self i x := by simp
  map_map {_ _ _} hij hjk x := DFunLike.congr_fun (emb_comp_emb X hij hjk) x

/-- Every transition homomorphism `emb X i j h` is injective. -/
theorem emb_injective (X : Type u) {i j : ℕ} (h : i ≤ j) :
    Function.Injective (emb X i j h) := by
  induction j, h using Nat.le_induction with
  | base => simpa using Function.injective_id
  | succ j hij ih =>
    rw [emb_succ X hij]
    exact (stepEmb_injective X j).comp ih

end FreeNearring

/-- The free right nearring $F(X) = \varinjlim_n B_n$ over a generating type `X`, constructed as
the direct limit of Meldrum's inductive tower `FreeNearring.levelB X` (§2.2, line 174). -/
def FreeNearring (X : Type u) : Type u :=
  DirectLimit (FreeNearring.levelB X) (fun i j h ↦ FreeNearring.emb X i j h)

namespace FreeNearring

/-- Additive group structure on `FreeNearring X` induced by the direct limit of `levelB X`. -/
noncomputable instance instAddGroup (X : Type u) : AddGroup (FreeNearring X) :=
  inferInstanceAs <| AddGroup (DirectLimit (levelB X) (fun i j h ↦ emb X i j h))

/-- Canonical additive group embedding $B_n \hookrightarrow F(X)$ of stage `n` into the direct
limit `FreeNearring X`. -/
noncomputable def ofLevel (X : Type u) (n : ℕ) : levelB X n →+ FreeNearring X where
  toFun x := (⟦⟨n, x⟩⟧ : DirectLimit (levelB X) (fun i j h ↦ emb X i j h))
  map_zero' := (DirectLimit.zero_def (f := fun i j h ↦ emb X i j h) n).symm
  map_add' x y := (DirectLimit.add_def (f := fun i j h ↦ emb X i j h) n x y).symm

/-- Explicit definition of `FreeNearring.ofLevel` on underlying elements. -/
theorem ofLevel_def (X : Type u) (n : ℕ) (x : levelB X n) :
    ofLevel X n x = (⟦⟨n, x⟩⟧ : DirectLimit (levelB X) (fun i j h ↦ emb X i j h)) := rfl

/-- `ofLevel X n` is injective for every `n : ℕ`. -/
theorem ofLevel_injective (X : Type u) (n : ℕ) : Function.Injective (ofLevel X n) :=
  DirectLimit.mk_injective (fun i j h ↦ emb X i j h) (fun _ _ hij ↦ emb_injective X hij) n

/-- Compatibility of `ofLevel` with `emb`: `ofLevel X j (emb X i j h x) = ofLevel X i x`. -/
@[simp, grind =]
theorem ofLevel_emb (X : Type u) {i j : ℕ} (h : i ≤ j) (x : levelB X i) :
    ofLevel X j (emb X i j h x) = ofLevel X i x :=
  DirectLimit.mk_apply i j x h

/-- Compatibility of `ofLevel` with `stepEmb`:
`ofLevel X (n + 1) (stepEmb X n x) = ofLevel X n x`. -/
@[grind =]
theorem ofLevel_stepEmb (X : Type u) (n : ℕ) (x : levelB X n) :
    ofLevel X (n + 1) (stepEmb X n x) = ofLevel X n x := by
  rw [← emb_step, ofLevel_emb]

/-- Every element of `FreeNearring X` belongs to `Set.range (ofLevel X n)` for some `n : ℕ`. -/
theorem exists_mem_range_ofLevel {X : Type u} (b : FreeNearring X) :
    ∃ n : ℕ, b ∈ Set.range (ofLevel X n) := by
  obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk (fun i j h ↦ emb X i j h) b
  exact ⟨n, x, rfl⟩

/-- Lift a `stepEmb`-compatible family of additive homomorphisms `g : ∀ n, levelB X n →+ M` to
`FreeNearring X →+ M`. -/
noncomputable def liftAddHom {X : Type u} {M : Type v} [AddGroup M]
    (g : ∀ n : ℕ, levelB X n →+ M)
    (hstep : ∀ (n : ℕ) (x : levelB X n), g (n + 1) (stepEmb X n x) = g n x) :
    FreeNearring X →+ M := by
  have hcompat : ∀ i j (h : i ≤ j) x, g i x = g j (emb X i j h x) := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j hij ih => rw [emb_succ X hij, AddMonoidHom.comp_apply, hstep, ih]
  exact
    { toFun := DirectLimit.lift (fun i j h ↦ emb X i j h) (fun i ↦ g i) hcompat
      map_zero' := DirectLimit.lift_zero (f := fun i j h ↦ emb X i j h) g hcompat
      map_add' := DirectLimit.lift_add (f := fun i j h ↦ emb X i j h) g hcompat }

/-- Evaluating `liftAddHom g hstep` on `ofLevel X n x` returns `g n x`. -/
@[simp, grind =]
theorem liftAddHom_ofLevel {X : Type u} {M : Type v} [AddGroup M]
    (g : ∀ n : ℕ, levelB X n →+ M)
    (hstep : ∀ (n : ℕ) (x : levelB X n), g (n + 1) (stepEmb X n x) = g n x)
    (n : ℕ) (x : levelB X n) :
    liftAddHom g hstep (ofLevel X n x) = g n x := rfl

/-- Canonical embedding $R \hookrightarrow F(X)$ of `FreeSemigroupLeftZero X` into stage $0$ of
`FreeNearring X`. -/
noncomputable def ofR {X : Type u} (r : FreeSemigroupLeftZero X) : FreeNearring X :=
  ofLevel X 0 (rToLevelB0 r)

/-- Explicit formula for `FreeNearring.ofR`. -/
theorem ofR_def {X : Type u} (r : FreeSemigroupLeftZero X) :
    ofR r = ofLevel X 0 (rToLevelB0 r) := rfl

/-- `ofR` preserves `0`. -/
@[simp, grind =]
theorem ofR_zero {X : Type u} : ofR (0 : FreeSemigroupLeftZero X) = 0 := by
  rw [ofR_def, rToLevelB0_zero, map_zero]

/-- `ofR` is injective. -/
theorem ofR_injective {X : Type u} : Function.Injective (ofR (X := X)) :=
  (ofLevel_injective X 0).comp rToLevelB0_injective

/-- Canonical injection $D_n \hookrightarrow F(X)$ sending a formal product $d \in D_n$ into stage
$n + 1$ of `FreeNearring X`. -/
noncomputable def ofD (X : Type u) (n : ℕ) (d : levelD X n) : FreeNearring X :=
  ofLevel X (n + 1) (dToLevelB X n d)

/-- Explicit formula for `FreeNearring.ofD`. -/
theorem ofD_def (X : Type u) (n : ℕ) (d : levelD X n) :
    ofD X n d = ofLevel X (n + 1) (dToLevelB X n d) := rfl

/-- `ofD X n` is injective for every `n : ℕ`. -/
theorem ofD_injective (X : Type u) (n : ℕ) : Function.Injective (ofD X n) :=
  (ofLevel_injective X (n + 1)).comp (dToLevelB_injective X n)

/-- Finite-stage additive generation: every element of `ofLevel X n` lies in the additive subgroup
generated by `Set.range ofR` and $\bigcup_{m < n} \mathrm{range}(\mathrm{ofD}_m)$ (§2.2, lines
184–192 & §2.7 Step 2(c), lines 448–452). -/
theorem ofLevel_mem_closure_lt {X : Type u} (n : ℕ) (x : levelB X n) :
    ofLevel X n x ∈
      AddSubgroup.closure (Set.range (ofR (X := X)) ∪ ⋃ m < n, Set.range (ofD X m)) := by
  induction n with
  | zero =>
    let H := AddSubgroup.closure (Set.range (ofR (X := X)) ∪ ⋃ m < 0, Set.range (ofD X m))
    change ofLevel X 0 x ∈ H
    induction (x : FreeAddGroup (NonzeroR X)) using FreeAddGroup.induction_on with
    | zero => exact (map_zero (ofLevel X 0)).symm ▸ H.zero_mem
    | of r =>
      have heq : ofLevel X 0 (FreeAddGroup.of r) = ofR r.1 := by rw [ofR_def, rToLevelB0_coe]
      exact heq ▸ AddSubgroup.subset_closure (Or.inl ⟨r.1, rfl⟩)
    | neg_of _ ih => exact (map_neg (ofLevel X 0) _).symm ▸ H.neg_mem ih
    | add _ _ ihx ihy => exact (map_add (ofLevel X 0) _ _).symm ▸ H.add_mem ihx ihy
  | succ n ih =>
    let H := AddSubgroup.closure (Set.range (ofR (X := X)) ∪ ⋃ m < n + 1, Set.range (ofD X m))
    change ofLevel X (n + 1) x ∈ H
    have hmono : AddSubgroup.closure
        (Set.range (ofR (X := X)) ∪ ⋃ m < n, Set.range (ofD X m)) ≤ H :=
      AddSubgroup.closure_mono <| Set.union_subset_union_right _ <|
        Set.iUnion₂_subset fun m hm _ hz ↦ Set.mem_iUnion₂.mpr ⟨m, Nat.lt_succ_of_lt hm, hz⟩
    induction (x : AddMonoid.Coprod (levelB X n) (FreeAddGroup (levelD X n))) using
        AddMonoid.Coprod.induction_on with
    | inl b =>
      change ofLevel X (n + 1) (stepEmb X n b) ∈ H
      rw [ofLevel_stepEmb]
      exact hmono (ih b)
    | inr z =>
      induction z using FreeAddGroup.induction_on with
      | zero => simp
      | of d =>
        exact AddSubgroup.subset_closure
          (Or.inr <| Set.mem_iUnion₂.mpr ⟨n, Nat.lt_succ_self n, ⟨d, rfl⟩⟩)
      | neg_of _ ihd => rw [map_neg, map_neg]; exact H.neg_mem ihd
      | add _ _ ih₁ ih₂ => rw [map_add, map_add]; exact H.add_mem ih₁ ih₂
    | add _ _ ih₁ ih₂ => rw [map_add]; exact H.add_mem ih₁ ih₂

/-- The union $R \cup \bigcup_{n=0}^\infty D_n$ generates `FreeNearring X` as an additive group
(§2.2, lines 184–192). -/
theorem addSubgroup_closure_generators_eq_top {X : Type u} :
    AddSubgroup.closure (Set.range (ofR (X := X)) ∪ ⋃ n : ℕ, Set.range (ofD X n)) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro b
  obtain ⟨n, x, rfl⟩ := exists_mem_range_ofLevel b
  refine AddSubgroup.closure_mono (Set.union_subset_union_right _ ?_) (ofLevel_mem_closure_lt n x)
  exact Set.iUnion₂_subset fun m _ ↦ Set.subset_iUnion (fun k ↦ Set.range (ofD X k)) m

/-! ### 3. Explicit Multiplication, Right Distributivity, and Associativity (§2.4–2.7) -/

/-- Minimum stage $n \ge 0$ at which an element $b \in F(X)$ appears in $B_n$. -/
noncomputable def minLevel {X : Type u} (b : FreeNearring X) : ℕ :=
  @Nat.find (fun n ↦ b ∈ Set.range (ofLevel X n)) (Classical.decPred _)
    (exists_mem_range_ofLevel b)

private theorem minLevel_spec {X : Type u} (b : FreeNearring X) :
    b ∈ Set.range (ofLevel X (minLevel b)) :=
  @Nat.find_spec (fun n ↦ b ∈ Set.range (ofLevel X n)) (Classical.decPred _)
    (exists_mem_range_ofLevel b)

private theorem minLevel_le {X : Type u} {b : FreeNearring X} {n : ℕ}
    (h : b ∈ Set.range (ofLevel X n)) : minLevel b ≤ n :=
  @Nat.find_min' (fun k ↦ b ∈ Set.range (ofLevel X k)) (Classical.decPred _)
    (exists_mem_range_ofLevel b) n h

private theorem minLevel_ofLevel_zero {X : Type u} (x : levelB X 0) :
    minLevel (ofLevel X 0 x) = 0 :=
  Nat.eq_zero_of_le_zero (minLevel_le ⟨x, rfl⟩)

private theorem minLevel_ofLevel_succ_of_notMem {X : Type u} {n : ℕ} {x : levelB X (n + 1)}
    (hx : x ∉ Set.range (stepEmb X n)) :
    minLevel (ofLevel X (n + 1) x) = n + 1 := by
  apply le_antisymm (minLevel_le ⟨x, rfl⟩)
  by_contra hlt
  have hle : minLevel (ofLevel X (n + 1) x) ≤ n := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  rcases minLevel_spec (ofLevel X (n + 1) x) with ⟨y, hy⟩
  have hstep : ofLevel X (n + 1) (stepEmb X n (emb X _ n hle y)) = ofLevel X (n + 1) x := by
    rw [ofLevel_stepEmb, ofLevel_emb, hy]
  exact hx ⟨emb X _ n hle y, ofLevel_injective X (n + 1) hstep⟩

/-- Canonical trichotomy classification of elements of `FreeNearring X` (§2.4, lines 255–259):
every element belongs uniquely to $R$, $C_n$ ($n \ge 0$), or $D_n = R_w \times C_n$ ($n \ge 0$). -/
inductive ElemClass (X : Type u) : Type u
  /-- An element $r \in R$. -/
  | inR (r : FreeSemigroupLeftZero X) : ElemClass X
  /-- An element $c \in C_n = B_n \setminus A_n$ at stage $n \ge 0$. -/
  | inC (n : ℕ) (c : levelC X n) : ElemClass X
  /-- A formal product $(w, c) \in D_n = R_w \times C_n$ at stage $n \ge 0$. -/
  | inD (n : ℕ) (w : FreeSemigroup X) (c : levelC X n) : ElemClass X

/-- Evaluation of a canonical class representative in `FreeNearring X`. -/
noncomputable def ElemClass.eval {X : Type u} : ElemClass X → FreeNearring X
  | .inR r => ofR r
  | .inC n c => ofLevel X n c.1
  | .inD n w c => ofD X n (w, c)

private theorem minLevel_eval {X : Type u} : ∀ e : ElemClass X,
    minLevel (ElemClass.eval e) =
      match e with
      | .inR _ => 0
      | .inC n _ => n
      | .inD n _ _ => n + 1
  | .inR r => minLevel_ofLevel_zero (rToLevelB0 r)
  | .inC 0 c => minLevel_ofLevel_zero c.1
  | .inC (n + 1) c =>
    minLevel_ofLevel_succ_of_notMem fun h ↦
      (c.2 : c.1 ∉ Set.range (stepEmb X n) ∪ Set.range (dToLevelB X n)) (Or.inl h)
  | .inD n w c =>
    minLevel_ofLevel_succ_of_notMem <|
      Set.disjoint_right.mp (disjoint_range_stepEmb_range_dToLevelB X n) ⟨(w, c), rfl⟩

/-- `ElemClass.eval` is bijective: every element of `FreeNearring X` falls into a unique case of
$R \sqcup \bigsqcup_{n \ge 0} C_n \sqcup \bigsqcup_{n \ge 0} D_n$ (§2.4, lines 255–259). -/
theorem ElemClass.eval_bijective (X : Type u) :
    Function.Bijective (ElemClass.eval (X := X)) := by
  constructor
  · intro e₁ e₂ h
    have hm : minLevel (ElemClass.eval e₁) = minLevel (ElemClass.eval e₂) := congrArg minLevel h
    cases e₁ with
    | inR r₁ =>
      cases e₂ with
      | inR r₂ => exact congrArg ElemClass.inR (ofR_injective h)
      | inC n₂ c₂ =>
        simp only [minLevel_eval] at hm
        subst hm
        exact absurd ⟨r₁, ofLevel_injective X 0 h⟩ c₂.2
      | inD n₂ _ _ => simp only [minLevel_eval] at hm; omega
    | inC n₁ c₁ =>
      cases e₂ with
      | inR r₂ =>
        simp only [minLevel_eval] at hm
        subst hm
        exact absurd ⟨r₂, (ofLevel_injective X 0 h).symm⟩ c₁.2
      | inC n₂ c₂ =>
        simp only [minLevel_eval] at hm
        subst hm
        exact congrArg (ElemClass.inC n₁) (Subtype.ext (ofLevel_injective X n₁ h))
      | inD n₂ w₂ c₂ =>
        simp only [minLevel_eval] at hm
        subst hm
        have hx : c₁.1 = dToLevelB X n₂ (w₂, c₂) := ofLevel_injective X (n₂ + 1) h
        exact absurd (Or.inr ⟨(w₂, c₂), hx.symm⟩)
          (c₁.2 : c₁.1 ∉ Set.range (stepEmb X n₂) ∪ Set.range (dToLevelB X n₂))
    | inD n₁ w₁ c₁ =>
      cases e₂ with
      | inR _ => simp only [minLevel_eval] at hm; omega
      | inC n₂ c₂ =>
        simp only [minLevel_eval] at hm
        subst hm
        have hx : dToLevelB X n₁ (w₁, c₁) = c₂.1 := ofLevel_injective X (n₁ + 1) h
        exact absurd (Or.inr ⟨(w₁, c₁), hx⟩)
          (c₂.2 : c₂.1 ∉ Set.range (stepEmb X n₁) ∪ Set.range (dToLevelB X n₁))
      | inD n₂ w₂ c₂ =>
        simp only [minLevel_eval] at hm
        have hn : n₁ = n₂ := by omega
        subst hn
        rcases Prod.mk.inj (ofD_injective X n₁ h) with ⟨rfl, rfl⟩
        rfl
  · intro b
    rcases hk : minLevel b with _ | n
    · rcases (hk ▸ minLevel_spec b : b ∈ Set.range (ofLevel X 0)) with ⟨x, rfl⟩
      by_cases hx : x ∈ levelA X 0
      · rcases (hx : x ∈ Set.range rToLevelB0) with ⟨r, rfl⟩
        exact ⟨.inR r, rfl⟩
      · exact ⟨.inC 0 ⟨x, hx⟩, rfl⟩
    · rcases (hk ▸ minLevel_spec b : b ∈ Set.range (ofLevel X (n + 1))) with ⟨x, rfl⟩
      have hnot : x ∉ Set.range (stepEmb X n) := by
        rintro ⟨y, rfl⟩
        have hle : minLevel (ofLevel X (n + 1) (stepEmb X n y)) ≤ n := by
          rw [ofLevel_stepEmb]; exact minLevel_le ⟨y, rfl⟩
        omega
      have hdiff : x ∈ levelC X (n + 1) ∪ Set.range (dToLevelB X n) := by
        rw [← diff_range_stepEmb_eq_levelC_union_range_dToLevelB]; exact ⟨trivial, hnot⟩
      rcases hdiff with hc | ⟨⟨w, c⟩, rfl⟩
      · exact ⟨.inC (n + 1) ⟨x, hc⟩, rfl⟩
      · exact ⟨.inD n w c, rfl⟩

/-- Canonical bijection classifying every `b : FreeNearring X` into `ElemClass X`. -/
noncomputable def elemClassEquiv (X : Type u) : FreeNearring X ≃ ElemClass X :=
  (Equiv.ofBijective ElemClass.eval (ElemClass.eval_bijective X)).symm

/-- Inverse evaluation of `elemClassEquiv`: `(elemClassEquiv X).symm e = ElemClass.eval e`. -/
@[simp, grind =]
theorem elemClassEquiv_symm_apply {X : Type u} (e : ElemClass X) :
    (elemClassEquiv X).symm e = ElemClass.eval e := rfl

/-- `elemClassEquiv X` maps `ofR r` to `.inR r`. -/
@[simp, grind =]
theorem elemClassEquiv_ofR {X : Type u} (r : FreeSemigroupLeftZero X) :
    elemClassEquiv X (ofR r) = .inR r :=
  ((elemClassEquiv X).eq_symm_apply).mp rfl

/-- `elemClassEquiv X` maps `ofLevel X n c.1` (`c : levelC X n`) to `.inC n c`. -/
@[simp, grind =]
theorem elemClassEquiv_ofLevel_levelC {X : Type u} (n : ℕ) (c : levelC X n) :
    elemClassEquiv X (ofLevel X n c.1) = .inC n c :=
  ((elemClassEquiv X).eq_symm_apply).mp rfl

/-- `elemClassEquiv X` maps `ofD X n (w, c)` to `.inD n w c`. -/
@[simp, grind =]
theorem elemClassEquiv_ofD {X : Type u} (n : ℕ) (w : FreeSemigroup X) (c : levelC X n) :
    elemClassEquiv X (ofD X n (w, c)) = .inD n w c :=
  ((elemClassEquiv X).eq_symm_apply).mp rfl

/-- Exhaustive three-way case split on any element of `FreeNearring X` (§2.4, lines 255–259). -/
@[elab_as_elim]
theorem elemClass_cases {X : Type u} {motive : FreeNearring X → Prop}
    (inR : ∀ r : FreeSemigroupLeftZero X, motive (ofR r))
    (inC : ∀ (n : ℕ) (c : levelC X n), motive (ofLevel X n c.1))
    (inD : ∀ (n : ℕ) (w : FreeSemigroup X) (c : levelC X n), motive (ofD X n (w, c)))
    (b : FreeNearring X) : motive b := by
  rw [← (elemClassEquiv X).symm_apply_apply b]
  rcases elemClassEquiv X b with r | ⟨n, c⟩ | ⟨n, w, c⟩
  · exact inR r
  · exact inC n c
  · exact inD n w c

/-- §2.4 Step 1 (`RF(X)`): left multiplication of `b : FreeNearring X` by
`a : FreeSemigroupLeftZero X`, sending `0 ↦ 0`, `wordZero u ↦ ofR (wordZero u)`, and dispatching
`word u` across $R$, $C_n$, and $D_n$. -/
noncomputable def mulR {X : Type u} (a : FreeSemigroupLeftZero X) (b : FreeNearring X) :
    FreeNearring X :=
  match a with
  | .zero => 0
  | .wordZero u => ofR (.wordZero u)
  | .word u =>
    match elemClassEquiv X b with
    | .inR r => ofR (.word u * r)
    | .inC n c => ofD X n (u, c)
    | .inD n r c => ofD X n (u * r, c)

/-- Explicit definition of `FreeNearring.mulR`. -/
theorem mulR_def {X : Type u} (a : FreeSemigroupLeftZero X) (b : FreeNearring X) :
    mulR a b =
      match a with
      | .zero => 0
      | .wordZero u => ofR (.wordZero u)
      | .word u =>
        match elemClassEquiv X b with
        | .inR r => ofR (.word u * r)
        | .inC n c => ofD X n (u, c)
        | .inD n r c => ofD X n (u * r, c) := rfl

/-- `mulR 0 b = 0` (§2.4 Step 1(a)). -/
@[simp, grind =]
theorem mulR_zero {X : Type u} (b : FreeNearring X) : mulR 0 b = 0 := rfl

/-- `mulR (.wordZero u) b = ofR (.wordZero u)` (left-zero action of $R_0$). -/
@[simp, grind =]
theorem mulR_wordZero {X : Type u} (u : FreeSemigroup X) (b : FreeNearring X) :
    mulR (.wordZero u) b = ofR (.wordZero u) := rfl

/-- `mulR r₁ (ofR r₂) = ofR (r₁ * r₂)` for all `r₁, r₂` (§2.4 Step 1(b)). -/
@[simp, grind =]
theorem mulR_ofR {X : Type u} (r₁ r₂ : FreeSemigroupLeftZero X) :
    mulR r₁ (ofR r₂) = ofR (r₁ * r₂) := by cases r₁ <;> simp [mulR]

/-- `mulR (.word u) (ofLevel X n c.1) = ofD X n (u, c)` for `c : levelC X n` (§2.4 Step 1(c)). -/
@[simp, grind =]
theorem mulR_word_ofLevel_levelC {X : Type u} (u : FreeSemigroup X) (n : ℕ) (c : levelC X n) :
    mulR (.word u) (ofLevel X n c.1) = ofD X n (u, c) := by simp [mulR]

/-- `mulR (.word u) (ofD X n (r, c)) = ofD X n (u * r, c)` (§2.4 Step 1(d)). -/
@[simp, grind =]
theorem mulR_word_ofD {X : Type u} (u : FreeSemigroup X) (n : ℕ) (r : FreeSemigroup X)
    (c : levelC X n) :
    mulR (.word u) (ofD X n (r, c)) = ofD X n (u * r, c) := by simp [mulR]

/-- §2.4 Steps 2–4: stage-$n$ right-multiplication additive homomorphism
`levelB X n →+ FreeNearring X` for fixed `b : FreeNearring X`. -/
noncomputable def mulRightB {X : Type u} : (n : ℕ) → FreeNearring X → levelB X n →+ FreeNearring X
  | 0, b => FreeAddGroup.lift fun r ↦ mulR r.1 b
  | n + 1, b =>
    AddMonoid.Coprod.lift (mulRightB n b)
      (FreeAddGroup.lift fun d ↦ mulR (.word d.1) (mulRightB n b d.2.1))

private theorem mulRightB_zero_rToLevelB0 {X : Type u} (b : FreeNearring X)
    (r : FreeSemigroupLeftZero X) :
    mulRightB 0 b (rToLevelB0 r) = mulR r b := by
  cases r with
  | zero => exact map_zero (mulRightB 0 b)
  | word w => exact FreeAddGroup.lift_apply_of
  | wordZero w => exact FreeAddGroup.lift_apply_of

/-- Right-multiplication additive group homomorphism `(· * b) : FreeNearring X →+ FreeNearring X`
obtained by lifting `mulRightB · b` across the direct limit (§2.4–2.5). -/
noncomputable def mulRight {X : Type u} (b : FreeNearring X) : FreeNearring X →+ FreeNearring X :=
  liftAddHom (fun n ↦ mulRightB n b) (fun _ _ ↦ rfl)

/-- Evaluating `mulRight b` on `ofLevel X n x` returns `mulRightB n b x`. -/
@[simp, grind =]
theorem mulRight_ofLevel {X : Type u} (b : FreeNearring X) (n : ℕ) (x : levelB X n) :
    mulRight b (ofLevel X n x) = mulRightB n b x := rfl

/-- Multiplication on `FreeNearring X` defined via `mulRight` (§2.4). -/
noncomputable instance instMul (X : Type u) : Mul (FreeNearring X) where
  mul a b := mulRight b a

/-- Definitional characterization of `a * b` in `FreeNearring X` as `mulRight b a`. -/
theorem mul_def {X : Type u} (a b : FreeNearring X) : a * b = mulRight b a := rfl

/-- Right distributivity `(a + b) * c = a * c + b * c` in `FreeNearring X` (§2.5, lines 327–355). -/
noncomputable instance instRightDistribClass (X : Type u) :
    RightDistribClass (FreeNearring X) where
  right_distrib a b c := map_add (mulRight c) a b

/-- Left multiplication by `0` vanishes in `FreeNearring X` (§2.6, line 360). -/
@[grind =]
theorem zero_mul {X : Type u} (b : FreeNearring X) : (0 : FreeNearring X) * b = 0 :=
  RightDistribClass.zero_mul b

/-- Negation extracts from the left factor in `FreeNearring X`: `(-a) * b = -(a * b)` (§2.6,
line 360). -/
@[grind =]
theorem neg_mul {X : Type u} (a b : FreeNearring X) : (-a) * b = -(a * b) :=
  RightDistribClass.neg_mul a b

/-- Multiplying `ofR r` on the right by `b : FreeNearring X` equals `mulR r b`. -/
theorem ofR_mul {X : Type u} (r : FreeSemigroupLeftZero X) (b : FreeNearring X) :
    ofR r * b = mulR r b :=
  mulRightB_zero_rToLevelB0 b r

/-- `ofR` preserves multiplication: `ofR r₁ * ofR r₂ = ofR (r₁ * r₂)` (§2.4 Step 1(b)). -/
@[simp, grind =]
theorem ofR_mul_ofR {X : Type u} (r₁ r₂ : FreeSemigroupLeftZero X) :
    ofR r₁ * ofR r₂ = ofR (r₁ * r₂) := by rw [ofR_mul, mulR_ofR]

/-- Step 1(c) equation: `ofR (.word u) * ofLevel X n c.1 = ofD X n (u, c)` for `c : levelC X n`. -/
@[simp, grind =]
theorem ofR_word_mul_ofLevel_levelC {X : Type u} (u : FreeSemigroup X) (n : ℕ)
    (c : levelC X n) :
    ofR (.word u) * ofLevel X n c.1 = ofD X n (u, c) := by
  rw [ofR_mul, mulR_word_ofLevel_levelC]

/-- Step 1(d) equation: `ofR (.word u) * ofD X n (r, c) = ofD X n (u * r, c)`. -/
@[simp, grind =]
theorem ofR_word_mul_ofD {X : Type u} (u : FreeSemigroup X) (n : ℕ) (r : FreeSemigroup X)
    (c : levelC X n) :
    ofR (.word u) * ofD X n (r, c) = ofD X n (u * r, c) := by
  rw [ofR_mul, mulR_word_ofD]

/-- Left-zero equation: `ofR (.wordZero u) * b = ofR (.wordZero u)` for all `b : FreeNearring X`. -/
@[simp, grind =]
theorem ofR_wordZero_mul {X : Type u} (u : FreeSemigroup X) (b : FreeNearring X) :
    ofR (.wordZero u) * b = ofR (.wordZero u) :=
  ofR_mul (.wordZero u) b

/-- Step 4(a) equation (line 308): `(w · c) * b = w * (c * b)` in `FreeNearring X`. -/
@[simp, grind =]
theorem ofD_mul {X : Type u} (n : ℕ) (w : FreeSemigroup X) (c : levelC X n)
    (b : FreeNearring X) :
    ofD X n (w, c) * b = ofR (.word w) * (ofLevel X n c.1 * b) := by
  rw [ofD_def, mul_def, mulRight_ofLevel, mulRightB, dToLevelB_def,
    AddMonoid.Coprod.lift_apply_inr, FreeAddGroup.lift_apply_of, ← ofR_mul]
  rfl

/-- Step 2 equation (lines 284–288): `-ofD X n (w, c) = (-ofR (.word w)) * ofLevel X n c.1`. -/
theorem neg_ofD_eq_neg_ofR_mul {X : Type u} (n : ℕ) (w : FreeSemigroup X) (c : levelC X n) :
    -ofD X n (w, c) = (-ofR (.word w)) * ofLevel X n c.1 := by
  rw [neg_mul, ofR_word_mul_ofLevel_levelC]

/-- §2.7 Step 1 (lines 373–405): every element `ofR r` ($r \in D_{-1} = R$) left-associates with
all `b, c : FreeNearring X`. -/
theorem ofR_mem_leftAssocAddSubgroup {X : Type u} (r : FreeSemigroupLeftZero X) :
    ofR r ∈ Nearring.leftAssocAddSubgroup (FreeNearring X) := by
  rw [Nearring.mem_leftAssocAddSubgroup_iff]
  have hword_ofR : ∀ (u : FreeSemigroup X) (r₂ : FreeSemigroupLeftZero X) (c : FreeNearring X),
      ofR (.word u) * (ofR r₂ * c) = (ofR (.word u) * ofR r₂) * c := by
    intro u r₂ c
    cases r₂ with
    | zero =>
      rw [FreeSemigroupLeftZero.zero_eq, ofR_zero, zero_mul, ← ofR_zero, ofR_mul_ofR,
        FreeSemigroupLeftZero.word_mul_zero, ofR_wordZero_mul]
    | wordZero v => simp
    | word v =>
      induction c using elemClass_cases with
      | inR r₃ => simp only [ofR_mul_ofR, mul_assoc]
      | inC t ct =>
        simp only [ofR_word_mul_ofLevel_levelC, ofR_word_mul_ofD, ofR_mul_ofR,
          FreeSemigroupLeftZero.word_mul_word]
      | inD t w ct =>
        simp only [ofR_word_mul_ofD, ofR_mul_ofR, FreeSemigroupLeftZero.word_mul_word, mul_assoc]
  intro b c
  cases r with
  | zero => simp [zero_mul]
  | wordZero u => simp
  | word u =>
    induction b using elemClass_cases with
    | inR r₂ => exact hword_ofR u r₂ c
    | inC k ck => rw [ofR_word_mul_ofLevel_levelC, ofD_mul]
    | inD k w ck =>
      rw [ofD_mul, ofR_word_mul_ofD, ofD_mul, hword_ofR u (.word w) (ofLevel X k ck.1 * c),
        ofR_mul_ofR, FreeSemigroupLeftZero.word_mul_word]

/-- §2.7 Step 2 (lines 409–453): by strong induction on `n : ℕ`, every formal product `ofD X n d`
left-associates with all `b, c : FreeNearring X`. -/
theorem ofD_mem_leftAssocAddSubgroup {X : Type u} (n : ℕ) (d : levelD X n) :
    ofD X n d ∈ Nearring.leftAssocAddSubgroup (FreeNearring X) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases d with ⟨w, u⟩
    have hu_mem : ofLevel X n u.1 ∈ Nearring.leftAssocAddSubgroup (FreeNearring X) := by
      refine AddSubgroup.closure_le _ |>.mpr ?_ (ofLevel_mem_closure_lt n u.1)
      rintro _ (⟨r, rfl⟩ | hU)
      · exact ofR_mem_leftAssocAddSubgroup r
      · rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, ⟨d', rfl⟩⟩
        exact ih m hm d'
    rw [Nearring.mem_leftAssocAddSubgroup_iff]
    intro b c
    have hu_assoc := Nearring.mem_leftAssocAddSubgroup_iff.mp hu_mem b c
    have hw_assoc :=
      Nearring.mem_leftAssocAddSubgroup_iff.mp (ofR_mem_leftAssocAddSubgroup (.word w))
        (ofLevel X n u.1 * b) c
    rw [ofD_mul, hu_assoc, hw_assoc, ← ofD_mul]

/-- Right nearring structure on `FreeNearring X`, deduced via Laxton–Lockheart's criterion
`Nearring.ofMulAssocOnAddGenerators` (§2.7–2.8, line 456). -/
noncomputable instance instNearring (X : Type u) : Nearring (FreeNearring X) :=
  Nearring.ofMulAssocOnAddGenerators addSubgroup_closure_generators_eq_top <| by
    rintro _ (⟨r, rfl⟩ | hU)
    · exact Nearring.mem_leftAssocAddSubgroup_iff.mp (ofR_mem_leftAssocAddSubgroup r)
    · rcases Set.mem_iUnion.mp hU with ⟨n, d, rfl⟩
      exact Nearring.mem_leftAssocAddSubgroup_iff.mp (ofD_mem_leftAssocAddSubgroup n d)

/-- Bundled morphism of semigroups with left zero $R \to F(X)$ given by `ofR`. -/
noncomputable def ofRHom (X : Type u) : FreeSemigroupLeftZero X →ₙ*₀ FreeNearring X where
  toFun := ofR
  map_zero' := ofR_zero
  map_mul' u v := (ofR_mul_ofR u v).symm

/-- Explicit formula for `FreeNearring.ofRHom`. -/
theorem ofRHom_def (X : Type u) : (ofRHom X : FreeSemigroupLeftZero X → FreeNearring X) = ofR :=
  rfl

/-- Evaluating `ofRHom X` at `r` returns `ofR r`. -/
@[simp, grind =]
theorem ofRHom_apply {X : Type u} (r : FreeSemigroupLeftZero X) : ofRHom X r = ofR r := rfl

/-! ### 4. Universal Property and Non-Existence of Identity (§2.8 and line 513) -/

/-- Canonical generator inclusion $\iota : X \to F(X)$ (§2.8, line 458). -/
noncomputable def of {X : Type u} (x : X) : FreeNearring X := ofR (.of x)

/-- Explicit formula for `FreeNearring.of`. -/
theorem of_def {X : Type u} (x : X) : of x = ofR (.of x) := rfl

/-- The generator inclusion `of : X → FreeNearring X` is injective. -/
theorem of_injective {X : Type u} : Function.Injective (of : X → FreeNearring X) :=
  ofR_injective.comp FreeSemigroupLeftZero.of_injective

/-- Whenever `X` is nonempty, `FreeNearring X` is nontrivial. -/
instance instNontrivial {X : Type u} [Nonempty X] : Nontrivial (FreeNearring X) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨⟨of x, 0, fun h ↦
    FreeSemigroupLeftZero.of_ne_zero x (ofR_injective (h.trans ofR_zero.symm))⟩⟩

/-- For every generator `x : X`, `(of x : FreeNearring X) * 0 ≠ 0`. -/
theorem of_mul_zero_ne_zero {X : Type u} (x : X) : (of x : FreeNearring X) * 0 ≠ 0 := by
  rw [of_def, ← ofR_zero, ofR_mul_ofR]
  intro h
  exact FreeSemigroupLeftZero.of_mul_zero_ne_zero x (ofR_injective h)

/-- Whenever `X` is nonempty, `FreeNearring X` is not zero-symmetric. -/
theorem not_isZeroSymmetric {X : Type u} [Nonempty X] :
    ¬ Nearring.IsZeroSymmetric (FreeNearring X) := by
  intro _
  let ⟨x⟩ := ‹Nonempty X›
  exact of_mul_zero_ne_zero x (Nearring.mul_zero_of_isZeroSymmetric (of x))

/-- §2.8 Steps 1–2 (lines 463–498): stage-$n$ additive homomorphism `levelB X n →+ N` extending
`g : X → N` into any right nearring `N`. -/
noncomputable def liftLevelB {X : Type u} {N : Type v} [Nearring N] (g : X → N) :
    (n : ℕ) → levelB X n →+ N
  | 0 => FreeAddGroup.lift fun r ↦ FreeSemigroupLeftZero.lift g r.1
  | n + 1 =>
    AddMonoid.Coprod.lift (liftLevelB g n)
      (FreeAddGroup.lift fun d ↦ FreeSemigroup.lift g d.1 * liftLevelB g n d.2.1)

/-- Direct-limit additive homomorphism `FreeNearring X →+ N` induced by `liftLevelB g`. -/
noncomputable def liftAdd {X : Type u} {N : Type v} [Nearring N] (g : X → N) :
    FreeNearring X →+ N :=
  liftAddHom (liftLevelB g) (fun _ _ ↦ rfl)

@[simp]
private theorem liftAdd_ofR {X : Type u} {N : Type v} [Nearring N] (g : X → N)
    (r : FreeSemigroupLeftZero X) :
    liftAdd g (ofR r) = FreeSemigroupLeftZero.lift g r := by
  change liftLevelB g 0 (rToLevelB0 r) = FreeSemigroupLeftZero.lift g r
  cases r with
  | zero => exact map_zero (liftLevelB g 0)
  | word w => exact FreeAddGroup.lift_apply_of
  | wordZero w => exact FreeAddGroup.lift_apply_of

@[simp]
private theorem liftAdd_ofD {X : Type u} {N : Type v} [Nearring N] (g : X → N)
    (n : ℕ) (w : FreeSemigroup X) (c : levelC X n) :
    liftAdd g (ofD X n (w, c)) = FreeSemigroup.lift g w * liftAdd g (ofLevel X n c.1) := by
  change liftLevelB g (n + 1) (dToLevelB X n (w, c)) =
    FreeSemigroup.lift g w * liftLevelB g n c.1
  rw [dToLevelB_def, liftLevelB, AddMonoid.Coprod.lift_apply_inr, FreeAddGroup.lift_apply_of]

private noncomputable def mulPreservingSubgroup {X : Type u} {N : Type v} [Nearring N]
    (g : X → N) : AddSubgroup (FreeNearring X) where
  carrier := {a : FreeNearring X | ∀ b : FreeNearring X,
    liftAdd g (a * b) = liftAdd g a * liftAdd g b}
  zero_mem' b := by simp
  add_mem' {a₁ a₂} h₁ h₂ b := by
    change liftAdd g ((a₁ + a₂) * b) = liftAdd g (a₁ + a₂) * liftAdd g b
    rw [Nearring.add_mul, map_add, map_add, h₁ b, h₂ b, Nearring.add_mul]
  neg_mem' {a} ha b := by
    rw [Nearring.neg_mul, map_neg, map_neg, ha b, Nearring.neg_mul]

private theorem ofR_mem_mulPreservingSubgroup {X : Type u} {N : Type v} [Nearring N]
    (g : X → N) (r : FreeSemigroupLeftZero X) :
    ofR r ∈ mulPreservingSubgroup g := by
  intro b
  cases r with
  | zero => simp
  | wordZero u => simp
  | word u =>
    induction b using elemClass_cases with
    | inR r₂ => rw [ofR_mul_ofR, liftAdd_ofR, liftAdd_ofR, liftAdd_ofR, map_mul]
    | inC k ck =>
      rw [ofR_word_mul_ofLevel_levelC, liftAdd_ofD, liftAdd_ofR, FreeSemigroupLeftZero.lift_word]
    | inD k w ck =>
      rw [ofR_word_mul_ofD, liftAdd_ofD, liftAdd_ofD, liftAdd_ofR,
        FreeSemigroupLeftZero.lift_word, map_mul, mul_assoc]

private theorem ofD_mem_mulPreservingSubgroup {X : Type u} {N : Type v} [Nearring N]
    (g : X → N) (n : ℕ) (d : levelD X n) :
    ofD X n d ∈ mulPreservingSubgroup g := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases d with ⟨w, c⟩
    have hc_mem : ofLevel X n c.1 ∈ mulPreservingSubgroup g := by
      refine AddSubgroup.closure_le _ |>.mpr ?_ (ofLevel_mem_closure_lt n c.1)
      rintro _ (⟨r, rfl⟩ | hU)
      · exact ofR_mem_mulPreservingSubgroup g r
      · rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, ⟨d', rfl⟩⟩
        exact ih m hm d'
    intro b
    have hw_mem := ofR_mem_mulPreservingSubgroup g (.word w) (ofLevel X n c.1 * b)
    rw [ofD_mul, hw_mem, hc_mem b, ← mul_assoc, liftAdd_ofD, liftAdd_ofR,
      FreeSemigroupLeftZero.lift_word]

/-- Universal nearring homomorphism `FreeNearring X →ₙᵣ N` extending any function `g : X → N`
into a right nearring `N` (§2.8, lines 459–509). -/
noncomputable def lift {X : Type u} {N : Type v} [Nearring N] (g : X → N) :
    FreeNearring X →ₙᵣ N where
  toAddMonoidHom := liftAdd g
  map_mul' a b := by
    have htop : (⊤ : AddSubgroup (FreeNearring X)) ≤ mulPreservingSubgroup g :=
      addSubgroup_closure_generators_eq_top ▸ (AddSubgroup.closure_le _).mpr <| by
        rintro _ (⟨r, rfl⟩ | hU)
        · exact ofR_mem_mulPreservingSubgroup g r
        · rcases Set.mem_iUnion.mp hU with ⟨n, d, rfl⟩
          exact ofD_mem_mulPreservingSubgroup g n d
    exact htop (AddSubgroup.mem_top a) b

/-- Explicit underlying additive homomorphism of `FreeNearring.lift`. -/
theorem lift_def {X : Type u} {N : Type v} [Nearring N] (g : X → N) :
    (lift g : FreeNearring X → N) = liftAdd g := rfl

/-- Evaluating `FreeNearring.lift g` on `ofR r` agrees with `FreeSemigroupLeftZero.lift g r`. -/
@[simp, grind =]
theorem lift_ofR {X : Type u} {N : Type v} [Nearring N] (g : X → N)
    (r : FreeSemigroupLeftZero X) :
    lift g (ofR r) = FreeSemigroupLeftZero.lift g r :=
  liftAdd_ofR g r

/-- Evaluating `FreeNearring.lift g` on `of x` recovers `g x` (§2.8, line 461). -/
@[simp, grind =]
theorem lift_of {X : Type u} {N : Type v} [Nearring N] (g : X → N) (x : X) :
    lift g (of x) = g x := by
  rw [of_def, lift_ofR, FreeSemigroupLeftZero.lift_of]

/-- Two nearring homomorphisms out of `FreeNearring X` are equal if they agree on all generators
`of x` (`x : X`) (§2.8 Step 3, lines 506–508). -/
@[ext 1100]
theorem hom_ext {X : Type u} {N : Type v} [Nearring N] {f₁ f₂ : FreeNearring X →ₙᵣ N}
    (h : ∀ x : X, f₁ (of x) = f₂ (of x)) : f₁ = f₂ := by
  let E : AddSubgroup (FreeNearring X) :=
    AddMonoidHom.eqLocus f₁.toAddMonoidHom f₂.toAddMonoidHom
  have hofR : ∀ r : FreeSemigroupLeftZero X, ofR r ∈ E := by
    let φ₁ : FreeSemigroupLeftZero X →ₙ*₀ N :=
      { toFun := fun r ↦ f₁ (ofR r)
        map_zero' := by rw [ofR_zero, map_zero]
        map_mul' := fun u v ↦ by rw [← ofR_mul_ofR, map_mul] }
    let φ₂ : FreeSemigroupLeftZero X →ₙ*₀ N :=
      { toFun := fun r ↦ f₂ (ofR r)
        map_zero' := by rw [ofR_zero, map_zero]
        map_mul' := fun u v ↦ by rw [← ofR_mul_ofR, map_mul] }
    have hφ : φ₁ = φ₂ := FreeSemigroupLeftZero.hom_ext h
    exact fun r ↦ DFunLike.congr_fun hφ r
  have hofD : ∀ (n : ℕ) (d : levelD X n), ofD X n d ∈ E := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨w, c⟩
      have hc : ofLevel X n c.1 ∈ E := by
        refine AddSubgroup.closure_le _ |>.mpr ?_ (ofLevel_mem_closure_lt n c.1)
        rintro _ (⟨r, rfl⟩ | hU)
        · exact hofR r
        · rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, ⟨d', rfl⟩⟩
          exact ih m hm d'
      change f₁ (ofD X n (w, c)) = f₂ (ofD X n (w, c))
      rw [← ofR_word_mul_ofLevel_levelC, map_mul, map_mul]
      exact congrArg₂ (· * ·) (hofR (.word w)) hc
  have htop : (⊤ : AddSubgroup (FreeNearring X)) ≤ E :=
    addSubgroup_closure_generators_eq_top ▸ (AddSubgroup.closure_le _).mpr <| by
      rintro _ (⟨r, rfl⟩ | hU)
      · exact hofR r
      · rcases Set.mem_iUnion.mp hU with ⟨n, d, rfl⟩
        exact hofD n d
  exact NearringHom.ext fun a ↦ htop (AddSubgroup.mem_top a)

/-- Uniqueness of the universal extension: any `f : FreeNearring X →ₙᵣ N` satisfying
`∀ x, f (of x) = g x` equals `lift g`. -/
theorem lift_unique {X : Type u} {N : Type v} [Nearring N] {g : X → N}
    {f : FreeNearring X →ₙᵣ N} (hf : ∀ x : X, f (of x) = g x) : f = lift g :=
  hom_ext fun x ↦ (hf x).trans (lift_of g x).symm

/-- Universal property of `FreeNearring X` as a bijection `(FreeNearring X →ₙᵣ N) ≃ (X → N)`. -/
noncomputable def liftEquiv {X : Type u} {N : Type v} [Nearring N] :
    (FreeNearring X →ₙᵣ N) ≃ (X → N) where
  toFun f x := f (of x)
  invFun := lift
  left_inv _ := (lift_unique fun _ ↦ rfl).symm
  right_inv g := funext (lift_of g)

/-- Explicit definition of `FreeNearring.liftEquiv`. -/
theorem liftEquiv_def {X : Type u} {N : Type v} [Nearring N] :
    (liftEquiv : (FreeNearring X →ₙᵣ N) ≃ (X → N)) =
      { toFun := fun f x ↦ f (of x)
        invFun := lift
        left_inv := fun _ ↦ (lift_unique fun _ ↦ rfl).symm
        right_inv := fun g ↦ funext (lift_of g) } := rfl

/-- Applying `liftEquiv` restricts `f : FreeNearring X →ₙᵣ N` to `of : X → FreeNearring X`. -/
@[simp, grind =]
theorem liftEquiv_apply {X : Type u} {N : Type v} [Nearring N]
    (f : FreeNearring X →ₙᵣ N) (x : X) :
    liftEquiv f x = f (of x) := rfl

/-- Applying `liftEquiv.symm` lifts `g : X → N` via `FreeNearring.lift g`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply {X : Type u} {N : Type v} [Nearring N] (g : X → N) :
    liftEquiv.symm g = lift g := rfl

/-- Whenever `X` is nonempty, `FreeNearring X` has no left multiplicative identity element
(line 513). -/
theorem not_exists_left_id {X : Type u} [Nonempty X] :
    ¬ ∃ e : FreeNearring X, ∀ a : FreeNearring X, e * a = a := by
  rintro ⟨e, he⟩
  let ⟨x₀⟩ := ‹Nonempty X›
  let twoEven : Nearring.evenIntSubnearring := ⟨2, ⟨1, by omega⟩⟩
  let f : FreeNearring X →ₙᵣ Nearring.evenIntSubnearring := lift fun _ ↦ twoEven
  refine Nearring.not_exists_mul_one_evenIntSubnearring ⟨f e, ?_⟩
  rintro ⟨_, k, rfl⟩
  have hsurj : f (k • of x₀) = ⟨2 * k, ⟨k, rfl⟩⟩ := by
    rw [map_zsmul, lift_of]
    apply Subtype.ext
    change k • (2 : ℤ) = 2 * k
    rw [Int.zsmul_eq_mul]
    omega
  rw [← hsurj, ← map_mul, he]

/-- Whenever `X` is nonempty, `FreeNearring X` admits no two-sided multiplicative identity element
(line 513). -/
theorem not_exists_mul_identity {X : Type u} [Nonempty X] :
    ¬ ∃ e : FreeNearring X, ∀ a : FreeNearring X, e * a = a ∧ a * e = a :=
  fun ⟨e, he⟩ ↦ not_exists_left_id ⟨e, fun a ↦ (he a).1⟩

end FreeNearring

end Papers.arxiv_2608_08992
