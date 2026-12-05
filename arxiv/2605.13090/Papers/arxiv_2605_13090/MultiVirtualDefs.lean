module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Keshari, Taher I. Mayassi, Madeti
   Prabhakar, Mohamad N. Nasser, "Presentations and Representations of the Multi-Virtual Twin
   Group and Associated Subgroups", arXiv:2605.13090, https://arxiv.org/abs/2605.13090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TwinGroup.TwoLocal
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.GroupTheory.PresentedGroup
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Multi-Virtual Twin Groups, Pure Subgroups, Semidirect Splittings, and Schreier Transversals

This module formalizes the group-theoretic definitions and structural decompositions of Section 3 of
Keshari, Mayassi, Prabhakar, and Nasser (`arXiv:2605.13090`):

1. The presentation of the multi-virtual twin group $M_kVT_n$ (`MultiVirtualTwinGroup`) on real twin
   generators $s_i$ (`twinGen`) and virtual generators $\rho_i^\alpha$ (`virtualGen`) subject to the
   nine relation families (3.1)–(3.9), together with the four-strand example element
   $s_1 \rho_2^\alpha \rho_3^\beta s_1 \in M_2VT_4$ from Figure 4 (`exampleWordFig4`).
2. The canonical projections $\Phi_{n,k} : M_kVT_n \to^* S_n$ (`permHom`) and
   $\Psi_{n,k} : M_kVT_n \to^* S_n$ (`semiPermHom`), their normal kernels $M_kVPT_n$
   (`pureSubgroup`) and $M_kVHT_n$ (`semiPureSubgroup`), the Coxeter splitting
   $\theta : S_n \to^* M_kVT_n$ (`permSection`), and the semidirect product decompositions
   $M_kVT_n \simeq^* M_kVPT_n \rtimes S_n$ (`mulEquivPureSemidirect`) and
   $M_kVT_n \simeq^* M_kVHT_n \rtimes S_n$ (`mulEquivSemiPureSemidirect`).
3. The explicit Schreier coset transversal $\Lambda_n$ (`schreierFactor`, `schreierWord`,
   `schreierSet`) and its bijection onto $S_n$ under $\Phi_{n,k}$ and $\Psi_{n,k}$, identifying
   $\Lambda_n$ with the image of $\theta$.

## Main declarations

* `Papers.arxiv_2605_13090.MultiVirtualTwinGen`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinRel`,
  `Papers.arxiv_2605_13090.multiVirtualTwinRels`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup`: generators, defining relators (3.1)–(3.9), and
  presented group $M_kVT_n$.
* `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.twinGen`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.virtualGen`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.genFamily`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.lift`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.hom_ext`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.induction_on`: generators, universal property,
  extensionality, and induction principle.
* `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.permHom`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.semiPermHom`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.pureSubgroup`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.semiPureSubgroup`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.permSection`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.mulEquivPureSemidirect`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.mulEquivSemiPureSemidirect`: canonical
  projections, pure and semi-pure subgroups, Coxeter section, and semidirect decompositions.
* `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.schreierFactor`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.schreierWord`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.schreierSet`,
  `Papers.arxiv_2605_13090.MultiVirtualTwinGroup.schreierSet_eq_range_permSection`: explicit
  Schreier coset representatives $\Lambda_n$ and exact identification with $\theta(S_n)$.

## Source correspondence

* `main.tex` (`arXiv:2605.13090`, Section 3, lines 305–408 and
  596–605):
  - Presentation of $M_kVT_n$ ((3.1)–(3.9), lines 306–321) and Figure 4 example (lines 370–387).
  - Definitions of $\Phi_{n,k}$, $M_kVPT_n$, $\theta$, $M_kVT_n \cong M_kVPT_n \rtimes S_n$, and
    Schreier set $\Lambda_n$ (lines 389–396).
  - Definitions of $\Psi_{n,k}$, $M_kVHT_n$, and $M_kVT_n \cong M_kVHT_n \rtimes S_n$
    (lines 596–605).

## Formalization Notes

None in the definitions and semidirect decompositions formalized in this file.
-/

public section

namespace Papers.arxiv_2605_13090

open TauCeti

/-- Generators of the multi-virtual twin group $M_kVT_n$: real twin crossings `twin i` ($s_i$)
and virtual crossings `virtual α i` ($\rho_i^\alpha$) of type $\alpha \in \mathrm{Fin}\,k$. -/
inductive MultiVirtualTwinGen (k n : ℕ) : Type
  | twin (i : Fin (n - 1)) : MultiVirtualTwinGen k n
  | virtual (α : Fin k) (i : Fin (n - 1)) : MultiVirtualTwinGen k n
  deriving DecidableEq

/-- Defining relators (3.1)–(3.9) of the multi-virtual twin group $M_kVT_n$ in
`FreeGroup (MultiVirtualTwinGen k n)`. -/
inductive MultiVirtualTwinRel (k n : ℕ) : FreeGroup (MultiVirtualTwinGen k n) → Prop
  | twin_self (i : Fin (n - 1)) :
      MultiVirtualTwinRel k n (FreeGroup.of (.twin i) * FreeGroup.of (.twin i))
  | twin_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      MultiVirtualTwinRel k n
        (FreeGroup.of (.twin i) * FreeGroup.of (.twin j) *
          (FreeGroup.of (.twin j) * FreeGroup.of (.twin i))⁻¹)
  | virtual_self (α : Fin k) (i : Fin (n - 1)) :
      MultiVirtualTwinRel k n
        (FreeGroup.of (.virtual α i) * FreeGroup.of (.virtual α i))
  | virtual_comm (α β : Fin k) {i j : Fin (n - 1)}
      (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      MultiVirtualTwinRel k n
        (FreeGroup.of (.virtual α i) * FreeGroup.of (.virtual β j) *
          (FreeGroup.of (.virtual β j) * FreeGroup.of (.virtual α i))⁻¹)
  | virtual_twin_comm (α : Fin k) {i j : Fin (n - 1)}
      (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      MultiVirtualTwinRel k n
        (FreeGroup.of (.virtual α i) * FreeGroup.of (.twin j) *
          (FreeGroup.of (.twin j) * FreeGroup.of (.virtual α i))⁻¹)
  | virtual_braid (α : Fin k) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      MultiVirtualTwinRel k n
        (FreeGroup.of (.virtual α i) * FreeGroup.of (.virtual α j) *
          FreeGroup.of (.virtual α i) *
          (FreeGroup.of (.virtual α j) * FreeGroup.of (.virtual α i) *
            FreeGroup.of (.virtual α j))⁻¹)
  | virtual_mixed_right {α β : Fin k} (hαβ : (α : ℕ) < β) {i j : Fin (n - 1)}
      (hij : (i : ℕ) + 1 = j) :
      MultiVirtualTwinRel k n
        (FreeGroup.of (.virtual α i) * FreeGroup.of (.virtual β j) *
          FreeGroup.of (.virtual β i) *
          (FreeGroup.of (.virtual β j) * FreeGroup.of (.virtual β i) *
            FreeGroup.of (.virtual α j))⁻¹)
  | virtual_mixed_left {α β : Fin k} (hαβ : (α : ℕ) < β) {i j : Fin (n - 1)}
      (hij : (i : ℕ) + 1 = j) :
      MultiVirtualTwinRel k n
        (FreeGroup.of (.virtual α i) * FreeGroup.of (.virtual α j) *
          FreeGroup.of (.virtual β i) *
          (FreeGroup.of (.virtual β j) * FreeGroup.of (.virtual α i) *
            FreeGroup.of (.virtual α j))⁻¹)
  | virtual_twin_braid (α : Fin k) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      MultiVirtualTwinRel k n
        (FreeGroup.of (.virtual α i) * FreeGroup.of (.virtual α j) *
          FreeGroup.of (.twin i) *
          (FreeGroup.of (.twin j) * FreeGroup.of (.virtual α i) *
            FreeGroup.of (.virtual α j))⁻¹)

/-- The set of defining relators of the multi-virtual twin group $M_kVT_n$. -/
def multiVirtualTwinRels (k n : ℕ) : Set (FreeGroup (MultiVirtualTwinGen k n)) :=
  {r | MultiVirtualTwinRel k n r}

@[simp]
theorem mem_multiVirtualTwinRels {k n : ℕ} {r : FreeGroup (MultiVirtualTwinGen k n)} :
    r ∈ multiVirtualTwinRels k n ↔ MultiVirtualTwinRel k n r :=
  Iff.rfl

/-- The multi-virtual twin group $M_kVT_n$ on $n$ strands with $k$ virtual crossing types,
presented by `MultiVirtualTwinGen k n` modulo `multiVirtualTwinRels k n`. -/
def MultiVirtualTwinGroup (k n : ℕ) : Type :=
  PresentedGroup (multiVirtualTwinRels k n)
deriving Group, Inhabited

namespace MultiVirtualTwinGroup

section Presentation

variable {k n : ℕ}

/-- The elementary real twin generator $s_i \in M_kVT_n$. -/
def twinGen (i : Fin (n - 1)) : MultiVirtualTwinGroup k n :=
  PresentedGroup.of (rels := multiVirtualTwinRels k n) (.twin i)

/-- The elementary virtual generator $\rho_i^\alpha \in M_kVT_n$ of type
$\alpha \in \mathrm{Fin}\,k$. -/
def virtualGen (α : Fin k) (i : Fin (n - 1)) : MultiVirtualTwinGroup k n :=
  PresentedGroup.of (rels := multiVirtualTwinRels k n) (.virtual α i)

/-- Unified generator family of $M_kVT_n$ indexed by `Option (Fin k)`: `none` gives the real twin
generators $s_i$, and `some α` gives the virtual generators $\rho_i^\alpha$. -/
def genFamily (k n : ℕ) : Option (Fin k) → Fin (n - 1) → MultiVirtualTwinGroup k n
  | none, i => twinGen i
  | some α, i => virtualGen α i

@[simp]
theorem genFamily_none (k n : ℕ) (i : Fin (n - 1)) :
    genFamily k n none i = twinGen i := by
  rfl

@[simp]
theorem genFamily_some (k n : ℕ) (α : Fin k) (i : Fin (n - 1)) :
    genFamily k n (some α) i = virtualGen α i := by
  rfl

private theorem rel_eq {a b : FreeGroup (MultiVirtualTwinGen k n)}
    (h : MultiVirtualTwinRel k n (a * b⁻¹)) :
    PresentedGroup.mk (multiVirtualTwinRels k n) a =
      PresentedGroup.mk (multiVirtualTwinRels k n) b :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := multiVirtualTwinRels k n) h

/-- Every real twin generator is an involution: $s_i^2 = 1$. -/
@[simp]
theorem twinGen_mul_self (i : Fin (n - 1)) :
    twinGen (k := k) i * twinGen i = 1 :=
  (map_mul (PresentedGroup.mk (multiVirtualTwinRels k n)) _ _).symm.trans
    (PresentedGroup.one_of_mem (rels := multiVirtualTwinRels k n)
      (MultiVirtualTwinRel.twin_self i))

@[simp]
theorem twinGen_sq (i : Fin (n - 1)) :
    twinGen (k := k) i ^ 2 = 1 :=
  pow_two (twinGen (k := k) i) ▸ twinGen_mul_self i

@[simp]
theorem twinGen_inv (i : Fin (n - 1)) :
    (twinGen (k := k) i)⁻¹ = twinGen i :=
  inv_eq_of_mul_eq_one_right (twinGen_mul_self i)

@[simp]
theorem mul_twinGen_mul_self (x : MultiVirtualTwinGroup k n) (i : Fin (n - 1)) :
    x * twinGen i * twinGen i = x := by
  rw [mul_assoc, twinGen_mul_self, mul_one]

/-- Disjoint real twin generators commute: $s_i s_j = s_j s_i$ for $|i - j| \ge 2$. -/
theorem twinGen_mul_twinGen_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    twinGen (k := k) i * twinGen j = twinGen j * twinGen i := by
  have hmk := rel_eq (MultiVirtualTwinRel.twin_comm (k := k) h)
  rw [map_mul, map_mul] at hmk
  exact hmk

/-- Every virtual generator is an involution: $(\rho_i^\alpha)^2 = 1$. -/
@[simp]
theorem virtualGen_mul_self (α : Fin k) (i : Fin (n - 1)) :
    virtualGen (n := n) α i * virtualGen α i = 1 :=
  (map_mul (PresentedGroup.mk (multiVirtualTwinRels k n)) _ _).symm.trans
    (PresentedGroup.one_of_mem (rels := multiVirtualTwinRels k n)
      (MultiVirtualTwinRel.virtual_self α i))

@[simp]
theorem virtualGen_sq (α : Fin k) (i : Fin (n - 1)) :
    virtualGen (n := n) α i ^ 2 = 1 :=
  pow_two (virtualGen (n := n) α i) ▸ virtualGen_mul_self α i

@[simp]
theorem virtualGen_inv (α : Fin k) (i : Fin (n - 1)) :
    (virtualGen (n := n) α i)⁻¹ = virtualGen α i :=
  inv_eq_of_mul_eq_one_right (virtualGen_mul_self α i)

@[simp]
theorem mul_virtualGen_mul_self (x : MultiVirtualTwinGroup k n) (α : Fin k) (i : Fin (n - 1)) :
    x * virtualGen α i * virtualGen α i = x := by
  rw [mul_assoc, virtualGen_mul_self, mul_one]

/-- Disjoint virtual generators commute across all virtual types:
$\rho_i^\alpha \rho_j^\beta = \rho_j^\beta \rho_i^\alpha$ for $|i - j| \ge 2$. -/
theorem virtualGen_mul_virtualGen_comm (α β : Fin k) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    virtualGen (n := n) α i * virtualGen β j = virtualGen β j * virtualGen α i := by
  have hmk := rel_eq (MultiVirtualTwinRel.virtual_comm α β h)
  rw [map_mul, map_mul] at hmk
  exact hmk

/-- Disjoint virtual and real twin generators commute:
$\rho_i^\alpha s_j = s_j \rho_i^\alpha$ for $|i - j| \ge 2$. -/
theorem virtualGen_mul_twinGen_comm (α : Fin k) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    virtualGen α i * twinGen j = twinGen j * virtualGen α i := by
  have hmk := rel_eq (MultiVirtualTwinRel.virtual_twin_comm α h)
  rw [map_mul, map_mul] at hmk
  exact hmk

/-- Adjacent virtual generators of the same type satisfy the braid relation:
$\rho_i^\alpha \rho_j^\alpha \rho_i^\alpha = \rho_j^\alpha \rho_i^\alpha \rho_j^\alpha$
for $i + 1 = j$. -/
theorem virtualGen_braid (α : Fin k) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    virtualGen (n := n) α i * virtualGen α j * virtualGen α i =
      virtualGen α j * virtualGen α i * virtualGen α j := by
  have hmk := rel_eq (MultiVirtualTwinRel.virtual_braid α h)
  rw [map_mul, map_mul, map_mul, map_mul] at hmk
  exact hmk

/-- Mixed virtual braid relation (right-dominant):
$\rho_i^\alpha \rho_j^\beta \rho_i^\beta = \rho_j^\beta \rho_i^\beta \rho_j^\alpha$
for $i + 1 = j$ and $\alpha < \beta$. -/
theorem virtualGen_mixed_braid_right {α β : Fin k} (hαβ : (α : ℕ) < β)
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    virtualGen (n := n) α i * virtualGen β j * virtualGen β i =
      virtualGen β j * virtualGen β i * virtualGen α j := by
  have hmk := rel_eq (MultiVirtualTwinRel.virtual_mixed_right hαβ hij)
  rw [map_mul, map_mul, map_mul, map_mul] at hmk
  exact hmk

/-- Mixed virtual braid relation (left-dominant):
$\rho_i^\alpha \rho_j^\alpha \rho_i^\beta = \rho_j^\beta \rho_i^\alpha \rho_j^\alpha$
for $i + 1 = j$ and $\alpha < \beta$. -/
theorem virtualGen_mixed_braid_left {α β : Fin k} (hαβ : (α : ℕ) < β)
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    virtualGen (n := n) α i * virtualGen α j * virtualGen β i =
      virtualGen β j * virtualGen α i * virtualGen α j := by
  have hmk := rel_eq (MultiVirtualTwinRel.virtual_mixed_left hαβ hij)
  rw [map_mul, map_mul, map_mul, map_mul] at hmk
  exact hmk

/-- Mixed virtual–twin Reidemeister III relation:
$\rho_i^\alpha \rho_j^\alpha s_i = s_j \rho_i^\alpha \rho_j^\alpha$ for $i + 1 = j$. -/
theorem virtualGen_twinGen_braid (α : Fin k) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    virtualGen α i * virtualGen α j * twinGen i =
      twinGen j * virtualGen α i * virtualGen α j := by
  have hmk := rel_eq (MultiVirtualTwinRel.virtual_twin_braid α h)
  rw [map_mul, map_mul, map_mul, map_mul] at hmk
  exact hmk

/-- The real twin and virtual generators together generate $M_kVT_n$. -/
theorem closure_range_gen (k n : ℕ) :
    Subgroup.closure (Set.range (Function.uncurry (genFamily k n))) = ⊤ := by
  have hrange : Set.range (Function.uncurry (genFamily k n)) =
      Set.range (PresentedGroup.of : MultiVirtualTwinGen k n → MultiVirtualTwinGroup k n) := by
    ext x
    simp only [Set.mem_range, Function.uncurry, Prod.exists, Option.exists]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨α, i, rfl⟩)
      · exact ⟨.twin i, rfl⟩
      · exact ⟨.virtual α i, rfl⟩
    · rintro ⟨i | ⟨α, i⟩, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨α, i, rfl⟩
  rw [hrange]
  exact PresentedGroup.closure_range_of (multiVirtualTwinRels k n)

/-- Induction principle for $M_kVT_n$ on the real twin and virtual generators. -/
@[induction_eliminator]
theorem induction_on {p : MultiVirtualTwinGroup k n → Prop} (x : MultiVirtualTwinGroup k n)
    (twin : ∀ i : Fin (n - 1), p (twinGen i))
    (virtual : ∀ (α : Fin k) (i : Fin (n - 1)), p (virtualGen α i))
    (one : p 1)
    (mul : ∀ x y : MultiVirtualTwinGroup k n, p x → p y → p (x * y))
    (inv : ∀ x : MultiVirtualTwinGroup k n, p x → p x⁻¹) : p x := by
  have hx : x ∈ Subgroup.closure (Set.range (Function.uncurry (genFamily k n))) := by
    rw [closure_range_gen]
    exact Subgroup.mem_top x
  refine Subgroup.closure_induction ?_ one (fun a b _ _ ha hb ↦ mul a b ha hb)
    (fun a _ ha ↦ inv a ha) hx
  rintro _ ⟨⟨_ | α, i⟩, rfl⟩
  · exact twin i
  · exact virtual α i

/-- Universal property of $M_kVT_n$: maps $f : \mathrm{Fin}(n - 1) \to G$ and
$g : \mathrm{Fin}\,k \to \mathrm{Fin}(n - 1) \to G$ satisfying the nine defining relation families
extend uniquely to a group homomorphism $M_kVT_n \to^* G$. -/
def lift {G : Type*} [Group G] (f : Fin (n - 1) → G) (g : Fin k → Fin (n - 1) → G)
    (hss_self : ∀ i : Fin (n - 1), f i * f i = 1)
    (hss_comm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i)
    (hrr_self : ∀ (α : Fin k) (i : Fin (n - 1)), g α i * g α i = 1)
    (hrr_comm : ∀ {α β : Fin k} {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → g α i * g β j = g β j * g α i)
    (hrs_comm : ∀ {α : Fin k} {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → g α i * f j = f j * g α i)
    (hrr_braid : ∀ {α : Fin k} {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j → g α i * g α j * g α i = g α j * g α i * g α j)
    (hmixed_right : ∀ {α β : Fin k} {i j : Fin (n - 1)},
      (α : ℕ) < β → (i : ℕ) + 1 = j →
      g α i * g β j * g β i = g β j * g β i * g α j)
    (hmixed_left : ∀ {α β : Fin k} {i j : Fin (n - 1)},
      (α : ℕ) < β → (i : ℕ) + 1 = j →
      g α i * g α j * g β i = g β j * g α i * g α j)
    (htwin_braid : ∀ {α : Fin k} {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j → g α i * g α j * f i = f j * g α i * g α j) :
    MultiVirtualTwinGroup k n →* G :=
  PresentedGroup.toGroup (rels := multiVirtualTwinRels k n)
    (f := fun x : MultiVirtualTwinGen k n ↦ match x with
      | .twin i => f i
      | .virtual α i => g α i) <| by
    rintro r hr
    rcases hr with i | ⟨h⟩ | ⟨α, i⟩ | ⟨α, β, h⟩ | ⟨α, h⟩ | ⟨α, h⟩ |
      ⟨hαβ, hij⟩ | ⟨hαβ, hij⟩ | ⟨α, h⟩ <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    · exact hss_self i
    · exact mul_inv_eq_one.mpr (hss_comm h)
    · exact hrr_self α i
    · exact mul_inv_eq_one.mpr (hrr_comm h)
    · exact mul_inv_eq_one.mpr (hrs_comm h)
    · exact mul_inv_eq_one.mpr (hrr_braid h)
    · exact mul_inv_eq_one.mpr (hmixed_right hαβ hij)
    · exact mul_inv_eq_one.mpr (hmixed_left hαβ hij)
    · exact mul_inv_eq_one.mpr (htwin_braid h)

@[simp]
theorem lift_twinGen {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (g : Fin k → Fin (n - 1) → G) (h1 h2 h3 h4 h5 h6 h7 h8 h9) (i : Fin (n - 1)) :
    lift f g h1 h2 h3 h4 h5 h6 h7 h8 h9 (twinGen i) = f i :=
  PresentedGroup.toGroup.of _

@[simp]
theorem lift_virtualGen {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (g : Fin k → Fin (n - 1) → G) (h1 h2 h3 h4 h5 h6 h7 h8 h9)
    (α : Fin k) (i : Fin (n - 1)) :
    lift f g h1 h2 h3 h4 h5 h6 h7 h8 h9 (virtualGen α i) = g α i :=
  PresentedGroup.toGroup.of _

/-- Two group homomorphisms out of $M_kVT_n$ agree if they agree on all real twin and virtual
generators. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {φ ψ : MultiVirtualTwinGroup k n →* G}
    (htwin : ∀ i : Fin (n - 1), φ (twinGen i) = ψ (twinGen i))
    (hvirtual : ∀ (α : Fin k) (i : Fin (n - 1)), φ (virtualGen α i) = ψ (virtualGen α i)) :
    φ = ψ := by
  apply PresentedGroup.ext
  rintro (i | ⟨α, i⟩)
  · exact htwin i
  · exact hvirtual α i

/-- On at most one strand there are no generators, so $M_kVT_n$ is trivial. -/
theorem eq_one_of_le_one (hn : n ≤ 1) (x : MultiVirtualTwinGroup k n) : x = 1 := by
  have hid : MonoidHom.id (MultiVirtualTwinGroup k n) = 1 :=
    hom_ext (fun i ↦ absurd i.isLt (by omega)) (fun _ i ↦ absurd i.isLt (by omega))
  exact DFunLike.congr_fun hid x

end Presentation

section HomomorphismsAndSubgroups

/-- The canonical strand-permutation homomorphism $\Phi_{n,k} : M_kVT_n \to^* S_n$ sending both
real twin generators $s_i$ and virtual generators $\rho_i^\alpha$ to the adjacent transposition
$(i \;\; i+1)$. -/
def permHom (k n : ℕ) : MultiVirtualTwinGroup k n →* Equiv.Perm (Fin n) :=
  lift BraidGroup.transposition (fun _ ↦ BraidGroup.transposition)
    BraidGroup.transposition_mul_self
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm h)
    (fun _ ↦ BraidGroup.transposition_mul_self)
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm h)
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm h)
    (fun h ↦ BraidGroup.transposition_braid (Or.inl h))
    (fun _ h ↦ BraidGroup.transposition_braid (Or.inl h))
    (fun _ h ↦ BraidGroup.transposition_braid (Or.inl h))
    (fun h ↦ BraidGroup.transposition_braid (Or.inl h))

@[simp]
theorem permHom_twinGen (k n : ℕ) (i : Fin (n - 1)) :
    permHom k n (twinGen i) = BraidGroup.transposition i := by
  rw [permHom, lift_twinGen]

@[simp]
theorem permHom_virtualGen (k n : ℕ) (α : Fin k) (i : Fin (n - 1)) :
    permHom k n (virtualGen α i) = BraidGroup.transposition i := by
  rw [permHom, lift_virtualGen]

/-- The strand-permutation homomorphism $\Phi_{n,k} : M_kVT_n \to^* S_n$ is surjective for all
$k, n \in \mathbb{N}$. -/
theorem permHom_surjective (k n : ℕ) : Function.Surjective (permHom k n) := by
  cases n with
  | zero => exact fun σ ↦ ⟨1, by ext x; exact x.elim0⟩
  | succ m =>
    have htop : Subgroup.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) = ⊤ :=
      Subgroup.closure_eq_top_of_mclosure_eq_top (Equiv.Perm.mclosure_swap_castSucc_succ m)
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← htop, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨twinGen i, by rw [permHom_twinGen, BraidGroup.transposition_eq_swap_castSucc_succ]⟩

/-- The semi-permutation homomorphism $\Psi_{n,k} : M_kVT_n \to^* S_n$ sending real twin
generators $s_i \mapsto 1$ and virtual generators $\rho_i^\alpha \mapsto (i \;\; i+1)$. -/
def semiPermHom (k n : ℕ) : MultiVirtualTwinGroup k n →* Equiv.Perm (Fin n) :=
  lift (fun _ ↦ 1) (fun _ ↦ BraidGroup.transposition)
    (fun _ ↦ mul_one 1)
    (fun _ ↦ rfl)
    (fun _ ↦ BraidGroup.transposition_mul_self)
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm h)
    (fun _ ↦ by simp)
    (fun h ↦ BraidGroup.transposition_braid (Or.inl h))
    (fun _ h ↦ BraidGroup.transposition_braid (Or.inl h))
    (fun _ h ↦ BraidGroup.transposition_braid (Or.inl h))
    (fun _ ↦ by simp)

@[simp]
theorem semiPermHom_twinGen (k n : ℕ) (i : Fin (n - 1)) :
    semiPermHom k n (twinGen i) = 1 := by
  rw [semiPermHom, lift_twinGen]

@[simp]
theorem semiPermHom_virtualGen (k n : ℕ) (α : Fin k) (i : Fin (n - 1)) :
    semiPermHom k n (virtualGen α i) = BraidGroup.transposition i := by
  rw [semiPermHom, lift_virtualGen]

/-- The multi-virtual pure twin group $M_kVPT_n = \ker(\Phi_{n,k}) \trianglelefteq M_kVT_n$. -/
abbrev pureSubgroup (k n : ℕ) : Subgroup (MultiVirtualTwinGroup k n) :=
  (permHom k n).ker

theorem mem_pureSubgroup_iff {k n : ℕ} {x : MultiVirtualTwinGroup k n} :
    x ∈ pureSubgroup k n ↔ permHom k n x = 1 :=
  Iff.rfl

/-- Normality of $M_kVPT_n$ in $M_kVT_n$. -/
instance instNormalPureSubgroup (k n : ℕ) : (pureSubgroup k n).Normal :=
  (permHom k n).normal_ker

/-- The multi-virtual semi-pure twin group
$M_kVHT_n = \ker(\Psi_{n,k}) \trianglelefteq M_kVT_n$. -/
abbrev semiPureSubgroup (k n : ℕ) : Subgroup (MultiVirtualTwinGroup k n) :=
  (semiPermHom k n).ker

theorem mem_semiPureSubgroup_iff {k n : ℕ} {x : MultiVirtualTwinGroup k n} :
    x ∈ semiPureSubgroup k n ↔ semiPermHom k n x = 1 :=
  Iff.rfl

/-- Normality of $M_kVHT_n$ in $M_kVT_n$. -/
instance instNormalSemiPureSubgroup (k n : ℕ) : (semiPureSubgroup k n).Normal :=
  (semiPermHom k n).normal_ker

/-- The virtual generators $\rho_i^0$ satisfy the Coxeter relations of type $A_{n-1}$. -/
theorem isLiftable_virtualGen (k n : ℕ) (hk : 1 ≤ k) :
    (CoxeterMatrix.A (n - 1)).IsLiftable
      (fun i : Fin (n - 1) ↦ virtualGen (k := k) (n := n) ⟨0, hk⟩ i) := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hv : (i : ℕ) ≠ j := fun hv ↦ hij (Fin.ext hv)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [coxeterMatrixA_eq_three hadj]
    have hbraid : virtualGen (k := k) (n := n) ⟨0, hk⟩ i * virtualGen ⟨0, hk⟩ j *
          virtualGen ⟨0, hk⟩ i =
        virtualGen ⟨0, hk⟩ j * virtualGen ⟨0, hk⟩ i * virtualGen ⟨0, hk⟩ j :=
      hadj.elim (fun h ↦ virtualGen_braid ⟨0, hk⟩ h)
        (fun h ↦ (virtualGen_braid ⟨0, hk⟩ h).symm)
    calc (virtualGen (k := k) (n := n) ⟨0, hk⟩ i * virtualGen ⟨0, hk⟩ j) ^ 3
        = (virtualGen ⟨0, hk⟩ i * virtualGen ⟨0, hk⟩ j * virtualGen ⟨0, hk⟩ i) *
            (virtualGen ⟨0, hk⟩ j * virtualGen ⟨0, hk⟩ i * virtualGen ⟨0, hk⟩ j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (virtualGen ⟨0, hk⟩ i * virtualGen ⟨0, hk⟩ j * virtualGen ⟨0, hk⟩ i) *
            (virtualGen ⟨0, hk⟩ i * virtualGen ⟨0, hk⟩ j * virtualGen ⟨0, hk⟩ i) := by
          rw [hbraid]
      _ = 1 := by
          simp only [mul_assoc, ← mul_assoc (virtualGen ⟨0, hk⟩ i) (virtualGen ⟨0, hk⟩ i),
            virtualGen_mul_self, one_mul,
            ← mul_assoc (virtualGen ⟨0, hk⟩ j) (virtualGen ⟨0, hk⟩ j)]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [coxeterMatrixA_eq_two h2, pow_two, mul_assoc, ← mul_assoc (virtualGen ⟨0, hk⟩ j),
      ← virtualGen_mul_virtualGen_comm ⟨0, hk⟩ ⟨0, hk⟩ h2, mul_assoc, virtualGen_mul_self,
      mul_one, virtualGen_mul_self]

/-- The Coxeter section $\theta : S_n \to^* M_kVT_n$ ($k \ge 1$) sending each adjacent transposition
$(i \;\; i+1)$ to $\rho_i^0$. -/
noncomputable def permSection (k n : ℕ) (hk : 1 ≤ k) :
    Equiv.Perm (Fin n) →* MultiVirtualTwinGroup k n :=
  (TauCeti.permCoxeterSystem n).lift ⟨_, isLiftable_virtualGen k n hk⟩

@[simp, grind =]
theorem permSection_transposition (k n : ℕ) (hk : 1 ≤ k) (i : Fin (n - 1)) :
    permSection k n hk (BraidGroup.transposition i) = virtualGen ⟨0, hk⟩ i := by
  rw [permSection, ← TauCeti.permCoxeterSystem_simple i]
  exact CoxeterSystem.lift_apply_simple
    (TauCeti.permCoxeterSystem n) (isLiftable_virtualGen k n hk) i

/-- The Coxeter section `permSection` is a right inverse to `permHom`. -/
@[simp]
theorem permHom_comp_permSection (k n : ℕ) (hk : 1 ≤ k) :
    (permHom k n).comp (permSection k n hk) = MonoidHom.id (Equiv.Perm (Fin n)) :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, TauCeti.permCoxeterSystem_simple,
      permSection_transposition, permHom_virtualGen]

@[simp, grind =]
theorem permHom_permSection (k n : ℕ) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n)) :
    permHom k n (permSection k n hk σ) = σ :=
  DFunLike.congr_fun (permHom_comp_permSection k n hk) σ

/-- The Coxeter section `permSection` is a right inverse to `semiPermHom`. -/
@[simp]
theorem semiPermHom_comp_permSection (k n : ℕ) (hk : 1 ≤ k) :
    (semiPermHom k n).comp (permSection k n hk) = MonoidHom.id (Equiv.Perm (Fin n)) :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, TauCeti.permCoxeterSystem_simple,
      permSection_transposition, semiPermHom_virtualGen]

@[simp, grind =]
theorem semiPermHom_permSection (k n : ℕ) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n)) :
    semiPermHom k n (permSection k n hk σ) = σ :=
  DFunLike.congr_fun (semiPermHom_comp_permSection k n hk) σ

/-- The Coxeter section $\theta : S_n \to^* M_kVT_n$ is injective. -/
theorem permSection_injective (k n : ℕ) (hk : 1 ≤ k) :
    Function.Injective (permSection k n hk) :=
  Function.LeftInverse.injective (permHom_permSection k n hk)

/-- The semi-permutation homomorphism $\Psi_{n,k} : M_kVT_n \to^* S_n$ is surjective for $k \ge 1$.
-/
theorem semiPermHom_surjective (k n : ℕ) (hk : 1 ≤ k) : Function.Surjective (semiPermHom k n) :=
  Function.RightInverse.surjective (semiPermHom_permSection k n hk)

/-- Every real twin generator $s_i \in M_kVT_n$ is nontrivial. -/
@[simp]
theorem twinGen_ne_one {k n : ℕ} (i : Fin (n - 1)) : twinGen (k := k) i ≠ 1 := by
  intro h
  have hperm := congrArg (fun x ↦ permHom k n x (BraidGroup.strand i)) h
  simp only [permHom_twinGen, BraidGroup.transposition_apply_strand, map_one,
    Equiv.Perm.coe_one, id_eq] at hperm
  exact BraidGroup.strand_ne_strandSucc i hperm.symm

/-- Every virtual generator $\rho_i^\alpha \in M_kVT_n$ is nontrivial. -/
@[simp]
theorem virtualGen_ne_one {k n : ℕ} (α : Fin k) (i : Fin (n - 1)) :
    virtualGen (n := n) α i ≠ 1 := by
  intro h
  have hperm := congrArg (fun x ↦ permHom k n x (BraidGroup.strand i)) h
  simp only [permHom_virtualGen, BraidGroup.transposition_apply_strand, map_one,
    Equiv.Perm.coe_one, id_eq] at hperm
  exact BraidGroup.strand_ne_strandSucc i hperm.symm

/-- Real twin generators and virtual generators are pairwise distinct in $M_kVT_n$. -/
theorem twinGen_ne_virtualGen {k n : ℕ} (i : Fin (n - 1)) (α : Fin k) (j : Fin (n - 1)) :
    twinGen (k := k) i ≠ virtualGen α j := by
  intro h
  have hperm := congrArg (fun x ↦ semiPermHom k n x (BraidGroup.strand j)) h
  simp only [semiPermHom_twinGen, Equiv.Perm.coe_one, id_eq, semiPermHom_virtualGen,
    BraidGroup.transposition_apply_strand] at hperm
  exact BraidGroup.strand_ne_strandSucc j hperm

/-- The product $\rho_i^\alpha s_i$ lies in the multi-virtual pure twin group $M_kVPT_n$. -/
theorem virtualGen_mul_twinGen_mem_pureSubgroup {k n : ℕ} (α : Fin k) (i : Fin (n - 1)) :
    virtualGen α i * twinGen i ∈ pureSubgroup k n := by
  simp

/-- The product $\rho_i^\alpha s_i$ is nontrivial in $M_kVT_n$. -/
theorem virtualGen_mul_twinGen_ne_one {k n : ℕ} (α : Fin k) (i : Fin (n - 1)) :
    virtualGen α i * twinGen i ≠ 1 := by
  intro h
  have hperm := congrArg (fun x ↦ semiPermHom k n x (BraidGroup.strand i)) h
  simp only [map_mul, semiPermHom_virtualGen, semiPermHom_twinGen, mul_one,
    BraidGroup.transposition_apply_strand, map_one, Equiv.Perm.coe_one, id_eq] at hperm
  exact BraidGroup.strand_ne_strandSucc i hperm.symm

/-- Every real twin generator $s_i$ lies in the multi-virtual semi-pure twin group $M_kVHT_n$. -/
theorem twinGen_mem_semiPureSubgroup {k n : ℕ} (i : Fin (n - 1)) :
    twinGen (k := k) i ∈ semiPureSubgroup k n := by
  simp

private lemma not_commute_transposition {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    ¬ Commute (BraidGroup.transposition i) (BraidGroup.transposition j) := by
  have hij : i ≠ j := fun hij ↦ by
    have := congrArg Fin.val hij
    omega
  have hji := BraidGroup.strand_eq_strandSucc_of_succ h
  have hab := BraidGroup.strand_ne_strandSucc i
  have hac := BraidGroup.strand_ne_strandSucc_of_succ h
  have hbc := BraidGroup.strandSucc_ne_strandSucc hij
  intro hcomm
  have h1 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (BraidGroup.strand i)) hcomm.eq
  simp only [Equiv.Perm.mul_apply, BraidGroup.transposition_eq_swap, hji,
    Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left] at h1
  exact hbc h1

/-- Adjacent real twin generators do not commute in $M_kVT_n$. -/
theorem not_commute_twinGen {k n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    ¬ Commute (twinGen (k := k) i) (twinGen j) := fun hcomm ↦
  not_commute_transposition h (by simpa using hcomm.map (permHom k n))

/-- Adjacent virtual generators do not commute in $M_kVT_n$. -/
theorem not_commute_virtualGen {k n : ℕ} (α β : Fin k) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j) :
    ¬ Commute (virtualGen (n := n) α i) (virtualGen β j) := fun hcomm ↦
  not_commute_transposition h (by simpa using hcomm.map (permHom k n))

/-- Adjacent real twin and virtual generators do not commute in $M_kVT_n$. -/
theorem not_commute_twinGen_virtualGen {k n : ℕ} (α : Fin k) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j) :
    ¬ Commute (twinGen (k := k) i) (virtualGen α j) := fun hcomm ↦
  not_commute_transposition h (by simpa using hcomm.map (permHom k n))

/-- Semidirect product decomposition $M_kVT_n \simeq^* M_kVPT_n \rtimes S_n$ for $k \ge 1$. -/
noncomputable def mulEquivPureSemidirect (k n : ℕ) (hk : 1 ≤ k) :
    MultiVirtualTwinGroup k n ≃*
      pureSubgroup k n ⋊[MonoidHom.sectionConjHom (permHom k n) (permSection k n hk)]
        Equiv.Perm (Fin n) :=
  MonoidHom.mulEquivSemidirectOfSection
    (permHom k n) (permSection k n hk) (permHom_comp_permSection k n hk)

@[simp, grind =]
theorem mulEquivPureSemidirect_apply (k n : ℕ) (hk : 1 ≤ k) (x : MultiVirtualTwinGroup k n) :
    mulEquivPureSemidirect k n hk x =
      ⟨⟨x * (permSection k n hk (permHom k n x))⁻¹, by
        rw [mem_pureSubgroup_iff, map_mul, map_inv, permHom_permSection, mul_inv_cancel]⟩,
        permHom k n x⟩ := by
  rfl

@[simp, grind =]
theorem mulEquivPureSemidirect_symm_apply (k n : ℕ) (hk : 1 ≤ k)
    (p : pureSubgroup k n ⋊[MonoidHom.sectionConjHom (permHom k n) (permSection k n hk)]
      Equiv.Perm (Fin n)) :
    (mulEquivPureSemidirect k n hk).symm p = p.left.1 * permSection k n hk p.right := by
  rfl

/-- Semidirect product decomposition $M_kVT_n \simeq^* M_kVHT_n \rtimes S_n$ for $k \ge 1$. -/
noncomputable def mulEquivSemiPureSemidirect (k n : ℕ) (hk : 1 ≤ k) :
    MultiVirtualTwinGroup k n ≃*
      semiPureSubgroup k n ⋊[MonoidHom.sectionConjHom (semiPermHom k n) (permSection k n hk)]
        Equiv.Perm (Fin n) :=
  MonoidHom.mulEquivSemidirectOfSection
    (semiPermHom k n) (permSection k n hk) (semiPermHom_comp_permSection k n hk)

@[simp, grind =]
theorem mulEquivSemiPureSemidirect_apply (k n : ℕ) (hk : 1 ≤ k) (x : MultiVirtualTwinGroup k n) :
    mulEquivSemiPureSemidirect k n hk x =
      ⟨⟨x * (permSection k n hk (semiPermHom k n x))⁻¹, by
        rw [mem_semiPureSubgroup_iff, map_mul, map_inv, semiPermHom_permSection, mul_inv_cancel]⟩,
        semiPermHom k n x⟩ := by
  rfl

@[simp, grind =]
theorem mulEquivSemiPureSemidirect_symm_apply (k n : ℕ) (hk : 1 ≤ k)
    (p : semiPureSubgroup k n ⋊[MonoidHom.sectionConjHom (semiPermHom k n) (permSection k n hk)]
      Equiv.Perm (Fin n)) :
    (mulEquivSemiPureSemidirect k n hk).symm p = p.left.1 * permSection k n hk p.right := by
  rfl

/-- The four-strand multi-virtual twin element $s_1 \rho_2^\alpha \rho_3^\beta s_1 \in M_2VT_4$
depicted in Figure 4 of the source paper (`main.tex` lines 370–387, indexed on `Fin 3`). -/
def exampleWordFig4 (α β : Fin 2) : MultiVirtualTwinGroup 2 4 :=
  twinGen 0 * virtualGen α 1 * virtualGen β 2 * twinGen 0

/-- Strand permutation of the Figure 4 element $s_1 \rho_2^\alpha \rho_3^\beta s_1 \in M_2VT_4$:
top strands $(0, 1, 2, 3)$ connect to bottom positions $(3, 1, 0, 2)$ as drawn in Figure 4. -/
theorem permHom_exampleWordFig4_values (α β : Fin 2) :
    (permHom 2 4 (exampleWordFig4 α β))⁻¹ 0 = 3 ∧
    (permHom 2 4 (exampleWordFig4 α β))⁻¹ 1 = 1 ∧
    (permHom 2 4 (exampleWordFig4 α β))⁻¹ 2 = 0 ∧
    (permHom 2 4 (exampleWordFig4 α β))⁻¹ 3 = 2 := by
  simp only [exampleWordFig4, map_mul, mul_inv_rev, permHom_twinGen, permHom_virtualGen,
    BraidGroup.transposition_eq_swap_castSucc_succ]
  decide

end HomomorphismsAndSubgroups

section SchreierTransversal

/-- Descending product of type-$0$ virtual generators
$m_{r, l} = \rho_{l + d - 1}^0 \cdots \rho_l^0 \in M_kVT_n$ ($d = r - l$). -/
def schreierFactor (k n : ℕ) (hk : 1 ≤ k) (l : ℕ) : ℕ → MultiVirtualTwinGroup k n
  | 0 => 1
  | d + 1 =>
    if h : l + d < n - 1 then
      virtualGen ⟨0, hk⟩ ⟨l + d, h⟩ * schreierFactor k n hk l d
    else 1

@[simp]
theorem schreierFactor_zero (k n : ℕ) (hk : 1 ≤ k) (l : ℕ) :
    schreierFactor k n hk l 0 = 1 := by
  rfl

theorem schreierFactor_mem_range_permSection (k n : ℕ) (hk : 1 ≤ k) (l d : ℕ) :
    schreierFactor k n hk l d ∈ (permSection k n hk).range := by
  induction d with
  | zero => exact (permSection k n hk).range.one_mem
  | succ d ih =>
    simp only [schreierFactor]
    split_ifs with h
    · exact (permSection k n hk).range.mul_mem
        ⟨BraidGroup.transposition ⟨l + d, h⟩, permSection_transposition k n hk ⟨l + d, h⟩⟩ ih
    · exact (permSection k n hk).range.one_mem

private lemma permHom_schreierFactor_apply_base {k n : ℕ} (hk : 1 ≤ k) (l d : ℕ)
    (hd : l + d < n) :
    permHom k n (schreierFactor k n hk l d) ⟨l, by omega⟩ = ⟨l + d, hd⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : l + d < n - 1 := by omega
    simp only [schreierFactor, hlt, ↓reduceDIte, map_mul, Equiv.Perm.mul_apply,
      ih (by omega), permHom_virtualGen]
    have hstr : (⟨l + d, by omega⟩ : Fin n) = BraidGroup.strand ⟨l + d, hlt⟩ :=
      Fin.ext (BraidGroup.val_strand ⟨l + d, hlt⟩).symm
    rw [hstr, BraidGroup.transposition_apply_strand]
    exact Fin.ext (by simp [Nat.add_assoc])

private lemma permHom_schreierFactor_apply_gt {k n : ℕ} (hk : 1 ≤ k) (l d : ℕ)
    (hd : l + d < n) {x : Fin n} (hx : l + d < (x : ℕ)) :
    permHom k n (schreierFactor k n hk l d) x = x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : l + d < n - 1 := by omega
    simp only [schreierFactor, hlt, ↓reduceDIte, map_mul, Equiv.Perm.mul_apply,
      ih (by omega) (by omega), permHom_virtualGen,
      BraidGroup.transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by simp [Fin.ext_iff] at h; omega)
      (fun h ↦ by simp [Fin.ext_iff] at h; omega)

/-- Iterated prefix product $\prod_{r=2}^{m+1} m_{r, j_r} \in M_kVT_n$ for $m \le n - 1$. -/
def schreierPrefix (k n : ℕ) (hk : 1 ≤ k) :
    (m : ℕ) → (hm : m ≤ n - 1) → ((r : Fin m) → Fin (r.1 + 2)) → MultiVirtualTwinGroup k n
  | 0, _, _ => 1
  | m + 1, hm, j =>
    schreierPrefix k n hk m (by omega) (fun r ↦ j r.castSucc) *
      schreierFactor k n hk (j (Fin.last m)).1 (m + 1 - (j (Fin.last m)).1)

/-- Full Schreier coset word $\prod_{r=2}^n m_{r, j_r} \in M_kVT_n$. -/
def schreierWord (k n : ℕ) (hk : 1 ≤ k)
    (j : (r : Fin (n - 1)) → Fin (r.1 + 2)) : MultiVirtualTwinGroup k n :=
  schreierPrefix k n hk (n - 1) le_rfl j

/-- The Schreier set $\Lambda_n \subseteq M_kVT_n$ (`main.tex` line 395). -/
def schreierSet (k n : ℕ) (hk : 1 ≤ k) : Set (MultiVirtualTwinGroup k n) :=
  Set.range (schreierWord k n hk)

theorem schreierPrefix_mem_range_permSection (k n : ℕ) (hk : 1 ≤ k)
    (m : ℕ) (hm : m ≤ n - 1) (j : (r : Fin m) → Fin (r.1 + 2)) :
    schreierPrefix k n hk m hm j ∈ (permSection k n hk).range := by
  induction m with
  | zero => exact (permSection k n hk).range.one_mem
  | succ m ih =>
    exact (permSection k n hk).range.mul_mem (ih (by omega) _)
      (schreierFactor_mem_range_permSection k n hk _ _)

private lemma permHom_schreierPrefix_apply_gt (k n : ℕ) (hk : 1 ≤ k)
    (m : ℕ) (hm : m ≤ n - 1) (j : (r : Fin m) → Fin (r.1 + 2))
    {x : Fin n} (hx : m < (x : ℕ)) :
    permHom k n (schreierPrefix k n hk m hm j) x = x := by
  induction m with
  | zero => simp [schreierPrefix]
  | succ m ih =>
    simp only [schreierPrefix, map_mul, Equiv.Perm.mul_apply]
    have hjl : (j (Fin.last m)).1 ≤ m + 1 := Nat.lt_succ_iff.mp (j (Fin.last m)).isLt
    have hadd : (j (Fin.last m)).1 + (m + 1 - (j (Fin.last m)).1) = m + 1 := by omega
    rw [permHom_schreierFactor_apply_gt hk _ _ (by omega) (by omega),
      ih (by omega) _ (by omega)]

private lemma exists_schreierPrefix_permHom (k n : ℕ) (hk : 1 ≤ k)
    (m : ℕ) (hm : m ≤ n - 1) (σ : Equiv.Perm (Fin n))
    (hfix : ∀ x : Fin n, m < (x : ℕ) → σ x = x) :
    ∃ j : (r : Fin m) → Fin (r.1 + 2),
      permHom k n (schreierPrefix k n hk m hm j) = σ := by
  induction m generalizing σ with
  | zero =>
    refine ⟨fun r ↦ r.elim0, ?_⟩
    apply Equiv.Perm.ext
    intro x
    rcases Nat.eq_zero_or_pos (x : ℕ) with hx0 | hxp
    · simp only [schreierPrefix, map_one, Equiv.Perm.coe_one, id_eq]
      by_contra hne
      have hpos : 0 < (σ x : ℕ) := by
        have : σ x ≠ x := Ne.symm hne
        have : (σ x : ℕ) ≠ 0 := fun h ↦ this (Fin.ext (h.trans hx0.symm))
        omega
      have h1 := hfix (σ x) hpos
      exact hne (σ.injective h1).symm
    · simp [schreierPrefix, hfix x hxp]
  | succ m ih =>
    let topIdx : Fin n := ⟨m + 1, by omega⟩
    let lFin : Fin n := σ⁻¹ topIdx
    have hl_le : (lFin : ℕ) ≤ m + 1 := by
      by_contra hgt
      have hfix_l := hfix lFin (by omega)
      have htop : σ lFin = topIdx := σ.apply_symm_apply topIdx
      rw [hfix_l] at htop
      have : (lFin : ℕ) = m + 1 := congrArg Fin.val htop
      omega
    let τ := permHom k n (schreierFactor k n hk (lFin : ℕ) (m + 1 - (lFin : ℕ)))
    have hadd : (lFin : ℕ) + (m + 1 - (lFin : ℕ)) = m + 1 := by omega
    have hτ_base : τ lFin = topIdx := by
      have h := permHom_schreierFactor_apply_base (k := k) (n := n) hk
        (lFin : ℕ) (m + 1 - (lFin : ℕ)) (by omega)
      exact h.trans (Fin.ext hadd)
    let σ' : Equiv.Perm (Fin n) := σ * τ⁻¹
    have hfix' : ∀ x : Fin n, m < (x : ℕ) → σ' x = x := by
      intro x hx
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx) with hxm | hgt
      · have hx_eq : x = topIdx := Fin.ext hxm.symm
        subst hx_eq
        simp only [σ', Equiv.Perm.mul_apply]
        have hinv : τ⁻¹ topIdx = lFin := Equiv.Perm.inv_eq_iff_eq.mpr hτ_base.symm
        rw [hinv]
        exact σ.apply_symm_apply topIdx
      · simp only [σ', Equiv.Perm.mul_apply]
        have hτx : τ x = x := permHom_schreierFactor_apply_gt hk _ _ (by omega) (by omega)
        have hinv : τ⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hτx.symm
        rw [hinv]
        exact hfix x (by omega)
    obtain ⟨j₀, hj₀⟩ := ih (by omega) σ' hfix'
    let j : (r : Fin (m + 1)) → Fin (r.1 + 2) :=
      Fin.snoc j₀ ⟨(lFin : ℕ), by simp; omega⟩
    refine ⟨j, ?_⟩
    have hj_init : (fun r : Fin m ↦ j r.castSucc) = j₀ := by
      ext r; simp [j]
    have hj_last : (j (Fin.last m)).1 = (lFin : ℕ) := by simp [j]
    simp only [schreierPrefix, map_mul, hj_init, hj_last, hj₀]
    change σ' * τ = σ
    simp [σ']

/-- Under $\Phi_{n,k}$, the Schreier parametrization `schreierWord` bijects onto $S_n$. -/
theorem permHom_comp_schreierWord_bijective (k n : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (permHom k n ∘ schreierWord k n hk) := by
  have hsurj : Function.Surjective (permHom k n ∘ schreierWord k n hk) := by
    intro σ
    cases n with
    | zero => exact ⟨fun r ↦ r.elim0, Subsingleton.elim _ _⟩
    | succ m =>
      obtain ⟨j, hj⟩ := exists_schreierPrefix_permHom k (m + 1) hk m le_rfl σ
        (fun x hx ↦ absurd x.isLt (by omega))
      exact ⟨j, hj⟩
  have hcard : Fintype.card ((r : Fin (n - 1)) → Fin (r.1 + 2)) =
      Fintype.card (Equiv.Perm (Fin n)) := by
    simp only [Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
    clear hsurj hk k
    induction n with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp
      | succ p =>
        change (∏ i : Fin p, ((i : ℕ) + 2)) = (p + 1).factorial at ih
        change (∏ i : Fin (p + 1), ((i : ℕ) + 2)) = (p + 2).factorial
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ]
        exact Nat.mul_comm _ _
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

/-- The Schreier set $\Lambda_n$ coincides with the image of the Coxeter section $\theta : S_n
\to^* M_kVT_n$. -/
theorem schreierSet_eq_range_permSection (k n : ℕ) (hk : 1 ≤ k) :
    schreierSet k n hk = Set.range (permSection k n hk) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact schreierPrefix_mem_range_permSection k n hk (n - 1) le_rfl j
  · rintro ⟨σ, rfl⟩
    obtain ⟨j, hj⟩ := (permHom_comp_schreierWord_bijective k n hk).surjective σ
    refine ⟨j, ?_⟩
    obtain ⟨τ, hτ⟩ := schreierPrefix_mem_range_permSection k n hk (n - 1) le_rfl j
    dsimp only [Function.comp_apply] at hj
    have hτ_eq : schreierWord k n hk j = permSection k n hk τ := hτ.symm
    rw [hτ_eq] at hj ⊢
    rw [permHom_permSection] at hj
    rw [hj]

end SchreierTransversal

end MultiVirtualTwinGroup

end Papers.arxiv_2605_13090
