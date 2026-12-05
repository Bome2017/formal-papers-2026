module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Gösmann, "A nilpotent version of the
   first Kac conjecture", arXiv:2610.37207, https://arxiv.org/abs/2610.37207v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.WeightedFreeLie
public import PaperLib.RepresentationTheory.Quiver.StackVolume
public import PaperLib.RepresentationTheory.Quiver.StrongConnectivity
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.Quotient
public import TauCeti.RepresentationTheory.Quiver.EulerForm

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for `arXiv:2610.37207`

This module centralizes the core paper definitions and minimal interface API for Lydia Gösmann,
*"A nilpotent version of the first Kac conjecture"* (`arXiv:2610.37207v1`):

1. **Nilpotent Kac–Moody Lie algebra** (Section 3, Definition 3.1):
   Generator dimension vectors `NilpotentKacGen`, Borcherds–Cartan pairing `nilpotentKacCartan`,
   defining relators `nilpotentKacRelator`, defining ideal `nilpotentKacIdeal`, quotient Lie algebra
   `nilpotentKacLie`, universal property `nilpotentKacLie.lift`, and multi-degree grading
   `nilpotentKacGrade` with finite-dimensional graded pieces.
2. **Main conjecture** (Section 3, Conjecture 3.3):
   `NilpotentKacConjectureOn K Q` and the global statement `NilpotentKacConjecture` asserting
   $\dim \mathfrak{g}_Q^{\mathrm{nil}}[\mathbf{d}] = A_{\mathbf{d}}^{\mathrm{nil}}(0)$.
3. **Negative-enough Euler form** (Section 4.2):
   `IsNegativeEnoughEulerForm Q`, its exact combinatorial characterization
   `isNegativeEnoughEulerForm_iff_card_hom`, and the concrete 2-vertex witness
   `TwoVertexNegQuiver`.

## Source correspondence

- `main.tex` (`arXiv:2610.37207v1`):
  - Definition 3.1 (`\label{def nilp Kac-moody}`, lines 188--199): `NilpotentKacGen`,
    `nilpotentKacCartan`, `nilpotentKacRelator`, `nilpotentKacIdeal`, `nilpotentKacLie`,
    `nilpotentKacLie.lift`, `nilpotentKacGrade`.
  - Conjecture 3.3 (`\label{conjecture}`, lines 207--212): `NilpotentKacConjectureOn`,
    `NilpotentKacConjecture`.
  - Section 4.2 (line 270): `IsNegativeEnoughEulerForm`, `isNegativeEnoughEulerForm_iff_card_hom`,
    `TwoVertexNegQuiver`.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2610_37207

/-! ### Negative-enough Euler form and two-vertex witness -/

section NegativeEnoughEulerForm

/-- A finite quiver has *negative-enough Euler form* if $\langle d, e \rangle \le 0$ for all
dimension vectors $d, e : Q \to \mathbb{N}$, with equality if and only if $d = 0$ or $e = 0$. -/
class IsNegativeEnoughEulerForm (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] : Prop where
  eulerForm_nonpos :
    ∀ d e : Q → ℕ,
      TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ e) ≤ 0 ∧
        (TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ e) = 0 ↔ d = 0 ∨ e = 0)

/-- Strictly negative Euler pairing for nonzero dimension vectors on a quiver with negative-enough
Euler form. -/
theorem eulerForm_neg_of_ne_zero {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    {d e : Q → ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ e) < 0 := by
  obtain ⟨hle, hiff⟩ := IsNegativeEnoughEulerForm.eulerForm_nonpos d e
  exact lt_of_le_of_ne hle fun h0 ↦ (hiff.mp h0).elim hd he

/-- Sufficient combinatorial condition for `IsNegativeEnoughEulerForm`: every vertex has at
least two loops and there is at least one arrow between every pair of distinct vertices. -/
theorem isNegativeEnoughEulerForm_of_card_hom (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)]
    (hloop : ∀ i : Q, 2 ≤ Fintype.card (i ⟶ i))
    (harrow : ∀ i j : Q, i ≠ j → 1 ≤ Fintype.card (i ⟶ j)) :
    IsNegativeEnoughEulerForm Q := by
  classical
  refine ⟨fun d e ↦ ?_⟩
  rw [TauCeti.eulerForm_eq_sum_card]
  dsimp only [Function.comp_apply]
  have hdiag : (∑ v : Q, (d v : ℤ) * (e v : ℤ)) =
      ∑ a : Q, ∑ b : Q, (if a = b then (1 : ℤ) else 0) * ((d a : ℤ) * (e b : ℤ)) :=
    Finset.sum_congr rfl fun a _ ↦ by simp [ite_mul, Finset.sum_ite_eq]
  have hdiff : (∑ v : Q, (d v : ℤ) * (e v : ℤ)) -
        ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * ((d a : ℤ) * (e b : ℤ)) =
      -∑ a : Q, ∑ b : Q,
        ((Fintype.card (a ⟶ b) : ℤ) - if a = b then 1 else 0) * ((d a : ℤ) * (e b : ℤ)) := by
    rw [hdiag, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hdiff]
  have hwt : ∀ a b : Q, (1 : ℤ) ≤ (Fintype.card (a ⟶ b) : ℤ) - if a = b then 1 else 0 := by
    intro a b
    rcases eq_or_ne a b with rfl | hab
    · have := hloop a; simp only [↓reduceIte]; omega
    · have := harrow a b hab; simp only [hab, ↓reduceIte, sub_zero]; omega
  have hbound : (∑ a : Q, ∑ b : Q, (d a : ℤ) * (e b : ℤ)) ≤
      ∑ a : Q, ∑ b : Q,
        ((Fintype.card (a ⟶ b) : ℤ) - if a = b then 1 else 0) * ((d a : ℤ) * (e b : ℤ)) :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      le_mul_of_one_le_left (by positivity) (hwt a b)
  have hnonneg : (0 : ℤ) ≤ ∑ a : Q, ∑ b : Q, (d a : ℤ) * (e b : ℤ) :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by positivity
  refine ⟨by linarith, ⟨fun h0 ↦ ?_, by rintro (rfl | rfl) <;> simp⟩⟩
  have hsum0 : (∑ a : Q, ∑ b : Q, (d a : ℤ) * (e b : ℤ)) = 0 := by linarith
  have hterm0 : ∀ a ∈ (Finset.univ : Finset Q), ∀ b ∈ (Finset.univ : Finset Q),
      (d a : ℤ) * (e b : ℤ) = 0 := fun a ha b hb ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ ↦ by positivity)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun a' _ ↦
        Finset.sum_nonneg fun b' _ ↦ by positivity)).mp hsum0 a ha) b hb
  by_cases hd : d = 0
  · exact Or.inl hd
  · right
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hd
    funext b
    rcases mul_eq_zero.mp (hterm0 a (Finset.mem_univ a) b (Finset.mem_univ b)) with hda | heb
    · exact False.elim (ha (Int.natCast_eq_zero.mp hda))
    · exact Int.natCast_eq_zero.mp heb

/-- Exact combinatorial characterization of `IsNegativeEnoughEulerForm`: a finite quiver has
negative-enough Euler form if and only if every vertex has at least two loops and there is at
least one arrow between every pair of distinct vertices. -/
theorem isNegativeEnoughEulerForm_iff_card_hom (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] :
    IsNegativeEnoughEulerForm Q ↔
      (∀ i : Q, 2 ≤ Fintype.card (i ⟶ i)) ∧
      (∀ i j : Q, i ≠ j → 1 ≤ Fintype.card (i ⟶ j)) := by
  classical
  refine ⟨fun hQ ↦ ?_, fun ⟨hloop, harrow⟩ ↦
    isNegativeEnoughEulerForm_of_card_hom Q hloop harrow⟩
  let s : Q → Q → ℕ := fun i ↦ Pi.single i 1
  have heval : ∀ i j : Q,
      TauCeti.eulerForm Q (Nat.cast ∘ s i) (Nat.cast ∘ s j) =
        (if i = j then (1 : ℤ) else 0) - (Fintype.card (i ⟶ j) : ℤ) := by
    intro i j
    rw [TauCeti.eulerForm_eq_sum_card]
    dsimp only [Function.comp_apply]
    have h1 : (∑ v : Q, (s i v : ℤ) * (s j v : ℤ)) = if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [s]
        · simp [s, hij]
      · intro v _ hvi; simp [s, Pi.single_eq_of_ne hvi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have h2 : (∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * ((s i a : ℤ) * (s j b : ℤ))) =
        (Fintype.card (i ⟶ j) : ℤ) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [s]
        · intro b _ hbj; simp [s, Pi.single_eq_of_ne hbj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · intro a _ hai
        exact Finset.sum_eq_zero fun b _ ↦ by simp [s, Pi.single_eq_of_ne hai]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [h1, h2]
  have hneg : ∀ i j : Q, TauCeti.eulerForm Q (Nat.cast ∘ s i) (Nat.cast ∘ s j) < 0 := by
    intro i j
    obtain ⟨hle, hiff⟩ := hQ.eulerForm_nonpos (s i) (s j)
    refine lt_of_le_of_ne hle fun h0 ↦ ?_
    rcases hiff.mp h0 with hi | hj
    · have := congr_fun hi i; simp [s] at this
    · have := congr_fun hj j; simp [s] at this
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hlt := hneg i i; rw [heval i i, ite_eq_left rfl] at hlt; omega
  · have hlt := hneg i j; rw [heval i j, ite_eq_right hij] at hlt; omega

/-- Concrete 2-vertex quiver with 2 loops at each vertex and 1 arrow in each direction between
distinct vertices, witnessing non-vacuity of `IsNegativeEnoughEulerForm`. -/
inductive TwoVertexNegQuiver : Type
  | v0
  | v1
  deriving DecidableEq

/-- `Fintype` instance on `TwoVertexNegQuiver`. -/
instance instFintypeTwoVertexNegQuiver : Fintype TwoVertexNegQuiver where
  elems := {.v0, .v1}
  complete x := by cases x <;> simp

/-- Quiver structure on `TwoVertexNegQuiver` with 2 loops per vertex and 1 arrow between distinct
vertices. -/
instance instQuiverTwoVertexNegQuiver : Quiver TwoVertexNegQuiver where
  Hom a b := Fin (if a = b then 2 else 1)

/-- Finite-arrow instance on `TwoVertexNegQuiver`. -/
instance instFintypeHomTwoVertexNegQuiver (a b : TwoVertexNegQuiver) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (Fin (if a = b then 2 else 1)))

/-- `TwoVertexNegQuiver` has negative-enough Euler form. -/
instance instIsNegativeEnoughEulerFormTwoVertexNegQuiver :
    IsNegativeEnoughEulerForm TwoVertexNegQuiver :=
  isNegativeEnoughEulerForm_of_card_hom TwoVertexNegQuiver
    (fun i ↦ by change 2 ≤ Fintype.card (Fin _); simp)
    (fun i j hij ↦ by change 1 ≤ Fintype.card (Fin _); simp [hij])

end NegativeEnoughEulerForm

/-! ### Generators, Borcherds–Cartan matrix, and presentation of $\mathfrak{g}_Q^{\mathrm{nil}}$ -/

section NilpotentKacDef

/-- Dimension vectors generating the nilpotent Kac–Moody Lie algebra of `Q` (Definition 3.1 of
`arXiv:2610.37207v1`): either a simple coordinate vector $\mathbf{s}_i$ at a loopless vertex `i`,
or a nonzero dimension vector $\mathbf{d}$ with strongly connected support satisfying
$\langle \mathbf{d}, \mathbf{s}_i \rangle \le 0$ and
$\langle \mathbf{s}_i, \mathbf{d} \rangle \le 0$ for all `i : Q`. -/
def NilpotentKacGen (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (d : Q → ℕ) : Prop :=
  let _ := Classical.decEq Q
  (∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
    ((Quiver.dimSupport d).Nonempty ∧ Quiver.IsStronglyConnectedOn Q (Quiver.dimSupport d) ∧
      ∀ i : Q,
        TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
        TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0)

/-- Definitional unfolding of `NilpotentKacGen`. -/
theorem nilpotentKacGen_def (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (d : Q → ℕ) :
    NilpotentKacGen Q d =
      (let _ := Classical.decEq Q
      (∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
        ((Quiver.dimSupport d).Nonempty ∧ Quiver.IsStronglyConnectedOn Q (Quiver.dimSupport d) ∧
          ∀ i : Q,
            TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
            TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0)) := by
  rw [NilpotentKacGen]

/-- Characterization of `NilpotentKacGen` with an explicit `[DecidableEq Q]` instance. -/
theorem nilpotentKacGen_iff {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    NilpotentKacGen Q d ↔
      (∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
        ((Quiver.dimSupport d).Nonempty ∧ Quiver.IsStronglyConnectedOn Q (Quiver.dimSupport d) ∧
          ∀ i : Q,
            TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
            TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0) := by
  rw [nilpotentKacGen_def]
  have hdec : Classical.decEq Q = ‹DecidableEq Q› := Subsingleton.elim _ _
  rw [hdec]

/-- Every simple coordinate vector at a loopless vertex generates `nilpotentKacLie`. -/
theorem nilpotentKacGen_single_of_isEmpty {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (i : Q) (hloop : IsEmpty (i ⟶ i)) :
    NilpotentKacGen Q (Pi.single i 1) :=
  (nilpotentKacGen_iff (Pi.single i 1)).mpr (Or.inl ⟨i, rfl, hloop⟩)

/-- Every generator of `nilpotentKacLie` is a nonzero dimension vector. -/
theorem nilpotentKacGen_ne_zero {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {d : Q → ℕ} (hd : NilpotentKacGen Q d) : d ≠ 0 := by
  classical
  rw [nilpotentKacGen_iff] at hd
  rcases hd with ⟨i, rfl, _⟩ | ⟨hne, _⟩
  · intro h0
    have := congrFun h0 i
    simp at this
  · exact Quiver.dimSupport_nonempty_iff.mp hne

/-- The symmetric Borcherds–Cartan matrix on the generators of `nilpotentKacLie`, given by the
symmetrized Euler form `(f, g) = ⟨f, g⟩ + ⟨g, f⟩`. -/
noncomputable def nilpotentKacCartan (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (f g : {d : Q → ℕ // NilpotentKacGen Q d}) : ℤ :=
  TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1)

/-- Definitional unfolding of `nilpotentKacCartan`. -/
theorem nilpotentKacCartan_def (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (f g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacCartan Q f g = TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) := by
  rw [nilpotentKacCartan]

section AlgebraicPresentation

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lieHom_map_ad_pow {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (x y : L) (n : ℕ) :
    f ((LieAlgebra.ad R L x ^ n) y) = (LieAlgebra.ad R L' (f x) ^ n) (f y) :=
  FreeLieAlgebra.ad_pow_map_hom f x y n

private theorem isHomogeneous_lieSpan {ι R L : Type*} [DecidableEq ι] [AddCommMonoid ι]
    [CommRing R] [LieRing L] [LieAlgebra R L] (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ]
    (S : Set L) (hS : ∀ x ∈ S, ∃ d, x ∈ ℒ d) :
    DirectSum.SetLike.IsHomogeneous ℒ (LieSubmodule.lieSpan R L S).toSubmodule := by
  classical
  intro d x hx
  change (DirectSum.decompose ℒ x d : L) ∈ LieSubmodule.lieSpan R L S
  revert d
  induction hx using LieSubmodule.lieSpan_induction with
  | mem x hx =>
    intro d
    obtain ⟨e, he⟩ := hS x hx
    by_cases hed : e = d
    · subst hed; rw [DirectSum.decompose_of_mem_same ℒ he]; exact LieSubmodule.subset_lieSpan hx
    · rw [DirectSum.decompose_of_mem_ne ℒ he hed]; exact (LieSubmodule.lieSpan R L S).zero_mem
  | zero => intro d; simp
  | add x y _ _ ihx ihy =>
    intro d
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact (LieSubmodule.lieSpan R L S).add_mem (ihx d) (ihy d)
  | smul r x _ ihx =>
    intro d
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
    exact (LieSubmodule.lieSpan R L S).smul_mem r (ihx d)
  | lie x y _ ihy =>
    intro d
    rw [← DirectSum.sum_support_decompose ℒ x, ← DirectSum.sum_support_decompose ℒ y]
    simp only [sum_lie, lie_sum, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
    refine (LieSubmodule.lieSpan R L S).sum_mem fun j _ ↦
      (LieSubmodule.lieSpan R L S).sum_mem fun i _ ↦ ?_
    set z : L := ⁅(DirectSum.decompose ℒ x i : L), (DirectSum.decompose ℒ y j : L)⁆
    have hz_mem : z ∈ LieSubmodule.lieSpan R L S := (LieSubmodule.lieSpan R L S).lie_mem (ihy j)
    have hz_deg : z ∈ ℒ (i + j) :=
      vadd_eq_add i j ▸
        SetLike.GradedBracket.bracket_mem (Submodule.coe_mem _) (Submodule.coe_mem _)
    by_cases hij : i + j = d
    · subst hij; rw [DirectSum.decompose_of_mem_same ℒ hz_deg]; exact hz_mem
    · rw [DirectSum.decompose_of_mem_ne ℒ hz_deg hij]; exact (LieSubmodule.lieSpan R L S).zero_mem

private theorem isInternal_quotient_pieces {ι R L L' : Type*} [DecidableEq ι] [AddCommMonoid ι]
    [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] (q : L →ₗ⁅R⁆ L')
    (hq : Function.Surjective q)
    (hI : DirectSum.SetLike.IsHomogeneous ℒ q.ker.toSubmodule) :
    DirectSum.IsInternal (fun d ↦ (ℒ d).map q.toLinearMap) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s y hy hsum d hd
    have hpre : ∀ e ∈ s, ∃ x ∈ ℒ e, q x = y e := fun e he ↦ by
      obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.mp (hy e he)
      exact ⟨x, hx, hxe⟩
    choose x hx_mem hx_eq using hpre
    let x' : ι → L := fun e ↦ if he : e ∈ s then x e he else 0
    have hx'_mem : ∀ e : ι, x' e ∈ ℒ e := fun e ↦ by
      dsimp only [x']; split_ifs with he
      · exact hx_mem e he
      · exact (ℒ e).zero_mem
    have hmk_sum : q (∑ e ∈ s, x' e) = 0 := by
      rw [map_sum]
      calc ∑ e ∈ s, q (x' e)
          = ∑ e ∈ s, y e := Finset.sum_congr rfl fun e he ↦ by
            dsimp only [x']; rw [dite_eq_left he, hx_eq e he]
        _ = 0 := hsum
    have hmemI : (∑ e ∈ s, x' e) ∈ q.ker := q.mem_ker.mpr hmk_sum
    have hdecI : (DirectSum.decompose ℒ (∑ e ∈ s, x' e) d : L) ∈ q.ker := hI d hmemI
    have hdec_eq : (DirectSum.decompose ℒ (∑ e ∈ s, x' e) d : L) = x' d := by
      rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
        Finset.sum_eq_single d]
      · exact DirectSum.decompose_of_mem_same ℒ (hx'_mem d)
      · intro e _ hed; exact DirectSum.decompose_of_mem_ne ℒ (hx'_mem e) hed
      · intro hnot; exact absurd hd hnot
    rw [hdec_eq] at hdecI
    dsimp only [x'] at hdecI
    rw [dite_eq_left hd] at hdecI
    rw [← hx_eq d hd]
    exact q.mem_ker.mp hdecI
  · rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal ℒ).submodule_iSup_eq_top,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hq

/-- Defining relators of the nilpotent Kac–Moody Lie algebra $\mathfrak{g}_Q^{\mathrm{nil}}$ over
`K` (Definition 3.1 of `arXiv:2610.37207v1`). -/
inductive nilpotentKacRelator (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d} → Prop
  | comm (f g : {d : Q → ℕ // NilpotentKacGen Q d})
      (hfg : TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0) :
      nilpotentKacRelator K Q ⁅FreeLieAlgebra.of K f, FreeLieAlgebra.of K g⁆
  | serre (i : Q) (hloop : IsEmpty (i ⟶ i)) (f : {d : Q → ℕ // NilpotentKacGen Q d})
      (hne : f.1 ≠ Pi.single i 1) :
      nilpotentKacRelator K Q
        ((LieAlgebra.ad K _ (FreeLieAlgebra.of K ⟨Pi.single i 1,
            nilpotentKacGen_single_of_isEmpty i hloop⟩) ^
          (1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
            (Nat.cast ∘ f.1)).toNat)
          (FreeLieAlgebra.of K f))

/-- The Lie ideal of the free Lie algebra generated by `nilpotentKacRelator`. -/
noncomputable def nilpotentKacIdeal (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    LieIdeal K (FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d}) :=
  LieSubmodule.lieSpan K _ {x | nilpotentKacRelator K Q x}

/-- Unfolding lemma for `nilpotentKacIdeal`. -/
theorem nilpotentKacIdeal_def (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    nilpotentKacIdeal K Q = LieSubmodule.lieSpan K _ {x | nilpotentKacRelator K Q x} := by
  rw [nilpotentKacIdeal]

/-- The positive part of the nilpotent Kac–Moody Lie algebra $\mathfrak{g}_Q^{\mathrm{nil}}$ of
a finite quiver `Q` over a field `K` (Definition 3.1 of `arXiv:2610.37207v1`). -/
def nilpotentKacLie (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] : Type _ :=
  FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d} ⧸ nilpotentKacIdeal K Q

/-- Lie ring structure on `nilpotentKacLie K Q`. -/
noncomputable instance instLieRingNilpotentKacLie (K : Type*) [Field K] (Q : Type*) [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    LieRing (nilpotentKacLie K Q) :=
  inferInstanceAs
    (LieRing (FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d} ⧸ nilpotentKacIdeal K Q))

/-- Lie algebra structure on `nilpotentKacLie K Q`. -/
noncomputable instance instLieAlgebraNilpotentKacLie (K : Type*) [Field K] (Q : Type*) [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    LieAlgebra K (nilpotentKacLie K Q) :=
  inferInstanceAs
    (LieAlgebra K (FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d} ⧸ nilpotentKacIdeal K Q))

/-- `Inhabited` instance on `nilpotentKacLie K Q`. -/
noncomputable instance instInhabitedNilpotentKacLie (K : Type*) [Field K] (Q : Type*) [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    Inhabited (nilpotentKacLie K Q) := ⟨0⟩

/-- The canonical quotient Lie homomorphism presenting `nilpotentKacLie K Q`. -/
noncomputable def nilpotentKacMk (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d} →ₗ⁅K⁆ nilpotentKacLie K Q :=
  LieIdeal.mkQ (nilpotentKacIdeal K Q)

/-- Surjectivity of `nilpotentKacMk K Q`. -/
theorem nilpotentKacMk_surjective (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    Function.Surjective (nilpotentKacMk K Q) := by
  rw [nilpotentKacMk]
  exact LieIdeal.surjective_mkQ (nilpotentKacIdeal K Q)

/-- Kernel of `nilpotentKacMk K Q` equals `nilpotentKacIdeal K Q`. -/
theorem nilpotentKacMk_ker (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    (nilpotentKacMk K Q).ker = nilpotentKacIdeal K Q := by
  rw [nilpotentKacMk]
  exact LieIdeal.mkQ_ker (nilpotentKacIdeal K Q)

/-- Canonical map sending each generator dimension vector to its class $e_{\mathbf{d}}$ in
`nilpotentKacLie K Q`. -/
noncomputable def nilpotentKacGenMap (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacLie K Q :=
  nilpotentKacMk K Q (FreeLieAlgebra.of K g)

/-- Unfolding lemma for `nilpotentKacGenMap`. -/
theorem nilpotentKacGenMap_def (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacGenMap K Q g = nilpotentKacMk K Q (FreeLieAlgebra.of K g) := by
  rw [nilpotentKacGenMap]

@[simp]
theorem nilpotentKacMk_of (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacMk K Q (FreeLieAlgebra.of K g) = nilpotentKacGenMap K Q g := by
  rw [nilpotentKacGenMap]

private theorem nilpotentKacIdeal_le_ker {K Q : Type*} [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : {d : Q → ℕ // NilpotentKacGen Q d} → L)
    (hcomm : ∀ f g : {d : Q → ℕ // NilpotentKacGen Q d},
      TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0 → ⁅φ f, φ g⁆ = 0)
    (hserre : ∀ (i : Q) (hloop : IsEmpty (i ⟶ i)) (f : {d : Q → ℕ // NilpotentKacGen Q d}),
      f.1 ≠ Pi.single i 1 →
      (LieAlgebra.ad K L (φ ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hloop⟩) ^
        (1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
          (Nat.cast ∘ f.1)).toNat)
        (φ f) = 0) :
    nilpotentKacIdeal K Q ≤ (FreeLieAlgebra.lift K φ).ker := by
  rw [nilpotentKacIdeal, LieSubmodule.lieSpan_le]
  intro x hx
  rw [SetLike.mem_coe, LieHom.mem_ker]
  cases hx with
  | comm f g hfg =>
    rw [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    exact hcomm f g hfg
  | serre i hloop f hne =>
    rw [lieHom_map_ad_pow, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    exact hserre i hloop f hne

/-- Universal property of `nilpotentKacLie`: any assignment on generators respecting the
commutation and Serre relations extends uniquely to a `K`-Lie algebra homomorphism out of
`nilpotentKacLie K Q`. -/
noncomputable def nilpotentKacLie.lift {K : Type*} [Field K] {Q : Type*} [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : {d : Q → ℕ // NilpotentKacGen Q d} → L)
    (hcomm : ∀ f g : {d : Q → ℕ // NilpotentKacGen Q d},
      TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0 → ⁅φ f, φ g⁆ = 0)
    (hserre : ∀ (i : Q) (hloop : IsEmpty (i ⟶ i)) (f : {d : Q → ℕ // NilpotentKacGen Q d}),
      f.1 ≠ Pi.single i 1 →
      (LieAlgebra.ad K L (φ ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hloop⟩) ^
        (1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
          (Nat.cast ∘ f.1)).toNat)
        (φ f) = 0) :
    nilpotentKacLie K Q →ₗ⁅K⁆ L :=
  LieIdeal.liftQ (nilpotentKacIdeal K Q) (FreeLieAlgebra.lift K φ)
    (nilpotentKacIdeal_le_ker φ hcomm hserre)

/-- Composing `nilpotentKacLie.lift` with `nilpotentKacMk` recovers `FreeLieAlgebra.lift`. -/
@[simp]
theorem nilpotentKacLie.lift_comp_mk {K : Type*} [Field K] {Q : Type*} [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : {d : Q → ℕ // NilpotentKacGen Q d} → L)
    (hcomm : ∀ f g : {d : Q → ℕ // NilpotentKacGen Q d},
      TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0 → ⁅φ f, φ g⁆ = 0)
    (hserre : ∀ (i : Q) (hloop : IsEmpty (i ⟶ i)) (f : {d : Q → ℕ // NilpotentKacGen Q d}),
      f.1 ≠ Pi.single i 1 →
      (LieAlgebra.ad K L (φ ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hloop⟩) ^
        (1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
          (Nat.cast ∘ f.1)).toNat)
        (φ f) = 0) :
    (nilpotentKacLie.lift φ hcomm hserre).comp (nilpotentKacMk K Q) = FreeLieAlgebra.lift K φ := by
  rw [nilpotentKacLie.lift, nilpotentKacMk]
  exact LieIdeal.liftQ_mkQ _ _ _

/-- Evaluating `nilpotentKacLie.lift` on a canonical generator yields `φ g`. -/
@[simp]
theorem nilpotentKacLie.lift_gen {K : Type*} [Field K] {Q : Type*} [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] {L : Type*} [LieRing L] [LieAlgebra K L]
    (φ : {d : Q → ℕ // NilpotentKacGen Q d} → L)
    (hcomm : ∀ f g : {d : Q → ℕ // NilpotentKacGen Q d},
      TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0 → ⁅φ f, φ g⁆ = 0)
    (hserre : ∀ (i : Q) (hloop : IsEmpty (i ⟶ i)) (f : {d : Q → ℕ // NilpotentKacGen Q d}),
      f.1 ≠ Pi.single i 1 →
      (LieAlgebra.ad K L (φ ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hloop⟩) ^
        (1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
          (Nat.cast ∘ f.1)).toNat)
        (φ f) = 0)
    (g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacLie.lift φ hcomm hserre (nilpotentKacGenMap K Q g) = φ g := by
  rw [nilpotentKacGenMap_def, ← LieHom.comp_apply, nilpotentKacLie.lift_comp_mk,
    FreeLieAlgebra.lift_of_apply]

private theorem nilpotentKacMk_eq_zero_of_mem {K : Type*} [Field K] {Q : Type*} [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {x : FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d}}
    (hx : x ∈ nilpotentKacIdeal K Q) : nilpotentKacMk K Q x = 0 := by
  rw [← LieHom.mem_ker, nilpotentKacMk_ker]
  exact hx

/-- Two Lie algebra homomorphisms out of `nilpotentKacLie K Q` agree if they agree on all canonical
generators. -/
@[ext]
theorem nilpotentKacLie.hom_ext {K : Type*} [Field K] {Q : Type*} [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] {L : Type*} [LieRing L] [LieAlgebra K L]
    {ψ₁ ψ₂ : nilpotentKacLie K Q →ₗ⁅K⁆ L}
    (h : ∀ g : {d : Q → ℕ // NilpotentKacGen Q d},
      ψ₁ (nilpotentKacGenMap K Q g) = ψ₂ (nilpotentKacGenMap K Q g)) : ψ₁ = ψ₂ := by
  ext y
  obtain ⟨x, rfl⟩ := nilpotentKacMk_surjective K Q y
  have hcomp : ψ₁.comp (nilpotentKacMk K Q) = ψ₂.comp (nilpotentKacMk K Q) :=
    FreeLieAlgebra.hom_ext fun g ↦ by
      simpa only [LieHom.comp_apply, nilpotentKacMk_of] using h g
  exact LieHom.congr_fun hcomp x

/-- Orthogonal generators commute in `nilpotentKacLie K Q`. -/
theorem lie_nilpotentKacGenMap_of_eq_zero {K : Type*} [Field K] {Q : Type*} [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {f g : {d : Q → ℕ // NilpotentKacGen Q d}}
    (hfg : TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0) :
    ⁅nilpotentKacGenMap K Q f, nilpotentKacGenMap K Q g⁆ = 0 := by
  rw [nilpotentKacGenMap_def, nilpotentKacGenMap_def, ← LieHom.map_lie]
  exact nilpotentKacMk_eq_zero_of_mem
    (LieSubmodule.subset_lieSpan (nilpotentKacRelator.comm f g hfg))

/-- Serre's relations hold on the generators of `nilpotentKacLie K Q`. -/
theorem ad_pow_nilpotentKacGenMap_eq_zero {K : Type*} [Field K] {Q : Type*} [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (i : Q) (hloop : IsEmpty (i ⟶ i))
    (f : {d : Q → ℕ // NilpotentKacGen Q d}) (hne : f.1 ≠ Pi.single i 1) :
    (LieAlgebra.ad K _ (nilpotentKacGenMap K Q ⟨Pi.single i 1,
        nilpotentKacGen_single_of_isEmpty i hloop⟩) ^
      (1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
        (Nat.cast ∘ f.1)).toNat)
      (nilpotentKacGenMap K Q f) = 0 := by
  rw [nilpotentKacGenMap_def, nilpotentKacGenMap_def, ← lieHom_map_ad_pow]
  exact nilpotentKacMk_eq_zero_of_mem
    (LieSubmodule.subset_lieSpan (nilpotentKacRelator.serre i hloop f hne))

/-- Every defining relator of `nilpotentKacLie K Q` is multi-degree homogeneous. -/
theorem nilpotentKacRelator_homogeneous (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {x : FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d}}
    (hx : nilpotentKacRelator K Q x) :
    ∃ d : Q → ℕ, x ∈ FreeLieAlgebra.weightedSubmodule K Subtype.val d := by
  cases hx with
  | comm f g _ =>
    exact ⟨f.1 + g.1, vadd_eq_add f.1 g.1 ▸ SetLike.GradedBracket.bracket_mem
      (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val f)
      (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val g)⟩
  | serre i hloop f _ =>
    exact ⟨(1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
        (Nat.cast ∘ f.1)).toNat • Pi.single i 1 + f.1,
      FreeLieAlgebra.ad_pow_mem_weightedSubmodule Subtype.val
        (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val
          ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hloop⟩)
        (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val f) _⟩

/-- The defining ideal `nilpotentKacIdeal K Q` is homogeneous with respect to the `Q → ℕ` grading.
-/
theorem isHomogeneous_nilpotentKacIdeal (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    DirectSum.SetLike.IsHomogeneous
      (FreeLieAlgebra.weightedSubmodule K
        (Subtype.val : {d : Q → ℕ // NilpotentKacGen Q d} → Q → ℕ))
      (nilpotentKacIdeal K Q).toSubmodule :=
  isHomogeneous_lieSpan _ _ fun _ hx ↦ nilpotentKacRelator_homogeneous K Q hx

/-- The multi-degree `d` graded piece $\mathfrak{g}_Q^{\mathrm{nil}}[\mathbf{d}]$ of
`nilpotentKacLie K Q`. -/
noncomputable def nilpotentKacGrade (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    Submodule K (nilpotentKacLie K Q) :=
  Submodule.map (nilpotentKacMk K Q).toLinearMap
    (FreeLieAlgebra.weightedSubmodule K
      (Subtype.val : {e : Q → ℕ // NilpotentKacGen Q e} → Q → ℕ) d)

/-- Definitional unfolding of `nilpotentKacGrade`. -/
theorem nilpotentKacGrade_def (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    nilpotentKacGrade K Q d = Submodule.map (nilpotentKacMk K Q).toLinearMap
      (FreeLieAlgebra.weightedSubmodule K Subtype.val d) := by
  rw [nilpotentKacGrade]

/-- Internal direct-sum decomposition of `nilpotentKacLie K Q` by multi-degree pieces
`nilpotentKacGrade K Q d`. -/
theorem nilpotentKacGrade_isInternal (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    DirectSum.IsInternal (nilpotentKacGrade K Q) :=
  isInternal_quotient_pieces
    (FreeLieAlgebra.weightedSubmodule K
      (Subtype.val : {e : Q → ℕ // NilpotentKacGen Q e} → Q → ℕ))
    (nilpotentKacMk K Q) (nilpotentKacMk_surjective K Q)
    (by rw [nilpotentKacMk_ker]; exact isHomogeneous_nilpotentKacIdeal K Q)

/-- Graded Lie algebra structure on `nilpotentKacLie K Q` over `Q → ℕ`. -/
noncomputable instance instGradedLieAlgebraNilpotentKacGrade (K : Type*) [Field K] (Q : Type*)
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    GradedLieAlgebra (nilpotentKacGrade K Q) where
  bracket_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨⁅x, y⁆, SetLike.GradedBracket.bracket_mem hx hy, ?_⟩
    exact LieHom.map_lie (nilpotentKacMk K Q) x y
  toDecomposition := (nilpotentKacGrade_isInternal K Q).chooseDecomposition

/-- Every `Q → ℕ`-graded piece of `nilpotentKacLie K Q` is finite-dimensional over `K`. -/
noncomputable instance finiteDimensional_nilpotentKacGrade (K : Type*) [Field K] (Q : Type*)
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    FiniteDimensional K (nilpotentKacGrade K Q d) := by
  have _ : FiniteDimensional K
      (FreeLieAlgebra.weightedSubmodule K
        (Subtype.val : {e : Q → ℕ // NilpotentKacGen Q e} → Q → ℕ) d) :=
    FreeLieAlgebra.finiteDimensional_weightedSubmodule K Subtype.val
      (fun g ↦ nilpotentKacGen_ne_zero g.2)
      (fun _ ↦ Finite.of_injective (fun _ ↦ ()) fun a b _ ↦
        Subtype.ext (Subtype.ext (a.2.trans b.2.symm))) d
  rw [nilpotentKacGrade_def]
  exact Module.Finite.map _ _

/-- Every canonical generator of `nilpotentKacLie K Q` lies in its own multi-degree piece. -/
theorem nilpotentKacGenMap_mem_grade (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacGenMap K Q g ∈ nilpotentKacGrade K Q g.1 :=
  Submodule.mem_map_of_mem (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val g)

/-- The zero-degree piece `nilpotentKacGrade K Q 0` vanishes. -/
@[simp]
theorem nilpotentKacGrade_zero (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    nilpotentKacGrade K Q 0 = ⊥ := by
  rw [nilpotentKacGrade_def,
    FreeLieAlgebra.weightedSubmodule_zero_eq_bot K Subtype.val
      (fun g ↦ nilpotentKacGen_ne_zero g.2),
    Submodule.map_bot]

end AlgebraicPresentation

/-! ### Conjecture 3.3 statements -/

section ConjectureStatements

/-- Conjecture 3.3 of `arXiv:2610.37207v1` specialized to a quiver `Q` and base field `K`:
for every dimension vector $\mathbf{d} : Q \to \mathbb{N}$,
$\dim_K \mathfrak{g}_Q^{\mathrm{nil}}[\mathbf{d}] = A_{\mathbf{d}}^{\mathrm{nil}}(0)$. -/
def NilpotentKacConjectureOn (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] : Prop :=
  ∀ d : Q → ℕ, (Module.finrank K (nilpotentKacGrade K Q d) : ℚ) = Quiver.nilpotentKacZeroVal Q d

/-- Unfolding lemma for `NilpotentKacConjectureOn`. -/
theorem nilpotentKacConjectureOn_def (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    NilpotentKacConjectureOn K Q =
      ∀ d : Q → ℕ,
        (Module.finrank K (nilpotentKacGrade K Q d) : ℚ) = Quiver.nilpotentKacZeroVal Q d := by
  rw [NilpotentKacConjectureOn]

/-- Global statement of Conjecture 3.3 of `arXiv:2610.37207v1` over `ℂ`: for every finite quiver
`Q` and every dimension vector `d`,
$\dim_{\mathbb{C}} \mathfrak{g}_Q^{\mathrm{nil}}[\mathbf{d}] =
A_{\mathbf{d}}^{\mathrm{nil}}(0)$. -/
def NilpotentKacConjecture : Prop :=
  ∀ (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)],
    let _ := Classical.decEq Q
    NilpotentKacConjectureOn ℂ Q

/-- Unfolding lemma for `NilpotentKacConjecture`. -/
theorem nilpotentKacConjecture_def :
    NilpotentKacConjecture =
      ∀ (Q : Type) [Quiver.{0} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)],
        let _ := Classical.decEq Q
        NilpotentKacConjectureOn ℂ Q := by
  rw [NilpotentKacConjecture]

end ConjectureStatements

end NilpotentKacDef

end Papers.arxiv_2610_37207
