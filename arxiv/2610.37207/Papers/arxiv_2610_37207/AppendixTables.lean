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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2610_37207.Defs
public import Papers.arxiv_2610_37207.NegativeEnoughMain
public import Papers.arxiv_2610_37207.NilpotentKacAlgebra
public import Papers.arxiv_2610_37207.NilpotentPolynomial

import PaperLib.RepresentationTheory.Quiver.LooplessKacSeries
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix Computational Verifications for `arXiv:2610.37207`

Formalizes Section 7 (Appendix — Tables 1, 2, 3, 4, and 5) of Lydia Gösmann,
*"A nilpotent version of the first Kac conjecture"* (`arXiv:2610.37207v1`):

1. **Adjacency-matrix quivers (`MatrixQuiver`, `OneLoopQuiver`)**:
   Constructs finite quivers from `ℕ`-valued adjacency matrices `A : Matrix (Fin n) (Fin n) ℕ`
   together with `Fintype`, `DecidableEq`, and arrow-cardinality API.
2. **Table 1 (`tab:1vtx`, one-vertex quivers `[0]`, `[1]`, `[2]`, `[3]`, `[4]`, `[5]`)**:
   - Column `[0]` (`m = 0`): proves `Module.finrank K (nilpotentKacGrade ...)` equals
     `if d = 1 then 1 else 0` for all `d : ℕ`, plus `Quiver.nilpotentKacZeroVal` at `d = 0, 1`.
   - Column `[1]` (`m = 1`): proves `Module.finrank K (nilpotentKacGrade ...)` equals
     `if d = 0 then 0 else 1` for all `d : ℕ` via abelian Lie bracket vanishing, plus
     `Quiver.nilpotentKacZeroVal` at `d = 0, 1`.
   - Columns `[2]`, `[3]`, `[4]`, `[5]` (`m ≥ 2`): proves `IsNegativeEnoughEulerForm` for all
     `2 ≤ m` and evaluates `FreeLieAlgebra.lyndonDimSum`, `Quiver.nilpotentKacZeroVal`, and
     `Module.finrank K (nilpotentKacGrade ...)` across `d ∈ {0, ..., 10}`, matching
     `0, 1, 1, 2, 3, 6, 9, 18, 30, 56, 99`.
3. **Multi-vertex witnesses (Tables 2, 3, 4, 5)**:
   - Table 2: negative-enough $Q_{16} = \left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$
     at degrees up to `(2, 2)`, and cycle-free $A_2$ quiver
     $Q_9 = \left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$ across all dimension vectors
     on the Lie side and at `(0,0), (1,0), (0,1)` on the constant-term side.
   - Table 3: negative-enough 3-vertex quiver $Q_9$ at `(1, 1, 1) ↦ 6` and `(2, 1, 1) ↦ 16`.
   - Tables 4 & 5: disconnected-component quivers $Q_4$ (4 vertices) and $Q_1$ (5 vertices),
     verifying vanishing (`0`) on mixed supports `(1, 1, 1, 1)` and `(1, 1, 1, 1, 1)`.
-/

public section

open scoped BigOperators DirectSum Matrix

namespace Papers.arxiv_2610_37207

/-! ### Parameterized adjacency-matrix quiver carrier -/

section MatrixQuiverCarrier

/-- Finite quiver with vertex set `Fin n` and `A i j` arrows from `i` to `j`. -/
@[expose]
def MatrixQuiver {n : ℕ} (_A : Matrix (Fin n) (Fin n) ℕ) : Type := Fin n

/-- `Fintype` instance on `MatrixQuiver A`. -/
instance instFintypeMatrixQuiver {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    Fintype (MatrixQuiver A) :=
  inferInstanceAs (Fintype (Fin n))

/-- `DecidableEq` instance on `MatrixQuiver A`. -/
instance instDecidableEqMatrixQuiver {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    DecidableEq (MatrixQuiver A) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- `OfNat` instance on `MatrixQuiver A` for positive vertex count `n + 1`. -/
instance instOfNatMatrixQuiver {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (k : ℕ) :
    OfNat (MatrixQuiver A) k :=
  inferInstanceAs (OfNat (Fin (n + 1)) k)

/-- Quiver structure on `MatrixQuiver A` with `Hom i j := Fin (A i j)`. -/
instance instQuiverMatrixQuiver {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    Quiver (MatrixQuiver A) where
  Hom i j := Fin (A i j)

/-- Finite-arrow instance on `MatrixQuiver A`. -/
instance instFintypeHomMatrixQuiver {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (a b : MatrixQuiver A) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (Fin (A a b)))

/-- Any one-vertex matrix quiver has a `Unique` vertex type. -/
instance instUniqueMatrixQuiverOne (A : Matrix (Fin 1) (Fin 1) ℕ) :
    Unique (MatrixQuiver A) :=
  inferInstanceAs (Unique (Fin 1))

/-- The number of arrows from `i` to `j` in `MatrixQuiver A` is `A i j`. -/
@[simp]
theorem card_hom_matrixQuiver {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i j : MatrixQuiver A) :
    Fintype.card (i ⟶ j) = A i j := by
  exact Fintype.card_fin (A i j)

/-- One-vertex quiver with `m` loops (`[m]` in Table 1). -/
abbrev OneLoopQuiver (m : ℕ) : Type := MatrixQuiver !![m]

/-- Every hom-set in `OneLoopQuiver m` has cardinality `m`. -/
theorem card_hom_oneLoopQuiver (m : ℕ) (i j : OneLoopQuiver m) :
    Fintype.card (i ⟶ j) = m := by
  fin_cases i; fin_cases j
  exact Fintype.card_fin m

end MatrixQuiverCarrier

/-! ### General combinatorial and Lie-algebraic reduction helpers -/

section ReductionHelpers

private lemma univ_eq_singleton_default (Q : Type*) [Fintype Q] [Unique Q] :
    (Finset.univ : Finset Q) = {default} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ default, fun x _ ↦ Unique.eq_default x⟩

private lemma lyndonDimSum_comp_equiv {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (e : Q₁ ≃ Q₂) (d : Q₂ → ℕ) :
    FreeLieAlgebra.lyndonDimSum Q₁ (d ∘ e) = FreeLieAlgebra.lyndonDimSum Q₂ d := by
  rw [FreeLieAlgebra.lyndonDimSum_def, FreeLieAlgebra.lyndonDimSum_def]
  have hgcd : Finset.univ.gcd (d ∘ e) = Finset.univ.gcd d := by
    refine dvd_antisymm
      (Finset.dvd_gcd fun i _ ↦ by
        simpa using Finset.gcd_dvd (f := d ∘ e) (Finset.mem_univ (e.symm i)))
      (Finset.dvd_gcd fun i _ ↦ Finset.gcd_dvd (f := d) (Finset.mem_univ (e i)))
  rw [hgcd]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  have hsum : (∑ i : Q₁, (d ∘ e) i / r) = ∑ i : Q₂, d i / r :=
    Equiv.sum_comp e (fun i : Q₂ ↦ d i / r)
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact Equiv.prod_comp e (fun i : Q₂ ↦ ((d i / r + j - 1).choose (j - 1) : ℚ))

private lemma lyndonDimSum_unique_eq_punit (Q : Type*) [Fintype Q] [Unique Q] (d : ℕ) :
    FreeLieAlgebra.lyndonDimSum Q (fun _ ↦ d) =
      FreeLieAlgebra.lyndonDimSum PUnit.{1} (fun _ ↦ d) :=
  lyndonDimSum_comp_equiv
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ default
      left_inv := fun x ↦ (Unique.eq_default x).symm
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ d)

private lemma lyndonDimSum_eq_subtype {Q : Type*} [Fintype Q] (S : Set Q)
    [DecidablePred (· ∈ S)] {d : Q → ℕ} (hd : ∀ i : Q, i ∉ S → d i = 0) :
    FreeLieAlgebra.lyndonDimSum Q d = FreeLieAlgebra.lyndonDimSum S (fun x ↦ d x.val) := by
  rw [FreeLieAlgebra.lyndonDimSum_def, FreeLieAlgebra.lyndonDimSum_def]
  have hgcd : Finset.univ.gcd d = Finset.univ.gcd (fun x : S ↦ d x.val) := by
    refine dvd_antisymm
      (Finset.dvd_gcd fun x _ ↦ Finset.gcd_dvd (f := d) (Finset.mem_univ x.val))
      (Finset.dvd_gcd fun i _ ↦ ?_)
    by_cases hi : i ∈ S
    · exact Finset.gcd_dvd (f := fun x : S ↦ d x.val) (Finset.mem_univ ⟨i, hi⟩)
    · simp [hd i hi]
  rw [hgcd]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  have hsum : (∑ i : Q, d i / r) = ∑ x : S, d x.val / r := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) (fun i ↦ d i / r)]
    have h0 : (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), d i / r) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hd i hi]
    rw [h0, add_zero]
    symm
    refine Finset.sum_nbij Subtype.val
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)
    (fun i ↦ ((d i / r + j - 1).choose (j - 1) : ℚ))]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ S),
      ((d i / r + j - 1).choose (j - 1) : ℚ)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hd i hi]
  rw [h1, mul_one]
  symm
  refine Finset.prod_nbij Subtype.val
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma path_stay_in_component {Q : Type*} [Quiver Q] (S₁ S₂ : Set Q)
    (hunion : ∀ i : Q, i ∈ S₁ ∨ i ∈ S₂)
    (hno : ∀ a ∈ S₁, ∀ b ∈ S₂, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a)) :
    ∀ {a b : Q}, Quiver.Path a b → a ∈ S₁ → b ∈ S₁
  | _, _, .nil, ha => ha
  | _, _, .cons p e, ha => by
    have hm := path_stay_in_component S₁ S₂ hunion hno p ha
    rcases hunion _ with hb | hb
    · exact hb
    · exact False.elim ((hno _ hm _ hb).1.false e)

private lemma gen_supported_in_component {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (S₁ S₂ : Set Q)
    (hunion : ∀ i : Q, i ∈ S₁ ∨ i ∈ S₂) (hdisj : Disjoint S₁ S₂)
    (hno : ∀ a ∈ S₁, ∀ b ∈ S₂, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a))
    (g : {e : Q → ℕ // NilpotentKacGen Q e}) :
    (∀ i ∈ S₂, g.1 i = 0) ∨ (∀ i ∈ S₁, g.1 i = 0) := by
  classical
  rcases (nilpotentKacGen_iff g.1).mp g.2 with ⟨i, hi, _⟩ | ⟨⟨i, hi⟩, hsc, _⟩
  · rcases hunion i with hi1 | hi2
    · exact Or.inl fun j hj2 ↦ by
        have hji : j ≠ i := fun h ↦ Set.disjoint_left.mp hdisj hi1 (h ▸ hj2)
        rw [hi, Pi.single_eq_of_ne hji]
    · exact Or.inr fun j hj1 ↦ by
        have hji : j ≠ i := fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hj1) hi2
        rw [hi, Pi.single_eq_of_ne hji]
  · rw [Quiver.isStronglyConnectedOn_iff_exists_path] at hsc
    rcases hunion i with hi1 | hi2
    · refine Or.inl fun j hj2 ↦ ?_
      by_contra hgj
      obtain ⟨p, _⟩ := hsc i hi j (Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hgj))
      exact Set.disjoint_left.mp hdisj (path_stay_in_component S₁ S₂ hunion hno p hi1) hj2
    · refine Or.inr fun j hj1 ↦ ?_
      by_contra hgj
      obtain ⟨p, _⟩ := hsc i hi j (Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hgj))
      have hunion' : ∀ v : Q, v ∈ S₂ ∨ v ∈ S₁ := fun v ↦ (hunion v).symm
      have hno' : ∀ a ∈ S₂, ∀ b ∈ S₁, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a) :=
        fun a ha b hb ↦ ⟨(hno b hb a ha).2, (hno b hb a ha).1⟩
      exact Set.disjoint_left.mp hdisj hj1 (path_stay_in_component S₂ S₁ hunion' hno' p hi2)

private lemma eulerForm_eq_zero_of_disjoint_support {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (S₁ S₂ : Set Q)
    (hunion : ∀ i : Q, i ∈ S₁ ∨ i ∈ S₂)
    (hno : ∀ a ∈ S₁, ∀ b ∈ S₂, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a))
    {u v : Q → ℕ} (hu : ∀ i ∈ S₂, u i = 0) (hv : ∀ i ∈ S₁, v i = 0) :
    TauCeti.eulerForm Q (Nat.cast ∘ u) (Nat.cast ∘ v) = 0 := by
  rw [TauCeti.eulerForm_eq_sum_card]
  dsimp only [Function.comp_apply]
  have hdiag : (∑ i : Q, (u i : ℤ) * (v i : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rcases hunion i with hi1 | hi2
      · simp [hv i hi1]
      · simp [hu i hi2]
  have harr : (∑ a : Q, ∑ b : Q,
      (Fintype.card (a ⟶ b) : ℤ) * ((u a : ℤ) * (v b : ℤ))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      rcases hunion a with ha1 | ha2
      · rcases hunion b with hb1 | hb2
        · simp [hv b hb1]
        · have hcard : Fintype.card (a ⟶ b) = 0 :=
            Fintype.card_eq_zero_iff.mpr (hno a ha1 b hb2).1
          simp [hcard]
      · simp [hu a ha2]
  rw [hdiag, harr, sub_zero]

private lemma titsPolarForm_eq_zero_of_disjoint_support {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (S₁ S₂ : Set Q)
    (hunion : ∀ i : Q, i ∈ S₁ ∨ i ∈ S₂)
    (hno : ∀ a ∈ S₁, ∀ b ∈ S₂, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a))
    {f g : Q → ℕ} (hf : ∀ i ∈ S₂, f i = 0) (hg : ∀ i ∈ S₁, g i = 0) :
    TauCeti.titsPolarForm Q (Nat.cast ∘ f) (Nat.cast ∘ g) = 0 := by
  have hunion' : ∀ i : Q, i ∈ S₂ ∨ i ∈ S₁ := fun i ↦ (hunion i).symm
  have hno' : ∀ a ∈ S₂, ∀ b ∈ S₁, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a) :=
    fun a ha b hb ↦ ⟨(hno b hb a ha).2, (hno b hb a ha).1⟩
  rw [TauCeti.titsPolarForm_def,
    eulerForm_eq_zero_of_disjoint_support S₁ S₂ hunion hno hf hg,
    eulerForm_eq_zero_of_disjoint_support S₂ S₁ hunion' hno' hg hf, add_zero]

/-- When a quiver splits into two disconnected vertex sets `S₁, S₂`, every graded piece of
`nilpotentKacLie` whose dimension vector meets both `S₁` and `S₂` vanishes. -/
theorem nilpotentKacGrade_eq_bot_of_disconnected_support (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (S₁ S₂ : Set Q)
    (hunion : ∀ i : Q, i ∈ S₁ ∨ i ∈ S₂) (hdisj : Disjoint S₁ S₂)
    (hno : ∀ a ∈ S₁, ∀ b ∈ S₂, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a))
    {d : Q → ℕ} (hd₁ : ∃ i ∈ S₁, d i ≠ 0) (hd₂ : ∃ j ∈ S₂, d j ≠ 0) :
    nilpotentKacGrade K Q d = ⊥ := by
  let L₁ : LieSubalgebra K (nilpotentKacLie K Q) :=
    LieSubalgebra.lieSpan K _ {nilpotentKacGenMap K Q g | (g) (_ : ∀ i ∈ S₂, g.1 i = 0)}
  let L₂ : LieSubalgebra K (nilpotentKacLie K Q) :=
    LieSubalgebra.lieSpan K _ {nilpotentKacGenMap K Q g | (g) (_ : ∀ i ∈ S₁, g.1 i = 0)}
  have hcomm_L : ∀ x ∈ L₁, ∀ y ∈ L₂, ⁅x, y⁆ = 0 := by
    intro x hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      rcases hx with ⟨f, hf, rfl⟩
      intro y hy
      induction hy using LieSubalgebra.lieSpan_induction with
      | mem y hy =>
        rcases hy with ⟨g, hg, rfl⟩
        exact lie_nilpotentKacGenMap_of_eq_zero
          (titsPolarForm_eq_zero_of_disjoint_support S₁ S₂ hunion hno hf hg)
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, add_zero]
      | smul r y _ ih => rw [lie_smul, ih, smul_zero]
      | lie y₁ y₂ _ _ ih₁ ih₂ =>
        have hjac := lie_jacobi y₁ y₂ (nilpotentKacGenMap K Q f)
        rw [← lie_skew y₂ (nilpotentKacGenMap K Q f), ih₂, neg_zero, lie_zero, zero_add,
          ih₁, lie_zero, zero_add] at hjac
        exact hjac
    | zero => intro y _; simp
    | add x₁ x₂ _ _ ih₁ ih₂ => intro y hy; rw [add_lie, ih₁ y hy, ih₂ y hy, add_zero]
    | smul r x _ ih => intro y hy; rw [smul_lie, ih y hy, smul_zero]
    | lie x₁ x₂ _ _ ih₁ ih₂ =>
      intro y hy
      have hjac := lie_jacobi x₁ x₂ y
      rw [ih₂ y hy, lie_zero, zero_add, ← lie_skew y x₁, ih₁ y hy, neg_zero, lie_zero,
        zero_add] at hjac
      rw [← lie_skew]
      exact neg_eq_zero.mpr hjac
  have hword : ∀ w : FreeMagma {e : Q → ℕ // NilpotentKacGen Q e},
      ((∀ i ∈ S₂, FreeLieAlgebra.wordWeight Subtype.val w i = 0) ∧
        nilpotentKacMk K Q (TauCeti.FreeLieAlgebra.word K w) ∈ L₁) ∨
      ((∀ i ∈ S₁, FreeLieAlgebra.wordWeight Subtype.val w i = 0) ∧
        nilpotentKacMk K Q (TauCeti.FreeLieAlgebra.word K w) ∈ L₂) ∨
      nilpotentKacMk K Q (TauCeti.FreeLieAlgebra.word K w) = 0 := by
    intro w
    induction w with
    | ih1 g =>
      rcases gen_supported_in_component S₁ S₂ hunion hdisj hno g with hg1 | hg2
      · refine Or.inl ⟨fun i hi ↦ ?_, ?_⟩
        · rw [FreeLieAlgebra.wordWeight_of]; exact hg1 i hi
        · rw [TauCeti.FreeLieAlgebra.word_of, nilpotentKacMk_of]
          exact LieSubalgebra.subset_lieSpan ⟨g, hg1, rfl⟩
      · refine Or.inr (Or.inl ⟨fun i hi ↦ ?_, ?_⟩)
        · rw [FreeLieAlgebra.wordWeight_of]; exact hg2 i hi
        · rw [TauCeti.FreeLieAlgebra.word_of, nilpotentKacMk_of]
          exact LieSubalgebra.subset_lieSpan ⟨g, hg2, rfl⟩
    | ih2 u v ihu ihv =>
      rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie]
      rcases ihu with ⟨hu1, hLu⟩ | ⟨hu2, hLu⟩ | hu0
      · rcases ihv with ⟨hv1, hLv⟩ | ⟨hv2, hLv⟩ | hv0
        · refine Or.inl ⟨fun i hi ↦ ?_, L₁.lie_mem hLu hLv⟩
          rw [FreeLieAlgebra.wordWeight_mul, Pi.add_apply, hu1 i hi, hv1 i hi]
        · exact Or.inr (Or.inr (hcomm_L _ hLu _ hLv))
        · exact Or.inr (Or.inr (by rw [hv0, lie_zero]))
      · rcases ihv with ⟨hv1, hLv⟩ | ⟨hv2, hLv⟩ | hv0
        · exact Or.inr (Or.inr (by rw [← lie_skew]; exact neg_eq_zero.mpr (hcomm_L _ hLv _ hLu)))
        · refine Or.inr (Or.inl ⟨fun i hi ↦ ?_, L₂.lie_mem hLu hLv⟩)
          rw [FreeLieAlgebra.wordWeight_mul, Pi.add_apply, hu2 i hi, hv2 i hi]
        · exact Or.inr (Or.inr (by rw [hv0, lie_zero]))
      · exact Or.inr (Or.inr (by rw [hu0, zero_lie]))
  rw [nilpotentKacGrade_def, FreeLieAlgebra.weightedSubmodule_def, Submodule.map_span,
    Submodule.span_eq_bot]
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rcases hword w with ⟨hw1, _⟩ | ⟨hw2, _⟩ | h0
  · obtain ⟨j, hj2, hdj⟩ := hd₂
    exact False.elim (hdj (hw ▸ hw1 j hj2))
  · obtain ⟨i, hi1, hdi⟩ := hd₁
    exact False.elim (hdi (hw ▸ hw2 i hi1))
  · exact h0

/-- When a quiver splits into two disconnected components `S₁, S₂`, every graded piece of
`nilpotentKacLie` meeting both `S₁` and `S₂` has dimension `0`. -/
theorem finrank_nilpotentKacGrade_eq_zero_of_disconnected_support (K Q : Type*) [Field K]
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] (S₁ S₂ : Set Q)
    (hunion : ∀ i : Q, i ∈ S₁ ∨ i ∈ S₂) (hdisj : Disjoint S₁ S₂)
    (hno : ∀ a ∈ S₁, ∀ b ∈ S₂, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a))
    {d : Q → ℕ} (hd₁ : ∃ i ∈ S₁, d i ≠ 0) (hd₂ : ∃ j ∈ S₂, d j ≠ 0) :
    Module.finrank K (nilpotentKacGrade K Q d) = 0 := by
  rw [nilpotentKacGrade_eq_bot_of_disconnected_support K Q S₁ S₂ hunion hdisj hno hd₁ hd₂,
    finrank_bot]

end ReductionHelpers

/-! ### Table 1: One-vertex quivers `[0]`, `[1]`, and `[m]` (`m ≥ 2`) -/

section TableOne

private lemma const_eq_single_of_unique {Q : Type*} [Unique Q] [DecidableEq Q] (c : ℕ) :
    (fun _ : Q ↦ c) = Pi.single default c := by
  funext x
  rw [Unique.eq_default x, Pi.single_eq_same]

/-- Column `[0]` of Table 1 (Lie side) for any one-vertex loopless quiver:
`Module.finrank K (nilpotentKacGrade K Q (fun _ ↦ d)) = if d = 1 then 1 else 0` for all `d : ℕ`.
-/
theorem finrank_nilpotentKacGrade_of_unique_isEmpty (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [Unique Q] [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)]
    (d : ℕ) :
    Module.finrank K (nilpotentKacGrade K Q (fun _ ↦ d)) = if d = 1 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : (fun _ : Q ↦ (0 : ℕ)) = 0 := rfl
    rw [h0, finrank_nilpotentKacGrade_zero, ite_eq_right Nat.zero_ne_one]
  · rcases eq_or_ne d 1 with rfl | hd1
    · rw [const_eq_single_of_unique 1, finrank_nilpotentKacGrade_single, ite_eq_left rfl]
    · have hd2 : 2 ≤ (fun _ : Q ↦ d) default := by dsimp only; omega
      have hbot := nilpotentKacGrade_eq_bot_of_unique_isEmpty K Q (d := fun _ ↦ d) hd2
      rw [hbot, finrank_bot, ite_eq_right hd1]

/-- **Conjecture 3.3 for one-vertex loopless quivers**: for any `[Unique Q]` quiver with no arrows
and every dimension vector `d : Q → ℕ`, the graded Lie dimension equals `Quiver.nilpotentKacZeroVal`
(namely `1` if `d default = 1` and `0` otherwise). -/
theorem nilpotentKacConjectureOn_of_unique_isEmpty (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [Unique Q] [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] :
    NilpotentKacConjectureOn K Q := by
  rw [nilpotentKacConjectureOn_def]
  intro d
  have hd : d = fun _ : Q ↦ d default := funext fun i ↦ by rw [Unique.eq_default i]
  have hzero : Quiver.nilpotentKacZeroVal Q d = if d default = 1 then 1 else 0 := by
    convert Quiver.nilpotentKacZeroVal_of_unique_isEmpty Q d
  rw [hzero, hd, finrank_nilpotentKacGrade_of_unique_isEmpty]
  split_ifs <;> simp

/-- Complete Column `[0]` verification for `OneLoopQuiver 0`: both the graded Lie dimension and
`Quiver.nilpotentKacZeroVal` equal `if d = 1 then 1 else 0` for all `d : ℕ`
(in particular `[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]` for `d ≤ 10`). -/
theorem table_1_col_zero_witness (K : Type*) [Field K] :
    NilpotentKacConjectureOn K (OneLoopQuiver 0) ∧
    (∀ d : ℕ,
      Module.finrank K (nilpotentKacGrade K (OneLoopQuiver 0) (fun _ ↦ d)) =
        if d = 1 then 1 else 0) ∧
    (∀ d : ℕ,
      Quiver.nilpotentKacZeroVal (OneLoopQuiver 0) (fun _ ↦ d) =
        if d = 1 then 1 else 0) := by
  have hempty : ∀ a b : OneLoopQuiver 0, IsEmpty (a ⟶ b) := fun a b ↦
    Fintype.card_eq_zero_iff.mp (card_hom_oneLoopQuiver 0 a b)
  exact ⟨nilpotentKacConjectureOn_of_unique_isEmpty K (OneLoopQuiver 0),
    fun d ↦ finrank_nilpotentKacGrade_of_unique_isEmpty K (OneLoopQuiver 0) d,
    fun d ↦ by convert Quiver.nilpotentKacZeroVal_of_unique_isEmpty (OneLoopQuiver 0) (fun _ ↦ d)⟩

private lemma bracket_word_eq_zero_of_gen_comm {K G L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L]
    (f : FreeLieAlgebra K G →ₗ⁅K⁆ L)
    (hcomm : ∀ a b : G, ⁅f (FreeLieAlgebra.of K a), f (FreeLieAlgebra.of K b)⁆ = 0)
    (u v : FreeMagma G) :
    ⁅f (TauCeti.FreeLieAlgebra.word K u), f (TauCeti.FreeLieAlgebra.word K v)⁆ = 0 := by
  induction u generalizing v with
  | ih1 a =>
    induction v with
    | ih1 b =>
      simp only [TauCeti.FreeLieAlgebra.word_of]
      exact hcomm a b
    | ih2 v₁ v₂ ihv₁ ihv₂ =>
      rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie]
      have hjac := lie_jacobi (f (TauCeti.FreeLieAlgebra.word K (.of a)))
        (f (TauCeti.FreeLieAlgebra.word K v₁)) (f (TauCeti.FreeLieAlgebra.word K v₂))
      rw [ihv₁, lie_zero, add_zero,
        ← lie_skew (f (TauCeti.FreeLieAlgebra.word K v₂))
          (f (TauCeti.FreeLieAlgebra.word K (.of a))),
        ihv₂, neg_zero, lie_zero, add_zero] at hjac
      exact hjac
  | ih2 u₁ u₂ ihu₁ ihu₂ =>
    rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie]
    have hjac := lie_jacobi (f (TauCeti.FreeLieAlgebra.word K u₁))
      (f (TauCeti.FreeLieAlgebra.word K u₂)) (f (TauCeti.FreeLieAlgebra.word K v))
    rw [ihu₂ v, lie_zero, zero_add,
      ← lie_skew (f (TauCeti.FreeLieAlgebra.word K v)) (f (TauCeti.FreeLieAlgebra.word K u₁)),
      ihu₁ v, neg_zero, lie_zero, zero_add] at hjac
    rw [← lie_skew]
    exact neg_eq_zero.mpr hjac

/-- Column `[1]` of Table 1 (Lie side) for any one-vertex one-loop quiver: the graded piece in
degree `d` has dimension `0` for `d = 0` and `1` for every `d ≥ 1`. -/
theorem finrank_nilpotentKacGrade_of_unique_one_loop (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [Unique Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hloop : Fintype.card ((default : Q) ⟶ default) = 1) (d : ℕ) :
    Module.finrank K (nilpotentKacGrade K Q (fun _ ↦ d)) = if d = 0 then 0 else 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · have h0 : (fun _ : Q ↦ (0 : ℕ)) = 0 := rfl
    rw [h0, finrank_nilpotentKacGrade_zero, ite_eq_left rfl]
  · rw [ite_eq_right hd]
    have hnotempty : ∀ i : Q, ¬ IsEmpty (i ⟶ i) := fun i h ↦ by
      rw [Unique.eq_default i] at h
      have := Fintype.card_eq_zero_iff.mpr h
      omega
    have hgen : NilpotentKacGen Q (fun _ ↦ d) := by
      rw [nilpotentKacGen_iff]
      refine Or.inr ⟨⟨default, Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hd)⟩, ?_, ?_⟩
      · rw [show Quiver.dimSupport (fun _ : Q ↦ d) = {default} from
          Set.ext fun i ↦ ⟨fun _ ↦ Unique.eq_default i, fun hi ↦ hi ▸
            Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hd)⟩]
        exact Quiver.isStronglyConnectedOn_singleton Q default
      · intro i
        rw [Unique.eq_default i, TauCeti.eulerForm_eq_sum_card, univ_eq_singleton_default Q]
        simp [hloop]
    let g₀ : {e : Q → ℕ // NilpotentKacGen Q e} := ⟨fun _ ↦ d, hgen⟩
    have hne0 : nilpotentKacGenMap K Q g₀ ≠ 0 := by
      let _ : LieRing K := LieRing.ofAssociativeRing
      let _ : LieAlgebra K K := LieAlgebra.ofAssociativeAlgebra
      have hlie : ∀ a b : K, ⁅a, b⁆ = 0 := fun a b ↦ sub_eq_zero.mpr (mul_comm a b)
      let ψ : nilpotentKacLie K Q →ₗ⁅K⁆ K :=
        nilpotentKacLie.lift (fun _ ↦ (1 : K)) (fun _ _ _ ↦ hlie _ _)
          (fun i hi _ _ ↦ False.elim (hnotempty i hi))
      intro h0
      have := congrArg ψ h0
      rw [nilpotentKacLie.lift_gen, map_zero] at this
      exact one_ne_zero this
    have hspan : nilpotentKacGrade K Q (fun _ ↦ d) =
        Submodule.span K {nilpotentKacGenMap K Q g₀} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (nilpotentKacGenMap_mem_grade K Q g₀)))
      rw [nilpotentKacGrade_def, Submodule.map_le_iff_le_comap,
        FreeLieAlgebra.weightedSubmodule_def, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LieHom.coe_toLinearMap]
      cases w with
      | of g =>
        rw [TauCeti.FreeLieAlgebra.word_of, show g = g₀ from Subtype.ext hw, nilpotentKacMk_of]
        exact Submodule.subset_span (Set.mem_singleton _)
      | mul u v =>
        have hcomm_gen : ∀ a b : {e : Q → ℕ // NilpotentKacGen Q e},
            ⁅nilpotentKacMk K Q (FreeLieAlgebra.of K a),
              nilpotentKacMk K Q (FreeLieAlgebra.of K b)⁆ = 0 := by
          intro a b
          rw [nilpotentKacMk_of, nilpotentKacMk_of]
          apply lie_nilpotentKacGenMap_of_eq_zero
          rw [TauCeti.titsPolarForm_def, TauCeti.eulerForm_eq_sum_card,
            TauCeti.eulerForm_eq_sum_card, univ_eq_singleton_default Q]
          simp [hloop]
        change (nilpotentKacMk K Q) (TauCeti.FreeLieAlgebra.word K (u * v)) ∈ _
        rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie,
          bracket_word_eq_zero_of_gen_comm (nilpotentKacMk K Q) hcomm_gen u v]
        exact Submodule.zero_mem _
    rw [hspan]
    exact finrank_span_singleton hne0

/-- Complete Column `[1]` verification for `OneLoopQuiver 1` and `TauCeti.Quiver.OneLoop`:
graded Lie dimensions for all `d ≤ 10` (`[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]`) and
`Quiver.nilpotentKacZeroVal` at `d = 0, 1` (`0, 1`). -/
theorem table_1_col_one_witness (K : Type*) [Field K] :
    (∀ d : ℕ, d ≤ 10 →
      Module.finrank K (nilpotentKacGrade K (OneLoopQuiver 1) (fun _ ↦ d)) =
        if d = 0 then 0 else 1) ∧
    Quiver.nilpotentKacZeroVal (OneLoopQuiver 1) (fun _ ↦ 0) = 0 ∧
    Quiver.nilpotentKacZeroVal (OneLoopQuiver 1) (fun _ ↦ 1) = 1 ∧
    (let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
      fun _ _ ↦ inferInstanceAs (Fintype PUnit)
    (∀ d : ℕ, d ≤ 10 →
      Module.finrank K (nilpotentKacGrade K TauCeti.Quiver.OneLoop (fun _ ↦ d)) =
        if d = 0 then 0 else 1) ∧
    Quiver.nilpotentKacZeroVal TauCeti.Quiver.OneLoop (fun _ ↦ 0) = 0 ∧
    Quiver.nilpotentKacZeroVal TauCeti.Quiver.OneLoop (fun _ ↦ 1) = 1) := by
  refine ⟨fun d _ ↦ finrank_nilpotentKacGrade_of_unique_one_loop K (OneLoopQuiver 1)
      (card_hom_oneLoopQuiver 1 default default) d,
    nilpotentKacZeroVal_zero (OneLoopQuiver 1),
    by rw [const_eq_single_of_unique 1]; exact nilpotentKacZeroVal_single (OneLoopQuiver 1) default,
    ?_⟩
  let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
    fun _ _ ↦ inferInstanceAs (Fintype PUnit)
  exact ⟨fun d _ ↦ finrank_nilpotentKacGrade_of_unique_one_loop K TauCeti.Quiver.OneLoop
      (by change Fintype.card PUnit = 1; exact Fintype.card_punit) d,
    nilpotentKacZeroVal_zero TauCeti.Quiver.OneLoop,
    by rw [const_eq_single_of_unique 1]
       exact nilpotentKacZeroVal_single TauCeti.Quiver.OneLoop default⟩

/-- Any one-vertex quiver with at least two loops has negative-enough Euler form. -/
theorem isNegativeEnoughEulerForm_of_unique_two_le_loops (Q : Type*) [Quiver Q] [Fintype Q]
    [Unique Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hm : 2 ≤ Fintype.card ((default : Q) ⟶ default)) :
    IsNegativeEnoughEulerForm Q :=
  isNegativeEnoughEulerForm_of_card_hom Q
    (fun i ↦ by rw [Unique.eq_default i]; exact hm)
    (fun i j hij ↦ False.elim (hij ((Unique.eq_default i).trans (Unique.eq_default j).symm)))

/-- `OneLoopQuiver m` has negative-enough Euler form whenever `2 ≤ m`. -/
theorem isNegativeEnoughEulerForm_oneLoopQuiver {m : ℕ} (hm : 2 ≤ m) :
    IsNegativeEnoughEulerForm (OneLoopQuiver m) :=
  isNegativeEnoughEulerForm_of_unique_two_le_loops (OneLoopQuiver m)
    (by rw [card_hom_oneLoopQuiver]; exact hm)

/-- Exact Table 1 values for columns `[2]`, `[3]`, `[4]`, `[5]` (`m ≥ 2`) in degrees `0..10`. -/
def table1GeTwoVal : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 6
  | 6 => 9
  | 7 => 18
  | 8 => 30
  | 9 => 56
  | 10 => 99
  | _ => 0

private lemma sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) :=
  Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) f

private lemma moebius_two : ArithmeticFunction.moebius 2 = -1 := by
  simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_two

private lemma moebius_three : ArithmeticFunction.moebius 3 = -1 := by
  simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_three

private lemma moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide)]
  simp

private lemma moebius_five : ArithmeticFunction.moebius 5 = -1 := by
  simpa using ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)

private lemma moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    moebius_two, moebius_three]
  norm_num

private lemma moebius_seven : ArithmeticFunction.moebius 7 = -1 := by
  simpa using ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)

private lemma moebius_eight : ArithmeticFunction.moebius 8 = 0 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
    ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide)]
  simp

private lemma moebius_nine : ArithmeticFunction.moebius 9 = 0 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
    ArithmeticFunction.moebius_apply_prime_pow Nat.prime_three (by decide)]
  simp

private lemma moebius_ten : ArithmeticFunction.moebius 10 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    moebius_two, moebius_five]
  norm_num

private lemma lyndonDimSum_punit_eq_sum (d : ℕ) :
    FreeLieAlgebra.lyndonDimSum PUnit.{1} (fun _ ↦ d) =
      ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius e : ℚ) / e) *
        ∑ k ∈ Finset.Icc 1 (d / e), (1 / (k : ℚ)) *
          ∑ j ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) *
            ((d / e + j - 1).choose (j - 1) : ℚ) := by
  rw [FreeLieAlgebra.lyndonDimSum_def]
  have hgcd : Finset.univ.gcd (fun _ : PUnit.{1} ↦ d) = d := by
    rw [univ_eq_singleton_default PUnit.{1}]; simp
  rw [hgcd]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  simp only [univ_eq_singleton_default PUnit.{1}, Finset.sum_singleton, Finset.prod_singleton]

private lemma choose_rat_eval {a b c : ℕ} (h : a.choose b = c) : (a.choose b : ℚ) = (c : ℚ) := by
  exact_mod_cast h

private lemma lyndonDimSum_punit_zero_to_ten (d : ℕ) (hd : d ≤ 10) :
    FreeLieAlgebra.lyndonDimSum PUnit.{1} (fun _ ↦ d) = table1GeTwoVal d := by
  have hc42 := choose_rat_eval (by decide : Nat.choose 4 2 = 6)
  have hc52 := choose_rat_eval (by decide : Nat.choose 5 2 = 10)
  have hc53 := choose_rat_eval (by decide : Nat.choose 5 3 = 10)
  have hc62 := choose_rat_eval (by decide : Nat.choose 6 2 = 15)
  have hc63 := choose_rat_eval (by decide : Nat.choose 6 3 = 20)
  have hc64 := choose_rat_eval (by decide : Nat.choose 6 4 = 15)
  have hc72 := choose_rat_eval (by decide : Nat.choose 7 2 = 21)
  have hc73 := choose_rat_eval (by decide : Nat.choose 7 3 = 35)
  have hc74 := choose_rat_eval (by decide : Nat.choose 7 4 = 35)
  have hc75 := choose_rat_eval (by decide : Nat.choose 7 5 = 21)
  have hc82 := choose_rat_eval (by decide : Nat.choose 8 2 = 28)
  have hc83 := choose_rat_eval (by decide : Nat.choose 8 3 = 56)
  have hc84 := choose_rat_eval (by decide : Nat.choose 8 4 = 70)
  have hc85 := choose_rat_eval (by decide : Nat.choose 8 5 = 56)
  have hc86 := choose_rat_eval (by decide : Nat.choose 8 6 = 28)
  have hc92 := choose_rat_eval (by decide : Nat.choose 9 2 = 36)
  have hc93 := choose_rat_eval (by decide : Nat.choose 9 3 = 84)
  have hc94 := choose_rat_eval (by decide : Nat.choose 9 4 = 126)
  have hc95 := choose_rat_eval (by decide : Nat.choose 9 5 = 126)
  have hc96 := choose_rat_eval (by decide : Nat.choose 9 6 = 84)
  have hc97 := choose_rat_eval (by decide : Nat.choose 9 7 = 36)
  have hc102 := choose_rat_eval (by decide : Nat.choose 10 2 = 45)
  have hc103 := choose_rat_eval (by decide : Nat.choose 10 3 = 120)
  have hc104 := choose_rat_eval (by decide : Nat.choose 10 4 = 210)
  have hc105 := choose_rat_eval (by decide : Nat.choose 10 5 = 252)
  have hc106 := choose_rat_eval (by decide : Nat.choose 10 6 = 210)
  have hc107 := choose_rat_eval (by decide : Nat.choose 10 7 = 120)
  have hc108 := choose_rat_eval (by decide : Nat.choose 10 8 = 45)
  have hc112 := choose_rat_eval (by decide : Nat.choose 11 2 = 55)
  have hc113 := choose_rat_eval (by decide : Nat.choose 11 3 = 165)
  have hc114 := choose_rat_eval (by decide : Nat.choose 11 4 = 330)
  have hc115 := choose_rat_eval (by decide : Nat.choose 11 5 = 462)
  have hc122 := choose_rat_eval (by decide : Nat.choose 12 2 = 66)
  have hc123 := choose_rat_eval (by decide : Nat.choose 12 3 = 220)
  have hc124 := choose_rat_eval (by decide : Nat.choose 12 4 = 495)
  have hc125 := choose_rat_eval (by decide : Nat.choose 12 5 = 792)
  have hc133 := choose_rat_eval (by decide : Nat.choose 13 3 = 286)
  have hc134 := choose_rat_eval (by decide : Nat.choose 13 4 = 715)
  have hc135 := choose_rat_eval (by decide : Nat.choose 13 5 = 1287)
  have hc136 := choose_rat_eval (by decide : Nat.choose 13 6 = 1716)
  have hc144 := choose_rat_eval (by decide : Nat.choose 14 4 = 1001)
  have hc145 := choose_rat_eval (by decide : Nat.choose 14 5 = 2002)
  have hc146 := choose_rat_eval (by decide : Nat.choose 14 6 = 3003)
  have hc155 := choose_rat_eval (by decide : Nat.choose 15 5 = 3003)
  have hc156 := choose_rat_eval (by decide : Nat.choose 15 6 = 5005)
  have hc157 := choose_rat_eval (by decide : Nat.choose 15 7 = 6435)
  have hc166 := choose_rat_eval (by decide : Nat.choose 16 6 = 8008)
  have hc167 := choose_rat_eval (by decide : Nat.choose 16 7 = 11440)
  have hc177 := choose_rat_eval (by decide : Nat.choose 17 7 = 19448)
  have hc178 := choose_rat_eval (by decide : Nat.choose 17 8 = 24310)
  have hc188 := choose_rat_eval (by decide : Nat.choose 18 8 = 43758)
  have hc199 := choose_rat_eval (by decide : Nat.choose 19 9 = 92378)
  interval_cases d
  · exact FreeLieAlgebra.lyndonDimSum_zero PUnit.{1}
  · exact FreeLieAlgebra.lyndonDimSum_punit_one
  · exact FreeLieAlgebra.lyndonDimSum_punit_two
  · exact FreeLieAlgebra.lyndonDimSum_punit_three
  · rw [lyndonDimSum_punit_eq_sum, show (4 : ℕ).divisors = {1, 2, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, moebius_two, moebius_four,
      sum_Icc_one_succ, Finset.Icc_self, hc42, hc62, hc73]
    norm_num [table1GeTwoVal]
  · rw [lyndonDimSum_punit_eq_sum, show (5 : ℕ).divisors = {1, 5} by decide]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, moebius_five,
      sum_Icc_one_succ, Finset.Icc_self, hc42, hc52, hc53, hc72, hc83, hc94]
    norm_num [table1GeTwoVal]
  · rw [lyndonDimSum_punit_eq_sum, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, moebius_two, moebius_three, moebius_six,
      sum_Icc_one_succ, Finset.Icc_self, hc42, hc52, hc53, hc62, hc63, hc64,
      hc82, hc93, hc104, hc115]
    norm_num [table1GeTwoVal]
  · rw [lyndonDimSum_punit_eq_sum, show (7 : ℕ).divisors = {1, 7} by decide]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, moebius_seven,
      sum_Icc_one_succ, Finset.Icc_self, hc42, hc52, hc53, hc62, hc63, hc64, hc72, hc73, hc74,
      hc75, hc92, hc103, hc114, hc125, hc136]
    norm_num [table1GeTwoVal]
  · rw [lyndonDimSum_punit_eq_sum, show (8 : ℕ).divisors = {1, 2, 4, 8} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, moebius_two, moebius_four, moebius_eight,
      sum_Icc_one_succ, Finset.Icc_self, hc42, hc52, hc53, hc62, hc63, hc64, hc72, hc73, hc74,
      hc75, hc82, hc83, hc84, hc85, hc86, hc102, hc113, hc124, hc135, hc146, hc157]
    norm_num [table1GeTwoVal]
  · rw [lyndonDimSum_punit_eq_sum, show (9 : ℕ).divisors = {1, 3, 9} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, moebius_three, moebius_nine,
      sum_Icc_one_succ, Finset.Icc_self, hc42, hc52, hc53, hc62, hc63, hc64, hc72, hc73, hc74,
      hc75, hc82, hc83, hc84, hc85, hc86, hc92, hc93, hc94, hc95, hc96, hc97,
      hc112, hc123, hc134, hc145, hc156, hc167, hc178]
    norm_num [table1GeTwoVal]
  · rw [lyndonDimSum_punit_eq_sum, show (10 : ℕ).divisors = {1, 2, 5, 10} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, moebius_two, moebius_five, moebius_ten,
      sum_Icc_one_succ, Finset.Icc_self, hc42, hc52, hc53, hc62, hc63, hc64, hc72, hc73, hc74,
      hc75, hc82, hc83, hc84, hc85, hc86, hc92, hc93, hc94, hc95, hc96, hc97,
      hc102, hc103, hc104, hc105, hc106, hc107, hc108,
      hc122, hc133, hc144, hc155, hc166, hc177, hc188, hc199]
    norm_num [table1GeTwoVal]

/-- Complete verification of Columns `[2]`, `[3]`, `[4]`, and `[5]` (and every `m ≥ 2`) of
Table 1 across `d ∈ {0, 1, ..., 10}` and every base field `K`. -/
theorem table_1_ge_two_loops_complete (K : Type*) [Field K] {m : ℕ} (hm : 2 ≤ m)
    (d : ℕ) (hd : d ≤ 10) :
    Quiver.nilpotentKacZeroVal (OneLoopQuiver m) (fun _ ↦ d) = table1GeTwoVal d ∧
      (Module.finrank K (nilpotentKacGrade K (OneLoopQuiver m) (fun _ ↦ d)) : ℚ) =
        table1GeTwoVal d := by
  let _ : IsNegativeEnoughEulerForm (OneLoopQuiver m) :=
    isNegativeEnoughEulerForm_oneLoopQuiver hm
  have hzero : Quiver.nilpotentKacZeroVal (OneLoopQuiver m) (fun _ ↦ d) = table1GeTwoVal d := by
    rw [nilpotentKacZeroVal_eq_lyndonDimSum, lyndonDimSum_unique_eq_punit,
      lyndonDimSum_punit_zero_to_ten d hd]
  refine ⟨hzero, ?_⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · have h0 : (fun _ : OneLoopQuiver m ↦ (0 : ℕ)) = 0 := rfl
    rw [h0, finrank_nilpotentKacGrade_zero, Nat.cast_zero, table1GeTwoVal]
  · have hne : (fun _ : OneLoopQuiver m ↦ d) ≠ 0 := fun h ↦ hd0 (congrFun h default)
    rw [finrank_nilpotentKacGrade_eq_lyndonDimSum K (OneLoopQuiver m) hne,
      lyndonDimSum_unique_eq_punit, lyndonDimSum_punit_zero_to_ten d hd]

end TableOne

/-! ### Table 2: Two-vertex quivers (`Q₁₆` and `Q₉`) -/

section TableTwo

/-- Adjacency matrix of the negative-enough 2-vertex quiver $Q_{16}$ in Table 2. -/
def table2Q16Mat : Matrix (Fin 2) (Fin 2) ℕ := !![2, 1; 1, 2]

/-- Two-vertex quiver $Q_{16}$ with 2 loops at each vertex and 1 arrow in each direction. -/
abbrev Table2Q16 : Type := MatrixQuiver table2Q16Mat

/-- `Table2Q16` has negative-enough Euler form. -/
instance instIsNegativeEnoughEulerFormTable2Q16 : IsNegativeEnoughEulerForm Table2Q16 :=
  isNegativeEnoughEulerForm_of_card_hom Table2Q16
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)

/-- Conjecture 3.3 holds unconditionally over every field `K` for `Table2Q16`. -/
theorem nilpotentKacConjectureOn_table2Q16 (K : Type*) [Field K] :
    NilpotentKacConjectureOn K Table2Q16 :=
  nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm K Table2Q16

private lemma lyndonDimSum_fin2_one_one :
    FreeLieAlgebra.lyndonDimSum (Fin 2) ![1, 1] = 2 := by
  let e : Fin 2 ≃ TwoVertexNegQuiver :=
    { toFun := fun i ↦ if i = 0 then TwoVertexNegQuiver.v0 else TwoVertexNegQuiver.v1
      invFun := fun v ↦ match v with | .v0 => 0 | .v1 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }
  have heq : (![1, 1] : Fin 2 → ℕ) = (fun _ : TwoVertexNegQuiver ↦ 1) ∘ e := by
    funext i; fin_cases i <;> rfl
  rw [heq, lyndonDimSum_comp_equiv e]
  exact lyndonDimSum_twoVertexNegQuiver_ones

private lemma lyndonDimSum_fin2_two_one :
    FreeLieAlgebra.lyndonDimSum (Fin 2) ![2, 1] = 4 := by
  rw [FreeLieAlgebra.lyndonDimSum_def]
  have hgcd : Finset.univ.gcd (![2, 1] : Fin 2 → ℕ) = 1 :=
    Nat.eq_one_of_dvd_one (Finset.gcd_dvd (f := ![2, 1]) (Finset.mem_univ (1 : Fin 2)))
  have hc42 := choose_rat_eval (by decide : Nat.choose 4 2 = 6)
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
  simp only [Nat.div_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.prod_univ_two, show (1 : ℕ) + 2 = 3 by norm_num, sum_Icc_one_succ, Finset.Icc_self,
    Finset.sum_singleton, hc42]
  norm_num

private lemma lyndonDimSum_fin2_two_two :
    FreeLieAlgebra.lyndonDimSum (Fin 2) ![2, 2] = 9 := by
  rw [FreeLieAlgebra.lyndonDimSum_def]
  have hgcd : Finset.univ.gcd (![2, 2] : Fin 2 → ℕ) = 2 := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.gcd_insert,
      Finset.gcd_singleton]
    decide
  have hc42 := choose_rat_eval (by decide : Nat.choose 4 2 = 6)
  have hc53 := choose_rat_eval (by decide : Nat.choose 5 3 = 10)
  rw [hgcd, show (2 : ℕ).divisors = {1, 2} by decide]
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, moebius_two,
    Nat.div_one, Nat.div_self Nat.zero_lt_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.prod_univ_two, show (2 : ℕ) + 2 = 4 by norm_num,
    show (1 : ℕ) + 1 = 2 by norm_num, sum_Icc_one_succ, Finset.Icc_self, hc42, hc53]
  norm_num

private lemma lyndonDimSum_fin2_single_zero (k : ℕ) (hk : k ≤ 10) :
    FreeLieAlgebra.lyndonDimSum (Fin 2) ![k, 0] = table1GeTwoVal k := by
  have hs := lyndonDimSum_eq_subtype (Q := Fin 2) ({0} : Set (Fin 2))
    (fun i hi ↦ by fin_cases i <;> simp_all) (d := ![k, 0])
  have hconst : (fun x : ({0} : Set (Fin 2)) ↦ (![k, 0] : Fin 2 → ℕ) x.val) = fun _ ↦ k := by
    funext ⟨x, hx⟩; simp only [Set.mem_singleton_iff] at hx; subst hx; rfl
  rw [hs, hconst, lyndonDimSum_unique_eq_punit, lyndonDimSum_punit_zero_to_ten k hk]

private lemma lyndonDimSum_fin2_zero_single (k : ℕ) (hk : k ≤ 10) :
    FreeLieAlgebra.lyndonDimSum (Fin 2) ![0, k] = table1GeTwoVal k := by
  have hs : (![0, k] : Fin 2 → ℕ) = (![k, 0] : Fin 2 → ℕ) ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [hs, lyndonDimSum_comp_equiv (Equiv.swap 0 1), lyndonDimSum_fin2_single_zero k hk]

/-- Verification of Table 2 column $Q_{16}$ across degrees `(0,0)` through `(2,2)` for both
`Quiver.nilpotentKacZeroVal` and `Module.finrank K (nilpotentKacGrade ...)`. -/
theorem table2_q16_witnesses (K : Type*) [Field K] :
    Quiver.nilpotentKacZeroVal Table2Q16 ![0, 0] = 0 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![0, 0]) = 0 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![1, 0] = 1 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![1, 0]) = 1 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![0, 1] = 1 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![0, 1]) = 1 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![2, 0] = 1 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![2, 0]) = 1 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![1, 1] = 2 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![1, 1]) = 2 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![0, 2] = 1 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![0, 2]) = 1 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![3, 0] = 2 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![3, 0]) = 2 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![2, 1] = 4 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![2, 1]) = 4 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![1, 2] = 4 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![1, 2]) = 4 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![0, 3] = 2 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![0, 3]) = 2 ∧
    Quiver.nilpotentKacZeroVal Table2Q16 ![2, 2] = 9 ∧
    Module.finrank K (nilpotentKacGrade K Table2Q16 ![2, 2]) = 9 := by
  have heval : ∀ (d : Table2Q16 → ℕ) (v : ℕ),
      FreeLieAlgebra.lyndonDimSum Table2Q16 d = v →
      Quiver.nilpotentKacZeroVal Table2Q16 d = v ∧
        Module.finrank K (nilpotentKacGrade K Table2Q16 d) = v := by
    intro d v hv
    have hconj := (nilpotentKacConjectureOn_def K Table2Q16).mp
      (nilpotentKacConjectureOn_table2Q16 K) d
    have hz : Quiver.nilpotentKacZeroVal Table2Q16 d = v := by
      rw [nilpotentKacZeroVal_eq_lyndonDimSum, hv]
    rw [hz] at hconj
    exact ⟨hz, by exact_mod_cast hconj⟩
  have h12 : FreeLieAlgebra.lyndonDimSum (Fin 2) ![1, 2] = 4 := by
    have hs : (![1, 2] : Fin 2 → ℕ) = (![2, 1] : Fin 2 → ℕ) ∘ Equiv.swap 0 1 := by
      funext i; fin_cases i <;> rfl
    rw [hs, lyndonDimSum_comp_equiv (Equiv.swap 0 1), lyndonDimSum_fin2_two_one]
  exact ⟨(heval ![0, 0] 0 (FreeLieAlgebra.lyndonDimSum_zero (Fin 2))).1,
    (heval ![0, 0] 0 (FreeLieAlgebra.lyndonDimSum_zero (Fin 2))).2,
    (heval ![1, 0] 1 (lyndonDimSum_fin2_single_zero 1 (by omega))).1,
    (heval ![1, 0] 1 (lyndonDimSum_fin2_single_zero 1 (by omega))).2,
    (heval ![0, 1] 1 (lyndonDimSum_fin2_zero_single 1 (by omega))).1,
    (heval ![0, 1] 1 (lyndonDimSum_fin2_zero_single 1 (by omega))).2,
    (heval ![2, 0] 1 (lyndonDimSum_fin2_single_zero 2 (by omega))).1,
    (heval ![2, 0] 1 (lyndonDimSum_fin2_single_zero 2 (by omega))).2,
    (heval ![1, 1] 2 lyndonDimSum_fin2_one_one).1,
    (heval ![1, 1] 2 lyndonDimSum_fin2_one_one).2,
    (heval ![0, 2] 1 (lyndonDimSum_fin2_zero_single 2 (by omega))).1,
    (heval ![0, 2] 1 (lyndonDimSum_fin2_zero_single 2 (by omega))).2,
    (heval ![3, 0] 2 (lyndonDimSum_fin2_single_zero 3 (by omega))).1,
    (heval ![3, 0] 2 (lyndonDimSum_fin2_single_zero 3 (by omega))).2,
    (heval ![2, 1] 4 lyndonDimSum_fin2_two_one).1,
    (heval ![2, 1] 4 lyndonDimSum_fin2_two_one).2,
    (heval ![1, 2] 4 h12).1, (heval ![1, 2] 4 h12).2,
    (heval ![0, 3] 2 (lyndonDimSum_fin2_zero_single 3 (by omega))).1,
    (heval ![0, 3] 2 (lyndonDimSum_fin2_zero_single 3 (by omega))).2,
    (heval ![2, 2] 9 lyndonDimSum_fin2_two_two).1,
    (heval ![2, 2] 9 lyndonDimSum_fin2_two_two).2⟩

/-- Adjacency matrix of the cycle-free 2-vertex $A_2$ quiver $Q_9$ in Table 2. -/
def table2Q9Mat : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 0, 0]

/-- Two-vertex $A_2$ quiver $Q_9$ with a single arrow `0 ⟶ 1` and no loops or return arrows. -/
abbrev Table2Q9 : Type := MatrixQuiver table2Q9Mat

private abbrev Heis3 (K : Type*) := K × K × K

private instance instLieRingHeis3 (K : Type*) [Field K] : LieRing (Heis3 K) where
  bracket a b := (0, 0, a.1 * b.2.1 - b.1 * a.2.1)
  add_lie a b c := by ext <;> simp; ring
  lie_add a b c := by ext <;> simp; ring
  lie_self a := by ext <;> simp
  leibniz_lie a b c := by ext <;> simp

private instance instLieAlgebraHeis3 (K : Type*) [Field K] : LieAlgebra K (Heis3 K) where
  lie_smul c a b := by
    ext
    · change (0 : K) = c * 0; exact (mul_zero c).symm
    · change (0 : K) = c * 0; exact (mul_zero c).symm
    · change a.1 * (c * b.2.1) - (c * b.1) * a.2.1 = c * (a.1 * b.2.1 - b.1 * a.2.1); ring

/-- Graded Lie dimensions for the cycle-free $A_2$ quiver $Q_9$ in Table 2 across all dimension
vectors `d : Table2Q9 → ℕ`: `1` for `(1, 0)`, `(0, 1)`, `(1, 1)` and `0` otherwise. -/
theorem finrank_nilpotentKacGrade_table2Q9 (K : Type*) [Field K] (d : Table2Q9 → ℕ) :
    Module.finrank K (nilpotentKacGrade K Table2Q9 d) =
      if d 0 + d 1 ≤ 2 ∧ d 0 ≤ 1 ∧ d 1 ≤ 1 ∧ (d 0 ≠ 0 ∨ d 1 ≠ 0) then 1 else 0 := by
  have hsum2 : ∀ f : Table2Q9 → ℤ, (∑ i : Table2Q9, f i) = f 0 + f 1 :=
    fun f ↦ Fin.sum_univ_two f
  have hno_loop : ∀ i : Table2Q9, IsEmpty (i ⟶ i) := fun i ↦
    Fintype.card_eq_zero_iff.mp (by fin_cases i <;> rfl)
  have hno_10 : IsEmpty ((1 : Table2Q9) ⟶ 0) :=
    Fintype.card_eq_zero_iff.mp rfl
  have hgen_iff : ∀ e : Table2Q9 → ℕ,
      NilpotentKacGen Table2Q9 e ↔ e = Pi.single 0 1 ∨ e = Pi.single 1 1 := by
    intro e
    refine ⟨fun he ↦ ?_, ?_⟩
    · rcases (nilpotentKacGen_iff e).mp he with ⟨i, rfl, _⟩ | ⟨⟨i, hi⟩, hsc, heuler⟩
      · fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      · exfalso
        have hpos : 0 < TauCeti.eulerForm Table2Q9 (Nat.cast ∘ e) (Nat.cast ∘ Pi.single i 1) := by
          rw [TauCeti.eulerForm_eq_sum_card]
          dsimp only [Function.comp_apply]
          fin_cases i
          · rw [hsum2, hsum2, hsum2, hsum2]
            have hei : 0 < (e 0 : ℤ) := Int.natCast_pos.mpr (Quiver.mem_dimSupport_iff.mp hi)
            change 0 < (e 0 : ℤ) * (if (0 : Fin 2) = 0 then 1 else 0) +
              (e 1 : ℤ) * (if (1 : Fin 2) = 0 then 1 else 0) -
              ((0 : ℤ) * ((e 0 : ℤ) * (if (0 : Fin 2) = 0 then 1 else 0)) +
               (1 : ℤ) * ((e 0 : ℤ) * (if (1 : Fin 2) = 0 then 1 else 0)) +
              ((0 : ℤ) * ((e 1 : ℤ) * (if (0 : Fin 2) = 0 then 1 else 0)) +
               (0 : ℤ) * ((e 1 : ℤ) * (if (1 : Fin 2) = 0 then 1 else 0))))
            simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
            linarith
          · have he0 : e 0 = 0 := by
              by_contra h0
              rw [Quiver.isStronglyConnectedOn_iff_exists_path] at hsc
              obtain ⟨p, _⟩ := hsc 1 hi 0
                ((Quiver.mem_dimSupport_iff (d := e)).mpr (Nat.pos_of_ne_zero h0))
              have hpath : ∀ {a b : Table2Q9}, Quiver.Path a b → a = 1 → b = 1 := by
                intro a b p ha
                induction p with
                | nil => exact ha
                | @cons b c _ arr ih =>
                  subst ih
                  fin_cases c
                  · exact False.elim (hno_10.false arr)
                  · rfl
              exact absurd (hpath p rfl) (by decide)
            rw [hsum2, hsum2, hsum2, hsum2]
            have hei : 0 < (e 1 : ℤ) := Int.natCast_pos.mpr (Quiver.mem_dimSupport_iff.mp hi)
            simp only [he0, Nat.cast_zero]
            change 0 < (0 : ℤ) * (if (0 : Fin 2) = 1 then 1 else 0) +
              (e 1 : ℤ) * (if (1 : Fin 2) = 1 then 1 else 0) -
              ((0 : ℤ) * ((0 : ℤ) * (if (0 : Fin 2) = 1 then 1 else 0)) +
               (1 : ℤ) * ((0 : ℤ) * (if (1 : Fin 2) = 1 then 1 else 0)) +
              ((0 : ℤ) * ((e 1 : ℤ) * (if (0 : Fin 2) = 1 then 1 else 0)) +
               (0 : ℤ) * ((e 1 : ℤ) * (if (1 : Fin 2) = 1 then 1 else 0))))
            simp only [↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_ne_self]
            linarith
        linarith [(heuler i).1]
    · rintro (rfl | rfl)
      · exact nilpotentKacGen_single_of_isEmpty 0 (hno_loop 0)
      · exact nilpotentKacGen_single_of_isEmpty 1 (hno_loop 1)
  let g₀ : {e : Table2Q9 → ℕ // NilpotentKacGen Table2Q9 e} :=
    ⟨Pi.single 0 1, nilpotentKacGen_single 0⟩
  let g₁ : {e : Table2Q9 → ℕ // NilpotentKacGen Table2Q9 e} :=
    ⟨Pi.single 1 1, nilpotentKacGen_single 1⟩
  let e₀ := nilpotentKacGenMap K Table2Q9 g₀
  let e₁ := nilpotentKacGenMap K Table2Q9 g₁
  have hsingle0 : (Pi.single (0 : Table2Q9) (1 : ℕ) : Table2Q9 → ℕ) = (![1, 0] : Table2Q9 → ℕ) := by
    funext i; fin_cases i <;> rfl
  have hsingle1 : (Pi.single (1 : Table2Q9) (1 : ℕ) : Table2Q9 → ℕ) = (![0, 1] : Table2Q9 → ℕ) := by
    funext i; fin_cases i <;> rfl
  have hcart01 : TauCeti.titsPolarForm Table2Q9
      (Nat.cast ∘ (Pi.single (0 : Table2Q9) 1 : Table2Q9 → ℕ)) (Nat.cast ∘ g₁.1) = -1 := by
    rw [TauCeti.titsPolarForm_def, TauCeti.eulerForm_eq_sum_card, TauCeti.eulerForm_eq_sum_card]
    dsimp only [Function.comp_apply, g₁]
    rw [hsum2, hsum2, hsum2, hsum2, hsum2, hsum2, hsum2, hsum2]
    simp only [Pi.single_apply]
    decide
  have hcart10 : TauCeti.titsPolarForm Table2Q9
      (Nat.cast ∘ (Pi.single (1 : Table2Q9) 1 : Table2Q9 → ℕ)) (Nat.cast ∘ g₀.1) = -1 := by
    rw [TauCeti.titsPolarForm_def, TauCeti.eulerForm_eq_sum_card, TauCeti.eulerForm_eq_sum_card]
    dsimp only [Function.comp_apply, g₀]
    rw [hsum2, hsum2, hsum2, hsum2, hsum2, hsum2, hsum2, hsum2]
    simp only [Pi.single_apply]
    decide
  have hbr_ne : ⁅e₀, e₁⁆ ≠ 0 := by
    let φ : {e : Table2Q9 → ℕ // NilpotentKacGen Table2Q9 e} → Heis3 K :=
      fun g ↦ if g.1 0 = 1 then (1, 0, 0) else (0, 1, 0)
    have hφ0 : φ g₀ = (1, 0, 0) := ite_eq_left rfl
    have hφ1 : φ g₁ = (0, 1, 0) := ite_eq_right (by decide)
    have hserre : ∀ (i : Table2Q9) (hl : IsEmpty (i ⟶ i))
        (f : {e : Table2Q9 → ℕ // NilpotentKacGen Table2Q9 e}),
        f.1 ≠ Pi.single i 1 →
        (LieAlgebra.ad K (Heis3 K) (φ ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hl⟩) ^
          (1 - TauCeti.titsPolarForm Table2Q9 (Nat.cast ∘ (Pi.single i 1 : Table2Q9 → ℕ))
            (Nat.cast ∘ f.1)).toNat) (φ f) = 0 := by
      intro i hl f hne
      rcases (hgen_iff f.1).mp f.2 with hf0 | hf1
      · have hi1 : i = 1 := by
          fin_cases i
          · exact absurd hf0 hne
          · rfl
        subst hi1
        have hfeq : f = g₀ := Subtype.ext hf0
        have hp1 : (⟨Pi.single 1 1, nilpotentKacGen_single_of_isEmpty 1 hl⟩ :
            {e : Table2Q9 → ℕ // NilpotentKacGen Table2Q9 e}) = g₁ := rfl
        rw [hfeq, hp1, hcart10, show (1 - (-1 : ℤ)).toNat = 2 by decide, pow_two,
          mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply, hφ1, hφ0]
        ext <;> dsimp [Bracket.bracket]; ring
      · have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · exact absurd hf1 hne
        subst hi0
        have hfeq : f = g₁ := Subtype.ext hf1
        have hp0 : (⟨Pi.single 0 1, nilpotentKacGen_single_of_isEmpty 0 hl⟩ :
            {e : Table2Q9 → ℕ // NilpotentKacGen Table2Q9 e}) = g₀ := rfl
        rw [hfeq, hp0, hcart01, show (1 - (-1 : ℤ)).toNat = 2 by decide, pow_two,
          mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply, hφ0, hφ1]
        ext <;> dsimp [Bracket.bracket]; ring
    let ψ : nilpotentKacLie K Table2Q9 →ₗ⁅K⁆ Heis3 K :=
      nilpotentKacLie.lift φ
        (fun a b hab ↦ by
          rcases (hgen_iff a.1).mp a.2 with ha | ha <;>
            rcases (hgen_iff b.1).mp b.2 with hb | hb
          · have : a = b := Subtype.ext (ha.trans hb.symm); subst this; exact lie_self _
          · have ha' : a = g₀ := Subtype.ext ha
            have hb' : b = g₁ := Subtype.ext hb
            rw [ha', hb', hcart01] at hab
            norm_num at hab
          · have ha' : a = g₁ := Subtype.ext ha
            have hb' : b = g₀ := Subtype.ext hb
            rw [ha', hb', hcart10] at hab
            norm_num at hab
          · have : a = b := Subtype.ext (ha.trans hb.symm); subst this; exact lie_self _)
        hserre
    intro h0
    have hψ := congrArg ψ h0
    rw [LieHom.map_lie, nilpotentKacLie.lift_gen, nilpotentKacLie.lift_gen, hφ0, hφ1,
      map_zero] at hψ
    have h3 := congrArg (fun p : Heis3 K ↦ p.2.2) hψ
    dsimp [Bracket.bracket] at h3
    norm_num at h3
  have hserre01 : ⁅e₀, ⁅e₀, e₁⁆⁆ = 0 := by
    have hs := ad_pow_nilpotentKacGenMap_eq_zero (K := K) (Q := Table2Q9) 0 (hno_loop 0) g₁
      (by intro h; have h0 := congrFun h 0; dsimp [g₁] at h0
          rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_same] at h0
          exact absurd h0 (by decide))
    rw [hcart01, show (1 - (-1 : ℤ)).toNat = 2 by decide, pow_two, mul_apply_eq_comp,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply] at hs
    exact hs
  have hserre10 : ⁅e₁, ⁅e₁, e₀⁆⁆ = 0 := by
    have hs := ad_pow_nilpotentKacGenMap_eq_zero (K := K) (Q := Table2Q9) 1 (hno_loop 1) g₀
      (by intro h; have h1 := congrFun h 1; dsimp [g₀] at h1
          rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_same] at h1
          exact absurd h1 (by decide))
    rw [hcart10, show (1 - (-1 : ℤ)).toNat = 2 by decide, pow_two, mul_apply_eq_comp,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply] at hs
    exact hs
  let S : Submodule K (nilpotentKacLie K Table2Q9) := Submodule.span K {e₀, e₁, ⁅e₀, e₁⁆}
  have hS_lie : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
    have hgen_lie : ∀ a ∈ ({e₀, e₁, ⁅e₀, e₁⁆} : Set (nilpotentKacLie K Table2Q9)),
        ∀ b ∈ ({e₀, e₁, ⁅e₀, e₁⁆} : Set (nilpotentKacLie K Table2Q9)), ⁅a, b⁆ ∈ S := by
      intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by simp)
      · rw [hserre01]; exact S.zero_mem
      · rw [← lie_skew]; exact S.neg_mem (Submodule.subset_span (by simp))
      · simp
      · rw [← lie_skew e₀ e₁, lie_neg, hserre10, neg_zero]; exact S.zero_mem
      · rw [← lie_skew, hserre01, neg_zero]; exact S.zero_mem
      · rw [← lie_skew, ← lie_skew e₀ e₁, lie_neg, hserre10, neg_zero, neg_zero]; exact S.zero_mem
      · simp
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hgen_lie x hx y hy
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [lie_add]; exact S.add_mem ih₁ ih₂
      | smul r y _ ih => rw [lie_smul]; exact S.smul_mem r ih
    | zero => intro y _; simp
    | add x₁ x₂ _ _ ih₁ ih₂ => intro y hy; rw [add_lie]; exact S.add_mem (ih₁ y hy) (ih₂ y hy)
    | smul r x _ ih => intro y hy; rw [smul_lie]; exact S.smul_mem r (ih y hy)
  have htop : S = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨w, rfl⟩ := nilpotentKacMk_surjective K Table2Q9 x
    let SAlg : LieSubalgebra K (nilpotentKacLie K Table2Q9) :=
      { toSubmodule := S, lie_mem' := fun hx hy ↦ hS_lie _ hx _ hy }
    let φS : {e : Table2Q9 → ℕ // NilpotentKacGen Table2Q9 e} → SAlg := fun g ↦
      ⟨nilpotentKacGenMap K Table2Q9 g, by
        rcases (hgen_iff g.1).mp g.2 with hg0 | hg1
        · have : g = g₀ := Subtype.ext hg0; subst this
          exact Submodule.subset_span (Set.mem_insert e₀ _)
        · have : g = g₁ := Subtype.ext hg1; subst this
          exact Submodule.subset_span (Set.mem_insert_of_mem e₀ (Set.mem_insert e₁ _))⟩
    have hcomp : SAlg.incl.comp (FreeLieAlgebra.lift K φS) = nilpotentKacMk K Table2Q9 := by
      refine FreeLieAlgebra.hom_ext fun g ↦ ?_
      simp [φS, nilpotentKacMk_of]
    have hw : nilpotentKacMk K Table2Q9 w =
      (FreeLieAlgebra.lift K φS w : nilpotentKacLie K Table2Q9) :=
      DFunLike.congr_fun hcomp.symm w
    rw [hw]
    exact (FreeLieAlgebra.lift K φS w).2
  have hbr_mem : ⁅e₀, e₁⁆ ∈ nilpotentKacGrade K Table2Q9 (![1, 1] : Table2Q9 → ℕ) := by
    have hsum : (g₀.1 + g₁.1 : Table2Q9 → ℕ) = (![1, 1] : Table2Q9 → ℕ) := by
      funext i; fin_cases i <;> rfl
    rw [← hsum]
    exact vadd_eq_add g₀.1 g₁.1 ▸ SetLike.GradedBracket.bracket_mem
      (nilpotentKacGenMap_mem_grade K Table2Q9 g₀) (nilpotentKacGenMap_mem_grade K Table2Q9 g₁)
  have hspan_mem : ∀ {x : nilpotentKacLie K Table2Q9} {e : Table2Q9 → ℕ},
      x ∈ nilpotentKacGrade K Table2Q9 e →
      ∃ c₀ c₁ c₂ : K, x = c₀ • e₀ + c₁ • e₁ + c₂ • ⁅e₀, e₁⁆ ∧
        (e ≠ (![1, 0] : Table2Q9 → ℕ) → c₀ • e₀ = 0) ∧
        (e ≠ (![0, 1] : Table2Q9 → ℕ) → c₁ • e₁ = 0) ∧
        (e ≠ (![1, 1] : Table2Q9 → ℕ) → c₂ • ⁅e₀, e₁⁆ = 0) := by
    intro x e hx
    have hxS : x ∈ S := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_insert] at hxS; rcases hxS with ⟨c₀, y₁, hy₁, rfl⟩
    rw [Submodule.mem_span_insert] at hy₁; rcases hy₁ with ⟨c₁, y₂, hy₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hy₂; rcases hy₂ with ⟨c₂, rfl⟩
    let d10 : Table2Q9 → ℕ := ![1, 0]
    let d01 : Table2Q9 → ℕ := ![0, 1]
    let d11 : Table2Q9 → ℕ := ![1, 1]
    have h0_mem : c₀ • e₀ ∈ nilpotentKacGrade K Table2Q9 d10 :=
      Submodule.smul_mem _ c₀ (by
        change nilpotentKacGenMap K Table2Q9 g₀ ∈ nilpotentKacGrade K Table2Q9 ![1, 0]
        rw [← hsingle0]; exact nilpotentKacGenMap_mem_grade K Table2Q9 g₀)
    have h1_mem : c₁ • e₁ ∈ nilpotentKacGrade K Table2Q9 d01 :=
      Submodule.smul_mem _ c₁ (by
        change nilpotentKacGenMap K Table2Q9 g₁ ∈ nilpotentKacGrade K Table2Q9 ![0, 1]
        rw [← hsingle1]; exact nilpotentKacGenMap_mem_grade K Table2Q9 g₁)
    have h2_mem : c₂ • ⁅e₀, e₁⁆ ∈ nilpotentKacGrade K Table2Q9 d11 :=
      Submodule.smul_mem _ c₂ hbr_mem
    have h10_ne_01 : d10 ≠ d01 := fun h ↦ by
      have := congrFun h 0; simp [d10, d01] at this
    have h10_ne_11 : d10 ≠ d11 := fun h ↦ by
      have := congrFun h 1; simp [d10, d11] at this
    have h01_ne_11 : d01 ≠ d11 := fun h ↦ by
      have := congrFun h 0; simp [d01, d11] at this
    have hdec_refl :
        DirectSum.decompose (nilpotentKacGrade K Table2Q9)
            (c₀ • e₀ + (c₁ • e₁ + c₂ • ⁅e₀, e₁⁆)) =
          DirectSum.decompose (nilpotentKacGrade K Table2Q9)
            (c₀ • e₀ + (c₁ • e₁ + c₂ • ⁅e₀, e₁⁆)) := rfl
    refine ⟨c₀, c₁, c₂, (add_assoc _ _ _).symm, fun hne0 ↦ ?_, fun hne1 ↦ ?_, fun hne2 ↦ ?_⟩
    · have hc := congrArg (fun z : DirectSum (Table2Q9 → ℕ)
          (fun i ↦ nilpotentKacGrade K Table2Q9 i) ↦
            (z d10 : nilpotentKacLie K Table2Q9)) hdec_refl
      conv_lhs at hc =>
        rw [DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
          DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add,
          DirectSum.decompose_of_mem_same _ h0_mem,
          DirectSum.decompose_of_mem_ne _ h1_mem h10_ne_01.symm,
          DirectSum.decompose_of_mem_ne _ h2_mem h10_ne_11.symm,
          add_zero, add_zero]
      rw [DirectSum.decompose_of_mem_ne _ hx hne0] at hc
      exact hc
    · have hc := congrArg (fun z : DirectSum (Table2Q9 → ℕ)
          (fun i ↦ nilpotentKacGrade K Table2Q9 i) ↦
            (z d01 : nilpotentKacLie K Table2Q9)) hdec_refl
      conv_lhs at hc =>
        rw [DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
          DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add,
          DirectSum.decompose_of_mem_ne _ h0_mem h10_ne_01,
          DirectSum.decompose_of_mem_same _ h1_mem,
          DirectSum.decompose_of_mem_ne _ h2_mem h01_ne_11.symm,
          zero_add, add_zero]
      rw [DirectSum.decompose_of_mem_ne _ hx hne1] at hc
      exact hc
    · have hc := congrArg (fun z : DirectSum (Table2Q9 → ℕ)
          (fun i ↦ nilpotentKacGrade K Table2Q9 i) ↦
            (z d11 : nilpotentKacLie K Table2Q9)) hdec_refl
      conv_lhs at hc =>
        rw [DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
          DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add,
          DirectSum.decompose_of_mem_ne _ h0_mem h10_ne_11,
          DirectSum.decompose_of_mem_ne _ h1_mem h01_ne_11,
          DirectSum.decompose_of_mem_same _ h2_mem,
          zero_add, zero_add]
      rw [DirectSum.decompose_of_mem_ne _ hx hne2] at hc
      exact hc
  have hcond_iff : (d 0 + d 1 ≤ 2 ∧ d 0 ≤ 1 ∧ d 1 ≤ 1 ∧ (d 0 ≠ 0 ∨ d 1 ≠ 0)) ↔
      (d = (![1, 0] : Table2Q9 → ℕ) ∨ d = (![0, 1] : Table2Q9 → ℕ) ∨
        d = (![1, 1] : Table2Q9 → ℕ)) := by
    refine ⟨fun ⟨hsum, h0, h1, hne⟩ ↦ ?_, ?_⟩
    · have hd0 : d 0 = 0 ∨ d 0 = 1 := by omega
      have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
      rcases hd0 with hd0 | hd0 <;> rcases hd1 with hd1 | hd1
      · exfalso; rcases hne with h | h <;> exact h (by assumption)
      · refine Or.inr (Or.inl ?_)
        funext i; fin_cases i
        · exact hd0
        · exact hd1
      · refine Or.inl ?_
        funext i; fin_cases i
        · exact hd0
        · exact hd1
      · refine Or.inr (Or.inr ?_)
        funext i; fin_cases i
        · exact hd0
        · exact hd1
    · rintro (rfl | rfl | rfl) <;> decide
  by_cases hc : d 0 + d 1 ≤ 2 ∧ d 0 ≤ 1 ∧ d 1 ≤ 1 ∧ (d 0 ≠ 0 ∨ d 1 ≠ 0)
  · rw [ite_eq_left hc]
    rcases hcond_iff.mp hc with rfl | rfl | rfl
    · rw [← hsingle0]; exact finrank_nilpotentKacGrade_single K Table2Q9 0
    · rw [← hsingle1]; exact finrank_nilpotentKacGrade_single K Table2Q9 1
    · have hspan11 : nilpotentKacGrade K Table2Q9 (![1, 1] : Table2Q9 → ℕ) =
          Submodule.span K {⁅e₀, e₁⁆} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbr_mem))
        intro x hx
        obtain ⟨c₀, c₁, c₂, rfl, h0, h1, _⟩ := hspan_mem hx
        have h11_ne_10 : (![1, 1] : Table2Q9 → ℕ) ≠ ![1, 0] := fun h ↦ by
          have := congrFun h 1; simp at this
        have h11_ne_01 : (![1, 1] : Table2Q9 → ℕ) ≠ ![0, 1] := fun h ↦ by
          have := congrFun h 0; simp at this
        rw [h0 h11_ne_10, h1 h11_ne_01, zero_add, zero_add]
        exact Submodule.smul_mem _ c₂ (Submodule.subset_span (Set.mem_singleton _))
      rw [hspan11]
      exact finrank_span_singleton hbr_ne
  · rw [ite_eq_right hc]
    have hd : d ≠ (![1, 0] : Table2Q9 → ℕ) ∧ d ≠ (![0, 1] : Table2Q9 → ℕ) ∧
        d ≠ (![1, 1] : Table2Q9 → ℕ) := by
      have hnot := mt hcond_iff.mpr hc
      push Not at hnot
      exact hnot
    have hbot : nilpotentKacGrade K Table2Q9 d = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      obtain ⟨c₀, c₁, c₂, rfl, h0, h1, h2⟩ := hspan_mem hx
      rw [h0 hd.1, h1 hd.2.1, h2 hd.2.2, zero_add, zero_add]; rfl
    rw [hbot, finrank_bot]

/-- Base-degree constant-term verification for Table 2 column $Q_9$ ($A_2$ quiver) at
`(0,0) ↦ 0`, `(1,0) ↦ 1`, and `(0,1) ↦ 1`. -/
theorem table2_q9_zeroVal_base_witnesses :
    Quiver.nilpotentKacZeroVal Table2Q9 ![0, 0] = 0 ∧
    Quiver.nilpotentKacZeroVal Table2Q9 ![1, 0] = 1 ∧
    Quiver.nilpotentKacZeroVal Table2Q9 ![0, 1] = 1 := by
  have hzero : (![0, 0] : Table2Q9 → ℕ) = 0 := by funext i; fin_cases i <;> rfl
  have hsingle0 : (Pi.single (0 : Table2Q9) (1 : ℕ) : Table2Q9 → ℕ) = ![1, 0] := by
    funext i; fin_cases i <;> rfl
  have hsingle1 : (Pi.single (1 : Table2Q9) (1 : ℕ) : Table2Q9 → ℕ) = ![0, 1] := by
    funext i; fin_cases i <;> rfl
  exact ⟨hzero ▸ nilpotentKacZeroVal_zero Table2Q9,
    hsingle0 ▸ nilpotentKacZeroVal_single Table2Q9 0,
    hsingle1 ▸ nilpotentKacZeroVal_single Table2Q9 1⟩

end TableTwo

/-! ### Tables 3, 4, and 5: Three-, four-, and five-vertex witnesses -/

section TablesThreeFourFive

/-- Adjacency matrix of the negative-enough 3-vertex quiver $Q_9$ in Table 3. -/
def table3Q9Mat : Matrix (Fin 3) (Fin 3) ℕ := !![2, 1, 1; 1, 2, 1; 1, 1, 2]

/-- Three-vertex quiver $Q_9$ with 2 loops at each vertex and 1 arrow between every distinct pair.
-/
abbrev Table3Q9 : Type := MatrixQuiver table3Q9Mat

/-- `Table3Q9` has negative-enough Euler form. -/
instance instIsNegativeEnoughEulerFormTable3Q9 : IsNegativeEnoughEulerForm Table3Q9 :=
  isNegativeEnoughEulerForm_of_card_hom Table3Q9
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)

/-- Conjecture 3.3 holds unconditionally over every field `K` for `Table3Q9`. -/
theorem nilpotentKacConjectureOn_table3Q9 (K : Type*) [Field K] :
    NilpotentKacConjectureOn K Table3Q9 :=
  nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm K Table3Q9

/-- Verification of Table 3 column $Q_9$ at `(1, 1, 1) ↦ 6` and `(2, 1, 1) ↦ 16`. -/
theorem table3_q9_witnesses (K : Type*) [Field K] :
    Quiver.nilpotentKacZeroVal Table3Q9 (fun _ ↦ 1) = 6 ∧
    Module.finrank K (nilpotentKacGrade K Table3Q9 (fun _ ↦ 1)) = 6 ∧
    Quiver.nilpotentKacZeroVal Table3Q9 (fun i ↦ if i = 0 then 2 else 1) = 16 ∧
    Module.finrank K (nilpotentKacGrade K Table3Q9 (fun i ↦ if i = 0 then 2 else 1)) = 16 := by
  have hsum3 : ∀ f : Table3Q9 → ℕ, (∑ i : Table3Q9, f i) = f 0 + f 1 + f 2 :=
    fun f ↦ Fin.sum_univ_three f
  have hprod3 : ∀ f : Table3Q9 → ℚ, (∏ i : Table3Q9, f i) = f 0 * f 1 * f 2 :=
    fun f ↦ Fin.prod_univ_three f
  have h111 : FreeLieAlgebra.lyndonDimSum Table3Q9 (fun _ ↦ 1) = 6 := by
    rw [FreeLieAlgebra.lyndonDimSum_def]
    have hgcd : Finset.univ.gcd (fun _ : Table3Q9 ↦ (1 : ℕ)) = 1 :=
      Nat.eq_one_of_dvd_one
        (Finset.gcd_dvd (f := fun _ : Table3Q9 ↦ (1 : ℕ)) (Finset.mem_univ (0 : Table3Q9)))
    rw [hgcd, Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
    simp_rw [Nat.div_one, hsum3, hprod3]
    simp only [show (1 : ℕ) + 1 + 1 = 3 by norm_num, sum_Icc_one_succ, Finset.Icc_self,
      Finset.sum_singleton]
    norm_num
  have h211 : FreeLieAlgebra.lyndonDimSum Table3Q9 (fun i ↦ if i = 0 then 2 else 1) = 16 := by
    rw [FreeLieAlgebra.lyndonDimSum_def]
    have hgcd : Finset.univ.gcd (fun i : Table3Q9 ↦ if i = 0 then (2 : ℕ) else 1) = 1 :=
      Nat.eq_one_of_dvd_one
        (Finset.gcd_dvd (f := fun i : Table3Q9 ↦ if i = 0 then (2 : ℕ) else 1)
          (Finset.mem_univ (1 : Table3Q9)))
    rw [hgcd, Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
    simp_rw [Nat.div_one, hsum3, hprod3]
    simp only [↓reduceIte, show ((1 : Table3Q9) = 0) ↔ False by decide,
      show ((2 : Table3Q9) = 0) ↔ False by decide,
      show (2 : ℕ) + 1 + 1 = 4 by norm_num, sum_Icc_one_succ, Finset.Icc_self,
      Finset.sum_singleton, show Nat.choose 4 2 = 6 by decide,
      show Nat.choose 5 3 = 10 by decide]
    norm_num
  have hconj1 := (nilpotentKacConjectureOn_def K Table3Q9).mp
    (nilpotentKacConjectureOn_table3Q9 K) (fun _ ↦ 1)
  have hconj2 := (nilpotentKacConjectureOn_def K Table3Q9).mp
    (nilpotentKacConjectureOn_table3Q9 K) (fun i ↦ if i = 0 then 2 else 1)
  have hz1 : Quiver.nilpotentKacZeroVal Table3Q9 (fun _ ↦ 1) = 6 := by
    rw [nilpotentKacZeroVal_eq_lyndonDimSum]; exact h111
  have hz2 : Quiver.nilpotentKacZeroVal Table3Q9 (fun i ↦ if i = 0 then 2 else 1) = 16 := by
    rw [nilpotentKacZeroVal_eq_lyndonDimSum]; exact h211
  rw [hz1] at hconj1
  rw [hz2] at hconj2
  exact ⟨hz1, by exact_mod_cast hconj1, hz2, by exact_mod_cast hconj2⟩

/-- Adjacency matrix of the 4-vertex quiver $Q_4$ in Table 4 (disjoint union of two 2-cycles). -/
def table4Q4Mat : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- Four-vertex quiver $Q_4$ in Table 4, splitting into disconnected 2-cycles `{0, 1}` and
`{2, 3}`. -/
abbrev Table4Q4 : Type := MatrixQuiver table4Q4Mat

private lemma matrixQuiver_hom_isEmpty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (a b : MatrixQuiver A) (h0 : A a b = 0) : IsEmpty (a ⟶ b) := by
  have hcard : Fintype.card (a ⟶ b) = A a b := card_hom_matrixQuiver A a b
  exact Fintype.card_eq_zero_iff.mp (by rw [hcard, h0])

/-- Disconnected-support vanishing for `Table4Q4` at `(1, 1, 1, 1)`:
`Module.finrank K (nilpotentKacGrade K Table4Q4 (fun _ ↦ 1)) = 0`. -/
theorem table4_q4_disconnected_witness (K : Type*) [Field K] :
    Module.finrank K (nilpotentKacGrade K Table4Q4 (fun _ ↦ 1)) = 0 := by
  let S₁ : Set Table4Q4 := {i : Fin 4 | i.val < 2}
  let S₂ : Set Table4Q4 := {i : Fin 4 | 2 ≤ i.val}
  have hunion : ∀ i : Table4Q4, i ∈ S₁ ∨ i ∈ S₂ := fun (i : Fin 4) ↦ by
    change i.val < 2 ∨ 2 ≤ i.val; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro (i : Fin 4) hi1 hi2
    change i.val < 2 at hi1
    change 2 ≤ i.val at hi2
    omega
  have hno : ∀ a ∈ S₁, ∀ b ∈ S₂, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a) := by
    intro a ha b hb
    have ha' : (a : Fin 4).val < 2 := ha
    have hb' : 2 ≤ (b : Fin 4).val := hb
    refine ⟨matrixQuiver_hom_isEmpty table4Q4Mat a b ?_,
      matrixQuiver_hom_isEmpty table4Q4Mat b a ?_⟩
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd ha' (by decide) | exact absurd hb' (by decide) | rfl
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd ha' (by decide) | exact absurd hb' (by decide) | rfl
  exact finrank_nilpotentKacGrade_eq_zero_of_disconnected_support K Table4Q4 S₁ S₂
    hunion hdisj hno ⟨(0 : Fin 4), by decide, by decide⟩
    ⟨(2 : Fin 4), by decide, by decide⟩

/-- Adjacency matrix of the 5-vertex quiver $Q_1$ in Table 5 (disjoint union of a 3-cycle and a
2-cycle). -/
def table5Q1Mat : Matrix (Fin 5) (Fin 5) ℕ :=
  !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]

/-- Five-vertex quiver $Q_1$ in Table 5, splitting into a disconnected 3-cycle `{0, 1, 2}` and
2-cycle `{3, 4}`. -/
abbrev Table5Q1 : Type := MatrixQuiver table5Q1Mat

/-- Disconnected-support vanishing for `Table5Q1` at `(1, 1, 1, 1, 1)`:
`Module.finrank K (nilpotentKacGrade K Table5Q1 (fun _ ↦ 1)) = 0`. -/
theorem table5_q1_disconnected_witness (K : Type*) [Field K] :
    Module.finrank K (nilpotentKacGrade K Table5Q1 (fun _ ↦ 1)) = 0 := by
  let S₁ : Set Table5Q1 := {i : Fin 5 | i.val < 3}
  let S₂ : Set Table5Q1 := {i : Fin 5 | 3 ≤ i.val}
  have hunion : ∀ i : Table5Q1, i ∈ S₁ ∨ i ∈ S₂ := fun (i : Fin 5) ↦ by
    change i.val < 3 ∨ 3 ≤ i.val; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro (i : Fin 5) hi1 hi2
    change i.val < 3 at hi1
    change 3 ≤ i.val at hi2
    omega
  have hno : ∀ a ∈ S₁, ∀ b ∈ S₂, IsEmpty (a ⟶ b) ∧ IsEmpty (b ⟶ a) := by
    intro a ha b hb
    have ha' : (a : Fin 5).val < 3 := ha
    have hb' : 3 ≤ (b : Fin 5).val := hb
    refine ⟨matrixQuiver_hom_isEmpty table5Q1Mat a b ?_,
      matrixQuiver_hom_isEmpty table5Q1Mat b a ?_⟩
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd ha' (by decide) | exact absurd hb' (by decide) | rfl
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd ha' (by decide) | exact absurd hb' (by decide) | rfl
  exact finrank_nilpotentKacGrade_eq_zero_of_disconnected_support K Table5Q1 S₁ S₂
    hunion hdisj hno ⟨(0 : Fin 5), by decide, by decide⟩
    ⟨(3 : Fin 5), by decide, by decide⟩

end TablesThreeFourFive

end Papers.arxiv_2610_37207
