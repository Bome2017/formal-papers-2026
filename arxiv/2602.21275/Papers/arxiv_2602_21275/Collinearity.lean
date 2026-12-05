module

public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
# Planar No-Three-Collinear Sets and Pair-Point Construction

This module develops planar no-three-collinear point sets, the $3 \times 3$ determinant
collinearity criterion on `EuclideanSpace ℝ (Fin 2)`, the symmetric pair-point construction
$P_{i,j} = (t_i + t_j, t_i^2 + t_i t_j + t_j^2)$, its finite restrictions, and unconditional
triangle collinearity for every real sequence $t : \mathbb{N} \to \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2602.21275».NoThreeCollinear`,
  `Papers.«arxiv-2602.21275».noThreeCollinear_def`,
  `Papers.«arxiv-2602.21275».noThreeCollinear_iff`,
  `Papers.«arxiv-2602.21275».NoThreeCollinear.mono`,
  `Papers.«arxiv-2602.21275».noThreeCollinear_empty`,
  `Papers.«arxiv-2602.21275».noThreeCollinear_singleton`,
  `Papers.«arxiv-2602.21275».noThreeCollinear_pair`,
  `Papers.«arxiv-2602.21275».noThreeCollinear_iff_forall_finset_card_three`,
  `Papers.«arxiv-2602.21275».noThreeCollinear_iff_inGeneralPosition`,
  `Papers.«arxiv-2602.21275».noThreeCollinear_unitSquare`,
  `Papers.«arxiv-2602.21275».not_noThreeCollinear_diagonal_triple`.
* `Papers.«arxiv-2602.21275».collinearDetMatrix`,
  `Papers.«arxiv-2602.21275».collinearDetMatrix_def`,
  `Papers.«arxiv-2602.21275».collinearDetMatrix_det_eq`,
  `Papers.«arxiv-2602.21275».collinear_triple_iff_det_eq_zero`.
* `Papers.«arxiv-2602.21275».pairPoint`,
  `Papers.«arxiv-2602.21275».pairPoint_def`,
  `Papers.«arxiv-2602.21275».pairPoint_apply_zero`,
  `Papers.«arxiv-2602.21275».pairPoint_apply_one`,
  `Papers.«arxiv-2602.21275».pairPoint_symm`,
  `Papers.«arxiv-2602.21275».pairSym2`,
  `Papers.«arxiv-2602.21275».pairSym2_def`,
  `Papers.«arxiv-2602.21275».pairSym2_mk`,
  `Papers.«arxiv-2602.21275».pairPointSet`,
  `Papers.«arxiv-2602.21275».mem_pairPointSet_iff`,
  `Papers.«arxiv-2602.21275».mem_pairPointSet_iff_sym2`,
  `Papers.«arxiv-2602.21275».pairPoint_mem_pairPointSet_of_ne`,
  `Papers.«arxiv-2602.21275».finPairPointSet`,
  `Papers.«arxiv-2602.21275».finPairPointSet_def`,
  `Papers.«arxiv-2602.21275».finPairPointSet_subset_pairPointSet`,
  `Papers.«arxiv-2602.21275».collinear_pairPoint_triangle`.

## Source correspondence

* Source preprint: Moe Putterman, Mehtaab Sawhney, and Gregory Valiant,
  *On infinite sets with no $3$ on a line*, `arXiv:2602.21275` (`CC0 1.0`,
  `main_single_clean3.tex`):
  - Pair-point construction (Section 2, line 259): `Papers.«arxiv-2602.21275».pairPoint`,
    `Papers.«arxiv-2602.21275».pairSym2`, `Papers.«arxiv-2602.21275».pairPointSet`,
    `Papers.«arxiv-2602.21275».finPairPointSet`.
  - Determinant collinearity criterion (lines 273--280):
    `Papers.«arxiv-2602.21275».collinearDetMatrix`,
    `Papers.«arxiv-2602.21275».collinear_triple_iff_det_eq_zero`.
  - `\label{claim:colinear}` triangle case (lines 262--285, first bullet):
    `Papers.«arxiv-2602.21275».collinear_pairPoint_triangle`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_21275

/-! ### Section 1: No-Three-Collinear Sets and General Position -/

section NoThreeCollinear

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]

variable (k) in
/-- A set `S : Set P` has *no three collinear points* over `k` if no three pairwise distinct points
of `S` are collinear. -/
def NoThreeCollinear (S : Set P) : Prop :=
  ∀ ⦃p₁ p₂ p₃ : P⦄, p₁ ∈ S → p₂ ∈ S → p₃ ∈ S →
    p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear k ({p₁, p₂, p₃} : Set P)

variable (k) in
/-- Definitional unfolding of `Papers.«arxiv-2602.21275».NoThreeCollinear`. -/
theorem noThreeCollinear_def (S : Set P) :
    NoThreeCollinear k S ↔
      ∀ ⦃p₁ p₂ p₃ : P⦄, p₁ ∈ S → p₂ ∈ S → p₃ ∈ S →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear k ({p₁, p₂, p₃} : Set P) :=
  Iff.rfl

@[simp, grind =]
theorem noThreeCollinear_iff {S : Set P} :
    NoThreeCollinear k S ↔
      ∀ ⦃p₁ p₂ p₃ : P⦄, p₁ ∈ S → p₂ ∈ S → p₃ ∈ S →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear k ({p₁, p₂, p₃} : Set P) :=
  Iff.rfl

/-- `NoThreeCollinear` is downward closed under set inclusion. -/
theorem NoThreeCollinear.mono {S T : Set P} (hST : S ⊆ T) (hT : NoThreeCollinear k T) :
    NoThreeCollinear k S :=
  fun _ _ _ hp₁ hp₂ hp₃ ↦ hT (hST hp₁) (hST hp₂) (hST hp₃)

variable (k) in
/-- The empty set contains no three collinear points. -/
theorem noThreeCollinear_empty : NoThreeCollinear k (∅ : Set P) := by
  simp

variable (k) in
/-- Any singleton set contains no three collinear points. -/
theorem noThreeCollinear_singleton (p : P) : NoThreeCollinear k ({p} : Set P) := by
  intro p₁ p₂ p₃ hp₁ hp₂ _ h₁₂
  simp_all

variable (k) in
/-- Any two-point set contains no three collinear points. -/
theorem noThreeCollinear_pair (p₁ p₂ : P) : NoThreeCollinear k ({p₁, p₂} : Set P) := by
  intro q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₁₃ h₂₃
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq₁ hq₂ hq₃
  rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl <;> rcases hq₃ with rfl | rfl <;>
    contradiction

/-- A set `S : Set P` has no three collinear points iff every `3`-element finite subset of `S` is
non-collinear. -/
theorem noThreeCollinear_iff_forall_finset_card_three {S : Set P} :
    NoThreeCollinear k S ↔
      ∀ s : Finset P, (s : Set P) ⊆ S → s.card = 3 → ¬ Collinear k (s : Set P) := by
  classical
  constructor
  · intro hS s hsS hscard
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hscard
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff] at hsS
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      hS hsS.1 hsS.2.1 hsS.2.2 h₁₂ h₁₃ h₂₃
  · intro h p₁ p₂ p₃ hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃
    have hsub : (({p₁, p₂, p₃} : Finset P) : Set P) ⊆ S := by
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      simp [Set.insert_subset_iff, hp₁, hp₂, hp₃]
    have hcard : ({p₁, p₂, p₃} : Finset P).card = 3 :=
      Finset.card_eq_three.mpr ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using h {p₁, p₂, p₃} hsub hcard

end NoThreeCollinear

private def fin3EquivFinset {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Fin 3 ≃ ({a, b, c} : Finset α) where
  toFun := fun i ↦ match i with
    | 0 => ⟨a, by simp⟩
    | 1 => ⟨b, by simp⟩
    | 2 => ⟨c, by simp⟩
  invFun := fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
  left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
  right_inv := fun x ↦ by
    apply Subtype.ext
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · simp [hx]
    · rcases Finset.mem_insert.mp hx with hx | hx
      · simp [hx, hab.symm]
      · simp [Finset.mem_singleton.mp hx, hac.symm, hbc.symm]

/-- A planar set `S : Set (EuclideanSpace ℝ (Fin 2))` has no three collinear points iff its
subtype inclusion is in affine general position. -/
theorem noThreeCollinear_iff_inGeneralPosition {S : Set (EuclideanSpace ℝ (Fin 2))} :
    NoThreeCollinear ℝ S ↔
      EuclideanSpace.InGeneralPosition ((↑) : S → EuclideanSpace ℝ (Fin 2)) := by
  classical
  rw [noThreeCollinear_iff, EuclideanSpace.inGeneralPosition_iff]
  constructor
  · intro hS s hs
    rcases Nat.lt_trichotomy s.card 2 with hlt | heq | _
    · have hle1 : Fintype.card s ≤ 1 := by simpa using Nat.lt_succ_iff.mp hlt
      have hsub : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp hle1
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp heq
      have hne : (a : EuclideanSpace ℝ (Fin 2)) ≠ (b : EuclideanSpace ℝ (Fin 2)) :=
        fun h ↦ hab (Subtype.ext h)
      let e : Fin 2 ≃ ({a, b} : Finset S) :=
        { toFun := fun i ↦ match i with | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩
          invFun := fun x ↦ if x.1 = a then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
          right_inv := fun x ↦ by
            apply Subtype.ext
            rcases Finset.mem_insert.mp x.2 with hx | hx
            · simp [hx]
            · simp [Finset.mem_singleton.mp hx, hab.symm] }
      have hcomp : (fun x : ({a, b} : Finset S) ↦ (x.1 : EuclideanSpace ℝ (Fin 2))) ∘ e =
          ![(a : EuclideanSpace ℝ (Fin 2)), (b : EuclideanSpace ℝ (Fin 2))] := by
        funext i; fin_cases i <;> rfl
      exact (affineIndependent_equiv' e hcomp).mp (affineIndependent_of_ne ℝ hne)
    · have hcard3 : s.card = 3 := by omega
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard3
      have hab' : (a : EuclideanSpace ℝ (Fin 2)) ≠ (b : EuclideanSpace ℝ (Fin 2)) :=
        fun h ↦ hab (Subtype.ext h)
      have hac' : (a : EuclideanSpace ℝ (Fin 2)) ≠ (c : EuclideanSpace ℝ (Fin 2)) :=
        fun h ↦ hac (Subtype.ext h)
      have hbc' : (b : EuclideanSpace ℝ (Fin 2)) ≠ (c : EuclideanSpace ℝ (Fin 2)) :=
        fun h ↦ hbc (Subtype.ext h)
      have hncol := hS a.2 b.2 c.2 hab' hac' hbc'
      rw [← affineIndependent_iff_not_collinear_set] at hncol
      let e := fin3EquivFinset hab hac hbc
      have hcomp : (fun x : ({a, b, c} : Finset S) ↦ (x.1 : EuclideanSpace ℝ (Fin 2))) ∘ e =
          ![(a : EuclideanSpace ℝ (Fin 2)), (b : EuclideanSpace ℝ (Fin 2)),
            (c : EuclideanSpace ℝ (Fin 2))] := by
        funext i; fin_cases i <;> rfl
      exact (affineIndependent_equiv' e hcomp).mp hncol
  · intro hGP p₁ p₂ p₃ hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃
    rw [← affineIndependent_iff_not_collinear_set]
    let a₁ : S := ⟨p₁, hp₁⟩
    let a₂ : S := ⟨p₂, hp₂⟩
    let a₃ : S := ⟨p₃, hp₃⟩
    have ha₁₂ : a₁ ≠ a₂ := fun h ↦ h₁₂ (congrArg Subtype.val h)
    have ha₁₃ : a₁ ≠ a₃ := fun h ↦ h₁₃ (congrArg Subtype.val h)
    have ha₂₃ : a₂ ≠ a₃ := fun h ↦ h₂₃ (congrArg Subtype.val h)
    have hs : ({a₁, a₂, a₃} : Finset S).card ≤ 2 + 1 := by
      have hc : ({a₁, a₂, a₃} : Finset S).card = 3 :=
        Finset.card_eq_three.mpr ⟨a₁, a₂, a₃, ha₁₂, ha₁₃, ha₂₃, rfl⟩
      omega
    have haff := hGP {a₁, a₂, a₃} hs
    let e := fin3EquivFinset ha₁₂ ha₁₃ ha₂₃
    have hcomp : (fun x : ({a₁, a₂, a₃} : Finset S) ↦ (x.1 : EuclideanSpace ℝ (Fin 2))) ∘ e =
        ![p₁, p₂, p₃] := by
      funext i; fin_cases i <;> rfl
    exact (affineIndependent_equiv' e hcomp).mpr haff

/-! ### Section 2: $3 \times 3$ Determinant Collinearity Criterion and Benchmarks -/

/-- The $3 \times 3$ augmented coordinate matrix
$\begin{pmatrix} 1 & x_1 & y_1 \\ 1 & x_2 & y_2 \\ 1 & x_3 & y_3 \end{pmatrix}$
for three points `p₁, p₂, p₃` in `EuclideanSpace ℝ (Fin 2)`. -/
def collinearDetMatrix (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    let pt : EuclideanSpace ℝ (Fin 2) := match i with | 0 => p₁ | 1 => p₂ | 2 => p₃
    match j with | 0 => 1 | 1 => pt 0 | 2 => pt 1

/-- Definitional unfolding of `Papers.«arxiv-2602.21275».collinearDetMatrix`. -/
theorem collinearDetMatrix_def (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    collinearDetMatrix p₁ p₂ p₃ =
      Matrix.of fun i j ↦
        let pt : EuclideanSpace ℝ (Fin 2) := match i with | 0 => p₁ | 1 => p₂ | 2 => p₃
        match j with | 0 => 1 | 1 => pt 0 | 2 => pt 1 :=
  (rfl)

/-- Explicit polynomial expansion of `(collinearDetMatrix p₁ p₂ p₃).det`. -/
theorem collinearDetMatrix_det_eq (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    (collinearDetMatrix p₁ p₂ p₃).det =
      (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) := by
  rw [collinearDetMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring

private lemma collinearDetMatrix_det_eq_homogTriangleDet
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    (collinearDetMatrix p₁ p₂ p₃).det =
      Polygon.homogTriangleDet ![p₁ 0, p₁ 1, 1] ![p₂ 0, p₂ 1, 1] ![p₃ 0, p₃ 1, 1] := by
  rw [collinearDetMatrix_det_eq, Polygon.homogTriangleDet_eq_poly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Three points in `EuclideanSpace ℝ (Fin 2)` are collinear iff the $3 \times 3$ determinant
`(collinearDetMatrix p₁ p₂ p₃).det` vanishes. -/
theorem collinear_triple_iff_det_eq_zero (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (collinearDetMatrix p₁ p₂ p₃).det = 0 := by
  let P : Fin 3 → Fin 2 → ℝ := fun i ↦ WithLp.ofLp (![p₁, p₂, p₃] i)
  have hbridge : Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      Polygon.IsPlanarCollinear P := by
    rw [Polygon.isPlanarCollinear_iff]
    constructor
    · intro hcol
      rw [collinear_iff_of_mem (Set.mem_insert p₁ _)] at hcol
      obtain ⟨v, hv⟩ := hcol
      by_cases hv0 : v = 0
      · refine ⟨1, 0, -p₁ 0, Or.inl one_ne_zero, fun i ↦ ?_⟩
        have hmem : ![p₁, p₂, p₃] i ∈ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
          fin_cases i <;> simp
        obtain ⟨r, hr⟩ := hv _ hmem
        have hpi : ![p₁, p₂, p₃] i = p₁ := by simpa [hv0] using hr
        have h0 : P i 0 = p₁ 0 := by simp [P, hpi]
        rw [h0]
        ring
      · have hvne : v 1 ≠ 0 ∨ -v 0 ≠ 0 := by
          by_contra h
          push Not at h
          apply hv0
          ext c
          fin_cases c
          · simpa using h.2
          · simpa using h.1
        refine ⟨v 1, -v 0, -(v 1 * p₁ 0 - v 0 * p₁ 1), hvne, fun i ↦ ?_⟩
        have hmem : ![p₁, p₂, p₃] i ∈ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
          fin_cases i <;> simp
        obtain ⟨r, hr⟩ := hv _ hmem
        have h0 : P i 0 = r * v 0 + p₁ 0 := by
          simp [P, hr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : P i 1 = r * v 1 + p₁ 1 := by
          simp [P, hr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h0, h1]
        ring
    · rintro ⟨a, b, c, hab, hline⟩
      rw [collinear_iff_of_mem (Set.mem_insert p₁ _)]
      refine ⟨WithLp.toLp 2 ![-b, a], fun q hq ↦ ?_⟩
      have hq' : ∃ i : Fin 3, ![p₁, p₂, p₃] i = q := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨i, rfl⟩ := hq'
      have hp1 : a * p₁ 0 + b * p₁ 1 + c = 0 := by simpa [P] using hline 0
      have hpi : a * (![p₁, p₂, p₃] i) 0 + b * (![p₁, p₂, p₃] i) 1 + c = 0 := by
        simpa [P] using hline i
      have hdiff : a * ((![p₁, p₂, p₃] i) 0 - p₁ 0) + b * ((![p₁, p₂, p₃] i) 1 - p₁ 1) = 0 := by
        linarith
      rcases hab with ha | hb
      · refine ⟨((![p₁, p₂, p₃] i) 1 - p₁ 1) / a, ?_⟩
        ext idx
        fin_cases idx
        · change (![p₁, p₂, p₃] i) 0 = ((![p₁, p₂, p₃] i) 1 - p₁ 1) / a * (-b) + p₁ 0
          field_simp [ha]
          linarith
        · change (![p₁, p₂, p₃] i) 1 = ((![p₁, p₂, p₃] i) 1 - p₁ 1) / a * a + p₁ 1
          field_simp [ha]
          ring
      · refine ⟨-(((![p₁, p₂, p₃] i) 0 - p₁ 0) / b), ?_⟩
        ext idx
        fin_cases idx
        · change (![p₁, p₂, p₃] i) 0 = -(((![p₁, p₂, p₃] i) 0 - p₁ 0) / b) * (-b) + p₁ 0
          field_simp [hb]
          ring
        · change (![p₁, p₂, p₃] i) 1 = -(((![p₁, p₂, p₃] i) 0 - p₁ 0) / b) * a + p₁ 1
          field_simp [hb]
          linarith
  rw [hbridge, Polygon.isPlanarCollinear_iff_homogTriangleDet_eq_zero,
    collinearDetMatrix_det_eq_homogTriangleDet]
  constructor
  · intro h
    simpa [P] using h 0 1 2
  · intro h i j k
    have h012 : Polygon.homogTriangleDet ![P 0 0, P 0 1, 1] ![P 1 0, P 1 1, 1]
        ![P 2 0, P 2 1, 1] = 0 := by
      simpa [P] using h
    by_cases hij : i = j
    · subst hij; exact Polygon.homogTriangleDet_self_left _ _
    · by_cases hjk : j = k
      · subst hjk; exact Polygon.homogTriangleDet_self_right _ _
      · by_cases hik : i = k
        · subst hik; exact Polygon.homogTriangleDet_self_outer _ _
        · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
          have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
          have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
          rcases hi with rfl | rfl | rfl <;>
            rcases hj with rfl | rfl | rfl <;>
            rcases hk with rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hij
            | exact absurd rfl hjk
            | exact absurd rfl hik
            | exact h012
            | (rw [Polygon.homogTriangleDet_swap_right, h012, neg_zero])
            | (rw [Polygon.homogTriangleDet_swap_left, h012, neg_zero])
            | (rw [Polygon.homogTriangleDet_cycle, h012])
            | (rw [Polygon.homogTriangleDet_cycle, Polygon.homogTriangleDet_cycle, h012])
            | (rw [Polygon.homogTriangleDet_swap_left, Polygon.homogTriangleDet_cycle,
                h012, neg_zero])

/-- The four corners of the unit square in `EuclideanSpace ℝ (Fin 2)` contain no three collinear
points. -/
theorem noThreeCollinear_unitSquare :
    NoThreeCollinear ℝ
      ({!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro p₁ p₂ p₃ hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ hcol
  rw [collinear_triple_iff_det_eq_zero, collinearDetMatrix_det_eq] at hcol
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂ hp₃
  rcases hp₁ with rfl | rfl | rfl | rfl <;>
    rcases hp₂ with rfl | rfl | rfl | rfl <;>
    rcases hp₃ with rfl | rfl | rfl | rfl <;>
    first
    | exact h₁₂ rfl
    | exact h₁₃ rfl
    | exact h₂₃ rfl
    | simp at hcol

/-- The diagonal triple `{(0, 0), (1, 1), (2, 2)}` in `EuclideanSpace ℝ (Fin 2)` fails
`NoThreeCollinear`. -/
theorem not_noThreeCollinear_diagonal_triple :
    ¬ NoThreeCollinear ℝ
      ({!₂[0, 0], !₂[1, 1], !₂[2, 2]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have h₁₂ : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 1] := by
    intro heq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    norm_num at h0
  have h₁₃ : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 2] := by
    intro heq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    norm_num at h0
  have h₂₃ : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 2] := by
    intro heq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    norm_num at h0
  apply h (by simp) (by simp) (by simp) h₁₂ h₁₃ h₂₃
  rw [collinear_triple_iff_det_eq_zero, collinearDetMatrix_det_eq]
  norm_num

/-! ### Section 3: The Symmetric Pair-Point Construction -/

section PairPoint

/-- The planar point $P_{i,j} = (t_i + t_j, t_i^2 + t_i t_j + t_j^2)$ associated with a real
sequence `t : ℕ → ℝ` and index pair `(i, j)`. -/
noncomputable def pairPoint (t : ℕ → ℝ) (i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t i + t j, t i ^ 2 + t i * t j + t j ^ 2]

/-- Definitional unfolding of `Papers.«arxiv-2602.21275».pairPoint`. -/
theorem pairPoint_def (t : ℕ → ℝ) (i j : ℕ) :
    pairPoint t i j = WithLp.toLp 2 ![t i + t j, t i ^ 2 + t i * t j + t j ^ 2] :=
  (rfl)

@[simp, grind =]
theorem pairPoint_apply_zero (t : ℕ → ℝ) (i j : ℕ) :
    pairPoint t i j 0 = t i + t j :=
  (rfl)

@[simp, grind =]
theorem pairPoint_apply_one (t : ℕ → ℝ) (i j : ℕ) :
    pairPoint t i j 1 = t i ^ 2 + t i * t j + t j ^ 2 :=
  (rfl)

/-- `Papers.«arxiv-2602.21275».pairPoint` is symmetric in its index arguments. -/
theorem pairPoint_symm (t : ℕ → ℝ) (i j : ℕ) : pairPoint t i j = pairPoint t j i := by
  ext c
  fin_cases c <;> simp <;> ring

/-- The symmetric-square lift `Sym2 ℕ → EuclideanSpace ℝ (Fin 2)` sending `s(i, j)` to
`pairPoint t i j`. -/
noncomputable def pairSym2 (t : ℕ → ℝ) : Sym2 ℕ → EuclideanSpace ℝ (Fin 2) :=
  Sym2.lift ⟨pairPoint t, fun _ _ ↦ pairPoint_symm t _ _⟩

/-- Definitional unfolding of `Papers.«arxiv-2602.21275».pairSym2`. -/
theorem pairSym2_def (t : ℕ → ℝ) :
    pairSym2 t = Sym2.lift ⟨pairPoint t, fun _ _ ↦ pairPoint_symm t _ _⟩ :=
  (rfl)

@[simp, grind =]
theorem pairSym2_mk (t : ℕ → ℝ) (i j : ℕ) : pairSym2 t s(i, j) = pairPoint t i j :=
  (rfl)

/-- The infinite planar set $A = \{P_{i,j} : i < j\}$ generated by `t : ℕ → ℝ`. -/
def pairPointSet (t : ℕ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ i j : ℕ, i < j ∧ pairPoint t i j = p}

/-- Membership characterization for `Papers.«arxiv-2602.21275».pairPointSet`. -/
theorem mem_pairPointSet_iff {t : ℕ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pairPointSet t ↔ ∃ i j : ℕ, i < j ∧ pairPoint t i j = p :=
  Iff.rfl

/-- Unordered-pair membership characterization for `Papers.«arxiv-2602.21275».pairPointSet`. -/
theorem mem_pairPointSet_iff_sym2 {t : ℕ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pairPointSet t ↔ ∃ e : Sym2 ℕ, ¬ e.IsDiag ∧ pairSym2 t e = p := by
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨s(i, j), by simp [Sym2.mk_isDiag_iff, hij.ne], rfl⟩
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he
      rcases hab.lt_or_gt with h | h
      · exact ⟨a, b, h, rfl⟩
      · exact ⟨b, a, h, pairPoint_symm t b a⟩

/-- Any pair-point `pairPoint t i j` with distinct indices `i ≠ j` belongs to `pairPointSet t`. -/
theorem pairPoint_mem_pairPointSet_of_ne (t : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j) :
    pairPoint t i j ∈ pairPointSet t := by
  rcases hij.lt_or_gt with h | h
  · exact ⟨i, j, h, rfl⟩
  · exact ⟨j, i, h, pairPoint_symm t j i⟩

/-- The finite restriction `{P_{i,j} : i < j < N}` of `pairPointSet t` as a `Finset`. -/
noncomputable def finPairPointSet (t : ℕ → ℝ) (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ({p ∈ (Finset.range N).offDiag | p.1 < p.2}).image fun p ↦ pairPoint t p.1 p.2

/-- Definitional unfolding of `Papers.«arxiv-2602.21275».finPairPointSet`. -/
theorem finPairPointSet_def (t : ℕ → ℝ) (N : ℕ) :
    finPairPointSet t N =
      ({p ∈ (Finset.range N).offDiag | p.1 < p.2}).image fun p ↦ pairPoint t p.1 p.2 :=
  (rfl)

/-- Every point of `finPairPointSet t N` lies in `pairPointSet t`. -/
theorem finPairPointSet_subset_pairPointSet (t : ℕ → ℝ) (N : ℕ) :
    (finPairPointSet t N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ pairPointSet t := by
  classical
  intro x hx
  rw [Finset.mem_coe, finPairPointSet_def, Finset.mem_image] at hx
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx
  simp only [Finset.mem_filter, Finset.mem_offDiag] at hij
  exact ⟨i, j, hij.2, rfl⟩

/-- Any three pair-points `P_{i,j}, P_{j,k}, P_{i,k}` forming a triangle on three indices are
collinear (for every sequence `t : ℕ → ℝ`). -/
theorem collinear_pairPoint_triangle (t : ℕ → ℝ) (i j k : ℕ) :
    Collinear ℝ ({pairPoint t i j, pairPoint t j k, pairPoint t i k} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_triple_iff_det_eq_zero, collinearDetMatrix_det_eq]
  simp only [pairPoint_apply_zero, pairPoint_apply_one]
  ring

end PairPoint

end Papers.arxiv_2602_21275
