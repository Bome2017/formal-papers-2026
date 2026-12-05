module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24514.Preliminaries

import TauCeti.Geometry.RealAlgebraic.CAD.Partition

/-!
# Explicit Unit-Disk Cylindrical Algebraic Decomposition (Example 1 and Figure 1)

This module formalizes Example 1 and Figure 1 (`\label{fig:cad_example}`, `sections/cad.tex` lines
60–63 and `sections/figure.tex`) of *Exact Evaluation of Probabilistic Programs with Cylindrical
Algebraic Decomposition* (`arXiv:2606.24514v1`) under standard Lean axioms, constructing the
explicit 1-cell decomposition `unitDiskCAD1` and 2-cell decomposition `unitDiskCAD2` of `ℝ²` and
proving that `unitDiskCAD2` is a CAD adapted to both the unit circle polynomial `x₁² + x₂² - 1`
and the unit circle / closed unit disk sets.

## Main declarations

- `Papers.arxiv_2606_24514.unitDiskCell1_lt_neg_one`,
  `Papers.arxiv_2606_24514.unitDiskCell1_eq_neg_one`,
  `Papers.arxiv_2606_24514.unitDiskCell1_Ioo`,
  `Papers.arxiv_2606_24514.unitDiskCell1_eq_one`,
  `Papers.arxiv_2606_24514.unitDiskCell1_gt_one`,
  `Papers.arxiv_2606_24514.unitDiskCAD1`, `Papers.arxiv_2606_24514.isCAD_unitDiskCAD1`,
  `Papers.arxiv_2606_24514.unitDiskCAD1_eq`: explicit 5-cell CAD of `ℝ¹`.
- `Papers.arxiv_2606_24514.unitCirclePoly`, `Papers.arxiv_2606_24514.unitCircleSet`,
  `Papers.arxiv_2606_24514.closedUnitDiskSet`, `Papers.arxiv_2606_24514.unitDiskCAD2`,
  `Papers.arxiv_2606_24514.isCAD_unitDiskCAD2`,
  `Papers.arxiv_2606_24514.image_tail_unitDiskCAD2`,
  `Papers.arxiv_2606_24514.isCADAdaptedToPolys_unitDiskCAD2`,
  `Papers.arxiv_2606_24514.isCADAdaptedToSets_unitDiskCAD2`: explicit 2D unit-disk CAD and
  adaptedness proofs.

## Source correspondence

- Section 2 (`\label{sec:prelim}` in `sections/cad.tex`, Example 1 lines 60–63, and Figure 1
  `\label{fig:cad_example}` in `sections/figure.tex`): all declarations in this module.

## Formalization Notes

None.
-/

public section

open Function MvPolynomial Set

namespace Papers.arxiv_2606_24514

variable {n : ℕ}

/-- The 1D open interval cell `(-∞, -1)` in `Fin 1 → ℝ`. -/
def unitDiskCell1_lt_neg_one : Set (Fin 1 → ℝ) := {x | x 0 < -1}

/-- The 1D point cell `{-1}` in `Fin 1 → ℝ`. -/
def unitDiskCell1_eq_neg_one : Set (Fin 1 → ℝ) := {x | x 0 = -1}

/-- The 1D open interval cell `(-1, 1)` in `Fin 1 → ℝ`. -/
def unitDiskCell1_Ioo : Set (Fin 1 → ℝ) := {x | -1 < x 0 ∧ x 0 < 1}

/-- The 1D point cell `{1}` in `Fin 1 → ℝ`. -/
def unitDiskCell1_eq_one : Set (Fin 1 → ℝ) := {x | x 0 = 1}

/-- The 1D open interval cell `(1, ∞)` in `Fin 1 → ℝ`. -/
def unitDiskCell1_gt_one : Set (Fin 1 → ℝ) := {x | 1 < x 0}

/-- The 1-cell decomposition `𝒮₁ = {(-∞, -1), {-1}, (-1, 1), {1}, (1, ∞)}` of `ℝ¹` for the unit
disk CAD example, defined as the stack cells over `ℝ⁰` cut out by `-1 < 1`. -/
noncomputable def unitDiskCAD1 : Set (Set (Fin 1 → ℝ)) :=
  TauCeti.stackCells (Set.univ : Set (Fin 0 → ℝ))
    (fun (i : Fin 2) (_ : ↑(Set.univ : Set (Fin 0 → ℝ))) ↦ if i = 0 then (-1 : ℝ) else 1)

/-- `unitDiskCAD1` is a cylindrical algebraic decomposition of `ℝ¹`. -/
theorem isCAD_unitDiskCAD1 : TauCeti.IsCAD 1 unitDiskCAD1 := by
  refine TauCeti.isCAD_stackCells_const (c := fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 1) ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The 5 cells of `unitDiskCAD1` are precisely `(-∞, -1)`, `{-1}`, `(-1, 1)`, `{1}`, and
`(1, ∞)`. -/
theorem unitDiskCAD1_eq :
    unitDiskCAD1 =
      {unitDiskCell1_lt_neg_one, unitDiskCell1_eq_neg_one, unitDiskCell1_Ioo,
        unitDiskCell1_eq_one, unitDiskCell1_gt_one} := by
  let θ₀ : Fin 2 → ↑(Set.univ : Set (Fin 0 → ℝ)) → ℝ :=
    fun i _ ↦ if i = 0 then (-1 : ℝ) else 1
  have hmono : ∀ x, Monotone fun i ↦ θ₀ i x := by
    intro _ i j hij; fin_cases i <;> fin_cases j <;> simp_all [θ₀]
  have hsec0 : TauCeti.cylinder Set.univ '' TauCeti.sectionSet θ₀ 0 =
      unitDiskCell1_eq_neg_one := by
    ext x; rw [TauCeti.mem_image_cylinder]; simp [θ₀, unitDiskCell1_eq_neg_one, eq_comm]
  have hsec1 : TauCeti.cylinder Set.univ '' TauCeti.sectionSet θ₀ 1 =
      unitDiskCell1_eq_one := by
    ext x; rw [TauCeti.mem_image_cylinder]; simp [θ₀, unitDiskCell1_eq_one, eq_comm]
  have hsect0 : TauCeti.cylinder Set.univ '' TauCeti.sectorSet θ₀ 0 =
      unitDiskCell1_lt_neg_one := by
    ext x; rw [TauCeti.mem_image_cylinder, TauCeti.sectorSet_zero hmono]
    simp [θ₀, unitDiskCell1_lt_neg_one]
  have hsect1 : TauCeti.cylinder Set.univ '' TauCeti.sectorSet θ₀ 1 =
      unitDiskCell1_Ioo := by
    ext x; have h1 : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
    rw [TauCeti.mem_image_cylinder, h1, TauCeti.sectorSet_castSucc_succ hmono 0]
    simp [θ₀, unitDiskCell1_Ioo]
  have hsect2 : TauCeti.cylinder Set.univ '' TauCeti.sectorSet θ₀ 2 =
      unitDiskCell1_gt_one := by
    ext x; have h2 : (2 : Fin 3) = Fin.last 2 := rfl
    rw [TauCeti.mem_image_cylinder, h2, TauCeti.sectorSet_last hmono]
    simp [θ₀, unitDiskCell1_gt_one, Fin.last]
  ext E
  change E ∈ TauCeti.stackCells Set.univ θ₀ ↔
    E ∈ ({unitDiskCell1_lt_neg_one, unitDiskCell1_eq_neg_one, unitDiskCell1_Ioo,
      unitDiskCell1_eq_one, unitDiskCell1_gt_one} : Set (Set (Fin 1 → ℝ)))
  rw [TauCeti.mem_stackCells, Fin.exists_fin_two, Fin.exists_fin_succ, Fin.exists_fin_two]
  have h2eq : (Fin.succ 1 : Fin 3) = 2 := rfl
  rw [Fin.succ_zero_eq_one, h2eq, hsec0, hsec1, hsect0, hsect1, hsect2]
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The unit circle polynomial `p(x₁, x₂) = x₁² + x₂² - 1` in `MvPolynomial (Fin 2) ℝ`, where
coordinate `1` is the base coordinate `x₁` and coordinate `0` is the vertical coordinate `x₂`. -/
noncomputable def unitCirclePoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 - 1

/-- Explicit definitional formula for `unitCirclePoly`. -/
theorem unitCirclePoly_def :
    unitCirclePoly = MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 - 1 := by rfl

/-- Evaluating `unitCirclePoly` at `x : Fin 2 → ℝ` gives `x 1 ^ 2 + x 0 ^ 2 - 1`. -/
@[simp, grind =]
theorem eval_unitCirclePoly (x : Fin 2 → ℝ) :
    MvPolynomial.eval x unitCirclePoly = x 1 ^ 2 + x 0 ^ 2 - 1 := by
  simp [unitCirclePoly]

/-- The unit circle `{(x₁, x₂) ∈ ℝ² | x₁² + x₂² = 1}`. -/
def unitCircleSet : Set (Fin 2 → ℝ) := {x | x 1 ^ 2 + x 0 ^ 2 = 1}

/-- Membership characterization for `unitCircleSet`. -/
@[simp, grind =]
theorem mem_unitCircleSet (x : Fin 2 → ℝ) : x ∈ unitCircleSet ↔ x 1 ^ 2 + x 0 ^ 2 = 1 := by rfl

/-- The closed unit disk `{(x₁, x₂) ∈ ℝ² | x₁² + x₂² ≤ 1}`. -/
def closedUnitDiskSet : Set (Fin 2 → ℝ) := {x | x 1 ^ 2 + x 0 ^ 2 ≤ 1}

/-- Membership characterization for `closedUnitDiskSet`. -/
@[simp, grind =]
theorem mem_closedUnitDiskSet (x : Fin 2 → ℝ) :
    x ∈ closedUnitDiskSet ↔ x 1 ^ 2 + x 0 ^ 2 ≤ 1 := by rfl

/-- The two semicircle section functions `ξ_{(-1, 1), 0}(x₁) = -√(1 - x₁²)` and
`ξ_{(-1, 1), 1}(x₁) = √(1 - x₁²)` over the open interval cell `(-1, 1)`. -/
noncomputable def unitDiskIooStack (i : Fin 2) (x : unitDiskCell1_Ioo) : ℝ :=
  if i = 0 then -Real.sqrt (1 - x.1 0 ^ 2) else Real.sqrt (1 - x.1 0 ^ 2)

/-- Number of sections above each 1-cell `C` in the 2D unit-disk CAD: `2` sections over `(-1, 1)`,
`1` section over `{-1}` and `{1}`, and `0` sections over `(-∞, -1)` and `(1, ∞)`. -/
noncomputable def unitDiskStackCount (C : Set (Fin 1 → ℝ)) : ℕ :=
  @ite _ (C = unitDiskCell1_Ioo) (Classical.dec _) 2
    (@ite _ (C = unitDiskCell1_eq_neg_one ∨ C = unitDiskCell1_eq_one) (Classical.dec _) 1 0)

/-- Section functions `ξ_{C, i} : C → ℝ` above each 1-cell `C` in the 2D unit-disk CAD:
`±√(1 - x₁²)` over `(-1, 1)` and `0` over `{-1}` and `{1}`. -/
noncomputable def unitDiskStackFun (C : Set (Fin 1 → ℝ)) :
    Fin (unitDiskStackCount C) → C → ℝ :=
  fun i x ↦
    @ite _ (C = unitDiskCell1_Ioo) (Classical.dec _)
      (if i.1 = 0 then -Real.sqrt (1 - x.1 0 ^ 2) else Real.sqrt (1 - x.1 0 ^ 2)) 0

/-- The 2-cell decomposition `𝒮₂` of `ℝ²` adapted to the unit circle and closed unit disk. -/
noncomputable def unitDiskCAD2 : Set (Set (Fin 2 → ℝ)) :=
  ⋃ C ∈ unitDiskCAD1, TauCeti.stackCells C (unitDiskStackFun C)

private lemma one_sub_sq_pos_of_mem_unitDiskCell1_Ioo {x : Fin 1 → ℝ}
    (hx : x ∈ unitDiskCell1_Ioo) : 0 < 1 - x 0 ^ 2 := by
  have h2 : x 0 ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using abs_lt.mpr hx)
  linarith

private lemma tail_apply_zero (y : Fin 2 → ℝ) : Fin.tail y 0 = y 1 := rfl

private lemma strictMono_unitDiskIooStack (x : unitDiskCell1_Ioo) :
    StrictMono (fun i : Fin 2 ↦ unitDiskIooStack i x) := by
  intro i j hij
  have hpos : 0 < Real.sqrt (1 - x.1 0 ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_unitDiskCell1_Ioo x.2)
  fin_cases i <;> fin_cases j <;> simp_all [unitDiskIooStack]

private lemma image_cylinder_sectionSet_unitDiskIooStack_zero :
    TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectionSet unitDiskIooStack 0 =
      Fin.tail ⁻¹' unitDiskCell1_Ioo ∩
        ({y : Fin 2 → ℝ | MvPolynomial.eval y (MvPolynomial.X 0) ≤ 0} ∩
          {y : Fin 2 → ℝ | MvPolynomial.eval y unitCirclePoly = 0}) := by
  ext y
  rw [TauCeti.mem_image_cylinder]
  simp only [TauCeti.mem_sectionSet, unitDiskIooStack, ↓reduceIte, tail_apply_zero,
    mem_inter_iff, mem_preimage, mem_ofPred_eq, eval_X, eval_unitCirclePoly]
  refine ⟨fun ⟨hy, hEq⟩ ↦ ⟨hy, ?_, ?_⟩, fun ⟨hy, hy0, hEq⟩ ↦ ⟨hy, ?_⟩⟩
  · rw [← hEq]; linarith [Real.sqrt_nonneg (1 - y 1 ^ 2)]
  · have hnonneg : 0 ≤ 1 - y 1 ^ 2 := (one_sub_sq_pos_of_mem_unitDiskCell1_Ioo hy).le
    have hsq : y 0 ^ 2 = 1 - y 1 ^ 2 := by rw [← hEq, neg_sq, Real.sq_sqrt hnonneg]
    linarith
  · have hsq : 1 - y 1 ^ 2 = y 0 ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos hy0, neg_neg]

private lemma image_cylinder_sectionSet_unitDiskIooStack_one :
    TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectionSet unitDiskIooStack 1 =
      Fin.tail ⁻¹' unitDiskCell1_Ioo ∩
        ({y : Fin 2 → ℝ | 0 ≤ MvPolynomial.eval y (MvPolynomial.X 0)} ∩
          {y : Fin 2 → ℝ | MvPolynomial.eval y unitCirclePoly = 0}) := by
  ext y
  rw [TauCeti.mem_image_cylinder]
  simp only [TauCeti.mem_sectionSet, unitDiskIooStack, Fin.isValue, one_ne_zero, ↓reduceIte,
    tail_apply_zero, mem_inter_iff, mem_preimage, mem_ofPred_eq, eval_X, eval_unitCirclePoly]
  refine ⟨fun ⟨hy, hEq⟩ ↦ ⟨hy, ?_, ?_⟩, fun ⟨hy, hy0, hEq⟩ ↦ ⟨hy, ?_⟩⟩
  · rw [← hEq]; exact Real.sqrt_nonneg _
  · have hnonneg : 0 ≤ 1 - y 1 ^ 2 := (one_sub_sq_pos_of_mem_unitDiskCell1_Ioo hy).le
    have hsq : y 0 ^ 2 = 1 - y 1 ^ 2 := by rw [← hEq, Real.sq_sqrt hnonneg]
    linarith
  · have hsq : 1 - y 1 ^ 2 = y 0 ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hy0]

private lemma image_cylinder_sectorSet_unitDiskIooStack_zero :
    TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectorSet unitDiskIooStack 0 =
      Fin.tail ⁻¹' unitDiskCell1_Ioo ∩
        ({y : Fin 2 → ℝ | MvPolynomial.eval y (MvPolynomial.X 0) < 0} ∩
          {y : Fin 2 → ℝ | 0 < MvPolynomial.eval y unitCirclePoly}) := by
  have hmono : ∀ x, Monotone (fun i ↦ unitDiskIooStack i x) :=
    fun x ↦ (strictMono_unitDiskIooStack x).monotone
  ext y
  rw [TauCeti.mem_image_cylinder, TauCeti.sectorSet_zero hmono]
  simp only [mem_ofPred_eq, unitDiskIooStack, Fin.isValue, ↓reduceIte, tail_apply_zero,
    mem_inter_iff, mem_preimage, eval_X, eval_unitCirclePoly]
  refine ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy, ?_, ?_⟩, fun ⟨hy, hy0, hpos⟩ ↦ ⟨hy, ?_⟩⟩
  · linarith [Real.sqrt_nonneg (1 - y 1 ^ 2)]
  · have hlt' : Real.sqrt (1 - y 1 ^ 2) < -y 0 := by linarith
    have hsq := (Real.sqrt_lt' (by linarith [Real.sqrt_nonneg (1 - y 1 ^ 2)])).mp hlt'
    linarith
  · have hlt' : Real.sqrt (1 - y 1 ^ 2) < -y 0 := (Real.sqrt_lt' (by linarith)).mpr (by linarith)
    linarith

private lemma image_cylinder_sectorSet_unitDiskIooStack_one :
    TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectorSet unitDiskIooStack 1 =
      Fin.tail ⁻¹' unitDiskCell1_Ioo ∩
        {y : Fin 2 → ℝ | MvPolynomial.eval y unitCirclePoly < 0} := by
  have hmono : ∀ x, Monotone (fun i ↦ unitDiskIooStack i x) :=
    fun x ↦ (strictMono_unitDiskIooStack x).monotone
  ext y
  have h1 : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  rw [TauCeti.mem_image_cylinder, h1, TauCeti.sectorSet_castSucc_succ hmono 0]
  simp only [mem_ofPred_eq, unitDiskIooStack, Fin.castSucc_zero, Fin.isValue, ↓reduceIte,
    Fin.succ_zero_eq_one, one_ne_zero, tail_apply_zero, mem_inter_iff, mem_preimage,
    eval_unitCirclePoly]
  refine ⟨fun ⟨hy, hlt1, hlt2⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hneg⟩ ↦ ⟨hy, ?_⟩⟩
  · have hnonneg : 0 ≤ 1 - y 1 ^ 2 := (one_sub_sq_pos_of_mem_unitDiskCell1_Ioo hy).le
    have hsq : |y 0| ^ 2 < (Real.sqrt (1 - y 1 ^ 2)) ^ 2 :=
      sq_lt_sq.mpr (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using abs_lt.mpr ⟨hlt1, hlt2⟩)
    rw [sq_abs, Real.sq_sqrt hnonneg] at hsq
    linarith
  · exact abs_lt.mp ((Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith))

private lemma image_cylinder_sectorSet_unitDiskIooStack_two :
    TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectorSet unitDiskIooStack 2 =
      Fin.tail ⁻¹' unitDiskCell1_Ioo ∩
        ({y : Fin 2 → ℝ | 0 < MvPolynomial.eval y (MvPolynomial.X 0)} ∩
          {y : Fin 2 → ℝ | 0 < MvPolynomial.eval y unitCirclePoly}) := by
  have hmono : ∀ x, Monotone (fun i ↦ unitDiskIooStack i x) :=
    fun x ↦ (strictMono_unitDiskIooStack x).monotone
  ext y
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [TauCeti.mem_image_cylinder, h2, TauCeti.sectorSet_last hmono]
  simp only [mem_ofPred_eq, hlast, unitDiskIooStack, Fin.isValue, one_ne_zero, ↓reduceIte,
    tail_apply_zero, mem_inter_iff, mem_preimage, eval_X, eval_unitCirclePoly]
  refine ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy, ?_, ?_⟩, fun ⟨hy, hy0, hpos⟩ ↦ ⟨hy, ?_⟩⟩
  · linarith [Real.sqrt_nonneg (1 - y 1 ^ 2)]
  · have hsq := (Real.sqrt_lt' (by linarith [Real.sqrt_nonneg (1 - y 1 ^ 2)])).mp hlt
    linarith
  · exact (Real.sqrt_lt' hy0).mpr (by linarith)

private lemma isSemialgebraicStack_unitDiskCell1_Ioo :
    TauCeti.IsSemialgebraicStack unitDiskCell1_Ioo unitDiskIooStack := by
  have hcont_sqrt : Continuous (fun x : unitDiskCell1_Ioo ↦ Real.sqrt (1 - x.1 0 ^ 2)) :=
    Real.continuous_sqrt.comp
      (continuous_const.sub (((continuous_apply 0).comp continuous_subtype_val).pow 2))
  have hc (i : Fin 2) : Continuous (unitDiskIooStack i) := by
    fin_cases i
    · exact hcont_sqrt.neg
    · exact hcont_sqrt
  have htail : TauCeti.IsSemialgebraic (Fin.tail ⁻¹' unitDiskCell1_Ioo : Set (Fin 2 → ℝ)) :=
    (isCAD_unitDiskCAD1.isSemialgebraic (by rw [unitDiskCAD1_eq]; simp)).preimage_tail
  refine ⟨hc, strictMono_unitDiskIooStack, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · change TauCeti.IsSemialgebraic
        (TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectionSet unitDiskIooStack 0)
      rw [image_cylinder_sectionSet_unitDiskIooStack_zero]
      exact htail.inter ((TauCeti.isSemialgebraic_eval_nonpos _).inter
        (TauCeti.isSemialgebraic_eval_eq_zero _))
    · change TauCeti.IsSemialgebraic
        (TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectionSet unitDiskIooStack 1)
      rw [image_cylinder_sectionSet_unitDiskIooStack_one]
      exact htail.inter ((TauCeti.isSemialgebraic_eval_nonneg _).inter
        (TauCeti.isSemialgebraic_eval_eq_zero _))
  · fin_cases j
    · change TauCeti.IsSemialgebraic
        (TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectorSet unitDiskIooStack 0)
      rw [image_cylinder_sectorSet_unitDiskIooStack_zero]
      exact htail.inter ((TauCeti.isSemialgebraic_eval_neg _).inter
        (TauCeti.isSemialgebraic_eval_pos _))
    · change TauCeti.IsSemialgebraic
        (TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectorSet unitDiskIooStack 1)
      rw [image_cylinder_sectorSet_unitDiskIooStack_one]
      exact htail.inter (TauCeti.isSemialgebraic_eval_neg _)
    · change TauCeti.IsSemialgebraic
        (TauCeti.cylinder unitDiskCell1_Ioo '' TauCeti.sectorSet unitDiskIooStack 2)
      rw [image_cylinder_sectorSet_unitDiskIooStack_two]
      exact htail.inter ((TauCeti.isSemialgebraic_eval_pos _).inter
        (TauCeti.isSemialgebraic_eval_pos _))

private lemma isSemialgebraicStack_congr {k₁ k₂ : ℕ} {C : Set (Fin n → ℝ)}
    {θ₁ : Fin k₁ → C → ℝ} {θ₂ : Fin k₂ → C → ℝ} (hk : k₁ = k₂) (hθ : HEq θ₁ θ₂)
    (h : TauCeti.IsSemialgebraicStack C θ₂) :
    TauCeti.IsSemialgebraicStack C θ₁ := by
  subst hk; cases hθ; exact h

private lemma stackCells_congr {k₁ k₂ : ℕ} {C : Set (Fin n → ℝ)}
    {θ₁ : Fin k₁ → C → ℝ} {θ₂ : Fin k₂ → C → ℝ} (hk : k₁ = k₂) (hθ : HEq θ₁ θ₂) :
    TauCeti.stackCells C θ₁ = TauCeti.stackCells C θ₂ := by
  subst hk; cases hθ; rfl

private lemma heq_fin_fun {α : Type*} {k₁ k₂ : ℕ} {f : Fin k₁ → α} {g : Fin k₂ → α}
    (hk : k₁ = k₂) (hfg : ∀ i : Fin k₁, f i = g (i.cast hk)) : HEq f g := by
  subst hk; exact heq_of_eq (funext hfg)

private lemma heq_unitDiskStackFun_Ioo :
    HEq (unitDiskStackFun unitDiskCell1_Ioo) unitDiskIooStack := by
  have hcount : unitDiskStackCount unitDiskCell1_Ioo = 2 := by simp [unitDiskStackCount]
  refine heq_fin_fun hcount fun i ↦ funext fun x ↦ ?_
  have h0 : (i.cast hcount = 0) ↔ (i.1 = 0) := by simp [Fin.ext_iff]
  simp only [unitDiskStackFun, ↓reduceIte, unitDiskIooStack, h0]

private lemma heq_unitDiskStackFun_pt {C : Set (Fin 1 → ℝ)} (hIoo : C ≠ unitDiskCell1_Ioo)
    (hpt : C = unitDiskCell1_eq_neg_one ∨ C = unitDiskCell1_eq_one) :
    HEq (unitDiskStackFun C) (fun (_ : Fin 1) (_ : C) ↦ (0 : ℝ)) := by
  have hcount : unitDiskStackCount C = 1 := by simp [unitDiskStackCount, hIoo, hpt]
  refine heq_fin_fun hcount fun i ↦ funext fun x ↦ ?_
  simp [unitDiskStackFun, hIoo]

private lemma heq_unitDiskStackFun_zero {C : Set (Fin 1 → ℝ)} (hIoo : C ≠ unitDiskCell1_Ioo)
    (hpt : ¬ (C = unitDiskCell1_eq_neg_one ∨ C = unitDiskCell1_eq_one)) :
    HEq (unitDiskStackFun C)
      (fun (i : Fin 0) (x : C) ↦ MvPolynomial.eval x.1 (Fin.elim0 i)) := by
  have hcount : unitDiskStackCount C = 0 := by simp [unitDiskStackCount, hIoo, hpt]
  refine heq_fin_fun hcount fun i ↦ Fin.elim0 (i.cast hcount)

private lemma isSemialgebraicStack_unitDisk (C : Set (Fin 1 → ℝ)) (hC : C ∈ unitDiskCAD1) :
    TauCeti.IsSemialgebraicStack C (unitDiskStackFun C) := by
  have hCsemi : TauCeti.IsSemialgebraic C := isCAD_unitDiskCAD1.isSemialgebraic hC
  by_cases hIoo : C = unitDiskCell1_Ioo
  · subst hIoo
    exact isSemialgebraicStack_congr (by simp [unitDiskStackCount]) heq_unitDiskStackFun_Ioo
      isSemialgebraicStack_unitDiskCell1_Ioo
  · by_cases hpt : C = unitDiskCell1_eq_neg_one ∨ C = unitDiskCell1_eq_one
    · refine isSemialgebraicStack_congr (by simp [unitDiskStackCount, hIoo, hpt])
        (heq_unitDiskStackFun_pt hIoo hpt) ?_
      simpa using TauCeti.isSemialgebraicStack_eval hCsemi
        (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) ℝ)) fun _ _ ↦ Subsingleton.strictMono _
    · refine isSemialgebraicStack_congr (by simp [unitDiskStackCount, hIoo, hpt])
        (heq_unitDiskStackFun_zero hIoo hpt) ?_
      exact TauCeti.isSemialgebraicStack_eval hCsemi Fin.elim0
        fun _ _ ↦ Subsingleton.strictMono _

/-- `unitDiskCAD2` is a cylindrical algebraic decomposition of `ℝ²`. -/
theorem isCAD_unitDiskCAD2 : TauCeti.IsCAD 2 unitDiskCAD2 :=
  TauCeti.IsCAD.succ unitDiskStackCount unitDiskStackFun isCAD_unitDiskCAD1
    isSemialgebraicStack_unitDisk

/-- The projections of the 2-cells of `unitDiskCAD2` onto the first coordinate `x₁` recover the
1-cell decomposition `unitDiskCAD1`. -/
theorem image_tail_unitDiskCAD2 :
    image Fin.tail '' unitDiskCAD2 = unitDiskCAD1 :=
  TauCeti.image_image_tail_iUnion_stackCells fun C hC ↦
    (isSemialgebraicStack_unitDisk C hC).strictMono

private lemma signInvariant_unitCirclePoly_of_mem_stackCells_pt {C : Set (Fin 1 → ℝ)}
    (hC : ∀ x ∈ C, x 0 ^ 2 = 1) {E : Set (Fin 2 → ℝ)}
    (hE : E ∈ TauCeti.stackCells C (fun (_ : Fin 1) (_ : C) ↦ (0 : ℝ))) :
    TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x unitCirclePoly) E := by
  rw [TauCeti.signInvariant_iff_exists]
  rcases TauCeti.mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨0, fun y hy ↦ ?_⟩
    obtain ⟨hyC, hsec⟩ := TauCeti.mem_image_cylinder.mp hy
    have hy1 : y 1 ^ 2 = 1 := hC (Fin.tail y) hyC
    have hy0 : y 0 = 0 := (TauCeti.mem_sectionSet.mp hsec).symm
    simp [eval_unitCirclePoly, hy1, hy0]
  · refine ⟨1, fun y hy ↦ ?_⟩
    obtain ⟨hyC, hsect⟩ := TauCeti.mem_image_cylinder.mp hy
    have hy1 : y 1 ^ 2 = 1 := hC (Fin.tail y) hyC
    have hy0 : y 0 ≠ 0 := by
      rw [TauCeti.mem_sectorSet] at hsect
      rcases lt_or_ge (0 : Fin 1).castSucc j with hlt | hge
      · exact ne_of_gt (hsect.1 0 hlt)
      · exact ne_of_lt (hsect.2 0 hge)
    have hpos : 0 < y 1 ^ 2 + y 0 ^ 2 - 1 := by
      rw [hy1]; simpa using sq_pos_of_ne_zero hy0
    rw [eval_unitCirclePoly, sign_eq_one_iff]
    exact hpos

/-- The unit circle polynomial `x₁² + x₂² - 1` is sign-invariant on every 2-cell of
`unitDiskCAD2`. -/
theorem signInvariant_unitCirclePoly_of_mem_unitDiskCAD2 {E : Set (Fin 2 → ℝ)}
    (hE : E ∈ unitDiskCAD2) :
    TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x unitCirclePoly) E := by
  obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.mp hE
  rw [unitDiskCAD1_eq] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · rw [TauCeti.signInvariant_iff_exists]
    refine ⟨1, fun y hy ↦ ?_⟩
    have hyC : Fin.tail y ∈ unitDiskCell1_lt_neg_one := by
      rw [← TauCeti.image_tail_of_mem_stackCells
        (isSemialgebraicStack_unitDisk _ (by rw [unitDiskCAD1_eq]; simp)).strictMono hEC]
      exact mem_image_of_mem _ hy
    have hy1 : y 1 < -1 := hyC
    rw [eval_unitCirclePoly, sign_eq_one_iff]
    nlinarith [sq_nonneg (y 0)]
  · have hIoo : unitDiskCell1_eq_neg_one ≠ unitDiskCell1_Ioo := fun h ↦ by
      have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ unitDiskCell1_Ioo := by simp [unitDiskCell1_Ioo]
      rw [← h] at h0; simp [unitDiskCell1_eq_neg_one] at h0
    rw [stackCells_congr (by simp [unitDiskStackCount, hIoo])
      (heq_unitDiskStackFun_pt hIoo (Or.inl rfl))] at hEC
    exact signInvariant_unitCirclePoly_of_mem_stackCells_pt
      (fun x (hx : x 0 = -1) ↦ by simp [hx]) hEC
  · rw [stackCells_congr (by simp [unitDiskStackCount]) heq_unitDiskStackFun_Ioo] at hEC
    rw [TauCeti.signInvariant_iff_exists]
    rcases TauCeti.mem_stackCells.mp hEC with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · fin_cases i
      · refine ⟨0, fun y hy ↦ ?_⟩
        change y ∈ TauCeti.cylinder unitDiskCell1_Ioo ''
          TauCeti.sectionSet unitDiskIooStack 0 at hy
        rw [image_cylinder_sectionSet_unitDiskIooStack_zero] at hy
        exact sign_eq_zero_iff.mpr hy.2.2
      · refine ⟨0, fun y hy ↦ ?_⟩
        change y ∈ TauCeti.cylinder unitDiskCell1_Ioo ''
          TauCeti.sectionSet unitDiskIooStack 1 at hy
        rw [image_cylinder_sectionSet_unitDiskIooStack_one] at hy
        exact sign_eq_zero_iff.mpr hy.2.2
    · fin_cases j
      · refine ⟨1, fun y hy ↦ ?_⟩
        change y ∈ TauCeti.cylinder unitDiskCell1_Ioo ''
          TauCeti.sectorSet unitDiskIooStack 0 at hy
        rw [image_cylinder_sectorSet_unitDiskIooStack_zero] at hy
        exact sign_eq_one_iff.mpr hy.2.2
      · refine ⟨-1, fun y hy ↦ ?_⟩
        change y ∈ TauCeti.cylinder unitDiskCell1_Ioo ''
          TauCeti.sectorSet unitDiskIooStack 1 at hy
        rw [image_cylinder_sectorSet_unitDiskIooStack_one] at hy
        exact sign_eq_neg_one_iff.mpr hy.2
      · refine ⟨1, fun y hy ↦ ?_⟩
        change y ∈ TauCeti.cylinder unitDiskCell1_Ioo ''
          TauCeti.sectorSet unitDiskIooStack 2 at hy
        rw [image_cylinder_sectorSet_unitDiskIooStack_two] at hy
        exact sign_eq_one_iff.mpr hy.2.2
  · have hIoo : unitDiskCell1_eq_one ≠ unitDiskCell1_Ioo := fun h ↦ by
      have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ unitDiskCell1_Ioo := by simp [unitDiskCell1_Ioo]
      rw [← h] at h0; simp [unitDiskCell1_eq_one] at h0
    rw [stackCells_congr (by simp [unitDiskStackCount, hIoo])
      (heq_unitDiskStackFun_pt hIoo (Or.inr rfl))] at hEC
    exact signInvariant_unitCirclePoly_of_mem_stackCells_pt
      (fun x (hx : x 0 = 1) ↦ by simp [hx]) hEC
  · rw [TauCeti.signInvariant_iff_exists]
    refine ⟨1, fun y hy ↦ ?_⟩
    have hyC : Fin.tail y ∈ unitDiskCell1_gt_one := by
      rw [← TauCeti.image_tail_of_mem_stackCells
        (isSemialgebraicStack_unitDisk _ (by rw [unitDiskCAD1_eq]; simp)).strictMono hEC]
      exact mem_image_of_mem _ hy
    have hy1 : 1 < y 1 := hyC
    rw [eval_unitCirclePoly, sign_eq_one_iff]
    nlinarith [sq_nonneg (y 0)]

/-- `unitDiskCAD2` is a cylindrical algebraic decomposition of `ℝ²` adapted to the unit circle
polynomial `x₁² + x₂² - 1`. -/
theorem isCADAdaptedToPolys_unitDiskCAD2 :
    IsCADAdaptedToPolys 2 unitDiskCAD2 {unitCirclePoly} :=
  (isCADAdaptedToPolys_def _ _ _).mpr
    ⟨isCAD_unitDiskCAD2, fun _ hp _ hE ↦
      (mem_singleton_iff.mp hp) ▸ signInvariant_unitCirclePoly_of_mem_unitDiskCAD2 hE⟩

/-- `unitDiskCAD2` is adapted to both the unit circle `{(x₁, x₂) | x₁² + x₂² = 1}` and the closed
unit disk `{(x₁, x₂) | x₁² + x₂² ≤ 1}`. -/
theorem isCADAdaptedToSets_unitDiskCAD2 :
    IsCADAdaptedToSets 2 unitDiskCAD2 {unitCircleSet, closedUnitDiskSet} := by
  rw [isCADAdaptedToSets_def]
  refine ⟨isCAD_unitDiskCAD2, fun s hs ↦ ?_⟩
  rcases hs with rfl | rfl
  · have hset : unitCircleSet =
        {x : Fin 2 → ℝ | SignType.sign (MvPolynomial.eval x unitCirclePoly) = 0} := by
      ext x; simp [eval_unitCirclePoly, sub_eq_zero]
    rw [hset]
    exact isCADAdaptedToPolys_unitDiskCAD2.exists_subset_sUnion_of_sign
      (fun _ : Unit ↦ unitCirclePoly) (fun _ ↦ mem_singleton _) (fun ε ↦ ε () = 0)
  · have hset : closedUnitDiskSet =
        {x : Fin 2 → ℝ | SignType.sign (MvPolynomial.eval x unitCirclePoly) ≤ 0} := by
      ext x; simp [eval_unitCirclePoly, sign_nonpos_iff]
    rw [hset]
    exact isCADAdaptedToPolys_unitDiskCAD2.exists_subset_sUnion_of_sign
      (fun _ : Unit ↦ unitCirclePoly) (fun _ ↦ mem_singleton _) (fun ε ↦ ε () ≤ 0)

end Papers.arxiv_2606_24514
