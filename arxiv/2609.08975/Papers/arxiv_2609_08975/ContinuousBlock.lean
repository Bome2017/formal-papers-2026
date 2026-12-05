module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinghuai Wang, "On the Two-Weight Problem
   for One-Sided Maximal Operators in Higher Dimensions", arXiv:2609.08975,
   https://arxiv.org/abs/2609.08975. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08975/README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.Continuous
public import Papers.arxiv_2609_08975.FiniteHardy

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_08975.FiniteHardyOp

/-!
# Continuous Finite Block Construction and Scaling Invariance

Formalization of the three-dimensional continuous finite weight blocks $\widetilde W_N$ and
$\widetilde \Sigma_N$ on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), the continuous
localization lemma, the uniform two-weight $A_{p,3}^+$
block bound and $(\log N)^{1/p'}$ weak-type lower bound (,
`\eqref{eq:continuous-block-Ap}`, `\eqref{eq:continuous-block-bad}`), and the conjugate scaling
invariance (`\eqref{eq:scaling}`) from Section 3 of `arXiv:2609.08975`
(`One-side-FF.tex`, lines 1009–1218).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_08975

section BlockGeometry

/-- Geometric grid scale `ρ_N = 1 / (8 * N)` for the continuous block construction. -/
noncomputable def blockScale (N : ℕ) : ℝ := 1 / (8 * (N : ℝ))

/-- Definitional unfolding of `blockScale`. -/
theorem blockScale_def (N : ℕ) : blockScale N = 1 / (8 * (N : ℝ)) := by rfl

/-- Strict positivity of `blockScale N` for `1 ≤ N`. -/
theorem blockScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < blockScale N := by
  rw [blockScale_def]; have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN; positivity

/-- Identity `(N : ℝ) * blockScale N = 1 / 8` for `1 ≤ N`. -/
theorem mul_blockScale_eq {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) * blockScale N = 1 / 8 := by
  rw [blockScale_def]; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega); field_simp

/-- Lower vertical slab `I^- = [-1 / 8, 0]`. -/
noncomputable def blockIntervalNeg : Set ℝ := Set.Icc (-1 / 8 : ℝ) 0

/-- Definitional unfolding of `blockIntervalNeg`. -/
theorem blockIntervalNeg_def : blockIntervalNeg = Set.Icc (-1 / 8 : ℝ) 0 := by rfl

/-- Upper vertical slab `I^+ = [1, 9 / 8]`. -/
noncomputable def blockIntervalPos : Set ℝ := Set.Icc (1 : ℝ) (9 / 8)

/-- Definitional unfolding of `blockIntervalPos`. -/
theorem blockIntervalPos_def : blockIntervalPos = Set.Icc (1 : ℝ) (9 / 8) := by rfl

/-- Horizontal square support `D = [0, 1 / 8]^2` in the first two coordinates of `ℝ^3`. -/
noncomputable def blockHorizSupport : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) (1 / 8)}

/-- Definitional unfolding of `blockHorizSupport`. -/
theorem blockHorizSupport_def :
    blockHorizSupport = {x : EuclideanSpace ℝ (Fin 3) |
      x 0 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) (1 / 8)} := by rfl

/-- Ambient support box `D × I^-` for the lower block weights `\widetilde W_N`. -/
noncomputable def blockSupportNeg : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧ x 2 ∈ blockIntervalNeg}

/-- Definitional unfolding of `blockSupportNeg`. -/
theorem blockSupportNeg_def :
    blockSupportNeg = {x : EuclideanSpace ℝ (Fin 3) |
      x 0 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧
      x 2 ∈ blockIntervalNeg} := by rfl

/-- Ambient support box `D × I^+` for the upper block weights `\widetilde Σ_N`. -/
noncomputable def blockSupportPos : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧ x 2 ∈ blockIntervalPos}

/-- Definitional unfolding of `blockSupportPos`. -/
theorem blockSupportPos_def :
    blockSupportPos = {x : EuclideanSpace ℝ (Fin 3) |
      x 0 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) (1 / 8) ∧
      x 2 ∈ blockIntervalPos} := by rfl

/-- Lower block box `L_{ij} × I^-` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def blockLowerBox (N i j : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Ioc (((i : ℝ) - 1) * blockScale N)
        (((i : ℝ) - 1) * blockScale N + blockScale N / 10) ∧
      x 1 ∈ Set.Ioc (((j : ℝ) - 1) * blockScale N)
        (((j : ℝ) - 1) * blockScale N + blockScale N / 10) ∧
      x 2 ∈ blockIntervalNeg}

/-- Definitional unfolding of `blockLowerBox`. -/
theorem blockLowerBox_def (N i j : ℕ) :
    blockLowerBox N i j = {x |
      x 0 ∈ Set.Ioc (((i : ℝ) - 1) * blockScale N)
        (((i : ℝ) - 1) * blockScale N + blockScale N / 10) ∧
      x 1 ∈ Set.Ioc (((j : ℝ) - 1) * blockScale N)
        (((j : ℝ) - 1) * blockScale N + blockScale N / 10) ∧
      x 2 ∈ blockIntervalNeg} := by rfl

/-- Membership characterization for `blockLowerBox`. -/
@[simp, grind =] theorem mem_blockLowerBox {N i j : ℕ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ blockLowerBox N i j ↔
      x 0 ∈ Set.Ioc (((i : ℝ) - 1) * blockScale N)
        (((i : ℝ) - 1) * blockScale N + blockScale N / 10) ∧
      x 1 ∈ Set.Ioc (((j : ℝ) - 1) * blockScale N)
        (((j : ℝ) - 1) * blockScale N + blockScale N / 10) ∧
      x 2 ∈ blockIntervalNeg := Iff.rfl

/-- Upper block box `U_{ij} × I^+` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def blockUpperBox (N i j : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Ioc ((i : ℝ) * blockScale N - blockScale N / 10) ((i : ℝ) * blockScale N) ∧
      x 1 ∈ Set.Ioc ((j : ℝ) * blockScale N - blockScale N / 10) ((j : ℝ) * blockScale N) ∧
      x 2 ∈ blockIntervalPos}

/-- Definitional unfolding of `blockUpperBox`. -/
theorem blockUpperBox_def (N i j : ℕ) :
    blockUpperBox N i j = {x |
      x 0 ∈ Set.Ioc ((i : ℝ) * blockScale N - blockScale N / 10) ((i : ℝ) * blockScale N) ∧
      x 1 ∈ Set.Ioc ((j : ℝ) * blockScale N - blockScale N / 10) ((j : ℝ) * blockScale N) ∧
      x 2 ∈ blockIntervalPos} := by rfl

/-- Membership characterization for `blockUpperBox`. -/
@[simp, grind =] theorem mem_blockUpperBox {N i j : ℕ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ blockUpperBox N i j ↔
      x 0 ∈ Set.Ioc ((i : ℝ) * blockScale N - blockScale N / 10) ((i : ℝ) * blockScale N) ∧
      x 1 ∈ Set.Ioc ((j : ℝ) * blockScale N - blockScale N / 10) ((j : ℝ) * blockScale N) ∧
      x 2 ∈ blockIntervalPos := Iff.rfl

private def coordBox3 (s₀ s₁ s₂ : Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ s₀ ∧ x 1 ∈ s₁ ∧ x 2 ∈ s₂}

private def coordFamily3 (s₀ s₁ s₂ : Set ℝ) : Fin 3 → Set ℝ
  | 0 => s₀ | 1 => s₁ | 2 => s₂

private lemma measurableSet_coordBox3 {s₀ s₁ s₂ : Set ℝ}
    (h₀ : MeasurableSet s₀) (h₁ : MeasurableSet s₁) (h₂ : MeasurableSet s₂) :
    MeasurableSet (coordBox3 s₀ s₁ s₂) :=
  let hm (k : Fin 3) : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ x k :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).measurable
  (h₀.preimage (hm 0)).inter ((h₁.preimage (hm 1)).inter (h₂.preimage (hm 2)))

private lemma volume_coordBox3 {s₀ s₁ s₂ : Set ℝ}
    (h₀ : MeasurableSet s₀) (h₁ : MeasurableSet s₁) (h₂ : MeasurableSet s₂) :
    volume (coordBox3 s₀ s₁ s₂) = volume s₀ * volume s₁ * volume s₂ := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hpre : e ⁻¹' coordBox3 s₀ s₁ s₂ = Set.univ.pi (coordFamily3 s₀ s₁ s₂) := by
    ext f; simp only [mem_preimage, coordBox3, mem_ofPred_eq, mem_univ_pi]
    refine ⟨fun ⟨h0, h1, h2⟩ k ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
    · fin_cases k <;> simpa [e, coordFamily3]
    · simpa [e, coordFamily3] using h 0
    · simpa [e, coordFamily3] using h 1
    · simpa [e, coordFamily3] using h 2
  rw [← hmp.measure_preimage (measurableSet_coordBox3 h₀ h₁ h₂).nullMeasurableSet,
    hpre, volume_pi_pi, Fin.prod_univ_three]
  simp [coordFamily3, mul_assoc]

private lemma isCompact_coordBox3 {s₀ s₁ s₂ : Set ℝ}
    (h₀ : IsCompact s₀) (h₁ : IsCompact s₁) (h₂ : IsCompact s₂) :
    IsCompact (coordBox3 s₀ s₁ s₂) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ) :=
    { toEquiv := WithLp.equiv 2 (Fin 3 → ℝ)
      continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)
      continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ) }
  have hpre : coordBox3 s₀ s₁ s₂ = e ⁻¹' (Set.univ.pi (coordFamily3 s₀ s₁ s₂)) := by
    ext x; simp only [coordBox3, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    refine ⟨fun ⟨hx0, hx1, hx2⟩ k ↦ ?_, fun hx ↦ ⟨?_, ?_, ?_⟩⟩
    · fin_cases k <;> simpa [e, coordFamily3]
    · exact hx 0
    · exact hx 1
    · exact hx 2
  rw [hpre, e.isCompact_preimage]; refine isCompact_univ_pi fun k ↦ ?_; fin_cases k <;> assumption

private lemma isCompact_closure_Ioc_box {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} :
    IsCompact (closure (coordBox3 (Set.Ioc a₀ b₀) (Set.Ioc a₁ b₁) (Set.Icc a₂ b₂))) := by
  have hK := isCompact_coordBox3 (isCompact_Icc (a := a₀) (b := b₀))
    (isCompact_Icc (a := a₁) (b := b₁)) (isCompact_Icc (a := a₂) (b := b₂))
  exact hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.2 fun _ hx ↦
    ⟨Set.Ioc_subset_Icc_self hx.1, Set.Ioc_subset_Icc_self hx.2.1, hx.2.2⟩)

/-- Measurability of `blockSupportNeg`. -/
@[measurability] theorem measurableSet_blockSupportNeg : MeasurableSet blockSupportNeg :=
  measurableSet_coordBox3 measurableSet_Icc measurableSet_Icc measurableSet_Icc

/-- Measurability of `blockSupportPos`. -/
@[measurability] theorem measurableSet_blockSupportPos : MeasurableSet blockSupportPos :=
  measurableSet_coordBox3 measurableSet_Icc measurableSet_Icc measurableSet_Icc

/-- Compactness of `blockSupportNeg`. -/
theorem isCompact_blockSupportNeg : IsCompact blockSupportNeg :=
  isCompact_coordBox3 isCompact_Icc isCompact_Icc isCompact_Icc

/-- Compactness of `blockSupportPos`. -/
theorem isCompact_blockSupportPos : IsCompact blockSupportPos :=
  isCompact_coordBox3 isCompact_Icc isCompact_Icc isCompact_Icc

/-- Measurability of `blockLowerBox N i j`. -/
@[measurability] theorem measurableSet_blockLowerBox (N i j : ℕ) :
    MeasurableSet (blockLowerBox N i j) :=
  measurableSet_coordBox3 measurableSet_Ioc measurableSet_Ioc measurableSet_Icc

/-- Measurability of `blockUpperBox N i j`. -/
@[measurability] theorem measurableSet_blockUpperBox (N i j : ℕ) :
    MeasurableSet (blockUpperBox N i j) :=
  measurableSet_coordBox3 measurableSet_Ioc measurableSet_Ioc measurableSet_Icc

/-- Compactness of the closure of `blockLowerBox N i j`. -/
theorem isCompact_closure_blockLowerBox (N i j : ℕ) :
    IsCompact (closure (blockLowerBox N i j)) := isCompact_closure_Ioc_box

/-- Compactness of the closure of `blockUpperBox N i j`. -/
theorem isCompact_closure_blockUpperBox (N i j : ℕ) :
    IsCompact (closure (blockUpperBox N i j)) := isCompact_closure_Ioc_box

private lemma disjoint_Ioc_lower {ρ : ℝ} (hρ : 0 < ρ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (Set.Ioc (((a : ℝ) - 1) * ρ) (((a : ℝ) - 1) * ρ + ρ / 10))
      (Set.Ioc (((b : ℝ) - 1) * ρ) (((b : ℝ) - 1) * ρ + ρ / 10)) := by
  rw [Set.disjoint_left]; intro t ha hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
    nlinarith [ha.2, hb.1]
  · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ a)
    nlinarith [ha.1, hb.2]

private lemma disjoint_Ioc_upper {ρ : ℝ} (hρ : 0 < ρ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (Set.Ioc ((a : ℝ) * ρ - ρ / 10) ((a : ℝ) * ρ))
      (Set.Ioc ((b : ℝ) * ρ - ρ / 10) ((b : ℝ) * ρ)) := by
  rw [Set.disjoint_left]; intro t ha hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
    nlinarith [ha.2, hb.1]
  · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ a)
    nlinarith [ha.1, hb.2]

/-- Pairwise disjointness of lower block boxes `blockLowerBox N i j` for `1 ≤ N`. -/
theorem blockLowerBox_disjoint {N : ℕ} (hN : 1 ≤ N) {a b : ℕ × ℕ} (hab : a ≠ b) :
    Disjoint (blockLowerBox N a.1 a.2) (blockLowerBox N b.1 b.2) := by
  rw [Set.disjoint_left]; intro x hxa hxb; rw [mem_blockLowerBox] at hxa hxb
  by_cases h1 : a.1 ≠ b.1
  · exact Set.disjoint_left.1 (disjoint_Ioc_lower (blockScale_pos hN) h1) hxa.1 hxb.1
  · exact Set.disjoint_left.1 (disjoint_Ioc_lower (blockScale_pos hN)
      fun h2 ↦ hab (Prod.ext (not_not.1 h1) h2)) hxa.2.1 hxb.2.1

/-- Pairwise disjointness of upper block boxes `blockUpperBox N i j` for `1 ≤ N`. -/
theorem blockUpperBox_disjoint {N : ℕ} (hN : 1 ≤ N) {a b : ℕ × ℕ} (hab : a ≠ b) :
    Disjoint (blockUpperBox N a.1 a.2) (blockUpperBox N b.1 b.2) := by
  rw [Set.disjoint_left]; intro x hxa hxb; rw [mem_blockUpperBox] at hxa hxb
  by_cases h1 : a.1 ≠ b.1
  · exact Set.disjoint_left.1 (disjoint_Ioc_upper (blockScale_pos hN) h1) hxa.1 hxb.1
  · exact Set.disjoint_left.1 (disjoint_Ioc_upper (blockScale_pos hN)
      fun h2 ↦ hab (Prod.ext (not_not.1 h1) h2)) hxa.2.1 hxb.2.1

/-- Containment of `blockLowerBox N i j` in `blockSupportNeg` for `(i, j) ∈ hardyGrid N`. -/
theorem blockLowerBox_subset_blockSupportNeg {N i j : ℕ} (hN : 1 ≤ N)
    (hij : (i, j) ∈ hardyGrid N) : blockLowerBox N i j ⊆ blockSupportNeg := by
  intro x hx; rw [mem_hardyGrid] at hij; rw [mem_blockLowerBox] at hx; rw [blockSupportNeg_def]
  have hρ := blockScale_pos hN; have hNρ := mul_blockScale_eq hN
  have : (0 : ℝ) ≤ ((i : ℝ) - 1) * blockScale N :=
    mul_nonneg (sub_nonneg.2 (by exact_mod_cast hij.1)) hρ.le
  have : (0 : ℝ) ≤ ((j : ℝ) - 1) * blockScale N :=
    mul_nonneg (sub_nonneg.2 (by exact_mod_cast hij.2.2.1)) hρ.le
  have : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hij.2.1
  have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hij.2.2.2
  exact ⟨⟨by linarith [hx.1.1], by nlinarith [hx.1.2]⟩,
    ⟨by linarith [hx.2.1.1], by nlinarith [hx.2.1.2]⟩, hx.2.2⟩

/-- Containment of `blockUpperBox N i j` in `blockSupportPos` for `(i, j) ∈ hardyGrid N`. -/
theorem blockUpperBox_subset_blockSupportPos {N i j : ℕ} (hN : 1 ≤ N)
    (hij : (i, j) ∈ hardyGrid N) : blockUpperBox N i j ⊆ blockSupportPos := by
  intro x hx; rw [mem_hardyGrid] at hij; rw [mem_blockUpperBox] at hx; rw [blockSupportPos_def]
  have hρ := blockScale_pos hN; have hNρ := mul_blockScale_eq hN
  have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hij.1
  have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.2.2.1
  have : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hij.2.1
  have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hij.2.2.2
  exact ⟨⟨by nlinarith [hx.1.1], by nlinarith [hx.1.2]⟩,
    ⟨by nlinarith [hx.2.1.1], by nlinarith [hx.2.1.2]⟩, hx.2.2⟩

/-- Lebesgue volume of `blockLowerBox N i j` for `1 ≤ N`. -/
theorem volume_blockLowerBox {N : ℕ} (hN : 1 ≤ N) (i j : ℕ) :
    volume (blockLowerBox N i j) = ENNReal.ofReal ((blockScale N / 10) ^ 2 / 8) := by
  have hρ := blockScale_pos hN; rw [blockLowerBox_def, blockIntervalNeg_def]
  change volume (coordBox3 _ _ _) = _
  rw [volume_coordBox3 measurableSet_Ioc measurableSet_Ioc measurableSet_Icc,
    Real.volume_Ioc, Real.volume_Ioc, Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left,
    show (0 : ℝ) - (-1 / 8 : ℝ) = 1 / 8 by ring, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Lebesgue volume of `blockUpperBox N i j` for `1 ≤ N`. -/
theorem volume_blockUpperBox {N : ℕ} (hN : 1 ≤ N) (i j : ℕ) :
    volume (blockUpperBox N i j) = ENNReal.ofReal ((blockScale N / 10) ^ 2 / 8) := by
  have hρ := blockScale_pos hN; rw [blockUpperBox_def, blockIntervalPos_def]
  change volume (coordBox3 _ _ _) = _
  rw [volume_coordBox3 measurableSet_Ioc measurableSet_Ioc measurableSet_Icc,
    Real.volume_Ioc, Real.volume_Ioc, Real.volume_Icc, sub_sub_cancel, sub_sub_cancel,
    show (9 / 8 : ℝ) - 1 = 1 / 8 by ring, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end BlockGeometry

section BlockWeights

/-- Lower continuous block weight `\widetilde W_N` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def blockWeightW (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  8 * (10 / blockScale N) ^ 2 * ∑ idx ∈ hardyGrid N,
    hardyMu N idx.1 idx.2 * (blockLowerBox N idx.1 idx.2).indicator (fun _ ↦ 1) x

/-- Definitional unfolding of `blockWeightW`. -/
theorem blockWeightW_def (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    blockWeightW N x = 8 * (10 / blockScale N) ^ 2 * ∑ idx ∈ hardyGrid N,
      hardyMu N idx.1 idx.2 * (blockLowerBox N idx.1 idx.2).indicator (fun _ ↦ 1) x := by rfl

/-- Upper continuous block weight `\widetilde Σ_N` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def blockWeightSigma (p : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  8 * (10 / blockScale N) ^ 2 * ∑ idx ∈ hardyGrid N,
    hardyNu p N idx.1 idx.2 * (blockUpperBox N idx.1 idx.2).indicator (fun _ ↦ 1) x

/-- Definitional unfolding of `blockWeightSigma`. -/
theorem blockWeightSigma_def (p : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    blockWeightSigma p N x = 8 * (10 / blockScale N) ^ 2 * ∑ idx ∈ hardyGrid N,
      hardyNu p N idx.1 idx.2 * (blockUpperBox N idx.1 idx.2).indicator (fun _ ↦ 1) x := by rfl

/-- Borel measurability of `blockWeightW N`. -/
@[fun_prop] theorem measurable_blockWeightW (N : ℕ) : Measurable (blockWeightW N) := by
  rw [show blockWeightW N = fun x ↦ _ from funext (blockWeightW_def N)]
  refine (Finset.measurable_sum _ fun idx _ ↦ ?_).const_mul _
  exact (measurable_const.indicator (measurableSet_blockLowerBox N idx.1 idx.2)).const_mul _

/-- Borel measurability of `blockWeightSigma p N`. -/
@[fun_prop] theorem measurable_blockWeightSigma (p : ℝ) (N : ℕ) :
    Measurable (blockWeightSigma p N) := by
  rw [show blockWeightSigma p N = fun x ↦ _ from funext (blockWeightSigma_def p N)]
  refine (Finset.measurable_sum _ fun idx _ ↦ ?_).const_mul _
  exact (measurable_const.indicator (measurableSet_blockUpperBox N idx.1 idx.2)).const_mul _

private lemma blockSum_eq_of_mem {α : Type*} {s : Finset (ℕ × ℕ)} {B : ℕ × ℕ → Set α}
    (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b)) (c : ℕ × ℕ → ℝ) {a : ℕ × ℕ} (ha : a ∈ s)
    {x : α} (hx : x ∈ B a) :
    (∑ idx ∈ s, c idx * (B idx).indicator (fun _ ↦ (1 : ℝ)) x) = c a := by
  rw [Finset.sum_eq_single a]
  · simp [hx]
  · intro b _ hba; simp [Set.disjoint_left.1 (hdisj a b hba.symm) hx]
  · intro hnot; exact absurd ha hnot

private lemma blockSum_eq_zero_of_notMem {α : Type*} {s : Finset (ℕ × ℕ)} {B : ℕ × ℕ → Set α}
    (c : ℕ × ℕ → ℝ) {x : α} (hx : ∀ idx ∈ s, x ∉ B idx) :
    (∑ idx ∈ s, c idx * (B idx).indicator (fun _ ↦ (1 : ℝ)) x) = 0 :=
  Finset.sum_eq_zero fun idx hidx ↦ by simp [hx idx hidx]

/-- Nonnegativity of `blockWeightW N x`. -/
theorem blockWeightW_nonneg (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ blockWeightW N x := by
  rw [blockWeightW_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun idx _ ↦ mul_nonneg
    (hardyMu_nonneg N idx.1 idx.2) (Set.indicator_nonneg (M := ℝ) (fun _ _ ↦ zero_le_one) x))

/-- Nonnegativity of `blockWeightSigma p N x` for `1 < p`. -/
theorem blockWeightSigma_nonneg {p : ℝ} (hp : 1 < p) (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ blockWeightSigma p N x := by
  rw [blockWeightSigma_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun idx _ ↦ mul_nonneg
    (hardyNu_nonneg hp N idx.1 idx.2) (Set.indicator_nonneg (M := ℝ) (fun _ _ ↦ zero_le_one) x))

/-- Uniform upper bound `blockWeightW N x ≤ 8 * (10 / blockScale N) ^ 2`. -/
theorem blockWeightW_le (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    blockWeightW N x ≤ 8 * (10 / blockScale N) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [blockWeightW_def, hardyGrid_def, blockScale_def]; norm_num
  rw [blockWeightW_def]
  have hsum_le : (∑ idx ∈ hardyGrid N,
      hardyMu N idx.1 idx.2 * (blockLowerBox N idx.1 idx.2).indicator (fun _ ↦ 1) x) ≤ 1 := by
    by_cases hex : ∃ idx ∈ hardyGrid N, x ∈ blockLowerBox N idx.1 idx.2
    · obtain ⟨idx, hidx, hx⟩ := hex
      rw [blockSum_eq_of_mem (fun a b hab ↦ blockLowerBox_disjoint hN hab) _ hidx hx]
      exact hardyMu_le_one N idx.1 idx.2
    · push Not at hex; rw [blockSum_eq_zero_of_notMem _ hex]; exact zero_le_one
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (mul_one _)

/-- Support containment `Function.support (blockWeightW N) ⊆ blockSupportNeg`. -/
theorem support_blockWeightW_subset (N : ℕ) :
    Function.support (blockWeightW N) ⊆ blockSupportNeg := by
  intro x hx; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [blockWeightW_def, hardyGrid_def] at hx
  rw [Function.mem_support, blockWeightW_def] at hx; by_contra hnot
  exact hx (by rw [blockSum_eq_zero_of_notMem _
    (fun idx hidx hmem ↦ hnot (blockLowerBox_subset_blockSupportNeg hN hidx hmem)), mul_zero])

/-- Support containment `Function.support (blockWeightSigma p N) ⊆ blockSupportPos`. -/
theorem support_blockWeightSigma_subset (p : ℝ) (N : ℕ) :
    Function.support (blockWeightSigma p N) ⊆ blockSupportPos := by
  intro x hx; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [blockWeightSigma_def, hardyGrid_def] at hx
  rw [Function.mem_support, blockWeightSigma_def] at hx; by_contra hnot
  exact hx (by rw [blockSum_eq_zero_of_notMem _
    (fun idx hidx hmem ↦ hnot (blockUpperBox_subset_blockSupportPos hN hidx hmem)), mul_zero])

/-- Evaluation of `blockWeightW N` on `blockLowerBox N i j` for `(i, j) ∈ hardyGrid N`. -/
theorem blockWeightW_eq_of_mem {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : (i, j) ∈ hardyGrid N)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ blockLowerBox N i j) :
    blockWeightW N x = 8 * (10 / blockScale N) ^ 2 * hardyMu N i j := by
  rw [blockWeightW_def, blockSum_eq_of_mem (fun a b hab ↦ blockLowerBox_disjoint hN hab) _ hij hx]

/-- Evaluation of `blockWeightSigma p N` on `blockUpperBox N k l` for `(k, l) ∈ hardyGrid N`. -/
theorem blockWeightSigma_eq_of_mem (p : ℝ) {N : ℕ} (hN : 1 ≤ N) {k l : ℕ}
    (hkl : (k, l) ∈ hardyGrid N) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ blockUpperBox N k l) :
    blockWeightSigma p N x = 8 * (10 / blockScale N) ^ 2 * hardyNu p N k l := by
  rw [blockWeightSigma_def,
    blockSum_eq_of_mem (fun a b hab ↦ blockUpperBox_disjoint hN hab) _ hkl hx]

private lemma setLIntegral_block_const {N : ℕ} (hN : 1 ≤ N) {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hvol : volume B = ENNReal.ofReal ((blockScale N / 10) ^ 2 / 8)) {c : ℝ} :
    ∫⁻ _x in B, ENNReal.ofReal (8 * (10 / blockScale N) ^ 2 * c) ∂volume = ENNReal.ofReal c := by
  have hρ := blockScale_pos hN; have hρ0 := hρ.ne'
  by_cases hc : 0 ≤ c
  · rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  · push Not at hc
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc.le),
      ENNReal.ofReal_of_nonpos hc.le, setLIntegral_const, zero_mul]

/-- Exact integral of `blockWeightW N` on `blockLowerBox N i j`. -/
theorem setLIntegral_blockLowerBox_blockWeightW {N : ℕ} (hN : 1 ≤ N) {i j : ℕ}
    (hij : (i, j) ∈ hardyGrid N) :
    ∫⁻ x in blockLowerBox N i j, ENNReal.ofReal (blockWeightW N x) ∂volume =
      ENNReal.ofReal (hardyMu N i j) := by
  rw [setLIntegral_congr_fun (measurableSet_blockLowerBox N i j)
      (fun x hx ↦ by rw [blockWeightW_eq_of_mem hN hij hx]),
    setLIntegral_block_const hN (volume_blockLowerBox hN i j)]

/-- Exact integral of `blockWeightSigma p N` on `blockUpperBox N k l`. -/
theorem setLIntegral_blockUpperBox_blockWeightSigma {p : ℝ} (_hp : 1 < p) {N : ℕ} (hN : 1 ≤ N)
    {k l : ℕ} (hkl : (k, l) ∈ hardyGrid N) :
    ∫⁻ x in blockUpperBox N k l, ENNReal.ofReal (blockWeightSigma p N x) ∂volume =
      ENNReal.ofReal (hardyNu p N k l) := by
  rw [setLIntegral_congr_fun (measurableSet_blockUpperBox N k l)
      (fun x hx ↦ by rw [blockWeightSigma_eq_of_mem p hN hkl hx]),
    setLIntegral_block_const hN (volume_blockUpperBox hN k l)]

private lemma setLIntegral_sum_over_disjoint_boxes
    {B : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin 3))}
    (hB_meas : ∀ a, MeasurableSet (B a)) (hB_disj : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_zero : ∀ x, (∀ idx ∈ hardyGrid N, x ∉ B idx) → f x = 0) :
    ∫⁻ x in S, ENNReal.ofReal (f x) ∂volume =
      ∑ idx ∈ hardyGrid N, ∫⁻ x in S ∩ B idx, ENNReal.ofReal (f x) ∂volume := by
  let U : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ idx ∈ hardyGrid N, S ∩ B idx
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion (hardyGrid N) fun idx _ ↦ hS.inter (hB_meas idx)
  have hcongr : ∫⁻ x in S, ENNReal.ofReal (f x) ∂volume =
      ∫⁻ x in U, ENNReal.ofReal (f x) ∂volume := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hU_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxS : x ∈ S
    · by_cases hxU : ∃ idx ∈ hardyGrid N, x ∈ B idx
      · have hmemU : x ∈ U := Set.mem_biUnion hxU.choose_spec.1 ⟨hxS, hxU.choose_spec.2⟩
        simp [hxS, hmemU]
      · push Not at hxU
        have hxnmem : x ∉ U := by
          simp only [U, Set.mem_iUnion, Set.mem_inter_iff, not_exists, not_and]
          exact fun idx hidx _ ↦ hxU idx hidx
        simp [hxS, hxnmem, hf_zero x hxU]
    · have hxnmem : x ∉ U := by
        simp only [U, Set.mem_iUnion, Set.mem_inter_iff, not_exists, not_and]
        exact fun _ _ h ↦ absurd h hxS
      simp [hxS, hxnmem]
  rw [hcongr]
  exact lintegral_biUnion_finset
    (fun a _ b _ hab ↦ ((hB_disj a b hab).mono_left Set.inter_subset_right).mono_right
      Set.inter_subset_right) (fun idx _ ↦ hS.inter (hB_meas idx)) _

end BlockWeights

section LocalizationAndFiniteEstimates

private lemma nat_le_of_cast_sub_one_lt {a b : ℕ} (h : (a : ℝ) - 1 < (b : ℝ)) : a ≤ b := by
  have : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 this)

private lemma exists_mem_pos_of_setLIntegral_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {f : α → ℝ}
    (hf : 0 < ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ) : ∃ x ∈ S, 0 < f x := by
  by_contra hnot; push Not at hnot
  have hzero : ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ = 0 := by
    rw [setLIntegral_congr_fun hS (fun x hx ↦ ENNReal.ofReal_of_nonpos (hnot x hx)),
      lintegral_zero]
  exact absurd hzero hf.ne'

private lemma setLIntegral_blockWeightW_cubeNeg_le {N : ℕ} (hN : 1 ≤ N)
    (a : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    let I := Nat.ceil (a 0 / blockScale N); let J := Nat.ceil (a 1 / blockScale N)
    ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (blockWeightW N x) ∂volume ≤
      ENNReal.ofReal (hardyA N I J) := by
  intro I J; have hρ := blockScale_pos hN
  rw [setLIntegral_sum_over_disjoint_boxes
    (fun idx ↦ measurableSet_blockLowerBox N idx.1 idx.2)
    (fun _ _ hab ↦ blockLowerBox_disjoint hN hab) (measurableSet_oneSidedCubeNeg a h)
    (fun x hx ↦ by rw [blockWeightW_def, blockSum_eq_zero_of_notMem _ hx, mul_zero])]
  have hterm : ∀ idx ∈ hardyGrid N,
      ∫⁻ x in oneSidedCubeNeg a h ∩ blockLowerBox N idx.1 idx.2,
        ENNReal.ofReal (blockWeightW N x) ∂volume ≤
      if idx.1 ≤ I ∧ idx.2 ≤ J then ENNReal.ofReal (hardyMu N idx.1 idx.2) else 0 :=
    fun idx hidx ↦ by
      by_cases hle : idx.1 ≤ I ∧ idx.2 ≤ J
      · rw [ite_eq_left hle]
        exact (lintegral_mono_set Set.inter_subset_right).trans
          (setLIntegral_blockLowerBox_blockWeightW hN hidx).le
      · rw [ite_eq_right hle]
        have hempty : oneSidedCubeNeg a h ∩ blockLowerBox N idx.1 idx.2 = ∅ := by
          ext x; simp only [Set.mem_inter_iff, mem_oneSidedCubeNeg, mem_blockLowerBox,
            Set.mem_empty_iff_false, iff_false]; rintro ⟨hxQ, hxB⟩
          exact hle ⟨nat_le_of_cast_sub_one_lt ((mul_lt_mul_iff_left₀ hρ).1
              ((hxB.1.1.trans_le (hxQ 0).2).trans_le ((div_le_iff₀ hρ).1 (Nat.le_ceil _)))),
            nat_le_of_cast_sub_one_lt ((mul_lt_mul_iff_left₀ hρ).1
              ((hxB.2.1.1.trans_le (hxQ 1).2).trans_le ((div_le_iff₀ hρ).1 (Nat.le_ceil _))))⟩
        rw [hempty, setLIntegral_empty]
  calc _ ≤ ∑ idx ∈ (hardyGrid N).filter (fun idx ↦ idx.1 ≤ I ∧ idx.2 ≤ J),
            ENNReal.ofReal (hardyMu N idx.1 idx.2) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.sum_filter _ _).symm
    _ = ENNReal.ofReal (∑ idx ∈ (hardyGrid N).filter (fun idx ↦ idx.1 ≤ I ∧ idx.2 ≤ J),
          hardyMu N idx.1 idx.2) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hardyMu_nonneg N _ _).symm
    _ ≤ ENNReal.ofReal (hardyA N I J) := by
          refine ENNReal.ofReal_le_ofReal ?_; rw [hardyA_def, ← Finset.sum_product']
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun idx hidx ↦ ?_)
            (fun _ _ _ ↦ hardyMu_nonneg N _ _)
          simp only [Finset.mem_filter, mem_hardyGrid, Finset.mem_product, Finset.mem_Icc] at hidx ⊢
          exact ⟨⟨hidx.1.1, hidx.2.1⟩, ⟨hidx.1.2.2.1, hidx.2.2⟩⟩

private lemma setLIntegral_blockWeightSigma_cubePos_le {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N)
    (a : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    let I := Nat.ceil (a 0 / blockScale N); let J := Nat.ceil (a 1 / blockScale N)
    ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (blockWeightSigma p N y) ∂volume ≤
      ENNReal.ofReal (hardyS p N I J) := by
  intro I J; have hρ := blockScale_pos hN
  rw [setLIntegral_sum_over_disjoint_boxes
    (fun idx ↦ measurableSet_blockUpperBox N idx.1 idx.2)
    (fun _ _ hab ↦ blockUpperBox_disjoint hN hab) (measurableSet_oneSidedCubePos a h)
    (fun x hx ↦ by rw [blockWeightSigma_def, blockSum_eq_zero_of_notMem _ hx, mul_zero])]
  have hterm : ∀ idx ∈ hardyGrid N,
      ∫⁻ y in oneSidedCubePos a h ∩ blockUpperBox N idx.1 idx.2,
        ENNReal.ofReal (blockWeightSigma p N y) ∂volume ≤
      if I ≤ idx.1 ∧ J ≤ idx.2 then ENNReal.ofReal (hardyNu p N idx.1 idx.2) else 0 :=
    fun idx hidx ↦ by
      by_cases hle : I ≤ idx.1 ∧ J ≤ idx.2
      · rw [ite_eq_left hle]
        exact (lintegral_mono_set Set.inter_subset_right).trans
          (setLIntegral_blockUpperBox_blockWeightSigma hp hN hidx).le
      · rw [ite_eq_right hle]
        have hempty : oneSidedCubePos a h ∩ blockUpperBox N idx.1 idx.2 = ∅ := by
          ext y; simp only [Set.mem_inter_iff, mem_oneSidedCubePos, mem_blockUpperBox,
            Set.mem_empty_iff_false, iff_false]; rintro ⟨hyQ, hyB⟩
          exact hle ⟨Nat.ceil_le.2 ((div_le_iff₀ hρ).2 ((hyQ 0).1.trans hyB.1.2)),
            Nat.ceil_le.2 ((div_le_iff₀ hρ).2 ((hyQ 1).1.trans hyB.2.1.2))⟩
        rw [hempty, setLIntegral_empty]
  calc _ ≤ ∑ idx ∈ (hardyGrid N).filter (fun idx ↦ I ≤ idx.1 ∧ J ≤ idx.2),
            ENNReal.ofReal (hardyNu p N idx.1 idx.2) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.sum_filter _ _).symm
    _ = ENNReal.ofReal (∑ idx ∈ (hardyGrid N).filter (fun idx ↦ I ≤ idx.1 ∧ J ≤ idx.2),
          hardyNu p N idx.1 idx.2) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hardyNu_nonneg hp N _ _).symm
    _ ≤ ENNReal.ofReal (hardyS p N I J) := by
          refine ENNReal.ofReal_le_ofReal ?_; rw [hardyS_def, ← Finset.sum_product']
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun idx hidx ↦ ?_)
            (fun _ _ _ ↦ hardyNu_nonneg hp N _ _)
          simp only [Finset.mem_filter, mem_hardyGrid, Finset.mem_product, Finset.mem_Icc] at hidx ⊢
          exact ⟨⟨hidx.2.1, hidx.1.2.1⟩, ⟨hidx.2.2, hidx.1.2.2.2⟩⟩

/-- Continuous localization lemma: whenever both
`oneSidedCubeNeg a h` meets `blockWeightW N` positively and `oneSidedCubePos a h` meets
`blockWeightSigma p N` positively, we have `1 / 2 ≤ h`, `1 ≤ I, J ≤ N`, `N + 1 ≤ I + J` for
`I = ⌈a 0 / ρ_N⌉` and `J = ⌈a 1 / ρ_N⌉`, and the cube integrals are bounded by `hardyA N I J` and
`hardyS p N I J`. -/
theorem lemma_continuous_localization {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N)
    (a : EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (hW : 0 < ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (blockWeightW N x) ∂volume)
    (hSigma : 0 < ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (blockWeightSigma p N y) ∂volume) :
    let I := Nat.ceil (a 0 / blockScale N); let J := Nat.ceil (a 1 / blockScale N)
    1 / 2 ≤ h ∧ 1 ≤ I ∧ I ≤ N ∧ 1 ≤ J ∧ J ≤ N ∧ N + 1 ≤ I + J ∧
      ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (blockWeightW N x) ∂volume ≤
        ENNReal.ofReal (hardyA N I J) ∧
      ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (blockWeightSigma p N y) ∂volume ≤
        ENNReal.ofReal (hardyS p N I J) := by
  have hρ := blockScale_pos hN
  obtain ⟨x, hxQ, hxW⟩ :=
    exists_mem_pos_of_setLIntegral_pos (measurableSet_oneSidedCubeNeg a h) hW
  obtain ⟨y, hyQ, hySigma⟩ :=
    exists_mem_pos_of_setLIntegral_pos (measurableSet_oneSidedCubePos a h) hSigma
  have hxB_ex : ∃ idx ∈ hardyGrid N,
      0 < hardyMu N idx.1 idx.2 ∧ x ∈ blockLowerBox N idx.1 idx.2 := by
    by_contra hnone; push Not at hnone
    have : blockWeightW N x ≤ 0 := by
      rw [blockWeightW_def]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun idx hidx ↦ ?_)
      by_cases hmu : 0 < hardyMu N idx.1 idx.2
      · rw [Set.indicator_of_notMem (hnone idx hidx hmu), mul_zero]
      · simp [le_antisymm (not_lt.1 hmu) (hardyMu_nonneg N idx.1 idx.2)]
    linarith
  have hyB_ex : ∃ idx ∈ hardyGrid N, y ∈ blockUpperBox N idx.1 idx.2 := by
    by_contra hnone; push Not at hnone
    have : blockWeightSigma p N y ≤ 0 := by
      rw [blockWeightSigma_def]; refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      refine Finset.sum_nonpos fun idx hidx ↦ ?_
      rw [Set.indicator_of_notMem (hnone idx hidx), mul_zero]
    linarith
  obtain ⟨⟨i₀, j₀⟩, _, hmu_pos, hxB⟩ := hxB_ex
  obtain ⟨⟨k₀, l₀⟩, hk₀l₀, hyB⟩ := hyB_ex
  rw [mem_oneSidedCubeNeg] at hxQ; rw [mem_oneSidedCubePos] at hyQ
  rw [mem_blockLowerBox] at hxB; rw [mem_blockUpperBox] at hyB
  rw [hardyMu_pos_iff] at hmu_pos; rw [mem_hardyGrid] at hk₀l₀
  have hi₀_lt : ((i₀ : ℝ) - 1) * blockScale N < a 0 := hxB.1.1.trans_le (hxQ 0).2
  have hj₀_lt : ((j₀ : ℝ) - 1) * blockScale N < a 1 := hxB.2.1.1.trans_le (hxQ 1).2
  have ha0_pos : 0 < a 0 / blockScale N :=
    div_pos ((mul_nonneg (sub_nonneg.2 (by exact_mod_cast hmu_pos.1)) hρ.le).trans_lt hi₀_lt) hρ
  have ha1_pos : 0 < a 1 / blockScale N :=
    div_pos ((mul_nonneg (sub_nonneg.2 (by exact_mod_cast hmu_pos.2.2.1)) hρ.le).trans_lt hj₀_lt) hρ
  have ha0_le : a 0 ≤ (N : ℝ) * blockScale N := ((hyQ 0).1.trans hyB.1.2).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk₀l₀.2.1) hρ.le)
  have ha1_le : a 1 ≤ (N : ℝ) * blockScale N := ((hyQ 1).1.trans hyB.2.1.2).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk₀l₀.2.2.2) hρ.le)
  have hi₀I : i₀ ≤ Nat.ceil (a 0 / blockScale N) :=
    nat_le_of_cast_sub_one_lt (((lt_div_iff₀ hρ).2 hi₀_lt).trans_le (Nat.le_ceil _))
  have hj₀J : j₀ ≤ Nat.ceil (a 1 / blockScale N) :=
    nat_le_of_cast_sub_one_lt (((lt_div_iff₀ hρ).2 hj₀_lt).trans_le (Nat.le_ceil _))
  refine ⟨by linarith [hxB.2.2.2, hyB.2.2.1, (hxQ 2).1, (hxQ 2).2, (hyQ 2).1, (hyQ 2).2],
    Nat.ceil_pos.2 ha0_pos, Nat.ceil_le.2 ((div_le_iff₀ hρ).2 ha0_le),
    Nat.ceil_pos.2 ha1_pos, Nat.ceil_le.2 ((div_le_iff₀ hρ).2 ha1_le), by omega,
    setLIntegral_blockWeightW_cubeNeg_le hN a h,
    setLIntegral_blockWeightSigma_cubePos_le hp hN a h⟩

/-- Uniform finite-block two-weight `A_{p,3}^+` bound (`\eqref{eq:continuous-block-Ap}`):
`W_N(Q^-) * Σ_N(Q^+)^{p-1} ≤ 2^{3p} h^{3p}` for all `1 < p`, `N : ℕ`, `a`, and `0 < h`. -/
theorem block_Ap_bound {p : ℝ} (hp : 1 < p) (N : ℕ)
    (a : EuclideanSpace ℝ (Fin 3)) {h : ℝ} (hh : 0 < h) :
    (∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (blockWeightW N x) ∂volume) *
      (∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (blockWeightSigma p N y) ∂volume) ^ (p - 1) ≤
      ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.2 hp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [blockWeightW_def, hardyGrid_def]
  by_cases hW0 : ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (blockWeightW N x) ∂volume = 0
  · rw [hW0, zero_mul]; exact zero_le
  by_cases hS0 : ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (blockWeightSigma p N y) ∂volume = 0
  · rw [hS0, ENNReal.zero_rpow_of_pos hp1, mul_zero]; exact zero_le
  obtain ⟨hh_ge, hI1, hIN, hJ1, hJN, hIJ, hW_le, hS_le⟩ :=
    lemma_continuous_localization hp hN a h (pos_iff_ne_zero.2 hW0) (pos_iff_ne_zero.2 hS0)
  let I := Nat.ceil (a 0 / blockScale N); let J := Nat.ceil (a 1 / blockScale N)
  have hS_nn : 0 ≤ hardyS p N I J := by
    rw [hardyS_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hardyNu_nonneg hp N _ _
  have hAS_le : (∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (blockWeightW N x) ∂volume) *
      (∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (blockWeightSigma p N y) ∂volume) ^ (p - 1) ≤
      1 := by
    calc _ ≤ ENNReal.ofReal (hardyA N I J) * ENNReal.ofReal (hardyS p N I J) ^ (p - 1) :=
          mul_le_mul hW_le (ENNReal.rpow_le_rpow hS_le hp1.le) zero_le zero_le
      _ = ENNReal.ofReal (hardyA N I J * hardyS p N I J ^ (p - 1)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hS_nn hp1.le,
            ← ENNReal.ofReal_mul (hardyA_nonneg N I J)]
      _ = 1 := by rw [hardyA_mul_hardyS_rpow hp hI1 hIN hJ1 hJN hIJ, ENNReal.ofReal_one]
  calc _ ≤ (1 : ℝ≥0∞) := hAS_le
    _ ≤ ENNReal.ofReal ((2 * h) ^ (3 * p)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) (by positivity))
    _ = ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by
        rw [Real.mul_rpow two_pos.le hh.le, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_pos hh]

/-- Continuous block test function `F_N` lifted from a discrete sequence `g : ℕ × ℕ → ℝ`. -/
noncomputable def blockTestFun (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  8 * (10 / blockScale N) ^ 2 * ∑ idx ∈ hardyGrid N,
    g idx * hardyNu p N idx.1 idx.2 * (blockUpperBox N idx.1 idx.2).indicator (fun _ ↦ 1) x

/-- Definitional unfolding of `blockTestFun`. -/
theorem blockTestFun_def (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    blockTestFun p N g x = 8 * (10 / blockScale N) ^ 2 * ∑ idx ∈ hardyGrid N,
      g idx * hardyNu p N idx.1 idx.2 *
        (blockUpperBox N idx.1 idx.2).indicator (fun _ ↦ 1) x := by rfl

/-- Borel measurability of `blockTestFun p N g`. -/
@[fun_prop] theorem measurable_blockTestFun (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    Measurable (blockTestFun p N g) := by
  rw [show blockTestFun p N g = fun x ↦ _ from funext (blockTestFun_def p N g)]
  refine (Finset.measurable_sum _ fun idx _ ↦ ?_).const_mul _
  exact (measurable_const.indicator (measurableSet_blockUpperBox N idx.1 idx.2)).const_mul _

/-- Nonnegativity of `blockTestFun p N g` when `1 < p` and `g ≥ 0` on `hardyGrid N`. -/
theorem blockTestFun_nonneg {p : ℝ} (hp : 1 < p) {N : ℕ} {g : ℕ × ℕ → ℝ}
    (hg : ∀ idx ∈ hardyGrid N, 0 ≤ g idx) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ blockTestFun p N g x := by
  rw [blockTestFun_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun idx hidx ↦ mul_nonneg
    (mul_nonneg (hg idx hidx) (hardyNu_nonneg hp N idx.1 idx.2))
    (Set.indicator_nonneg (M := ℝ) (fun _ _ ↦ zero_le_one) x))

/-- Support containment `Function.support (blockTestFun p N g) ⊆ blockSupportPos`. -/
theorem support_blockTestFun_subset (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    Function.support (blockTestFun p N g) ⊆ blockSupportPos := by
  intro x hx; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [blockTestFun_def, hardyGrid_def] at hx
  rw [Function.mem_support, blockTestFun_def] at hx; by_contra hnot
  exact hx (by rw [blockSum_eq_zero_of_notMem _
    (fun idx hidx hmem ↦ hnot (blockUpperBox_subset_blockSupportPos hN hidx hmem)), mul_zero])

/-- Compact support of `blockTestFun p N g`. -/
theorem hasCompactSupport_blockTestFun (p : ℝ) (N : ℕ) (g : ℕ × ℕ → ℝ) :
    HasCompactSupport (blockTestFun p N g) :=
  isCompact_blockSupportPos.of_isClosed_subset (isClosed_tsupport (f := blockTestFun p N g))
    (isCompact_blockSupportPos.isClosed.closure_subset_iff.2 (support_blockTestFun_subset p N g))

/-- Pointwise norm bound for `blockTestFun p N g`. -/
theorem norm_blockTestFun_le {p : ℝ} (hp : 1 < p) (N : ℕ) (g : ℕ × ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖blockTestFun p N g x‖ ≤
      8 * (10 / blockScale N) ^ 2 * ∑ idx ∈ hardyGrid N, |g idx| * hardyNu p N idx.1 idx.2 := by
  rw [blockTestFun_def, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 8 * (10 / blockScale N) ^ 2)]
  gcongr; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hardyNu_nonneg hp N idx.1 idx.2)]
  have hind : |(blockUpperBox N idx.1 idx.2).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ blockUpperBox N idx.1 idx.2 <;> simp [hx]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hardyNu_nonneg hp N idx.1 idx.2)) hind

/-- Positivity of `blockWeightSigma p N` on the support of `blockTestFun p N g`. -/
theorem blockTestFun_pos_sigma_of_ne_zero {p : ℝ} (hp : 1 < p) {N : ℕ} {g : ℕ × ℕ → ℝ}
    (hg : ∀ idx ∈ hardyGrid N, 0 ≤ g idx) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : blockTestFun p N g x ≠ 0) : 0 < blockWeightSigma p N x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [blockTestFun_def, hardyGrid_def] at hx
  have hpos := lt_of_le_of_ne (blockTestFun_nonneg hp hg x) hx.symm; rw [blockTestFun_def] at hpos
  have hex : ∃ idx ∈ hardyGrid N, x ∈ blockUpperBox N idx.1 idx.2 := by
    by_contra hnone; push Not at hnone
    rw [blockSum_eq_zero_of_notMem _ hnone, mul_zero] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨idx, hidx, hxB⟩ := hex
  rw [blockSum_eq_of_mem (fun a b hab ↦ blockUpperBox_disjoint hN hab) _ hidx hxB] at hpos
  have hnu_pos : 0 < hardyNu p N idx.1 idx.2 := by
    by_contra hle
    simp [le_antisymm (not_lt.1 hle) (hardyNu_nonneg hp N idx.1 idx.2)] at hpos
  rw [blockWeightSigma_eq_of_mem p hN hidx hxB]; have hρ := blockScale_pos hN; positivity

private lemma blockTestFun_eq_of_mem {N : ℕ} (hN : 1 ≤ N) (p : ℝ) (g : ℕ × ℕ → ℝ)
    {k l : ℕ} (hkl : (k, l) ∈ hardyGrid N) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ blockUpperBox N k l) :
    blockTestFun p N g x = 8 * (10 / blockScale N) ^ 2 * (g (k, l) * hardyNu p N k l) := by
  rw [blockTestFun_def, blockSum_eq_of_mem (fun a b hab ↦ blockUpperBox_disjoint hN hab) _ hkl hx]

private lemma blockUpperBox_subset_cubePos {N : ℕ} (hN : 1 ≤ N) {i j k l : ℕ}
    (hij : (i, j) ∈ hardyGrid N) (hkl : (k, l) ∈ hardyGrid N) (hik : i ≤ k) (hjl : j ≤ l)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ blockLowerBox N i j) :
    blockUpperBox N k l ⊆ oneSidedCubePos x (5 / 4 : ℝ) := by
  intro y hy; rw [mem_blockLowerBox] at hx; rw [mem_blockUpperBox] at hy
  rw [mem_hardyGrid] at hij hkl
  have hρ := blockScale_pos hN; have hNρ := mul_blockScale_eq hN
  have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
  have : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjl
  have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkl.2.1
  have : (l : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkl.2.2.2
  have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hij.1
  have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.2.2.1
  rw [mem_oneSidedCubePos]; intro coord; fin_cases coord
  · change x 0 ≤ y 0 ∧ y 0 ≤ x 0 + 5 / 4
    exact ⟨by nlinarith [hx.1.2, hy.1.1], by nlinarith [hx.1.1, hy.1.2]⟩
  · change x 1 ≤ y 1 ∧ y 1 ≤ x 1 + 5 / 4
    exact ⟨by nlinarith [hx.2.1.2, hy.2.1.1], by nlinarith [hx.2.1.1, hy.2.1.2]⟩
  · change x 2 ≤ y 2 ∧ y 2 ≤ x 2 + 5 / 4
    exact ⟨by linarith [hx.2.2.2, hy.2.2.1], by linarith [hx.2.2.1, hy.2.2.2]⟩

private lemma blockTestFun_oneSidedMaximal_ge {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N)
    {g : ℕ × ℕ → ℝ} (hg : ∀ idx ∈ hardyGrid N, 0 ≤ g idx) {i j : ℕ}
    (hij : (i, j) ∈ hardyGrid N) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ blockLowerBox N i j) :
    ENNReal.ofReal ((4 / 5 : ℝ) ^ 3 * hardyOp p N g i j) ≤
      oneSidedMaximal 3 (blockTestFun p N g) x := by
  have hij' := hij; rw [mem_hardyGrid] at hij'
  let subGrid : Finset (ℕ × ℕ) := Finset.Icc i N ×ˢ Finset.Icc j N
  have hsub_grid : ∀ idx ∈ subGrid, idx ∈ hardyGrid N := fun idx hidx ↦ by
    simp only [subGrid, Finset.mem_product, Finset.mem_Icc, mem_hardyGrid] at hidx ⊢; omega
  let U : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ idx ∈ subGrid, blockUpperBox N idx.1 idx.2
  have hU_sub : U ⊆ oneSidedCubePos x (5 / 4 : ℝ) := Set.iUnion₂_subset fun idx hidx ↦ by
    have hm := hidx; simp only [subGrid, Finset.mem_product, Finset.mem_Icc] at hm
    exact blockUpperBox_subset_cubePos hN hij (hsub_grid idx hidx) hm.1.1 hm.2.1 hx
  have hint_eq : ∫⁻ y in U, ‖blockTestFun p N g y‖ₑ ∂volume =
      ENNReal.ofReal (hardyOp p N g i j) := by
    rw [lintegral_biUnion_finset (fun _ _ _ _ hab ↦ blockUpperBox_disjoint hN hab)
      (fun idx _ ↦ measurableSet_blockUpperBox N idx.1 idx.2)]
    rw [Finset.sum_congr rfl fun idx hidx ↦ by
      rw [setLIntegral_congr_fun (measurableSet_blockUpperBox N idx.1 idx.2) fun y hy ↦ by
          rw [Real.eNorm_of_nonneg (blockTestFun_nonneg hp hg y),
            blockTestFun_eq_of_mem hN p g (hsub_grid idx hidx) hy],
        setLIntegral_block_const hN (volume_blockUpperBox hN idx.1 idx.2)]]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun idx hidx ↦
      mul_nonneg (hg idx (hsub_grid idx hidx)) (hardyNu_nonneg hp N idx.1 idx.2)),
      Finset.sum_product, hardyOp_def]
  have havg := setLAverage_oneSidedCubePos_le_oneSidedMaximal
    (blockTestFun p N g) x (by norm_num : (0 : ℝ) < 5 / 4)
  have h45 : (ENNReal.ofReal (5 / 4) ^ 3)⁻¹ = ENNReal.ofReal ((4 / 5 : ℝ) ^ 3) := by
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; norm_num
  rw [setLAverage_eq, volume_oneSidedCubePos x (by norm_num), ENNReal.div_eq_inv_mul, h45] at havg
  calc ENNReal.ofReal ((4 / 5 : ℝ) ^ 3 * hardyOp p N g i j)
      = ENNReal.ofReal ((4 / 5 : ℝ) ^ 3) * ENNReal.ofReal (hardyOp p N g i j) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ 3) *
          ∫⁻ y in oneSidedCubePos x (5 / 4 : ℝ), ‖blockTestFun p N g y‖ₑ ∂volume := by
        rw [← hint_eq]; gcongr
    _ ≤ oneSidedMaximal 3 (blockTestFun p N g) x := havg

private lemma eLorentzNorm_blockTestFun_ge {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N)
    {g : ℕ × ℕ → ℝ} (hg : ∀ idx ∈ hardyGrid N, 0 ≤ g idx) :
    ENNReal.ofReal ((4 / 5 : ℝ) ^ 3) *
        hardyWeakNormMu p N (fun idx ↦ hardyOp p N g idx.1 idx.2) ≤
      eLorentzNorm (oneSidedMaximal 3 (blockTestFun p N g)) (ENNReal.ofReal p) ∞
        (volume.withDensity fun x ↦ ENNReal.ofReal (blockWeightW N x)) := by
  have hp0 := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  let w : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (blockWeightW N x)
  rw [hardyWeakNormMu_eq_iSup hp0,
    eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top, hqinv, ENNReal.mul_iSup]
  refine iSup_le fun t' ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun ht' ↦ ?_
  let c : ℝ := (4 / 5 : ℝ) ^ 3; have hc : 0 < c := by norm_num [c]
  let t : ℝ := c * t'; have ht : 0 < t := mul_pos hc ht'
  let sFilt : Finset (ℕ × ℕ) := (hardyGrid N).filter fun idx ↦ t' < |hardyOp p N g idx.1 idx.2|
  let E : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ idx ∈ sFilt, blockLowerBox N idx.1 idx.2
  have hE_sub : E ⊆ {x | ENNReal.ofReal t < ‖oneSidedMaximal 3 (blockTestFun p N g) x‖ₑ} := by
    intro x hx; simp only [E, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨idx, hidx, hxB⟩ := hx
    have hidxG : idx ∈ hardyGrid N := (Finset.mem_filter.1 hidx).1
    have hidxGt : t' < |hardyOp p N g idx.1 idx.2| := (Finset.mem_filter.1 hidx).2
    have hidx' := hidxG; rw [mem_hardyGrid] at hidx'
    have hop_nn := hardyOp_nonneg hp hg hidx'.1 hidx'.2.2.1
    have hlt_real : t < c * hardyOp p N g idx.1 idx.2 := by
      dsimp [t]; rw [abs_of_nonneg hop_nn] at hidxGt; exact mul_lt_mul_of_pos_left hidxGt hc
    have hlt_enn : ENNReal.ofReal t < ENNReal.ofReal (c * hardyOp p N g idx.1 idx.2) :=
      (ENNReal.ofReal_lt_ofReal_iff (ht.trans hlt_real)).2 hlt_real
    simp only [Set.mem_ofPred_eq, eNorm_eq_self]
    exact hlt_enn.trans_le (blockTestFun_oneSidedMaximal_ge hp hN hg hidxG hxB)
  have hE_m : MeasurableSet E :=
    Finset.measurableSet_biUnion sFilt fun idx _ ↦ measurableSet_blockLowerBox N idx.1 idx.2
  have hE_meas : (volume.withDensity w) E =
      ENNReal.ofReal (∑ idx ∈ sFilt, hardyMu N idx.1 idx.2) := by
    rw [withDensity_apply _ hE_m,
      lintegral_biUnion_finset (fun _ _ _ _ hab ↦ blockLowerBox_disjoint hN hab)
        (fun idx _ ↦ measurableSet_blockLowerBox N idx.1 idx.2),
      Finset.sum_congr rfl fun idx hidx ↦
        setLIntegral_blockLowerBox_blockWeightW hN (Finset.mem_filter.1 hidx).1,
      ← ENNReal.ofReal_sum_of_nonneg fun idx _ ↦ hardyMu_nonneg N idx.1 idx.2]
  have hpow_le : ENNReal.ofReal ((∑ idx ∈ sFilt, hardyMu N idx.1 idx.2) ^ (1 / p)) ≤
      (volume.withDensity w) {x | ENNReal.ofReal t < ‖oneSidedMaximal 3 (blockTestFun p N g) x‖ₑ} ^
        (1 / p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun idx _ ↦ hardyMu_nonneg N idx.1 idx.2) (one_div_pos.2 hp0).le,
      ← hE_meas]
    exact ENNReal.rpow_le_rpow (measure_mono hE_sub) (one_div_pos.2 hp0).le
  calc ENNReal.ofReal c * ENNReal.ofReal
        (t' * (∑ idx ∈ hardyGrid N with t' < |hardyOp p N g idx.1 idx.2|,
          hardyMu N idx.1 idx.2) ^ (1 / p))
      = ENNReal.ofReal t * ENNReal.ofReal ((∑ idx ∈ sFilt, hardyMu N idx.1 idx.2) ^ (1 / p)) := by
        rw [← ENNReal.ofReal_mul hc.le, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hc.le ht'.le)]
    _ ≤ ENNReal.ofReal t * (volume.withDensity w)
          {x | ENNReal.ofReal t < ‖oneSidedMaximal 3 (blockTestFun p N g) x‖ₑ} ^ (1 / p) := by
        gcongr
    _ ≤ _ := le_iSup₂_of_le t ht le_rfl

private lemma lintegral_blockTestFun_rpow_mul_blockWeightSigma {p : ℝ} (hp : 1 < p) {N : ℕ}
    (hN : 1 ≤ N) {g : ℕ × ℕ → ℝ} (hg : ∀ idx ∈ hardyGrid N, 0 ≤ g idx) :
    ∫⁻ x in {x | 0 < blockWeightSigma p N x},
      ENNReal.ofReal (blockTestFun p N g x ^ p * blockWeightSigma p N x ^ (1 - p)) ∂volume =
      ENNReal.ofReal (∑ idx ∈ hardyGrid N, g idx ^ p * hardyNu p N idx.1 idx.2) := by
  have hp0 := zero_lt_one.trans hp
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < blockWeightSigma p N x}
  rw [setLIntegral_sum_over_disjoint_boxes
    (fun idx ↦ measurableSet_blockUpperBox N idx.1 idx.2)
    (fun _ _ hab ↦ blockUpperBox_disjoint hN hab)
    (measurableSet_lt measurable_const (measurable_blockWeightSigma p N))
    (fun x hx ↦ by
      rw [blockTestFun_def, blockSum_eq_zero_of_notMem _ hx, mul_zero,
        Real.zero_rpow hp0.ne', zero_mul])]
  have hterm : ∀ idx ∈ hardyGrid N,
      (∫⁻ x in S ∩ blockUpperBox N idx.1 idx.2,
        ENNReal.ofReal (blockTestFun p N g x ^ p * blockWeightSigma p N x ^ (1 - p)) ∂volume) =
      ENNReal.ofReal (g idx ^ p * hardyNu p N idx.1 idx.2) := fun idx hidx ↦ by
    have hM_pos : 0 < 8 * (10 / blockScale N) ^ 2 := by have hρ := blockScale_pos hN; positivity
    rcases eq_or_lt_of_le (hardyNu_nonneg hp N idx.1 idx.2) with hnu0 | hnu_pos
    · have hempty : S ∩ blockUpperBox N idx.1 idx.2 = ∅ := by
        ext x; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxS, hxB⟩
        rw [blockWeightSigma_eq_of_mem p hN hidx hxB, ← hnu0, mul_zero] at hxS
        exact lt_irrefl 0 hxS
      rw [hempty, setLIntegral_empty, ← hnu0, mul_zero, ENNReal.ofReal_zero]
    · have hsub : blockUpperBox N idx.1 idx.2 ⊆ S := fun x hxB ↦ by
        simp only [S, Set.mem_ofPred_eq]; rw [blockWeightSigma_eq_of_mem p hN hidx hxB]
        exact mul_pos hM_pos hnu_pos
      rw [Set.inter_eq_right.2 hsub]
      have hconst : ∀ x ∈ blockUpperBox N idx.1 idx.2,
          blockTestFun p N g x ^ p * blockWeightSigma p N x ^ (1 - p) =
            8 * (10 / blockScale N) ^ 2 * (g idx ^ p * hardyNu p N idx.1 idx.2) := fun x hxB ↦ by
        rw [blockTestFun_eq_of_mem hN p g hidx hxB, blockWeightSigma_eq_of_mem p hN hidx hxB]
        let M : ℝ := 8 * (10 / blockScale N) ^ 2
        rw [Real.mul_rpow hM_pos.le (mul_nonneg (hg idx hidx) hnu_pos.le),
          Real.mul_rpow (hg idx hidx) hnu_pos.le, Real.mul_rpow hM_pos.le hnu_pos.le]
        calc M ^ p * (g idx ^ p * hardyNu p N idx.1 idx.2 ^ p) *
              (M ^ (1 - p) * hardyNu p N idx.1 idx.2 ^ (1 - p))
            = (M ^ p * M ^ (1 - p)) *
                (g idx ^ p * (hardyNu p N idx.1 idx.2 ^ p *
                  hardyNu p N idx.1 idx.2 ^ (1 - p))) := by ring
          _ = M * (g idx ^ p * hardyNu p N idx.1 idx.2) := by
              rw [← Real.rpow_add hM_pos, ← Real.rpow_add hnu_pos, add_sub_cancel,
                Real.rpow_one, Real.rpow_one]
      rw [setLIntegral_congr_fun (measurableSet_blockUpperBox N idx.1 idx.2)
          (fun x hx ↦ by rw [hconst x hx]),
        setLIntegral_block_const hN (volume_blockUpperBox hN idx.1 idx.2)]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun idx hidx ↦
    mul_nonneg (Real.rpow_nonneg (hg idx hidx) p) (hardyNu_nonneg hp N idx.1 idx.2)]

/-- Existence of a compactly supported nonnegative test function `F`
(, `\eqref{eq:continuous-block-bad}`) witnessing the
`c (log N)^{1/p'}` weak-type lower bound simultaneously for every admissible density `v` bounded
by `\widetilde Σ_N^{1-p}` on `{0 < \widetilde Σ_N}`. -/
theorem exists_continuous_block_bad_testFun {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 8 ≤ N →
      ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ,
        Measurable F ∧ HasCompactSupport F ∧ (∀ x, 0 ≤ F x) ∧
        (∀ x, F x ≠ 0 → 0 < blockWeightSigma p N x) ∧ (∃ B : ℝ, ∀ x, ‖F x‖ ≤ B) ∧
        0 < ∫⁻ x in {x | 0 < blockWeightSigma p N x},
          ENNReal.ofReal (F x ^ p * blockWeightSigma p N x ^ (1 - p)) ∂volume ∧
        ∫⁻ x in {x | 0 < blockWeightSigma p N x},
          ENNReal.ofReal (F x ^ p * blockWeightSigma p N x ^ (1 - p)) ∂volume < ∞ ∧
        ∀ v : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞,
          Measurable v → (∀ x, 0 < blockWeightSigma p N x → 0 < v x) →
          (∀ x, 0 < blockWeightSigma p N x →
            v x ≤ ENNReal.ofReal (blockWeightSigma p N x ^ (1 - p))) →
          MemLp F (ENNReal.ofReal p) (volume.withDensity v) ∧
            0 < eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) ∧
            ENNReal.ofReal (c * Real.log N ^ (1 / hardyConj p)) *
              eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) ≤
              eLorentzNorm (oneSidedMaximal 3 F) (ENNReal.ofReal p) ∞
                (volume.withDensity fun x ↦ ENNReal.ofReal (blockWeightW N x)) := by
  have hp0 := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  obtain ⟨c₁, hc₁, hlower⟩ := hardyOpWeakNorm_lower_bound hp
  refine ⟨(4 / 5 : ℝ) ^ 3 * (1 / 2 : ℝ) * c₁, by positivity, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  obtain ⟨g, _, hg_nn, hg_norm_pos, hgood⟩ := exists_hardyOp_good_test_fun hp hN
  let F := blockTestFun p N g
  have hF_meas := measurable_blockTestFun p N g
  have hF_nn : ∀ x, 0 ≤ F x := blockTestFun_nonneg hp fun x _ ↦ hg_nn x
  have hF_supp : ∀ x, F x ≠ 0 → 0 < blockWeightSigma p N x :=
    fun x hx ↦ blockTestFun_pos_sigma_of_ne_zero hp (fun idx _ ↦ hg_nn idx) hx
  have hSum_eq : (∑ idx ∈ hardyGrid N, g idx ^ p * hardyNu p N idx.1 idx.2) =
      hardyLpNormNu p N g ^ p := by
    rw [hardyLpNormNu_def, one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun idx _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hardyNu_nonneg hp N idx.1 idx.2)) hp0.ne']
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [abs_of_nonneg (hg_nn idx)]
  have hInt_eq : ∫⁻ x in {x | 0 < blockWeightSigma p N x},
      ENNReal.ofReal (F x ^ p * blockWeightSigma p N x ^ (1 - p)) ∂volume =
      ENNReal.ofReal (hardyLpNormNu p N g ^ p) := by
    rw [lintegral_blockTestFun_rpow_mul_blockWeightSigma hp hN1 (fun x _ ↦ hg_nn x), hSum_eq]
  have hInt_lt : ∫⁻ x in {x | 0 < blockWeightSigma p N x},
      ENNReal.ofReal (F x ^ p * blockWeightSigma p N x ^ (1 - p)) ∂volume < ∞ :=
    hInt_eq ▸ ENNReal.ofReal_lt_top
  refine ⟨F, hF_meas, hasCompactSupport_blockTestFun p N g, hF_nn, hF_supp,
    ⟨_, norm_blockTestFun_le hp N g⟩,
    hInt_eq ▸ ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hg_norm_pos p), hInt_lt,
    fun v hv_meas hv_pos hv_le ↦ ?_⟩
  have hF_aesm : AEStronglyMeasurable F (volume.withDensity v) := hF_meas.aestronglyMeasurable
  have heLp_eq : eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) =
      (∫⁻ x, v x * ‖F x‖ₑ ^ p ∂volume) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hF_aesm,
      ENNReal.toReal_ofReal hp0.le, one_div,
      lintegral_withDensity_eq_lintegral_mul _ hv_meas (hF_meas.eNorm.pow_const p)]; rfl
  have hpt_le : ∀ x, v x * ‖F x‖ₑ ^ p ≤ {x | 0 < blockWeightSigma p N x}.indicator
      (fun x ↦ ENNReal.ofReal (F x ^ p * blockWeightSigma p N x ^ (1 - p))) x := fun x ↦ by
    by_cases hxS : 0 < blockWeightSigma p N x
    · rw [Set.indicator_of_mem hxS, Real.eNorm_of_nonneg (hF_nn x),
        ENNReal.ofReal_mul (Real.rpow_nonneg (hF_nn x) p),
        ENNReal.ofReal_rpow_of_nonneg (hF_nn x) hp0.le, mul_comm (v x)]
      gcongr; exact hv_le x hxS
    · have hFx0 : F x = 0 := by_contra fun hne ↦ hxS (hF_supp x hne)
      simp [hFx0, ENNReal.zero_rpow_of_pos hp0]
  have hInt_v_le : ∫⁻ x, v x * ‖F x‖ₑ ^ p ∂volume ≤
      ∫⁻ x in {x | 0 < blockWeightSigma p N x},
        ENNReal.ofReal (F x ^ p * blockWeightSigma p N x ^ (1 - p)) ∂volume := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const (measurable_blockWeightSigma p N))]
    exact lintegral_mono hpt_le
  have hLp_le : eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) ≤
      ENNReal.ofReal (hardyLpNormNu p N g) := by
    calc eLpNorm F (ENNReal.ofReal p) (volume.withDensity v)
        ≤ (ENNReal.ofReal (hardyLpNormNu p N g ^ p)) ^ (1 / p) := by rw [heLp_eq, ← hInt_eq]; gcongr
      _ = ENNReal.ofReal (hardyLpNormNu p N g) := by
          rw [← ENNReal.ofReal_rpow_of_pos hg_norm_pos, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hLp_pos : 0 < eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) := by
    have hex_idx : ∃ idx ∈ hardyGrid N, 0 < g idx ^ p * hardyNu p N idx.1 idx.2 := by
      by_contra hnone; push Not at hnone
      have hsum0 : (∑ idx ∈ hardyGrid N, g idx ^ p * hardyNu p N idx.1 idx.2) ≤ 0 :=
        Finset.sum_nonpos fun idx hidx ↦ hnone idx hidx
      rw [hSum_eq] at hsum0; linarith [Real.rpow_pos_of_pos hg_norm_pos p]
    obtain ⟨idx, hidx, hidx_pos⟩ := hex_idx
    have hg_pos : 0 < g idx := lt_of_le_of_ne (hg_nn idx) fun h0 ↦ by
      simp [← h0, Real.zero_rpow hp0.ne'] at hidx_pos
    have hnu_pos : 0 < hardyNu p N idx.1 idx.2 :=
      lt_of_le_of_ne (hardyNu_nonneg hp N idx.1 idx.2) fun h0 ↦ by simp [← h0] at hidx_pos
    have hM_pos : 0 < 8 * (10 / blockScale N) ^ 2 := by have hρ := blockScale_pos hN1; positivity
    have hvol_pos : 0 < volume (blockUpperBox N idx.1 idx.2) := by
      rw [volume_blockUpperBox hN1 idx.1 idx.2, ENNReal.ofReal_pos]
      have hρ := blockScale_pos hN1; positivity
    have hInt_box_pos : 0 < ∫⁻ x in blockUpperBox N idx.1 idx.2, v x * ‖F x‖ₑ ^ p ∂volume := by
      refine (setLIntegral_pos_iff (hv_meas.mul (hF_meas.eNorm.pow_const p))).2
        (hvol_pos.trans_le (measure_mono fun x hxB ↦ ⟨?_, hxB⟩))
      have hSig_pos : 0 < blockWeightSigma p N x := by
        rw [blockWeightSigma_eq_of_mem p hN1 hidx hxB]; exact mul_pos hM_pos hnu_pos
      have hFx_pos : 0 < F x := by
        dsimp [F]; rw [blockTestFun_eq_of_mem hN1 p g hidx hxB]; positivity
      have hnorm_pos : 0 < ‖F x‖ₑ ^ p := by
        rw [Real.eNorm_of_nonneg hFx_pos.le]
        exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hFx_pos) ENNReal.ofReal_ne_top
      exact Function.mem_support.2 (ENNReal.mul_pos (hv_pos x hSig_pos).ne' hnorm_pos.ne').ne'
    rw [heLp_eq]
    exact ENNReal.rpow_pos (hInt_box_pos.trans_le (setLIntegral_le_lintegral _ _))
      (hInt_v_le.trans_lt hInt_lt).ne
  have hlog_nn : 0 ≤ Real.log N ^ (1 / hardyConj p) :=
    Real.rpow_nonneg (zero_le_one.trans (one_le_log_of_eight_le hN)) _
  have hconst_eq : (4 / 5 : ℝ) ^ 3 * (1 / 2 : ℝ) * c₁ * Real.log N ^ (1 / hardyConj p) *
      hardyLpNormNu p N g = (4 / 5 : ℝ) ^ 3 * ((1 / 2 : ℝ) * hardyLpNormNu p N g *
        (c₁ * Real.log N ^ (1 / hardyConj p))) := by ring
  have hWeak_ge : ENNReal.ofReal ((4 / 5 : ℝ) ^ 3 * (1 / 2 : ℝ) * c₁ *
      Real.log N ^ (1 / hardyConj p)) * eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) ≤
      eLorentzNorm (oneSidedMaximal 3 F) (ENNReal.ofReal p) ∞
        (volume.withDensity fun x ↦ ENNReal.ofReal (blockWeightW N x)) := by
    calc _ ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ 3 * (1 / 2 : ℝ) * c₁ * Real.log N ^ (1 / hardyConj p)) *
            ENNReal.ofReal (hardyLpNormNu p N g) := by gcongr
      _ = ENNReal.ofReal ((4 / 5 : ℝ) ^ 3) * (ENNReal.ofReal ((1 / 2 : ℝ) * hardyLpNormNu p N g) *
            ENNReal.ofReal (c₁ * Real.log N ^ (1 / hardyConj p))) := by
          rw [← ENNReal.ofReal_mul (by positivity), hconst_eq,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ 3) *
            (ENNReal.ofReal ((1 / 2 : ℝ) * hardyLpNormNu p N g) * hardyOpWeakNorm p N) := by
          gcongr; exact (hlower N hN).1
      _ ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ 3) *
            hardyWeakNormMu p N (fun idx ↦ hardyOp p N g idx.1 idx.2) := by gcongr
      _ ≤ _ := eLorentzNorm_blockTestFun_ge hp hN1 fun x _ ↦ hg_nn x
  exact ⟨memLp_iff.2 (hLp_le.trans_lt ENNReal.ofReal_lt_top), hLp_pos, hWeak_ge⟩

end LocalizationAndFiniteEstimates

section BlockScaling

private lemma rpow_neg_inv_sub_one_cancel {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    α * (α ^ (-(1 / (p - 1)))) ^ (p - 1) = 1 := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rw [← Real.rpow_mul hα.le, show -(1 / (p - 1)) * (p - 1) = -1 by field_simp,
    Real.rpow_neg_one, mul_inv_cancel₀ hα.ne']

private lemma beta_mul_alpha_rpow_one_div {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    α ^ (-(1 / (p - 1))) * α ^ (1 / p) = (α ^ (-(1 / (p - 1)))) ^ (1 / p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'; have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rw [← Real.rpow_mul hα.le, ← Real.rpow_add hα]; congr 1; field_simp; ring

private lemma eLorentzNorm_const_mul_ennreal {X : Type*} [MeasurableSpace X]
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha_top : a ≠ ∞) (u : X → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (μ : Measure X) :
    eLorentzNorm (fun x ↦ a * u x) (ENNReal.ofReal p) ∞ μ =
      a * eLorentzNorm u (ENNReal.ofReal p) ∞ μ := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]
  have ha_real := ENNReal.toReal_pos ha0 ha_top
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top,
    eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top, hqinv, ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup_le fun s ↦ by
    rw [ENNReal.mul_iSup]; refine iSup_le fun hs ↦ ?_
    have hts : a * ENNReal.ofReal s = ENNReal.ofReal (a.toReal * s) := by
      nth_rw 1 [← ENNReal.ofReal_toReal ha_top]; rw [← ENNReal.ofReal_mul ha_real.le]
    have hset : {x | ENNReal.ofReal s < ‖u x‖ₑ} =
        {x | ENNReal.ofReal (a.toReal * s) < ‖a * u x‖ₑ} := by
      ext x; simp only [Set.mem_ofPred_eq, eNorm_eq_self]
      rw [← hts, ENNReal.mul_lt_mul_iff_right ha0 ha_top]
    rw [← mul_assoc, hts, hset]; exact le_iSup₂_of_le (a.toReal * s) (mul_pos ha_real hs) le_rfl)
  let s : ℝ := t / a.toReal
  have hts : ENNReal.ofReal t = a * ENNReal.ofReal s := by
    nth_rw 1 [← ENNReal.ofReal_toReal ha_top]; rw [← ENNReal.ofReal_mul ha_real.le]
    congr 1; dsimp [s]; field_simp [ha_real.ne']
  have hset : {x | ENNReal.ofReal t < ‖a * u x‖ₑ} = {x | ENNReal.ofReal s < ‖u x‖ₑ} := by
    ext x; simp only [Set.mem_ofPred_eq, eNorm_eq_self]
    rw [hts, ENNReal.mul_lt_mul_iff_right ha0 ha_top]
  rw [hset, hts, mul_assoc, ← ENNReal.mul_iSup]; gcongr
  exact le_iSup₂_of_le s (div_pos ht ha_real) le_rfl

private lemma eLorentzNorm_smul_measure {X : Type*} [MeasurableSpace X] {E : Type*} [ENorm E]
    {c : ℝ≥0∞} (u : X → E) {p : ℝ} (hp : 0 < p) (μ : Measure X) :
    eLorentzNorm u (ENNReal.ofReal p) ∞ (c • μ) =
      c ^ (1 / p) * eLorentzNorm u (ENNReal.ofReal p) ∞ μ := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top,
    eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top, hqinv, ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp).le]; ring

/-- Invariance of the two-weight `A_{p,3}^+` block product under the conjugate scaling
`\alpha \widetilde W_N`, `\beta \widetilde \Sigma_N` with `\beta = \alpha^{-1/(p-1)}`
(`\eqref{eq:scaling}`). -/
theorem block_scaling_ap_invariant {p α : ℝ} (hp : 1 < p) (hα : 0 < α) (N : ℕ)
    (a : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    let β := α ^ (-(1 / (p - 1)))
    (∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (α * blockWeightW N x) ∂volume) *
      (∫⁻ y in oneSidedCubePos a h,
        ENNReal.ofReal (β * blockWeightSigma p N y) ∂volume) ^ (p - 1) =
      (∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (blockWeightW N x) ∂volume) *
        (∫⁻ y in oneSidedCubePos a h,
          ENNReal.ofReal (blockWeightSigma p N y) ∂volume) ^ (p - 1) := by
  intro β; have hp1 : 0 < p - 1 := sub_pos.2 hp; have hβ : 0 < β := Real.rpow_pos_of_pos hα _
  have hW_eq : (fun x ↦ ENNReal.ofReal (α * blockWeightW N x)) =
      fun x ↦ ENNReal.ofReal α * ENNReal.ofReal (blockWeightW N x) :=
    funext fun _ ↦ ENNReal.ofReal_mul hα.le
  have hS_eq : (fun y ↦ ENNReal.ofReal (β * blockWeightSigma p N y)) =
      fun y ↦ ENNReal.ofReal β * ENNReal.ofReal (blockWeightSigma p N y) :=
    funext fun _ ↦ ENNReal.ofReal_mul hβ.le
  rw [hW_eq, hS_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
    ENNReal.ofReal_rpow_of_nonneg hβ.le hp1.le, mul_mul_mul_comm, ← ENNReal.ofReal_mul hα.le,
    rpow_neg_inv_sub_one_cancel hp hα, ENNReal.ofReal_one, one_mul]

/-- Uniform `A_{p,3}^+` bound for the rescaled finite block weights
`\alpha \widetilde W_N` and `\beta \widetilde \Sigma_N` with `\beta = \alpha^{-1/(p-1)}`. -/
theorem block_scaling_ap_bound {p α : ℝ} (hp : 1 < p) (hα : 0 < α) (N : ℕ)
    (a : EuclideanSpace ℝ (Fin 3)) {h : ℝ} (hh : 0 < h) :
    let β := α ^ (-(1 / (p - 1)))
    (∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (α * blockWeightW N x) ∂volume) *
      (∫⁻ y in oneSidedCubePos a h,
        ENNReal.ofReal (β * blockWeightSigma p N y) ∂volume) ^ (p - 1) ≤
      ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by
  intro β; rw [block_scaling_ap_invariant hp hα N a h]; exact block_Ap_bound hp N a hh

/-- Exact scaling invariance of the weak-`L^p` and `L^p` norms and their ratio under
`(α • w, α • v, β • F)` with `β = α ^ (-(1 / (p - 1)))` (`\eqref{eq:scaling}`). -/
theorem block_scaling_weak_ratio {p α : ℝ} (hp : 1 < p) (hα : 0 < α)
    (F : EuclideanSpace ℝ (Fin 3) → ℝ) (w v : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    let β := α ^ (-(1 / (p - 1)))
    eLorentzNorm (oneSidedMaximal 3 (fun x ↦ β * F x)) (ENNReal.ofReal p) ∞
        (volume.withDensity fun x ↦ ENNReal.ofReal α * w x) =
      ENNReal.ofReal (β ^ (1 / p)) *
        eLorentzNorm (oneSidedMaximal 3 F) (ENNReal.ofReal p) ∞ (volume.withDensity w) ∧
    eLpNorm (fun x ↦ β * F x) (ENNReal.ofReal p)
        (volume.withDensity fun x ↦ ENNReal.ofReal α * v x) =
      ENNReal.ofReal (β ^ (1 / p)) * eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) ∧
    eLorentzNorm (oneSidedMaximal 3 (fun x ↦ β * F x)) (ENNReal.ofReal p) ∞
        (volume.withDensity fun x ↦ ENNReal.ofReal α * w x) /
        eLpNorm (fun x ↦ β * F x) (ENNReal.ofReal p)
          (volume.withDensity fun x ↦ ENNReal.ofReal α * v x) =
      eLorentzNorm (oneSidedMaximal 3 F) (ENNReal.ofReal p) ∞ (volume.withDensity w) /
        eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) := by
  intro β; have hp0 := zero_lt_one.trans hp; have hβ : 0 < β := Real.rpow_pos_of_pos hα _
  have hβp_pos : 0 < β ^ (1 / p) := Real.rpow_pos_of_pos hβ _
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  have hβ_enorm : ‖β‖ₑ = ENNReal.ofReal β := Real.eNorm_of_nonneg hβ.le
  have hfactor : ENNReal.ofReal β * ENNReal.ofReal α ^ (1 / p) = ENNReal.ofReal (β ^ (1 / p)) := by
    rw [ENNReal.ofReal_rpow_of_pos hα, ← ENNReal.ofReal_mul hβ.le,
      beta_mul_alpha_rpow_one_div hp hα]
  have hnum :
      eLorentzNorm (oneSidedMaximal 3 (fun x ↦ β * F x)) (ENNReal.ofReal p) ∞
          (volume.withDensity fun x ↦ ENNReal.ofReal α * w x) =
        ENNReal.ofReal (β ^ (1 / p)) *
          eLorentzNorm (oneSidedMaximal 3 F) (ENNReal.ofReal p) ∞ (volume.withDensity w) := by
    have hM : oneSidedMaximal 3 (fun x ↦ β * F x) =
        fun x ↦ ENNReal.ofReal β * oneSidedMaximal 3 F x :=
      funext fun x ↦ (oneSidedMaximal_const_smul β F x).trans (by rw [hβ_enorm])
    have hw_smul : (volume.withDensity fun x ↦ ENNReal.ofReal α * w x) =
        ENNReal.ofReal α • volume.withDensity w :=
      withDensity_smul' (ENNReal.ofReal α) w ENNReal.ofReal_ne_top
    rw [hM, hw_smul, eLorentzNorm_smul_measure _ hp0,
      eLorentzNorm_const_mul_ennreal (ENNReal.ofReal_pos.2 hβ).ne' ENNReal.ofReal_ne_top _ hp0,
      ← mul_assoc, mul_comm (ENNReal.ofReal α ^ (1 / p)), hfactor]
  have hden :
      eLpNorm (fun x ↦ β * F x) (ENNReal.ofReal p)
          (volume.withDensity fun x ↦ ENNReal.ofReal α * v x) =
        ENNReal.ofReal (β ^ (1 / p)) * eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) := by
    have hv_smul : (volume.withDensity fun x ↦ ENNReal.ofReal α * v x) =
        ENNReal.ofReal α • volume.withDensity v :=
      withDensity_smul' (ENNReal.ofReal α) v ENNReal.ofReal_ne_top
    have hF_smul : (fun x ↦ β * F x) = β • F := rfl
    rw [hv_smul, hF_smul, eLpNorm_smul_measure_of_ne_zero hα_ne0, eLpNorm_const_smul,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le, hβ_enorm,
      smul_eq_mul, ← mul_assoc, mul_comm (ENNReal.ofReal α ^ (1 / p)), hfactor]
  exact ⟨hnum, hden, by rw [hnum, hden, ENNReal.mul_div_mul_left _ _
    (ENNReal.ofReal_pos.2 hβp_pos).ne' ENNReal.ofReal_ne_top]⟩

/-- Rescaled version of `exists_continuous_block_bad_testFun` directly producing, for every
`N ≥ 8` and `α > 0`, a nonnegative compactly supported test function `F` for the rescaled pair
`(α * blockWeightW N, β * blockWeightSigma p N)` with the same uniform constant `c > 0`. -/
theorem exists_continuous_block_scaled_bad_testFun {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 8 ≤ N → ∀ {α : ℝ}, 0 < α →
      let β := α ^ (-(1 / (p - 1)))
      ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ,
        Measurable F ∧ HasCompactSupport F ∧ (∀ x, 0 ≤ F x) ∧
        (∀ x, F x ≠ 0 → 0 < β * blockWeightSigma p N x) ∧
        (∀ v : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞,
          Measurable v → (∀ x, 0 < blockWeightSigma p N x → 0 < v x) →
          (∀ x, 0 < blockWeightSigma p N x →
            v x ≤ ENNReal.ofReal ((β * blockWeightSigma p N x) ^ (1 - p))) →
          MemLp F (ENNReal.ofReal p) (volume.withDensity v) ∧
            0 < eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) ∧
            ENNReal.ofReal (c * Real.log N ^ (1 / hardyConj p)) *
              eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) ≤
              eLorentzNorm (oneSidedMaximal 3 F) (ENNReal.ofReal p) ∞
                (volume.withDensity fun x ↦ ENNReal.ofReal (α * blockWeightW N x))) := by
  obtain ⟨c, hc, hbad⟩ := exists_continuous_block_bad_testFun hp
  refine ⟨c, hc, fun N hN {α} hα ↦ ?_⟩
  intro β; have hp0 := zero_lt_one.trans hp; have hβ : 0 < β := Real.rpow_pos_of_pos hα _
  have hβp_pos : 0 < β ^ (1 / p) := Real.rpow_pos_of_pos hβ _
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  obtain ⟨F₀, hF₀_meas, hF₀_supp_cpt, hF₀_nn, hF₀_supp, _, _, _, hF₀_v⟩ := hbad N hN
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ β * F₀ x
  refine ⟨F, hF₀_meas.const_mul β, hF₀_supp_cpt.comp_left (mul_zero β),
    fun x ↦ mul_nonneg hβ.le (hF₀_nn x),
    fun x hx ↦ mul_pos hβ (hF₀_supp x fun h0 ↦ hx (by dsimp [F]; rw [h0, mul_zero])),
    fun v hv_meas hv_pos hv_le ↦ ?_⟩
  let v₀ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal α)⁻¹ * v x
  have hv₀_le : ∀ x, 0 < blockWeightSigma p N x →
      v₀ x ≤ ENNReal.ofReal (blockWeightSigma p N x ^ (1 - p)) := fun x hx ↦ by
    have hβ1p : β ^ (1 - p) = α := by
      have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'; dsimp [β]
      rw [← Real.rpow_mul hα.le, show -(1 / (p - 1)) * (1 - p) = 1 by field_simp; ring,
        Real.rpow_one]
    calc (ENNReal.ofReal α)⁻¹ * v x
        ≤ (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal ((β * blockWeightSigma p N x) ^ (1 - p)) := by
          gcongr; exact hv_le x hx
      _ = ENNReal.ofReal (blockWeightSigma p N x ^ (1 - p)) := by
          rw [Real.mul_rpow hβ.le hx.le, hβ1p, ENNReal.ofReal_mul hα.le, ← mul_assoc,
            ENNReal.inv_mul_cancel hα_ne0 ENNReal.ofReal_ne_top, one_mul]
  obtain ⟨hmem₀, hpos₀, hineq₀⟩ := hF₀_v v₀ (hv_meas.const_mul _)
    (fun x hx ↦ ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (hv_pos x hx).ne')
    hv₀_le
  have hv_eq : v = fun x ↦ ENNReal.ofReal α * v₀ x := by
    ext x; dsimp [v₀]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hα_ne0 ENNReal.ofReal_ne_top, one_mul]
  have hw_eq : (fun x ↦ ENNReal.ofReal (α * blockWeightW N x)) =
      fun x ↦ ENNReal.ofReal α * ENNReal.ofReal (blockWeightW N x) :=
    funext fun _ ↦ ENNReal.ofReal_mul hα.le
  obtain ⟨hnum_scale, hden_scale, _⟩ :=
    block_scaling_weak_ratio hp hα F₀ (fun x ↦ ENNReal.ofReal (blockWeightW N x)) v₀
  rw [← hv_eq] at hden_scale; rw [← hw_eq] at hnum_scale
  have hlt : eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) < ∞ := by
    dsimp [F]; rw [hden_scale]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem₀.eLpNorm_lt_top
  have hpos : 0 < eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) := by
    dsimp [F]; rw [hden_scale]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hβp_pos).ne' hpos₀.ne'
  have hineq : ENNReal.ofReal (c * Real.log N ^ (1 / hardyConj p)) *
      eLpNorm F (ENNReal.ofReal p) (volume.withDensity v) ≤
      eLorentzNorm (oneSidedMaximal 3 F) (ENNReal.ofReal p) ∞
        (volume.withDensity fun x ↦ ENNReal.ofReal (α * blockWeightW N x)) := by
    dsimp [F]
    rw [hden_scale, hnum_scale, ← mul_assoc, mul_comm _ (ENNReal.ofReal (β ^ (1 / p))), mul_assoc]
    gcongr
  exact ⟨memLp_iff.2 hlt, hpos, hineq⟩

end BlockScaling

end Papers.arxiv_2609_08975
