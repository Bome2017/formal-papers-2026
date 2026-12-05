module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, and Christine Solnon, "Anytime Solver Evaluation with a Normalized Signed Primal
   Integral and Explicit Reference Policies - Extended Version", arXiv:2608.18288 (v3),
   https://arxiv.org/abs/2608.18288. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or licensors is implied. See README.md.
-/

public import Papers.arxiv_2608_18288.GapKernels
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical Objectives and Lexicographic Scalarization (`arXiv:2608.18288v3`)

Formalizes the hierarchical scalarization model, unit-step and general order-preservation
criteria, contiguity and gap-in-resource sharpness results, non-universality of `M = 10 * n`,
contract-scale dependence, and large-multiplier secondary-cost compression from Appendix D and
Section 6.2 of Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon, *Anytime
Solver Evaluation with a Normalized Signed Primal Integral and Explicit Reference Policies -
Extended Version* (`arXiv:2608.18288v3`, `main.tex`).

## Main declarations

* Scalarization objective, natural-number resource bridge, and strict positivity (`§6.2`,
  `\label{eq:lexico-objective}`):
  `Papers.arxiv_2608_18288.lexicoScalarObj`,
  `Papers.arxiv_2608_18288.lexicoScalarObj_pos_of_pos`,
  `Papers.arxiv_2608_18288.lexicoScalarObj_pos_of_one_le`,
  `Papers.arxiv_2608_18288.lexicoScalarObj_natCast`.
* Lexicographic strict preference (`Appendix D`):
  `Papers.arxiv_2608_18288.LexicoPrefers`,
  `Papers.arxiv_2608_18288.lexicoPrefers_irrefl`,
  `Papers.arxiv_2608_18288.lexicoPrefers_trans`,
  `Papers.arxiv_2608_18288.lexicoPrefers_asymm`,
  `Papers.arxiv_2608_18288.lexicoPrefers_trichotomy`.
* Pairwise, contiguous-spectrum, and general order preservation (`\label{eq:lexico-condition}`):
  `Papers.arxiv_2608_18288.lexicoScalarObj_lt_iff_of_eq`,
  `Papers.arxiv_2608_18288.lexicoScalarObj_lt_iff_of_add_one`,
  `Papers.arxiv_2608_18288.unitStepCostDiffs`,
  `Papers.arxiv_2608_18288.lexicoScalarObj_lt_of_max_unitStepCostDiffs_lt`,
  `Papers.arxiv_2608_18288.IsContiguousResource`,
  `Papers.arxiv_2608_18288.lexicoPrefers_iff_lexicoScalarObj_lt_of_contiguous`,
  `Papers.arxiv_2608_18288.lexicoPrefers_iff_lexicoScalarObj_lt_of_max_unitStepCostDiffs_lt`,
  `Papers.arxiv_2608_18288.lexicoPrefers_iff_lexicoScalarObj_lt_on_iff`,
  `Papers.arxiv_2608_18288.lexicoPrefers_iff_lexicoScalarObj_lt_of_nonneg_lt`,
  `Papers.arxiv_2608_18288.exists_noncontiguous_unitStep_insufficient`,
  `Papers.arxiv_2608_18288.not_universal_ten_mul_customers`.
* Contract scale dependence and large-multiplier secondary-cost compression (`Appendix D`):
  `Papers.arxiv_2608_18288.squeezedGap_lexicoScalarObj_smul`,
  `Papers.arxiv_2608_18288.squeezedGap_lexicoScalarObj_ne_of_mul_ne`,
  `Papers.arxiv_2608_18288.tendsto_squeezedGap_lexicoScalarObj_zero_of_eq_primary`,
  `Papers.arxiv_2608_18288.abs_squeezedGap_lexicoScalarObj_le_of_eq_primary`,
  `Papers.arxiv_2608_18288.tendsto_signedMaxGap_lexicoScalarObj_zero_of_eq_primary`,
  `Papers.arxiv_2608_18288.tendsto_rawExcessGap_lexicoScalarObj_zero_of_eq_primary`,
  `Papers.arxiv_2608_18288.squeezedGap_secondary_ne_zero`,
  `Papers.arxiv_2608_18288.rawExcessGap_secondary_ne_zero`.

## Source correspondence

* `sections/0-core-content.tex` (Section 6.2 `\label{sec:practice}`,
  lines 370--373): strict positivity of scalarized objectives and separate component reporting.
* `sections/1-appendices.tex` (Appendix D `\label{app:lexico}`,
  lines 235--252): `\label{eq:lexico-objective}`, `\label{eq:lexico-condition}`, contract-scale
  sensitivity, non-universality of `M = 10 * n`, and secondary-cost compression under large `M`.

## Formalization notes

* Appendix D (`sections/1-appendices.tex`, lines 244--248, `\label{eq:lexico-condition}`):
  $M > \max\{C(y) - C(y') : K(y') = K(y) + 1\}$ guarantees $z(y) < z(y')$ for all unit-step pairs
  (`lexicoScalarObj_lt_of_max_unitStepCostDiffs_lt`) and preserves full lexicographic order across
  an evaluated family $S$ when the attained primary counts are contiguous (`IsContiguousResource`,
  `lexicoPrefers_iff_lexicoScalarObj_lt_of_max_unitStepCostDiffs_lt`). On an arbitrary set $S$ with
  gaps in $K(S)$, non-adjacent primary jumps are unconstrained by the unit-step maximum and can
  invert order (`exists_noncontiguous_unitStep_insufficient`), with exact general characterization
  given by `lexicoPrefers_iff_lexicoScalarObj_lt_on_iff`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18288

open Filter
open scoped Topology

/-! ### Section 1: Hierarchical Scalarization Objective and Lexicographic Preference -/

/-- Scalarized hierarchical objective $z(y) = M \cdot K(y) + C(y)$ pricing one unit of the
primary integer resource $K(y)$ by $M$ units of the secondary continuous cost $C(y)$. -/
def lexicoScalarObj {α : Type*} (M : ℝ) (K : α → ℤ) (C : α → ℝ) (y : α) : ℝ :=
  M * (K y : ℝ) + C y

theorem lexicoScalarObj_def {α : Type*} (M : ℝ) (K : α → ℤ) (C : α → ℝ) (y : α) :
    lexicoScalarObj M K C y = M * (K y : ℝ) + C y :=
  rfl

@[simp, grind =]
theorem lexicoScalarObj_apply {α : Type*} (M : ℝ) (K : α → ℤ) (C : α → ℝ) (y : α) :
    lexicoScalarObj M K C y = M * (K y : ℝ) + C y :=
  rfl

/-- When the multiplier `M = 0`, `lexicoScalarObj` reduces to the secondary cost `C y`. -/
theorem lexicoScalarObj_zero_mul {α : Type*} (K : α → ℤ) (C : α → ℝ) (y : α) :
    lexicoScalarObj 0 K C y = C y := by
  simp [lexicoScalarObj_apply]

/-- When the primary count is identically zero, `lexicoScalarObj` reduces to `C y`. -/
theorem lexicoScalarObj_zero_primary {α : Type*} (M : ℝ) (C : α → ℝ) (y : α) :
    lexicoScalarObj M (fun _ ↦ 0) C y = C y := by
  simp [lexicoScalarObj_apply]

/-- Difference of two scalarized objective values. -/
theorem lexicoScalarObj_sub {α : Type*} (M : ℝ) (K : α → ℤ) (C : α → ℝ) (y y' : α) :
    lexicoScalarObj M K C y' - lexicoScalarObj M K C y =
      M * ((K y' : ℝ) - (K y : ℝ)) + (C y' - C y) := by
  simp only [lexicoScalarObj_apply]
  ring

/-- Joint positive scaling of both `M` and `C` by `c` scales `lexicoScalarObj` by `c`. -/
theorem lexicoScalarObj_smul {α : Type*} (c M : ℝ) (K : α → ℤ) (C : α → ℝ) (y : α) :
    lexicoScalarObj (c * M) K (fun x ↦ c * C x) y = c * lexicoScalarObj M K C y := by
  simp only [lexicoScalarObj_apply]
  ring

/-- Natural-number vehicle-count bridge expressing `lexicoScalarObj` for `K : α → ℕ`. -/
theorem lexicoScalarObj_natCast {α : Type*} (M : ℝ) (K : α → ℕ) (C : α → ℝ) (y : α) :
    lexicoScalarObj M (fun x ↦ (K x : ℤ)) C y = M * (K y : ℝ) + C y := by
  simp [lexicoScalarObj_apply]

/-- Strict positivity of `lexicoScalarObj` when `0 < M`, `0 ≤ K y`, and `0 < C y`, enabling
evaluation under `squeezedGap`. -/
theorem lexicoScalarObj_pos_of_pos {α : Type*} {M : ℝ} {K : α → ℤ} {C : α → ℝ} {y : α}
    (hM : 0 < M) (hK : 0 ≤ K y) (hC : 0 < C y) : 0 < lexicoScalarObj M K C y := by
  rw [lexicoScalarObj_def]
  have hKr : (0 : ℝ) ≤ (K y : ℝ) := by exact_mod_cast hK
  have hmul : 0 ≤ M * (K y : ℝ) := mul_nonneg hM.le hKr
  linarith

/-- Strict positivity of `lexicoScalarObj` when `0 < M`, `1 ≤ K y`, and `0 ≤ C y`, enabling
evaluation under `squeezedGap` even for zero secondary cost. -/
theorem lexicoScalarObj_pos_of_one_le {α : Type*} {M : ℝ} {K : α → ℤ} {C : α → ℝ} {y : α}
    (hM : 0 < M) (hK : 1 ≤ K y) (hC : 0 ≤ C y) : 0 < lexicoScalarObj M K C y := by
  rw [lexicoScalarObj_def]
  have hKr : (1 : ℝ) ≤ (K y : ℝ) := by exact_mod_cast hK
  have hmul : 0 < M * (K y : ℝ) := mul_pos hM (by linarith)
  linarith

/-- Natural-number positivity bridge when `0 < M` and `0 < C y`. -/
theorem lexicoScalarObj_natCast_pos_of_pos {α : Type*} {M : ℝ} {K : α → ℕ} {C : α → ℝ} {y : α}
    (hM : 0 < M) (hC : 0 < C y) : 0 < lexicoScalarObj M (fun x ↦ (K x : ℤ)) C y :=
  lexicoScalarObj_pos_of_pos hM (Int.natCast_nonneg (K y)) hC

/-- Natural-number positivity bridge when `0 < M`, `K y ≠ 0`, and `0 ≤ C y`. -/
theorem lexicoScalarObj_natCast_pos_of_ne_zero {α : Type*} {M : ℝ} {K : α → ℕ} {C : α → ℝ}
    {y : α} (hM : 0 < M) (hK : K y ≠ 0) (hC : 0 ≤ C y) :
    0 < lexicoScalarObj M (fun x ↦ (K x : ℤ)) C y := by
  refine lexicoScalarObj_pos_of_one_le hM ?_ hC
  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hK)

/-- Boundedness of `squeezedGap` on scalarized objectives when `0 < M`, `0 ≤ K`, and `0 < C`. -/
theorem squeezedGap_lexicoScalarObj_mem_Ioo_of_pos {α : Type*} {M : ℝ} {K : α → ℤ} {C : α → ℝ}
    {y yRef : α} (hM : 0 < M) (hKy : 0 ≤ K y) (hCy : 0 < C y)
    (hKref : 0 ≤ K yRef) (hCref : 0 < C yRef) :
    squeezedGap (lexicoScalarObj M K C y) (lexicoScalarObj M K C yRef) ∈ Set.Ioo (-1) 1 :=
  squeezedGap_mem_Ioo (lexicoScalarObj_pos_of_pos hM hKy hCy)
    (lexicoScalarObj_pos_of_pos hM hKref hCref)

/-- Boundedness of `squeezedGap` on scalarized objectives when `0 < M`, `1 ≤ K`, and `0 ≤ C`. -/
theorem squeezedGap_lexicoScalarObj_mem_Ioo_of_one_le {α : Type*} {M : ℝ} {K : α → ℤ} {C : α → ℝ}
    {y yRef : α} (hM : 0 < M) (hKy : 1 ≤ K y) (hCy : 0 ≤ C y)
    (hKref : 1 ≤ K yRef) (hCref : 0 ≤ C yRef) :
    squeezedGap (lexicoScalarObj M K C y) (lexicoScalarObj M K C yRef) ∈ Set.Ioo (-1) 1 :=
  squeezedGap_mem_Ioo (lexicoScalarObj_pos_of_one_le hM hKy hCy)
    (lexicoScalarObj_pos_of_one_le hM hKref hCref)

/-- Strict lexicographic preference for solution `y` over `y'`: first by strictly smaller
primary integer resource `K y < K y'`, breaking ties by strictly smaller secondary continuous
cost `C y < C y'`. -/
def LexicoPrefers {α : Type*} (K : α → ℤ) (C : α → ℝ) (y y' : α) : Prop :=
  Prod.Lex (· < ·) (· < ·) (K y, C y) (K y', C y')

theorem lexicoPrefers_def {α : Type*} (K : α → ℤ) (C : α → ℝ) (y y' : α) :
    LexicoPrefers K C y y' = Prod.Lex (· < ·) (· < ·) (K y, C y) (K y', C y') :=
  rfl

@[simp, grind =]
theorem lexicoPrefers_iff {α : Type*} (K : α → ℤ) (C : α → ℝ) (y y' : α) :
    LexicoPrefers K C y y' ↔ K y < K y' ∨ (K y = K y' ∧ C y < C y') := by
  rw [lexicoPrefers_def, Prod.lex_def]

theorem lexicoPrefers_natCast_iff {α : Type*} (K : α → ℕ) (C : α → ℝ) (y y' : α) :
    LexicoPrefers (fun x ↦ (K x : ℤ)) C y y' ↔ K y < K y' ∨ (K y = K y' ∧ C y < C y') := by
  simp [lexicoPrefers_iff]

/-- Strict lexicographic preference is irreflexive. -/
theorem lexicoPrefers_irrefl {α : Type*} (K : α → ℤ) (C : α → ℝ) (y : α) :
    ¬ LexicoPrefers K C y y := by
  simp [lexicoPrefers_iff]

/-- Strict lexicographic preference is transitive. -/
theorem lexicoPrefers_trans {α : Type*} (K : α → ℤ) (C : α → ℝ) {x y z : α}
    (hxy : LexicoPrefers K C x y) (hyz : LexicoPrefers K C y z) :
    LexicoPrefers K C x z := by
  rw [lexicoPrefers_iff] at hxy hyz ⊢
  rcases hxy with hKxy | ⟨hKxy, hCxy⟩
  · rcases hyz with hKyz | ⟨hKyz, _⟩
    · exact Or.inl (lt_trans hKxy hKyz)
    · exact Or.inl (hKyz ▸ hKxy)
  · rcases hyz with hKyz | ⟨hKyz, hCyz⟩
    · exact Or.inl (hKxy ▸ hKyz)
    · exact Or.inr ⟨hKxy.trans hKyz, lt_trans hCxy hCyz⟩

/-- Strict lexicographic preference is asymmetric. -/
theorem lexicoPrefers_asymm {α : Type*} (K : α → ℤ) (C : α → ℝ) {y y' : α}
    (h : LexicoPrefers K C y y') : ¬ LexicoPrefers K C y' y :=
  fun h' ↦ lexicoPrefers_irrefl K C y (lexicoPrefers_trans K C h h')

/-- Trichotomy of strict lexicographic preference up to equality of objective pairs
`(K y, C y) = (K y', C y')`. -/
theorem lexicoPrefers_trichotomy {α : Type*} (K : α → ℤ) (C : α → ℝ) (y y' : α) :
    LexicoPrefers K C y y' ∨ (K y, C y) = (K y', C y') ∨ LexicoPrefers K C y' y := by
  rw [lexicoPrefers_iff, lexicoPrefers_iff]
  rcases lt_trichotomy (K y) (K y') with hKlt | hKeq | hKgt
  · exact Or.inl (Or.inl hKlt)
  · rcases lt_trichotomy (C y) (C y') with hClt | hCeq | hCgt
    · exact Or.inl (Or.inr ⟨hKeq, hClt⟩)
    · exact Or.inr (Or.inl (Prod.ext hKeq hCeq))
    · exact Or.inr (Or.inr (Or.inr ⟨hKeq.symm, hCgt⟩))
  · exact Or.inr (Or.inr (Or.inl hKgt))

/-! ### Section 2: Pairwise and Instance-Family Order Preservation -/

/-- When two solutions share the same primary count `K y = K y'`, `lexicoScalarObj` compares
strictly according to secondary cost `C y < C y'`. -/
theorem lexicoScalarObj_lt_iff_of_eq {α : Type*} {M : ℝ} {K : α → ℤ} {C : α → ℝ} {y y' : α}
    (hK : K y = K y') :
    lexicoScalarObj M K C y < lexicoScalarObj M K C y' ↔ C y < C y' := by
  simp [lexicoScalarObj_apply, hK]

/-- Unit-step primary increment characterization: when `K y' = K y + 1`, the scalarized objective
preserves the lexicographic preference for `y` over `y'` precisely when `C y - C y' < M`. -/
theorem lexicoScalarObj_lt_iff_of_add_one {α : Type*} {M : ℝ} {K : α → ℤ} {C : α → ℝ} {y y' : α}
    (hK : K y' = K y + 1) :
    lexicoScalarObj M K C y < lexicoScalarObj M K C y' ↔ C y - C y' < M := by
  simp only [lexicoScalarObj_apply, hK, Int.cast_add, Int.cast_one]
  constructor <;> intro h <;> linarith

/-- Natural-number unit-step primary increment characterization. -/
theorem lexicoScalarObj_natCast_lt_iff_of_add_one {α : Type*} {M : ℝ} {K : α → ℕ} {C : α → ℝ}
    {y y' : α} (hK : K y' = K y + 1) :
    lexicoScalarObj M (fun x ↦ (K x : ℤ)) C y < lexicoScalarObj M (fun x ↦ (K x : ℤ)) C y' ↔
      C y - C y' < M := by
  apply lexicoScalarObj_lt_iff_of_add_one
  exact_mod_cast hK

/-- Finite set of unit-step secondary cost differences
`{C y - C y' | y, y' ∈ S, K y' = K y + 1}`. -/
noncomputable def unitStepCostDiffs {α : Type*} (S : Finset α) (K : α → ℤ) (C : α → ℝ) :
    Finset ℝ := by
  classical
  exact ((S ×ˢ S).filter (fun p ↦ K p.2 = K p.1 + 1)).image (fun p ↦ C p.1 - C p.2)

@[simp, grind =]
theorem mem_unitStepCostDiffs_iff {α : Type*} {S : Finset α} {K : α → ℤ} {C : α → ℝ} {d : ℝ} :
    d ∈ unitStepCostDiffs S K C ↔ ∃ y ∈ S, ∃ y' ∈ S, K y' = K y + 1 ∧ C y - C y' = d := by
  classical
  simp only [unitStepCostDiffs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨y, y', ⟨⟨hy, hy'⟩, hK⟩, hd⟩
    exact ⟨y, hy, y', hy', hK, hd⟩
  · rintro ⟨y, hy, y', hy', hK, hd⟩
    exact ⟨y, y', ⟨⟨hy, hy'⟩, hK⟩, hd⟩

/-- Nonemptiness characterization of `unitStepCostDiffs`. -/
theorem unitStepCostDiffs_nonempty_iff {α : Type*} {S : Finset α} {K : α → ℤ} {C : α → ℝ} :
    (unitStepCostDiffs S K C).Nonempty ↔ ∃ y ∈ S, ∃ y' ∈ S, K y' = K y + 1 := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨y, hy, y', hy', hK, _⟩ := mem_unitStepCostDiffs_iff.mp hd
    exact ⟨y, hy, y', hy', hK⟩
  · rintro ⟨y, hy, y', hy', hK⟩
    exact ⟨C y - C y', mem_unitStepCostDiffs_iff.mpr ⟨y, hy, y', hy', hK, rfl⟩⟩

/-- Strict dominance of `M` over the maximum unit-step cost difference characterizes unit-step
domination across `S`. -/
theorem max_unitStepCostDiffs_lt_iff {α : Type*} {S : Finset α} {M : ℝ} {K : α → ℤ} {C : α → ℝ}
    (h : (unitStepCostDiffs S K C).Nonempty) :
    (unitStepCostDiffs S K C).max' h < M ↔
      ∀ y ∈ S, ∀ y' ∈ S, K y' = K y + 1 → C y - C y' < M := by
  rw [Finset.max'_lt_iff]
  constructor
  · intro hmax y hy y' hy' hK
    exact hmax (C y - C y') (mem_unitStepCostDiffs_iff.mpr ⟨y, hy, y', hy', hK, rfl⟩)
  · intro hstep d hd
    obtain ⟨y, hy, y', hy', hK, rfl⟩ := mem_unitStepCostDiffs_iff.mp hd
    exact hstep y hy y' hy' hK

/-- If `M` strictly exceeds `max (unitStepCostDiffs S K C)`, then every unit-step pair `y, y' ∈ S`
with `K y' = K y + 1` satisfies `lexicoScalarObj M K C y < lexicoScalarObj M K C y'`. -/
theorem lexicoScalarObj_lt_of_max_unitStepCostDiffs_lt {α : Type*} {S : Finset α} {M : ℝ}
    {K : α → ℤ} {C : α → ℝ} (h : (unitStepCostDiffs S K C).Nonempty)
    (hM : (unitStepCostDiffs S K C).max' h < M) {y y' : α} (hy : y ∈ S) (hy' : y' ∈ S)
    (hK : K y' = K y + 1) :
    lexicoScalarObj M K C y < lexicoScalarObj M K C y' :=
  (lexicoScalarObj_lt_iff_of_add_one hK).mpr ((max_unitStepCostDiffs_lt_iff h).mp hM y hy y' hy' hK)

/-- Contiguous primary-count spectrum on a set `S`: any integer resource value strictly between
`K y` and `K y'` for `y, y' ∈ S` is attained by some solution `y'' ∈ S`. -/
def IsContiguousResource {α : Type*} (S : Set α) (K : α → ℤ) : Prop :=
  ∀ y ∈ S, ∀ y' ∈ S, ∀ k : ℤ, K y < k → k < K y' → ∃ y'' ∈ S, K y'' = k

theorem isContiguousResource_def {α : Type*} (S : Set α) (K : α → ℤ) :
    IsContiguousResource S K ↔
      ∀ y ∈ S, ∀ y' ∈ S, ∀ k : ℤ, K y < k → k < K y' → ∃ y'' ∈ S, K y'' = k :=
  Iff.rfl

@[simp, grind =]
theorem isContiguousResource_iff {α : Type*} (S : Set α) (K : α → ℤ) :
    IsContiguousResource S K ↔
      ∀ y ∈ S, ∀ y' ∈ S, ∀ k : ℤ, K y < k → k < K y' → ∃ y'' ∈ S, K y'' = k :=
  Iff.rfl

/-- Natural-number bridge for `IsContiguousResource`. -/
theorem isContiguousResource_natCast_iff {α : Type*} (S : Set α) (K : α → ℕ) :
    IsContiguousResource S (fun x ↦ (K x : ℤ)) ↔
      ∀ y ∈ S, ∀ y' ∈ S, ∀ k : ℕ, K y < k → k < K y' → ∃ y'' ∈ S, K y'' = k := by
  rw [isContiguousResource_iff]
  constructor
  · intro h y hy y' hy' k hk₁ hk₂
    obtain ⟨y'', hy'', hKy''⟩ := h y hy y' hy' (k : ℤ) (by exact_mod_cast hk₁)
      (by exact_mod_cast hk₂)
    exact ⟨y'', hy'', by exact_mod_cast hKy''⟩
  · intro h y hy y' hy' k hk₁ hk₂
    have hk_pos : 0 ≤ k := le_trans (Int.natCast_nonneg (K y)) hk₁.le
    obtain ⟨y'', hy'', hKy''⟩ := h y hy y' hy' k.toNat (by omega) (by omega)
    exact ⟨y'', hy'', by omega⟩

private lemma lexicoPrefers_iff_lexicoScalarObj_lt_of_fwd {α : Type*} {S : Set α} {M : ℝ}
    {K : α → ℤ} {C : α → ℝ}
    (hfwd : ∀ y ∈ S, ∀ y' ∈ S, K y < K y' →
      lexicoScalarObj M K C y < lexicoScalarObj M K C y') :
    ∀ y ∈ S, ∀ y' ∈ S,
      LexicoPrefers K C y y' ↔ lexicoScalarObj M K C y < lexicoScalarObj M K C y' := by
  intro y hy y' hy'
  rw [lexicoPrefers_iff]
  rcases lt_trichotomy (K y) (K y') with hKlt | hKeq | hKgt
  · exact ⟨fun _ ↦ hfwd y hy y' hy' hKlt, fun _ ↦ Or.inl hKlt⟩
  · rw [lexicoScalarObj_lt_iff_of_eq hKeq]
    constructor
    · rintro (habs | ⟨_, hC⟩)
      · exact absurd habs (lt_irrefl _ ∘ (hKeq ▸ ·))
      · exact hC
    · exact fun hC ↦ Or.inr ⟨hKeq, hC⟩
  · have hrev := hfwd y' hy' y hy hKgt
    constructor
    · rintro (habs | ⟨habs, _⟩)
      · exact absurd hKgt (asymm habs)
      · exact absurd hKgt (habs ▸ lt_irrefl _)
    · intro habs
      exact absurd habs (asymm hrev)

private lemma lexicoScalarObj_lt_of_contiguous_aux {α : Type*} {S : Set α} {M : ℝ} {K : α → ℤ}
    {C : α → ℝ} (hcontig : IsContiguousResource S K)
    (hstep : ∀ y ∈ S, ∀ y' ∈ S, K y' = K y + 1 → C y - C y' < M) :
    ∀ n : ℕ, 1 ≤ n → ∀ y ∈ S, ∀ y' ∈ S, K y' = K y + (n : ℤ) →
      lexicoScalarObj M K C y < lexicoScalarObj M K C y' := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro _ y hy y' hy' hK
    cases k with
    | zero =>
      exact (lexicoScalarObj_lt_iff_of_add_one (by simpa using hK)).mpr
        (hstep y hy y' hy' (by simpa using hK))
    | succ m =>
      have hlt₁ : K y < K y + 1 := by omega
      have hlt₂ : K y + 1 < K y' := by omega
      obtain ⟨y'', hy'', hKy''⟩ := hcontig y hy y' hy' (K y + 1) hlt₁ hlt₂
      have h1 : lexicoScalarObj M K C y < lexicoScalarObj M K C y'' :=
        (lexicoScalarObj_lt_iff_of_add_one hKy'').mpr (hstep y hy y'' hy'' hKy'')
      have h2 : lexicoScalarObj M K C y'' < lexicoScalarObj M K C y' :=
        ih (Nat.succ_pos m) y'' hy'' y' hy' (by omega)
      exact lt_trans h1 h2

/-- Under contiguous primary resource counts `IsContiguousResource S K`, the unit-step condition
`∀ y ∈ S, ∀ y' ∈ S, K y' = K y + 1 → C y - C y' < M` suffices (by telescoping induction on
`(K y' - K y).toNat`) for full lexicographic order equivalence across `S`. -/
theorem lexicoPrefers_iff_lexicoScalarObj_lt_of_contiguous {α : Type*} {S : Set α} {M : ℝ}
    {K : α → ℤ} {C : α → ℝ} (hcontig : IsContiguousResource S K)
    (hstep : ∀ y ∈ S, ∀ y' ∈ S, K y' = K y + 1 → C y - C y' < M) :
    ∀ y ∈ S, ∀ y' ∈ S,
      LexicoPrefers K C y y' ↔ lexicoScalarObj M K C y < lexicoScalarObj M K C y' := by
  refine lexicoPrefers_iff_lexicoScalarObj_lt_of_fwd ?_
  intro y hy y' hy' hK
  have hpos : 1 ≤ (K y' - K y).toNat := by omega
  have hdiff : K y' = K y + ((K y' - K y).toNat : ℤ) := by omega
  exact lexicoScalarObj_lt_of_contiguous_aux hcontig hstep (K y' - K y).toNat hpos y hy y' hy'
    hdiff

/-- For a finite family `S : Finset α` with contiguous primary counts
`IsContiguousResource (S : Set α) K`, strict dominance `(unitStepCostDiffs S K C).max' h < M`
implies full lexicographic order equivalence on `S`. -/
theorem lexicoPrefers_iff_lexicoScalarObj_lt_of_max_unitStepCostDiffs_lt {α : Type*}
    {S : Finset α} {M : ℝ} {K : α → ℤ} {C : α → ℝ}
    (hcontig : IsContiguousResource (S : Set α) K)
    (h : (unitStepCostDiffs S K C).Nonempty)
    (hM : (unitStepCostDiffs S K C).max' h < M) :
    ∀ y ∈ S, ∀ y' ∈ S,
      LexicoPrefers K C y y' ↔ lexicoScalarObj M K C y < lexicoScalarObj M K C y' :=
  lexicoPrefers_iff_lexicoScalarObj_lt_of_contiguous hcontig
    ((max_unitStepCostDiffs_lt_iff h).mp hM)

/-- Exact necessary-and-sufficient characterization of lexicographic order preservation on an
arbitrary (possibly non-contiguous) set `S`: `lexicoScalarObj M K C` preserves `LexicoPrefers` on
`S` iff `M` exceeds every normalized cost difference `(C y - C y') / (K y' - K y)` with
`K y < K y'`. -/
theorem lexicoPrefers_iff_lexicoScalarObj_lt_on_iff {α : Type*} {S : Set α} {M : ℝ}
    {K : α → ℤ} {C : α → ℝ} :
    (∀ y ∈ S, ∀ y' ∈ S,
        LexicoPrefers K C y y' ↔ lexicoScalarObj M K C y < lexicoScalarObj M K C y') ↔
      (∀ y ∈ S, ∀ y' ∈ S, K y < K y' → (C y - C y') / ((K y' - K y : ℤ) : ℝ) < M) := by
  have hpair : ∀ y y' : α, K y < K y' →
      (lexicoScalarObj M K C y < lexicoScalarObj M K C y' ↔
        (C y - C y') / ((K y' - K y : ℤ) : ℝ) < M) := by
    intro y y' hK
    have hden : (0 : ℝ) < ((K y' - K y : ℤ) : ℝ) := by
      have : (0 : ℤ) < K y' - K y := sub_pos.mpr hK
      exact_mod_cast this
    rw [div_lt_iff₀ hden, lexicoScalarObj_apply, lexicoScalarObj_apply, Int.cast_sub]
    constructor <;> intro h <;> linarith
  constructor
  · intro hiff y hy y' hy' hK
    exact (hpair y y' hK).mp ((hiff y hy y' hy').mp ((lexicoPrefers_iff K C y y').mpr (Or.inl hK)))
  · intro hbound
    exact lexicoPrefers_iff_lexicoScalarObj_lt_of_fwd
      (fun y hy y' hy' hK ↦ (hpair y y' hK).mpr (hbound y hy y' hy' hK))

/-- Sufficient uniform cost-spread criterion on an arbitrary set `S`: when `0 < M` and
`C y - C y' < M` whenever `K y < K y'`, `lexicoScalarObj M K C` preserves lexicographic
preference on `S`. -/
theorem lexicoPrefers_iff_lexicoScalarObj_lt_of_spread_lt {α : Type*} {S : Set α} {M : ℝ}
    {K : α → ℤ} {C : α → ℝ} (hM : 0 < M)
    (hC : ∀ y ∈ S, ∀ y' ∈ S, K y < K y' → C y - C y' < M) :
    ∀ y ∈ S, ∀ y' ∈ S,
      LexicoPrefers K C y y' ↔ lexicoScalarObj M K C y < lexicoScalarObj M K C y' := by
  rw [lexicoPrefers_iff_lexicoScalarObj_lt_on_iff]
  intro y hy y' hy' hK
  have hge1 : (1 : ℝ) ≤ ((K y' - K y : ℤ) : ℝ) := by
    have : (1 : ℤ) ≤ K y' - K y := by omega
    exact_mod_cast this
  have hden : (0 : ℝ) < ((K y' - K y : ℤ) : ℝ) := by linarith
  rw [div_lt_iff₀ hden]
  calc C y - C y' < M := hC y hy y' hy' hK
    _ = M * 1 := (mul_one M).symm
    _ ≤ M * ((K y' - K y : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hge1 hM.le

/-- Practical bounded-cost corollary on an arbitrary set `S`: if `0 ≤ C y < M` for all `y ∈ S`,
then `lexicoScalarObj M K C` preserves `LexicoPrefers` on `S`. -/
theorem lexicoPrefers_iff_lexicoScalarObj_lt_of_nonneg_lt {α : Type*} {S : Set α} {M : ℝ}
    {K : α → ℤ} {C : α → ℝ} (hC : ∀ y ∈ S, 0 ≤ C y ∧ C y < M) :
    ∀ y ∈ S, ∀ y' ∈ S,
      LexicoPrefers K C y y' ↔ lexicoScalarObj M K C y < lexicoScalarObj M K C y' := by
  rw [lexicoPrefers_iff_lexicoScalarObj_lt_on_iff]
  intro y hy y' hy' hK
  have hM : 0 < M := lt_of_le_of_lt (hC y hy).1 (hC y hy).2
  have hge1 : (1 : ℝ) ≤ ((K y' - K y : ℤ) : ℝ) := by
    have : (1 : ℤ) ≤ K y' - K y := by omega
    exact_mod_cast this
  have hden : (0 : ℝ) < ((K y' - K y : ℤ) : ℝ) := by linarith
  rw [div_lt_iff₀ hden]
  calc C y - C y' ≤ C y := sub_le_self _ (hC y' hy').1
    _ < M := (hC y hy).2
    _ = M * 1 := (mul_one M).symm
    _ ≤ M * ((K y' - K y : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hge1 hM.le

/-- Practical uniform upper-bound corollary on an arbitrary set `S`: if `0 ≤ C y ≤ B` for all
`y ∈ S` with `B < M`, then `lexicoScalarObj M K C` preserves `LexicoPrefers` on `S`. -/
theorem lexicoPrefers_iff_lexicoScalarObj_lt_of_nonneg_le {α : Type*} {S : Set α} {B M : ℝ}
    {K : α → ℤ} {C : α → ℝ} (hC : ∀ y ∈ S, 0 ≤ C y ∧ C y ≤ B) (hBM : B < M) :
    ∀ y ∈ S, ∀ y' ∈ S,
      LexicoPrefers K C y y' ↔ lexicoScalarObj M K C y < lexicoScalarObj M K C y' :=
  lexicoPrefers_iff_lexicoScalarObj_lt_of_nonneg_lt
    (fun y hy ↦ ⟨(hC y hy).1, lt_of_le_of_lt (hC y hy).2 hBM⟩)

/-- Gap-in-resource sharpness witness: without `IsContiguousResource`, the unit-step condition
`(unitStepCostDiffs S K C).max' h < M` alone does not guarantee lexicographic order preservation
across non-adjacent primary counts (`K = (1, 3, 4)`, `C = (100, 10, 9)`, `M = 2`). -/
theorem exists_noncontiguous_unitStep_insufficient :
    ∃ (S : Finset (Fin 3)) (K : Fin 3 → ℤ) (C : Fin 3 → ℝ) (M : ℝ),
      0 < M ∧
      (∀ y ∈ S, 1 ≤ K y ∧ 0 < C y) ∧
      0 ∈ S ∧ 1 ∈ S ∧
      ∃ (h : (unitStepCostDiffs S K C).Nonempty),
        (unitStepCostDiffs S K C).max' h < M ∧
        LexicoPrefers K C 0 1 ∧
        lexicoScalarObj M K C 1 < lexicoScalarObj M K C 0 := by
  let S : Finset (Fin 3) := Finset.univ
  let K : Fin 3 → ℤ := ![1, 3, 4]
  let C : Fin 3 → ℝ := ![100, 10, 9]
  let M : ℝ := 2
  have hne : (unitStepCostDiffs S K C).Nonempty := by
    rw [unitStepCostDiffs_nonempty_iff]
    exact ⟨1, Finset.mem_univ 1, 2, Finset.mem_univ 2, by decide⟩
  have hmax : (unitStepCostDiffs S K C).max' hne < M := by
    rw [max_unitStepCostDiffs_lt_iff]
    intro y _ y' _ hK
    fin_cases y <;> fin_cases y' <;> simp_all [K, C, M]
    norm_num
  refine ⟨S, K, C, M, by norm_num [M], ?_, Finset.mem_univ 0, Finset.mem_univ 1, hne, hmax, ?_, ?_⟩
  · intro y _
    fin_cases y <;> constructor <;> norm_num [K, C]
  · rw [lexicoPrefers_iff]
    left
    norm_num [K]
  · simp only [lexicoScalarObj_apply, K, C, M]
    norm_num

/-- Non-universality of `M = 10 * n`: for every customer count `n : ℕ`, there exist positive
vehicle counts and travel costs with `K true = K false + 1` where `M = 10 * n` reverses the
lexicographic preference. -/
theorem not_universal_ten_mul_customers (n : ℕ) :
    ∃ (K : Bool → ℤ) (C : Bool → ℝ),
      (∀ b, 1 ≤ K b ∧ 0 < C b) ∧
      K true = K false + 1 ∧
      LexicoPrefers K C false true ∧
      lexicoScalarObj (10 * (n : ℝ)) K C true < lexicoScalarObj (10 * (n : ℝ)) K C false := by
  let K : Bool → ℤ := fun b ↦ if b then 2 else 1
  let C : Bool → ℝ := fun b ↦ if b then 1 else 10 * (n : ℝ) + 2
  refine ⟨K, C, ?_, rfl, ?_, ?_⟩
  · intro b
    cases b <;> refine ⟨by dsimp [K]; norm_num, by dsimp [C]; positivity⟩
  · rw [lexicoPrefers_iff]
    left
    norm_num [K]
  · simp only [lexicoScalarObj_apply, K, C]
    norm_num
    linarith

/-! ### Section 3: Contract Scale Dependence and Secondary-Cost Compression -/

/-- Joint multiplicative rescaling `(c * M, fun x ↦ c * C x)` for `0 < c` leaves `squeezedGap`
invariant, matching the scale invariance of the evaluation contract. -/
theorem squeezedGap_lexicoScalarObj_smul {α : Type*} {c M : ℝ} (hc : 0 < c)
    (K : α → ℤ) (C : α → ℝ) (y yRef : α) :
    squeezedGap (lexicoScalarObj (c * M) K (fun x ↦ c * C x) y)
        (lexicoScalarObj (c * M) K (fun x ↦ c * C x) yRef) =
      squeezedGap (lexicoScalarObj M K C y) (lexicoScalarObj M K C yRef) := by
  rw [lexicoScalarObj_smul, lexicoScalarObj_smul, squeezedGap_mul_left hc]

/-- Varying the multiplier `M₁ ≠ M₂` alone changes `squeezedGap` on positive scalarized
objectives whenever `(K y : ℝ) * C yRef ≠ (K yRef : ℝ) * C y`, showing why `M` belongs to the
evaluation contract rather than a solver-specific internal penalty. -/
theorem squeezedGap_lexicoScalarObj_ne_of_mul_ne {α : Type*} {M₁ M₂ : ℝ} {K : α → ℤ} {C : α → ℝ}
    {y yRef : α} (hM : M₁ ≠ M₂)
    (hpos₁ : 0 < lexicoScalarObj M₁ K C y + lexicoScalarObj M₁ K C yRef)
    (hpos₂ : 0 < lexicoScalarObj M₂ K C y + lexicoScalarObj M₂ K C yRef)
    (hcross : (K y : ℝ) * C yRef ≠ (K yRef : ℝ) * C y) :
    squeezedGap (lexicoScalarObj M₁ K C y) (lexicoScalarObj M₁ K C yRef) ≠
      squeezedGap (lexicoScalarObj M₂ K C y) (lexicoScalarObj M₂ K C yRef) := by
  intro heq
  rw [squeezedGap_def, squeezedGap_def, div_eq_div_iff hpos₁.ne' hpos₂.ne'] at heq
  simp only [lexicoScalarObj_apply] at heq
  have hfac : 2 * (M₁ - M₂) * ((K y : ℝ) * C yRef - (K yRef : ℝ) * C y) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h2M | hKC
  · rcases mul_eq_zero.mp h2M with h2 | hsub
    · norm_num at h2
    · exact hM (sub_eq_zero.mp hsub)
  · exact hcross (sub_eq_zero.mp hKC)

/-- Large-multiplier secondary-cost compression for `squeezedGap`: for any two solutions with the
same strictly positive primary count `0 < K y` and `K y = K yRef`, the squeezed gap of
`lexicoScalarObj M K C` converges to `0` as `M → ∞`. -/
theorem tendsto_squeezedGap_lexicoScalarObj_zero_of_eq_primary {α : Type*} {K : α → ℤ}
    {C : α → ℝ} {y yRef : α} (hKpos : 0 < K y) (hKeq : K y = K yRef) :
    Filter.Tendsto
      (fun M : ℝ ↦ squeezedGap (lexicoScalarObj M K C y) (lexicoScalarObj M K C yRef))
      Filter.atTop (nhds 0) := by
  have hkpos : (0 : ℝ) < (K y : ℝ) := Int.cast_pos.mpr hKpos
  have h2kpos : 0 < 2 * (K y : ℝ) := by linarith
  have hden : Filter.Tendsto (fun M : ℝ ↦ 2 * (K y : ℝ) * M + (C y + C yRef))
      Filter.atTop Filter.atTop :=
    (tendsto_id.const_mul_atTop h2kpos).atTop_add tendsto_const_nhds
  have hlim : Filter.Tendsto
      (fun M : ℝ ↦ (C y - C yRef) / (2 * (K y : ℝ) * M + (C y + C yRef)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hlim.congr fun M ↦ ?_
  rw [squeezedGap_def, lexicoScalarObj_apply, lexicoScalarObj_apply, ← hKeq]
  congr 1 <;> ring

/-- Quantitative $O(1/M)$ bound on secondary-cost compression when `0 < K y`, `K y = K yRef`,
`0 ≤ C y`, `0 ≤ C yRef`, and `0 < M`. -/
theorem abs_squeezedGap_lexicoScalarObj_le_of_eq_primary {α : Type*} {M : ℝ} {K : α → ℤ}
    {C : α → ℝ} {y yRef : α} (hM : 0 < M) (hKpos : 0 < K y) (hKeq : K y = K yRef)
    (hCy : 0 ≤ C y) (hCref : 0 ≤ C yRef) :
    |squeezedGap (lexicoScalarObj M K C y) (lexicoScalarObj M K C yRef)| ≤
      |C y - C yRef| / (2 * M * (K y : ℝ)) := by
  have hkpos : (0 : ℝ) < (K y : ℝ) := Int.cast_pos.mpr hKpos
  have hden_pos : 0 < 2 * M * (K y : ℝ) := by positivity
  have hsum_ge : 2 * M * (K y : ℝ) ≤ 2 * M * (K y : ℝ) + (C y + C yRef) := by linarith
  have hsum_pos : 0 < 2 * M * (K y : ℝ) + (C y + C yRef) := by linarith
  have heq : squeezedGap (lexicoScalarObj M K C y) (lexicoScalarObj M K C yRef) =
      (C y - C yRef) / (2 * M * (K y : ℝ) + (C y + C yRef)) := by
    rw [squeezedGap_def, lexicoScalarObj_apply, lexicoScalarObj_apply, ← hKeq]
    congr 1 <;> ring
  rw [heq, abs_div, abs_of_pos hsum_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hsum_ge

/-- Large-multiplier secondary-cost compression also holds for `signedMaxGap` whenever `0 < K y`
and `K y = K yRef`. -/
theorem tendsto_signedMaxGap_lexicoScalarObj_zero_of_eq_primary {α : Type*} {K : α → ℤ}
    {C : α → ℝ} {y yRef : α} (hKpos : 0 < K y) (hKeq : K y = K yRef) :
    Filter.Tendsto
      (fun M : ℝ ↦ signedMaxGap (lexicoScalarObj M K C y) (lexicoScalarObj M K C yRef))
      Filter.atTop (nhds 0) := by
  have hkpos : (0 : ℝ) < (K y : ℝ) := Int.cast_pos.mpr hKpos
  have hden : Filter.Tendsto (fun M : ℝ ↦ (K y : ℝ) * M + max (C y) (C yRef))
      Filter.atTop Filter.atTop :=
    (tendsto_id.const_mul_atTop hkpos).atTop_add tendsto_const_nhds
  have hlim : Filter.Tendsto
      (fun M : ℝ ↦ (C y - C yRef) / ((K y : ℝ) * M + max (C y) (C yRef)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hlim.congr fun M ↦ ?_
  rw [signedMaxGap_def, lexicoScalarObj_apply, lexicoScalarObj_apply, ← hKeq]
  have hmax : max (M * (K y : ℝ) + C y) (M * (K y : ℝ) + C yRef) =
      (K y : ℝ) * M + max (C y) (C yRef) := by
    rw [max_add_add_left, mul_comm M (K y : ℝ)]
  rw [hmax]
  congr 1
  ring

/-- Large-multiplier secondary-cost compression also holds for `rawExcessGap` whenever `0 < K y`
and `K y = K yRef`. -/
theorem tendsto_rawExcessGap_lexicoScalarObj_zero_of_eq_primary {α : Type*} {K : α → ℤ}
    {C : α → ℝ} {y yRef : α} (hKpos : 0 < K y) (hKeq : K y = K yRef) :
    Filter.Tendsto
      (fun M : ℝ ↦ rawExcessGap (lexicoScalarObj M K C y) (lexicoScalarObj M K C yRef))
      Filter.atTop (nhds 0) := by
  have hkpos : (0 : ℝ) < (K y : ℝ) := Int.cast_pos.mpr hKpos
  have hden : Filter.Tendsto (fun M : ℝ ↦ (K y : ℝ) * M + C yRef) Filter.atTop Filter.atTop :=
    (tendsto_id.const_mul_atTop hkpos).atTop_add tendsto_const_nhds
  have hlim : Filter.Tendsto (fun M : ℝ ↦ (C y - C yRef) / ((K y : ℝ) * M + C yRef))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hlim.congr fun M ↦ ?_
  rw [rawExcessGap_def, lexicoScalarObj_apply, lexicoScalarObj_apply, ← hKeq]
  congr 1 <;> ring

/-- Separate reporting of the secondary cost preserves nonzero `squeezedGap` independently of `M`
whenever `0 < C y`, `0 < C yRef`, and `C y ≠ C yRef`. -/
theorem squeezedGap_secondary_ne_zero {α : Type*} {C : α → ℝ} {y yRef : α}
    (hy : 0 < C y) (hyRef : 0 < C yRef) (hne : C y ≠ C yRef) :
    squeezedGap (C y) (C yRef) ≠ 0 :=
  (squeezedGap_eq_zero_iff hy hyRef).not.mpr hne

/-- Separate reporting of the secondary cost preserves nonzero `rawExcessGap` independently of `M`
whenever `0 < C yRef` and `C y ≠ C yRef`. -/
theorem rawExcessGap_secondary_ne_zero {α : Type*} {C : α → ℝ} {y yRef : α}
    (hyRef : 0 < C yRef) (hne : C y ≠ C yRef) :
    rawExcessGap (C y) (C yRef) ≠ 0 := by
  rw [rawExcessGap_def]
  exact div_ne_zero (sub_ne_zero.mpr hne) hyRef.ne'

end Papers.arxiv_2608_18288

end
