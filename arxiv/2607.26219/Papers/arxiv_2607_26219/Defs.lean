module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "Retrospective Orthogonal Design: Response-Surface Reconstruction
   from Observational Data", arXiv:2607.26219 (v1), https://arxiv.org/abs/2607.26219v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul

/-!
# Retrospective Orthogonal Design: Shared Core Definitions and API

Core mathematical types, definitions, predicates, and basic evaluation/unfolding API shared across
the Retrospective Orthogonal Design (ROD) formalization of Lawrence V. Fulton, Christopher P.
Fulton, Arvind Sharma, and Aleksandar Tomić, *Retrospective Orthogonal Design: Response-Surface
Reconstruction from Observational Data* (`arXiv:2607.26219v1`).

## Main declarations

* `Papers.arxiv_2607_26219.defaultProbScale`, `Papers.arxiv_2607_26219.probScaleMap`,
  `Papers.arxiv_2607_26219.probScaleInv`: Step 2 probability-scale transformation
  $z_j = 2 a r_j - a$ and its inverse on $(-a, a)$.
* `Papers.arxiv_2607_26219.retainedContrastCount`: Step 3 retained contrast count
  $p_L = \sum_{j=1}^r \binom{k}{j}(L - 1)^j$.
* `Papers.arxiv_2607_26219.reconWeight`, `Papers.arxiv_2607_26219.weightedCellMean`,
  `Papers.arxiv_2607_26219.completeLattice`: Steps 4–6 cell weight equalization, weighted cell
  means, and occupied-preserving lattice completion.
* `Papers.arxiv_2607_26219.NonZeroLevel`, `Papers.arxiv_2607_26219.OrthonormalContrastBasis1D`,
  `Papers.arxiv_2607_26219.IsLinearTrendFirst`, `Papers.arxiv_2607_26219.LatticeCell`,
  `Papers.arxiv_2607_26219.NonInterceptContrast`, `Papers.arxiv_2607_26219.activeFactors`,
  `Papers.arxiv_2607_26219.interactionOrder`: 1D contrast bases, linear-trend-first condition,
  lattice cells, and contrast multi-indices.
* `Papers.arxiv_2607_26219.rodContrastMatrix`, `Papers.arxiv_2607_26219.rodWeightMatrix`,
  `Papers.arxiv_2607_26219.rodGramScalar`, `Papers.arxiv_2607_26219.retainedBlockMatrix`,
  `Papers.arxiv_2607_26219.IsAdmissibleOrthogonalLattice`: tensor-product contrast design,
  reference weight matrix, Gram scalar, and lattice orthogonality admissibility.
* `Papers.arxiv_2607_26219.MincerEffectFamily`,
  `Papers.arxiv_2607_26219.classifyMincerContrast`,
  `Papers.arxiv_2607_26219.mincerEffectFamilyBlocks`: Section 5 five-family Mincer contrast
  partition.

## Source correspondence

* `arXiv:2607.26219v1`, Section 2, Section 3, and
  Section 5 (`\label{sec-mincer}`, Table 7 `\label{tbl-mincer-decomp-side-by-side}`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2607_26219

/-! ### Step 2: Probability-Scale Mapping -/

/-- Default probability-scale half-width $a = 3$ mapping $(0, 1)$ into $(-3, 3)$. -/
noncomputable def defaultProbScale : ℝ := 3

theorem defaultProbScale_def : defaultProbScale = 3 := by rfl

@[simp]
theorem defaultProbScale_pos : 0 < defaultProbScale := by
  rw [defaultProbScale_def]
  norm_num

/-- Probability-scale transformation $z_j = 2 a r_j - a$ mapping a mid-rank empirical probability
$r_j \in (0, 1)$ into $(-a, a)$. -/
noncomputable def probScaleMap (a r : ℝ) : ℝ := 2 * a * r - a

theorem probScaleMap_def (a r : ℝ) : probScaleMap a r = 2 * a * r - a := by rfl

/-- Inverse probability-scale transformation $r_j = (z_j + a) / (2 a)$ recovering the probability
coordinate from $z_j \in (-a, a)$. -/
noncomputable def probScaleInv (a z : ℝ) : ℝ := (z + a) / (2 * a)

theorem probScaleInv_def (a z : ℝ) : probScaleInv a z = (z + a) / (2 * a) := by rfl

@[simp, grind =]
theorem probScaleMap_zero (a : ℝ) : probScaleMap a 0 = -a := by
  simp [probScaleMap_def]

@[simp, grind =]
theorem probScaleMap_one (a : ℝ) : probScaleMap a 1 = a := by
  rw [probScaleMap_def]
  ring

theorem probScaleMap_half (a : ℝ) : probScaleMap a (1 / 2) = 0 := by
  rw [probScaleMap_def]
  ring

@[simp, grind =]
theorem probScaleInv_zero {a : ℝ} (ha : a ≠ 0) : probScaleInv a 0 = 1 / 2 := by
  rw [probScaleInv_def, zero_add]
  field_simp [ha]

@[simp, grind =]
theorem probScaleInv_probScaleMap {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    probScaleInv a (probScaleMap a r) = r := by
  rw [probScaleInv_def, probScaleMap_def]
  field_simp [ha]
  ring

@[simp, grind =]
theorem probScaleMap_probScaleInv {a : ℝ} (ha : a ≠ 0) (z : ℝ) :
    probScaleMap a (probScaleInv a z) = z := by
  rw [probScaleMap_def, probScaleInv_def]
  field_simp [ha]
  ring

/-- For $a > 0$, the probability-scale transformation $r \mapsto 2 a r - a$ is strictly
increasing. -/
theorem probScaleMap_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (probScaleMap a) := by
  intro r₁ r₂ hr
  rw [probScaleMap_def, probScaleMap_def]
  nlinarith

/-- For $a > 0$, the probability-scale transformation maps $(0, 1)$ into $(-a, a)$. -/
theorem probScaleMap_mem_Ioo {a r : ℝ} (ha : 0 < a) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    probScaleMap a r ∈ Set.Ioo (-a) a := by
  rcases hr with ⟨hr0, hr1⟩
  rw [Set.mem_Ioo, probScaleMap_def]
  constructor <;> nlinarith

/-- For $a > 0$, the inverse probability-scale transformation maps $(-a, a)$ into $(0, 1)$. -/
theorem probScaleInv_mem_Ioo {a z : ℝ} (ha : 0 < a) (hz : z ∈ Set.Ioo (-a) a) :
    probScaleInv a z ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases hz with ⟨hz0, hz1⟩
  rw [Set.mem_Ioo, probScaleInv_def]
  have h2a : 0 < 2 * a := by linarith
  constructor
  · exact div_pos (by linarith) h2a
  · rw [div_lt_one h2a]
    linarith

/-! ### Step 3: Retained Contrast Dimension -/

/-- Number of nonintercept contrast columns $p_L = \sum_{j=1}^r \binom{k}{j}(L - 1)^j$ retained
through interaction order $r$ on a $k$-predictor lattice of resolution $L$. -/
def retainedContrastCount (k L r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 r, Nat.choose k j * (L - 1) ^ j

theorem retainedContrastCount_def (k L r : ℕ) :
    retainedContrastCount k L r =
      ∑ j ∈ Finset.Icc 1 r, Nat.choose k j * (L - 1) ^ j := by rfl

@[simp, grind =]
theorem retainedContrastCount_zero (k L : ℕ) : retainedContrastCount k L 0 = 0 := by
  simp [retainedContrastCount_def]

/-- Increasing the retained interaction order $r$ monotonically increases the retained contrast
count $p_L$. -/
theorem retainedContrastCount_mono (k L : ℕ) : Monotone (retainedContrastCount k L) := by
  intro r₁ r₂ hr
  rw [retainedContrastCount_def, retainedContrastCount_def]
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hr)

/-- At interaction order $r = 1$ (main effects only), the retained contrast dimension is
$k(L - 1)$. -/
theorem retainedContrastCount_one (k L : ℕ) :
    retainedContrastCount k L 1 = k * (L - 1) := by
  simp [retainedContrastCount_def]

/-- At interaction order $r = 2$ (main effects and two-way interactions), the retained contrast
dimension is $k(L - 1) + \binom{k}{2}(L - 1)^2$. -/
theorem retainedContrastCount_two (k L : ℕ) :
    retainedContrastCount k L 2 = k * (L - 1) + Nat.choose k 2 * (L - 1) ^ 2 := by
  rw [retainedContrastCount_def]
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp

/-- Retaining all interaction orders through $r = k$ yields the full nonintercept contrast
dimension $p_L = \sum_{j=1}^k \binom{k}{j}(L - 1)^j = L^k - 1$ for any resolution $L \ge 1$. -/
theorem retainedContrastCount_full (k L : ℕ) (hL : 1 ≤ L) :
    retainedContrastCount k L k = L ^ k - 1 := by
  have hbinom : L ^ k = ∑ j ∈ Finset.range (k + 1), Nat.choose k j * (L - 1) ^ j := by
    have h1 : (L - 1 + 1) ^ k =
        ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * 1 ^ (k - j) * k.choose j :=
      add_pow (L - 1) 1 k
    rw [Nat.sub_add_cancel hL] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
  rw [hrange, Finset.sum_insert h0, Nat.choose_zero_right, pow_zero, mul_one,
    ← retainedContrastCount_def] at hbinom
  omega

/-! ### Steps 4–6: Normalization Weights, Cell Means, and Lattice Completion -/

/-- Reconstruction weight $w_i = n^* s_i / \sum_{h \in c} s_h$ assigned to observation $i$ in cell
$c$ under base weights $s$ and target total cell weight $n^* = n / L^k$. -/
noncomputable def reconWeight {I : Type*} (nStar : ℝ) (cellObs : Finset I) (s : I → ℝ)
    (i : I) : ℝ :=
  nStar * s i / (∑ h ∈ cellObs, s h)

theorem reconWeight_def {I : Type*} (nStar : ℝ) (cellObs : Finset I) (s : I → ℝ) (i : I) :
    reconWeight nStar cellObs s i = nStar * s i / (∑ h ∈ cellObs, s h) := by rfl

@[simp, grind =]
theorem reconWeight_const_one {I : Type*} (nStar : ℝ) (cellObs : Finset I) (i : I) :
    reconWeight nStar cellObs (fun _ ↦ (1 : ℝ)) i = nStar / (cellObs.card : ℝ) := by
  simp [reconWeight_def]

/-- Within any occupied cell whose base weights have nonzero sum, the reconstruction weights sum
to the target cell weight $n^*$. -/
theorem sum_reconWeight {I : Type*} (nStar : ℝ) (cellObs : Finset I) (s : I → ℝ)
    (hs : ∑ h ∈ cellObs, s h ≠ 0) :
    ∑ i ∈ cellObs, reconWeight nStar cellObs s i = nStar := by
  have hfactor :
      ∑ i ∈ cellObs, reconWeight nStar cellObs s i =
        (nStar * ∑ i ∈ cellObs, s i) / (∑ h ∈ cellObs, s h) := by
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [reconWeight_def, div_eq_mul_inv]
  rw [hfactor]
  exact mul_div_cancel_right₀ nStar hs

/-- Weighted observed cell mean $\bar{y}_c = (\sum_{i \in c} s_i y_i) / (\sum_{i \in c} s_i)$. -/
noncomputable def weightedCellMean {I : Type*} (cellObs : Finset I) (s y : I → ℝ) : ℝ :=
  (∑ i ∈ cellObs, s i * y i) / (∑ i ∈ cellObs, s i)

theorem weightedCellMean_def {I : Type*} (cellObs : Finset I) (s y : I → ℝ) :
    weightedCellMean cellObs s y = (∑ i ∈ cellObs, s i * y i) / (∑ i ∈ cellObs, s i) := by rfl

/-- The reconstruction-weighted response sum within a cell equals $n^*$ times the cell's weighted
observed mean. -/
theorem sum_reconWeight_mul_eq_nStar_mul_weightedCellMean {I : Type*} (nStar : ℝ)
    (cellObs : Finset I) (s y : I → ℝ) :
    ∑ i ∈ cellObs, reconWeight nStar cellObs s i * y i =
      nStar * weightedCellMean cellObs s y := by
  rw [weightedCellMean_def, mul_div_assoc', div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reconWeight_def, div_eq_mul_inv]
  ring

/-- Completed lattice cell-mean vector $\widetilde{y}_g$: occupied cells $g \in \mathcal{S}$ retain
their observed weighted cell mean $y_g$, while empty cells $g \notin \mathcal{S}$ receive the value
assigned by the completion rule $\mathcal{C}$. -/
def completeLattice {G : Type*} [DecidableEq G] (occupied : Finset G) (yObs rule : G → ℝ)
    (g : G) : ℝ :=
  if g ∈ occupied then yObs g else rule g

theorem completeLattice_def {G : Type*} [DecidableEq G] (occupied : Finset G)
    (yObs rule : G → ℝ) (g : G) :
    completeLattice occupied yObs rule g = if g ∈ occupied then yObs g else rule g := by rfl

@[simp, grind =]
theorem completeLattice_of_mem {G : Type*} [DecidableEq G] (occupied : Finset G)
    (yObs rule : G → ℝ) {g : G} (hg : g ∈ occupied) :
    completeLattice occupied yObs rule g = yObs g := by
  simp [completeLattice_def, hg]

@[simp, grind =]
theorem completeLattice_of_notMem {G : Type*} [DecidableEq G] (occupied : Finset G)
    (yObs rule : G → ℝ) {g : G} (hg : g ∉ occupied) :
    completeLattice occupied yObs rule g = rule g := by
  simp [completeLattice_def, hg]

/-! ### 1D Orthonormal Contrast Bases and Lattice Indices -/

/-- Index type for the $L - 1$ nonconstant one-dimensional contrast levels $\{1, \ldots, L - 1\}$
in `Fin L`. -/
abbrev NonZeroLevel (L : ℕ) : Type := {a : Fin L // a.val ≠ 0}

theorem card_nonZeroLevel (L : ℕ) : Fintype.card (NonZeroLevel L) = L - 1 := by
  cases L with
  | zero =>
    simp [NonZeroLevel]
  | succ n =>
    have heq : Fintype.card (NonZeroLevel (n + 1)) =
        Fintype.card {a : Fin (n + 1) // a ≠ 0} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
      exact not_congr ⟨fun h ↦ Fin.ext h, fun h ↦ by rw [h]; rfl⟩
    rw [heq, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- A system of $L - 1$ nonconstant one-dimensional contrasts on `Fin L` that are mean-zero
(orthogonal to $\mathbf{1}_L$) and mutually orthonormal. -/
structure OrthonormalContrastBasis1D (L : ℕ) where
  /-- Evaluation of the $a$-th nonconstant 1D contrast at grid level
  $x \in \{0, \ldots, L - 1\}$. -/
  contrast : NonZeroLevel L → Fin L → ℝ
  /-- Each nonconstant 1D contrast sums to zero across the $L$ grid levels. -/
  sum_eq_zero : ∀ a : NonZeroLevel L, ∑ x : Fin L, contrast a x = 0
  /-- The $L - 1$ nonconstant 1D contrasts are mutually orthonormal. -/
  orthonormal :
    ∀ a b : NonZeroLevel L, ∑ x : Fin L, contrast a x * contrast b x = if a = b then 1 else 0

/-- Condition that a 1D orthonormal contrast basis `B` places the linear trend contrast
proportional to $x - (L - 1)/2$ at index $1$ (`2 ≤ L`). -/
def IsLinearTrendFirst {L : ℕ} (hL : 2 ≤ L) (B : OrthonormalContrastBasis1D L) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : Fin L,
    B.contrast ⟨⟨1, by omega⟩, by simp⟩ x = c * ((x : ℝ) - ((L : ℝ) - 1) / 2)

theorem isLinearTrendFirst_def {L : ℕ} (hL : 2 ≤ L) (B : OrthonormalContrastBasis1D L) :
    IsLinearTrendFirst hL B =
      ∃ c : ℝ, 0 < c ∧ ∀ x : Fin L,
        B.contrast ⟨⟨1, by omega⟩, by simp⟩ x = c * ((x : ℝ) - ((L : ℝ) - 1) / 2) := by rfl

@[simp, grind =]
theorem isLinearTrendFirst_iff {L : ℕ} (hL : 2 ≤ L) (B : OrthonormalContrastBasis1D L) :
    IsLinearTrendFirst hL B ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : Fin L,
        B.contrast ⟨⟨1, by omega⟩, by simp⟩ x = c * ((x : ℝ) - ((L : ℝ) - 1) / 2) := by
  exact Iff.rfl

/-- Full 1D tensor factor indexed by $a \in \mathrm{Fin}\; L$: constant $1$ at $a = 0$ and the
orthonormal contrast $u_a$ for $a \ne 0$. -/
def OrthonormalContrastBasis1D.factor1D {L : ℕ} (B : OrthonormalContrastBasis1D L)
    (a x : Fin L) : ℝ :=
  if h : a.val = 0 then 1 else B.contrast ⟨a, h⟩ x

theorem OrthonormalContrastBasis1D.factor1D_def {L : ℕ} (B : OrthonormalContrastBasis1D L)
    (a x : Fin L) :
    B.factor1D a x = if h : a.val = 0 then 1 else B.contrast ⟨a, h⟩ x := by rfl

@[simp, grind =]
theorem OrthonormalContrastBasis1D.factor1D_of_val_eq_zero {L : ℕ}
    (B : OrthonormalContrastBasis1D L) {a : Fin L} (ha : a.val = 0) (x : Fin L) :
    B.factor1D a x = 1 := by
  simp [OrthonormalContrastBasis1D.factor1D_def, ha]

@[simp, grind =]
theorem OrthonormalContrastBasis1D.factor1D_zero {L : ℕ} [NeZero L]
    (B : OrthonormalContrastBasis1D L) (x : Fin L) :
    B.factor1D 0 x = 1 := by
  simp [OrthonormalContrastBasis1D.factor1D_def]

theorem OrthonormalContrastBasis1D.factor1D_of_val_ne_zero {L : ℕ}
    (B : OrthonormalContrastBasis1D L) {a : Fin L} (ha : a.val ≠ 0) (x : Fin L) :
    B.factor1D a x = B.contrast ⟨a, ha⟩ x := by
  simp [OrthonormalContrastBasis1D.factor1D_def, ha]

/-- Sum of a 1D tensor factor across the $L$ levels: $L$ for the constant level $a = 0$, and $0$
for every nonconstant contrast level $a \ne 0$. -/
theorem OrthonormalContrastBasis1D.sum_factor1D {L : ℕ} (B : OrthonormalContrastBasis1D L)
    (a : Fin L) :
    ∑ x : Fin L, B.factor1D a x = if a.val = 0 then (L : ℝ) else 0 := by
  by_cases ha : a.val = 0
  · simp [ha]
  · simp [OrthonormalContrastBasis1D.factor1D_of_val_ne_zero B ha, ha, B.sum_eq_zero]

/-- Inner product of two 1D tensor factors across `Fin L`: distinct levels are orthogonal, the
intercept factor $a = 0$ has squared norm $L$, and each nonconstant contrast factor $a \ne 0$ has
squared norm $1$. -/
theorem OrthonormalContrastBasis1D.sum_factor1D_mul_factor1D {L : ℕ}
    (B : OrthonormalContrastBasis1D L) (a b : Fin L) :
    ∑ x : Fin L, B.factor1D a x * B.factor1D b x =
      if a = b then (if a.val = 0 then (L : ℝ) else 1) else 0 := by
  by_cases ha : a.val = 0
  · by_cases hb : b.val = 0
    · have hab : a = b := Fin.ext (ha.trans hb.symm)
      simp [hb, hab]
    · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp [ha, hab, OrthonormalContrastBasis1D.factor1D_of_val_ne_zero B hb, B.sum_eq_zero]
  · by_cases hb : b.val = 0
    · have hab : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      simp [hb, hab, OrthonormalContrastBasis1D.factor1D_of_val_ne_zero B ha, B.sum_eq_zero]
    · simp only [OrthonormalContrastBasis1D.factor1D_of_val_ne_zero B ha,
        OrthonormalContrastBasis1D.factor1D_of_val_ne_zero B hb, B.orthonormal, ha, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        simp
      · have hsub : (⟨a, ha⟩ : NonZeroLevel L) ≠ ⟨b, hb⟩ := fun h ↦ hab (Subtype.mk.inj h)
        simp [hab, hsub]

/-- A cell in the $k$-predictor reference lattice of resolution $L$, indexed by `Fin k → Fin L`
(cardinality $L^k$). -/
abbrev LatticeCell (k L : ℕ) : Type := Fin k → Fin L

theorem card_latticeCell (k L : ℕ) : Fintype.card (LatticeCell k L) = L ^ k := by
  simp [LatticeCell]

/-- A nonintercept tensor-product contrast multi-index $\mathbf{m} \in \{0, \ldots, L - 1\}^k$
with at least one nonzero coordinate (cardinality $L^k - 1$ for $L \ge 1$). -/
abbrev NonInterceptContrast (k L : ℕ) : Type :=
  {m : Fin k → Fin L // ∃ j : Fin k, (m j).val ≠ 0}

/-- When $L \ge 1$, the number of nonintercept tensor-product contrasts is $L^k - 1$. -/
theorem card_nonInterceptContrast (k L : ℕ) [NeZero L] :
    Fintype.card (NonInterceptContrast k L) = L ^ k - 1 := by
  have heq : Fintype.card (NonInterceptContrast k L) =
      Fintype.card {m : Fin k → Fin L // m ≠ fun _ ↦ 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun m ↦ ?_)
    rw [Function.ne_iff]
    exact exists_congr fun j ↦ not_congr ⟨fun h ↦ Fin.ext h, fun h ↦ by rw [h, Fin.val_zero]⟩
  rw [heq, Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_unique]

/-- Subset of active factor coordinates $\{j \in \{0, \ldots, k - 1\} : m_j \neq 0\}$ of a
tensor-product contrast multi-index $\mathbf{m}$. -/
def activeFactors {k L : ℕ} (m : Fin k → Fin L) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k ↦ (m j).val ≠ 0)

theorem activeFactors_def {k L : ℕ} (m : Fin k → Fin L) :
    activeFactors m = Finset.univ.filter (fun j : Fin k ↦ (m j).val ≠ 0) := by rfl

@[simp, grind =]
theorem mem_activeFactors {k L : ℕ} (m : Fin k → Fin L) (j : Fin k) :
    j ∈ activeFactors m ↔ (m j).val ≠ 0 := by
  simp [activeFactors_def]

/-- Interaction order $d(\mathbf{m}) = |\{j \in \{0, \ldots, k - 1\} : m_j \ne 0\}|$ of a
tensor-product contrast multi-index $\mathbf{m}$. -/
def interactionOrder {k L : ℕ} (m : Fin k → Fin L) : ℕ :=
  (activeFactors m).card

theorem interactionOrder_def {k L : ℕ} (m : Fin k → Fin L) :
    interactionOrder m = (activeFactors m).card := by rfl

/-- The interaction order of any multi-index is at most $k$. -/
theorem interactionOrder_le (k L : ℕ) (m : Fin k → Fin L) :
    interactionOrder m ≤ k := by
  rw [interactionOrder_def, activeFactors_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Every nonintercept contrast multi-index has interaction order at least $1$. -/
theorem one_le_interactionOrder {k L : ℕ} (m : NonInterceptContrast k L) :
    1 ≤ interactionOrder m.val := by
  rw [interactionOrder_def, Finset.one_le_card]
  rcases m.2 with ⟨j, hj⟩
  exact ⟨j, (mem_activeFactors m.val j).mpr hj⟩

/-- Number of zero (constant-factor) coordinates in a multi-index $\mathbf{m}$ equals
$k - \mathrm{interactionOrder}(\mathbf{m})$. -/
theorem card_zero_coords {k L : ℕ} (m : Fin k → Fin L) :
    (Finset.univ.filter (fun j : Fin k ↦ (m j).val = 0)).card = k - interactionOrder m := by
  have hsum :
      (Finset.univ.filter (fun j : Fin k ↦ (m j).val = 0)).card + interactionOrder m = k := by
    rw [interactionOrder_def, activeFactors_def]
    simpa using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun j : Fin k ↦ (m j).val = 0)
  omega

/-! ### Tensor-Product Contrast Matrix, Balanced Weights, and Admissibility -/

/-- Unscaled tensor-product contrast column
$U_{\mathbf{m}}(\mathbf{g}) = \prod_{j=1}^k u_{m_j}(g_j)$ on the $L^k$ reference lattice. -/
def unscaledContrast {k L : ℕ} (B : OrthonormalContrastBasis1D L) (m : Fin k → Fin L)
    (g : LatticeCell k L) : ℝ :=
  ∏ j : Fin k, B.factor1D (m j) (g j)

theorem unscaledContrast_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (m : Fin k → Fin L)
    (g : LatticeCell k L) :
    unscaledContrast B m g = ∏ j : Fin k, B.factor1D (m j) (g j) := by rfl

/-- Interaction-order scaling factor $L^{(d - 1) / 2} = \sqrt{L^{d - 1}}$ applied to each
interaction-order-$d$ contrast column. -/
noncomputable def interactionScale (L d : ℕ) : ℝ :=
  Real.sqrt ((L : ℝ) ^ (d - 1))

theorem interactionScale_def (L d : ℕ) :
    interactionScale L d = Real.sqrt ((L : ℝ) ^ (d - 1)) := by rfl

@[simp, grind =]
theorem interactionScale_sq (L d : ℕ) :
    interactionScale L d ^ 2 = (L : ℝ) ^ (d - 1) := by
  rw [interactionScale_def, Real.sq_sqrt (by positivity)]

/-- For $L > 0$ and $d \ge 1$, the interaction-order scaling factor $\sqrt{L^{d - 1}}$ agrees
with the real power $L^{(d - 1) / 2}$. -/
theorem interactionScale_eq_rpow {L d : ℕ} (hL : 0 < L) (hd : 1 ≤ d) :
    interactionScale L d = (L : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
  rw [interactionScale_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0,
    Nat.cast_sub hd]
  ring_nf

/-- For any $1 \le d \le k$, multiplying the squared interaction scale $L^{d - 1}$ by the unscaled
squared norm $L^{k - d}$ yields the common column squared norm $L^{k - 1}$. -/
theorem interactionScale_sq_mul_unscaled_norm {k L d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) :
    interactionScale L d ^ 2 * (L : ℝ) ^ (k - d) = (L : ℝ) ^ (k - 1) := by
  rw [interactionScale_sq, ← pow_add]
  congr 1
  omega

/-- Full nonintercept tensor-product ROD contrast matrix
$\mathbf{X} \in \mathbb{R}^{L^k \times (L^k - 1)}$, whose column indexed by $\mathbf{m}$ is the
order-$d(\mathbf{m})$ tensor-product contrast scaled by $L^{(d(\mathbf{m}) - 1) / 2}$. -/
noncomputable def rodContrastMatrix {k L : ℕ} (B : OrthonormalContrastBasis1D L) :
    Matrix (LatticeCell k L) (NonInterceptContrast k L) ℝ :=
  Matrix.of fun g m ↦
    interactionScale L (interactionOrder m.val) * unscaledContrast B m.val g

@[simp, grind =]
theorem rodContrastMatrix_apply {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (g : LatticeCell k L) (m : NonInterceptContrast k L) :
    rodContrastMatrix B g m =
      interactionScale L (interactionOrder m.val) * unscaledContrast B m.val g := by rfl

/-- Balanced reference-lattice weight matrix $\mathbf{W} = \mathrm{diag}(n^*, \ldots, n^*)$ on
the $L^k$ reference lattice with common per-cell total weight $n^*$. -/
def rodWeightMatrix (k L : ℕ) (nStar : ℝ) :
    Matrix (LatticeCell k L) (LatticeCell k L) ℝ :=
  Matrix.diagonal fun _ ↦ nStar

theorem rodWeightMatrix_def (k L : ℕ) (nStar : ℝ) :
    rodWeightMatrix k L nStar = Matrix.diagonal fun _ ↦ nStar := by rfl

/-- On a full balanced $L^k$ lattice with common cell weight $n^*$, the weight matrix satisfies
$\mathbf{W} = n^* \mathbf{I}_{L^k}$. -/
theorem rodWeightMatrix_eq_smul_one (k L : ℕ) (nStar : ℝ) :
    rodWeightMatrix k L nStar =
      nStar • (1 : Matrix (LatticeCell k L) (LatticeCell k L) ℝ) := by
  ext g₁ g₂
  by_cases h : g₁ = g₂ <;> simp [rodWeightMatrix_def, h]

/-- Common weighted Gram scalar $c = n^* L^{k - 1}$ of the ROD reference lattice. -/
def rodGramScalar (k L : ℕ) (nStar : ℝ) : ℝ :=
  nStar * (L : ℝ) ^ (k - 1)

theorem rodGramScalar_def (k L : ℕ) (nStar : ℝ) :
    rodGramScalar k L nStar = nStar * (L : ℝ) ^ (k - 1) := by rfl

theorem rodGramScalar_pos {k L : ℕ} {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar) :
    0 < rodGramScalar k L nStar := by
  rw [rodGramScalar_def]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  positivity

theorem rodGramScalar_ne_zero {k L : ℕ} {nStar : ℝ} (hL : 1 ≤ L) (hn : nStar ≠ 0) :
    rodGramScalar k L nStar ≠ 0 := by
  rw [rodGramScalar_def]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  exact mul_ne_zero hn (pow_ne_zero _ (ne_of_gt hLpos))

/-- Retained contrast block submatrix $\mathbf{X}_J \in \mathbb{R}^{L^k \times |J|}$ formed by
restricting the full ROD contrast matrix $\mathbf{X}$ to a subset of nonintercept contrast indices
$J$. -/
noncomputable def retainedBlockMatrix {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (J : Finset (NonInterceptContrast k L)) :
    Matrix (LatticeCell k L) J ℝ :=
  Matrix.of fun g m ↦ rodContrastMatrix B g m.val

@[simp, grind =]
theorem retainedBlockMatrix_apply {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (J : Finset (NonInterceptContrast k L)) (g : LatticeCell k L) (m : J) :
    retainedBlockMatrix B J g m = rodContrastMatrix B g m.val := by rfl

/-- A completed ROD contrast lattice `(X, W, c)` is admissible and orthogonal when the scale
factor $c$ is nonzero and the weighted Gram matrix satisfies
$\mathbf{X}^\top \mathbf{W} \mathbf{X} = c \mathbf{I}$. -/
def IsAdmissibleOrthogonalLattice {G J : Type*} [Fintype G] [DecidableEq J]
    (X : Matrix G J ℝ) (W : Matrix G G ℝ) (c : ℝ) : Prop :=
  c ≠ 0 ∧ X.transpose * W * X = c • (1 : Matrix J J ℝ)

theorem isAdmissibleOrthogonalLattice_def {G J : Type*} [Fintype G] [DecidableEq J]
    (X : Matrix G J ℝ) (W : Matrix G G ℝ) (c : ℝ) :
    IsAdmissibleOrthogonalLattice X W c =
      (c ≠ 0 ∧ X.transpose * W * X = c • (1 : Matrix J J ℝ)) := by rfl

@[simp, grind =]
theorem isAdmissibleOrthogonalLattice_iff {G J : Type*} [Fintype G] [DecidableEq J]
    (X : Matrix G J ℝ) (W : Matrix G G ℝ) (c : ℝ) :
    IsAdmissibleOrthogonalLattice X W c ↔
      c ≠ 0 ∧ X.transpose * W * X = c • (1 : Matrix J J ℝ) := by exact Iff.rfl

theorem IsAdmissibleOrthogonalLattice.ne_zero {G J : Type*} [Fintype G] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ}
    (h : IsAdmissibleOrthogonalLattice X W c) : c ≠ 0 :=
  h.1

theorem IsAdmissibleOrthogonalLattice.gram_eq {G J : Type*} [Fintype G] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ}
    (h : IsAdmissibleOrthogonalLattice X W c) :
    X.transpose * W * X = c • (1 : Matrix J J ℝ) :=
  h.2

theorem IsAdmissibleOrthogonalLattice.inv_smul_gram_eq {G J : Type*} [Fintype G] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ}
    (h : IsAdmissibleOrthogonalLattice X W c) :
    c⁻¹ • (X.transpose * W * X) = (1 : Matrix J J ℝ) := by
  rw [h.gram_eq, inv_smul_smul₀ h.ne_zero]

/-- Any retained subblock of columns selected via an injective map `e : J' ↪ J` inherits the
admissible orthogonal Gram identity
$\mathbf{X}_{J'}^\top \mathbf{W} \mathbf{X}_{J'} = c \mathbf{I}$. -/
theorem IsAdmissibleOrthogonalLattice.submatrix {G J J' : Type*} [Fintype G]
    [DecidableEq J] [DecidableEq J']
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ}
    (h : IsAdmissibleOrthogonalLattice X W c) (e : J' ↪ J) :
    IsAdmissibleOrthogonalLattice (X.submatrix id e) W c := by
  refine ⟨h.ne_zero, ?_⟩
  ext j₁ j₂
  have hgram := congr_fun (congr_fun h.gram_eq (e j₁)) (e j₂)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, e.injective.eq_iff] at hgram ⊢
  exact hgram

/-! ### Section 5: Mincer Five-Family Contrast Classification -/

/-- The five effect families in the Mincer empirical decomposition on the two-dimensional
schooling–experience ROD grid ($k = 2$, coordinate $0 = \text{schooling}$, coordinate
$1 = \text{experience}$):
1. `schoolingLinear`: $(m_0 = 1, m_1 = 0)$,
2. `schoolingNonlinear`: $(m_0 \ge 2, m_1 = 0)$,
3. `experienceLinear`: $(m_0 = 0, m_1 = 1)$,
4. `experienceNonlinear`: $(m_0 = 0, m_1 \ge 2)$,
5. `schoolingExperienceInteraction`: $(m_0 \ge 1, m_1 \ge 1)$. -/
inductive MincerEffectFamily : Type
  | schoolingLinear
  | schoolingNonlinear
  | experienceLinear
  | experienceNonlinear
  | schoolingExperienceInteraction
  deriving DecidableEq, Repr

instance instFintypeMincerEffectFamily : Fintype MincerEffectFamily where
  elems := {
    .schoolingLinear,
    .schoolingNonlinear,
    .experienceLinear,
    .experienceNonlinear,
    .schoolingExperienceInteraction
  }
  complete f := by cases f <;> simp

/-- Classification map assigning each nonintercept contrast multi-index
$\mathbf{m} \in \{0, \ldots, L - 1\}^2 \setminus \{(0, 0)\}$ on the two-dimensional Mincer
lattice to its unique effect family. -/
def classifyMincerContrast {L : ℕ} (m : NonInterceptContrast 2 L) : MincerEffectFamily :=
  if (m.val 1).val = 0 then
    if (m.val 0).val = 1 then .schoolingLinear else .schoolingNonlinear
  else if (m.val 0).val = 0 then
    if (m.val 1).val = 1 then .experienceLinear else .experienceNonlinear
  else
    .schoolingExperienceInteraction

theorem classifyMincerContrast_def {L : ℕ} (m : NonInterceptContrast 2 L) :
    classifyMincerContrast m =
      if (m.val 1).val = 0 then
        if (m.val 0).val = 1 then .schoolingLinear else .schoolingNonlinear
      else if (m.val 0).val = 0 then
        if (m.val 1).val = 1 then .experienceLinear else .experienceNonlinear
      else
        .schoolingExperienceInteraction := by rfl

/-- Contrast block $J_f \subseteq S$ belonging to Mincer effect family $f$ within a retained
contrast specification $S$. -/
def mincerEffectFamilyBlocks {L : ℕ} (S : Finset (NonInterceptContrast 2 L))
    (f : MincerEffectFamily) : Finset (NonInterceptContrast 2 L) :=
  S.filter (fun m ↦ classifyMincerContrast m = f)

theorem mincerEffectFamilyBlocks_def {L : ℕ} (S : Finset (NonInterceptContrast 2 L))
    (f : MincerEffectFamily) :
    mincerEffectFamilyBlocks S f = S.filter (fun m ↦ classifyMincerContrast m = f) := by rfl

@[simp, grind =]
theorem mem_mincerEffectFamilyBlocks {L : ℕ} (S : Finset (NonInterceptContrast 2 L))
    (f : MincerEffectFamily) (m : NonInterceptContrast 2 L) :
    m ∈ mincerEffectFamilyBlocks S f ↔ m ∈ S ∧ classifyMincerContrast m = f := by
  simp [mincerEffectFamilyBlocks_def]

end Papers.arxiv_2607_26219
