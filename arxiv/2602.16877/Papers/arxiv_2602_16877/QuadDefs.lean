module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16877.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Configuration Data and Numerical MC-Minimality

This module defines the quadratic column partitions (`QuadColumn`), non-overlapping quadratic
configurations (`QuadConfig`), global quadratic dimension formulas ($\beta$, $l$, $\Delta$),
and Simpson's numerical MC-minimality predicate (`IsNumericallyMCMinimal`) for $G = O(r), Sp(r)$
relative character varieties on $\mathbb{P}^1 \setminus \{t_1, t_2, t_3\}$.

## Main declarations

* `Papers.arxiv_2602_16877.QuadColumn`: a quadratic column partition of rank $r$ split into
  type $e$, type $f$, and paired type $m$ parts.
* `Papers.arxiv_2602_16877.QuadConfig`: non-overlapping quadratic configuration data with sign
  $\varepsilon \in \{1, -1\}$, column widths $q_1 + q_2 + q_3 = r$, box dimension $\beta$,
  linear correction $l$, and dimension $\Delta = \beta - \varepsilon l$.
* `Papers.arxiv_2602_16877.quadTotalBoxDim`, `Papers.arxiv_2602_16877.quadTotalLinCorr`,
  and `Papers.arxiv_2602_16877.quadTotalDim`: global quadratic dimension formulas for any
  triple of quadratic columns of rank $r$.
* `Papers.arxiv_2602_16877.IsNumericallyMCMinimal`: Simpson's five numerical MC-minimality
  inequalities on a triple of normalized quadratic columns of rank $r > 2$.

## Source correspondence

* `sec/2_minchar.tex` (`def_numer_Mcmin_charvar`, `eq_Deltaquadratic`)
* `sec/4_quadbound.tex` (non-overlapping quadratic configurations and column dimensions)
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Quadratic column partitions -/

/-- A quadratic column partition of rank $r$, decomposing the parts into half-unital type $e$,
half-unital type $f$, and paired type $m$ (each element of `mParts` represents a pair of equal
squares of that size). -/
@[ext]
structure QuadColumn (r : ℕ) where
  /-- Half-unital parts of type $e$. -/
  eParts : Multiset ℕ
  /-- Half-unital parts of type $f$. -/
  fParts : Multiset ℕ
  /-- Paired parts of type $m$ (each entry occurs twice in the underlying partition of $r$). -/
  mParts : Multiset ℕ
  /-- All type $e$ parts are positive. -/
  e_pos : ∀ x ∈ eParts, 0 < x
  /-- All type $f$ parts are positive. -/
  f_pos : ∀ x ∈ fParts, 0 < x
  /-- All type $m$ parts are positive. -/
  m_pos : ∀ x ∈ mParts, 0 < x
  /-- The total size equals $r$. -/
  sum_eq : eParts.sum + fParts.sum + 2 * mParts.sum = r

namespace QuadColumn

/-- The underlying `Nat.Partition r` of a `QuadColumn r`, forgetting the type labels. -/
def toPartition {r : ℕ} (col : QuadColumn r) : Nat.Partition r where
  parts := col.eParts + col.fParts + col.mParts + col.mParts
  parts_pos := by
    intro x hx
    simp only [Multiset.mem_add] at hx
    rcases hx with ((he | hf) | hm) | hm
    · exact col.e_pos x he
    · exact col.f_pos x hf
    · exact col.m_pos x hm
    · exact col.m_pos x hm
  parts_sum := by
    simp only [Multiset.sum_add]
    have := col.sum_eq
    omega

@[simp]
theorem toPartition_parts {r : ℕ} (col : QuadColumn r) :
    col.toPartition.parts = col.eParts + col.fParts + col.mParts + col.mParts := (rfl)

/-- Largest type-$e$ part ($e^0$), or `0` if none. -/
def e0 {r : ℕ} (col : QuadColumn r) : ℕ := multisetMaxPart col.eParts

/-- Second-largest type-$e$ part ($e^1$), or `0` if fewer than two. -/
def e1 {r : ℕ} (col : QuadColumn r) : ℕ := multisetSecondPart col.eParts

/-- Largest type-$f$ part ($f^0$), or `0` if none. -/
def f0 {r : ℕ} (col : QuadColumn r) : ℕ := multisetMaxPart col.fParts

/-- Largest type-$m$ part ($m^0$), or `0` if none. -/
def m0 {r : ℕ} (col : QuadColumn r) : ℕ := multisetMaxPart col.mParts

theorem e0_def {r : ℕ} (col : QuadColumn r) : col.e0 = multisetMaxPart col.eParts := (rfl)
theorem e1_def {r : ℕ} (col : QuadColumn r) : col.e1 = multisetSecondPart col.eParts := (rfl)
theorem f0_def {r : ℕ} (col : QuadColumn r) : col.f0 = multisetMaxPart col.fParts := (rfl)
theorem m0_def {r : ℕ} (col : QuadColumn r) : col.m0 = multisetMaxPart col.mParts := (rfl)

/-- Normalization convention: at each puncture, type $e$ carries the larger largest half-unital
part ($f^0 \le e^0$). -/
def IsNormalized {r : ℕ} (col : QuadColumn r) : Prop :=
  col.f0 ≤ col.e0

@[simp]
theorem isNormalized_iff {r : ℕ} (col : QuadColumn r) :
    col.IsNormalized ↔ col.f0 ≤ col.e0 := Iff.rfl

/-- Column box dimension $\beta_i = r q - \sum_j (\lambda_i^j)^2$ valued in `ℤ`. -/
def boxDim {r : ℕ} (col : QuadColumn r) (q : ℕ) : ℤ :=
  (r : ℤ) * (q : ℤ) - (sumSqParts col.toPartition : ℤ)

/-- Definitional expansion of `QuadColumn.boxDim`. -/
theorem boxDim_def {r : ℕ} (col : QuadColumn r) (q : ℕ) :
    col.boxDim q = (r : ℤ) * (q : ℤ) - (sumSqParts col.toPartition : ℤ) := (rfl)

/-- Expanded formula for `sumSqParts col.toPartition`. -/
theorem sumSqParts_toPartition {r : ℕ} (col : QuadColumn r) :
    sumSqParts col.toPartition =
      (col.eParts.map (· ^ 2)).sum + (col.fParts.map (· ^ 2)).sum +
        2 * (col.mParts.map (· ^ 2)).sum := by
  simp only [sumSqParts_def, toPartition_parts, Multiset.map_add, Multiset.sum_add]
  omega

/-- When all parts are at most `q`, `col.boxDim q` matches `columnBoxDim r q col.toPartition`. -/
theorem boxDim_eq_columnBoxDim {r : ℕ} (col : QuadColumn r) {q : ℕ}
    (hq : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.boxDim q = (columnBoxDim r q col.toPartition : ℤ) := by
  rw [boxDim_def, cast_columnBoxDim col.toPartition hq]

/-- Column linear correction $l_i = q - \sum_j (-1)^j e_i^j - \sum_j (-1)^j f_i^j$. -/
def linCorr {r : ℕ} (col : QuadColumn r) (q : ℕ) : ℤ :=
  (q : ℤ) - multisetAltSum col.eParts - multisetAltSum col.fParts

/-- Definitional expansion of `QuadColumn.linCorr`. -/
theorem linCorr_def {r : ℕ} (col : QuadColumn r) (q : ℕ) :
    col.linCorr q = (q : ℤ) - multisetAltSum col.eParts - multisetAltSum col.fParts := (rfl)

/-- Column quadratic dimension $\Delta_i = \beta_i - \varepsilon l_i$. -/
def dim {r : ℕ} (col : QuadColumn r) (ε : ℤˣ) (q : ℕ) : ℤ :=
  col.boxDim q - (ε : ℤ) * col.linCorr q

/-- Definitional expansion of `QuadColumn.dim`. -/
theorem dim_def {r : ℕ} (col : QuadColumn r) (ε : ℤˣ) (q : ℕ) :
    col.dim ε q = col.boxDim q - (ε : ℤ) * col.linCorr q := (rfl)

/-- Swapping type $e$ and type $f$ preserves `toPartition`, `boxDim`, `linCorr`, and `dim`. -/
def swapEF {r : ℕ} (col : QuadColumn r) : QuadColumn r where
  eParts := col.fParts
  fParts := col.eParts
  mParts := col.mParts
  e_pos := col.f_pos
  f_pos := col.e_pos
  m_pos := col.m_pos
  sum_eq := by linarith [col.sum_eq]

@[simp]
theorem swapEF_eParts {r : ℕ} (col : QuadColumn r) : col.swapEF.eParts = col.fParts := (rfl)

@[simp]
theorem swapEF_fParts {r : ℕ} (col : QuadColumn r) : col.swapEF.fParts = col.eParts := (rfl)

@[simp]
theorem swapEF_mParts {r : ℕ} (col : QuadColumn r) : col.swapEF.mParts = col.mParts := (rfl)

@[simp]
theorem swapEF_toPartition {r : ℕ} (col : QuadColumn r) :
    col.swapEF.toPartition = col.toPartition := by
  ext1
  simp only [toPartition_parts, swapEF_eParts, swapEF_fParts, swapEF_mParts]
  rw [add_comm col.fParts col.eParts]

@[simp]
theorem swapEF_boxDim {r : ℕ} (col : QuadColumn r) (q : ℕ) :
    col.swapEF.boxDim q = col.boxDim q := by
  rw [boxDim_def, boxDim_def, swapEF_toPartition]

@[simp]
theorem swapEF_linCorr {r : ℕ} (col : QuadColumn r) (q : ℕ) :
    col.swapEF.linCorr q = col.linCorr q := by
  simp only [linCorr_def, swapEF_eParts, swapEF_fParts]
  ring

@[simp]
theorem swapEF_dim {r : ℕ} (col : QuadColumn r) (ε : ℤˣ) (q : ℕ) :
    col.swapEF.dim ε q = col.dim ε q := by
  rw [dim_def, dim_def, swapEF_boxDim, swapEF_linCorr]

end QuadColumn

/-! ### Non-overlapping quadratic configurations -/

/-- Non-overlapping quadratic configuration data of rank $r$ and sign
$\varepsilon \in \{1, -1\}$. -/
@[ext]
structure QuadConfig (r : ℕ) where
  /-- Sign $\varepsilon = +1$ (orthogonal) or $\varepsilon = -1$ (symplectic). -/
  eps : ℤˣ
  /-- The three column widths $q_1, q_2, q_3$. -/
  q : Fin 3 → ℕ
  /-- Each column width is positive. -/
  q_pos : ∀ i, 0 < q i
  /-- The three column widths sum to $r$. -/
  q_sum : q 0 + q 1 + q 2 = r
  /-- The three quadratic column partitions of $r$. -/
  col : Fin 3 → QuadColumn r
  /-- Every part in column $i$ is at most $q_i$. -/
  part_le : ∀ i, ∀ x ∈ (col i).toPartition.parts, x ≤ q i

namespace QuadConfig

/-- The $i$-th column box dimension $\beta_i$. -/
def colBoxDim {r : ℕ} (c : QuadConfig r) (i : Fin 3) : ℤ :=
  (c.col i).boxDim (c.q i)

/-- The $i$-th column linear correction $l_i$. -/
def colLinCorr {r : ℕ} (c : QuadConfig r) (i : Fin 3) : ℤ :=
  (c.col i).linCorr (c.q i)

/-- The $i$-th column quadratic dimension $\Delta_i = \beta_i - \varepsilon l_i$. -/
def colDim {r : ℕ} (c : QuadConfig r) (i : Fin 3) : ℤ :=
  (c.col i).dim c.eps (c.q i)

/-- Total box dimension $\beta = \beta_1 + \beta_2 + \beta_3$. -/
def boxDim {r : ℕ} (c : QuadConfig r) : ℤ :=
  c.colBoxDim 0 + c.colBoxDim 1 + c.colBoxDim 2

/-- Total linear correction $l = l_1 + l_2 + l_3$. -/
def linCorr {r : ℕ} (c : QuadConfig r) : ℤ :=
  c.colLinCorr 0 + c.colLinCorr 1 + c.colLinCorr 2

/-- Total quadratic configuration dimension $\Delta = \beta - \varepsilon l$. -/
def dim {r : ℕ} (c : QuadConfig r) : ℤ :=
  c.boxDim - (c.eps : ℤ) * c.linCorr

theorem colBoxDim_def {r : ℕ} (c : QuadConfig r) (i : Fin 3) :
    c.colBoxDim i = (c.col i).boxDim (c.q i) := (rfl)

theorem colLinCorr_def {r : ℕ} (c : QuadConfig r) (i : Fin 3) :
    c.colLinCorr i = (c.col i).linCorr (c.q i) := (rfl)

theorem colDim_def {r : ℕ} (c : QuadConfig r) (i : Fin 3) :
    c.colDim i = (c.col i).dim c.eps (c.q i) := (rfl)

theorem boxDim_def {r : ℕ} (c : QuadConfig r) :
    c.boxDim = c.colBoxDim 0 + c.colBoxDim 1 + c.colBoxDim 2 := (rfl)

theorem linCorr_def {r : ℕ} (c : QuadConfig r) :
    c.linCorr = c.colLinCorr 0 + c.colLinCorr 1 + c.colLinCorr 2 := (rfl)

theorem dim_def {r : ℕ} (c : QuadConfig r) :
    c.dim = c.boxDim - (c.eps : ℤ) * c.linCorr := (rfl)

/-- Total dimension is the sum of the three column dimensions:
$\Delta = \Delta_1 + \Delta_2 + \Delta_3$. -/
theorem dim_eq_sum_colDim {r : ℕ} (c : QuadConfig r) :
    c.dim = c.colDim 0 + c.colDim 1 + c.colDim 2 := by
  simp only [dim_def, boxDim_def, linCorr_def, colDim_def, colBoxDim_def, colLinCorr_def,
    QuadColumn.dim_def]
  ring

/-- Global box dimension formula $\beta = r^2 - \sum_{i,j} (\lambda_i^j)^2$. -/
theorem boxDim_eq_sq_sub {r : ℕ} (c : QuadConfig r) :
    c.boxDim = (r : ℤ) ^ 2 -
      ((sumSqParts (c.col 0).toPartition : ℤ) + (sumSqParts (c.col 1).toPartition : ℤ) +
        (sumSqParts (c.col 2).toPartition : ℤ)) := by
  have hq : (c.q 0 : ℤ) + (c.q 1 : ℤ) + (c.q 2 : ℤ) = (r : ℤ) := by
    exact_mod_cast c.q_sum
  simp only [boxDim_def, colBoxDim_def, QuadColumn.boxDim_def]
  nlinarith

/-- Global linear correction formula
$l = r - \sum_{i,j} (-1)^j e_i^j - \sum_{i,j} (-1)^j f_i^j$. -/
theorem linCorr_eq_sub_altSums {r : ℕ} (c : QuadConfig r) :
    c.linCorr = (r : ℤ) -
      (multisetAltSum (c.col 0).eParts + multisetAltSum (c.col 1).eParts +
        multisetAltSum (c.col 2).eParts) -
      (multisetAltSum (c.col 0).fParts + multisetAltSum (c.col 1).fParts +
        multisetAltSum (c.col 2).fParts) := by
  have hq : (c.q 0 : ℤ) + (c.q 1 : ℤ) + (c.q 2 : ℤ) = (r : ℤ) := by
    exact_mod_cast c.q_sum
  simp only [linCorr_def, colLinCorr_def, QuadColumn.linCorr_def]
  linarith

/-- Total box dimension of a quadratic configuration is even. -/
theorem boxDim_emod_two {r : ℕ} (c : QuadConfig r) : c.boxDim % 2 = 0 := by
  rw [boxDim_eq_sq_sub]
  have h0 : (sumSqParts (c.col 0).toPartition : ℤ) % 2 = (r : ℤ) % 2 := by
    exact_mod_cast sumSqParts_mod_two (c.col 0).toPartition
  have h1 : (sumSqParts (c.col 1).toPartition : ℤ) % 2 = (r : ℤ) % 2 := by
    exact_mod_cast sumSqParts_mod_two (c.col 1).toPartition
  have h2 : (sumSqParts (c.col 2).toPartition : ℤ) % 2 = (r : ℤ) % 2 := by
    exact_mod_cast sumSqParts_mod_two (c.col 2).toPartition
  have hr2 : ((r : ℤ) ^ 2) % 2 = (r : ℤ) % 2 := by
    have hnat : r ^ 2 % 2 = r % 2 := by
      rw [sq, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
    exact_mod_cast hnat
  omega

/-- Total linear correction of a quadratic configuration is even. -/
theorem linCorr_emod_two {r : ℕ} (c : QuadConfig r) : c.linCorr % 2 = 0 := by
  rw [linCorr_eq_sub_altSums]
  have hcol (i : Fin 3) :
      (multisetAltSum (c.col i).eParts + multisetAltSum (c.col i).fParts) % 2 = (r : ℤ) % 2 := by
    have he := multisetAltSum_emod_two (c.col i).eParts
    have hf := multisetAltSum_emod_two (c.col i).fParts
    have hs : ((c.col i).eParts.sum : ℤ) + ((c.col i).fParts.sum : ℤ) +
        2 * ((c.col i).mParts.sum : ℤ) = (r : ℤ) := by
      exact_mod_cast (c.col i).sum_eq
    omega
  have h0 := hcol 0
  have h1 := hcol 1
  have h2 := hcol 2
  omega

/-- Total dimension $\Delta$ of any quadratic configuration is always even. -/
theorem dim_emod_two {r : ℕ} (c : QuadConfig r) : c.dim % 2 = 0 := by
  rw [dim_def]
  have hb := c.boxDim_emod_two
  have hl := c.linCorr_emod_two
  rcases Int.units_eq_one_or c.eps with h | h <;> rw [h] <;> simp <;> omega

/-- A quadratic configuration is ordered when $q_1 \ge q_2 \ge q_3$. -/
def IsOrdered {r : ℕ} (c : QuadConfig r) : Prop :=
  c.q 1 ≤ c.q 0 ∧ c.q 2 ≤ c.q 1

@[simp]
theorem isOrdered_iff {r : ℕ} (c : QuadConfig r) :
    c.IsOrdered ↔ c.q 1 ≤ c.q 0 ∧ c.q 2 ≤ c.q 1 := Iff.rfl

/-- Permuting the three columns of a `QuadConfig r`. -/
def permute {r : ℕ} (c : QuadConfig r) (σ : Equiv.Perm (Fin 3)) : QuadConfig r where
  eps := c.eps
  q i := c.q (σ i)
  q_pos i := c.q_pos (σ i)
  q_sum := by
    have hsum : ∑ i : Fin 3, c.q (σ i) = ∑ i : Fin 3, c.q i := Equiv.sum_comp σ c.q
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
    exact hsum.trans c.q_sum
  col i := c.col (σ i)
  part_le i := c.part_le (σ i)

@[simp]
theorem permute_eps {r : ℕ} (c : QuadConfig r) (σ : Equiv.Perm (Fin 3)) :
    (c.permute σ).eps = c.eps := (rfl)

@[simp]
theorem permute_q {r : ℕ} (c : QuadConfig r) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (c.permute σ).q i = c.q (σ i) := (rfl)

@[simp]
theorem permute_col {r : ℕ} (c : QuadConfig r) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (c.permute σ).col i = c.col (σ i) := (rfl)

@[simp]
theorem permute_colDim {r : ℕ} (c : QuadConfig r) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (c.permute σ).colDim i = c.colDim (σ i) := (rfl)

@[simp]
theorem permute_dim {r : ℕ} (c : QuadConfig r) (σ : Equiv.Perm (Fin 3)) :
    (c.permute σ).dim = c.dim := by
  rw [dim_eq_sum_colDim, dim_eq_sum_colDim]
  have hsum : ∑ i : Fin 3, c.colDim (σ i) = ∑ i : Fin 3, c.colDim i :=
    Equiv.sum_comp σ c.colDim
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  simpa only [permute_colDim] using hsum

/-- Every `QuadConfig r` admits a permutation of its three columns making it ordered. -/
theorem exists_perm_isOrdered {r : ℕ} (c : QuadConfig r) :
    ∃ σ : Equiv.Perm (Fin 3), (c.permute σ).IsOrdered := by
  obtain ⟨σ, h1, h2⟩ := GLConfig.exists_perm_antitone_fin3 c.q
  exact ⟨σ, h1, h2⟩

end QuadConfig

/-! ### Global quadratic dimension and numerical MC-minimality -/

/-- Global box dimension $\beta = r^2 - \sum_{i=1}^3 \sum_j (\lambda_i^j)^2$ of a triple of
quadratic columns of rank $r$ (without requiring a non-overlapping choice of column widths). -/
def quadTotalBoxDim {r : ℕ} (cols : Fin 3 → QuadColumn r) : ℤ :=
  (r : ℤ) ^ 2 -
    ((sumSqParts (cols 0).toPartition : ℤ) + (sumSqParts (cols 1).toPartition : ℤ) +
      (sumSqParts (cols 2).toPartition : ℤ))

/-- Definitional expansion of `quadTotalBoxDim`. -/
theorem quadTotalBoxDim_def {r : ℕ} (cols : Fin 3 → QuadColumn r) :
    quadTotalBoxDim cols = (r : ℤ) ^ 2 -
      ((sumSqParts (cols 0).toPartition : ℤ) + (sumSqParts (cols 1).toPartition : ℤ) +
        (sumSqParts (cols 2).toPartition : ℤ)) := (rfl)

/-- Global linear correction $l = r - \sum_{i,j} (-1)^j e_i^j - \sum_{i,j} (-1)^j f_i^j$ of a
triple of quadratic columns of rank $r$. -/
def quadTotalLinCorr {r : ℕ} (cols : Fin 3 → QuadColumn r) : ℤ :=
  (r : ℤ) -
    (multisetAltSum (cols 0).eParts + multisetAltSum (cols 1).eParts +
      multisetAltSum (cols 2).eParts) -
    (multisetAltSum (cols 0).fParts + multisetAltSum (cols 1).fParts +
      multisetAltSum (cols 2).fParts)

/-- Definitional expansion of `quadTotalLinCorr`. -/
theorem quadTotalLinCorr_def {r : ℕ} (cols : Fin 3 → QuadColumn r) :
    quadTotalLinCorr cols = (r : ℤ) -
      (multisetAltSum (cols 0).eParts + multisetAltSum (cols 1).eParts +
        multisetAltSum (cols 2).eParts) -
      (multisetAltSum (cols 0).fParts + multisetAltSum (cols 1).fParts +
        multisetAltSum (cols 2).fParts) := (rfl)

/-- Global quadratic dimension $\Delta = \beta - \varepsilon l$ of a triple of quadratic columns
with sign $\varepsilon \in \{1, -1\}$. -/
def quadTotalDim {r : ℕ} (ε : ℤˣ) (cols : Fin 3 → QuadColumn r) : ℤ :=
  quadTotalBoxDim cols - (ε : ℤ) * quadTotalLinCorr cols

/-- Definitional expansion of `quadTotalDim`. -/
theorem quadTotalDim_def {r : ℕ} (ε : ℤˣ) (cols : Fin 3 → QuadColumn r) :
    quadTotalDim ε cols = quadTotalBoxDim cols - (ε : ℤ) * quadTotalLinCorr cols := (rfl)

/-- For a non-overlapping `QuadConfig r`, `c.dim` agrees with `quadTotalDim c.eps c.col`. -/
theorem QuadConfig.dim_eq_quadTotalDim {r : ℕ} (c : QuadConfig r) :
    c.dim = quadTotalDim c.eps c.col := by
  rw [QuadConfig.dim_def, quadTotalDim_def, c.boxDim_eq_sq_sub, c.linCorr_eq_sub_altSums,
    quadTotalBoxDim_def, quadTotalLinCorr_def]

/-- Simpson's numerical MC-minimality condition for a triple of normalized quadratic columns of
rank $r > 2$: all five inequalities hold under every permutation of the three punctures. -/
def IsNumericallyMCMinimal (r : ℕ) (cols : Fin 3 → QuadColumn r) : Prop :=
  2 < r ∧
  (∀ i, (cols i).IsNormalized) ∧
  ∀ σ : Equiv.Perm (Fin 3),
    (cols (σ 0)).m0 + (cols (σ 1)).m0 + (cols (σ 2)).m0 ≤ r ∧
    (cols (σ 0)).e0 + (cols (σ 1)).e0 + (cols (σ 2)).e0 ≤ r ∧
    (cols (σ 0)).m0 + (cols (σ 1)).m0 + (cols (σ 2)).e0 ≤ r ∧
    2 * (cols (σ 0)).m0 + 2 * (cols (σ 1)).e0 + (cols (σ 2)).e0 + (cols (σ 2)).f0 ≤ 2 * r ∧
    2 * (cols (σ 0)).m0 + 2 * (cols (σ 1)).e0 + (cols (σ 2)).e0 + (cols (σ 2)).e1 ≤ 2 * r

/-- Unfolding lemma for `IsNumericallyMCMinimal`. -/
theorem isNumericallyMCMinimal_iff {r : ℕ} {cols : Fin 3 → QuadColumn r} :
    IsNumericallyMCMinimal r cols ↔
      2 < r ∧ (∀ i, (cols i).IsNormalized) ∧
      ∀ σ : Equiv.Perm (Fin 3),
        (cols (σ 0)).m0 + (cols (σ 1)).m0 + (cols (σ 2)).m0 ≤ r ∧
        (cols (σ 0)).e0 + (cols (σ 1)).e0 + (cols (σ 2)).e0 ≤ r ∧
        (cols (σ 0)).m0 + (cols (σ 1)).m0 + (cols (σ 2)).e0 ≤ r ∧
        2 * (cols (σ 0)).m0 + 2 * (cols (σ 1)).e0 + (cols (σ 2)).e0 + (cols (σ 2)).f0 ≤ 2 * r ∧
        2 * (cols (σ 0)).m0 + 2 * (cols (σ 1)).e0 + (cols (σ 2)).e0 + (cols (σ 2)).e1 ≤ 2 * r :=
  Iff.rfl

end Papers.arxiv_2602_16877
