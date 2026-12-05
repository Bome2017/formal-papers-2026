module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Evan Conway and James Harbour,
"The Area Asymptotics of (sn,n)-Dyck Paths", arXiv:2610.07671 (v1),
https://arxiv.org/abs/2610.07671v1. Original paper copyright (c) 2026 Evan Conway
and James Harbour, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2610_07671.Defs

/-!
# The $(sn, n)$ Last-Touchpoint Decomposition and Recursive Area Formula

This module formalizes the $s$-line last-touchpoint decomposition of $(s(n + 1), n + 1)$-Dyck
paths, the type-counting bijection, the area decomposition along shifted lines, the weighted type
sum convolution identity, and the recursive total area formula in Evan Conway and James Harbour,
*The Area Asymptotics of $(sn, n)$-Dyck Paths* (`arXiv:2610.07671v1`, Section 3).

## Main declarations

- `Papers.arxiv_2610_07671.onShiftedLine`,
  `Papers.arxiv_2610_07671.visitsShiftedLineAt`,
  `Papers.arxiv_2610_07671.lastTouchpointY`,
  `Papers.arxiv_2610_07671.pathType`,
  `Papers.arxiv_2610_07671.pathTypeExt`,
  `Papers.arxiv_2610_07671.pathDistances`: shifted lines $L_i = \{(x, y) : x = s y + i\}$,
  last touchpoint heights $y_l$, path type $\vec{y}$, and distance vector $\vec{d}$.
- `Papers.arxiv_2610_07671.lastTouchpointSubpath`,
  `Papers.arxiv_2610_07671.ofLastTouchpointSubpaths`,
  `Papers.arxiv_2610_07671.lastTouchpointTypeEquiv`,
  `Papers.arxiv_2610_07671.card_fussDyckPath_of_type`,
  `Papers.arxiv_2610_07671.card_fussDyckPath`: bijection between $(s(n + 1), n + 1)$-Dyck paths
  of type $\vec{d}$ and $\prod_{l=0}^s D^s_{d_l}$, Fuss--Catalan type count, and total path
  enumeration $\lvert D^s_n \rvert = F^s_n$.
- `Papers.arxiv_2610_07671.area_eq_lastTouchpoint`: area decomposition
  $\mathrm{area}(P) = \frac{s}{2} + \sum_{l=1}^s l d_l + \sum_{l=0}^s \mathrm{area}(P_l)$.
- `Papers.arxiv_2610_07671.sum_piAntidiag_prod_fussCatalan_mul`: weighted type sum identity
  $\sum_{d_0 + \dots + d_s = n} (\prod_{i \neq l} F^s_{d_i}) c_{d_l} = [C(z) F(z)^s]_n$.
- `Papers.arxiv_2610_07671.fussDyckTotalArea_succ`: recursive formula for $A^s_{n+1}$.

## Source correspondence

- Section 3.1: `Papers.arxiv_2610_07671.onShiftedLine`,
  `Papers.arxiv_2610_07671.lastTouchpointY`, `Papers.arxiv_2610_07671.pathType`,
  `Papers.arxiv_2610_07671.pathDistances`, `Papers.arxiv_2610_07671.lastTouchpointTypeEquiv`,
  `Papers.arxiv_2610_07671.card_fussDyckPath_of_type`,
  `Papers.arxiv_2610_07671.card_fussDyckPath`.
- Section 3.2:
  `Papers.arxiv_2610_07671.area_eq_lastTouchpoint`,
  `Papers.arxiv_2610_07671.sum_piAntidiag_prod_fussCatalan_mul`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07671

open PaperLib

/-! ### Shifted lines $L_i$ and last-touchpoint heights $y_l$ -/

/-- A lattice point `Z : ℕ × ℕ` lies on the shifted line `L_i := {(x, y) : x = s * y + i}`. -/
def onShiftedLine (s i : ℕ) (Z : ℕ × ℕ) : Prop :=
  Z.1 = s * Z.2 + i

/-- Definitional unfolding of `onShiftedLine`. -/
theorem onShiftedLine_def (s i : ℕ) (Z : ℕ × ℕ) :
    onShiftedLine s i Z = (Z.1 = s * Z.2 + i) := rfl

@[simp, grind =]
theorem onShiftedLine_iff (s i : ℕ) (Z : ℕ × ℕ) :
    onShiftedLine s i Z ↔ Z.1 = s * Z.2 + i := Iff.rfl

/-- `P : FussDyckPath s (n + 1)` meets the shifted line `L_l` (`x = s * y + l`) at height
`(y : ℕ) ≤ n` (excluding the terminal vertex `(s * (n + 1), n + 1)` when `l = 0`). -/
def visitsShiftedLineAt {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s)
    (y : Fin (n + 1)) : Prop :=
  (s * (y : ℕ) + (l : ℕ), (y : ℕ)) ∈ Set.range P.pts

/-- Definitional unfolding of `visitsShiftedLineAt`. -/
theorem visitsShiftedLineAt_def {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s)
    (y : Fin (n + 1)) :
    visitsShiftedLineAt P l y = ((s * (y : ℕ) + (l : ℕ), (y : ℕ)) ∈ Set.range P.pts) := rfl

/-- Every `P : FussDyckPath s (n + 1)` meets each shifted line `L_l` at height `y = 0`. -/
theorem visitsShiftedLineAt_zero {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s) :
    visitsShiftedLineAt P l 0 := by
  rw [visitsShiftedLineAt_def, P.mem_range_pts_iff_vertX]
  refine ⟨Nat.zero_le _, fun r hr ↦ (Nat.not_lt_zero _ hr).elim, fun r _ ↦ ?_, ?_⟩
  · have h0 : s * 1 ≤ P.vertX 0 := by simpa using P.mul_succ_le_vertX 0
    have hmon : P.vertX 0 ≤ P.vertX r := P.vertX_mono (Fin.zero_le r)
    have hl : (l : ℕ) < s := l.isLt
    simp only [Fin.val_zero, mul_zero, zero_add]
    omega
  · simp only [Fin.val_zero, mul_zero, zero_add]
    have hl : (l : ℕ) < s := l.isLt
    have hs : s ≤ s * (n + 1) := Nat.le_mul_of_pos_right s (Nat.succ_pos n)
    omega

/-- For height `m + 1 ≤ n`, `P` visits `(s * (m + 1) + l, m + 1)` if and only if the vertical step
from row `m` to `m + 1` occurs at `P.vertX ⟨m, _⟩ ≤ s * (m + 1) + l`. -/
theorem visitsShiftedLineAt_succ_iff {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s)
    (m : ℕ) (hm : m < n) :
    visitsShiftedLineAt P l ⟨m + 1, Nat.succ_lt_succ hm⟩ ↔
      P.vertX ⟨m, Nat.lt_succ_of_lt hm⟩ ≤ s * (m + 1) + (l : ℕ) := by
  rw [visitsShiftedLineAt_def,
    P.mem_range_pts_coe_iff_vertX (s * (m + 1) + (l : ℕ)) ⟨m + 1, Nat.succ_lt_succ hm⟩]
  refine ⟨fun ⟨hlow, _⟩ ↦ hlow ⟨m, Nat.lt_succ_of_lt hm⟩ (Fin.lt_def.2 (Nat.lt_succ_self m)), ?_⟩
  intro hle
  refine ⟨fun r' hr' ↦ ?_, ?_⟩
  · have hr'_le : (r' : ℕ) ≤ m := Nat.lt_succ_iff.1 (Fin.lt_def.1 hr')
    exact (P.vertX_mono (Fin.le_def.2 hr'_le)).trans hle
  · have hmul := P.mul_succ_le_vertX ⟨m + 1, Nat.succ_lt_succ hm⟩
    have hl : (l : ℕ) < s := l.isLt
    have hsm : s * (m + 1 + 1) = s * (m + 1) + s := mul_add_one s (m + 1)
    dsimp only at hmul ⊢
    omega

/-- Decidability of `visitsShiftedLineAt P l y` by reduction to `P.vertX`. -/
@[instance_reducible]
def decidableVisitsShiftedLineAt {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s) :
    DecidablePred (visitsShiftedLineAt P l) := fun y ↦ by
  rcases y with ⟨_ | m, hy⟩
  · exact isTrue (visitsShiftedLineAt_zero P l)
  · exact decidable_of_iff (P.vertX ⟨m, Nat.lt_of_succ_lt hy⟩ ≤ s * (m + 1) + (l : ℕ))
      (visitsShiftedLineAt_succ_iff P l m (Nat.lt_of_succ_lt_succ hy)).symm

/-- Height `y_l : Fin (n + 1)` of the last touchpoint `Z_l = (s * y_l + l, y_l)` of
`P : FussDyckPath s (n + 1)` on the shifted line `L_l` (`0 ≤ l < s`), excluding `(s * (n + 1),
n + 1)`. -/
def lastTouchpointY {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s) : Fin (n + 1) :=
  let _ := decidableVisitsShiftedLineAt P l
  (Finset.univ.filter (visitsShiftedLineAt P l)).max'
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, visitsShiftedLineAt_zero P l⟩⟩

/-- `P` indeed meets `L_l` at height `lastTouchpointY P l`. -/
theorem visitsShiftedLineAt_lastTouchpointY {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s) :
    visitsShiftedLineAt P l (lastTouchpointY P l) := by
  let _ := decidableVisitsShiftedLineAt P l
  exact (Finset.mem_filter.1 (Finset.max'_mem _ _)).2

/-- Any height `y : Fin (n + 1)` at which `P` meets `L_l` is at most `lastTouchpointY P l`. -/
theorem le_lastTouchpointY_of_visits {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s)
    {y : Fin (n + 1)} (hy : visitsShiftedLineAt P l y) :
    y ≤ lastTouchpointY P l := by
  let _ := decidableVisitsShiftedLineAt P l
  exact Finset.le_max' (Finset.univ.filter (visitsShiftedLineAt P l)) y
    (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩)

/-- For every row `r` with `(lastTouchpointY P l : ℕ) ≤ r < n`, `P` stays strictly below `L_l`
at height `r + 1`, so `s * (r + 1) + l + 1 ≤ P.vertX r`. -/
theorem lt_vertX_of_lastTouchpointY_le {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s)
    {r : Fin (n + 1)} (hr_ge : (lastTouchpointY P l : ℕ) ≤ (r : ℕ)) (hr_lt : (r : ℕ) < n) :
    s * ((r : ℕ) + 1) + (l : ℕ) + 1 ≤ P.vertX r := by
  let y' : Fin (n + 1) := ⟨(r : ℕ) + 1, Nat.succ_lt_succ hr_lt⟩
  have hnot : ¬ visitsShiftedLineAt P l y' := fun hv ↦ by
    have hle := Fin.le_def.1 (le_lastTouchpointY_of_visits P l hv)
    dsimp [y'] at hle
    omega
  rw [visitsShiftedLineAt_succ_iff P l (r : ℕ) hr_lt] at hnot
  have hr_eq : (⟨(r : ℕ), Nat.lt_succ_of_lt hr_lt⟩ : Fin (n + 1)) = r := Fin.eta r r.isLt
  rw [hr_eq] at hnot
  omega

/-- For every row `r < (lastTouchpointY P l : ℕ)`, the vertical step at row `r` occurs at
`P.vertX r ≤ s * (lastTouchpointY P l : ℕ) + l`. -/
theorem vertX_le_of_lt_lastTouchpointY {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s)
    {r : Fin (n + 1)} (hr : (r : ℕ) < (lastTouchpointY P l : ℕ)) :
    P.vertX r ≤ s * (lastTouchpointY P l : ℕ) + (l : ℕ) := by
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (lastTouchpointY P l : ℕ) ≠ 0)
  rw [Nat.succ_eq_add_one] at hm_eq
  have hm_lt : m < n := by have := (lastTouchpointY P l).isLt; omega
  have hv := visitsShiftedLineAt_lastTouchpointY P l
  have hy_eq : lastTouchpointY P l = ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := Fin.ext hm_eq
  rw [hy_eq, visitsShiftedLineAt_succ_iff P l m hm_lt] at hv
  rw [hm_eq]
  have hrm : r ≤ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := Fin.le_def.2 (by dsimp; omega)
  exact (P.vertX_mono hrm).trans hv

/-! ### Path types, distance vectors, and block indexing -/

/-- The type vector `y = (y_0, ..., y_{s-1})` of `P : FussDyckPath s (n + 1)` recording the
heights of its last touchpoints on `L_0, ..., L_{s-1}`. -/
def pathType {s n : ℕ} (P : FussDyckPath s (n + 1)) : Fin s → Fin (n + 1) :=
  lastTouchpointY P

/-- The type vector `pathType P` is monotone non-decreasing in `l : Fin s`. -/
theorem pathType_mono {s n : ℕ} (P : FussDyckPath s (n + 1)) : Monotone (pathType P) := by
  intro l₁ l₂ hl
  dsimp only [pathType]
  rcases h0 : (lastTouchpointY P l₁ : ℕ) with _ | m
  · exact Fin.le_def.2 (by omega)
  · have hm_lt : m < n := by have := (lastTouchpointY P l₁).isLt; omega
    have hv := visitsShiftedLineAt_lastTouchpointY P l₁
    have hy1 : lastTouchpointY P l₁ = ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := Fin.ext h0
    rw [hy1, visitsShiftedLineAt_succ_iff P l₁ m hm_lt] at hv
    have hv2 : visitsShiftedLineAt P l₂ ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := by
      rw [visitsShiftedLineAt_succ_iff P l₂ m hm_lt]
      have hll : (l₁ : ℕ) ≤ (l₂ : ℕ) := Fin.le_def.1 hl
      omega
    exact hy1 ▸ le_lastTouchpointY_of_visits P l₂ hv2

/-- Extended type vector `(y_0, ..., y_{s-1}, y_s)` with `y_s = n`. -/
def pathTypeExt {s n : ℕ} (P : FussDyckPath s (n + 1)) : Fin (s + 1) → ℕ :=
  Fin.lastCases n (fun l ↦ (pathType P l : ℕ))

@[simp]
theorem pathTypeExt_castSucc {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin s) :
    pathTypeExt P l.castSucc = (pathType P l : ℕ) := by
  simp [pathTypeExt]

@[simp]
theorem pathTypeExt_last {s n : ℕ} (P : FussDyckPath s (n + 1)) :
    pathTypeExt P (Fin.last s) = n := by
  simp [pathTypeExt]

theorem pathTypeExt_le_n {s n : ℕ} (P : FussDyckPath s (n + 1)) (i : Fin (s + 1)) :
    pathTypeExt P i ≤ n := by
  induction i using Fin.lastCases with
  | last => simp
  | cast l =>
    rw [pathTypeExt_castSucc]
    exact Nat.lt_succ_iff.1 (pathType P l).isLt

theorem pathTypeExt_mono {s n : ℕ} (P : FussDyckPath s (n + 1)) : Monotone (pathTypeExt P) := by
  intro i₁ i₂ hi
  induction i₁ using Fin.lastCases with
  | last =>
    have hi2 : i₂ = Fin.last s := le_antisymm (Fin.le_last i₂) hi
    subst hi2; exact le_rfl
  | cast l₁ =>
    induction i₂ using Fin.lastCases with
    | last =>
      rw [pathTypeExt_castSucc, pathTypeExt_last]
      exact Nat.lt_succ_iff.1 (pathType P l₁).isLt
    | cast l₂ =>
      rw [pathTypeExt_castSucc, pathTypeExt_castSucc]
      exact Fin.le_def.1 (pathType_mono P (Fin.castSucc_le_castSucc_iff.1 hi))

/-- Starting height `a_l` of the `l`-th segment (`a_0 = 0`, `a_{j+1} = y_j`). -/
def blockStart {s n : ℕ} (P : FussDyckPath s (n + 1)) : Fin (s + 1) → ℕ :=
  Fin.cases 0 (fun j ↦ pathTypeExt P j.castSucc)

@[simp]
theorem blockStart_zero {s n : ℕ} (P : FussDyckPath s (n + 1)) : blockStart P 0 = 0 := by
  simp [blockStart]

@[simp]
theorem blockStart_succ {s n : ℕ} (P : FussDyckPath s (n + 1)) (j : Fin s) :
    blockStart P j.succ = pathTypeExt P j.castSucc := by
  simp [blockStart]

/-- Distance vector `d = (d_0, ..., d_s)` of `P : FussDyckPath s (n + 1)`, defined by `d_0 = y_0`
and `d_l = y_l - y_{l-1}` for `1 ≤ l ≤ s`. -/
def pathDistances {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin (s + 1)) : ℕ :=
  pathTypeExt P l - blockStart P l

theorem blockStart_le_pathTypeExt {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin (s + 1)) :
    blockStart P l ≤ pathTypeExt P l := by
  induction l using Fin.cases with
  | zero => simp
  | succ j =>
    rw [blockStart_succ]
    exact pathTypeExt_mono P (Fin.castSucc_le_succ j)

theorem blockStart_add_pathDistances {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin (s + 1)) :
    blockStart P l + pathDistances P l = pathTypeExt P l :=
  Nat.add_sub_of_le (blockStart_le_pathTypeExt P l)

/-- The distances `d_0, ..., d_s` of any `P : FussDyckPath s (n + 1)` sum to `n`. -/
theorem sum_pathDistances {s n : ℕ} (P : FussDyckPath s (n + 1)) :
    ∑ l : Fin (s + 1), pathDistances P l = n := by
  have hsum : ∀ m (hm : m ≤ s),
      ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ (i : ℕ) ≤ m), pathDistances P i =
        pathTypeExt P ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m hm
    induction m with
    | zero =>
      have hfilt : Finset.univ.filter (fun i : Fin (s + 1) ↦ (i : ℕ) ≤ 0) = {0} := by
        ext ⟨i, hi⟩; simp
      rw [hfilt, Finset.sum_singleton, pathDistances, blockStart_zero, Nat.sub_zero]
      rfl
    | succ m ihm =>
      have hfilt : Finset.univ.filter (fun i : Fin (s + 1) ↦ (i : ℕ) ≤ m + 1) =
          insert ⟨m + 1, Nat.succ_lt_succ hm⟩
            (Finset.univ.filter (fun i : Fin (s + 1) ↦ (i : ℕ) ≤ m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : (⟨m + 1, Nat.succ_lt_succ hm⟩ : Fin (s + 1)) ∉
          Finset.univ.filter (fun i : Fin (s + 1) ↦ (i : ℕ) ≤ m) := by simp
      rw [hfilt, Finset.sum_insert hnotMem, ihm (Nat.le_of_succ_le hm)]
      let j : Fin s := ⟨m, hm⟩
      have hj_succ : (⟨m + 1, Nat.succ_lt_succ hm⟩ : Fin (s + 1)) = j.succ := rfl
      have hj_cast : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (s + 1)) =
          j.castSucc := rfl
      rw [hj_succ, hj_cast, add_comm, ← blockStart_succ P j, blockStart_add_pathDistances P j.succ]
  have huniv : (Finset.univ : Finset (Fin (s + 1))) =
      Finset.univ.filter (fun i : Fin (s + 1) ↦ (i : ℕ) ≤ s) := by
    ext i; simp [Nat.lt_succ_iff.1 i.isLt]
  rw [huniv, hsum s le_rfl]
  exact pathTypeExt_last P

/-- Starting index `∑_{i < l} d_i` of the `l`-th block associated to a distance tuple `d`. -/
def distBlockStart {s : ℕ} (d : Fin (s + 1) → ℕ) (l : Fin (s + 1)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ i < l), d i

/-- Ending index `∑_{i ≤ l} d_i` of the `l`-th block associated to a distance tuple `d`. -/
def distBlockEnd {s : ℕ} (d : Fin (s + 1) → ℕ) (l : Fin (s + 1)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ i ≤ l), d i

private lemma distBlockStart_zero {s : ℕ} (d : Fin (s + 1) → ℕ) : distBlockStart d 0 = 0 := by
  simp [distBlockStart]

private lemma distBlockEnd_eq_add {s : ℕ} (d : Fin (s + 1) → ℕ) (l : Fin (s + 1)) :
    distBlockEnd d l = distBlockStart d l + d l := by
  have hfilt : Finset.univ.filter (fun i : Fin (s + 1) ↦ i ≤ l) =
      insert l (Finset.univ.filter (fun i : Fin (s + 1) ↦ i < l)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp_left id, fun h ↦ h.elim le_of_eq le_of_lt⟩
  have hnotMem : l ∉ Finset.univ.filter (fun i : Fin (s + 1) ↦ i < l) := by simp
  rw [distBlockEnd, distBlockStart, hfilt, Finset.sum_insert hnotMem, add_comm]

private lemma distBlockEnd_castSucc {s : ℕ} (d : Fin (s + 1) → ℕ) (j : Fin s) :
    distBlockEnd d j.castSucc = distBlockStart d j.succ := by
  dsimp only [distBlockEnd, distBlockStart]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [Fin.le_castSucc_iff]

private lemma distBlockEnd_last {s : ℕ} (d : Fin (s + 1) → ℕ) :
    distBlockEnd d (Fin.last s) = ∑ i : Fin (s + 1), d i := by
  have hfilt : Finset.univ.filter (fun i : Fin (s + 1) ↦ i ≤ Fin.last s) = Finset.univ := by
    ext i; simp [Fin.le_last]
  simp [distBlockEnd, hfilt]

private lemma distBlockEnd_mono {s : ℕ} (d : Fin (s + 1) → ℕ) : Monotone (distBlockEnd d) := by
  intro l₁ l₂ hl
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hl

private lemma distBlockStart_eq_blockStart {s n : ℕ} (P : FussDyckPath s (n + 1))
    (l : Fin (s + 1)) : distBlockStart (pathDistances P) l = blockStart P l := by
  induction l using Fin.induction with
  | zero => rw [distBlockStart_zero, blockStart_zero]
  | succ j ih =>
    rw [← distBlockEnd_castSucc, distBlockEnd_eq_add, ih, blockStart_add_pathDistances,
      blockStart_succ]

/-- Block index `l : Fin (s + 1)` containing row `r : Fin n` under distance vector `d`. -/
def blockOfIdx {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n) (r : Fin n) :
    Fin (s + 1) :=
  Fin.find (fun l : Fin (s + 1) ↦ (r : ℕ) < distBlockEnd d l)
    ⟨Fin.last s, by rw [distBlockEnd_last, hd]; exact r.isLt⟩

theorem lt_distBlockEnd_blockOfIdx {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (r : Fin n) : (r : ℕ) < distBlockEnd d (blockOfIdx d hd r) :=
  Fin.find_spec (p := fun l : Fin (s + 1) ↦ (r : ℕ) < distBlockEnd d l)
    ⟨Fin.last s, by rw [distBlockEnd_last, hd]; exact r.isLt⟩

theorem distBlockStart_blockOfIdx_le {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (r : Fin n) : distBlockStart d (blockOfIdx d hd r) ≤ (r : ℕ) := by
  cases h : blockOfIdx d hd r using Fin.cases with
  | zero => rw [distBlockStart_zero]; exact Nat.zero_le _
  | succ j =>
    have hlt : j.castSucc < blockOfIdx d hd r := h ▸ Fin.castSucc_lt_succ
    have hnot := Fin.find_min (p := fun l : Fin (s + 1) ↦ (r : ℕ) < distBlockEnd d l)
      ⟨Fin.last s, by rw [distBlockEnd_last, hd]; exact r.isLt⟩ hlt
    rw [← distBlockEnd_castSucc]
    exact Nat.not_lt.1 hnot

private lemma blockOfIdx_eq_of_mem {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (r : Fin n) {l : Fin (s + 1)} (hlow : distBlockStart d l ≤ (r : ℕ))
    (hhigh : (r : ℕ) < distBlockEnd d l) : blockOfIdx d hd r = l := by
  rcases lt_trichotomy (blockOfIdx d hd r) l with hlt | heq | hgt
  · have h1 := lt_distBlockEnd_blockOfIdx d hd r
    have h2 : distBlockEnd d (blockOfIdx d hd r) ≤ distBlockStart d l := by
      induction l using Fin.cases with
      | zero => exact absurd hlt (Fin.not_lt_zero _)
      | succ j =>
        rw [← distBlockEnd_castSucc]
        exact distBlockEnd_mono d (Fin.le_castSucc_iff.2 hlt)
    omega
  · exact heq
  · have h1 := distBlockStart_blockOfIdx_le d hd r
    have h2 : distBlockEnd d l ≤ distBlockStart d (blockOfIdx d hd r) := by
      have hgt' : l < blockOfIdx d hd r := hgt
      generalize hblk : blockOfIdx d hd r = l' at hgt' ⊢
      induction l' using Fin.cases with
      | zero => exact absurd hgt' (Fin.not_lt_zero _)
      | succ j =>
        rw [← distBlockEnd_castSucc]
        exact distBlockEnd_mono d (Fin.le_castSucc_iff.2 hgt')
    omega

/-! ### Subpath extraction, reassembly, and type-counting bijection (`lem:type_count`) -/

/-- Horizontal offset `s * a + l` of the `l`-th segment starting at height `a`. -/
def blockOffset (s a : ℕ) (l : Fin (s + 1)) : ℕ :=
  s * a + (l : ℕ)

private lemma offset_add_mul_succ_le_vertX {s n : ℕ} (P : FussDyckPath s (n + 1))
    (l : Fin (s + 1)) (j : Fin (pathDistances P l)) :
    blockOffset s (blockStart P l) l + s * ((j : ℕ) + 1) ≤
      P.vertX ⟨blockStart P l + (j : ℕ), by
        have h1 := blockStart_add_pathDistances P l
        have h2 := pathTypeExt_le_n P l
        have hj := j.isLt
        omega⟩ := by
  induction l using Fin.cases with
  | zero =>
    have hmul := P.mul_succ_le_vertX ⟨(j : ℕ), by
      have h1 := blockStart_add_pathDistances P 0
      have h2 := pathTypeExt_le_n P 0
      have hj := j.isLt
      simp only [blockStart_zero, zero_add] at h1
      omega⟩
    simp only [blockOffset, blockStart_zero, mul_zero, Fin.val_zero, add_zero, zero_add] at hmul ⊢
    exact hmul
  | succ l₀ =>
    have hlt : blockStart P l₀.succ + (j : ℕ) < n := by
      have h1 := blockStart_add_pathDistances P l₀.succ
      have h2 := pathTypeExt_le_n P l₀.succ
      have hj := j.isLt
      omega
    have hge : (lastTouchpointY P l₀ : ℕ) ≤ blockStart P l₀.succ + (j : ℕ) := by
      rw [blockStart_succ, pathTypeExt_castSucc]; exact Nat.le_add_right _ _
    have hstep := lt_vertX_of_lastTouchpointY_le P l₀
      (r := ⟨blockStart P l₀.succ + (j : ℕ), Nat.lt_succ_of_lt hlt⟩) hge hlt
    have hbs : blockStart P l₀.succ = (lastTouchpointY P l₀ : ℕ) := by
      rw [blockStart_succ, pathTypeExt_castSucc]; rfl
    dsimp only [blockOffset] at hstep ⊢
    simp only [hbs] at hstep ⊢
    have hval : (l₀.succ : ℕ) = (l₀ : ℕ) + 1 := Fin.val_succ l₀
    rw [hval]
    have hring : s * (lastTouchpointY P l₀ : ℕ) + ((l₀ : ℕ) + 1) + s * ((j : ℕ) + 1) =
        s * ((lastTouchpointY P l₀ : ℕ) + (j : ℕ) + 1) + (l₀ : ℕ) + 1 := by ring
    omega

theorem vertX_sub_offset_le {s n : ℕ} (P : FussDyckPath s (n + 1))
    (l : Fin (s + 1)) (j : Fin (pathDistances P l)) :
    P.vertX ⟨blockStart P l + (j : ℕ), by
        have h1 := blockStart_add_pathDistances P l
        have h2 := pathTypeExt_le_n P l
        have hj := j.isLt
        omega⟩ - blockOffset s (blockStart P l) l ≤ s * pathDistances P l := by
  induction l using Fin.lastCases with
  | last =>
    have hmax := P.vertX_le ⟨blockStart P (Fin.last s) + (j : ℕ), by
      have h1 := blockStart_add_pathDistances P (Fin.last s)
      have h2 := pathTypeExt_le_n P (Fin.last s)
      have hj := j.isLt
      omega⟩
    have h1 := blockStart_add_pathDistances P (Fin.last s)
    rw [pathTypeExt_last] at h1
    dsimp only [blockOffset]
    have hval : (Fin.last s : ℕ) = s := Fin.val_last s
    rw [hval]
    have hring : s * blockStart P (Fin.last s) + s + s * pathDistances P (Fin.last s) =
        s * (n + 1) := by
      calc
        s * blockStart P (Fin.last s) + s + s * pathDistances P (Fin.last s)
            = s * (blockStart P (Fin.last s) + pathDistances P (Fin.last s)) + s := by ring
        _ = s * n + s := by rw [h1]
        _ = s * (n + 1) := by ring
    omega
  | cast l₀ =>
    have h1 := blockStart_add_pathDistances P l₀.castSucc
    rw [pathTypeExt_castSucc] at h1
    have hj := j.isLt
    have hr_lt : blockStart P l₀.castSucc + (j : ℕ) < (lastTouchpointY P l₀ : ℕ) := by
      dsimp only [pathType] at h1; omega
    have hle := vertX_le_of_lt_lastTouchpointY P l₀
      (r := ⟨blockStart P l₀.castSucc + (j : ℕ), by
        have h2 := pathTypeExt_le_n P l₀.castSucc
        omega⟩) hr_lt
    dsimp only [blockOffset]
    have hval : (l₀.castSucc : ℕ) = (l₀ : ℕ) := Fin.val_castSucc l₀
    rw [hval]
    have hring : s * blockStart P l₀.castSucc + (l₀ : ℕ) + s * pathDistances P l₀.castSucc =
        s * (lastTouchpointY P l₀ : ℕ) + (l₀ : ℕ) := by
      calc
        s * blockStart P l₀.castSucc + (l₀ : ℕ) + s * pathDistances P l₀.castSucc
            = s * (blockStart P l₀.castSucc + pathDistances P l₀.castSucc) + (l₀ : ℕ) := by ring
        _ = s * (lastTouchpointY P l₀ : ℕ) + (l₀ : ℕ) := by rw [h1]; rfl
    omega

/-- The `l`-th subpath `P_l : FussDyckPath s (pathDistances P l)` obtained by translating the
segment of `P` between `L_{l-1}` and `L_l` to the origin. -/
def lastTouchpointSubpath {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin (s + 1)) :
    FussDyckPath s (pathDistances P l) :=
  FussDyckPath.ofVertX
    (fun j : Fin (pathDistances P l) ↦
      P.vertX ⟨blockStart P l + (j : ℕ), by
        have h1 := blockStart_add_pathDistances P l
        have h2 := pathTypeExt_le_n P l
        have hj := j.isLt
        omega⟩ - blockOffset s (blockStart P l) l)
    (fun _ _ hj ↦ Nat.sub_le_sub_right
      (P.vertX_mono (Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 hj) _))) _)
    (fun j ↦ by
      have h := offset_add_mul_succ_le_vertX P l j
      omega)
    (fun j ↦ vertX_sub_offset_le P l j)

@[simp]
theorem vertX_lastTouchpointSubpath {s n : ℕ} (P : FussDyckPath s (n + 1)) (l : Fin (s + 1))
    (j : Fin (pathDistances P l)) :
    (lastTouchpointSubpath P l).vertX j =
      P.vertX ⟨blockStart P l + (j : ℕ), by
        have h1 := blockStart_add_pathDistances P l
        have h2 := pathTypeExt_le_n P l
        have hj := j.isLt
        omega⟩ - blockOffset s (blockStart P l) l :=
  FussDyckPath.vertX_ofVertX _ _ _ _ j

/-- Row-abscissa sequence obtained by reassembling subpaths `sub l : FussDyckPath s (d l)` along
the shifted lines `L_l`. -/
def reassembleVertX {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) (r : Fin (n + 1)) : ℕ :=
  if hr : (r : ℕ) < n then
    let l := blockOfIdx d hd ⟨r, hr⟩
    have hlow : distBlockStart d l ≤ (r : ℕ) := distBlockStart_blockOfIdx_le d hd ⟨r, hr⟩
    have hhigh : (r : ℕ) < distBlockEnd d l := lt_distBlockEnd_blockOfIdx d hd ⟨r, hr⟩
    have hj : (r : ℕ) - distBlockStart d l < d l := by
      rw [distBlockEnd_eq_add] at hhigh; omega
    blockOffset s (distBlockStart d l) l + (sub l).vertX ⟨(r : ℕ) - distBlockStart d l, hj⟩
  else
    s * (n + 1)

private lemma reassembleVertX_eq_of_mem_block {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) (r : Fin (n + 1))
    {l : Fin (s + 1)} (hlow : distBlockStart d l ≤ (r : ℕ)) (hhigh : (r : ℕ) < distBlockEnd d l) :
    reassembleVertX d hd sub r =
      blockOffset s (distBlockStart d l) l +
        (sub l).vertX ⟨(r : ℕ) - distBlockStart d l, by
          have hhigh' := distBlockEnd_eq_add d l ▸ hhigh; omega⟩ := by
  have hr : (r : ℕ) < n := by
    have hend : distBlockEnd d l ≤ n :=
      hd ▸ distBlockEnd_last d ▸ distBlockEnd_mono d (Fin.le_last l)
    omega
  have hblk : blockOfIdx d hd ⟨r, hr⟩ = l := blockOfIdx_eq_of_mem d hd ⟨r, hr⟩ hlow hhigh
  simp only [reassembleVertX, hr, ↓reduceDIte]
  have hgen : ∀ (k₁ k₂ : Fin (s + 1)) (hk : k₁ = k₂)
      (h₁ : (r : ℕ) - distBlockStart d k₁ < d k₁)
      (h₂ : (r : ℕ) - distBlockStart d k₂ < d k₂),
      blockOffset s (distBlockStart d k₁) k₁ +
          (sub k₁).vertX ⟨(r : ℕ) - distBlockStart d k₁, h₁⟩ =
        blockOffset s (distBlockStart d k₂) k₂ +
          (sub k₂).vertX ⟨(r : ℕ) - distBlockStart d k₂, h₂⟩ := by
    rintro k₁ _ rfl h₁ h₂; rfl
  exact hgen _ _ hblk _ _

theorem reassembleVertX_mono {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) : Monotone (reassembleVertX d hd sub) := by
  intro r₁ r₂ hr
  have hr_val : (r₁ : ℕ) ≤ (r₂ : ℕ) := Fin.le_def.1 hr
  by_cases h1 : (r₁ : ℕ) < n
  · set l₁ := blockOfIdx d hd ⟨r₁, h1⟩
    have hlow1 : distBlockStart d l₁ ≤ (r₁ : ℕ) := distBlockStart_blockOfIdx_le d hd ⟨r₁, h1⟩
    have hhigh1 : (r₁ : ℕ) < distBlockEnd d l₁ := lt_distBlockEnd_blockOfIdx d hd ⟨r₁, h1⟩
    rw [reassembleVertX_eq_of_mem_block d hd sub r₁ hlow1 hhigh1]
    by_cases h2 : (r₂ : ℕ) < n
    · set l₂ := blockOfIdx d hd ⟨r₂, h2⟩
      have hlow2 : distBlockStart d l₂ ≤ (r₂ : ℕ) := distBlockStart_blockOfIdx_le d hd ⟨r₂, h2⟩
      have hhigh2 : (r₂ : ℕ) < distBlockEnd d l₂ := lt_distBlockEnd_blockOfIdx d hd ⟨r₂, h2⟩
      rw [reassembleVertX_eq_of_mem_block d hd sub r₂ hlow2 hhigh2]
      have hl_le : l₁ ≤ l₂ := by
        by_contra! hgt
        have hmid : distBlockEnd d l₂ ≤ distBlockStart d l₁ := by
          have hgt' : l₂ < l₁ := hgt
          generalize hblk : l₁ = l₁' at hgt' ⊢
          induction l₁' using Fin.cases with
          | zero => exact absurd hgt' (Fin.not_lt_zero _)
          | succ j =>
            rw [← distBlockEnd_castSucc]
            exact distBlockEnd_mono d (Fin.le_castSucc_iff.2 hgt')
        omega
      rcases eq_or_lt_of_le hl_le with heq | hlt
      · have hval_eq : (l₁ : ℕ) = (l₂ : ℕ) := congrArg Fin.val heq
        have hstart_eq : distBlockStart d l₁ = distBlockStart d l₂ :=
          congrArg (distBlockStart d) heq
        have hsub_le : (sub l₁).vertX ⟨(r₁ : ℕ) - distBlockStart d l₁, by
            have hhigh1' := distBlockEnd_eq_add d l₁ ▸ hhigh1; omega⟩ ≤
          (sub l₂).vertX ⟨(r₂ : ℕ) - distBlockStart d l₂, by
            have hhigh2' := distBlockEnd_eq_add d l₂ ▸ hhigh2; omega⟩ := by
          have hgen : ∀ (k₁ k₂ : Fin (s + 1)) (hk : k₁ = k₂)
              (h₁ : (r₁ : ℕ) - distBlockStart d k₁ < d k₁)
              (h₂ : (r₂ : ℕ) - distBlockStart d k₂ < d k₂),
              (sub k₁).vertX ⟨(r₁ : ℕ) - distBlockStart d k₁, h₁⟩ ≤
                (sub k₂).vertX ⟨(r₂ : ℕ) - distBlockStart d k₂, h₂⟩ := by
            rintro k₁ _ rfl h₁ h₂
            exact (sub k₁).vertX_mono (Fin.le_def.2 (by dsimp; omega))
          exact hgen l₁ l₂ heq _ _
        dsimp only [blockOffset]
        have hmul_eq : s * distBlockStart d l₁ = s * distBlockStart d l₂ :=
          congrArg (s * ·) hstart_eq
        omega
      · have hsub_le := (sub l₁).vertX_le ⟨(r₁ : ℕ) - distBlockStart d l₁, by
          have hhigh1' := distBlockEnd_eq_add d l₁ ▸ hhigh1; omega⟩
        have hsub_ge : s * ((r₂ : ℕ) - distBlockStart d l₂ + 1) ≤
            (sub l₂).vertX ⟨(r₂ : ℕ) - distBlockStart d l₂, by
              have hhigh2' := distBlockEnd_eq_add d l₂ ▸ hhigh2; omega⟩ :=
          (sub l₂).mul_succ_le_vertX ⟨(r₂ : ℕ) - distBlockStart d l₂, by
            have hhigh2' := distBlockEnd_eq_add d l₂ ▸ hhigh2; omega⟩
        have hmid : distBlockEnd d l₁ ≤ distBlockStart d l₂ := by
          have hlt' : l₁ < l₂ := hlt
          generalize hblk : l₂ = l₂' at hlt' ⊢
          induction l₂' using Fin.cases with
          | zero => exact absurd hlt' (Fin.not_lt_zero _)
          | succ j =>
            rw [← distBlockEnd_castSucc]
            exact distBlockEnd_mono d (Fin.le_castSucc_iff.2 hlt')
        rw [distBlockEnd_eq_add] at hmid
        have hl_lt : (l₁ : ℕ) + 1 ≤ (l₂ : ℕ) := Fin.lt_def.1 hlt
        dsimp only [blockOffset]
        have h1_bound : s * distBlockStart d l₁ + (l₁ : ℕ) + s * d l₁ ≤
            s * distBlockStart d l₂ + (l₂ : ℕ) := by
          have hmul : s * distBlockStart d l₁ + s * d l₁ ≤ s * distBlockStart d l₂ := by
            rw [← mul_add]
            exact Nat.mul_le_mul_left s hmid
          omega
        omega
    · simp only [reassembleVertX, h2, ↓reduceDIte]
      have hsub_le := (sub l₁).vertX_le ⟨(r₁ : ℕ) - distBlockStart d l₁, by
        have hhigh1' := distBlockEnd_eq_add d l₁ ▸ hhigh1; omega⟩
      have hend_le : distBlockEnd d l₁ ≤ n :=
        hd ▸ distBlockEnd_last d ▸ distBlockEnd_mono d (Fin.le_last l₁)
      rw [distBlockEnd_eq_add] at hend_le
      have hl_le : (l₁ : ℕ) ≤ s := Nat.lt_succ_iff.1 l₁.isLt
      dsimp only [blockOffset]
      have hmul : s * distBlockStart d l₁ + s * d l₁ ≤ s * n := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left s hend_le
      have hsn : s * (n + 1) = s * n + s := mul_add_one s n
      omega
  · have h2 : ¬ (r₂ : ℕ) < n := by omega
    simp only [reassembleVertX, h1, h2, ↓reduceDIte, le_rfl]

theorem reassembleVertX_low {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) (r : Fin (n + 1)) :
    s * ((r : ℕ) + 1) ≤ reassembleVertX d hd sub r := by
  by_cases hr : (r : ℕ) < n
  · set l := blockOfIdx d hd ⟨r, hr⟩
    have hlow : distBlockStart d l ≤ (r : ℕ) := distBlockStart_blockOfIdx_le d hd ⟨r, hr⟩
    have hhigh : (r : ℕ) < distBlockEnd d l := lt_distBlockEnd_blockOfIdx d hd ⟨r, hr⟩
    rw [reassembleVertX_eq_of_mem_block d hd sub r hlow hhigh]
    have hsub : s * ((r : ℕ) - distBlockStart d l + 1) ≤
        (sub l).vertX ⟨(r : ℕ) - distBlockStart d l, by
          have hhigh' := distBlockEnd_eq_add d l ▸ hhigh; omega⟩ :=
      (sub l).mul_succ_le_vertX ⟨(r : ℕ) - distBlockStart d l, by
        have hhigh' := distBlockEnd_eq_add d l ▸ hhigh; omega⟩
    dsimp only [blockOffset] at hsub ⊢
    have hmul : s * ((r : ℕ) + 1) =
        s * distBlockStart d l + s * ((r : ℕ) - distBlockStart d l + 1) := by
      rw [← mul_add]; congr 1; omega
    omega
  · simp only [reassembleVertX, hr, ↓reduceDIte]
    have hrn : (r : ℕ) = n := by have := r.isLt; omega
    rw [hrn]

theorem reassembleVertX_high {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) (r : Fin (n + 1)) :
    reassembleVertX d hd sub r ≤ s * (n + 1) := by
  by_cases hr : (r : ℕ) < n
  · set l := blockOfIdx d hd ⟨r, hr⟩
    have hlow : distBlockStart d l ≤ (r : ℕ) := distBlockStart_blockOfIdx_le d hd ⟨r, hr⟩
    have hhigh : (r : ℕ) < distBlockEnd d l := lt_distBlockEnd_blockOfIdx d hd ⟨r, hr⟩
    rw [reassembleVertX_eq_of_mem_block d hd sub r hlow hhigh]
    have hsub := (sub l).vertX_le ⟨(r : ℕ) - distBlockStart d l, by
      have hhigh' := distBlockEnd_eq_add d l ▸ hhigh; omega⟩
    have hend_le : distBlockEnd d l ≤ n :=
      hd ▸ distBlockEnd_last d ▸ distBlockEnd_mono d (Fin.le_last l)
    rw [distBlockEnd_eq_add] at hend_le
    have hl_le : (l : ℕ) ≤ s := Nat.lt_succ_iff.1 l.isLt
    dsimp only [blockOffset]
    have hmul : s * distBlockStart d l + s * d l ≤ s * n := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left s hend_le
    have hsn : s * (n + 1) = s * n + s := mul_add_one s n
    omega
  · simp only [reassembleVertX, hr, ↓reduceDIte, le_rfl]

/-- Reassemble a `FussDyckPath s (n + 1)` from a distance tuple `d` with `∑ l, d l = n` and a
family of subpaths `sub l : FussDyckPath s (d l)`. -/
def ofLastTouchpointSubpaths {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) : FussDyckPath s (n + 1) :=
  FussDyckPath.ofVertX (reassembleVertX d hd sub) (reassembleVertX_mono d hd sub)
    (reassembleVertX_low d hd sub) (reassembleVertX_high d hd sub)

@[simp]
theorem vertX_ofLastTouchpointSubpaths {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n)
    (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) (r : Fin (n + 1)) :
    (ofLastTouchpointSubpaths d hd sub).vertX r = reassembleVertX d hd sub r :=
  FussDyckPath.vertX_ofVertX _ _ _ _ r

private lemma lastTouchpointY_ofLastTouchpointSubpaths {s n : ℕ} (d : Fin (s + 1) → ℕ)
    (hd : ∑ l, d l = n) (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) (l : Fin s) :
    (lastTouchpointY (ofLastTouchpointSubpaths d hd sub) l : ℕ) = distBlockEnd d l.castSucc := by
  have heq_y : lastTouchpointY (ofLastTouchpointSubpaths d hd sub) l =
      ⟨distBlockEnd d l.castSucc, Nat.lt_succ_of_le
        (hd ▸ distBlockEnd_last d ▸ distBlockEnd_mono d (Fin.le_last l.castSucc))⟩ := by
    apply le_antisymm
    · by_contra! hgt
      have hgt_nat : distBlockEnd d l.castSucc <
          (lastTouchpointY (ofLastTouchpointSubpaths d hd sub) l : ℕ) := Fin.lt_def.1 hgt
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
        (lastTouchpointY (ofLastTouchpointSubpaths d hd sub) l : ℕ) ≠ 0)
      rw [Nat.succ_eq_add_one] at hm_eq
      have hm_lt_n : m < n := by
        have := (lastTouchpointY (ofLastTouchpointSubpaths d hd sub) l).isLt; omega
      have hv_last := visitsShiftedLineAt_lastTouchpointY (ofLastTouchpointSubpaths d hd sub) l
      have hy_eq : lastTouchpointY (ofLastTouchpointSubpaths d hd sub) l =
          ⟨m + 1, Nat.succ_lt_succ hm_lt_n⟩ := Fin.ext hm_eq
      rw [hy_eq, visitsShiftedLineAt_succ_iff _ l m hm_lt_n] at hv_last
      set lm := blockOfIdx d hd ⟨m, hm_lt_n⟩
      have hlow_m : distBlockStart d lm ≤ m := distBlockStart_blockOfIdx_le d hd ⟨m, hm_lt_n⟩
      have hhigh_m : m < distBlockEnd d lm := lt_distBlockEnd_blockOfIdx d hd ⟨m, hm_lt_n⟩
      have hlm_gt : l.castSucc < lm := by
        by_contra! hle_m
        have hend_m : distBlockEnd d lm ≤ distBlockEnd d l.castSucc := distBlockEnd_mono d hle_m
        omega
      have hsub_m : s * (m - distBlockStart d lm + 1) ≤
          (sub lm).vertX ⟨m - distBlockStart d lm, by
            have hhigh_m' := distBlockEnd_eq_add d lm ▸ hhigh_m; omega⟩ :=
        (sub lm).mul_succ_le_vertX ⟨m - distBlockStart d lm, by
          have hhigh_m' := distBlockEnd_eq_add d lm ▸ hhigh_m; omega⟩
      have hvx_m : (ofLastTouchpointSubpaths d hd sub).vertX ⟨m, Nat.lt_succ_of_lt hm_lt_n⟩ =
          blockOffset s (distBlockStart d lm) lm +
            (sub lm).vertX ⟨m - distBlockStart d lm, by
              have hhigh_m' := distBlockEnd_eq_add d lm ▸ hhigh_m; omega⟩ := by
        rw [vertX_ofLastTouchpointSubpaths]
        exact reassembleVertX_eq_of_mem_block d hd sub ⟨m, Nat.lt_succ_of_lt hm_lt_n⟩ hlow_m hhigh_m
      have hlm_val : (l : ℕ) + 1 ≤ (lm : ℕ) := Fin.lt_def.1 hlm_gt
      dsimp only [blockOffset] at hvx_m
      have hmul_m : s * (m + 1) =
          s * distBlockStart d lm + s * (m - distBlockStart d lm + 1) := by
        rw [← mul_add]; congr 1; omega
      omega
    · have h0 : distBlockEnd d l.castSucc = 0 ∨ ∃ m, distBlockEnd d l.castSucc = m + 1 := by
        rcases distBlockEnd d l.castSucc with _ | m
        · exact Or.inl rfl
        · exact Or.inr ⟨m, rfl⟩
      rcases h0 with hzero | ⟨m, hm_eq⟩
      · exact Fin.le_def.2 (by dsimp; omega)
      · have hm_lt : m < n := by
          have hle_n : distBlockEnd d l.castSucc ≤ n :=
            hd ▸ distBlockEnd_last d ▸ distBlockEnd_mono d (Fin.le_last l.castSucc)
          omega
        refine le_lastTouchpointY_of_visits _ l ?_
        have hy_eq : (⟨distBlockEnd d l.castSucc, Nat.lt_succ_of_le
            (hd ▸ distBlockEnd_last d ▸ distBlockEnd_mono d (Fin.le_last l.castSucc))⟩ :
            Fin (n + 1)) = ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := Fin.ext hm_eq
        rw [hy_eq, visitsShiftedLineAt_succ_iff _ l m hm_lt]
        set lm := blockOfIdx d hd ⟨m, hm_lt⟩
        have hlow_m : distBlockStart d lm ≤ m := distBlockStart_blockOfIdx_le d hd ⟨m, hm_lt⟩
        have hhigh_m : m < distBlockEnd d lm := lt_distBlockEnd_blockOfIdx d hd ⟨m, hm_lt⟩
        have hlm_le : lm ≤ l.castSucc := by
          by_contra! hgt_m
          have hstart_m : distBlockEnd d l.castSucc ≤ distBlockStart d lm := by
            have hgt' : l.castSucc < lm := hgt_m
            generalize hblk : lm = lm' at hgt' ⊢
            induction lm' using Fin.cases with
            | zero => exact absurd hgt' (Fin.not_lt_zero _)
            | succ j =>
              rw [← distBlockEnd_castSucc]
              exact distBlockEnd_mono d (Fin.le_castSucc_iff.2 hgt')
          omega
        have hsub_m := (sub lm).vertX_le ⟨m - distBlockStart d lm, by
          have hhigh_m' := distBlockEnd_eq_add d lm ▸ hhigh_m; omega⟩
        have hvx_m : (ofLastTouchpointSubpaths d hd sub).vertX ⟨m, Nat.lt_succ_of_lt hm_lt⟩ =
            blockOffset s (distBlockStart d lm) lm +
              (sub lm).vertX ⟨m - distBlockStart d lm, by
                have hhigh_m' := distBlockEnd_eq_add d lm ▸ hhigh_m; omega⟩ := by
          rw [vertX_ofLastTouchpointSubpaths]
          exact reassembleVertX_eq_of_mem_block d hd sub ⟨m, Nat.lt_succ_of_lt hm_lt⟩ hlow_m hhigh_m
        rw [hvx_m]
        have hend_lm : distBlockEnd d lm ≤ m + 1 := hm_eq ▸ distBlockEnd_mono d hlm_le
        rw [distBlockEnd_eq_add] at hend_lm
        have hlm_val : (lm : ℕ) ≤ (l : ℕ) := Fin.le_def.1 hlm_le
        dsimp only [blockOffset]
        have hmul_m : s * distBlockStart d lm + s * d lm ≤ s * (m + 1) := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left s hend_lm
        omega
  exact congrArg Fin.val heq_y

theorem pathDistances_ofLastTouchpointSubpaths {s n : ℕ} (d : Fin (s + 1) → ℕ)
    (hd : ∑ l, d l = n) (sub : ∀ l : Fin (s + 1), FussDyckPath s (d l)) :
    pathDistances (ofLastTouchpointSubpaths d hd sub) = d := by
  have hext : ∀ l : Fin (s + 1), pathTypeExt (ofLastTouchpointSubpaths d hd sub) l =
      distBlockEnd d l := by
    intro l
    induction l using Fin.lastCases with
    | last => rw [pathTypeExt_last, distBlockEnd_last, hd]
    | cast j =>
      rw [pathTypeExt_castSucc]
      exact lastTouchpointY_ofLastTouchpointSubpaths d hd sub j
  have hstart : ∀ l : Fin (s + 1), blockStart (ofLastTouchpointSubpaths d hd sub) l =
      distBlockStart d l := by
    intro l
    induction l using Fin.cases with
    | zero => rw [blockStart_zero, distBlockStart_zero]
    | succ j => rw [blockStart_succ, hext, distBlockEnd_castSucc]
  ext l
  rw [pathDistances, hext, hstart, distBlockEnd_eq_add, Nat.add_sub_cancel_left]

theorem ofLastTouchpointSubpaths_lastTouchpointSubpaths {s n : ℕ}
    (P : FussDyckPath s (n + 1)) :
    ofLastTouchpointSubpaths (pathDistances P) (sum_pathDistances P)
      (lastTouchpointSubpath P) = P := by
  refine FussDyckPath.ext_vertX fun r ↦ ?_
  rw [vertX_ofLastTouchpointSubpaths]
  by_cases hr : (r : ℕ) < n
  · set l := blockOfIdx (pathDistances P) (sum_pathDistances P) ⟨r, hr⟩
    have hlow : distBlockStart (pathDistances P) l ≤ (r : ℕ) :=
      distBlockStart_blockOfIdx_le (pathDistances P) (sum_pathDistances P) ⟨r, hr⟩
    have hhigh : (r : ℕ) < distBlockEnd (pathDistances P) l :=
      lt_distBlockEnd_blockOfIdx (pathDistances P) (sum_pathDistances P) ⟨r, hr⟩
    rw [reassembleVertX_eq_of_mem_block (pathDistances P) (sum_pathDistances P)
      (lastTouchpointSubpath P) r hlow hhigh, vertX_lastTouchpointSubpath]
    have hstart : distBlockStart (pathDistances P) l = blockStart P l :=
      distBlockStart_eq_blockStart P l
    have hidx : (⟨blockStart P l + ((r : ℕ) - distBlockStart (pathDistances P) l), by
        have h1 := blockStart_add_pathDistances P l
        have h2 := pathTypeExt_le_n P l
        have hhigh' := distBlockEnd_eq_add (pathDistances P) l ▸ hhigh; omega⟩ : Fin (n + 1)) = r :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    have hoff := offset_add_mul_succ_le_vertX P l ⟨(r : ℕ) - distBlockStart (pathDistances P) l, by
      have hhigh' := distBlockEnd_eq_add (pathDistances P) l ▸ hhigh; omega⟩
    rw [hidx] at hoff
    rw [hstart]
    omega
  · simp only [reassembleVertX, hr, ↓reduceDIte]
    have hrn : r = Fin.last n := Fin.ext (by dsimp; have := r.isLt; omega)
    subst hrn
    have h1 := P.mul_succ_le_vertX (Fin.last n)
    have h2 := P.vertX_le (Fin.last n)
    simp only [Fin.val_last] at h1 h2
    omega

/-- Cast a `FussDyckPath s a` along a length equality `a = b`. -/
def castFussDyckPath {s a b : ℕ} (h : a = b) (P : FussDyckPath s a) :
    FussDyckPath s b :=
  h ▸ P

@[simp]
theorem castFussDyckPath_rfl {s a : ℕ} (P : FussDyckPath s a) :
    castFussDyckPath rfl P = P := rfl

private lemma area_castFussDyckPath {s a b : ℕ} (h : a = b) (P : FussDyckPath s a) :
    (castFussDyckPath h P).area = P.area := by
  subst h; rfl

private lemma vertX_castFussDyckPath {s a b : ℕ} (h : a = b) (Q : FussDyckPath s a) (j : Fin b) :
    (castFussDyckPath h Q).vertX j = Q.vertX ⟨(j : ℕ), h ▸ j.isLt⟩ := by
  subst h; rfl

/-- **Paths of a Given Type (`lem:type_count`)**: for any distance tuple `d : Fin (s + 1) → ℕ`
summing to `n`, decomposing a path `P ∈ D^s_{n+1}` of distance type `d` into its `s + 1`
segments `(P_0, ..., P_s)` defines a bijection onto `∀ l : Fin (s + 1), FussDyckPath s (d l)`. -/
def lastTouchpointTypeEquiv {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n) :
    {P : FussDyckPath s (n + 1) // pathDistances P = d} ≃
      ∀ l : Fin (s + 1), FussDyckPath s (d l) where
  toFun P l := castFussDyckPath (congrFun P.2 l) (lastTouchpointSubpath P.1 l)
  invFun sub := ⟨ofLastTouchpointSubpaths d hd sub, pathDistances_ofLastTouchpointSubpaths d hd sub⟩
  left_inv P := by
    rcases P with ⟨P, rfl⟩
    exact Subtype.ext (ofLastTouchpointSubpaths_lastTouchpointSubpaths P)
  right_inv sub := by
    funext l
    let P' := ofLastTouchpointSubpaths d hd sub
    have hd_eq : pathDistances P' = d := pathDistances_ofLastTouchpointSubpaths d hd sub
    refine FussDyckPath.ext_vertX fun j ↦ ?_
    change (castFussDyckPath (congrFun hd_eq l) (lastTouchpointSubpath P' l)).vertX j =
      (sub l).vertX j
    rw [vertX_castFussDyckPath, vertX_lastTouchpointSubpath]
    have hs_eq : blockStart P' l = distBlockStart d l :=
      (distBlockStart_eq_blockStart P' l).symm.trans (congrFun (congrArg distBlockStart hd_eq) l)
    have hr_lt : distBlockStart d l + (j : ℕ) < n := by
      have hm : distBlockEnd d l ≤ distBlockEnd d (Fin.last s) :=
        distBlockEnd_mono d (Fin.le_last l)
      rw [distBlockEnd_last, hd, distBlockEnd_eq_add] at hm
      have hj := j.isLt; omega
    have hidx :
        (⟨blockStart P' l + (j : ℕ), by
          have h1 := blockStart_add_pathDistances P' l
          have h2 := pathTypeExt_le_n P' l
          have hj := j.isLt; omega⟩ : Fin (n + 1)) =
        ⟨distBlockStart d l + (j : ℕ), Nat.lt_succ_of_lt hr_lt⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx, hs_eq]
    change P'.vertX ⟨distBlockStart d l + (j : ℕ), Nat.lt_succ_of_lt hr_lt⟩ -
        blockOffset s (distBlockStart d l) l = (sub l).vertX j
    rw [vertX_ofLastTouchpointSubpaths]
    have hlow : distBlockStart d l ≤ distBlockStart d l + (j : ℕ) := Nat.le_add_right _ _
    have hhigh : distBlockStart d l + (j : ℕ) < distBlockEnd d l := by
      rw [distBlockEnd_eq_add]; have hj := j.isLt; omega
    rw [reassembleVertX_eq_of_mem_block d hd sub
      ⟨distBlockStart d l + (j : ℕ), Nat.lt_succ_of_lt hr_lt⟩ hlow hhigh]
    simp only [Nat.add_sub_cancel_left, Fin.eta]

private lemma lastTouchpointTypeEquiv_apply_area {s n : ℕ} (d : Fin (s + 1) → ℕ)
    (hd : ∑ l, d l = n) (P : {P : FussDyckPath s (n + 1) // pathDistances P = d})
    (l : Fin (s + 1)) :
    (lastTouchpointTypeEquiv d hd P l).area = (lastTouchpointSubpath P.1 l).area := by
  exact area_castFussDyckPath _ (lastTouchpointSubpath P.1 l)

/-! ### Weighted type sums (`lem:weighted_type_sum`) and Fuss--Catalan path enumeration -/

private lemma coeff_prod_eq_sum_piAntidiag {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (∏ i ∈ S, f i) =
      ∑ d ∈ Finset.piAntidiag S n, ∏ i ∈ S, PowerSeries.coeff (d i) (f i) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.piAntidiag_empty]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Finset.piAntidiag_insert ha,
      Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ih x.2, Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        have ha_d : d a = 0 := by
          by_contra h0
          exact ha ((Finset.mem_piAntidiag.1 hd).2 a h0)
        rw [Finset.prod_insert ha]
        dsimp only
        simp only [↓reduceIte, ha_d, zero_add]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [hne]
      · intro d₁ hd₁ d₂ hd₂ heq
        ext i
        by_cases hia : i = a
        · subst hia
          have h1 : d₁ i = 0 := by
            by_contra h0; exact ha ((Finset.mem_piAntidiag.1 hd₁).2 i h0)
          have h2 : d₂ i = 0 := by
            by_contra h0; exact ha ((Finset.mem_piAntidiag.1 hd₂).2 i h0)
          rw [h1, h2]
        · simpa [hia] using congrFun heq i
    · intro p hp q hq hpq
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      rcases Finset.mem_image.1 hg1 with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.1 hg2 with ⟨d₂, hd₂, h_eq⟩
      have ha1 : d₁ a = 0 := by by_contra h0; exact ha ((Finset.mem_piAntidiag.1 hd₁).2 a h0)
      have ha2 : d₂ a = 0 := by by_contra h0; exact ha ((Finset.mem_piAntidiag.1 hd₂).2 a h0)
      have hp1 : p.1 = q.1 := by
        have := congrFun h_eq a
        simp only [↓reduceIte, ha1, ha2, zero_add] at this
        exact this.symm
      have hp2 : p.2 = q.2 := by
        have hp_sum := Finset.mem_antidiagonal.1 hp
        have hq_sum := Finset.mem_antidiagonal.1 hq
        omega
      exact hpq (Prod.ext hp1 hp2)

/-- **Weighted Type Sums (`lem:weighted_type_sum`)**: for any sequence `c : ℕ → ℝ` with generating
series `C(z) = PowerSeries.mk c` and any `0 ≤ l ≤ s`,
$$\sum_{d_0 + \dots + d_s = n} \left(\prod_{i \neq l} F^s_{d_i}\right) c_{d_l}
  = [C(z) F(z)^s]_n.$$ -/
theorem sum_piAntidiag_prod_fussCatalan_mul (c : ℕ → ℝ) (s n : ℕ) (l : Fin (s + 1)) :
    (∑ d ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n,
        (∏ i ∈ Finset.univ.erase l, (Nat.fussCatalan s (d i) : ℝ)) * c (d l)) =
      PowerSeries.coeff n
        (PowerSeries.mk c * (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ s) := by
  let F : PowerSeries ℝ := PowerSeries.fussCatalanSeries s
  have hsplit : (Finset.univ : Finset (Fin (s + 1))) =
      insert l (Finset.univ.erase l) := (Finset.insert_erase (Finset.mem_univ l)).symm
  have hnotMem : l ∉ Finset.univ.erase l := Finset.notMem_erase l Finset.univ
  have hcard : (Finset.univ.erase l).card = s := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hpow : (∏ _i ∈ Finset.univ.erase l, F) = F ^ s := by
    rw [Finset.prod_const, hcard]
  have hmul : PowerSeries.mk c * F ^ s =
      ∏ i ∈ (Finset.univ : Finset (Fin (s + 1))), if i = l then PowerSeries.mk c else F := by
    rw [hsplit, Finset.prod_insert hnotMem, ite_eq_left rfl]
    congr 1
    calc
      F ^ s = ∏ _i ∈ Finset.univ.erase l, F := hpow.symm
      _ = ∏ i ∈ Finset.univ.erase l, if i = l then PowerSeries.mk c else F := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [hmul, coeff_prod_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  conv_rhs =>
    rw [hsplit, Finset.prod_insert hnotMem, ite_eq_left rfl, PowerSeries.coeff_mk]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  simp only [F, PowerSeries.fussCatalanSeries_def, PowerSeries.coeff_mk]

/-- Convolution identity $F^s_{n+1} = [F(z)^{s+1}]_n$ expressed via `Finset.piAntidiag`. -/
theorem fussCatalan_succ_eq_sum_piAntidiag (s n : ℕ) :
    (Nat.fussCatalan s (n + 1) : ℝ) =
      ∑ d ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n,
        ∏ i : Fin (s + 1), (Nat.fussCatalan s (d i) : ℝ) := by
  let F : PowerSeries ℝ := PowerSeries.fussCatalanSeries s
  have hF : F = 1 + PowerSeries.X * F ^ (s + 1) :=
    PowerSeries.fussCatalanSeries_eq_one_add_X_mul_pow s
  have hcoeff : PowerSeries.coeff (n + 1) F = PowerSeries.coeff n (F ^ (s + 1)) := by
    conv_lhs => rw [hF]
    simp [PowerSeries.coeff_succ_X_mul]
  have hprod : F ^ (s + 1) = ∏ _i : Fin (s + 1), F := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfc_succ : (Nat.fussCatalan s (n + 1) : ℝ) = PowerSeries.coeff (n + 1) F := by
    simp [F, PowerSeries.fussCatalanSeries_def]
  rw [hfc_succ, hcoeff, hprod, coeff_prod_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [F, PowerSeries.fussCatalanSeries_def]

/-- **Enumeration of `(s * n, n)`-Dyck paths**: `Fintype.card (FussDyckPath s n) = Nat.fussCatalan
s n` for all `s, n ∈ ℕ`. -/
theorem card_fussDyckPath (s n : ℕ) :
    Fintype.card (FussDyckPath s n) = Nat.fussCatalan s n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [Nat.fussCatalan_zero_right]
    · let T := Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n
      have hpart : Fintype.card (FussDyckPath s (n + 1)) =
          ∑ d ∈ T, Fintype.card {P : FussDyckPath s (n + 1) // pathDistances P = d} := by
        rw [← Finset.card_univ]
        have hbi : (Finset.univ : Finset (FussDyckPath s (n + 1))).card =
            ∑ d ∈ T,
              (Finset.univ.filter fun P : FussDyckPath s (n + 1) ↦ pathDistances P = d).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext P
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
            exact ⟨pathDistances P, Finset.mem_piAntidiag.2
              ⟨sum_pathDistances P, fun i _ ↦ Finset.mem_univ i⟩, rfl⟩
          · intro d₁ _ d₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro P hP1 hP2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP1 hP2
            exact hne (hP1.symm.trans hP2)
        rw [hbi]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Fintype.card_subtype]
      have hreal :
          (Fintype.card (FussDyckPath s (n + 1)) : ℝ) = (Nat.fussCatalan s (n + 1) : ℝ) := by
        rw [hpart, fussCatalan_succ_eq_sum_piAntidiag s n, Nat.cast_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_sum : ∑ l, d l = n := (Finset.mem_piAntidiag.1 hd).1
        rw [Fintype.card_congr (lastTouchpointTypeEquiv d hd_sum), Fintype.card_pi]
        simp only [Nat.cast_prod]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hdl_lt : d l < n + 1 := by
          have hle : d l ≤ ∑ i, d i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
          omega
        exact congrArg Nat.cast (ih (d l) hdl_lt)
      exact Nat.cast_injective hreal

/-- **Number of paths of a given distance type (`lem:type_count`)**: for any `d : Fin (s + 1) → ℕ`
with `∑ l, d l = n`, there are `∏ l, Nat.fussCatalan s (d l)` paths in `FussDyckPath s (n + 1)`
with distance type `d`. -/
theorem card_fussDyckPath_of_type {s n : ℕ} (d : Fin (s + 1) → ℕ) (hd : ∑ l, d l = n) :
    Fintype.card {P : FussDyckPath s (n + 1) // pathDistances P = d} =
      ∏ l : Fin (s + 1), Nat.fussCatalan s (d l) := by
  rw [Fintype.card_congr (lastTouchpointTypeEquiv d hd), Fintype.card_pi]
  simp_rw [card_fussDyckPath]

/-! ### Area decomposition and recursive total area formula (`prop:recursive`) -/

/-- **Area decomposition under the last-touchpoint decomposition** (Equation `729`): for every
`P : FussDyckPath s (n + 1)`,
$$\mathrm{area}(P) = \frac{s}{2} + \sum_{l=1}^{s} l \cdot d_l
  + \sum_{l=0}^{s} \mathrm{area}(P_l).$$ -/
theorem area_eq_lastTouchpoint {s n : ℕ} (P : FussDyckPath s (n + 1)) :
    P.area =
      (s : ℝ) / 2 +
        (∑ l : Fin (s + 1), (l : ℝ) * (pathDistances P l : ℝ)) +
        ∑ l : Fin (s + 1), (lastTouchpointSubpath P l).area := by
  rw [P.area_eq_sum_vertX]
  simp_rw [(lastTouchpointSubpath P _).area_eq_sum_vertX]
  have hsplit_top :
      (∑ r : Fin (n + 1), ((P.vertX r : ℝ) - (s : ℝ) * ((r : ℝ) + 1 / 2))) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ (r : ℕ) < n),
          ((P.vertX r : ℝ) - (s : ℝ) * ((r : ℝ) + 1 / 2))) +
        ((P.vertX (Fin.last n) : ℝ) - (s : ℝ) * (((Fin.last n : Fin (n + 1)) : ℝ) + 1 / 2)) := by
    have huniv : (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) (Finset.univ.filter (fun r : Fin (n + 1) ↦ (r : ℕ) < n)) := by
      ext r
      have hr_lt := r.isLt
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
        Fin.val_last, true_iff]
      omega
    have hnotMem : Fin.last n ∉
        Finset.univ.filter (fun r : Fin (n + 1) ↦ (r : ℕ) < n) := by simp
    conv_lhs => rw [huniv, Finset.sum_insert hnotMem, add_comm]
  have hlast_term :
      ((P.vertX (Fin.last n) : ℝ) - (s : ℝ) * (((Fin.last n : Fin (n + 1)) : ℝ) + 1 / 2)) =
        (s : ℝ) / 2 := by
    have h1 := P.mul_succ_le_vertX (Fin.last n)
    have h2 := P.vertX_le (Fin.last n)
    simp only [Fin.val_last] at h1 h2 ⊢
    have hv : P.vertX (Fin.last n) = s * (n + 1) := le_antisymm h2 h1
    rw [hv]; push_cast; ring
  have hblocks :
      (∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ (r : ℕ) < n),
          ((P.vertX r : ℝ) - (s : ℝ) * ((r : ℝ) + 1 / 2))) =
        ∑ l : Fin (s + 1),
          ((l : ℝ) * (pathDistances P l : ℝ) +
            ∑ j : Fin (pathDistances P l),
              (((lastTouchpointSubpath P l).vertX j : ℝ) - (s : ℝ) * ((j : ℝ) + 1 / 2))) := by
    let d := pathDistances P
    have hd := sum_pathDistances P
    let S (l : Fin (s + 1)) : Finset (Fin (n + 1)) :=
      Finset.univ.filter (fun r : Fin (n + 1) ↦
        ∃ hr : (r : ℕ) < n, blockOfIdx d hd ⟨r, hr⟩ = l)
    have hpart : (Finset.univ.filter (fun r : Fin (n + 1) ↦ (r : ℕ) < n)) =
        Finset.univ.biUnion S := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      exact ⟨fun hr ↦ ⟨blockOfIdx d hd ⟨r, hr⟩, hr, rfl⟩, fun ⟨_, hr, _⟩ ↦ hr⟩
    have hdisj : ((Finset.univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint S := by
      intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro r hr1 hr2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      rcases hr1 with ⟨hr, rfl⟩
      rcases hr2 with ⟨_, h2⟩
      exact hne h2
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hbij :
        (∑ r ∈ S l, ((P.vertX r : ℝ) - (s : ℝ) * ((r : ℝ) + 1 / 2))) =
          ∑ j : Fin (pathDistances P l),
            (((lastTouchpointSubpath P l).vertX j : ℝ) -
              (s : ℝ) * ((j : ℝ) + 1 / 2) + (l : ℝ)) := by
      refine Finset.sum_bij (fun r hr ↦
        ⟨(r : ℕ) - blockStart P l, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rcases hr with ⟨hr_lt, hblk⟩
          have hlow : distBlockStart d (blockOfIdx d hd ⟨r, hr_lt⟩) ≤ (r : ℕ) :=
            distBlockStart_blockOfIdx_le d hd ⟨r, hr_lt⟩
          have hhigh : (r : ℕ) < distBlockEnd d (blockOfIdx d hd ⟨r, hr_lt⟩) :=
            lt_distBlockEnd_blockOfIdx d hd ⟨r, hr_lt⟩
          rw [hblk, distBlockStart_eq_blockStart] at hlow
          rw [hblk, distBlockEnd_eq_add, distBlockStart_eq_blockStart] at hhigh
          change (r : ℕ) < blockStart P l + pathDistances P l at hhigh
          omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ h_eq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        rcases hr₁ with ⟨hr₁_lt, rfl⟩
        have hlow1 : distBlockStart d (blockOfIdx d hd ⟨r₁, hr₁_lt⟩) ≤ (r₁ : ℕ) :=
          distBlockStart_blockOfIdx_le d hd ⟨r₁, hr₁_lt⟩
        rw [distBlockStart_eq_blockStart] at hlow1
        rcases hr₂ with ⟨hr₂_lt, hblk₂⟩
        have hlow2 : distBlockStart d (blockOfIdx d hd ⟨r₂, hr₂_lt⟩) ≤ (r₂ : ℕ) :=
          distBlockStart_blockOfIdx_le d hd ⟨r₂, hr₂_lt⟩
        rw [hblk₂, distBlockStart_eq_blockStart] at hlow2
        have hval := congrArg Fin.val h_eq
        dsimp at hval
        exact Fin.ext (by omega)
      · intro j _
        have h1 := blockStart_add_pathDistances P l
        have h2 := pathTypeExt_le_n P l
        have hj := j.isLt
        let r : Fin (n + 1) := ⟨blockStart P l + (j : ℕ), by omega⟩
        have hr_lt : (r : ℕ) < n := by dsimp [r]; omega
        have hblk : blockOfIdx d hd ⟨r, hr_lt⟩ = l :=
          blockOfIdx_eq_of_mem d hd ⟨r, hr_lt⟩
            (by rw [distBlockStart_eq_blockStart]; dsimp [r]; omega)
            (by rw [distBlockEnd_eq_add, distBlockStart_eq_blockStart]; dsimp [r, d]; omega)
        refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr_lt, hblk⟩, ?_⟩
        exact Fin.ext (Nat.add_sub_cancel_left _ _)
      · intro r hr
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨hr_lt, rfl⟩
        set l₀ := blockOfIdx d hd ⟨r, hr_lt⟩
        have hlow : distBlockStart d l₀ ≤ (r : ℕ) :=
          distBlockStart_blockOfIdx_le d hd ⟨r, hr_lt⟩
        have hhigh : (r : ℕ) < distBlockEnd d l₀ := lt_distBlockEnd_blockOfIdx d hd ⟨r, hr_lt⟩
        rw [distBlockStart_eq_blockStart] at hlow
        rw [distBlockEnd_eq_add, distBlockStart_eq_blockStart] at hhigh
        change (r : ℕ) < blockStart P l₀ + pathDistances P l₀ at hhigh
        rw [vertX_lastTouchpointSubpath]
        have hidx : (⟨blockStart P l₀ + ((r : ℕ) - blockStart P l₀), by
            have h1 := blockStart_add_pathDistances P l₀
            have h2 := pathTypeExt_le_n P l₀
            omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp only; omega)
        rw [hidx]
        have hoff := offset_add_mul_succ_le_vertX P l₀
          ⟨(r : ℕ) - blockStart P l₀, by omega⟩
        rw [hidx] at hoff
        have hsub_cast :
            ((P.vertX r - blockOffset s (blockStart P l₀) l₀ : ℕ) : ℝ) =
              (P.vertX r : ℝ) - (blockOffset s (blockStart P l₀) l₀ : ℝ) :=
          Nat.cast_sub (le_trans (Nat.le_add_right _ _) hoff)
        rw [hsub_cast]
        dsimp only [blockOffset]
        have hr_cast :
            ((r : ℕ) : ℝ) = (blockStart P l₀ : ℝ) + (((r : ℕ) - blockStart P l₀ : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hlow).symm
        push_cast
        rw [hr_cast]
        ring
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm (pathDistances P l : ℝ) (l : ℝ), add_comm]
  rw [hsplit_top, hlast_term, hblocks, Finset.sum_add_distrib]
  ring

/-- **Recursive Area Formula (`prop:recursive`)**: for all `s, n : ℕ` (generalizing `s ≥ 1` in
Proposition 3.2),
$$A^s_{n+1} = \frac{s}{2}[F(z)^{s+1}]_n + \frac{s(s+1)}{2}[z F'(z) F(z)^s]_n
  + (s+1)[A(z) F(z)^s]_n.$$ -/
theorem fussDyckTotalArea_succ (s n : ℕ) :
    fussDyckTotalArea s (n + 1) =
      ((s : ℝ) / 2) *
        PowerSeries.coeff n ((PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ (s + 1)) +
      ((s : ℝ) * ((s : ℝ) + 1) / 2) *
        PowerSeries.coeff n
          (PowerSeries.X *
            PowerSeries.derivative (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) *
            (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ s) +
      ((s : ℝ) + 1) *
        PowerSeries.coeff n
          (PowerSeries.mk (fussDyckTotalArea s) *
            (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ s) := by
  let T := Finset.piAntidiag (Finset.univ : Finset (Fin (s + 1))) n
  let fiber (d : Fin (s + 1) → ℕ) : Finset (FussDyckPath s (n + 1)) :=
    Finset.univ.filter fun P : FussDyckPath s (n + 1) ↦ pathDistances P = d
  have hpart : fussDyckTotalArea s (n + 1) = ∑ d ∈ T, ∑ P ∈ fiber d, P.area := by
    rw [fussDyckTotalArea_def, ← Finset.sum_biUnion]
    · congr 1; ext P
      simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and, true_iff]
      exact ⟨pathDistances P, Finset.mem_piAntidiag.2
        ⟨sum_pathDistances P, fun i _ ↦ Finset.mem_univ i⟩, rfl⟩
    · intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro P hP1 hP2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hP1 hP2
      exact hne (hP1.symm.trans hP2)
  have hdecomp : fussDyckTotalArea s (n + 1) =
      (∑ d ∈ T, ∑ _P ∈ fiber d, ((s : ℝ) / 2)) +
      (∑ d ∈ T, ∑ P ∈ fiber d, ∑ l : Fin (s + 1), (l : ℝ) * (pathDistances P l : ℝ)) +
      (∑ d ∈ T, ∑ P ∈ fiber d, ∑ l : Fin (s + 1), (lastTouchpointSubpath P l).area) := by
    rw [hpart]
    simp_rw [area_eq_lastTouchpoint, Finset.sum_add_distrib]
  -- Term 1: constant `s / 2`
  have hterm1 : (∑ d ∈ T, ∑ _P ∈ fiber d, ((s : ℝ) / 2)) =
      ((s : ℝ) / 2) *
        PowerSeries.coeff n ((PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ (s + 1)) := by
    have huniv : (∑ d ∈ T, ∑ _P ∈ fiber d, ((s : ℝ) / 2)) =
        ∑ _P : FussDyckPath s (n + 1), ((s : ℝ) / 2) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext P
        simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and]
        exact iff_true_intro ⟨pathDistances P, Finset.mem_piAntidiag.2
          ⟨sum_pathDistances P, fun i _ ↦ Finset.mem_univ i⟩, rfl⟩
      · intro d₁ _ d₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro P hP1 hP2
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hP1 hP2
        exact hne (hP1.symm.trans hP2)
    have hfc_succ : (Nat.fussCatalan s (n + 1) : ℝ) =
        PowerSeries.coeff (n + 1) (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) := by
      simp [PowerSeries.fussCatalanSeries_def]
    rw [huniv, Finset.sum_const, Finset.card_univ, card_fussDyckPath, nsmul_eq_mul, mul_comm,
      hfc_succ]
    congr 1
    have hF : (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) =
        1 + PowerSeries.X * (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ (s + 1) :=
      PowerSeries.fussCatalanSeries_eq_one_add_X_mul_pow s
    conv_lhs => rw [hF]
    simp [PowerSeries.coeff_succ_X_mul]
  -- Term 2: parallelogram sum
  have hterm2 :
      (∑ d ∈ T, ∑ P ∈ fiber d, ∑ l : Fin (s + 1), (l : ℝ) * (pathDistances P l : ℝ)) =
        ((s : ℝ) * ((s : ℝ) + 1) / 2) *
          PowerSeries.coeff n
            (PowerSeries.X *
              PowerSeries.derivative (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) *
              (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ s) := by
    have hswap :
        (∑ d ∈ T, ∑ P ∈ fiber d, ∑ l : Fin (s + 1), (l : ℝ) * (pathDistances P l : ℝ)) =
          ∑ l : Fin (s + 1), (l : ℝ) *
            ∑ d ∈ T, (∏ i ∈ Finset.univ.erase l, (Nat.fussCatalan s (d i) : ℝ)) *
              ((d l : ℝ) * (Nat.fussCatalan s (d l) : ℝ)) := by
      calc
        (∑ d ∈ T, ∑ P ∈ fiber d, ∑ l : Fin (s + 1), (l : ℝ) * (pathDistances P l : ℝ))
            = ∑ d ∈ T, ∑ l : Fin (s + 1), ∑ P ∈ fiber d, (l : ℝ) * (pathDistances P l : ℝ) := by
                refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
        _ = ∑ l : Fin (s + 1), ∑ d ∈ T, ∑ P ∈ fiber d, (l : ℝ) * (pathDistances P l : ℝ) :=
              Finset.sum_comm
        _ = ∑ l : Fin (s + 1), (l : ℝ) *
              ∑ d ∈ T, (∏ i ∈ Finset.univ.erase l, (Nat.fussCatalan s (d i) : ℝ)) *
                ((d l : ℝ) * (Nat.fussCatalan s (d l) : ℝ)) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              have hd_sum : ∑ i, d i = n := (Finset.mem_piAntidiag.1 hd).1
              have hinner : (∑ P ∈ fiber d, (l : ℝ) * (pathDistances P l : ℝ)) =
                  ((fiber d).card : ℝ) * ((l : ℝ) * (d l : ℝ)) := by
                have hconst : ∀ P ∈ fiber d,
                    (l : ℝ) * (pathDistances P l : ℝ) = (l : ℝ) * (d l : ℝ) := by
                  intro P hP
                  rw [(Finset.mem_filter.1 hP).2]
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
              rw [hinner]
              have hcard :
                  ((fiber d).card : ℝ) = ∏ i : Fin (s + 1), (Nat.fussCatalan s (d i) : ℝ) := by
                have hc : (fiber d).card =
                    Fintype.card {P : FussDyckPath s (n + 1) // pathDistances P = d} :=
                  (Fintype.card_subtype _).symm
                rw [hc, card_fussDyckPath_of_type d hd_sum, Nat.cast_prod]
              rw [hcard, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
              ring
    have hderiv_series :
        PowerSeries.mk (fun m ↦ (m : ℝ) * (Nat.fussCatalan s m : ℝ)) =
          PowerSeries.X *
            PowerSeries.derivative (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) := by
      ext m
      rcases m with _ | m
      · simp
      · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.fussCatalanSeries_def]
        push_cast; ring
    rw [hswap]
    have hterm2_each : ∀ l : Fin (s + 1),
        (∑ d ∈ T, (∏ i ∈ Finset.univ.erase l, (Nat.fussCatalan s (d i) : ℝ)) *
          ((d l : ℝ) * (Nat.fussCatalan s (d l) : ℝ))) =
        PowerSeries.coeff n
          (PowerSeries.X *
            PowerSeries.derivative (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) *
            (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ s) := by
      intro l
      rw [← hderiv_series]
      exact sum_piAntidiag_prod_fussCatalan_mul
        (fun m ↦ (m : ℝ) * (Nat.fussCatalan s m : ℝ)) s n l
    simp_rw [hterm2_each, ← Finset.sum_mul]
    congr 1
    have hsum_range : ∀ k : ℕ, 2 * ∑ i ∈ Finset.range (k + 1), i = k * (k + 1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith
    have hnat : 2 * ∑ l : Fin (s + 1), (l : ℕ) = s * (s + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) (s + 1)]
      exact hsum_range s
    have hreal : 2 * ∑ l : Fin (s + 1), (l : ℝ) = (s : ℝ) * ((s : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  -- Term 3: recursive subpath area sum
  have hterm3 :
      (∑ d ∈ T, ∑ P ∈ fiber d, ∑ l : Fin (s + 1), (lastTouchpointSubpath P l).area) =
        ((s : ℝ) + 1) *
          PowerSeries.coeff n
            (PowerSeries.mk (fussDyckTotalArea s) *
              (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ s) := by
    have hswap :
        (∑ d ∈ T, ∑ P ∈ fiber d, ∑ l : Fin (s + 1), (lastTouchpointSubpath P l).area) =
          ∑ l : Fin (s + 1),
            ∑ d ∈ T, (∏ i ∈ Finset.univ.erase l, (Nat.fussCatalan s (d i) : ℝ)) *
              fussDyckTotalArea s (d l) := by
      calc
        (∑ d ∈ T, ∑ P ∈ fiber d, ∑ l : Fin (s + 1), (lastTouchpointSubpath P l).area)
            = ∑ d ∈ T, ∑ l : Fin (s + 1), ∑ P ∈ fiber d, (lastTouchpointSubpath P l).area := by
                refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
        _ = ∑ l : Fin (s + 1), ∑ d ∈ T, ∑ P ∈ fiber d, (lastTouchpointSubpath P l).area :=
              Finset.sum_comm
        _ = ∑ l : Fin (s + 1),
              ∑ d ∈ T, (∏ i ∈ Finset.univ.erase l, (Nat.fussCatalan s (d i) : ℝ)) *
                fussDyckTotalArea s (d l) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              have hd_sum : ∑ i, d i = n := (Finset.mem_piAntidiag.1 hd).1
              have hbij :
                  (∑ P ∈ fiber d, (lastTouchpointSubpath P l).area) =
                    ∑ sub : ∀ i : Fin (s + 1), FussDyckPath s (d i), (sub l).area := by
                have hsub_sum :
                    (∑ P ∈ fiber d, (lastTouchpointSubpath P l).area) =
                      ∑ P : {P : FussDyckPath s (n + 1) // pathDistances P = d},
                        (lastTouchpointSubpath P.1 l).area :=
                  Finset.sum_subtype (fiber d)
                    (fun P ↦ by simp [fiber])
                    (fun P ↦ (lastTouchpointSubpath P l).area)
                rw [hsub_sum]
                exact Fintype.sum_equiv (lastTouchpointTypeEquiv d hd_sum)
                  (fun P ↦ (lastTouchpointSubpath P.1 l).area)
                  (fun sub ↦ (sub l).area)
                  (fun P ↦ (lastTouchpointTypeEquiv_apply_area d hd_sum P l).symm)
              rw [hbij]
              have hsplit_pi :
                  (∑ sub : ∀ i : Fin (s + 1), FussDyckPath s (d i), (sub l).area) =
                    (∏ i ∈ Finset.univ.erase l, Fintype.card (FussDyckPath s (d i))) *
                      ∑ P₀ : FussDyckPath s (d l), P₀.area := by
                let equivSplit := Equiv.piSplitAt l (fun i : Fin (s + 1) ↦ FussDyckPath s (d i))
                have hsum_eq := Fintype.sum_equiv equivSplit (fun sub ↦ (sub l).area)
                  (fun p ↦ p.1.area) (fun _ ↦ rfl)
                rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_comm]
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
                congr 1
                exact congrArg Nat.cast
                  (Finset.prod_subtype (Finset.univ.erase l)
                    (fun _ ↦ ⟨Finset.ne_of_mem_erase,
                      fun h ↦ Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩⟩)
                    (fun i ↦ Fintype.card (FussDyckPath s (d i)))).symm
              rw [hsplit_pi, Nat.cast_prod, fussDyckTotalArea_def]
              refine congrArg (· * ∑ P₀ : FussDyckPath s (d l), P₀.area) ?_
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [card_fussDyckPath]
    rw [hswap]
    have hterm3_each : ∀ l : Fin (s + 1),
        (∑ d ∈ T, (∏ i ∈ Finset.univ.erase l, (Nat.fussCatalan s (d i) : ℝ)) *
          fussDyckTotalArea s (d l)) =
        PowerSeries.coeff n
          (PowerSeries.mk (fussDyckTotalArea s) *
            (PowerSeries.fussCatalanSeries s : PowerSeries ℝ) ^ s) := fun l ↦
      sum_piAntidiag_prod_fussCatalan_mul (fussDyckTotalArea s) s n l
    simp_rw [hterm3_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  rw [hdecomp, hterm1, hterm2, hterm3]

end Papers.arxiv_2610_07671
