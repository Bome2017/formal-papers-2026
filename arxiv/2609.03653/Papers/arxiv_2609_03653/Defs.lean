module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Analysis.Prestarlike.StieltjesClass
public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Shared Definitions and API for Multiple Star Polylogarithms

This module provides the foundational definitions and basic algebraic/order API for Jiangtao Li's
paper *The derived set of multiple star polylogarithms* (`arXiv:2609.03653`):

* Complex domains: `halfPlaneD` ($\mathcal{D}$), `slitOne` ($\Lambda$), `unitDiscU`
  ($\mathcal{U}$), `closedUnitDisc` ($\overline{\mathcal{U}}$), `unitCircleSet` ($S^1$),
  `rightHalfPlaneH` ($\mathcal{H}$), and `openRightHalfPlaneHo` ($\mathcal{H}^o$).
* Finite positive multi-indices (`List ℕ+`) and infinite positive multi-indices (`ℕ → ℕ+`),
  admissible infinite zeta-star indices `admInfSet` ($\mathcal{T}$), boundary pairs `tildeSTSet`
  ($\widetilde{\mathcal{ST}}$), prefixes `infPrefix`, partial sums `finPartialSum` /
  `infPartialSum`, and the reverse-lexicographic orders `revLexFinite` and `revLexInf`.
* Nested finite harmonic sums `nestedHarmonicS`, shifted power-series coefficients `coeffA` and
  `infCoeffA`, boundary partial sums `partialStarSum`, iterated cube integrals `cubeIntegral` and
  shifted/unshifted polylogarithms `finH`, `infH`, `finLi`, `infLi`, `finF`, `infF`.
* Integral operators `MOp`, `COp`, Hausdorff–Stieltjes densities `sigmaDensity`, binary coordinate
  `binaryCoord` ($\beta$), and the cyclotomic star family `cyclotomicStarSet` ($\mathcal{C}^\star$).

## Source correspondence

Corresponds to the shared notation and definitions in Sections 1–6 of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators

namespace Papers.arxiv_2609_03653

/-! ### Complex Domains -/

section Domains

/-- The open left half-plane $\mathcal{D} = \{z \in \mathbb{C} \mid \mathrm{Re}\, z < 1\}$. -/
def halfPlaneD : Set ℂ := {z : ℂ | z.re < 1}

theorem halfPlaneD_def : halfPlaneD = {z : ℂ | z.re < 1} := by rw [halfPlaneD]

@[simp, grind =]
theorem mem_halfPlaneD_iff {z : ℂ} : z ∈ halfPlaneD ↔ z.re < 1 := by
  rw [halfPlaneD_def, mem_ofPred_eq]

/-- The cut plane $\Lambda = \mathbb{C} \setminus [1, +\infty) =
\{z \in \mathbb{C} \mid \mathrm{Im}\, z \neq 0 \lor \mathrm{Re}\, z < 1\}$. -/
def slitOne : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ z.re < 1}

theorem slitOne_def : slitOne = {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := by rw [slitOne]

@[simp, grind =]
theorem mem_slitOne_iff {z : ℂ} : z ∈ slitOne ↔ z.im ≠ 0 ∨ z.re < 1 := by
  rw [slitOne_def, mem_ofPred_eq]

theorem slitOne_eq_compl_Ici : slitOne = {z : ℂ | 1 ≤ z.re ∧ z.im = 0}ᶜ := by
  ext z
  simp only [mem_slitOne_iff, mem_compl_iff, mem_ofPred_eq, not_and]
  constructor
  · rintro (him | hre) h1
    · exact him
    · exact absurd hre (not_lt.mpr h1)
  · intro h
    rcases lt_or_ge z.re 1 with hlt | hge
    · exact Or.inr hlt
    · exact Or.inl (h hge)

theorem isOpen_halfPlaneD : IsOpen halfPlaneD := by
  rw [halfPlaneD_def]
  exact isOpen_lt Complex.continuous_re continuous_const

theorem isOpen_slitOne : IsOpen slitOne := by
  rw [slitOne_def]
  exact (isOpen_ne.preimage Complex.continuous_im).union
    (isOpen_lt Complex.continuous_re continuous_const)

theorem halfPlaneD_subset_slitOne : halfPlaneD ⊆ slitOne := fun _ hz ↦
  mem_slitOne_iff.mpr (Or.inr (mem_halfPlaneD_iff.mp hz))

/-- The open unit disc $\mathcal{U} = \{u \in \mathbb{C} \mid \|u\| < 1\}$. -/
def unitDiscU : Set ℂ := Metric.ball (0 : ℂ) 1

theorem unitDiscU_def : unitDiscU = Metric.ball (0 : ℂ) 1 := by rw [unitDiscU]

@[simp, grind =]
theorem mem_unitDiscU_iff {z : ℂ} : z ∈ unitDiscU ↔ ‖z‖ < 1 := by
  simp [unitDiscU_def, Metric.mem_ball, dist_zero_right]

/-- The closed unit disc $\overline{\mathcal{U}} = \{u \in \mathbb{C} \mid \|u\| \le 1\}$. -/
def closedUnitDisc : Set ℂ := Metric.closedBall (0 : ℂ) 1

theorem closedUnitDisc_def : closedUnitDisc = Metric.closedBall (0 : ℂ) 1 := by
  rw [closedUnitDisc]

@[simp, grind =]
theorem mem_closedUnitDisc_iff {z : ℂ} : z ∈ closedUnitDisc ↔ ‖z‖ ≤ 1 := by
  simp [closedUnitDisc_def, Metric.mem_closedBall, dist_zero_right]

/-- The unit circle $S^1 = \{z \in \mathbb{C} \mid \|z\| = 1\}$. -/
def unitCircleSet : Set ℂ := {z : ℂ | ‖z‖ = 1}

theorem unitCircleSet_def : unitCircleSet = {z : ℂ | ‖z‖ = 1} := by rw [unitCircleSet]

@[simp, grind =]
theorem mem_unitCircleSet_iff {z : ℂ} : z ∈ unitCircleSet ↔ ‖z‖ = 1 := by
  rw [unitCircleSet_def, mem_ofPred_eq]

/-- The closed right half-plane
$\mathcal{H} = \{w \in \mathbb{C} \mid \frac{1}{2} \le \mathrm{Re}\, w\}$. -/
def rightHalfPlaneH : Set ℂ := {w : ℂ | (1 / 2 : ℝ) ≤ w.re}

theorem rightHalfPlaneH_def : rightHalfPlaneH = {w : ℂ | (1 / 2 : ℝ) ≤ w.re} := by
  rw [rightHalfPlaneH]

@[simp, grind =]
theorem mem_rightHalfPlaneH_iff {w : ℂ} : w ∈ rightHalfPlaneH ↔ (1 / 2 : ℝ) ≤ w.re := by
  rw [rightHalfPlaneH_def, mem_ofPred_eq]

/-- The open right half-plane
$\mathcal{H}^o = \{w \in \mathbb{C} \mid \frac{1}{2} < \mathrm{Re}\, w\}$. -/
def openRightHalfPlaneHo : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < w.re}

theorem openRightHalfPlaneHo_def : openRightHalfPlaneHo = {w : ℂ | (1 / 2 : ℝ) < w.re} := by
  rw [openRightHalfPlaneHo]

@[simp, grind =]
theorem mem_openRightHalfPlaneHo_iff {w : ℂ} : w ∈ openRightHalfPlaneHo ↔ (1 / 2 : ℝ) < w.re := by
  rw [openRightHalfPlaneHo_def, mem_ofPred_eq]

theorem unitDiscU_subset_halfPlaneD : unitDiscU ⊆ halfPlaneD := fun z hz ↦ by
  rw [mem_unitDiscU_iff] at hz
  rw [mem_halfPlaneD_iff]
  exact (Complex.re_le_norm z).trans_lt hz

theorem unitCircleSet_sub_one_subset_halfPlaneD : unitCircleSet \ {1} ⊆ halfPlaneD := by
  rintro z ⟨hz1, hzne⟩
  rw [mem_unitCircleSet_iff] at hz1
  rw [mem_halfPlaneD_iff]
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz1.le
  refine lt_of_le_of_ne hre fun hEq ↦ hzne ?_
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz1]; norm_num
  rw [Complex.normSq_apply, hEq, one_mul] at hns
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hEq him

theorem isOpen_openRightHalfPlaneHo : IsOpen openRightHalfPlaneHo := by
  rw [openRightHalfPlaneHo_def]
  exact isOpen_lt continuous_const Complex.continuous_re

theorem isClosed_rightHalfPlaneH : IsClosed rightHalfPlaneH := by
  rw [rightHalfPlaneH_def]
  exact isClosed_le continuous_const Complex.continuous_re

theorem openRightHalfPlaneHo_subset_rightHalfPlaneH : openRightHalfPlaneHo ⊆ rightHalfPlaneH :=
  fun _ hw ↦ mem_rightHalfPlaneH_iff.mpr (le_of_lt (mem_openRightHalfPlaneHo_iff.mp hw))

end Domains

/-! ### Finite and Infinite Index Sets and Order -/

section IndicesAndOrder

/-- The exceptional infinite index $(2, 1, 1, \ldots) \in (\mathbb{Z}^+)^\infty$. -/
def twoOnesInf : ℕ → ℕ+ := fun j ↦ if j = 0 then ⟨2, by decide⟩ else 1

theorem twoOnesInf_def : twoOnesInf = fun j ↦ if j = 0 then ⟨2, by decide⟩ else 1 := by
  funext j
  simp [twoOnesInf]

@[simp, grind =]
theorem twoOnesInf_zero : twoOnesInf 0 = ⟨2, by decide⟩ := by rw [twoOnesInf_def]; simp

@[simp, grind =]
theorem twoOnesInf_succ (j : ℕ) : twoOnesInf (j + 1) = 1 := by rw [twoOnesInf_def]; simp

/-- The admissible infinite zeta-star index set $\mathcal{T} =
\{\mathbf{k} \in (\mathbb{Z}^+)^\infty \mid k_1 \ge 2 \text{ and }
\mathbf{k} \neq (2, \{1\}^\infty)\}$. -/
def admInfSet : Set (ℕ → ℕ+) := {k : ℕ → ℕ+ | 2 ≤ (k 0 : ℕ) ∧ k ≠ twoOnesInf}

theorem admInfSet_def : admInfSet = {k : ℕ → ℕ+ | 2 ≤ (k 0 : ℕ) ∧ k ≠ twoOnesInf} := by
  rw [admInfSet]

@[simp, grind =]
theorem mem_admInfSet_iff {k : ℕ → ℕ+} :
    k ∈ admInfSet ↔ 2 ≤ (k 0 : ℕ) ∧ k ≠ twoOnesInf := by
  rw [admInfSet_def, mem_ofPred_eq]

/-- The boundary parameter set $\widetilde{\mathcal{ST}} =
\{(z, \mathbf{k}) \in S^1 \times (\mathbb{Z}^+)^\infty \mid
z = 1 \implies \mathbf{k} \in \mathcal{T}\}$. -/
def tildeSTSet : Set (ℂ × (ℕ → ℕ+)) :=
  {p : ℂ × (ℕ → ℕ+) | p.1 ∈ unitCircleSet ∧ (p.1 = 1 → p.2 ∈ admInfSet)}

theorem tildeSTSet_def :
    tildeSTSet = {p : ℂ × (ℕ → ℕ+) | p.1 ∈ unitCircleSet ∧ (p.1 = 1 → p.2 ∈ admInfSet)} := by
  rw [tildeSTSet]

@[simp, grind =]
theorem mem_tildeSTSet_iff {p : ℂ × (ℕ → ℕ+)} :
    p ∈ tildeSTSet ↔ p.1 ∈ unitCircleSet ∧ (p.1 = 1 → p.2 ∈ admInfSet) := by
  rw [tildeSTSet_def, mem_ofPred_eq]

/-- Length-$r$ finite prefix $(k_0, \ldots, k_{r-1})$ of an infinite positive index `k : ℕ → ℕ+`. -/
def infPrefix (k : ℕ → ℕ+) (r : ℕ) : List ℕ+ := List.ofFn (fun i : Fin r ↦ k i)

theorem infPrefix_def (k : ℕ → ℕ+) (r : ℕ) :
    infPrefix k r = List.ofFn (fun i : Fin r ↦ k i) := by rw [infPrefix]

@[simp, grind =]
theorem infPrefix_zero (k : ℕ → ℕ+) : infPrefix k 0 = [] := by simp [infPrefix_def]

@[simp, grind =]
theorem infPrefix_length (k : ℕ → ℕ+) (r : ℕ) : (infPrefix k r).length = r := by
  simp [infPrefix_def]

@[simp, grind =]
theorem infPrefix_getElem (k : ℕ → ℕ+) (r : ℕ) (i : ℕ) (hi : i < (infPrefix k r).length) :
    (infPrefix k r)[i] = k i := by
  simp [infPrefix_def]

theorem infPrefix_succ (k : ℕ → ℕ+) (r : ℕ) :
    infPrefix k (r + 1) = infPrefix k r ++ [k r] := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [infPrefix_getElem k (r + 1) i h1]
  simp only [infPrefix_length] at h1
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hi | rfl
  · rw [List.getElem_append_left (by simp [hi]), infPrefix_getElem]
  · rw [List.getElem_append_right (by simp)]
    simp

theorem infPrefix_succ_ne_nil (k : ℕ → ℕ+) (r : ℕ) : infPrefix k (r + 1) ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this

/-- Partial sum $k_1 + \cdots + k_j$ of the first $j$ components of a finite index `p`. -/
def finPartialSum (p : List ℕ+) (j : ℕ) : ℕ := ((p.take j).map PNat.val).sum

theorem finPartialSum_def (p : List ℕ+) (j : ℕ) :
    finPartialSum p j = ((p.take j).map PNat.val).sum := by rw [finPartialSum]

@[simp, grind =]
theorem finPartialSum_zero (p : List ℕ+) : finPartialSum p 0 = 0 := by
  simp [finPartialSum_def]

@[simp, grind =]
theorem finPartialSum_nil (j : ℕ) : finPartialSum [] j = 0 := by
  simp [finPartialSum_def]

theorem finPartialSum_cons_succ (a : ℕ+) (p : List ℕ+) (j : ℕ) :
    finPartialSum (a :: p) (j + 1) = (a : ℕ) + finPartialSum p j := by
  simp [finPartialSum_def]

theorem finPartialSum_monotone (p : List ℕ+) : Monotone (finPartialSum p) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [finPartialSum_def, finPartialSum_def, List.take_add_one]
  cases h : p[j]? with
  | none => simp
  | some a => simp

/-- Partial sum $s_r(\mathbf{k}) = k_0 + \cdots + k_{r-1}$ for an infinite index `k : ℕ → ℕ+`. -/
def infPartialSum (k : ℕ → ℕ+) (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, (k i : ℕ)

theorem infPartialSum_def (k : ℕ → ℕ+) (r : ℕ) :
    infPartialSum k r = ∑ i ∈ Finset.range r, (k i : ℕ) := by rw [infPartialSum]

@[simp, grind =]
theorem infPartialSum_zero (k : ℕ → ℕ+) : infPartialSum k 0 = 0 := by simp [infPartialSum_def]

@[simp, grind =]
theorem infPartialSum_succ (k : ℕ → ℕ+) (r : ℕ) :
    infPartialSum k (r + 1) = infPartialSum k r + (k r : ℕ) := by
  simp [infPartialSum_def, Finset.sum_range_succ]

theorem infPartialSum_strictMono (k : ℕ → ℕ+) : StrictMono (infPartialSum k) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rw [infPartialSum_succ]
    exact Nat.lt_add_of_pos_right (k r).2

theorem le_infPartialSum (k : ℕ → ℕ+) (r : ℕ) : r ≤ infPartialSum k r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [infPartialSum_succ]
    have hpos : 1 ≤ (k r : ℕ) := (k r).2
    omega

theorem finPartialSum_infPrefix (k : ℕ → ℕ+) (r j : ℕ) (hj : j ≤ r) :
    finPartialSum (infPrefix k r) j = infPartialSum k j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : j < (infPrefix k r).length := by simp; omega
    have htake : (infPrefix k r).take (j + 1) = (infPrefix k r).take j ++ [k j] := by
      rw [List.take_succ_eq_append_getElem hlt, infPrefix_getElem]
    rw [finPartialSum_def, htake, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ← finPartialSum_def, ih (Nat.le_of_succ_le hj), infPartialSum_succ]

/-- Reverse-lexicographic strict order $\mathbf{k} \succ \boldsymbol{\ell}$ on finite positive
indices: either $\boldsymbol{\ell}$ is a proper prefix of $\mathbf{k}$, or at their first mismatch
index $i$ one has $k_i < \ell_i$. -/
def revLexFinite : List ℕ+ → List ℕ+ → Prop
  | _ :: _, [] => True
  | [], _ => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ revLexFinite as bs)

@[simp, grind =]
theorem revLexFinite_nil_left (l : List ℕ+) : revLexFinite [] l ↔ False := by
  cases l <;> simp [revLexFinite]

@[simp, grind =]
theorem revLexFinite_cons_nil (a : ℕ+) (as : List ℕ+) :
    revLexFinite (a :: as) [] ↔ True := by simp [revLexFinite]

@[simp, grind =]
theorem revLexFinite_cons_cons (a b : ℕ+) (as bs : List ℕ+) :
    revLexFinite (a :: as) (b :: bs) ↔ a < b ∨ (a = b ∧ revLexFinite as bs) := by
  rw [revLexFinite]

theorem revLexFinite_irrefl (k : List ℕ+) : ¬ revLexFinite k k := by
  induction k with
  | nil => simp
  | cons a as ih =>
    simp only [revLexFinite_cons_cons, lt_self_iff_false, true_and, false_or]
    exact ih

theorem revLexFinite_trans {k l m : List ℕ+} (hkl : revLexFinite k l)
    (hlm : revLexFinite l m) : revLexFinite k m := by
  induction k generalizing l m with
  | nil => simp at hkl
  | cons a as ih =>
    cases l with
    | nil => simp at hlm
    | cons b bs =>
      cases m with
      | nil => simp
      | cons c cs =>
        simp only [revLexFinite_cons_cons] at hkl hlm ⊢
        rcases hkl with hab | ⟨rfl, hkl'⟩
        · rcases hlm with hbc | ⟨rfl, _⟩
          · exact Or.inl (hab.trans hbc)
          · exact Or.inl hab
        · rcases hlm with hbc | ⟨rfl, hlm'⟩
          · exact Or.inl hbc
          · exact Or.inr ⟨rfl, ih hkl' hlm'⟩

theorem revLexFinite_trichotomous (k l : List ℕ+) :
    revLexFinite k l ∨ k = l ∨ revLexFinite l k := by
  induction k generalizing l with
  | nil =>
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inr (Or.inr (by simp))
  | cons a as ih =>
    cases l with
    | nil => exact Or.inl (by simp)
    | cons b bs =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (Or.inl hab)
      · rcases ih bs with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inl hba))

theorem revLexFinite_iff_prefix_or_exists_diff (k l : List ℕ+) :
    revLexFinite k l ↔
      (l <+: k ∧ l ≠ k) ∨
        ∃ i : ℕ, (∀ j < i, k[j]? = l[j]?) ∧
          ∃ a b : ℕ+, k[i]? = some a ∧ l[i]? = some b ∧ a < b := by
  induction k generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons b bs => simp
  | cons a as ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      rw [revLexFinite_cons_cons, ih bs]
      constructor
      · rintro (hab | ⟨rfl, (⟨hpre, hne⟩ | ⟨i, heq, x, y, hx, hy, hlt⟩)⟩)
        · right
          refine ⟨0, fun j hj ↦ (Nat.not_lt_zero j hj).elim, a, b, rfl, rfl, hab⟩
        · left
          refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, fun h ↦ hne (List.cons.inj h).2⟩
        · right
          refine ⟨i + 1, fun j hj ↦ ?_, x, y, hx, hy, hlt⟩
          cases j with
          | zero => rfl
          | succ j => exact heq j (Nat.lt_of_succ_lt_succ hj)
      · rintro (⟨hpre, hne⟩ | ⟨i, heq, x, y, hx, hy, hlt⟩)
        · obtain ⟨hba, hpre'⟩ := List.cons_prefix_cons.mp hpre
          exact Or.inr ⟨hba.symm, Or.inl ⟨hpre', fun h ↦ hne (by rw [h, hba])⟩⟩
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
            subst hx hy
            exact Or.inl hlt
          | succ i =>
            have h0 := heq 0 (Nat.succ_pos i)
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
            refine Or.inr ⟨h0, Or.inr ⟨i, fun j hj ↦ ?_, x, y, hx, hy, hlt⟩⟩
            exact heq (j + 1) (Nat.succ_lt_succ hj)

/-- Reverse-lexicographic strict order $\mathbf{k} \succ \boldsymbol{\ell}$ on infinite positive
indices: at the first position $i$ where $k_i \neq \ell_i$, one has $k_i < \ell_i$. -/
def revLexInf (k l : ℕ → ℕ+) : Prop :=
  ∃ i : ℕ, (∀ j < i, k j = l j) ∧ k i < l i

theorem revLexInf_def (k l : ℕ → ℕ+) :
    revLexInf k l = ∃ i : ℕ, (∀ j < i, k j = l j) ∧ k i < l i := by rw [revLexInf]

theorem revLexInf_iff {k l : ℕ → ℕ+} :
    revLexInf k l ↔ ∃ i : ℕ, (∀ j < i, k j = l j) ∧ k i < l i := by
  rw [revLexInf_def]

theorem revLexInf_irrefl (k : ℕ → ℕ+) : ¬ revLexInf k k := fun h ↦ by
  rw [revLexInf_iff] at h
  obtain ⟨_, _, hi⟩ := h
  exact lt_irrefl _ hi

theorem revLexInf_trans {k l m : ℕ → ℕ+} (hkl : revLexInf k l) (hlm : revLexInf l m) :
    revLexInf k m := by
  rw [revLexInf_iff] at hkl hlm ⊢
  obtain ⟨i₁, hi₁, hlt₁⟩ := hkl
  obtain ⟨i₂, hi₂, hlt₂⟩ := hlm
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · refine ⟨i₁, fun j hj ↦ (hi₁ j hj).trans (hi₂ j (hj.trans hlt)), ?_⟩
    rw [← hi₂ i₁ hlt]
    exact hlt₁
  · exact ⟨i₁, fun j hj ↦ (hi₁ j hj).trans (hi₂ j hj), hlt₁.trans hlt₂⟩
  · refine ⟨i₂, fun j hj ↦ (hi₁ j (hj.trans hgt)).trans (hi₂ j hj), ?_⟩
    rw [hi₁ i₂ hgt]
    exact hlt₂

theorem revLexInf_trichotomous (k l : ℕ → ℕ+) :
    revLexInf k l ∨ k = l ∨ revLexInf l k := by
  classical
  by_cases heq : k = l
  · exact Or.inr (Or.inl heq)
  · have hne : ∃ n : ℕ, k n ≠ l n := by
      by_contra h
      push Not at h
      exact heq (funext h)
    let i := Nat.find hne
    have hi_ne : k i ≠ l i := Nat.find_spec hne
    have hi_min : ∀ j < i, k j = l j := fun j hj ↦ by
      by_contra hkj
      exact (Nat.find_min hne hj) hkj
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact Or.inl (revLexInf_iff.mpr ⟨i, hi_min, hlt⟩)
    · exact Or.inr (Or.inr (revLexInf_iff.mpr ⟨i, fun j hj ↦ (hi_min j hj).symm, hgt⟩))

end IndicesAndOrder

/-! ### Nested Harmonic Sums, Coefficients, Series, Cube Integrals, and Operators -/

section SeriesAndIntegrals

/-- Nested finite harmonic sum
$S_r(m) = \sum_{m \ge n_1 \ge \cdots \ge n_r \ge 1} \frac{1}{n_1 \cdots n_r}$ for $m \ge 1$
(set to `0` at $m = 0$). -/
noncomputable def nestedHarmonicS (r m : ℕ) : ℝ :=
  if m = 0 then 0
  else ∑ u : MultipleZeta.BoundedAntitone r (m - 1),
    ∏ i : Fin r, (1 / ((u.1 i : ℕ) + 1 : ℝ))

theorem nestedHarmonicS_def (r m : ℕ) :
    nestedHarmonicS r m =
      if m = 0 then 0
      else ∑ u : MultipleZeta.BoundedAntitone r (m - 1),
        ∏ i : Fin r, (1 / ((u.1 i : ℕ) + 1 : ℝ)) := by rw [nestedHarmonicS]

@[simp, grind =]
theorem nestedHarmonicS_zero_right (r : ℕ) : nestedHarmonicS r 0 = 0 := by
  rw [nestedHarmonicS_def]; simp

theorem nestedHarmonicS_succ (r n : ℕ) :
    nestedHarmonicS r (n + 1) =
      ∑ u : MultipleZeta.BoundedAntitone r n, ∏ i : Fin r, (1 / ((u.1 i : ℕ) + 1 : ℝ)) := by
  rw [nestedHarmonicS_def]; simp

theorem nestedHarmonicS_eq_mul_boundedAntitoneSum (r n : ℕ) :
    nestedHarmonicS r (n + 1) = (n + 1 : ℝ) * MultipleZeta.boundedAntitoneSum n r := by
  rw [nestedHarmonicS_succ, MultipleZeta.boundedAntitoneSum_def, ← mul_assoc]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn]

/-- The $n$-th coefficient $A_{\mathbf{k}}(n)$ of the shifted multiple star polylogarithm
$H_{\mathbf{k}}(z) = \sum_{n=0}^{\infty} A_{\mathbf{k}}(n) z^n$ for a nonempty finite index
$\mathbf{k} = (k_1, \ldots, k_r)$ (and `0` for `[]`). -/
noncomputable def coeffA : List ℕ+ → ℕ → ℝ
  | [], _ => 0
  | k₁ :: ks, n =>
      (1 / ((n + 1 : ℝ) ^ (k₁ : ℕ))) *
        ∑ m : MultipleZeta.BoundedAntitone ks.length n,
          ∏ i : Fin ks.length, 1 / (((m.1 i : ℕ) + 1 : ℝ) ^ (ks[i] : ℕ))

@[simp, grind =]
theorem coeffA_nil (n : ℕ) : coeffA [] n = 0 := by simp [coeffA]

theorem coeffA_cons (k₁ : ℕ+) (ks : List ℕ+) (n : ℕ) :
    coeffA (k₁ :: ks) n =
      (1 / ((n + 1 : ℝ) ^ (k₁ : ℕ))) *
        ∑ m : MultipleZeta.BoundedAntitone ks.length n,
          ∏ i : Fin ks.length, 1 / (((m.1 i : ℕ) + 1 : ℝ) ^ (ks[i] : ℕ)) := by
  simp [coeffA]

private lemma sum_boundedAntitone_cast_eq {r₁ r₂ n : ℕ} (h : r₁ = r₂)
    (f : MultipleZeta.BoundedAntitone r₁ n → ℝ) (g : MultipleZeta.BoundedAntitone r₂ n → ℝ)
    (hfg : ∀ m : MultipleZeta.BoundedAntitone r₁ n,
      f m = g ⟨m.1 ∘ Fin.cast h.symm, fun _ _ hij ↦ m.2 hij⟩) :
    ∑ m, f m = ∑ m, g m := by
  subst h
  exact Finset.sum_congr rfl fun m _ ↦ hfg m

theorem coeffA_replicate_one (r n : ℕ) :
    coeffA (List.replicate (r + 1) 1) n = MultipleZeta.boundedAntitoneSum n r := by
  rw [List.replicate_succ, coeffA_cons, MultipleZeta.boundedAntitoneSum_def]
  have h1 : ((1 : ℕ+) : ℕ) = 1 := rfl
  rw [h1, pow_one]
  congr 1
  refine sum_boundedAntitone_cast_eq (List.length_replicate) _ _ fun m ↦ ?_
  have hlen : (List.replicate r (1 : ℕ+)).length = r := List.length_replicate
  rw [← Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ ?_]
  simp [List.getElem_replicate]

/-- The limiting $n$-th coefficient
$A_{\mathbf{k}}(n) = \lim_{r \to \infty} A_{k_1, \ldots, k_r}(n)$
for an infinite positive index $\mathbf{k} : \mathbb{N} \to \mathbb{N}^+$. -/
noncomputable def infCoeffA (k : ℕ → ℕ+) (n : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun r ↦ coeffA (infPrefix k (r + 1)) n)

theorem infCoeffA_def (k : ℕ → ℕ+) (n : ℕ) :
    infCoeffA k n = Filter.limUnder Filter.atTop (fun r ↦ coeffA (infPrefix k (r + 1)) n) := by
  rw [infCoeffA]

/-- Total weight $k_1 + \cdots + k_r$ of a finite positive index. -/
def cubeWeight (k : List ℕ+) : ℕ := (k.map PNat.val).sum

theorem cubeWeight_def (k : List ℕ+) : cubeWeight k = (k.map PNat.val).sum := by rw [cubeWeight]

@[simp, grind =]
theorem cubeWeight_nil : cubeWeight [] = 0 := by simp [cubeWeight_def]

@[simp, grind =]
theorem cubeWeight_cons (a : ℕ+) (k : List ℕ+) :
    cubeWeight (a :: k) = (a : ℕ) + cubeWeight k := by simp [cubeWeight_def]

/-- Partial block product $t_1 \cdots t_{k_1 + \cdots + k_j}$ in the iterated cube integral. -/
def cubeBlockProd (k : List ℕ+) (t : Fin (cubeWeight k) → unitInterval) (j : Fin k.length) : ℝ :=
  ∏ l : Fin (cubeWeight k), if (l : ℕ) < finPartialSum k (j + 1) then (t l : ℝ) else 1

theorem cubeBlockProd_def (k : List ℕ+) (t : Fin (cubeWeight k) → unitInterval)
    (j : Fin k.length) :
    cubeBlockProd k t j =
      ∏ l : Fin (cubeWeight k), if (l : ℕ) < finPartialSum k (j + 1) then (t l : ℝ) else 1 := by
  rw [cubeBlockProd]

/-- Integrand of the iterated cube integral for $H_{\mathbf{k}}(z)$ on
$[0, 1]^{k_1 + \cdots + k_r}$. -/
noncomputable def cubeKernel (k : List ℕ+) (z : ℂ) (t : Fin (cubeWeight k) → unitInterval) : ℂ :=
  ∏ j : Fin k.length, (1 - z * (cubeBlockProd k t j : ℝ))⁻¹

theorem cubeKernel_def (k : List ℕ+) (z : ℂ) (t : Fin (cubeWeight k) → unitInterval) :
    cubeKernel k z t = ∏ j : Fin k.length, (1 - z * (cubeBlockProd k t j : ℝ))⁻¹ := by
  rw [cubeKernel]

/-- Analytic continuation $H_{\mathbf{k}}(z)$ of $\widetilde{\mathrm{Li}}^{\star}_{\mathbf{k}}(z)$
on $\Lambda$, defined by the iterated cube integral. -/
noncomputable def finH (k : List ℕ+) (z : ℂ) : ℂ :=
  ∫ t : Fin (cubeWeight k) → unitInterval, cubeKernel k z t ∂
    (MeasureTheory.Measure.pi fun _ ↦ (volume : Measure unitInterval))

theorem finH_def (k : List ℕ+) (z : ℂ) :
    finH k z = ∫ t : Fin (cubeWeight k) → unitInterval, cubeKernel k z t ∂
      (MeasureTheory.Measure.pi fun _ ↦ (volume : Measure unitInterval)) := by
  rw [finH]

/-- The analytic continuation of $\mathrm{Li}^{\star}_{\mathbf{k}}(z) = z H_{\mathbf{k}}(z)$ to
$\Lambda$ for a finite positive index $\mathbf{k}$. -/
noncomputable def finLi (k : List ℕ+) (z : ℂ) : ℂ := z * finH k z

theorem finLi_def (k : List ℕ+) (z : ℂ) : finLi k z = z * finH k z := by rw [finLi]

/-- The normalized shifted function $F_{\mathbf{k}}(z) = H_{\mathbf{k}}(z) - 1$ for finite index
$\mathbf{k}$ (with $F_{\varnothing} = 0$). -/
noncomputable def finF (k : List ℕ+) (z : ℂ) : ℂ := finH k z - 1

theorem finF_def (k : List ℕ+) (z : ℂ) : finF k z = finH k z - 1 := by rw [finF]

/-- The limiting shifted function $H_{\mathbf{k}}(z)$ for an infinite index $\mathbf{k}$:
the analytic limit on $\Lambda = \mathbb{C} \setminus [1, +\infty)$ and
$\lim_{r \to \infty} \zeta^\star(k_1, \ldots, k_r)$ at $z = 1$. -/
noncomputable def infH (k : ℕ → ℕ+) (z : ℂ) : ℂ :=
  if z = 1 then
    ((Filter.limUnder Filter.atTop
      (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val)) : ℝ) : ℂ)
  else
    Filter.limUnder Filter.atTop (fun r ↦ finH (infPrefix k (r + 1)) z)

theorem infH_of_ne_one (k : ℕ → ℕ+) {z : ℂ} (hz : z ≠ 1) :
    infH k z = Filter.limUnder Filter.atTop (fun r ↦ finH (infPrefix k (r + 1)) z) := by
  rw [infH]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

@[simp, grind =]
theorem infH_one (k : ℕ → ℕ+) :
    infH k 1 =
      ((Filter.limUnder Filter.atTop
        (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val)) : ℝ) : ℂ) := by
  rw [infH]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- The unshifted infinite-depth polylogarithm $\mathrm{Li}^{\star}_{\mathbf{k}}(z) =
z H_{\mathbf{k}}(z)$. -/
noncomputable def infLi (k : ℕ → ℕ+) (z : ℂ) : ℂ := z * infH k z

theorem infLi_def (k : ℕ → ℕ+) (z : ℂ) : infLi k z = z * infH k z := by rw [infLi]

/-- The normalized infinite shifted function $F_{\mathbf{k}}(z) = H_{\mathbf{k}}(z) - 1$. -/
noncomputable def infF (k : ℕ → ℕ+) (z : ℂ) : ℂ := infH k z - 1

theorem infF_def (k : ℕ → ℕ+) (z : ℂ) : infF k z = infH k z - 1 := by rw [infF]

/-- Finite outer partial sum $\sum_{n=0}^{N-1} A_{\mathbf{k}}(n) z^n =
\sum_{N \ge n_1 \ge \cdots \ge n_r \ge 1} \frac{z^{n_1 - 1}}{n_1^{k_1} \cdots n_r^{k_r}}$. -/
noncomputable def partialStarSum (k : List ℕ+) (z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, (coeffA k n : ℂ) * z ^ n

theorem partialStarSum_def (k : List ℕ+) (z : ℂ) (N : ℕ) :
    partialStarSum k z N = ∑ n ∈ Finset.range N, (coeffA k n : ℂ) * z ^ n := by
  rw [partialStarSum]

/-- The linear integral operator $(\mathsf{M} u)(t) = \int_t^1 \frac{u(v)}{v}\, dv$. -/
noncomputable def MOp (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ v in Set.Ioc t 1, u v / v

theorem MOp_def (u : ℝ → ℝ) (t : ℝ) : MOp u t = ∫ v in Set.Ioc t 1, u v / v := by rw [MOp]

/-- The linear integral operator $(\mathsf{C} u)(t) = \int_0^t \frac{u(v)}{1 - v}\, dv$. -/
noncomputable def COp (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ v in Set.Ioc 0 t, u v / (1 - v)

theorem COp_def (u : ℝ → ℝ) (t : ℝ) : COp u t = ∫ v in Set.Ioc 0 t, u v / (1 - v) := by
  rw [COp]

/-- The representing density
$\sigma_{\mathbf{k}} = \mathsf{M}^{k_1-1}\mathsf{C}\mathsf{M}^{k_2-1}\cdots
\mathsf{C}\mathsf{M}^{k_r-1}\mathbf{1}$
on $(0, 1)$ for a finite positive index $\mathbf{k}$ (and `0` on `[]`). -/
noncomputable def sigmaDensity : List ℕ+ → ℝ → ℝ
  | [] => fun _ ↦ 0
  | [k₁] => MOp^[k₁.val - 1] (fun _ ↦ 1)
  | k₁ :: k₂ :: ks => MOp^[k₁.val - 1] (COp (sigmaDensity (k₂ :: ks)))

@[simp, grind =]
theorem sigmaDensity_nil : sigmaDensity [] = fun _ ↦ 0 := by simp [sigmaDensity]

theorem sigmaDensity_singleton (k₁ : ℕ+) :
    sigmaDensity [k₁] = MOp^[k₁.val - 1] (fun _ ↦ 1) := by simp [sigmaDensity]

theorem sigmaDensity_cons_cons (k₁ k₂ : ℕ+) (ks : List ℕ+) :
    sigmaDensity (k₁ :: k₂ :: ks) = MOp^[k₁.val - 1] (COp (sigmaDensity (k₂ :: ks))) := by
  simp [sigmaDensity]

/-- Binary index coordinate $\beta(\mathbf{k}) = \sum_{j=1}^{\infty} 2^{-s_j(\mathbf{k})}$. -/
noncomputable def binaryCoord (k : ℕ → ℕ+) : ℝ :=
  ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (infPartialSum k (j + 1))

theorem binaryCoord_def (k : ℕ → ℕ+) :
    binaryCoord k = ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (infPartialSum k (j + 1)) := by
  rw [binaryCoord]

/-- The shifted cyclotomic multiple zeta-star family $\mathcal{C}^\star$ of all levels $N \ge 1$. -/
def cyclotomicStarSet : Set ℂ :=
  {w : ℂ | ∃ (N : ℕ) (_ : 1 ≤ N) (z : ℂ) (_ : z ^ N = 1) (k : List ℕ+) (_ : k ≠ []),
    (k.head? ≠ some 1 ∨ z ≠ 1) ∧
      Filter.Tendsto (partialStarSum k z) Filter.atTop (𝓝 w)}

theorem cyclotomicStarSet_def :
    cyclotomicStarSet =
      {w : ℂ | ∃ (N : ℕ) (_ : 1 ≤ N) (z : ℂ) (_ : z ^ N = 1) (k : List ℕ+) (_ : k ≠ []),
        (k.head? ≠ some 1 ∨ z ≠ 1) ∧
          Filter.Tendsto (partialStarSum k z) Filter.atTop (𝓝 w)} := by
  rw [cyclotomicStarSet]

@[simp, grind =]
theorem mem_cyclotomicStarSet_iff {w : ℂ} :
    w ∈ cyclotomicStarSet ↔
      ∃ (N : ℕ) (_ : 1 ≤ N) (z : ℂ) (_ : z ^ N = 1) (k : List ℕ+) (_ : k ≠ []),
        (k.head? ≠ some 1 ∨ z ≠ 1) ∧
          Filter.Tendsto (partialStarSum k z) Filter.atTop (𝓝 w) := by
  rw [cyclotomicStarSet_def, mem_ofPred_eq]

end SeriesAndIntegrals

end Papers.arxiv_2609_03653

end
