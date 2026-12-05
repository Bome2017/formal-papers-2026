module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risto Korhonen, Chengliang Tan, "n-th
   Tropical Nevanlinna Theory", arXiv:2602.03500, https://arxiv.org/abs/2602.03500. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03500.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.WithBot

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tropical Holomorphic Curves, Cartan Characteristic, and Homogeneous Second Main Theorem

Formalization of $n$-th tropical holomorphic curves in $\mathbb{T}\mathbb{P}^m$, reduced
representations, the tropical Cartan characteristic `tropCartanChar` (`T_f(r)`), representation
independence, the projective-line identity, the coordinate-quotient characteristic bound, the
quadratic `2`-nd tropical curve counterexample showing pole counting of `P ∘ f` cannot be omitted,
and the $n$-th tropical second main theorem for homogeneous tropical polynomials and `n = 1`
tropical Fermat polynomials.

## Main declarations

* `Papers.arxiv_2602_03500.IsTropHolomorphicCurve`,
  `Papers.arxiv_2602_03500.HasExactCurveDegree`, `Papers.arxiv_2602_03500.IsReducedRep`,
  `Papers.arxiv_2602_03500.curveMax`, `Papers.arxiv_2602_03500.tropCartanChar`,
  `Papers.arxiv_2602_03500.tropCartanChar_nonneg`,
  `Papers.arxiv_2602_03500.tropCartanChar_mono_one`,
  `Papers.arxiv_2602_03500.tropCounting_inv_component_le_tropCartanChar`.
* `Papers.arxiv_2602_03500.tropCartanChar_eq_of_reduced`,
  `Papers.arxiv_2602_03500.tropCartanChar_pair_eq`,
  `Papers.arxiv_2602_03500.tropChar_div_le_tropCartanChar`,
  `Papers.arxiv_2602_03500.exists_tropChar_div_le_tropCartanChar`.
* `Papers.arxiv_2602_03500.example5F0`, `Papers.arxiv_2602_03500.example5F1`,
  `Papers.arxiv_2602_03500.example5_reduced`,
  `Papers.arxiv_2602_03500.example5_tropCartanChar_asymp`,
  `Papers.arxiv_2602_03500.example5_cartan_isLittleO_counting`.
* `Papers.arxiv_2602_03500.evalTropHomogPoly`,
  `Papers.arxiv_2602_03500.evalTropHomogPoly_meromorphic`,
  `Papers.arxiv_2602_03500.tropSMT_homogPoly`, `Papers.arxiv_2602_03500.evalTropFermatPoly`,
  `Papers.arxiv_2602_03500.evalTropFermatPoly_entire_one`,
  `Papers.arxiv_2602_03500.tropSMT_tropFermat_one`.

## Source correspondence

* Section 5 (Definition 5.1, Propositions , ,  /
  , Example 5.5, Theorem , and Corollary 5.7) of
  `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Finite-Sup Closure and Jensen Counting Identities -/

private lemma finset_sup'_closed {ι : Type*} {P : (ℝ → ℝ) → Prop}
    (hmax : ∀ f g, P f → P g → P (fun x ↦ max (f x) (g x))) {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, P (g i)) : P (fun x ↦ s.sup' hs (fun i ↦ g i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.sup'_singleton] using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hcons : (fun x ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i ↦ g i x)) =
        fun x ↦ max (g a x) (t.sup' ht (fun i ↦ g i x)) := by
      ext x; exact Finset.sup'_cons ht (fun i ↦ g i x)
    exact hcons ▸ hmax _ _ (hg a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma isTropicalMeromorphic_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, IsTropicalMeromorphic n (g i)) :
    IsTropicalMeromorphic n (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isTropicalMeromorphic_const n 0
  | insert a t ha ih =>
    have hins : (fun x ↦ ∑ i ∈ insert a t, g i x) = g a + fun x ↦ ∑ i ∈ t, g i x := by
      ext x; simp [Finset.sum_insert ha]
    exact hins ▸ (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Jensen counting-difference identity for any `n`-th tropical meromorphic function and `r > 0`:
`∑_{j=1}^n N^{(j)}(r, 1₀ ⊘ g) - ∑_{j=1}^n N^{(j)}(r, g) = (g r + g (-r)) / 2 - g 0`. -/
theorem sum_tropCounting_tropInv_sub_sum_tropCounting {n : ℕ} {g : ℝ → ℝ}
    (hg : IsTropicalMeromorphic n g) {r : ℝ} (hr : 0 < r) :
    (∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv g) j r) -
      (∑ j ∈ Finset.Icc 1 n, tropCounting g j r) = (g r + g (-r)) / 2 - g 0 := by
  have hj := tropJensenFormula hg hr
  have hp : tropProximity g r - tropProximity (tropInv g) r = (g r + g (-r)) / 2 :=
    tropProximity_sub_tropProximity_neg g r
  rw [tropChar_def, tropChar_def] at hj; linarith

/-- For any `n`-th tropical entire function `g` and `r > 0`, the total integrated root counting
function equals `(g r + g (-r)) / 2 - g 0`. -/
theorem sum_tropCounting_tropInv_of_entire {n : ℕ} {g : ℝ → ℝ} (hg : IsTropicalEntire n g)
    {r : ℝ} (hr : 0 < r) :
    ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv g) j r = (g r + g (-r)) / 2 - g 0 := by
  have hzero : ∑ j ∈ Finset.Icc 1 n, tropCounting g j r = 0 :=
    Finset.sum_eq_zero fun j hj ↦ tropCounting_eq_zero_of_entire hg (Finset.mem_Icc.mp hj) r
  linarith [sum_tropCounting_tropInv_sub_sum_tropCounting hg.isTropicalMeromorphic hr]

/-! ### 2. Tropical Holomorphic Curves and Cartan Characteristic -/

/-- A tuple `f : Fin (m + 1) → ℝ → ℝ` represents an `n`-th tropical holomorphic curve in
`\mathbb{T}\mathbb{P}^m` when every coordinate function `f i` is `n`-th tropical entire. -/
def IsTropHolomorphicCurve (n m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) : Prop :=
  ∀ i : Fin (m + 1), IsTropicalEntire n (f i)
theorem isTropHolomorphicCurve_def (n m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) :
    IsTropHolomorphicCurve n m f ↔ ∀ i : Fin (m + 1), IsTropicalEntire n (f i) := Iff.rfl
theorem IsTropHolomorphicCurve.entire {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) (i : Fin (m + 1)) : IsTropicalEntire n (f i) := hf i
theorem IsTropHolomorphicCurve.meromorphic {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) (i : Fin (m + 1)) :
    IsTropicalMeromorphic n (f i) := (hf i).isTropicalMeromorphic

/-- An `n`-th tropical holomorphic curve has exact degree `n` when at least one coordinate
attains exact tropical degree `n`. -/
def HasExactCurveDegree (n m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) : Prop :=
  IsTropHolomorphicCurve n m f ∧ ∃ i : Fin (m + 1), HasExactTropDegree n (f i)
theorem hasExactCurveDegree_def (n m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) :
    HasExactCurveDegree n m f ↔
      IsTropHolomorphicCurve n m f ∧ ∃ i : Fin (m + 1), HasExactTropDegree n (f i) := Iff.rfl

/-- A representation `f : Fin (m + 1) → ℝ → ℝ` of an `n`-th tropical holomorphic curve is reduced
if for every `x : ℝ` and `j ∈ [1, n]`, at least one coordinate has zero `j`-th multiplicity jump
at `x` (equivalently, the coordinates have no common `j`-th roots). -/
def IsReducedRep (n m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) : Prop :=
  IsTropHolomorphicCurve n m f ∧
    ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, ∃ i : Fin (m + 1), tropJump (f i) j x = 0
theorem isReducedRep_def (n m : ℕ) (f : Fin (m + 1) → ℝ → ℝ) :
    IsReducedRep n m f ↔
      IsTropHolomorphicCurve n m f ∧
        ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, ∃ i : Fin (m + 1), tropJump (f i) j x = 0 := Iff.rfl
theorem IsReducedRep.isTropHolomorphicCurve {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsReducedRep n m f) : IsTropHolomorphicCurve n m f := hf.1

theorem isReducedRep_iff_not_forall_pos {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ} :
    IsReducedRep n m f ↔
      IsTropHolomorphicCurve n m f ∧
        ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, ¬ ∀ i : Fin (m + 1), 0 < tropJump (f i) j x := by
  refine and_congr_right fun hf ↦ forall₂_congr fun x j ↦ imp_congr_right fun hj ↦
    ⟨fun ⟨i, hi⟩ hall ↦ by linarith [hall i], fun hnot ↦ ?_⟩
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  exact ⟨i, le_antisymm (not_lt.mp hi) ((hf i).tropJump_nonneg x hj)⟩

/-- Coordinatewise maximum `F(x) = max_{0 ≤ i ≤ m} f_i(x)` of a tuple of functions. -/
def curveMax {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x)
theorem curveMax_def {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    curveMax f x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) := rfl
theorem le_curveMax {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (i : Fin (m + 1)) (x : ℝ) :
    f i x ≤ curveMax f x := Finset.le_sup' (fun k ↦ f k x) (Finset.mem_univ i)
theorem curveMax_le_iff {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ} {x a : ℝ} :
    curveMax f x ≤ a ↔ ∀ i : Fin (m + 1), f i x ≤ a := by simp [curveMax_def]
theorem exists_curveMax_eq {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    ∃ i : Fin (m + 1), curveMax f x = f i x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ f k x); ⟨i, hi⟩

theorem curveMax_add_right {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    curveMax (fun i t ↦ f i t + g t) x = curveMax f x + g x := by
  refine le_antisymm (curveMax_le_iff.mpr fun i ↦ by gcongr; exact le_curveMax f i x) ?_
  obtain ⟨i, hi⟩ := exists_curveMax_eq f x
  exact hi ▸ le_curveMax (fun k t ↦ f k t + g t) i x

theorem curveMax_pair (g₀ g₁ : ℝ → ℝ) (x : ℝ) : curveMax ![g₀, g₁] x = max (g₀ x) (g₁ x) :=
  le_antisymm
    (curveMax_le_iff.mpr fun i ↦ by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
    (max_le (le_curveMax ![g₀, g₁] 0 x) (le_curveMax ![g₀, g₁] 1 x))

theorem curveMax_meromorphic {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : ∀ i : Fin (m + 1), IsTropicalMeromorphic n (f i)) :
    IsTropicalMeromorphic n (curveMax f) :=
  finset_sup'_closed (fun _ _ ↦ IsTropicalMeromorphic.max) Finset.univ_nonempty fun i _ ↦ hf i

theorem curveMax_entire_one {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve 1 m f) : IsTropicalEntire 1 (curveMax f) :=
  finset_sup'_closed (fun _ _ ↦ IsTropicalEntire.max_one) Finset.univ_nonempty fun i _ ↦ hf i

/-- Tropical Cartan characteristic function `T_f(r) = (F(r) + F(-r)) / 2 - F(0)` where
`F(x) = max_{0 ≤ i ≤ m} f_i(x)`. -/
def tropCartanChar {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (r : ℝ) : ℝ :=
  (curveMax f r + curveMax f (-r)) / 2 - curveMax f 0
theorem tropCartanChar_def {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (r : ℝ) :
    tropCartanChar f r = (curveMax f r + curveMax f (-r)) / 2 - curveMax f 0 := rfl
@[simp] theorem tropCartanChar_zero {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) :
    tropCartanChar f 0 = 0 := by rw [tropCartanChar_def, neg_zero]; ring

/-- Nonnegativity of the tropical Cartan characteristic function for any `n`-th tropical
holomorphic curve and `r ≥ 0`. -/
theorem tropCartanChar_nonneg {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ tropCartanChar f r := by
  rcases eq_or_lt_of_le hr with rfl | hrp
  · rw [tropCartanChar_zero]
  · obtain ⟨i₀, hi₀⟩ := exists_curveMax_eq f 0
    rw [tropCartanChar_def, hi₀]
    linarith [tropJensen_ineq_of_entire (hf i₀) hrp, le_curveMax f i₀ r, le_curveMax f i₀ (-r)]

/-- Monotonicity of the tropical Cartan characteristic function on `[0, ∞)` for any `1`-st
tropical holomorphic curve. -/
theorem tropCartanChar_mono_one {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve 1 m f) {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    tropCartanChar f r₁ ≤ tropCartanChar f r₂ := by
  let F := curveMax f
  let c : ℝ := max (max (-F r₁) (-F (-r₁))) (max (-F r₂) (-F (-r₂)))
  let Fc : ℝ → ℝ := F + fun _ ↦ c
  have hFc : IsTropicalEntire 1 Fc := (curveMax_entire_one hf).add (isTropicalEntire_const 1 c)
  have hmono := tropChar_mono_one hFc.isTropicalMeromorphic hr1 hr
  rw [tropChar_eq_tropProximity_of_entire hFc r₁, tropChar_eq_tropProximity_of_entire hFc r₂,
    tropProximity_def, tropProximity_def] at hmono
  have hnn : ∀ x : ℝ, -F x ≤ c → 0 ≤ Fc x := fun x hx ↦ by change 0 ≤ F x + c; linarith
  have h1 : 0 ≤ Fc r₁ := hnn _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 : 0 ≤ Fc (-r₁) := hnn _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have h3 : 0 ≤ Fc r₂ := hnn _ (le_trans (le_max_left _ _) (le_max_right _ _))
  have h4 : 0 ≤ Fc (-r₂) := hnn _ (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4] at hmono
  change (F r₁ + c + (F (-r₁) + c)) / 2 ≤ (F r₂ + c + (F (-r₂) + c)) / 2 at hmono
  rw [tropCartanChar_def, tropCartanChar_def]
  change (F r₁ + F (-r₁)) / 2 - F 0 ≤ (F r₂ + F (-r₂)) / 2 - F 0; linarith

/-- Componentwise root counting is dominated by the tropical Cartan characteristic up to the
additive constant `curveMax f 0 - f i 0`. -/
theorem tropCounting_inv_component_le_tropCartanChar {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) (i : Fin (m + 1)) {r : ℝ} (hr : 0 < r) :
    ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (f i)) j r ≤
      tropCartanChar f r + (curveMax f 0 - f i 0) := by
  rw [sum_tropCounting_tropInv_of_entire (hf i) hr, tropCartanChar_def]
  linarith [le_curveMax f i r, le_curveMax f i (-r)]

/-! ### 3. Representation Independence, Projective Line Identity, and Quotient Bound -/

/-- The tropical Cartan characteristic function is independent of the choice of reduced
representation of an `n`-th tropical holomorphic curve. -/
theorem tropCartanChar_eq_of_reduced {n m : ℕ} {f g : Fin (m + 1) → ℝ → ℝ}
    (hf : IsReducedRep n m f) (hg : IsReducedRep n m g)
    (hlam : ∃ lam : ℝ → ℝ, ∀ i x, f i x = g i x + lam x) {r : ℝ} (hr : 0 < r) :
    tropCartanChar f r = tropCartanChar g r := by
  rcases hlam with ⟨lam, hlam⟩
  have hlam_mer : IsTropicalMeromorphic n lam :=
    (show lam = f 0 - g 0 by ext x; simp [hlam 0 x]) ▸
      (hf.1.meromorphic 0).sub (hg.1.meromorphic 0)
  have hjump : ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, tropJump lam j x = 0 := by
    intro x j hj
    have hadd : ∀ i, tropJump (f i) j x = tropJump (g i) j x + tropJump lam j x := fun i ↦ by
      rw [show f i = g i + lam by ext t; exact hlam i t, tropJump_add (hg.1.meromorphic i) hlam_mer]
    rcases lt_trichotomy (tropJump lam j x) 0 with hneg | hzero | hpos
    · obtain ⟨i, hi⟩ := hg.2 x j hj; linarith [(hf.1 i).tropJump_nonneg x hj, hadd i]
    · exact hzero
    · obtain ⟨i, hi⟩ := hf.2 x j hj; linarith [(hg.1 i).tropJump_nonneg x hj, hadd i]
  have hmid := tropJensen_eq_of_nowhereVanishingEntire
    ⟨⟨hlam_mer, fun x j hj ↦ (hjump x j hj).ge⟩, hjump⟩ hr
  have hf_eq : f = fun i t ↦ g i t + lam t := by ext i t; exact hlam i t
  rw [tropCartanChar_def, tropCartanChar_def, hf_eq, curveMax_add_right, curveMax_add_right,
    curveMax_add_right]
  linarith

/-- For a pair of coprime `n`-th tropical entire functions `g₀, g₁`, the tropical Cartan
characteristic of `[g₀ : g₁]` equals `T(r, g₁ ⊘ g₀) - max ((g₁ ⊘ g₀) 0) 0`. -/
theorem tropCartanChar_pair_eq {n : ℕ} {g₀ g₁ : ℝ → ℝ}
    (hg₀ : IsTropicalEntire n g₀) (hg₁ : IsTropicalEntire n g₁)
    (hcop : ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, ¬ (0 < tropJump g₀ j x ∧ 0 < tropJump g₁ j x))
    {r : ℝ} (hr : 0 < r) :
    tropCartanChar ![g₀, g₁] r = tropChar n (tropDiv g₁ g₀) r - max (tropDiv g₁ g₀ 0) 0 := by
  classical
  have hmax : ∀ x : ℝ, curveMax ![g₀, g₁] x = max (tropDiv g₁ g₀ x) 0 + g₀ x := fun x ↦ by
    rw [curveMax_pair, tropDiv_apply]
    rcases le_total (g₁ x) (g₀ x) with hle | hge
    · rw [max_eq_left hle, max_eq_right (sub_nonpos.mpr hle), zero_add]
    · rw [max_eq_right hge, max_eq_left (sub_nonneg.mpr hge), sub_add_cancel]
  have hcount : ∀ j ∈ Finset.Icc 1 n,
      tropCounting (tropDiv g₁ g₀) j r = tropCounting (tropInv g₀) j r := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hdm := hg₁.isTropicalMeromorphic.tropDiv hg₀.isTropicalMeromorphic
    let S := ((finite_tropJump_ne_zero hdm (-r) r).union
      (finite_tropJump_ne_zero hg₀.isTropicalMeromorphic.tropInv (-r) r)).toFinset
    rw [tropCounting_eq_sum hdm hj' r (S := S) fun x hx hlt ↦ (Set.Finite.mem_toFinset _).mpr <|
          Or.inl ⟨⟨hx.1.le, hx.2.le⟩, j, hj', hlt.ne⟩,
      tropCounting_eq_sum hg₀.isTropicalMeromorphic.tropInv hj' r (S := S) fun x hx hlt ↦
          (Set.Finite.mem_toFinset _).mpr <| Or.inr ⟨⟨hx.1.le, hx.2.le⟩, j, hj', hlt.ne⟩]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
    have h0 := hg₀.tropJump_nonneg x hj'; have h1 := hg₁.tropJump_nonneg x hj'
    rw [show tropJump (tropDiv g₁ g₀) j x = tropJump g₁ j x - tropJump g₀ j x from
        tropJump_sub hg₁.isTropicalMeromorphic hg₀.isTropicalMeromorphic j x,
      show tropJump (tropInv g₀) j x = -tropJump g₀ j x from tropJump_neg g₀ j x,
      neg_neg, max_eq_left h0]
    rcases eq_or_lt_of_le h0 with heq | hpos
    · rw [← heq, max_eq_right (by linarith)]
    · have hg1_zero : tropJump g₁ j x = 0 := by
        by_contra hne; exact hcop x j hj' ⟨hpos, lt_of_le_of_ne h1 (Ne.symm hne)⟩
      rw [hg1_zero, zero_sub, neg_neg, max_eq_left h0]
  have hsum : ∑ j ∈ Finset.Icc 1 n, tropCounting (tropDiv g₁ g₀) j r =
      (g₀ r + g₀ (-r)) / 2 - g₀ 0 := by
    rw [Finset.sum_congr rfl hcount, sum_tropCounting_tropInv_of_entire hg₀ hr]
  rw [tropCartanChar_def, tropChar_def, tropProximity_def, hmax r, hmax (-r), hmax 0, hsum]; ring

/-- Coordinate-quotient characteristic bound for any `n`-th tropical holomorphic curve:
`T(r, f_i ⊘ f_l) ≤ T_f(r) + (curveMax f 0 - max (f i 0) (f l 0) + max (f i 0 - f l 0) 0)`. -/
theorem tropChar_div_le_tropCartanChar {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) (i l : Fin (m + 1)) {r : ℝ} (hr : 0 < r) :
    tropChar n (tropDiv (f i) (f l)) r ≤
      tropCartanChar f r + (curveMax f 0 - max (f i 0) (f l 0) + max (f i 0 - f l 0) 0) := by
  let w : ℕ → ℝ → ℝ := fun j x ↦ min (tropJump (f i) j x) (tropJump (f l) j x)
  obtain ⟨u, hu, _, hujumps⟩ := exists_tropEntire_with_jumps n w
    {x : ℝ | ∃ j ∈ Set.Icc 1 n, tropJump (f i) j x ≠ 0}
    (fun a b _ ↦ (finite_tropJump_ne_zero (hf.meromorphic i) a b).subset
      fun _ ⟨hxS, hxIcc⟩ ↦ ⟨hxIcc, hxS⟩)
    (fun x hx j hj ↦ by
      have h0 : tropJump (f i) j x = 0 := by by_contra hne; exact hx ⟨j, hj, hne⟩
      dsimp [w]; rw [h0, min_eq_left ((hf l).tropJump_nonneg x hj)])
    (fun j hj x ↦ le_min ((hf i).tropJump_nonneg x hj) ((hf l).tropJump_nonneg x hj))
    (Polynomial.C (f l 0)) (by simp)
  let hi : ℝ → ℝ := f i - u; let hl : ℝ → ℝ := f l - u
  have hhi : IsTropicalEntire n hi := ⟨(hf.meromorphic i).sub hu.isTropicalMeromorphic, fun x j hj ↦
    by rw [tropJump_sub (hf.meromorphic i) hu.isTropicalMeromorphic, hujumps x j hj]
       exact sub_nonneg.mpr (min_le_left _ _)⟩
  have hhl : IsTropicalEntire n hl := ⟨(hf.meromorphic l).sub hu.isTropicalMeromorphic, fun x j hj ↦
    by rw [tropJump_sub (hf.meromorphic l) hu.isTropicalMeromorphic, hujumps x j hj]
       exact sub_nonneg.mpr (min_le_right _ _)⟩
  have hcop : ∀ x : ℝ, ∀ j ∈ Set.Icc 1 n, ¬ (0 < tropJump hl j x ∧ 0 < tropJump hi j x) := by
    intro x j hj ⟨h1, h2⟩
    rw [tropJump_sub (hf.meromorphic l) hu.isTropicalMeromorphic, hujumps x j hj] at h1
    rw [tropJump_sub (hf.meromorphic i) hu.isTropicalMeromorphic, hujumps x j hj] at h2
    dsimp only [w] at h1 h2
    rcases le_total (tropJump (f i) j x) (tropJump (f l) j x) with hle | hge
    · rw [min_eq_left hle] at h2; linarith
    · rw [min_eq_right hge] at h1; linarith
  have hpair := tropCartanChar_pair_eq hhl hhi hcop hr
  have hmax_u : ∀ x : ℝ, curveMax ![hl, hi] x = max (f i x) (f l x) - u x := fun x ↦ by
    rw [curveMax_pair, max_comm]
    change max (f i x - u x) (f l x - u x) = max (f i x) (f l x) - u x
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, max_add_add_right]
  have hdiv : tropDiv (f i) (f l) = tropDiv hi hl := by ext x; simp [tropDiv_apply, hi, hl]
  have hdiv0 : tropDiv hi hl 0 = f i 0 - f l 0 := by simp [tropDiv_apply, hi, hl]
  rw [hdiv, show tropChar n (tropDiv hi hl) r =
      tropCartanChar ![hl, hi] r + max (tropDiv hi hl 0) 0 by linarith,
    tropCartanChar_def, tropCartanChar_def, hmax_u r, hmax_u (-r), hmax_u 0, hdiv0]
  linarith [tropJensen_ineq_of_entire hu hr, max_le (le_curveMax f i r) (le_curveMax f l r),
    max_le (le_curveMax f i (-r)) (le_curveMax f l (-r))]

/-- Existential `O(1)` form of the coordinate-quotient characteristic bound for any `n`-th
tropical holomorphic curve. -/
theorem exists_tropChar_div_le_tropCartanChar {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) (i l : Fin (m + 1)) :
    ∃ C : ℝ, ∀ r > 0, tropChar n (tropDiv (f i) (f l)) r ≤ tropCartanChar f r + C :=
  ⟨curveMax f 0 - max (f i 0) (f l 0) + max (f i 0 - f l 0) 0,
    fun _ hr ↦ tropChar_div_le_tropCartanChar hf i l hr⟩

/-! ### 4. Quadratic Curve Example Showing Pole Counting of `P ∘ f` Cannot Be Dropped -/

/-- First coordinate `f₀(x) = sgn(x^+) x^2` of the quadratic `2`-nd tropical holomorphic curve. -/
def example5F0 (x : ℝ) : ℝ := example1Fun x

/-- Second coordinate `f₁(x)` of the quadratic `2`-nd tropical holomorphic curve, equal to `-1/2`
for `x ≤ 0` and `(4 ⌊x / 2⌋ + 2) x - 2 ⌊x / 2⌋ (2 ⌊x / 2⌋ + 2) - 1/2` for `x > 0`. -/
def example5F1 (x : ℝ) : ℝ :=
  if x ≤ 0 then -(1 / 2)
  else (4 * (⌊x / 2⌋ : ℝ) + 2) * x - 2 * (⌊x / 2⌋ : ℝ) * (2 * (⌊x / 2⌋ : ℝ) + 2) - 1 / 2

private def example5SegPoly (k : ℕ) : ℝ[X] :=
  Polynomial.C (4 * (k : ℝ) + 2) * Polynomial.X -
    Polynomial.C (2 * (k : ℝ) * (2 * (k : ℝ) + 2) + 1 / 2)

private lemma example5SegPoly_eval (k : ℕ) (x : ℝ) :
    (example5SegPoly k).eval x =
      (4 * (k : ℝ) + 2) * x - 2 * (k : ℝ) * (2 * (k : ℝ) + 2) - 1 / 2 := by
  simp only [example5SegPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]; ring

private lemma example5SegPoly_natDegree_le (k : ℕ) : (example5SegPoly k).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))

private lemma example5F1_eq_segPoly (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2)) :
    example5F1 x = (example5SegPoly k).eval x := by
  rw [example5SegPoly_eval]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hpos : ¬ (2 * (k : ℝ) + 2 ≤ 0) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfl : ⌊(2 * (k : ℝ) + 2) / 2⌋ = ((k + 1 : ℕ) : ℤ) := by
      rw [show (2 * (k : ℝ) + 2) / 2 = (((k + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring,
        Int.floor_intCast]
    rw [example5F1, ite_eq_right hpos, hfl]; push_cast; ring
  · rcases le_or_gt x 0 with hx0 | hxpos
    · have hk0 : (k : ℝ) = 0 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
      rw [example5F1, ite_eq_left hx0, hk0, show x = 0 by linarith [hx.1]]; ring
    · have hfl : ⌊x / 2⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hx.1]
      rw [example5F1, ite_eq_right (not_le.mpr hxpos), hfl]; push_cast; rfl

private lemma isPiecewisePolyOn_of_eqOn_curve {n : ℕ} {f : ℝ → ℝ} {P : ℝ[X]}
    (hP : P.natDegree ≤ n) {a b : ℝ} (hEq : Set.EqOn f P.eval (Set.Icc a b)) :
    IsPiecewisePolyOn n f a b :=
  ⟨P.continuous.continuousOn.congr fun _ ht ↦ hEq ht, fun _ ↦
    ⟨1, fun i ↦ if i = 0 then a else b, fun _ ↦ P, rfl, rfl,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ ⟨hP, fun t ht ↦ by fin_cases i; exact hEq ht⟩⟩⟩

private lemma example5F1_meromorphic_one : IsTropicalMeromorphic 1 example5F1 := by
  have hpos : ∀ N : ℕ, IsPiecewisePolyOn 1 example5F1 0 (2 * (N : ℝ)) := fun N ↦ by
    induction N with
    | zero =>
      rw [Nat.cast_zero, mul_zero]
      exact isPiecewisePolyOn_of_eqOn_curve (P := Polynomial.C (-(1 / 2))) (by simp)
        fun _ ht ↦ by simp [example5F1, ht.2]
    | succ N ih =>
      exact ih.join (by positivity) (by push_cast; linarith) <|
        isPiecewisePolyOn_of_eqOn_curve (example5SegPoly_natDegree_le N) fun _ ht ↦
          example5F1_eq_segPoly N ⟨ht.1, by push_cast at ht; linarith [ht.2]⟩
  have hp : ∀ a b : ℝ, a ≤ b → IsPiecewisePolyOn 1 example5F1 a b := fun a b _ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (max b 0 / 2)
    have hneg : IsPiecewisePolyOn 1 example5F1 (min a 0) 0 :=
      isPiecewisePolyOn_of_eqOn_curve (P := Polynomial.C (-(1 / 2))) (by simp)
        fun _ ht ↦ by simp [example5F1, ht.2]
    exact (hneg.join (min_le_right a 0) (by positivity) (hpos N)).mono (min_le_left a 0)
      (by linarith [le_max_left b 0])
  exact ⟨continuous_iff_continuousAt.mpr fun x ↦ (hp (x - 1) (x + 1) (by linarith)).continuousOn
    |>.continuousAt (Icc_mem_nhds (by linarith) (by linarith)), hp⟩

/-- The piecewise-linear coordinate `example5F1` is `2`-nd tropical entire (in fact `1`-st
tropical entire). -/
theorem example5F1_entire : IsTropicalEntire 2 example5F1 := by
  have h1 : IsTropicalEntire 1 example5F1 := by
    refine ⟨example5F1_meromorphic_one, fun x j hj ↦ ?_⟩
    obtain rfl : j = 1 := le_antisymm hj.2 hj.1
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hr : rightPoly example5F1 x = Polynomial.C (-(1 / 2)) :=
        rightPoly_eq_of_eqOn (by linarith : 0 < -x / 2) fun t ht ↦ by
          simp [example5F1, show t ≤ 0 by linarith [ht.2]]
      have hl : leftPoly example5F1 x = Polynomial.C (-(1 / 2)) :=
        leftPoly_eq_of_eqOn zero_lt_one fun t ht ↦ by
          simp [example5F1, show t ≤ 0 by linarith [ht.2]]
      simp [tropJump_def, hr, hl]
    · have hr : rightPoly example5F1 0 = example5SegPoly 0 :=
        rightPoly_eq_of_eqOn (by norm_num : (0 : ℝ) < 2) fun _ ht ↦
          example5F1_eq_segPoly 0 ⟨by simpa using ht.1, by simpa using ht.2⟩
      have hl : leftPoly example5F1 0 = Polynomial.C (-(1 / 2)) :=
        leftPoly_eq_of_eqOn zero_lt_one fun _ ht ↦ by simp [example5F1, ht.2]
      rw [tropJump_def, hr, hl]; simp [example5SegPoly]
    · generalize hk_def : Nat.floor (x / 2) = k
      have hk_le : 2 * (k : ℝ) ≤ x := by linarith [hk_def ▸ Nat.floor_le (by linarith : 0 ≤ x / 2)]
      have hk_lt : x < 2 * (k : ℝ) + 2 := by linarith [hk_def ▸ Nat.lt_floor_add_one (x / 2)]
      have hr : rightPoly example5F1 x = example5SegPoly k :=
        rightPoly_eq_of_eqOn (sub_pos.mpr hk_lt) fun _ ht ↦
          example5F1_eq_segPoly k ⟨le_trans hk_le ht.1, by linarith [ht.2]⟩
      rcases eq_or_lt_of_le hk_le with hkeq | hklt
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; simp at hkeq; linarith
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        have hl : leftPoly example5F1 x = example5SegPoly k' :=
          leftPoly_eq_of_eqOn (by norm_num : (0 : ℝ) < 2) fun _ ht ↦
            example5F1_eq_segPoly k' ⟨by push_cast at hkeq; linarith [ht.1],
              by push_cast at hkeq; linarith [ht.2]⟩
        rw [tropJump_def, hr, hl, sgnRight_pos hx, sgnLeft_pos hx]; simp [example5SegPoly]
      · have hl : leftPoly example5F1 x = example5SegPoly k :=
          leftPoly_eq_of_eqOn (sub_pos.mpr hklt) fun _ ht ↦
            example5F1_eq_segPoly k ⟨by linarith [ht.1], le_trans ht.2 hk_lt.le⟩
        simp [tropJump_def, hr, hl, sgnRight_pos hx, sgnLeft_pos hx]
  refine ⟨h1.isTropicalMeromorphic.mono_deg (by omega), fun x j hj ↦ ?_⟩
  rcases (show j = 1 ∨ j = 2 by have := hj.1; have := hj.2; omega) with rfl | rfl
  · exact h1.tropJump_nonneg x ⟨le_rfl, le_rfl⟩
  · rw [tropJump_eq_zero_of_gt h1.isTropicalMeromorphic (by omega : 1 < 2) x]

/-- The pair `![example5F0, example5F1]` is a reduced representation of a `2`-nd tropical
holomorphic curve. -/
theorem example5_reduced : IsReducedRep 2 1 ![example5F0, example5F1] :=
  ⟨fun i ↦ by
    fin_cases i
    · exact example1Fun_nowhereVanishing.isTropicalEntire
    · exact example5F1_entire,
   fun x j hj ↦ ⟨0, example1Fun_nowhereVanishing.tropJump_eq_zero x hj⟩⟩

private lemma example5_tropCartanChar_bound {r : ℝ} (hr : 0 ≤ r) :
    |tropCartanChar ![example5F0, example5F1] r - r ^ 2 / 2| ≤ 1 / 4 := by
  have hF0 : curveMax ![example5F0, example5F1] 0 = 0 := by
    rw [curveMax_pair, example5F0, example1Fun_eq_sq_of_nonneg le_rfl, example5F1,
      ite_eq_left le_rfl]; norm_num
  have hFmr_lo : -(1 / 2 : ℝ) ≤ curveMax ![example5F0, example5F1] (-r) := by
    rw [curveMax_pair, example5F1, ite_eq_left (by linarith : -r ≤ 0)]; exact le_max_right _ _
  have hFmr_hi : curveMax ![example5F0, example5F1] (-r) ≤ 0 := by
    rw [curveMax_pair, example5F0, example1Fun_eq_neg_sq_of_nonpos (by linarith : -r ≤ 0),
      example5F1, ite_eq_left (by linarith : -r ≤ 0)]
    exact max_le (by nlinarith) (by norm_num)
  have hFr_lo : r ^ 2 ≤ curveMax ![example5F0, example5F1] r := by
    rw [curveMax_pair, example5F0, example1Fun_eq_sq_of_nonneg hr]; exact le_max_left _ _
  have hFr_hi : curveMax ![example5F0, example5F1] r ≤ r ^ 2 + 1 / 2 := by
    rw [curveMax_pair, example5F0, example1Fun_eq_sq_of_nonneg hr]
    refine max_le (by linarith) ?_
    rcases eq_or_lt_of_le hr with rfl | hrp
    · rw [example5F1, ite_eq_left le_rfl]; norm_num
    · let k := Nat.floor (r / 2)
      rw [example5F1_eq_segPoly k ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ r / 2)],
        by linarith [Nat.lt_floor_add_one (r / 2)]⟩, example5SegPoly_eval]
      nlinarith [sq_nonneg (r - (2 * (k : ℝ) + 1))]
  rw [tropCartanChar_def, hF0, abs_le]; constructor <;> linarith

/-- The tropical Cartan characteristic of `![example5F0, example5F1]` satisfies
`T_f(r) / (r^2 / 2) → 1` as `r → ∞`. -/
theorem example5_tropCartanChar_asymp :
    Filter.Tendsto (fun r ↦ tropCartanChar ![example5F0, example5F1] r / (r ^ 2 / 2))
      Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto (fun r ↦ tropCartanChar ![example5F0, example5F1] r / (r ^ 2 / 2) - 1)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := (1 / 2 : ℝ)).div_atTop Filter.tendsto_id)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr2 : 0 < r ^ 2 / 2 := by positivity
    rw [Real.norm_eq_abs, show tropCartanChar ![example5F0, example5F1] r / (r ^ 2 / 2) - 1 =
      (tropCartanChar ![example5F0, example5F1] r - r ^ 2 / 2) / (r ^ 2 / 2) by field_simp,
      abs_div, abs_of_pos hr2]
    calc |tropCartanChar ![example5F0, example5F1] r - r ^ 2 / 2| / (r ^ 2 / 2)
        ≤ (1 / 4 : ℝ) / (r ^ 2 / 2) :=
          div_le_div_of_nonneg_right (example5_tropCartanChar_bound (by linarith)) hr2.le
      _ ≤ (1 / 2 : ℝ) / r := by
          rw [show (1 / 4 : ℝ) / (r ^ 2 / 2) = (1 / 2 : ℝ) / r ^ 2 by ring]
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
  simpa using hsub.add_const (1 : ℝ)

private def example5Pole (k : ℕ) : ℝ := 2 * (k : ℝ) + 1 - Real.sqrt 2 / 2

private lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨by nlinarith [Real.sqrt_nonneg 2], by nlinarith [Real.sqrt_nonneg 2]⟩

private lemma example5Pole_jump (k : ℕ) :
    tropJump (tropAdd example5F0 example5F1) 2 (example5Pole k) = -1 := by
  have ⟨hgt1, hlt2⟩ := sqrt_two_bounds
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let δ : ℝ := 1 - Real.sqrt 2 / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hpos : 0 < example5Pole k := by dsimp [example5Pole]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiff : ∀ t : ℝ, (example5SegPoly k).eval t - t ^ 2 =
      1 / 2 - (t - (2 * (k : ℝ) + 1)) ^ 2 := fun t ↦ by rw [example5SegPoly_eval]; ring
  have hl : leftPoly (tropAdd example5F0 example5F1) (example5Pole k) = Polynomial.X ^ 2 := by
    refine leftPoly_eq_of_eqOn hδ fun t ht ↦ ?_
    have hIcc : t ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) :=
      ⟨by dsimp [example5Pole, δ] at ht; linarith [ht.1],
        by dsimp [example5Pole] at ht; linarith [ht.2]⟩
    rw [tropAdd_apply, example5F0, example1Fun_eq_sq_of_nonneg (le_trans (by positivity) hIcc.1),
      example5F1_eq_segPoly k hIcc]
    have h1 : t - (2 * (k : ℝ) + 1) ≤ -(Real.sqrt 2 / 2) := by
      dsimp [example5Pole] at ht; linarith [ht.2]
    simp [max_eq_left (show (example5SegPoly k).eval t ≤ t ^ 2 by nlinarith [hdiff t])]
  have hr : rightPoly (tropAdd example5F0 example5F1) (example5Pole k) = example5SegPoly k := by
    refine rightPoly_eq_of_eqOn hδ fun t ht ↦ ?_
    have hIcc : t ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) :=
      ⟨by dsimp [example5Pole] at ht; linarith [ht.1],
        by dsimp [example5Pole, δ] at ht; linarith [ht.2]⟩
    rw [tropAdd_apply, example5F0, example1Fun_eq_sq_of_nonneg (le_trans (by positivity) hIcc.1),
      example5F1_eq_segPoly k hIcc]
    have h1 : -(Real.sqrt 2 / 2) ≤ t - (2 * (k : ℝ) + 1) := by
      dsimp [example5Pole] at ht; linarith [ht.1]
    have h2 : t - (2 * (k : ℝ) + 1) ≤ Real.sqrt 2 / 2 := by
      dsimp [example5Pole, δ] at ht; linarith [ht.2]
    rw [max_eq_right (show t ^ 2 ≤ (example5SegPoly k).eval t by nlinarith [hdiff t])]
  rw [tropJump_def, hr, hl, sgnRight_pos hpos, sgnLeft_pos hpos,
    Polynomial.iterate_derivative_eq_zero ((example5SegPoly_natDegree_le k).trans_lt (by omega))]
  simp [Function.iterate_succ_apply']

private lemma sum_sq_range (N : ℕ) :
    6 * ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma example5_counting_lower_bound {r : ℝ} (hr : 0 < r) :
    ((Nat.floor (r / 2) : ℝ) * ((Nat.floor (r / 2) : ℝ) - 1) *
      (2 * (Nat.floor (r / 2) : ℝ) - 1)) / 3 ≤
      ∑ j ∈ Finset.Icc 1 2, tropCounting (tropAdd example5F0 example5F1) j r := by
  classical
  let h := tropAdd example5F0 example5F1
  have hh_mer : IsTropicalMeromorphic 2 h :=
    example1Fun_meromorphic.tropAdd example5F1_entire.isTropicalMeromorphic
  have hsum_ge : tropCounting h 2 r ≤ ∑ j ∈ Finset.Icc 1 2, tropCounting h j r := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by omega)]
    linarith [tropCounting_nonneg hh_mer ⟨le_rfl, by omega⟩ r]
  let N := Nat.floor (r / 2); let A := (Finset.range N).image example5Pole
  let S := (finite_tropJump_ne_zero hh_mer (-r) r).toFinset ∪ A
  have ⟨hgt1, hlt2⟩ := sqrt_two_bounds
  have h2N : 2 * (N : ℝ) ≤ r := by linarith [Nat.floor_le (by linarith : 0 ≤ r / 2)]
  have hA_sub : A ⊆ S.filter (fun x ↦ -r < x ∧ x < r) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk : k + 1 ≤ N)
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx,
      by dsimp [example5Pole]; linarith [Nat.cast_nonneg (α := ℝ) k],
      by dsimp [example5Pole]; linarith⟩
  have hinj : Function.Injective example5Pole := fun a b hab ↦ by
    dsimp [example5Pole] at hab; exact_mod_cast (show (a : ℝ) = (b : ℝ) by linarith)
  have hcnt_ge : 2 * ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 ≤ tropCounting h 2 r := by
    rw [tropCounting_eq_sum hh_mer ⟨by omega, le_rfl⟩ r (S := S) fun x hx hlt ↦
      Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr
        ⟨⟨hx.1.le, hx.2.le⟩, 2, ⟨by omega, le_rfl⟩, hlt.ne⟩)]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ ↦
        mul_nonneg (le_max_right _ _) (sq_nonneg _)) (by norm_num))
    rw [Finset.sum_image fun _ _ _ _ heq ↦ hinj heq]
    have hterm : ∑ k ∈ Finset.range N, 4 * ((N - 1 - k : ℕ) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.range N,
          max (-tropJump h 2 (example5Pole k)) 0 * (r - |example5Pole k|) ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hk_pos : 0 < example5Pole k := by
        dsimp [example5Pole]; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [example5Pole_jump k, neg_neg, max_eq_left zero_le_one, one_mul, abs_of_pos hk_pos]
      have hcast : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hbound : 2 * ((N - 1 - k : ℕ) : ℝ) ≤ r - example5Pole k := by
        rw [hcast]; dsimp [example5Pole]; linarith
      nlinarith [show 0 ≤ 2 * ((N - 1 - k : ℕ) : ℝ) by positivity]
    rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k ↦ (k : ℝ) ^ 2) N] at hterm; linarith
  linarith [sum_sq_range N]

/-- For the reduced `2`-nd tropical holomorphic curve `![example5F0, example5F1]`, the Cartan
characteristic is negligible compared to the pole counting function of `example5F0 ⊕ example5F1`:
`T_f(r) / ∑_{j=1}^2 N^{(j)}(r, f₀ ⊕ f₁) → 0` as `r → ∞`. -/
theorem example5_cartan_isLittleO_counting :
    Filter.Tendsto
      (fun r ↦ tropCartanChar ![example5F0, example5F1] r /
        (∑ j ∈ Finset.Icc 1 2, tropCounting (tropAdd example5F0 example5F1) j r))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := (96 : ℝ)).div_atTop Filter.tendsto_id)
  · filter_upwards [Filter.eventually_ge_atTop (8 : ℝ)] with r hr
    have hhh := example1Fun_meromorphic.tropAdd example5F1_entire.isTropicalMeromorphic
    exact div_nonneg (tropCartanChar_nonneg example5_reduced.1 (by linarith))
      (Finset.sum_nonneg fun j hj ↦ tropCounting_nonneg hhh (Finset.mem_Icc.mp hj) r)
  · filter_upwards [Filter.eventually_ge_atTop (8 : ℝ)] with r hr
    let N := Nat.floor (r / 2)
    have hN_gt : r / 2 - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one (r / 2)]
    have hprod : r ^ 3 / 96 ≤ ((N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1)) / 3 := by
      have h12 : (r / 4) * (r / 4) ≤ (N : ℝ) * ((N : ℝ) - 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      have h123 : (r / 4) * (r / 4) * (r / 2) ≤ (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) :=
        mul_le_mul h12 (by linarith) (by positivity) (by nlinarith)
      linarith
    have hN_ge := hprod.trans (example5_counting_lower_bound (r := r) (by linarith))
    have hT_le : tropCartanChar ![example5F0, example5F1] r ≤ r ^ 2 := by
      have hb := (abs_le.mp (example5_tropCartanChar_bound (r := r) (by linarith))).2; nlinarith
    calc tropCartanChar ![example5F0, example5F1] r /
          (∑ j ∈ Finset.Icc 1 2, tropCounting (tropAdd example5F0 example5F1) j r)
        ≤ r ^ 2 / (r ^ 3 / 96) := div_le_div₀ (by positivity) hT_le (by positivity) hN_ge
      _ = 96 / r := by field_simp

/-! ### 5. Homogeneous Tropical Polynomials and Second Main Theorem -/

/-- The finite set of all mixed multi-indices `I : Fin (m + 1) → ℕ` with total degree
`∑ k, I k = d` and each exponent strictly less than `d`. -/
def mixedMultiIndexFinset (m d : ℕ) :
    Finset {I : Fin (m + 1) → ℕ // (∑ k, I k) = d ∧ ∀ k, I k < d} :=
  Finset.subtype (fun I : Fin (m + 1) → ℕ ↦ (∑ k, I k) = d ∧ ∀ k, I k < d)
    (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range d)

theorem mem_mixedMultiIndexFinset {m d : ℕ}
    (I : {I : Fin (m + 1) → ℕ // (∑ k, I k) = d ∧ ∀ k, I k < d}) :
    I ∈ mixedMultiIndexFinset m d := by
  simpa only [mixedMultiIndexFinset, Finset.mem_subtype, Fintype.mem_piFinset, Finset.mem_range]
    using I.2.2

/-- Evaluation of a degree-`d` homogeneous tropical polynomial with finite pure-power coefficients
`α : Fin (m + 1) → ℝ` and mixed-monomial coefficients `β` in `WithBot ℝ` (`ℝ ∪ {-∞}`) on a
coordinate tuple `f : Fin (m + 1) → ℝ → ℝ`. -/
def evalTropHomogPoly {m : ℕ} (d : ℕ) (α : Fin (m + 1) → ℝ)
    (β : {I : Fin (m + 1) → ℕ // (∑ k, I k) = d ∧ ∀ k, I k < d} → WithBot ℝ)
    (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  let pure := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ α k + (d : ℝ) * f k x)
  let mixed : WithBot ℝ :=
    (mixedMultiIndexFinset m d).sup (fun I ↦ (β I).map (· + ∑ k, (I.1 k : ℝ) * f k x))
  max pure (WithBot.unbotD pure mixed)

private lemma max_unbotD_sup_coe (p v : ℝ) (w : WithBot ℝ) :
    max p (WithBot.unbotD p ((v : WithBot ℝ) ⊔ w)) = max (max p (WithBot.unbotD p w)) v := by
  cases w with
  | bot => simp
  | coe u =>
    rw [show (v : WithBot ℝ) ⊔ (u : WithBot ℝ) = ((max v u : ℝ) : WithBot ℝ) from rfl,
      WithBot.unbotD_coe, WithBot.unbotD_coe, max_comm v u, ← max_assoc]

private lemma isTropicalMeromorphic_max_unbotD_sup {ι : Type*} {n : ℕ} (s : Finset ι)
    {p : ℝ → ℝ} (hp : IsTropicalMeromorphic n p) (c : ι → WithBot ℝ)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, IsTropicalMeromorphic n (g i)) :
    IsTropicalMeromorphic n
      (fun x ↦ max (p x) (WithBot.unbotD (p x) (s.sup (fun i ↦ (c i).map (· + g i x))))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, WithBot.unbotD_bot, max_self] using hp
  | insert a t ha ih =>
    have ih' := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    cases hca : c a with
    | bot =>
      have heq : (fun x ↦ max (p x) (WithBot.unbotD (p x)
          ((insert a t).sup (fun i ↦ (c i).map (· + g i x))))) =
          fun x ↦ max (p x) (WithBot.unbotD (p x) (t.sup (fun i ↦ (c i).map (· + g i x)))) := by
        ext x; simp [Finset.sup_insert, hca]
      exact heq ▸ ih'
    | coe r =>
      have heq : (fun x ↦ max (p x) (WithBot.unbotD (p x)
          ((insert a t).sup (fun i ↦ (c i).map (· + g i x))))) =
          fun x ↦ max (max (p x) (WithBot.unbotD (p x) (t.sup (fun i ↦ (c i).map (· + g i x)))))
            (r + g a x) := by
        ext x; simp only [Finset.sup_insert, hca, WithBot.map_coe]
        exact max_unbotD_sup_coe (p x) (r + g a x) _
      exact heq ▸ ih'.max
        ((isTropicalMeromorphic_const n r).add (hg a (Finset.mem_insert_self a t)))

/-- Composing a degree-`d` homogeneous tropical polynomial with an `n`-th tropical holomorphic
curve produces an `n`-th tropical meromorphic function. -/
theorem evalTropHomogPoly_meromorphic {n m : ℕ} (d : ℕ) (α : Fin (m + 1) → ℝ)
    (β : {I : Fin (m + 1) → ℕ // (∑ k, I k) = d ∧ ∀ k, I k < d} → WithBot ℝ)
    {f : Fin (m + 1) → ℝ → ℝ} (hf : IsTropHolomorphicCurve n m f) :
    IsTropicalMeromorphic n (evalTropHomogPoly d α β f) := by
  have hpure : IsTropicalMeromorphic n
      (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ α k + (d : ℝ) * f k x)) :=
    finset_sup'_closed (fun _ _ ↦ IsTropicalMeromorphic.max) Finset.univ_nonempty fun k _ ↦
      (isTropicalMeromorphic_const n (α k)).add ((hf.meromorphic k).smul (d : ℝ))
  refine isTropicalMeromorphic_max_unbotD_sup (mixedMultiIndexFinset m d) hpure β fun I _ ↦
    isTropicalMeromorphic_finset_sum Finset.univ fun k _ ↦ (hf.meromorphic k).smul (I.1 k : ℝ)

private lemma coe_evalTropHomogPoly {m : ℕ} (d : ℕ) (α : Fin (m + 1) → ℝ)
    (β : {I : Fin (m + 1) → ℕ // (∑ k, I k) = d ∧ ∀ k, I k < d} → WithBot ℝ)
    (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    ((evalTropHomogPoly d α β f x : ℝ) : WithBot ℝ) =
      max ((Finset.univ.sup' Finset.univ_nonempty (fun k ↦ α k + (d : ℝ) * f k x) : ℝ) : WithBot ℝ)
        ((mixedMultiIndexFinset m d).sup (fun I ↦ (β I).map (· + ∑ k, (I.1 k : ℝ) * f k x))) := by
  dsimp only [evalTropHomogPoly]
  generalize (mixedMultiIndexFinset m d).sup
    (fun I ↦ (β I).map (· + ∑ k, (I.1 k : ℝ) * f k x)) = w
  cases w <;> simp

/-- The `n`-th tropical second main theorem for a degree-`d` homogeneous tropical polynomial with
finite pure-power coefficients `α` and `WithBot ℝ` mixed-monomial coefficients `β`:
`T_f(r) = (1 / d) * (∑_{j=1}^n N^{(j)}(r, 1₀ ⊘ (P ∘ f)) - ∑_{j=1}^n N^{(j)}(r, P ∘ f)) + O(1)`. -/
theorem tropSMT_homogPoly {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve n m f) {d : ℕ} (hd : 0 < d) (α : Fin (m + 1) → ℝ)
    (β : {I : Fin (m + 1) → ℕ // (∑ k, I k) = d ∧ ∀ k, I k < d} → WithBot ℝ) :
    ∃ C : ℝ, ∀ r > 0,
      |tropCartanChar f r - (1 / (d : ℝ)) *
        ((∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv (evalTropHomogPoly d α β f)) j r) -
          (∑ j ∈ Finset.Icc 1 n, tropCounting (evalTropHomogPoly d α β f) j r))| ≤ C := by
  let P := evalTropHomogPoly d α β f
  have hP_mer := evalTropHomogPoly_meromorphic d α β hf
  let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  let Bpure : ℝ := Finset.univ.sup' Finset.univ_nonempty α
  let B : ℝ := max Bpure (WithBot.unbotD Bpure ((mixedMultiIndexFinset m d).sup β))
  have hβ_le : ∀ I, β I ≤ (B : WithBot ℝ) := fun I ↦ by
    refine (Finset.le_sup (f := β) (mem_mixedMultiIndexFinset I)).trans ?_
    dsimp only [B]
    cases (mixedMultiIndexFinset m d).sup β with
    | bot => exact bot_le
    | coe v => simp only [WithBot.unbotD_coe, WithBot.coe_le_coe]; exact le_max_right _ _
  have hlo : ∀ x : ℝ, γ + (d : ℝ) * curveMax f x ≤ P x := fun x ↦ by
    obtain ⟨k, hk⟩ := exists_curveMax_eq f x
    dsimp only [P, evalTropHomogPoly]
    refine le_trans ?_ (le_trans (Finset.le_sup' (fun j ↦ α j + (d : ℝ) * f j x)
      (Finset.mem_univ k)) (le_max_left _ _))
    rw [hk]; gcongr; exact Finset.inf'_le α (Finset.mem_univ k)
  have hhi : ∀ x : ℝ, P x ≤ B + (d : ℝ) * curveMax f x := fun x ↦ by
    rw [← WithBot.coe_le_coe, coe_evalTropHomogPoly]
    refine max_le ?_ (Finset.sup_le fun I _ ↦ ?_)
    · rw [WithBot.coe_le_coe]
      exact Finset.sup'_le _ _ fun k _ ↦
        add_le_add (le_trans (Finset.le_sup' α (Finset.mem_univ k)) (le_max_left _ _))
          (mul_le_mul_of_nonneg_left (le_curveMax f k x) (Nat.cast_nonneg d))
    · cases hβI : β I with
      | bot => simp
      | coe c =>
        simp only [WithBot.map_coe, WithBot.coe_le_coe]
        have hcB : c ≤ B := by have := hβ_le I; rwa [hβI, WithBot.coe_le_coe] at this
        have hdeg : (∑ k : Fin (m + 1), (I.1 k : ℝ)) = (d : ℝ) := by exact_mod_cast I.2.1
        have hsum_le : ∑ k : Fin (m + 1), (I.1 k : ℝ) * f k x ≤ (d : ℝ) * curveMax f x :=
          calc ∑ k : Fin (m + 1), (I.1 k : ℝ) * f k x
              ≤ ∑ k : Fin (m + 1), (I.1 k : ℝ) * curveMax f x := Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (le_curveMax f k x) (Nat.cast_nonneg _)
            _ = (∑ k : Fin (m + 1), (I.1 k : ℝ)) * curveMax f x := (Finset.sum_mul ..).symm
            _ = (d : ℝ) * curveMax f x := by rw [hdeg]
        linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨(B - γ) / (d : ℝ), fun r hr ↦ ?_⟩
  have hmid_lo : (d : ℝ) * tropCartanChar f r - (B - γ) ≤ (P r + P (-r)) / 2 - P 0 := by
    rw [tropCartanChar_def]; linarith [hlo r, hlo (-r), hhi 0]
  have hmid_hi : (P r + P (-r)) / 2 - P 0 ≤ (d : ℝ) * tropCartanChar f r + (B - γ) := by
    rw [tropCartanChar_def]; linarith [hhi r, hhi (-r), hlo 0]
  rw [sum_tropCounting_tropInv_sub_sum_tropCounting hP_mer hr, abs_le,
    show tropCartanChar f r - (1 / (d : ℝ)) * ((P r + P (-r)) / 2 - P 0) =
      ((d : ℝ) * tropCartanChar f r - ((P r + P (-r)) / 2 - P 0)) / (d : ℝ) by field_simp]
  exact ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hd_pos.le,
    div_le_div_of_nonneg_right (by linarith) hd_pos.le⟩

/-! ### 6. Tropical Homogeneous Fermat Polynomial Corollary (`n = 1`) -/

/-- Evaluation of the degree-`d` tropical homogeneous Fermat polynomial
`P(x) = ⨁_{k=0}^m (α_k ⊗ x_k^{⊗ d})` on a coordinate tuple `f : Fin (m + 1) → ℝ → ℝ`. -/
def evalTropFermatPoly {m : ℕ} (d : ℕ) (α : Fin (m + 1) → ℝ)
    (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ α k + (d : ℝ) * f k x)
theorem evalTropFermatPoly_def {m : ℕ} (d : ℕ) (α : Fin (m + 1) → ℝ)
    (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    evalTropFermatPoly d α f x =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ α k + (d : ℝ) * f k x) := rfl

theorem evalTropFermatPoly_eq_homogPoly {m : ℕ} (d : ℕ) (α : Fin (m + 1) → ℝ)
    (f : Fin (m + 1) → ℝ → ℝ) :
    evalTropFermatPoly d α f = evalTropHomogPoly d α (fun _ ↦ ⊥) f := by
  ext x; simp [evalTropFermatPoly, evalTropHomogPoly]

/-- For a `1`-st tropical holomorphic curve, composing with a tropical homogeneous Fermat
polynomial of degree `d` yields a `1`-st tropical entire function. -/
theorem evalTropFermatPoly_entire_one {m : ℕ} (d : ℕ) (α : Fin (m + 1) → ℝ)
    {f : Fin (m + 1) → ℝ → ℝ} (hf : IsTropHolomorphicCurve 1 m f) :
    IsTropicalEntire 1 (evalTropFermatPoly d α f) :=
  finset_sup'_closed (fun _ _ ↦ IsTropicalEntire.max_one) Finset.univ_nonempty fun k _ ↦
    (isTropicalEntire_const 1 (α k)).add ((hf k).smul (Nat.cast_nonneg d))

/-- Classical `n = 1` tropical second main theorem for a degree-`d` tropical homogeneous Fermat
polynomial: `T_f(r) = (1 / d) * N^{(1)}(r, 1₀ ⊘ (P ∘ f)) + O(1)`. -/
theorem tropSMT_tropFermat_one {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve 1 m f) {d : ℕ} (hd : 0 < d) (α : Fin (m + 1) → ℝ) :
    ∃ C : ℝ, ∀ r > 0,
      |tropCartanChar f r -
        (1 / (d : ℝ)) * tropCounting (tropInv (evalTropFermatPoly d α f)) 1 r| ≤ C := by
  obtain ⟨C, hC⟩ := tropSMT_homogPoly hf hd α (fun _ ↦ ⊥)
  refine ⟨C, fun r hr ↦ ?_⟩
  have h := hC r hr
  rw [← evalTropFermatPoly_eq_homogPoly, Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_singleton, tropCounting_eq_zero_of_entire (evalTropFermatPoly_entire_one d α hf)
      ⟨le_rfl, le_rfl⟩ r, sub_zero] at h
  exact h

end Papers.arxiv_2602_03500
