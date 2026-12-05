module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.BracketKernel
public import PaperLib.Dynamics.NilfactorGowers.Nilmanifold
public import PaperLib.Dynamics.NilfactorGowers.TotalEquidistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_30078.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heisenberg Nilmanifolds, Mal'cev Coordinates, and Equidistribution Observables

Shared nilmanifold infrastructure for Khalid Younis, *Sets whose differences avoid a bracket
quadratic* (`arXiv:2608.30078`), under standard Lean axioms:

* Theorem 2.1 (`green_tao_quantitative_total_equidistribution`), directly instantiating
  `QuotientGroup.green_tao_total_equidistribution`.
* Exact Mal'cev coordinate laws for $G_1 = \mathrm{Heis}_3(\mathbb{R})$ and
  $\Gamma_1 = \mathrm{Heis}_3(\mathbb{Z})$ (`heisStructConst`, `heisDeg`, `malcevToHeis`,
  `heisToMalcev`) and abelian coordinate structures (`zeroStructConst`) for $G_2/\Gamma_2$ and
  $G_3/\Gamma_3$.
* Periodic Lipschitz cutoff bounds (`integral_one_sub_torusCutoff_le`,
  `integral_one_sub_torusCutoff_mul_le`) and smoothed observables $(F_i, \Psi_i)$ on
  $G_1/\Gamma_1$, $G_2/\Gamma_2$, $G_3/\Gamma_3$ with unified equidistribution engines
  (`equidG1_bound`, `equidG2_prog_bound`, `equidG3_prog_approx`).
* Uniform arithmetic progression block partitions (`apBlockBase`,
  `sum_Icc_eq_ap_blocks_add_tail`) and Riemann sum-to-integral approximation
  (`norm_sum_sub_integral_le`).

## Main declarations

* `Papers.«arxiv-2608.30078».green_tao_quantitative_total_equidistribution` (Theorem 2.1).
* `Papers.«arxiv-2608.30078».heisStructConst`, `Papers.«arxiv-2608.30078».heisDeg`,
  `Papers.«arxiv-2608.30078».malcevToHeis`, `Papers.«arxiv-2608.30078».heisToMalcev`,
  `Papers.«arxiv-2608.30078».zeroStructConst`.
* `Papers.«arxiv-2608.30078».F1Heis`, `Papers.«arxiv-2608.30078».F1Coord`,
  `Papers.«arxiv-2608.30078».Psi1Coord`, `Papers.«arxiv-2608.30078».Psi1F1Coord`,
  `Papers.«arxiv-2608.30078».equidG1_bound`.
* `Papers.«arxiv-2608.30078».g2Map`, `Papers.«arxiv-2608.30078».F2Coord`,
  `Papers.«arxiv-2608.30078».Psi2Coord`, `Papers.«arxiv-2608.30078».Psi2F2Coord`,
  `Papers.«arxiv-2608.30078».equidG2_prog_bound`.
* `Papers.«arxiv-2608.30078».g3Map`, `Papers.«arxiv-2608.30078».F3Coord`,
  `Papers.«arxiv-2608.30078».Psi3Coord`, `Papers.«arxiv-2608.30078».Psi3F3Coord`,
  `Papers.«arxiv-2608.30078».equidG3_prog_approx`.
* `Papers.«arxiv-2608.30078».apBlockBase`,
  `Papers.«arxiv-2608.30078».sum_Icc_eq_ap_blocks_add_tail`,
  `Papers.«arxiv-2608.30078».norm_sum_sub_integral_le`.

## Source correspondence (`main.tex`, `arXiv:2608.30078`)

* Section 2 (`\label{GTequid}`, lines 168–171): `green_tao_quantitative_total_equidistribution`.
* Section 3 (lines 195–268): `heisStructConst`, `malcevToHeis`, `F1Heis`, `F1Coord`,
  `Psi1Coord`, `Psi1F1Coord`, `equidG1_bound`.
* Sections 4 & 6.2 (lines 284–400, 723–746): `g2Map`, `F2Coord`, `Psi2Coord`, `Psi2F2Coord`,
  `equidG2_prog_bound`.
* Sections 5 & 6.3 (lines 463–658, 827–913): `g3Map`, `F3Coord`, `Psi3Coord`, `Psi3F3Coord`,
  `equidG3_prog_approx`, `apBlockBase`, `sum_Icc_eq_ap_blocks_add_tail`,
  `norm_sum_sub_integral_le`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Manifold

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Theorem 2.1 (Green–Tao Quantitative Total Equidistribution) -/

section Theorem21

universe u

/-- **Theorem 2.1** (Green–Tao quantitative total equidistribution): for every filtration degree
`d ≥ 1` and dimension `m ≥ 1`, there exists `A ≥ 1` such that every `m`-dimensional filtered
Mal'cev nilmanifold `(G/Γ, F, X)` of complexity at most `Q` satisfies the total quantitative
polynomial orbit dichotomy at exponent `A`. -/
theorem green_tao_quantitative_total_equidistribution {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (Q : ℝ) (G : Type u) [Group G] [MetricSpace G]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) G] [LieGroup (𝓡 m) ∞ G]
        (F : ℕ → Subgroup G) (Γ : Subgroup G)
        [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
        (X : Module.Basis (Fin m) ℝ (LeftInvariantDerivation (𝓡 m) G)),
        QuotientGroup.HasMalcevComplexityAtMost d F Γ X Q →
        QuotientGroup.HasTotalOrbitDichotomy d F Γ μ X Q A :=
  QuotientGroup.green_tao_total_equidistribution hd hm

end Theorem21

/-! ### Section 2: Heisenberg Group `G₁`, Lattice `Γ₁`, and Coordinate Mal'cev Structures -/

/-- Lie structure constants for the $3$-dimensional Heisenberg Lie algebra (`[X₁, X₂] = X₃`). -/
def heisStructConst : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 2 then 1 else if i = 1 ∧ j = 0 ∧ r = 2 then -1 else 0

lemma heisStructConst_def : heisStructConst =
    fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 2 then 1 else if i = 1 ∧ j = 0 ∧ r = 2 then -1 else 0 :=
  by rfl

theorem heisStructConst_apply (i j r : Fin 3) :
    heisStructConst i j r =
      if i = 0 ∧ j = 1 ∧ r = 2 then 1 else if i = 1 ∧ j = 0 ∧ r = 2 then -1 else 0 := by rfl

/-- Weighted degree profile `(D, D, 2D)` on the $3$-dimensional Heisenberg group. -/
def heisDeg (D : ℕ) : Fin 3 → ℕ := ![D, D, 2 * D]

lemma heisDeg_def (D : ℕ) : heisDeg D = ![D, D, 2 * D] := by rfl
@[simp] theorem heisDeg_zero (D : ℕ) : heisDeg D 0 = D := by rfl
@[simp] theorem heisDeg_one (D : ℕ) : heisDeg D 1 = D := by rfl
@[simp] theorem heisDeg_two (D : ℕ) : heisDeg D 2 = 2 * D := by rfl

private lemma heisStructConst_strict :
    ∀ i j r : Fin 3, r ≤ max i j → heisStructConst i j r = 0 := by
  intro i j r h; fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [heisStructConst_apply]

private lemma heisStructConst_skew :
    ∀ i j r : Fin 3, heisStructConst i j r = -heisStructConst j i r := by
  intro i j r; fin_cases i <;> fin_cases j <;> fin_cases r <;> simp [heisStructConst_apply]

/-- Exact Baker–Campbell–Hausdorff coordinate multiplication for `heisStructConst`. -/
theorem bchCoord_heisStructConst (x y : Fin 3 → ℝ) :
    QuotientGroup.bchCoord heisStructConst x y =
      ![x 0 + y 0, x 1 + y 1, x 2 + y 2 + (x 0 * y 1 - x 1 * y 0) / 2] := by
  let W : Fin 3 → Polynomial ℝ := ![Polynomial.C (x 0) + Polynomial.C (y 0) * Polynomial.X,
    Polynomial.C (x 1) + Polynomial.C (y 1) * Polynomial.X,
    Polynomial.C (x 2) + Polynomial.C (y 2 + (x 0 * y 1 - x 1 * y 0) / 2) * Polynomial.X]
  have hW_deriv (j : Fin 3) : (W j).derivative = (![Polynomial.C (y 0), Polynomial.C (y 1),
      Polynomial.C (y 2 + (x 0 * y 1 - x 1 * y 0) / 2)] : Fin 3 → Polynomial ℝ) j := by
    fin_cases j <;> simp [W]
  have had1 (r : Fin 3) : QuotientGroup.adPoly heisStructConst W (fun j ↦ (W j).derivative) r =
      (![0, 0, Polynomial.C (x 0 * y 1 - x 1 * y 0)] : Fin 3 → Polynomial ℝ) r := by
    rw [QuotientGroup.adPoly_def]; simp_rw [hW_deriv]
    fin_cases r <;>
      simp [Fin.sum_univ_three, heisStructConst_apply, Algebra.algebraMap_self, W]; ring
  have had2 (r : Fin 3) : QuotientGroup.adPoly heisStructConst W
      (QuotientGroup.adPoly heisStructConst W (fun j ↦ (W j).derivative)) r = 0 := by
    rw [QuotientGroup.adPoly_def]; simp_rw [had1]
    fin_cases r <;> simp [Fin.sum_univ_three, heisStructConst_apply]
  have hW_eq : W = QuotientGroup.bchPoly heisStructConst x y := by
    refine QuotientGroup.bchPoly_unique heisStructConst_strict
      (fun r ↦ by fin_cases r <;> simp [W]) fun r ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      QuotientGroup.iterAdPoly_zero, QuotientGroup.iterAdPoly_succ, QuotientGroup.iterAdPoly_zero,
      QuotientGroup.iterAdPoly_succ, QuotientGroup.iterAdPoly_succ, QuotientGroup.iterAdPoly_zero,
      hW_deriv, had1, had2]
    fin_cases r <;> [norm_num; norm_num; norm_num]
    ext n; simp [Polynomial.coeff_C]; split_ifs <;> ring
  ext r; rw [QuotientGroup.bchCoord_def, ← hW_eq]; fin_cases r <;> simp [W]; ring

theorem malcevToExp_heisStructConst (t : Fin 3 → ℝ) :
    QuotientGroup.malcevToExp heisStructConst t = ![t 0, t 1, t 2 + t 0 * t 1 / 2] := by
  rw [QuotientGroup.malcevToExp_def, QuotientGroup.malcevToExpAux_succ,
    QuotientGroup.malcevToExpAux_succ, QuotientGroup.malcevToExpAux_succ,
    QuotientGroup.malcevToExpAux_zero]
  simp only [show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega,
    show (2 : ℕ) < 3 by omega, ↓reduceDIte, bchCoord_heisStructConst]
  ext r; fin_cases r <;> simp; ring

theorem expToMalcev_heisStructConst (x : Fin 3 → ℝ) :
    QuotientGroup.expToMalcev heisStructConst x = ![x 0, x 1, x 2 - x 0 * x 1 / 2] := by
  have hx : QuotientGroup.malcevToExp heisStructConst ![x 0, x 1, x 2 - x 0 * x 1 / 2] = x := by
    rw [malcevToExp_heisStructConst]; ext r; fin_cases r <;> simp
  conv_lhs => rw [← hx]
  exact QuotientGroup.expToMalcev_malcevToExp heisStructConst_strict _

theorem malcevMul_heisStructConst (t u : Fin 3 → ℝ) :
    QuotientGroup.malcevMul heisStructConst t u =
      ![t 0 + u 0, t 1 + u 1, t 2 + u 2 - t 1 * u 0] := by
  rw [QuotientGroup.malcevMul_def, malcevToExp_heisStructConst, malcevToExp_heisStructConst,
    bchCoord_heisStructConst, expToMalcev_heisStructConst]
  ext r; fin_cases r <;> simp; ring

theorem malcevInv_heisStructConst (t : Fin 3 → ℝ) :
    QuotientGroup.malcevInv heisStructConst t = ![-t 0, -t 1, -t 2 - t 0 * t 1] := by
  rw [QuotientGroup.malcevInv_def, malcevToExp_heisStructConst, expToMalcev_heisStructConst]
  ext r; fin_cases r <;> simp; ring

theorem isCoordMalcev_heisStructConst {D : ℕ} (hD : 1 ≤ D) :
    QuotientGroup.IsCoordMalcev (2 * D) 3 3 (heisDeg D) heisStructConst := by
  rw [QuotientGroup.isCoordMalcev_iff]
  refine ⟨by omega, by omega, by norm_num, by norm_num,
    fun r ↦ by fin_cases r <;> simp <;> omega,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> omega,
    heisStructConst_strict, heisStructConst_skew,
    fun i j r h ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [heisStructConst_apply] <;> omega,
    fun i j r ↦ ?_,
    fun x y z ↦ by simp only [bchCoord_heisStructConst]; ext r; fin_cases r <;> simp <;> ring⟩
  refine ⟨if i = 0 ∧ j = 1 ∧ r = 2 then 1 else if i = 1 ∧ j = 0 ∧ r = 2 then -1 else 0, ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases r <;> simp [heisStructConst_apply]

theorem isCoordLattice_heisStructConst : QuotientGroup.IsCoordLattice heisStructConst := by
  rw [QuotientGroup.isCoordLattice_iff]
  refine ⟨fun x y r ↦ ?_, fun x r ↦ ?_⟩
  · rw [malcevMul_heisStructConst]; fin_cases r <;>
      [exact ⟨x 0 + y 0, by simp⟩; exact ⟨x 1 + y 1, by simp⟩;
        exact ⟨x 2 + y 2 - x 1 * y 0, by simp⟩]
  · rw [malcevInv_heisStructConst]; fin_cases r <;>
      [exact ⟨-x 0, by simp⟩; exact ⟨-x 1, by simp⟩; exact ⟨-x 2 - x 0 * x 1, by simp⟩]

theorem isCoordHorizChar_heisStructConst_iff (k : Fin 3 → ℤ) :
    QuotientGroup.IsCoordHorizChar heisStructConst k ↔ k 2 = 0 := by
  rw [QuotientGroup.isCoordHorizChar_iff]
  refine ⟨fun h ↦ ?_,
    fun hk i j ↦ by fin_cases i <;> fin_cases j <;> simp [heisStructConst_apply, hk]⟩
  have h01 := h 0 1
  simp only [Fin.sum_univ_three, heisStructConst_apply, Fin.isValue, Fin.reduceEq, and_self,
    and_false, false_and, ↓reduceIte, mul_zero, mul_one, zero_add] at h01
  exact_mod_cast h01

/-- Group isomorphism from Mal'cev coordinates `Fin 3 → ℝ` to `TauCeti.HeisenbergGroup ℝ`. -/
def malcevToHeis (t : Fin 3 → ℝ) : TauCeti.HeisenbergGroup ℝ := ⟨t 0, t 1, t 2 + t 0 * t 1⟩

lemma malcevToHeis_def (t : Fin 3 → ℝ) : malcevToHeis t = ⟨t 0, t 1, t 2 + t 0 * t 1⟩ := by rfl
@[simp] theorem malcevToHeis_x (t : Fin 3 → ℝ) : (malcevToHeis t).x = t 0 := by rfl
@[simp] theorem malcevToHeis_y (t : Fin 3 → ℝ) : (malcevToHeis t).y = t 1 := by rfl
@[simp] theorem malcevToHeis_z (t : Fin 3 → ℝ) : (malcevToHeis t).z = t 2 + t 0 * t 1 := by rfl

/-- Inverse Mal'cev coordinate chart `TauCeti.HeisenbergGroup ℝ → (Fin 3 → ℝ)`. -/
def heisToMalcev (g : TauCeti.HeisenbergGroup ℝ) : Fin 3 → ℝ := ![g.x, g.y, g.z - g.x * g.y]

lemma heisToMalcev_def (g : TauCeti.HeisenbergGroup ℝ) :
    heisToMalcev g = ![g.x, g.y, g.z - g.x * g.y] := by rfl
@[simp] theorem heisToMalcev_zero (g : TauCeti.HeisenbergGroup ℝ) : heisToMalcev g 0 = g.x := by rfl
@[simp] theorem heisToMalcev_one (g : TauCeti.HeisenbergGroup ℝ) : heisToMalcev g 1 = g.y := by rfl
@[simp] theorem heisToMalcev_two (g : TauCeti.HeisenbergGroup ℝ) :
    heisToMalcev g 2 = g.z - g.x * g.y := by rfl

@[simp] theorem malcevToHeis_heisToMalcev (g : TauCeti.HeisenbergGroup ℝ) :
    malcevToHeis (heisToMalcev g) = g := by ext <;> simp

@[simp] theorem heisToMalcev_malcevToHeis (t : Fin 3 → ℝ) :
    heisToMalcev (malcevToHeis t) = t := by ext r; fin_cases r <;> simp

theorem malcevToHeis_mul (t u : Fin 3 → ℝ) :
    malcevToHeis (QuotientGroup.malcevMul heisStructConst t u) =
      malcevToHeis t * malcevToHeis u := by
  rw [malcevMul_heisStructConst]; ext <;>
    simp [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z]; ring

theorem malcevToHeis_mem_intSubgroup_iff (t : Fin 3 → ℝ) :
    malcevToHeis t ∈ TauCeti.HeisenbergGroup.intSubgroup ↔
      ∀ r : Fin 3, ∃ z : ℤ, t r = (z : ℝ) := by
  rw [TauCeti.HeisenbergGroup.mem_intSubgroup_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, b, c, h⟩ r
    have hx : t 0 = (a : ℝ) := congrArg TauCeti.HeisenbergGroup.x h
    have hy : t 1 = (b : ℝ) := congrArg TauCeti.HeisenbergGroup.y h
    have hz : t 2 + t 0 * t 1 = (c : ℝ) := congrArg TauCeti.HeisenbergGroup.z h
    fin_cases r <;> [exact ⟨a, hx⟩; exact ⟨b, hy⟩;
      exact ⟨c - a * b, by push_cast; rw [hx, hy] at hz; linarith⟩]
  · obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1; obtain ⟨c, hc⟩ := h 2
    exact ⟨a, b, c + a * b, by ext <;> simp [ha, hb, hc]⟩

/-- Zero structure constants for abelian coordinate Mal'cev nilmanifolds (`G₂/Γ₂` and `G₃/Γ₃`). -/
def zeroStructConst (d : ℕ) : Fin d → Fin d → Fin d → ℝ := fun _ _ _ ↦ 0

lemma zeroStructConst_def (d : ℕ) : zeroStructConst d = fun _ _ _ ↦ 0 := by rfl
@[simp] theorem zeroStructConst_apply {d : ℕ} (i j r : Fin d) :
    zeroStructConst d i j r = 0 := by rfl

private lemma malcevToExp_zeroStructConst {d : ℕ} (t : Fin d → ℝ) :
    QuotientGroup.malcevToExp (zeroStructConst d) t = t := by
  have haux : ∀ m : ℕ, ∀ r : Fin d,
      QuotientGroup.malcevToExpAux (zeroStructConst d) t m r =
        if r.1 < m then t r else 0 := by
    intro m; induction m with
    | zero => intro r; simp [QuotientGroup.malcevToExpAux_zero]
    | succ m ih =>
      intro r; rw [QuotientGroup.malcevToExpAux_succ]
      by_cases hm : m < d
      · simp only [hm, ↓reduceDIte]
        change QuotientGroup.bchCoord (0 : Fin d → Fin d → Fin d → ℝ)
          (QuotientGroup.malcevToExpAux (zeroStructConst d) t m)
          (Pi.single (M := fun _ ↦ ℝ) ⟨m, hm⟩ (t ⟨m, hm⟩)) r = _
        rw [QuotientGroup.bchCoord_zero_struct, Pi.add_apply, ih r]
        by_cases hlt : r.1 < m
        · simp [hlt, show r.1 < m + 1 by omega,
            Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega) : r ≠ ⟨m, hm⟩)]
        · by_cases heq : r.1 = m
          · obtain rfl : r = ⟨m, hm⟩ := Fin.ext heq; simp
          · simp [hlt, show ¬ r.1 < m + 1 by omega,
              Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega) : r ≠ ⟨m, hm⟩)]
      · simp [hm, ih r, show r.1 < m by omega, show r.1 < m + 1 by omega]
  ext r; rw [QuotientGroup.malcevToExp_def, haux d r]; simp [r.2]

private lemma expToMalcev_zeroStructConst {d : ℕ} (x : Fin d → ℝ) :
    QuotientGroup.expToMalcev (zeroStructConst d) x = x := by
  conv_lhs => rw [← malcevToExp_zeroStructConst x]
  exact QuotientGroup.expToMalcev_malcevToExp (fun _ _ _ _ ↦ rfl) x

theorem malcevMul_zeroStructConst {d : ℕ} (t u : Fin d → ℝ) :
    QuotientGroup.malcevMul (zeroStructConst d) t u = fun r ↦ t r + u r := by
  rw [QuotientGroup.malcevMul_def, malcevToExp_zeroStructConst, malcevToExp_zeroStructConst]
  change QuotientGroup.expToMalcev (zeroStructConst d)
    (QuotientGroup.bchCoord (0 : Fin d → Fin d → Fin d → ℝ) t u) = _
  rw [QuotientGroup.bchCoord_zero_struct, expToMalcev_zeroStructConst]; rfl

theorem malcevInv_zeroStructConst {d : ℕ} (t : Fin d → ℝ) :
    QuotientGroup.malcevInv (zeroStructConst d) t = fun r ↦ -t r := by
  rw [QuotientGroup.malcevInv_def, malcevToExp_zeroStructConst, expToMalcev_zeroStructConst]; rfl

theorem isCoordMalcev_zeroStructConst {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (deg : Fin d → ℕ) (hdeg : ∀ r, 1 ≤ deg r ∧ deg r ≤ s) (hmono : Monotone deg) :
    QuotientGroup.IsCoordMalcev s d (max 2 (d : ℝ)) deg (zeroStructConst d) := by
  rw [QuotientGroup.isCoordMalcev_iff]
  refine ⟨hs, hd, le_max_left _ _, le_max_right _ _, hdeg, hmono,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ h ↦ absurd rfl h,
    fun _ _ _ ↦ ⟨0, by simp, by simp [le_trans zero_le_two (le_max_left _ _)],
      by simp [le_trans one_le_two (le_max_left _ _)]⟩, fun x y z ↦ ?_⟩
  change QuotientGroup.bchCoord (0 : Fin d → Fin d → Fin d → ℝ)
      (QuotientGroup.bchCoord (0 : Fin d → Fin d → Fin d → ℝ) x y) z =
    QuotientGroup.bchCoord (0 : Fin d → Fin d → Fin d → ℝ) x
      (QuotientGroup.bchCoord (0 : Fin d → Fin d → Fin d → ℝ) y z)
  simp only [QuotientGroup.bchCoord_zero_struct, add_assoc]

theorem isCoordLattice_zeroStructConst (d : ℕ) :
    QuotientGroup.IsCoordLattice (zeroStructConst d) := by
  rw [QuotientGroup.isCoordLattice_iff]
  exact ⟨fun x y r ↦ ⟨x r + y r, by rw [malcevMul_zeroStructConst]; simp⟩,
    fun x r ↦ ⟨-x r, by rw [malcevInv_zeroStructConst]; simp⟩⟩

theorem isCoordHorizChar_zeroStructConst {d : ℕ} (k : Fin d → ℤ) :
    QuotientGroup.IsCoordHorizChar (zeroStructConst d) k := fun _ _ ↦ by simp

/-! ### Section 3: Cutoff Integrals, `F₁` & `Ψ₁` on `G₁/Γ₁`, and Equidistribution Engine -/

private lemma continuous_torusCutoff (ε : ℝ) : Continuous (AddCircle.torusCutoff ε) :=
  continuous_const.min
    (continuous_const.max
      (((continuous_norm.comp continuous_quotient_mk').sub continuous_const).div_const ε))

private lemma integral_e_Ioc : ∫ t in Set.Ioc (0 : ℝ) 1, e t = 0 := by
  rw [show (fun t : ℝ ↦ e t) =
      fun t : ℝ ↦ AddCircle.charExp ((((1 : ℤ) : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) from
    funext fun t ↦ by simp [e_eq_charExp], AddCircle.integral_charExp_int_Ioc 1]; simp

private lemma floor_add_eq_of_norm_addCircle_gt {ε x d : ℝ}
    (hx : ε / 2 < ‖(x : AddCircle (1 : ℝ))‖) (hd : |d| < ε / 2) :
    ⌊x + d⌋ = ⌊x⌋ ∧ 0 < Int.fract x + d ∧ Int.fract x + d < 1 := by
  rw [AddCircle.norm_addCircle_eq_min_fract] at hx
  have hf1 : ε / 2 < Int.fract x := lt_of_lt_of_le hx (min_le_left _ _)
  have hf2 : Int.fract x < 1 - ε / 2 := by linarith [min_le_right (Int.fract x) (1 - Int.fract x)]
  have hdl := (abs_lt.mp hd).1; have hdu := (abs_lt.mp hd).2
  have hfl : ⌊x + d⌋ = ⌊x⌋ := by
    rw [Int.floor_eq_iff]; have := Int.fract_add_floor x; constructor <;> linarith
  exact ⟨hfl, by linarith, by linarith⟩

private lemma integral_unitCubeMeasure_coord {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r₀ : Fin (k + 1)) {f : ℝ → E}
    (hf : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) :
    ∫ u, f (u r₀) ∂AddCircle.unitCubeMeasure (k + 1) = ∫ t in Set.Ioc (0 : ℝ) 1, f t := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioc]⟩
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (k + 1) ↦ μ₁) r₀
  rw [AddCircle.unitCubeMeasure_def]
  have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at hmap; exact hmap.symm

private lemma integral_unitCubeMeasure_mul_e_last {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℂ}
    {base : (Fin k → ℝ) → ℂ} (hmeas : Measurable f) (hbd : ∀ u, ‖f u‖ ≤ 1)
    (hfac : ∀ (z : ℝ) (y : Fin k → ℝ),
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm (z, y)) =
        base y * e z) :
    ∫ u, f u ∂AddCircle.unitCubeMeasure (k + 1) = 0 := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioc]⟩
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ₁) (Fin.last k)
  have hF_int : Integrable f (Measure.pi fun _ : Fin (k + 1) ↦ μ₁) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbd)
  let G : ℝ × (Fin k → ℝ) → ℂ := fun p ↦ f (eqv.symm p)
  have hGe : G ∘ eqv = f := funext fun u ↦ by simp [G]
  have hG_int := (hmp.integrable_comp_emb eqv.measurableEmbedding).mp (hGe ▸ hF_int)
  rw [AddCircle.unitCubeMeasure_def, ← show (fun u ↦ G (eqv u)) = f from hGe,
    hmp.integral_comp' G, MeasureTheory.integral_prod_symm G hG_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.zero_apply]
  have hslice (z : ℝ) : G (z, y) = base y * e z := hfac z y
  simp_rw [hslice]; rw [integral_const_mul, integral_e_Ioc, mul_zero]

private lemma norm_one_sub_torusCutoff_mul_le {q : ℤ} {ε : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε)
    (δ₀ t₀ : ℝ) :
    ‖((1 - AddCircle.torusCutoff ε ((q : ℝ) * (δ₀ + t₀)) : ℝ) : ℂ) -
        ((1 - AddCircle.torusCutoff ε ((q : ℝ) * t₀) : ℝ) : ℂ)‖ ≤
      ((q : ℝ) * ε⁻¹) * |δ₀| := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ q)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show (1 - AddCircle.torusCutoff ε ((q : ℝ) * (δ₀ + t₀))) -
        (1 - AddCircle.torusCutoff ε ((q : ℝ) * t₀)) =
      -(AddCircle.torusCutoff ε ((q : ℝ) * (δ₀ + t₀)) -
        AddCircle.torusCutoff ε ((q : ℝ) * t₀)) by ring, abs_neg]
  refine (AddCircle.abs_torusCutoff_sub_le hε0 _ _).trans ?_
  rw [show (q : ℝ) * (δ₀ + t₀) - (q : ℝ) * t₀ = (q : ℝ) * δ₀ by ring]
  have h1 : ‖(((q : ℝ) * δ₀ : ℝ) : AddCircle (1 : ℝ))‖ ≤ (q : ℝ) * |δ₀| :=
    (norm_addCircle_le_abs _).trans_eq (by rw [abs_mul, abs_of_nonneg hq0])
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

/-- Shared equidistribution-with-cutoff engine for `G₁`, `G₂`, and `G₃`. -/
private lemma equid_cutoff_engine {d N : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    {δ q C : ℝ} {g : ℤ → Fin d → ℝ} {F : (Fin d → ℝ) → ℂ} {Ψ : (Fin d → ℝ) → ℝ}
    (hδ0 : 0 < δ) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hEq : QuotientGroup.IsCoordEquidistributed c δ N g)
    (hF_norm : ∀ t, ‖F t‖ = 1) (hΨ0 : ∀ t, 0 ≤ Ψ t) (hΨ1 : ∀ t, Ψ t ≤ 1)
    (hcont1 : Continuous fun t ↦ ((1 - Ψ t : ℝ) : ℂ))
    (hper1 : QuotientGroup.IsRightIntPeriodic c fun t ↦ ((1 - Ψ t : ℝ) : ℂ))
    (hlip1 : QuotientGroup.IsLeftMalcevLip c (q * (Real.sqrt δ / 4)⁻¹)
      fun t ↦ ((1 - Ψ t : ℝ) : ℂ))
    (hint1 : ∫ u, (1 - Ψ u) ∂AddCircle.unitCubeMeasure d ≤ 4 * (Real.sqrt δ / 4))
    (hcont2 : Continuous fun t ↦ (Ψ t : ℂ) * F t)
    (hper2 : QuotientGroup.IsRightIntPeriodic c fun t ↦ (Ψ t : ℂ) * F t)
    (hlip2 : QuotientGroup.IsLeftMalcevLip c
      (2 * Real.pi * C + 4 * q * (Real.sqrt δ / 4)⁻¹) fun t ↦ (Ψ t : ℂ) * F t) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
        ∫ u, (Ψ u : ℂ) * F u ∂AddCircle.unitCubeMeasure d‖ ≤
      Real.sqrt δ + 20 * q * Real.sqrt δ + δ * (2 + 2 * Real.pi * C) := by
  set ε : ℝ := Real.sqrt δ / 4
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hε0 : 0 < ε := by positivity
  have hrew : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (Ψ (g (n : ℤ)) : ℂ) * F (g (n : ℤ)) =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((1 - Ψ (g (n : ℤ)) : ℝ) : ℂ) * F (g (n : ℤ)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, ((1 - Ψ (g (n : ℤ)) : ℝ) : ℂ) * F (g (n : ℤ))‖ ≤
      ∑ n ∈ Finset.Icc 1 N, (1 - Ψ (g (n : ℤ))) := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [norm_mul, hF_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hΨ1 _))]
  have hbd1 : ∀ t, ‖((1 - Ψ t : ℝ) : ℂ)‖ ≤ 1 := fun t ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hΨ1 t))]
    linarith [hΨ0 t]
  have heq1 := (QuotientGroup.isCoordEquidistributed_iff c δ N g).mp hEq
    (fun t ↦ ((1 - Ψ t : ℝ) : ℂ)) 1 (q * ε⁻¹) zero_le_one (by positivity) hcont1 hper1 hbd1 hlip1
  have hcut : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (Ψ (g (n : ℤ)) : ℂ) * F (g (n : ℤ))‖ ≤
      4 * ε + δ * (1 + q * ε⁻¹) := by
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    set A : ℝ := (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (1 - Ψ (g (n : ℤ)))
    set I : ℝ := ∫ u, (1 - Ψ u) ∂AddCircle.unitCubeMeasure d
    have hAI : ((A - I : ℝ) : ℂ) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((1 - Ψ (g (n : ℤ)) : ℝ) : ℂ) -
          ∫ u, ((1 - Ψ u : ℝ) : ℂ) ∂AddCircle.unitCubeMeasure d := by
      rw [integral_complex_ofReal]
      simp only [A, I, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_sum]
    have hsub : A - I ≤ δ * (1 + q * ε⁻¹) :=
      (le_abs_self _).trans <| by rw [← Real.norm_eq_abs, ← Complex.norm_real, hAI]; exact heq1
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans (by linarith)
  have hbd2 : ∀ t, ‖(Ψ t : ℂ) * F t‖ ≤ 1 := fun t ↦ by
    rw [norm_mul, hF_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hΨ0 t)]
    exact hΨ1 t
  have hmain := (QuotientGroup.isCoordEquidistributed_iff c δ N g).mp hEq
    (fun t ↦ (Ψ t : ℂ) * F t) 1 (2 * Real.pi * C + 4 * q * ε⁻¹) zero_le_one (by positivity)
    hcont2 hper2 hbd2 hlip2
  have htri : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
        ∫ u, (Ψ u : ℂ) * F u ∂AddCircle.unitCubeMeasure d‖ ≤
      4 * ε + δ * (1 + q * ε⁻¹) + δ * (1 + (2 * Real.pi * C + 4 * q * ε⁻¹)) := by
    rw [show (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
          ∫ u, (Ψ u : ℂ) * F u ∂AddCircle.unitCubeMeasure d =
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
            (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (Ψ (g (n : ℤ)) : ℂ) * F (g (n : ℤ))) +
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (Ψ (g (n : ℤ)) : ℂ) * F (g (n : ℤ)) -
            ∫ u, (Ψ u : ℂ) * F u ∂AddCircle.unitCubeMeasure d) by ring]
    exact (norm_add_le _ _).trans (add_le_add hcut hmain)
  have hinv : δ * ε⁻¹ = 4 * Real.sqrt δ := by
    have h1 : (Real.sqrt δ * Real.sqrt δ) * ε⁻¹ = 4 * Real.sqrt δ := by
      dsimp only [ε]; rw [div_eq_mul_inv, mul_inv, inv_inv]; field_simp [hs_pos.ne']
    rwa [Real.mul_self_sqrt hδ0.le] at h1
  have h4ε : 4 * ε = Real.sqrt δ := by dsimp only [ε]; ring
  exact htri.trans_eq (by
    calc 4 * ε + δ * (1 + q * ε⁻¹) + δ * (1 + (2 * Real.pi * C + 4 * q * ε⁻¹))
      _ = 4 * ε + 5 * q * (δ * ε⁻¹) + δ * (2 + 2 * Real.pi * C) := by ring
      _ = Real.sqrt δ + 20 * q * Real.sqrt δ + δ * (2 + 2 * Real.pi * C) := by
          rw [h4ε, hinv]; ring)

private lemma sqrt_combine_30 {δ q C K : ℝ} (hδ0 : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (h1K : 1 ≤ K) (hqK : q ≤ K) (hCK : 2 + 2 * Real.pi * C ≤ 16 * K) :
    2 * Real.sqrt δ + 20 * q * Real.sqrt δ + δ * (2 + 2 * Real.pi * C) ≤
      30 * K * Real.sqrt δ := by
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
  have h16s : 16 * Real.sqrt δ ≤ 6 := by nlinarith [sq_nonneg (16 * Real.sqrt δ - 6), hsq]
  have hδrem : δ * (2 + 2 * Real.pi * C) ≤ 6 * K * Real.sqrt δ := by
    have h1 : δ * (2 + 2 * Real.pi * C) ≤ (K * Real.sqrt δ) * (16 * Real.sqrt δ) := by
      calc δ * (2 + 2 * Real.pi * C) ≤ δ * (16 * K) := mul_le_mul_of_nonneg_left hCK hδ0.le
        _ = (Real.sqrt δ * Real.sqrt δ) * (16 * K) := by rw [hsq]
        _ = (K * Real.sqrt δ) * (16 * Real.sqrt δ) := by ring
    exact h1.trans <| (mul_le_mul_of_nonneg_left h16s (by positivity)).trans_eq (by ring)
  nlinarith

/-- Integral bound for `1 - torusCutoff ε` on `(0, 1]`. -/
theorem integral_one_sub_torusCutoff_le {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∫ u in Set.Ioc (0 : ℝ) 1, (1 - AddCircle.torusCutoff ε u) ≤ 4 * ε := by
  have hpt (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
      1 - AddCircle.torusCutoff ε u ≤
        (Set.Ioc (0 : ℝ) (2 * ε)).indicator (fun _ ↦ (1 : ℝ)) u +
          (Set.Ioc (1 - 2 * ε) 1).indicator (fun _ ↦ (1 : ℝ)) u := by
    have hnn1 : 0 ≤ (Set.Ioc (0 : ℝ) (2 * ε)).indicator (fun _ ↦ (1 : ℝ)) u :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
    have hnn2 : 0 ≤ (Set.Ioc (1 - 2 * ε) 1).indicator (fun _ ↦ (1 : ℝ)) u :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
    by_cases h1 : u ≤ 2 * ε
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioc (0 : ℝ) (2 * ε) from ⟨hu.1, h1⟩)]
      linarith [AddCircle.torusCutoff_nonneg ε u]
    · by_cases h2 : 1 - 2 * ε < u
      · rw [Set.indicator_of_mem (show u ∈ Set.Ioc (1 - 2 * ε) 1 from ⟨h2, hu.2⟩)]
        linarith [AddCircle.torusCutoff_nonneg ε u]
      · push Not at h1 h2
        rw [AddCircle.torusCutoff_eq_one hε0
          (AddCircle.norm_addCircle_ge_of_mem_Ioc (by linarith) h1 h2), sub_self]; linarith
  have hvol_fin : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hint1 : IntegrableOn ((Set.Ioc (0 : ℝ) (2 * ε)).indicator (fun _ ↦ (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) := (integrableOn_const (hs := hvol_fin)).indicator measurableSet_Ioc
  have hint2 : IntegrableOn ((Set.Ioc (1 - 2 * ε) 1).indicator (fun _ ↦ (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) := (integrableOn_const (hs := hvol_fin)).indicator measurableSet_Ioc
  refine (setIntegral_mono_on (continuous_const.sub (continuous_torusCutoff ε)).integrableOn_Ioc
    (hint1.add hint2) measurableSet_Ioc hpt).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hint1 hint2, setIntegral_indicator measurableSet_Ioc,
    setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith)),
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by linarith)),
    setIntegral_const, setIntegral_const]
  simp [max_eq_left (by linarith : 0 ≤ 2 * ε)]; ring

/-- Dilated cutoff integral bound on `(0, 1]` for any `q ≥ 1`. -/
theorem integral_one_sub_torusCutoff_mul_le {ε : ℝ} {q : ℕ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hq : 1 ≤ q) :
    ∫ u in Set.Ioc (0 : ℝ) 1, (1 - AddCircle.torusCutoff ε ((q : ℝ) * u)) ≤ 4 * ε := by
  let g : ℝ → ℝ := fun y ↦ 1 - AddCircle.torusCutoff ε y
  have hg_cont : Continuous g := continuous_const.sub (continuous_torusCutoff ε)
  have hper (y : ℝ) (m : ℕ) : g (y + (m : ℝ)) = g y := by
    dsimp only [g]; rw [show (m : ℝ) = ((m : ℤ) : ℝ) by simp, AddCircle.torusCutoff_add_int]
  have hiter : ∀ k : ℕ, ∫ y in (0 : ℝ)..(k : ℝ), g y = (k : ℝ) * ∫ y in (0 : ℝ)..1, g y := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (k : ℝ))
        (hg_cont.intervalIntegrable (k : ℝ) ((k : ℝ) + 1)), ih]
      have h1 :=
        intervalIntegral.integral_comp_add_right g (k : ℝ) (a := (0 : ℝ)) (b := 1)
      rw [zero_add, add_comm (1 : ℝ) (k : ℝ)] at h1; rw [← h1]; simp [hper]; ring
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : ∫ u in Set.Ioc (0 : ℝ) 1, g ((q : ℝ) * u) = ∫ y in Set.Ioc (0 : ℝ) 1, g y := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 1) hq0,
      mul_zero, mul_one, hiter q, smul_eq_mul, inv_mul_cancel_left₀ hq0]
  exact heq.le.trans (integral_one_sub_torusCutoff_le hε0 hε4)

private lemma integral_one_sub_torusCutoff_coord_le {k : ℕ} (r₀ : Fin (k + 1)) {q : ℤ} {ε : ℝ}
    (hq : 1 ≤ q) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∫ u, (1 - AddCircle.torusCutoff ε ((q : ℝ) * u r₀)) ∂AddCircle.unitCubeMeasure (k + 1) ≤
      4 * ε := by
  lift q to ℕ using (by omega : 0 ≤ q)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ 1 - AddCircle.torusCutoff ε ((q : ℝ) * t))
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    (continuous_const.sub
      ((continuous_torusCutoff ε).comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  rw [show (fun u : Fin (k + 1) → ℝ ↦ 1 - AddCircle.torusCutoff ε (((q : ℤ) : ℝ) * u r₀)) =
      fun u ↦ (fun t : ℝ ↦ 1 - AddCircle.torusCutoff ε ((q : ℝ) * t)) (u r₀) by ext u; simp,
    integral_unitCubeMeasure_coord r₀ hmeas]
  exact integral_one_sub_torusCutoff_mul_le hε0 hε4 (by omega)

/-- Discontinuous bracket observable `F₁(⟨x, y, z⟩) = e(z - x ⌊y⌋)` on
`TauCeti.HeisenbergGroup ℝ`. -/
noncomputable def F1Heis (g : TauCeti.HeisenbergGroup ℝ) : ℂ := e (g.z - g.x * (⌊g.y⌋ : ℝ))

lemma F1Heis_def (g : TauCeti.HeisenbergGroup ℝ) : F1Heis g = e (g.z - g.x * (⌊g.y⌋ : ℝ)) := by rfl

theorem F1Heis_mul_int (g : TauCeti.HeisenbergGroup ℝ) {γ : TauCeti.HeisenbergGroup ℝ}
    (hγ : γ ∈ TauCeti.HeisenbergGroup.intSubgroup) : F1Heis (g * γ) = F1Heis g := by
  obtain ⟨a, b, c, rfl⟩ := TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mp hγ
  rw [F1Heis_def, F1Heis_def]
  simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, Int.floor_add_intCast, Int.cast_add]
  rw [show (g.z + (c : ℝ) + g.x * (b : ℝ)) - (g.x + (a : ℝ)) * ((⌊g.y⌋ : ℝ) + (b : ℝ)) =
      (g.z - g.x * (⌊g.y⌋ : ℝ)) + ((c - a * ⌊g.y⌋ - a * b : ℤ) : ℝ) by push_cast; ring, e_add_int]

/-- Mal'cev-coordinate pullback `F₁` on `Fin 3 → ℝ`. -/
noncomputable def F1Coord (t : Fin 3 → ℝ) : ℂ := F1Heis (malcevToHeis t)

lemma F1Coord_def (t : Fin 3 → ℝ) : F1Coord t = F1Heis (malcevToHeis t) := by rfl

theorem F1Coord_eq (t : Fin 3 → ℝ) : F1Coord t = e (t 2 + t 0 * Int.fract (t 1)) := by
  rw [F1Coord_def, F1Heis_def, malcevToHeis_x, malcevToHeis_y, malcevToHeis_z, Int.fract]
  congr 1; ring

@[simp] theorem norm_F1Coord (t : Fin 3 → ℝ) : ‖F1Coord t‖ = 1 := by rw [F1Coord_eq, norm_e]

theorem isRightIntPeriodic_F1Coord : QuotientGroup.IsRightIntPeriodic heisStructConst F1Coord := by
  intro t γ; rw [F1Coord_def, F1Coord_def, malcevToHeis_mul]
  exact F1Heis_mul_int _ ((malcevToHeis_mem_intSubgroup_iff _).mpr fun r ↦ ⟨γ r, rfl⟩)

/-- Smooth periodic cutoff `Ψ₁(t) = torusCutoff ε (t 1)` on `G₁/Γ₁`. -/
noncomputable def Psi1Coord (ε : ℝ) (t : Fin 3 → ℝ) : ℝ := AddCircle.torusCutoff ε (t 1)

lemma Psi1Coord_def (ε : ℝ) (t : Fin 3 → ℝ) :
    Psi1Coord ε t = AddCircle.torusCutoff ε (t 1) := by rfl

/-- Smoothed Heisenberg observable `(Ψ₁ F₁)(t) = Ψ₁(t) F₁(t)` on `G₁/Γ₁`. -/
noncomputable def Psi1F1Coord (ε : ℝ) (t : Fin 3 → ℝ) : ℂ := (Psi1Coord ε t : ℂ) * F1Coord t

lemma Psi1F1Coord_def (ε : ℝ) (t : Fin 3 → ℝ) :
    Psi1F1Coord ε t = (Psi1Coord ε t : ℂ) * F1Coord t := by rfl

theorem isRightIntPeriodic_one_sub_Psi1Coord (ε : ℝ) :
    QuotientGroup.IsRightIntPeriodic heisStructConst fun t ↦ ((1 - Psi1Coord ε t : ℝ) : ℂ) := by
  intro t γ; rw [malcevMul_heisStructConst]; simp [Psi1Coord_def, AddCircle.torusCutoff_add_int]

theorem isLeftMalcevLip_one_sub_Psi1Coord {ε : ℝ} (hε0 : 0 < ε) :
    QuotientGroup.IsLeftMalcevLip heisStructConst ε⁻¹
      fun t ↦ ((1 - Psi1Coord ε t : ℝ) : ℂ) := by
  intro δ t; rw [malcevMul_heisStructConst]
  simp only [Psi1Coord_def, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h1 := norm_one_sub_torusCutoff_mul_le (q := 1) le_rfl hε0 (δ 1) (t 1)
  simp only [Int.cast_one, one_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun r : Fin 3 ↦ |δ r|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ 1)) (by positivity))

theorem continuous_one_sub_Psi1Coord (ε : ℝ) :
    Continuous fun t : Fin 3 → ℝ ↦ ((1 - Psi1Coord ε t : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp
    (continuous_const.sub ((continuous_torusCutoff ε).comp (continuous_apply 1)))

theorem isRightIntPeriodic_Psi1F1Coord (ε : ℝ) :
    QuotientGroup.IsRightIntPeriodic heisStructConst (Psi1F1Coord ε) := by
  intro t γ
  rw [Psi1F1Coord_def, Psi1F1Coord_def, isRightIntPeriodic_F1Coord t γ, malcevMul_heisStructConst]
  simp [Psi1Coord_def, AddCircle.torusCutoff_add_int]

/-- Global left-Mal'cev-Lipschitz bound for `Psi1F1Coord ε` with constant `2π + 4 ε⁻¹`. -/
theorem isLeftMalcevLip_Psi1F1Coord {ε : ℝ} (hε0 : 0 < ε) :
    QuotientGroup.IsLeftMalcevLip heisStructConst (2 * Real.pi + 4 * ε⁻¹) (Psi1F1Coord ε) := by
  intro δ t
  set S : ℝ := ∑ r : Fin 3, |δ r|
  have hS_eq : S = |δ 0| + |δ 1| + |δ 2| := by simp [S, Fin.sum_univ_three]
  have hδ1_le : |δ 1| ≤ S := by linarith [abs_nonneg (δ 0), abs_nonneg (δ 2)]
  have hnorm_le (x : Fin 3 → ℝ) : ‖Psi1F1Coord ε x‖ ≤ 1 := by
    rw [Psi1F1Coord_def, Psi1Coord_def, norm_mul, norm_F1Coord, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (AddCircle.torusCutoff_nonneg ε _)]
    exact AddCircle.torusCutoff_le_one ε _
  by_cases hbig : ε / 2 ≤ |δ 1|
  · calc ‖Psi1F1Coord ε (QuotientGroup.malcevMul heisStructConst δ t) - Psi1F1Coord ε t‖
      _ ≤ 1 + 1 := (norm_sub_le _ _).trans (add_le_add (hnorm_le _) (hnorm_le _))
      _ = (4 * ε⁻¹) * (ε / 2) := by field_simp [hε0.ne']; ring
      _ ≤ (4 * ε⁻¹) * |δ 1| := mul_le_mul_of_nonneg_left hbig (by positivity)
      _ ≤ (2 * Real.pi + 4 * ε⁻¹) * S :=
          mul_le_mul (by linarith [Real.pi_pos]) hδ1_le (abs_nonneg _) (by positivity)
  · push Not at hbig
    by_cases hsm : ‖(t 1 : AddCircle (1 : ℝ))‖ ≤ ε / 2
    · have h0t : AddCircle.torusCutoff ε (t 1) = 0 :=
        AddCircle.torusCutoff_eq_zero hε0 (by linarith : ‖(t 1 : AddCircle (1 : ℝ))‖ ≤ ε)
      have h0u : AddCircle.torusCutoff ε (δ 1 + t 1) = 0 :=
        AddCircle.torusCutoff_eq_zero hε0 <| by
          linarith [norm_addCircle_add_le (δ 1) (t 1), norm_addCircle_le_abs (δ 1)]
      rw [Psi1F1Coord_def, Psi1F1Coord_def, malcevMul_heisStructConst]
      simp only [Psi1Coord_def, Matrix.cons_val_one, Matrix.cons_val_zero, h0t, h0u,
        Complex.ofReal_zero, zero_mul, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    · push Not at hsm
      obtain ⟨hfl, hpos, hlt1⟩ := floor_add_eq_of_norm_addCircle_gt hsm hbig
      set u := QuotientGroup.malcevMul heisStructConst δ t
      have hu_eq : u = ![δ 0 + t 0, δ 1 + t 1, δ 2 + t 2 - δ 1 * t 0] :=
        malcevMul_heisStructConst δ t
      have hsplit : Psi1F1Coord ε u - Psi1F1Coord ε t =
          ((Psi1Coord ε u - Psi1Coord ε t : ℝ) : ℂ) * F1Coord u +
            (Psi1Coord ε t : ℂ) * (F1Coord u - F1Coord t) := by
        simp only [Psi1F1Coord_def, Complex.ofReal_sub]; ring
      have hcut : ‖((Psi1Coord ε u - Psi1Coord ε t : ℝ) : ℂ) * F1Coord u‖ ≤ 4 * ε⁻¹ * S := by
        rw [norm_mul, norm_F1Coord, mul_one, Complex.norm_real, Real.norm_eq_abs, hu_eq]
        simp only [Psi1Coord_def, Matrix.cons_val_one, Matrix.cons_val_zero]
        have h1 := AddCircle.abs_torusCutoff_sub_le hε0 (δ 1 + t 1) (t 1)
        rw [add_sub_cancel_right] at h1
        exact h1.trans <| (mul_le_mul_of_nonneg_left (norm_addCircle_le_abs _)
          (by positivity)).trans <| mul_le_mul (by linarith [inv_pos.mpr hε0]) hδ1_le
            (abs_nonneg _) (by positivity)
      have hfr : Int.fract (δ 1 + t 1) = Int.fract (t 1) + δ 1 := by
        rw [Int.fract, Int.fract, add_comm (δ 1) (t 1), hfl]; ring
      have hph : ‖(Psi1Coord ε t : ℂ) * (F1Coord u - F1Coord t)‖ ≤ 2 * Real.pi * S := by
        rw [Psi1Coord_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (AddCircle.torusCutoff_nonneg ε _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (AddCircle.torusCutoff_le_one ε _)).trans ?_
        rw [F1Coord_eq, F1Coord_eq, hu_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hfr]
        refine (norm_e_sub_e_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [show (δ 2 + t 2 - δ 1 * t 0 + (δ 0 + t 0) * (Int.fract (t 1) + δ 1)) -
              (t 2 + t 0 * Int.fract (t 1)) = δ 2 + δ 0 * (Int.fract (t 1) + δ 1) by ring]
        calc |δ 2 + δ 0 * (Int.fract (t 1) + δ 1)|
          _ ≤ |δ 2| + |δ 0 * (Int.fract (t 1) + δ 1)| := abs_add_le _ _
          _ = |δ 2| + |δ 0| * (Int.fract (t 1) + δ 1) := by rw [abs_mul, abs_of_pos hpos]
          _ ≤ |δ 2| + |δ 0| * 1 :=
              add_le_add_right (mul_le_mul_of_nonneg_left hlt1.le (abs_nonneg _)) _
          _ ≤ S := by linarith [abs_nonneg (δ 1)]
      rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)

theorem continuous_Psi1F1Coord {ε : ℝ} (hε0 : 0 < ε) : Continuous (Psi1F1Coord ε) :=
  (isLeftMalcevLip_Psi1F1Coord hε0).continuous (isCoordMalcev_heisStructConst le_rfl)
    (by positivity)

theorem integral_one_sub_Psi1Coord_le {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∫ u, (1 - Psi1Coord ε u) ∂AddCircle.unitCubeMeasure 3 ≤ 4 * ε := by
  simpa [Psi1Coord_def] using integral_one_sub_torusCutoff_coord_le (1 : Fin 3) (q := 1)
    le_rfl hε0 hε4

/-- The Haar integral of `Psi1F1Coord ε` on `G₁/Γ₁` vanishes identically. -/
theorem integral_Psi1F1Coord_eq_zero (ε : ℝ) :
    ∫ u, Psi1F1Coord ε u ∂AddCircle.unitCubeMeasure 3 = 0 := by
  refine integral_unitCubeMeasure_mul_e_last (k := 2)
    (base := fun y ↦ (AddCircle.torusCutoff ε (y 1) : ℂ) * e (y 0 * Int.fract (y 1))) ?_ ?_ ?_
  · rw [show Psi1F1Coord ε = fun u : Fin 3 → ℝ ↦
        (AddCircle.torusCutoff ε (u 1) : ℂ) * e (u 2 + u 0 * Int.fract (u 1)) from
      funext fun u ↦ by rw [Psi1F1Coord_def, Psi1Coord_def, F1Coord_eq]]
    exact (Complex.continuous_ofReal.comp
      ((continuous_torusCutoff ε).comp (continuous_apply 1))).measurable.mul
      (continuous_e.measurable.comp ((measurable_pi_apply 2).add
        ((measurable_pi_apply 0).mul (measurable_fract.comp (measurable_pi_apply 1)))))
  · intro u; rw [Psi1F1Coord_def, Psi1Coord_def, norm_mul, norm_F1Coord, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (AddCircle.torusCutoff_nonneg ε _)]
    exact AddCircle.torusCutoff_le_one ε _
  · intro z y; rw [Psi1F1Coord_def, Psi1Coord_def, F1Coord_eq]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.last, Fin.insertNth, Fin.succAboveCases, e_add]; ring

/-- **Unified `G₁/Γ₁` equidistribution cancellation bound**: if `g` is coordinate
`δ`-equidistributed on `G₁/Γ₁` (`0 < δ ≤ 1/10`), then `‖avg(F1Coord ∘ g)‖ ≤ 25 √δ`. -/
theorem equidG1_bound {δ : ℝ} {X : ℕ} {g : ℤ → Fin 3 → ℝ}
    (hδ0 : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hEq : QuotientGroup.IsCoordEquidistributed heisStructConst δ X g) :
    ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, F1Coord (g (n : ℤ))‖ ≤ 25 * Real.sqrt δ := by
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hε0 : 0 < Real.sqrt δ / 4 := by positivity
  have hε4 : Real.sqrt δ / 4 ≤ 1 / 4 := by
    have : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : δ ≤ 1)
    linarith
  have heng := equid_cutoff_engine (Ψ := Psi1Coord (Real.sqrt δ / 4)) (q := 1) (C := 1)
    hδ0 zero_le_one zero_le_one hEq norm_F1Coord
    (fun t ↦ AddCircle.torusCutoff_nonneg _ (t 1)) (fun t ↦ AddCircle.torusCutoff_le_one _ (t 1))
    (continuous_one_sub_Psi1Coord _) (isRightIntPeriodic_one_sub_Psi1Coord _)
    (by simpa [one_mul] using isLeftMalcevLip_one_sub_Psi1Coord hε0)
    (integral_one_sub_Psi1Coord_le hε0 hε4)
    (continuous_Psi1F1Coord hε0) (isRightIntPeriodic_Psi1F1Coord _)
    (by simpa [mul_one, Psi1F1Coord_def] using isLeftMalcevLip_Psi1F1Coord hε0)
  simp_rw [← Psi1F1Coord_def] at heng; rw [integral_Psi1F1Coord_eq_zero, sub_zero] at heng
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
  have h10s : 10 * Real.sqrt δ ≤ 4 := by nlinarith [sq_nonneg (10 * Real.sqrt δ - 4), hsq]
  have hrem : δ * (2 + 2 * Real.pi * 1) ≤ 4 * Real.sqrt δ := by
    have h1 : δ * (2 + 2 * Real.pi * 1) ≤ Real.sqrt δ * (10 * Real.sqrt δ) := by
      calc δ * (2 + 2 * Real.pi * 1) ≤ δ * 10 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four]) hδ0.le
        _ = (Real.sqrt δ * Real.sqrt δ) * 10 := by rw [hsq]
        _ = Real.sqrt δ * (10 * Real.sqrt δ) := by ring
    exact h1.trans <| (mul_le_mul_of_nonneg_left h10s hs_pos.le).trans_eq (by ring)
  linarith

/-! ### Section 4: Subnilmanifold `G₂/Γ₂` Observables `F₂`, `Ψ₂`, and Equidistribution Bound -/

/-- Unified left-Lipschitz estimate for cutoff-smoothed quadratic Heisenberg observables
covering both `G₂/Γ₂` (`Psi2F2Coord`) and `G₃/Γ₃` (`Psi3F3Coord`). -/
private lemma norm_cutoff_mul_quadPhase_sub_le {b q : ℤ} {x₀ z₀ x₁ z₁ a ε : ℝ}
    (hq : 1 ≤ q) (hε0 : 0 < ε) (t₀ δ₀ t₁ δ₁ : ℝ) :
    ‖(AddCircle.torusCutoff ε ((q : ℝ) * (δ₀ + t₀)) : ℂ) *
        e ((b : ℝ) * (q : ℝ) * (δ₀ + t₀) ^ 2 / 2 + a * (δ₀ + t₀) + (δ₁ + t₁) +
            (q : ℝ) * (δ₀ + t₀) * x₀ + z₀ + z₁ -
            (x₁ + (b : ℝ) * (δ₀ + t₀) + x₀) * (⌊(q : ℝ) * (δ₀ + t₀)⌋ : ℝ)) -
      (AddCircle.torusCutoff ε ((q : ℝ) * t₀) : ℂ) *
        e ((b : ℝ) * (q : ℝ) * t₀ ^ 2 / 2 + a * t₀ + t₁ +
            (q : ℝ) * t₀ * x₀ + z₀ + z₁ -
            (x₁ + (b : ℝ) * t₀ + x₀) * (⌊(q : ℝ) * t₀⌋ : ℝ))‖ ≤
      (2 * Real.pi * (2 * |(b : ℝ)| + |a| + |x₀| * (q : ℝ)) + 4 * (q : ℝ) * ε⁻¹) * |δ₀| +
        2 * Real.pi * |δ₁| := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q)
  set C₀ : ℝ := 2 * Real.pi * (2 * |(b : ℝ)| + |a| + |x₀| * (q : ℝ)) + 4 * (q : ℝ) * ε⁻¹
  let φ (s r : ℝ) : ℂ := e ((b : ℝ) * (q : ℝ) * s ^ 2 / 2 + a * s + r +
    (q : ℝ) * s * x₀ + z₀ + z₁ - (x₁ + (b : ℝ) * s + x₀) * (⌊(q : ℝ) * s⌋ : ℝ))
  have hterm_le (s r : ℝ) : ‖(AddCircle.torusCutoff ε ((q : ℝ) * s) : ℂ) * φ s r‖ ≤ 1 := by
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (AddCircle.torusCutoff_nonneg ε _)]
    exact AddCircle.torusCutoff_le_one ε _
  change ‖(AddCircle.torusCutoff ε ((q : ℝ) * (δ₀ + t₀)) : ℂ) * φ (δ₀ + t₀) (δ₁ + t₁) -
      (AddCircle.torusCutoff ε ((q : ℝ) * t₀) : ℂ) * φ t₀ t₁‖ ≤ C₀ * |δ₀| + 2 * Real.pi * |δ₁|
  by_cases hbig : ε / 2 ≤ |(q : ℝ) * δ₀|
  · have hqδ : ε / 2 ≤ (q : ℝ) * |δ₀| := by rwa [abs_mul, abs_of_pos hq0] at hbig
    have h2 : (2 : ℝ) ≤ (4 * (q : ℝ) * ε⁻¹) * |δ₀| := by
      calc (2 : ℝ) = (4 * ε⁻¹) * (ε / 2) := by field_simp [hε0.ne']; ring
        _ ≤ (4 * ε⁻¹) * ((q : ℝ) * |δ₀|) := mul_le_mul_of_nonneg_left hqδ (by positivity)
        _ = (4 * (q : ℝ) * ε⁻¹) * |δ₀| := by ring
    have htri :=
      (norm_sub_le _ _).trans (add_le_add (hterm_le (δ₀ + t₀) (δ₁ + t₁)) (hterm_le t₀ t₁))
    have hnn : 0 ≤ 2 * Real.pi * (2 * |(b : ℝ)| + |a| + |x₀| * (q : ℝ)) := by positivity
    dsimp only [C₀]; nlinarith [abs_nonneg δ₀, abs_nonneg δ₁, Real.pi_pos]
  · push Not at hbig
    by_cases hsm : ‖(((q : ℝ) * t₀ : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε / 2
    · have h0t := AddCircle.torusCutoff_eq_zero hε0
        (by linarith : ‖(((q : ℝ) * t₀ : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε)
      have hnorm_u : ‖(((q : ℝ) * (δ₀ + t₀) : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε := by
        rw [mul_add]
        linarith [norm_addCircle_add_le ((q : ℝ) * δ₀) ((q : ℝ) * t₀),
          norm_addCircle_le_abs ((q : ℝ) * δ₀)]
      have h0u := AddCircle.torusCutoff_eq_zero hε0 hnorm_u
      simp only [h0t, h0u, Complex.ofReal_zero, zero_mul, sub_self, norm_zero]; positivity
    · push Not at hsm
      obtain ⟨hfl, hpos, hlt1⟩ := floor_add_eq_of_norm_addCircle_gt hsm hbig
      have hfl' : ⌊(q : ℝ) * (δ₀ + t₀)⌋ = ⌊(q : ℝ) * t₀⌋ := by
        rw [show (q : ℝ) * (δ₀ + t₀) = (q : ℝ) * t₀ + (q : ℝ) * δ₀ by ring, hfl]
      have hsplit : (AddCircle.torusCutoff ε ((q : ℝ) * (δ₀ + t₀)) : ℂ) * φ (δ₀ + t₀) (δ₁ + t₁) -
            (AddCircle.torusCutoff ε ((q : ℝ) * t₀) : ℂ) * φ t₀ t₁ =
          ((AddCircle.torusCutoff ε ((q : ℝ) * (δ₀ + t₀)) -
              AddCircle.torusCutoff ε ((q : ℝ) * t₀) : ℝ) : ℂ) * φ (δ₀ + t₀) (δ₁ + t₁) +
            (AddCircle.torusCutoff ε ((q : ℝ) * t₀) : ℂ) * (φ (δ₀ + t₀) (δ₁ + t₁) - φ t₀ t₁) := by
        push_cast; ring
      have hcut : ‖((AddCircle.torusCutoff ε ((q : ℝ) * (δ₀ + t₀)) -
              AddCircle.torusCutoff ε ((q : ℝ) * t₀) : ℝ) : ℂ) * φ (δ₀ + t₀) (δ₁ + t₁)‖ ≤
          (4 * (q : ℝ) * ε⁻¹) * |δ₀| := by
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h1 := AddCircle.abs_torusCutoff_sub_le hε0 ((q : ℝ) * (δ₀ + t₀)) ((q : ℝ) * t₀)
        rw [show (q : ℝ) * (δ₀ + t₀) - (q : ℝ) * t₀ = (q : ℝ) * δ₀ by ring] at h1
        have h2 : ‖(((q : ℝ) * δ₀ : ℝ) : AddCircle (1 : ℝ))‖ ≤ (q : ℝ) * |δ₀| :=
          (norm_addCircle_le_abs _).trans_eq (by rw [abs_mul, abs_of_pos hq0])
        exact h1.trans <| (mul_le_mul_of_nonneg_left h2 (by positivity)).trans <| by
          nlinarith [abs_nonneg δ₀, show 0 ≤ (q : ℝ) * ε⁻¹ by positivity]
      have hmid : |Int.fract ((q : ℝ) * t₀) + (q : ℝ) * δ₀ / 2| ≤ 1 := by
        rw [abs_le]; constructor <;>
          linarith [Int.fract_nonneg ((q : ℝ) * t₀), Int.fract_lt_one ((q : ℝ) * t₀)]
      have hph : ‖(AddCircle.torusCutoff ε ((q : ℝ) * t₀) : ℂ) *
            (φ (δ₀ + t₀) (δ₁ + t₁) - φ t₀ t₁)‖ ≤
          2 * Real.pi * ((2 * |(b : ℝ)| + |a| + |x₀| * (q : ℝ)) * |δ₀| + |δ₁|) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (AddCircle.torusCutoff_nonneg ε _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (AddCircle.torusCutoff_le_one ε _)).trans ?_
        dsimp only [φ]; rw [hfl']
        refine (norm_e_sub_e_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [show ((b : ℝ) * (q : ℝ) * (δ₀ + t₀) ^ 2 / 2 + a * (δ₀ + t₀) + (δ₁ + t₁) +
              (q : ℝ) * (δ₀ + t₀) * x₀ + z₀ + z₁ -
                (x₁ + (b : ℝ) * (δ₀ + t₀) + x₀) * (⌊(q : ℝ) * t₀⌋ : ℝ)) -
              ((b : ℝ) * (q : ℝ) * t₀ ^ 2 / 2 + a * t₀ + t₁ + (q : ℝ) * t₀ * x₀ + z₀ + z₁ -
                (x₁ + (b : ℝ) * t₀ + x₀) * (⌊(q : ℝ) * t₀⌋ : ℝ)) =
            (b : ℝ) * δ₀ * (Int.fract ((q : ℝ) * t₀) + (q : ℝ) * δ₀ / 2) +
              a * δ₀ + (q : ℝ) * δ₀ * x₀ + δ₁ by rw [Int.fract]; ring]
        set tA := (b : ℝ) * δ₀ * (Int.fract ((q : ℝ) * t₀) + (q : ℝ) * δ₀ / 2)
        have ht1 : |tA| ≤ |(b : ℝ)| * |δ₀| := by
          dsimp only [tA]; rw [abs_mul, abs_mul]; exact mul_le_of_le_one_right (by positivity) hmid
        have htri : |tA + a * δ₀ + (q : ℝ) * δ₀ * x₀ + δ₁| ≤
            |tA| + |a * δ₀| + |(q : ℝ) * δ₀ * x₀| + |δ₁| := by
          linarith [abs_add_le (tA + a * δ₀ + (q : ℝ) * δ₀ * x₀) δ₁,
            abs_add_le (tA + a * δ₀) ((q : ℝ) * δ₀ * x₀), abs_add_le tA (a * δ₀)]
        simp only [abs_mul, abs_of_pos hq0] at htri
        nlinarith [abs_nonneg (b : ℝ), abs_nonneg a, abs_nonneg x₀, abs_nonneg δ₀]
      rw [hsplit]; refine (norm_add_le _ _).trans ?_; dsimp only [C₀]; linarith

private lemma isRightIntPeriodic_one_sub_torusCutoff_coord0 {d : ℕ} (hd : 1 ≤ d) (q : ℤ) (ε : ℝ) :
    QuotientGroup.IsRightIntPeriodic (zeroStructConst d)
      fun t ↦ ((1 - AddCircle.torusCutoff ε ((q : ℝ) * t ⟨0, hd⟩) : ℝ) : ℂ) := by
  intro t γ; rw [malcevMul_zeroStructConst]; dsimp only
  rw [mul_add, show (q : ℝ) * (γ ⟨0, hd⟩ : ℝ) = ((q * γ ⟨0, hd⟩ : ℤ) : ℝ) by push_cast; rfl,
    AddCircle.torusCutoff_add_int]

private lemma isLeftMalcevLip_one_sub_torusCutoff_coord0 {d : ℕ} (hd : 1 ≤ d) {q : ℤ} {ε : ℝ}
    (hq : 1 ≤ q) (hε0 : 0 < ε) :
    QuotientGroup.IsLeftMalcevLip (zeroStructConst d) ((q : ℝ) * ε⁻¹)
      fun t ↦ ((1 - AddCircle.torusCutoff ε ((q : ℝ) * t ⟨0, hd⟩) : ℝ) : ℂ) := by
  intro δ t; rw [malcevMul_zeroStructConst]; dsimp only
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ q)
  exact (norm_one_sub_torusCutoff_mul_le hq hε0 (δ ⟨0, hd⟩) (t ⟨0, hd⟩)).trans
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun r : Fin d ↦ |δ r|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (⟨0, hd⟩ : Fin d))) (by positivity))

private lemma continuous_one_sub_torusCutoff_coord0 {d : ℕ} (hd : 1 ≤ d) (q : ℤ) (ε : ℝ) :
    Continuous fun t : Fin d → ℝ ↦
      ((1 - AddCircle.torusCutoff ε ((q : ℝ) * t ⟨0, hd⟩) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_const.sub
    ((continuous_torusCutoff ε).comp (continuous_const.mul (continuous_apply (Fin.mk 0 hd)))))

/-- Abelian $2$-dimensional subgroup embedding `G₂ ↪ TauCeti.HeisenbergGroup ℝ`. -/
noncomputable def g2Map (b q : ℤ) (t : Fin 2 → ℝ) : TauCeti.HeisenbergGroup ℝ :=
  ⟨(b : ℝ) * t 0, (q : ℝ) * t 0, (b : ℝ) * (q : ℝ) * (t 0) ^ 2 / 2 + t 1⟩

lemma g2Map_def (b q : ℤ) (t : Fin 2 → ℝ) : g2Map b q t =
    ⟨(b : ℝ) * t 0, (q : ℝ) * t 0, (b : ℝ) * (q : ℝ) * (t 0) ^ 2 / 2 + t 1⟩ := by rfl
@[simp] theorem g2Map_x (b q : ℤ) (t : Fin 2 → ℝ) : (g2Map b q t).x = (b : ℝ) * t 0 := by rfl
@[simp] theorem g2Map_y (b q : ℤ) (t : Fin 2 → ℝ) : (g2Map b q t).y = (q : ℝ) * t 0 := by rfl
@[simp] theorem g2Map_z (b q : ℤ) (t : Fin 2 → ℝ) :
    (g2Map b q t).z = (b : ℝ) * (q : ℝ) * (t 0) ^ 2 / 2 + t 1 := by rfl

theorem g2Map_add (b q : ℤ) (t u : Fin 2 → ℝ) :
    g2Map b q (t + u) = g2Map b q t * g2Map b q u := by
  ext <;> simp [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z] <;> ring

/-- Conjugation criterion `γ₂⁻¹ Γ₂ γ₂ ⊆ Γ₁` (`main.tex:355-373, 725-743`). -/
theorem g2Map_conj_mem_intSubgroup {b q : ℤ} {x₁ z₁ : ℝ}
    (heven : Even (b * q)) (hx₁ : ∃ m : ℤ, (q : ℝ) * x₁ = (m : ℝ)) (k : Fin 2 → ℤ) :
    (⟨x₁, 0, z₁⟩ : TauCeti.HeisenbergGroup ℝ)⁻¹ * g2Map b q (fun r ↦ (k r : ℝ)) * ⟨x₁, 0, z₁⟩ ∈
      TauCeti.HeisenbergGroup.intSubgroup := by
  obtain ⟨r, hr⟩ := heven; obtain ⟨m, hm⟩ := hx₁
  rw [TauCeti.HeisenbergGroup.mem_intSubgroup_iff]
  refine ⟨b * k 0, q * k 0, r * (k 0) ^ 2 + k 1 - m * k 0, ?_⟩
  have hbq : (b : ℝ) * (q : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (by omega : (b * q : ℤ) = 2 * r)
  ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
    TauCeti.HeisenbergGroup.inv_z, g2Map_x, g2Map_y, g2Map_z, mul_zero, add_zero]
  · push_cast; ring
  · push_cast; ring
  · have hmx : x₁ * ((q : ℝ) * (k 0 : ℝ)) = (m : ℝ) * (k 0 : ℝ) := by
      rw [← mul_assoc, mul_comm x₁ (q : ℝ), hm]
    push_cast; linarith [hmx, show (b : ℝ) * (q : ℝ) * (k 0 : ℝ) ^ 2 / 2 = (r : ℝ) * (k 0 : ℝ) ^ 2
      by rw [hbq]; ring]

/-- Pulled-back observable `F₂` on `G₂/Γ₂` in Mal'cev coordinates (`main.tex:340, 397`). -/
noncomputable def F2Coord (b q : ℤ) (x₀ z₀ x₁ z₁ : ℝ) (t : Fin 2 → ℝ) : ℂ :=
  F1Heis (⟨x₀, 0, z₀⟩ * g2Map b q t * ⟨x₁, 0, z₁⟩)

lemma F2Coord_def (b q : ℤ) (x₀ z₀ x₁ z₁ : ℝ) (t : Fin 2 → ℝ) :
    F2Coord b q x₀ z₀ x₁ z₁ t = F1Heis (⟨x₀, 0, z₀⟩ * g2Map b q t * ⟨x₁, 0, z₁⟩) := by rfl

/-- Cutoff observable `Ψ₂(t) = torusCutoff ε (q t₀)` on `G₂/Γ₂`. -/
noncomputable def Psi2Coord (q : ℤ) (ε : ℝ) (t : Fin 2 → ℝ) : ℝ :=
  AddCircle.torusCutoff ε ((q : ℝ) * t 0)

lemma Psi2Coord_def (q : ℤ) (ε : ℝ) (t : Fin 2 → ℝ) :
    Psi2Coord q ε t = AddCircle.torusCutoff ε ((q : ℝ) * t 0) := by rfl

/-- Smoothed observable `(Ψ₂ F₂)(t) = Ψ₂(t) F₂(t)` on `G₂/Γ₂`. -/
noncomputable def Psi2F2Coord (b q : ℤ) (x₀ z₀ x₁ z₁ ε : ℝ) (t : Fin 2 → ℝ) : ℂ :=
  (Psi2Coord q ε t : ℂ) * F2Coord b q x₀ z₀ x₁ z₁ t

lemma Psi2F2Coord_def (b q : ℤ) (x₀ z₀ x₁ z₁ ε : ℝ) (t : Fin 2 → ℝ) :
    Psi2F2Coord b q x₀ z₀ x₁ z₁ ε t = (Psi2Coord q ε t : ℂ) * F2Coord b q x₀ z₀ x₁ z₁ t := by rfl

theorem F2Coord_eq (b q : ℤ) (x₀ z₀ x₁ z₁ : ℝ) (t : Fin 2 → ℝ) :
    F2Coord b q x₀ z₀ x₁ z₁ t =
      e ((b : ℝ) * (q : ℝ) * (t 0) ^ 2 / 2 + (q : ℝ) * t 0 * x₀ + t 1 + z₀ + z₁ -
        (x₁ + (b : ℝ) * t 0 + x₀) * (⌊(q : ℝ) * t 0⌋ : ℝ)) := by
  rw [F2Coord_def, F1Heis_def]
  simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, g2Map_x, g2Map_y, g2Map_z, mul_zero, add_zero, zero_add]
  congr 1; ring

@[simp] theorem norm_F2Coord (b q : ℤ) (x₀ z₀ x₁ z₁ : ℝ) (t : Fin 2 → ℝ) :
    ‖F2Coord b q x₀ z₀ x₁ z₁ t‖ = 1 := by rw [F2Coord_eq, norm_e]

theorem isRightIntPeriodic_F2Coord {b q : ℤ} {x₀ z₀ x₁ z₁ : ℝ}
    (heven : Even (b * q)) (hx₁ : ∃ m : ℤ, (q : ℝ) * x₁ = (m : ℝ)) :
    QuotientGroup.IsRightIntPeriodic (zeroStructConst 2) (F2Coord b q x₀ z₀ x₁ z₁) := by
  intro t γ; rw [F2Coord_def, F2Coord_def, malcevMul_zeroStructConst]
  change F1Heis (⟨x₀, 0, z₀⟩ * g2Map b q (t + fun r ↦ (γ r : ℝ)) * ⟨x₁, 0, z₁⟩) = _
  rw [g2Map_add,
    show (⟨x₀, 0, z₀⟩ : TauCeti.HeisenbergGroup ℝ) *
        (g2Map b q t * g2Map b q fun r ↦ (γ r : ℝ)) * ⟨x₁, 0, z₁⟩ =
      (⟨x₀, 0, z₀⟩ * g2Map b q t * ⟨x₁, 0, z₁⟩) *
        (⟨x₁, 0, z₁⟩⁻¹ * g2Map b q (fun r ↦ (γ r : ℝ)) * ⟨x₁, 0, z₁⟩) by group]
  exact F1Heis_mul_int _ (g2Map_conj_mem_intSubgroup heven hx₁ γ)

theorem isRightIntPeriodic_one_sub_Psi2Coord (q : ℤ) (ε : ℝ) :
    QuotientGroup.IsRightIntPeriodic (zeroStructConst 2)
      fun t ↦ ((1 - Psi2Coord q ε t : ℝ) : ℂ) :=
  isRightIntPeriodic_one_sub_torusCutoff_coord0 (by omega : 1 ≤ 2) q ε

theorem isLeftMalcevLip_one_sub_Psi2Coord {q : ℤ} {ε : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε) :
    QuotientGroup.IsLeftMalcevLip (zeroStructConst 2) ((q : ℝ) * ε⁻¹)
      fun t ↦ ((1 - Psi2Coord q ε t : ℝ) : ℂ) :=
  isLeftMalcevLip_one_sub_torusCutoff_coord0 (by omega : 1 ≤ 2) hq hε0

theorem continuous_one_sub_Psi2Coord (q : ℤ) (ε : ℝ) :
    Continuous fun t : Fin 2 → ℝ ↦ ((1 - Psi2Coord q ε t : ℝ) : ℂ) :=
  continuous_one_sub_torusCutoff_coord0 (by omega : 1 ≤ 2) q ε

theorem isRightIntPeriodic_Psi2F2Coord {b q : ℤ} {x₀ z₀ x₁ z₁ ε : ℝ}
    (heven : Even (b * q)) (hx₁ : ∃ m : ℤ, (q : ℝ) * x₁ = (m : ℝ)) :
    QuotientGroup.IsRightIntPeriodic (zeroStructConst 2) (Psi2F2Coord b q x₀ z₀ x₁ z₁ ε) := by
  intro t γ; rw [Psi2F2Coord_def, Psi2F2Coord_def, isRightIntPeriodic_F2Coord heven hx₁ t γ,
    malcevMul_zeroStructConst]; simp only [Psi2Coord_def]
  rw [mul_add, show (q : ℝ) * (γ 0 : ℝ) = ((q * γ 0 : ℤ) : ℝ) by push_cast; rfl,
    AddCircle.torusCutoff_add_int]

theorem isLeftMalcevLip_Psi2F2Coord {b q : ℤ} {x₀ z₀ x₁ z₁ ε : ℝ}
    (hq : 1 ≤ q) (hε0 : 0 < ε) :
    QuotientGroup.IsLeftMalcevLip (zeroStructConst 2)
      (2 * Real.pi * (2 * |(b : ℝ)| + |x₀| * (q : ℝ) + 1) + 4 * (q : ℝ) * ε⁻¹)
      (Psi2F2Coord b q x₀ z₀ x₁ z₁ ε) := by
  intro δ t; have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ q)
  rw [Psi2F2Coord_def, Psi2F2Coord_def, Psi2Coord_def, Psi2Coord_def,
    F2Coord_eq, F2Coord_eq, malcevMul_zeroStructConst]
  have h1 := norm_cutoff_mul_quadPhase_sub_le (b := b) (q := q) (x₀ := x₀) (z₀ := z₀)
    (x₁ := x₁) (z₁ := z₁) (a := 0) hq hε0 (t 0) (δ 0) (t 1) (δ 1)
  have harg (s r : ℝ) : (b : ℝ) * (q : ℝ) * s ^ 2 / 2 + (q : ℝ) * s * x₀ + r + z₀ + z₁ -
      (x₁ + (b : ℝ) * s + x₀) * (⌊(q : ℝ) * s⌋ : ℝ) =
      (b : ℝ) * (q : ℝ) * s ^ 2 / 2 + 0 * s + r + (q : ℝ) * s * x₀ + z₀ + z₁ -
      (x₁ + (b : ℝ) * s + x₀) * (⌊(q : ℝ) * s⌋ : ℝ) := by ring
  rw [harg, harg]; refine h1.trans ?_; simp only [abs_zero, add_zero, Fin.sum_univ_two]
  have hnn : 0 ≤ 2 * Real.pi * (2 * |(b : ℝ)| + |x₀| * (q : ℝ)) + 4 * (q : ℝ) * ε⁻¹ := by
    positivity
  nlinarith [Real.pi_pos, abs_nonneg (δ 0), abs_nonneg (δ 1)]

theorem continuous_Psi2F2Coord {b q : ℤ} {x₀ z₀ x₁ z₁ ε : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε) :
    Continuous (Psi2F2Coord b q x₀ z₀ x₁ z₁ ε) :=
  (isLeftMalcevLip_Psi2F2Coord hq hε0).continuous
    (isCoordMalcev_zeroStructConst le_rfl (by omega) (fun _ ↦ 1) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      monotone_const) (by positivity)

theorem integral_one_sub_Psi2Coord_le {q : ℤ} {ε : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε)
    (hε4 : ε ≤ 1 / 4) :
    ∫ u, (1 - Psi2Coord q ε u) ∂AddCircle.unitCubeMeasure 2 ≤ 4 * ε := by
  simpa [Psi2Coord_def] using integral_one_sub_torusCutoff_coord_le (0 : Fin 2) hq hε0 hε4

private lemma measurable_floor_mul (q : ℤ) : Measurable fun s : ℝ ↦ (⌊(q : ℝ) * s⌋ : ℝ) := by
  rw [show (fun s : ℝ ↦ (⌊(q : ℝ) * s⌋ : ℝ)) = fun s : ℝ ↦ (q : ℝ) * s - Int.fract ((q : ℝ) * s)
    from funext fun s ↦ by rw [Int.fract]; ring]
  exact (measurable_const.mul measurable_id).sub
    (measurable_fract.comp (measurable_const.mul measurable_id))

/-- The Haar integral of `Psi2F2Coord` on `G₂/Γ₂` vanishes identically. -/
theorem integral_Psi2F2Coord_eq_zero (b q : ℤ) (x₀ z₀ x₁ z₁ ε : ℝ) :
    ∫ u, Psi2F2Coord b q x₀ z₀ x₁ z₁ ε u ∂AddCircle.unitCubeMeasure 2 = 0 := by
  let base (s : ℝ) : ℂ := (AddCircle.torusCutoff ε ((q : ℝ) * s) : ℂ) *
    e ((b : ℝ) * (q : ℝ) * s ^ 2 / 2 + (q : ℝ) * s * x₀ + z₀ + z₁ -
      (x₁ + (b : ℝ) * s + x₀) * (⌊(q : ℝ) * s⌋ : ℝ))
  have hfac (u : Fin 2 → ℝ) : Psi2F2Coord b q x₀ z₀ x₁ z₁ ε u = base (u 0) * e (u 1) := by
    rw [Psi2F2Coord_def, Psi2Coord_def, F2Coord_eq]; dsimp only [base]
    conv_rhs => rw [mul_assoc, ← e_add]
    congr 2; ring
  refine integral_unitCubeMeasure_mul_e_last (k := 1) (base := fun y ↦ base (y 0)) ?_ ?_ ?_
  · rw [show Psi2F2Coord b q x₀ z₀ x₁ z₁ ε = fun u ↦ base (u 0) * e (u 1) from funext hfac]
    have hbase : Measurable base :=
      (Complex.continuous_ofReal.comp ((continuous_torusCutoff ε).comp
        (continuous_const.mul continuous_id))).measurable.mul
        (continuous_e.measurable.comp (Measurable.sub
          ((((measurable_const.mul (measurable_id.pow_const 2)).div_const 2).add
            ((measurable_const.mul measurable_id).mul measurable_const)).add measurable_const
            |>.add measurable_const)
          (((measurable_const.add (measurable_const.mul measurable_id)).add measurable_const).mul
            (measurable_floor_mul q))))
    exact (hbase.comp (measurable_pi_apply 0)).mul
      (continuous_e.measurable.comp (measurable_pi_apply 1))
  · intro u; rw [Psi2F2Coord_def, Psi2Coord_def, norm_mul, norm_F2Coord, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (AddCircle.torusCutoff_nonneg ε _)]
    exact AddCircle.torusCutoff_le_one ε _
  · intro z y; rw [hfac]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.last, Fin.insertNth, Fin.succAboveCases]

/-- **Unified `G₂/Γ₂` equidistribution bound on an arithmetic progression**. -/
theorem equidG2_prog_bound {b q : ℤ} {x₀ z₀ x₁ z₁ δ : ℝ} {L : ℕ} {h : ℤ → Fin 2 → ℝ}
    (hq : 1 ≤ q) (heven : Even (b * q)) (hx₁ : ∃ m : ℤ, (q : ℝ) * x₁ = (m : ℝ))
    (hδ0 : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hEq : QuotientGroup.IsCoordEquidistributed (zeroStructConst 2) δ L h) :
    ‖(L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, F2Coord b q x₀ z₀ x₁ z₁ (h (m : ℤ))‖ ≤
      (30 * ((q : ℝ) + |(b : ℝ)| + |x₀| * (q : ℝ) + 1)) * Real.sqrt δ := by
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hε0 : 0 < Real.sqrt δ / 4 := by positivity
  have hε4 : Real.sqrt δ / 4 ≤ 1 / 4 := by
    have : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : δ ≤ 1)
    linarith
  have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set C : ℝ := 2 * |(b : ℝ)| + |x₀| * (q : ℝ) + 1
  have heng := equid_cutoff_engine (Ψ := Psi2Coord q (Real.sqrt δ / 4))
    (q := (q : ℝ)) (C := C) hδ0 (by linarith) (by positivity) hEq
    (norm_F2Coord b q x₀ z₀ x₁ z₁)
    (fun t ↦ AddCircle.torusCutoff_nonneg _ ((q : ℝ) * t 0))
    (fun t ↦ AddCircle.torusCutoff_le_one _ ((q : ℝ) * t 0))
    (continuous_one_sub_Psi2Coord q _) (isRightIntPeriodic_one_sub_Psi2Coord q _)
    (isLeftMalcevLip_one_sub_Psi2Coord hq hε0) (integral_one_sub_Psi2Coord_le hq hε0 hε4)
    (continuous_Psi2F2Coord hq hε0) (isRightIntPeriodic_Psi2F2Coord heven hx₁)
    (by simpa [Psi2F2Coord_def] using
      isLeftMalcevLip_Psi2F2Coord (b := b) (x₀ := x₀) (z₀ := z₀) (x₁ := x₁) (z₁ := z₁) hq hε0)
  simp_rw [← Psi2F2Coord_def] at heng; rw [integral_Psi2F2Coord_eq_zero, sub_zero] at heng
  set K : ℝ := (q : ℝ) + |(b : ℝ)| + |x₀| * (q : ℝ) + 1
  have hCK : 2 + 2 * Real.pi * C ≤ 16 * K := by
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hC0 : 0 ≤ C := by positivity
    dsimp only [C, K]; nlinarith [abs_nonneg (b : ℝ), abs_nonneg x₀]
  have hqnn : 0 ≤ |x₀| * (q : ℝ) := by positivity
  exact (heng.trans (by linarith)).trans <| sqrt_combine_30 (q := (q : ℝ)) hδ0 hδ10
    (by dsimp only [K]; linarith [abs_nonneg (b : ℝ)])
    (by dsimp only [K]; linarith [abs_nonneg (b : ℝ)]) hCK

/-! ### Section 5: Subnilmanifold `G₃/Γ₃` Observables `F₃`, `Ψ₃`, and Equidistribution Asymptotic -/

/-- Unified $1$-dimensional subgroup embedding `G₃ ↪ TauCeti.HeisenbergGroup ℝ` covering all
three `G₃/Γ₃` constructions (`main.tex:463-658, 827-913`). -/
noncomputable def g3Map (B Q F_p : ℤ) (t : Fin 1 → ℝ) : TauCeti.HeisenbergGroup ℝ :=
  ⟨(B : ℝ) * t 0, (Q : ℝ) * t 0, (B : ℝ) * (Q : ℝ) * (t 0) ^ 2 / 2 + (F_p : ℝ) * t 0⟩

lemma g3Map_def (B Q F_p : ℤ) (t : Fin 1 → ℝ) : g3Map B Q F_p t =
    ⟨(B : ℝ) * t 0, (Q : ℝ) * t 0, (B : ℝ) * (Q : ℝ) * (t 0) ^ 2 / 2 + (F_p : ℝ) * t 0⟩ := by rfl
@[simp] theorem g3Map_x (B Q F_p : ℤ) (t : Fin 1 → ℝ) :
    (g3Map B Q F_p t).x = (B : ℝ) * t 0 := by rfl
@[simp] theorem g3Map_y (B Q F_p : ℤ) (t : Fin 1 → ℝ) :
    (g3Map B Q F_p t).y = (Q : ℝ) * t 0 := by rfl
@[simp] theorem g3Map_z (B Q F_p : ℤ) (t : Fin 1 → ℝ) :
    (g3Map B Q F_p t).z = (B : ℝ) * (Q : ℝ) * (t 0) ^ 2 / 2 + (F_p : ℝ) * t 0 := by rfl

theorem g3Map_add (B Q F_p : ℤ) (t u : Fin 1 → ℝ) :
    g3Map B Q F_p (t + u) = g3Map B Q F_p t * g3Map B Q F_p u := by
  ext <;> simp [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z] <;> ring

theorem g3Map_conj_mem_intSubgroup {B Q F_p : ℤ} {x₁ z₁ : ℝ}
    (heven : Even (B * Q)) (hx₁ : ∃ m : ℤ, (Q : ℝ) * x₁ = (m : ℝ)) (k : Fin 1 → ℤ) :
    (⟨x₁, 0, z₁⟩ : TauCeti.HeisenbergGroup ℝ)⁻¹ *
        g3Map B Q F_p (fun r ↦ (k r : ℝ)) * ⟨x₁, 0, z₁⟩ ∈
      TauCeti.HeisenbergGroup.intSubgroup := by
  rw [show g3Map B Q F_p (fun r ↦ (k r : ℝ)) =
      g2Map B Q (fun r ↦ ((![k 0, F_p * k 0] r : ℤ) : ℝ)) by ext <;> simp]
  exact g2Map_conj_mem_intSubgroup heven hx₁ ![k 0, F_p * k 0]

/-- Pulled-back observable `F₃` on `G₃/Γ₃` in Mal'cev coordinates (`main.tex:594, 828`). -/
noncomputable def F3Coord (B Q F_p : ℤ) (x₀ z₀ x₁ z₁ : ℝ) (t : Fin 1 → ℝ) : ℂ :=
  F1Heis (⟨x₀, 0, z₀⟩ * g3Map B Q F_p t * ⟨x₁, 0, z₁⟩)

lemma F3Coord_def (B Q F_p : ℤ) (x₀ z₀ x₁ z₁ : ℝ) (t : Fin 1 → ℝ) :
    F3Coord B Q F_p x₀ z₀ x₁ z₁ t = F1Heis (⟨x₀, 0, z₀⟩ * g3Map B Q F_p t * ⟨x₁, 0, z₁⟩) := by rfl

/-- Cutoff observable `Ψ₃(t) = torusCutoff ε (Q t₀)` on `G₃/Γ₃`. -/
noncomputable def Psi3Coord (Q : ℤ) (ε : ℝ) (t : Fin 1 → ℝ) : ℝ :=
  AddCircle.torusCutoff ε ((Q : ℝ) * t 0)

lemma Psi3Coord_def (Q : ℤ) (ε : ℝ) (t : Fin 1 → ℝ) :
    Psi3Coord Q ε t = AddCircle.torusCutoff ε ((Q : ℝ) * t 0) := by rfl

/-- Smoothed observable `(Ψ₃ F₃)(t) = Ψ₃(t) F₃(t)` on `G₃/Γ₃`. -/
noncomputable def Psi3F3Coord (B Q F_p : ℤ) (x₀ z₀ x₁ z₁ ε : ℝ) (t : Fin 1 → ℝ) : ℂ :=
  (Psi3Coord Q ε t : ℂ) * F3Coord B Q F_p x₀ z₀ x₁ z₁ t

lemma Psi3F3Coord_def (B Q F_p : ℤ) (x₀ z₀ x₁ z₁ ε : ℝ) (t : Fin 1 → ℝ) :
    Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε t =
      (Psi3Coord Q ε t : ℂ) * F3Coord B Q F_p x₀ z₀ x₁ z₁ t := by rfl

theorem F3Coord_eq (B Q F_p : ℤ) (x₀ z₀ x₁ z₁ : ℝ) (t : Fin 1 → ℝ) :
    F3Coord B Q F_p x₀ z₀ x₁ z₁ t =
      e ((B : ℝ) * (Q : ℝ) * (t 0) ^ 2 / 2 + (F_p : ℝ) * t 0 + (Q : ℝ) * t 0 * x₀ + z₀ + z₁ -
        (x₁ + (B : ℝ) * t 0 + x₀) * (⌊(Q : ℝ) * t 0⌋ : ℝ)) := by
  rw [F3Coord_def, F1Heis_def]
  simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, g3Map_x, g3Map_y, g3Map_z, mul_zero, add_zero, zero_add]
  congr 1; ring

@[simp] theorem norm_F3Coord (B Q F_p : ℤ) (x₀ z₀ x₁ z₁ : ℝ) (t : Fin 1 → ℝ) :
    ‖F3Coord B Q F_p x₀ z₀ x₁ z₁ t‖ = 1 := by rw [F3Coord_eq, norm_e]

theorem isRightIntPeriodic_F3Coord {B Q F_p : ℤ} {x₀ z₀ x₁ z₁ : ℝ}
    (heven : Even (B * Q)) (hx₁ : ∃ m : ℤ, (Q : ℝ) * x₁ = (m : ℝ)) :
    QuotientGroup.IsRightIntPeriodic (zeroStructConst 1) (F3Coord B Q F_p x₀ z₀ x₁ z₁) := by
  intro t γ; rw [F3Coord_def, F3Coord_def, malcevMul_zeroStructConst]
  change F1Heis (⟨x₀, 0, z₀⟩ * g3Map B Q F_p (t + fun r ↦ (γ r : ℝ)) * ⟨x₁, 0, z₁⟩) = _
  rw [g3Map_add,
    show (⟨x₀, 0, z₀⟩ : TauCeti.HeisenbergGroup ℝ) *
        (g3Map B Q F_p t * g3Map B Q F_p fun r ↦ (γ r : ℝ)) * ⟨x₁, 0, z₁⟩ =
      (⟨x₀, 0, z₀⟩ * g3Map B Q F_p t * ⟨x₁, 0, z₁⟩) *
        (⟨x₁, 0, z₁⟩⁻¹ * g3Map B Q F_p (fun r ↦ (γ r : ℝ)) * ⟨x₁, 0, z₁⟩) by group]
  exact F1Heis_mul_int _ (g3Map_conj_mem_intSubgroup heven hx₁ γ)

theorem isRightIntPeriodic_one_sub_Psi3Coord (Q : ℤ) (ε : ℝ) :
    QuotientGroup.IsRightIntPeriodic (zeroStructConst 1)
      fun t ↦ ((1 - Psi3Coord Q ε t : ℝ) : ℂ) :=
  isRightIntPeriodic_one_sub_torusCutoff_coord0 (by omega : 1 ≤ 1) Q ε

theorem isLeftMalcevLip_one_sub_Psi3Coord {Q : ℤ} {ε : ℝ} (hQ : 1 ≤ Q) (hε0 : 0 < ε) :
    QuotientGroup.IsLeftMalcevLip (zeroStructConst 1) ((Q : ℝ) * ε⁻¹)
      fun t ↦ ((1 - Psi3Coord Q ε t : ℝ) : ℂ) :=
  isLeftMalcevLip_one_sub_torusCutoff_coord0 (by omega : 1 ≤ 1) hQ hε0

theorem continuous_one_sub_Psi3Coord (Q : ℤ) (ε : ℝ) :
    Continuous fun t : Fin 1 → ℝ ↦ ((1 - Psi3Coord Q ε t : ℝ) : ℂ) :=
  continuous_one_sub_torusCutoff_coord0 (by omega : 1 ≤ 1) Q ε

theorem isRightIntPeriodic_Psi3F3Coord {B Q F_p : ℤ} {x₀ z₀ x₁ z₁ ε : ℝ}
    (heven : Even (B * Q)) (hx₁ : ∃ m : ℤ, (Q : ℝ) * x₁ = (m : ℝ)) :
    QuotientGroup.IsRightIntPeriodic (zeroStructConst 1) (Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε) := by
  intro t γ; rw [Psi3F3Coord_def, Psi3F3Coord_def, isRightIntPeriodic_F3Coord heven hx₁ t γ,
    malcevMul_zeroStructConst]; simp only [Psi3Coord_def]
  rw [mul_add, show (Q : ℝ) * (γ 0 : ℝ) = ((Q * γ 0 : ℤ) : ℝ) by push_cast; rfl,
    AddCircle.torusCutoff_add_int]

theorem isLeftMalcevLip_Psi3F3Coord {B Q F_p : ℤ} {x₀ z₀ x₁ z₁ ε : ℝ}
    (hQ : 1 ≤ Q) (hε0 : 0 < ε) :
    QuotientGroup.IsLeftMalcevLip (zeroStructConst 1)
      (2 * Real.pi * (2 * |(B : ℝ)| + |(F_p : ℝ)| + |x₀| * (Q : ℝ)) + 4 * (Q : ℝ) * ε⁻¹)
      (Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε) := by
  intro δ t; rw [Psi3F3Coord_def, Psi3F3Coord_def, Psi3Coord_def, Psi3Coord_def,
    F3Coord_eq, F3Coord_eq, malcevMul_zeroStructConst]
  have h1 := norm_cutoff_mul_quadPhase_sub_le (b := B) (q := Q) (x₀ := x₀) (z₀ := z₀)
    (x₁ := x₁) (z₁ := z₁) (a := (F_p : ℝ)) hQ hε0 (t 0) (δ 0) 0 0
  simp only [add_zero, abs_zero, mul_zero, Fin.sum_univ_one] at h1 ⊢; exact h1

theorem continuous_Psi3F3Coord {B Q F_p : ℤ} {x₀ z₀ x₁ z₁ ε : ℝ} (hQ : 1 ≤ Q) (hε0 : 0 < ε) :
    Continuous (Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε) :=
  (isLeftMalcevLip_Psi3F3Coord hQ hε0).continuous
    (isCoordMalcev_zeroStructConst le_rfl le_rfl (fun _ ↦ 1) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      monotone_const) (by positivity)

theorem integral_one_sub_Psi3Coord_le {Q : ℤ} {ε : ℝ} (hQ : 1 ≤ Q) (hε0 : 0 < ε)
    (hε4 : ε ≤ 1 / 4) :
    ∫ u, (1 - Psi3Coord Q ε u) ∂AddCircle.unitCubeMeasure 1 ≤ 4 * ε := by
  simpa [Psi3Coord_def] using integral_one_sub_torusCutoff_coord_le (0 : Fin 1) hQ hε0 hε4

/-- The unit-cube integral of `F3Coord` coincides with the 1D interval integral over `0..1`. -/
theorem integral_F3Coord_eq (B Q F_p : ℤ) (x₀ z₀ x₁ z₁ : ℝ) :
    ∫ u, F3Coord B Q F_p x₀ z₀ x₁ z₁ u ∂AddCircle.unitCubeMeasure 1 =
      ∫ u in (0 : ℝ)..1, F3Coord B Q F_p x₀ z₀ x₁ z₁ (fun _ ↦ u) := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (AddCircle.unitCubeMeasure 1) ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [AddCircle.unitCubeMeasure_def]
    exact measurePreserving_funUnique ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) (Fin 1)
  have hfun : F3Coord B Q F_p x₀ z₀ x₁ z₁ =
      fun u : Fin 1 → ℝ ↦ F3Coord B Q F_p x₀ z₀ x₁ z₁ (fun _ ↦ u 0) :=
    funext fun u ↦ congrArg _ (funext fun i ↦ by fin_cases i; rfl)
  rw [intervalIntegral.integral_of_le zero_le_one, hfun]
  simpa [MeasurableEquiv.funUnique] using
    hmp.integral_comp' (fun t : ℝ ↦ F3Coord B Q F_p x₀ z₀ x₁ z₁ (fun _ ↦ t))

/-- **Unified `G₃/Γ₃` equidistribution asymptotic on an arithmetic progression**. -/
theorem equidG3_prog_approx {B Q F_p : ℤ} {x₀ z₀ x₁ z₁ δ : ℝ} {L : ℕ} {h : ℤ → Fin 1 → ℝ}
    (hQ : 1 ≤ Q) (heven : Even (B * Q)) (hx₁ : ∃ m : ℤ, (Q : ℝ) * x₁ = (m : ℝ))
    (hδ0 : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hEq : QuotientGroup.IsCoordEquidistributed (zeroStructConst 1) δ L h) :
    ‖(L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, F3Coord B Q F_p x₀ z₀ x₁ z₁ (h (m : ℤ)) -
        ∫ u in (0 : ℝ)..1, F3Coord B Q F_p x₀ z₀ x₁ z₁ (fun _ ↦ u)‖ ≤
      (30 * ((Q : ℝ) + |(B : ℝ)| + |(F_p : ℝ)| + |x₀| * (Q : ℝ) + 1)) * Real.sqrt δ := by
  set ε : ℝ := Real.sqrt δ / 4
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := by
    have : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : δ ≤ 1)
    dsimp only [ε]; linarith
  have hQR1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  set C : ℝ := 2 * |(B : ℝ)| + |(F_p : ℝ)| + |x₀| * (Q : ℝ)
  have heng := equid_cutoff_engine (Ψ := Psi3Coord Q (Real.sqrt δ / 4))
    (q := (Q : ℝ)) (C := C) hδ0 (by linarith) (by dsimp only [C]; positivity) hEq
    (norm_F3Coord B Q F_p x₀ z₀ x₁ z₁)
    (fun t ↦ AddCircle.torusCutoff_nonneg _ ((Q : ℝ) * t 0))
    (fun t ↦ AddCircle.torusCutoff_le_one _ ((Q : ℝ) * t 0))
    (continuous_one_sub_Psi3Coord Q _) (isRightIntPeriodic_one_sub_Psi3Coord Q _)
    (isLeftMalcevLip_one_sub_Psi3Coord hQ hε0) (integral_one_sub_Psi3Coord_le hQ hε0 hε4)
    (continuous_Psi3F3Coord hQ hε0) (isRightIntPeriodic_Psi3F3Coord heven hx₁)
    (isLeftMalcevLip_Psi3F3Coord (B := B) (Q := Q) (F_p := F_p) (x₀ := x₀) (z₀ := z₀)
      (x₁ := x₁) (z₁ := z₁) (ε := Real.sqrt δ / 4) hQ hε0)
  simp_rw [← Psi3F3Coord_def] at heng
  have hmeas_F3 : Measurable (F3Coord B Q F_p x₀ z₀ x₁ z₁) := by
    rw [show F3Coord B Q F_p x₀ z₀ x₁ z₁ = fun t : Fin 1 → ℝ ↦
        e ((B : ℝ) * (Q : ℝ) * (t 0) ^ 2 / 2 + (F_p : ℝ) * t 0 + (Q : ℝ) * t 0 * x₀ + z₀ + z₁ -
          (x₁ + (B : ℝ) * t 0 + x₀) * (⌊(Q : ℝ) * t 0⌋ : ℝ)) from
      funext (F3Coord_eq B Q F_p x₀ z₀ x₁ z₁)]
    exact continuous_e.measurable.comp (Measurable.sub
      (((((measurable_const.mul ((measurable_pi_apply 0).pow_const 2)).div_const 2).add
        (measurable_const.mul (measurable_pi_apply 0))).add
        ((measurable_const.mul (measurable_pi_apply 0)).mul measurable_const)).add measurable_const
        |>.add measurable_const)
      (((measurable_const.add (measurable_const.mul (measurable_pi_apply 0))).add
        measurable_const).mul ((measurable_floor_mul Q).comp (measurable_pi_apply 0))))
  have hF3_int : Integrable (F3Coord B Q F_p x₀ z₀ x₁ z₁) (AddCircle.unitCubeMeasure 1) :=
    Integrable.of_bound hmeas_F3.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u ↦ (norm_F3Coord B Q F_p x₀ z₀ x₁ z₁ u).le)
  have hPsiF3_int :
      Integrable (Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε) (AddCircle.unitCubeMeasure 1) :=
    Integrable.of_bound (continuous_Psi3F3Coord hQ hε0).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Psi3F3Coord_def, Psi3Coord_def, norm_mul, norm_F3Coord, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (AddCircle.torusCutoff_nonneg ε _)]
        exact AddCircle.torusCutoff_le_one ε _)
  have hint_diff :
      ‖∫ u, Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε u ∂AddCircle.unitCubeMeasure 1 -
          ∫ u, F3Coord B Q F_p x₀ z₀ x₁ z₁ u ∂AddCircle.unitCubeMeasure 1‖ ≤ Real.sqrt δ := by
    rw [← integral_sub hPsiF3_int hF3_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [show (fun u ↦ ‖Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε u - F3Coord B Q F_p x₀ z₀ x₁ z₁ u‖) =
          fun u ↦ 1 - Psi3Coord Q ε u by
        ext u; rw [Psi3F3Coord_def,
          show (Psi3Coord Q ε u : ℂ) * F3Coord B Q F_p x₀ z₀ x₁ z₁ u -
              F3Coord B Q F_p x₀ z₀ x₁ z₁ u =
            -(((1 - Psi3Coord Q ε u : ℝ) : ℂ) * F3Coord B Q F_p x₀ z₀ x₁ z₁ u) by push_cast; ring,
          norm_neg, norm_mul, norm_F3Coord, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Psi3Coord_def, abs_of_nonneg (sub_nonneg.mpr (AddCircle.torusCutoff_le_one ε _))]]
    exact (integral_one_sub_Psi3Coord_le hQ hε0 hε4).trans_eq (by dsimp only [ε]; ring)
  rw [← integral_F3Coord_eq]
  have htri : ‖(L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, F3Coord B Q F_p x₀ z₀ x₁ z₁ (h (m : ℤ)) -
        ∫ u, F3Coord B Q F_p x₀ z₀ x₁ z₁ u ∂AddCircle.unitCubeMeasure 1‖ ≤
      2 * Real.sqrt δ + 20 * (Q : ℝ) * Real.sqrt δ + δ * (2 + 2 * Real.pi * C) := by
    rw [show (L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, F3Coord B Q F_p x₀ z₀ x₁ z₁ (h (m : ℤ)) -
          ∫ u, F3Coord B Q F_p x₀ z₀ x₁ z₁ u ∂AddCircle.unitCubeMeasure 1 =
        ((L : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 L, F3Coord B Q F_p x₀ z₀ x₁ z₁ (h (m : ℤ)) -
            ∫ u, Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε u ∂AddCircle.unitCubeMeasure 1) +
          (∫ u, Psi3F3Coord B Q F_p x₀ z₀ x₁ z₁ ε u ∂AddCircle.unitCubeMeasure 1 -
            ∫ u, F3Coord B Q F_p x₀ z₀ x₁ z₁ u ∂AddCircle.unitCubeMeasure 1) by ring]
    exact (norm_add_le _ _).trans (by linarith [heng, hint_diff])
  set K : ℝ := (Q : ℝ) + |(B : ℝ)| + |(F_p : ℝ)| + |x₀| * (Q : ℝ) + 1
  have hCK : 2 + 2 * Real.pi * C ≤ 16 * K := by
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hC0 : 0 ≤ C := by positivity
    dsimp only [C, K]; nlinarith [abs_nonneg (B : ℝ), abs_nonneg (F_p : ℝ), abs_nonneg x₀]
  have hQnn : 0 ≤ |x₀| * (Q : ℝ) := by positivity
  exact htri.trans <| sqrt_combine_30 (q := (Q : ℝ)) hδ0 hδ10
    (by dsimp only [K]; linarith [abs_nonneg (B : ℝ), abs_nonneg (F_p : ℝ)])
    (by dsimp only [K]; linarith [abs_nonneg (B : ℝ), abs_nonneg (F_p : ℝ)]) hCK

/-! ### Section 6: Arithmetic Progression Block Partition and Riemann Sum-to-Integral Bound -/

/-- Starting offset `n₀` for the `(j, k)`-th length-`L` arithmetic progression of step `q`
consisting of elements congruent to `j (mod q)` in `(k L q, (k + 1) L q]`. -/
def apBlockBase (q L j k : ℕ) : ℤ :=
  if j = 0 then ((k * L : ℕ) : ℤ) * (q : ℤ)
  else ((k * L : ℕ) : ℤ) * (q : ℤ) + (j : ℤ) - (q : ℤ)

lemma apBlockBase_def (q L j k : ℕ) :
    apBlockBase q L j k =
      if j = 0 then ((k * L : ℕ) : ℤ) * (q : ℤ)
      else ((k * L : ℕ) : ℤ) * (q : ℤ) + (j : ℤ) - (q : ℤ) := by rfl

theorem apBlockBase_mem_Icc_and_mod {q L j k m : ℕ} (hq : 1 ≤ q) (hj : j < q)
    (hm1 : 1 ≤ m) (hmL : m ≤ L) :
    ((k * L * q + 1 : ℕ) : ℤ) ≤ apBlockBase q L j k + (m : ℤ) * (q : ℤ) ∧
      apBlockBase q L j k + (m : ℤ) * (q : ℤ) ≤ (((k + 1) * L * q : ℕ) : ℤ) ∧
      (apBlockBase q L j k + (m : ℤ) * (q : ℤ)) % (q : ℤ) = (j : ℤ) := by
  rw [apBlockBase_def]
  have hadd : ((k + 1) * L * q : ℕ) = k * L * q + L * q := by ring
  split_ifs with hj0
  · subst hj0
    refine ⟨by push_cast; nlinarith, by rw [hadd]; push_cast; nlinarith, ?_⟩
    rw [show ((k * L : ℕ) : ℤ) * (q : ℤ) + (m : ℤ) * (q : ℤ) =
      (((k * L : ℕ) : ℤ) + (m : ℤ)) * (q : ℤ) by ring, Int.mul_emod_left]; simp
  · have hj1 : (1 : ℤ) ≤ (j : ℤ) := by omega
    refine ⟨by push_cast; nlinarith, by rw [hadd]; push_cast; nlinarith, ?_⟩
    rw [show ((k * L : ℕ) : ℤ) * (q : ℤ) + (j : ℤ) - (q : ℤ) + (m : ℤ) * (q : ℤ) =
        (j : ℤ) + (q : ℤ) * (((k * L : ℕ) : ℤ) + (m : ℤ) - 1) by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Exact partition of `∑ n ∈ Finset.Icc 1 X, f (n : ℤ)` into `q * (X / (q * L))` uniform
length-`L` arithmetic progressions of step `q` plus the tail `Finset.Ioc (K * (q * L)) X`. -/
theorem sum_Icc_eq_ap_blocks_add_tail {q L X : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L) (f : ℤ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, f (n : ℤ) =
      (∑ j ∈ Finset.range q, ∑ k ∈ Finset.range (X / (q * L)),
        ∑ m ∈ Finset.Icc 1 L, f (apBlockBase q L j k + (m : ℤ) * (q : ℤ))) +
      ∑ n ∈ Finset.Ioc ((X / (q * L)) * (q * L)) X, f (n : ℤ) := by
  set K : ℕ := X / (q * L); set M : ℕ := K * (q * L)
  have hMX : M ≤ X := Nat.div_mul_le_self X (q * L)
  rw [show Finset.Icc 1 X = Finset.Icc 1 M ∪ Finset.Ioc M X by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega),
    ← Finset.sum_product', ← Finset.sum_product']; congr 1; symm
  let fwd : (ℕ × ℕ) × ℕ → ℕ := fun p ↦ (apBlockBase q L p.1.1 p.1.2 + (p.2 : ℤ) * (q : ℤ)).toNat
  let bwd : ℕ → (ℕ × ℕ) × ℕ := fun n ↦ ((n % q, (n - 1) / q / L), (n - 1) / q % L + 1)
  refine Finset.sum_nbij' fwd bwd (fun p hp ↦ ?_) (fun n hn ↦ ?_) (fun p hp ↦ ?_)
    (fun n hn ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    have hbd := apBlockBase_mem_Icc_and_mod (k := p.1.2) hq hp.1.1 hp.2.1 hp.2.2
    have hleM : (p.1.2 + 1) * L * q ≤ M :=
      (by ring : (p.1.2 + 1) * L * q = (p.1.2 + 1) * (q * L)).trans_le
        (Nat.mul_le_mul_right _ hp.1.2)
    dsimp only [fwd]; omega
  · simp only [Finset.mem_Icc, Finset.mem_product, Finset.mem_range] at hn ⊢; dsimp only [bwd]
    have ht : (n - 1) / q < K * L :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr
        (by have : K * L * q = M := (by dsimp only [M]; ring); omega)
    exact ⟨⟨Nat.mod_lt n (by omega), (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr ht⟩,
      by omega, by have := Nat.mod_lt ((n - 1) / q) (by omega : 0 < L); omega⟩
  · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have hbd := apBlockBase_mem_Icc_and_mod (k := p.1.2) hq hp.1.1 hp.2.1 hp.2.2
    have hval : (fwd p : ℤ) = apBlockBase q L p.1.1 p.1.2 + (p.2 : ℤ) * (q : ℤ) := by
      dsimp only [fwd]; omega
    have hfwd1 : 1 ≤ fwd p := by omega
    have hj : fwd p % q = p.1.1 := by
      exact_mod_cast (by rw [Int.natCast_emod, hval, hbd.2.2] : ((fwd p % q : ℕ) : ℤ) = p.1.1)
    have ht : (fwd p - 1) / q = p.1.2 * L + (p.2 - 1) := by
      rw [show (fwd p - 1 : ℕ) = q * (p.1.2 * L + (p.2 - 1)) +
            (if p.1.1 = 0 then q - 1 else p.1.1 - 1) by
          rw [apBlockBase_def] at hval; split_ifs at hval ⊢ with h0
          · zify [hq, hp.2.1, hfwd1]; push_cast at hval; nlinarith
          · have hp1 : 1 ≤ p.1.1 := by omega
            zify [hq, hp.2.1, hfwd1, hp1]; push_cast at hval; nlinarith,
        Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt (by split_ifs <;> omega), add_zero]
    dsimp only [bwd]; rw [hj, ht, Nat.mul_comm p.1.2 L, Nat.mul_add_div (by omega : 0 < L),
      Nat.div_eq_of_lt (by omega : p.2 - 1 < L), add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : p.2 - 1 < L)]
    exact Prod.ext (Prod.ext rfl rfl) (by omega)
  · simp only [Finset.mem_Icc] at hn; dsimp only [fwd, bwd]; rw [apBlockBase_def]
    set j : ℕ := n % q; set t : ℕ := (n - 1) / q
    have hjlt : j < q := Nat.mod_lt n (by omega)
    have ht_eqZ : ((t / L * L : ℕ) : ℤ) + ((t % L : ℕ) : ℤ) = (t : ℤ) := by
      exact_mod_cast (by linarith [Nat.div_add_mod t L] : t / L * L + t % L = t)
    have hval : (if j = 0 then ((t / L * L : ℕ) : ℤ) * (q : ℤ)
        else ((t / L * L : ℕ) : ℤ) * (q : ℤ) + (j : ℤ) - (q : ℤ)) +
        ((t % L + 1 : ℕ) : ℤ) * (q : ℤ) = (n : ℤ) := by
      split_ifs with hj0
      · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hj0
        have hc1 : 1 ≤ c := by rcases c with _ | c <;> simp_all
        have htc : t = c - 1 := by
          dsimp only [t]; rw [hc, show q * c - 1 = q * (c - 1) + (q - 1) by
            cases c with | zero => omega | succ c' => simp [Nat.mul_succ]; omega,
            Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
        have hsum : ((t / L * L : ℕ) : ℤ) + ((t % L + 1 : ℕ) : ℤ) = (c : ℤ) := by omega
        have hnc : (n : ℤ) = (q : ℤ) * (c : ℤ) := by exact_mod_cast hc
        nlinarith
      · have hj1 : 1 ≤ j := by omega
        have hmod_sub : (n - 1) % q = j - 1 := by
          have : n - 1 = q * (n / q) + (j - 1) := by have := Nat.div_add_mod n q; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j - 1 < q)]
        have hnt : q * t + j = n := by have := Nat.div_add_mod (n - 1) q; dsimp only [t] at *; omega
        have hsum : ((t / L * L : ℕ) : ℤ) + ((t % L + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by omega
        have hntZ : (q : ℤ) * (t : ℤ) + (j : ℤ) = (n : ℤ) := by exact_mod_cast hnt
        nlinarith
    rw [hval]; simp
  · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have h1 := (apBlockBase_mem_Icc_and_mod (k := p.1.2) hq hp.1.1 hp.2.1 hp.2.2).1
    dsimp only [fwd]; congr 1; omega

/-- **Riemann sum-to-integral bound** (`main.tex:611`): if `f : ℝ → ℂ` is continuous and
`M`-Lipschitz on `[0, K]`, then `‖∑_{k=1}^K f(k) - ∫_0^K f(u) du‖ ≤ K M`. -/
theorem norm_sum_sub_integral_le {K : ℕ} {M : ℝ} {f : ℝ → ℂ} (hM : 0 ≤ M)
    (hcont : Continuous f)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) (K : ℝ), ∀ y ∈ Set.Icc (0 : ℝ) (K : ℝ),
      ‖f x - f y‖ ≤ M * |x - y|) :
    ‖(∑ k ∈ Finset.Icc 1 K, f (k : ℝ)) - ∫ u in (0 : ℝ)..(K : ℝ), f u‖ ≤ (K : ℝ) * M := by
  have hsum_eq : ∑ k ∈ Finset.Icc 1 K, f (k : ℝ) = ∑ k ∈ Finset.range K, f (((k + 1 : ℕ) : ℝ)) :=
    Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1)
      (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun k _ ↦ by omega)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk; congr 1; exact_mod_cast (by omega : k = k - 1 + 1))
  have hint_eq : ∀ n : ℕ, ∫ u in (0 : ℝ)..(n : ℝ), f u =
      ∑ k ∈ Finset.range n, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), f u := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (n : ℝ))
        (hcont.intervalIntegrable (n : ℝ) ((n + 1 : ℕ) : ℝ))]
  rw [hsum_eq, hint_eq K, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range K, ‖f (((k + 1 : ℕ) : ℝ)) - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), f u‖
    _ ≤ ∑ _k ∈ Finset.range K, M := Finset.sum_le_sum fun k hk ↦ by
        have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
        rw [show f (((k + 1 : ℕ) : ℝ)) =
              ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (((k + 1 : ℕ) : ℝ)) by
            rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring,
          ← intervalIntegral.integral_sub
            (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
          (f := fun u : ℝ ↦ f (((k + 1 : ℕ) : ℝ)) - f u) (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
          fun u hu ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; push_cast; ring)
        rw [Set.uIoc_of_le hle] at hu
        have hdist : |(((k + 1 : ℕ) : ℝ)) - u| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; rfl
          linarith [hu.1]
        exact (hlip _ ⟨by positivity, by exact_mod_cast hkK⟩ _
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) k, hu.1],
            hu.2.trans (by exact_mod_cast hkK)⟩).trans
          ((mul_le_mul_of_nonneg_left hdist hM).trans_eq (mul_one M))
    _ = (K : ℝ) * M := by simp

end Papers.arxiv_2608_30078
