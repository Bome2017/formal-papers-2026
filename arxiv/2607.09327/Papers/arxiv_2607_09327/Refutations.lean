module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Dementiev, Fedor Pribytkov, Danil
   Sagunov, "Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via
   Stereometry", arXiv:2607.09327, https://arxiv.org/abs/2607.09327. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Papers.arxiv_2607_09327.Defs
public import Papers.arxiv_2607_09327.PolytopeEdges
public import Papers.arxiv_2607_09327.SeparatorCurve
public import Papers.arxiv_2607_09327.SphericalImage

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Case-2 Refutations of Theorem 1 (`thm:main`) and Section 6 Merging

This module commits unconditional, `sorry`-free disproofs under standard Lean axioms of:

1. **Theorem 1 (`thm:main`, `main.tex:424-443`)**: refuted for every `C₁ : ℝ`, every `C₂ < 1`, and
   every threshold `N₀ : ℕ` on strictly positive, integer-valued, pairwise non-collinear valuations
   with a strictly envy-free feasible allocation `X` (`not_thm_main`,
   `not_merge_for_any_nontrivial_split`).
2. **Section 6 Merging (`main.tex:1047-1073`)**: direct 5-agent counterexample on the 3D cube
   `[0, 10]³` where `X_L` and `X_R` are feasible and envy-free on `L` and `R`, agree on `S`, and
   the spherical square `Γ = gammaCurve C` strictly separates `u_L` from `u_R` on `𝕊²`, yet agent
   `a_L` strictly envies `a_R` (`110 < 120`) in `X_L ∪ X_R` (`cube_merging_counterexample`).

Refutations of Lemma 5 (`thm:enumerate`) and Section 5 Balancedness are in `RefutationsGeom.lean`.

## Main results

- `Papers.arxiv_2607_09327.not_merge_for_any_nontrivial_split`
- `Papers.arxiv_2607_09327.not_thm_main`
- `Papers.arxiv_2607_09327.cube_merging_counterexample`
-/

public section

namespace Papers.arxiv_2607_09327

open scoped RealInnerProductSpace

/-! ### Part 1: Universal Refutation of Theorem 1 (`thm:main`, `main.tex:424-443`) -/

/-- Common Pythagorean denominator `D = ∏ i : Fin n, ((n + 1)² + (i + 1)²)`. -/
public def coneDenom (n : ℕ) : ℕ :=
  ∏ i : Fin n, ((n + 1) ^ 2 + (i.1 + 1) ^ 2)

/-- First integer coordinate `a_i` of the `i`-th Pythagorean cone valuation. -/
public def coneA (n : ℕ) (i : Fin n) : ℕ :=
  ((n + 1) ^ 2 - (i.1 + 1) ^ 2) * (coneDenom n / ((n + 1) ^ 2 + (i.1 + 1) ^ 2))

/-- Second integer coordinate `b_i` of the `i`-th Pythagorean cone valuation. -/
public def coneB (n : ℕ) (i : Fin n) : ℕ :=
  (2 * (n + 1) * (i.1 + 1)) * (coneDenom n / ((n + 1) ^ 2 + (i.1 + 1) ^ 2))

/-- Scaling factor `M = 2 * D`. -/
public def coneM (n : ℕ) : ℕ :=
  2 * coneDenom n

/-- Strictly positive, integer-valued, pairwise non-collinear valuations `v_i = (a_i, b_i, D)`. -/
public noncomputable def coneVal (n : ℕ) (i : Fin n) : Vec3 :=
  !₂[(coneA n i : ℝ), (coneB n i : ℝ), (coneDenom n : ℝ)]

/-- Strictly envy-free allocation `x_i = (M * a_i, M * b_i, M * D)`. -/
public def coneAlloc (n : ℕ) (i : Fin n) : Bundle :=
  ![coneM n * coneA n i, coneM n * coneB n i, coneM n * coneDenom n]

/-- Total item supply `k = ∑ i, x_i`. -/
public def coneItems (n : ℕ) : Bundle :=
  fun t ↦ ∑ i : Fin n, coneAlloc n i t

private lemma coneDenom_pos (n : ℕ) : 0 < coneDenom n := by
  unfold coneDenom
  exact Finset.prod_pos fun i _ ↦ by positivity

private lemma coneFactor_dvd (n : ℕ) (i : Fin n) :
    (n + 1) ^ 2 + (i.1 + 1) ^ 2 ∣ coneDenom n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

private lemma coneQuot_pos (n : ℕ) (i : Fin n) :
    0 < coneDenom n / ((n + 1) ^ 2 + (i.1 + 1) ^ 2) := by
  have hdvd := coneFactor_dvd n i
  have hpos := coneDenom_pos n
  have hmul := Nat.div_mul_cancel hdvd
  by_contra h0
  have hq : coneDenom n / ((n + 1) ^ 2 + (i.1 + 1) ^ 2) = 0 := Nat.eq_zero_of_not_pos h0
  rw [hq, zero_mul] at hmul
  omega

private lemma coneA_pos (n : ℕ) (i : Fin n) : 0 < coneA n i := by
  unfold coneA
  have hlt : (i.1 + 1) ^ 2 < (n + 1) ^ 2 := by
    have : i.1 + 1 < n + 1 := by omega
    nlinarith
  exact Nat.mul_pos (Nat.sub_pos_of_lt hlt) (coneQuot_pos n i)

private lemma coneB_pos (n : ℕ) (i : Fin n) : 0 < coneB n i := by
  unfold coneB
  exact Nat.mul_pos (by positivity) (coneQuot_pos n i)

private lemma coneA_sq_add_coneB_sq (n : ℕ) (i : Fin n) :
    (coneA n i : ℤ) ^ 2 + (coneB n i : ℤ) ^ 2 = (coneDenom n : ℤ) ^ 2 := by
  set q : ℕ := coneDenom n / ((n + 1) ^ 2 + (i.1 + 1) ^ 2) with hq_def
  have hmul : q * ((n + 1) ^ 2 + (i.1 + 1) ^ 2) = coneDenom n :=
    Nat.div_mul_cancel (coneFactor_dvd n i)
  have hle : (i.1 + 1) ^ 2 ≤ (n + 1) ^ 2 := by
    have : i.1 + 1 ≤ n + 1 := by omega
    nlinarith
  have ha : (coneA n i : ℤ) = (((n + 1 : ℤ) ^ 2 - (i.1 + 1 : ℤ) ^ 2) * (q : ℤ)) := by
    unfold coneA
    rw [← hq_def, Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    ring
  have hb : (coneB n i : ℤ) = (2 * (n + 1 : ℤ) * (i.1 + 1 : ℤ) * (q : ℤ)) := by
    unfold coneB
    rw [← hq_def, Nat.cast_mul]
    push_cast
    ring
  have hD : (coneDenom n : ℤ) = (q : ℤ) * ((n + 1 : ℤ) ^ 2 + (i.1 + 1 : ℤ) ^ 2) := by
    exact_mod_cast hmul.symm
  rw [ha, hb, hD]
  ring

private lemma cone_cross_ne_zero (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (coneA n i : ℤ) * (coneB n j : ℤ) - (coneB n i : ℤ) * (coneA n j : ℤ) ≠ 0 := by
  set qi : ℕ := coneDenom n / ((n + 1) ^ 2 + (i.1 + 1) ^ 2) with hqi_def
  set qj : ℕ := coneDenom n / ((n + 1) ^ 2 + (j.1 + 1) ^ 2) with hqj_def
  have hqi : (0 : ℤ) < (qi : ℤ) := by exact_mod_cast coneQuot_pos n i
  have hqj : (0 : ℤ) < (qj : ℤ) := by exact_mod_cast coneQuot_pos n j
  have hlei : (i.1 + 1) ^ 2 ≤ (n + 1) ^ 2 := by
    have : i.1 + 1 ≤ n + 1 := by omega
    nlinarith
  have hlej : (j.1 + 1) ^ 2 ≤ (n + 1) ^ 2 := by
    have : j.1 + 1 ≤ n + 1 := by omega
    nlinarith
  have hai : (coneA n i : ℤ) = ((n + 1 : ℤ) ^ 2 - (i.1 + 1 : ℤ) ^ 2) * (qi : ℤ) := by
    unfold coneA; rw [← hqi_def, Nat.cast_mul, Nat.cast_sub hlei]; push_cast; ring
  have hbi : (coneB n i : ℤ) = (2 * (n + 1 : ℤ) * (i.1 + 1 : ℤ)) * (qi : ℤ) := by
    unfold coneB; rw [← hqi_def, Nat.cast_mul]; push_cast; ring
  have haj : (coneA n j : ℤ) = ((n + 1 : ℤ) ^ 2 - (j.1 + 1 : ℤ) ^ 2) * (qj : ℤ) := by
    unfold coneA; rw [← hqj_def, Nat.cast_mul, Nat.cast_sub hlej]; push_cast; ring
  have hbj : (coneB n j : ℤ) = (2 * (n + 1 : ℤ) * (j.1 + 1 : ℤ)) * (qj : ℤ) := by
    unfold coneB; rw [← hqj_def, Nat.cast_mul]; push_cast; ring
  rw [hai, hbi, haj, hbj]
  have hfac :
      (((n + 1 : ℤ) ^ 2 - (i.1 + 1 : ℤ) ^ 2) * (qi : ℤ)) *
        ((2 * (n + 1 : ℤ) * (j.1 + 1 : ℤ)) * (qj : ℤ)) -
      ((2 * (n + 1 : ℤ) * (i.1 + 1 : ℤ)) * (qi : ℤ)) *
        (((n + 1 : ℤ) ^ 2 - (j.1 + 1 : ℤ) ^ 2) * (qj : ℤ)) =
      2 * (n + 1 : ℤ) * ((qi : ℤ) * (qj : ℤ)) * ((j.1 : ℤ) - (i.1 : ℤ)) *
        ((n + 1 : ℤ) ^ 2 + (i.1 + 1 : ℤ) * (j.1 + 1 : ℤ)) := by ring
  rw [hfac]
  have hne : (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := by
    intro h0; exact hij (Fin.ext (by omega))
  have hpos1 : (0 : ℤ) < 2 * (n + 1 : ℤ) := by positivity
  have hpos2 : (0 : ℤ) < (qi : ℤ) * (qj : ℤ) := mul_pos hqi hqj
  have hpos3 : (0 : ℤ) < (n + 1 : ℤ) ^ 2 + (i.1 + 1 : ℤ) * (j.1 + 1 : ℤ) := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpos1.ne' hpos2.ne') hne) hpos3.ne'

private lemma cone_dot_le_sub_one (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (coneA n i : ℤ) * (coneA n j : ℤ) + (coneB n i : ℤ) * (coneB n j : ℤ) ≤
      (coneDenom n : ℤ) ^ 2 - 1 := by
  have hlag :
      ((coneA n i : ℤ) * (coneA n j : ℤ) + (coneB n i : ℤ) * (coneB n j : ℤ)) ^ 2 +
      ((coneA n i : ℤ) * (coneB n j : ℤ) - (coneB n i : ℤ) * (coneA n j : ℤ)) ^ 2 =
      ((coneA n i : ℤ) ^ 2 + (coneB n i : ℤ) ^ 2) *
        ((coneA n j : ℤ) ^ 2 + (coneB n j : ℤ) ^ 2) := by ring
  rw [coneA_sq_add_coneB_sq n i, coneA_sq_add_coneB_sq n j] at hlag
  have hcr : (coneA n i : ℤ) * (coneB n j : ℤ) - (coneB n i : ℤ) * (coneA n j : ℤ) ≠ 0 :=
    cone_cross_ne_zero n hij
  have hcr_sq : 1 ≤ ((coneA n i : ℤ) * (coneB n j : ℤ) - (coneB n i : ℤ) * (coneA n j : ℤ)) ^ 2 :=
    sq_pos_of_ne_zero hcr
  have hD_pos : (0 : ℤ) < (coneDenom n : ℤ) := by exact_mod_cast coneDenom_pos n
  have hlt : (coneA n i : ℤ) * (coneA n j : ℤ) + (coneB n i : ℤ) * (coneB n j : ℤ) <
      (coneDenom n : ℤ) ^ 2 := by nlinarith
  omega

public theorem coneVal_pos (n : ℕ) : IsPosValuation (coneVal n) Finset.univ := by
  rw [isPosValuation_iff]
  intro i _ t
  fin_cases t
  · dsimp [coneVal]
    exact_mod_cast coneA_pos n i
  · dsimp [coneVal]
    exact_mod_cast coneB_pos n i
  · dsimp [coneVal]
    exact_mod_cast coneDenom_pos n

public theorem coneVal_int (n : ℕ) (i : Fin n) (t : Fin 3) :
    ∃ z : ℤ, (coneVal n i).ofLp t = (z : ℝ) := by
  fin_cases t
  · exact ⟨coneA n i, by simp [coneVal]⟩
  · exact ⟨coneB n i, by simp [coneVal]⟩
  · exact ⟨coneDenom n, by simp [coneVal]⟩

public theorem coneVal_pairwise_noncollinear (n : ℕ) {i j : Fin n} (hij : i ≠ j) (c : ℝ) :
    coneVal n i ≠ c • coneVal n j := by
  intro h
  have h0 : (coneA n i : ℝ) = c * (coneA n j : ℝ) := by
    have := congrArg (fun v : Vec3 ↦ v.ofLp 0) h; simpa [coneVal] using this
  have h1 : (coneB n i : ℝ) = c * (coneB n j : ℝ) := by
    have := congrArg (fun v : Vec3 ↦ v.ofLp 1) h; simpa [coneVal] using this
  have hcr : ((coneA n i : ℤ) * (coneB n j : ℤ) - (coneB n i : ℤ) * (coneA n j : ℤ) : ℝ) = 0 := by
    push_cast; rw [h0, h1]; ring
  have hcr_int : (coneA n i : ℤ) * (coneB n j : ℤ) - (coneB n i : ℤ) * (coneA n j : ℤ) = 0 := by
    exact_mod_cast hcr
  exact cone_cross_ne_zero n hij hcr_int

public theorem coneAlloc_feasible (n : ℕ) : IsFeasible Finset.univ (coneItems n) (coneAlloc n) := by
  rw [isFeasible_iff]
  exact fun _ ↦ rfl

private lemma cone_utility_self (n : ℕ) (i : Fin n) :
    utility (coneVal n) i (coneAlloc n i) =
      2 * (coneM n : ℝ) * (coneDenom n : ℝ) ^ 2 := by
  rw [utility_eq_sum, Fin.sum_univ_three]
  simp only [coneVal, coneAlloc, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.cast_mul]
  have hsq : (coneA n i : ℝ) ^ 2 + (coneB n i : ℝ) ^ 2 = (coneDenom n : ℝ) ^ 2 := by
    exact_mod_cast coneA_sq_add_coneB_sq n i
  nlinarith

private lemma cone_utility_other_le (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    utility (coneVal n) i (coneAlloc n j) ≤
      2 * (coneM n : ℝ) * (coneDenom n : ℝ) ^ 2 - (coneM n : ℝ) := by
  rw [utility_eq_sum, Fin.sum_univ_three]
  simp only [coneVal, coneAlloc, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.cast_mul]
  have hdot : (coneA n i : ℝ) * (coneA n j : ℝ) + (coneB n i : ℝ) * (coneB n j : ℝ) ≤
      (coneDenom n : ℝ) ^ 2 - 1 := by
    exact_mod_cast cone_dot_le_sub_one n hij
  have hM : (0 : ℝ) ≤ (coneM n : ℝ) := Nat.cast_nonneg _
  nlinarith

public theorem coneAlloc_strictlyEnvyFree (n : ℕ) :
    IsStrictlyEnvyFree (coneVal n) Finset.univ (coneAlloc n) := by
  rw [isStrictlyEnvyFree_iff]
  intro i _ j _ hij
  have hself := cone_utility_self n i
  have hoth := cone_utility_other_le n hij
  have hM_pos : (0 : ℝ) < (coneM n : ℝ) := by
    unfold coneM; exact_mod_cast Nat.mul_pos (by norm_num) (coneDenom_pos n)
  linarith

/-- For every `n` and every non-trivial split `L ∪ R = univ`, `L ∩ R = S` with `|L| < n` and
`|R| < n`, the Pythagorean cone instance admits feasible allocations `X_L` (strictly EF on `L`)
and `X_R` (EF on `R`) agreeing with `coneAlloc n` on `S`, whose merge `mergeAlloc L X_L X_R` is
NOT envy-free (`main.tex:439-440`). -/
public theorem not_merge_for_any_nontrivial_split {n : ℕ}
    (S L R : Finset (Fin n)) (hunion : L ∪ R = Finset.univ) (hinter : L ∩ R = S)
    (hLlt : L.card < n) (hRlt : R.card < n) :
    ∃ X_L X_R : Fin n → Bundle,
      AgreesOn S (coneAlloc n) X_L ∧
      AgreesOn S (coneAlloc n) X_R ∧
      IsFeasibleLe L (coneItems n) X_L ∧
      IsFeasibleLe R (coneItems n) X_R ∧
      IsStrictlyEnvyFree (coneVal n) L X_L ∧
      IsEnvyFree (coneVal n) R X_R ∧
      ¬ IsEnvyFree (coneVal n) Finset.univ (mergeAlloc L X_L X_R) := by
  have hnotL : ∃ j₀ : Fin n, j₀ ∉ L := by
    by_contra hall; push Not at hall
    have : L = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hLlt; omega
  have hnotR : ∃ i₀ : Fin n, i₀ ∉ R := by
    by_contra hall; push Not at hall
    have : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hRlt; omega
  obtain ⟨j₀, hj₀L⟩ := hnotL
  obtain ⟨i₀, hi₀R⟩ := hnotR
  have hi₀L : i₀ ∈ L := by
    have : i₀ ∈ L ∪ R := by rw [hunion]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp this).resolve_right hi₀R
  have hj₀R : j₀ ∈ R := by
    have : j₀ ∈ L ∪ R := by rw [hunion]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp this).resolve_left hj₀L
  have hi₀S : i₀ ∉ S := fun h ↦ hi₀R (Finset.mem_inter.mp (hinter.symm ▸ h)).2
  have hj₀S : j₀ ∉ S := fun h ↦ hj₀L (Finset.mem_inter.mp (hinter.symm ▸ h)).1
  have hD_pos : 0 < coneDenom n := coneDenom_pos n
  have hMD_pos : 1 ≤ coneM n * coneDenom n := by
    unfold coneM; nlinarith
  let bL : Bundle := ![coneM n * coneA n i₀, coneM n * coneB n i₀, coneM n * coneDenom n - 1]
  let bR : Bundle := ![0, 0, 2 * coneM n * coneDenom n]
  let X_L : Fin n → Bundle := Function.update (coneAlloc n) i₀ bL
  let X_R : Fin n → Bundle := Function.update (coneAlloc n) j₀ bR
  refine ⟨X_L, X_R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `AgreesOn S (coneAlloc n) X_L`
    rw [agreesOn_iff]
    intro i hi
    have hne : i ≠ i₀ := fun h ↦ hi₀S (h ▸ hi)
    simp [X_L, Function.update_of_ne hne]
  · -- `AgreesOn S (coneAlloc n) X_R`
    rw [agreesOn_iff]
    intro i hi
    have hne : i ≠ j₀ := fun h ↦ hj₀S (h ▸ hi)
    simp [X_R, Function.update_of_ne hne]
  · -- `IsFeasibleLe L (coneItems n) X_L`
    rw [isFeasibleLe_iff]
    intro t
    calc ∑ i ∈ L, X_L i t
        ≤ ∑ i ∈ L, coneAlloc n i t := Finset.sum_le_sum fun i _ ↦ by
          by_cases h : i = i₀
          · subst h; simp only [X_L, Function.update_self, bL, coneAlloc]
            fin_cases t <;> dsimp <;> omega
          · simp [X_L, Function.update_of_ne h]
      _ ≤ ∑ i ∈ Finset.univ, coneAlloc n i t :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ L)
  · -- `IsFeasibleLe R (coneItems n) X_R`
    rw [isFeasibleLe_iff]
    intro t
    fin_cases t
    · calc ∑ i ∈ R, X_R i 0
          ≤ ∑ i ∈ R, coneAlloc n i 0 := Finset.sum_le_sum fun i _ ↦ by
            by_cases h : i = j₀
            · subst h; simp [X_R, bR]
            · simp [X_R, Function.update_of_ne h]
        _ ≤ ∑ i ∈ Finset.univ, coneAlloc n i 0 :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ R)
    · calc ∑ i ∈ R, X_R i 1
          ≤ ∑ i ∈ R, coneAlloc n i 1 := Finset.sum_le_sum fun i _ ↦ by
            by_cases h : i = j₀
            · subst h; simp [X_R, bR]
            · simp [X_R, Function.update_of_ne h]
        _ ≤ ∑ i ∈ Finset.univ, coneAlloc n i 1 :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ R)
    · have hsumR : ∑ i ∈ R, X_R i 2 = (R.card + 1) * (coneM n * coneDenom n) := by
        rw [← Finset.add_sum_erase _ _ hj₀R]
        have h1 : X_R j₀ 2 = 2 * (coneM n * coneDenom n) := by
          simp [X_R, bR]; ring
        have h2 : ∑ i ∈ R.erase j₀, X_R i 2 = (R.erase j₀).card * (coneM n * coneDenom n) := by
          have heq : ∀ i ∈ R.erase j₀, X_R i 2 = coneM n * coneDenom n := fun i hi ↦ by
            simp [X_R, Function.update_of_ne (Finset.ne_of_mem_erase hi), coneAlloc]
          rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
        rw [h1, h2, Finset.card_erase_of_mem hj₀R]
        have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨j₀, hj₀R⟩
        zify [hRpos]; ring
      have htot : coneItems n 2 = n * (coneM n * coneDenom n) := by
        simp [coneItems, coneAlloc]
      change ∑ i ∈ R, X_R i 2 ≤ coneItems n 2
      rw [hsumR, htot]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hRlt)
  · -- `IsStrictlyEnvyFree (coneVal n) L X_L`
    rw [isStrictlyEnvyFree_iff]
    intro i _ j _ hij
    have hu_bL : ∀ r : Fin n, utility (coneVal n) r bL =
        utility (coneVal n) r (coneAlloc n i₀) - (coneDenom n : ℝ) := by
      intro r
      rw [utility_eq_sum, utility_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [coneVal, bL, coneAlloc, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Nat.cast_sub hMD_pos, Nat.cast_one]
      ring
    have hD_rpos : (0 : ℝ) < (coneDenom n : ℝ) := by exact_mod_cast hD_pos
    have hM_eq : (coneM n : ℝ) = 2 * (coneDenom n : ℝ) := by unfold coneM; push_cast; ring
    by_cases hi : i = i₀
    · subst hi
      have hji : j ≠ i := hij.symm
      rw [show X_L i = bL by simp [X_L], show X_L j = coneAlloc n j by
        simp [X_L, Function.update_of_ne hji], hu_bL i, cone_utility_self n i]
      have hoth := cone_utility_other_le n hij
      linarith
    · rw [show X_L i = coneAlloc n i by simp [X_L, Function.update_of_ne hi]]
      by_cases hj : j = i₀
      · subst hj
        rw [show X_L j = bL by simp [X_L], hu_bL i]
        have hlt := (isStrictlyEnvyFree_iff.mp (coneAlloc_strictlyEnvyFree n)) i
          (Finset.mem_univ i) j (Finset.mem_univ j) hij
        linarith
      · rw [show X_L j = coneAlloc n j by simp [X_L, Function.update_of_ne hj]]
        exact (isStrictlyEnvyFree_iff.mp (coneAlloc_strictlyEnvyFree n)) i
          (Finset.mem_univ i) j (Finset.mem_univ j) hij
  · -- `IsEnvyFree (coneVal n) R X_R`
    rw [isEnvyFree_iff]
    intro i _ j _
    have hu_bR : ∀ r : Fin n, utility (coneVal n) r bR =
        2 * (coneM n : ℝ) * (coneDenom n : ℝ) ^ 2 := by
      intro r
      rw [utility_eq_sum, Fin.sum_univ_three]
      simp only [coneVal, bR, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hself_i : utility (coneVal n) i (X_R i) =
        2 * (coneM n : ℝ) * (coneDenom n : ℝ) ^ 2 := by
      by_cases hi : i = j₀
      · subst hi; simp [X_R, hu_bR]
      · simp [X_R, Function.update_of_ne hi, cone_utility_self]
    rw [hself_i]
    by_cases hj : j = j₀
    · subst hj; simp [X_R, hu_bR]
    · simp only [X_R, Function.update_of_ne hj]
      by_cases hij : i = j
      · subst hij; rw [cone_utility_self]
      · have hM_nn : (0 : ℝ) ≤ (coneM n : ℝ) := Nat.cast_nonneg _
        linarith [cone_utility_other_le n hij]
  · -- `¬ IsEnvyFree (coneVal n) Finset.univ (mergeAlloc L X_L X_R)`
    intro hef
    have hle := (isEnvyFree_iff.mp hef) i₀ (Finset.mem_univ i₀) j₀ (Finset.mem_univ j₀)
    rw [mergeAlloc_of_mem_left hi₀L, mergeAlloc_of_notMem_left hj₀L] at hle
    have h1 : utility (coneVal n) i₀ (X_L i₀) =
        2 * (coneM n : ℝ) * (coneDenom n : ℝ) ^ 2 - (coneDenom n : ℝ) := by
      have hself := cone_utility_self n i₀
      rw [show X_L i₀ = bL by simp [X_L], utility_eq_sum, Fin.sum_univ_three]
      rw [utility_eq_sum, Fin.sum_univ_three] at hself
      simp only [coneVal, bL, coneAlloc, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Nat.cast_sub hMD_pos, Nat.cast_one] at hself ⊢
      linarith
    have h2 : utility (coneVal n) i₀ (X_R j₀) =
        2 * (coneM n : ℝ) * (coneDenom n : ℝ) ^ 2 := by
      rw [show X_R j₀ = bR by simp [X_R], utility_eq_sum, Fin.sum_univ_three]
      simp only [coneVal, bR, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [h1, h2] at hle
    have hD_rpos : (0 : ℝ) < (coneDenom n : ℝ) := by exact_mod_cast hD_pos
    linarith

/-- **Refutation of Theorem 1 (`thm:main`, `main.tex:424-443`)**: For any universal constants
`C₁ : ℝ` and `C₂ < 1`, and any size threshold `N₀ : ℕ`, there exists an `n`-agent fair division
instance (`n ≥ N₀`, `n ≥ 3`) with strictly positive, integer-valued, pairwise non-collinear
valuations and a feasible strictly envy-free allocation `X` for which NO separator split `(S, L, R)`
satisfying Properties 2–3 of Theorem 1 (`|S| ≤ C₁ √n`, `L ∪ R = univ`, `L ∩ R = S`,
`|L|, |R| ≤ C₂ n`) satisfies Property 4 (even restricting `X_L, X_R` to feasible allocations). -/
public theorem not_thm_main (C₁ C₂ : ℝ) (hC₂ : C₂ < 1) (N₀ : ℕ) :
    ∃ (n : ℕ) (v : Fin n → Vec3) (k : Bundle) (X : Fin n → Bundle),
      N₀ ≤ n ∧ 3 ≤ n ∧
      IsPosValuation v Finset.univ ∧
      (∀ i t, ∃ z : ℤ, (v i).ofLp t = (z : ℝ)) ∧
      (∀ i j : Fin n, i ≠ j → ∀ c : ℝ, v i ≠ c • v j) ∧
      IsFeasible Finset.univ k X ∧
      IsStrictlyEnvyFree v Finset.univ X ∧
      ∀ (S L R : Finset (Fin n)),
        L ∪ R = Finset.univ →
        L ∩ R = S →
        (S.card : ℝ) ≤ C₁ * Real.sqrt (n : ℝ) →
        (L.card : ℝ) ≤ C₂ * (n : ℝ) →
        (R.card : ℝ) ≤ C₂ * (n : ℝ) →
        ∃ X_L X_R : Fin n → Bundle,
          AgreesOn S X X_L ∧
          AgreesOn S X X_R ∧
          IsFeasibleLe L k X_L ∧
          IsFeasibleLe R k X_R ∧
          IsEnvyFree v L X_L ∧
          IsEnvyFree v R X_R ∧
          ¬ IsEnvyFree v Finset.univ (mergeAlloc L X_L X_R) := by
  let n : ℕ := max N₀ 3
  have hn3 : 3 ≤ n := le_max_right N₀ 3
  have hnN : N₀ ≤ n := le_max_left N₀ 3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨n, coneVal n, coneItems n, coneAlloc n, hnN, hn3, coneVal_pos n, coneVal_int n,
    fun _ _ hij c ↦ coneVal_pairwise_noncollinear n hij c, coneAlloc_feasible n,
    coneAlloc_strictlyEnvyFree n, ?_⟩
  intro S L R hunion hinter _ hL hR
  have hLlt : L.card < n := by
    have : (L.card : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hRlt : R.card < n := by
    have : (R.card : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨X_L, X_R, h1, h2, h3, h4, h5, h6, h7⟩ :=
    not_merge_for_any_nontrivial_split S L R hunion hinter hLlt hRlt
  exact ⟨X_L, X_R, h1, h2, h3, h4, h5.isEnvyFree, h6, h7⟩

/-! ### Part 2: Direct 5-Agent Cube Refutation of Section 6 Merging (`main.tex:1047-1073`) -/

private lemma box10_vertex {c : Fin 3 → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 10) :
    IsVertex (boundingBox ![10, 10, 10]) (!₂[c 0, c 1, c 2]) := by
  have hmem : !₂[c 0, c 1, c 2] ∈ boundingBox ![10, 10, 10] := by
    rw [mem_boundingBox_iff]
    intro i; rcases hc i with h | h <;> fin_cases i <;> (dsimp at h; simp [h])
  rw [isVertex_iff]
  refine ⟨hmem, fun x hx y hy hopen ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  rw [mem_boundingBox_iff] at hx hy
  ext i
  have hci : a * x i + b * y i = c i := by
    have := congrArg (fun v : Vec3 ↦ v i) hcomb
    fin_cases i <;> simpa using this
  have hxi := hx i; have hyi := hy i
  rcases hc i with h | h <;> fin_cases i <;>
    (dsimp at h hci hxi hyi ⊢; rw [h] at hci ⊢; nlinarith)

private lemma box10_edge {u v w : Vec3} {M : ℝ} (huv : u ≠ v)
    (hu : IsVertex (boundingBox ![10, 10, 10]) u) (hv : IsVertex (boundingBox ![10, 10, 10]) v)
    (hmax : ∀ x ∈ boundingBox ![10, 10, 10], ⟪w, x⟫ ≤ M)
    (heq_iff : ∀ x ∈ boundingBox ![10, 10, 10], ⟪w, x⟫ = M ↔ x ∈ segment ℝ u v) :
    IsEdge (boundingBox ![10, 10, 10]) u v := by
  rw [isEdge_iff]
  refine ⟨huv, hu, hv, ?_⟩
  have hsf : segment ℝ u v = supportFace (boundingBox ![10, 10, 10]) w := by
    ext x; simp only [mem_supportFace_iff]
    constructor
    · intro hx
      have hxP : x ∈ boundingBox ![10, 10, 10] :=
        (boundingBox_isPolytope ![10, 10, 10]).convex.segment_subset hu.mem hv.mem hx
      exact ⟨hxP, fun y hy ↦ (hmax y hy).trans_eq ((heq_iff x hxP).mpr hx).symm⟩
    · rintro ⟨hxP, hge⟩
      have huM := (heq_iff u hu.mem).mpr (left_mem_segment ℝ u v)
      exact (heq_iff x hxP).mp (le_antisymm (hmax x hxP) (huM ▸ hge u hu.mem))
  rw [hsf]
  exact supportFace_isPolytopeFace (boundingBox_isPolytope ![10, 10, 10]) w

private lemma box10_facet {w : Vec3} {M : ℝ} (hw : w ∈ unitSphere 3)
    (hmax : ∀ x ∈ boundingBox ![10, 10, 10], ⟪w, x⟫ ≤ M)
    {p q r : Vec3} (hp : p ∈ boundingBox ![10, 10, 10]) (hq : q ∈ boundingBox ![10, 10, 10])
    (hr : r ∈ boundingBox ![10, 10, 10]) (hpM : ⟪w, p⟫ = M) (hqM : ⟪w, q⟫ = M) (hrM : ⟪w, r⟫ = M)
    (hli : LinearIndependent ℝ ![q - p, r - p]) :
    IsFacet (boundingBox ![10, 10, 10]) (supportFace (boundingBox ![10, 10, 10]) w) := by
  have hP := boundingBox_isPolytope ![10, 10, 10]
  have hp_sf : p ∈ supportFace (boundingBox ![10, 10, 10]) w :=
    mem_supportFace_iff.mpr ⟨hp, fun y hy ↦ (hmax y hy).trans_eq hpM.symm⟩
  have hq_sf : q ∈ supportFace (boundingBox ![10, 10, 10]) w :=
    mem_supportFace_iff.mpr ⟨hq, fun y hy ↦ (hmax y hy).trans_eq hqM.symm⟩
  have hr_sf : r ∈ supportFace (boundingBox ![10, 10, 10]) w :=
    mem_supportFace_iff.mpr ⟨hr, fun y hy ↦ (hmax y hy).trans_eq hrM.symm⟩
  have hle2 : Module.finrank ℝ (vectorSpan ℝ (supportFace (boundingBox ![10, 10, 10]) w)) ≤ 2 := by
    have hsub : vectorSpan ℝ (supportFace (boundingBox ![10, 10, 10]) w) ≤
        (Submodule.span ℝ {w})ᗮ := by
      rw [vectorSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hxy : ⟪w, x⟫ = ⟪w, y⟫ :=
        le_antisymm ((mem_supportFace_iff.mp hy).2 x (mem_supportFace_iff.mp hx).1)
          ((mem_supportFace_iff.mp hx).2 y (mem_supportFace_iff.mp hy).1)
      dsimp only
      rw [vsub_eq_sub, real_inner_smul_left, inner_sub_right, hxy, sub_self, mul_zero]
    have h1 := Submodule.finrank_mono hsub
    have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {w})
    have hw0 : w ≠ 0 := fun h ↦ by rw [mem_unitSphere_iff, h, norm_zero] at hw; norm_num at hw
    have h3 : Module.finrank ℝ (Submodule.span ℝ {w}) = 1 := finrank_span_singleton hw0
    have h4 : Module.finrank ℝ Vec3 = 3 := finrank_vec3
    omega
  have hge2 : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (supportFace (boundingBox ![10, 10, 10]) w)) := by
    have hsub : Submodule.span ℝ (Set.range ![q - p, r - p]) ≤
        vectorSpan ℝ (supportFace (boundingBox ![10, 10, 10]) w) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hq_sf hp_sf
      · simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hr_sf hp_sf
    have h1 := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli] at h1
    simpa using h1
  exact isFacet_iff.mpr ⟨supportFace_isPolytopeFace hP w, ⟨p, hp_sf⟩, by omega⟩

private noncomputable def box10TopVerts : Fin 4 → Vec3 :=
  ![!₂[0, 0, 10], !₂[10, 0, 10], !₂[10, 10, 10], !₂[0, 10, 10]]

private lemma box10TopVerts_isVertex (i : Fin 4) :
    IsVertex (boundingBox ![10, 10, 10]) (box10TopVerts i) := by
  fin_cases i
  · exact box10_vertex (c := ![0, 0, 10]) (fun j ↦ by fin_cases j <;> simp)
  · exact box10_vertex (c := ![10, 0, 10]) (fun j ↦ by fin_cases j <;> simp)
  · exact box10_vertex (c := ![10, 10, 10]) (fun j ↦ by fin_cases j <;> simp)
  · exact box10_vertex (c := ![0, 10, 10]) (fun j ↦ by fin_cases j <;> simp)

private lemma box10_interior_nonempty : (interior (boundingBox ![10, 10, 10])).Nonempty := by
  refine ⟨!₂[(5 : ℝ), 5, 5], mem_interior.mpr ⟨Metric.ball !₂[5, 5, 5] 1,
    ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx; rw [mem_boundingBox_iff]
  intro i
  have hle : |x i - (!₂[(5 : ℝ), 5, 5] : Vec3) i| ≤ ‖x - !₂[(5 : ℝ), 5, 5]‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - !₂[(5 : ℝ), 5, 5]) i
  have hlt := hle.trans_lt hx
  fin_cases i <;>
    (dsimp at hlt ⊢; constructor <;> linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2])

private lemma box10TopVerts_steps (i : Fin 4) :
    IsEdge (boundingBox ![10, 10, 10]) (box10TopVerts i) (box10TopVerts (nextIdx 4 i)) := by
  fin_cases i
  · change IsEdge (boundingBox ![10, 10, 10]) (box10TopVerts 0) (box10TopVerts 1)
    refine box10_edge (w := !₂[0, -1, 1]) (M := 10)
      (fun h ↦ by
        have := congrArg (fun u : Vec3 ↦ u 0) h; dsimp [box10TopVerts] at this; norm_num at this)
      (box10TopVerts_isVertex 0) (box10TopVerts_isVertex 1) ?_ ?_
    · intro x hx; rw [mem_boundingBox_iff] at hx
      have h1 := hx 1; have h2 := hx 2; rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp at h1 h2 ⊢
      simp only [conj_trivial] at h1 h2 ⊢; linarith
    · intro x hx; rw [mem_boundingBox_iff] at hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp at h0 h1 h2 ⊢
      simp only [conj_trivial] at h0 h1 h2 ⊢
      constructor
      · intro heq; refine ⟨1 - x 0 / 10, x 0 / 10, by linarith, by linarith, by ring, ?_⟩
        ext j; fin_cases j <;> (dsimp [box10TopVerts]; linarith)
      · rintro ⟨a, b, _, _, hab, hcomb⟩
        have c1 := congrArg (fun u : Vec3 ↦ u 1) hcomb
        have c2 := congrArg (fun u : Vec3 ↦ u 2) hcomb
        dsimp [box10TopVerts] at c1 c2; linarith
  · change IsEdge (boundingBox ![10, 10, 10]) (box10TopVerts 1) (box10TopVerts 2)
    refine box10_edge (w := !₂[1, 0, 1]) (M := 20)
      (fun h ↦ by
        have := congrArg (fun u : Vec3 ↦ u 1) h; dsimp [box10TopVerts] at this; norm_num at this)
      (box10TopVerts_isVertex 1) (box10TopVerts_isVertex 2) ?_ ?_
    · intro x hx; rw [mem_boundingBox_iff] at hx
      have h0 := hx 0; have h2 := hx 2; rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp at h0 h2 ⊢
      simp only [conj_trivial] at h0 h2 ⊢; linarith
    · intro x hx; rw [mem_boundingBox_iff] at hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp at h0 h1 h2 ⊢
      simp only [conj_trivial] at h0 h1 h2 ⊢
      constructor
      · intro heq; refine ⟨1 - x 1 / 10, x 1 / 10, by linarith, by linarith, by ring, ?_⟩
        ext j; fin_cases j <;> (dsimp [box10TopVerts]; linarith)
      · rintro ⟨a, b, _, _, hab, hcomb⟩
        have c0 := congrArg (fun u : Vec3 ↦ u 0) hcomb
        have c2 := congrArg (fun u : Vec3 ↦ u 2) hcomb
        dsimp [box10TopVerts] at c0 c2; linarith
  · change IsEdge (boundingBox ![10, 10, 10]) (box10TopVerts 2) (box10TopVerts 3)
    refine box10_edge (w := !₂[0, 1, 1]) (M := 20)
      (fun h ↦ by
        have := congrArg (fun u : Vec3 ↦ u 0) h; dsimp [box10TopVerts] at this; norm_num at this)
      (box10TopVerts_isVertex 2) (box10TopVerts_isVertex 3) ?_ ?_
    · intro x hx; rw [mem_boundingBox_iff] at hx
      have h1 := hx 1; have h2 := hx 2; rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp at h1 h2 ⊢
      simp only [conj_trivial] at h1 h2 ⊢; linarith
    · intro x hx; rw [mem_boundingBox_iff] at hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp at h0 h1 h2 ⊢
      simp only [conj_trivial] at h0 h1 h2 ⊢
      constructor
      · intro heq; refine ⟨x 0 / 10, 1 - x 0 / 10, by linarith, by linarith, by ring, ?_⟩
        ext j; fin_cases j <;> (dsimp [box10TopVerts]; linarith)
      · rintro ⟨a, b, _, _, hab, hcomb⟩
        have c1 := congrArg (fun u : Vec3 ↦ u 1) hcomb
        have c2 := congrArg (fun u : Vec3 ↦ u 2) hcomb
        dsimp [box10TopVerts] at c1 c2; linarith
  · change IsEdge (boundingBox ![10, 10, 10]) (box10TopVerts 3) (box10TopVerts 0)
    refine box10_edge (w := !₂[-1, 0, 1]) (M := 10)
      (fun h ↦ by
        have := congrArg (fun u : Vec3 ↦ u 1) h; dsimp [box10TopVerts] at this; norm_num at this)
      (box10TopVerts_isVertex 3) (box10TopVerts_isVertex 0) ?_ ?_
    · intro x hx; rw [mem_boundingBox_iff] at hx
      have h0 := hx 0; have h2 := hx 2; rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp at h0 h2 ⊢
      simp only [conj_trivial] at h0 h2 ⊢; linarith
    · intro x hx; rw [mem_boundingBox_iff] at hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp at h0 h1 h2 ⊢
      simp only [conj_trivial] at h0 h1 h2 ⊢
      constructor
      · intro heq; refine ⟨x 1 / 10, 1 - x 1 / 10, by linarith, by linarith, by ring, ?_⟩
        ext j; fin_cases j <;> (dsimp [box10TopVerts]; linarith)
      · rintro ⟨a, b, _, _, hab, hcomb⟩
        have c0 := congrArg (fun u : Vec3 ↦ u 0) hcomb
        have c2 := congrArg (fun u : Vec3 ↦ u 2) hcomb
        dsimp [box10TopVerts] at c0 c2; linarith

private noncomputable abbrev box10TopCycle : SeparatorCycle (boundingBox ![10, 10, 10]) where
  isPolytope := boundingBox_isPolytope ![10, 10, 10]
  interior_nonempty := box10_interior_nonempty
  len := 4
  three_le_len := by omega
  verts := box10TopVerts
  isVertex := box10TopVerts_isVertex
  verts_injective := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrArg (fun u : Vec3 ↦ u 0) hij
      have h1 := congrArg (fun u : Vec3 ↦ u 1) hij
      dsimp [box10TopVerts] at h0 h1
      linarith
  step_edge_or_diag := fun i ↦ Or.inl (box10TopVerts_steps i)
  at_most_one_diag_per_facet := fun i _ _ hdi _ ↦
    absurd (box10TopVerts_steps i) (isFaceDiagonal_iff.mp hdi).2.2.2.2.2.2

private lemma box10TopCycle_gammaVertices :
    gammaVertex box10TopCycle 0 = normalizeVec !₂[0, -1, 1] ∧
    gammaVertex box10TopCycle 1 = normalizeVec !₂[1, 0, 1] ∧
    gammaVertex box10TopCycle 2 = normalizeVec !₂[0, 1, 1] ∧
    gammaVertex box10TopCycle 3 = normalizeVec !₂[-1, 0, 1] := by
  have hP := box10TopCycle.isPolytope
  have hInt := box10TopCycle.interior_nonempty
  have hunit_e : ∀ w : Vec3, w = !₂[0, 0, 1] ∨ w = !₂[0, -1, 0] ∨ w = !₂[1, 0, 0] ∨
      w = !₂[0, 1, 0] ∨ w = !₂[-1, 0, 0] → w ∈ unitSphere 3 := by
    rintro w (rfl | rfl | rfl | rfl | rfl) <;>
      simp [mem_unitSphere_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hFtop : IsFacet (boundingBox ![10, 10, 10])
      (supportFace (boundingBox ![10, 10, 10]) !₂[0, 0, 1]) := by
    refine box10_facet (hunit_e _ (Or.inl rfl)) (M := 10) ?_ (box10TopVerts_isVertex 0).mem
      (box10TopVerts_isVertex 1).mem (box10TopVerts_isVertex 3).mem ?_ ?_ ?_ ?_
    · intro x hx; rw [PiLp.inner_apply, Fin.sum_univ_three]
      have h2 := (mem_boundingBox_iff.mp hx 2).2
      dsimp at h2 ⊢; simp only [conj_trivial] at h2 ⊢; linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [Fintype.linearIndependent_iff]; intro f hf i
      have h0 := congrArg (fun u : Vec3 ↦ u 0) hf
      have h1 := congrArg (fun u : Vec3 ↦ u 1) hf
      simp [Fin.sum_univ_two, box10TopVerts] at h0 h1
      fin_cases i <;> (dsimp; linarith)
  have hFy0 : IsFacet (boundingBox ![10, 10, 10])
      (supportFace (boundingBox ![10, 10, 10]) !₂[0, -1, 0]) := by
    refine box10_facet (hunit_e _ (Or.inr (Or.inl rfl))) (M := 0) ?_ (box10TopVerts_isVertex 0).mem
      (box10TopVerts_isVertex 1).mem
      (box10_vertex (c := ![0, 0, 0]) (fun j ↦ by fin_cases j <;> simp)).mem ?_ ?_ ?_ ?_
    · intro x hx; rw [PiLp.inner_apply, Fin.sum_univ_three]
      have h1 := (mem_boundingBox_iff.mp hx 1).1
      dsimp at h1 ⊢; simp only [conj_trivial] at h1 ⊢; linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
    · rw [Fintype.linearIndependent_iff]; intro f hf i
      have h0 := congrArg (fun u : Vec3 ↦ u 0) hf
      have h2 := congrArg (fun u : Vec3 ↦ u 2) hf
      simp [Fin.sum_univ_two, box10TopVerts] at h0 h2
      fin_cases i <;> (dsimp; linarith)
  have hFx10 : IsFacet (boundingBox ![10, 10, 10])
      (supportFace (boundingBox ![10, 10, 10]) !₂[1, 0, 0]) := by
    refine box10_facet (hunit_e _ (Or.inr (Or.inr (Or.inl rfl)))) (M := 10) ?_
      (box10TopVerts_isVertex 1).mem (box10TopVerts_isVertex 2).mem
      (box10_vertex (c := ![10, 0, 0]) (fun j ↦ by fin_cases j <;> simp)).mem ?_ ?_ ?_ ?_
    · intro x hx; rw [PiLp.inner_apply, Fin.sum_univ_three]
      have h0 := (mem_boundingBox_iff.mp hx 0).2
      dsimp at h0 ⊢; simp only [conj_trivial] at h0 ⊢; linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
    · rw [Fintype.linearIndependent_iff]; intro f hf i
      have h1 := congrArg (fun u : Vec3 ↦ u 1) hf
      have h2 := congrArg (fun u : Vec3 ↦ u 2) hf
      simp [Fin.sum_univ_two, box10TopVerts] at h1 h2
      fin_cases i <;> (dsimp; linarith)
  have hFy10 : IsFacet (boundingBox ![10, 10, 10])
      (supportFace (boundingBox ![10, 10, 10]) !₂[0, 1, 0]) := by
    refine box10_facet (hunit_e _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (M := 10) ?_
      (box10TopVerts_isVertex 2).mem (box10TopVerts_isVertex 3).mem
      (box10_vertex (c := ![10, 10, 0]) (fun j ↦ by fin_cases j <;> simp)).mem ?_ ?_ ?_ ?_
    · intro x hx; rw [PiLp.inner_apply, Fin.sum_univ_three]
      have h1 := (mem_boundingBox_iff.mp hx 1).2
      dsimp at h1 ⊢; simp only [conj_trivial] at h1 ⊢; linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
    · rw [Fintype.linearIndependent_iff]; intro f hf i
      have h0 := congrArg (fun u : Vec3 ↦ u 0) hf
      have h2 := congrArg (fun u : Vec3 ↦ u 2) hf
      simp [Fin.sum_univ_two, box10TopVerts] at h0 h2
      fin_cases i <;> (dsimp; linarith)
  have hFx0 : IsFacet (boundingBox ![10, 10, 10])
      (supportFace (boundingBox ![10, 10, 10]) !₂[-1, 0, 0]) := by
    refine box10_facet (hunit_e _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (M := 0) ?_
      (box10TopVerts_isVertex 3).mem (box10TopVerts_isVertex 0).mem
      (box10_vertex (c := ![0, 0, 0]) (fun j ↦ by fin_cases j <;> simp)).mem ?_ ?_ ?_ ?_
    · intro x hx; rw [PiLp.inner_apply, Fin.sum_univ_three]
      have h0 := (mem_boundingBox_iff.mp hx 0).1
      dsimp at h0 ⊢; simp only [conj_trivial] at h0 ⊢; linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [box10TopVerts]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
    · rw [Fintype.linearIndependent_iff]; intro f hf i
      have h1 := congrArg (fun u : Vec3 ↦ u 1) hf
      have h2 := congrArg (fun u : Vec3 ↦ u 2) hf
      simp [Fin.sum_univ_two, box10TopVerts] at h1 h2
      fin_cases i <;> (dsimp; linarith)
  have hfn_top : facetNormal hP hInt hFtop = !₂[0, 0, 1] :=
    (eq_facetNormal_of_subset_supportFace hP hInt hFtop (hunit_e _ (Or.inl rfl)) le_rfl).symm
  have hfn_y0 : facetNormal hP hInt hFy0 = !₂[0, -1, 0] :=
    (eq_facetNormal_of_subset_supportFace hP hInt hFy0
      (hunit_e _ (Or.inr (Or.inl rfl))) le_rfl).symm
  have hfn_x10 : facetNormal hP hInt hFx10 = !₂[1, 0, 0] :=
    (eq_facetNormal_of_subset_supportFace hP hInt hFx10
      (hunit_e _ (Or.inr (Or.inr (Or.inl rfl)))) le_rfl).symm
  have hfn_y10 : facetNormal hP hInt hFy10 = !₂[0, 1, 0] :=
    (eq_facetNormal_of_subset_supportFace hP hInt hFy10
      (hunit_e _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) le_rfl).symm
  have hfn_x0 : facetNormal hP hInt hFx0 = !₂[-1, 0, 0] :=
    (eq_facetNormal_of_subset_supportFace hP hInt hFx0
      (hunit_e _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) le_rfl).symm
  have hn0 : nextIdx box10TopCycle.len 0 = 1 := by decide
  have hn1 : nextIdx box10TopCycle.len 1 = 2 := by decide
  have hn2 : nextIdx box10TopCycle.len 2 = 3 := by decide
  have hn3 : nextIdx box10TopCycle.len 3 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hne : supportFace (boundingBox ![10, 10, 10]) !₂[0, 0, 1] ≠
        supportFace (boundingBox ![10, 10, 10]) !₂[0, -1, 0] := fun h ↦ by
      have : facetNormal hP hInt hFtop = facetNormal hP hInt hFy0 := by
        refine eq_facetNormal_of_subset_supportFace hP hInt hFy0
          (facetNormal_mem_unitSphere hP hInt hFtop) ?_
        rw [supportFace_facetNormal, h]
      rw [hfn_top, hfn_y0] at this
      have := congrArg (fun u : Vec3 ↦ u 2) this; norm_num at this
    rw [gammaVertex_eq_slerpMidpoint_of_isEdge box10TopCycle 0 (box10TopVerts_steps 0)
      hFtop hFy0 hne
      (hFtop.isPolytopeFace.convex.segment_subset (mem_supportFace_iff.mpr
        ⟨(box10TopVerts_isVertex 0).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h2 := (mem_boundingBox_iff.mp hy 2).2
          simp [box10TopVerts] at h2 ⊢; linarith⟩)
        (mem_supportFace_iff.mpr ⟨(box10TopVerts_isVertex 1).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h2 := (mem_boundingBox_iff.mp hy 2).2
          rw [hn0]; simp [box10TopVerts] at h2 ⊢; linarith⟩))
      (hFy0.isPolytopeFace.convex.segment_subset (mem_supportFace_iff.mpr
        ⟨(box10TopVerts_isVertex 0).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h1 := (mem_boundingBox_iff.mp hy 1).1
          simp [box10TopVerts] at h1 ⊢; linarith⟩)
        (mem_supportFace_iff.mpr ⟨(box10TopVerts_isVertex 1).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h1 := (mem_boundingBox_iff.mp hy 1).1
          rw [hn0]; simp [box10TopVerts] at h1 ⊢; linarith⟩)),
      hfn_top, hfn_y0, slerpMidpoint_eq_normalize_add]
    congr 1; ext j; fin_cases j <;> simp
  · have hne : supportFace (boundingBox ![10, 10, 10]) !₂[0, 0, 1] ≠
        supportFace (boundingBox ![10, 10, 10]) !₂[1, 0, 0] := fun h ↦ by
      have : facetNormal hP hInt hFtop = facetNormal hP hInt hFx10 := by
        refine eq_facetNormal_of_subset_supportFace hP hInt hFx10
          (facetNormal_mem_unitSphere hP hInt hFtop) ?_
        rw [supportFace_facetNormal, h]
      rw [hfn_top, hfn_x10] at this
      have := congrArg (fun u : Vec3 ↦ u 2) this; norm_num at this
    rw [gammaVertex_eq_slerpMidpoint_of_isEdge box10TopCycle 1 (box10TopVerts_steps 1) hFtop hFx10
      hne (hFtop.isPolytopeFace.convex.segment_subset (mem_supportFace_iff.mpr
        ⟨(box10TopVerts_isVertex 1).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h2 := (mem_boundingBox_iff.mp hy 2).2
          simp [box10TopVerts] at h2 ⊢; linarith⟩)
        (mem_supportFace_iff.mpr ⟨(box10TopVerts_isVertex 2).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h2 := (mem_boundingBox_iff.mp hy 2).2
          rw [hn1]; simp [box10TopVerts] at h2 ⊢; linarith⟩))
      (hFx10.isPolytopeFace.convex.segment_subset (mem_supportFace_iff.mpr
        ⟨(box10TopVerts_isVertex 1).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h0 := (mem_boundingBox_iff.mp hy 0).2
          simp [box10TopVerts] at h0 ⊢; linarith⟩)
        (mem_supportFace_iff.mpr ⟨(box10TopVerts_isVertex 2).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h0 := (mem_boundingBox_iff.mp hy 0).2
          rw [hn1]; simp [box10TopVerts] at h0 ⊢; linarith⟩)),
      hfn_top, hfn_x10, slerpMidpoint_eq_normalize_add]
    congr 1; ext j; fin_cases j <;> simp
  · have hne : supportFace (boundingBox ![10, 10, 10]) !₂[0, 0, 1] ≠
        supportFace (boundingBox ![10, 10, 10]) !₂[0, 1, 0] := fun h ↦ by
      have : facetNormal hP hInt hFtop = facetNormal hP hInt hFy10 := by
        refine eq_facetNormal_of_subset_supportFace hP hInt hFy10
          (facetNormal_mem_unitSphere hP hInt hFtop) ?_
        rw [supportFace_facetNormal, h]
      rw [hfn_top, hfn_y10] at this
      have := congrArg (fun u : Vec3 ↦ u 2) this; norm_num at this
    rw [gammaVertex_eq_slerpMidpoint_of_isEdge box10TopCycle 2 (box10TopVerts_steps 2) hFtop hFy10
      hne (hFtop.isPolytopeFace.convex.segment_subset (mem_supportFace_iff.mpr
        ⟨(box10TopVerts_isVertex 2).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h2 := (mem_boundingBox_iff.mp hy 2).2
          simp [box10TopVerts] at h2 ⊢; linarith⟩)
        (mem_supportFace_iff.mpr ⟨(box10TopVerts_isVertex 3).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h2 := (mem_boundingBox_iff.mp hy 2).2
          rw [hn2]; simp [box10TopVerts] at h2 ⊢; linarith⟩))
      (hFy10.isPolytopeFace.convex.segment_subset (mem_supportFace_iff.mpr
        ⟨(box10TopVerts_isVertex 2).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h1 := (mem_boundingBox_iff.mp hy 1).2
          simp [box10TopVerts] at h1 ⊢; linarith⟩)
        (mem_supportFace_iff.mpr ⟨(box10TopVerts_isVertex 3).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h1 := (mem_boundingBox_iff.mp hy 1).2
          rw [hn2]; simp [box10TopVerts] at h1 ⊢; linarith⟩)),
      hfn_top, hfn_y10, slerpMidpoint_eq_normalize_add]
    congr 1; ext j; fin_cases j <;> simp
  · have hne : supportFace (boundingBox ![10, 10, 10]) !₂[0, 0, 1] ≠
        supportFace (boundingBox ![10, 10, 10]) !₂[-1, 0, 0] := fun h ↦ by
      have : facetNormal hP hInt hFtop = facetNormal hP hInt hFx0 := by
        refine eq_facetNormal_of_subset_supportFace hP hInt hFx0
          (facetNormal_mem_unitSphere hP hInt hFtop) ?_
        rw [supportFace_facetNormal, h]
      rw [hfn_top, hfn_x0] at this
      have := congrArg (fun u : Vec3 ↦ u 2) this; norm_num at this
    rw [gammaVertex_eq_slerpMidpoint_of_isEdge box10TopCycle 3 (box10TopVerts_steps 3)
      hFtop hFx0 hne
      (hFtop.isPolytopeFace.convex.segment_subset (mem_supportFace_iff.mpr
        ⟨(box10TopVerts_isVertex 3).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h2 := (mem_boundingBox_iff.mp hy 2).2
          simp [box10TopVerts] at h2 ⊢; linarith⟩)
        (mem_supportFace_iff.mpr ⟨(box10TopVerts_isVertex 0).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h2 := (mem_boundingBox_iff.mp hy 2).2
          rw [hn3]; simp [box10TopVerts] at h2 ⊢; linarith⟩))
      (hFx0.isPolytopeFace.convex.segment_subset (mem_supportFace_iff.mpr
        ⟨(box10TopVerts_isVertex 3).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h0 := (mem_boundingBox_iff.mp hy 0).1
          simp [box10TopVerts] at h0 ⊢; linarith⟩)
        (mem_supportFace_iff.mpr ⟨(box10TopVerts_isVertex 0).mem, fun y hy ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
          have h0 := (mem_boundingBox_iff.mp hy 0).1
          rw [hn3]; simp [box10TopVerts] at h0 ⊢; linarith⟩)),
      hfn_top, hfn_x0, slerpMidpoint_eq_normalize_add]
    congr 1; ext j; fin_cases j <;> simp

private lemma quad_comb_vec {t c s : ℝ} {u₁ u₂ w : Vec3} (hc : c ≠ 0) (hs : s ≠ 0)
    (h0 : (c - t) * u₁ 0 + t * u₂ 0 = w 0)
    (h1 : (c - t) * u₁ 1 + t * u₂ 1 = w 1)
    (h2 : (c - t) * u₁ 2 + t * u₂ 2 = w 2) :
    (1 - t / c) • (s⁻¹ • u₁) + (t / c) • (s⁻¹ • u₂) = (c * s)⁻¹ • w := by
  have hcs : c * s ≠ 0 := mul_ne_zero hc hs
  apply smul_right_injective Vec3 hcs
  dsimp only
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hcs, one_smul]
  have hL : c * s * ((1 - t / c) * s⁻¹) = c - t := by
    have hct : c * (1 - t / c) = c - t := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hc]
    calc c * s * ((1 - t / c) * s⁻¹) = c * (1 - t / c) * (s * s⁻¹) := by ring
      _ = (c - t) * 1 := by rw [hct, mul_inv_cancel₀ hs]
      _ = c - t := mul_one _
  have hR : c * s * (t / c * s⁻¹) = t := by
    calc c * s * (t / c * s⁻¹) = (c * (t / c)) * (s * s⁻¹) := by ring
      _ = t * 1 := by rw [mul_div_cancel₀ _ hc, mul_inv_cancel₀ hs]
      _ = t := mul_one _
  rw [hL, hR]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma abs_add_abs_slerp_diag {u₁ u₂ : Vec3} {t : ℝ}
    (h1 : ‖u₁‖ = Real.sqrt 2) (h2 : ‖u₂‖ = Real.sqrt 2)
    (hlin : |((1 - t) • u₁ + t • u₂) 0| + |((1 - t) • u₁ + t • u₂) 1| =
      ((1 - t) • u₁ + t • u₂) 2) :
    |slerpPoint (normalizeVec u₁) (normalizeVec u₂) t 0| +
      |slerpPoint (normalizeVec u₁) (normalizeVec u₂) t 1| =
      slerpPoint (normalizeVec u₁) (normalizeVec u₂) t 2 := by
  rw [slerpPoint_eq_normalizeVec]
  have hcomb : (1 - t) • normalizeVec u₁ + t • normalizeVec u₂ =
      (Real.sqrt 2)⁻¹ • ((1 - t) • u₁ + t • u₂) := by
    rw [normalizeVec_eq_inv_norm_smul, normalizeVec_eq_inv_norm_smul, h1, h2, smul_add,
      smul_comm (1 - t), smul_comm t]
  rw [hcomb]
  set v := (Real.sqrt 2)⁻¹ • ((1 - t) • u₁ + t • u₂)
  have hv : |v 0| + |v 1| = v 2 := by
    have hs : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    simp only [v, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs]
    rw [← mul_add, hlin]
  have hc : 0 ≤ ‖v‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  simp only [normalizeVec_eq_inv_norm_smul, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hc]
  rw [← mul_add, hv]

private lemma box10TopCycle_gammaCurve_iff (w : Vec3) :
    w ∈ gammaCurve box10TopCycle ↔ w ∈ unitSphere 3 ∧ |w 0| + |w 1| = w 2 := by
  obtain ⟨hgv0, hgv1, hgv2, hgv3⟩ := box10TopCycle_gammaVertices
  have hp0 : prevIdx box10TopCycle.len 0 = 3 := by decide
  have hp1 : prevIdx box10TopCycle.len 1 = 0 := by decide
  have hp2 : prevIdx box10TopCycle.len 2 = 1 := by decide
  have hp3 : prevIdx box10TopCycle.len 3 = 2 := by decide
  have hnorm_diag : ∀ u : Vec3, u = !₂[0, -1, 1] ∨ u = !₂[1, 0, 1] ∨ u = !₂[0, 1, 1] ∨
      u = !₂[-1, 0, 1] → ‖u‖ = Real.sqrt 2 := by
    rintro u (rfl | rfl | rfl | rfl) <;>
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] <;> norm_num
  constructor
  · intro hw
    refine ⟨gammaCurve_subset_unitSphere box10TopCycle hw, ?_⟩
    obtain ⟨i, hi⟩ := mem_gammaCurve_iff.mp hw
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_slerpArc_iff.mp (gammaArc_eq box10TopCycle i ▸ hi)
    have hi' : (i : Fin 4) = 0 ∨ (i : Fin 4) = 1 ∨ (i : Fin 4) = 2 ∨ (i : Fin 4) = 3 := by
      fin_cases i <;> simp
    rcases hi' with rfl | rfl | rfl | rfl
    · rw [hp0, hgv3, hgv0]
      refine abs_add_abs_slerp_diag (hnorm_diag _ (Or.inr (Or.inr (Or.inr rfl))))
        (hnorm_diag _ (Or.inl rfl)) ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [hp1, hgv0, hgv1]
      refine abs_add_abs_slerp_diag (hnorm_diag _ (Or.inl rfl))
        (hnorm_diag _ (Or.inr (Or.inl rfl))) ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [hp2, hgv1, hgv2]
      refine abs_add_abs_slerp_diag (hnorm_diag _ (Or.inr (Or.inl rfl)))
        (hnorm_diag _ (Or.inr (Or.inr (Or.inl rfl)))) ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [hp3, hgv2, hgv3]
      refine abs_add_abs_slerp_diag (hnorm_diag _ (Or.inr (Or.inr (Or.inl rfl))))
        (hnorm_diag _ (Or.inr (Or.inr (Or.inr rfl)))) ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · rintro ⟨hw_unit, hsum⟩
    have hw2_pos : 0 < w 2 := by
      have hnn : 0 ≤ w 2 := by linarith [abs_nonneg (w 0), abs_nonneg (w 1)]
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso
        have h00 : w 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (w 0), abs_nonneg (w 1)])
        have h01 : w 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (w 0), abs_nonneg (w 1)])
        have hw0 : w = 0 := by ext j; fin_cases j <;> simp [h00, h01, h0.symm]
        rw [mem_unitSphere_iff, hw0, norm_zero] at hw_unit; norm_num at hw_unit
      · exact hpos
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [mem_gammaCurve_iff]
    by_cases hx : w 0 ≤ 0
    · by_cases hy : w 1 ≤ 0
      · refine ⟨0, gammaArc_eq box10TopCycle 0 ▸ mem_slerpArc_iff.mpr ⟨-w 1 / w 2, ?_, ?_⟩⟩
        · rw [abs_of_nonpos hx, abs_of_nonpos hy] at hsum
          exact ⟨div_nonneg (by linarith) hw2_pos.le, (div_le_one hw2_pos).mpr (by linarith)⟩
        · rw [hp0, hgv3, hgv0]
          rw [abs_of_nonpos hx, abs_of_nonpos hy] at hsum
          have hcomb : (1 - -w 1 / w 2) • normalizeVec !₂[(-1 : ℝ), 0, 1] +
              (-w 1 / w 2) • normalizeVec !₂[(0 : ℝ), -1, 1] = (w 2 * √2)⁻¹ • w := by
            rw [normalizeVec_eq_inv_norm_smul, normalizeVec_eq_inv_norm_smul,
              hnorm_diag _ (Or.inr (Or.inr (Or.inr rfl))), hnorm_diag _ (Or.inl rfl)]
            exact quad_comb_vec hw2_pos.ne' hsq2_pos.ne'
              (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
          rw [slerpPoint_eq_normalizeVec, hcomb,
            normalizeVec_smul_pos (inv_pos.mpr (mul_pos hw2_pos hsq2_pos)),
            normalizeVec_of_mem_unitSphere hw_unit]
      · push Not at hy
        refine ⟨3, gammaArc_eq box10TopCycle 3 ▸ mem_slerpArc_iff.mpr ⟨-w 0 / w 2, ?_, ?_⟩⟩
        · rw [abs_of_nonpos hx, abs_of_pos hy] at hsum
          exact ⟨div_nonneg (by linarith) hw2_pos.le, (div_le_one hw2_pos).mpr (by linarith)⟩
        · rw [hp3, hgv2, hgv3]
          rw [abs_of_nonpos hx, abs_of_pos hy] at hsum
          have hcomb : (1 - -w 0 / w 2) • normalizeVec !₂[(0 : ℝ), 1, 1] +
              (-w 0 / w 2) • normalizeVec !₂[(-1 : ℝ), 0, 1] = (w 2 * √2)⁻¹ • w := by
            rw [normalizeVec_eq_inv_norm_smul, normalizeVec_eq_inv_norm_smul,
              hnorm_diag _ (Or.inr (Or.inr (Or.inl rfl))),
              hnorm_diag _ (Or.inr (Or.inr (Or.inr rfl)))]
            exact quad_comb_vec hw2_pos.ne' hsq2_pos.ne'
              (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
          rw [slerpPoint_eq_normalizeVec, hcomb,
            normalizeVec_smul_pos (inv_pos.mpr (mul_pos hw2_pos hsq2_pos)),
            normalizeVec_of_mem_unitSphere hw_unit]
    · push Not at hx
      by_cases hy : w 1 ≤ 0
      · refine ⟨1, gammaArc_eq box10TopCycle 1 ▸ mem_slerpArc_iff.mpr ⟨w 0 / w 2, ?_, ?_⟩⟩
        · rw [abs_of_pos hx, abs_of_nonpos hy] at hsum
          exact ⟨div_nonneg hx.le hw2_pos.le, (div_le_one hw2_pos).mpr (by linarith)⟩
        · rw [hp1, hgv0, hgv1]
          rw [abs_of_pos hx, abs_of_nonpos hy] at hsum
          have hcomb : (1 - w 0 / w 2) • normalizeVec !₂[(0 : ℝ), -1, 1] +
              (w 0 / w 2) • normalizeVec !₂[(1 : ℝ), 0, 1] = (w 2 * √2)⁻¹ • w := by
            rw [normalizeVec_eq_inv_norm_smul, normalizeVec_eq_inv_norm_smul,
              hnorm_diag _ (Or.inl rfl), hnorm_diag _ (Or.inr (Or.inl rfl))]
            exact quad_comb_vec hw2_pos.ne' hsq2_pos.ne'
              (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
          rw [slerpPoint_eq_normalizeVec, hcomb,
            normalizeVec_smul_pos (inv_pos.mpr (mul_pos hw2_pos hsq2_pos)),
            normalizeVec_of_mem_unitSphere hw_unit]
      · push Not at hy
        refine ⟨2, gammaArc_eq box10TopCycle 2 ▸ mem_slerpArc_iff.mpr ⟨w 1 / w 2, ?_, ?_⟩⟩
        · rw [abs_of_pos hx, abs_of_pos hy] at hsum
          exact ⟨div_nonneg hy.le hw2_pos.le, (div_le_one hw2_pos).mpr (by linarith)⟩
        · rw [hp2, hgv1, hgv2]
          rw [abs_of_pos hx, abs_of_pos hy] at hsum
          have hcomb : (1 - w 1 / w 2) • normalizeVec !₂[(1 : ℝ), 0, 1] +
              (w 1 / w 2) • normalizeVec !₂[(0 : ℝ), 1, 1] = (w 2 * √2)⁻¹ • w := by
            rw [normalizeVec_eq_inv_norm_smul, normalizeVec_eq_inv_norm_smul,
              hnorm_diag _ (Or.inr (Or.inl rfl)),
              hnorm_diag _ (Or.inr (Or.inr (Or.inl rfl)))]
            exact quad_comb_vec hw2_pos.ne' hsq2_pos.ne'
              (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
          rw [slerpPoint_eq_normalizeVec, hcomb,
            normalizeVec_smul_pos (inv_pos.mpr (mul_pos hw2_pos hsq2_pos)),
            normalizeVec_of_mem_unitSphere hw_unit]

private noncomputable def cmVal : Fin 5 → Vec3 :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 10], !₂[10, 10, 1]]

private def cmS : Finset (Fin 5) := {0, 1, 2}
private def cmL : Finset (Fin 5) := {0, 1, 2, 3}
private def cmR : Finset (Fin 5) := {0, 1, 2, 4}

private def cmXS : Fin 5 → Bundle :=
  ![![10, 5, 5], ![5, 10, 5], ![5, 5, 10], ![0, 0, 0], ![0, 0, 0]]
private def cmXL : Fin 5 → Bundle :=
  ![![10, 5, 5], ![5, 10, 5], ![5, 5, 10], ![5, 5, 10], ![0, 0, 0]]
private def cmXR : Fin 5 → Bundle :=
  ![![10, 5, 5], ![5, 10, 5], ![5, 5, 10], ![0, 0, 0], ![10, 10, 10]]

private lemma cm_noncollinear : ∀ i j : Fin 5, i ≠ j → ∀ c : ℝ, cmVal i ≠ c • cmVal j := by
  intro i j hij c h
  have h0 := congrArg (fun u : Vec3 ↦ u 0) h
  have h1 := congrArg (fun u : Vec3 ↦ u 1) h
  have h2 := congrArg (fun u : Vec3 ↦ u 2) h
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals dsimp [cmVal] at h0 h1 h2; linarith

private lemma cm_ef_L : IsEnvyFree cmVal cmL cmXL := by
  rw [isEnvyFree_iff]; intro i hi j hj
  simp only [cmL, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first
    | exact le_rfl
    | (rw [utility_eq_sum, utility_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three];
       dsimp [cmVal, cmXL]; norm_num)

private lemma cm_ef_R : IsEnvyFree cmVal cmR cmXR := by
  rw [isEnvyFree_iff]; intro i hi j hj
  simp only [cmR, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first
    | exact le_rfl
    | (rw [utility_eq_sum, utility_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three];
       dsimp [cmVal, cmXR]; norm_num)

/-- **Direct Refutation of Section 6 Merging (`main.tex:1047-1073`)**: On the 5-agent 3D cube
`P' = [0, 10]³` with non-negative, integer-valued, pairwise non-collinear valuations, `X_L` is
feasible and EF on `L = {0,1,2,3}`, `X_R` is feasible and EF on `R = {0,1,2,4}`, they agree on
`S = {0,1,2}`, and the spherical square `Γ = gammaCurve C` of the top-square separator cycle `C`
on `P'` strictly separates `normalizeVec (v 3)` from `normalizeVec (v 4)` on `𝕊²` (every
continuous path on `𝕊²` between them intersects `Γ`), yet agent `3` (`a_L`) strictly envies
agent `4` (`a_R`) in `mergeAlloc L X_L X_R` (`110 < 120`). -/
public theorem cube_merging_counterexample :
    ∃ (v : Fin 5 → Vec3) (k : Bundle) (S L R : Finset (Fin 5))
      (X_S X_L X_R : Fin 5 → Bundle) (C : SeparatorCycle (boundingBox ![10, 10, 10])),
      IsNonNegValuation v Finset.univ ∧
      (∀ i j : Fin 5, i ≠ j → ∀ c : ℝ, v i ≠ c • v j) ∧
      L ∪ R = Finset.univ ∧ L ∩ R = S ∧
      AgreesOn S X_S X_L ∧ AgreesOn S X_S X_R ∧
      IsFeasibleLe L k X_L ∧ IsFeasibleLe R k X_R ∧
      IsEnvyFree v L X_L ∧ IsEnvyFree v R X_R ∧
      efPolyhedron v S ![10, 10, 10] X_S = boundingBox ![10, 10, 10] ∧
      normalizeVec (v 3) ∉ gammaCurve C ∧
      normalizeVec (v 4) ∉ gammaCurve C ∧
      (∀ γ : Path (normalizeVec (v 3)) (normalizeVec (v 4)),
        Set.range γ ⊆ unitSphere 3 → (Set.range γ ∩ gammaCurve C).Nonempty) ∧
      ¬ IsEnvyFree v Finset.univ (mergeAlloc L X_L X_R) := by
  have hcm3_0 : (cmVal 3).ofLp 0 = 1 := rfl
  have hcm3_1 : (cmVal 3).ofLp 1 = 1 := rfl
  have hcm3_2 : (cmVal 3).ofLp 2 = 10 := rfl
  have hcm4_0 : (cmVal 4).ofLp 0 = 10 := rfl
  have hcm4_1 : (cmVal 4).ofLp 1 = 10 := rfl
  have hcm4_2 : (cmVal 4).ofLp 2 = 1 := rfl
  have hv3_ne : cmVal 3 ≠ 0 := by
    intro h0; have := congrArg (fun u : Vec3 ↦ u 0) h0; rw [hcm3_0] at this; norm_num at this
  have hv4_ne : cmVal 4 ≠ 0 := by
    intro h0; have := congrArg (fun u : Vec3 ↦ u 0) h0; rw [hcm4_0] at this; norm_num at this
  have hval3 : |normalizeVec (cmVal 3) 0| + |normalizeVec (cmVal 3) 1| -
      normalizeVec (cmVal 3) 2 < 0 := by
    set c := ‖cmVal 3‖⁻¹
    have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv3_ne)
    simp only [normalizeVec_eq_inv_norm_smul, PiLp.smul_apply, smul_eq_mul, hcm3_0, hcm3_1,
      hcm3_2, mul_one]
    change |c| + |c| - c * 10 < 0
    rw [abs_of_pos hc]
    linarith
  have hval4 : 0 < |normalizeVec (cmVal 4) 0| + |normalizeVec (cmVal 4) 1| -
      normalizeVec (cmVal 4) 2 := by
    set c := ‖cmVal 4‖⁻¹
    have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv4_ne)
    simp only [normalizeVec_eq_inv_norm_smul, PiLp.smul_apply, smul_eq_mul, hcm4_0, hcm4_1,
      hcm4_2, mul_one]
    change 0 < |c * 10| + |c * 10| - c
    rw [abs_of_pos (by linarith)]
    linarith
  refine ⟨cmVal, ![30, 30, 30], cmS, cmL, cmR, cmXS, cmXL, cmXR, box10TopCycle, ?_,
    cm_noncollinear, ?_, ?_, ?_, ?_, ?_, ?_, cm_ef_L, cm_ef_R, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsNonNegValuation cmVal Finset.univ`
    rw [isNonNegValuation_iff, isNonDegenerate_iff]
    refine ⟨fun i _ h0 ↦ ?_, fun i _ t ↦ ?_⟩
    · fin_cases i <;>
        (have h0' := congrArg (fun u : Vec3 ↦ u 0) h0
         have h1' := congrArg (fun u : Vec3 ↦ u 1) h0
         have h2' := congrArg (fun u : Vec3 ↦ u 2) h0
         dsimp [cmVal] at h0' h1' h2'; linarith)
    · fin_cases i <;> fin_cases t <;> (dsimp [cmVal]; norm_num)
  · ext i; fin_cases i <;> simp [cmL, cmR]
  · ext i; fin_cases i <;> simp [cmL, cmR, cmS]
  · rw [agreesOn_iff]; intro i hi
    simp only [cmS, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [cmXS, cmXL]
  · rw [agreesOn_iff]; intro i hi
    simp only [cmS, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [cmXS, cmXR]
  · rw [isFeasibleLe_iff]; intro t
    fin_cases t <;> simp [cmL, cmXL]
  · rw [isFeasibleLe_iff]; intro t
    fin_cases t <;> simp [cmR, cmXR]
  · ext x; simp only [mem_efPolyhedron_iff, mem_boundingBox_iff]
    constructor
    · exact And.left
    · intro hx; refine ⟨hx, fun i hi ↦ ?_⟩
      simp only [cmS, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · have h0 := (hx 0).2
        rw [utility_eq_sum, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [cmVal, cmXS] at h0 ⊢; linarith
      · have h1 := (hx 1).2
        rw [utility_eq_sum, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [cmVal, cmXS] at h1 ⊢; linarith
      · have h2 := (hx 2).2
        rw [utility_eq_sum, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [cmVal, cmXS] at h2 ⊢; linarith
  · intro h; linarith [(box10TopCycle_gammaCurve_iff _).mp h |>.2]
  · intro h; linarith [(box10TopCycle_gammaCurve_iff _).mp h |>.2]
  · intro γ hsub
    let g : unitInterval → ℝ := fun t ↦ |γ t 0| + |γ t 1| - γ t 2
    have hg_cont : Continuous g :=
      ((((EuclideanSpace.proj (0 : Fin 3)).continuous.comp γ.continuous).abs).add
        (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp γ.continuous).abs)).sub
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp γ.continuous)
    have h0 : g 0 < 0 := by simpa [g, γ.source] using hval3
    have h1 : 0 < g 1 := by simpa [g, γ.target] using hval4
    have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨h0.le, h1.le⟩
    obtain ⟨t, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      hg_cont.continuousOn hmem
    refine ⟨γ t, ⟨t, rfl⟩, (box10TopCycle_gammaCurve_iff (γ t)).mpr ⟨hsub ⟨t, rfl⟩, ?_⟩⟩
    have ht0 : |γ t 0| + |γ t 1| - γ t 2 = 0 := ht.2
    linarith
  · intro hef
    have hle := (isEnvyFree_iff.mp hef) 3 (Finset.mem_univ 3) 4 (Finset.mem_univ 4)
    have h3L : (3 : Fin 5) ∈ cmL := by simp [cmL]
    have h4L : (4 : Fin 5) ∉ cmL := by simp [cmL]
    rw [mergeAlloc_of_mem_left h3L, mergeAlloc_of_notMem_left h4L,
      utility_eq_sum, utility_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three] at hle
    dsimp [cmVal, cmXL, cmXR] at hle
    norm_num at hle

end Papers.arxiv_2607_09327
