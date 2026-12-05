module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.LinearProgramming.Transportation
public import Papers.arxiv_2602_15151.DompDefs

import Mathlib.Algebra.Order.Rearrangement

/-!
# Compact Monotone Staircase Model, Monge Subproblem, and Benders Optimality Cuts

This module formalizes the compact monotone staircase formulation `(mDOMP_s)`, its validity proof
for non-increasing weight vectors `λ_1 ≥ λ_2 ≥ ⋯ ≥ λ_n`, and the balanced Monge transportation
subproblem and Benders optimality cuts from Section 3 of Stefan Nickel, Justo Puerto,
Simon Ramoser, and Alberto Torrejon, *Revisiting transportation problems under Monge costs with
applications to the Discrete Ordered Median Problem* (`arXiv:2602.15151` (`v1`)).

## Main declarations

- `Papers.arxiv_2602_15151.MDompSFeasible`,
  `Papers.arxiv_2602_15151.mDompSFeasible_iff_mem_transportPolytope`,
  `Papers.arxiv_2602_15151.DompSFeasible.mDompSFeasible`: the compact monotone staircase model
  `(mDOMP_s)` relaxing binary and sorting constraints on `w` to `Matrix.transportPolytope`.
- `Papers.arxiv_2602_15151.orderedMedianFun_le_sum_mul_comp_perm`,
  `Papers.arxiv_2602_15151.int_entry_eq_zero_or_one_of_row_sum_eq_one`,
  `Papers.arxiv_2602_15151.exists_dompSFeasible_le_of_binary_marginals`: the rearrangement
  inequality for non-increasing weights, unit-row integer binary reduction, and row-sorting
  reduction.
- `Papers.arxiv_2602_15151.staircaseCostMatrix`,
  `Papers.arxiv_2602_15151.transportCost_staircaseCostMatrix_eq_dompSObj`,
  `Papers.arxiv_2602_15151.isMonge_staircaseCostMatrix`: the subproblem cost matrix
  `(λ_l c_{(h)})`, its transport-cost equivalence with `dompSObj`, and its Monge property.
- `Papers.arxiv_2602_15151.dompCombObj_le_dompSObj_of_mem_transportPolytope`,
  `Papers.arxiv_2602_15151.isTransportPrimalOptimal_canonicalStaircaseWeight`,
  `Papers.arxiv_2602_15151.sInf_mDompS_eq_dompOptVal`,
  `Papers.arxiv_2602_15151.exists_mDompS_optimal_in_dompS`: exact validity of `(mDOMP_s)` via
  Hoffman–Kruskal integer optimal attainment on the balanced transportation subproblem.
- `Papers.arxiv_2602_15151.staircaseSubproblemVal`,
  `Papers.arxiv_2602_15151.staircaseSubproblemVal_eq_dompCombObj`,
  `Papers.arxiv_2602_15151.staircaseBendersCut`,
  `Papers.arxiv_2602_15151.isBendersCut_staircaseBendersCut`,
  `Papers.arxiv_2602_15151.staircaseBendersCut_eq_of_isTransportDualOptimal`: the Benders
  recourse subproblem value, dual Benders optimality cuts bridged to `Optimization.IsBendersCut`,
  and strong-duality tightness at dual-optimal potentials.
- `Papers.arxiv_2602_15151.exists_not_antitone_sInf_mDompS_lt_dompOptVal`,
  `Papers.arxiv_2602_15151.exists_monotone_staircase_witness`: sharpness counterexample when
  `lam` is not antitone and non-vacuity witness on a non-degenerate mixed-sign instance.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`lines 414–465`):
Lemma 3.2 (`\label{lemma_monotone_staircase_model}`, `\eqref{mDOMP_s}`, `lines 416–436`),
Benders transportation subproblem `\eqref{staircase_sub}` (`lines 438–449`), dual LP
`\eqref{staircase_dual}` (`lines 451–457`), Benders cut `\eqref{benders_optimality_cuts}`
(`lines 458–461`), and Monge property of `(λ_l c_{(h)})` (`lines 463–465`). All proofs rely solely
on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_15151

open scoped Finset

/-! ### 1. Compact monotone staircase model `(mDOMP_s)` and subproblem cost matrix -/

/-- Feasibility predicate for the compact monotone staircase model: unit row sums, column sums
matching `costLevelDemand c x`, nonnegative `w`, and `(x, y) ∈ pMedianIntSet p c`. -/
def MDompSFeasible {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ)
    (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ l : Fin n, ∑ h, w l h = 1) ∧ (∀ h, ∑ l, w l h = costLevelDemand c x h) ∧
    (∀ l h, 0 ≤ w l h) ∧ (x, y) ∈ pMedianIntSet p c

/-- Definitional equation for `MDompSFeasible`. -/
lemma mDompSFeasible_def {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ)
    (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    MDompSFeasible p c w x y =
      ((∀ l : Fin n, ∑ h, w l h = 1) ∧ (∀ h, ∑ l, w l h = costLevelDemand c x h) ∧
        (∀ l h, 0 ≤ w l h) ∧ (x, y) ∈ pMedianIntSet p c) := by rfl

/-- Logical characterization of `MDompSFeasible`. -/
@[simp, grind =]
lemma mDompSFeasible_iff {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    MDompSFeasible p c w x y ↔
      (∀ l : Fin n, ∑ h, w l h = 1) ∧ (∀ h, ∑ l, w l h = costLevelDemand c x h) ∧
        (∀ l h, 0 ≤ w l h) ∧ (x, y) ∈ pMedianIntSet p c := by rfl

/-- Projection extracting `(x, y) ∈ pMedianIntSet p c` from `MDompSFeasible`. -/
theorem MDompSFeasible.mem_pMedianIntSet {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} (hfeas : MDompSFeasible p c w x y) :
    (x, y) ∈ pMedianIntSet p c := hfeas.2.2.2

/-- Equivalence between `MDompSFeasible p c w x y` and membership of `w` in the transportation
polytope `Matrix.transportPolytope (fun _ ↦ 1) (costLevelDemand c x)` over `pMedianIntSet p c`. -/
theorem mDompSFeasible_iff_mem_transportPolytope {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    MDompSFeasible p c w x y ↔
      w ∈ Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) ∧
        (x, y) ∈ pMedianIntSet p c := by
  simp only [mDompSFeasible_iff, Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  tauto

/-- Projection extracting `w ∈ Matrix.transportPolytope (fun _ ↦ 1) (costLevelDemand c x)` from
`MDompSFeasible`. -/
theorem MDompSFeasible.mem_transportPolytope {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} (hfeas : MDompSFeasible p c w x y) :
    w ∈ Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) :=
  (mDompSFeasible_iff_mem_transportPolytope.mp hfeas).1

/-- Every feasible solution of the binary sorted staircase model is feasible for the compact
monotone staircase relaxation. -/
theorem DompSFeasible.mDompSFeasible {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} (hfeas : DompSFeasible p c w x y) :
    MDompSFeasible p c w x y := by
  rw [dompSFeasible_iff] at hfeas
  rw [mDompSFeasible_iff]
  refine ⟨hfeas.1, hfeas.2.1, fun l h ↦ ?_, hfeas.2.2.2.2⟩
  rcases hfeas.2.2.2.1 l h with h0 | h1 <;> linarith

/-- Cost matrix `C_{lh} = λ_l c_{(h)}` of the monotone staircase transportation subproblem. -/
noncomputable def staircaseCostMatrix {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ :=
  Matrix.of fun l h ↦ lam l * costLevel c h

/-- Unapplied definitional equation for `staircaseCostMatrix`. -/
lemma staircaseCostMatrix_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    staircaseCostMatrix c lam = Matrix.of fun l h ↦ lam l * costLevel c h := by rfl

/-- Entrywise evaluation of `staircaseCostMatrix`. -/
@[simp, grind =]
lemma staircaseCostMatrix_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (l : Fin n) (h : Fin (numPosCosts c + 1)) :
    staircaseCostMatrix c lam l h = lam l * costLevel c h := by rfl

/-- Transportation cost of `w` against `staircaseCostMatrix c lam` equals `dompSObj c lam w`. -/
theorem transportCost_staircaseCostMatrix_eq_dompSObj {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ) :
    Matrix.transportCost (staircaseCostMatrix c lam) w = dompSObj c lam w := by
  rw [Matrix.transportCost_apply, dompSObj_apply, Finset.sum_comm]; simp

/-- Cross-difference factorization `(λ_l - λ_{l'}) (c_{(h')} - c_{(h)})` for entries of
`staircaseCostMatrix`. -/
theorem staircaseCostMatrix_monge_diff_eq {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (l l' : Fin n) (h h' : Fin (numPosCosts c + 1)) :
    staircaseCostMatrix c lam l h' + staircaseCostMatrix c lam l' h -
        (staircaseCostMatrix c lam l h + staircaseCostMatrix c lam l' h') =
      (lam l - lam l') * (costLevel c h' - costLevel c h) := by
  simp only [staircaseCostMatrix_apply]; ring

/-- For any non-increasing weight vector `Antitone lam`, `staircaseCostMatrix c lam` satisfies the
Monge property `Matrix.IsMonge`. -/
theorem isMonge_staircaseCostMatrix {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) {lam : Fin n → ℝ}
    (hlam : Antitone lam) : (staircaseCostMatrix c lam).IsMonge :=
  Matrix.isMonge_of_antitone_monotone_mul hlam (costLevel_mono c)

/-- For nonnegative `x`, each demand component `costLevelDemand c x h` is nonnegative. -/
theorem costLevelDemand_nonneg_of_nonneg {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : ∀ i j, 0 ≤ x i j) (h : Fin (numPosCosts c + 1)) :
    0 ≤ costLevelDemand c x h := by
  rw [costLevelDemand_apply]; exact Finset.sum_nonneg fun ij _ ↦ hx ij.1 ij.2

/-- For `(x, y) ∈ pMedianIntSet p c`, every demand component `costLevelDemand c x h` is
nonnegative. -/
theorem costLevelDemand_nonneg {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (h : Fin (numPosCosts c + 1)) :
    0 ≤ costLevelDemand c x h :=
  costLevelDemand_nonneg_of_nonneg c (fun i j ↦ ((mem_pMedianPolytope_iff.mp
    (mem_pMedianIntSet_iff.mp hxy).1).1 i j).1) h

/-- For nonnegative `c` and `(x, y) ∈ pMedianIntSet p c`, total unit supply equals total
cost-level demand. -/
theorem sum_ones_eq_sum_costLevelDemand {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hxy : (x, y) ∈ pMedianIntSet p c) :
    (∑ _ : Fin n, (1 : ℝ)) = ∑ h : Fin (numPosCosts c + 1), costLevelDemand c x h := by
  rw [sum_costLevelDemand_eq hc hxy]; simp

/-! ### 2. Rearrangement inequality, binary reduction, and validity of `(mDOMP_s)` -/

/-- Rearrangement inequality for ordered median functions with non-increasing weights: when
`Antitone lam`, `orderedMedianFun lam v ≤ ∑ l, lam l * v (σ l)` for every permutation `σ`. -/
theorem orderedMedianFun_le_sum_mul_comp_perm {n : ℕ} {lam : Fin n → ℝ}
    (hlam : Antitone lam) (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderedMedianFun lam v ≤ ∑ l : Fin n, lam l * v (σ l) := by
  let g : Fin n → ℝ := fun l ↦ TauCeti.orderStatistic l v
  have hanti : Antivary lam g := hlam.antivary (orderStatistic_monotone v)
  let τ : Equiv.Perm (Fin n) := σ.trans (Tuple.sort v).symm
  have hle : ∑ l : Fin n, lam l * g l ≤ ∑ l : Fin n, lam l * g (τ l) :=
    hanti.sum_mul_le_sum_mul_comp_perm (σ := τ)
  have hgτ : ∀ l : Fin n, g (τ l) = v (σ l) := fun l ↦ by
    simp [g, τ, TauCeti.orderStatistic_def]
  rw [orderedMedianFun_apply]
  exact hle.trans_eq (Finset.sum_congr rfl fun l _ ↦ by rw [hgτ l])

/-- Specialization of `orderedMedianFun_le_sum_mul_comp_perm` to the identity permutation: for
`Antitone lam`, `orderedMedianFun lam v ≤ ∑ l, lam l * v l`. -/
theorem orderedMedianFun_le_sum_mul {n : ℕ} {lam : Fin n → ℝ} (hlam : Antitone lam)
    (v : Fin n → ℝ) : orderedMedianFun lam v ≤ ∑ l : Fin n, lam l * v l :=
  orderedMedianFun_le_sum_mul_comp_perm hlam v (Equiv.refl (Fin n))

/-- Every entry of an entrywise nonnegative integer matrix with unit row sums is `0` or `1`. -/
theorem int_entry_eq_zero_or_one_of_row_sum_eq_one {n m : ℕ} {w : Matrix (Fin n) (Fin m) ℤ}
    (hw0 : ∀ l h, 0 ≤ w l h) (hrow : ∀ l : Fin n, ∑ h : Fin m, w l h = 1)
    (l : Fin n) (h : Fin m) : w l h = 0 ∨ w l h = 1 := by
  have h0 : 0 ≤ w l h := hw0 l h
  have h1 : w l h ≤ 1 :=
    (Finset.single_le_sum (fun h' _ ↦ hw0 l h') (Finset.mem_univ h)).trans_eq (hrow l)
  omega

/-- Every entry of an entrywise nonnegative real matrix in `intPoints (Fin n × Fin m)` with unit
row sums is `0` or `1`. -/
theorem entry_eq_zero_or_one_of_row_sum_eq_one_intPoints {n m : ℕ}
    {w : Matrix (Fin n) (Fin m) ℝ} (hw0 : ∀ l h, 0 ≤ w l h)
    (hrow : ∀ l : Fin n, ∑ h : Fin m, w l h = 1)
    (hint : Function.uncurry w ∈ intPoints (Fin n × Fin m)) (l : Fin n) (h : Fin m) :
    w l h = 0 ∨ w l h = 1 := by
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint (l, h)
  change (z : ℝ) = w l h at hz
  have h0 : 0 ≤ w l h := hw0 l h
  have h1 : w l h ≤ 1 :=
    (Finset.single_le_sum (fun h' _ ↦ hw0 l h') (Finset.mem_univ h)).trans_eq (hrow l)
  rw [← hz] at h0 h1 ⊢
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
  have hz1 : z ≤ 1 := by exact_mod_cast h1
  have hzo : z = 0 ∨ z = 1 := by omega
  rcases hzo with rfl | rfl <;> simp

private lemma existsUnique_col_eq_one {m : ℕ} {v : Fin m → ℝ}
    (hv : ∀ h, v h = 0 ∨ v h = 1) (hsum : ∑ h : Fin m, v h = 1) : ∃! h : Fin m, v h = 1 := by
  have hite : ∀ h : Fin m, v h = if v h = 1 then 1 else 0 := fun h ↦ by
    rcases hv h with h0 | h1 <;> simp [*]
  have hcardR : (#{h : Fin m | v h = 1} : ℝ) = ((1 : ℕ) : ℝ) := by
    have hsum_eq : ∑ h : Fin m, v h = (#{h : Fin m | v h = 1} : ℝ) := by
      rw [Finset.sum_congr rfl fun h _ ↦ hite h]; simp
    rw [← hsum_eq, hsum, Nat.cast_one]
  obtain ⟨h₀, hh₀⟩ := Finset.card_eq_one.mp (Nat.cast_injective hcardR)
  refine ⟨h₀, ?_, fun h hh ↦ ?_⟩
  · have hmem : h₀ ∈ ({k : Fin m | v k = 1} : Finset (Fin m)) := by simp [hh₀]
    simpa using hmem
  · have hmem : h ∈ ({k : Fin m | v k = 1} : Finset (Fin m)) := by simpa using hh
    rw [hh₀] at hmem; exact Finset.mem_singleton.mp hmem

/-- Sorting the row choices of any `{0, 1}` matrix `w` with unit row sums and column sums
`costLevelDemand c x` yields a `DompSFeasible` matrix `w*` with
`dompSObj c lam w* ≤ dompSObj c lam w` whenever `Antitone lam`. -/
theorem exists_dompSFeasible_le_of_binary_marginals {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    (hrow : ∀ l : Fin n, ∑ h, w l h = 1)
    (hcol : ∀ h, ∑ l, w l h = costLevelDemand c x h)
    (hbin : ∀ l h, w l h = 0 ∨ w l h = 1)
    (hxy : (x, y) ∈ pMedianIntSet p c) (hlam : Antitone lam) :
    ∃ wStar : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ,
      DompSFeasible p c wStar x y ∧ dompSObj c lam wStar ≤ dompSObj c lam w := by
  have hex : ∀ l : Fin n, ∃! h : Fin (numPosCosts c + 1), w l h = 1 :=
    fun l ↦ existsUnique_col_eq_one (hbin l) (hrow l)
  let hChoice : Fin n → Fin (numPosCosts c + 1) := fun l ↦ (hex l).choose
  have hhChoice_spec : ∀ l, w l (hChoice l) = 1 := fun l ↦ (hex l).choose_spec.1
  have hw_ite : ∀ l h, w l h = if h = hChoice l then 1 else 0 := fun l h ↦ by
    rcases hbin l h with h0 | h1
    · exact h0.trans (ite_eq_right_iff.mpr fun heq ↦ by linarith [heq ▸ hhChoice_spec l]).symm
    · exact h1.trans (ite_eq_left_iff.mpr fun hne ↦ absurd ((hex l).choose_spec.2 h h1) hne).symm
  let σ : Equiv.Perm (Fin n) := Tuple.sort hChoice
  let wStar : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ := fun l h ↦ w (σ l) h
  refine ⟨wStar, ?_, ?_⟩
  · rw [dompSFeasible_iff]
    refine ⟨fun l ↦ hrow (σ l),
      fun h ↦ (Equiv.sum_comp σ (fun l ↦ w l h)).trans (hcol h), ?_,
      fun l h ↦ hbin (σ l) h, hxy⟩
    intro l hl h _
    let l' : Fin n := ⟨l.val + 1, hl⟩
    have hmono : hChoice (σ l) ≤ hChoice (σ l') :=
      Tuple.monotone_sort hChoice (Fin.le_def.mpr (Nat.le_succ l.val))
    have hnonneg : ∀ a b, 0 ≤ wStar a b := fun a b ↦ by
      rcases hbin (σ a) b with h0 | h1 <;> linarith
    rcases le_or_gt h (hChoice (σ l)) with hle | hgt
    · have hzero : (∑ h' with h' < h, wStar l' h') = 0 := by
        refine Finset.sum_eq_zero fun h' hh' ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh'
        have hne : h' ≠ hChoice (σ l') := (hh'.trans_le (hle.trans hmono)).ne
        change w (σ l') h' = 0
        rw [hw_ite (σ l') h', ite_eq_right_iff.mpr fun heq ↦ absurd heq hne]
      have hle1 := (Finset.sum_le_univ_sum_of_nonneg (s := {h' | h ≤ h'})
        (hnonneg l)).trans_eq (hrow (σ l))
      linarith
    · have hzero : (∑ h' with h ≤ h', wStar l h') = 0 := by
        refine Finset.sum_eq_zero fun h' hh' ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh'
        have hne : h' ≠ hChoice (σ l) := (hgt.trans_le hh').ne'
        change w (σ l) h' = 0
        rw [hw_ite (σ l) h', ite_eq_right_iff.mpr fun heq ↦ absurd heq hne]
      have hle1 := (Finset.sum_le_univ_sum_of_nonneg (s := {h' | h' < h})
        (hnonneg l')).trans_eq (hrow (σ l'))
      linarith
  · have hobj_w : dompSObj c lam w = ∑ l : Fin n, lam l * costLevel c (hChoice l) := by
      rw [dompSObj_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_congr rfl fun h _ ↦ show lam l * costLevel c h * w l h =
        if h = hChoice l then lam l * costLevel c h else 0 by
        rw [hw_ite l h]; split_ifs <;> ring]
      simp
    have hobj_star : dompSObj c lam wStar =
        ∑ l : Fin n, lam l * costLevel c (hChoice (σ l)) := by
      rw [dompSObj_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_congr rfl fun h _ ↦ show lam l * costLevel c h * w (σ l) h =
        if h = hChoice (σ l) then lam l * costLevel c h else 0 by
        rw [hw_ite (σ l) h]; split_ifs <;> ring]
      simp
    have hmed : dompSObj c lam wStar =
        orderedMedianFun lam (fun l ↦ costLevel c (hChoice l)) := by
      have hmono_u : Monotone (fun l : Fin n ↦ costLevel c (hChoice (σ l))) :=
        fun a b hab ↦ costLevel_mono c (Tuple.monotone_sort hChoice hab)
      rw [hobj_star, ← orderedMedianFun_of_monotone lam hmono_u]
      exact orderedMedianFun_comp_perm lam (fun l ↦ costLevel c (hChoice l)) σ
    rw [hmed, hobj_w]
    exact orderedMedianFun_le_sum_mul hlam (fun l ↦ costLevel c (hChoice l))

/-- For any `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`), non-increasing `Antitone lam`, and
any continuous plan `w ∈ Matrix.transportPolytope (fun _ ↦ 1) (costLevelDemand c x)`, the
transportation objective `dompSObj c lam w` is bounded below by `dompCombObj` at
`openedFacilities y`. -/
theorem dompCombObj_le_dompSObj_of_mem_transportPolytope {n p : ℕ}
    {c x : Matrix (Fin n) (Fin n) ℝ} {lam y : Fin n → ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam)
    (hw : w ∈ Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)) :
    dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) ≤
      dompSObj c lam w := by
  let sInt : Fin n → ℤ := fun _ ↦ 1
  let dInt : Fin (numPosCosts c + 1) → ℤ :=
    fun h ↦ (#{i : Fin n | c i (assignedFacility hxy i) = costLevel c h} : ℤ)
  have hsCast : (fun l : Fin n ↦ (sInt l : ℝ)) = (fun _ : Fin n ↦ (1 : ℝ)) := by
    ext; simp [sInt]
  have hdCast : (fun h : Fin (numPosCosts c + 1) ↦ (dInt h : ℝ)) = costLevelDemand c x := by
    ext h
    rw [costLevelDemand_eq_card_assigned hxy h]
    simp [dInt]
  have hsInt : ∀ l, 0 ≤ sInt l := fun _ ↦ zero_le_one
  have hdInt : ∀ h, 0 ≤ dInt h := fun _ ↦ Nat.cast_nonneg _
  have hmass : ∑ l, sInt l = ∑ h, dInt h := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hsCast, hdCast]
    exact sum_ones_eq_sum_costLevelDemand hc hxy
  obtain ⟨wInt, hwInt0, hwIntOpt⟩ :=
    Matrix.exists_int_isTransportPrimalOptimal (staircaseCostMatrix c lam) hsInt hdInt hmass
  rw [hsCast, hdCast] at hwIntOpt
  let wBin : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ := wInt.map (Int.cast : ℤ → ℝ)
  have hwBinMem : wBin ∈ Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ))
      (costLevelDemand c x) := hwIntOpt.mem_transportPolytope
  obtain ⟨_, hMarg⟩ := Matrix.mem_transportPolytope.mp hwBinMem
  obtain ⟨hrowR, hcolR⟩ := (Matrix.hasMarginals_def wBin _ _).mp hMarg
  have hrowInt : ∀ l : Fin n, ∑ h, wInt l h = 1 := fun l ↦ by
    apply Int.cast_injective (α := ℝ)
    simpa [wBin] using hrowR l
  have hbin : ∀ l h, wBin l h = 0 ∨ wBin l h = 1 := fun l h ↦ by
    rcases int_entry_eq_zero_or_one_of_row_sum_eq_one hwInt0 hrowInt l h with hz | ho <;>
      simp [wBin, *]
  obtain ⟨wStar, hStarFeas, hStarLe⟩ :=
    exists_dompSFeasible_le_of_binary_marginals hrowR hcolR hbin hxy hlam
  have hBinLe : dompSObj c lam wBin ≤ dompSObj c lam w := by
    rw [← transportCost_staircaseCostMatrix_eq_dompSObj,
      ← transportCost_staircaseCostMatrix_eq_dompSObj]
    exact hwIntOpt.transportCost_le hw
  rw [← dompSObj_eq_dompCombObj lam hStarFeas hp hc]
  exact hStarLe.trans hBinLe

/-- Every feasible solution `(w, x, y)` of `(mDOMP_s)` (`1 ≤ p`, `c ≥ 0`, `Antitone lam`) has
objective at least `dompCombObj` at `openedFacilities y`. -/
theorem dompCombObj_le_dompSObj_of_mDompSFeasible {n p : ℕ}
    {c x : Matrix (Fin n) (Fin n) ℝ} {lam y : Fin n → ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    (hfeas : MDompSFeasible p c w x y) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam) :
    dompCombObj c lam (openedFacilities y)
        (openedFacilities_nonempty hfeas.mem_pMedianIntSet hp) ≤
      dompSObj c lam w :=
  dompCombObj_le_dompSObj_of_mem_transportPolytope hfeas.mem_pMedianIntSet hp hc hlam
    hfeas.mem_transportPolytope

/-- For `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`) and `Antitone lam`,
`canonicalStaircaseWeight` at `openedFacilities y` is primal-optimal for the transportation
subproblem `staircaseCostMatrix c lam`. -/
theorem isTransportPrimalOptimal_canonicalStaircaseWeight {n p : ℕ}
    {c x : Matrix (Fin n) (Fin n) ℝ} {lam y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam) :
    (staircaseCostMatrix c lam).IsTransportPrimalOptimal
      (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
      (canonicalStaircaseWeight c (openedFacilities y) (openedFacilities_nonempty hxy hp)) := by
  rw [Matrix.isTransportPrimalOptimal_iff]
  refine ⟨(dompSFeasible_canonicalStaircaseWeight hxy hp hc).mDompSFeasible.mem_transportPolytope,
    fun w hw ↦ ?_⟩
  rw [transportCost_staircaseCostMatrix_eq_dompSObj,
    transportCost_staircaseCostMatrix_eq_dompSObj,
    dompSObj_canonicalStaircaseWeight hc lam (openedFacilities_nonempty hxy hp)]
  exact dompCombObj_le_dompSObj_of_mem_transportPolytope hxy hp hc hlam hw

/-- For `1 ≤ p`, `c ≥ 0`, and non-increasing `Antitone lam`, the infimal objective value of the
compact monotone staircase model `(mDOMP_s)` equals `dompOptVal c lam p`. -/
theorem sInf_mDompS_eq_dompOptVal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    sInf {z : ℝ | ∃ w x y, MDompSFeasible p c w x y ∧ z = dompSObj c lam w} =
      dompOptVal c lam p := by
  by_cases hpn : p ≤ n
  · obtain ⟨w₀, x₀, y₀, hfeas₀, hval₀, _⟩ := exists_dompS_optimal lam hp hpn hc
    have hlb : ∀ z ∈ {z : ℝ | ∃ w x y, MDompSFeasible p c w x y ∧ z = dompSObj c lam w},
        dompOptVal c lam p ≤ z := by
      rintro _ ⟨w, x, y, hfeas, rfl⟩
      exact (dompOptVal_le c lam (openedFacilities y)
        (openedFacilities_nonempty hfeas.mem_pMedianIntSet hp)
        (card_openedFacilities_eq hfeas.mem_pMedianIntSet)).trans
        (dompCombObj_le_dompSObj_of_mDompSFeasible hfeas hp hc hlam)
    have hmem₀ : dompOptVal c lam p ∈
        {z : ℝ | ∃ w x y, MDompSFeasible p c w x y ∧ z = dompSObj c lam w} :=
      ⟨w₀, x₀, y₀, hfeas₀.mDompSFeasible, hval₀.symm⟩
    exact le_antisymm (csInf_le ⟨dompOptVal c lam p, hlb⟩ hmem₀)
      (le_csInf ⟨dompOptVal c lam p, hmem₀⟩ hlb)
  · rw [← sInf_dompS_eq_dompOptVal lam hp hc]
    congr 1; ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨w, x, y, hfeas, rfl⟩
      have hle : p ≤ n := by
        have hcard := card_openedFacilities_eq hfeas.mem_pMedianIntSet
        have hub : (openedFacilities y).card ≤ n := by
          simpa using Finset.card_le_univ (openedFacilities y)
        omega
      exact (hpn hle).elim
    · rintro ⟨w, x, y, hfeas, rfl⟩
      exact ⟨w, x, y, hfeas.mDompSFeasible, rfl⟩

/-- For `1 ≤ p ≤ n`, `c ≥ 0`, and non-increasing `Antitone lam`, `(mDOMP_s)` admits an optimal
solution `(w*, x*, y*)` that lies in `DompSFeasible`, is simultaneously optimal for both
`(mDOMP_s)` and `(DOMP_s)`, and whose opened facilities minimize combinatorial DOMP. -/
theorem exists_mDompS_optimal_in_dompS {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hp1 : 1 ≤ p) (hpn : p ≤ n) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam) :
    ∃ (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ)
      (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
      (hY : (openedFacilities y).Nonempty),
      DompSFeasible p c w x y ∧
      MDompSFeasible p c w x y ∧
      (openedFacilities y).card = p ∧
      dompSObj c lam w = dompOptVal c lam p ∧
      dompCombObj c lam (openedFacilities y) hY = dompOptVal c lam p ∧
      (∀ w' x' y', MDompSFeasible p c w' x' y' → dompSObj c lam w ≤ dompSObj c lam w') ∧
      (∀ w' x' y', DompSFeasible p c w' x' y' → dompSObj c lam w ≤ dompSObj c lam w') := by
  obtain ⟨w, x, y, hfeas, hopt, hminDompS⟩ := exists_dompS_optimal lam hp1 hpn hc
  let hY := openedFacilities_nonempty hfeas.mem_pMedianIntSet hp1
  refine ⟨w, x, y, hY, hfeas, hfeas.mDompSFeasible,
    card_openedFacilities_eq hfeas.mem_pMedianIntSet, hopt,
    (dompSObj_eq_dompCombObj lam hfeas hp1 hc).symm.trans hopt,
    fun w' x' y' hfeas' ↦ ?_, hminDompS⟩
  rw [hopt]
  exact (dompOptVal_le c lam (openedFacilities y')
    (openedFacilities_nonempty hfeas'.mem_pMedianIntSet hp1)
    (card_openedFacilities_eq hfeas'.mem_pMedianIntSet)).trans
    (dompCombObj_le_dompSObj_of_mDompSFeasible hfeas' hp1 hc hlam)

/-! ### 3. Benders transportation subproblem, dual LP, and optimality cuts -/

/-- Optimal objective value of the monotone staircase transportation subproblem for fixed `x`. -/
noncomputable def staircaseSubproblemVal {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (dompSObj c lam ''
    Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x))

/-- Unapplied definitional equation for `staircaseSubproblemVal`. -/
lemma staircaseSubproblemVal_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    staircaseSubproblemVal c lam = fun x ↦ sInf (dompSObj c lam ''
      Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)) := by rfl

/-- Pointwise evaluation of `staircaseSubproblemVal`. -/
@[simp, grind =]
lemma staircaseSubproblemVal_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    staircaseSubproblemVal c lam x = sInf (dompSObj c lam ''
      Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)) := by rfl

private lemma bddBelow_dompSObj_image_transportPolytope {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (s : Fin n → ℝ) (d : Fin (numPosCosts c + 1) → ℝ) :
    BddBelow (dompSObj c lam '' Matrix.transportPolytope s d) := by
  obtain ⟨u₀, v₀, huv₀⟩ := Matrix.exists_isTransportDualFeasible (staircaseCostMatrix c lam)
  refine ⟨s ⬝ᵥ u₀ + d ⬝ᵥ v₀, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← transportCost_staircaseCostMatrix_eq_dompSObj]
  exact Matrix.transport_weak_duality hw huv₀

/-- For `(x, y) ∈ pMedianIntSet p c` and `c ≥ 0`, the staircase transportation subproblem
polytope is nonempty. -/
theorem nonempty_staircaseSubproblem {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) :
    (Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)).Nonempty :=
  Matrix.nonempty_transportPolytope_iff.mpr
    ⟨fun _ ↦ zero_le_one, costLevelDemand_nonneg hxy, sum_ones_eq_sum_costLevelDemand hc hxy⟩

/-- Every primal-feasible transportation plan `w` provides an upper bound on
`staircaseSubproblemVal c lam x`. -/
theorem staircaseSubproblemVal_le_of_mem_transportPolytope {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) {x : Matrix (Fin n) (Fin n) ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    (hw : w ∈ Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)) :
    staircaseSubproblemVal c lam x ≤ dompSObj c lam w := by
  rw [staircaseSubproblemVal_apply]
  exact csInf_le (bddBelow_dompSObj_image_transportPolytope c lam _ _) ⟨w, hw, rfl⟩

/-- For `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`) and `Antitone lam`, the subproblem value
`staircaseSubproblemVal c lam x` equals `dompCombObj` at `openedFacilities y`. -/
theorem staircaseSubproblemVal_eq_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    staircaseSubproblemVal c lam x =
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) := by
  have hopt := isTransportPrimalOptimal_canonicalStaircaseWeight hxy hp hc hlam
  let wStar := canonicalStaircaseWeight c (openedFacilities y) (openedFacilities_nonempty hxy hp)
  have hmin : IsMinOn (dompSObj c lam)
      (Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)) wStar := by
    intro w hw
    change dompSObj c lam wStar ≤ dompSObj c lam w
    rw [← transportCost_staircaseCostMatrix_eq_dompSObj,
      ← transportCost_staircaseCostMatrix_eq_dompSObj]
    exact hopt.transportCost_le hw
  rw [staircaseSubproblemVal_apply,
    Optimization.sInf_eq_value_of_isMinOn hmin hopt.mem_transportPolytope]
  exact dompSObj_canonicalStaircaseWeight hc lam (openedFacilities_nonempty hxy hp)

/-- Benders optimality cut affine functional `(∑_l u_l) + ∑_h v_h ∑_{c_{ij} = c_{(h)}} x_{ij}`
associated with transportation dual variables `(u, v)`. -/
noncomputable def staircaseBendersCut {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin (numPosCosts c + 1) → ℝ)
    (xy : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) : ℝ :=
  (∑ l : Fin n, u l) + ∑ h : Fin (numPosCosts c + 1), v h * costLevelDemand c xy.1 h

/-- Unapplied definitional equation for `staircaseBendersCut`. -/
lemma staircaseBendersCut_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin (numPosCosts c + 1) → ℝ) :
    staircaseBendersCut c u v = fun xy ↦
      (∑ l : Fin n, u l) + ∑ h : Fin (numPosCosts c + 1), v h * costLevelDemand c xy.1 h := by rfl

/-- Pointwise evaluation of `staircaseBendersCut`. -/
@[simp, grind =]
lemma staircaseBendersCut_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin (numPosCosts c + 1) → ℝ)
    (xy : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :
    staircaseBendersCut c u v xy =
      (∑ l : Fin n, u l) + ∑ h : Fin (numPosCosts c + 1), v h * costLevelDemand c xy.1 h := by rfl

/-- `staircaseBendersCut c u v xy` coincides with the transportation dual objective
`(fun _ ↦ 1) ⬝ᵥ u + costLevelDemand c xy.1 ⬝ᵥ v`. -/
theorem staircaseBendersCut_eq_dotProduct_add {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin (numPosCosts c + 1) → ℝ)
    (xy : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :
    staircaseBendersCut c u v xy =
      (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ u + costLevelDemand c xy.1 ⬝ᵥ v := by
  simp only [staircaseBendersCut_apply, dotProduct, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun h _ ↦ mul_comm (v h) (costLevelDemand c xy.1 h)

/-- Weak LP duality: for dual-feasible `(u, v)` and any primal-feasible plan `w`,
`staircaseBendersCut c u v xy ≤ dompSObj c lam w`. -/
theorem staircaseBendersCut_le_dompSObj {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {lam u : Fin n → ℝ} {v : Fin (numPosCosts c + 1) → ℝ}
    {xy : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    (huv : (staircaseCostMatrix c lam).IsTransportDualFeasible u v)
    (hw : w ∈ Matrix.transportPolytope (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c xy.1)) :
    staircaseBendersCut c u v xy ≤ dompSObj c lam w := by
  rw [staircaseBendersCut_eq_dotProduct_add, ← transportCost_staircaseCostMatrix_eq_dompSObj]
  exact Matrix.transport_weak_duality hw huv

/-- Every dual-feasible pair `(u, v)` of `staircaseCostMatrix c lam` defines a valid Benders
optimality cut (`Optimization.IsBendersCut`) for `staircaseSubproblemVal c lam ∘ Prod.fst` on
`pMedianIntSet p c` whenever `c ≥ 0`. -/
theorem isBendersCut_staircaseBendersCut {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {lam u : Fin n → ℝ} {v : Fin (numPosCosts c + 1) → ℝ}
    (hc : ∀ i j, 0 ≤ c i j)
    (huv : (staircaseCostMatrix c lam).IsTransportDualFeasible u v) :
    Optimization.IsBendersCut (pMedianIntSet p c)
      (staircaseSubproblemVal c lam ∘ Prod.fst) (staircaseBendersCut c u v) := by
  rw [Optimization.isBendersCut_iff]
  rintro ⟨x, y⟩ hxy
  dsimp only [Function.comp_apply]
  rw [staircaseSubproblemVal_apply]
  refine le_csInf ((nonempty_staircaseSubproblem hxy hc).image (dompSObj c lam)) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact staircaseBendersCut_le_dompSObj huv hw

/-- For any `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`) and dual-feasible `(u, v)`,
`staircaseBendersCut c u v (x, y)` underestimates `dompCombObj` at `openedFacilities y`. -/
theorem staircaseBendersCut_le_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam u y : Fin n → ℝ} {v : Fin (numPosCosts c + 1) → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (huv : (staircaseCostMatrix c lam).IsTransportDualFeasible u v) :
    staircaseBendersCut c u v (x, y) ≤
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) := by
  rw [← dompSObj_canonicalStaircaseWeight hc lam (openedFacilities_nonempty hxy hp)]
  exact staircaseBendersCut_le_dompSObj huv
    (dompSFeasible_canonicalStaircaseWeight hxy hp hc).mDompSFeasible.mem_transportPolytope

/-- Strong LP duality for the staircase subproblem: if `(u, v)` is dual-optimal at
`(x, y) ∈ pMedianIntSet p c` (`c ≥ 0`), then `staircaseBendersCut c u v (x, y)` equals
`staircaseSubproblemVal c lam x`. -/
theorem staircaseBendersCut_eq_staircaseSubproblemVal_of_isTransportDualOptimal {n p : ℕ}
    {c x : Matrix (Fin n) (Fin n) ℝ} {lam u y : Fin n → ℝ}
    {v : Fin (numPosCosts c + 1) → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j)
    (huv : (staircaseCostMatrix c lam).IsTransportDualOptimal
      (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) u v) :
    staircaseBendersCut c u v (x, y) = staircaseSubproblemVal c lam x := by
  apply le_antisymm
  · exact isBendersCut_staircaseBendersCut hc huv.isTransportDualFeasible (x, y) hxy
  · obtain ⟨wStar, uStar, vStar, hwStar, huvStar, hEq⟩ :=
      Matrix.exists_isTransportPrimalOptimal_and_isTransportDualOptimal
        (staircaseCostMatrix c lam) (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy)
        (sum_ones_eq_sum_costLevelDemand hc hxy)
    have hSubLe : staircaseSubproblemVal c lam x ≤ dompSObj c lam wStar :=
      staircaseSubproblemVal_le_of_mem_transportPolytope c lam hwStar.mem_transportPolytope
    have hDualLe : (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ uStar + costLevelDemand c x ⬝ᵥ vStar ≤
        (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ u + costLevelDemand c x ⬝ᵥ v :=
      huv.dotProduct_add_le huvStar.isTransportDualFeasible
    rw [staircaseBendersCut_eq_dotProduct_add]
    rw [transportCost_staircaseCostMatrix_eq_dompSObj] at hEq
    linarith

/-- Tight Benders cut criterion: if `(u, v)` is dual-optimal for `staircaseCostMatrix c lam` at
`(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`, `Antitone lam`), then `staircaseBendersCut`
evaluates at `(x, y)` to `dompCombObj` at `openedFacilities y`. -/
theorem staircaseBendersCut_eq_of_isTransportDualOptimal {n p : ℕ}
    {c x : Matrix (Fin n) (Fin n) ℝ} {lam u y : Fin n → ℝ}
    {v : Fin (numPosCosts c + 1) → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam)
    (huv : (staircaseCostMatrix c lam).IsTransportDualOptimal
      (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) u v) :
    staircaseBendersCut c u v (x, y) =
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) :=
  (staircaseBendersCut_eq_staircaseSubproblemVal_of_isTransportDualOptimal hxy hc huv).trans
    (staircaseSubproblemVal_eq_dompCombObj hxy hp hc hlam)

/-- For every `(x, y) ∈ pMedianIntSet p c` (`c ≥ 0`), `staircaseCostMatrix c lam` admits a
dual-optimal potential pair `(u, v)`. -/
theorem exists_isTransportDualOptimal_staircaseCostMatrix {n p : ℕ}
    {c x : Matrix (Fin n) (Fin n) ℝ} (lam : Fin n → ℝ) {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hc : ∀ i j, 0 ≤ c i j) :
    ∃ (u : Fin n → ℝ) (v : Fin (numPosCosts c + 1) → ℝ),
      (staircaseCostMatrix c lam).IsTransportDualOptimal
        (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) u v := by
  obtain ⟨_, u, v, _, huv, _⟩ :=
    Matrix.exists_isTransportPrimalOptimal_and_isTransportDualOptimal
      (staircaseCostMatrix c lam) (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy)
      (sum_ones_eq_sum_costLevelDemand hc hxy)
  exact ⟨u, v, huv⟩

/-! ### 4. Sharpness of `Antitone lam` and intended-domain non-vacuity witness -/

/-- Sharpness of the non-increasing weight assumption: when `lam` is not antitone (`lam = ![0, 1]`
on `n = 2, p = 1` with `c = !![0, 1; 1, 0]`), the compact relaxation `(mDOMP_s)` has strictly
smaller infimal objective value than `dompOptVal c lam p`. -/
theorem exists_not_antitone_sInf_mDompS_lt_dompOptVal :
    ∃ (c : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      (∀ i j, 0 ≤ c i j) ∧ ¬ Antitone lam ∧
        sInf {z : ℝ | ∃ w x y, MDompSFeasible 1 c w x y ∧ z = dompSObj c lam w} <
          dompOptVal c lam 1 := by
  let c : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let lam : Fin 2 → ℝ := ![0, 1]
  have hc : ∀ i j : Fin 2, 0 ≤ c i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [c]
  have hnotAnti : ¬ Antitone lam := by
    intro h
    have hle : lam 1 ≤ lam 0 := h (by decide : (0 : Fin 2) ≤ 1)
    norm_num [lam] at hle
  refine ⟨c, lam, hc, hnotAnti, ?_⟩
  have hpos : posCostFinset c = {1} := by
    ext v; simp only [mem_posCostFinset_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, 1, rfl⟩, zero_lt_one⟩⟩
    rintro ⟨⟨i, j, rfl⟩, hv⟩; fin_cases i <;> fin_cases j <;> simp [c] at hv ⊢
  have hnum : numPosCosts c = 1 := by rw [numPosCosts_def, hpos, Finset.card_singleton]
  have hOptGe1 : (1 : ℝ) ≤ dompOptVal c lam 1 := by
    refine le_dompOptVal c lam le_rfl (by decide) fun Y hY hcard ↦ ?_
    obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hcard
    rcases (show j₀ = 0 ∨ j₀ = 1 by fin_cases j₀ <;> simp) with rfl | rfl
    · have ha : allocCost c {0} hY = fun i ↦ c i 0 := by ext i; simp [allocCost_apply]
      have hmon : Monotone (fun i : Fin 2 ↦ c i 0) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [c] at hab ⊢
      rw [dompCombObj_apply, ha, orderedMedianFun_of_monotone lam hmon, Fin.sum_univ_two]
      norm_num [c, lam]
    · have ha : allocCost c {1} hY = fun i ↦ c i 1 := by ext i; simp [allocCost_apply]
      let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hmon : Monotone ((fun i : Fin 2 ↦ c i 1) ∘ σ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [c, σ] at hab ⊢
      rw [dompCombObj_apply, ha, ← orderedMedianFun_comp_perm lam _ σ,
        orderedMedianFun_of_monotone lam hmon, Fin.sum_univ_two]
      norm_num [c, lam, σ]
  let h0 : Fin (numPosCosts c + 1) := 0
  let h1 : Fin (numPosCosts c + 1) := ⟨1, by omega⟩
  have hunivH : (Finset.univ : Finset (Fin (numPosCosts c + 1))) = {h0, h1} := by
    ext h; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Fin.ext_iff, Fin.val_zero, h0, h1]
    have := h.isLt; omega
  have hne01 : h0 ≠ h1 := by simp [Fin.ext_iff, h0, h1]
  let Y₀ : Finset (Fin 2) := {0}
  have hY₀ : Y₀.Nonempty := Finset.singleton_nonempty 0
  have hcard₀ : Y₀.card = 1 := Finset.card_singleton 0
  let x₀ := canonicalAssign c Y₀ hY₀
  let y₀ := indicatorVec Y₀
  have hxy₀ : (x₀, y₀) ∈ pMedianIntSet 1 c := canonicalAssign_mem_pMedianIntSet c hY₀ hcard₀
  have hd0 : costLevelDemand c x₀ h0 = 1 := by
    rw [costLevelDemand_eq_card_assigned hxy₀ h0]
    have hfilt : ({i : Fin 2 | c i (assignedFacility hxy₀ i) = costLevel c h0} : Finset (Fin 2)) =
        {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        assignedFacility_canonicalAssign_cost c hY₀ hcard₀ i, h0, costLevel_zero c]
      fin_cases i <;> simp [Y₀, allocCost_apply, c]
    rw [hfilt]; norm_num
  have hd1 : costLevelDemand c x₀ h1 = 1 := by
    have hsum := sum_costLevelDemand_eq hc hxy₀
    rw [hunivH, Finset.sum_pair hne01, hd0, Nat.cast_ofNat] at hsum; linarith
  let w₀ : Matrix (Fin 2) (Fin (numPosCosts c + 1)) ℝ :=
    fun l h ↦ if (l = 0 ∧ h = h1) ∨ (l = 1 ∧ h = h0) then 1 else 0
  have hfeas₀ : MDompSFeasible 1 c w₀ x₀ y₀ := by
    rw [mDompSFeasible_iff]
    refine ⟨?_, ?_, fun l h ↦ by simp only [w₀]; split_ifs <;> norm_num, hxy₀⟩
    · intro l; rw [show (∑ h, w₀ l h) = ∑ h ∈ ({h0, h1} : Finset _), w₀ l h by rw [← hunivH],
        Finset.sum_pair hne01]
      fin_cases l <;> simp [w₀, hne01, hne01.symm]
    · intro h
      have hor : h = h0 ∨ h = h1 := by
        have hm := Finset.mem_univ h; rw [hunivH] at hm; simpa using hm
      rcases hor with rfl | rfl
      · rw [Fin.sum_univ_two, hd0]; simp [w₀, hne01]
      · rw [Fin.sum_univ_two, hd1]; simp [w₀, hne01.symm]
  have hobj₀ : dompSObj c lam w₀ = 0 := by
    rw [dompSObj_apply, show (∑ h, ∑ l : Fin 2, lam l * costLevel c h * w₀ l h) =
        ∑ h ∈ ({h0, h1} : Finset _), ∑ l : Fin 2, lam l * costLevel c h * w₀ l h by rw [← hunivH],
      Finset.sum_pair hne01, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [w₀, lam, h0, costLevel_zero c, hne01, hne01.symm]
  have hbdd : BddBelow {z : ℝ | ∃ w x y, MDompSFeasible 1 c w x y ∧ z = dompSObj c lam w} := by
    refine ⟨0, fun _ ⟨w, _, _, hfeas, hzeq⟩ ↦ hzeq ▸ ?_⟩; rw [dompSObj_apply]
    refine Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
    have hlam0 : 0 ≤ lam l := by fin_cases l <;> norm_num [lam]
    exact mul_nonneg (mul_nonneg hlam0 (costLevel_nonneg c h)) (hfeas.2.2.1 l h)
  have hsInfLe0 : sInf {z : ℝ | ∃ w x y, MDompSFeasible 1 c w x y ∧ z = dompSObj c lam w} ≤ 0 :=
    csInf_le hbdd ⟨w₀, x₀, y₀, hfeas₀, hobj₀.symm⟩
  linarith

/-- Non-vacuity witness on a non-degenerate `2 × 2` instance (`p = 1`) with mixed-sign antitone
weights `lam = ![2, -1]` verifying joint satisfiability of `(mDOMP_s)`, Monge subproblem
structure, and tight dual Benders cuts. -/
theorem exists_monotone_staircase_witness :
    ∃ (c : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ)
      (w : Matrix (Fin 2) (Fin (numPosCosts c + 1)) ℝ)
      (x : Matrix (Fin 2) (Fin 2) ℝ) (y u : Fin 2 → ℝ)
      (v : Fin (numPosCosts c + 1) → ℝ) (hY : (openedFacilities y).Nonempty),
      (∀ i j, 0 ≤ c i j) ∧ Antitone lam ∧ lam 1 < 0 ∧
        (staircaseCostMatrix c lam).IsMonge ∧
        DompSFeasible 1 c w x y ∧ MDompSFeasible 1 c w x y ∧
        dompSObj c lam w = dompOptVal c lam 1 ∧
        (staircaseCostMatrix c lam).IsTransportDualOptimal
          (fun _ : Fin 2 ↦ (1 : ℝ)) (costLevelDemand c x) u v ∧
        Optimization.IsBendersCut (pMedianIntSet 1 c)
          (staircaseSubproblemVal c lam ∘ Prod.fst) (staircaseBendersCut c u v) ∧
        staircaseBendersCut c u v (x, y) = dompCombObj c lam (openedFacilities y) hY := by
  let c : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 1, 0]
  let lam : Fin 2 → ℝ := ![2, -1]
  have hc : ∀ i j : Fin 2, 0 ≤ c i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [c]
  have hlam : Antitone lam := by
    intro a b hab; (fin_cases a <;> fin_cases b <;> simp [lam] at hab ⊢); norm_num
  obtain ⟨w, x, y, hY, hDompS, hMDompS, _, hOpt, _, _, _⟩ :=
    exists_mDompS_optimal_in_dompS (c := c) (lam := lam) (p := 1) le_rfl (by decide) hc hlam
  obtain ⟨u, v, huv⟩ :=
    exists_isTransportDualOptimal_staircaseCostMatrix lam hDompS.mem_pMedianIntSet hc
  refine ⟨c, lam, w, x, y, u, v, hY, hc, hlam, by norm_num [lam],
    isMonge_staircaseCostMatrix c hlam, hDompS, hMDompS, hOpt, huv,
    isBendersCut_staircaseBendersCut hc huv.isTransportDualFeasible,
    staircaseBendersCut_eq_of_isTransportDualOptimal hDompS.mem_pMedianIntSet le_rfl hc hlam huv⟩

end Papers.arxiv_2602_15151
