module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19976.Rank2Geometry

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semialgebraic Membership in $\exists\mathbb{R}$ and Rank-2 Reduction from $\textsc{ETR-AMI}$

Formalization of Subsection 2.5 and Section 4 of *Constrained Nonnegative Gram Feasibility is
$\exists\mathbb{R}$-Complete* (`arXiv:2603.19976`):

1. **Semialgebraic formulation and $\exists\mathbb{R}$ membership** (`reduceGramToETR`,
   `isFeasibleInRank_iff_reduceGramToETR`): translating any
   constrained rank-`r` nonnegative Gram feasibility instance into an equivalent integer
   multivariate polynomial system over `n * r` nonnegative variables by clearing denominators.
2. **Rank-2 reduction from $\textsc{ETR-AMI}$** (`reduceETRAMIToGram2`;
`numRows_reduceETRAMIToGram2`,
   `specifiedEntries_length_reduceETRAMIToGram2`, `affineConstraints_length_reduceETRAMIToGram2`,
   `reduceETRAMIToGram2_coeffs_bounded`; `reduceETRAMIToGram2_sound`;
   `reduceETRAMIToGram2_complete`): encoding
   `n` nonnegative variables and `m` arithmetic constraints into `n + 2` rows with `n + 3`
   specified Gram entries and `m` affine constraints with coefficients in `{-1, 0, 1}` and
   constants in `{0, 1}`.

## Main declarations

- `varIdx`, `fromVarVec`, `toVarVec`, `specEntryToPolyExpr`, `affineCommonDen`,
  `affineConstraintToPolyExpr`, `reduceGramToETR`, `isFeasibleInRank_iff_reduceGramToETR`.
- `anchorE`, `anchorF`, `varRow`, `reduceETRAMIToGram2`, `numRows_reduceETRAMIToGram2`,
  `specifiedEntries_length_reduceETRAMIToGram2`, `affineConstraints_length_reduceETRAMIToGram2`,
  `reduceETRAMIToGram2_coeffs_bounded`, `reduceETRAMIToGram2_sound`, `reduceETRAMIToGram2_complete`,
  `reduceETRAMIToGram2_isFeasible_iff`.

## Source correspondence

- `02_background.tex`.
- `04_reduction.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

/-! ### Section 1: Semialgebraic Formulation and $\exists\mathbb{R}$ Membership -/

/-- Flatten matrix coordinates `(i, k) : Fin n × Fin r` into `Fin (n * r)` via `i * r + k`. -/
def varIdx (r : ℕ) {n : ℕ} (i : Fin n) (k : Fin r) : Fin (n * r) :=
  ⟨i.val * r + k.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hk : k.val < r := k.isLt
    have hmul : (i.val + 1) * r ≤ n * r := Nat.mul_le_mul_right r hi
    linarith [show (i.val + 1) * r = i.val * r + r by ring]⟩

/-- Reshape a variable vector `x : Fin (n * r) → ℝ` into an `n × r` matrix. -/
def fromVarVec (r : ℕ) {n : ℕ} (x : Fin (n * r) → ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  fun i k ↦ x (varIdx r i k)

/-- Flatten an `n × r` matrix `H` into a variable vector `Fin (n * r) → ℝ`. -/
def toVarVec (r : ℕ) {n : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) : Fin (n * r) → ℝ :=
  fun v ↦
    if hr : 0 < r then
      H ⟨v.val / r, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using v.isLt)⟩
        ⟨v.val % r, Nat.mod_lt _ hr⟩
    else 0

@[simp, grind =] theorem fromVarVec_toVarVec (r : ℕ) {n : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    fromVarVec r (toVarVec r H) = H := by
  ext i k
  have hr : 0 < r := Nat.zero_lt_of_lt k.isLt
  simp only [fromVarVec, toVarVec, hr, ↓reduceDIte]
  congr 1
  · ext
    dsimp [varIdx]
    rw [Nat.mul_comm (↑i) r, Nat.mul_add_div hr, Nat.div_eq_of_lt k.isLt, add_zero]
  · ext
    dsimp [varIdx]
    rw [Nat.mul_comm (↑i) r, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]

@[simp, grind =] theorem toVarVec_fromVarVec (r : ℕ) {n : ℕ} (x : Fin (n * r) → ℝ) :
    toVarVec r (fromVarVec r x) = x := by
  ext v
  by_cases hr : 0 < r
  · simp only [toVarVec, hr, ↓reduceDIte, fromVarVec]
    congr 1
    ext
    dsimp [varIdx]
    rw [Nat.mul_comm (↑v / r) r]
    exact Nat.div_add_mod (↑v) r
  · exfalso
    have hv := v.isLt
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hv

private lemma rat_mul_den_cast (q : ℚ) : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  rw [hq, div_mul_cancel₀ _ hden]

private lemma rat_mul_nat_cast_of_dvd (q : ℚ) (D : ℕ) (hd : q.den ∣ D) :
    (q : ℝ) * (D : ℝ) = ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℝ) := by
  rcases hd with ⟨m, rfl⟩
  have hdiv : q.den * m / q.den = m := Nat.mul_div_cancel_left m q.den_pos
  rw [hdiv]
  push_cast
  calc
    (q : ℝ) * ((q.den : ℝ) * (m : ℝ)) = ((q : ℝ) * (q.den : ℝ)) * (m : ℝ) := by ring
    _ = (q.num : ℝ) * (m : ℝ) := by rw [rat_mul_den_cast]

/-- Integer polynomial encoding of a specified Gram entry `(H * Hᵀ)_{row, col} = val`
obtained by clearing the denominator `val.den`. -/
def specEntryToPolyExpr (r : ℕ) {n : ℕ} (e : SpecifiedGramEntry n) : PolyExpr (n * r) :=
  ((List.finRange r).map fun k ↦
      ⟨(e.val.den : ℤ), [varIdx r e.row k, varIdx r e.col k]⟩) ++
    [⟨-e.val.num, []⟩]

/-- Evaluation of `specEntryToPolyExpr r e` equals
`e.val.den * (gramMatrix (fromVarVec r x) e.row e.col - e.val)`. -/
theorem eval_specEntryToPolyExpr (r : ℕ) {n : ℕ} (e : SpecifiedGramEntry n)
    (x : Fin (n * r) → ℝ) :
    PolyExpr.eval x (specEntryToPolyExpr r e) =
      (e.val.den : ℝ) * (gramMatrix (fromVarVec r x) e.row e.col - (e.val : ℝ)) := by
  dsimp only [specEntryToPolyExpr]
  rw [PolyExpr.eval_append]
  simp only [PolyExpr.eval_def, List.map_map, Function.comp_def, PolyMonomial.eval_def,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    Int.cast_natCast, Int.cast_neg, mul_one, add_zero, gramMatrix_apply, fromVarVec]
  rw [← Fin.sum_univ_def, ← Finset.mul_sum, ← rat_mul_den_cast e.val]
  ring

/-- Common positive denominator for an affine Gram constraint `ac`. -/
def affineCommonDen {n : ℕ} (ac : AffineGramConstraint n) : ℕ :=
  ac.rhs.den * (ac.terms.map fun t ↦ t.coeff.den).prod

theorem affineCommonDen_pos {n : ℕ} (ac : AffineGramConstraint n) : 0 < affineCommonDen ac := by
  unfold affineCommonDen
  refine Nat.mul_pos ac.rhs.den_pos ?_
  induction ac.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos t.coeff.den_pos ih

private lemma rhs_den_dvd_affineCommonDen {n : ℕ} (ac : AffineGramConstraint n) :
    ac.rhs.den ∣ affineCommonDen ac :=
  dvd_mul_right _ _

private lemma term_den_dvd_affineCommonDen {n : ℕ} (ac : AffineGramConstraint n)
    {t : AffineGramTerm n} (ht : t ∈ ac.terms) :
    t.coeff.den ∣ affineCommonDen ac := by
  have hdvd : t.coeff.den ∣ (ac.terms.map fun s ↦ s.coeff.den).prod :=
    List.dvd_prod (List.mem_map_of_mem ht)
  exact dvd_mul_of_dvd_right hdvd _

/-- Integer polynomial encoding of an affine Gram constraint `∑ a_ℓ W_{i_ℓ, j_ℓ} = rhs`
obtained by multiplying through by `affineCommonDen ac`. -/
def affineConstraintToPolyExpr (r : ℕ) {n : ℕ} (ac : AffineGramConstraint n) :
    PolyExpr (n * r) :=
  let D := affineCommonDen ac
  (ac.terms.flatMap fun t ↦
    (List.finRange r).map fun k ↦
      ⟨t.coeff.num * ((D / t.coeff.den : ℕ) : ℤ), [varIdx r t.row k, varIdx r t.col k]⟩) ++
    [⟨-(ac.rhs.num * ((D / ac.rhs.den : ℕ) : ℤ)), []⟩]

/-- Evaluation of `affineConstraintToPolyExpr r ac` equals `affineCommonDen ac` times the
affine residual. -/
theorem eval_affineConstraintToPolyExpr (r : ℕ) {n : ℕ} (ac : AffineGramConstraint n)
    (x : Fin (n * r) → ℝ) :
    PolyExpr.eval x (affineConstraintToPolyExpr r ac) =
      (affineCommonDen ac : ℝ) *
        ((ac.terms.map fun t ↦ (t.coeff : ℝ) * gramMatrix (fromVarVec r x) t.row t.col).sum -
          (ac.rhs : ℝ)) := by
  dsimp only [affineConstraintToPolyExpr]
  rw [PolyExpr.eval_append]
  have hrhs :
      PolyExpr.eval x [⟨-(ac.rhs.num * ((affineCommonDen ac / ac.rhs.den : ℕ) : ℤ)), []⟩] =
        -((affineCommonDen ac : ℝ) * (ac.rhs : ℝ)) := by
    simp only [PolyExpr.eval_def, PolyMonomial.eval_def, List.map_cons, List.map_nil, List.prod_nil,
      List.sum_cons, List.sum_nil, Int.cast_neg, mul_one, add_zero]
    rw [mul_comm (affineCommonDen ac : ℝ),
      rat_mul_nat_cast_of_dvd ac.rhs (affineCommonDen ac) (rhs_den_dvd_affineCommonDen ac)]
  rw [hrhs]
  have hterms : ∀ (ts : List (AffineGramTerm n)),
      (∀ t ∈ ts, t.coeff.den ∣ affineCommonDen ac) →
      PolyExpr.eval x (ts.flatMap fun t ↦
        (List.finRange r).map fun k ↦
          ⟨t.coeff.num * ((affineCommonDen ac / t.coeff.den : ℕ) : ℤ),
            [varIdx r t.row k, varIdx r t.col k]⟩) =
      (affineCommonDen ac : ℝ) *
        (ts.map fun t ↦ (t.coeff : ℝ) * gramMatrix (fromVarVec r x) t.row t.col).sum := by
    intro ts
    induction ts with
    | nil => intro _; simp
    | cons t ts ih =>
      intro hts
      rw [List.flatMap_cons, PolyExpr.eval_append,
        ih (fun s hs ↦ hts s (List.Mem.tail _ hs)), List.map_cons, List.sum_cons, mul_add]
      congr 1
      simp only [PolyExpr.eval_def, List.map_map, Function.comp_def, PolyMonomial.eval_def,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gramMatrix_apply,
        fromVarVec]
      rw [← Fin.sum_univ_def, ← Finset.mul_sum,
        ← rat_mul_nat_cast_of_dvd t.coeff (affineCommonDen ac) (hts t (List.Mem.head _))]
      ring
  rw [hterms ac.terms (fun t ht ↦ term_den_dvd_affineCommonDen ac ht)]
  ring

/-- Polynomial-time semialgebraic translation mapping a constrained
Gram instance `G` and rank `r` to an `ETRInstance` over `G.numRows * r` real variables. -/
def reduceGramToETR (r : ℕ) (G : ConstrainedGramInstance) : ETRInstance where
  numVars := G.numRows * r
  eqPolys :=
    (G.specifiedEntries.map (specEntryToPolyExpr r)) ++
      (G.affineConstraints.map (affineConstraintToPolyExpr r))
  gePolys :=
    (List.finRange (G.numRows * r)).map fun v ↦ [⟨1, [v]⟩]

/-- Soundness and completeness of `reduceGramToETR`:
`G` is feasible in rank `r` if and only if `reduceGramToETR r G` is satisfiable over `ℝ`. -/
theorem isFeasibleInRank_iff_reduceGramToETR (r : ℕ) (G : ConstrainedGramInstance) :
    G.IsFeasibleInRank r ↔ (reduceGramToETR r G).IsSatisfiable := by
  have hred : reduceGramToETR r G =
      { numVars := G.numRows * r
        eqPolys :=
          (G.specifiedEntries.map (specEntryToPolyExpr r)) ++
            (G.affineConstraints.map (affineConstraintToPolyExpr r))
        gePolys := (List.finRange (G.numRows * r)).map fun v ↦ [⟨1, [v]⟩] } := rfl
  rw [ConstrainedGramInstance.isFeasibleInRank_iff, hred, ETRInstance.isSatisfiable_iff]
  simp only [ConstrainedGramInstance.isRealizedBy_iff]
  constructor
  · rintro ⟨H, hH, hspec, haff⟩
    refine ⟨toVarVec r H, ?_, ?_⟩
    · intro p hp
      rw [List.mem_append, List.mem_map, List.mem_map] at hp
      rcases hp with ⟨e, he, rfl⟩ | ⟨ac, hac, rfl⟩
      · rw [eval_specEntryToPolyExpr, fromVarVec_toVarVec, hspec e he, sub_self, mul_zero]
      · rw [eval_affineConstraintToPolyExpr, fromVarVec_toVarVec, haff ac hac, sub_self, mul_zero]
    · intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨v, _, rfl⟩
      simp only [PolyExpr.eval_def, PolyMonomial.eval_def, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul,
        mul_one, add_zero, toVarVec]
      split_ifs with hr
      · exact hH _ _
      · exfalso
        have hv := v.isLt
        have hr0 : r = 0 := by omega
        subst hr0
        simp at hv
  · rintro ⟨x, heq, hge⟩
    refine ⟨fromVarVec r x, ?_, ?_, ?_⟩
    · intro i k
      have h := hge [⟨1, [varIdx r i k]⟩]
        (List.mem_map_of_mem (List.mem_finRange (varIdx r i k)))
      simp only [PolyExpr.eval_def, PolyMonomial.eval_def, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul,
        mul_one, add_zero] at h
      exact h
    · intro e he
      have h := heq (specEntryToPolyExpr r e)
        (List.mem_append_left _ (List.mem_map_of_mem he))
      rw [eval_specEntryToPolyExpr] at h
      have hden : (e.val.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.val.den_pos.ne'
      rcases mul_eq_zero.mp h with h0 | hsub
      · exact (hden h0).elim
      · exact sub_eq_zero.mp hsub
    · intro ac hac
      have h := heq (affineConstraintToPolyExpr r ac)
        (List.mem_append_right _ (List.mem_map_of_mem hac))
      rw [eval_affineConstraintToPolyExpr] at h
      have hden : (affineCommonDen ac : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (affineCommonDen_pos ac).ne'
      rcases mul_eq_zero.mp h with h0 | hsub
      · exact (hden h0).elim
      · exact sub_eq_zero.mp hsub

/-! ### Section 2: Reduction from $\textsc{ETR-AMI}$ to Rank-2 Constrained Nonnegative Gram
Feasibility -/

/-- First anchor index `e = 0` in `Fin (n + 2)`. -/
def anchorE (n : ℕ) : Fin (n + 2) := ⟨0, by omega⟩

@[simp] theorem anchorE_val (n : ℕ) : (anchorE n).val = 0 := rfl

/-- Second anchor index `f = 1` in `Fin (n + 2)`. -/
def anchorF (n : ℕ) : Fin (n + 2) := ⟨1, by omega⟩

@[simp] theorem anchorF_val (n : ℕ) : (anchorF n).val = 1 := rfl

/-- Variable row index `u_i = i + 2` in `Fin (n + 2)` corresponding to `i : Fin n`. -/
def varRow {n : ℕ} (i : Fin n) : Fin (n + 2) := ⟨i.val + 2, by omega⟩

@[simp] theorem varRow_val {n : ℕ} (i : Fin n) : (varRow i).val = i.val + 2 := rfl

/-- The reduction `\mathcal{I} \mapsto \mathcal{J}` mapping an
$\textsc{ETR-AMI}$ instance `I` with `n` variables and `m` constraints to a constrained rank-2
nonnegative Gram feasibility instance on `n + 2` rows. -/
def reduceETRAMIToGram2 (I : ETRAMIInstance) : ConstrainedGramInstance where
  numRows := I.numVars + 2
  specifiedEntries :=
    [ ⟨anchorE I.numVars, anchorE I.numVars, 1⟩,
      ⟨anchorF I.numVars, anchorF I.numVars, 1⟩,
      ⟨anchorE I.numVars, anchorF I.numVars, 0⟩ ] ++
    (List.finRange I.numVars).map fun i ↦ ⟨anchorF I.numVars, varRow i, 1⟩
  affineConstraints :=
    I.constraints.map fun c ↦
      match c with
      | .one i => ⟨[⟨1, anchorE I.numVars, varRow i⟩], 1⟩
      | .add i j k =>
          ⟨[⟨1, anchorE I.numVars, varRow j⟩,
            ⟨1, anchorE I.numVars, varRow k⟩,
            ⟨-1, anchorE I.numVars, varRow i⟩], 0⟩
      | .mul i j k =>
          ⟨[⟨1, varRow j, varRow k⟩,
            ⟨-1, anchorE I.numVars, varRow i⟩], 1⟩

/-- Row count bound: `reduceETRAMIToGram2 I` has `n + 2` rows. -/
@[simp, grind =] theorem numRows_reduceETRAMIToGram2 (I : ETRAMIInstance) :
    (reduceETRAMIToGram2 I).numRows = I.numVars + 2 := rfl

/-- Specified-entry count bound: `reduceETRAMIToGram2 I` has `n + 3`
specified Gram entries. -/
@[simp, grind =] theorem specifiedEntries_length_reduceETRAMIToGram2 (I : ETRAMIInstance) :
    (reduceETRAMIToGram2 I).specifiedEntries.length = I.numVars + 3 := by
  simp [reduceETRAMIToGram2]

/-- Affine-constraint count bound: `reduceETRAMIToGram2 I` has `m`
affine side constraints. -/
@[simp, grind =] theorem affineConstraints_length_reduceETRAMIToGram2 (I : ETRAMIInstance) :
    (reduceETRAMIToGram2 I).affineConstraints.length = I.constraints.length := by
  simp [reduceETRAMIToGram2]

private lemma etramiConstraintToAffine_coeffs_bounded {n : ℕ} (c : ETRAMIConstraint n) :
    let ac : AffineGramConstraint (n + 2) := match c with
      | .one i => ⟨[⟨1, anchorE n, varRow i⟩], 1⟩
      | .add i j k =>
          ⟨[⟨1, anchorE n, varRow j⟩,
            ⟨1, anchorE n, varRow k⟩,
            ⟨-1, anchorE n, varRow i⟩], 0⟩
      | .mul i j k =>
          ⟨[⟨1, varRow j, varRow k⟩,
            ⟨-1, anchorE n, varRow i⟩], 1⟩
    (∀ t ∈ ac.terms, t.coeff = -1 ∨ t.coeff = 0 ∨ t.coeff = 1) ∧
      (ac.rhs = 0 ∨ ac.rhs = 1) := by
  cases c with
  | one i =>
    refine ⟨fun t ht ↦ ?_, Or.inr rfl⟩
    cases ht with
    | head => exact Or.inr (Or.inr rfl)
    | tail _ h => cases h
  | add i j k =>
    refine ⟨fun t ht ↦ ?_, Or.inl rfl⟩
    cases ht with
    | head => exact Or.inr (Or.inr rfl)
    | tail _ h =>
      cases h with
      | head => exact Or.inr (Or.inr rfl)
      | tail _ h =>
        cases h with
        | head => exact Or.inl rfl
        | tail _ h => cases h
  | mul i j k =>
    refine ⟨fun t ht ↦ ?_, Or.inr rfl⟩
    cases ht with
    | head => exact Or.inr (Or.inr rfl)
    | tail _ h =>
      cases h with
      | head => exact Or.inl rfl
      | tail _ h => cases h

/-- Coefficient and constant bit-length bound: every coefficient in
`reduceETRAMIToGram2 I` lies in `{-1, 0, 1}` and every right-hand side constant lies in
`{0, 1}`. -/
theorem reduceETRAMIToGram2_coeffs_bounded (I : ETRAMIInstance) :
    (∀ ac ∈ (reduceETRAMIToGram2 I).affineConstraints,
      (∀ t ∈ ac.terms, t.coeff = -1 ∨ t.coeff = 0 ∨ t.coeff = 1) ∧
      (ac.rhs = 0 ∨ ac.rhs = 1)) := by
  intro ac hac
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hac
  cases c with
  | one i => exact etramiConstraintToAffine_coeffs_bounded (.one i)
  | add i j k => exact etramiConstraintToAffine_coeffs_bounded (.add i j k)
  | mul i j k => exact etramiConstraintToAffine_coeffs_bounded (.mul i j k)

/-- **Soundness**: if the $\textsc{ETR-AMI}$ instance `I` is
satisfiable, then `reduceETRAMIToGram2 I` is feasible in rank `2`. -/
theorem reduceETRAMIToGram2_sound {I : ETRAMIInstance} (hI : I.IsSatisfiable) :
    (reduceETRAMIToGram2 I).IsFeasibleInRank 2 := by
  rw [ConstrainedGramInstance.isFeasibleInRank_iff]
  simp only [ConstrainedGramInstance.isRealizedBy_iff, reduceETRAMIToGram2]
  rcases hI with ⟨x, hx_nonneg, hx_sat⟩
  let H : Matrix (Fin (I.numVars + 2)) (Fin 2) ℝ := fun r k ↦
    if hr0 : r.val = 0 then (if k = 0 then 1 else 0)
    else if hr1 : r.val = 1 then (if k = 0 then 0 else 1)
    else if k = 0 then x ⟨r.val - 2, by have hr := r.isLt; omega⟩ else 1
  have hHe0 : H (anchorE I.numVars) 0 = 1 := rfl
  have hHe1 : H (anchorE I.numVars) 1 = 0 := rfl
  have hHf0 : H (anchorF I.numVars) 0 = 0 := rfl
  have hHf1 : H (anchorF I.numVars) 1 = 1 := rfl
  have hHu0 : ∀ i : Fin I.numVars, H (varRow i) 0 = x i := by
    intro i
    simp [H, varRow]
  have hHu1 : ∀ i : Fin I.numVars, H (varRow i) 1 = 1 := by
    intro i
    simp [H, varRow]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro r k
    dsimp [H]
    split_ifs <;> try norm_num
    exact hx_nonneg _
  · intro e he
    rw [List.mem_append, List.mem_map] at he
    rcases he with he1 | ⟨i, _, rfl⟩
    · cases he1 with
      | head => simp [gramMatrix_apply, Fin.sum_univ_two, hHe0, hHe1]
      | tail _ h =>
        cases h with
        | head => simp [gramMatrix_apply, Fin.sum_univ_two, hHf0, hHf1]
        | tail _ h =>
          cases h with
          | head => simp [gramMatrix_apply, Fin.sum_univ_two, hHe0, hHe1, hHf0, hHf1]
          | tail _ h => cases h
    · simp [gramMatrix_apply, Fin.sum_univ_two, hHf0, hHf1, hHu0, hHu1]
  · intro ac hac
    rw [List.mem_map] at hac
    rcases hac with ⟨c, hc, rfl⟩
    have hsat := hx_sat c hc
    cases c with
    | one i =>
      have heu := coordinate_extraction H hHe0 hHe1 (hHu0 i) (hHu1 i)
      simp only [ETRAMIConstraint.satisfies_one] at hsat
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
        one_mul, add_zero, heu, hsat]
    | add i j k =>
      have har := arithmetic_realization H hHe0 hHe1 (hHu0 j) (hHu1 j) (hHu0 k) (hHu1 k)
        (hHu0 i) (hHu1 i)
      simp only [ETRAMIConstraint.satisfies_add] at hsat
      have haff := har.2.1.mp hsat.symm
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
        Rat.cast_neg, Rat.cast_zero, one_mul, neg_one_mul, add_zero]
      linarith
    | mul i j k =>
      have har := arithmetic_realization H hHe0 hHe1 (hHu0 j) (hHu1 j) (hHu0 k) (hHu1 k)
        (hHu0 i) (hHu1 i)
      simp only [ETRAMIConstraint.satisfies_mul] at hsat
      have haff := har.2.2.mp hsat.symm
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
        Rat.cast_neg, one_mul, neg_one_mul, add_zero]
      linarith

/-- **Completeness**: if `reduceETRAMIToGram2 I` is feasible in
rank `2`, then the original $\textsc{ETR-AMI}$ instance `I` is satisfiable. -/
theorem reduceETRAMIToGram2_complete {I : ETRAMIInstance}
    (hJ : (reduceETRAMIToGram2 I).IsFeasibleInRank 2) : I.IsSatisfiable := by
  rw [ConstrainedGramInstance.isFeasibleInRank_iff] at hJ
  simp only [ConstrainedGramInstance.isRealizedBy_iff, reduceETRAMIToGram2] at hJ
  rcases hJ with ⟨H₀, hH₀, hspec, haff⟩
  have hanc : IsAnchorPair (gramMatrix H₀) (anchorE I.numVars) (anchorF I.numVars) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using hspec ⟨anchorE I.numVars, anchorE I.numVars, 1⟩ (List.Mem.head _)
    · simpa using hspec ⟨anchorF I.numVars, anchorF I.numVars, 1⟩
        (List.Mem.tail _ (List.Mem.head _))
    · simpa using hspec ⟨anchorE I.numVars, anchorF I.numVars, 0⟩
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  rcases exists_normalized_anchors_of_rank2 hH₀ hanc with
    ⟨H, hH, hGram, he0, he1, hf0, hf1⟩
  have hvar : ∀ i : Fin I.numVars, IsVariableRow (gramMatrix H) (anchorF I.numVars) (varRow i) := by
    intro i
    rw [isVariableRow_iff, hGram]
    simpa using hspec ⟨anchorF I.numVars, varRow i, 1⟩
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  have hu1 : ∀ i : Fin I.numVars, H (varRow i) 1 = 1 := fun i ↦
    (variable_encoding hH hf0 hf1 (hvar i)).choose_spec.1.2.2
  refine ⟨fun i ↦ H (varRow i) 0, fun i ↦ hH (varRow i) 0, ?_⟩
  intro c hc
  have hac := haff _ (List.mem_map_of_mem hc)
  cases c with
  | one i =>
    have har := arithmetic_realization H he0 he1 (rfl : H (varRow i) 0 = H (varRow i) 0) (hu1 i)
      (rfl : H (varRow i) 0 = H (varRow i) 0) (hu1 i)
      (rfl : H (varRow i) 0 = H (varRow i) 0) (hu1 i)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
      one_mul, add_zero] at hac
    rw [← hGram] at hac
    exact har.1.mpr hac
  | add i j k =>
    have har := arithmetic_realization H he0 he1 (rfl : H (varRow j) 0 = H (varRow j) 0) (hu1 j)
      (rfl : H (varRow k) 0 = H (varRow k) 0) (hu1 k)
      (rfl : H (varRow i) 0 = H (varRow i) 0) (hu1 i)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
      Rat.cast_neg, Rat.cast_zero, one_mul, neg_one_mul, add_zero] at hac
    rw [← hGram] at hac
    exact (har.2.1.mpr (by linarith)).symm
  | mul i j k =>
    have har := arithmetic_realization H he0 he1 (rfl : H (varRow j) 0 = H (varRow j) 0) (hu1 j)
      (rfl : H (varRow k) 0 = H (varRow k) 0) (hu1 k)
      (rfl : H (varRow i) 0 = H (varRow i) 0) (hu1 i)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one,
      Rat.cast_neg, one_mul, neg_one_mul, add_zero] at hac
    rw [← hGram] at hac
    exact (har.2.2.mpr (by linarith)).symm

/-- Equivalence characterization for `reduceETRAMIToGram2`. -/
theorem reduceETRAMIToGram2_isFeasible_iff (I : ETRAMIInstance) :
    (reduceETRAMIToGram2 I).IsFeasibleInRank 2 ↔ I.IsSatisfiable :=
  ⟨reduceETRAMIToGram2_complete, reduceETRAMIToGram2_sound⟩

end Papers.arxiv_2603_19976
