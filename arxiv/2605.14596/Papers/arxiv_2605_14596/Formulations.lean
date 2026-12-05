module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "Uncovering latent consensus in heterogeneous
   populations: The Mixture Linear Ordering Problem", arXiv:2605.14596,
   https://arxiv.org/abs/2605.14596. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14596.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Linear Programming Formulations for $\mathrm{MLOP}_g$

Formalization of Sections 3.1 and 3.2 of *Uncovering latent consensus in heterogeneous populations:
The Mixture Linear Ordering Problem* (Aledo, Domínguez, Jaime-Alcántara, Landete,
`arXiv:2605.14596`).

## Main declarations

- **Extended formulation**: `ExtendedMLOPVars`, `IsExtendedMLOPFeasible`, `extendedMLOPObj`,
  `IsExtendedMLOPOptimal`, `extendedMLOPOptVal`, `IsExtendedMLOPFeasible.sum_ω_eq_one`,
  `IsExtendedMLOPFeasible.toMLOPSolution`, `IsExtendedMLOPFeasible.isMLOPFeasible_toMLOPSolution`,
  `IsExtendedMLOPFeasible.mlopObj_toMLOPSolution`, `MLOPSolution.toExtendedMLOPVars`,
  `extendedMLOPOptVal_eq_mlopOptVal`.
- **Symmetry breaking**: `MLOPSolution.reindex`, `ExtendedMLOPVars.reindex`,
  `antitone_fin_iff_succ`, `sSup_mlopObj_antitone_eq_mlopOptVal`,
  `sSup_extendedMLOPObj_antitone_eq_extendedMLOPOptVal`.
- **Latent-variable elimination**: `optimalY`, `isExtendedMLOPFeasible_optimalY`,
  `sum_x_mul_optimalY_eq_min`, `IsExtendedMLOPOptimal.sum_x_mul_y_eq_min`.
- **Compact nonlinear formulations**: `IsMLOP2Feasible`, `mlop2Obj`, `mlop2OptVal`,
  `mlop2OptVal_eq_mlopOptVal`, `min_add_min_one_sub`, `IsUpperMLOPFeasible`, `mlop3Obj`,
  `mlop3OptVal`, `mlop3OptVal_eq_mlopOptVal`, `mlopL1Obj`, `mlopL1OptVal`,
  `mlopOptVal_eq_choose_two_sub_mlopL1OptVal`.
- **Attainment of optima**: `exists_isUpperMLOPFeasible_mlopL1Obj_eq_mlopL1OptVal`,
  `exists_isMLOP2Optimal`, `exists_isExtendedMLOPOptimal`, `exists_isMLOPOptimal`.
- **Linearized MILP formulation**: `MILP4Vars`, `IsMILP4Feasible`, `milp4Obj`, `IsMILP4Optimal`,
  `milp4OptVal`, `mccormick_iff_eq_mul`, `toMILP4Vars`, `exists_isMILP4Optimal`,
  `milp4OptVal_eq_mlopL1OptVal`, `mlopOptVal_eq_choose_two_sub_milp4OptVal`.

## Source correspondence

- Section 3.1: extended formulation `\eqref{model:MLOP}`,
  Proposition 1, and symmetry-breaking condition `\eqref{eq:sim}`.
- Section 3.2: Lemma 2,
  eliminated-`y` formulation `\eqref{model:MLOP2}`, pairwise min-sum identity, upper-triangular
  formulation `\eqref{model:MLOP3}`, $L_1$-minimization formulation `\eqref{model:MLOP_L1}`, and
  linearized MILP formulation `\eqref{model:MLOP4}` via McCormick inequalities
  `\eqref{con:u1}`–`\eqref{con:u4}` and epigraph constraints `\eqref{con:v1}`–`\eqref{con:v2}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_14596

open Finset

/-! ### Auxiliary combinatorial sum identities -/

section Helpers

private lemma sum_offDiag_eq_sum_upperPairs {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), f r s) =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), (f r s + f s r) := by
  let Sne : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  let Slt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let Sgt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hlhs : (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), f r s) =
      ∑ p ∈ Sne, f p.1 p.2 := by
    simp_rw [Finset.sum_filter]
    rw [← Fintype.sum_prod_type' (fun r s ↦ if r ≠ s then f r s else 0), ← Finset.sum_filter]
  have hrhs : (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), (f r s + f s r)) =
      ∑ p ∈ Slt, (f p.1 p.2 + f p.2 p.1) := by
    simp_rw [Finset.sum_filter]
    rw [← Fintype.sum_prod_type' (fun r s ↦ if r < s then f r s + f s r else 0),
      ← Finset.sum_filter]
  have hunion : Sne = Slt ∪ Sgt := by
    ext p; simp only [Sne, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hswap : (∑ p ∈ Sgt, f p.1 p.2) = ∑ p ∈ Slt, f p.2 p.1 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [Sgt, Slt] using hp)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [Sgt, Slt] using hq, by simp⟩) (fun _ _ ↦ rfl)
  rw [hlhs, hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2),
    hswap, ← Finset.sum_add_distrib, hrhs]

private lemma sum_upperPairs_one (n : ℕ) :
    (∑ _r : Fin n, ∑ _s ∈ Finset.univ.filter (fun s ↦ _r < s), (1 : ℝ)) = (n.choose 2 : ℝ) := by
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
  exact sum_card_filter_lt_eq_choose_two n

private lemma sum_offDiag_pref_eq_choose_two {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) :
    (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), C r s) = (n.choose 2 : ℝ) := by
  rw [sum_offDiag_eq_sum_upperPairs (fun r s ↦ C r s)]
  calc
    ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), (C r s + C s r) =
        ∑ _r : Fin n, ∑ _s ∈ Finset.univ.filter (fun s ↦ _r < s), (1 : ℝ) :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦
        hC.add_symm (Finset.mem_filter.mp hs).2.ne
    _ = (n.choose 2 : ℝ) := sum_upperPairs_one n

private lemma eq_of_le_of_sum_le_nested {n : ℕ} (f g : Fin n → Fin n → ℝ)
    (hle : ∀ r s : Fin n, r ≠ s → f r s ≤ g r s)
    (hsum : (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), g r s) ≤
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), f r s) :
    ∀ r s : Fin n, r ≠ s → f r s = g r s := by
  intro r s hrs; by_contra hne
  have hinner : (∑ s' ∈ Finset.univ.filter (fun s' ↦ r ≠ s'), f r s') <
      ∑ s' ∈ Finset.univ.filter (fun s' ↦ r ≠ s'), g r s' :=
    Finset.sum_lt_sum (fun s' hs' ↦ hle r s' (Finset.mem_filter.mp hs').2)
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs⟩, lt_of_le_of_ne (hle r s hrs) hne⟩
  have houter : (∑ r' : Fin n, ∑ s' ∈ Finset.univ.filter (fun s' ↦ r' ≠ s'), f r' s') <
      ∑ r' : Fin n, ∑ s' ∈ Finset.univ.filter (fun s' ↦ r' ≠ s'), g r' s' :=
    Finset.sum_lt_sum (fun r' _ ↦ Finset.sum_le_sum fun s' hs' ↦
      hle r' s' (Finset.mem_filter.mp hs').2) ⟨r, Finset.mem_univ r, hinner⟩
  linarith

end Helpers

/-! ### Section 3.1: Extended formulation (`\eqref{model:MLOP}`) -/

section ExtendedFormulation

/-- Decision variables `(x, y, ω)` for the extended MIP formulation of $\mathrm{MLOP}_g$. -/
@[ext]
structure ExtendedMLOPVars (n g : ℕ) where
  /-- Binary precedence variables `x i r s` for group `i` and items `r, s`. -/
  x : Fin g → Fin n → Fin n → ℝ
  /-- Latent preference share `y i r s` of `C r s` explained by group `i`. -/
  y : Fin g → Fin n → Fin n → ℝ
  /-- Mixture weight `ω i` associated with group `i`. -/
  ω : Fin g → ℝ

/-- Feasibility predicate for `v : ExtendedMLOPVars n g` with respect to observed matrix `C` in the
extended MIP formulation. -/
def IsExtendedMLOPFeasible {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (v : ExtendedMLOPVars n g) : Prop :=
  (∀ i : Fin g, IsLOPBinaryOrder (v.x i)) ∧
  (∀ r s : Fin n, r ≠ s → ∑ i : Fin g, v.y i r s = C r s) ∧
  (∀ i : Fin g, ∀ r s : Fin n, r < s → v.y i r s + v.y i s r = v.ω i) ∧
  (∀ i : Fin g, ∀ r s : Fin n, r ≠ s → 0 ≤ v.y i r s) ∧ (∀ i : Fin g, 0 ≤ v.ω i)

lemma isExtendedMLOPFeasible_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (v : ExtendedMLOPVars n g) : IsExtendedMLOPFeasible C v =
      ((∀ i : Fin g, IsLOPBinaryOrder (v.x i)) ∧
      (∀ r s : Fin n, r ≠ s → ∑ i : Fin g, v.y i r s = C r s) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → v.y i r s + v.y i s r = v.ω i) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r ≠ s → 0 ≤ v.y i r s) ∧ (∀ i : Fin g, 0 ≤ v.ω i)) := rfl

@[simp, grind =] lemma isExtendedMLOPFeasible_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} : IsExtendedMLOPFeasible C v ↔
      (∀ i : Fin g, IsLOPBinaryOrder (v.x i)) ∧
      (∀ r s : Fin n, r ≠ s → ∑ i : Fin g, v.y i r s = C r s) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → v.y i r s + v.y i s r = v.ω i) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r ≠ s → 0 ≤ v.y i r s) ∧ (∀ i : Fin g, 0 ≤ v.ω i) := Iff.rfl

lemma IsExtendedMLOPFeasible.isLOPBinaryOrder {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) (i : Fin g) :
    IsLOPBinaryOrder (v.x i) := hv.1 i
lemma IsExtendedMLOPFeasible.sum_y_eq {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) {r s : Fin n} (hrs : r ≠ s) :
    ∑ i : Fin g, v.y i r s = C r s := hv.2.1 r s hrs
lemma IsExtendedMLOPFeasible.pair_weight_eq {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) (i : Fin g) {r s : Fin n}
    (hrs : r < s) : v.y i r s + v.y i s r = v.ω i := hv.2.2.1 i r s hrs
lemma IsExtendedMLOPFeasible.add_symm_y {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) (i : Fin g) {r s : Fin n}
    (hrs : r ≠ s) : v.y i r s + v.y i s r = v.ω i := by
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · exact hv.pair_weight_eq i hlt
  · rw [add_comm]; exact hv.pair_weight_eq i hgt
lemma IsExtendedMLOPFeasible.y_nonneg {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) (i : Fin g) {r s : Fin n}
    (hrs : r ≠ s) : 0 ≤ v.y i r s := hv.2.2.2.1 i r s hrs
lemma IsExtendedMLOPFeasible.ω_nonneg {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) (i : Fin g) : 0 ≤ v.ω i :=
  hv.2.2.2.2 i
lemma IsExtendedMLOPFeasible.y_le_ω {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) (i : Fin g) {r s : Fin n}
    (hrs : r ≠ s) : v.y i r s ≤ v.ω i := by linarith [hv.add_symm_y i hrs, hv.y_nonneg i hrs.symm]

/-- For `n ≥ 2` and normalized preference matrix `C`, feasibility in the extended MIP
formulation automatically forces `∑ i, v.ω i = 1`. -/
theorem IsExtendedMLOPFeasible.sum_ω_eq_one {n g : ℕ} (hn : 2 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) {v : ExtendedMLOPVars n g}
    (hv : IsExtendedMLOPFeasible C v) : ∑ i : Fin g, v.ω i = 1 := by
  let r0 : Fin n := ⟨0, by omega⟩; let s0 : Fin n := ⟨1, by omega⟩
  have hrs : r0 < s0 := by simp [r0, s0]
  calc
    ∑ i : Fin g, v.ω i = ∑ i : Fin g, (v.y i r0 s0 + v.y i s0 r0) :=
      Finset.sum_congr rfl fun i _ ↦ (hv.pair_weight_eq i hrs).symm
    _ = C r0 s0 + C s0 r0 := by rw [Finset.sum_add_distrib, hv.sum_y_eq hrs.ne,
      hv.sum_y_eq hrs.ne.symm]
    _ = 1 := hC.add_symm hrs.ne

/-- For `n ≥ 2` and normalized `C`, the weights of a feasible extended solution lie in the
simplex. -/
theorem IsExtendedMLOPFeasible.isSimplexWeight {n g : ℕ} (hn : 2 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) {v : ExtendedMLOPVars n g}
    (hv : IsExtendedMLOPFeasible C v) : IsSimplexWeight v.ω :=
  ⟨hv.ω_nonneg, hv.sum_ω_eq_one hn hC⟩
lemma IsExtendedMLOPFeasible.pos_g {n g : ℕ} (hn : 2 ≤ n) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) :
    0 < g := (hv.isSimplexWeight hn hC).pos_g

/-- Objective function of the extended MIP formulation for $\mathrm{MLOP}_g$. -/
def extendedMLOPObj {n g : ℕ} (v : ExtendedMLOPVars n g) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), ∑ i : Fin g, v.y i r s * v.x i r s

lemma extendedMLOPObj_def {n g : ℕ} (v : ExtendedMLOPVars n g) :
    extendedMLOPObj v = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s),
      ∑ i : Fin g, v.y i r s * v.x i r s := rfl
@[simp] lemma extendedMLOPObj_mk {n g : ℕ} (x y : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    extendedMLOPObj ⟨x, y, ω⟩ =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), ∑ i : Fin g, y i r s * x i r s := rfl

lemma extendedMLOPObj_nonneg {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) : 0 ≤ extendedMLOPObj v := by
  rw [extendedMLOPObj_def]
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s hs ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hv.y_nonneg i (Finset.mem_filter.mp hs).2)
      (by rcases (hv.isLOPBinaryOrder i).zero_or_one (Finset.mem_filter.mp hs).2 with h | h <;>
        linarith)

lemma extendedMLOPObj_le_sum_offDiag {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) :
    extendedMLOPObj v ≤ ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), C r s := by
  rw [extendedMLOPObj_def]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
  have hrs : r ≠ s := (Finset.mem_filter.mp hs).2
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hv.y_nonneg i hrs)
    (by rcases (hv.isLOPBinaryOrder i).zero_or_one hrs with h | h <;> linarith)).trans_eq
    (hv.sum_y_eq hrs)

lemma extendedMLOPObj_le_choose_two {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) :
    extendedMLOPObj v ≤ (n.choose 2 : ℝ) :=
  (extendedMLOPObj_le_sum_offDiag hv).trans_eq (sum_offDiag_pref_eq_choose_two hC)

/-- Optimality predicate for an extended formulation solution `v` on `C`. -/
def IsExtendedMLOPOptimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (v : ExtendedMLOPVars n g) : Prop :=
  IsExtendedMLOPFeasible C v ∧
  ∀ v' : ExtendedMLOPVars n g, IsExtendedMLOPFeasible C v' →
    extendedMLOPObj v' ≤ extendedMLOPObj v

lemma isExtendedMLOPOptimal_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (v : ExtendedMLOPVars n g) : IsExtendedMLOPOptimal C v = (IsExtendedMLOPFeasible C v ∧
      ∀ v' : ExtendedMLOPVars n g, IsExtendedMLOPFeasible C v' →
        extendedMLOPObj v' ≤ extendedMLOPObj v) := rfl
@[simp, grind =] lemma isExtendedMLOPOptimal_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} : IsExtendedMLOPOptimal C v ↔ IsExtendedMLOPFeasible C v ∧
      ∀ v' : ExtendedMLOPVars n g, IsExtendedMLOPFeasible C v' →
        extendedMLOPObj v' ≤ extendedMLOPObj v := Iff.rfl

lemma bddAbove_extendedMLOPObj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (extendedMLOPObj '' {v : ExtendedMLOPVars n g | IsExtendedMLOPFeasible C v}) :=
  ⟨∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), C r s,
    by rintro y ⟨v, hv, rfl⟩; exact extendedMLOPObj_le_sum_offDiag hv⟩

/-- Optimal objective value of the extended MIP formulation for $\mathrm{MLOP}_g$. -/
noncomputable def extendedMLOPOptVal {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (extendedMLOPObj '' {v : ExtendedMLOPVars n g | IsExtendedMLOPFeasible C v})

lemma extendedMLOPOptVal_def {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    extendedMLOPOptVal g C =
      sSup (extendedMLOPObj '' {v : ExtendedMLOPVars n g | IsExtendedMLOPFeasible C v}) := rfl
lemma extendedMLOPObj_le_extendedMLOPOptVal {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) :
    extendedMLOPObj v ≤ extendedMLOPOptVal g C := by
  rw [extendedMLOPOptVal_def]; exact le_csSup (bddAbove_extendedMLOPObj C) ⟨v, hv, rfl⟩
lemma IsExtendedMLOPOptimal.extendedMLOPObj_eq_extendedMLOPOptVal {n g : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {v : ExtendedMLOPVars n g}
    (hv : IsExtendedMLOPOptimal C v) : extendedMLOPObj v = extendedMLOPOptVal g C := by
  refine le_antisymm (extendedMLOPObj_le_extendedMLOPOptVal hv.1) ?_
  rw [extendedMLOPOptVal_def]
  exact csSup_le ⟨extendedMLOPObj v, v, hv.1, rfl⟩ (by rintro y ⟨v', hv', rfl⟩; exact hv.2 v' hv')

/-- Construct the $\mathrm{MLOP}_g$ solution induced by a feasible extended-formulation solution
`v`. Groups with zero weight receive `uniformPrefMatrix`. -/
noncomputable def IsExtendedMLOPFeasible.toMLOPSolution {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) : MLOPSolution n g where
  σ i := (hv.isLOPBinaryOrder i).toPerm
  ω := v.ω
  latent i := if 0 < v.ω i then Matrix.of (fun r s ↦ if r = s then 0 else v.y i r s / v.ω i)
    else uniformPrefMatrix n

@[simp, grind =] lemma IsExtendedMLOPFeasible.toMLOPSolution_σ {n g : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v)
    (i : Fin g) : hv.toMLOPSolution.σ i = (hv.isLOPBinaryOrder i).toPerm := rfl

@[simp, grind =] lemma IsExtendedMLOPFeasible.toMLOPSolution_ω {n g : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) :
    hv.toMLOPSolution.ω = v.ω := rfl

@[simp, grind =] lemma IsExtendedMLOPFeasible.toMLOPSolution_latent {n g : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v)
    (i : Fin g) : hv.toMLOPSolution.latent i = if 0 < v.ω i then
      Matrix.of (fun r s ↦ if r = s then 0 else v.y i r s / v.ω i) else uniformPrefMatrix n := rfl

private lemma IsExtendedMLOPFeasible.toMLOPSolution_mul_latent_eq_y {n g : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v)
    (i : Fin g) {r s : Fin n} (hrs : r ≠ s) :
    v.ω i * hv.toMLOPSolution.latent i r s = v.y i r s := by
  rw [hv.toMLOPSolution_latent i]; split_ifs with hω
  · simp only [Matrix.of_apply, hrs, ↓reduceIte, mul_div_cancel₀ _ hω.ne']
  · have hω0 : v.ω i = 0 := le_antisymm (not_lt.mp hω) (hv.ω_nonneg i)
    have hy0 : v.y i r s = 0 := le_antisymm (by linarith [hv.y_le_ω i hrs]) (hv.y_nonneg i hrs)
    rw [hω0, zero_mul, hy0]

private lemma IsExtendedMLOPFeasible.isMLOPFeasible_toMLOPSolution_of_simplex {n g : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v)
    (hω : IsSimplexWeight v.ω) : IsMLOPFeasible C hv.toMLOPSolution := by
  rw [isMLOPFeasible_iff]
  refine ⟨hω, fun i ↦ ?_, fun r s hrs ↦ ?_⟩
  · rw [hv.toMLOPSolution_latent i]; split_ifs with hωi
    · refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
      · simp only [Matrix.of_apply, hrs, ↓reduceIte]; exact div_nonneg (hv.y_nonneg i hrs) hωi.le
      · simp only [Matrix.of_apply, hrs, hrs.symm, ↓reduceIte]
        rw [← add_div, hv.add_symm_y i hrs, div_self hωi.ne']
    · exact isNormalizedPrefMatrix_uniformPrefMatrix n
  · rw [hv.toMLOPSolution_ω, ← hv.sum_y_eq hrs]
    exact Finset.sum_congr rfl fun i _ ↦ (hv.toMLOPSolution_mul_latent_eq_y i hrs).symm

/-- For `n ≥ 2` and normalized preference matrix `C`, every feasible solution `v` of the
extended formulation induces a feasible solution `hv.toMLOPSolution` of $\mathrm{MLOP}_g$. -/
theorem IsExtendedMLOPFeasible.isMLOPFeasible_toMLOPSolution {n g : ℕ} (hn : 2 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) {v : ExtendedMLOPVars n g}
    (hv : IsExtendedMLOPFeasible C v) : IsMLOPFeasible C hv.toMLOPSolution :=
  hv.isMLOPFeasible_toMLOPSolution_of_simplex (hv.isSimplexWeight hn hC)

/-- The induced $\mathrm{MLOP}_g$ solution `hv.toMLOPSolution` has the exact same objective
value as `v`. -/
theorem IsExtendedMLOPFeasible.mlopObj_toMLOPSolution {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) :
    mlopObj hv.toMLOPSolution = extendedMLOPObj v := by
  rw [mlopObj_def, extendedMLOPObj_def]
  have hterm : ∀ i : Fin g,
      hv.toMLOPSolution.ω i * lopScore (hv.toMLOPSolution.σ i) (hv.toMLOPSolution.latent i) =
        ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), v.y i r s * v.x i r s := by
    intro i
    rw [hv.toMLOPSolution_ω, hv.toMLOPSolution_σ, ← sum_offDiag_mul_permPrecedence_eq_lopScore,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hrs : r ≠ s := (Finset.mem_filter.mp hs).2
    rw [IsLOPBinaryOrder.permPrecedence_toPerm (hv.isLOPBinaryOrder i) hrs, ← mul_assoc,
      hv.toMLOPSolution_mul_latent_eq_y i hrs]
  calc
    ∑ i : Fin g, hv.toMLOPSolution.ω i *
        lopScore (hv.toMLOPSolution.σ i) (hv.toMLOPSolution.latent i)
      = ∑ i : Fin g, ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s),
          v.y i r s * v.x i r s := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ r : Fin n, ∑ i : Fin g, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s),
          v.y i r s * v.x i r s := Finset.sum_comm
    _ = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), ∑ i : Fin g,
          v.y i r s * v.x i r s := Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm

/-- Converse embedding: convert `sol : MLOPSolution n g` into extended-formulation variables. -/
def MLOPSolution.toExtendedMLOPVars {n g : ℕ} (sol : MLOPSolution n g) : ExtendedMLOPVars n g where
  x i := permPrecedence (sol.σ i)
  y i r s := if r = s then 0 else sol.ω i * sol.latent i r s
  ω := sol.ω

lemma mlopSolution_toExtendedMLOPVars_def {n g : ℕ} (sol : MLOPSolution n g) :
    sol.toExtendedMLOPVars = ⟨fun i ↦ permPrecedence (sol.σ i),
      fun i r s ↦ if r = s then 0 else sol.ω i * sol.latent i r s, sol.ω⟩ := rfl

@[simp, grind =] lemma MLOPSolution.toExtendedMLOPVars_x {n g : ℕ} (sol : MLOPSolution n g)
    (i : Fin g) : sol.toExtendedMLOPVars.x i = permPrecedence (sol.σ i) := rfl
@[simp, grind =] lemma MLOPSolution.toExtendedMLOPVars_y {n g : ℕ} (sol : MLOPSolution n g)
    (i : Fin g) (r s : Fin n) :
    sol.toExtendedMLOPVars.y i r s = if r = s then 0 else sol.ω i * sol.latent i r s := rfl
@[simp, grind =] lemma MLOPSolution.toExtendedMLOPVars_ω {n g : ℕ} (sol : MLOPSolution n g) :
    sol.toExtendedMLOPVars.ω = sol.ω := rfl

/-- Any feasible $\mathrm{MLOP}_g$ solution embeds into a feasible extended-formulation solution
for all `n : ℕ`. -/
theorem IsMLOPFeasible.isExtendedMLOPFeasible_toExtendedMLOPVars {n g : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {sol : MLOPSolution n g} (hsol : IsMLOPFeasible C sol) :
    IsExtendedMLOPFeasible C sol.toExtendedMLOPVars := by
  rw [isExtendedMLOPFeasible_iff]
  refine ⟨fun i ↦ isLOPBinaryOrder_permPrecedence (sol.σ i),
    fun r s hrs ↦ by simp only [MLOPSolution.toExtendedMLOPVars_y, hrs, ↓reduceIte,
      ← hsol.mixture_eq hrs],
    fun i r s hrs ↦ by simp only [MLOPSolution.toExtendedMLOPVars_y,
      MLOPSolution.toExtendedMLOPVars_ω, hrs.ne, hrs.ne.symm, ↓reduceIte, ← mul_add,
      (hsol.isNormalizedPrefMatrix_latent i).add_symm hrs.ne, mul_one],
    fun i r s hrs ↦ ?_, hsol.isSimplexWeight.nonneg⟩
  simp only [MLOPSolution.toExtendedMLOPVars_y, hrs, ↓reduceIte]
  exact mul_nonneg (hsol.isSimplexWeight.nonneg i)
    ((hsol.isNormalizedPrefMatrix_latent i).nonneg hrs)

/-- Embedding `sol` via `MLOPSolution.toExtendedMLOPVars` preserves the objective value. -/
theorem extendedMLOPObj_toExtendedMLOPVars {n g : ℕ} (sol : MLOPSolution n g) :
    extendedMLOPObj sol.toExtendedMLOPVars = mlopObj sol := by
  rw [extendedMLOPObj_def, mlopObj_def]
  have h1 : (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), ∑ i : Fin g,
      sol.toExtendedMLOPVars.y i r s * sol.toExtendedMLOPVars.x i r s) =
      ∑ r : Fin n, ∑ i : Fin g, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s),
        sol.toExtendedMLOPVars.y i r s * sol.toExtendedMLOPVars.x i r s :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_offDiag_mul_permPrecedence_eq_lopScore (sol.σ i) (sol.latent i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by
    simp only [MLOPSolution.toExtendedMLOPVars_y, MLOPSolution.toExtendedMLOPVars_x,
      (Finset.mem_filter.mp hs).2, ↓reduceIte, mul_assoc]

/-- For `g ≥ 1` and normalized `C`, the extended MIP feasible set is nonempty. -/
theorem exists_isExtendedMLOPFeasible {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) :
    ∃ v : ExtendedMLOPVars n g, IsExtendedMLOPFeasible C v := by
  obtain ⟨sol, hsol⟩ := exists_isMLOPFeasible hg hC
  exact ⟨sol.toExtendedMLOPVars, hsol.isExtendedMLOPFeasible_toExtendedMLOPVars⟩

/-- Exact equivalence of optimal objective values between the extended MIP formulation and
$\mathrm{MLOP}_g$ for all `n : ℕ` and `g ≥ 1`. -/
theorem extendedMLOPOptVal_eq_mlopOptVal {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : extendedMLOPOptVal g C = mlopOptVal g C := by
  obtain ⟨v0, hv0⟩ := exists_isExtendedMLOPFeasible hg hC
  obtain ⟨sol0, hsol0⟩ := exists_isMLOPFeasible hg hC
  by_cases hn : 2 ≤ n
  · refine le_antisymm ?_ ?_
    · rw [extendedMLOPOptVal_def]
      exact csSup_le ⟨extendedMLOPObj v0, v0, hv0, rfl⟩ fun y ⟨v, hv, hy⟩ ↦ hy ▸
        hv.mlopObj_toMLOPSolution ▸ mlopObj_le_mlopOptVal (hv.isMLOPFeasible_toMLOPSolution hn hC)
    · rw [mlopOptVal_def]
      exact csSup_le ⟨mlopObj sol0, sol0, hsol0, rfl⟩ fun y ⟨sol, hsol, hy⟩ ↦ hy ▸
        extendedMLOPObj_toExtendedMLOPVars sol ▸
          extendedMLOPObj_le_extendedMLOPOptVal hsol.isExtendedMLOPFeasible_toExtendedMLOPVars
  · have hext0 : ∀ v : ExtendedMLOPVars n g, extendedMLOPObj v = 0 := fun v ↦ by
      rw [extendedMLOPObj_def]
      exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s hs ↦
        False.elim ((Finset.mem_filter.mp hs).2 (Fin.ext (by omega)))
    have hmlop0 : ∀ sol : MLOPSolution n g, mlopObj sol = 0 := fun sol ↦ by
      rw [← extendedMLOPObj_toExtendedMLOPVars sol]; exact hext0 sol.toExtendedMLOPVars
    have hs1 : extendedMLOPOptVal g C = 0 := le_antisymm
      (by rw [extendedMLOPOptVal_def]
          exact csSup_le ⟨extendedMLOPObj v0, v0, hv0, rfl⟩ fun y ⟨v, _, hy⟩ ↦ hy ▸ (hext0 v).le)
      (by rw [← hext0 v0]; exact extendedMLOPObj_le_extendedMLOPOptVal hv0)
    have hs2 : mlopOptVal g C = 0 := le_antisymm
      (by rw [mlopOptVal_def]
          exact csSup_le ⟨mlopObj sol0, sol0, hsol0, rfl⟩ fun y ⟨sol, _, hy⟩ ↦ hy ▸ (hmlop0 sol).le)
      (by rw [← hmlop0 sol0]; exact mlopObj_le_mlopOptVal hsol0)
    rw [hs1, hs2]

end ExtendedFormulation

/-! ### Symmetry breaking (`\eqref{eq:sim}`, Remark 1) -/

section SymmetryBreaking

/-- Reindex the groups of an `MLOPSolution n g` by a permutation `π : Equiv.Perm (Fin g)`. -/
def MLOPSolution.reindex {n g : ℕ} (sol : MLOPSolution n g) (π : Equiv.Perm (Fin g)) :
    MLOPSolution n g where
  σ i := sol.σ (π i)
  ω i := sol.ω (π i)
  latent i := sol.latent (π i)

lemma mlopSolution_reindex_def {n g : ℕ} (sol : MLOPSolution n g) (π : Equiv.Perm (Fin g)) :
    sol.reindex π = ⟨fun i ↦ sol.σ (π i), fun i ↦ sol.ω (π i), fun i ↦ sol.latent (π i)⟩ := rfl

@[simp, grind =] lemma MLOPSolution.reindex_σ {n g : ℕ} (sol : MLOPSolution n g)
    (π : Equiv.Perm (Fin g)) (i : Fin g) : (sol.reindex π).σ i = sol.σ (π i) := rfl
@[simp, grind =] lemma MLOPSolution.reindex_ω {n g : ℕ} (sol : MLOPSolution n g)
    (π : Equiv.Perm (Fin g)) (i : Fin g) : (sol.reindex π).ω i = sol.ω (π i) := rfl
@[simp, grind =] lemma MLOPSolution.reindex_latent {n g : ℕ} (sol : MLOPSolution n g)
    (π : Equiv.Perm (Fin g)) (i : Fin g) : (sol.reindex π).latent i = sol.latent (π i) := rfl

lemma isMLOPFeasible_reindex_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {sol : MLOPSolution n g} (π : Equiv.Perm (Fin g)) :
    IsMLOPFeasible C (sol.reindex π) ↔ IsMLOPFeasible C sol := by
  simp only [isMLOPFeasible_iff, isSimplexWeight_iff, MLOPSolution.reindex_ω,
    MLOPSolution.reindex_latent]
  refine ⟨fun ⟨⟨h0, hsum⟩, hlat, hmix⟩ ↦ ⟨⟨fun i ↦ by simpa using h0 (π.symm i),
      by simpa [Equiv.sum_comp π] using hsum⟩, fun i ↦ by simpa using hlat (π.symm i),
      fun r s hrs ↦ (hmix r s hrs).trans (Equiv.sum_comp π fun i ↦ sol.ω i * sol.latent i r s)⟩,
    fun ⟨⟨h0, hsum⟩, hlat, hmix⟩ ↦ ⟨⟨fun i ↦ h0 (π i), (Equiv.sum_comp π sol.ω).trans hsum⟩,
      fun i ↦ hlat (π i), fun r s hrs ↦
        (hmix r s hrs).trans (Equiv.sum_comp π fun i ↦ sol.ω i * sol.latent i r s).symm⟩⟩

lemma mlopObj_reindex {n g : ℕ} (sol : MLOPSolution n g) (π : Equiv.Perm (Fin g)) :
    mlopObj (sol.reindex π) = mlopObj sol := by
  rw [mlopObj_def, mlopObj_def]
  exact Equiv.sum_comp π (fun i ↦ sol.ω i * lopScore (sol.σ i) (sol.latent i))

/-- Reindex the groups of an `ExtendedMLOPVars n g` by a permutation `π : Equiv.Perm (Fin g)`. -/
def ExtendedMLOPVars.reindex {n g : ℕ} (v : ExtendedMLOPVars n g) (π : Equiv.Perm (Fin g)) :
    ExtendedMLOPVars n g where
  x i := v.x (π i)
  y i := v.y (π i)
  ω i := v.ω (π i)

lemma extendedMLOPVars_reindex_def {n g : ℕ} (v : ExtendedMLOPVars n g)
    (π : Equiv.Perm (Fin g)) :
    v.reindex π = ⟨fun i ↦ v.x (π i), fun i ↦ v.y (π i), fun i ↦ v.ω (π i)⟩ := rfl

@[simp, grind =] lemma ExtendedMLOPVars.reindex_x {n g : ℕ} (v : ExtendedMLOPVars n g)
    (π : Equiv.Perm (Fin g)) (i : Fin g) : (v.reindex π).x i = v.x (π i) := rfl
@[simp, grind =] lemma ExtendedMLOPVars.reindex_y {n g : ℕ} (v : ExtendedMLOPVars n g)
    (π : Equiv.Perm (Fin g)) (i : Fin g) : (v.reindex π).y i = v.y (π i) := rfl
@[simp, grind =] lemma ExtendedMLOPVars.reindex_ω {n g : ℕ} (v : ExtendedMLOPVars n g)
    (π : Equiv.Perm (Fin g)) (i : Fin g) : (v.reindex π).ω i = v.ω (π i) := rfl

lemma isExtendedMLOPFeasible_reindex_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (π : Equiv.Perm (Fin g)) :
    IsExtendedMLOPFeasible C (v.reindex π) ↔ IsExtendedMLOPFeasible C v := by
  simp only [isExtendedMLOPFeasible_iff, ExtendedMLOPVars.reindex_x, ExtendedMLOPVars.reindex_y,
    ExtendedMLOPVars.reindex_ω]
  refine ⟨fun ⟨hx, hs, hp, hy, hω⟩ ↦ ⟨fun i ↦ by simpa using hx (π.symm i),
      fun r s hrs ↦ (Equiv.sum_comp π (fun i ↦ v.y i r s)).symm.trans (hs r s hrs),
      fun i r s hrs ↦ by simpa using hp (π.symm i) r s hrs,
      fun i r s hrs ↦ by simpa using hy (π.symm i) r s hrs, fun i ↦ by simpa using hω (π.symm i)⟩,
    fun ⟨hx, hs, hp, hy, hω⟩ ↦ ⟨fun i ↦ hx (π i),
      fun r s hrs ↦ (Equiv.sum_comp π (fun i ↦ v.y i r s)).trans (hs r s hrs),
      fun i r s hrs ↦ hp (π i) r s hrs, fun i r s hrs ↦ hy (π i) r s hrs, fun i ↦ hω (π i)⟩⟩

lemma extendedMLOPObj_reindex {n g : ℕ} (v : ExtendedMLOPVars n g) (π : Equiv.Perm (Fin g)) :
    extendedMLOPObj (v.reindex π) = extendedMLOPObj v := by
  rw [extendedMLOPObj_def, extendedMLOPObj_def]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    Equiv.sum_comp π (fun i ↦ v.y i r s * v.x i r s)

/-- Equivalence between `Antitone ω` and the adjacent descending weight-ordering
inequalities `ω (i + 1) ≤ ω i`. -/
theorem antitone_fin_iff_succ {g : ℕ} (ω : Fin g → ℝ) :
    Antitone ω ↔ ∀ i : ℕ, (hi : i + 1 < g) → ω ⟨i + 1, hi⟩ ≤ ω ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  refine ⟨fun h i hi ↦ h (Fin.mk_le_mk.mpr (Nat.le_succ i)), fun h i j hij ↦ ?_⟩
  have hstep : ∀ d : ℕ, ∀ a b : Fin g, b.val = a.val + d → ω b ≤ ω a := by
    intro d; induction d with
    | zero => intro a b hab; have : a = b := Fin.ext hab.symm; rw [this]
    | succ d ih =>
      intro a b hab
      have hlt1 : a.val + d + 1 < g := by omega
      have hb : b = ⟨a.val + d + 1, hlt1⟩ := Fin.ext hab
      rw [hb]; exact (h (a.val + d) hlt1).trans (ih a ⟨a.val + d, by omega⟩ rfl)
  exact hstep (j.val - i.val) i j (by have := Fin.le_def.mp hij; omega)

lemma exists_perm_antitone_reindex_mlopSolution {n g : ℕ} (sol : MLOPSolution n g) :
    ∃ π : Equiv.Perm (Fin g), Antitone (sol.reindex π).ω :=
  ⟨Tuple.sortDesc sol.ω, fun _ _ hij ↦ Tuple.antitone_sortDesc sol.ω hij⟩

lemma exists_perm_antitone_reindex_extended {n g : ℕ} (v : ExtendedMLOPVars n g) :
    ∃ π : Equiv.Perm (Fin g), Antitone (v.reindex π).ω :=
  ⟨Tuple.sortDesc v.ω, fun _ _ hij ↦ Tuple.antitone_sortDesc v.ω hij⟩

private lemma sSup_reindex_antitone_eq {g : ℕ} {α : Type*} (obj : α → ℝ) (feas : α → Prop)
    (reindex : α → Equiv.Perm (Fin g) → α) (ω : α → Fin g → ℝ)
    (hfeas_re : ∀ a π, feas (reindex a π) ↔ feas a)
    (hobj_re : ∀ a π, obj (reindex a π) = obj a)
    (hsort : ∀ a, ∃ π, Antitone (ω (reindex a π)))
    (hne0 : ∃ a, feas a) (hbdd : BddAbove (obj '' {a | feas a})) :
    sSup (obj '' {a | feas a ∧ Antitone (ω a)}) = sSup (obj '' {a | feas a}) := by
  obtain ⟨a0, ha0⟩ := hne0; obtain ⟨π0, hπ0⟩ := hsort a0
  have hne : (obj '' {a | feas a ∧ Antitone (ω a)}).Nonempty :=
    ⟨obj (reindex a0 π0), reindex a0 π0, ⟨(hfeas_re a0 π0).mpr ha0, hπ0⟩, rfl⟩
  have hbddA : BddAbove (obj '' {a | feas a ∧ Antitone (ω a)}) :=
    hbdd.mono (Set.image_mono fun _ h ↦ h.1)
  refine le_antisymm (csSup_le hne fun y ⟨a, ha, hy⟩ ↦ hy ▸ le_csSup hbdd ⟨a, ha.1, rfl⟩) ?_
  refine csSup_le ⟨obj a0, a0, ha0, rfl⟩ fun y ⟨a, ha, hy⟩ ↦ ?_
  obtain ⟨π, hπ⟩ := hsort a; rw [← hy, ← hobj_re a π]
  exact le_csSup hbddA ⟨reindex a π, ⟨(hfeas_re a π).mpr ha, hπ⟩, rfl⟩

/-- Imposing descending weights `Antitone sol.ω` preserves `mlopOptVal g C`. -/
theorem sSup_mlopObj_antitone_eq_mlopOptVal {n g : ℕ} (hg : 1 ≤ g)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) :
    sSup (mlopObj '' {sol : MLOPSolution n g | IsMLOPFeasible C sol ∧ Antitone sol.ω}) =
      mlopOptVal g C :=
  sSup_reindex_antitone_eq mlopObj (IsMLOPFeasible C) MLOPSolution.reindex MLOPSolution.ω
    (fun _ π ↦ isMLOPFeasible_reindex_iff π) mlopObj_reindex
    exists_perm_antitone_reindex_mlopSolution (exists_isMLOPFeasible hg hC) (bddAbove_mlopObj C)

/-- Imposing descending weights `Antitone v.ω` preserves `extendedMLOPOptVal g C`. -/
theorem sSup_extendedMLOPObj_antitone_eq_extendedMLOPOptVal {n g : ℕ} (hg : 1 ≤ g)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) :
    sSup (extendedMLOPObj '' {v : ExtendedMLOPVars n g |
      IsExtendedMLOPFeasible C v ∧ Antitone v.ω}) = extendedMLOPOptVal g C :=
  sSup_reindex_antitone_eq extendedMLOPObj (IsExtendedMLOPFeasible C) ExtendedMLOPVars.reindex
    ExtendedMLOPVars.ω (fun _ π ↦ isExtendedMLOPFeasible_reindex_iff π) extendedMLOPObj_reindex
    exists_perm_antitone_reindex_extended (exists_isExtendedMLOPFeasible hg hC)
    (bddAbove_extendedMLOPObj C)

end SymmetryBreaking

/-! ### Section 3.2: Elimination of `y` and Lemma 2 -/

section MinStructure

/-- Pointwise upper bound on the latent-share sum: for any feasible extended solution `v` and
distinct `r ≠ s`, `∑ i, v.x i r s * v.y i r s ≤ min (C r s) (∑ i, v.ω i * v.x i r s)`. -/
theorem IsExtendedMLOPFeasible.sum_x_mul_y_le_min {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPFeasible C v) {r s : Fin n} (hrs : r ≠ s) :
    ∑ i : Fin g, v.x i r s * v.y i r s ≤ min (C r s) (∑ i : Fin g, v.ω i * v.x i r s) := by
  refine le_min ?_ ?_
  · calc
      ∑ i : Fin g, v.x i r s * v.y i r s ≤ ∑ i : Fin g, v.y i r s := Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_left (hv.y_nonneg i hrs)
          (by rcases (hv.isLOPBinaryOrder i).zero_or_one hrs with h | h <;> linarith)
      _ = C r s := hv.sum_y_eq hrs
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (v.ω i) (v.x i r s)]
    exact mul_le_mul_of_nonneg_left (hv.y_le_ω i hrs)
      (by rcases (hv.isLOPBinaryOrder i).zero_or_one hrs with h | h <;> linarith)

/-- Explicit optimal block reassignment `y` for fixed binary linear orders `x` and simplex weights
`ω`, attaining `min (C r s) (∑ i, ω i * x i r s)` on every off-diagonal pair `(r, s)`. -/
noncomputable def optimalY {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) (i : Fin g) (r s : Fin n) : ℝ :=
  let yProp (a b : Fin n) : ℝ :=
    let w := ∑ j : Fin g, ω j * x j a b
    if w = 0 then 0 else (C a b / w) * (ω i * x i a b)
  let assignUpper (a b : Fin n) : ℝ :=
    if C a b ≤ ∑ j : Fin g, ω j * x j a b then yProp a b else ω i - yProp b a
  if r < s then assignUpper r s else if s < r then ω i - assignUpper s r else 0

lemma optimalY_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin g → Fin n → Fin n → ℝ)
    (ω : Fin g → ℝ) (i : Fin g) (r s : Fin n) :
    optimalY C x ω i r s =
      let yProp (a b : Fin n) : ℝ :=
        let w := ∑ j : Fin g, ω j * x j a b
        if w = 0 then 0 else (C a b / w) * (ω i * x i a b)
      let assignUpper (a b : Fin n) : ℝ :=
        if C a b ≤ ∑ j : Fin g, ω j * x j a b then yProp a b else ω i - yProp b a
      if r < s then assignUpper r s else if s < r then ω i - assignUpper s r else 0 := rfl

private noncomputable def groupWeight {n g : ℕ} (x : Fin g → Fin n → Fin n → ℝ)
    (ω : Fin g → ℝ) (r s : Fin n) : ℝ := ∑ i : Fin g, ω i * x i r s

private noncomputable def proportionalY {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) (r s : Fin n) (i : Fin g) : ℝ :=
  if groupWeight x ω r s = 0 then 0 else (C r s / groupWeight x ω r s) * (ω i * x i r s)

private noncomputable def assignUpperY {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) (i : Fin g) (r s : Fin n) : ℝ :=
  if C r s ≤ groupWeight x ω r s then proportionalY C x ω r s i else ω i - proportionalY C x ω s r i

private lemma optimalY_lt {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) (i : Fin g) {r s : Fin n} (hrs : r < s) :
    optimalY C x ω i r s = assignUpperY C x ω i r s := by
  rw [optimalY_def]; dsimp only [assignUpperY, proportionalY, groupWeight]
  simp only [hrs, ↓reduceIte]; rfl

private lemma optimalY_gt {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) (i : Fin g) {r s : Fin n} (hrs : r < s) :
    optimalY C x ω i s r = ω i - assignUpperY C x ω i r s := by
  rw [optimalY_def]; dsimp only [assignUpperY, proportionalY, groupWeight]
  simp only [hrs, not_lt_of_gt hrs, ↓reduceIte]; rfl

private lemma groupWeight_add_symm {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (hω : IsSimplexWeight ω) {a b : Fin n} (hsum : ∀ i : Fin g, x i a b + x i b a = 1) :
    groupWeight x ω a b + groupWeight x ω b a = 1 := by
  dsimp only [groupWeight]; rw [← Finset.sum_add_distrib]
  calc
    ∑ i : Fin g, (ω i * x i a b + ω i * x i b a) = ∑ i : Fin g, ω i * (x i a b + x i b a) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin g, ω i := Finset.sum_congr rfl fun i _ ↦ by rw [hsum i, mul_one]
    _ = 1 := hω.sum_eq_one

private lemma proportionalY_spec {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) {a b : Fin n}
    (hc0 : 0 ≤ C a b) (hc_sum : C a b + C b a = 1) (hle : C a b ≤ groupWeight x ω a b)
    (hx : ∀ i : Fin g, x i a b = 0 ∨ x i a b = 1) (hsum : ∀ i : Fin g, x i a b + x i b a = 1) :
    (∀ i : Fin g, 0 ≤ proportionalY C x ω a b i ∧ proportionalY C x ω a b i ≤ ω i) ∧
    (∑ i : Fin g, proportionalY C x ω a b i = C a b) ∧
    (∑ i : Fin g, x i a b * proportionalY C x ω a b i = min (C a b) (groupWeight x ω a b)) ∧
    (∑ i : Fin g, x i b a * (ω i - proportionalY C x ω a b i) =
      min (C b a) (groupWeight x ω b a)) := by
  have hW0 : 0 ≤ groupWeight x ω a b := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hω.nonneg i) (by rcases hx i with h | h <;> linarith)
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [proportionalY]; split_ifs with hW
    · exact ⟨le_rfl, hω.nonneg i⟩
    · have hWp : 0 < groupWeight x ω a b := lt_of_le_of_ne hW0 (Ne.symm hW)
      have hx0 : 0 ≤ x i a b := by rcases hx i with h | h <;> linarith
      have hx1 : x i a b ≤ 1 := by rcases hx i with h | h <;> linarith
      refine ⟨mul_nonneg (div_nonneg hc0 hWp.le) (mul_nonneg (hω.nonneg i) hx0), ?_⟩
      calc
        (C a b / groupWeight x ω a b) * (ω i * x i a b) ≤ 1 * (ω i * x i a b) :=
          mul_le_mul_of_nonneg_right ((div_le_one hWp).mpr hle) (mul_nonneg (hω.nonneg i) hx0)
        _ ≤ ω i := by rw [one_mul]; exact mul_le_of_le_one_right (hω.nonneg i) hx1
  · dsimp only [proportionalY]; split_ifs with hW
    · rw [hW] at hle; simp; linarith
    · rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ hW
  · rw [min_eq_left hle]; dsimp only [proportionalY]; split_ifs with hW
    · rw [hW] at hle; simp; linarith
    · have hcongr : (∑ i : Fin g, x i a b * ((C a b / groupWeight x ω a b) * (ω i * x i a b))) =
          (C a b / groupWeight x ω a b) * groupWeight x ω a b := by
        dsimp only [groupWeight]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hx i with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hcongr, div_mul_cancel₀ _ hW]
  · have hW_sum := groupWeight_add_symm hω hsum
    rw [min_eq_right (by linarith)]
    change (∑ i : Fin g, x i b a * (ω i - proportionalY C x ω a b i)) = ∑ i : Fin g, ω i * x i b a
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz : x i b a * proportionalY C x ω a b i = 0 := by
      dsimp only [proportionalY]; split_ifs with hW
      · ring
      · rcases hx i with h0 | h1
        · simp [h0]
        · have hba : x i b a = 0 := by linarith [hsum i]
          simp [hba]
    linarith [show x i b a * (ω i - proportionalY C x ω a b i) =
      ω i * x i b a - x i b a * proportionalY C x ω a b i by ring]

private lemma assignUpperY_spec {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {x : Fin g → Fin n → Fin n → ℝ}
    (hx : ∀ i : Fin g, IsLOPBinaryOrder (x i)) {ω : Fin g → ℝ} (hω : IsSimplexWeight ω)
    {r s : Fin n} (hrs : r < s) :
    (∀ i : Fin g, 0 ≤ assignUpperY C x ω i r s ∧ assignUpperY C x ω i r s ≤ ω i) ∧
    (∑ i : Fin g, assignUpperY C x ω i r s = C r s) ∧
    (∑ i : Fin g, x i r s * assignUpperY C x ω i r s = min (C r s) (groupWeight x ω r s)) ∧
    (∑ i : Fin g, x i s r * (ω i - assignUpperY C x ω i r s) =
      min (C s r) (groupWeight x ω s r)) := by
  have hW_sum := groupWeight_add_symm hω fun i ↦ (hx i).add_symm hrs.ne
  dsimp only [assignUpperY]
  by_cases hle : C r s ≤ groupWeight x ω r s
  · simp only [hle, ↓reduceIte]
    exact proportionalY_spec hω (hC.nonneg hrs.ne) (hC.add_symm hrs.ne) hle
      (fun i ↦ (hx i).zero_or_one hrs.ne) (fun i ↦ (hx i).add_symm hrs.ne)
  · have hle_sr : C s r ≤ groupWeight x ω s r := by linarith [hC.add_symm hrs.ne, hW_sum]
    obtain ⟨hbox, hsum_sr, hm_sr, hm_rs⟩ := proportionalY_spec hω (hC.nonneg hrs.ne.symm)
      (hC.add_symm hrs.ne.symm) hle_sr (fun i ↦ (hx i).zero_or_one hrs.ne.symm)
      (fun i ↦ (hx i).add_symm hrs.ne.symm)
    simp only [hle, ↓reduceIte, sub_sub_cancel]
    refine ⟨fun i ↦ ⟨by linarith [(hbox i).2], by linarith [(hbox i).1]⟩, ?_, hm_rs, hm_sr⟩
    rw [Finset.sum_sub_distrib, hω.sum_eq_one, hsum_sr]; linarith [hC.add_symm hrs.ne]

/-- Assigning `y := optimalY C x ω` yields a feasible extended-formulation solution. -/
theorem isExtendedMLOPFeasible_optimalY {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {x : Fin g → Fin n → Fin n → ℝ}
    (hx : ∀ i : Fin g, IsLOPBinaryOrder (x i)) {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) :
    IsExtendedMLOPFeasible C ⟨x, optimalY C x ω, ω⟩ := by
  rw [isExtendedMLOPFeasible_iff]
  refine ⟨hx, ?_, ?_, ?_, hω.nonneg⟩
  · intro r s hrs
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · simp_rw [optimalY_lt C x ω _ hlt]; exact (assignUpperY_spec hC hx hω hlt).2.1
    · simp_rw [optimalY_gt C x ω _ hgt, Finset.sum_sub_distrib, hω.sum_eq_one,
        (assignUpperY_spec hC hx hω hgt).2.1]
      exact (hC.symm_eq_one_sub hgt.ne).symm
  · intro i r s hrs; dsimp only; rw [optimalY_lt C x ω i hrs, optimalY_gt C x ω i hrs]; ring
  · intro i r s hrs; dsimp only
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · rw [optimalY_lt C x ω i hlt]; exact (assignUpperY_spec hC hx hω hlt).1 i |>.1
    · rw [optimalY_gt C x ω i hgt]; linarith [(assignUpperY_spec hC hx hω hgt).1 i |>.2]

/-- For every off-diagonal pair `r ≠ s`, `optimalY C x ω` attains
`min (C r s) (∑ i, ω i * x i r s)`. -/
theorem sum_x_mul_optimalY_eq_min {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {x : Fin g → Fin n → Fin n → ℝ}
    (hx : ∀ i : Fin g, IsLOPBinaryOrder (x i)) {ω : Fin g → ℝ} (hω : IsSimplexWeight ω)
    {r s : Fin n} (hrs : r ≠ s) :
    ∑ i : Fin g, x i r s * optimalY C x ω i r s = min (C r s) (∑ i : Fin g, ω i * x i r s) := by
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · simp_rw [optimalY_lt C x ω _ hlt]; exact (assignUpperY_spec hC hx hω hlt).2.2.1
  · simp_rw [optimalY_gt C x ω _ hgt]; exact (assignUpperY_spec hC hx hω hgt).2.2.2

/-- In any optimal extended-formulation solution `v`,
`∑ i, v.x i r s * v.y i r s = min (C r s) (∑ i, v.ω i * v.x i r s)` for every `r ≠ s`. -/
theorem IsExtendedMLOPOptimal.sum_x_mul_y_eq_min {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {v : ExtendedMLOPVars n g} (hv : IsExtendedMLOPOptimal C v)
    {r s : Fin n} (hrs : r ≠ s) :
    ∑ i : Fin g, v.x i r s * v.y i r s = min (C r s) (∑ i : Fin g, v.ω i * v.x i r s) := by
  have hn : 2 ≤ n := by have := r.isLt; have := s.isLt; have := Fin.val_ne_of_ne hrs; omega
  have hω : IsSimplexWeight v.ω := hv.1.isSimplexWeight hn hC
  let v' : ExtendedMLOPVars n g := ⟨v.x, optimalY C v.x v.ω, v.ω⟩
  have hobj_le := hv.2 v' (isExtendedMLOPFeasible_optimalY hC hv.1.isLOPBinaryOrder hω)
  have hle_pt : ∀ a b : Fin n, a ≠ b →
      (∑ i : Fin g, v.x i a b * v.y i a b) ≤ ∑ i : Fin g, v'.x i a b * v'.y i a b :=
    fun a b hab ↦ by
      dsimp [v']; rw [sum_x_mul_optimalY_eq_min hC hv.1.isLOPBinaryOrder hω hab]
      exact hv.1.sum_x_mul_y_le_min hab
  have hsum_le :
      (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b ↦ a ≠ b),
          ∑ i : Fin g, v'.x i a b * v'.y i a b) ≤
        ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b ↦ a ≠ b),
          ∑ i : Fin g, v.x i a b * v.y i a b := by
    simpa only [extendedMLOPObj_def, mul_comm (v.x _ _ _), mul_comm (v'.x _ _ _)] using hobj_le
  have heq := eq_of_le_of_sum_le_nested (fun a b ↦ ∑ i : Fin g, v.x i a b * v.y i a b)
    (fun a b ↦ ∑ i : Fin g, v'.x i a b * v'.y i a b) hle_pt hsum_le r s hrs
  dsimp [v'] at heq
  rw [heq]; exact sum_x_mul_optimalY_eq_min hC hv.1.isLOPBinaryOrder hω hrs

end MinStructure

/-! ### Compact formulation `\eqref{model:MLOP2}` -/

section MLOP2

/-- Feasibility predicate for the eliminated-`y` formulation: each group satisfies
`IsLOPBinaryOrder` and `ω` is a simplex weight. -/
def IsMLOP2Feasible {n g : ℕ} (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : Prop :=
  (∀ i : Fin g, IsLOPBinaryOrder (x i)) ∧ IsSimplexWeight ω

lemma isMLOP2Feasible_def {n g : ℕ} (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    IsMLOP2Feasible x ω = ((∀ i : Fin g, IsLOPBinaryOrder (x i)) ∧ IsSimplexWeight ω) := rfl
@[simp, grind =] lemma isMLOP2Feasible_iff {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ}
    {ω : Fin g → ℝ} : IsMLOP2Feasible x ω ↔
      (∀ i : Fin g, IsLOPBinaryOrder (x i)) ∧ IsSimplexWeight ω := Iff.rfl
lemma IsMLOP2Feasible.isLOPBinaryOrder {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsMLOP2Feasible x ω) (i : Fin g) : IsLOPBinaryOrder (x i) := h.1 i
lemma IsMLOP2Feasible.isSimplexWeight {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsMLOP2Feasible x ω) : IsSimplexWeight ω := h.2

/-- Objective function of the eliminated-`y` compact formulation. -/
def mlop2Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), min (C r s) (∑ i : Fin g, ω i * x i r s)

lemma mlop2Obj_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : mlop2Obj C x ω =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s),
        min (C r s) (∑ i : Fin g, ω i * x i r s) := rfl
lemma mlop2Obj_congr_offDiag {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x₁ x₂ : Fin g → Fin n → Fin n → ℝ} (ω : Fin g → ℝ)
    (hx : ∀ i : Fin g, ∀ r s : Fin n, r ≠ s → x₁ i r s = x₂ i r s) :
    mlop2Obj C x₁ ω = mlop2Obj C x₂ ω := by
  rw [mlop2Obj_def, mlop2Obj_def]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦
    by rw [Finset.sum_congr rfl fun i _ ↦ by rw [hx i r s (Finset.mem_filter.mp hs).2]]

/-- Optimality predicate for the eliminated-`y` compact formulation. -/
def IsMLOP2Optimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : Prop :=
  IsMLOP2Feasible x ω ∧ ∀ x' : Fin g → Fin n → Fin n → ℝ, ∀ ω' : Fin g → ℝ,
    IsMLOP2Feasible x' ω' → mlop2Obj C x' ω' ≤ mlop2Obj C x ω

lemma isMLOP2Optimal_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    IsMLOP2Optimal C x ω = (IsMLOP2Feasible x ω ∧ ∀ x' : Fin g → Fin n → Fin n → ℝ,
      ∀ ω' : Fin g → ℝ, IsMLOP2Feasible x' ω' → mlop2Obj C x' ω' ≤ mlop2Obj C x ω) := rfl
@[simp, grind =] lemma isMLOP2Optimal_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} :
    IsMLOP2Optimal C x ω ↔ IsMLOP2Feasible x ω ∧ ∀ x' : Fin g → Fin n → Fin n → ℝ,
      ∀ ω' : Fin g → ℝ, IsMLOP2Feasible x' ω' → mlop2Obj C x' ω' ≤ mlop2Obj C x ω := Iff.rfl

lemma bddAbove_mlop2Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      IsMLOP2Feasible x ω ∧ val = mlop2Obj C x ω} :=
  ⟨∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), C r s, by
    rintro val ⟨x, ω, _, rfl⟩; rw [mlop2Obj_def]
    exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ min_le_left _ _⟩

/-- Optimal objective value of the eliminated-`y` compact formulation. -/
noncomputable def mlop2OptVal {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
    IsMLOP2Feasible x ω ∧ val = mlop2Obj C x ω}

lemma mlop2OptVal_def {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    mlop2OptVal g C = sSup {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      IsMLOP2Feasible x ω ∧ val = mlop2Obj C x ω} := rfl

lemma mlop2Obj_le_mlop2OptVal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (h : IsMLOP2Feasible x ω) :
    mlop2Obj C x ω ≤ mlop2OptVal g C := by
  rw [mlop2OptVal_def]; exact le_csSup (bddAbove_mlop2Obj C) ⟨x, ω, h, rfl⟩

lemma IsMLOP2Optimal.mlop2Obj_eq_mlop2OptVal {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (h : IsMLOP2Optimal C x ω) :
    mlop2Obj C x ω = mlop2OptVal g C := by
  refine le_antisymm (mlop2Obj_le_mlop2OptVal C h.1) ?_
  rw [mlop2OptVal_def]
  exact csSup_le ⟨mlop2Obj C x ω, x, ω, h.1, rfl⟩
    (by rintro val ⟨x', ω', h', rfl⟩; exact h.2 x' ω' h')

lemma IsMLOPFeasible.mlopObj_le_mlop2Obj {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {sol : MLOPSolution n g} (hsol : IsMLOPFeasible C sol) :
    mlopObj sol ≤ mlop2Obj C (fun i ↦ permPrecedence (sol.σ i)) sol.ω := by
  rw [← extendedMLOPObj_toExtendedMLOPVars sol, extendedMLOPObj_def, mlop2Obj_def]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
  have hrs : r ≠ s := (Finset.mem_filter.mp hs).2
  have h := hsol.isExtendedMLOPFeasible_toExtendedMLOPVars.sum_x_mul_y_le_min hrs
  rw [show (∑ i : Fin g, sol.toExtendedMLOPVars.y i r s * sol.toExtendedMLOPVars.x i r s) =
      ∑ i : Fin g, sol.toExtendedMLOPVars.x i r s * sol.toExtendedMLOPVars.y i r s from
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
  exact h

/-- Construct an $\mathrm{MLOP}_g$ solution from a feasible eliminated-`y` pair `(x, ω)`. -/
noncomputable def IsMLOP2Feasible.toMLOPSolution {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (h : IsMLOP2Feasible x ω) :
    MLOPSolution n g where
  σ i := (h.isLOPBinaryOrder i).toPerm
  ω := ω
  latent i := if 0 < ω i then Matrix.of (fun r s ↦ if r = s then 0 else optimalY C x ω i r s / ω i)
    else uniformPrefMatrix n

/-- For normalized `C`, `h.toMLOPSolution C` is a feasible $\mathrm{MLOP}_g$ solution. -/
theorem IsMLOP2Feasible.isMLOPFeasible_toMLOPSolution {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsMLOP2Feasible x ω) : IsMLOPFeasible C (h.toMLOPSolution C) :=
  IsExtendedMLOPFeasible.isMLOPFeasible_toMLOPSolution_of_simplex
    (isExtendedMLOPFeasible_optimalY hC h.isLOPBinaryOrder h.isSimplexWeight) h.isSimplexWeight

/-- For normalized `C`, `h.toMLOPSolution C` preserves the eliminated-`y` objective value. -/
theorem IsMLOP2Feasible.mlopObj_toMLOPSolution {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsMLOP2Feasible x ω) : mlopObj (h.toMLOPSolution C) = mlop2Obj C x ω := by
  have hv : IsExtendedMLOPFeasible C ⟨x, optimalY C x ω, ω⟩ :=
    isExtendedMLOPFeasible_optimalY hC h.isLOPBinaryOrder h.isSimplexWeight
  change mlopObj hv.toMLOPSolution = mlop2Obj C x ω
  rw [hv.mlopObj_toMLOPSolution, extendedMLOPObj_mk, mlop2Obj_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  simpa [mul_comm (optimalY C x ω _ r s) (x _ r s)] using sum_x_mul_optimalY_eq_min hC
    h.isLOPBinaryOrder h.isSimplexWeight (Finset.mem_filter.mp hs).2

/-- Equivalence of optimal values between the eliminated-`y` compact formulation and
$\mathrm{MLOP}_g$ for all `n : ℕ` and `g ≥ 1`. -/
theorem mlop2OptVal_eq_mlopOptVal {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : mlop2OptVal g C = mlopOptVal g C := by
  obtain ⟨sol0, hsol0⟩ := exists_isMLOPFeasible hg hC
  let x0 : Fin g → Fin n → Fin n → ℝ := fun i ↦ permPrecedence (sol0.σ i)
  have hx0 : IsMLOP2Feasible x0 sol0.ω :=
    ⟨fun i ↦ isLOPBinaryOrder_permPrecedence (sol0.σ i), hsol0.isSimplexWeight⟩
  refine le_antisymm ?_ ?_
  · rw [mlop2OptVal_def]
    exact csSup_le ⟨mlop2Obj C x0 sol0.ω, x0, sol0.ω, hx0, rfl⟩ fun val ⟨x, ω, hf, hv⟩ ↦ hv ▸
      hf.mlopObj_toMLOPSolution hC ▸ mlopObj_le_mlopOptVal (hf.isMLOPFeasible_toMLOPSolution hC)
  · rw [mlopOptVal_def]
    exact csSup_le ⟨mlopObj sol0, sol0, hsol0, rfl⟩ fun val ⟨sol, hs, hv⟩ ↦ hv ▸
      hs.mlopObj_le_mlop2Obj.trans (mlop2Obj_le_mlop2OptVal C
        ⟨fun i ↦ isLOPBinaryOrder_permPrecedence (sol.σ i), hs.isSimplexWeight⟩)

/-- Equivalence of optimal values between the eliminated-`y` compact formulation and the extended
MIP formulation for `g ≥ 1`. -/
theorem mlop2OptVal_eq_extendedMLOPOptVal {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : mlop2OptVal g C = extendedMLOPOptVal g C := by
  rw [mlop2OptVal_eq_mlopOptVal hg hC, extendedMLOPOptVal_eq_mlopOptVal hg hC]

end MLOP2

/-! ### Pairwise min-sum identity and upper-triangular formulation `\eqref{model:MLOP3}` -/

section MLOP3

/-- Scalar identity linking paired minima to $L_1$ distances:
`min c w + min (1 - c) (1 - w) = 1 - |c - w|`. -/
theorem min_add_min_one_sub (c w : ℝ) : min c w + min (1 - c) (1 - w) = 1 - |c - w| := by
  rcases le_total c w with h | h
  · rw [min_eq_left h, min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Upper-triangular feasibility predicate for the upper-triangular and $L_1$ formulations. -/
def IsUpperMLOPFeasible {n g : ℕ} (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : Prop :=
  (∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) ∧ IsSimplexWeight ω

lemma isUpperMLOPFeasible_def {n g : ℕ} (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    IsUpperMLOPFeasible x ω = ((∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) ∧ IsSimplexWeight ω) :=
  rfl
@[simp, grind =] lemma isUpperMLOPFeasible_iff {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ}
    {ω : Fin g → ℝ} : IsUpperMLOPFeasible x ω ↔
      (∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) ∧ IsSimplexWeight ω := Iff.rfl
lemma IsUpperMLOPFeasible.isUpperLOPBinaryOrder {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ}
    {ω : Fin g → ℝ} (h : IsUpperMLOPFeasible x ω) (i : Fin g) : IsUpperLOPBinaryOrder (x i) := h.1 i
lemma IsUpperMLOPFeasible.isSimplexWeight {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsUpperMLOPFeasible x ω) : IsSimplexWeight ω := h.2
lemma IsMLOP2Feasible.toUpper {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsMLOP2Feasible x ω) : IsUpperMLOPFeasible x ω :=
  ⟨fun i ↦ (h.isLOPBinaryOrder i).toUpper, h.isSimplexWeight⟩
lemma IsUpperMLOPFeasible.toMLOP2 {n g : ℕ} {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsUpperMLOPFeasible x ω) : IsMLOP2Feasible (fun i ↦ upperToFullOrder (x i)) ω :=
  ⟨fun i ↦ isLOPBinaryOrder_upperToFullOrder (h.isUpperLOPBinaryOrder i), h.isSimplexWeight⟩

/-- Objective function of the upper-triangular compact formulation. -/
def mlop3Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
    (1 - |C r s - ∑ i : Fin g, ω i * x i r s|)

lemma mlop3Obj_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : mlop3Obj C x ω =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
        (1 - |C r s - ∑ i : Fin g, ω i * x i r s|) := rfl

lemma mlop3Obj_congr_upper {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x₁ x₂ : Fin g → Fin n → Fin n → ℝ} (ω : Fin g → ℝ)
    (hx : ∀ i : Fin g, ∀ r s : Fin n, r < s → x₁ i r s = x₂ i r s) :
    mlop3Obj C x₁ ω = mlop3Obj C x₂ ω := by
  rw [mlop3Obj_def, mlop3Obj_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hx i r s (Finset.mem_filter.mp hs).2]]

/-- Exact equality between `mlop2Obj` and `mlop3Obj` for binary linear orders `x` and simplex
weights `ω`. -/
theorem mlop2Obj_eq_mlop3Obj {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {x : Fin g → Fin n → Fin n → ℝ}
    (hx : ∀ i : Fin g, IsLOPBinaryOrder (x i)) {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) :
    mlop2Obj C x ω = mlop3Obj C x ω := by
  rw [mlop2Obj_def, mlop3Obj_def,
    sum_offDiag_eq_sum_upperPairs (fun r s ↦ min (C r s) (∑ i : Fin g, ω i * x i r s))]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hrs : r < s := (Finset.mem_filter.mp hs).2
  have hwsr : (∑ i : Fin g, ω i * x i s r) = 1 - ∑ i : Fin g, ω i * x i r s := by
    have hsum : groupWeight x ω r s + groupWeight x ω s r = 1 :=
      groupWeight_add_symm hω fun i ↦ (hx i).add_symm hrs.ne
    linarith [show groupWeight x ω r s = ∑ i : Fin g, ω i * x i r s from rfl,
      show groupWeight x ω s r = ∑ i : Fin g, ω i * x i s r from rfl]
  rw [hC.symm_eq_one_sub hrs.ne, hwsr]
  exact min_add_min_one_sub (C r s) (∑ i : Fin g, ω i * x i r s)

lemma mlop3Obj_le_choose_two {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : mlop3Obj C x ω ≤ (n.choose 2 : ℝ) := by
  rw [mlop3Obj_def, ← sum_upperPairs_one n]
  exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ by
    linarith [abs_nonneg (C r s - ∑ i : Fin g, ω i * x i r s)]

private lemma abs_sub_mixture_le_one {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsUpperMLOPFeasible x ω) {r s : Fin n} (hrs : r < s) :
    |C r s - ∑ i : Fin g, ω i * x i r s| ≤ 1 := by
  have hC0 := hC.nonneg hrs.ne; have hC1 := hC.le_one hrs.ne
  have hw0 : 0 ≤ ∑ i : Fin g, ω i * x i r s := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (h.isSimplexWeight.nonneg i)
      (by rcases (h.isUpperLOPBinaryOrder i).2.2 r s hrs with h0 | h1 <;> linarith)
  have hw1 : ∑ i : Fin g, ω i * x i r s ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (h.isSimplexWeight.nonneg i)
      (by rcases (h.isUpperLOPBinaryOrder i).2.2 r s hrs with h0 | h1 <;> linarith)).trans_eq
      h.isSimplexWeight.sum_eq_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma mlop3Obj_nonneg {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C)
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (h : IsUpperMLOPFeasible x ω) :
    0 ≤ mlop3Obj C x ω := by
  rw [mlop3Obj_def]
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s hs ↦
    by linarith [abs_sub_mixture_le_one hC h (Finset.mem_filter.mp hs).2]

lemma bddAbove_mlop3Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      IsUpperMLOPFeasible x ω ∧ val = mlop3Obj C x ω} :=
  ⟨(n.choose 2 : ℝ), by rintro val ⟨x, ω, _, rfl⟩; exact mlop3Obj_le_choose_two C x ω⟩

/-- Optimal objective value of the upper-triangular compact formulation. -/
noncomputable def mlop3OptVal {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
    IsUpperMLOPFeasible x ω ∧ val = mlop3Obj C x ω}

lemma mlop3OptVal_def {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    mlop3OptVal g C = sSup {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      IsUpperMLOPFeasible x ω ∧ val = mlop3Obj C x ω} := rfl

lemma mlop3Obj_le_mlop3OptVal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (h : IsUpperMLOPFeasible x ω) :
    mlop3Obj C x ω ≤ mlop3OptVal g C := by
  rw [mlop3OptVal_def]; exact le_csSup (bddAbove_mlop3Obj C) ⟨x, ω, h, rfl⟩

/-- Equivalence of optimal values between the upper-triangular and eliminated-`y` compact
formulations for `g ≥ 1`. -/
theorem mlop3OptVal_eq_mlop2OptVal {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : mlop3OptVal g C = mlop2OptVal g C := by
  obtain ⟨sol0, hsol0⟩ := exists_isMLOPFeasible hg hC
  let x0 : Fin g → Fin n → Fin n → ℝ := fun i ↦ permPrecedence (sol0.σ i)
  have h20 : IsMLOP2Feasible x0 sol0.ω :=
    ⟨fun i ↦ isLOPBinaryOrder_permPrecedence (sol0.σ i), hsol0.isSimplexWeight⟩
  refine le_antisymm ?_ ?_
  · rw [mlop3OptVal_def]
    refine csSup_le ⟨mlop3Obj C x0 sol0.ω, x0, sol0.ω, h20.toUpper, rfl⟩ fun val ⟨x, ω, hf, hv⟩ ↦ ?_
    rw [hv, mlop3Obj_congr_upper C ω fun i r s hrs ↦ (upperToFullOrder_of_lt (x i) hrs).symm,
      ← mlop2Obj_eq_mlop3Obj hC hf.toMLOP2.isLOPBinaryOrder hf.isSimplexWeight]
    exact mlop2Obj_le_mlop2OptVal C hf.toMLOP2
  · rw [mlop2OptVal_def]
    refine csSup_le ⟨mlop2Obj C x0 sol0.ω, x0, sol0.ω, h20, rfl⟩ fun val ⟨x, ω, hf, hv⟩ ↦ ?_
    rw [hv, mlop2Obj_eq_mlop3Obj hC hf.isLOPBinaryOrder hf.isSimplexWeight]
    exact mlop3Obj_le_mlop3OptVal C hf.toUpper

/-- Equivalence of optimal values between the upper-triangular compact formulation and
$\mathrm{MLOP}_g$ for `g ≥ 1`. -/
theorem mlop3OptVal_eq_mlopOptVal {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : mlop3OptVal g C = mlopOptVal g C := by
  rw [mlop3OptVal_eq_mlop2OptVal hg hC, mlop2OptVal_eq_mlopOptVal hg hC]

end MLOP3

/-! ### $L_1$-distance formulation `\eqref{model:MLOP_L1}` and attainment of optima -/

section MLOPL1

/-- Upper-triangular $L_1$-discrepancy objective function. -/
def mlopL1Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), |C r s - ∑ i : Fin g, ω i * x i r s|

lemma mlopL1Obj_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : mlopL1Obj C x ω =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
        |C r s - ∑ i : Fin g, ω i * x i r s| := rfl

lemma mlopL1Obj_congr_upper {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x₁ x₂ : Fin g → Fin n → Fin n → ℝ} (ω : Fin g → ℝ)
    (hx : ∀ i : Fin g, ∀ r s : Fin n, r < s → x₁ i r s = x₂ i r s) :
    mlopL1Obj C x₁ ω = mlopL1Obj C x₂ ω := by
  rw [mlopL1Obj_def, mlopL1Obj_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hx i r s (Finset.mem_filter.mp hs).2]]

lemma mlopL1Obj_nonneg {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : 0 ≤ mlopL1Obj C x ω := by
  rw [mlopL1Obj_def]; exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg _

lemma mlopL1Obj_le_choose_two {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ}
    (h : IsUpperMLOPFeasible x ω) : mlopL1Obj C x ω ≤ (n.choose 2 : ℝ) := by
  rw [mlopL1Obj_def, ← sum_upperPairs_one n]
  exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦
    abs_sub_mixture_le_one hC h (Finset.mem_filter.mp hs).2

/-- Exact complement relation: `mlop3Obj C x ω = (n.choose 2 : ℝ) - mlopL1Obj C x ω`. -/
theorem mlop3Obj_eq_choose_two_sub_mlopL1Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    mlop3Obj C x ω = (n.choose 2 : ℝ) - mlopL1Obj C x ω := by
  rw [mlop3Obj_def, mlopL1Obj_def]
  simp_rw [show ∀ r : Fin n,
      (∑ s ∈ Finset.univ.filter (fun s ↦ r < s), (1 - |C r s - ∑ i : Fin g, ω i * x i r s|)) =
        (∑ _s ∈ Finset.univ.filter (fun s ↦ r < s), (1 : ℝ)) -
          ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), |C r s - ∑ i : Fin g, ω i * x i r s|
    from fun r ↦ by rw [Finset.sum_sub_distrib]]
  rw [Finset.sum_sub_distrib, sum_upperPairs_one]

lemma bddBelow_mlopL1Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      IsUpperMLOPFeasible x ω ∧ val = mlopL1Obj C x ω} :=
  ⟨0, by rintro val ⟨x, ω, _, rfl⟩; exact mlopL1Obj_nonneg C x ω⟩

/-- Optimal objective value of the upper-triangular $L_1$-minimization formulation. -/
noncomputable def mlopL1OptVal {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
    IsUpperMLOPFeasible x ω ∧ val = mlopL1Obj C x ω}

lemma mlopL1OptVal_def {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    mlopL1OptVal g C = sInf {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      IsUpperMLOPFeasible x ω ∧ val = mlopL1Obj C x ω} := rfl
lemma mlopL1OptVal_le_mlopL1Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (h : IsUpperMLOPFeasible x ω) :
    mlopL1OptVal g C ≤ mlopL1Obj C x ω := by
  rw [mlopL1OptVal_def]; exact csInf_le (bddBelow_mlopL1Obj C) ⟨x, ω, h, rfl⟩

private lemma isCompact_simplexSet (g : ℕ) : IsCompact {ω : Fin g → ℝ | IsSimplexWeight ω} := by
  have heq : {ω : Fin g → ℝ | IsSimplexWeight ω} =
      (Set.univ.pi fun _ : Fin g ↦ Set.Icc (0 : ℝ) 1) ∩ {ω : Fin g → ℝ | ∑ i : Fin g, ω i = 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, isSimplexWeight_iff, Set.mem_inter_iff, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc, true_implies]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ ⟨h0 i, IsSimplexWeight.le_one ⟨h0, h1⟩ i⟩, h1⟩,
      fun ⟨h01, h1⟩ ↦ ⟨fun i ↦ (h01 i).1, h1⟩⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const)

private lemma simplexSet_nonempty {g : ℕ} (hg : 1 ≤ g) :
    ({ω : Fin g → ℝ | IsSimplexWeight ω}).Nonempty :=
  ⟨fun i ↦ if i = ⟨0, by omega⟩ then 1 else 0,
    fun i ↦ by dsimp; split_ifs <;> norm_num, by simp [Finset.sum_ite_eq']⟩

private lemma continuous_mlopL1Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin g → Equiv.Perm (Fin n)) :
    Continuous (fun ω : Fin g → ℝ ↦ mlopL1Obj C (fun i ↦ permPrecedence (σ i)) ω) := by
  simp_rw [mlopL1Obj_def]
  exact continuous_finsetSum Finset.univ fun r _ ↦ continuous_finsetSum _ fun s _ ↦
    (continuous_const.sub (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul continuous_const)).abs

private lemma continuous_mlop2Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin g → Equiv.Perm (Fin n)) :
    Continuous (fun ω : Fin g → ℝ ↦ mlop2Obj C (fun i ↦ permPrecedence (σ i)) ω) := by
  simp_rw [mlop2Obj_def]
  exact continuous_finsetSum Finset.univ fun r _ ↦ continuous_finsetSum _ fun s _ ↦
    continuous_const.min (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul continuous_const)

/-- For every `g ≥ 1`, `mlopL1OptVal g C` is attained by a feasible upper-triangular pair. -/
theorem exists_isUpperMLOPFeasible_mlopL1Obj_eq_mlopL1OptVal {n g : ℕ} (hg : 1 ≤ g)
    (C : Matrix (Fin n) (Fin n) ℝ) : ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      IsUpperMLOPFeasible x ω ∧ mlopL1Obj C x ω = mlopL1OptVal g C := by
  classical
  let Δ : Set (Fin g → ℝ) := {ω : Fin g → ℝ | IsSimplexWeight ω}
  let bestω : (Fin g → Equiv.Perm (Fin n)) → (Fin g → ℝ) := fun σ ↦ Classical.choose
    ((isCompact_simplexSet g).exists_isMinOn (simplexSet_nonempty hg)
      (continuous_mlopL1Obj C σ).continuousOn)
  have hbestω : ∀ σ, bestω σ ∈ Δ ∧
      IsMinOn (fun ω ↦ mlopL1Obj C (fun i ↦ permPrecedence (σ i)) ω) Δ (bestω σ) := fun σ ↦
    Classical.choose_spec ((isCompact_simplexSet g).exists_isMinOn (simplexSet_nonempty hg)
      (continuous_mlopL1Obj C σ).continuousOn)
  obtain ⟨σstar, _, hσstar⟩ := Finset.exists_min_image Finset.univ
    (fun σ ↦ mlopL1Obj C (fun i ↦ permPrecedence (σ i)) (bestω σ))
    ⟨fun _ ↦ Equiv.refl (Fin n), Finset.mem_univ _⟩
  let xstar : Fin g → Fin n → Fin n → ℝ := fun i ↦ permPrecedence (σstar i)
  have hfeas : IsUpperMLOPFeasible xstar (bestω σstar) :=
    ⟨fun i ↦ isUpperLOPBinaryOrder_permPrecedence (σstar i), (hbestω σstar).1⟩
  refine ⟨xstar, bestω σstar, hfeas, le_antisymm ?_ (mlopL1OptVal_le_mlopL1Obj C hfeas)⟩
  rw [mlopL1OptVal_def]
  refine le_csInf ⟨mlopL1Obj C xstar (bestω σstar), xstar, bestω σstar, hfeas, rfl⟩ ?_
  rintro val ⟨x, ω, hxω, rfl⟩
  let σ : Fin g → Equiv.Perm (Fin n) := fun i ↦ (hxω.isUpperLOPBinaryOrder i).toPerm
  rw [mlopL1Obj_congr_upper C ω fun i r s hrs ↦
    ((hxω.isUpperLOPBinaryOrder i).permPrecedence_toPerm hrs).symm]
  exact (hσstar σ (Finset.mem_univ σ)).trans ((hbestω σ).2 hxω.isSimplexWeight)

/-- Exact complementarity between `mlopOptVal g C` and `mlopL1OptVal g C` for `g ≥ 1`. -/
theorem mlopOptVal_eq_choose_two_sub_mlopL1OptVal {n g : ℕ} (hg : 1 ≤ g)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) :
    mlopOptVal g C = (n.choose 2 : ℝ) - mlopL1OptVal g C := by
  rw [← mlop3OptVal_eq_mlopOptVal hg hC]
  obtain ⟨xstar, ωstar, hfeas, hmin⟩ := exists_isUpperMLOPFeasible_mlopL1Obj_eq_mlopL1OptVal hg C
  refine le_antisymm ?_ ?_
  · rw [mlop3OptVal_def]
    refine csSup_le ⟨mlop3Obj C xstar ωstar, xstar, ωstar, hfeas, rfl⟩ fun val ⟨x, ω, h, hv⟩ ↦ ?_
    rw [hv, mlop3Obj_eq_choose_two_sub_mlopL1Obj]; linarith [mlopL1OptVal_le_mlopL1Obj C h]
  · rw [← hmin, ← mlop3Obj_eq_choose_two_sub_mlopL1Obj]; exact mlop3Obj_le_mlop3OptVal C hfeas

/-- For every `g ≥ 1`, the eliminated-`y` compact formulation attains its optimal value. -/
theorem exists_isMLOP2Optimal {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ), IsMLOP2Optimal C x ω := by
  classical
  let Δ : Set (Fin g → ℝ) := {ω : Fin g → ℝ | IsSimplexWeight ω}
  let bestω : (Fin g → Equiv.Perm (Fin n)) → (Fin g → ℝ) := fun σ ↦ Classical.choose
    ((isCompact_simplexSet g).exists_isMaxOn (simplexSet_nonempty hg)
      (continuous_mlop2Obj C σ).continuousOn)
  have hbestω : ∀ σ, bestω σ ∈ Δ ∧
      IsMaxOn (fun ω ↦ mlop2Obj C (fun i ↦ permPrecedence (σ i)) ω) Δ (bestω σ) := fun σ ↦
    Classical.choose_spec ((isCompact_simplexSet g).exists_isMaxOn (simplexSet_nonempty hg)
      (continuous_mlop2Obj C σ).continuousOn)
  obtain ⟨σstar, _, hσstar⟩ := Finset.exists_max_image Finset.univ
    (fun σ ↦ mlop2Obj C (fun i ↦ permPrecedence (σ i)) (bestω σ))
    ⟨fun _ ↦ Equiv.refl (Fin n), Finset.mem_univ _⟩
  refine ⟨fun i ↦ permPrecedence (σstar i), bestω σstar,
    ⟨fun i ↦ isLOPBinaryOrder_permPrecedence (σstar i), (hbestω σstar).1⟩, fun x' ω' hf' ↦ ?_⟩
  let σ' : Fin g → Equiv.Perm (Fin n) := fun i ↦ (hf'.isLOPBinaryOrder i).toPerm
  rw [mlop2Obj_congr_offDiag C ω' fun i r s hrs ↦
    ((hf'.isLOPBinaryOrder i).permPrecedence_toPerm hrs).symm]
  exact ((hbestω σ').2 hf'.isSimplexWeight).trans (hσstar σ' (Finset.mem_univ σ'))

/-- For every `g ≥ 1` and normalized `C`, the extended MIP formulation attains its optimum. -/
theorem exists_isExtendedMLOPOptimal {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : ∃ v : ExtendedMLOPVars n g, IsExtendedMLOPOptimal C v := by
  obtain ⟨x, ω, hopt⟩ := exists_isMLOP2Optimal hg C
  let v : ExtendedMLOPVars n g := ⟨x, optimalY C x ω, ω⟩
  have hv_obj : extendedMLOPObj v = mlop2Obj C x ω := by
    rw [extendedMLOPObj_mk, mlop2Obj_def]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    simpa [mul_comm (optimalY C x ω _ r s) (x _ r s)] using sum_x_mul_optimalY_eq_min hC
      hopt.1.isLOPBinaryOrder hopt.1.isSimplexWeight (Finset.mem_filter.mp hs).2
  refine ⟨v, isExtendedMLOPFeasible_optimalY hC hopt.1.isLOPBinaryOrder hopt.1.isSimplexWeight,
    fun v' hv' ↦ ?_⟩
  rw [hv_obj, hopt.mlop2Obj_eq_mlop2OptVal, mlop2OptVal_eq_extendedMLOPOptVal hg hC]
  exact extendedMLOPObj_le_extendedMLOPOptVal hv'

/-- For every `g ≥ 1` and normalized `C`, $\mathrm{MLOP}_g$ attains its optimum. -/
theorem exists_isMLOPOptimal {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : ∃ sol : MLOPSolution n g, IsMLOPOptimal C sol := by
  obtain ⟨x, ω, hopt⟩ := exists_isMLOP2Optimal hg C
  refine ⟨hopt.1.toMLOPSolution C, hopt.1.isMLOPFeasible_toMLOPSolution hC, fun sol' hsol' ↦ ?_⟩
  rw [hopt.1.mlopObj_toMLOPSolution hC, hopt.mlop2Obj_eq_mlop2OptVal,
    mlop2OptVal_eq_mlopOptVal hg hC]
  exact mlopObj_le_mlopOptVal hsol'

end MLOPL1

/-! ### Linearized MILP formulation `\eqref{model:MLOP4}` -/

section MILP4

/-- Candidate decision variables `(x, ω, u, v)` for the linearized MILP formulation. -/
@[ext]
structure MILP4Vars (n g : ℕ) where
  /-- Upper-triangular binary precedence variables `x i r s` (`r < s`). -/
  x : Fin g → Fin n → Fin n → ℝ
  /-- Mixture weights `ω i` for each group `i`. -/
  ω : Fin g → ℝ
  /-- McCormick linearization variables `u i r s` representing `ω i * x i r s` (`r < s`). -/
  u : Fin g → Fin n → Fin n → ℝ
  /-- Epigraph variables `v r s` bounding `|C r s - ∑ i, u i r s|` (`r < s`). -/
  v : Fin n → Fin n → ℝ

/-- Feasibility predicate for the linearized MILP formulation, combining upper-triangular binary
linear order constraints, simplex weights, McCormick linearization inequalities, and $L_1$
epigraph constraints. -/
def IsMILP4Feasible {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (vars : MILP4Vars n g) : Prop :=
  (∀ i : Fin g, IsUpperLOPBinaryOrder (vars.x i)) ∧ IsSimplexWeight vars.ω ∧
  (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.u i r s ≤ vars.ω i) ∧
  (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.u i r s ≤ vars.x i r s) ∧
  (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.ω i + vars.x i r s - 1 ≤ vars.u i r s) ∧
  (∀ i : Fin g, ∀ r s : Fin n, r < s → 0 ≤ vars.u i r s) ∧
  (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, vars.u i r s ≤ vars.v r s) ∧
  (∀ r s : Fin n, r < s → (∑ i : Fin g, vars.u i r s) - C r s ≤ vars.v r s)

lemma isMILP4Feasible_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (vars : MILP4Vars n g) :
    IsMILP4Feasible C vars = ((∀ i : Fin g, IsUpperLOPBinaryOrder (vars.x i)) ∧
      IsSimplexWeight vars.ω ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.u i r s ≤ vars.ω i) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.u i r s ≤ vars.x i r s) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.ω i + vars.x i r s - 1 ≤ vars.u i r s) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → 0 ≤ vars.u i r s) ∧
      (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, vars.u i r s ≤ vars.v r s) ∧
      (∀ r s : Fin n, r < s → (∑ i : Fin g, vars.u i r s) - C r s ≤ vars.v r s)) := rfl

@[simp, grind =] lemma isMILP4Feasible_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} : IsMILP4Feasible C vars ↔
      (∀ i : Fin g, IsUpperLOPBinaryOrder (vars.x i)) ∧ IsSimplexWeight vars.ω ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.u i r s ≤ vars.ω i) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.u i r s ≤ vars.x i r s) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → vars.ω i + vars.x i r s - 1 ≤ vars.u i r s) ∧
      (∀ i : Fin g, ∀ r s : Fin n, r < s → 0 ≤ vars.u i r s) ∧
      (∀ r s : Fin n, r < s → C r s - ∑ i : Fin g, vars.u i r s ≤ vars.v r s) ∧
      (∀ r s : Fin n, r < s → (∑ i : Fin g, vars.u i r s) - C r s ≤ vars.v r s) := Iff.rfl

lemma IsMILP4Feasible.isUpperMLOPFeasible {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} (h : IsMILP4Feasible C vars) : IsUpperMLOPFeasible vars.x vars.ω :=
  ⟨h.1, h.2.1⟩

/-- Objective function of the linearized MILP formulation. -/
def milp4Obj {n g : ℕ} (vars : MILP4Vars n g) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), vars.v r s

lemma milp4Obj_def {n g : ℕ} (vars : MILP4Vars n g) :
    milp4Obj vars = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), vars.v r s := rfl
@[simp] lemma milp4Obj_mk {n g : ℕ} (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ)
    (u : Fin g → Fin n → Fin n → ℝ) (v : Fin n → Fin n → ℝ) :
    milp4Obj ⟨x, ω, u, v⟩ = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), v r s := rfl

/-- Exact McCormick linearization equivalence for `x ∈ {0, 1}` and `ω ∈ [0, 1]`. -/
theorem mccormick_iff_eq_mul {ω x u : ℝ} (hx : x = 0 ∨ x = 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (u ≤ ω ∧ u ≤ x ∧ ω + x - 1 ≤ u ∧ 0 ≤ u) ↔ u = ω * x := by
  rcases hx with rfl | rfl <;> constructor <;> intro h
  · linarith
  · subst h; simp only [mul_zero]; exact ⟨hω0, le_rfl, by linarith, le_rfl⟩
  · linarith
  · subst h; simp only [mul_one]; exact ⟨le_rfl, hω1, by linarith, hω0⟩

/-- In any feasible linearized MILP solution, `u i r s = ω i * x i r s` for `r < s`. -/
theorem IsMILP4Feasible.u_eq_mul {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} (h : IsMILP4Feasible C vars) (i : Fin g) {r s : Fin n} (hrs : r < s) :
    vars.u i r s = vars.ω i * vars.x i r s :=
  (mccormick_iff_eq_mul ((h.1 i).2.2 r s hrs) (h.2.1.nonneg i) (h.2.1.le_one i)).mp
    ⟨h.2.2.1 i r s hrs, h.2.2.2.1 i r s hrs, h.2.2.2.2.1 i r s hrs, h.2.2.2.2.2.1 i r s hrs⟩

lemma IsMILP4Feasible.abs_le_v {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} (h : IsMILP4Feasible C vars) {r s : Fin n} (hrs : r < s) :
    |C r s - ∑ i : Fin g, vars.ω i * vars.x i r s| ≤ vars.v r s := by
  have hsum : ∑ i : Fin g, vars.u i r s = ∑ i : Fin g, vars.ω i * vars.x i r s :=
    Finset.sum_congr rfl fun i _ ↦ h.u_eq_mul i hrs
  have h1 := h.2.2.2.2.2.2.1 r s hrs; have h2 := h.2.2.2.2.2.2.2 r s hrs
  rw [hsum] at h1 h2; exact abs_le.mpr ⟨by linarith, h1⟩

lemma IsMILP4Feasible.mlopL1Obj_le_milp4Obj {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} (h : IsMILP4Feasible C vars) :
    mlopL1Obj C vars.x vars.ω ≤ milp4Obj vars := by
  rw [mlopL1Obj_def, milp4Obj_def]
  exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦
    h.abs_le_v (Finset.mem_filter.mp hs).2

lemma IsMILP4Feasible.milp4Obj_nonneg {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} (h : IsMILP4Feasible C vars) : 0 ≤ milp4Obj vars :=
  (mlopL1Obj_nonneg C vars.x vars.ω).trans h.mlopL1Obj_le_milp4Obj
lemma bddBelow_milp4Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (milp4Obj '' {vars : MILP4Vars n g | IsMILP4Feasible C vars}) :=
  ⟨0, by rintro val ⟨vars, hvars, rfl⟩; exact hvars.milp4Obj_nonneg⟩

/-- Optimality predicate for the linearized MILP formulation. -/
def IsMILP4Optimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (vars : MILP4Vars n g) : Prop :=
  IsMILP4Feasible C vars ∧
  ∀ vars' : MILP4Vars n g, IsMILP4Feasible C vars' → milp4Obj vars ≤ milp4Obj vars'

lemma isMILP4Optimal_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (vars : MILP4Vars n g) :
    IsMILP4Optimal C vars = (IsMILP4Feasible C vars ∧
      ∀ vars' : MILP4Vars n g, IsMILP4Feasible C vars' → milp4Obj vars ≤ milp4Obj vars') := rfl
@[simp, grind =] lemma isMILP4Optimal_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} : IsMILP4Optimal C vars ↔ IsMILP4Feasible C vars ∧
      ∀ vars' : MILP4Vars n g, IsMILP4Feasible C vars' → milp4Obj vars ≤ milp4Obj vars' := Iff.rfl

/-- Optimal objective value of the linearized MILP formulation. -/
noncomputable def milp4OptVal {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (milp4Obj '' {vars : MILP4Vars n g | IsMILP4Feasible C vars})

lemma milp4OptVal_def {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    milp4OptVal g C = sInf (milp4Obj '' {vars : MILP4Vars n g | IsMILP4Feasible C vars}) := rfl
lemma milp4OptVal_le_milp4Obj {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} (h : IsMILP4Feasible C vars) : milp4OptVal g C ≤ milp4Obj vars := by
  rw [milp4OptVal_def]; exact csInf_le (bddBelow_milp4Obj C) ⟨vars, h, rfl⟩
lemma IsMILP4Optimal.milp4Obj_eq_milp4OptVal {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {vars : MILP4Vars n g} (h : IsMILP4Optimal C vars) : milp4Obj vars = milp4OptVal g C := by
  refine le_antisymm ?_ (milp4OptVal_le_milp4Obj h.1)
  rw [milp4OptVal_def]
  exact le_csInf ⟨milp4Obj vars, vars, h.1, rfl⟩ fun val ⟨vars', h', hv⟩ ↦ hv ▸ h.2 vars' h'

/-- Canonical lift of `(x, ω)` into `MILP4Vars n g`. -/
def toMILP4Vars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : MILP4Vars n g where
  x := x; ω := ω; u i r s := ω i * x i r s; v r s := |C r s - ∑ i : Fin g, ω i * x i r s|

lemma toMILP4Vars_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : toMILP4Vars C x ω =
      ⟨x, ω, fun i r s ↦ ω i * x i r s, fun r s ↦ |C r s - ∑ i : Fin g, ω i * x i r s|⟩ := rfl
@[simp, grind =] lemma toMILP4Vars_x {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : (toMILP4Vars C x ω).x = x := rfl
@[simp, grind =] lemma toMILP4Vars_ω {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : (toMILP4Vars C x ω).ω = ω := rfl
@[simp, grind =] lemma toMILP4Vars_u {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) (i : Fin g) (r s : Fin n) :
    (toMILP4Vars C x ω).u i r s = ω i * x i r s := rfl
@[simp, grind =] lemma toMILP4Vars_v {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) (r s : Fin n) :
    (toMILP4Vars C x ω).v r s = |C r s - ∑ i : Fin g, ω i * x i r s| := rfl

lemma isMILP4Feasible_toMILP4Vars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin g → Fin n → Fin n → ℝ} {ω : Fin g → ℝ} (h : IsUpperMLOPFeasible x ω) :
    IsMILP4Feasible C (toMILP4Vars C x ω) := by
  have hm := fun i {r s : Fin n} (hrs : r < s) ↦
    (mccormick_iff_eq_mul ((h.isUpperLOPBinaryOrder i).2.2 r s hrs)
      (h.isSimplexWeight.nonneg i) (h.isSimplexWeight.le_one i)).mpr rfl
  rw [isMILP4Feasible_iff]
  refine ⟨h.1, h.2, fun i _ _ hrs ↦ (hm i hrs).1, fun i _ _ hrs ↦ (hm i hrs).2.1,
    fun i _ _ hrs ↦ (hm i hrs).2.2.1, fun i _ _ hrs ↦ (hm i hrs).2.2.2,
    fun _ _ _ ↦ le_abs_self _, fun _ _ _ ↦ ?_⟩
  simpa [neg_sub] using neg_le_abs (C _ _ - ∑ i : Fin g, ω i * x i _ _)

lemma milp4Obj_toMILP4Vars {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    milp4Obj (toMILP4Vars C x ω) = mlopL1Obj C x ω := rfl

/-- For every `g ≥ 1`, the linearized MILP formulation attains its optimal value. -/
theorem exists_isMILP4Optimal {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ vars : MILP4Vars n g, IsMILP4Optimal C vars := by
  obtain ⟨x, ω, hfeas, hmin⟩ := exists_isUpperMLOPFeasible_mlopL1Obj_eq_mlopL1OptVal hg C
  refine ⟨toMILP4Vars C x ω, isMILP4Feasible_toMILP4Vars C hfeas, fun vars' hvars' ↦ ?_⟩
  rw [milp4Obj_toMILP4Vars, hmin]
  exact (mlopL1OptVal_le_mlopL1Obj C hvars'.isUpperMLOPFeasible).trans hvars'.mlopL1Obj_le_milp4Obj

/-- Exact equality of optimal objective values between the linearized MILP and compact $L_1$
formulations for `g ≥ 1`. -/
theorem milp4OptVal_eq_mlopL1OptVal {n g : ℕ} (hg : 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ) :
    milp4OptVal g C = mlopL1OptVal g C := by
  obtain ⟨vars, hopt⟩ := exists_isMILP4Optimal hg C
  obtain ⟨x, ω, hfeas, hmin⟩ := exists_isUpperMLOPFeasible_mlopL1Obj_eq_mlopL1OptVal hg C
  refine le_antisymm ?_ ?_
  · rw [← hmin, ← milp4Obj_toMILP4Vars C x ω]
    exact milp4OptVal_le_milp4Obj (isMILP4Feasible_toMILP4Vars C hfeas)
  · rw [← hopt.milp4Obj_eq_milp4OptVal]
    exact (mlopL1OptVal_le_mlopL1Obj C hopt.1.isUpperMLOPFeasible).trans
      hopt.1.mlopL1Obj_le_milp4Obj

/-- Exact complementarity between `mlopOptVal g C` and `milp4OptVal g C` for `g ≥ 1`. -/
theorem mlopOptVal_eq_choose_two_sub_milp4OptVal {n g : ℕ} (hg : 1 ≤ g)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) :
    mlopOptVal g C = (n.choose 2 : ℝ) - milp4OptVal g C := by
  rw [milp4OptVal_eq_mlopL1OptVal hg C]; exact mlopOptVal_eq_choose_two_sub_mlopL1OptVal hg hC

end MILP4

end Papers.arxiv_2605_14596
