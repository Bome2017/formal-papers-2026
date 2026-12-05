module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeti Kamilya, Jarkko Kari, Katariina
   Paturi, "Minimality, transitivity and sensitivity of non-uniform cellular automata",
   arXiv:2605.22762, https://arxiv.org/abs/2605.22762. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22762.Defs
public import Papers.arxiv_2605_22762.FirstExample

import Mathlib.Order.Interval.Finset.Nat

/-!
# The Three-State Odometer NUCA on `ℕ` and Its `ℤ`-Extension

This module formalizes Section 3 and the second candidate odometer
definition from Section 6 (`table:odometer2_rule2`) of `arXiv:2605.22762` (*Minimality,
transitivity and sensitivity of non-uniform cellular automata* by Supreeti Kamilya, Jarkko Kari,
and Katariina Paturi):

1. **Odometer local rules, subset NUCA, and prefix equicontinuity**:
   `odometerDomain`, `odometerConfigEquiv`, `odomStep`, `odometerNeighborRule`,
   `odometerZeroRule`, `odometerNUCA`, `odometerMap`, `odometerSeqMap`, prefix invariance
   (`odometerSeqMap_iterate_eq_of_eq_le`), `isCylinderEquicontinuous_odometerMap`,
   `odometer_equicontinuous`, and `odometer_not_isSensitive`.
2. **Traces, block counts, and the block-comparison lemmas**:
   `zeroConfig`, `zeroSeq`, `odometerTrace`, `traceCount`, `odomlemma1`, and `odomlemma2`.
3. **Inductive period structure, word universality, and minimality**:
   `odomHalfPeriod`, `IsOdomPeriodBlock`, `odometerTrace_periodic`,
   `odometerSeqMap_iterate_periodic_prefix`, `odometerSeqMap_iterate_hits_all_words`,
   `odometerSeqMap_iterate_prefix_bijective`, `odometer_isMinimalMap`,
   `odometerSeqMap_isMinimalMap`, and `odometer_isTopologicallyTransitive`.
4. **Absence of periodic points and the transitive `ℤ`-extension**:
   `odometer_periodicPts`, `odometer_no_periodicPts`, `odomRightShiftRule`,
   `zExtensionOdometerNUCA`, `zExtensionOdometer_isTopologicallyTransitive_fullMap`,
   `zExtensionOdometer_isTopologicallyTransitive_globalMap`,
   `zExtensionOdometer_periodicPts_fullMap`, and `zExtensionOdometer_periodicPts_globalMap`.
5. **Second candidate odometer from Section 6**:
   `secondOdomStep`, `secondCandidateOdometerRule`, `secondCandidateOdometerNUCA`,
   `secondCandidateOdometerMap`, and `secondCandidateOdometerMap_eq_uniform_boundary`.

## Main declarations

- `Papers.arxiv_2605_22762.odometerDomain`, `Papers.arxiv_2605_22762.odometerConfigEquiv`,
  `Papers.arxiv_2605_22762.odometerNUCA`, `Papers.arxiv_2605_22762.odometerMap`,
  `Papers.arxiv_2605_22762.odometerSeqMap`.
- `Papers.arxiv_2605_22762.odometerTrace`, `Papers.arxiv_2605_22762.traceCount`,
  `Papers.arxiv_2605_22762.odomlemma1`, `Papers.arxiv_2605_22762.odomlemma2`.
- `Papers.arxiv_2605_22762.odometerTrace_periodic`,
  `Papers.arxiv_2605_22762.odometerSeqMap_iterate_periodic_prefix`,
  `Papers.arxiv_2605_22762.odometerSeqMap_iterate_hits_all_words`,
  `Papers.arxiv_2605_22762.odometer_isMinimalMap`,
  `Papers.arxiv_2605_22762.odometer_equicontinuous`,
  `Papers.arxiv_2605_22762.odometer_not_isSensitive`.
- `Papers.arxiv_2605_22762.odometer_periodicPts`,
  `Papers.arxiv_2605_22762.zExtensionOdometerNUCA`,
  `Papers.arxiv_2605_22762.zExtensionOdometer_isTopologicallyTransitive_fullMap`,
  `Papers.arxiv_2605_22762.zExtensionOdometer_periodicPts_fullMap`.
- `Papers.arxiv_2605_22762.secondCandidateOdometerNUCA`,
  `Papers.arxiv_2605_22762.secondCandidateOdometerMap`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:odometer}`, Tables `table:odometer1_rule1` and
`table:odometer1_rule2`, Lemma `\label{odomlemma1}`, Lemma `\label{odomlemma2}`, main theorem,
and periodic-point / `\mathbb{Z}`-extension remarks) and the second candidate odometer definition in
Section 6 (`table:odometer2_rule2`) of Supreeti Kamilya, Jarkko Kari, and Katariina Paturi,
*Minimality, transitivity and sensitivity of non-uniform cellular automata*, `arXiv:2605.22762`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_22762

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Domain, rules, subset NUCA, and prefix equicontinuity -/

section CellsAndRules

/-- The one-sided domain `ℕ ⊆ ℤ` realized inside `Cell 1`. -/
def odometerDomain : Set (Cell 1) := {x : Cell 1 | 0 ≤ x 0}

/-- Definitional unfolding of `odometerDomain`. -/
lemma odometerDomain_def : odometerDomain = {x : Cell 1 | 0 ≤ x 0} := rfl

/-- Membership characterization for `odometerDomain`. -/
@[simp, grind =]
lemma mem_odometerDomain_iff {x : Cell 1} : x ∈ odometerDomain ↔ 0 ≤ x 0 := Iff.rfl

/-- Membership of `cell1 n` in `odometerDomain` for every `n : ℕ`. -/
lemma mem_odometerDomain_nat (n : ℕ) : cell1 n ∈ odometerDomain :=
  mem_odometerDomain_iff.mpr (Int.natCast_nonneg n)

/-- The `n`-th cell of `odometerDomain` for `n : ℕ`. -/
def odomCell (n : ℕ) : ↥odometerDomain := ⟨cell1 n, mem_odometerDomain_nat n⟩

/-- Definitional unfolding of `odomCell`. -/
lemma odomCell_def (n : ℕ) : odomCell n = ⟨cell1 n, mem_odometerDomain_nat n⟩ := rfl

@[simp, grind =]
lemma coe_odomCell (n : ℕ) : (odomCell n : Cell 1) = cell1 n := rfl

/-- Canonical bijection between `↥odometerDomain` and `ℕ`. -/
def odometerCellEquiv : ↥odometerDomain ≃ ℕ where
  toFun x := (x.1 0).toNat
  invFun n := odomCell n
  left_inv x := Subtype.ext (by
    ext i
    rw [Fin.eq_zero i, coe_odomCell, cell1_apply,
      Int.toNat_of_nonneg (mem_odometerDomain_iff.mp x.2)])
  right_inv n := Int.toNat_natCast n

/-- Forward evaluation of `odometerCellEquiv`. -/
@[simp, grind =]
lemma odometerCellEquiv_apply (x : ↥odometerDomain) : odometerCellEquiv x = (x.1 0).toNat := rfl

/-- Inverse evaluation of `odometerCellEquiv`. -/
@[simp, grind =]
lemma odometerCellEquiv_symm_apply (n : ℕ) : odometerCellEquiv.symm n = odomCell n := rfl

/-- Canonical homeomorphism identifying `↥odometerDomain → Fin 3` with `ℕ → Fin 3`. -/
def odometerConfigEquiv : (↥odometerDomain → Fin 3) ≃ₜ (ℕ → Fin 3) :=
  Homeomorph.piCongrLeft (Y := fun _ : ℕ ↦ Fin 3) odometerCellEquiv

/-- Forward evaluation of `odometerConfigEquiv`. -/
@[simp, grind =]
lemma odometerConfigEquiv_apply (c : ↥odometerDomain → Fin 3) (n : ℕ) :
    odometerConfigEquiv c n = c (odomCell n) := rfl

/-- Inverse evaluation of `odometerConfigEquiv`. -/
@[simp, grind =]
lemma odometerConfigEquiv_symm_apply (c : ℕ → Fin 3) (x : ↥odometerDomain) :
    odometerConfigEquiv.symm c x = c (x.1 0).toNat := rfl

/-- Local transition rule at cells `i > 0` of the three-state odometer:
if `left = 0`, keep `cur`; if `left = 1`, swap `0 ↔ 1`; if `left = 2`, swap `0 ↔ 2`. -/
def odomStep (left cur : Fin 3) : Fin 3 :=
  if left = 0 then cur
  else if cur = 0 then left
  else if cur = left then 0
  else cur

/-- Definitional unfolding of `odomStep`. -/
lemma odomStep_def (left cur : Fin 3) :
    odomStep left cur =
      (if left = 0 then cur else if cur = 0 then left else if cur = left then 0 else cur) :=
  rfl

@[simp, grind =]
lemma odomStep_zero_left (cur : Fin 3) : odomStep 0 cur = cur := rfl

@[simp]
lemma odomStep_one_zero : odomStep 1 0 = 1 := rfl

@[simp]
lemma odomStep_one_one : odomStep 1 1 = 0 := rfl

@[simp]
lemma odomStep_one_two : odomStep 1 2 = 2 := rfl

@[simp]
lemma odomStep_two_zero : odomStep 2 0 = 2 := rfl

@[simp]
lemma odomStep_two_one : odomStep 2 1 = 1 := rfl

@[simp]
lemma odomStep_two_two : odomStep 2 2 = 0 := rfl

private lemma odomStep_eq_self_of_ne {left cur : Fin 3} (hcur : cur ≠ 0) (hne : left ≠ cur) :
    odomStep left cur = cur := by
  fin_cases left <;> fin_cases cur <;> simp_all [odomStep]

/-- Local rule `f` on neighborhood `{-1, 0}` used at cells `i > 0` in the three-state odometer. -/
def odometerNeighborRule : LocalRule (Fin 3) 1 where
  neighborhood := {cell1 (-1), cell1 0}
  neighborhood_nonempty := ⟨cell1 0, by simp⟩
  rule p := odomStep (p ⟨cell1 (-1), by simp⟩) (p ⟨cell1 0, by simp⟩)

/-- Local rule `g` on neighborhood `{0}` cycling `0 ↦ 1 ↦ 2 ↦ 0` at cell `0`. -/
def odometerZeroRule : LocalRule (Fin 3) 1 where
  neighborhood := {cell1 0}
  neighborhood_nonempty := ⟨cell1 0, by simp⟩
  rule p := p ⟨cell1 0, by simp⟩ + 1

/-- The three-state odometer subset NUCA on `odometerDomain = ℕ ⊆ ℤ`. -/
def odometerNUCA : SubsetNUCA (Fin 3) 1 odometerDomain where
  ruleSet := {odometerZeroRule, odometerNeighborRule}
  ruleSet_finite := Set.toFinite _
  dist x := if x.1 0 = 0 then odometerZeroRule else odometerNeighborRule
  dist_mem x := by split_ifs <;> simp
  neighborhood_subset x n hn := by
    refine mem_odometerDomain_iff.mpr ?_
    have hx := mem_odometerDomain_iff.mp x.2
    by_cases hx0 : x.1 0 = 0
    · rw [ite_eq_left hx0] at hn
      change n ∈ ({cell1 0} : Finset (Cell 1)) at hn
      rw [Finset.mem_singleton] at hn
      subst hn
      simp [hx0]
    · rw [ite_eq_right hx0] at hn
      change n ∈ ({cell1 (-1), cell1 0} : Finset (Cell 1)) at hn
      rw [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> simp <;> omega

/-- Global transition map `H_θ : (↥odometerDomain → Fin 3) → (↥odometerDomain → Fin 3)` of the
three-state odometer. -/
def odometerMap : (↥odometerDomain → Fin 3) → (↥odometerDomain → Fin 3) :=
  odometerNUCA.globalMap

/-- Definitional unfolding of `odometerMap`. -/
lemma odometerMap_def : odometerMap = odometerNUCA.globalMap := rfl

private lemma localRule_eq_congr {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X)
    (c : ↥X → α) (x : ↥X) (r : LocalRule α d) (hr : A.dist x = r) :
    A.globalMap c x = r.rule fun n ↦ c ⟨x.1 + n.1, A.neighborhood_subset x n (hr ▸ n.2)⟩ := by
  subst hr
  exact SubsetNUCA.globalMap_apply A c x

/-- Evaluation of `odometerMap` at cell `0`. -/
@[simp]
lemma odometerMap_zero (c : ↥odometerDomain → Fin 3) :
    odometerMap c (odomCell 0) = c (odomCell 0) + 1 := by
  have hdist : odometerNUCA.dist (odomCell 0) = odometerZeroRule := by
    dsimp only [odometerNUCA]; exact ite_eq_left (by simp)
  rw [odometerMap_def, localRule_eq_congr odometerNUCA c (odomCell 0) odometerZeroRule hdist]
  dsimp only [odometerZeroRule]
  refine congrArg (· + 1) (congrArg c (Subtype.ext ?_))
  ext i; rw [Fin.eq_zero i]; simp

/-- Evaluation of `odometerMap` at cells `n + 1 > 0`. -/
@[simp]
lemma odometerMap_succ (c : ↥odometerDomain → Fin 3) (n : ℕ) :
    odometerMap c (odomCell (n + 1)) = odomStep (c (odomCell n)) (c (odomCell (n + 1))) := by
  have hdist : odometerNUCA.dist (odomCell (n + 1)) = odometerNeighborRule := by
    dsimp only [odometerNUCA]; exact ite_eq_right (by simp; omega)
  rw [odometerMap_def, localRule_eq_congr odometerNUCA c (odomCell (n + 1)) _ hdist]
  dsimp only [odometerNeighborRule]
  refine congrArg (fun x ↦ odomStep x (c _)) (congrArg c (Subtype.ext ?_))
  ext i; rw [Fin.eq_zero i]; simp

/-- Continuity of `odometerMap` on `↥odometerDomain → Fin 3`. -/
@[fun_prop]
theorem continuous_odometerMap : Continuous odometerMap :=
  odometerNUCA.continuous_globalMap

/-- Sequence-space presentation of the three-state odometer on `ℕ → Fin 3`. -/
def odometerSeqMap (c : ℕ → Fin 3) : ℕ → Fin 3
  | 0 => c 0 + 1
  | n + 1 => odomStep (c n) (c (n + 1))

/-- Evaluation of `odometerSeqMap` at index `0`. -/
@[simp, grind =]
lemma odometerSeqMap_zero (c : ℕ → Fin 3) : odometerSeqMap c 0 = c 0 + 1 := rfl

/-- Evaluation of `odometerSeqMap` at index `n + 1`. -/
@[simp, grind =]
lemma odometerSeqMap_succ (c : ℕ → Fin 3) (n : ℕ) :
    odometerSeqMap c (n + 1) = odomStep (c n) (c (n + 1)) := rfl

/-- Continuity of `odometerSeqMap` on `ℕ → Fin 3`. -/
@[fun_prop]
theorem continuous_odometerSeqMap : Continuous odometerSeqMap := by
  refine continuous_pi fun n ↦ ?_
  cases n with
  | zero =>
    simp only [odometerSeqMap_zero]
    exact (continuous_apply (A := fun _ : ℕ ↦ Fin 3) 0).add continuous_const
  | succ n =>
    simp only [odometerSeqMap_succ]
    have hcont : Continuous (fun p : Fin 3 × Fin 3 ↦ odomStep p.1 p.2) :=
      continuous_of_discreteTopology
    exact hcont.comp ((continuous_apply (A := fun _ : ℕ ↦ Fin 3) n).prodMk
      (continuous_apply (A := fun _ : ℕ ↦ Fin 3) (n + 1)))

/-- `odometerConfigEquiv` semiconjugates `odometerMap` to `odometerSeqMap`. -/
theorem semiconj_odometerConfigEquiv :
    Function.Semiconj odometerConfigEquiv odometerMap odometerSeqMap := fun c ↦ by
  ext n
  cases n with
  | zero =>
    rw [odometerConfigEquiv_apply, odometerMap_zero, odometerSeqMap_zero,
      odometerConfigEquiv_apply]
  | succ n =>
    rw [odometerConfigEquiv_apply, odometerMap_succ, odometerSeqMap_succ,
      odometerConfigEquiv_apply, odometerConfigEquiv_apply]

/-- `odometerConfigEquiv.symm` semiconjugates `odometerSeqMap` to `odometerMap`. -/
theorem semiconj_odometerConfigEquiv_symm :
    Function.Semiconj odometerConfigEquiv.symm odometerSeqMap odometerMap := fun s ↦
  odometerConfigEquiv.injective (by
    rw [odometerConfigEquiv.apply_symm_apply, semiconj_odometerConfigEquiv,
      odometerConfigEquiv.apply_symm_apply])

/-- Prefix invariance of `odometerSeqMap`: any prefix `[0, n]` of iterates depends only on the
initial prefix `[0, n]`. -/
theorem odometerSeqMap_iterate_eq_of_eq_le {c e : ℕ → Fin 3} {n : ℕ}
    (hce : ∀ k ≤ n, c k = e k) (t : ℕ) :
    ∀ k ≤ n, odometerSeqMap^[t] c k = odometerSeqMap^[t] e k := by
  induction t with
  | zero => exact hce
  | succ t ih =>
    intro k hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    cases k with
    | zero =>
      rw [odometerSeqMap_zero, odometerSeqMap_zero, ih 0 (Nat.zero_le n)]
    | succ m =>
      rw [odometerSeqMap_succ, odometerSeqMap_succ, ih m (Nat.le_of_succ_le hk), ih (m + 1) hk]

/-- The three-state odometer is cylinder-equicontinuous. -/
theorem isCylinderEquicontinuous_odometerMap : IsCylinderEquicontinuous odometerMap := by
  intro E hEX
  let N : ℕ := E.sup fun x ↦ (x 0).toNat
  let D : Finset (Cell 1) := (Finset.range (N + 1)).image (fun k : ℕ ↦ cell1 k)
  have hDX : (D : Set (Cell 1)) ⊆ odometerDomain := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, _, rfl⟩
    exact mem_odometerDomain_nat k
  refine ⟨D, hDX, fun c e heD r ↦ ?_⟩
  rw [mem_cylinder_iff] at heD ⊢
  have hpre : ∀ k ≤ N, odometerConfigEquiv e k = odometerConfigEquiv c k := by
    intro k hk
    rw [odometerConfigEquiv_apply, odometerConfigEquiv_apply]
    apply heD (odomCell k)
    exact Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hiter := odometerSeqMap_iterate_eq_of_eq_le hpre r
  intro x hxE
  have hx0_le : (x.1 0).toNat ≤ N := Finset.le_sup (f := fun y : Cell 1 ↦ (y 0).toNat) hxE
  have hx_eq : x = odomCell (x.1 0).toNat := Subtype.ext (by
    ext i
    rw [Fin.eq_zero i, coe_odomCell, cell1_apply,
      Int.toNat_of_nonneg (mem_odometerDomain_iff.mp x.2)])
  have hres := hiter (x.1 0).toNat hx0_le
  rw [← semiconj_odometerConfigEquiv.iterate_right r e,
    ← semiconj_odometerConfigEquiv.iterate_right r c,
    odometerConfigEquiv_apply, odometerConfigEquiv_apply] at hres
  rwa [hx_eq]

section MetricResults

attribute [local instance] configMetricSpace cellSetEncodable

/-- The three-state odometer has an equicontinuous iterate family under `configMetricSpace`. -/
theorem odometer_equicontinuous : Equicontinuous (fun r : ℕ ↦ odometerMap^[r]) :=
  equicontinuous_iff_isCylinderEquicontinuous.mpr isCylinderEquicontinuous_odometerMap

/-- The three-state odometer is not sensitive to initial conditions. -/
theorem odometer_not_isSensitive : ¬ Dynamics.IsSensitive odometerMap :=
  not_isSensitive_of_isCylinderEquicontinuous isCylinderEquicontinuous_odometerMap

end MetricResults

end CellsAndRules

/-! ### 2. Traces, block counts, and the block-comparison lemmas -/

section TracesAndOdomLemmas

/-- The all-zero configuration on `odometerDomain`. -/
def zeroConfig : ↥odometerDomain → Fin 3 := fun _ ↦ 0

/-- Evaluation of `zeroConfig`. -/
@[simp, grind =]
lemma zeroConfig_apply (x : ↥odometerDomain) : zeroConfig x = 0 := rfl

/-- The all-zero sequence on `ℕ`. -/
def zeroSeq : ℕ → Fin 3 := fun _ ↦ 0

/-- Evaluation of `zeroSeq`. -/
@[simp, grind =]
lemma zeroSeq_apply (n : ℕ) : zeroSeq n = 0 := rfl

/-- `odometerConfigEquiv` maps `zeroConfig` to `zeroSeq`. -/
@[simp]
lemma odometerConfigEquiv_zeroConfig : odometerConfigEquiv zeroConfig = zeroSeq := rfl

/-- The trace `T_x(t) = H^t(o)(x)` of the all-zero configuration at cell `x : ℕ` and time `t : ℕ`.
-/
def odometerTrace (x t : ℕ) : Fin 3 := (odometerSeqMap^[t] zeroSeq) x

/-- Definitional unfolding of `odometerTrace`. -/
lemma odometerTrace_def (x t : ℕ) : odometerTrace x t = (odometerSeqMap^[t] zeroSeq) x := rfl

/-- Pointwise evaluation of `odometerTrace` via `odometerMap`. -/
lemma odometerTrace_eq_odometerMap (x t : ℕ) :
    odometerTrace x t = (odometerMap^[t] zeroConfig) (odomCell x) := by
  rw [odometerTrace_def, ← odometerConfigEquiv_zeroConfig,
    ← semiconj_odometerConfigEquiv.iterate_right t zeroConfig, odometerConfigEquiv_apply]

@[simp]
lemma odometerTrace_zero_time (x : ℕ) : odometerTrace x 0 = 0 := rfl

@[simp]
lemma odometerTrace_zero_cell_succ (t : ℕ) : odometerTrace 0 (t + 1) = odometerTrace 0 t + 1 := by
  rw [odometerTrace_def, Function.iterate_succ_apply', odometerSeqMap_zero]
  rfl

@[simp]
lemma odometerTrace_succ_cell_succ (x t : ℕ) :
    odometerTrace (x + 1) (t + 1) = odomStep (odometerTrace x t) (odometerTrace (x + 1) t) := by
  rw [odometerTrace_def, Function.iterate_succ_apply', odometerSeqMap_succ]
  rfl

/-- Explicit formula for the trace at cell `0`: `T_0(t) = ⟨t % 3, ...⟩`. -/
lemma odometerTrace_zero_cell (t : ℕ) :
    odometerTrace 0 t = ⟨t % 3, Nat.mod_lt t (by decide)⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [odometerTrace_zero_cell_succ, ih]
    apply Fin.ext
    simp [Fin.val_add, Nat.add_mod]

/-- Number of occurrences `T_x[i,j]#a` of symbol `a` in `T_x` over `[i, j]`. -/
def traceCount (x i j : ℕ) (a : Fin 3) : ℕ :=
  ((Finset.Icc i j).filter fun k ↦ odometerTrace x k = a).card

/-- Definitional unfolding of `traceCount`. -/
lemma traceCount_def (x i j : ℕ) (a : Fin 3) :
    traceCount x i j a = ((Finset.Icc i j).filter fun k ↦ odometerTrace x k = a).card := rfl

lemma traceCount_eq_zero_of_lt {x i j : ℕ} (h : j < i) (a : Fin 3) :
    traceCount x i j a = 0 := by
  rw [traceCount_def, Finset.Icc_eq_empty_of_lt h, Finset.filter_empty, Finset.card_empty]

@[simp]
lemma traceCount_self (x i : ℕ) (a : Fin 3) :
    traceCount x i i a = if odometerTrace x i = a then 1 else 0 := by
  rw [traceCount_def, Finset.Icc_self]
  by_cases h : odometerTrace x i = a <;> simp [Finset.filter_singleton, h]

lemma traceCount_eq_zero_iff {x i j : ℕ} {a : Fin 3} :
    traceCount x i j a = 0 ↔ ∀ k, i ≤ k → k ≤ j → odometerTrace x k ≠ a := by
  simp [traceCount_def, Finset.filter_eq_empty_iff, Finset.mem_Icc]

lemma traceCount_split {x i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) (a : Fin 3) :
    traceCount x i j a = traceCount x i k a + traceCount x (k + 1) j a := by
  rw [traceCount_def, traceCount_def, traceCount_def]
  have hunion : Finset.Icc i j = Finset.Icc i k ∪ Finset.Icc (k + 1) j := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc i k) (Finset.Icc (k + 1) j) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  rw [hunion, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

lemma traceCount_eq_sum_range {x i j : ℕ} (hij : i ≤ j) (a : Fin 3) :
    traceCount x i j a =
      ∑ m ∈ Finset.range (j - i + 1), if odometerTrace x (i + m) = a then 1 else 0 := by
  rw [traceCount_def, Finset.card_filter]
  refine Finset.sum_bij (fun k _ ↦ k - i) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨i + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Nat.add_sub_cancel' hk.1]

private lemma finset_pair_eq_one_two_iff (a b : Fin 3) :
    ({a, b} : Finset (Fin 3)) = {1, 2} ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma finset_pair_eq_zero_a_iff {a b : Fin 3}
    (hab : ({a, b} : Finset (Fin 3)) = {1, 2}) (u v : Fin 3) :
    ({u, v} : Finset (Fin 3)) = {0, a} ↔ (u = 0 ∧ v = a) ∨ (u = a ∧ v = 0) := by
  rw [finset_pair_eq_one_two_iff] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases u <;> fin_cases v <;> decide

private lemma ne_zero_and_cases_of_pair {a b : Fin 3}
    (hab : ({a, b} : Finset (Fin 3)) = {1, 2}) (z : Fin 3) :
    a ≠ 0 ∧ a ≠ b ∧ (z = 0 ∨ z = a ∨ z = b) := by
  rw [finset_pair_eq_one_two_iff] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases z <;> decide

private lemma odomlemma1_aux {x i j k : ℕ} {a b : Fin 3}
    (hab : ({a, b} : Finset (Fin 3)) = {1, 2}) (hij : i ≤ j)
    (hb0 : traceCount x i j b = 0)
    (heq : ∀ m ≤ j - i, odometerTrace x (i + m) = odometerTrace x (i + k + m))
    (hinit : ({odometerTrace (x + 1) i, odometerTrace (x + 1) (i + k)} : Finset (Fin 3)) =
      {0, a}) :
    ∀ m ≤ j - i + 1,
      ({odometerTrace (x + 1) (i + m), odometerTrace (x + 1) (i + m + k)} : Finset (Fin 3)) =
        {0, a} := by
  intro m
  induction m with
  | zero =>
    intro _
    simpa only [Nat.add_zero] using hinit
  | succ m ih =>
    intro hm
    have hm_le : m ≤ j - i := Nat.le_of_succ_le_succ hm
    have hih := ih (Nat.le_succ_of_le hm_le)
    have hx_eq : odometerTrace x (i + m + k) = odometerTrace x (i + m) := by
      rw [show i + m + k = i + k + m by omega]
      exact (heq m hm_le).symm
    have hxb : odometerTrace x (i + m) ≠ b :=
      traceCount_eq_zero_iff.mp hb0 (i + m) (Nat.le_add_right i m) (by omega)
    rcases ne_zero_and_cases_of_pair hab (odometerTrace x (i + m)) with ⟨ha0, -, hcases⟩
    have hleft : odometerTrace x (i + m) = 0 ∨ odometerTrace x (i + m) = a := by
      rcases hcases with h0 | ha | hb
      · exact Or.inl h0
      · exact Or.inr ha
      · exact absurd hb hxb
    rw [show i + (m + 1) = (i + m) + 1 by omega,
      show i + m + 1 + k = (i + m + k) + 1 by omega,
      odometerTrace_succ_cell_succ, odometerTrace_succ_cell_succ, hx_eq]
    rw [finset_pair_eq_zero_a_iff hab] at hih ⊢
    rcases hleft with h0 | ha
    · simpa [h0] using hih
    · rcases hih with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · right; constructor <;> [rw [hu, ha]; rw [hv, ha]] <;> fin_cases a <;> simp_all
      · left; constructor <;> [rw [hu, ha]; rw [hv, ha]] <;> fin_cases a <;> simp_all

/-- Block-comparison lemma for the three-state odometer: two matching blocks of `T_x` containing
only `0` and `a` whose starting states in `T_{x+1}` form `{0, a}` keep `{0, a}` at every aligned
position up to `j + 1`. -/
theorem odomlemma1 {x i j k : ℕ} {a b : Fin 3}
    (hab : ({a, b} : Finset (Fin 3)) = {1, 2}) (hij : i ≤ j) (_hk : 0 < k)
    (hb0 : traceCount x i j b = 0)
    (heq : ∀ m ≤ j - i, odometerTrace x (i + m) = odometerTrace x (i + k + m))
    (hinit : ({odometerTrace (x + 1) i, odometerTrace (x + 1) (i + k)} : Finset (Fin 3)) =
      {0, a}) :
    ∀ t, i ≤ t → t ≤ j + 1 →
      ({odometerTrace (x + 1) t, odometerTrace (x + 1) (t + k)} : Finset (Fin 3)) = {0, a} := by
  intro t hit htj
  have hres := odomlemma1_aux hab hij hb0 heq hinit (t - i) (by omega)
  rwa [Nat.add_sub_cancel' hit] at hres

/-- Sum-and-zero-count corollary of `odomlemma1` for two offset blocks of `T_{x+1}`. -/
lemma traceCount_add_eq_of_odomlemma1 {x i j k : ℕ} {a b : Fin 3}
    (hab : ({a, b} : Finset (Fin 3)) = {1, 2}) (hij : i ≤ j) (hk : 0 < k)
    (hb0 : traceCount x i j b = 0)
    (heq : ∀ m ≤ j - i, odometerTrace x (i + m) = odometerTrace x (i + k + m))
    (hinit : ({odometerTrace (x + 1) i, odometerTrace (x + 1) (i + k)} : Finset (Fin 3)) =
      {0, a}) :
    traceCount (x + 1) i j a + traceCount (x + 1) (i + k) (j + k) a = j - i + 1 ∧
      traceCount (x + 1) i j b = 0 ∧ traceCount (x + 1) (i + k) (j + k) b = 0 := by
  have hmem := odomlemma1 hab hij hk hb0 heq hinit
  have hsum1 := traceCount_eq_sum_range (x := x + 1) hij a
  have hsum2 := traceCount_eq_sum_range (x := x + 1) (by omega : i + k ≤ j + k) a
  rw [show j + k - (i + k) + 1 = j - i + 1 by omega] at hsum2
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hconst : ∀ m ∈ Finset.range (j - i + 1),
        (if odometerTrace (x + 1) (i + m) = a then 1 else 0) +
          (if odometerTrace (x + 1) (i + k + m) = a then 1 else 0) = 1 := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hm_pair := hmem (i + m) (by omega) (by omega)
      rw [show i + m + k = i + k + m by omega, finset_pair_eq_zero_a_iff hab] at hm_pair
      have ha0 := (ne_zero_and_cases_of_pair hab 0).1
      rcases hm_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, ha0.symm]
      · simp [h1, h2, ha0.symm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · rw [traceCount_eq_zero_iff]
    intro t hit htj
    have ht_pair := hmem t hit (by omega)
    rw [finset_pair_eq_zero_a_iff hab] at ht_pair
    have hne := ne_zero_and_cases_of_pair hab 0
    rcases ht_pair with ⟨h0, _⟩ | ⟨ha, _⟩
    · rw [h0]; exact (ne_zero_and_cases_of_pair (by rwa [Finset.pair_comm]) 0).1.symm
    · rw [ha]; exact hne.2.1
  · rw [traceCount_eq_zero_iff]
    intro t hit htj
    have ht_pair := hmem (t - k) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : k ≤ t), finset_pair_eq_zero_a_iff hab] at ht_pair
    have hne := ne_zero_and_cases_of_pair hab 0
    rcases ht_pair with ⟨_, ha⟩ | ⟨_, h0⟩
    · rw [ha]; exact hne.2.1
    · rw [h0]; exact (ne_zero_and_cases_of_pair (by rwa [Finset.pair_comm]) 0).1.symm

private lemma odometerTrace_parity_of_avoid {x i : ℕ} {a b : Fin 3}
    (hab : ({a, b} : Finset (Fin 3)) = {1, 2})
    (hinit : odometerTrace (x + 1) i = 0 ∨ odometerTrace (x + 1) i = a) :
    ∀ m : ℕ, (∀ r < m, odometerTrace x (i + r) ≠ b) →
      odometerTrace (x + 1) (i + m) =
        if ((if odometerTrace (x + 1) i = a then 1 else 0) +
            ∑ r ∈ Finset.range m, if odometerTrace x (i + r) = a then 1 else 0) % 2 = 1
        then a else 0 := by
  intro m
  induction m with
  | zero =>
    intro _
    have ha0 := (ne_zero_and_cases_of_pair hab 0).1
    rcases hinit with h0 | ha
    · simp [h0, ha0.symm]
    · simp [ha]
  | succ m ih =>
    intro havoid
    have hih := ih fun r hr ↦ havoid r (Nat.lt_succ_of_lt hr)
    have hxb : odometerTrace x (i + m) ≠ b := havoid m (Nat.lt_succ_self m)
    have ha0 := (ne_zero_and_cases_of_pair hab 0).1
    have hcases := (ne_zero_and_cases_of_pair hab (odometerTrace x (i + m))).2.2
    have hleft : odometerTrace x (i + m) = 0 ∨ odometerTrace x (i + m) = a := by
      rcases hcases with h0 | ha | hb
      · exact Or.inl h0
      · exact Or.inr ha
      · exact absurd hb hxb
    rw [show i + (m + 1) = (i + m) + 1 by omega, odometerTrace_succ_cell_succ, hih,
      Finset.sum_range_succ]
    set s : ℕ := (if odometerTrace (x + 1) i = a then 1 else 0) +
      ∑ r ∈ Finset.range m, if odometerTrace x (i + r) = a then 1 else 0
    rcases hleft with h0 | ha
    · rw [h0, ite_eq_right ha0.symm, add_zero, odomStep_zero_left]
    · rw [ha, ite_eq_left rfl, ← add_assoc]
      by_cases hmod : s % 2 = 1
      · have hmod' : (s + 1) % 2 ≠ 1 := by omega
        rw [ite_eq_left hmod, ite_eq_right hmod']
        fin_cases a <;> simp_all
      · have hmod' : (s + 1) % 2 = 1 := by omega
        rw [ite_eq_right hmod, ite_eq_left hmod']
        fin_cases a <;> simp_all

/-- Odd-count transition lemma for the three-state odometer: if `T_x[i, j]` has an odd number of
`a`'s and no `b`'s, and `T_{x+1}(i) = 0`, then `T_{x+1}(j + 1) = a`. -/
theorem odomlemma2 {x i j k : ℕ} {a b : Fin 3}
    (hab : ({a, b} : Finset (Fin 3)) = {1, 2}) (hij : i ≤ j)
    (ha_odd : traceCount x i j a = 2 * k + 1) (hb0 : traceCount x i j b = 0)
    (hinit : odometerTrace (x + 1) i = 0) :
    odometerTrace (x + 1) (j + 1) = a := by
  have havoid : ∀ r < j - i + 1, odometerTrace x (i + r) ≠ b := fun r hr ↦
    traceCount_eq_zero_iff.mp hb0 (i + r) (Nat.le_add_right i r) (by omega)
  have hpar := odometerTrace_parity_of_avoid hab (Or.inl hinit) (j - i + 1) havoid
  rw [show i + (j - i + 1) = j + 1 by omega] at hpar
  rw [traceCount_eq_sum_range hij a] at ha_odd
  have ha0 := (ne_zero_and_cases_of_pair hab 0).1
  rw [hinit, ite_eq_right ha0.symm, zero_add, ha_odd] at hpar
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  rwa [ite_eq_left hmod] at hpar

private lemma odometerTrace_const_of_avoid {x i m : ℕ} {c : Fin 3} (hc : c ≠ 0)
    (hinit : odometerTrace (x + 1) i = c)
    (hne : ∀ r < m, odometerTrace x (i + r) ≠ c) :
    odometerTrace (x + 1) (i + m) = c := by
  induction m with
  | zero => exact hinit
  | succ m ih =>
    rw [show i + (m + 1) = (i + m) + 1 by omega, odometerTrace_succ_cell_succ,
      ih fun r hr ↦ hne r (Nat.lt_succ_of_lt hr)]
    exact odomStep_eq_self_of_ne hc (hne m (Nat.lt_succ_self m))

end TracesAndOdomLemmas

/-! ### 3. Inductive period structure, word universality, and minimality -/

section PeriodStructureAndMinimality

/-- Half-period length `n_x = (3^(x+1) - 1) / 2` of the blocks in `T_x`. -/
def odomHalfPeriod : ℕ → ℕ
  | 0 => 1
  | x + 1 => 3 * odomHalfPeriod x + 1

@[simp]
lemma odomHalfPeriod_zero : odomHalfPeriod 0 = 1 := rfl

@[simp]
lemma odomHalfPeriod_succ (x : ℕ) : odomHalfPeriod (x + 1) = 3 * odomHalfPeriod x + 1 := rfl

lemma one_le_odomHalfPeriod (x : ℕ) : 1 ≤ odomHalfPeriod x := by
  induction x with
  | zero => exact le_rfl
  | succ x ih => simp only [odomHalfPeriod_succ]; omega

lemma two_mul_odomHalfPeriod_add_one (x : ℕ) : 2 * odomHalfPeriod x + 1 = 3 ^ (x + 1) := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [odomHalfPeriod_succ, pow_succ]
    omega

/-- Period-block invariant for the trace `T_x` at cell `x`. -/
def IsOdomPeriodBlock (x : ℕ) : Prop :=
  (∀ t, odometerTrace x (t + 3 ^ (x + 1)) = odometerTrace x t) ∧
  (∀ i, odometerTrace x (3 ^ (x + 1) * i) = 0) ∧
  ∃ k : ℕ, ∀ i,
    traceCount x (3 ^ (x + 1) * i + 1) (3 ^ (x + 1) * i + odomHalfPeriod x) 1 = 2 * k + 1 ∧
    traceCount x (3 ^ (x + 1) * i + 1) (3 ^ (x + 1) * i + odomHalfPeriod x) 2 = 0 ∧
    traceCount x (3 ^ (x + 1) * i + odomHalfPeriod x + 1)
      (3 ^ (x + 1) * i + 2 * odomHalfPeriod x) 2 = 2 * k + 1 ∧
    traceCount x (3 ^ (x + 1) * i + odomHalfPeriod x + 1)
      (3 ^ (x + 1) * i + 2 * odomHalfPeriod x) 1 = 0

/-- Base case `x = 0` of `IsOdomPeriodBlock`. -/
lemma isOdomPeriodBlock_zero : IsOdomPeriodBlock 0 := by
  refine ⟨fun t ↦ ?_, fun i ↦ ?_, 0, fun i ↦ ?_⟩
  · rw [odometerTrace_zero_cell, odometerTrace_zero_cell]
    apply Fin.ext
    simp
  · rw [odometerTrace_zero_cell]
    apply Fin.ext
    simp
  · have h1 : odometerTrace 0 (3 * i + 1) = 1 := by
      rw [odometerTrace_zero_cell]
      apply Fin.ext
      simp [Nat.add_mod]
    have h2 : odometerTrace 0 (3 * i + 2) = 2 := by
      rw [odometerTrace_zero_cell]
      apply Fin.ext
      simp [Nat.add_mod]
    simp only [pow_one, odomHalfPeriod_zero, Nat.mul_one, mul_zero, zero_add]
    rw [show 3 * i + 1 + 1 = 3 * i + 2 by omega, traceCount_self, traceCount_self,
      traceCount_self, traceCount_self, h1, h2]
    decide

private lemma traceCount_const_eq {x i j : ℕ} (hij : i ≤ j) {c a : Fin 3}
    (hconst : ∀ t, i ≤ t → t ≤ j → odometerTrace x t = c) :
    traceCount x i j a = if c = a then j - i + 1 else 0 := by
  rw [traceCount_eq_sum_range hij a]
  have hterm : ∀ m ∈ Finset.range (j - i + 1),
      (if odometerTrace x (i + m) = a then 1 else 0) = if c = a then 1 else 0 := fun m hm ↦ by
    rw [Finset.mem_range] at hm
    rw [hconst (i + m) (by omega) (by omega)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  split_ifs <;> simp

private lemma isOdomPeriodBlock_step_core {x q p n n' k : ℕ}
    (hp_eq : p = 2 * n + 1) (hn_pos : 1 ≤ n) (hn' : n' = 3 * n + 1)
    (hper : ∀ t, odometerTrace x (t + p) = odometerTrace x t)
    (hz0 : odometerTrace x q = 0) (hz1 : odometerTrace x (q + p) = 0)
    (hz2 : odometerTrace x (q + 2 * p) = 0)
    (hk0 : traceCount x (q + 1) (q + n) 1 = 2 * k + 1 ∧
      traceCount x (q + 1) (q + n) 2 = 0 ∧
      traceCount x (q + n + 1) (q + 2 * n) 2 = 2 * k + 1 ∧
      traceCount x (q + n + 1) (q + 2 * n) 1 = 0)
    (hk1 : traceCount x (q + p + 1) (q + p + n) 1 = 2 * k + 1 ∧
      traceCount x (q + p + 1) (q + p + n) 2 = 0 ∧
      traceCount x (q + p + n + 1) (q + p + 2 * n) 2 = 2 * k + 1 ∧
      traceCount x (q + p + n + 1) (q + p + 2 * n) 1 = 0)
    (hk2 : traceCount x (q + 2 * p + 1) (q + 2 * p + n) 1 = 2 * k + 1 ∧
      traceCount x (q + 2 * p + 1) (q + 2 * p + n) 2 = 0 ∧
      traceCount x (q + 2 * p + n + 1) (q + 2 * p + 2 * n) 2 = 2 * k + 1 ∧
      traceCount x (q + 2 * p + n + 1) (q + 2 * p + 2 * n) 1 = 0)
    (hstart : odometerTrace (x + 1) q = 0) :
    odometerTrace (x + 1) (q + 3 * p) = 0 ∧
    traceCount (x + 1) (q + 1) (q + n') 1 = 2 * n + 1 ∧
    traceCount (x + 1) (q + 1) (q + n') 2 = 0 ∧
    traceCount (x + 1) (q + n' + 1) (q + 2 * n') 2 = 2 * n + 1 ∧
    traceCount (x + 1) (q + n' + 1) (q + 2 * n') 1 = 0 ∧
    odometerTrace (x + 1) (q + p) = 1 ∧
    odometerTrace (x + 1) (q + 2 * p) = 2 ∧
    (∀ t, 1 ≤ t → t ≤ n →
      ({odometerTrace (x + 1) (q + t),
        odometerTrace (x + 1) (q + t + p)} : Finset (Fin 3)) = {0, 1} ∧
      odometerTrace (x + 1) (q + t + 2 * p) = 2) ∧
    (∀ t, n + 1 ≤ t → t ≤ 2 * n →
      odometerTrace (x + 1) (q + t) = 1 ∧
      ({odometerTrace (x + 1) (q + t + p),
        odometerTrace (x + 1) (q + t + 2 * p)} : Finset (Fin 3)) = {0, 2}) := by
  have hab12 : ({(1 : Fin 3), 2} : Finset (Fin 3)) = {1, 2} := rfl
  have hab21 : ({(2 : Fin 3), 1} : Finset (Fin 3)) = {1, 2} := by decide
  have ha3i_zero : odometerTrace (x + 1) (q + 1) = 0 := by
    rw [odometerTrace_succ_cell_succ, hstart, hz0, odomStep_zero_left]
  have hb3i_one : odometerTrace (x + 1) (q + n + 1) = 1 := by
    rw [show q + n + 1 = (q + n) + 1 by omega]
    exact odomlemma2 hab12 (by omega) hk0.1 hk0.2.1 ha3i_zero
  have hb3i_const : ∀ t, q + n + 1 ≤ t → t ≤ q + p + 1 → odometerTrace (x + 1) t = 1 := by
    intro t ht1 ht2
    have havoid : ∀ r < t - (q + n + 1), odometerTrace x (q + n + 1 + r) ≠ 1 := by
      intro r hr
      by_cases hlt : q + n + 1 + r ≤ q + 2 * n
      · exact traceCount_eq_zero_iff.mp hk0.2.2.2 _ (by omega) hlt
      · have heq_p : q + n + 1 + r = q + p := by omega
        rw [heq_p, hz1]; decide
    have hc := odometerTrace_const_of_avoid (x := x) (i := q + n + 1)
      (m := t - (q + n + 1)) (c := 1) (by decide) hb3i_one havoid
    rwa [Nat.add_sub_cancel' ht1] at hc
  have hpi1_one : odometerTrace (x + 1) (q + p) = 1 := hb3i_const _ (by omega) (by omega)
  have ha3i1_one : odometerTrace (x + 1) (q + p + 1) = 1 := hb3i_const _ (by omega) (by omega)
  have heqA : ∀ m ≤ (q + n) - (q + 1),
      odometerTrace x (q + 1 + m) = odometerTrace x (q + 1 + p + m) := fun m _ ↦ by
    rw [show q + 1 + p + m = (q + 1 + m) + p by omega, hper]
  have hinitA : ({odometerTrace (x + 1) (q + 1),
      odometerTrace (x + 1) (q + 1 + p)} : Finset (Fin 3)) = {0, 1} := by
    rw [show q + 1 + p = q + p + 1 by omega, ha3i_zero, ha3i1_one]
  have hlemA := odomlemma1 hab12 (by omega : q + 1 ≤ q + n) (by omega : 0 < p) hk0.2.1 heqA hinitA
  have hsumA := traceCount_add_eq_of_odomlemma1 hab12 (by omega : q + 1 ≤ q + n)
    (by omega : 0 < p) hk0.2.1 heqA hinitA
  rw [show q + n - (q + 1) + 1 = n by omega, show q + 1 + p = q + p + 1 by omega,
    show q + n + p = q + p + n by omega] at hsumA
  have hb3i1_zero : odometerTrace (x + 1) (q + p + n + 1) = 0 := by
    have hpair := hlemA (q + n + 1) (by omega) (by omega)
    rw [hb3i_one, show q + n + 1 + p = q + p + n + 1 by omega] at hpair
    rcases (finset_pair_eq_zero_a_iff hab12 1 _).mp hpair with ⟨h10, _⟩ | ⟨_, hv0⟩
    · exact absurd h10 (by decide)
    · exact hv0
  have hp2_two : odometerTrace (x + 1) (q + 2 * p) = 2 := by
    rw [show q + 2 * p = (q + p + 2 * n) + 1 by omega]
    exact odomlemma2 hab21 (by omega) hk1.2.2.1 hk1.2.2.2 hb3i1_zero
  have ha3i2_const : ∀ t, q + 2 * p ≤ t → t ≤ q + 2 * p + n + 1 →
      odometerTrace (x + 1) t = 2 := by
    intro t ht1 ht2
    have havoid : ∀ r < t - (q + 2 * p), odometerTrace x (q + 2 * p + r) ≠ 2 := by
      intro r hr
      by_cases hr0 : r = 0
      · rw [hr0, add_zero, hz2]; decide
      · exact traceCount_eq_zero_iff.mp hk2.2.1 _ (by omega) (by omega)
    have hc := odometerTrace_const_of_avoid (x := x) (i := q + 2 * p)
      (m := t - (q + 2 * p)) (c := 2) (by decide) hp2_two havoid
    rwa [Nat.add_sub_cancel' ht1] at hc
  have hb3i2_two : odometerTrace (x + 1) (q + 2 * p + n + 1) = 2 :=
    ha3i2_const _ (by omega) (by omega)
  have heqB : ∀ m ≤ (q + p + 2 * n) - (q + p + n + 1),
      odometerTrace x (q + p + n + 1 + m) = odometerTrace x (q + p + n + 1 + p + m) :=
    fun m _ ↦ by rw [show q + p + n + 1 + p + m = (q + p + n + 1 + m) + p by omega, hper]
  have hinitB : ({odometerTrace (x + 1) (q + p + n + 1),
      odometerTrace (x + 1) (q + p + n + 1 + p)} : Finset (Fin 3)) = {0, 2} := by
    rw [show q + p + n + 1 + p = q + 2 * p + n + 1 by omega, hb3i1_zero, hb3i2_two]
  have hlemB := odomlemma1 hab21 (by omega : q + p + n + 1 ≤ q + p + 2 * n)
    (by omega : 0 < p) hk1.2.2.2 heqB hinitB
  have hsumB := traceCount_add_eq_of_odomlemma1 hab21
    (by omega : q + p + n + 1 ≤ q + p + 2 * n) (by omega : 0 < p) hk1.2.2.2 heqB hinitB
  rw [show q + p + 2 * n - (q + p + n + 1) + 1 = n by omega,
    show q + p + n + 1 + p = q + 2 * p + n + 1 by omega,
    show q + p + 2 * n + p = q + 2 * p + 2 * n by omega] at hsumB
  have hnext_zero : odometerTrace (x + 1) (q + 3 * p) = 0 := by
    have hpair := hlemB (q + 2 * p) (by omega) (by omega)
    rw [hp2_two, show q + 2 * p + p = q + 3 * p by omega] at hpair
    rcases (finset_pair_eq_zero_a_iff hab21 2 _).mp hpair with ⟨h20, _⟩ | ⟨_, hv0⟩
    · exact absurd h20 (by decide)
    · exact hv0
  have hB3i_1 : traceCount (x + 1) (q + n + 1) (q + 2 * n) 1 = n := by
    rw [traceCount_const_eq (by omega) fun t ht1 ht2 ↦ hb3i_const t ht1 (by omega)]; simp; omega
  have hB3i_2 : traceCount (x + 1) (q + n + 1) (q + 2 * n) 2 = 0 := by
    rw [traceCount_const_eq (by omega) fun t ht1 ht2 ↦ hb3i_const t ht1 (by omega)]; simp
  have hA3i2_2 : traceCount (x + 1) (q + 2 * p + 1) (q + 2 * p + n) 2 = n := by
    rw [traceCount_const_eq (by omega) fun t ht1 ht2 ↦ ha3i2_const t (by omega) (by omega)]
    simp; omega
  have hA3i2_1 : traceCount (x + 1) (q + 2 * p + 1) (q + 2 * p + n) 1 = 0 := by
    rw [traceCount_const_eq (by omega) fun t ht1 ht2 ↦ ha3i2_const t (by omega) (by omega)]; simp
  have hsplit1 : ∀ a : Fin 3, traceCount (x + 1) (q + 1) (q + n') a =
      traceCount (x + 1) (q + 1) (q + n) a + traceCount (x + 1) (q + n + 1) (q + 2 * n) a +
      traceCount (x + 1) (q + p) (q + p) a + traceCount (x + 1) (q + p + 1) (q + p + n) a := by
    intro a
    have s1 := traceCount_split (x := x + 1) (i := q + 1) (k := q + n) (j := q + p + n)
      (by omega) (by omega) a
    have s2 := traceCount_split (x := x + 1) (i := q + n + 1) (k := q + 2 * n) (j := q + p + n)
      (by omega) (by omega) a
    have s3 := traceCount_split (x := x + 1) (i := q + p) (k := q + p) (j := q + p + n)
      (by omega) (by omega) a
    rw [show q + 2 * n + 1 = q + p by omega] at s2
    rw [show q + n' = q + p + n by omega, s1, s2, s3]; omega
  have hsplit2 : ∀ a : Fin 3, traceCount (x + 1) (q + n' + 1) (q + 2 * n') a =
      traceCount (x + 1) (q + p + n + 1) (q + p + 2 * n) a +
      traceCount (x + 1) (q + 2 * p) (q + 2 * p) a +
      traceCount (x + 1) (q + 2 * p + 1) (q + 2 * p + n) a +
      traceCount (x + 1) (q + 2 * p + n + 1) (q + 2 * p + 2 * n) a := by
    intro a
    have s1 := traceCount_split (x := x + 1) (i := q + p + n + 1) (k := q + p + 2 * n)
      (j := q + 2 * p + 2 * n) (by omega) (by omega) a
    have s2 := traceCount_split (x := x + 1) (i := q + 2 * p) (k := q + 2 * p)
      (j := q + 2 * p + 2 * n) (by omega) (by omega) a
    have s3 := traceCount_split (x := x + 1) (i := q + 2 * p + 1) (k := q + 2 * p + n)
      (j := q + 2 * p + 2 * n) (by omega) (by omega) a
    rw [show q + p + 2 * n + 1 = q + 2 * p by omega] at s1
    rw [show q + n' + 1 = q + p + n + 1 by omega, show q + 2 * n' = q + 2 * p + 2 * n by omega,
      s1, s2, s3]; omega
  refine ⟨hnext_zero, ?_, ?_, ?_, ?_, hpi1_one, hp2_two, ?_, ?_⟩
  · rw [hsplit1 1, traceCount_self, hpi1_one, ite_eq_left rfl, hB3i_1]; omega
  · rw [hsplit1 2, traceCount_self, hpi1_one, ite_eq_right (by decide), hB3i_2]; omega
  · rw [hsplit2 2, traceCount_self, hp2_two, ite_eq_left rfl, hA3i2_2]; omega
  · rw [hsplit2 1, traceCount_self, hp2_two, ite_eq_right (by decide), hA3i2_1]; omega
  · intro t ht1 ht2
    exact ⟨hlemA (q + t) (by omega) (by omega), ha3i2_const _ (by omega) (by omega)⟩
  · intro t ht1 ht2
    refine ⟨hb3i_const _ (by omega) (by omega), ?_⟩
    have hpair := hlemB (q + t + p) (by omega) (by omega)
    rwa [show q + t + p + p = q + t + 2 * p by omega] at hpair

private lemma isOdomPeriodBlock_step {x i : ℕ} (hx : IsOdomPeriodBlock x)
    (hstart : odometerTrace (x + 1) (3 ^ (x + 2) * i) = 0) :
    odometerTrace (x + 1) (3 ^ (x + 2) * (i + 1)) = 0 ∧
    traceCount (x + 1) (3 ^ (x + 2) * i + 1)
      (3 ^ (x + 2) * i + odomHalfPeriod (x + 1)) 1 = 2 * odomHalfPeriod x + 1 ∧
    traceCount (x + 1) (3 ^ (x + 2) * i + 1)
      (3 ^ (x + 2) * i + odomHalfPeriod (x + 1)) 2 = 0 ∧
    traceCount (x + 1) (3 ^ (x + 2) * i + odomHalfPeriod (x + 1) + 1)
      (3 ^ (x + 2) * i + 2 * odomHalfPeriod (x + 1)) 2 = 2 * odomHalfPeriod x + 1 ∧
    traceCount (x + 1) (3 ^ (x + 2) * i + odomHalfPeriod (x + 1) + 1)
      (3 ^ (x + 2) * i + 2 * odomHalfPeriod (x + 1)) 1 = 0 ∧
    odometerTrace (x + 1) (3 ^ (x + 2) * i + 3 ^ (x + 1)) = 1 ∧
    odometerTrace (x + 1) (3 ^ (x + 2) * i + 2 * 3 ^ (x + 1)) = 2 ∧
    (∀ t, 1 ≤ t → t ≤ odomHalfPeriod x →
      ({odometerTrace (x + 1) (3 ^ (x + 2) * i + t),
        odometerTrace (x + 1) (3 ^ (x + 2) * i + t + 3 ^ (x + 1))} : Finset (Fin 3)) = {0, 1} ∧
      odometerTrace (x + 1) (3 ^ (x + 2) * i + t + 2 * 3 ^ (x + 1)) = 2) ∧
    (∀ t, odomHalfPeriod x + 1 ≤ t → t ≤ 2 * odomHalfPeriod x →
      odometerTrace (x + 1) (3 ^ (x + 2) * i + t) = 1 ∧
      ({odometerTrace (x + 1) (3 ^ (x + 2) * i + t + 3 ^ (x + 1)),
        odometerTrace (x + 1) (3 ^ (x + 2) * i + t + 2 * 3 ^ (x + 1))} : Finset (Fin 3)) =
        {0, 2}) := by
  rcases hx with ⟨hper, hzero, k, hk⟩
  set p := 3 ^ (x + 1); set p' := 3 ^ (x + 2)
  set n := odomHalfPeriod x; set n' := odomHalfPeriod (x + 1)
  have hp' : p' = 3 * p := pow_succ' 3 (x + 1)
  have hp_eq : p = 2 * n + 1 := (two_mul_odomHalfPeriod_add_one x).symm
  have hq0 : p * (3 * i) = p' * i := by rw [hp']; ring
  have hq1 : p * (3 * i + 1) = p' * i + p := by rw [hp']; ring
  have hq2 : p * (3 * i + 2) = p' * i + 2 * p := by rw [hp']; ring
  have hq3 : p' * i + 3 * p = p' * (i + 1) := by rw [hp']; ring
  have hk0 := hk (3 * i); rw [hq0] at hk0
  have hk1 := hk (3 * i + 1); rw [hq1] at hk1
  have hk2 := hk (3 * i + 2); rw [hq2] at hk2
  have hcore := isOdomPeriodBlock_step_core (q := p' * i) hp_eq (one_le_odomHalfPeriod x)
    (odomHalfPeriod_succ x) hper (hq0 ▸ hzero (3 * i)) (hq1 ▸ hzero (3 * i + 1))
    (hq2 ▸ hzero (3 * i + 2)) hk0 hk1 hk2 hstart
  rwa [hq3] at hcore

/-- Every cell `x : ℕ` satisfies the period-block invariant `IsOdomPeriodBlock x`. -/
theorem isOdomPeriodBlock_all (x : ℕ) : IsOdomPeriodBlock x := by
  induction x with
  | zero => exact isOdomPeriodBlock_zero
  | succ x ih =>
    have hzero' : ∀ i : ℕ, odometerTrace (x + 1) (3 ^ (x + 2) * i) = 0 := by
      intro i
      induction i with
      | zero => rw [mul_zero, odometerTrace_zero_time]
      | succ i ih_i => exact (isOdomPeriodBlock_step ih ih_i).1
    have hper' : ∀ t : ℕ, odometerTrace (x + 1) (t + 3 ^ (x + 2)) = odometerTrace (x + 1) t := by
      have hdiv : ∀ (i r : ℕ),
          odometerTrace (x + 1) (3 ^ (x + 2) * i + r) = odometerTrace (x + 1) r := by
        intro i r
        induction r with
        | zero => rw [add_zero, hzero' i, odometerTrace_zero_time]
        | succ r ih_r =>
          rw [← add_assoc, odometerTrace_succ_cell_succ, odometerTrace_succ_cell_succ, ih_r]
          have hxper : odometerTrace x (3 ^ (x + 2) * i + r) = odometerTrace x r := by
            have hmul : 3 ^ (x + 2) * i = (3 * i) * 3 ^ (x + 1) := by rw [pow_succ']; ring
            rw [hmul, add_comm]
            clear hzero' ih_r
            induction 3 * i with
            | zero => simp
            | succ m ih_m =>
              rw [Nat.succ_mul, ← add_assoc, ih.1, ih_m]
          rw [hxper]
      intro t
      simpa [mul_one, add_comm] using hdiv 1 t
    refine ⟨hper', hzero', odomHalfPeriod x, fun i ↦ ?_⟩
    have hstep := isOdomPeriodBlock_step ih (hzero' i)
    exact ⟨hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1⟩

/-- The trace `T_x` at cell `x : ℕ` is `3 ^ (x + 1)`-periodic. -/
theorem odometerTrace_periodic (x t : ℕ) :
    odometerTrace x (t + 3 ^ (x + 1)) = odometerTrace x t :=
  (isOdomPeriodBlock_all x).1 t

/-- Periodicity of `T_x` by any multiple of `3 ^ (x + 1)`. -/
lemma odometerTrace_add_mul_period (x t m : ℕ) :
    odometerTrace x (t + m * 3 ^ (x + 1)) = odometerTrace x t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc, odometerTrace_periodic, ih]

/-- Within each period `3 ^ (x + 2)` of `T_{x+1}`, every `t < 3 ^ (x + 1)` yields all three
states `{0, 1, 2}` at times `t`, `t + 3 ^ (x + 1)`, and `t + 2 * 3 ^ (x + 1)`. -/
lemma odometerTrace_triple_cover (x t : ℕ) (ht : t < 3 ^ (x + 1)) (a : Fin 3) :
    ∃ j : Fin 3, odometerTrace (x + 1) (t + j.1 * 3 ^ (x + 1)) = a := by
  have hstep := isOdomPeriodBlock_step (isOdomPeriodBlock_all x) (i := 0)
    (by rw [mul_zero, odometerTrace_zero_time])
  simp only [mul_zero, zero_add] at hstep
  have hp_eq : 3 ^ (x + 1) = 2 * odomHalfPeriod x + 1 := (two_mul_odomHalfPeriod_add_one x).symm
  by_cases ht0 : t = 0
  · subst ht0
    fin_cases a
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simpa using hstep.2.2.2.2.2.1⟩
    · exact ⟨2, by simpa using hstep.2.2.2.2.2.2.1⟩
  · by_cases htle : t ≤ odomHalfPeriod x
    · have hpair := hstep.2.2.2.2.2.2.2.1 t (by omega) htle
      have hab12 : ({(1 : Fin 3), 2} : Finset (Fin 3)) = {1, 2} := rfl
      rw [finset_pair_eq_zero_a_iff hab12] at hpair
      fin_cases a
      · rcases hpair.1 with ⟨h0, _⟩ | ⟨_, h0⟩
        · exact ⟨0, by simpa using h0⟩
        · exact ⟨1, by simpa using h0⟩
      · rcases hpair.1 with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact ⟨1, by simpa using h1⟩
        · exact ⟨0, by simpa using h1⟩
      · exact ⟨2, by simpa using hpair.2⟩
    · have hpair := hstep.2.2.2.2.2.2.2.2 t (by omega) (by omega)
      have hab21 : ({(2 : Fin 3), 1} : Finset (Fin 3)) = {1, 2} := by decide
      rw [finset_pair_eq_zero_a_iff hab21] at hpair
      fin_cases a
      · rcases hpair.2 with ⟨h0, _⟩ | ⟨_, h0⟩
        · exact ⟨1, by simpa using h0⟩
        · exact ⟨2, by simpa using h0⟩
      · exact ⟨0, by simpa using hpair.1⟩
      · rcases hpair.2 with ⟨_, h2⟩ | ⟨h2, _⟩
        · exact ⟨2, by simpa using h2⟩
        · exact ⟨1, by simpa using h2⟩

/-- Starting from `zeroSeq`, the first `n` cells cycle through every word `w : Fin n → Fin 3` in
time `< 3 ^ n`. -/
theorem forall_word_exists_iterate_zeroSeq (n : ℕ) (w : Fin n → Fin 3) :
    ∃ t < 3 ^ n, ∀ k : Fin n, (odometerSeqMap^[t] zeroSeq) k.1 = w k := by
  induction n with
  | zero => exact ⟨0, by decide, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    let u : Fin n → Fin 3 := fun k ↦ w k.castSucc
    obtain ⟨t₀, ht₀, hu⟩ := ih u
    cases n with
    | zero =>
      refine ⟨(w 0).1, (w 0).2, fun k ↦ ?_⟩
      rw [Fin.eq_zero k]
      change odometerTrace 0 (w 0).1 = w 0
      rw [odometerTrace_zero_cell]
      exact Fin.ext (Nat.mod_eq_of_lt (w 0).2)
    | succ x =>
      obtain ⟨j, hj⟩ := odometerTrace_triple_cover x t₀ ht₀ (w ⟨x + 1, Nat.lt_succ_self _⟩)
      refine ⟨t₀ + j.1 * 3 ^ (x + 1), ?_, fun k ↦ ?_⟩
      · have hjle : j.1 ≤ 2 := Nat.le_of_lt_succ j.2
        rw [show 3 ^ (x + 1 + 1) = 3 * 3 ^ (x + 1) by rw [pow_succ']]
        nlinarith
      · have hk_lt := k.2
        by_cases hk : k.1 < x + 1
        · change odometerTrace k.1 (t₀ + j.1 * 3 ^ (x + 1)) = w k
          have hdvd : 3 ^ (k.1 + 1) ∣ 3 ^ (x + 1) := Nat.pow_dvd_pow 3 hk
          rcases hdvd with ⟨q, hq⟩
          rw [hq, show j.1 * (3 ^ (k.1 + 1) * q) = (j.1 * q) * 3 ^ (k.1 + 1) by ring,
            odometerTrace_add_mul_period]
          exact hu ⟨k.1, hk⟩
        · have hkeq : k = ⟨x + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
          rw [hkeq]
          exact hj

/-- From ANY initial configuration `c : ℕ → Fin 3`, the first `n` cells are `3 ^ n`-periodic. -/
theorem odometerSeqMap_iterate_periodic_prefix (c : ℕ → Fin 3) (n t : ℕ) :
    ∀ k < n, odometerSeqMap^[t + 3 ^ n] c k = odometerSeqMap^[t] c k := by
  cases n with
  | zero => intro k hk; omega
  | succ m =>
    let w : Fin (m + 1) → Fin 3 := fun k ↦ c k.1
    obtain ⟨t₀, _, ht₀⟩ := forall_word_exists_iterate_zeroSeq (m + 1) w
    have heq : ∀ k ≤ m, odometerSeqMap^[t₀] zeroSeq k = c k := fun k hk ↦ ht₀ ⟨k, by omega⟩
    have hiter1 := odometerSeqMap_iterate_eq_of_eq_le heq (t + 3 ^ (m + 1))
    have hiter2 := odometerSeqMap_iterate_eq_of_eq_le heq t
    intro k hk
    rw [← hiter1 k (Nat.le_pred_of_lt hk), ← hiter2 k (Nat.le_pred_of_lt hk),
      ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    change odometerTrace k (t + 3 ^ (m + 1) + t₀) = odometerTrace k (t + t₀)
    have hdvd : 3 ^ (k + 1) ∣ 3 ^ (m + 1) := Nat.pow_dvd_pow 3 hk
    rcases hdvd with ⟨q, hq⟩
    rw [show t + 3 ^ (m + 1) + t₀ = (t + t₀) + q * 3 ^ (k + 1) by rw [hq]; ring,
      odometerTrace_add_mul_period]

/-- Prefix periodicity of `odometerSeqMap` by any multiple of `3 ^ n`. -/
lemma odometerSeqMap_iterate_periodic_prefix_mul (c : ℕ → Fin 3) (n s m : ℕ) :
    ∀ k < n, odometerSeqMap^[s + m * 3 ^ n] c k = odometerSeqMap^[s] c k := by
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    rw [Nat.succ_mul, ← add_assoc, odometerSeqMap_iterate_periodic_prefix c n _ k hk, ih k hk]

/-- From ANY initial configuration `c : ℕ → Fin 3`, the first `n` cells visit every word
`w : Fin n → Fin 3` in time `< 3 ^ n`. -/
theorem odometerSeqMap_iterate_hits_all_words (c : ℕ → Fin 3) (n : ℕ) (w : Fin n → Fin 3) :
    ∃ t < 3 ^ n, ∀ k : Fin n, (odometerSeqMap^[t] c) k.1 = w k := by
  let u : Fin n → Fin 3 := fun k ↦ c k.1
  obtain ⟨t₀, ht₀, hu⟩ := forall_word_exists_iterate_zeroSeq n u
  obtain ⟨s, hs, hw⟩ := forall_word_exists_iterate_zeroSeq n w
  cases n with
  | zero => exact ⟨0, by decide, fun k ↦ Fin.elim0 k⟩
  | succ m =>
    have hle : ∀ k ≤ m, c k = (odometerSeqMap^[t₀] zeroSeq) k := fun k hk ↦ (hu ⟨k, by omega⟩).symm
    by_cases hts : t₀ ≤ s
    · refine ⟨s - t₀, by omega, fun k ↦ ?_⟩
      rw [odometerSeqMap_iterate_eq_of_eq_le hle (s - t₀) k.1 (Nat.le_of_lt_succ k.2),
        ← Function.iterate_add_apply, Nat.sub_add_cancel hts]
      exact hw k
    · refine ⟨s + 3 ^ (m + 1) - t₀, by omega, fun k ↦ ?_⟩
      rw [odometerSeqMap_iterate_eq_of_eq_le hle (s + 3 ^ (m + 1) - t₀) k.1
        (Nat.le_of_lt_succ k.2), ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      have hper := odometerSeqMap_iterate_periodic_prefix zeroSeq (m + 1) s k.1 k.2
      rw [hper]
      exact hw k

/-- For any initial configuration `c : ℕ → Fin 3` and any `n : ℕ`, the time-to-prefix map on
`Fin (3 ^ n)` is a bijection onto `Fin n → Fin 3`. -/
theorem odometerSeqMap_iterate_prefix_bijective (c : ℕ → Fin 3) (n : ℕ) :
    Function.Bijective (fun (t : Fin (3 ^ n)) (k : Fin n) ↦ (odometerSeqMap^[t.1] c) k.1) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun w ↦ ?_, by simp⟩
  obtain ⟨t, ht, hw⟩ := odometerSeqMap_iterate_hits_all_words c n w
  exact ⟨⟨t, ht⟩, funext hw⟩

/-- From ANY initial configuration `c : ↥odometerDomain → Fin 3`, the first `n` cells visit every
word `w : Fin n → Fin 3` in time `< 3 ^ n`. -/
theorem odometerMap_iterate_hits_all_words (c : ↥odometerDomain → Fin 3) (n : ℕ)
    (w : Fin n → Fin 3) :
    ∃ t < 3 ^ n, ∀ k : Fin n, (odometerMap^[t] c) (odomCell k.1) = w k := by
  obtain ⟨t, ht, hw⟩ := odometerSeqMap_iterate_hits_all_words (odometerConfigEquiv c) n w
  refine ⟨t, ht, fun k ↦ ?_⟩
  rw [← odometerConfigEquiv_apply (odometerMap^[t] c) k.1,
    semiconj_odometerConfigEquiv.iterate_right t c]
  exact hw k

/-- The three-state odometer `odometerMap` is a minimal dynamical system. -/
theorem odometer_isMinimalMap : Dynamics.IsMinimalMap odometerMap := by
  rw [isMinimalMap_iff_cylinder]
  intro c e D hDX
  let n : ℕ := D.sup (fun x ↦ (x 0).toNat) + 1
  let w : Fin n → Fin 3 := fun k ↦ odometerConfigEquiv e k.1
  obtain ⟨t, _, hw⟩ := odometerMap_iterate_hits_all_words c n w
  refine ⟨t, ?_⟩
  rw [mem_cylinder_iff]
  intro x hxD
  have hlt : (x.1 0).toNat < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun y : Cell 1 ↦ (y 0).toNat) hxD)
  have hx_eq : x = odomCell (x.1 0).toNat := Subtype.ext (by
    ext i
    rw [Fin.eq_zero i, coe_odomCell, cell1_apply,
      Int.toNat_of_nonneg (mem_odometerDomain_iff.mp x.2)])
  have hres := hw ⟨(x.1 0).toNat, hlt⟩
  dsimp only [w] at hres
  rw [odometerConfigEquiv_apply] at hres
  rwa [hx_eq]

/-- The sequence-space odometer `odometerSeqMap` is a minimal dynamical system. -/
theorem odometerSeqMap_isMinimalMap : Dynamics.IsMinimalMap odometerSeqMap :=
  (isMinimalMap_iff_of_homeomorph semiconj_odometerConfigEquiv).mp odometer_isMinimalMap

/-- The three-state odometer `odometerMap` is topologically transitive. -/
theorem odometer_isTopologicallyTransitive : Dynamics.IsTopologicallyTransitive odometerMap :=
  odometer_isMinimalMap.isTopologicallyTransitive

end PeriodStructureAndMinimality

/-! ### 4. Absence of periodic points and the transitive `ℤ`-extension -/

section PeriodicPointsAndZExtension

/-- `odometerSeqMap` has no periodic points. -/
theorem odometerSeqMap_periodicPts : Function.periodicPts odometerSeqMap = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false, Function.mem_periodicPts]
  rintro ⟨p, hp_pos, hper⟩
  have hlt : p < 3 ^ p := Nat.lt_pow_self (by decide : 1 < 3)
  have hinj := (odometerSeqMap_iterate_prefix_bijective c p).1
  have heq : (fun k : Fin p ↦ (odometerSeqMap^[p] c) k.1) =
      (fun k : Fin p ↦ (odometerSeqMap^[0] c) k.1) := by
    ext k
    rw [hper.eq, Function.iterate_zero_apply]
  have hfin : (⟨p, hlt⟩ : Fin (3 ^ p)) = ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ := hinj heq
  have hp0 : p = 0 := congrArg Fin.val hfin
  omega

/-- The three-state odometer `odometerMap` has no periodic points. -/
theorem odometer_periodicPts : Function.periodicPts odometerMap = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have hmem := semiconj_odometerConfigEquiv.mapsTo_periodicPts hc
  rw [odometerSeqMap_periodicPts] at hmem
  exact hmem

/-- Explicit formulation: no configuration is mapped to itself by any positive iterate of
`odometerMap`. -/
theorem odometer_no_periodicPts (c : ↥odometerDomain → Fin 3) {p : ℕ} (hp : 0 < p) :
    odometerMap^[p] c ≠ c := fun h ↦ by
  have hc : c ∈ Function.periodicPts odometerMap := ⟨p, hp, h⟩
  rw [odometer_periodicPts] at hc
  exact hc

/-- Right-shift rule `f_→` on neighborhood `{-1, 0, 1}` mapping `p` to `p (-1)`. -/
def odomRightShiftRule : LocalRule (Fin 3) 1 where
  neighborhood := {cell1 (-1), cell1 0, cell1 1}
  neighborhood_nonempty := ⟨cell1 (-1), by simp⟩
  rule p := p ⟨cell1 (-1), by simp⟩

/-- Extension of the three-state odometer rule distribution to all of `ℤ`, using the right shift
`odomRightShiftRule` on negative cells `x < 0`. -/
def zExtensionOdometerNUCA : SubsetNUCA (Fin 3) 1 Set.univ where
  ruleSet := {odomRightShiftRule, odometerZeroRule, odometerNeighborRule}
  ruleSet_finite := Set.toFinite _
  dist x :=
    if x.1 0 < 0 then odomRightShiftRule
    else if x.1 0 = 0 then odometerZeroRule
    else odometerNeighborRule
  dist_mem x := by split_ifs <;> simp
  neighborhood_subset _ _ _ := trivial

/-- Evaluation of `zExtensionOdometerNUCA.fullMap` at negative cells `x 0 < 0`. -/
lemma zExtensionOdometer_fullMap_neg (c : Cell 1 → Fin 3) {x : Cell 1} (hx : x 0 < 0) :
    zExtensionOdometerNUCA.fullMap c x = c (x + cell1 (-1)) := by
  rw [SubsetNUCA.fullMap_apply]
  dsimp only [zExtensionOdometerNUCA]
  rw [ite_eq_left hx]
  rfl

/-- Evaluation of `zExtensionOdometerNUCA.fullMap` at cell `0`. -/
lemma zExtensionOdometer_fullMap_zero (c : Cell 1 → Fin 3) :
    zExtensionOdometerNUCA.fullMap c (cell1 0) = c (cell1 0) + 1 := by
  rw [SubsetNUCA.fullMap_apply]
  dsimp only [zExtensionOdometerNUCA]
  have hnot : ¬ (cell1 0) 0 < 0 := by simp
  have heq0 : (cell1 0) 0 = 0 := rfl
  rw [ite_eq_right hnot, ite_eq_left heq0]
  rfl

/-- Evaluation of `zExtensionOdometerNUCA.fullMap` at positive cells `0 < x 0`. -/
lemma zExtensionOdometer_fullMap_pos (c : Cell 1 → Fin 3) {x : Cell 1} (hx : 0 < x 0) :
    zExtensionOdometerNUCA.fullMap c x = odomStep (c (x + cell1 (-1))) (c x) := by
  rw [SubsetNUCA.fullMap_apply]
  dsimp only [zExtensionOdometerNUCA]
  have hnot : ¬ x 0 < 0 := by omega
  have hne0 : x 0 ≠ 0 := by omega
  rw [ite_eq_right hnot, ite_eq_right hne0]
  dsimp only [odometerNeighborRule]
  congr 2
  ext i
  rw [Fin.eq_zero i]
  simp

/-- Restriction map from `Cell 1 → Fin 3` to `ℕ → Fin 3`. -/
def toOdomSeq (c : Cell 1 → Fin 3) (n : ℕ) : Fin 3 := c (cell1 n)

@[simp, grind =]
lemma toOdomSeq_apply (c : Cell 1 → Fin 3) (n : ℕ) : toOdomSeq c n = c (cell1 n) := rfl

/-- `toOdomSeq` semiconjugates `zExtensionOdometerNUCA.fullMap` to `odometerSeqMap`. -/
theorem zExtensionOdometer_semiconj_toOdomSeq :
    Function.Semiconj toOdomSeq zExtensionOdometerNUCA.fullMap odometerSeqMap := fun c ↦ by
  ext n
  cases n with
  | zero =>
    rw [toOdomSeq_apply, Nat.cast_zero, zExtensionOdometer_fullMap_zero, odometerSeqMap_zero,
      toOdomSeq_apply, Nat.cast_zero]
  | succ n =>
    have hpos : 0 < (cell1 ((n + 1 : ℕ) : ℤ)) 0 := by simp
    rw [toOdomSeq_apply, zExtensionOdometer_fullMap_pos _ hpos,
      odometerSeqMap_succ, toOdomSeq_apply, toOdomSeq_apply]
    have hcell : cell1 ((n + 1 : ℕ) : ℤ) + cell1 (-1) = cell1 (n : ℤ) := by
      rw [← cell1_add]
      congr 1
      omega
    rw [hcell]

private lemma zExtensionOdometer_fullMap_iterate_neg (c : Cell 1 → Fin 3) (t : ℕ) {x : Cell 1}
    (hx : x 0 < 0) :
    (zExtensionOdometerNUCA.fullMap^[t] c) x = c (x + cell1 (-(t : ℤ))) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have hx' : (x + cell1 (-1)) 0 < 0 := by simp; omega
    rw [Function.iterate_succ_apply', zExtensionOdometer_fullMap_neg _ hx,
      ih hx', add_assoc, ← cell1_add, show (-1 : ℤ) + -(t : ℤ) = -((t + 1 : ℕ) : ℤ) by omega]

/-- The `ℤ`-extension `zExtensionOdometerNUCA.fullMap` has no periodic points. -/
theorem zExtensionOdometer_periodicPts_fullMap :
    Function.periodicPts zExtensionOdometerNUCA.fullMap = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have hmem := zExtensionOdometer_semiconj_toOdomSeq.mapsTo_periodicPts hc
  rw [odometerSeqMap_periodicPts] at hmem
  exact hmem

/-- The `ℤ`-extension `zExtensionOdometerNUCA.globalMap` has no periodic points. -/
theorem zExtensionOdometer_periodicPts_globalMap :
    Function.periodicPts zExtensionOdometerNUCA.globalMap = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have hmem := (SubsetNUCA.semiconj_fullDomainConfigEquiv
    zExtensionOdometerNUCA).mapsTo_periodicPts hc
  rw [zExtensionOdometer_periodicPts_fullMap] at hmem
  exact hmem

/-- The `ℤ`-extension `zExtensionOdometerNUCA.globalMap` is topologically transitive. -/
theorem zExtensionOdometer_isTopologicallyTransitive_globalMap :
    Dynamics.IsTopologicallyTransitive zExtensionOdometerNUCA.globalMap := by
  rw [isTopologicallyTransitive_iff_cylinder]
  intro c e D E _ _
  let cF : Cell 1 → Fin 3 := fullDomainConfigEquiv (Fin 3) 1 c
  let eF : Cell 1 → Fin 3 := fullDomainConfigEquiv (Fin 3) 1 e
  let R : ℕ := max (D.sup fun x ↦ (x 0).natAbs) (E.sup fun x ↦ (x 0).natAbs)
  let w : Fin (R + 1) → Fin 3 := fun k ↦ eF (cell1 k.1)
  obtain ⟨t₀, _, hw⟩ := odometerSeqMap_iterate_hits_all_words (toOdomSeq cF) (R + 1) w
  let t : ℕ := t₀ + R * 3 ^ (R + 1)
  have ht_ge : R ≤ t := by
    have hpow : 1 ≤ 3 ^ (R + 1) := Nat.one_le_pow _ _ (by decide)
    dsimp [t]
    nlinarith
  let c'F : Cell 1 → Fin 3 := fun x ↦
    if x 0 < -(R : ℤ) then eF (x + cell1 (t : ℤ)) else cF x
  let c' : ↥(Set.univ : Set (Cell 1)) → Fin 3 := (fullDomainConfigEquiv (Fin 3) 1).symm c'F
  refine ⟨t, zExtensionOdometerNUCA.globalMap^[t] c', ⟨c', ?_, rfl⟩, ?_⟩
  · rw [mem_cylinder_iff]
    intro x hxD
    have hx_le : (x.1 0).natAbs ≤ R :=
      le_trans (Finset.le_sup (f := fun y : Cell 1 ↦ (y 0).natAbs) hxD) (le_max_left _ _)
    have hnot : ¬ x.1 0 < -(R : ℤ) := by omega
    change c'F x.1 = c x
    dsimp only [c'F]
    rw [ite_eq_right hnot]
    rfl
  · rw [mem_cylinder_iff]
    intro x hxE
    have hx_le : (x.1 0).natAbs ≤ R :=
      le_trans (Finset.le_sup (f := fun y : Cell 1 ↦ (y 0).natAbs) hxE) (le_max_right _ _)
    have hsem :=
      (SubsetNUCA.semiconj_fullDomainConfigEquiv zExtensionOdometerNUCA).iterate_right t c'
    have hval : (zExtensionOdometerNUCA.globalMap^[t] c') x =
        (zExtensionOdometerNUCA.fullMap^[t] c'F) x.1 := by
      have h1 := congrFun hsem x.1
      rw [fullDomainConfigEquiv_apply] at h1
      have hc' : fullDomainConfigEquiv (Fin 3) 1 c' = c'F :=
        (fullDomainConfigEquiv (Fin 3) 1).apply_symm_apply c'F
      rw [hc'] at h1
      simpa [Subtype.eta] using h1
    rw [hval]
    by_cases hx_neg : x.1 0 < 0
    · rw [zExtensionOdometer_fullMap_iterate_neg c'F t hx_neg]
      have hlt_negR : (x.1 + cell1 (-(t : ℤ))) 0 < -(R : ℤ) := by
        simp; omega
      dsimp only [c'F]
      rw [ite_eq_left hlt_negR, add_assoc, ← cell1_add, neg_add_cancel, cell1_zero, add_zero]
      rfl
    · have hk_lt : (x.1 0).toNat < R + 1 := by omega
      have hx_eq : x.1 = cell1 ((x.1 0).toNat : ℤ) := by
        ext i; rw [Fin.eq_zero i, cell1_apply]; omega
      have htoOdom : toOdomSeq c'F = toOdomSeq cF := by
        funext n
        change c'F (cell1 n) = cF (cell1 n)
        have hnot : ¬ (cell1 (n : ℤ)) 0 < -(R : ℤ) := by simp
        dsimp only [c'F]
        exact ite_eq_right hnot
      have hres : (zExtensionOdometerNUCA.fullMap^[t] c'F) (cell1 ((x.1 0).toNat : ℤ)) =
          (odometerSeqMap^[t] (toOdomSeq cF)) (x.1 0).toNat := by
        change toOdomSeq (zExtensionOdometerNUCA.fullMap^[t] c'F) (x.1 0).toNat = _
        rw [zExtensionOdometer_semiconj_toOdomSeq.iterate_right t c'F, htoOdom]
      rw [hx_eq, hres, odometerSeqMap_iterate_periodic_prefix_mul _ _ _ _ _ hk_lt]
      have hw' := hw ⟨(x.1 0).toNat, hk_lt⟩
      dsimp only [w, eF] at hw'
      rw [← hx_eq, fullDomainConfigEquiv_apply] at hw'
      exact hw'

/-- The `ℤ`-extension `zExtensionOdometerNUCA.fullMap` is topologically transitive. -/
theorem zExtensionOdometer_isTopologicallyTransitive_fullMap :
    Dynamics.IsTopologicallyTransitive zExtensionOdometerNUCA.fullMap :=
  (isTopologicallyTransitive_iff_of_homeomorph
    (SubsetNUCA.semiconj_fullDomainConfigEquiv zExtensionOdometerNUCA)).mp
    zExtensionOdometer_isTopologicallyTransitive_globalMap

end PeriodicPointsAndZExtension

/-! ### 5. Second candidate odometer from Section 6 -/

section SecondCandidateOdometer

/-- Local transition function `h` at cells `i > 0` for the second candidate three-state odometer:
cycles `0 ↦ 1 ↦ 2 ↦ 0` when `left = 0`, and otherwise matches `odomStep`. -/
def secondOdomStep (left cur : Fin 3) : Fin 3 :=
  if left = 0 then cur + 1 else odomStep left cur

/-- Definitional unfolding of `secondOdomStep`. -/
lemma secondOdomStep_def (left cur : Fin 3) :
    secondOdomStep left cur = if left = 0 then cur + 1 else odomStep left cur := rfl

@[simp, grind =]
lemma secondOdomStep_zero_left (cur : Fin 3) : secondOdomStep 0 cur = cur + 1 := rfl

/-- Local rule `h` on neighborhood `{-1, 0}` for the second candidate three-state odometer. -/
def secondCandidateOdometerRule : LocalRule (Fin 3) 1 where
  neighborhood := {cell1 (-1), cell1 0}
  neighborhood_nonempty := ⟨cell1 0, by simp⟩
  rule p := secondOdomStep (p ⟨cell1 (-1), by simp⟩) (p ⟨cell1 0, by simp⟩)

/-- Subset NUCA `H_φ` on `odometerDomain = ℕ ⊆ ℤ` for the second candidate odometer. -/
def secondCandidateOdometerNUCA : SubsetNUCA (Fin 3) 1 odometerDomain where
  ruleSet := {odometerZeroRule, secondCandidateOdometerRule}
  ruleSet_finite := Set.toFinite _
  dist x := if x.1 0 = 0 then odometerZeroRule else secondCandidateOdometerRule
  dist_mem x := by split_ifs <;> simp
  neighborhood_subset x n hn := by
    refine mem_odometerDomain_iff.mpr ?_
    have hx := mem_odometerDomain_iff.mp x.2
    by_cases hx0 : x.1 0 = 0
    · rw [ite_eq_left hx0] at hn
      rcases Finset.mem_singleton.mp hn with rfl; simp [hx0]
    · rw [ite_eq_right hx0] at hn
      rcases Finset.mem_insert.mp hn with rfl | hn'
      · simp; omega
      · rw [Finset.mem_singleton.mp hn']; simp; omega

/-- Global update map `H_φ` of the second candidate three-state odometer. -/
def secondCandidateOdometerMap : (↥odometerDomain → Fin 3) → (↥odometerDomain → Fin 3) :=
  secondCandidateOdometerNUCA.globalMap

/-- Definitional unfolding of `secondCandidateOdometerMap`. -/
lemma secondCandidateOdometerMap_def :
    secondCandidateOdometerMap = secondCandidateOdometerNUCA.globalMap := rfl

/-- Constant-boundary characterization of `secondCandidateOdometerMap`: cell `0` behaves
identically to using `secondCandidateOdometerRule` uniformly with left neighbor fixed to `0`. -/
theorem secondCandidateOdometerMap_eq_uniform_boundary (c : ↥odometerDomain → Fin 3) (n : ℕ) :
    secondCandidateOdometerMap c (odomCell n) =
      secondOdomStep (if n = 0 then 0 else c (odomCell (n - 1))) (c (odomCell n)) := by
  cases n with
  | zero =>
    have hdist : secondCandidateOdometerNUCA.dist (odomCell 0) = odometerZeroRule := by
      dsimp only [secondCandidateOdometerNUCA]; exact ite_eq_left (by simp)
    rw [secondCandidateOdometerMap_def,
      localRule_eq_congr secondCandidateOdometerNUCA c (odomCell 0) odometerZeroRule hdist]
    dsimp only [odometerZeroRule, secondOdomStep]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine congrArg (· + 1) (congrArg c (Subtype.ext ?_))
    ext i; rw [Fin.eq_zero i]; simp
  | succ m =>
    have hdist : secondCandidateOdometerNUCA.dist (odomCell (m + 1)) =
        secondCandidateOdometerRule := by
      dsimp only [secondCandidateOdometerNUCA]; exact ite_eq_right (by simp; omega)
    rw [secondCandidateOdometerMap_def,
      localRule_eq_congr secondCandidateOdometerNUCA c (odomCell (m + 1)) _ hdist]
    dsimp only [secondCandidateOdometerRule]
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    refine congrArg (fun x ↦ secondOdomStep x (c _)) (congrArg c (Subtype.ext ?_))
    ext i; rw [Fin.eq_zero i]; simp

end SecondCandidateOdometer

end Papers.arxiv_2605_22762
