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

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2602_16877.QuadDefs
public import TauCeti.Combinatorics.Enumerative.Partition.BoxMove
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_16877.GLBound

/-!
# Quadratic Column Dimensions and Dominance Reductions

Single-column theory for quadratic configurations (`QuadColumn`, `QuadConfig`): elimination of
type-$m$ pairs (`elimM`), linear-correction bounds (`linCorr_bounds`), characterization of
achievable linear corrections and column dimensions (`AchievableLinCorr`, `AchievableColDim`,
`achievableLinCorr_iff_odd_list`, `achievableColDim_even_q`, `achievableColDim_odd_q`),
dominance monotonicity (`exists_quadColumn_of_isBoxMove_parts`,
`exists_quadColumn_le_of_dominates`), minimal column dimension, minimizers, near-quotient form,
negative-dimension columns (`quadMinColDim`, `quadMinColDim_minimizers`,
`quadMinColDim_eq_nearRem`, `neg_colDim_imp`), and explicit column/configuration examples
(`ex_half_col_linCorr`, `ex_third_col_linCorr`, `exQuadDimConfigA`, `exQuadDimConfigB`).

## Source correspondence

* `sec/2_minchar.tex` (`ex_quad_dim`)
* `sec/4_quadbound.tex` (`lem_typemtotypee`, `lem_lincorrbound`, unlabelled $(r/2, r/2)$ and
  $(r/3, r/3, r/3)$ example, `lem_colqq_qqa`, `prop_quadDelta_domorder`, `prop_quadmincoldim`,
  `lem_negcol`, near-quotient formula); formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

* `sec/4_quadbound.tex` (`lem_colqq_qqa`): the displayed sum writes
  $\sum_{j=1}^{s/2} \pm (\lambda^j - \lambda^{j+1})$ instead of disjoint adjacent pairs
  $\sum_{j=0}^{s/2 - 1} \pm (\lambda^{2j+1} - \lambda^{2j+2})$; see
  `lem_colqq_qqa_source_index_counterexample`.
* `sec/2_minchar.tex` (`ex_quad_dim`): the prose lists $(5^e, 5^f)$ in the second configuration
  whereas the figure has $(5^e, 5^e)$ (giving $l = 8$), and for $\beta = 4, l = \pm 8$ the
  dimensions $\beta - \varepsilon l$ are $12$ and $-4$ rather than $-4$ and $4$.
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Alternating-sum multiset lemmas and type-$m$ elimination -/

private theorem sort_eq_of_pairwise_coe {s : Multiset ℕ} {l : List ℕ}
    (hpw : l.Pairwise (· ≥ ·)) (hcoe : (l : Multiset ℕ) = s) : s.sort (· ≥ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq s (· ≥ ·)).trans hcoe.symm)).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) (Multiset.pairwise_sort s (· ≥ ·)) hpw

private theorem split_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (x : ℕ) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∀ a ∈ l₁, x ≤ a) ∧ (∀ b ∈ l₂, b < x) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a t ih =>
    have hpw := List.pairwise_cons.mp hl
    by_cases hax : x ≤ a
    · obtain ⟨l₁, l₂, hEq, h1, h2⟩ := ih hpw.2
      exact ⟨a :: l₁, l₂, by simp [hEq],
        fun y hy => (List.mem_cons.mp hy).elim (· ▸ hax) (h1 y), h2⟩
    · exact ⟨[], a :: t, rfl, by simp, fun y hy =>
        (List.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hpw.1 y hy'; omega)⟩

private theorem sort_add_between {s : Multiset ℕ} {u l₁ l₂ : List ℕ}
    (hEq : s.sort (· ≥ ·) = l₁ ++ l₂) (hu : u.Pairwise (· ≥ ·))
    (h1 : ∀ a ∈ l₁, ∀ y ∈ u, y ≤ a) (h2 : ∀ y ∈ u, ∀ b ∈ l₂, b ≤ y) :
    ((u : Multiset ℕ) + s).sort (· ≥ ·) = l₁ ++ (u ++ l₂) := by
  have hpw := Multiset.pairwise_sort s (· ≥ ·); rw [hEq, List.pairwise_append] at hpw
  refine sort_eq_of_pairwise_coe ?_ ?_
  · rw [List.pairwise_append, List.pairwise_append]
    exact ⟨hpw.1, ⟨hu, hpw.2.1, h2⟩,
      fun a ha b hb => (List.mem_append.mp hb).elim (h1 a ha b) (hpw.2.2 a ha b)⟩
  · have hs : (l₁ : Multiset ℕ) + (l₂ : Multiset ℕ) = s := by
      rw [Multiset.coe_add, ← hEq, Multiset.sort_eq]
    rw [← Multiset.coe_add, ← Multiset.coe_add, ← hs]; abel

/-- Prepending an element `≥` all elements of `s` shifts `multisetAltSum` to `a - altSum s`. -/
theorem multisetAltSum_cons_of_ge {a : ℕ} {s : Multiset ℕ} (ha : ∀ x ∈ s, x ≤ a) :
    multisetAltSum (a ::ₘ s) = (a : ℤ) - multisetAltSum s := by
  have hsort := sort_add_between (s := s) (u := [a]) (l₁ := []) (l₂ := s.sort (· ≥ ·)) rfl (by simp)
    (by simp) fun y hy b hb => by
      simp only [List.mem_singleton] at hy; subst hy; exact ha b ((Multiset.mem_sort _).mp hb)
  rw [show (([a] : List ℕ) : Multiset ℕ) + s = a ::ₘ s by simp, List.nil_append,
    List.singleton_append] at hsort
  rw [multisetAltSum_def, hsort, listAltSum_cons, multisetAltSum_def]

/-- Inserting a zero does not change `multisetAltSum`. -/
@[simp] theorem multisetAltSum_zero_cons (s : Multiset ℕ) :
    multisetAltSum (0 ::ₘ s) = multisetAltSum s := by
  have hsort := sort_add_between (s := s) (u := [0]) (l₁ := s.sort (· ≥ ·)) (l₂ := []) (by simp)
    (by simp) (fun a _ y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact Nat.zero_le a) (by simp)
  rw [show (([0] : List ℕ) : Multiset ℕ) + s = 0 ::ₘ s by simp, List.append_nil] at hsort
  rw [multisetAltSum_def, hsort, listAltSum_append_zero, multisetAltSum_def]

private theorem multisetAltSum_add_zeros {t z : Multiset ℕ} (hz : ∀ x ∈ z, x = 0) :
    multisetAltSum (t + z) = multisetAltSum t := by
  induction z using Multiset.induction_on with
  | empty => simp
  | cons a z ih =>
    have ha : a = 0 := hz a (Multiset.mem_cons_self a z); subst ha
    rw [Multiset.add_cons, multisetAltSum_zero_cons]
    exact ih fun x hx => hz x (Multiset.mem_cons_of_mem hx)

/-- Filtering out zeros preserves `multisetAltSum`. -/
@[simp] theorem multisetAltSum_filter_ne_zero (s : Multiset ℕ) :
    multisetAltSum (s.filter (· ≠ 0)) = multisetAltSum s := by
  conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) s]
  exact (multisetAltSum_add_zeros fun x hx => by simpa using (Multiset.mem_filter.mp hx).2).symm

/-- Inserting two equal parts into a multiset leaves `multisetAltSum` unchanged. -/
theorem multisetAltSum_add_pair (s : Multiset ℕ) (x : ℕ) :
    multisetAltSum (s + {x, x}) = multisetAltSum s := by
  obtain ⟨l₁, l₂, hEq, h1, h2⟩ := split_pairwise_ge (Multiset.pairwise_sort s (· ≥ ·)) x
  have hsort := sort_add_between (u := [x, x]) hEq (by simp)
    (fun a ha y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact h1 a ha)
    (fun y hy b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact (h2 b hb).le)
  rw [show (([x, x] : List ℕ) : Multiset ℕ) + s = s + {x, x} by rw [add_comm]; rfl] at hsort
  rw [multisetAltSum_def, hsort, multisetAltSum_def, hEq, listAltSum_append, listAltSum_append,
    listAltSum_append]
  simp only [listAltSum_cons, listAltSum_nil, List.length_cons, List.length_nil]; ring

/-- Adding two copies of any multiset leaves `multisetAltSum` unchanged. -/
theorem multisetAltSum_add_dup (s t : Multiset ℕ) :
    multisetAltSum (s + t + t) = multisetAltSum s := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [show s + (a ::ₘ t) + (a ::ₘ t) = (s + t + t) + {a, a} by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel,
      multisetAltSum_add_pair, ih]

namespace QuadColumn

/-- Replace all type-$m$ pairs in a `QuadColumn` with pairs of type $e$. -/
def elimM {r : ℕ} (col : QuadColumn r) : QuadColumn r where
  eParts := col.eParts + col.mParts + col.mParts; fParts := col.fParts; mParts := 0
  e_pos x hx := by
    simp only [Multiset.mem_add] at hx; rcases hx with (he | hm) | hm
    · exact col.e_pos x he
    · exact col.m_pos x hm
    · exact col.m_pos x hm
  f_pos := col.f_pos; m_pos := by simp
  sum_eq := by simp only [Multiset.sum_add, Multiset.sum_zero]; have := col.sum_eq; omega

@[simp] theorem elimM_mParts {r : ℕ} (col : QuadColumn r) : col.elimM.mParts = 0 := (rfl)
@[simp] theorem elimM_eParts {r : ℕ} (col : QuadColumn r) :
    col.elimM.eParts = col.eParts + col.mParts + col.mParts := (rfl)
@[simp] theorem elimM_fParts {r : ℕ} (col : QuadColumn r) : col.elimM.fParts = col.fParts := (rfl)

/-- Eliminating type-$m$ pairs preserves the underlying partition. -/
@[simp] theorem elimM_toPartition {r : ℕ} (col : QuadColumn r) :
    col.elimM.toPartition = col.toPartition := by
  ext1; simp only [toPartition_parts, elimM_eParts, elimM_fParts, elimM_mParts, add_zero]; abel

/-- Eliminating type-$m$ pairs preserves the column box dimension. -/
@[simp] theorem elimM_boxDim {r : ℕ} (col : QuadColumn r) (q : ℕ) :
    col.elimM.boxDim q = col.boxDim q := by rw [boxDim_def, boxDim_def, elimM_toPartition]

/-- Eliminating type-$m$ pairs preserves the column linear correction. -/
@[simp] theorem elimM_linCorr {r : ℕ} (col : QuadColumn r) (q : ℕ) :
    col.elimM.linCorr q = col.linCorr q := by
  rw [linCorr_def, linCorr_def, elimM_eParts, elimM_fParts, multisetAltSum_add_dup]

/-- Eliminating type-$m$ pairs preserves the column dimension. -/
@[simp] theorem elimM_dim {r : ℕ} (col : QuadColumn r) (ε : ℤˣ) (q : ℕ) :
    col.elimM.dim ε q = col.dim ε q := by rw [dim_def, dim_def, elimM_boxDim, elimM_linCorr]

end QuadColumn

namespace QuadConfig

/-- Replace all type-$m$ pairs in every column of a `QuadConfig` with pairs of type $e$. -/
def elimM {r : ℕ} (c : QuadConfig r) : QuadConfig r where
  eps := c.eps; q := c.q; q_pos := c.q_pos; q_sum := c.q_sum
  col i := (c.col i).elimM; part_le i x hx := c.part_le i x (by simpa using hx)

@[simp] theorem elimM_col {r : ℕ} (c : QuadConfig r) (i : Fin 3) :
    c.elimM.col i = (c.col i).elimM := (rfl)
theorem elimM_col_mParts {r : ℕ} (c : QuadConfig r) (i : Fin 3) :
    (c.elimM.col i).mParts = 0 := (rfl)
theorem elimM_col_toPartition {r : ℕ} (c : QuadConfig r) (i : Fin 3) :
    (c.elimM.col i).toPartition = (c.col i).toPartition := (c.col i).elimM_toPartition
@[simp] theorem elimM_boxDim {r : ℕ} (c : QuadConfig r) : c.elimM.boxDim = c.boxDim := by
  simp [boxDim_def, colBoxDim_def, elimM]
@[simp] theorem elimM_linCorr {r : ℕ} (c : QuadConfig r) : c.elimM.linCorr = c.linCorr := by
  simp [linCorr_def, colLinCorr_def, elimM]
@[simp] theorem elimM_dim {r : ℕ} (c : QuadConfig r) : c.elimM.dim = c.dim := by
  rw [dim_def, dim_def, elimM_boxDim, elimM_linCorr]; rfl
end QuadConfig
/-! ### Bounds on linear corrections -/
namespace QuadColumn

/-- Linear-correction bounds $-q \le l_i \le q$ for a quadratic column with parts $\le q$. -/
theorem linCorr_bounds {r q : ℕ} (col : QuadColumn r) (hq : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    -(q : ℤ) ≤ col.linCorr q ∧ col.linCorr q ≤ (q : ℤ) := by
  have he_le : multisetMaxPart col.eParts ≤ q :=
    multisetMaxPart_le_iff.mpr fun x hx => hq x (by simp [toPartition_parts, hx])
  have hf_le : multisetMaxPart col.fParts ≤ q :=
    multisetMaxPart_le_iff.mpr fun x hx => hq x (by simp [toPartition_parts, hx])
  have := multisetAltSum_bounds col.eParts; have := multisetAltSum_bounds col.fParts
  rw [linCorr_def]; constructor <;> omega

/-- Lower bound $\beta_i - q \le \Delta_i$ from the linear-correction bound. -/
theorem boxDim_sub_le_dim {r q : ℕ} (col : QuadColumn r) (ε : ℤˣ)
    (hq : ∀ x ∈ col.toPartition.parts, x ≤ q) : col.boxDim q - (q : ℤ) ≤ col.dim ε q := by
  have := col.linCorr_bounds hq; rw [dim_def]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> omega

end QuadColumn

namespace QuadConfig

/-- Global linear-correction bounds $-r \le l \le r$ for a non-overlapping quadratic
configuration. -/
theorem linCorr_bounds {r : ℕ} (c : QuadConfig r) : -(r : ℤ) ≤ c.linCorr ∧ c.linCorr ≤ (r : ℤ) := by
  have := (c.col 0).linCorr_bounds (c.part_le 0); have := (c.col 1).linCorr_bounds (c.part_le 1)
  have := (c.col 2).linCorr_bounds (c.part_le 2)
  have hq : (c.q 0 : ℤ) + (c.q 1 : ℤ) + (c.q 2 : ℤ) = (r : ℤ) := by exact_mod_cast c.q_sum
  rw [linCorr_def, colLinCorr_def, colLinCorr_def, colLinCorr_def]; constructor <;> omega

/-- Global lower bound $\beta - r \le \Delta$ for a non-overlapping quadratic configuration. -/
theorem boxDim_sub_le_dim {r : ℕ} (c : QuadConfig r) : c.boxDim - (r : ℤ) ≤ c.dim := by
  have := c.linCorr_bounds; rw [dim_def]
  rcases Int.units_eq_one_or c.eps with h | h <;> rw [h] <;> simp <;> omega

end QuadConfig

/-! ### Achievable linear corrections and column dimensions -/

/-- `v` is an achievable linear correction for partition `p` in a column of width `q`. -/
def AchievableLinCorr {r : ℕ} (q : ℕ) (p : Nat.Partition r) (v : ℤ) : Prop :=
  ∃ col : QuadColumn r, col.toPartition = p ∧ col.linCorr q = v

/-- Unfolding lemma for `AchievableLinCorr`. -/
@[simp] theorem achievableLinCorr_iff {r : ℕ} (q : ℕ) (p : Nat.Partition r) (v : ℤ) :
    AchievableLinCorr q p v ↔ ∃ col : QuadColumn r, col.toPartition = p ∧ col.linCorr q = v :=
  Iff.rfl

/-- `d` is an achievable quadratic column dimension for partition `p`, width `q`, and sign `ε`. -/
def AchievableColDim {r : ℕ} (ε : ℤˣ) (q : ℕ) (p : Nat.Partition r) (d : ℤ) : Prop :=
  ∃ col : QuadColumn r, col.toPartition = p ∧ col.dim ε q = d

/-- Unfolding lemma for `AchievableColDim`. -/
@[simp] theorem achievableColDim_iff {r : ℕ} (ε : ℤˣ) (q : ℕ) (p : Nat.Partition r) (d : ℤ) :
    AchievableColDim ε q p d ↔ ∃ col : QuadColumn r, col.toPartition = p ∧ col.dim ε q = d :=
  Iff.rfl

private theorem achievableColDim_iff_linCorr {r q : ℕ} {p : Nat.Partition r} (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      AchievableLinCorr q p ((ε : ℤ) * ((r : ℤ) * (q : ℤ) - (sumSqParts p : ℤ) - d)) := by
  constructor <;> rintro ⟨col, rfl, h⟩ <;> refine ⟨col, rfl, ?_⟩ <;>
    rw [QuadColumn.dim_def, QuadColumn.boxDim_def] at * <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at * <;> linarith

/-- Characterization of `AchievableLinCorr` via splitting `p.parts` into two multisets. -/
theorem achievableLinCorr_iff_split {r : ℕ} (q : ℕ) (p : Nat.Partition r) (v : ℤ) :
    AchievableLinCorr q p v ↔
      ∃ e f : Multiset ℕ, e + f = p.parts ∧
        (q : ℤ) - multisetAltSum e - multisetAltSum f = v := by
  constructor
  · rintro ⟨col, rfl, hv⟩
    refine ⟨col.elimM.eParts, col.elimM.fParts, ?_,
      by simpa [QuadColumn.linCorr_def] using (col.elimM_linCorr q).trans hv⟩
    have h := congrArg Nat.Partition.parts col.elimM_toPartition
    rwa [QuadColumn.toPartition_parts, QuadColumn.elimM_mParts, add_zero, add_zero] at h
  · rintro ⟨e, f, hef, hv⟩
    refine ⟨⟨e, f, 0,
      fun x hx => p.parts_pos (hef ▸ Multiset.mem_add.mpr (Or.inl hx)),
      fun x hx => p.parts_pos (hef ▸ Multiset.mem_add.mpr (Or.inr hx)), by simp, by
        have hsum := congrArg Multiset.sum hef
        simp only [Multiset.sum_add, p.parts_sum] at hsum; simp only [Multiset.sum_zero]; omega⟩,
      by ext1; simpa [QuadColumn.toPartition_parts] using hef,
      by simpa [QuadColumn.linCorr_def] using hv⟩

private theorem achievableLinCorr_iff_split_list {r : ℕ} (q : ℕ) (p : Nat.Partition r)
    {l : List ℕ} (hparts : (l.filter (· ≠ 0) : Multiset ℕ) = p.parts) (v : ℤ) :
    AchievableLinCorr q p v ↔
      ∃ e f : Multiset ℕ, e + f = (l : Multiset ℕ) ∧
        (q : ℤ) - multisetAltSum e - multisetAltSum f = v := by
  rw [achievableLinCorr_iff_split]
  have hflt : ((l : Multiset ℕ).filter (· ≠ 0)) = p.parts := by
    simpa [Multiset.filter_coe] using hparts
  constructor
  · rintro ⟨e, f, hef, hv⟩
    refine ⟨e + (l : Multiset ℕ).filter (fun x => ¬ x ≠ 0), f,
      by rw [add_right_comm, hef, ← hflt, Multiset.filter_add_not], ?_⟩
    rw [multisetAltSum_add_zeros fun x hx => by simpa using (Multiset.mem_filter.mp hx).2]; exact hv
  · rintro ⟨e, f, hef, hv⟩
    exact ⟨e.filter (· ≠ 0), f.filter (· ≠ 0), by rw [← Multiset.filter_add, hef, hflt],
      by simpa only [multisetAltSum_filter_ne_zero] using hv⟩

private theorem exists_split_peel_max {a : ℕ} {s : Multiset ℕ} (ha : ∀ x ∈ s, x ≤ a) (q v : ℤ) :
    (∃ e f : Multiset ℕ, e + f = a ::ₘ s ∧ q - multisetAltSum e - multisetAltSum f = v) ↔
    (∃ e f : Multiset ℕ, e + f = s ∧
      (-1 : ℤ) * multisetAltSum e - (-1 : ℤ) * multisetAltSum f = q - (a : ℤ) - v) := by
  constructor
  · rintro ⟨e, f, hef, hv⟩
    rcases Multiset.mem_add.mp (hef ▸ Multiset.mem_cons_self a s) with hae | haf
    · obtain ⟨e', rfl⟩ := Multiset.exists_cons_of_mem hae
      have hef' : e' + f = s := (Multiset.cons_inj_right a).mp (by simpa using hef)
      have ha' : ∀ x ∈ e', x ≤ a := fun x hx => ha x (hef' ▸ Multiset.mem_add.mpr (Or.inl hx))
      refine ⟨e', f, hef', ?_⟩; rw [multisetAltSum_cons_of_ge ha'] at hv; linarith
    · obtain ⟨f', rfl⟩ := Multiset.exists_cons_of_mem haf
      have hef' : e + f' = s := (Multiset.cons_inj_right a).mp (by simpa using hef)
      have ha' : ∀ x ∈ f', x ≤ a := fun x hx => ha x (hef' ▸ Multiset.mem_add.mpr (Or.inr hx))
      refine ⟨f', e, add_comm e f' ▸ hef', ?_⟩; rw [multisetAltSum_cons_of_ge ha'] at hv; linarith
  · rintro ⟨e, f, hef, hv⟩
    exact ⟨a ::ₘ e, f, by rw [Multiset.cons_add, hef],
      by rw [multisetAltSum_cons_of_ge fun x hx => ha x (hef ▸ Multiset.mem_add.mpr (Or.inl hx))]
         linarith⟩

private theorem split_signed_step {a b : ℕ} {t e f : Multiset ℕ} {se w : ℤ}
    (hse : se = 1 ∨ se = -1) (ha : ∀ x ∈ b ::ₘ t, x ≤ a) (hb : ∀ x ∈ t, x ≤ b)
    (hef : e + f = a ::ₘ b ::ₘ t) (hw : se * multisetAltSum e - se * multisetAltSum f = w) :
    ∃ (s0 : ℤ) (e' f' : Multiset ℕ) (se' : ℤ),
      (s0 = 1 ∨ s0 = -1) ∧ (se' = 1 ∨ se' = -1) ∧ e' + f' = t ∧
      w = s0 * ((a : ℤ) - (b : ℤ)) + (se' * multisetAltSum e' - se' * multisetAltSum f') := by
  have haux {e f : Multiset ℕ} (se : ℤ) (hse : se = 1 ∨ se = -1)
      (hef : e + f = a ::ₘ b ::ₘ t) (hae : a ∈ e)
      (hw : se * multisetAltSum e - se * multisetAltSum f = w) :
      ∃ (s0 : ℤ) (e' f' : Multiset ℕ) (se' : ℤ),
        (s0 = 1 ∨ s0 = -1) ∧ (se' = 1 ∨ se' = -1) ∧ e' + f' = t ∧
        w = s0 * ((a : ℤ) - (b : ℤ)) + (se' * multisetAltSum e' - se' * multisetAltSum f') := by
    obtain ⟨e₁, rfl⟩ := Multiset.exists_cons_of_mem hae
    have hef₁ : e₁ + f = b ::ₘ t := (Multiset.cons_inj_right a).mp (by simpa using hef)
    have ha₁ : ∀ x ∈ e₁, x ≤ a := fun x hx => ha x (hef₁ ▸ Multiset.mem_add.mpr (Or.inl hx))
    rcases Multiset.mem_add.mp (hef₁ ▸ Multiset.mem_cons_self b t) with hbe | hbf
    · obtain ⟨e₂, rfl⟩ := Multiset.exists_cons_of_mem hbe
      have hef₂ : e₂ + f = t := (Multiset.cons_inj_right b).mp (by simpa using hef₁)
      refine ⟨se, e₂, f, se, hse, hse, hef₂, ?_⟩
      rw [← hw, multisetAltSum_cons_of_ge ha₁,
        multisetAltSum_cons_of_ge fun x hx => hb x (hef₂ ▸ Multiset.mem_add.mpr (Or.inl hx))]; ring
    · obtain ⟨f₁, rfl⟩ := Multiset.exists_cons_of_mem hbf
      have hef₂ : e₁ + f₁ = t := (Multiset.cons_inj_right b).mp (by simpa using hef₁)
      refine ⟨se, e₁, f₁, -se, hse, by omega, hef₂, ?_⟩
      rw [← hw, multisetAltSum_cons_of_ge ha₁,
        multisetAltSum_cons_of_ge fun x hx => hb x (hef₂ ▸ Multiset.mem_add.mpr (Or.inr hx))]; ring
  rcases Multiset.mem_add.mp (hef ▸ Multiset.mem_cons_self a (b ::ₘ t)) with hae | haf
  · exact haux se hse hef hae hw
  · exact haux (-se) (by omega) (add_comm e f ▸ hef) haf (by rw [← hw]; ring)

private theorem exists_split_signed_altSum_iff :
    ∀ (m : ℕ) (l : List ℕ), l.Pairwise (· ≥ ·) → (hlen : l.length = 2 * m) →
      ∀ (se : ℤ), (se = 1 ∨ se = -1) → ∀ (w : ℤ),
        (∃ e f : Multiset ℕ, e + f = (l : Multiset ℕ) ∧
          se * multisetAltSum e - se * multisetAltSum f = w) ↔
        (∃ s : Fin m → ℤ, (∀ j, s j = 1 ∨ s j = -1) ∧
          w = ∑ j : Fin m, s j *
            ((l[2 * j.1]'(by omega) : ℤ) - (l[2 * j.1 + 1]'(by omega) : ℤ)))
  | 0, l, _, hlen, _, _, w => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [Multiset.coe_nil, add_eq_zero, Fin.sum_univ_zero]
    exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, hw⟩ => ⟨Fin.elim0, fun j => j.elim0, by
        simp only [multisetAltSum_zero, mul_zero, sub_self] at hw; exact hw.symm⟩,
      fun ⟨_, _, hw⟩ => ⟨0, 0, ⟨rfl, rfl⟩, by simp [hw]⟩⟩
  | m + 1, [], _, hlen, _, _, _ => by simp at hlen
  | m + 1, [_], _, hlen, _, _, _ => by simp at hlen; omega
  | m + 1, a :: b :: t, hpw, hlen, se, hse, w => by
    have hpw_a := List.pairwise_cons.mp hpw; have hpw_b := List.pairwise_cons.mp hpw_a.2
    have ht_len : t.length = 2 * m := by simp at hlen; omega
    have ha_ge : ∀ x ∈ b ::ₘ (t : Multiset ℕ), x ≤ a := fun x hx =>
      hpw_a.1 x (by rcases Multiset.mem_cons.mp hx with rfl | hx' <;> simp_all)
    have hb_ge : ∀ x ∈ (t : Multiset ℕ), x ≤ b := fun x hx => hpw_b.1 x (Multiset.mem_coe.mp hx)
    have htail_sum (s : Fin (m + 1) → ℤ) :
        ∑ j : Fin (m + 1), s j * (((a :: b :: t)[2 * j.1]'(by omega) : ℤ) -
            ((a :: b :: t)[2 * j.1 + 1]'(by omega) : ℤ)) =
        s 0 * ((a : ℤ) - (b : ℤ)) +
          ∑ j : Fin m, s j.succ *
            ((t[2 * j.1]'(by omega) : ℤ) - (t[2 * j.1 + 1]'(by omega) : ℤ)) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, mul_zero, zero_add, List.getElem_cons_zero,
        List.getElem_cons_succ, Fin.val_succ]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      simp only [show 2 * (j.1 + 1) = (2 * j.1 + 1) + 1 by omega, List.getElem_cons_succ]
    constructor
    · rintro ⟨e, f, hef, hw⟩
      obtain ⟨s0, e', f', se', hs0, hse', hef', hw'⟩ := split_signed_step hse ha_ge hb_ge hef hw
      obtain ⟨s', hs', htail⟩ :=
        (exists_split_signed_altSum_iff m t hpw_b.2 ht_len se' hse'
          (se' * multisetAltSum e' - se' * multisetAltSum f')).mp ⟨e', f', hef', rfl⟩
      exact ⟨Fin.cons s0 s', fun j => Fin.cases hs0 hs' j,
        by rw [htail_sum]; simpa [Fin.cons_zero, Fin.cons_succ, htail] using hw'⟩
    · rintro ⟨s, hs, hw⟩; rw [htail_sum] at hw
      obtain ⟨e', f', hef', htail⟩ :=
        (exists_split_signed_altSum_iff m t hpw_b.2 ht_len se hse _).mpr
          ⟨fun j => s j.succ, fun j => hs j.succ, rfl⟩
      have hab : b ≤ a := hpw_a.1 b (by simp)
      have ha_c {u : Multiset ℕ} (hu : ∀ x ∈ u, x ≤ b) : ∀ x ∈ b ::ₘ u, x ≤ a := fun x hx =>
        (Multiset.mem_cons.mp hx).elim (· ▸ hab) fun hx' => (hu x hx').trans hab
      have hbe : ∀ x ∈ e', x ≤ b := fun x hx => hb_ge x (hef' ▸ Multiset.mem_add.mpr (Or.inl hx))
      have hbf : ∀ x ∈ f', x ≤ b := fun x hx => hb_ge x (hef' ▸ Multiset.mem_add.mpr (Or.inr hx))
      rcases (by rcases hs 0 with h1 | h1 <;> rcases hse with h2 | h2 <;> omega :
          s 0 = se ∨ s 0 = -se) with hs0 | hs0
      · refine ⟨a ::ₘ b ::ₘ e', f', by rw [Multiset.cons_add, Multiset.cons_add, hef']; rfl, ?_⟩
        rw [hw, hs0, ← htail, multisetAltSum_cons_of_ge (ha_c hbe),
          multisetAltSum_cons_of_ge hbe]; ring
      · refine ⟨e', a ::ₘ b ::ₘ f', by rw [Multiset.add_cons, Multiset.add_cons, hef']; rfl, ?_⟩
        rw [hw, hs0, ← htail, multisetAltSum_cons_of_ge (ha_c hbf),
          multisetAltSum_cons_of_ge hbf]; ring

private theorem exists_split_signed_cons_cons_same {q : ℕ} {s : Multiset ℕ} (hs : ∀ x ∈ s, x ≤ q)
    (se w : ℤ) :
    (∃ e f : Multiset ℕ, e + f = q ::ₘ q ::ₘ s ∧
      se * multisetAltSum e - se * multisetAltSum f = w) ↔
    (∃ e f : Multiset ℕ, e + f = s ∧ se * multisetAltSum e - se * multisetAltSum f = w) := by
  have hfwd {e f : Multiset ℕ} (se : ℤ) (hef : e + f = q ::ₘ q ::ₘ s) (hqe : q ∈ e)
      (hw : se * multisetAltSum e - se * multisetAltSum f = w) :
      ∃ e' f' : Multiset ℕ, e' + f' = s ∧ se * multisetAltSum e' - se * multisetAltSum f' = w := by
    obtain ⟨e₁, rfl⟩ := Multiset.exists_cons_of_mem hqe
    have hef₁ : e₁ + f = q ::ₘ s := (Multiset.cons_inj_right q).mp (by simpa using hef)
    rcases Multiset.mem_add.mp (hef₁ ▸ Multiset.mem_cons_self q s) with hqe₁ | hqf₁
    · obtain ⟨e₂, rfl⟩ := Multiset.exists_cons_of_mem hqe₁
      have hef₂ : e₂ + f = s := (Multiset.cons_inj_right q).mp (by simpa using hef₁)
      have hpair : q ::ₘ q ::ₘ e₂ = e₂ + {q, q} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
      exact ⟨e₂, f, hef₂, by rwa [hpair, multisetAltSum_add_pair] at hw⟩
    · obtain ⟨f₁, rfl⟩ := Multiset.exists_cons_of_mem hqf₁
      have hef₂ : e₁ + f₁ = s := (Multiset.cons_inj_right q).mp (by simpa using hef₁)
      refine ⟨f₁, e₁, add_comm e₁ f₁ ▸ hef₂, ?_⟩
      rw [multisetAltSum_cons_of_ge fun x hx => hs x (hef₂ ▸ Multiset.mem_add.mpr (Or.inl hx)),
        multisetAltSum_cons_of_ge fun x hx => hs x (hef₂ ▸ Multiset.mem_add.mpr (Or.inr hx))] at hw
      rw [← hw]; ring
  constructor
  · rintro ⟨e, f, hef, hw⟩
    rcases Multiset.mem_add.mp (hef ▸ Multiset.mem_cons_self q (q ::ₘ s)) with hqe | hqf
    · exact hfwd se hef hqe hw
    · obtain ⟨e', f', hef', hw'⟩ := hfwd (-se) (add_comm e f ▸ hef) hqf (by rw [← hw]; ring)
      exact ⟨f', e', add_comm e' f' ▸ hef', by rw [← hw']; ring⟩
  · rintro ⟨e, f, hef, hw⟩
    exact ⟨e + {q, q}, f,
      by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, ← hef]; abel,
      by rwa [multisetAltSum_add_pair]⟩

private theorem exists_split_signed_replicate_two {q : ℕ} {s : Multiset ℕ} (hs : ∀ x ∈ s, x ≤ q)
    (n : ℕ) (se w : ℤ) :
    (∃ e f : Multiset ℕ, e + f = Multiset.replicate (2 * n) q + s ∧
      se * multisetAltSum e - se * multisetAltSum f = w) ↔
    (∃ e f : Multiset ℕ, e + f = s ∧ se * multisetAltSum e - se * multisetAltSum f = w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrep : Multiset.replicate (2 * (n + 1)) q + s =
        q ::ₘ q ::ₘ (Multiset.replicate (2 * n) q + s) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [Multiset.cons_add]
    have hle : ∀ x ∈ Multiset.replicate (2 * n) q + s, x ≤ q := fun x hx =>
      (Multiset.mem_add.mp hx).elim (fun h => (Multiset.eq_of_mem_replicate h).le) (hs x)
    rw [hrep, exists_split_signed_cons_cons_same hle, ih]

/-- Odd-length characterization of achievable linear corrections: for a non-increasing list `l`
of length `2 * m + 1` whose positive entries equal `p.parts`, the achievable linear corrections
are precisely $q - l_0 - \sum_{j=0}^{m-1} s_j (l_{2j+1} - l_{2j+2})$ with $s_j \in \{1, -1\}$. -/
theorem achievableLinCorr_iff_odd_list {r q m : ℕ} {p : Nat.Partition r} {l : List ℕ}
    (hpw : l.Pairwise (· ≥ ·)) (hlen : l.length = 2 * m + 1)
    (hparts : (l.filter (· ≠ 0) : Multiset ℕ) = p.parts) (v : ℤ) :
    AchievableLinCorr q p v ↔
      ∃ s : Fin m → ℤ, (∀ j, s j = 1 ∨ s j = -1) ∧
        v = (q : ℤ) - (l[0]'(by omega) : ℤ) -
          ∑ j : Fin m, s j *
            ((l[2 * j.1 + 1]'(by omega) : ℤ) - (l[2 * j.1 + 2]'(by omega) : ℤ)) := by
  rw [achievableLinCorr_iff_split_list q p hparts]
  match l with
  | [] => simp at hlen
  | a :: t =>
    have hpw_a := List.pairwise_cons.mp hpw
    have ht_len : t.length = 2 * m := by simp at hlen; omega
    have hge : ∀ x ∈ (t : Multiset ℕ), x ≤ a := fun x hx => hpw_a.1 x (Multiset.mem_coe.mp hx)
    change (∃ e f : Multiset ℕ, e + f = a ::ₘ (t : Multiset ℕ) ∧ _) ↔ _
    rw [exists_split_peel_max hge,
      exists_split_signed_altSum_iff m t hpw_a.2 ht_len (-1) (Or.inr rfl)]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, by linarith⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, by linarith⟩⟩

/-- Even-length characterization of achievable linear corrections, obtained by appending a
trailing zero. -/
theorem achievableLinCorr_iff_even_list {r q m : ℕ} {p : Nat.Partition r} {l : List ℕ}
    (hpw : l.Pairwise (· ≥ ·)) (hlen : l.length = 2 * m)
    (hparts : (l.filter (· ≠ 0) : Multiset ℕ) = p.parts) (v : ℤ) :
    AchievableLinCorr q p v ↔
      ∃ s : Fin m → ℤ, (∀ j, s j = 1 ∨ s j = -1) ∧
        v = (q : ℤ) - (l.getD 0 0 : ℤ) -
          ∑ j : Fin m, s j *
            ((l.getD (2 * j.1 + 1) 0 : ℤ) - (l.getD (2 * j.1 + 2) 0 : ℤ)) := by
  have hpw' : (l ++ [0]).Pairwise (· ≥ ·) := List.pairwise_append.mpr ⟨hpw, by simp, fun a _ b hb =>
    by simp only [List.mem_singleton] at hb; subst hb; exact Nat.zero_le a⟩
  rw [achievableLinCorr_iff_odd_list (m := m) hpw' (by simp [hlen])
    (by simpa [List.filter_append] using hparts)]
  have hget (k : ℕ) (hk : k < (l ++ [0]).length) : (l ++ [0])[k]'hk = l.getD k 0 := by
    by_cases hkl : k < l.length
    · rw [List.getElem_append_left hkl, List.getD_eq_getElem _ _ hkl]
    · have hk_eq : k = l.length := by simp at hk; omega
      subst hk_eq; rw [List.getElem_append_right (le_refl _)]; simp [List.getD]
  simp only [hget]

/-- Whenever `q` is a part of `p` and bounds all parts of `p`, achievable linear corrections are
symmetric under negation. -/
theorem achievableLinCorr_neg_iff_of_mem {r q : ℕ} {p : Nat.Partition r}
    (hq_mem : q ∈ p.parts) (hq_le : ∀ x ∈ p.parts, x ≤ q) (v : ℤ) :
    AchievableLinCorr q p v ↔ AchievableLinCorr q p (-v) := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hq_mem
  have hs_le : ∀ x ∈ s, x ≤ q := fun x hx => hq_le x (hs ▸ Multiset.mem_cons_of_mem hx)
  rw [achievableLinCorr_iff_split, achievableLinCorr_iff_split, hs,
    exists_split_peel_max hs_le, exists_split_peel_max hs_le]
  exact ⟨fun ⟨e, f, hef, hv⟩ => ⟨f, e, add_comm e f ▸ hef, by linarith⟩,
    fun ⟨e, f, hef, hv⟩ => ⟨f, e, add_comm e f ▸ hef, by linarith⟩⟩

/-- Whenever `q` is a part of `p` and bounds all parts of `p`, the set of achievable column
dimensions is independent of the sign $\varepsilon \in \{1, -1\}$. -/
theorem achievableColDim_indep_eps {r q : ℕ} {p : Nat.Partition r}
    (hq_mem : q ∈ p.parts) (hq_le : ∀ x ∈ p.parts, x ≤ q) (ε₁ ε₂ : ℤˣ) (d : ℤ) :
    AchievableColDim ε₁ q p d ↔ AchievableColDim ε₂ q p d := by
  rw [achievableColDim_iff_linCorr, achievableColDim_iff_linCorr]
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · rfl
  · simpa using achievableLinCorr_neg_iff_of_mem hq_mem hq_le
      ((r : ℤ) * (q : ℤ) - (sumSqParts p : ℤ) - d)
  · simpa using (achievableLinCorr_neg_iff_of_mem hq_mem hq_le
      ((r : ℤ) * (q : ℤ) - (sumSqParts p : ℤ) - d)).symm
  · rfl

/-- Column box dimension of a partition with parts `(q, ..., q, a_1, ..., a_t)` equals
$\sum_j a_j (q - a_j)$. -/
theorem columnBoxDim_replicate_append {r q k : ℕ} {p : Nat.Partition r} {a : List ℕ}
    (hale : ∀ x ∈ a, x ≤ q)
    (hparts : ((List.replicate k q ++ a).filter (· ≠ 0) : Multiset ℕ) = p.parts) :
    columnBoxDim r q p = (a.map fun x => x * (q - x)).sum := by
  have hp_le : ∀ x ∈ p.parts, x ≤ q := fun x hx => by
    rw [← hparts] at hx
    rcases List.mem_append.mp (List.mem_filter.mp (Multiset.mem_coe.mp hx)).1 with h1 | h2
    · exact (List.eq_of_mem_replicate h1).le
    · exact hale x h2
  rw [columnBoxDim_eq_sum_mul_sub p hp_le, ← hparts, Multiset.map_coe, Multiset.sum_coe,
    List.filter_append, List.map_append, List.sum_append]
  have hrep : (((List.replicate k q).filter (· ≠ 0)).map fun x => x * (q - x)).sum = 0 :=
    List.sum_eq_zero fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      simp [List.eq_of_mem_replicate (List.mem_filter.mp hx).1]
  have ha_flt : ∀ u : List ℕ,
      ((u.filter (· ≠ 0)).map fun x => x * (q - x)).sum = (u.map fun x => x * (q - x)).sum := by
    intro u; induction u with
    | nil => rfl
    | cons x t ih =>
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, zero_mul, List.sum_cons, zero_add, ih]
      · simp only [List.filter_cons, hx.ne', ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          List.map_cons, List.sum_cons, ih]
  rw [hrep, zero_add, ha_flt]

private theorem achievableColDim_odd_prefix {r q n m : ℕ} {p : Nat.Partition r} {b : List ℕ}
    (hb : b.Pairwise (· ≥ ·)) (hble : ∀ x ∈ b, x ≤ q) (hblen : b.length = 2 * m)
    (hparts : ((List.replicate (2 * n + 1) q ++ b).filter (· ≠ 0) : Multiset ℕ) = p.parts)
    (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      ∃ s : Fin m → ℤ, (∀ j, s j = 1 ∨ s j = -1) ∧
        d = (columnBoxDim r q p : ℤ) +
          ∑ j : Fin m, s j *
            ((b[2 * j.1]'(by omega) : ℤ) - (b[2 * j.1 + 1]'(by omega) : ℤ)) := by
  have hp_le : ∀ x ∈ p.parts, x ≤ q := fun x hx => by
    rw [← hparts] at hx
    rcases List.mem_append.mp (List.mem_filter.mp (Multiset.mem_coe.mp hx)).1 with h1 | h2
    · exact (List.eq_of_mem_replicate h1).le
    · exact hble x h2
  rw [achievableColDim_iff_linCorr, ← cast_columnBoxDim p hp_le,
    achievableLinCorr_iff_split_list q p hparts]
  have hcoe : ((List.replicate (2 * n + 1) q ++ b : List ℕ) : Multiset ℕ) =
      q ::ₘ (Multiset.replicate (2 * n) q + (b : Multiset ℕ)) := by
    rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.replicate_succ, Multiset.cons_add]
  have hge_all : ∀ x ∈ Multiset.replicate (2 * n) q + (b : Multiset ℕ), x ≤ q := fun x hx =>
    (Multiset.mem_add.mp hx).elim (fun h => (Multiset.eq_of_mem_replicate h).le)
      (fun h => hble x (Multiset.mem_coe.mp h))
  rw [hcoe, exists_split_peel_max hge_all,
    exists_split_signed_replicate_two (fun x hx => hble x (Multiset.mem_coe.mp hx)) n,
    exists_split_signed_altSum_iff m b hb hblen (-1) (Or.inr rfl)]
  constructor <;> rintro ⟨s, hs, hv⟩ <;>
    refine ⟨fun j => (ε : ℤ) * s j, fun j => by
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases hs j with h' | h' <;> simp [h'], ?_⟩ <;>
    (simp only [mul_assoc, ← Finset.mul_sum]
     rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at hv ⊢ <;> linarith)

/-- Achievable column dimensions for $(q, \dots, q, a_0, \dots, a_{2m})$ with an even positive
number $2n$ of parts of size $q$ and $2m + 1$ trailing entries $a_j \le q$. -/
theorem achievableColDim_even_q {r q n m : ℕ} {p : Nat.Partition r} {a : List ℕ}
    (hn : 1 ≤ n) (ha : a.Pairwise (· ≥ ·)) (hale : ∀ x ∈ a, x ≤ q) (halen : a.length = 2 * m + 1)
    (hparts : ((List.replicate (2 * n) q ++ a).filter (· ≠ 0) : Multiset ℕ) = p.parts)
    (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      ∃ (s0 : ℤ) (s : Fin m → ℤ), (s0 = 1 ∨ s0 = -1) ∧ (∀ j, s j = 1 ∨ s j = -1) ∧
        d = (columnBoxDim r q p : ℤ) + s0 * ((q : ℤ) - (a[0]'(by omega) : ℤ)) +
          ∑ j : Fin m, s j *
            ((a[2 * j.1 + 1]'(by omega) : ℤ) - (a[2 * j.1 + 2]'(by omega) : ℤ)) := by
  have hrep : List.replicate (2 * n) q ++ a = List.replicate (2 * (n - 1) + 1) q ++ (q :: a) := by
    rw [show 2 * n = (2 * (n - 1) + 1) + 1 by omega, List.replicate_add, List.append_assoc]; simp
  rw [hrep] at hparts
  have hqa_len : (q :: a).length = 2 * (m + 1) := by simp [halen]; omega
  rw [achievableColDim_odd_prefix (n := n - 1) (m := m + 1) (List.pairwise_cons.mpr ⟨hale, ha⟩)
    (fun x hx => (List.mem_cons.mp hx).elim (· ▸ le_rfl) (hale x)) hqa_len hparts]
  have hsum (s : Fin (m + 1) → ℤ) :
      ∑ j : Fin (m + 1), s j *
        (((q :: a)[2 * j.1]'(by omega) : ℤ) - ((q :: a)[2 * j.1 + 1]'(by omega) : ℤ)) =
      s 0 * ((q : ℤ) - (a[0]'(by omega) : ℤ)) +
        ∑ j : Fin m, s j.succ *
          ((a[2 * j.1 + 1]'(by omega) : ℤ) - (a[2 * j.1 + 2]'(by omega) : ℤ)) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, mul_zero, zero_add, List.getElem_cons_zero,
      List.getElem_cons_succ, Fin.val_succ]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp only [show 2 * (j.1 + 1) = (2 * j.1 + 1) + 1 by omega, List.getElem_cons_succ]
  exact ⟨fun ⟨s, hs, hd⟩ => ⟨s 0, fun j => s j.succ, hs 0, fun j => hs j.succ,
      by rw [hd, hsum]; ring⟩,
    fun ⟨s0, s, hs0, hs, hd⟩ => ⟨Fin.cons s0 s, fun j => Fin.cases hs0 hs j,
      by rw [hd, hsum]; simp only [Fin.cons_zero, Fin.cons_succ]; ring⟩⟩

/-- Achievable column dimensions for $(q, \dots, q, a_0, \dots, a_{2m-1})$ with an odd number
$2n + 1$ of parts of size $q$ and $2m$ trailing entries $a_j \le q$. -/
theorem achievableColDim_odd_q {r q n m : ℕ} {p : Nat.Partition r} {a : List ℕ}
    (ha : a.Pairwise (· ≥ ·)) (hale : ∀ x ∈ a, x ≤ q) (halen : a.length = 2 * m)
    (hparts : ((List.replicate (2 * n + 1) q ++ a).filter (· ≠ 0) : Multiset ℕ) = p.parts)
    (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q p d ↔
      ∃ s : Fin m → ℤ, (∀ j, s j = 1 ∨ s j = -1) ∧
        d = (columnBoxDim r q p : ℤ) +
          ∑ j : Fin m, s j *
            ((a[2 * j.1]'(by omega) : ℤ) - (a[2 * j.1 + 1]'(by omega) : ℤ)) :=
  achievableColDim_odd_prefix ha hale halen hparts ε d

/-- Counterexample witnessing the index typo in `lem_colqq_qqa`: for $q = 10$ and partition
$(10, 9, 8, 5, 1)$ of $33$, the linear correction $5$ is achievable (yet not of the form
$10 - 10 - s_0(9 - 8) - s_1(8 - 5)$ for $s_0, s_1 \in \{1, -1\}$), whereas
$4 = 10 - 10 - (-1)(9 - 8) - (-1)(8 - 5)$ is not achievable. -/
theorem lem_colqq_qqa_source_index_counterexample :
    ∃ p : Nat.Partition 33, p.parts = {10, 9, 8, 5, 1} ∧
      (∀ x ∈ p.parts, x ≤ 10) ∧ AchievableLinCorr 10 p 5 ∧
      (∀ s0 s1 : ℤ, (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) →
        (10 : ℤ) - 10 - s0 * (9 - 8) - s1 * (8 - 5) ≠ 5) ∧
      ((10 : ℤ) - 10 - (-1) * (9 - 8) - (-1) * (8 - 5) = 4 ∧ ¬ AchievableLinCorr 10 p 4) := by
  let p : Nat.Partition 33 := ⟨{10, 9, 8, 5, 1}, by decide, by decide⟩
  refine ⟨p, rfl, by decide, ?_, fun s0 s1 hs0 hs1 => by
    rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> norm_num, by norm_num, ?_⟩
  · refine ⟨⟨{10, 9, 8, 5}, {1}, 0, by decide, by decide, by simp, by decide⟩,
      by ext1; simp only [QuadColumn.toPartition_parts, add_zero, p]; decide, ?_⟩
    have hsort : ({10, 9, 8, 5} : Multiset ℕ).sort (· ≥ ·) = [10, 9, 8, 5] :=
      sort_eq_of_pairwise_coe (by decide) (by decide)
    simp only [QuadColumn.linCorr_def, multisetAltSum_singleton]
    rw [multisetAltSum_def, hsort]; simp only [listAltSum_cons, listAltSum_nil]; norm_num
  · rintro ⟨col, _, hlin⟩
    have := multisetAltSum_emod_two col.eParts; have := multisetAltSum_emod_two col.fParts
    have : (col.eParts.sum : ℤ) + (col.fParts.sum : ℤ) + 2 * (col.mParts.sum : ℤ) = 33 := by
      exact_mod_cast col.sum_eq
    rw [QuadColumn.linCorr_def] at hlin; omega

/-! ### Dominance monotonicity of quadratic column dimension -/

/-- Incrementing one element of a multiset by $1$ changes `multisetAltSum` by at most $1$. -/
theorem multisetAltSum_succ_cons_abs_sub_le (x : ℕ) (s : Multiset ℕ) :
    |multisetAltSum ((x + 1) ::ₘ s) - multisetAltSum (x ::ₘ s)| ≤ 1 := by
  obtain ⟨l₁, l₂, hEq, h1, h2⟩ := split_pairwise_ge (Multiset.pairwise_sort s (· ≥ ·)) (x + 1)
  have hs1 := sort_add_between (u := [x + 1]) hEq (by simp)
    (fun a ha _ hy => by rw [List.mem_singleton.mp hy]; exact h1 a ha)
    (fun _ hy b hb => by rw [List.mem_singleton.mp hy]; exact (h2 b hb).le)
  have hs0 := sort_add_between (u := [x]) hEq (by simp)
    (fun a ha _ hy => by rw [List.mem_singleton.mp hy]; have := h1 a ha; omega)
    (fun _ hy b hb => by rw [List.mem_singleton.mp hy]; have := h2 b hb; omega)
  have hcoe (y : ℕ) : (([y] : List ℕ) : Multiset ℕ) + s = y ::ₘ s := by simp
  rw [hcoe, List.singleton_append] at hs1 hs0
  rw [multisetAltSum_def, multisetAltSum_def, hs1, hs0, listAltSum_append, listAltSum_append]
  simp only [listAltSum_cons, Nat.cast_add, Nat.cast_one]
  rw [show listAltSum l₁ + (-1 : ℤ) ^ l₁.length * ((x : ℤ) + 1 - listAltSum l₂) -
      (listAltSum l₁ + (-1 : ℤ) ^ l₁.length * ((x : ℤ) - listAltSum l₂)) =
      (-1 : ℤ) ^ l₁.length by ring]
  rcases Nat.even_or_odd l₁.length with h | h <;> simp [h.neg_one_pow] <;> norm_num

/-- Removing one occurrence of `1` from a multiset changes `multisetAltSum` by at most $1$. -/
theorem multisetAltSum_one_cons_abs_sub_le (s : Multiset ℕ) :
    |multisetAltSum (1 ::ₘ s) - multisetAltSum s| ≤ 1 := by
  simpa using multisetAltSum_succ_cons_abs_sub_le 0 s

private theorem exists_split_replace_one {x : ℕ} {s e f y : Multiset ℕ} (hef : e + f = x ::ₘ s)
    (hy : ∀ t : Multiset ℕ, |multisetAltSum (y + t) - multisetAltSum (x ::ₘ t)| ≤ 1) :
    ∃ e' f' : Multiset ℕ, e' + f' = y + s ∧
      |(multisetAltSum e' + multisetAltSum f') - (multisetAltSum e + multisetAltSum f)| ≤ 1 := by
  rcases Multiset.mem_add.mp (hef ▸ Multiset.mem_cons_self x s) with hxe | hxf
  · obtain ⟨e₀, rfl⟩ := Multiset.exists_cons_of_mem hxe
    have hef₀ : e₀ + f = s := (Multiset.cons_inj_right x).mp (by simpa using hef)
    exact ⟨y + e₀, f, by rw [add_assoc, hef₀], by simpa [add_sub_add_right_eq_sub] using hy e₀⟩
  · obtain ⟨f₀, rfl⟩ := Multiset.exists_cons_of_mem hxf
    have hef₀ : e + f₀ = s := (Multiset.cons_inj_right x).mp (by simpa using hef)
    exact ⟨e, y + f₀, by rw [add_left_comm, hef₀], by simpa [add_sub_add_left_eq_sub] using hy f₀⟩

private theorem pair_le_of_isBoxMove {r a b : ℕ} {p₁ p₂ : Nat.Partition r} (hba : b < a)
    (hmove : p₁.parts + {a, b + 1} = p₂.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0)) :
    ({a, b + 1} : Multiset ℕ) ≤ p₂.parts := by
  rw [Multiset.le_iff_count]; intro x
  have hc := congrArg (Multiset.count x) hmove; simp only [Multiset.count_add] at hc
  by_cases hx : x = a ∨ x = b + 1
  · have : (({a + 1, b} : Multiset ℕ).filter (· ≠ 0)).count x = 0 :=
      Multiset.count_eq_zero.mpr fun h => by
        have := (Multiset.mem_filter.mp h).1; simp [Multiset.insert_eq_cons] at this; omega
    omega
  · have : ({a, b + 1} : Multiset ℕ).count x = 0 := Multiset.count_eq_zero.mpr fun h => by
      simp [Multiset.insert_eq_cons] at h; omega
    omega

private theorem sumSqParts_of_isBoxMove {r a b : ℕ} {p₁ p₂ : Nat.Partition r}
    (hmove : p₁.parts + {a, b + 1} = p₂.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0)) :
    (sumSqParts p₁ : ℤ) - (sumSqParts p₂ : ℤ) = 2 * ((a : ℤ) - (b : ℤ)) := by
  have hsum := congrArg (fun m : Multiset ℕ => (m.map (· ^ 2)).sum) hmove
  have hflt : ((({a + 1, b} : Multiset ℕ).filter (· ≠ 0)).map (· ^ 2)).sum =
      (a + 1) ^ 2 + b ^ 2 := by
    rw [Multiset.insert_eq_cons,
      Multiset.filter_cons_of_pos (p := (· ≠ 0)) {b} (Nat.succ_ne_zero a)]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [Multiset.filter_singleton]
    · simp [Multiset.filter_singleton, hb.ne']
  simp only [Multiset.map_add, Multiset.sum_add] at hsum; rw [hflt] at hsum
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hsum
  have hsumZ := congrArg (Nat.cast (R := ℤ)) hsum
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hsumZ
  rw [sumSqParts_def, sumSqParts_def]; linarith

/-- Single box-move inequality for quadratic columns: if `p₂.IsBoxMove p₁` moves a box from a
part of size `b + 1` to a part of size `a` (`b < a`), then every `QuadColumn r` with partition
`p₂` is dominated in dimension by a `QuadColumn r` with partition `p₁`, with an explicit gap of
at least $2(a - b - 1)$. -/
theorem exists_quadColumn_of_isBoxMove_parts {r q a b : ℕ} {ε : ℤˣ}
    {p₁ p₂ : Nat.Partition r} (hba : b < a)
    (hmove : p₁.parts + {a, b + 1} = p₂.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0))
    (col₂ : QuadColumn r) (hcol₂ : col₂.toPartition = p₂) :
    ∃ col₁ : QuadColumn r, col₁.toPartition = p₁ ∧
      col₁.dim ε q + 2 * ((a : ℤ) - (b : ℤ) - 1) ≤ col₂.dim ε q := by
  have hpair := pair_le_of_isBoxMove hba hmove
  set e := col₂.elimM.eParts; set f := col₂.elimM.fParts; set rest := p₂.parts - {a, b + 1}
  have hp2_eq : p₂.parts = a ::ₘ (b + 1) ::ₘ rest := by
    rw [← tsub_add_cancel_of_le hpair, add_comm]
    simp only [rest, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have hef : e + f = a ::ₘ (b + 1) ::ₘ rest := by
    have h := congrArg Nat.Partition.parts col₂.elimM_toPartition
    rwa [hcol₂, hp2_eq, QuadColumn.toPartition_parts, QuadColumn.elimM_mParts, add_zero, add_zero]
      at h
  let bOpt : Multiset ℕ := ({b} : Multiset ℕ).filter (· ≠ 0)
  have hp1_eq : p₁.parts = bOpt + (a + 1) ::ₘ rest := by
    have h2 : p₁.parts = rest + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0) :=
      add_right_cancel (b := {a, b + 1}) (by
        rw [hmove, add_right_comm, tsub_add_cancel_of_le hpair])
    have hflt : ({a + 1, b} : Multiset ℕ).filter (· ≠ 0) = (a + 1) ::ₘ bOpt := by
      rw [Multiset.insert_eq_cons,
        Multiset.filter_cons_of_pos (p := (· ≠ 0)) {b} (Nat.succ_ne_zero a)]
    rw [h2, hflt, Multiset.add_cons, Multiset.add_cons, add_comm rest bOpt]
  obtain ⟨e₁, f₁, hef₁, hd1⟩ := exists_split_replace_one (y := {a + 1}) hef fun t => by
    simpa using multisetAltSum_succ_cons_abs_sub_le a t
  have hef₁' : e₁ + f₁ = (b + 1) ::ₘ ((a + 1) ::ₘ rest) := by
    rw [hef₁]; simp only [Multiset.singleton_add]; exact Multiset.cons_swap _ _ _
  obtain ⟨e₂, f₂, hef₂, hd2⟩ := exists_split_replace_one (y := bOpt) hef₁' fun t => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simpa [bOpt, Multiset.filter_singleton, abs_sub_comm] using
        multisetAltSum_one_cons_abs_sub_le t
    · simpa [bOpt, Multiset.filter_singleton, hb.ne', abs_sub_comm] using
        multisetAltSum_succ_cons_abs_sub_le b t
  rw [← hp1_eq] at hef₂
  let col₁ : QuadColumn r := ⟨e₂, f₂, 0,
    fun x hx => p₁.parts_pos (hef₂ ▸ Multiset.mem_add.mpr (Or.inl hx)),
    fun x hx => p₁.parts_pos (hef₂ ▸ Multiset.mem_add.mpr (Or.inr hx)), by simp, by
      have hsum := congrArg Multiset.sum hef₂
      simp only [Multiset.sum_add, p₁.parts_sum] at hsum; simp only [Multiset.sum_zero]; omega⟩
  have hcol₁ : col₁.toPartition = p₁ := by
    ext1; simpa [QuadColumn.toPartition_parts, col₁] using hef₂
  refine ⟨col₁, hcol₁, ?_⟩
  have hsq := sumSqParts_of_isBoxMove hmove
  have htri : |(multisetAltSum e₂ + multisetAltSum f₂) -
      (multisetAltSum e + multisetAltSum f)| ≤ 2 := by
    have h12 := abs_add_le
      ((multisetAltSum e₂ + multisetAltSum f₂) - (multisetAltSum e₁ + multisetAltSum f₁))
      ((multisetAltSum e₁ + multisetAltSum f₁) - (multisetAltSum e + multisetAltSum f))
    rw [sub_add_sub_cancel] at h12; linarith
  have hlin_diff : -2 ≤ col₁.linCorr q - col₂.linCorr q ∧ col₁.linCorr q - col₂.linCorr q ≤ 2 := by
    apply abs_le.mp; rw [← col₂.elimM_linCorr q, QuadColumn.linCorr_def, QuadColumn.linCorr_def]
    change |((q : ℤ) - multisetAltSum e₂ - multisetAltSum f₂) -
      ((q : ℤ) - multisetAltSum e - multisetAltSum f)| ≤ 2
    rw [show ((q : ℤ) - multisetAltSum e₂ - multisetAltSum f₂) -
      ((q : ℤ) - multisetAltSum e - multisetAltSum f) =
      -((multisetAltSum e₂ + multisetAltSum f₂) - (multisetAltSum e + multisetAltSum f)) by ring,
      abs_neg]; exact htri
  rw [QuadColumn.dim_def, QuadColumn.dim_def, QuadColumn.boxDim_def, QuadColumn.boxDim_def,
    hcol₁, hcol₂]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> linarith

/-- Weak monotonicity under a single box move. -/
theorem exists_quadColumn_le_of_isBoxMove {r q : ℕ} {ε : ℤˣ} {p₁ p₂ : Nat.Partition r}
    (hmove : p₂.IsBoxMove p₁) (col₂ : QuadColumn r) (hcol₂ : col₂.toPartition = p₂) :
    ∃ col₁ : QuadColumn r, col₁.toPartition = p₁ ∧ col₁.dim ε q ≤ col₂.dim ε q := by
  obtain ⟨a, b, hba, hparts⟩ := Nat.Partition.isBoxMove_iff.mp hmove
  obtain ⟨col₁, hcol₁, hle⟩ :=
    exists_quadColumn_of_isBoxMove_parts (q := q) (ε := ε) hba hparts col₂ hcol₂
  exact ⟨col₁, hcol₁, by omega⟩

/-- Strict monotonicity under a box move with gap $(a + 1) - b > 2$. -/
theorem exists_quadColumn_lt_of_isBoxMove_parts {r q a b : ℕ} {ε : ℤˣ}
    {p₁ p₂ : Nat.Partition r} (hba : b + 1 < a)
    (hmove : p₁.parts + {a, b + 1} = p₂.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0))
    (col₂ : QuadColumn r) (hcol₂ : col₂.toPartition = p₂) :
    ∃ col₁ : QuadColumn r, col₁.toPartition = p₁ ∧ col₁.dim ε q < col₂.dim ε q := by
  obtain ⟨col₁, hcol₁, hle⟩ := exists_quadColumn_of_isBoxMove_parts (q := q) (ε := ε)
    (by omega : b < a) hmove col₂ hcol₂
  exact ⟨col₁, hcol₁, by omega⟩

/-- Dominance monotonicity for quadratic columns: if `p₁` dominates `p₂`, then any column
dimension achieved on `p₂` is bounded below by one achieved on `p₁`. -/
theorem exists_quadColumn_le_of_dominates {r q : ℕ} {ε : ℤˣ} {p₁ p₂ : Nat.Partition r}
    (hdom : p₁.Dominates p₂) (col₂ : QuadColumn r) (hcol₂ : col₂.toPartition = p₂) :
    ∃ col₁ : QuadColumn r, col₁.toPartition = p₁ ∧ col₁.dim ε q ≤ col₂.dim ε q := by
  have hrt := Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mp hdom; clear hdom
  induction hrt with
  | refl => exact ⟨col₂, hcol₂, le_rfl⟩
  | tail _ hstep ih =>
    obtain ⟨col_mid, hmid, hle1⟩ := ih
    obtain ⟨col₁, hcol₁, hle2⟩ := exists_quadColumn_le_of_isBoxMove hstep col_mid hmid
    exact ⟨col₁, hcol₁, hle2.trans hle1⟩

/-! ### Minimal quadratic column dimension and negative-dimension columns -/

/-- The minimal quadratic column dimension for rank `r` and column width `q`:
$k(q - k) - q + k$ when $\lfloor r/q \rfloor$ is even, and $k(q - k) - k$ when
$\lfloor r/q \rfloor$ is odd, where $k = r \bmod q$. -/
def quadMinColDim (r q : ℕ) : ℤ :=
  if (r / q) % 2 = 0 then
    ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) - (q : ℤ) + ((r % q : ℕ) : ℤ)
  else
    ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) - ((r % q : ℕ) : ℤ)

/-- Definitional expansion of `quadMinColDim`. -/
theorem quadMinColDim_def (r q : ℕ) :
    quadMinColDim r q =
      if (r / q) % 2 = 0 then
        ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) - (q : ℤ) + ((r % q : ℕ) : ℤ)
      else
        ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) - ((r % q : ℕ) : ℤ) := (rfl)

private theorem greedyPartition_parts_filter {r q : ℕ} (hq : 0 < q) (b : List ℕ)
    (hb : (b.filter (· ≠ 0) : Multiset ℕ) = if r % q = 0 then 0 else {r % q}) :
    ((List.replicate (r / q) q ++ b).filter (· ≠ 0) : Multiset ℕ) =
      (greedyPartition r q hq).parts := by
  rw [List.filter_append, ← Multiset.coe_add, hb,
    List.filter_eq_self.mpr fun x hx => by simpa [List.eq_of_mem_replicate hx] using hq.ne',
    Multiset.coe_replicate, greedyPartition_parts]

private theorem greedyPartition_le {r q : ℕ} (hq : 0 < q) :
    ∀ x ∈ (greedyPartition r q hq).parts, x ≤ q := fun _ hx => greedyPartition_part_le r q hq hx

private theorem achievableColDim_greedy_iff {r q : ℕ} (hq : 0 < q) (hqr : q ≤ r)
    (ε : ℤˣ) (d : ℤ) :
    AchievableColDim ε q (greedyPartition r q hq) d ↔
      if (r / q) % 2 = 0 then
        d = ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) + ((q : ℤ) - ((r % q : ℕ) : ℤ)) ∨
        d = ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) - ((q : ℤ) - ((r % q : ℕ) : ℤ))
      else
        d = ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) + ((r % q : ℕ) : ℤ) ∨
        d = ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) - ((r % q : ℕ) : ℤ) := by
  have hm_pos : 1 ≤ r / q := Nat.div_pos hqr hq; have hk_lt : r % q < q := Nat.mod_lt r hq
  have hbox_nat := columnBoxDim_greedyPartition r q hq
  rcases Nat.mod_two_eq_zero_or_one (r / q) with hm | hm
  · simp only [hm, ↓reduceIte]
    have hfl := greedyPartition_parts_filter (r := r) hq [r % q]
      (by by_cases hk : r % q = 0 <;> simp [hk])
    rw [show r / q = 2 * ((r / q) / 2) by omega] at hfl
    rw [achievableColDim_even_q (m := 0) (by omega) (by simp)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hk_lt.le) rfl hfl,
      hbox_nat, Nat.cast_mul, Nat.cast_sub hk_lt.le]
    simp only [Fin.sum_univ_zero, add_zero, List.getElem_cons_zero]
    exact ⟨fun ⟨s0, _, hs0, _, hd⟩ => hs0.elim (fun h => Or.inl (by rw [h] at hd; linarith))
        (fun h => Or.inr (by rw [h] at hd; linarith)),
      fun hd => hd.elim (fun h => ⟨1, Fin.elim0, Or.inl rfl, fun j => j.elim0, by linarith⟩)
        (fun h => ⟨-1, Fin.elim0, Or.inr rfl, fun j => j.elim0, by linarith⟩)⟩
  · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hfl := greedyPartition_parts_filter (r := r) hq [r % q, 0]
      (by by_cases hk : r % q = 0 <;> simp [hk])
    rw [show r / q = 2 * ((r / q) / 2) + 1 by omega] at hfl
    rw [achievableColDim_odd_q (m := 1) (by simp)
      (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hk_lt.le) fun hx' => by
        rw [List.mem_singleton.mp hx']; exact Nat.zero_le q) rfl hfl,
      hbox_nat, Nat.cast_mul, Nat.cast_sub hk_lt.le]
    simp only [Fin.sum_univ_one, Fin.val_zero, mul_zero, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.cast_zero, sub_zero]
    exact ⟨fun ⟨s, hs, hd⟩ => (hs 0).elim (fun h => Or.inl (by rw [h] at hd; linarith))
        (fun h => Or.inr (by rw [h] at hd; linarith)),
      fun hd => hd.elim (fun h => ⟨fun _ => 1, fun _ => Or.inl rfl, by linarith⟩)
        (fun h => ⟨fun _ => -1, fun _ => Or.inr rfl, by linarith⟩)⟩

/-- Universal lower bound: every quadratic column of width `q > 0` with parts at most `q` has
dimension at least `quadMinColDim r q`. -/
theorem quadMinColDim_le_colDim {r q : ℕ} (hq : 0 < q) (ε : ℤˣ) (col : QuadColumn r)
    (hparts : ∀ x ∈ col.toPartition.parts, x ≤ q) : quadMinColDim r q ≤ col.dim ε q := by
  obtain ⟨col₀, hcol₀, hle⟩ := exists_quadColumn_le_of_dominates (q := q) (ε := ε)
    (greedyPartition_dominates hq col.toPartition hparts) col rfl
  refine le_trans ?_ hle; have hk_lt : r % q < q := Nat.mod_lt r hq
  by_cases hqr : q ≤ r
  · have hach := (achievableColDim_greedy_iff hq hqr ε (col₀.dim ε q)).mp ⟨col₀, hcol₀, rfl⟩
    rw [quadMinColDim_def]; split_ifs at hach ⊢ <;> rcases hach with h | h <;> omega
  · have hm0 : r / q = 0 := Nat.div_eq_of_lt (by omega)
    have hfl : (([r % q]).filter (· ≠ 0) : Multiset ℕ) = (greedyPartition r q hq).parts := by
      simpa [hm0] using greedyPartition_parts_filter (r := r) hq [r % q]
        (by by_cases hk : r % q = 0 <;> simp [hk])
    have hlin : AchievableLinCorr q (greedyPartition r q hq) (col₀.linCorr q) := ⟨col₀, hcol₀, rfl⟩
    rw [achievableLinCorr_iff_odd_list (m := 0) (by simp) rfl hfl] at hlin
    obtain ⟨_, _, hv⟩ := hlin; simp only [Fin.sum_univ_zero, List.getElem_cons_zero, sub_zero] at hv
    have hbox : col₀.boxDim q = ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) := by
      rw [QuadColumn.boxDim_eq_columnBoxDim col₀ (hcol₀ ▸ greedyPartition_le hq), hcol₀,
        columnBoxDim_greedyPartition, Nat.cast_mul, Nat.cast_sub hk_lt.le]
    rw [quadMinColDim_def, QuadColumn.dim_def, hbox, hv]; simp only [hm0, Nat.zero_mod, ↓reduceIte]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> omega

/-- Attainment of `quadMinColDim r q` at the greedy partition $(q, \dots, q, r \bmod q)$ for both
$\varepsilon = 1$ and $\varepsilon = -1$ whenever $q \le r$. -/
theorem exists_quadColumn_dim_eq_quadMinColDim {r q : ℕ} (hq : 0 < q) (hqr : q ≤ r) (ε : ℤˣ) :
    ∃ col : QuadColumn r,
      col.toPartition.parts = Multiset.replicate (r / q) q + (if r % q = 0 then 0 else {r % q}) ∧
      col.dim ε q = quadMinColDim r q := by
  obtain ⟨col, hcol, hdim⟩ : AchievableColDim ε q (greedyPartition r q hq) (quadMinColDim r q) := by
    rw [achievableColDim_greedy_iff hq hqr, quadMinColDim_def]; split_ifs <;> right <;> ring
  exact ⟨col, by rw [hcol, greedyPartition_parts], hdim⟩

private theorem mem_and_le_of_isBoxMove {r q a b : ℕ} {p₁ p₂ : Nat.Partition r} (hba : b < a)
    (hmove : p₁.parts + {a, b + 1} = p₂.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0)) :
    a + 1 ∈ p₁.parts ∧ (b ≠ 0 → b ∈ p₁.parts) ∧
      ((∀ x ∈ p₁.parts, x ≤ q) → ∀ x ∈ p₂.parts, x ≤ q) := by
  have hmem (z : ℕ) (hz : z ∈ ({a + 1, b} : Multiset ℕ).filter (· ≠ 0)) (hne : z ≠ a ∧ z ≠ b + 1) :
      z ∈ p₁.parts := by
    rcases Multiset.mem_add.mp (show z ∈ p₁.parts + {a, b + 1} by
      rw [hmove]; exact Multiset.mem_add.mpr (Or.inr hz)) with h | h
    · exact h
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h; omega
  have ha1 : a + 1 ∈ p₁.parts :=
    hmem (a + 1) (Multiset.mem_filter.mpr ⟨by simp, by omega⟩) (by omega)
  refine ⟨ha1, fun hb0 => hmem b (Multiset.mem_filter.mpr ⟨by simp, hb0⟩) (by omega),
    fun hle x hx => ?_⟩
  have haq : a + 1 ≤ q := hle (a + 1) ha1
  rcases Multiset.mem_add.mp (show x ∈ p₁.parts + {a, b + 1} by
    rw [hmove]; exact Multiset.mem_add.mpr (Or.inl hx)) with h1 | h2
  · exact hle x h1
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
    rcases h2 with rfl | rfl <;> omega

private theorem colDim_eq_of_odd_q_pair {r q n c : ℕ} (hc : c ≤ q) (hc_pos : 0 < c) (hq : 0 < q)
    (ε : ℤˣ) (col : QuadColumn r)
    (hparts : col.toPartition.parts = Multiset.replicate (2 * n + 1) q + {c, c}) :
    col.dim ε q = 2 * (c : ℤ) * ((q : ℤ) - (c : ℤ)) := by
  have hfl : ((List.replicate (2 * n + 1) q ++ [c, c]).filter (· ≠ 0) : Multiset ℕ) =
      col.toPartition.parts := by
    rw [hparts, List.filter_append, ← Multiset.coe_add,
      List.filter_eq_self.mpr fun x hx => by simpa [List.eq_of_mem_replicate hx] using hq.ne',
      Multiset.coe_replicate]
    simp only [List.filter_cons, hc_pos.ne', ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
      List.filter_nil]; rfl
  have hcle : ∀ x ∈ ([c, c] : List ℕ), x ≤ q := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hc
  have hbox := columnBoxDim_replicate_append (p := col.toPartition) hcle hfl
  have hach : AchievableColDim ε q col.toPartition (col.dim ε q) := ⟨col, rfl, rfl⟩
  rw [achievableColDim_odd_q (m := 1) (by simp) hcle rfl hfl] at hach
  obtain ⟨_, _, hd⟩ := hach; rw [hd, hbox]
  simp only [Fin.sum_univ_one, Fin.val_zero, mul_zero, List.getElem_cons_zero,
    List.getElem_cons_succ, sub_self, add_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc]; ring

private theorem replicate_eq_sub_one_add {m q : ℕ} (hm : 1 ≤ m) :
    Multiset.replicate m q = Multiset.replicate (m - 1) q + {q} := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega, Multiset.replicate_add]; simp

private theorem filter_pair_zero {a : ℕ} (ha : a ≠ 0) :
    ({a, 0} : Multiset ℕ).filter (· ≠ 0) = {a} := by
  rw [Multiset.insert_eq_cons, Multiset.filter_cons_of_pos (p := (· ≠ 0)) {0} ha,
    Multiset.filter_singleton]; simp

private theorem eq_of_dominates_replicate_add_pair {r q c d : ℕ} (hq2 : 2 ≤ q)
    (hd : d = 1 ∨ d = q - 1) (ε : ℤˣ) {p' : Nat.Partition r}
    (hp'eq : p'.parts = Multiset.replicate c q + {d, d}) (col : QuadColumn r)
    (hdom : p'.Dominates col.toPartition) (hdim : col.dim ε q = (q : ℤ) - 2) :
    col.toPartition = p' := by
  by_contra hne
  obtain ⟨p'', hrt, hstep⟩ := Relation.TransGen.tail'_iff.mp
    (Nat.Partition.strictlyDominates_iff_transGen_isBoxMove.mp
      (Nat.Partition.strictlyDominates_iff.mpr ⟨hdom, Ne.symm hne⟩))
  obtain ⟨a, b, hba, hmove⟩ := Nat.Partition.isBoxMove_iff.mp hstep
  have hp'_le : ∀ x ∈ p'.parts, x ≤ q := fun x hx => by
    rw [hp'eq] at hx
    rcases Multiset.mem_add.mp hx with h1 | h2
    · exact (Multiset.eq_of_mem_replicate h1).le
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
      rcases h2 with rfl | rfl <;> omega
  have hp''_le := (mem_and_le_of_isBoxMove (q := q) hba hmove).2.2 hp'_le
  obtain ⟨col'', hcol'', hle⟩ := exists_quadColumn_le_of_dominates (q := q) (ε := ε)
    (Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mpr hrt) col rfl
  have hbox' : columnBoxDim r q p' = 2 * q - 2 := by
    rw [columnBoxDim_eq_sum_mul_sub p' hp'_le, hp'eq]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      Nat.sub_self, mul_zero, smul_eq_mul, zero_add, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    rcases hd with rfl | rfl <;> [omega; (rw [show q - (q - 1) = 1 by omega]; omega)]
  have hsq := sumSqParts_of_isBoxMove hmove
  have hlb := col''.boxDim_sub_le_dim ε (hcol'' ▸ hp''_le)
  rw [QuadColumn.boxDim_def, hcol''] at hlb
  have := cast_columnBoxDim p' hp'_le; rw [hbox'] at this; omega

/-- Exact classification of partitions achieving `quadMinColDim r q` when $0 < q \le r$. -/
theorem quadMinColDim_minimizers {r q : ℕ} (hq : 0 < q) (hqr : q ≤ r) (ε : ℤˣ)
    (col : QuadColumn r) (hparts : ∀ x ∈ col.toPartition.parts, x ≤ q)
    (hmin : col.dim ε q = quadMinColDim r q) :
    col.toPartition.parts = Multiset.replicate (r / q) q + (if r % q = 0 then 0 else {r % q}) ∨
      (r % q = 2 ∧ Even (r / q) ∧
        col.toPartition.parts = Multiset.replicate (r / q) q + {1, 1}) ∨
      (r % q + 2 = q ∧ Odd (r / q) ∧
        col.toPartition.parts = Multiset.replicate (r / q - 1) q + {q - 1, q - 1}) := by
  set m := r / q; set k := r % q; have hm_pos : 1 ≤ m := Nat.div_pos hqr hq
  have hk_lt : k < q := Nat.mod_lt r hq; set g := greedyPartition r q hq
  by_cases hpg : col.toPartition = g
  · left; rw [hpg, greedyPartition_parts]
  obtain ⟨p', hrt, hstep⟩ := Relation.TransGen.tail'_iff.mp
    (Nat.Partition.strictlyDominates_iff_transGen_isBoxMove.mp
      (Nat.Partition.strictlyDominates_iff.mpr
        ⟨greedyPartition_dominates hq col.toPartition hparts, Ne.symm hpg⟩))
  obtain ⟨a, b, hba, hmove⟩ := Nat.Partition.isBoxMove_iff.mp hstep
  have hdom' : p'.Dominates col.toPartition :=
    Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mpr hrt
  obtain ⟨col', hcol', hle1⟩ := exists_quadColumn_le_of_dominates (q := q) (ε := ε) hdom' col rfl
  obtain ⟨col₀, hcol₀, hle2⟩ :=
    exists_quadColumn_of_isBoxMove_parts (q := q) (ε := ε) hba hmove col' hcol'
  have hmin0 := quadMinColDim_le_colDim hq ε col₀ (hcol₀ ▸ greedyPartition_le hq)
  have hab : a = b + 1 := by omega
  subst hab; have hmin' : col'.dim ε q = quadMinColDim r q := by omega
  have hmem := mem_and_le_of_isBoxMove (q := q) hba hmove
  have hg_elem : ∀ x ∈ g.parts, x = q ∨ (k ≠ 0 ∧ x = k) := fun x hx => by
    rw [greedyPartition_parts] at hx
    rcases Multiset.mem_add.mp hx with h1 | h2
    · exact Or.inl (Multiset.eq_of_mem_replicate h1)
    · split_ifs at h2 with hk
      · simp at h2
      · simp only [Multiset.mem_singleton] at h2; exact Or.inr ⟨hk, h2⟩
  have hcancel {rest : Multiset ℕ}
      (hg_split : g.parts = rest + ({b + 2, b} : Multiset ℕ).filter (· ≠ 0)) :
      p'.parts = rest + {b + 1, b + 1} := by
    rw [hg_split, add_right_comm] at hmove; exact (add_right_cancel hmove).symm
  by_cases hb0 : b = 0
  · subst hb0
    rcases hg_elem 2 hmem.1 with hq2 | ⟨_, hk2⟩
    · have hq_eq2 : q = 2 := hq2.symm; subst hq_eq2
      rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
      · have hp'eq : p'.parts = Multiset.replicate (m - 1) 2 + {1, 1} := hcancel (by
          rw [greedyPartition_parts]
          simp only [show r % 2 = 0 from hk0, ↓reduceIte, add_zero,
            filter_pair_zero (a := 2) (by decide)]
          exact replicate_eq_sub_one_add hm_pos)
        rcases Nat.even_or_odd m with hm_ev | hm_od
        · exfalso; obtain ⟨u, hu⟩ := hm_ev
          have hdim' := colDim_eq_of_odd_q_pair (n := u - 1) (by omega : 1 ≤ 2) (by omega)
            (by omega) ε col' (by rw [hcol', hp'eq, show m - 1 = 2 * (u - 1) + 1 by omega])
          rw [hmin', quadMinColDim_def] at hdim'
          simp only [show (r / 2) % 2 = 0 by omega, ↓reduceIte, show r % 2 = 0 from hk0] at hdim'
          omega
        · have hqmin : quadMinColDim r 2 = 0 := by
            rw [quadMinColDim_def]; rcases hm_od with ⟨u, hu⟩
            simp [show (r / 2) % 2 ≠ 0 by omega, show r % 2 = 0 from hk0]
          have hpeq := eq_of_dominates_replicate_add_pair (by omega : 2 ≤ 2) (Or.inl rfl) ε hp'eq
            col hdom' (by rw [hmin, hqmin]; norm_num)
          exact Or.inr <| Or.inr ⟨by omega, hm_od, by rw [hpeq, hp'eq]⟩
      · exfalso
        have hsq := sumSqParts_of_isBoxMove hmove
        have hlb := col'.boxDim_sub_le_dim ε (hcol' ▸ hmem.2.2 (greedyPartition_le (by omega)))
        rw [QuadColumn.boxDim_def, hcol', hmin'] at hlb
        have hboxg : (r : ℤ) * 2 - (sumSqParts (greedyPartition r 2 hq) : ℤ) = 1 := by
          have := (cast_columnBoxDim g (greedyPartition_le (by omega))).symm
          rw [columnBoxDim_greedyPartition, show r % 2 = 1 from hk1] at this
          norm_num at this; exact this
        have hqmin : quadMinColDim r 2 = 0 := by
          rw [quadMinColDim_def]; split_ifs <;> simp [show r % 2 = 1 from hk1]
        omega
    · have hk_eq2 : k = 2 := hk2.symm
      have hp'eq : p'.parts = Multiset.replicate m q + {1, 1} := hcancel (by
        rw [greedyPartition_parts]
        simp only [show r % q = 2 from hk_eq2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
          filter_pair_zero (a := 2) (by decide)]; rfl)
      rcases Nat.even_or_odd m with hm_ev | hm_od
      · right; left
        have hqmin : quadMinColDim r q = (q : ℤ) - 2 := by
          rw [quadMinColDim_def]
          simp only [show (r / q) % 2 = 0 from Nat.even_iff.mp hm_ev, ↓reduceIte,
            show r % q = 2 from hk_eq2]; push_cast; ring
        have hpeq := eq_of_dominates_replicate_add_pair (by omega : 2 ≤ q) (Or.inl rfl) ε hp'eq
          col hdom' (hmin.trans hqmin)
        exact ⟨hk_eq2, hm_ev, by rw [hpeq, hp'eq]⟩
      · exfalso; obtain ⟨t, ht⟩ := hm_od
        have hdim' := colDim_eq_of_odd_q_pair (by omega : 1 ≤ q) (by omega) hq ε col'
          (by rw [hcol', hp'eq, ht])
        rw [hmin', quadMinColDim_def] at hdim'
        simp only [show (r / q) % 2 ≠ 0 by omega, ↓reduceIte, show r % q = 2 from hk_eq2] at hdim'
        omega
  · rcases hg_elem (b + 2) hmem.1 with h1 | ⟨_, h1⟩ <;>
      rcases hg_elem b (hmem.2.1 hb0) with h2 | ⟨hk0, h2⟩ <;> try omega
    have hkq : k + 2 = q := by omega
    have hp'eq : p'.parts = Multiset.replicate (m - 1) q + {q - 1, q - 1} := by
      have := hcancel (rest := Multiset.replicate (m - 1) q) (by
        rw [greedyPartition_parts, h1, h2, replicate_eq_sub_one_add hm_pos, Multiset.insert_eq_cons,
          Multiset.filter_cons_of_pos (p := (· ≠ 0)) {k} hq.ne', Multiset.filter_singleton]
        simp only [show r % q ≠ 0 from hk0, hk0, ne_eq, not_false_eq_true, ↓reduceIte,
          ← Multiset.singleton_add]; exact add_assoc _ _ _)
      simpa [show b + 1 = q - 1 by omega] using this
    rcases Nat.even_or_odd m with hm_ev | hm_od
    · exfalso; obtain ⟨u, hu⟩ := hm_ev
      have hdim' := colDim_eq_of_odd_q_pair (n := u - 1) (by omega : q - 1 ≤ q) (by omega) hq ε
        col' (by rw [hcol', hp'eq, show m - 1 = 2 * (u - 1) + 1 by omega])
      rw [hmin', quadMinColDim_def] at hdim'
      simp only [show (r / q) % 2 = 0 by omega, ↓reduceIte] at hdim'
      rw [show ((r % q : ℕ) : ℤ) = (q : ℤ) - 2 by omega,
        show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega] at hdim'; nlinarith
    · right; right
      have hqmin : quadMinColDim r q = (q : ℤ) - 2 := by
        rw [quadMinColDim_def]; rcases hm_od with ⟨u, hu⟩
        simp only [show (r / q) % 2 ≠ 0 by omega, ↓reduceIte]
        rw [show ((r % q : ℕ) : ℤ) = (q : ℤ) - 2 by omega]; ring
      have hpeq := eq_of_dominates_replicate_add_pair (by omega : 2 ≤ q) (Or.inr rfl) ε hp'eq
        col hdom' (hmin.trans hqmin)
      exact ⟨hkq, hm_od, by rw [hpeq, hp'eq]⟩

/-- Centered near-quotient formula for `quadMinColDim r q`. -/
theorem quadMinColDim_eq_nearRem {r q : ℕ} (hq : 0 < q) :
    quadMinColDim r q = if Even (nearQuot r q) then
      |nearRem r q| * ((q : ℤ) - |nearRem r q|) - (q : ℤ) + |nearRem r q|
    else |nearRem r q| * ((q : ℤ) - |nearRem r q|) - |nearRem r q| := by
  have hlt : r % q < q := Nat.mod_lt r hq
  rw [quadMinColDim_def, abs_nearRem_mul_sub (r := r) hq, nearQuot_def, nearRem_def]
  by_cases h2 : 2 * (r % q) ≤ q
  · simp only [h2, ↓reduceIte, Nat.even_iff, abs_of_nonneg (Int.natCast_nonneg _)]
  · simp only [h2, ↓reduceIte, Nat.even_iff]
    rw [abs_of_neg (by omega : ((r % q : ℕ) : ℤ) - (q : ℤ) < 0)]
    rcases Nat.mod_two_eq_zero_or_one (r / q) with h | h
    · simp only [h, show (r / q + 1) % 2 ≠ 0 by omega, ↓reduceIte]; ring
    · simp only [show (r / q) % 2 ≠ 0 by omega, show (r / q + 1) % 2 = 0 by omega, ↓reduceIte]
      ring

/-- Classification of negative-dimension quadratic columns: a column with parts at most $q > 0$
has negative dimension only when $q \mid r$, $r / q$ is even, the underlying partition is
$(q, \dots, q)$, and the column dimension equals $-q$. -/
theorem neg_colDim_imp {r q : ℕ} (hq : 0 < q) (ε : ℤˣ) (col : QuadColumn r)
    (hparts : ∀ x ∈ col.toPartition.parts, x ≤ q) (hneg : col.dim ε q < 0) :
    q ∣ r ∧ Even (r / q) ∧ col.toPartition.parts = Multiset.replicate (r / q) q ∧
      col.dim ε q = -(q : ℤ) := by
  have hmin_neg : quadMinColDim r q < 0 :=
    lt_of_le_of_lt (quadMinColDim_le_colDim hq ε col hparts) hneg
  have hk_lt : r % q < q := Nat.mod_lt r hq; rw [quadMinColDim_def] at hmin_neg
  have hm_even : (r / q) % 2 = 0 := by
    by_contra hodd; simp only [hodd, ↓reduceIte] at hmin_neg
    have : (0 : ℤ) ≤ ((r % q : ℕ) : ℤ) * ((q : ℤ) - ((r % q : ℕ) : ℤ) - 1) :=
      mul_nonneg (Int.natCast_nonneg _) (by omega)
    linarith
  simp only [hm_even, ↓reduceIte] at hmin_neg
  have hk0 : r % q = 0 := by
    by_contra hkne
    have : (0 : ℤ) ≤ (((r % q : ℕ) : ℤ) - 1) * ((q : ℤ) - ((r % q : ℕ) : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    linarith
  have hdvd : q ∣ r := Nat.dvd_of_mod_eq_zero hk0
  refine ⟨hdvd, Nat.even_iff.mpr hm_even, ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hp0 : col.toPartition.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => by
      have := col.toPartition.parts_pos hx; have := col.toPartition.parts_sum
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx; omega
    have hsum0 : col.eParts + col.fParts + col.mParts + col.mParts = 0 := by
      rwa [QuadColumn.toPartition_parts] at hp0
    simp only [add_eq_zero] at hsum0
    have hdim : col.dim ε q = -(ε : ℤ) * (q : ℤ) := by
      simp [QuadColumn.dim_def, QuadColumn.boxDim_def, QuadColumn.linCorr_def,
        sumSqParts_def, hsum0.1.1.1, hsum0.1.1.2]
    refine ⟨by simp, ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at hdim hneg ⊢ <;> omega
  · have hqr : q ≤ r := Nat.le_of_dvd hr hdvd; set g := greedyPartition r q hq
    have hg_parts : g.parts = Multiset.replicate (r / q) q := by
      rw [greedyPartition_parts]; simp [hk0]
    have hcol_eq : col.toPartition = g := by
      by_contra hne
      obtain ⟨p', hrt, hstep⟩ := Relation.TransGen.tail'_iff.mp
        (Nat.Partition.strictlyDominates_iff_transGen_isBoxMove.mp
          (Nat.Partition.strictlyDominates_iff.mpr
            ⟨greedyPartition_dominates hq col.toPartition hparts, Ne.symm hne⟩))
      obtain ⟨a, b, hba, hmove⟩ := Nat.Partition.isBoxMove_iff.mp hstep
      have hmem := mem_and_le_of_isBoxMove (q := q) hba hmove
      have ha1 : a + 1 = q := Multiset.eq_of_mem_replicate (hg_parts ▸ hmem.1)
      have hb0 : b = 0 := by
        by_contra hbne; have := Multiset.eq_of_mem_replicate (hg_parts ▸ hmem.2.1 hbne); omega
      subst hb0
      obtain ⟨col', hcol', hle'⟩ := exists_quadColumn_le_of_dominates (q := q) (ε := ε)
        (Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mpr hrt) col rfl
      have hsq := sumSqParts_of_isBoxMove hmove
      have hboxg : (r : ℤ) * (q : ℤ) - (sumSqParts (greedyPartition r q hq) : ℤ) = 0 := by
        have := (cast_columnBoxDim g (greedyPartition_le hq)).symm
        rw [columnBoxDim_greedyPartition, hk0] at this; simpa using this
      have hlb := col'.boxDim_sub_le_dim ε (hcol' ▸ hmem.2.2 (greedyPartition_le hq))
      rw [QuadColumn.boxDim_def, hcol'] at hlb; omega
    refine ⟨by rw [hcol_eq, hg_parts], ?_⟩
    have hach := (achievableColDim_greedy_iff hq hqr ε (col.dim ε q)).mp ⟨col, hcol_eq, rfl⟩
    simp only [hm_even, hk0, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, zero_add,
      zero_sub] at hach; rcases hach with h | h <;> omega

/-- Existence of a negative-dimension quadratic column achieving $-q$ whenever $0 < q$, $0 < r$,
$q \mid r$, and $r / q$ is even. -/
theorem exists_quadColumn_neg_colDim {r q : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hdvd : q ∣ r) (heven : Even (r / q)) (ε : ℤˣ) :
    ∃ col : QuadColumn r, (∀ x ∈ col.toPartition.parts, x ≤ q) ∧
      col.toPartition.parts = Multiset.replicate (r / q) q ∧ col.dim ε q = -(q : ℤ) := by
  obtain ⟨col, hparts, hdim⟩ :=
    exists_quadColumn_dim_eq_quadMinColDim hq (Nat.le_of_dvd hr hdvd) ε
  have hk0 : r % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp only [hk0, ↓reduceIte, add_zero] at hparts
  exact ⟨col, fun x hx => (Multiset.eq_of_mem_replicate (hparts ▸ hx)).le, hparts,
    hdim.trans (by rw [quadMinColDim_def]; simp [Nat.even_iff.mp heven, hk0])⟩

/-! ### Explicit examples -/

/-- Unlabelled example in `sec/4_quadbound.tex`: a column with partition $(r/2, r/2)$ and width
$q = r/2$ ($2 \mid r, 0 < r$) has box dimension $0$, and its achievable linear corrections are
precisely $r/2$ and $-r/2$. -/
theorem ex_half_col_linCorr {r : ℕ} (h2 : 2 ∣ r) (hr : 0 < r) :
    ∃ p : Nat.Partition r, p.parts = {r / 2, r / 2} ∧
      columnBoxDim r (r / 2) p = 0 ∧
      (∀ v : ℤ, AchievableLinCorr (r / 2) p v ↔ v = (r / 2 : ℕ) ∨ v = -((r / 2 : ℕ) : ℤ)) := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 0 < k := by omega
  have hdiv : 2 * k / 2 = k := by omega
  let p : Nat.Partition (2 * k) := ⟨{k, k}, fun {x} hx => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
    exact hx ▸ hk, by simp [Multiset.insert_eq_cons]; omega⟩
  refine ⟨p, by simp [p, hdiv], ?_, fun v => ?_⟩
  · rw [hdiv, columnBoxDim_eq_sum_mul_sub p fun x hx => by
      simp only [p, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        or_self] at hx; exact hx ▸ le_rfl]
    simp [p, Multiset.insert_eq_cons]
  · have hfl : (([k, k]).filter (· ≠ 0) : Multiset ℕ) = p.parts := by
      simp only [List.filter_cons, hk.ne', ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.filter_nil]; rfl
    rw [hdiv, achievableLinCorr_iff_even_list (m := 1) (by simp) rfl hfl]
    simp only [Fin.sum_univ_one, Fin.val_zero, mul_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil, Nat.cast_zero, sub_zero, sub_self, zero_sub]
    exact ⟨fun ⟨s, hs, hv⟩ => (hs 0).elim (fun h => Or.inr (by rw [h] at hv; linarith))
        (fun h => Or.inl (by rw [h] at hv; linarith)),
      fun hv => hv.elim (fun h => ⟨fun _ => -1, fun _ => Or.inr rfl, by linarith⟩)
        (fun h => ⟨fun _ => 1, fun _ => Or.inl rfl, by linarith⟩)⟩

/-- Unlabelled example in `sec/4_quadbound.tex`: a column with partition $(r/3, r/3, r/3)$ and
width $q = r/3$ ($3 \mid r, 0 < r$) has box dimension $0$ and linear correction $0$ for every
type assignment. -/
theorem ex_third_col_linCorr {r : ℕ} (h3 : 3 ∣ r) (hr : 0 < r) :
    ∃ p : Nat.Partition r, p.parts = Multiset.replicate 3 (r / 3) ∧
      columnBoxDim r (r / 3) p = 0 ∧
      (∀ v : ℤ, AchievableLinCorr (r / 3) p v ↔ v = 0) := by
  obtain ⟨k, rfl⟩ := h3
  have hk : 0 < k := by omega
  have hdiv : 3 * k / 3 = k := by omega
  let p : Nat.Partition (3 * k) := ⟨Multiset.replicate 3 k,
    fun {x} hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hk, by simp; omega⟩
  refine ⟨p, by simp [p, hdiv], by rw [hdiv, columnBoxDim_eq_sum_mul_sub p fun x hx =>
    (Multiset.eq_of_mem_replicate hx).le]; simp [p], fun v => ?_⟩
  have hfl : (([k, k, k]).filter (· ≠ 0) : Multiset ℕ) = p.parts := by
    simp only [List.filter_cons, hk.ne', ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
      List.filter_nil, p, Multiset.replicate_succ, Multiset.replicate_zero]; rfl
  rw [hdiv, achievableLinCorr_iff_odd_list (m := 1) (by simp) rfl hfl]
  simp only [Fin.sum_univ_one, Fin.val_zero, mul_zero, List.getElem_cons_zero,
    List.getElem_cons_succ, sub_self, mul_zero]
  exact ⟨fun ⟨_, _, hv⟩ => hv, fun hv => ⟨fun _ => 1, fun _ => Or.inl rfl, hv⟩⟩
/-- First rank-$10$ quadratic configuration from `ex_quad_dim`, with columns
$(5^e, 5^f)$, $(3^e, 3^e, 3^e, 1^f)$, and $(2^e, 2^f, 2^e, 2^e, 1^e, 1^e)$. -/
def exQuadDimConfigA (ε : ℤˣ) : QuadConfig 10 where
  eps := ε; q := ![5, 3, 2]; q_pos i := by fin_cases i <;> decide
  q_sum := by decide
  col := ![⟨{5}, {5}, 0, by decide, by decide, by simp, by decide⟩,
    ⟨{3, 3, 3}, {1}, 0, by decide, by decide, by simp, by decide⟩,
    ⟨{2, 2, 2, 1, 1}, {2}, 0, by decide, by decide, by simp, by decide⟩]
  part_le i x hx := by fin_cases i <;> simp [QuadColumn.toPartition_parts] at hx ⊢ <;> omega
/-- Second rank-$10$ quadratic configuration from `ex_quad_dim` (following the accompanying
figure), with columns $(5^e, 5^e)$, $(3^e, 3^e, 3^e, 1^e)$, and $(2^e, 2^e, 2^e, 2^e, 1^e, 1^e)$. -/
def exQuadDimConfigB (ε : ℤˣ) : QuadConfig 10 where
  eps := ε; q := ![5, 3, 2]; q_pos i := by fin_cases i <;> decide
  q_sum := by decide
  col := ![⟨{5, 5}, 0, 0, by decide, by simp, by simp, by decide⟩,
    ⟨{3, 3, 3, 1}, 0, 0, by decide, by simp, by simp, by decide⟩,
    ⟨{2, 2, 2, 2, 1, 1}, 0, 0, by decide, by simp, by simp, by decide⟩]
  part_le i x hx := by fin_cases i <;> simp [QuadColumn.toPartition_parts] at hx ⊢ <;> omega
/-- Box dimension, linear correction, and exact dimensions of `exQuadDimConfigA`: $\beta = 4$,
$l = -8$, $\Delta(\varepsilon = 1) = 12$, and $\Delta(\varepsilon = -1) = -4$. -/
theorem exQuadDimConfigA_vals (ε : ℤˣ) :
    (exQuadDimConfigA ε).boxDim = 4 ∧ (exQuadDimConfigA ε).linCorr = -8 ∧
      (exQuadDimConfigA 1).dim = 12 ∧ (exQuadDimConfigA (-1)).dim = -4 := by
  have hbox (ε' : ℤˣ) : (exQuadDimConfigA ε').boxDim = 4 := by
    simp only [QuadConfig.boxDim_def, QuadConfig.colBoxDim_def, QuadColumn.boxDim_def,
      sumSqParts_def, QuadColumn.toPartition_parts, exQuadDimConfigA]; norm_num
  have hlin (ε' : ℤˣ) : (exQuadDimConfigA ε').linCorr = -8 := by
    simp only [QuadConfig.linCorr_def, QuadConfig.colLinCorr_def, QuadColumn.linCorr_def,
      exQuadDimConfigA]
    change (5 - multisetAltSum {5} - multisetAltSum {5} : ℤ) +
      (3 - multisetAltSum {3, 3, 3} - multisetAltSum {1}) +
      (2 - multisetAltSum {2, 2, 2, 1, 1} - multisetAltSum {2}) = -8
    rw [show ({3, 3, 3} : Multiset ℕ) = {3} + {3, 3} by decide, multisetAltSum_add_pair,
      show ({2, 2, 2, 1, 1} : Multiset ℕ) = {2} + {2, 1} + {2, 1} by decide,
      multisetAltSum_add_dup]; simp only [multisetAltSum_singleton]; norm_num
  exact ⟨hbox ε, hlin ε, by rw [QuadConfig.dim_def, hbox 1, hlin 1]; norm_num [exQuadDimConfigA],
    by rw [QuadConfig.dim_def, hbox (-1), hlin (-1)]; norm_num [exQuadDimConfigA]⟩

/-- Box dimension, linear correction, and exact dimensions of `exQuadDimConfigB`: $\beta = 4$,
$l = 8$, $\Delta(\varepsilon = 1) = -4$, and $\Delta(\varepsilon = -1) = 12$. -/
theorem exQuadDimConfigB_vals (ε : ℤˣ) :
    (exQuadDimConfigB ε).boxDim = 4 ∧ (exQuadDimConfigB ε).linCorr = 8 ∧
      (exQuadDimConfigB 1).dim = -4 ∧ (exQuadDimConfigB (-1)).dim = 12 := by
  have hbox (ε' : ℤˣ) : (exQuadDimConfigB ε').boxDim = 4 := by
    simp only [QuadConfig.boxDim_def, QuadConfig.colBoxDim_def, QuadColumn.boxDim_def,
      sumSqParts_def, QuadColumn.toPartition_parts, exQuadDimConfigB]; norm_num
  have hlin (ε' : ℤˣ) : (exQuadDimConfigB ε').linCorr = 8 := by
    simp only [QuadConfig.linCorr_def, QuadConfig.colLinCorr_def, QuadColumn.linCorr_def,
      exQuadDimConfigB]
    change (5 - multisetAltSum {5, 5} - multisetAltSum 0 : ℤ) +
      (3 - multisetAltSum {3, 3, 3, 1} - multisetAltSum 0) +
      (2 - multisetAltSum {2, 2, 2, 2, 1, 1} - multisetAltSum 0) = 8
    rw [show ({5, 5} : Multiset ℕ) = 0 + {5, 5} by decide, multisetAltSum_add_pair,
      show ({3, 3, 3, 1} : Multiset ℕ) = (3 ::ₘ {1}) + {3, 3} by decide, multisetAltSum_add_pair,
      multisetAltSum_cons_of_ge (by decide),
      show ({2, 2, 2, 2, 1, 1} : Multiset ℕ) = 0 + {2, 2, 1} + {2, 2, 1} by decide,
      multisetAltSum_add_dup]; simp only [multisetAltSum_zero, multisetAltSum_singleton]; norm_num
  exact ⟨hbox ε, hlin ε, by rw [QuadConfig.dim_def, hbox 1, hlin 1]; norm_num [exQuadDimConfigB],
    by rw [QuadConfig.dim_def, hbox (-1), hlin (-1)]; norm_num [exQuadDimConfigB]⟩

end Papers.arxiv_2602_16877
