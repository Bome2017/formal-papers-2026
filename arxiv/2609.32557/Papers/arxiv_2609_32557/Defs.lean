module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavjeet Singh, Vinay Kumar, S. K. Katiyar,
   "Recurrent Histopolating Fractal Functions", arXiv:2609.32557,
   https://arxiv.org/abs/2609.32557v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions for Recurrent Fractal Interpolation and Histopolation

Foundational structures and evaluation APIs for partitions with recurrent domain assignments,
connection matrices, affine domain contractions `L_i : J_i → I_i`, the bounded function space
`B(I)` modeled canonically via `lp (fun _ : I ↦ ℝ) ⊤`, and the closed affine interpolation
subspace `C_Δ(I)` inside `I →ᵇ ℝ`, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_32557.RecurrentPartition`: strictly increasing partition `x_0 < … < x_N`
  with recurrent domain indices `j(i) < l(i)` satisfying `x_i - x_{i-1} < x_{l(i)} - x_{j(i)}`.
- `Papers.arxiv_2609_32557.RecurrentPartition.baseInterval`,
  `RecurrentPartition.subInterval`, `RecurrentPartition.halfOpenSubInterval`,
  `RecurrentPartition.recurrentDomain`, `RecurrentPartition.stepSize`,
  `RecurrentPartition.domainLength`.
- `Papers.arxiv_2609_32557.RecurrentPartition.connectionMatrix`,
  `RecurrentPartition.recurrentIndices`.
- `Papers.arxiv_2609_32557.RecurrentPartition.scaleA`,
  `RecurrentPartition.shiftB`, `RecurrentPartition.domainMap`,
  `RecurrentPartition.domainMapInv`.
- `Papers.arxiv_2609_32557.BoundedOnInterval`, `Papers.arxiv_2609_32557.InterpSubspace`.

## Source correspondence

Corresponds to the standing definitions in `arXiv:2609.32557v1` (version tag `v1` inferred from
`SOURCE_LICENSE.txt` publication date `2026-09-26`; `arxiv_metadata.json` absent;
`RFH_Arxive.tex`), Section 2, Section 3, and Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2609_32557

/-! ### Partitions and Recurrent Domains -/

/-- A partition `x_0 < x_1 < … < x_N` (`N ≥ 1`) of `[x_0, x_N]` together with recurrent domain
indices `0 ≤ j(i) < l(i) ≤ N` satisfying the strict length condition
`x_i - x_{i-1} < x_{l(i)} - x_{j(i)}` for every `i ∈ {1, …, N}`. -/
@[ext]
structure RecurrentPartition (N : ℕ) where
  /-- Number of subintervals is positive. -/
  pos : 0 < N
  /-- Strictly increasing knot sequence `x_0 < x_1 < … < x_N`. -/
  knot : Fin (N + 1) → ℝ
  /-- Strict monotonicity of the knots. -/
  strictMono_knot : StrictMono knot
  /-- Left recurrent domain knot index `j(i)`. -/
  domLeft : Fin N → Fin (N + 1)
  /-- Right recurrent domain knot index `l(i)`. -/
  domRight : Fin N → Fin (N + 1)
  /-- Each recurrent domain has `j(i) < l(i)`. -/
  dom_lt : ∀ i : Fin N, domLeft i < domRight i
  /-- Each subinterval `I_i` is strictly shorter than its recurrent domain `J_i`. -/
  strict_contraction_length :
    ∀ i : Fin N, knot i.succ - knot i.castSucc < knot (domRight i) - knot (domLeft i)

namespace RecurrentPartition

variable {N : ℕ} (P : RecurrentPartition N)

/-- The base compact interval `I = [x_0, x_N]`. -/
def baseInterval : Set ℝ :=
  Set.Icc (P.knot 0) (P.knot (Fin.last N))

lemma baseInterval_def : P.baseInterval = Set.Icc (P.knot 0) (P.knot (Fin.last N)) :=
  rfl

/-- Every knot `x_k` lies in `I = [x_0, x_N]`. -/
lemma knot_mem_baseInterval (k : Fin (N + 1)) : P.knot k ∈ P.baseInterval :=
  ⟨P.strictMono_knot.monotone (Fin.zero_le k), P.strictMono_knot.monotone (Fin.le_last k)⟩

instance : Nonempty P.baseInterval :=
  ⟨⟨P.knot 0, P.knot_mem_baseInterval 0⟩⟩

instance : CompactSpace P.baseInterval :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The `i`-th closed subinterval `I_i = [x_{i-1}, x_i]` (indexed by `i : Fin N`). -/
def subInterval (i : Fin N) : Set ℝ :=
  Set.Icc (P.knot i.castSucc) (P.knot i.succ)

lemma subInterval_def (i : Fin N) :
    P.subInterval i = Set.Icc (P.knot i.castSucc) (P.knot i.succ) :=
  rfl

/-- Each closed subinterval `I_i` is contained in `I`. -/
lemma subInterval_subset_baseInterval (i : Fin N) : P.subInterval i ⊆ P.baseInterval :=
  Set.Icc_subset_Icc (P.strictMono_knot.monotone (Fin.zero_le _))
    (P.strictMono_knot.monotone (Fin.le_last _))

instance (i : Fin N) : Nonempty (P.subInterval i) :=
  ⟨⟨P.knot i.castSucc, Set.left_mem_Icc.mpr
    (P.strictMono_knot.monotone (Fin.castSucc_le_succ i))⟩⟩

instance (i : Fin N) : CompactSpace (P.subInterval i) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The half-open partition interval `I_i^- = [x_{i-1}, x_i)` for `i < N - 1`, and
`I_{N-1}^- = [x_{N-1}, x_N]` for the last index. -/
def halfOpenSubInterval (i : Fin N) : Set ℝ :=
  if i.val + 1 < N then Set.Ico (P.knot i.castSucc) (P.knot i.succ)
  else Set.Icc (P.knot i.castSucc) (P.knot i.succ)

lemma halfOpenSubInterval_def (i : Fin N) :
    P.halfOpenSubInterval i =
      if i.val + 1 < N then Set.Ico (P.knot i.castSucc) (P.knot i.succ)
      else Set.Icc (P.knot i.castSucc) (P.knot i.succ) :=
  rfl

/-- Each `I_i^-` is contained in `I_i`. -/
lemma halfOpenSubInterval_subset_subInterval (i : Fin N) :
    P.halfOpenSubInterval i ⊆ P.subInterval i := by
  rw [halfOpenSubInterval_def, subInterval_def]
  split_ifs
  · exact Set.Ico_subset_Icc_self
  · exact Set.Subset.rfl

/-- Each `I_i^-` is contained in `I`. -/
lemma halfOpenSubInterval_subset_baseInterval (i : Fin N) :
    P.halfOpenSubInterval i ⊆ P.baseInterval :=
  (P.halfOpenSubInterval_subset_subInterval i).trans (P.subInterval_subset_baseInterval i)

/-- The left endpoint `x_{i-1}` always belongs to `I_i^-`. -/
lemma left_knot_mem_halfOpenSubInterval (i : Fin N) :
    P.knot i.castSucc ∈ P.halfOpenSubInterval i := by
  rw [halfOpenSubInterval_def]
  have hlt : P.knot i.castSucc < P.knot i.succ := P.strictMono_knot Fin.castSucc_lt_succ
  split_ifs
  · exact Set.left_mem_Ico.mpr hlt
  · exact Set.left_mem_Icc.mpr hlt.le

/-- The half-open partition intervals `I_i^-` are pairwise disjoint. -/
theorem pairwise_disjoint_halfOpenSubInterval :
    Pairwise fun i j ↦ Disjoint (P.halfOpenSubInterval i) (P.halfOpenSubInterval j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi_lt : i.val + 1 < N := Nat.lt_of_le_of_lt hlt j.isLt
  rw [halfOpenSubInterval_def, ite_eq_left hi_lt] at hxi
  have hxj_sub : x ∈ P.subInterval j := P.halfOpenSubInterval_subset_subInterval j hxj
  have h_le : P.knot i.succ ≤ P.knot j.castSucc :=
    P.strictMono_knot.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
  linarith [hxi.2, hxj_sub.1]

/-- The half-open partition intervals `I_i^-` cover `I = [x_0, x_N]`. -/
theorem iUnion_halfOpenSubInterval : (⋃ i : Fin N, P.halfOpenSubInterval i) = P.baseInterval := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset P.halfOpenSubInterval_subset_baseInterval
  · intro x hx
    rw [baseInterval_def, Set.mem_Icc] at hx
    by_cases htop : x = P.knot (Fin.last N)
    · subst htop
      let iLast : Fin N := ⟨N - 1, Nat.sub_lt P.pos Nat.one_pos⟩
      refine Set.mem_iUnion.mpr ⟨iLast, ?_⟩
      have hnot_lt : ¬ (iLast.val + 1 < N) := by
        change ¬ (N - 1 + 1 < N)
        omega
      rw [halfOpenSubInterval_def, ite_eq_right hnot_lt]
      have hsucc : iLast.succ = Fin.last N := Fin.ext (by
        change N - 1 + 1 = N
        omega)
      rw [hsucc]
      exact ⟨P.strictMono_knot.monotone (Fin.le_last _), le_rfl⟩
    · have hx_lt : x < P.knot (Fin.last N) := lt_of_le_of_ne hx.2 htop
      let S : Finset (Fin N) := Finset.univ.filter fun i ↦ x < P.knot i.succ
      have hS_ne : S.Nonempty := by
        let iLast : Fin N := ⟨N - 1, Nat.sub_lt P.pos Nat.one_pos⟩
        refine ⟨iLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hlast : iLast.succ = Fin.last N := Fin.ext (by
          have hpos := P.pos
          change N - 1 + 1 = N
          omega)
        rwa [hlast]
      let i₀ := S.min' hS_ne
      have hi₀_mem : x < P.knot i₀.succ := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
      have hi₀_ge : P.knot i₀.castSucc ≤ x := by
        by_cases h0 : i₀.val = 0
        · have hzero : i₀.castSucc = 0 := Fin.ext h0
          rw [hzero]
          exact hx.1
        · have hiprev_lt_N : i₀.val - 1 < N :=
            Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos) i₀.isLt
          let iprev : Fin N := ⟨i₀.val - 1, hiprev_lt_N⟩
          have hiprev_lt : iprev < i₀ := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
          have hnot : iprev ∉ S := fun hmem ↦ not_lt_of_ge (S.min'_le iprev hmem) hiprev_lt
          rw [Finset.mem_filter, not_and, not_lt] at hnot
          have hsucc_eq : iprev.succ = i₀.castSucc := Fin.ext (by
            change (i₀.val - 1) + 1 = i₀.val
            omega)
          rw [← hsucc_eq]
          exact hnot (Finset.mem_univ iprev)
      refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
      rw [halfOpenSubInterval_def]
      split_ifs
      · exact ⟨hi₀_ge, hi₀_mem⟩
      · exact ⟨hi₀_ge, hi₀_mem.le⟩

/-- Every point `x ∈ I` lies in a unique half-open partition interval `I_i^-`. -/
theorem existsUnique_mem_halfOpenSubInterval {x : ℝ} (hx : x ∈ P.baseInterval) :
    ∃! i : Fin N, x ∈ P.halfOpenSubInterval i := by
  rw [← P.iUnion_halfOpenSubInterval, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwise_disjoint_halfOpenSubInterval hne) hj hi

/-- The unique branch index `i : Fin N` such that `x ∈ I_i^-`. -/
noncomputable def branchIndex {x : ℝ} (hx : x ∈ P.baseInterval) : Fin N :=
  (P.existsUnique_mem_halfOpenSubInterval hx).choose

lemma mem_halfOpenSubInterval_branchIndex {x : ℝ} (hx : x ∈ P.baseInterval) :
    x ∈ P.halfOpenSubInterval (P.branchIndex hx) :=
  (P.existsUnique_mem_halfOpenSubInterval hx).choose_spec.1

lemma branchIndex_eq_of_mem {x : ℝ} (hx : x ∈ P.baseInterval) {i : Fin N}
    (hi : x ∈ P.halfOpenSubInterval i) : P.branchIndex hx = i :=
  ((P.existsUnique_mem_halfOpenSubInterval hx).choose_spec.2 i hi).symm

/-- The recurrent domain `J_i = [x_{j(i)}, x_{l(i)}]`. -/
def recurrentDomain (i : Fin N) : Set ℝ :=
  Set.Icc (P.knot (P.domLeft i)) (P.knot (P.domRight i))

lemma recurrentDomain_def (i : Fin N) :
    P.recurrentDomain i = Set.Icc (P.knot (P.domLeft i)) (P.knot (P.domRight i)) :=
  rfl

/-- Every recurrent domain `J_i` is contained in `I`. -/
lemma recurrentDomain_subset_baseInterval (i : Fin N) : P.recurrentDomain i ⊆ P.baseInterval :=
  Set.Icc_subset_Icc (P.strictMono_knot.monotone (Fin.zero_le _))
    (P.strictMono_knot.monotone (Fin.le_last _))

instance (i : Fin N) : Nonempty (P.recurrentDomain i) :=
  ⟨⟨P.knot (P.domLeft i), Set.left_mem_Icc.mpr
    (P.strictMono_knot.monotone (P.dom_lt i).le)⟩⟩

instance (i : Fin N) : CompactSpace (P.recurrentDomain i) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Step size `h_i = x_i - x_{i-1} > 0`. -/
def stepSize (i : Fin N) : ℝ :=
  P.knot i.succ - P.knot i.castSucc

lemma stepSize_def (i : Fin N) : P.stepSize i = P.knot i.succ - P.knot i.castSucc :=
  rfl

lemma stepSize_pos (i : Fin N) : 0 < P.stepSize i :=
  sub_pos.mpr (P.strictMono_knot Fin.castSucc_lt_succ)

/-- Length `|J_i| = x_{l(i)} - x_{j(i)} > 0` of the `i`-th recurrent domain. -/
def domainLength (i : Fin N) : ℝ :=
  P.knot (P.domRight i) - P.knot (P.domLeft i)

lemma domainLength_def (i : Fin N) :
    P.domainLength i = P.knot (P.domRight i) - P.knot (P.domLeft i) :=
  rfl

lemma domainLength_pos (i : Fin N) : 0 < P.domainLength i :=
  sub_pos.mpr (P.strictMono_knot (P.dom_lt i))

lemma stepSize_lt_domainLength (i : Fin N) : P.stepSize i < P.domainLength i :=
  P.strict_contraction_length i

/-! ### Connection Matrix and Recurrent Index Sets -/

/-- The `N × N` connection matrix `C` with `C_{im} = 1` if `I_m ⊆ J_i` and `0` otherwise. -/
noncomputable def connectionMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i m ↦ by
    classical
    exact if P.subInterval m ⊆ P.recurrentDomain i then 1 else 0

/-- The index set `I(i) = {m ∈ {0, …, N-1} : I_m ⊆ J_i}` of subintervals inside `J_i`. -/
noncomputable def recurrentIndices (i : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun m ↦ P.subInterval m ⊆ P.recurrentDomain i

lemma subInterval_subset_recurrentDomain_iff (i m : Fin N) :
    P.subInterval m ⊆ P.recurrentDomain i ↔ P.domLeft i ≤ m.castSucc ∧ m.succ ≤ P.domRight i := by
  rw [subInterval_def, recurrentDomain_def,
    Set.Icc_subset_Icc_iff (P.strictMono_knot.monotone (Fin.castSucc_le_succ m))]
  exact ⟨fun h ↦ ⟨P.strictMono_knot.le_iff_le.mp h.1, P.strictMono_knot.le_iff_le.mp h.2⟩,
    fun h ↦ ⟨P.strictMono_knot.monotone h.1, P.strictMono_knot.monotone h.2⟩⟩

@[simp]
lemma mem_recurrentIndices_iff (i m : Fin N) :
    m ∈ P.recurrentIndices i ↔ P.subInterval m ⊆ P.recurrentDomain i := by
  classical
  simp [recurrentIndices]

lemma connectionMatrix_apply_eq_one_iff (i m : Fin N) :
    P.connectionMatrix i m = 1 ↔ m ∈ P.recurrentIndices i := by
  classical
  simp [connectionMatrix, recurrentIndices]

lemma connectionMatrix_apply_eq_zero_iff (i m : Fin N) :
    P.connectionMatrix i m = 0 ↔ m ∉ P.recurrentIndices i := by
  classical
  simp [connectionMatrix, recurrentIndices]

lemma connectionMatrix_nonneg (i m : Fin N) : 0 ≤ P.connectionMatrix i m := by
  classical
  dsimp [connectionMatrix, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Each recurrent domain `J_i` decomposes as `⋃_{m ∈ I(i)} I_m`. -/
theorem iUnion_subInterval_recurrentIndices (i : Fin N) :
    (⋃ m ∈ P.recurrentIndices i, P.subInterval m) = P.recurrentDomain i := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun m hm ↦ (P.mem_recurrentIndices_iff i m).mp hm
  · intro x hx
    rw [recurrentDomain_def, Set.mem_Icc] at hx
    by_cases hxr : x = P.knot (P.domRight i)
    · have hdom_pos : 0 < (P.domRight i).val :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp (P.dom_lt i))
      have hdom_le_N : (P.domRight i).val ≤ N := Nat.le_of_lt_succ (P.domRight i).isLt
      let m : Fin N := ⟨(P.domRight i).val - 1, by omega⟩
      have hm_succ : m.succ = P.domRight i := Fin.ext (by
        change ((P.domRight i).val - 1) + 1 = (P.domRight i).val
        omega)
      have hleft : P.domLeft i ≤ m.castSucc := by
        have hlt_val : (P.domLeft i).val < (P.domRight i).val := Fin.lt_def.mp (P.dom_lt i)
        change (P.domLeft i).val ≤ (P.domRight i).val - 1
        omega
      refine Set.mem_iUnion₂.mpr ⟨m, ?_, ?_⟩
      · rw [mem_recurrentIndices_iff, subInterval_subset_recurrentDomain_iff]
        exact ⟨hleft, hm_succ.le⟩
      · rw [subInterval_def, Set.mem_Icc, hxr, ← hm_succ]
        exact ⟨P.strictMono_knot.monotone (Fin.castSucc_le_succ m), le_rfl⟩
    · have hx_lt_r : x < P.knot (P.domRight i) := lt_of_le_of_ne hx.2 hxr
      have hx_lt_N : x < P.knot (Fin.last N) :=
        lt_of_lt_of_le hx_lt_r (P.strictMono_knot.monotone (Fin.le_last _))
      obtain ⟨m, hm_half⟩ := Set.mem_iUnion.mp
        (P.iUnion_halfOpenSubInterval.symm ▸ P.recurrentDomain_subset_baseInterval i
          ⟨hx.1, hx.2⟩)
      have hm_sub : x ∈ P.subInterval m := P.halfOpenSubInterval_subset_subInterval m hm_half
      rw [subInterval_def, Set.mem_Icc] at hm_sub
      by_cases hm_lt_N : m.val + 1 < N
      · rw [halfOpenSubInterval_def, ite_eq_left hm_lt_N, Set.mem_Ico] at hm_half
        have hleft : P.domLeft i ≤ m.castSucc :=
          Nat.le_of_lt_succ (P.strictMono_knot.lt_iff_lt.mp (lt_of_le_of_lt hx.1 hm_half.2))
        have hright : m.succ ≤ P.domRight i :=
          Nat.succ_le_of_lt (P.strictMono_knot.lt_iff_lt.mp (lt_of_le_of_lt hm_sub.1 hx_lt_r))
        refine Set.mem_iUnion₂.mpr ⟨m, ?_, hm_sub⟩
        rw [mem_recurrentIndices_iff, subInterval_subset_recurrentDomain_iff]
        exact ⟨hleft, hright⟩
      · have hm_succ : m.succ = Fin.last N := Fin.ext (by
          have := m.isLt; change m.val + 1 = N; omega)
        have hleft : P.domLeft i ≤ m.castSucc := by
          have hdom_lt : (P.domLeft i).val < N :=
            Nat.lt_of_lt_of_le (Fin.lt_def.mp (P.dom_lt i))
              (Nat.le_of_lt_succ (P.domRight i).isLt)
          change (P.domLeft i).val ≤ m.val
          omega
        have hdom_eq : P.domRight i = Fin.last N := by
          have hlt_val : (P.domRight i).val < N + 1 := (P.domRight i).isLt
          have hnot_lt : ¬ (P.domRight i).val < N := by
            intro hltN
            have hle_m : (P.domRight i).val ≤ m.val := by omega
            have hle_k : P.knot (P.domRight i) ≤ P.knot m.castSucc :=
              P.strictMono_knot.monotone hle_m
            linarith [hm_sub.1, hx_lt_r]
          exact Fin.ext (by change (P.domRight i).val = N; omega)
        refine Set.mem_iUnion₂.mpr ⟨m, ?_, hm_sub⟩
        rw [mem_recurrentIndices_iff, subInterval_subset_recurrentDomain_iff, hm_succ, hdom_eq]
        exact ⟨hleft, le_rfl⟩

/-- The length identity `∑_{m=1}^N C_{im} h_m = |J_i|`. -/
theorem sum_connectionMatrix_mul_stepSize (i : Fin N) :
    ∑ m : Fin N, P.connectionMatrix i m * P.stepSize m = P.domainLength i := by
  classical
  have hterm : ∀ m : Fin N, P.connectionMatrix i m * P.stepSize m =
      if m ∈ P.recurrentIndices i then P.knot m.succ - P.knot m.castSucc else 0 := by
    intro m
    by_cases hm : m ∈ P.recurrentIndices i
    · rw [ite_eq_left hm, (P.connectionMatrix_apply_eq_one_iff i m).mpr hm, one_mul, stepSize_def]
    · rw [ite_eq_right hm,
        (P.connectionMatrix_apply_eq_zero_iff i m).mpr hm, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilter : (Finset.univ.filter fun m : Fin N ↦ m ∈ P.recurrentIndices i) =
      Finset.univ.filter fun m : Fin N ↦
        (P.domLeft i).val ≤ m.val ∧ m.val < (P.domRight i).val := by
    ext m
    rw [Finset.mem_filter, mem_recurrentIndices_iff, subInterval_subset_recurrentDomain_iff,
      Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hfilter]
  have h_ico : ∀ a b : ℕ, ∀ (hab : a ≤ b) (hb : b ≤ N),
      (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < b),
        (P.knot m.succ - P.knot m.castSucc)) =
      P.knot ⟨b, Nat.lt_succ_of_le hb⟩ - P.knot ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base =>
      have hemp : (Finset.univ.filter fun m : Fin N ↦ a ≤ m.val ∧ m.val < a) = ∅ := by
        ext m; simp
      simp [hemp]
    | succ k hak ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hb
      let mk : Fin N := ⟨k, hk_lt⟩
      have hsplit : (Finset.univ.filter fun m : Fin N ↦ a ≤ m.val ∧ m.val < k + 1) =
          insert mk (Finset.univ.filter fun m : Fin N ↦ a ≤ m.val ∧ m.val < k) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, mk]
        omega
      have hnotmem : mk ∉ Finset.univ.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < k) := by
        simp [mk]
      rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hb)]
      have hmk_succ : mk.succ = ⟨k + 1, Nat.lt_succ_of_le hb⟩ := rfl
      have hmk_cast : mk.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hb)⟩ := rfl
      rw [hmk_succ, hmk_cast]
      ring
  rw [h_ico _ _ (Fin.le_iff_val_le_val.mp (P.dom_lt i).le)
    (Nat.le_of_lt_succ (P.domRight i).isLt)]
  rfl

/-! ### Affine Domain Contractions `L_i` and Inverses `L_i^{-1}` -/

/-- Horizontal scaling factor `a_i = (x_i - x_{i-1}) / (x_{l(i)} - x_{j(i)}) ∈ (0, 1)`. -/
noncomputable def scaleA (i : Fin N) : ℝ :=
  P.stepSize i / P.domainLength i

lemma scaleA_def (i : Fin N) : P.scaleA i = P.stepSize i / P.domainLength i :=
  rfl

lemma scaleA_pos (i : Fin N) : 0 < P.scaleA i :=
  div_pos (P.stepSize_pos i) (P.domainLength_pos i)

lemma scaleA_lt_one (i : Fin N) : P.scaleA i < 1 :=
  (div_lt_one (P.domainLength_pos i)).mpr (P.stepSize_lt_domainLength i)

lemma scaleA_mul_domainLength (i : Fin N) : P.scaleA i * P.domainLength i = P.stepSize i :=
  div_mul_cancel₀ _ (P.domainLength_pos i).ne'

/-- Affine translation term `b_i = (x_{l(i)} x_{i-1} - x_{j(i)} x_i) / |J_i|`. -/
noncomputable def shiftB (i : Fin N) : ℝ :=
  (P.knot (P.domRight i) * P.knot i.castSucc - P.knot (P.domLeft i) * P.knot i.succ) /
    P.domainLength i

lemma shiftB_def (i : Fin N) :
    P.shiftB i =
      (P.knot (P.domRight i) * P.knot i.castSucc - P.knot (P.domLeft i) * P.knot i.succ) /
        P.domainLength i :=
  rfl

/-- Affine contraction `L_i(t) = a_i t + b_i` mapping `J_i` onto `I_i`. -/
noncomputable def domainMap (i : Fin N) (t : ℝ) : ℝ :=
  P.scaleA i * t + P.shiftB i

lemma domainMap_def (i : Fin N) (t : ℝ) : P.domainMap i t = P.scaleA i * t + P.shiftB i :=
  rfl

/-- Inverse affine map `L_i^{-1}(x) = (x - b_i) / a_i`. -/
noncomputable def domainMapInv (i : Fin N) (x : ℝ) : ℝ :=
  (x - P.shiftB i) / P.scaleA i

lemma domainMapInv_def (i : Fin N) (x : ℝ) : P.domainMapInv i x = (x - P.shiftB i) / P.scaleA i :=
  rfl

@[simp]
lemma domainMap_left (i : Fin N) : P.domainMap i (P.knot (P.domLeft i)) = P.knot i.castSucc := by
  rw [domainMap_def, scaleA_def, shiftB_def, stepSize_def, domainLength_def]
  have hne : P.knot (P.domRight i) - P.knot (P.domLeft i) ≠ 0 := (P.domainLength_pos i).ne'
  field_simp [hne]
  ring

@[simp]
lemma domainMap_right (i : Fin N) : P.domainMap i (P.knot (P.domRight i)) = P.knot i.succ := by
  rw [domainMap_def, scaleA_def, shiftB_def, stepSize_def, domainLength_def]
  have hne : P.knot (P.domRight i) - P.knot (P.domLeft i) ≠ 0 := (P.domainLength_pos i).ne'
  field_simp [hne]
  ring

@[simp]
lemma domainMapInv_domainMap (i : Fin N) (t : ℝ) : P.domainMapInv i (P.domainMap i t) = t := by
  rw [domainMapInv_def, domainMap_def]
  have ha : P.scaleA i ≠ 0 := (P.scaleA_pos i).ne'
  field_simp [ha]
  ring

@[simp]
lemma domainMap_domainMapInv (i : Fin N) (x : ℝ) : P.domainMap i (P.domainMapInv i x) = x := by
  rw [domainMap_def, domainMapInv_def]
  have ha : P.scaleA i ≠ 0 := (P.scaleA_pos i).ne'
  field_simp [ha]
  ring

@[simp]
lemma domainMapInv_left (i : Fin N) :
    P.domainMapInv i (P.knot i.castSucc) = P.knot (P.domLeft i) := by
  rw [← P.domainMap_left i, domainMapInv_domainMap]

@[simp]
lemma domainMapInv_right (i : Fin N) :
    P.domainMapInv i (P.knot i.succ) = P.knot (P.domRight i) := by
  rw [← P.domainMap_right i, domainMapInv_domainMap]

lemma strictMono_domainMap (i : Fin N) : StrictMono (P.domainMap i) := by
  intro t₁ t₂ h
  rw [domainMap_def, domainMap_def]
  exact add_lt_add_left (mul_lt_mul_of_pos_left h (P.scaleA_pos i)) _

lemma strictMono_domainMapInv (i : Fin N) : StrictMono (P.domainMapInv i) := by
  intro x₁ x₂ h
  rw [domainMapInv_def, domainMapInv_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right h _) (P.scaleA_pos i)

@[continuity, fun_prop]
lemma continuous_domainMap (i : Fin N) : Continuous (P.domainMap i) :=
  (continuous_const.mul continuous_id).add continuous_const

@[continuity, fun_prop]
lemma continuous_domainMapInv (i : Fin N) : Continuous (P.domainMapInv i) :=
  (continuous_id.sub continuous_const).div_const _

lemma domainMap_sub_domainMap (i : Fin N) (t t' : ℝ) :
    P.domainMap i t - P.domainMap i t' = P.scaleA i * (t - t') := by
  rw [domainMap_def, domainMap_def]
  ring

lemma mapsTo_domainMap (i : Fin N) :
    Set.MapsTo (P.domainMap i) (P.recurrentDomain i) (P.subInterval i) := by
  intro t ht
  rw [recurrentDomain_def, Set.mem_Icc] at ht
  rw [subInterval_def, Set.mem_Icc, ← P.domainMap_left i, ← P.domainMap_right i]
  exact ⟨(P.strictMono_domainMap i).monotone ht.1, (P.strictMono_domainMap i).monotone ht.2⟩

lemma mapsTo_domainMapInv (i : Fin N) :
    Set.MapsTo (P.domainMapInv i) (P.subInterval i) (P.recurrentDomain i) := by
  intro x hx
  rw [subInterval_def, Set.mem_Icc] at hx
  rw [recurrentDomain_def, Set.mem_Icc, ← P.domainMapInv_left i, ← P.domainMapInv_right i]
  exact ⟨(P.strictMono_domainMapInv i).monotone hx.1,
    (P.strictMono_domainMapInv i).monotone hx.2⟩

lemma image_domainMap (i : Fin N) : P.domainMap i '' P.recurrentDomain i = P.subInterval i := by
  apply Set.Subset.antisymm (P.mapsTo_domainMap i).image_subset
  intro x hx
  exact ⟨P.domainMapInv i x, P.mapsTo_domainMapInv i hx, P.domainMap_domainMapInv i x⟩

lemma domainMap_mem_halfOpenSubInterval_iff (i : Fin N) (t : ℝ) :
    P.domainMap i t ∈ P.halfOpenSubInterval i ↔
      if i.val + 1 < N then t ∈ Set.Ico (P.knot (P.domLeft i)) (P.knot (P.domRight i))
      else t ∈ P.recurrentDomain i := by
  rw [halfOpenSubInterval_def, recurrentDomain_def]
  split_ifs
  · rw [Set.mem_Ico, Set.mem_Ico, ← P.domainMap_left i, ← P.domainMap_right i]
    exact ⟨fun h ↦ ⟨(P.strictMono_domainMap i).le_iff_le.mp h.1,
        (P.strictMono_domainMap i).lt_iff_lt.mp h.2⟩,
      fun h ↦ ⟨(P.strictMono_domainMap i).monotone h.1,
        P.strictMono_domainMap i h.2⟩⟩
  · rw [Set.mem_Icc, Set.mem_Icc, ← P.domainMap_left i, ← P.domainMap_right i]
    exact ⟨fun h ↦ ⟨(P.strictMono_domainMap i).le_iff_le.mp h.1,
        (P.strictMono_domainMap i).le_iff_le.mp h.2⟩,
      fun h ↦ ⟨(P.strictMono_domainMap i).monotone h.1,
        (P.strictMono_domainMap i).monotone h.2⟩⟩

end RecurrentPartition

/-! ### Bounded Functions `B(I)` and Continuous Interpolation Subspace `C_Δ(I)` -/

/-- The Banach space `B(I)` of bounded real-valued functions on `I = [x_0, x_N]` endowed with the
supremum norm `‖g‖_∞ = ⨆ x : I, |g x|`. -/
abbrev BoundedOnInterval {N : ℕ} (P : RecurrentPartition N) :=
  lp (fun _ : P.baseInterval ↦ ℝ) ⊤

section BoundedAPI

variable {N : ℕ} {P : RecurrentPartition N}

/-- Pointwise evaluation of `f ∈ B(I)` at `x ∈ I`. -/
def evalBounded (f : BoundedOnInterval P) (x : P.baseInterval) : ℝ :=
  f x

lemma evalBounded_def (f : BoundedOnInterval P) (x : P.baseInterval) :
    evalBounded f x = f x :=
  rfl

@[simp]
lemma evalBounded_add (f g : BoundedOnInterval P) (x : P.baseInterval) :
    evalBounded (f + g) x = evalBounded f x + evalBounded g x :=
  rfl

@[simp]
lemma evalBounded_sub (f g : BoundedOnInterval P) (x : P.baseInterval) :
    evalBounded (f - g) x = evalBounded f x - evalBounded g x :=
  rfl

@[simp]
lemma evalBounded_smul (c : ℝ) (f : BoundedOnInterval P) (x : P.baseInterval) :
    evalBounded (c • f) x = c * evalBounded f x :=
  rfl

@[ext]
theorem boundedOnInterval_ext {f g : BoundedOnInterval P}
    (h : ∀ x : P.baseInterval, evalBounded f x = evalBounded g x) : f = g :=
  lp.ext (funext h)

theorem abs_evalBounded_le (f : BoundedOnInterval P) (x : P.baseInterval) :
    |evalBounded f x| ≤ ‖f‖ := by
  simpa [evalBounded, Real.norm_eq_abs] using (lp.isLUB_norm f).1 ⟨x, rfl⟩

theorem norm_bounded_le_of_forall {f : BoundedOnInterval P} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : P.baseInterval, |evalBounded f x| ≤ C) : ‖f‖ ≤ C :=
  lp.norm_le_of_forall_le hC fun x ↦ by simpa [evalBounded, Real.norm_eq_abs] using h x

/-- Construct an element of `B(I)` from a uniformly bounded function `I → ℝ`. -/
noncomputable def mkBoundedOfBound (f : P.baseInterval → ℝ) (C : ℝ)
    (h : ∀ x : P.baseInterval, |f x| ≤ C) : BoundedOnInterval P :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; simpa [Real.norm_eq_abs] using h x⟩⟩

@[simp]
lemma evalBounded_mkBoundedOfBound (f : P.baseInterval → ℝ) (C : ℝ)
    (h : ∀ x : P.baseInterval, |f x| ≤ C) (x : P.baseInterval) :
    evalBounded (mkBoundedOfBound f C h) x = f x :=
  rfl

/-- Canonical isometric embedding of `C(I, ℝ)` (`I →ᵇ ℝ`) into `B(I)`. -/
noncomputable def continuousToBounded (g : P.baseInterval →ᵇ ℝ) : BoundedOnInterval P :=
  mkBoundedOfBound g ‖g‖ fun x ↦ by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm g x

@[simp]
lemma evalBounded_continuousToBounded (g : P.baseInterval →ᵇ ℝ) (x : P.baseInterval) :
    evalBounded (continuousToBounded g) x = g x :=
  rfl

end BoundedAPI

/-- The closed affine subspace `C_Δ(I) = {g ∈ C(I) : g(x_k) = y_k for k = 0, …, N}` of continuous
functions interpolating the prescribed data `Δ = {(x_k, y_k)}`. -/
def InterpSubspace {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ) :
    Set (P.baseInterval →ᵇ ℝ) :=
  {g | ∀ k : Fin (N + 1), g ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k}

lemma interpSubspace_def {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ) :
    InterpSubspace P y =
      {g | ∀ k : Fin (N + 1), g ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k} :=
  rfl

@[simp]
lemma mem_interpSubspace_iff {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)
    (g : P.baseInterval →ᵇ ℝ) :
    g ∈ InterpSubspace P y ↔ ∀ k : Fin (N + 1), g ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k :=
  Iff.rfl

/-- `C_Δ(I)` is closed in `C(I)` (`I →ᵇ ℝ`). -/
theorem isClosed_interpSubspace {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ) :
    IsClosed (InterpSubspace P y) := by
  have heq : InterpSubspace P y =
      ⋂ k : Fin (N + 1), {g : P.baseInterval →ᵇ ℝ |
        g ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k} := by
    ext g; simp [InterpSubspace]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_eq ?_ continuous_const
  refine LipschitzWith.continuous (K := 1) fun g h ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
    ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  exact BoundedContinuousFunction.dist_coe_le_dist
    (⟨P.knot k, P.knot_mem_baseInterval k⟩ : P.baseInterval)

/-- Piecewise linear interpolant through `{(x_k, y_k)}` on `I`, witnessing nonemptiness of
`C_Δ(I)`. -/
noncomputable def piecewiseLinearInterp {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N,
    let a := P.knot i.castSucc
    let b := P.knot i.succ
    let t := max a (min x b)
    (y i.castSucc * (b - t) + y i.succ * (t - a)) / (b - a) -
      (if i.val = 0 then 0 else y i.castSucc)

lemma continuous_piecewiseLinearInterp {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ) :
    Continuous (piecewiseLinearInterp P y) := by
  unfold piecewiseLinearInterp
  fun_prop

lemma piecewiseLinearInterp_knot {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : piecewiseLinearInterp P y (P.knot k) = y k := by
  unfold piecewiseLinearInterp
  have hterm : ∀ i : Fin N,
      (let a := P.knot i.castSucc
       let b := P.knot i.succ
       let t := max a (min (P.knot k) b)
       (y i.castSucc * (b - t) + y i.succ * (t - a)) / (b - a) -
         (if i.val = 0 then 0 else y i.castSucc)) =
      if i.val < k.val then y i.succ - (if i.val = 0 then 0 else y i.castSucc)
      else y i.castSucc - (if i.val = 0 then 0 else y i.castSucc) := by
    intro i
    dsimp only
    have hne : P.knot i.succ - P.knot i.castSucc ≠ 0 := (P.stepSize_pos i).ne'
    by_cases hik : i.val < k.val
    · rw [ite_eq_left hik]
      have hk_ge : P.knot i.succ ≤ P.knot k :=
        P.strictMono_knot.monotone (Nat.succ_le_of_lt hik)
      have ha_le : P.knot i.castSucc ≤ P.knot i.succ :=
        P.strictMono_knot.monotone (Fin.castSucc_le_succ i)
      rw [min_eq_right hk_ge, max_eq_right ha_le]
      field_simp [hne]; ring
    · rw [ite_eq_right hik]
      have hk_le : P.knot k ≤ P.knot i.castSucc :=
        P.strictMono_knot.monotone (by change k.val ≤ i.val; omega)
      have hk_le_b : P.knot k ≤ P.knot i.succ :=
        hk_le.trans (P.strictMono_knot.monotone (Fin.castSucc_le_succ i))
      rw [min_eq_left hk_le_b, max_eq_left hk_le]
      field_simp [hne]; ring
  simp_rw [hterm]
  have hind : ∀ m : ℕ, ∀ (hm : m ≤ N),
      (∑ i : Fin N,
        if i.val < m then y i.succ - (if i.val = 0 then 0 else y i.castSucc)
        else y i.castSucc - (if i.val = 0 then 0 else y i.castSucc)) =
      y ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m hm
    induction m with
    | zero =>
      have h0 : ∀ i : Fin N, ¬ i.val < 0 := fun _ ↦ Nat.not_lt_zero _
      simp_rw [ite_eq_right (h0 _)]
      let i0 : Fin N := ⟨0, P.pos⟩
      have hsplit : (Finset.univ : Finset (Fin N)) = insert i0 (Finset.univ.erase i0) :=
        (Finset.insert_erase (Finset.mem_univ i0)).symm
      rw [hsplit, Finset.sum_insert (Finset.notMem_erase i0 _)]
      have hrest : ∑ i ∈ Finset.univ.erase i0,
          (y i.castSucc - if i.val = 0 then 0 else y i.castSucc) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne0 : i.val ≠ 0 := by
          intro h; apply Finset.ne_of_mem_erase hi; exact Fin.ext h
        rw [ite_eq_right hne0, sub_self]
      rw [hrest, add_zero]
      simp [i0]
    | succ d ih =>
      have hd_lt : d < N := Nat.lt_of_succ_le hm
      let id_fin : Fin N := ⟨d, hd_lt⟩
      have hprev := ih (Nat.le_of_succ_le hm)
      have hdiff : ∀ i : Fin N,
          (if i.val < d + 1 then y i.succ - (if i.val = 0 then 0 else y i.castSucc)
           else y i.castSucc - (if i.val = 0 then 0 else y i.castSucc)) -
          (if i.val < d then y i.succ - (if i.val = 0 then 0 else y i.castSucc)
           else y i.castSucc - (if i.val = 0 then 0 else y i.castSucc)) =
          if i = id_fin then
            y ⟨d + 1, Nat.lt_succ_of_le hm⟩ - y ⟨d, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
          else 0 := by
        intro i
        by_cases hi : i = id_fin
        · subst hi
          have h1 : id_fin.val < d + 1 := Nat.lt_succ_self d
          have h2 : ¬ id_fin.val < d := Nat.lt_irrefl d
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl]
          have hs : id_fin.succ = ⟨d + 1, Nat.lt_succ_of_le hm⟩ := rfl
          have hc : id_fin.castSucc = ⟨d, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
          rw [hs, hc]
          ring
        · rw [ite_eq_right hi]
          by_cases hlt : i.val < d
          · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt, sub_self]
          · have hnot : ¬ i.val < d + 1 := by
              have hne_d : i.val ≠ d := fun h ↦ hi (Fin.ext h)
              omega
            rw [ite_eq_right hnot, ite_eq_right hlt, sub_self]
      have hsum_diff : (∑ i : Fin N,
          ((if i.val < d + 1 then y i.succ - (if i.val = 0 then 0 else y i.castSucc)
            else y i.castSucc - (if i.val = 0 then 0 else y i.castSucc)) -
           (if i.val < d then y i.succ - (if i.val = 0 then 0 else y i.castSucc)
            else y i.castSucc - (if i.val = 0 then 0 else y i.castSucc)))) =
          y ⟨d + 1, Nat.lt_succ_of_le hm⟩ - y ⟨d, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := by
        simp_rw [hdiff]
        simp
      rw [Finset.sum_sub_distrib, hprev] at hsum_diff
      linarith
  exact hind k.val (Nat.le_of_lt_succ k.isLt)

/-- `C_Δ(I)` is nonempty for every data vector `y : Fin (N + 1) → ℝ`. -/
theorem nonempty_interpSubspace {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ) :
    (InterpSubspace P y).Nonempty := by
  let fC : C(P.baseInterval, ℝ) :=
    ⟨fun x ↦ piecewiseLinearInterp P y x.1,
      (continuous_piecewiseLinearInterp P y).comp continuous_subtype_val⟩
  refine ⟨BoundedContinuousFunction.mkOfCompact fC, fun k ↦ ?_⟩
  exact piecewiseLinearInterp_knot P y k

/-- `C_Δ(I)` is a complete metric space under the induced supremum metric. -/
instance completeSpace_interpSubspace {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ) :
    CompleteSpace (InterpSubspace P y) :=
  (isClosed_interpSubspace P y).completeSpace_coe

end Papers.arxiv_2609_32557
