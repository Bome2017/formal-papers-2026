module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Exact Solutions and Conditional Lower Bounds for `(k, r)`-CLAV

This module formalizes Section 2 of `arXiv:2601.09489`:

* **Section 2.1 (`sec:lb`)**:
  - `IsTildeOmega`: formal `Ω̃` asymptotic lower bound hiding polylogarithmic factors.
  - `StrongSetDisjointnessConjecture` (Conjecture 1, `main.tex:376-377`) and
    `SetIntersectionCountConjecture` (Conjecture 2, `main.tex:399-401`) on uniform static
    cell-probe data structures (`StaticCellProbeScheme`).
  - `setFamilyToCLAV`: exact reduction from `r`-SetDisjointness / `r`-SetIntersectionCount to
    `(r, r)`-CLAV preserving `N` exactly (`setFamilyToCLAV_tripleCount`,
    `setFamilyToCLAV_clavCount`).
  - `thm_lowergeneral` and `thm_lowergeneral_intersectionCount`:
    Conjectures 1 and 2 imply the matching `S T^r = Ω̃(N^r)` and `S T^r = Ω̃((r N)^r)` tradeoffs
    for exact `(k, r)`-CLAV data structures.

* **Section 2.2 (`sec:exactupper`)**:
  - Large/small region partition `largeRegions` / `smallRegions` with exact bound
    `card_largeRegions_le` (`|L_λ| ≤ min(m, N / λ)`).
  - Genuine step-counted binary search `lowerBound` and `binarySearchLookup` on indexed sorted
    arrays, proving exactness and logarithmic comparison bounds.
  - Concrete data structure `ExactCLAVDS` (`sortedT`, `smallUsers`, `T_Q`, `U_Q` for nonempty
    `Q ⊆ L_λ` with `|Q| ≤ r`) and **Algorithm 1** (`exactCLAVQuery`),
    with exact correctness (`ExactCLAVDS.query_fst_eq_clavCount`).
  - `thm_exactalg`: exact space bound
    `O((min{m, N / λ})^r · n + N)` words, construction step bound
    `Õ((min{m, N / λ})^r · r · n)`, and query step bound `Õ(min{r λ, N})`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe
open scoped BigOperators

/-! ### Asymptotic `Ω̃` Definition -/

/-- `f = Ω̃(g)` (hiding polylogarithmic factors in `N`): there exist a polylog exponent `c`, a
constant `C > 0`, and a threshold `N₀` such that `C * g N ≤ f N * (log (N + 2)) ^ c` for all
`N ≥ N₀`. -/
def IsTildeOmega (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, C * g N ≤ f N * (Real.log (N + 2 : ℝ)) ^ c

/-- Semantic characterization of `IsTildeOmega`. -/
theorem isTildeOmega_iff {f g : ℕ → ℝ} :
    IsTildeOmega f g ↔
      ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
        ∀ N ≥ N₀, C * g N ≤ f N * (Real.log (N + 2 : ℝ)) ^ c :=
  Iff.rfl

/-! ### Section 2.1: Reduction from `r`-SetDisjointness and `r`-SetIntersectionCount -/

/-- The union `⋃_{j=0}^{m-1} S_j` of all sets in a `SetFamilyInstance`. -/
def SetFamilyInstance.activeUniverse {u m : ℕ} (sf : SetFamilyInstance u m) : Finset (Fin u) :=
  univ.biUnion sf.sets

/-- The active universe size never exceeds `N = ∑_j |S_j|`. -/
theorem SetFamilyInstance.card_activeUniverse_le_totalSize {u m : ℕ} (sf : SetFamilyInstance u m) :
    sf.activeUniverse.card ≤ sf.totalSize := by
  rw [sf.totalSize_eq_sum_card]
  exact card_biUnion_le

/-- Exact reduction from an `r`-SetDisjointness / `r`-SetIntersectionCount instance
`sf : SetFamilyInstance u m` of total size `sf.totalSize = N` to a `(k, r)`-CLAV instance with
`N` users (relabeling `⋃ S_j` injectively into `Fin N` with any remaining slots idle), `m` regions,
and unit stay times `τ_{i,j} ∈ {0, 1}` (`main.tex:387-390`). -/
noncomputable def setFamilyToCLAV {u m N : ℕ} (sf : SetFamilyInstance u m)
    (_hN : sf.totalSize = N) : CLAVInstance N m :=
  let e : sf.activeUniverse ≃ Fin sf.activeUniverse.card := sf.activeUniverse.equivFin
  { time := fun i j =>
      if hi : i.val < sf.activeUniverse.card then
        if (e.symm ⟨i.val, hi⟩).val ∈ sf.sets j then 1 else 0
      else 0
    time_nonneg := fun i j => by
      split_ifs <;> norm_num }

/-- The reduction preserves the total number of triplets: `N_CLAV = ∑_j |S_j| = N`. -/
theorem setFamilyToCLAV_tripleCount {u m N : ℕ} (sf : SetFamilyInstance u m)
    (hN : sf.totalSize = N) :
    (setFamilyToCLAV sf hN).tripleCount = N := by
  classical
  subst hN
  rw [CLAVInstance.tripleCount_eq_sum_regionUsers]
  conv_rhs => rw [sf.totalSize_eq_sum_card]
  refine sum_congr rfl fun j _ => ?_
  let e : sf.activeUniverse ≃ Fin sf.activeUniverse.card := sf.activeUniverse.equivFin
  have hle : sf.activeUniverse.card ≤ sf.totalSize := sf.card_activeUniverse_le_totalSize
  have hlt_mem : ∀ {i : Fin sf.totalSize},
      i ∈ (setFamilyToCLAV sf rfl).regionUsers j → i.val < sf.activeUniverse.card := by
    intro i hi
    rw [CLAVInstance.mem_regionUsers_iff] at hi
    dsimp only [setFamilyToCLAV] at hi
    by_contra hlt
    simp [hlt] at hi
  refine Finset.card_bij
    (fun i hi => (e.symm ⟨i.val, hlt_mem hi⟩).val)
    (fun i hi => by
      have hlt := hlt_mem hi
      rw [CLAVInstance.mem_regionUsers_iff] at hi
      dsimp only [setFamilyToCLAV] at hi
      simp only [hlt, ↓reduceDIte] at hi
      by_contra hnot
      change (if (e.symm ⟨i.val, hlt⟩).val ∈ sf.sets j then (1 : ℝ) else 0) > 0 at hi
      simp [hnot] at hi)
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have hsub : e.symm ⟨i₁.val, hlt_mem hi₁⟩ = e.symm ⟨i₂.val, hlt_mem hi₂⟩ := Subtype.ext heq
      have hfin : (⟨i₁.val, hlt_mem hi₁⟩ : Fin sf.activeUniverse.card) =
          ⟨i₂.val, hlt_mem hi₂⟩ := e.symm.injective hsub
      exact Fin.ext (Fin.mk.inj hfin))
    (fun x hx => by
      have hxU : x ∈ sf.activeUniverse := mem_biUnion.mpr ⟨j, mem_univ j, hx⟩
      let idx : Fin sf.activeUniverse.card := e ⟨x, hxU⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hle⟩, ?_, ?_⟩
      · rw [CLAVInstance.mem_regionUsers_iff]
        dsimp only [setFamilyToCLAV]
        simp only [idx.isLt, ↓reduceDIte]
        have hsym : e.symm idx = ⟨x, hxU⟩ := e.symm_apply_apply ⟨x, hxU⟩
        change (if (e.symm idx).val ∈ sf.sets j then (1 : ℝ) else 0) > 0
        simp only [hsym, hx, ↓reduceIte, zero_lt_one]
      · have hsym : e.symm idx = ⟨x, hxU⟩ := e.symm_apply_apply ⟨x, hxU⟩
        simp only [Fin.eta, hsym])

/-- For any nonempty query `Q`, querying `setFamilyToCLAV sf hN` with threshold `k = |Q|` returns
the exact intersection size `|⋂_{j ∈ Q} S_j|`. -/
theorem setFamilyToCLAV_clavCount {u m N : ℕ} (sf : SetFamilyInstance u m)
    (hN : sf.totalSize = N) {Q : Finset (Fin m)} (hQ : Q.Nonempty) :
    (setFamilyToCLAV sf hN).clavCount Q (Q.card : ℝ) = sf.interCount Q := by
  classical
  let e : sf.activeUniverse ≃ Fin sf.activeUniverse.card := sf.activeUniverse.equivFin
  have hle : sf.activeUniverse.card ≤ N := hN ▸ sf.card_activeUniverse_le_totalSize
  have hQpos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
  have hlt_of_mem : ∀ {i : Fin N},
      i ∈ (setFamilyToCLAV sf hN).qualifyingUsers Q (Q.card : ℝ) →
      i.val < sf.activeUniverse.card := by
    intro i hi
    rw [CLAVInstance.mem_qualifyingUsers_iff] at hi
    by_contra hge
    have hzero : (setFamilyToCLAV sf hN).aggTime i Q = 0 := by
      rw [CLAVInstance.aggTime_eq_sum]
      exact sum_eq_zero fun j _ => by
        dsimp only [setFamilyToCLAV]
        simp [hge]
    linarith
  have hmem_all : ∀ {i : Fin N} (hi : i.val < sf.activeUniverse.card),
      (Q.card : ℝ) ≤ (setFamilyToCLAV sf hN).aggTime i Q ↔
      ∀ j ∈ Q, (e.symm ⟨i.val, hi⟩).val ∈ sf.sets j := by
    intro i hi
    have hsum : (setFamilyToCLAV sf hN).aggTime i Q =
        ((Q.filter fun j => (e.symm ⟨i.val, hi⟩).val ∈ sf.sets j).card : ℝ) := by
      rw [CLAVInstance.aggTime_eq_sum, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [setFamilyToCLAV]
      simp only [hi, ↓reduceDIte]
      change (if (e.symm ⟨i.val, hi⟩).val ∈ sf.sets j then (1 : ℝ) else 0) = _
      split_ifs <;> simp
    rw [hsum, Nat.cast_le]
    constructor
    · intro hcard j hj
      have heq : Q.filter (fun j => (e.symm ⟨i.val, hi⟩).val ∈ sf.sets j) = Q :=
        eq_of_subset_of_card_le (filter_subset _ Q) hcard
      have : j ∈ Q.filter (fun j => (e.symm ⟨i.val, hi⟩).val ∈ sf.sets j) := heq.symm ▸ hj
      exact (mem_filter.mp this).2
    · intro hall
      have heq : Q.filter (fun j => (e.symm ⟨i.val, hi⟩).val ∈ sf.sets j) = Q :=
        filter_true_of_mem hall
      rw [heq]
  rw [CLAVInstance.clavCount_eq_card_qualifyingUsers,
    SetFamilyInstance.interCount_eq_card_queryInter]
  refine Finset.card_bij
    (fun i hi => (e.symm ⟨i.val, hlt_of_mem hi⟩).val)
    (fun i hi => by
      rw [SetFamilyInstance.mem_queryInter_iff]
      exact (hmem_all (hlt_of_mem hi)).mp ((CLAVInstance.mem_qualifyingUsers_iff _ _ _ _).mp hi))
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have hsub : e.symm ⟨i₁.val, hlt_of_mem hi₁⟩ = e.symm ⟨i₂.val, hlt_of_mem hi₂⟩ :=
        Subtype.ext heq
      have hfin : (⟨i₁.val, hlt_of_mem hi₁⟩ : Fin sf.activeUniverse.card) =
          ⟨i₂.val, hlt_of_mem hi₂⟩ := e.symm.injective hsub
      exact Fin.ext (Fin.mk.inj hfin))
    (fun x hx => by
      rw [SetFamilyInstance.mem_queryInter_iff] at hx
      rcases hQ with ⟨j₀, hj₀⟩
      have hxU : x ∈ sf.activeUniverse := mem_biUnion.mpr ⟨j₀, mem_univ j₀, hx j₀ hj₀⟩
      let idx : Fin sf.activeUniverse.card := e ⟨x, hxU⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hle⟩, ?_, ?_⟩
      · rw [CLAVInstance.mem_qualifyingUsers_iff]
        refine (hmem_all idx.isLt).mpr fun j hj => ?_
        have hsym : e.symm idx = ⟨x, hxU⟩ := e.symm_apply_apply ⟨x, hxU⟩
        simpa only [Fin.eta, hsym] using hx j hj
      · have hsym : e.symm idx = ⟨x, hxU⟩ := e.symm_apply_apply ⟨x, hxU⟩
        simp only [Fin.eta, hsym])

/-- Decision version of the reduction: `setFamilyToCLAV sf hN` returns a positive count iff the
queried sets are not disjoint. -/
theorem setFamilyToCLAV_isNotDisjoint {u m N : ℕ} (sf : SetFamilyInstance u m)
    (hN : sf.totalSize = N) {Q : Finset (Fin m)} (hQ : Q.Nonempty) :
    decide (0 < (setFamilyToCLAV sf hN).clavCount Q (Q.card : ℝ)) = sf.isNotDisjoint Q := by
  rw [setFamilyToCLAV_clavCount sf hN hQ, sf.isNotDisjoint_eq_decide]
  simp only [SetFamilyInstance.interCount_pos_iff]

/-- A uniform cell-probe solver family for `r`-SetDisjointness achieving space `≤ S N` words and
worst-case query probes `≤ T N` on every instance `(u, m, N)` in the standard word-RAM regime
`w ≥ log₂(u + m + N + 2) + 2`. -/
def SolvesSetDisjointness (r : ℕ) (S T : ℕ → ℕ) : Prop :=
  ∀ (u m N w : ℕ), Nat.log 2 (u + m + N + 2) + 2 ≤ w →
    ∃ sch : StaticCellProbeScheme
        {sf : SetFamilyInstance u m // sf.totalSize = N}
        {Q : Finset (Fin m) // Q.card = r} Bool,
      sch.space ≤ S N ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T N) ∧
      ∀ sf q, sch.answer sf q = sf.val.isNotDisjoint q.val

/-- A uniform cell-probe solver family for `r`-SetIntersectionCount achieving space `≤ S N` words
and worst-case query probes `≤ T N` on every instance `(u, m, N)` in the standard word-RAM regime
`w ≥ log₂(u + m + N + 2) + 2`. -/
def SolvesSetIntersectionCount (r : ℕ) (S T : ℕ → ℕ) : Prop :=
  ∀ (u m N w : ℕ), Nat.log 2 (u + m + N + 2) + 2 ≤ w →
    ∃ sch : StaticCellProbeScheme
        {sf : SetFamilyInstance u m // sf.totalSize = N}
        {Q : Finset (Fin m) // Q.card = r} ℕ,
      sch.space ≤ S N ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T N) ∧
      ∀ sf q, sch.answer sf q = sf.val.interCount q.val

/-- A uniform cell-probe solver family for exact `(k, r)`-CLAV achieving space `≤ S N` words and
worst-case query probes `≤ T N` on every instance `(n, m, N)` and positive threshold `k > 0` in
the standard word-RAM regime `w ≥ log₂(n + m + N + 2) + 1`. -/
def SolvesExactCLAV (r : ℕ) (S T : ℕ → ℕ) : Prop :=
  ∀ (n m N w : ℕ) (k : ℝ), 0 < k → Nat.log 2 (n + m + N + 2) + 1 ≤ w →
    ∃ sch : StaticCellProbeScheme
        {inst : CLAVInstance n m // inst.tripleCount = N}
        {Q : Finset (Fin m) // Q.card = r} ℕ,
      sch.space ≤ S N ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T N) ∧
      ∀ inst q, sch.answer inst q = inst.val.clavCount q.val k

/-- **Conjecture 1** (Strong `r`-SetDisjointness Conjecture, Goldstein et al. 2017;
`main.tex:376-377`): any static cell-probe data structure for `r`-SetDisjointness using space
`S(N)` and query time `T(N)` satisfies `S(N) · T(N)^r = Ω̃(N^r)`. -/
def StrongSetDisjointnessConjecture (r : ℕ) : Prop :=
  ∀ S T : ℕ → ℕ, SolvesSetDisjointness r S T →
    IsTildeOmega (fun N => (S N : ℝ) * (T N : ℝ) ^ r) (fun N => (N : ℝ) ^ r)

/-- **Conjecture 2** (`r`-SetIntersectionCount Conjecture, `main.tex:399-401`): any static
cell-probe data structure for `r`-SetIntersectionCount using space `S(N)` and query time `T(N)`
satisfies `S(N) · T(N)^r = Ω̃((r N)^r)`. -/
def SetIntersectionCountConjecture (r : ℕ) : Prop :=
  ∀ S T : ℕ → ℕ, SolvesSetIntersectionCount r S T →
    IsTildeOmega (fun N => (S N : ℝ) * (T N : ℝ) ^ r) (fun N => ((r : ℝ) * N) ^ r)

/-- Semantic characterization of `SolvesSetDisjointness`. -/
theorem solvesSetDisjointness_iff {r : ℕ} {S T : ℕ → ℕ} :
    SolvesSetDisjointness r S T ↔
      ∀ (u m N w : ℕ), Nat.log 2 (u + m + N + 2) + 2 ≤ w →
        ∃ sch : StaticCellProbeScheme
            {sf : SetFamilyInstance u m // sf.totalSize = N}
            {Q : Finset (Fin m) // Q.card = r} Bool,
          sch.space ≤ S N ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T N) ∧
          ∀ sf q, sch.answer sf q = sf.val.isNotDisjoint q.val :=
  Iff.rfl

/-- Semantic characterization of `SolvesSetIntersectionCount`. -/
theorem solvesSetIntersectionCount_iff {r : ℕ} {S T : ℕ → ℕ} :
    SolvesSetIntersectionCount r S T ↔
      ∀ (u m N w : ℕ), Nat.log 2 (u + m + N + 2) + 2 ≤ w →
        ∃ sch : StaticCellProbeScheme
            {sf : SetFamilyInstance u m // sf.totalSize = N}
            {Q : Finset (Fin m) // Q.card = r} ℕ,
          sch.space ≤ S N ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T N) ∧
          ∀ sf q, sch.answer sf q = sf.val.interCount q.val :=
  Iff.rfl

/-- Semantic characterization of `SolvesExactCLAV`. -/
theorem solvesExactCLAV_iff {r : ℕ} {S T : ℕ → ℕ} :
    SolvesExactCLAV r S T ↔
      ∀ (n m N w : ℕ) (k : ℝ), 0 < k → Nat.log 2 (n + m + N + 2) + 1 ≤ w →
        ∃ sch : StaticCellProbeScheme
            {inst : CLAVInstance n m // inst.tripleCount = N}
            {Q : Finset (Fin m) // Q.card = r} ℕ,
          sch.space ≤ S N ∧ sch.wordBits = w ∧ sch.HasQueryTimeBound (T N) ∧
          ∀ inst q, sch.answer inst q = inst.val.clavCount q.val k :=
  Iff.rfl

/-- Semantic characterization of `StrongSetDisjointnessConjecture`. -/
theorem strongSetDisjointnessConjecture_iff {r : ℕ} :
    StrongSetDisjointnessConjecture r ↔
      ∀ S T : ℕ → ℕ, SolvesSetDisjointness r S T →
        IsTildeOmega (fun N => (S N : ℝ) * (T N : ℝ) ^ r) (fun N => (N : ℝ) ^ r) :=
  Iff.rfl

/-- Semantic characterization of `SetIntersectionCountConjecture`. -/
theorem setIntersectionCountConjecture_iff {r : ℕ} :
    SetIntersectionCountConjecture r ↔
      ∀ S T : ℕ → ℕ, SolvesSetIntersectionCount r S T →
        IsTildeOmega (fun N => (S N : ℝ) * (T N : ℝ) ^ r) (fun N => ((r : ℝ) * N) ^ r) :=
  Iff.rfl

/-- Exact cell-probe reduction: any `(k, r)`-CLAV solver (`r ≥ 1`) immediately yields an
`r`-SetIntersectionCount solver with identical space and probe bounds. -/
theorem solvesSetIntersectionCount_of_solvesExactCLAV {r : ℕ} (hr : 1 ≤ r) {S T : ℕ → ℕ}
    (hclav : SolvesExactCLAV r S T) : SolvesSetIntersectionCount r S T := by
  intro u m N w hw_u
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hw_N : Nat.log 2 (N + m + N + 2) + 1 ≤ w := by
    have hle : N + m + N + 2 ≤ 2 * (u + m + N + 2) := by omega
    have hlog : Nat.log 2 (N + m + N + 2) ≤ Nat.log 2 (2 * (u + m + N + 2)) :=
      Nat.log_mono_right hle
    rw [mul_comm 2, Nat.log_mul_base (by decide) (by omega)] at hlog
    omega
  obtain ⟨sch, hS, hw, hT, hans⟩ := hclav N m N w (r : ℝ) hrpos hw_N
  let f : {sf : SetFamilyInstance u m // sf.totalSize = N} →
      {inst : CLAVInstance N m // inst.tripleCount = N} :=
    fun sf => ⟨setFamilyToCLAV sf.val sf.property, setFamilyToCLAV_tripleCount sf.val sf.property⟩
  refine ⟨sch.reduce f id id, by simpa using hS, by simpa using hw,
    sch.reduce_hasQueryTimeBound f id id hT, fun sf q => ?_⟩
  rw [sch.reduce_answer]
  have hne : q.val.Nonempty := Finset.card_pos.mp (by omega : 0 < q.val.card)
  simpa only [id_eq, f, ← q.property, setFamilyToCLAV_clavCount sf.val sf.property hne] using
    hans (f sf) q

/-- Exact cell-probe reduction: any `(k, r)`-CLAV solver (`r ≥ 1`) immediately yields an
`r`-SetDisjointness solver with identical space and probe bounds. -/
theorem solvesSetDisjointness_of_solvesExactCLAV {r : ℕ} (hr : 1 ≤ r) {S T : ℕ → ℕ}
    (hclav : SolvesExactCLAV r S T) : SolvesSetDisjointness r S T := by
  intro u m N w hw_u
  obtain ⟨sch, hS, hw, hT, hans⟩ :=
    solvesSetIntersectionCount_of_solvesExactCLAV hr hclav u m N w hw_u
  refine ⟨sch.reduce id id (fun c => decide (0 < c)), by simpa using hS, by simpa using hw,
    sch.reduce_hasQueryTimeBound id id _ hT, fun sf q => ?_⟩
  rw [sch.reduce_answer, id_eq, id_eq, hans sf q, sf.val.isNotDisjoint_eq_decide]
  simp only [SetFamilyInstance.interCount_pos_iff]

/-- **Theorem 2.1 (`thm:lowergeneral`, `main.tex:382-390`)**: assuming Conjecture 1 (the Strong
`r`-SetDisjointness Conjecture) for `r ≥ 1`, any exact `(k, r)`-CLAV data structure using space
`S(N)` and query time `T(N)` must satisfy `S(N) · T(N)^r = Ω̃(N^r)`. -/
theorem thm_lowergeneral {r : ℕ} (hr : 1 ≤ r) (hconj : StrongSetDisjointnessConjecture r)
    {S T : ℕ → ℕ} (hclav : SolvesExactCLAV r S T) :
    IsTildeOmega (fun N => (S N : ℝ) * (T N : ℝ) ^ r) (fun N => (N : ℝ) ^ r) :=
  hconj S T (solvesSetDisjointness_of_solvesExactCLAV hr hclav)

/-- **Conjecture 2 consequence (`main.tex:404`)**: assuming Conjecture 2 (the
`r`-SetIntersectionCount Conjecture) for `r ≥ 1`, any exact `(k, r)`-CLAV data structure using
space `S(N)` and query time `T(N)` must satisfy `S(N) · T(N)^r = Ω̃((r N)^r)`. -/
theorem thm_lowergeneral_intersectionCount {r : ℕ} (hr : 1 ≤ r)
    (hconj : SetIntersectionCountConjecture r) {S T : ℕ → ℕ} (hclav : SolvesExactCLAV r S T) :
    IsTildeOmega (fun N => (S N : ℝ) * (T N : ℝ) ^ r) (fun N => ((r : ℝ) * N) ^ r) :=
  hconj S T (solvesSetIntersectionCount_of_solvesExactCLAV hr hclav)

/-! ### Section 2.2: Exact Space-Time Tradeoff Data Structure (Algorithm 1, Theorem 2.2) -/

/-- A genuine step-counted binary search for the lower bound `min {t | k ≤ f t}` on a monotone
sequence `f : Fin len → α`, returning `(index, comparisonCount)`. -/
def lowerBoundAux {len : ℕ} {α : Type*} [LinearOrder α] (f : Fin len → α) (k : α) :
    (lo hi : ℕ) → lo ≤ hi → hi ≤ len → ℕ × ℕ
  | lo, hi, hlo, hhi =>
    if hlt : lo < hi then
      let mid := (lo + hi) / 2
      have hmid_lt : mid < len := by omega
      if k ≤ f ⟨mid, hmid_lt⟩ then
        let res := lowerBoundAux f k lo mid (by omega) (by omega)
        (res.1, res.2 + 1)
      else
        let res := lowerBoundAux f k (mid + 1) hi (by omega) hhi
        (res.1, res.2 + 1)
    else
      (lo, 0)
termination_by lo hi _ _ => hi - lo

/-- Lower-bound binary search on a sorted array `f : Fin len → α`, returning `(idx, steps)`. -/
def lowerBound {len : ℕ} {α : Type*} [LinearOrder α] (f : Fin len → α) (k : α) : ℕ × ℕ :=
  lowerBoundAux f k 0 len (Nat.zero_le len) le_rfl

private theorem lowerBoundAux_spec {len : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin len → α} (hf : Monotone f) (k : α) :
    ∀ (d : ℕ) (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ len),
      hi - lo = d →
      (∀ i : Fin len, i.val < lo → f i < k) →
      (∀ i : Fin len, hi ≤ i.val → k ≤ f i) →
      let res := lowerBoundAux f k lo hi hlo hhi
      lo ≤ res.1 ∧ res.1 ≤ hi ∧
      (∀ i : Fin len, i.val < res.1 → f i < k) ∧
      (∀ i : Fin len, res.1 ≤ i.val → k ≤ f i) ∧
      res.2 ≤ Nat.log 2 d + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hlo hhi hd hleft hright
    unfold lowerBoundAux
    dsimp only
    split_ifs with hlt hcmp
    · set mid := (lo + hi) / 2
      have hsub : mid - lo < d := by omega
      have hmid_right : ∀ i : Fin len, mid ≤ i.val → k ≤ f i := fun i hi' =>
        hcmp.trans (hf (show (⟨mid, by omega⟩ : Fin len) ≤ i from hi'))
      obtain ⟨r1, r2, r3, r4, r5⟩ :=
        ih (mid - lo) hsub lo mid (by omega) (by omega) rfl hleft hmid_right
      refine ⟨r1, r2.trans (by omega), r3, r4, ?_⟩
      by_cases h0 : mid - lo = 0
      · have hbase : lowerBoundAux f k lo mid (by omega) (by omega) = (lo, 0) := by
          unfold lowerBoundAux
          simp [show ¬ lo < mid by omega]
        rw [hbase]
        simp
      · have hlog : Nat.log 2 (mid - lo) + 1 ≤ Nat.log 2 d := by
          have h2 : 2 * (mid - lo) ≤ d := by omega
          calc Nat.log 2 (mid - lo) + 1
              = Nat.log 2 (2 * (mid - lo)) := by
                rw [mul_comm, Nat.log_mul_base (by decide) h0]
            _ ≤ Nat.log 2 d := Nat.log_mono_right h2
        dsimp only [mid] at r5 hlog
        omega
    · set mid := (lo + hi) / 2
      have hsub : hi - (mid + 1) < d := by omega
      have hmid_left : ∀ i : Fin len, i.val < mid + 1 → f i < k := fun i hi' => by
        have hlt_k : f ⟨mid, by omega⟩ < k := not_le.mp hcmp
        have hle_i : i ≤ (⟨mid, by omega⟩ : Fin len) :=
          Fin.le_iff_val_le_val.mpr (show i.val ≤ mid by omega)
        exact (hf hle_i).trans_lt hlt_k
      obtain ⟨r1, r2, r3, r4, r5⟩ :=
        ih (hi - (mid + 1)) hsub (mid + 1) hi (by omega) hhi rfl hmid_left hright
      refine ⟨(by omega : lo ≤ mid + 1).trans r1, r2, r3, r4, ?_⟩
      by_cases h0 : hi - (mid + 1) = 0
      · have hbase : lowerBoundAux f k (mid + 1) hi (by omega) hhi = (mid + 1, 0) := by
          unfold lowerBoundAux
          simp [show ¬ mid + 1 < hi by omega]
        rw [hbase]
        simp
      · have hlog : Nat.log 2 (hi - (mid + 1)) + 1 ≤ Nat.log 2 d := by
          have h2 : 2 * (hi - (mid + 1)) ≤ d := by omega
          calc Nat.log 2 (hi - (mid + 1)) + 1
              = Nat.log 2 (2 * (hi - (mid + 1))) := by
                rw [mul_comm, Nat.log_mul_base (by decide) h0]
            _ ≤ Nat.log 2 d := Nat.log_mono_right h2
        dsimp only [mid] at r5 hlog
        omega
    · refine ⟨le_rfl, hlo, hleft, fun i hi' => hright i (by omega), by omega⟩

/-- Correctness and logarithmic comparison bound of `lowerBound` on any monotone array. -/
theorem lowerBound_spec {len : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin len → α} (hf : Monotone f) (k : α) :
    (lowerBound f k).1 ≤ len ∧
    (∀ i : Fin len, i.val < (lowerBound f k).1 → f i < k) ∧
    (∀ i : Fin len, (lowerBound f k).1 ≤ i.val → k ≤ f i) ∧
    (lowerBound f k).2 ≤ Nat.log 2 len + 1 := by
  obtain ⟨_, h2, h3, h4, h5⟩ := lowerBoundAux_spec hf k len 0 len (Nat.zero_le len) le_rfl
    (Nat.sub_zero len) (fun i hi => by omega) (fun i hi => by omega)
  exact ⟨h2, h3, h4, h5⟩

/-- Exact count of entries `≥ k` in a monotone array `f`, computed via `lowerBound`. -/
theorem card_ge_eq_sub_lowerBound {len : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin len → α} (hf : Monotone f) (k : α) :
    (univ.filter fun i : Fin len => k ≤ f i).card = len - (lowerBound f k).1 := by
  obtain ⟨_, hlt, hge, _⟩ := lowerBound_spec hf k
  have hfilt : (univ.filter fun i : Fin len => k ≤ f i) =
      univ.filter fun i : Fin len => (lowerBound f k).1 ≤ i.val := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hk => not_lt.mp fun h => (hlt i h).not_ge hk, hge i⟩
  rw [hfilt]
  have hbij : (univ.filter fun i : Fin len => (lowerBound f k).1 ≤ i.val).card =
      (Finset.Ico (lowerBound f k).1 len).card := by
    refine Finset.card_bij (fun i _ => i.val)
      (fun i hi => mem_Ico.mpr ⟨(mem_filter.mp hi).2, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun x hx => ⟨⟨x, (mem_Ico.mp hx).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hx).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

/-- Binary search lookup in a strictly key-sorted array `keys : Fin len → ℕ` with associated
values `vals : Fin len → ℝ`, returning `(val_or_0, steps)`. -/
def binarySearchLookup {len : ℕ} (keys : Fin len → ℕ) (vals : Fin len → ℝ) (target : ℕ) :
    ℝ × ℕ :=
  let res := lowerBound keys target
  if h : res.1 < len then
    if keys ⟨res.1, h⟩ = target then (vals ⟨res.1, h⟩, res.2 + 1)
    else (0, res.2 + 1)
  else (0, res.2 + 1)

/-- Correctness and step bound of `binarySearchLookup` on a strictly key-sorted array. -/
theorem binarySearchLookup_spec {len : ℕ} {keys : Fin len → ℕ} (hkeys : StrictMono keys)
    (vals : Fin len → ℝ) (target : ℕ) :
    ((∀ i : Fin len, keys i = target → (binarySearchLookup keys vals target).1 = vals i) ∧
     ((∀ i : Fin len, keys i ≠ target) → (binarySearchLookup keys vals target).1 = 0)) ∧
    (binarySearchLookup keys vals target).2 ≤ Nat.log 2 len + 2 := by
  obtain ⟨_, hlt, hge, hsteps⟩ := lowerBound_spec hkeys.monotone target
  unfold binarySearchLookup
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have hge_i : (lowerBound keys target).1 ≤ i.val :=
      not_lt.mp fun h => (hlt i h).ne hi
    have hlt_len : (lowerBound keys target).1 < len := lt_of_le_of_lt hge_i i.isLt
    have hle_t : keys ⟨(lowerBound keys target).1, hlt_len⟩ ≤ target :=
      (hkeys.monotone (Fin.le_iff_val_le_val.mpr hge_i)).trans_eq hi
    have hge_t : target ≤ keys ⟨(lowerBound keys target).1, hlt_len⟩ := hge _ le_rfl
    have heq_t : keys ⟨(lowerBound keys target).1, hlt_len⟩ = target := le_antisymm hle_t hge_t
    have heq_i : (⟨(lowerBound keys target).1, hlt_len⟩ : Fin len) = i :=
      hkeys.injective (heq_t.trans hi.symm)
    simp only [hlt_len, ↓reduceDIte, heq_i, hi, ↓reduceIte]
  · intro hnone
    split_ifs with hlt_len heq
    · exact absurd heq (hnone _)
    · rfl
    · rfl
  · split_ifs <;> omega

namespace CLAVInstance

variable {n m : ℕ} (inst : CLAVInstance n m)

/-- The set `L_λ = {r_j ∈ R | |R_j| > λ}` of large regions (`main.tex:415`). -/
noncomputable def largeRegions (lam : ℝ) : Finset (Fin m) := by
  classical
  exact univ.filter fun j => lam < (inst.regionUsers j).card

/-- The set `S_λ = {r_j ∈ R | |R_j| ≤ λ}` of small regions (`main.tex:415`). -/
noncomputable def smallRegions (lam : ℝ) : Finset (Fin m) := by
  classical
  exact univ.filter fun j => ((inst.regionUsers j).card : ℝ) ≤ lam

/-- Membership in `largeRegions lam` characterizes regions with strictly more than `lam` users. -/
theorem mem_largeRegions_iff (lam : ℝ) (j : Fin m) :
    j ∈ inst.largeRegions lam ↔ lam < (inst.regionUsers j).card := by
  classical
  simp [largeRegions]

/-- Membership in `smallRegions lam` characterizes regions with at most `lam` users. -/
theorem mem_smallRegions_iff (lam : ℝ) (j : Fin m) :
    j ∈ inst.smallRegions lam ↔ ((inst.regionUsers j).card : ℝ) ≤ lam := by
  classical
  simp [smallRegions]

/-- Large and small regions are disjoint. -/
theorem disjoint_largeRegions_smallRegions (lam : ℝ) :
    Disjoint (inst.largeRegions lam) (inst.smallRegions lam) := by
  refine Finset.disjoint_left.mpr fun j hL hS => ?_
  rw [mem_largeRegions_iff] at hL
  rw [mem_smallRegions_iff] at hS
  linarith

/-- Large and small regions partition all `m` regions. -/
theorem largeRegions_union_smallRegions (lam : ℝ) :
    inst.largeRegions lam ∪ inst.smallRegions lam = univ := by
  ext j
  simp only [mem_union, mem_largeRegions_iff, mem_smallRegions_iff, mem_univ, iff_true]
  exact lt_or_ge lam _

/-- There are at most `min(m, N / λ)` large regions (`main.tex:415`). -/
theorem card_largeRegions_le {lam : ℝ} (hlam : 0 < lam) :
    ((inst.largeRegions lam).card : ℝ) ≤ min (m : ℝ) ((inst.tripleCount : ℝ) / lam) := by
  refine le_min ?_ ?_
  · exact_mod_cast (card_le_univ (inst.largeRegions lam)).trans_eq (Fintype.card_fin m)
  · rw [le_div_iff₀ hlam, inst.tripleCount_eq_sum_regionUsers, Nat.cast_sum]
    calc
      ((inst.largeRegions lam).card : ℝ) * lam
        = ∑ _j ∈ inst.largeRegions lam, lam := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ inst.largeRegions lam, ((inst.regionUsers j).card : ℝ) :=
          sum_le_sum fun j hj => le_of_lt ((inst.mem_largeRegions_iff lam j).mp hj)
      _ ≤ ∑ j : Fin m, ((inst.regionUsers j).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _

end CLAVInstance

/-- Key combinatorial bound for Theorem 2.2: the number of nonempty subsets of size `≤ r` of a
set of size `a` is at most `2 · a ^ r` (for every `a : ℕ` and `r ≥ 1`). -/
theorem card_nonempty_subsets_le_card_le {α : Type*} (s : Finset α)
    {r : ℕ} (_hr : 1 ≤ r) :
    (s.powerset.filter fun Q => Q.Nonempty ∧ Q.card ≤ r).card ≤
      2 * s.card ^ r := by
  classical
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · have hs : s = ∅ := card_eq_zero.mp h0
    subst hs
    have hempty : ((∅ : Finset α).powerset.filter fun Q => Q.Nonempty ∧ Q.card ≤ r) = ∅ := by
      ext Q
      simp only [mem_filter, mem_powerset, subset_empty, notMem_empty, iff_false, not_and]
      rintro rfl hne _
      exact Finset.not_nonempty_empty hne
    rw [hempty, card_empty]
    exact Nat.zero_le _
  · have hpart : (s.powerset.filter fun Q => Q.Nonempty ∧ Q.card ≤ r) =
        (Finset.Icc 1 r).biUnion fun j => s.powersetCard j := by
      ext Q
      simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
      constructor
      · rintro ⟨hsub, hne, hle⟩
        exact ⟨Q.card, ⟨hne.card_pos, hle⟩, hsub, rfl⟩
      · rintro ⟨j, ⟨hj1, hjr⟩, hsub, hcard⟩
        exact ⟨hsub, Finset.card_pos.mp (by omega), by omega⟩
    rw [hpart]
    calc
      ((Finset.Icc 1 r).biUnion fun j => s.powersetCard j).card
        ≤ ∑ j ∈ Finset.Icc 1 r, (s.powersetCard j).card := card_biUnion_le
      _ = ∑ j ∈ Finset.Icc 1 r, s.card.choose j :=
          sum_congr rfl fun j _ => card_powersetCard j s
      _ ≤ 2 * s.card ^ r := by
          have h1le : 1 ≤ s.card := hpos
          rcases eq_or_lt_of_le h1le with h1 | h2
          · rw [← h1, one_pow, mul_one]
            calc ∑ j ∈ Finset.Icc 1 r, (1 : ℕ).choose j
                ≤ ∑ j ∈ Finset.range (r + 1), (1 : ℕ).choose j := by
                  refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => Nat.zero_le _
                  exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
              _ ≤ 2 := by
                  calc ∑ j ∈ Finset.range (r + 1), (1 : ℕ).choose j
                      ≤ ∑ j ∈ Finset.range (max (r + 1) 2), (1 : ℕ).choose j :=
                        sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
                          fun _ _ _ => Nat.zero_le _
                    _ = ∑ j ∈ Finset.range 2, (1 : ℕ).choose j := by
                        symm
                        refine sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
                        rw [mem_range, not_lt] at hj
                        exact Nat.choose_eq_zero_of_lt (by omega)
                    _ = 2 := by decide
          · have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), s.card ^ j ≤ 2 * s.card ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                rw [sum_range_succ, pow_succ]
                have hle2 : 2 ≤ s.card := h2
                nlinarith [Nat.one_le_pow k s.card hpos]
            calc ∑ j ∈ Finset.Icc 1 r, s.card.choose j
                ≤ ∑ j ∈ Finset.Icc 1 r, s.card ^ j :=
                  sum_le_sum fun j _ => by
                    rw [Nat.choose_eq_descFactorial_div_factorial]
                    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow s.card j)
              _ ≤ ∑ j ∈ Finset.range (r + 1), s.card ^ j :=
                  sum_le_sum_of_subset_of_nonneg
                    (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2))
                    fun _ _ _ => Nat.zero_le _
              _ ≤ 2 * s.card ^ r := hgeom r

/-- Precomputed `(T_Q, U_Q)` arrays for a single large-region subset `Q ⊆ L_λ` (`main.tex:417`):
`len = |queryUsers Q|`, `timeKeys` is sorted by non-decreasing aggregate time `τ_{i, Q}`, and
`userKeys`/`userVals` are sorted by strictly increasing user index `i`. -/
structure LargeSubsetTable {n m : ℕ} (inst : CLAVInstance n m) (Q : Finset (Fin m)) : Type where
  /-- Number of distinct users visiting `Q` (`≤ n`). -/
  len : ℕ
  /-- Length equals `|queryUsers Q|`. -/
  len_eq : len = (inst.queryUsers Q).card
  /-- Entries `τ_{i, Q}` sorted in non-decreasing order (array `T_Q`). -/
  timeKeys : Fin len → ℝ
  /-- `timeKeys` is monotone non-decreasing. -/
  timeKeys_mono : Monotone timeKeys
  /-- `timeKeys` contains the exact multiset of aggregate times of users in `queryUsers Q`. -/
  timeKeys_count_ge : ∀ k : ℝ,
    (univ.filter fun t : Fin len => k ≤ timeKeys t).card =
      ((inst.queryUsers Q).filter fun i => k ≤ inst.aggTime i Q).card
  /-- User indices sorted in strictly increasing order (keys of array `U_Q`). -/
  userKeys : Fin len → ℕ
  /-- Aggregate times `τ_{i, Q}` aligned with `userKeys` (values of array `U_Q`). -/
  userVals : Fin len → ℝ
  /-- `userKeys` is strictly increasing. -/
  userKeys_strictMono : StrictMono userKeys
  /-- Every user `i ∈ queryUsers Q` appears in `U_Q` with value `τ_{i, Q}`. -/
  userLookup_mem : ∀ i ∈ inst.queryUsers Q,
    ∃ t : Fin len, userKeys t = i.val ∧ userVals t = inst.aggTime i Q
  /-- Every entry in `U_Q` corresponds to a user in `queryUsers Q`. -/
  userLookup_range : ∀ t : Fin len,
    ∃ i ∈ inst.queryUsers Q, userKeys t = i.val ∧ userVals t = inst.aggTime i Q

/-- Construct the precomputed `(T_Q, U_Q)` arrays for any subset `Q`. -/
noncomputable def buildLargeSubsetTable {n m : ℕ} (inst : CLAVInstance n m) (Q : Finset (Fin m)) :
    LargeSubsetTable inst Q := by
  classical
  let users : Finset (Fin n) := inst.queryUsers Q
  -- Embed users into `ℝ ×ₗ Fin n` so `Prod.Lex` provides a canonical `LinearOrder` for `T_Q`
  let emb : Fin n ↪ ℝ ×ₗ Fin n :=
    ⟨fun i => toLex (inst.aggTime i Q, i), fun i₁ i₂ h => (Prod.mk.inj (toLex.injective h)).2⟩
  let lexUsers : Finset (ℝ ×ₗ Fin n) := users.map emb
  let tList : List (ℝ ×ₗ Fin n) := lexUsers.sort (· ≤ ·)
  let uList : List (Fin n) := users.sort (· ≤ ·)
  have htLen : tList.length = users.card := by
    rw [Finset.length_sort, Finset.card_map]
  have huLen : uList.length = users.card := Finset.length_sort _
  have htNodup : tList.Nodup := Finset.sort_nodup _ _
  have huNodup : uList.Nodup := Finset.sort_nodup _ _
  have htPairwise : tList.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have huPairwise : uList.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  refine {
    len := users.card
    len_eq := rfl
    timeKeys := fun t => (ofLex (tList.get ⟨t.val, htLen.symm ▸ t.isLt⟩)).1
    timeKeys_mono := fun t₁ t₂ hle => by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hpw := List.pairwise_iff_get.mp htPairwise
          ⟨t₁.val, htLen.symm ▸ t₁.isLt⟩ ⟨t₂.val, htLen.symm ▸ t₂.isLt⟩ hlt
        rcases Prod.Lex.le_iff.mp hpw with hlt' | ⟨heq', _⟩
        · exact hlt'.le
        · exact heq'.le
    timeKeys_count_ge := fun k => by
      refine Finset.card_bij
        (fun t _ => (ofLex (tList.get ⟨t.val, htLen.symm ▸ t.isLt⟩)).2)
        (fun t ht => by
          have hmem : tList.get ⟨t.val, htLen.symm ▸ t.isLt⟩ ∈ lexUsers :=
            (Finset.mem_sort _).mp (List.get_mem _ _)
          obtain ⟨i, hi, heq⟩ := mem_map.mp hmem
          have hfst : (ofLex (tList.get ⟨t.val, htLen.symm ▸ t.isLt⟩)).1 = inst.aggTime i Q := by
            rw [← heq]; rfl
          have hsnd : (ofLex (tList.get ⟨t.val, htLen.symm ▸ t.isLt⟩)).2 = i := by
            rw [← heq]; rfl
          rw [mem_filter] at ht ⊢
          rw [hsnd]
          exact ⟨hi, hfst ▸ ht.2⟩)
        (fun t₁ _ t₂ _ heq => by
          have h1 : tList.get ⟨t₁.val, htLen.symm ▸ t₁.isLt⟩ ∈ lexUsers :=
            (Finset.mem_sort _).mp (List.get_mem _ _)
          have h2 : tList.get ⟨t₂.val, htLen.symm ▸ t₂.isLt⟩ ∈ lexUsers :=
            (Finset.mem_sort _).mp (List.get_mem _ _)
          obtain ⟨i₁, _, heq₁⟩ := mem_map.mp h1
          obtain ⟨i₂, _, heq₂⟩ := mem_map.mp h2
          have hi : i₁ = i₂ := by
            have hs1 : (ofLex (tList.get ⟨t₁.val, htLen.symm ▸ t₁.isLt⟩)).2 = i₁ := by
              rw [← heq₁]; rfl
            have hs2 : (ofLex (tList.get ⟨t₂.val, htLen.symm ▸ t₂.isLt⟩)).2 = i₂ := by
              rw [← heq₂]; rfl
            exact hs1.symm.trans (heq.trans hs2)
          have hget : tList.get ⟨t₁.val, htLen.symm ▸ t₁.isLt⟩ =
              tList.get ⟨t₂.val, htLen.symm ▸ t₂.isLt⟩ := by
            rw [← heq₁, ← heq₂, hi]
          have hidx : (⟨t₁.val, htLen.symm ▸ t₁.isLt⟩ : Fin tList.length) =
              ⟨t₂.val, htLen.symm ▸ t₂.isLt⟩ := (List.Nodup.get_inj_iff htNodup).mp hget
          exact Fin.ext (Fin.mk.inj hidx))
        (fun i hi => by
          rw [mem_filter] at hi
          have hmem : emb i ∈ tList := (Finset.mem_sort _).mpr (mem_map_of_mem emb hi.1)
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
          have hidx_lt : idx.val < users.card := htLen ▸ idx.isLt
          have hget_eq : tList.get ⟨idx.val, by omega⟩ = emb i := by
            have : (⟨idx.val, by omega⟩ : Fin tList.length) = idx := Fin.ext rfl
            rw [this, hidx]
          refine ⟨⟨idx.val, hidx_lt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · dsimp only
            rw [hget_eq]
            exact hi.2
          · rw [hget_eq]
            rfl)
    userKeys := fun t => (uList.get ⟨t.val, huLen.symm ▸ t.isLt⟩).val
    userVals := fun t => inst.aggTime (uList.get ⟨t.val, huLen.symm ▸ t.isLt⟩) Q
    userKeys_strictMono := fun t₁ t₂ hlt => by
      have hle : uList.get ⟨t₁.val, huLen.symm ▸ t₁.isLt⟩ ≤
          uList.get ⟨t₂.val, huLen.symm ▸ t₂.isLt⟩ :=
        List.pairwise_iff_get.mp huPairwise
          ⟨t₁.val, huLen.symm ▸ t₁.isLt⟩ ⟨t₂.val, huLen.symm ▸ t₂.isLt⟩ hlt
      have hne : uList.get ⟨t₁.val, huLen.symm ▸ t₁.isLt⟩ ≠
          uList.get ⟨t₂.val, huLen.symm ▸ t₂.isLt⟩ := fun h => by
        have hidx : (⟨t₁.val, huLen.symm ▸ t₁.isLt⟩ : Fin uList.length) =
            ⟨t₂.val, huLen.symm ▸ t₂.isLt⟩ := (List.Nodup.get_inj_iff huNodup).mp h
        exact (Nat.ne_of_lt hlt) (Fin.mk.inj hidx)
      exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
    userLookup_mem := fun i hi => by
      have hmem : i ∈ uList := (Finset.mem_sort _).mpr hi
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hmem
      exact ⟨⟨idx.val, huLen ▸ idx.isLt⟩, rfl, rfl⟩
    userLookup_range := fun t =>
      ⟨uList.get ⟨t.val, huLen.symm ▸ t.isLt⟩,
        (Finset.mem_sort _).mp (List.get_mem _ _), rfl, rfl⟩
  }

/-- The exact `(k, r)`-CLAV data structure `D_r` of Section 2.2 (`main.tex:417`): stores the
sorted triplet array `T`, the user lists `R_j` for all small regions `r_j ∈ S_λ`, and the
precomputed `(T_Q, U_Q)` tables for every subset `Q ⊆ L_λ` of size `≤ r`. -/
structure ExactCLAVDS {n m : ℕ} (inst : CLAVInstance n m) (r : ℕ) (lam : ℝ) : Type where
  /-- Sorted triplet count (`|T| = N`). -/
  sortedTLen : ℕ
  /-- `sortedTLen = N`. -/
  sortedTLen_eq : sortedTLen = inst.tripleCount
  /-- Small-region user lists `R_j` for every `j ∈ S_λ`. -/
  smallListLen : Fin m → ℕ
  /-- Each small region stores `|R_j|` entries; large regions store `0` here. -/
  smallListLen_eq : ∀ j : Fin m,
    smallListLen j = if j ∈ inst.smallRegions lam then (inst.regionUsers j).card else 0
  /-- Precomputed `(T_Q, U_Q)` tables for every subset `Q ⊆ L_λ` with `Q.card ≤ r`. -/
  largeTables : ∀ Q : Finset (Fin m), Q ⊆ inst.largeRegions lam → Q.card ≤ r →
    LargeSubsetTable inst Q

/-- Construct `ExactCLAVDS` for any CLAV instance `inst`, query size `r`, and threshold `λ`. -/
noncomputable def buildExactCLAVDS {n m : ℕ} (inst : CLAVInstance n m) (r : ℕ) (lam : ℝ) :
    ExactCLAVDS inst r lam where
  sortedTLen := inst.tripleCount
  sortedTLen_eq := rfl
  smallListLen := fun j =>
    if j ∈ inst.smallRegions lam then (inst.regionUsers j).card else 0
  smallListLen_eq := fun _ => rfl
  largeTables := fun Q _ _ => buildLargeSubsetTable inst Q

/-- Total word space occupied by `ExactCLAVDS`: `3` words per triplet in sorted `T`, `2` words per
entry in small region lists `R_j`, and `4` words per entry across the `T_Q` and `U_Q` arrays for
all nonempty `Q ⊆ L_λ` with `|Q| ≤ r` (`main.tex:462`). -/
noncomputable def ExactCLAVDS.wordSpace {n m : ℕ} {inst : CLAVInstance n m} {r : ℕ} {lam : ℝ}
    (D : ExactCLAVDS inst r lam) : ℕ := by
  classical
  exact 3 * D.sortedTLen + 2 * (∑ j : Fin m, D.smallListLen j) +
    ∑ Q ∈ ((inst.largeRegions lam).powerset.filter fun Q => Q.Nonempty ∧ Q.card ≤ r).attach,
      4 * (D.largeTables Q.1
        (mem_powerset.mp (mem_filter.mp Q.2).1)
        (mem_filter.mp Q.2).2.2).len

/-- Construction operation count for building `ExactCLAVDS`: sorting `T` (`O(N log N)`), storing
small region lists (`O(N)`), and for each nonempty `Q ⊆ L_λ` with `|Q| ≤ r` scanning `|Q|` regions
of `≤ n` users and sorting `T_Q` and `U_Q` (`O(r n log n)` per subset `Q`; `main.tex:462`). -/
noncomputable def ExactCLAVDS.buildSteps {n m : ℕ} {inst : CLAVInstance n m} {r : ℕ} {lam : ℝ}
    (D : ExactCLAVDS inst r lam) : ℕ := by
  classical
  exact D.sortedTLen * (Nat.log 2 (D.sortedTLen + 2) + 1) +
    (∑ j : Fin m, D.smallListLen j) +
    ∑ Q ∈ ((inst.largeRegions lam).powerset.filter fun Q => Q.Nonempty ∧ Q.card ≤ r).attach,
      (Q.1.card * n + 2 * (D.largeTables Q.1
        (mem_powerset.mp (mem_filter.mp Q.2).1)
        (mem_filter.mp Q.2).2.2).len * (Nat.log 2 (n + 2) + 1))

/-- **Algorithm 1 (`alg:tradeoff`, `main.tex:437-452`)**: exact query procedure returning
`(answer, stepCount)`. Splits `Q = Q_l ∪ Q_s`, binary-searches `T_{Q_l}` for `k`, aggregates
`R_{Q_s}` over small regions, and binary-searches `U_{Q_l}` for each user in `R_{Q_s}` to count
newly qualifying users without double counting. -/
noncomputable def ExactCLAVDS.query {n m : ℕ} {inst : CLAVInstance n m} {r : ℕ} {lam : ℝ}
    (D : ExactCLAVDS inst r lam) (Q : Finset (Fin m)) (hQ : Q.card ≤ r) (k : ℝ) : ℕ × ℕ := by
  classical
  let Ql : Finset (Fin m) := Q ∩ inst.largeRegions lam
  let Qs : Finset (Fin m) := Q ∩ inst.smallRegions lam
  have hQlSub : Ql ⊆ inst.largeRegions lam := inter_subset_right
  have hQlCard : Ql.card ≤ r := (card_le_card inter_subset_left).trans hQ
  let tbl := D.largeTables Ql hQlSub hQlCard
  let lbRes := lowerBound tbl.timeKeys k
  let nQl : ℕ := tbl.len - lbRes.1
  let smallUsersQ : Finset (Fin n) := inst.queryUsers Qs
  let smallTriplesCount : ℕ := inst.queryTripleCount Qs
  let collectSteps : ℕ := smallTriplesCount * (Nat.log 2 (smallTriplesCount + 2) + 1)
  let nQs : ℕ := (smallUsersQ.filter fun i =>
    let tauQl := (binarySearchLookup tbl.userKeys tbl.userVals i.val).1
    tauQl < k ∧ k ≤ inst.aggTime i Qs + tauQl).card
  let searchSteps : ℕ := ∑ i ∈ smallUsersQ, (binarySearchLookup tbl.userKeys tbl.userVals i.val).2
  exact (nQl + nQs, lbRes.2 + collectSteps + searchSteps)

/-- **Correctness of Algorithm 1 (`alg:tradeoff`)**: for every query `Q` with `|Q| ≤ r` and
threshold `k > 0`, `ExactCLAVDS.query` returns the exact CLAV count `n_{Q, k}`. -/
theorem ExactCLAVDS.query_fst_eq_clavCount {n m : ℕ} {inst : CLAVInstance n m} {r : ℕ} {lam : ℝ}
    (D : ExactCLAVDS inst r lam) (Q : Finset (Fin m)) (hQ : Q.card ≤ r) {k : ℝ} (hk : 0 < k) :
    (D.query Q hQ k).1 = inst.clavCount Q k := by
  classical
  unfold ExactCLAVDS.query
  dsimp only
  set Ql : Finset (Fin m) := Q ∩ inst.largeRegions lam
  set Qs : Finset (Fin m) := Q ∩ inst.smallRegions lam
  have hdisj : Disjoint Ql Qs :=
    Disjoint.mono inter_subset_right inter_subset_right
      (inst.disjoint_largeRegions_smallRegions lam)
  have hunion : Ql ∪ Qs = Q := by
    rw [← inter_union_distrib_left, inst.largeRegions_union_smallRegions, inter_univ]
  set tbl := D.largeTables Ql inter_subset_right ((card_le_card inter_subset_left).trans hQ)
  have hnQl : tbl.len - (lowerBound tbl.timeKeys k).1 = (inst.qualifyingUsers Ql k).card := by
    rw [← card_ge_eq_sub_lowerBound tbl.timeKeys_mono k, tbl.timeKeys_count_ge k]
    congr 1
    ext i
    simp only [mem_filter, CLAVInstance.mem_qualifyingUsers_iff]
    constructor
    · exact fun h => h.2
    · intro hi
      exact ⟨inst.qualifyingUsers_subset_queryUsers Ql hk
        ((inst.mem_qualifyingUsers_iff Ql k i).mpr hi), hi⟩
  have hlookup : ∀ i : Fin n,
      (binarySearchLookup tbl.userKeys tbl.userVals i.val).1 = inst.aggTime i Ql := by
    intro i
    obtain ⟨⟨hfound, hmiss⟩, _⟩ :=
      binarySearchLookup_spec tbl.userKeys_strictMono tbl.userVals i.val
    by_cases hi : i ∈ inst.queryUsers Ql
    · obtain ⟨t, htKey, htVal⟩ := tbl.userLookup_mem i hi
      rw [hfound t htKey, htVal]
    · have hzero : inst.aggTime i Ql = 0 := by
        rw [CLAVInstance.aggTime_eq_sum]
        exact sum_eq_zero fun j hj => by
          have hnot : ¬ 0 < inst.time i j := fun hpos =>
            hi ((inst.mem_queryUsers_iff Ql i).mpr ⟨j, hj, hpos⟩)
          exact le_antisymm (not_lt.mp hnot) (inst.time_nonneg i j)
      rw [hzero]
      refine hmiss fun t ht => ?_
      obtain ⟨i', hi', hkey, _⟩ := tbl.userLookup_range t
      have : i' = i := Fin.ext (hkey.symm.trans ht)
      exact hi (this ▸ hi')
  have hsplit : inst.qualifyingUsers Q k =
      inst.qualifyingUsers Ql k ∪
        ((inst.queryUsers Qs).filter fun i =>
          (binarySearchLookup tbl.userKeys tbl.userVals i.val).1 < k ∧
            k ≤ inst.aggTime i Qs +
              (binarySearchLookup tbl.userKeys tbl.userVals i.val).1) := by
    ext i
    simp only [mem_union, mem_filter, CLAVInstance.mem_qualifyingUsers_iff, hlookup]
    have hadd : inst.aggTime i Q = inst.aggTime i Ql + inst.aggTime i Qs := by
      rw [← hunion, inst.aggTime_union_of_disjoint i hdisj]
    constructor
    · intro hi
      by_cases hl : k ≤ inst.aggTime i Ql
      · exact Or.inl hl
      · refine Or.inr ⟨?_, not_le.mp hl, by linarith⟩
        rw [CLAVInstance.mem_queryUsers_iff]
        by_contra hnone
        push Not at hnone
        have hzero : inst.aggTime i Qs = 0 := by
          rw [CLAVInstance.aggTime_eq_sum]
          exact sum_eq_zero fun j hj => le_antisymm (hnone j hj) (inst.time_nonneg i j)
        linarith
    · rintro (hl | ⟨_, _, hsum⟩)
      · have hnn : 0 ≤ inst.aggTime i Qs := inst.aggTime_nonneg i Qs
        linarith
      · linarith
  have hdisjAB : Disjoint (inst.qualifyingUsers Ql k)
      ((inst.queryUsers Qs).filter fun i =>
        (binarySearchLookup tbl.userKeys tbl.userVals i.val).1 < k ∧
          k ≤ inst.aggTime i Qs + (binarySearchLookup tbl.userKeys tbl.userVals i.val).1) := by
    refine Finset.disjoint_left.mpr fun i hA hB => ?_
    rw [CLAVInstance.mem_qualifyingUsers_iff] at hA
    rw [mem_filter, hlookup] at hB
    linarith
  rw [hnQl, inst.clavCount_eq_card_qualifyingUsers, hsplit, card_union_of_disjoint hdisjAB]

/-- **Theorem 2.2 (`thm:exactalg`, `main.tex:458-463`)**: exact space, construction-time, and
query-time bounds for the `(k, r)`-CLAV data structure `ExactCLAVDS` (`r ≥ 1`, `λ > 0`):
1. **Space**: `wordSpace ≤ 8 · (min{m, N / λ})^r · n + 5 · N` memory words
   (`O((min{m, N / λ})^r · n + N)`).
2. **Construction time**:
   `buildSteps ≤ 2 · (min{m, N / λ})^r · r · n · (2 · log₂(n + 2) + 3) + N · (log₂(N + 2) + 2)`
   (`Õ((min{m, N / λ})^r · r · n)` plus `Õ(N)` sorting `T`).
3. **Query time** (for any `Q` with `|Q| ≤ r`):
   `querySteps ≤ min{r · λ, N} · (log₂(N + 2) + log₂(n + 2) + 3) + (log₂(n + 2) + 1)`
   (`Õ(min{r λ, N})`). -/
theorem thm_exactalg {n m : ℕ} (inst : CLAVInstance n m) {r : ℕ} (hr : 1 ≤ r)
    {lam : ℝ} (hlam : 0 < lam) :
    let D := buildExactCLAVDS inst r lam
    let Lbound : ℝ := min (m : ℝ) ((inst.tripleCount : ℝ) / lam)
    (D.wordSpace : ℝ) ≤ 8 * Lbound ^ r * n + 5 * inst.tripleCount ∧
    (D.buildSteps : ℝ) ≤
      2 * Lbound ^ r * r * n * (2 * (Nat.log 2 (n + 2) : ℝ) + 3) +
        inst.tripleCount * ((Nat.log 2 (inst.tripleCount + 2) : ℝ) + 2) ∧
    ∀ (Q : Finset (Fin m)) (hQ : Q.card ≤ r) (k : ℝ), 0 < k →
      (D.query Q hQ k).1 = inst.clavCount Q k ∧
      ((D.query Q hQ k).2 : ℝ) ≤
        min ((r : ℝ) * lam) (inst.tripleCount : ℝ) *
          ((Nat.log 2 (inst.tripleCount + 2) : ℝ) + (Nat.log 2 (n + 2) : ℝ) + 3) +
          ((Nat.log 2 (n + 2) : ℝ) + 1) := by
  classical
  dsimp only
  set D := buildExactCLAVDS inst r lam
  set Lbound : ℝ := min (m : ℝ) ((inst.tripleCount : ℝ) / lam)
  have hLbound_nn : 0 ≤ Lbound := le_min (Nat.cast_nonneg m) (by positivity)
  have hLcard : ((inst.largeRegions lam).card : ℝ) ≤ Lbound := inst.card_largeRegions_le hlam
  have hsmall_sum : ∑ j : Fin m, D.smallListLen j ≤ inst.tripleCount := by
    rw [inst.tripleCount_eq_sum_regionUsers]
    refine sum_le_sum fun j _ => ?_
    rw [D.smallListLen_eq j]
    split_ifs <;> simp
  set S_sub := (inst.largeRegions lam).powerset.filter fun Q => Q.Nonempty ∧ Q.card ≤ r
  have hSubCard : (S_sub.card : ℝ) ≤ 2 * Lbound ^ r := by
    have hnat := card_nonempty_subsets_le_card_le (inst.largeRegions lam) hr
    calc (S_sub.card : ℝ)
        ≤ (2 * (inst.largeRegions lam).card ^ r : ℕ) := by exact_mod_cast hnat
      _ = 2 * ((inst.largeRegions lam).card : ℝ) ^ r := by push_cast; rfl
      _ ≤ 2 * Lbound ^ r := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Space bound
    have htbl_sum : ∑ Q ∈ S_sub.attach,
        4 * (D.largeTables Q.1
          (mem_powerset.mp (mem_filter.mp Q.2).1)
          (mem_filter.mp Q.2).2.2).len ≤ S_sub.card * (4 * n) := by
      calc ∑ Q ∈ S_sub.attach,
            4 * (D.largeTables Q.1
              (mem_powerset.mp (mem_filter.mp Q.2).1)
              (mem_filter.mp Q.2).2.2).len
          ≤ ∑ _Q ∈ S_sub.attach, 4 * n := by
            refine sum_le_sum fun Q _ => Nat.mul_le_mul_left 4 ?_
            rw [(D.largeTables _ _ _).len_eq, ← inst.queryDistinctUsers_eq_card_queryUsers]
            exact inst.queryDistinctUsers_le_users Q.1
        _ = S_sub.card * (4 * n) := by rw [sum_const, card_attach, smul_eq_mul]
    have hws : D.wordSpace ≤ 5 * inst.tripleCount + S_sub.card * (4 * n) := by
      unfold ExactCLAVDS.wordSpace
      change 3 * D.sortedTLen + 2 * (∑ j : Fin m, D.smallListLen j) +
        ∑ Q ∈ S_sub.attach, 4 * (D.largeTables Q.1
          (mem_powerset.mp (mem_filter.mp Q.2).1)
          (mem_filter.mp Q.2).2.2).len ≤ 5 * inst.tripleCount + S_sub.card * (4 * n)
      have hT : D.sortedTLen = inst.tripleCount := D.sortedTLen_eq
      omega
    have hwsR : (D.wordSpace : ℝ) ≤ 5 * inst.tripleCount + S_sub.card * (4 * n) := by
      exact_mod_cast hws
    nlinarith [mul_le_mul_of_nonneg_right hSubCard (by positivity : (0 : ℝ) ≤ 4 * n)]
  · -- Part 2: Construction time bound
    have htbl_build : ∑ Q ∈ S_sub.attach,
        (Q.1.card * n + 2 * (D.largeTables Q.1
          (mem_powerset.mp (mem_filter.mp Q.2).1)
          (mem_filter.mp Q.2).2.2).len * (Nat.log 2 (n + 2) + 1)) ≤
        S_sub.card * (r * n * (2 * Nat.log 2 (n + 2) + 3)) := by
      calc ∑ Q ∈ S_sub.attach,
            (Q.1.card * n + 2 * (D.largeTables Q.1
              (mem_powerset.mp (mem_filter.mp Q.2).1)
              (mem_filter.mp Q.2).2.2).len * (Nat.log 2 (n + 2) + 1))
          ≤ ∑ _Q ∈ S_sub.attach, (r * n * (2 * Nat.log 2 (n + 2) + 3)) := by
            refine sum_le_sum fun Q _ => ?_
            have hQr : Q.1.card ≤ r := (mem_filter.mp Q.2).2.2
            have hQsub : Q.1 ⊆ inst.largeRegions lam := mem_powerset.mp (mem_filter.mp Q.2).1
            have hlen : (D.largeTables Q.1 hQsub hQr).len ≤ n := by
              rw [(D.largeTables Q.1 hQsub hQr).len_eq,
                ← inst.queryDistinctUsers_eq_card_queryUsers]
              exact inst.queryDistinctUsers_le_users Q.1
            have h1 : Q.1.card * n ≤ r * n := Nat.mul_le_mul_right n hQr
            have hlen' : (D.largeTables Q.1 hQsub hQr).len ≤ r * n :=
              hlen.trans (Nat.le_mul_of_pos_left n hr)
            have h2 : 2 * (D.largeTables Q.1 hQsub hQr).len * (Nat.log 2 (n + 2) + 1) ≤
                2 * (r * n) * (Nat.log 2 (n + 2) + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlen')
            have hexp : r * n + 2 * (r * n) * (Nat.log 2 (n + 2) + 1) =
                r * n * (2 * Nat.log 2 (n + 2) + 3) := by ring
            omega
        _ = S_sub.card * (r * n * (2 * Nat.log 2 (n + 2) + 3)) := by
            rw [sum_const, card_attach, smul_eq_mul]
    have hbs : D.buildSteps ≤
        inst.tripleCount * (Nat.log 2 (inst.tripleCount + 2) + 2) +
          S_sub.card * (r * n * (2 * Nat.log 2 (n + 2) + 3)) := by
      unfold ExactCLAVDS.buildSteps
      change D.sortedTLen * (Nat.log 2 (D.sortedTLen + 2) + 1) +
        (∑ j : Fin m, D.smallListLen j) +
        ∑ Q ∈ S_sub.attach, (Q.1.card * n + 2 * (D.largeTables Q.1
          (mem_powerset.mp (mem_filter.mp Q.2).1)
          (mem_filter.mp Q.2).2.2).len * (Nat.log 2 (n + 2) + 1)) ≤ _
      rw [D.sortedTLen_eq]
      have hmul : inst.tripleCount * (Nat.log 2 (inst.tripleCount + 2) + 1) + inst.tripleCount =
          inst.tripleCount * (Nat.log 2 (inst.tripleCount + 2) + 2) := by ring
      omega
    have hbsR : (D.buildSteps : ℝ) ≤
        inst.tripleCount * ((Nat.log 2 (inst.tripleCount + 2) : ℝ) + 2) +
          S_sub.card * ((r : ℝ) * n * (2 * (Nat.log 2 (n + 2) : ℝ) + 3)) := by
      exact_mod_cast hbs
    have hnonneg : (0 : ℝ) ≤ (r : ℝ) * n * (2 * (Nat.log 2 (n + 2) : ℝ) + 3) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hSubCard hnonneg]
  · -- Part 3: Query correctness and step bound
    intro Q hQ k hk
    refine ⟨D.query_fst_eq_clavCount Q hQ hk, ?_⟩
    unfold ExactCLAVDS.query
    dsimp only
    set Ql := Q ∩ inst.largeRegions lam
    set Qs := Q ∩ inst.smallRegions lam
    set tbl := D.largeTables Ql inter_subset_right ((card_le_card inter_subset_left).trans hQ)
    have htbl_len : tbl.len ≤ n := by
      rw [tbl.len_eq, ← inst.queryDistinctUsers_eq_card_queryUsers]
      exact inst.queryDistinctUsers_le_users Ql
    have hlb : (lowerBound tbl.timeKeys k).2 ≤ Nat.log 2 (n + 2) + 1 := by
      have h1 := (lowerBound_spec tbl.timeKeys_mono k).2.2.2
      have h2 : Nat.log 2 tbl.len ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
      omega
    have hMs_le_N : inst.queryTripleCount Qs ≤ inst.tripleCount :=
      inst.queryTripleCount_le_tripleCount Qs
    have hMs_le_rlam : (inst.queryTripleCount Qs : ℝ) ≤ (r : ℝ) * lam := by
      rw [inst.queryTripleCount_eq_sum_regionUsers Qs, Nat.cast_sum]
      calc ∑ j ∈ Qs, ((inst.regionUsers j).card : ℝ)
          ≤ ∑ _j ∈ Qs, lam := sum_le_sum fun j hj =>
            (inst.mem_smallRegions_iff lam j).mp (mem_inter.mp hj).2
        _ = (Qs.card : ℝ) * lam := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) * lam := by
            gcongr
            exact_mod_cast (card_le_card inter_subset_left).trans hQ
    have hMs_min : (inst.queryTripleCount Qs : ℝ) ≤ min ((r : ℝ) * lam) (inst.tripleCount : ℝ) :=
      le_min hMs_le_rlam (by exact_mod_cast hMs_le_N)
    have husers_le_Ms : (inst.queryUsers Qs).card ≤ inst.queryTripleCount Qs := by
      rw [inst.queryTripleCount_eq_sum_userRegionCount Qs]
      calc (inst.queryUsers Qs).card
          = ∑ _i ∈ inst.queryUsers Qs, 1 := by simp
        _ ≤ ∑ i ∈ inst.queryUsers Qs, inst.userRegionCount Qs i :=
            sum_le_sum fun i hi => inst.userRegionCount_pos_of_mem_queryUsers hi
    have hsearch : ∑ i ∈ inst.queryUsers Qs,
        (binarySearchLookup tbl.userKeys tbl.userVals i.val).2 ≤
        inst.queryTripleCount Qs * (Nat.log 2 (n + 2) + 2) := by
      calc ∑ i ∈ inst.queryUsers Qs,
            (binarySearchLookup tbl.userKeys tbl.userVals i.val).2
          ≤ ∑ _i ∈ inst.queryUsers Qs, (Nat.log 2 (n + 2) + 2) :=
            sum_le_sum fun i _ => by
              have h1 := (binarySearchLookup_spec tbl.userKeys_strictMono tbl.userVals i.val).2
              have h2 : Nat.log 2 tbl.len ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
              omega
        _ = (inst.queryUsers Qs).card * (Nat.log 2 (n + 2) + 2) := by rw [sum_const, smul_eq_mul]
        _ ≤ inst.queryTripleCount Qs * (Nat.log 2 (n + 2) + 2) :=
            Nat.mul_le_mul_right _ husers_le_Ms
    have hcollect : inst.queryTripleCount Qs * (Nat.log 2 (inst.queryTripleCount Qs + 2) + 1) ≤
        inst.queryTripleCount Qs * (Nat.log 2 (inst.tripleCount + 2) + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    have htot : (lowerBound tbl.timeKeys k).2 +
        inst.queryTripleCount Qs * (Nat.log 2 (inst.queryTripleCount Qs + 2) + 1) +
        ∑ i ∈ inst.queryUsers Qs, (binarySearchLookup tbl.userKeys tbl.userVals i.val).2 ≤
        inst.queryTripleCount Qs *
          (Nat.log 2 (inst.tripleCount + 2) + Nat.log 2 (n + 2) + 3) +
          (Nat.log 2 (n + 2) + 1) := by
      have : inst.queryTripleCount Qs * (Nat.log 2 (inst.tripleCount + 2) + 1) +
          inst.queryTripleCount Qs * (Nat.log 2 (n + 2) + 2) =
          inst.queryTripleCount Qs *
            (Nat.log 2 (inst.tripleCount + 2) + Nat.log 2 (n + 2) + 3) := by ring
      omega
    have htotR : (((lowerBound tbl.timeKeys k).2 +
        inst.queryTripleCount Qs * (Nat.log 2 (inst.queryTripleCount Qs + 2) + 1) +
        ∑ i ∈ inst.queryUsers Qs, (binarySearchLookup tbl.userKeys tbl.userVals i.val).2 : ℕ) : ℝ) ≤
        (inst.queryTripleCount Qs : ℝ) *
          ((Nat.log 2 (inst.tripleCount + 2) : ℝ) + (Nat.log 2 (n + 2) : ℝ) + 3) +
          ((Nat.log 2 (n + 2) : ℝ) + 1) := by
      exact_mod_cast htot
    have hfactor_nn :
        (0 : ℝ) ≤ (Nat.log 2 (inst.tripleCount + 2) : ℝ) + (Nat.log 2 (n + 2) : ℝ) + 3 := by
      positivity
    exact htotR.trans (by gcongr)

end Papers.arxiv_2601_09489
