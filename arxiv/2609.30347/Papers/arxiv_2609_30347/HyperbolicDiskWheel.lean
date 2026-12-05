module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30347.ComponentBounds
public import Papers.arxiv_2609_30347.HyperbolicDiskDegree
public import Papers.arxiv_2609_30347.DeterministicWheel
public import Papers.arxiv_2609_30347.AsymptoticGrowthBounds
public import Papers.arxiv_2609_30347.Q7ArrangementBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior-Contraction Wheel Identity and MST Per-Vertex Bounds on Hyperbolic Disks

Connects bond percolation on the concrete $\{3, q\}$ hyperbolic disk `hyperbolicDisk q N hq hN`
after contracting its interior rings $0, \dots, N - 2$ to the exact deterministic wheel model
`detWheelExpectedComponents`, the wheel integral `muWheel`, and `expectedMSTPerVertex`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact contracted-disk to deterministic-wheel identity**:
   `hyperbolicDisk_contractInterior_expected_eq_detWheel` identifies the expected new-component
   count after contracting `diskInteriorVerts q N` with
   `detWheelExpectedComponents p (ringWord q N)`.
2. **Quantitative `muWheel` comparison bounds**:
   `hyperbolicDisk_contractInterior_muWheel_bound` proves the uniform
   $O(1 / (q - 5)^2 + 1 / \lambda^3)$ error bound for all $q \ge 7, N \ge 2$, and
   `hyperbolicDisk_contractInterior_q7_muWheel_lt` proves the $< 10^{-3}$ arrangement error bound
   at $q = 7, N \ge 6$.
3. **MST-per-vertex sandwich and `muWheel` lower bounds**:
   `hyperbolicDisk_expectedMSTPerVertex_bounds`, `hyperbolicDisk_expectedMSTPerVertex_ge_muWheel`,
   and `hyperbolicDisk_expectedMSTPerVertex_q7_gt` sandwich `expectedMSTPerVertex q N` between the
   contracted-wheel integral and its interior-contraction upper bound.

## Source correspondence

* `curvature-percolation-homology.tex`, Section 4.3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

open MeasureTheory intervalIntegral

/-- Local decidable adjacency instance extracted from a `TriangulatedDisk`. -/
local instance instDecidableRelDiskAdjWheel {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) : DecidableRel D.G.Adj :=
  D.decRel

/-! ### 1. Edge Partition and Exact Deterministic-Wheel Identity -/

private lemma ringCount_ge_seven_aux {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    7 ≤ ringCount q (n + 1) := by
  induction n with
  | zero => rw [ringCount_one]; exact hq
  | succ k ih => exact ih.trans (ringCount_monotone hq k)

private lemma inr_eq_of_val {q N : ℕ} {a b : Fin N} (hab : a.1 = b.1)
    (ia : Fin (ringCount q (a.1 + 1))) (ib : Fin (ringCount q (b.1 + 1)))
    (hi : ia.1 = ib.1) :
    (Sum.inr ⟨a, ia⟩ : HyperbolicDiskVertex q N) = .inr ⟨b, ib⟩ := by
  have hab' : a = b := Fin.ext hab
  subst hab'
  exact congrArg (fun x : Fin (ringCount q (a.1 + 1)) ↦
    (Sum.inr ⟨a, x⟩ : HyperbolicDiskVertex q N)) (Fin.ext hi)

private def outerVert (q N : ℕ) (hN : 1 ≤ N) (i : Fin (ringCount q N)) :
    HyperbolicDiskVertex q N :=
  .inr ⟨⟨N - 1, by omega⟩, ⟨i.1, by convert i.2 using 2; dsimp; omega⟩⟩

private lemma outerVert_notMem_interior (q N : ℕ) (hN : 1 ≤ N) (i : Fin (ringCount q N)) :
    outerVert q N hN i ∉ diskInteriorVerts q N := by
  rw [outerVert, mem_diskInteriorVerts]; dsimp; omega

private lemma outerVert_inj (q N : ℕ) (hN : 1 ≤ N) {i j : Fin (ringCount q N)}
    (h : outerVert q N hN i = outerVert q N hN j) : i = j := by
  have h1 := congrArg (fun v : HyperbolicDiskVertex q N ↦
    match v with | .inl () => 0 | .inr ⟨_, idx⟩ => idx.1) h
  exact Fin.ext h1

private lemma eq_outerVert_of_notMem_interior {q N : ℕ} (hN : 1 ≤ N)
    {v : HyperbolicDiskVertex q N} (hv : v ∉ diskInteriorVerts q N) :
    ∃ i : Fin (ringCount q N), v = outerVert q N hN i := by
  rcases v with ⟨⟩ | ⟨k, idx⟩
  · exact False.elim (hv ((mem_diskInteriorVerts q N (.inl ())).mpr trivial))
  · rw [mem_diskInteriorVerts] at hv
    have hk : k.1 = N - 1 := by omega
    have hlt : idx.1 < ringCount q N := by convert idx.2 using 2; omega
    exact ⟨⟨idx.1, hlt⟩, inr_eq_of_val hk idx _ rfl⟩

private def contractedMap (q N : ℕ) (hN : 1 ≤ N) (v : HyperbolicDiskVertex q N) :
    Option (Fin (ringCount q N)) :=
  Option.map (outerRingEquiv q N hN) (toContracted (diskInteriorVerts q N) v)

private lemma contractedMap_of_mem {q N : ℕ} (hN : 1 ≤ N)
    {v : HyperbolicDiskVertex q N} (hv : v ∈ diskInteriorVerts q N) :
    contractedMap q N hN v = none := by
  simp [contractedMap, toContracted_of_mem hv]

private lemma contractedMap_outerVert {q N : ℕ} (hN : 1 ≤ N) (i : Fin (ringCount q N)) :
    contractedMap q N hN (outerVert q N hN i) = some i := by
  rw [contractedMap, toContracted_of_notMem (outerVert_notMem_interior q N hN i), Option.map_some]
  rfl

private def contractedEndpts {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (e : ↥(hyperbolicDisk q N hq hN).G.edgeFinset) :
    Sym2 (Option (Fin (ringCount q N))) :=
  Sym2.map (Option.map (outerRingEquiv q N hN))
    (Sym2.map (toContracted (diskInteriorVerts q N)) e.1)

private lemma contractedEndpts_mk {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (e : ↥(hyperbolicDisk q N hq hN).G.edgeFinset)
    (u v : HyperbolicDiskVertex q N) (he : e.1 = s(u, v)) :
    contractedEndpts hq hN e = s(contractedMap q N hN u, contractedMap q N hN v) := by
  rw [contractedEndpts, he, Sym2.map_mk, Sym2.map_mk, contractedMap, contractedMap]

private abbrev outerVType (q N : ℕ) (i : Fin (ringCount q N)) : RingVertexType :=
  (ringWord q N).getD i.1 .eType

private lemma outerVType_eq_eType_of_eq_one {q N : ℕ} (h1 : N = 1) (i : Fin (ringCount q N)) :
    outerVType q N i = .eType := by
  subst h1
  rw [outerVType, ringWord_one]
  have hi : i.1 < q := by simpa only [ringCount_one] using i.2
  simp [List.getD_eq_getElem?_getD, hi]

private lemma two_le_of_outerVType_vType {q N : ℕ} (hN : 1 ≤ N)
    {i : Fin (ringCount q N)} (hi : outerVType q N i = .vType) : 2 ≤ N := by
  by_contra hlt
  have h1 : N = 1 := by omega
  have he := outerVType_eq_eType_of_eq_one h1 i
  rw [he] at hi
  exact RingVertexType.noConfusion hi

private def rimEdge {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (i : Fin (ringCount q N)) :
    ↥(hyperbolicDisk q N hq hN).G.edgeFinset :=
  ⟨s(outerVert q N hN i, outerVert q N hN (cyclicNext (ringCount_pos hq N) i)), by
    rw [SimpleGraph.mem_edgeFinset]
    change (hyperbolicDiskGraph (N := N) hq).Adj _ _
    rw [hyperbolicDiskGraph_adj, outerVert, outerVert, hyperbolicDiskAdj_ring_ring]
    have hN1 : N - 1 + 1 = N := by omega
    simp [cyclicNext_val, hN1]⟩

private def firstSpokeInner {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (i : Fin (ringCount q N)) :
    HyperbolicDiskVertex q N :=
  if h1 : N = 1 then .inl ()
  else .inr ⟨⟨N - 2, by omega⟩, ⟨parentIndex q (N - 2) i.1, parentIndex_lt hq (N - 2) i.1⟩⟩

private lemma firstSpokeInner_mem_interior {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (i : Fin (ringCount q N)) :
    firstSpokeInner hq hN i ∈ diskInteriorVerts q N := by
  unfold firstSpokeInner
  split_ifs with h1
  · exact (mem_diskInteriorVerts q N (.inl ())).mpr trivial
  · rw [mem_diskInteriorVerts]; dsimp; omega

private def firstSpokeEdge {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (i : Fin (ringCount q N)) :
    ↥(hyperbolicDisk q N hq hN).G.edgeFinset :=
  ⟨s(firstSpokeInner hq hN i, outerVert q N hN i), by
    rw [SimpleGraph.mem_edgeFinset]
    change (hyperbolicDiskGraph (N := N) hq).Adj _ _
    rw [hyperbolicDiskGraph_adj, firstSpokeInner, outerVert]
    split_ifs with h1
    · rw [hyperbolicDiskAdj_center_ring]; simp [h1]
    · rw [hyperbolicDiskAdj_ring_ring]
      have hne : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hstep : N - 2 + 1 = N - 1 := by omega
      simp [hne, hstep]⟩

private def secondSpokeInner {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (x : {i : Fin (ringCount q N) // outerVType q N i = .vType}) :
    HyperbolicDiskVertex q N :=
  have h2 : 2 ≤ N := two_le_of_outerVType_vType hN x.2
  .inr ⟨⟨N - 2, by omega⟩,
    cyclicPrev (ringCount_pos hq (N - 2 + 1))
      ⟨parentIndex q (N - 2) x.1.1, parentIndex_lt hq (N - 2) x.1.1⟩⟩

private lemma secondSpokeInner_mem_interior {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (x : {i : Fin (ringCount q N) // outerVType q N i = .vType}) :
    secondSpokeInner hq hN x ∈ diskInteriorVerts q N := by
  have h2 : 2 ≤ N := two_le_of_outerVType_vType hN x.2
  rw [secondSpokeInner, mem_diskInteriorVerts]; dsimp; omega

private def secondSpokeEdge {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (x : {i : Fin (ringCount q N) // outerVType q N i = .vType}) :
    ↥(hyperbolicDisk q N hq hN).G.edgeFinset :=
  ⟨s(secondSpokeInner hq hN x, outerVert q N hN x.1), by
    have h2 : 2 ≤ N := two_le_of_outerVType_vType hN x.2
    rw [SimpleGraph.mem_edgeFinset]
    change (hyperbolicDiskGraph (N := N) hq).Adj _ _
    rw [hyperbolicDiskGraph_adj, secondSpokeInner, outerVert, hyperbolicDiskAdj_ring_ring]
    have hne : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hstep : N - 2 + 1 = N - 1 := by omega
    have hv_at : ringWordAt q (N - 2 + 1) x.1.1 = .vType := by
      rw [ringWordAt_def, show N - 2 + 1 + 1 = N by omega]; exact x.2
    have hlt : x.1.1 < ringCount q (N - 2 + 2) := by
      rw [show N - 2 + 2 = N by omega]; exact x.1.2
    have hoff : x.1.1 = ringChildOffset q (N - 2 + 1) (parentIndex q (N - 2) x.1.1) :=
      (ringWordAt_succ_eq_vType_iff hq (N - 2) hlt).mp hv_at
    simp only [hne, ↓reduceDIte, hstep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rw [hstep] at hoff
    right
    exact ⟨hoff, trivial⟩⟩

private abbrev ActiveEdge (q N : ℕ) :=
  Fin (ringCount q N) ⊕ (Fin (ringCount q N) ⊕
    {i : Fin (ringCount q N) // outerVType q N i = .vType})

private def activeToEdge {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    ActiveEdge q N → ↥(hyperbolicDisk q N hq hN).G.edgeFinset
  | .inl i => rimEdge hq hN i
  | .inr (.inl i) => firstSpokeEdge hq hN i
  | .inr (.inr x) => secondSpokeEdge hq hN x

private lemma sym2_eq_of_mem_notMem {q N : ℕ} {a₁ a₂ b₁ b₂ : HyperbolicDiskVertex q N}
    (ha₁ : a₁ ∈ diskInteriorVerts q N) (hb₂ : b₂ ∉ diskInteriorVerts q N)
    (h : s(a₁, b₁) = s(a₂, b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨h1, h2⟩
  · exact False.elim (hb₂ (h1 ▸ ha₁))

private lemma activeToEdge_injective {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    Function.Injective (activeToEdge hq hN) := by
  have hr7 : 7 ≤ ringCount q N := by
    simpa only [Nat.sub_add_cancel hN] using ringCount_ge_seven_aux hq (N - 1)
  intro e₁ e₂ heq
  have hval : (activeToEdge hq hN e₁).1 = (activeToEdge hq hN e₂).1 := congrArg Subtype.val heq
  rcases e₁ with i₁ | (i₁ | x₁) <;> rcases e₂ with i₂ | (i₂ | x₂)
  · simp only [activeToEdge, rimEdge, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact congrArg Sum.inl (outerVert_inj q N hN h1)
    · have hi1 := outerVert_inj q N hN h1
      have hi2 := outerVert_inj q N hN h2
      have hcyc : cyclicNext (ringCount_pos hq N) i₂ = cyclicPrev (ringCount_pos hq N) i₂ := by
        apply cyclicNext_inj (ringCount_pos hq N)
        rw [cyclicNext_cyclicPrev, ← hi1, hi2]
      exact False.elim (cyclicNext_ne_cyclicPrev (by omega) i₂ hcyc)
  · simp only [activeToEdge, rimEdge, firstSpokeEdge, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact False.elim
        (outerVert_notMem_interior q N hN i₁ (h1 ▸ firstSpokeInner_mem_interior hq hN i₂))
    · exact False.elim
        (outerVert_notMem_interior q N hN _ (h2 ▸ firstSpokeInner_mem_interior hq hN i₂))
  · simp only [activeToEdge, rimEdge, secondSpokeEdge, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact False.elim
        (outerVert_notMem_interior q N hN i₁ (h1 ▸ secondSpokeInner_mem_interior hq hN x₂))
    · exact False.elim
        (outerVert_notMem_interior q N hN _ (h2 ▸ secondSpokeInner_mem_interior hq hN x₂))
  · simp only [activeToEdge, firstSpokeEdge, rimEdge, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact False.elim
        (outerVert_notMem_interior q N hN i₂ (h1 ▸ firstSpokeInner_mem_interior hq hN i₁))
    · exact False.elim
        (outerVert_notMem_interior q N hN _ (h1 ▸ firstSpokeInner_mem_interior hq hN i₁))
  · simp only [activeToEdge, firstSpokeEdge] at hval
    have ⟨_, h2⟩ := sym2_eq_of_mem_notMem (firstSpokeInner_mem_interior hq hN i₁)
      (outerVert_notMem_interior q N hN i₂) hval
    exact congrArg (Sum.inr ∘ Sum.inl) (outerVert_inj q N hN h2)
  · simp only [activeToEdge, firstSpokeEdge, secondSpokeEdge] at hval
    have ⟨h1, h2⟩ := sym2_eq_of_mem_notMem (firstSpokeInner_mem_interior hq hN i₁)
      (outerVert_notMem_interior q N hN x₂.1) hval
    have hi : i₁ = x₂.1 := outerVert_inj q N hN h2
    subst hi
    have h2N : 2 ≤ N := two_le_of_outerVType_vType hN x₂.2
    have hne1 : N ≠ 1 := by omega
    simp only [firstSpokeInner, hne1, ↓reduceDIte, secondSpokeInner] at h1
    have hidx := congrArg (fun v : HyperbolicDiskVertex q N ↦
      match v with | .inl () => 0 | .inr ⟨_, idx⟩ => idx.1) h1
    have hself : cyclicPrev (ringCount_pos hq (N - 2 + 1))
        ⟨parentIndex q (N - 2) x₂.1.1, parentIndex_lt hq (N - 2) x₂.1.1⟩ =
        ⟨parentIndex q (N - 2) x₂.1.1, parentIndex_lt hq (N - 2) x₂.1.1⟩ :=
      Fin.ext hidx.symm
    have hrprev : 7 ≤ ringCount q (N - 2 + 1) := ringCount_ge_seven_aux hq (N - 2)
    exact False.elim (cyclicPrev_ne_self (by omega) _ hself)
  · simp only [activeToEdge, secondSpokeEdge, rimEdge, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact False.elim
        (outerVert_notMem_interior q N hN i₂ (h1 ▸ secondSpokeInner_mem_interior hq hN x₁))
    · exact False.elim
        (outerVert_notMem_interior q N hN _ (h1 ▸ secondSpokeInner_mem_interior hq hN x₁))
  · simp only [activeToEdge, secondSpokeEdge, firstSpokeEdge] at hval
    have ⟨h1, h2⟩ := sym2_eq_of_mem_notMem (secondSpokeInner_mem_interior hq hN x₁)
      (outerVert_notMem_interior q N hN i₂) hval
    have hi : x₁.1 = i₂ := outerVert_inj q N hN h2
    subst hi
    have h2N : 2 ≤ N := two_le_of_outerVType_vType hN x₁.2
    have hne1 : N ≠ 1 := by omega
    simp only [firstSpokeInner, hne1, ↓reduceDIte, secondSpokeInner] at h1
    have hidx := congrArg (fun v : HyperbolicDiskVertex q N ↦
      match v with | .inl () => 0 | .inr ⟨_, idx⟩ => idx.1) h1
    have hself : cyclicPrev (ringCount_pos hq (N - 2 + 1))
        ⟨parentIndex q (N - 2) x₁.1.1, parentIndex_lt hq (N - 2) x₁.1.1⟩ =
        ⟨parentIndex q (N - 2) x₁.1.1, parentIndex_lt hq (N - 2) x₁.1.1⟩ :=
      Fin.ext hidx
    have hrprev : 7 ≤ ringCount q (N - 2 + 1) := ringCount_ge_seven_aux hq (N - 2)
    exact False.elim (cyclicPrev_ne_self (by omega) _ hself)
  · simp only [activeToEdge, secondSpokeEdge] at hval
    have ⟨_, h2⟩ := sym2_eq_of_mem_notMem (secondSpokeInner_mem_interior hq hN x₁)
      (outerVert_notMem_interior q N hN x₂.1) hval
    exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (outerVert_inj q N hN h2))

private lemma active_mem_range_of_interior_outer {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {e : ↥(hyperbolicDisk q N hq hN).G.edgeFinset}
    {u : HyperbolicDiskVertex q N} {i : Fin (ringCount q N)}
    (he : e.1 = s(u, outerVert q N hN i))
    (hu : u ∈ diskInteriorVerts q N) :
    e ∈ Set.range (activeToEdge hq hN) := by
  have hadj : (hyperbolicDiskGraph (N := N) hq).Adj u (outerVert q N hN i) := by
    have hmem : s(u, outerVert q N hN i) ∈ (hyperbolicDisk q N hq hN).G.edgeFinset := he ▸ e.2
    exact SimpleGraph.mem_edgeFinset.mp hmem
  rw [hyperbolicDiskGraph_adj, outerVert] at hadj
  rcases u with ⟨⟩ | ⟨k, idx⟩
  · rw [hyperbolicDiskAdj_center_ring] at hadj
    have h1 : N = 1 := by simp only [beq_iff_eq] at hadj; omega
    refine ⟨.inr (.inl i), Subtype.ext ?_⟩
    rw [he]; simp only [activeToEdge, firstSpokeEdge, firstSpokeInner, h1, ↓reduceDIte]
  · rw [mem_diskInteriorVerts] at hu
    rw [hyperbolicDiskAdj_ring_ring] at hadj
    have hne : k ≠ ⟨N - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceDIte] at hadj
    split_ifs at hadj with hstep hrev
    · have hk_eq : k.1 = N - 2 := by omega
      have hne1 : N ≠ 1 := by omega
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
      rcases hadj with hpar | ⟨hoff, hprev⟩
      · refine ⟨.inr (.inl i), Subtype.ext ?_⟩
        rw [he]; simp only [activeToEdge, firstSpokeEdge, firstSpokeInner, hne1, ↓reduceDIte]
        congr 1
        exact (inr_eq_of_val hk_eq idx _ (by rw [hpar, hk_eq])).symm
      · have hlt : i.1 < ringCount q (N - 2 + 2) := by
          rw [show N - 2 + 2 = N by omega]; exact i.2
        have hv_at : ringWordAt q (N - 2 + 1) i.1 = .vType :=
          (ringWordAt_succ_eq_vType_iff hq (N - 2) hlt).mpr (by rwa [← hk_eq])
        have hv : outerVType q N i = .vType := by
          rw [ringWordAt_def, show N - 2 + 1 + 1 = N by omega] at hv_at; exact hv_at
        refine ⟨.inr (.inr ⟨i, hv⟩), Subtype.ext ?_⟩
        rw [he]; simp only [activeToEdge, secondSpokeEdge, secondSpokeInner]
        congr 1
        have hprev_val : idx.1 =
            (cyclicPrev (ringCount_pos hq (k.1 + 1))
              ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩).1 := congrArg Fin.val hprev
        exact (inr_eq_of_val hk_eq idx _ (by
          rw [hprev_val]; simp only [cyclicPrev_val, hk_eq])).symm
    · omega

private lemma contractedEndpts_of_notMem_range {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {e : ↥(hyperbolicDisk q N hq hN).G.edgeFinset}
    (he : e ∉ Set.range (activeToEdge hq hN)) :
    contractedEndpts hq hN e = s(none, none) := by
  obtain ⟨u, v, huv⟩ : ∃ u v, e.1 = s(u, v) := Sym2.ind (fun x y ↦ ⟨x, y, rfl⟩) e.1
  by_cases hu : u ∈ diskInteriorVerts q N <;> by_cases hv : v ∈ diskInteriorVerts q N
  · rw [contractedEndpts_mk hq hN e u v huv, contractedMap_of_mem hN hu, contractedMap_of_mem hN hv]
  · obtain ⟨i, rfl⟩ := eq_outerVert_of_notMem_interior hN hv
    exact False.elim (he (active_mem_range_of_interior_outer hq hN huv hu))
  · obtain ⟨i, rfl⟩ := eq_outerVert_of_notMem_interior hN hu
    rw [Sym2.eq_swap] at huv
    exact False.elim (he (active_mem_range_of_interior_outer hq hN huv hv))
  · obtain ⟨i, rfl⟩ := eq_outerVert_of_notMem_interior hN hu
    obtain ⟨j, rfl⟩ := eq_outerVert_of_notMem_interior hN hv
    have hadj : (hyperbolicDiskGraph (N := N) hq).Adj (outerVert q N hN i) (outerVert q N hN j) :=
      SimpleGraph.mem_edgeFinset.mp (huv ▸ e.2)
    rw [hyperbolicDiskGraph_adj, outerVert, outerVert, hyperbolicDiskAdj_ring_ring] at hadj
    have hN1 : N - 1 + 1 = N := by omega
    simp only [↓reduceDIte, Bool.or_eq_true, beq_iff_eq, hN1] at hadj
    rcases hadj with h1 | h2
    · refine False.elim (he ⟨.inl i, Subtype.ext ?_⟩)
      rw [huv]; simp only [activeToEdge, rimEdge]
      have hj : j = cyclicNext (ringCount_pos hq N) i := Fin.ext h1.symm
      rw [hj]
    · refine False.elim (he ⟨.inl j, Subtype.ext ?_⟩)
      rw [huv, Sym2.eq_swap]; simp only [activeToEdge, rimEdge]
      have hi : i = cyclicNext (ringCount_pos hq N) j := Fin.ext h2.symm
      rw [hi]

private lemma contractedEndpts_active_inl {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (i : Fin (ringCount q N)) :
    contractedEndpts hq hN (activeToEdge hq hN (.inl i)) =
      s(some i, some (cyclicNext (ringCount_pos hq N) i)) := by
  rw [contractedEndpts_mk hq hN _ _ _ rfl, contractedMap_outerVert, contractedMap_outerVert]

private lemma contractedEndpts_active_inr_inl {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (i : Fin (ringCount q N)) :
    contractedEndpts hq hN (activeToEdge hq hN (.inr (.inl i))) = s(none, some i) := by
  rw [contractedEndpts_mk hq hN _ _ _ rfl,
    contractedMap_of_mem hN (firstSpokeInner_mem_interior hq hN i), contractedMap_outerVert]

private lemma contractedEndpts_active_inr_inr {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (x : {i : Fin (ringCount q N) // outerVType q N i = .vType}) :
    contractedEndpts hq hN (activeToEdge hq hN (.inr (.inr x))) = s(none, some x.1) := by
  rw [contractedEndpts_mk hq hN _ _ _ rfl,
    contractedMap_of_mem hN (secondSpokeInner_mem_interior hq hN x), contractedMap_outerVert]

private lemma fromIndexedEdges_active_eq_wheel {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (b_rim : Fin (ringCount q N) → Bool) (sp : Fin (ringCount q N) → Bool × Bool) :
    fromIndexedEdges (fun a : ActiveEdge q N ↦ contractedEndpts hq hN (activeToEdge hq hN a))
      (Sum.elim b_rim (Sum.elim (fun i ↦ !(sp i).1) (fun x ↦ !(sp x.1).2))) =
      wheelPercolationGraph (ringCount q N) b_rim
        (twoTypeWheelSpokeAbsent (outerVType q N) sp) := by
  ext u v
  rw [fromIndexedEdges_adj]
  rcases u with _ | i <;> rcases v with _ | j
  · simp
  · rw [wheelPercolationGraph_adj_none_some]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨a, ha, hend⟩
      rcases a with k | (k | x)
      · rw [contractedEndpts_active_inl, Sym2.eq_iff] at hend
        rcases hend with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
      · rw [contractedEndpts_active_inr_inl, Sym2.eq_iff] at hend
        rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hk : k = j := Option.some.inj h2
          subst hk
          simp only [Sum.elim_inr, Sum.elim_inl, Bool.not_eq_true'] at ha
          cases hv : outerVType q N k
          · rw [twoTypeWheelSpokeAbsent_eType _ _ hv, ha]
          · rw [twoTypeWheelSpokeAbsent_vType _ _ hv, ha]; rfl
        · cases h1
      · rw [contractedEndpts_active_inr_inr, Sym2.eq_iff] at hend
        rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hx : x.1 = j := Option.some.inj h2
          rw [twoTypeWheelSpokeAbsent_vType _ _ (hx ▸ x.2)]
          simp only [Sum.elim_inr, Bool.not_eq_true'] at ha
          rw [← hx, ha, Bool.and_false]
        · cases h1
    · intro h
      cases hv : outerVType q N j
      · rw [twoTypeWheelSpokeAbsent_eType _ _ hv] at h
        exact ⟨.inr (.inl j), by simp [h], contractedEndpts_active_inr_inl hq hN j⟩
      · rw [twoTypeWheelSpokeAbsent_vType _ _ hv, Bool.and_eq_false_iff] at h
        rcases h with h1 | h2
        · exact ⟨.inr (.inl j), by simp [h1], contractedEndpts_active_inr_inl hq hN j⟩
        · exact ⟨.inr (.inr ⟨j, hv⟩), by simp [h2], contractedEndpts_active_inr_inr hq hN ⟨j, hv⟩⟩
  · rw [wheelPercolationGraph_adj_some_none]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨a, ha, hend⟩
      rcases a with k | (k | x)
      · rw [contractedEndpts_active_inl, Sym2.eq_iff] at hend
        rcases hend with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      · rw [contractedEndpts_active_inr_inl, Sym2.eq_iff] at hend
        rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · have hk : k = i := Option.some.inj h2
          subst hk
          simp only [Sum.elim_inr, Sum.elim_inl, Bool.not_eq_true'] at ha
          cases hv : outerVType q N k
          · rw [twoTypeWheelSpokeAbsent_eType _ _ hv, ha]
          · rw [twoTypeWheelSpokeAbsent_vType _ _ hv, ha]; rfl
      · rw [contractedEndpts_active_inr_inr, Sym2.eq_iff] at hend
        rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · have hx : x.1 = i := Option.some.inj h2
          rw [twoTypeWheelSpokeAbsent_vType _ _ (hx ▸ x.2)]
          simp only [Sum.elim_inr, Bool.not_eq_true'] at ha
          rw [← hx, ha, Bool.and_false]
    · intro h
      cases hv : outerVType q N i
      · rw [twoTypeWheelSpokeAbsent_eType _ _ hv] at h
        exact ⟨.inr (.inl i), by simp [h],
          by rw [contractedEndpts_active_inr_inl, Sym2.eq_swap]⟩
      · rw [twoTypeWheelSpokeAbsent_vType _ _ hv, Bool.and_eq_false_iff] at h
        rcases h with h1 | h2
        · exact ⟨.inr (.inl i), by simp [h1],
            by rw [contractedEndpts_active_inr_inl, Sym2.eq_swap]⟩
        · exact ⟨.inr (.inr ⟨i, hv⟩), by simp [h2],
            by rw [contractedEndpts_active_inr_inr, Sym2.eq_swap]⟩
  · rw [wheelPercolationGraph_adj_some_some]
    simp only [ne_eq, Option.some.injEq]
    constructor
    · rintro ⟨⟨a, ha, hend⟩, hne⟩
      refine ⟨hne, ?_⟩
      rcases a with k | (k | x)
      · rw [contractedEndpts_active_inl, Sym2.eq_iff] at hend
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hki : k = i := Option.some.inj h1
          have hkj : cyclicNext (ringCount_pos hq N) k = j := Option.some.inj h2
          left; exact ⟨by rw [← hkj, hki, cyclicNext_val], by simpa [hki] using ha⟩
        · have hkj : k = j := Option.some.inj h1
          have hki : cyclicNext (ringCount_pos hq N) k = i := Option.some.inj h2
          right; exact ⟨by rw [← hki, hkj, cyclicNext_val], by simpa [hkj] using ha⟩
      · rw [contractedEndpts_active_inr_inl, Sym2.eq_iff] at hend
        rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · rw [contractedEndpts_active_inr_inr, Sym2.eq_iff] at hend
        rcases hend with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rintro ⟨hne, ⟨hj, hbi⟩ | ⟨hi, hbj⟩⟩
      · refine ⟨⟨.inl i, hbi, ?_⟩, hne⟩
        rw [contractedEndpts_active_inl]
        have hcyc : cyclicNext (ringCount_pos hq N) i = j := Fin.ext hj.symm
        rw [hcyc]
      · refine ⟨⟨.inl j, hbj, ?_⟩, hne⟩
        rw [contractedEndpts_active_inl, Sym2.eq_swap]
        have hcyc : cyclicNext (ringCount_pos hq N) j = i := Fin.ext hi.symm
        rw [hcyc]

private lemma expected_detWheel_of_length_eq {r : ℕ} {w : List RingVertexType}
    (hlen : w.length = r) (hr : 3 ≤ r) (p : ℝ) :
    ∑ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
        (∏ i : Fin r, if ω.1 i then p else 1 - p) *
        (∏ i : Fin r, (if (ω.2 i).1 then 1 - p else p) * (if (ω.2 i).2 then 1 - p else p)) *
        (wheelNewComponentCount r ω.1
          (twoTypeWheelSpokeAbsent (fun i : Fin r ↦ w.getD i.1 .eType) ω.2) : ℝ) =
      detWheelExpectedComponents p w := by
  subst hlen
  exact expected_detWheelNewComponentCount hr p

private lemma bernoulli_sum_drop_selfLoops {V A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (endptsA : A → Sym2 (Option V)) (endptsB : B → Sym2 (Option V))
    (hB : ∀ x : B, endptsB x = s(none, none)) (p : ℝ) :
    ∑ b : A ⊕ B → Bool, edgeBernoulliProb p b *
        ((Nat.card (fromIndexedEdges (Sum.elim endptsA endptsB) b).ConnectedComponent - 1 :
          ℕ) : ℝ) =
      ∑ b₁ : A → Bool, edgeBernoulliProb p b₁ *
        ((Nat.card (fromIndexedEdges endptsA b₁).ConnectedComponent - 1 : ℕ) : ℝ) := by
  have hdrop : ∀ (b₁ : A → Bool) (b₂ : B → Bool),
      fromIndexedEdges (Sum.elim endptsA endptsB) (Sum.elim b₁ b₂) =
        fromIndexedEdges endptsA b₁ := by
    intro b₁ b₂
    ext u v
    simp only [fromIndexedEdges_adj]
    constructor
    · rintro ⟨⟨z, hz, hend⟩, hne⟩
      rcases z with a | x
      · exact ⟨⟨a, hz, hend⟩, hne⟩
      · simp only [Sum.elim_inr, hB x, Sym2.eq_iff] at hend
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hne
    · rintro ⟨⟨a, ha, hend⟩, hne⟩
      exact ⟨⟨.inl a, ha, hend⟩, hne⟩
  let eArr : (A → Bool) × (B → Bool) ≃ (A ⊕ B → Bool) := (Equiv.sumArrowEquivProdArrow _ _ _).symm
  rw [← Fintype.sum_equiv eArr _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  have hinner : ∀ b₂ : B → Bool,
      edgeBernoulliProb p (eArr (b₁, b₂)) *
          ((Nat.card (fromIndexedEdges (Sum.elim endptsA endptsB)
            (eArr (b₁, b₂))).ConnectedComponent - 1 : ℕ) : ℝ) =
        edgeBernoulliProb p b₂ * (edgeBernoulliProb p b₁ *
          ((Nat.card (fromIndexedEdges endptsA b₁).ConnectedComponent - 1 : ℕ) : ℝ)) := by
    intro b₂
    have heArr : eArr (b₁, b₂) = Sum.elim b₁ b₂ := by ext z; cases z <;> rfl
    rw [heArr, hdrop b₁ b₂, edgeBernoulliProb_def, Fintype.prod_sum_type,
      ← edgeBernoulliProb_def, ← edgeBernoulliProb_def]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  rw [Finset.sum_congr rfl (fun b₂ _ ↦ hinner b₂), ← Finset.sum_mul,
    sum_edgeBernoulliProb p, one_mul]

private lemma bernoulli_sum_active_eq_detWheel {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (p : ℝ) :
    ∑ b₁ : ActiveEdge q N → Bool, edgeBernoulliProb p b₁ *
        ((Nat.card (fromIndexedEdges
            (fun a ↦ contractedEndpts hq hN (activeToEdge hq hN a)) b₁).ConnectedComponent -
          1 : ℕ) : ℝ) =
      detWheelExpectedComponents p (ringWord q N) := by
  classical
  set r := ringCount q N
  let DummyE := {i : Fin r // outerVType q N i ≠ .vType}
  let endptsA : ActiveEdge q N → Sym2 (Option (Fin r)) :=
    fun a ↦ contractedEndpts hq hN (activeToEdge hq hN a)
  have hadd_dummy :
      (∑ b₁ : ActiveEdge q N → Bool, edgeBernoulliProb p b₁ *
          ((Nat.card (fromIndexedEdges endptsA b₁).ConnectedComponent - 1 : ℕ) : ℝ)) =
        ∑ x : (ActiveEdge q N → Bool) × (DummyE → Bool),
          (edgeBernoulliProb p x.1 * edgeBernoulliProb p x.2) *
            ((Nat.card (fromIndexedEdges endptsA x.1).ConnectedComponent - 1 : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    have hcongr : ∀ d : DummyE → Bool,
        (edgeBernoulliProb p b₁ * edgeBernoulliProb p d) *
            ((Nat.card (fromIndexedEdges endptsA b₁).ConnectedComponent - 1 : ℕ) : ℝ) =
          edgeBernoulliProb p d * (edgeBernoulliProb p b₁ *
            ((Nat.card (fromIndexedEdges endptsA b₁).ConnectedComponent - 1 : ℕ) : ℝ)) :=
      fun _ ↦ by ring
    rw [Finset.sum_congr rfl (fun d _ ↦ hcongr d), ← Finset.sum_mul,
      sum_edgeBernoulliProb p, one_mul]
  rw [hadd_dummy]
  let wheelEquiv :
      (Fin r → Bool) × (Fin r → Bool × Bool) ≃ (ActiveEdge q N → Bool) × (DummyE → Bool) :=
    { toFun := fun ω ↦
        (Sum.elim ω.1 (Sum.elim (fun i ↦ !(ω.2 i).1) (fun x ↦ !(ω.2 x.1).2)),
          fun d ↦ !(ω.2 d.1).2)
      invFun := fun y ↦
        (fun i ↦ y.1 (.inl i),
          fun i ↦ (!(y.1 (.inr (.inl i))),
            if hv : outerVType q N i = .vType then !(y.1 (.inr (.inr ⟨i, hv⟩)))
            else !(y.2 ⟨i, hv⟩)))
      left_inv := fun ⟨rim, sp⟩ ↦ by
        ext i
        · rfl
        · simp
        · dsimp only
          split_ifs <;> simp
      right_inv := fun ⟨b₁, d⟩ ↦ by
        ext z
        · rcases z with i | (i | x)
          · rfl
          · simp
          · dsimp only [Sum.elim_inr]
            split_ifs with hv
            · simp only [Bool.not_not]
            · exact absurd x.2 hv
        · dsimp only
          split_ifs with hv
          · exact absurd hv z.2
          · simp only [Bool.not_not]; rfl }
  rw [← Fintype.sum_equiv wheelEquiv _ _ (fun _ ↦ rfl)]
  have hterm : ∀ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
      (edgeBernoulliProb p (wheelEquiv ω).1 * edgeBernoulliProb p (wheelEquiv ω).2) *
          ((Nat.card (fromIndexedEdges endptsA (wheelEquiv ω).1).ConnectedComponent - 1 :
            ℕ) : ℝ) =
        (∏ i : Fin r, if ω.1 i then p else 1 - p) *
          (∏ i : Fin r, (if (ω.2 i).1 then 1 - p else p) * (if (ω.2 i).2 then 1 - p else p)) *
          (wheelNewComponentCount r ω.1
            (twoTypeWheelSpokeAbsent (outerVType q N) ω.2) : ℝ) := by
    intro ω
    have hgraph := fromIndexedEdges_active_eq_wheel hq hN ω.1 ω.2
    have hcard : Nat.card (fromIndexedEdges endptsA (wheelEquiv ω).1).ConnectedComponent - 1 =
        wheelNewComponentCount r ω.1 (twoTypeWheelSpokeAbsent (outerVType q N) ω.2) := by
      dsimp only [wheelEquiv, Equiv.coe_fn_mk, endptsA]
      rw [hgraph, wheelNewComponentCount_def]
    have hprob :
        edgeBernoulliProb p (wheelEquiv ω).1 * edgeBernoulliProb p (wheelEquiv ω).2 =
          (∏ i : Fin r, if ω.1 i then p else 1 - p) *
          (∏ i : Fin r, (if (ω.2 i).1 then 1 - p else p) * (if (ω.2 i).2 then 1 - p else p)) := by
      dsimp only [wheelEquiv, Equiv.coe_fn_mk]
      let fAct : ActiveEdge q N → Bool :=
        Sum.elim ω.1 (Sum.elim (fun i ↦ !(ω.2 i).1)
          (fun x : {i : Fin r // outerVType q N i = .vType} ↦ !(ω.2 x.1).2))
      change edgeBernoulliProb p fAct * edgeBernoulliProb p (fun d : DummyE ↦ !(ω.2 d.1).2) = _
      rw [edgeBernoulliProb_def, edgeBernoulliProb_def, Fintype.prod_sum_type,
        Fintype.prod_sum_type]
      have hrim : (∏ a : Fin r, if fAct (.inl a) = true then p else 1 - p) =
          ∏ i : Fin r, if ω.1 i then p else 1 - p :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      have hneg : ∀ (b : Bool), (if !b then p else 1 - p) = if b then 1 - p else p := by
        intro b; cases b <;> rfl
      have hs1 : (∏ i : Fin r, if fAct (.inr (.inl i)) = true then p else 1 - p) =
          ∏ i : Fin r, if (ω.2 i).1 then 1 - p else p :=
        Finset.prod_congr rfl fun i _ ↦ hneg (ω.2 i).1
      have hs2 :
          (∏ x : {i : Fin r // outerVType q N i = .vType},
            if fAct (.inr (.inr x)) = true then p else 1 - p) *
            (∏ x : DummyE, if !(ω.2 x.1).2 then p else 1 - p) =
          ∏ i : Fin r, if (ω.2 i).2 then 1 - p else p := by
        let eV : {i : Fin r // outerVType q N i = .vType} ⊕ DummyE ≃ Fin r :=
          Equiv.sumCompl (fun i : Fin r ↦ outerVType q N i = .vType)
        have hprod_sum :
            (∏ z : {i : Fin r // outerVType q N i = .vType} ⊕ DummyE,
              if !(ω.2 (eV z)).2 then p else 1 - p) =
            (∏ x : {i : Fin r // outerVType q N i = .vType},
              if fAct (.inr (.inr x)) = true then p else 1 - p) *
              (∏ x : DummyE, if !(ω.2 x.1).2 then p else 1 - p) :=
          Fintype.prod_sum_type _
        rw [← hprod_sum]
        exact Fintype.prod_equiv eV _ _ fun z ↦ hneg (ω.2 (eV z)).2
      rw [Finset.prod_mul_distrib, mul_assoc, mul_assoc, hrim, hs1, hs2]
    rw [hcard, hprob]
  rw [Finset.sum_congr rfl fun ω _ ↦ hterm ω]
  have hlen : (ringWord q N).length = r := by
    simpa only [Nat.sub_add_cancel hN] using ringWord_length hq (N - 1)
  have hr3 : 3 ≤ r := by
    have hr7 : 7 ≤ r := by
      simpa only [Nat.sub_add_cancel hN] using ringCount_ge_seven_aux hq (N - 1)
    omega
  exact expected_detWheel_of_length_eq hlen hr3 p

private lemma bernoulli_sum_contracted_eq_detWheel {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (p : ℝ) :
    ∑ b : ↥(hyperbolicDisk q N hq hN).G.edgeFinset → Bool,
        edgeBernoulliProb p b *
          ((Nat.card (fromIndexedEdges (contractedEndpts hq hN) b).ConnectedComponent - 1 :
            ℕ) : ℝ) =
      detWheelExpectedComponents p (ringWord q N) := by
  classical
  let E := ↥(hyperbolicDisk q N hq hN).G.edgeFinset
  let IntE := {e : E // e ∉ Set.range (activeToEdge hq hN)}
  have : Fintype IntE := Fintype.ofFinite IntE
  let eRange : ActiveEdge q N ≃ {e : E // e ∈ Set.range (activeToEdge hq hN)} :=
    Equiv.ofInjective (activeToEdge hq hN) (activeToEdge_injective hq hN)
  let ψ : E ≃ ActiveEdge q N ⊕ IntE :=
    (Equiv.sumCompl (· ∈ Set.range (activeToEdge hq hN))).symm.trans
      (Equiv.sumCongr eRange.symm (Equiv.refl IntE))
  let endptsA : ActiveEdge q N → Sym2 (Option (Fin (ringCount q N))) :=
    fun a ↦ contractedEndpts hq hN (activeToEdge hq hN a)
  let endptsB : IntE → Sym2 (Option (Fin (ringCount q N))) :=
    fun x ↦ contractedEndpts hq hN x.1
  have hcomm : ∀ e : E,
      Sym2.map (Equiv.refl _) (contractedEndpts hq hN e) =
        Sum.elim endptsA endptsB (ψ e) := by
    intro e
    rw [show (⇑(Equiv.refl _) : Option (Fin (ringCount q N)) → _) = id from rfl, Sym2.map_id,
      id_eq]
    by_cases he : e ∈ Set.range (activeToEdge hq hN)
    · obtain ⟨a, ha⟩ := he
      have hψa : ψ e = .inl a := by
        subst ha
        change (Equiv.sumCongr eRange.symm (Equiv.refl IntE))
          ((Equiv.sumCompl (· ∈ Set.range (activeToEdge hq hN))).symm (activeToEdge hq hN a)) = _
        have hmem : activeToEdge hq hN a ∈ Set.range (activeToEdge hq hN) := ⟨a, rfl⟩
        rw [Equiv.sumCompl_symm_apply_of_pos hmem]
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq]
        exact eRange.symm_apply_apply a
      rw [hψa, Sum.elim_inl, ← ha]
    · have hψx : ψ e = .inr ⟨e, he⟩ := by
        change (Equiv.sumCongr eRange.symm (Equiv.refl IntE))
          ((Equiv.sumCompl (· ∈ Set.range (activeToEdge hq hN))).symm e) = _
        rw [Equiv.sumCompl_symm_apply_of_neg he]
        rfl
      rw [hψx, Sum.elim_inr]
  calc ∑ b : E → Bool, edgeBernoulliProb p b *
          ((Nat.card (fromIndexedEdges (contractedEndpts hq hN) b).ConnectedComponent - 1 :
            ℕ) : ℝ)
      = ∑ b : ActiveEdge q N ⊕ IntE → Bool, edgeBernoulliProb p b *
          ((Nat.card (fromIndexedEdges (Sum.elim endptsA endptsB) b).ConnectedComponent - 1 :
            ℕ) : ℝ) :=
        bernoulli_sum_fromIndexedEdges_iso (Equiv.refl _) ψ (contractedEndpts hq hN)
          (Sum.elim endptsA endptsB) hcomm p
    _ = ∑ b₁ : ActiveEdge q N → Bool, edgeBernoulliProb p b₁ *
          ((Nat.card (fromIndexedEdges endptsA b₁).ConnectedComponent - 1 : ℕ) : ℝ) := by
        convert bernoulli_sum_drop_selfLoops endptsA endptsB
          (fun x ↦ contractedEndpts_of_notMem_range hq hN x.2) p
    _ = detWheelExpectedComponents p (ringWord q N) :=
        bernoulli_sum_active_eq_detWheel hq hN p

private lemma integrable_pi_Icc_decide {E : Type*} [Finite E]
    (μ : Measure (E → ℝ)) [IsFiniteMeasure μ] (p : ℝ) (f : (E → Bool) → ℝ) :
    Integrable (fun ω : E → ℝ ↦ f (fun e ↦ decide (ω e ≤ p))) μ := by
  classical
  have := Fintype.ofFinite E
  let A (b : E → Bool) : Set (E → ℝ) :=
    Set.univ.pi (fun e ↦ if b e then Set.Iic p else Set.Ioi p)
  have hA_meas : ∀ b : E → Bool, MeasurableSet (A b) := fun b ↦
    MeasurableSet.univ_pi fun e ↦ by cases b e <;> simp [measurableSet_Iic, measurableSet_Ioi]
  have hmem_iff : ∀ (b : E → Bool) (ω : E → ℝ),
      ω ∈ A b ↔ (fun e ↦ decide (ω e ≤ p)) = b := by
    intro b ω
    simp only [A, Set.mem_univ_pi, funext_iff]
    exact forall_congr' fun e ↦ by cases b e <;> simp
  have hdecomp : (fun ω : E → ℝ ↦ f (fun e ↦ decide (ω e ≤ p))) =
      fun ω ↦ ∑ b : E → Bool, (A b).indicator (fun _ ↦ f b) ω := by
    ext ω
    let b₀ : E → Bool := fun e ↦ decide (ω e ≤ p)
    symm
    rw [Finset.sum_eq_single b₀]
    · rw [Set.indicator_of_mem ((hmem_iff b₀ ω).mpr rfl)]
    · intro b _ hne
      rw [Set.indicator_of_notMem (fun hm ↦ hne ((hmem_iff b ω).mp hm).symm)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
  rw [hdecomp]
  have hsum : ∀ s : Finset (E → Bool),
      Integrable (fun ω ↦ ∑ b ∈ s, (A b).indicator (fun _ ↦ f b) ω) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero (E → ℝ) ℝ μ
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((integrable_const (f a)).indicator (hA_meas a)).add ih
  exact hsum Finset.univ

/-- **Exact interior-contraction to deterministic-wheel expectation identity** (`\label{sec:bulk}`,
lines 178–186): contracting the interior rings $0, \dots, N - 2$ of the $\{3, q\}$ hyperbolic disk
`hyperbolicDisk q N hq hN` turns the expected number of non-hub occupied components at threshold
$p \in [0, 1]$ into `detWheelExpectedComponents p (ringWord q N)`. -/
theorem hyperbolicDisk_contractInterior_expected_eq_detWheel
    {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, ((Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
        (occupiedSubgraph (hyperbolicDisk q N hq hN)
          (extendThreshold (hyperbolicDisk q N hq hN) ω) p)).ConnectedComponent -
        1 : ℕ) : ℝ) ∂(uniformEdgeMeasure (hyperbolicDisk q N hq hN)) =
      detWheelExpectedComponents p (ringWord q N) := by
  set D := hyperbolicDisk q N hq hN
  have hfun :
      (fun ω : ↥D.G.edgeFinset → ℝ ↦
        ((Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
            (occupiedSubgraph D (extendThreshold D ω) p)).ConnectedComponent - 1 : ℕ) : ℝ)) =
      fun ω ↦
        ((Nat.card (fromIndexedEdges (contractedEndpts hq hN)
            (fun e ↦ decide (ω e ≤ p))).ConnectedComponent - 1 : ℕ) : ℝ) := by
    ext ω
    obtain ⟨iso⟩ := hyperbolicDisk_contractInterior_occupiedSubgraph_iso hq hN ω p
    rw [Nat.card_congr iso.connectedComponentEquiv]
    rfl
  rw [hfun]
  have hpi : ∀ s : ↥D.G.edgeFinset → Set ℝ, (∀ e, MeasurableSet (s e)) →
      uniformEdgeMeasure D (Set.univ.pi s) =
        ∏ e : ↥D.G.edgeFinset, (volume.restrict (Set.Icc (0 : ℝ) 1)) (s e) :=
    fun s _ ↦ uniformEdgeMeasure_univ_pi D s
  rw [integral_pi_Icc_decide (uniformEdgeMeasure D) hpi hp
    (fun b ↦ ((Nat.card (fromIndexedEdges (contractedEndpts hq hN) b).ConnectedComponent - 1 :
      ℕ) : ℝ))]
  exact bernoulli_sum_contracted_eq_detWheel hq hN p

/-! ### 2. Quantitative `muWheel` Error Bounds on Contracted Hyperbolic Disks -/

private lemma continuous_detWheelExpectedComponents (w : List RingVertexType) :
    Continuous (fun p : ℝ ↦ detWheelExpectedComponents p w) := by
  rw [show (fun p : ℝ ↦ detWheelExpectedComponents p w) = fun p ↦
      (∑ i ∈ Finset.range w.length,
        ∑ k ∈ Finset.Icc 1 (w.length - 1),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) +
      (w.length : ℝ) * (1 - p) * p ^ (w.length - 1) *
        (1 - p) ^ (w.length + w.count .vType) +
      p ^ w.length * (1 - p) ^ (w.length + w.count .vType) from
    funext fun p ↦ detWheelExpectedComponents_apply p w]
  fun_prop

private lemma intervalIntegrable_wheelIntegrand_aux {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (wheelIntegrand α) volume 0 1 := by
  have hcont : ContinuousOn (wheelIntegrand α) (Set.Icc 0 1) := by
    rw [show wheelIntegrand α =
        fun p ↦ (1 - p) ^ 3 * (1 - α * p) / (1 - p * (1 - p) * (1 - α * p)) from
      funext (wheelIntegrand_apply α)]
    intro p hp
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    have hp1p_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hαp_nonneg : 0 ≤ α * p := mul_nonneg hα.1 hp.1
    have hαp_le : α * p ≤ 1 := by nlinarith [hα.1, hα.2, hp.1, hp.2]
    have hp1p_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    nlinarith
  exact hcont.intervalIntegrable_of_Icc zero_le_one

private lemma abs_integral_detWheel_div_sub_muWheel_le {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    |(∫ p in (0 : ℝ)..1,
        detWheelExpectedComponents p (ringWord q N) / (ringCount q N : ℝ)) -
        muWheel (1 / growthRate q)| ≤
      5 / ((q : ℝ) - 5) ^ 2 + 16 / growthRate q ^ 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  set α : ℝ := (ringCount q (n + 1) : ℝ) / (ringCount q (n + 2) : ℝ)
  set α₀ : ℝ := 1 / growthRate q
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (by exact_mod_cast ringCount_pos hq (n + 2))).mpr ?_⟩
    exact_mod_cast ringCount_monotone hq n
  have hα₀_mem : α₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨one_div_nonneg.mpr (growthRate_pos hq).le,
      (div_le_one (growthRate_pos hq)).mpr (one_lt_growthRate hq).le⟩
  have hint_det :
      IntervalIntegrable
        (fun p : ℝ ↦ detWheelExpectedComponents p (ringWord q (n + 2)) /
          (ringCount q (n + 2) : ℝ))
        volume 0 1 :=
    ((continuous_detWheelExpectedComponents (ringWord q (n + 2))).div_const _).intervalIntegrable
      0 1
  have hint_α := intervalIntegrable_wheelIntegrand_aux hα_mem
  have hint_α₀ := intervalIntegrable_wheelIntegrand_aux hα₀_mem
  have h1 :
      |(∫ p in (0 : ℝ)..1,
          detWheelExpectedComponents p (ringWord q (n + 2)) / (ringCount q (n + 2) : ℝ)) -
          muWheel α| ≤ 5 / ((q : ℝ) - 5) ^ 2 := by
    rw [muWheel_apply, ← intervalIntegral.integral_sub hint_det hint_α]
    exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (ringWord_wheel_diff_le hq n)
  have h2 : |muWheel α - muWheel α₀| ≤ 16 / growthRate q ^ 3 := by
    have hratio : |α - α₀| ≤ 4 / growthRate q ^ 3 := by
      simpa only [α, α₀, show n + 2 - 1 = n + 1 by omega] using
        abs_ringRatio_sub_inv_growthRate_le hq hN
    rw [muWheel_apply, muWheel_apply, ← intervalIntegral.integral_sub hint_α hint_α₀]
    calc |∫ p in (0 : ℝ)..1, (wheelIntegrand α p - wheelIntegrand α₀ p)|
        ≤ ∫ p in (0 : ℝ)..1, |wheelIntegrand α p - wheelIntegrand α₀ p| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _p in (0 : ℝ)..1, (4 * |α - α₀|) :=
          intervalIntegral.integral_mono_on zero_le_one (hint_α.sub hint_α₀).abs
            intervalIntegrable_const fun p hp ↦ abs_wheelIntegrand_sub_le hα_mem hα₀_mem hp
      _ = 4 * |α - α₀| := by simp
      _ ≤ 4 * (4 / growthRate q ^ 3) := by linarith
      _ = 16 / growthRate q ^ 3 := by ring
  have htri := abs_sub_le
    (∫ p in (0 : ℝ)..1,
      detWheelExpectedComponents p (ringWord q (n + 2)) / (ringCount q (n + 2) : ℝ))
    (muWheel α) (muWheel α₀)
  linarith

/-- Uniform quantitative wheel approximation bound for the interior-contracted $\{3, q\}$
hyperbolic disk: for all $q \ge 7$ and $N \ge 2$, the
integrated per-boundary-vertex expected new-component count differs from
$\mu_{\mathrm{wheel}}(1 / \lambda(q))$ by at most $5 / (q - 5)^2 + 16 / \lambda(q)^3$. -/
theorem hyperbolicDisk_contractInterior_muWheel_bound
    {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    |(∫ p in (0 : ℝ)..1,
        (∫ ω, ((Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
            (occupiedSubgraph (hyperbolicDisk q N hq (by omega))
              (extendThreshold (hyperbolicDisk q N hq (by omega)) ω) p)).ConnectedComponent -
            1 : ℕ) : ℝ) ∂(uniformEdgeMeasure (hyperbolicDisk q N hq (by omega)))) /
          (ringCount q N : ℝ)) -
        muWheel (1 / growthRate q)| ≤
      5 / ((q : ℝ) - 5) ^ 2 + 16 / growthRate q ^ 3 := by
  have heq :
      (∫ p in (0 : ℝ)..1,
        (∫ ω, ((Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
            (occupiedSubgraph (hyperbolicDisk q N hq (by omega))
              (extendThreshold (hyperbolicDisk q N hq (by omega)) ω) p)).ConnectedComponent -
            1 : ℕ) : ℝ) ∂(uniformEdgeMeasure (hyperbolicDisk q N hq (by omega)))) /
          (ringCount q N : ℝ)) =
      ∫ p in (0 : ℝ)..1,
        detWheelExpectedComponents p (ringWord q N) / (ringCount q N : ℝ) := by
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    rw [hyperbolicDisk_contractInterior_expected_eq_detWheel hq (by omega) hp]
  rw [heq]
  exact abs_integral_detWheel_div_sub_muWheel_le hq hN

/-- Sharp $q = 7$ arrangement error bound on the interior-contracted hyperbolic disk
(`\label{sec:bulk}`, line 185): for all $N \ge 6$, the integrated per-boundary-vertex expected
new-component count differs from $\mu_{\mathrm{wheel}}(1 / \lambda(7))$ by strictly less than
$10^{-3}$. -/
theorem hyperbolicDisk_contractInterior_q7_muWheel_lt
    {N : ℕ} (hN : 6 ≤ N) :
    |(∫ p in (0 : ℝ)..1,
        (∫ ω, ((Nat.card (contractEdgeSubgraph (diskInteriorVerts 7 N)
            (occupiedSubgraph (hyperbolicDisk 7 N (by decide) (by omega))
              (extendThreshold (hyperbolicDisk 7 N (by decide) (by omega)) ω)
              p)).ConnectedComponent - 1 : ℕ) : ℝ)
          ∂(uniformEdgeMeasure (hyperbolicDisk 7 N (by decide) (by omega)))) /
          (ringCount 7 N : ℝ)) -
        muWheel (1 / growthRate 7)| < 1 / 1000 := by
  have heq :
      (∫ p in (0 : ℝ)..1,
        (∫ ω, ((Nat.card (contractEdgeSubgraph (diskInteriorVerts 7 N)
            (occupiedSubgraph (hyperbolicDisk 7 N (by decide) (by omega))
              (extendThreshold (hyperbolicDisk 7 N (by decide) (by omega)) ω)
              p)).ConnectedComponent - 1 : ℕ) : ℝ)
          ∂(uniformEdgeMeasure (hyperbolicDisk 7 N (by decide) (by omega)))) /
          (ringCount 7 N : ℝ)) =
      ∫ p in (0 : ℝ)..1,
        detWheelExpectedComponents p (ringWord 7 N) / (ringCount 7 N : ℝ) := by
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    rw [hyperbolicDisk_contractInterior_expected_eq_detWheel (by decide) (by omega) hp]
  rw [heq]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  exact detWheel_ringWord_q7_sub_muWheel_lt (by omega : 4 ≤ n)

/-! ### 3. Expected MST Per-Vertex Bounds and `muWheel` Corollaries -/

private lemma bettiZero_pos_hyperbolicDisk {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (u : Sym2 (HyperbolicDiskVertex q N) → ℝ) (p : ℝ) :
    1 ≤ bettiZero (hyperbolicDisk q N hq hN) u p := by
  rw [bettiZero_def]
  have : Nonempty (occupiedSubgraph (hyperbolicDisk q N hq hN) u p).ConnectedComponent :=
    ⟨(occupiedSubgraph (hyperbolicDisk q N hq hN) u p).connectedComponentMk (.inl ())⟩
  have : Finite (occupiedSubgraph (hyperbolicDisk q N hq hN) u p).ConnectedComponent :=
    Finite.of_surjective _ fun c ↦ c.exists_rep
  exact Nat.card_pos

/-- Two-sided sandwich for `expectedMSTPerVertex q N` in terms of the integrated deterministic
wheel expectation `detWheelExpectedComponents p (ringWord q N)`: contracting
the interior rings $0, \dots, N - 2$ lowers the expected MST weight per vertex by at most
$(V_N - r_N - 1) / V_N$. -/
theorem hyperbolicDisk_expectedMSTPerVertex_bounds
    {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord q N)) /
        (diskVertexCount q N : ℝ) ≤
      expectedMSTPerVertex q N hq hN ∧
    expectedMSTPerVertex q N hq hN ≤
      (∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord q N)) /
          (diskVertexCount q N : ℝ) +
        ((diskVertexCount q N - ringCount q N - 1 : ℕ) : ℝ) /
          (diskVertexCount q N : ℝ) := by
  set D := hyperbolicDisk q N hq hN
  let cInt : ℝ := ((diskVertexCount q N - ringCount q N - 1 : ℕ) : ℝ)
  let bernPoly : ℝ → ℝ := fun p ↦
    (∑ b : ↥D.G.edgeFinset → Bool, edgeBernoulliProb p b *
      (Nat.card (edgeSubgraph D.G.edgeFinset b).ConnectedComponent : ℝ)) - 1
  have hpoint : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      detWheelExpectedComponents p (ringWord q N) ≤ bernPoly p ∧
        bernPoly p ≤ detWheelExpectedComponents p (ringWord q N) + cInt := by
    intro p hp
    let K : (↥D.G.edgeFinset → ℝ) → ℝ := fun ω ↦
      ((Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
          (occupiedSubgraph D (extendThreshold D ω) p)).ConnectedComponent - 1 : ℕ) : ℝ)
    let B : (↥D.G.edgeFinset → ℝ) → ℝ := fun ω ↦
      (bettiZero D (extendThreshold D ω) p : ℝ) - 1
    have hK_eq : K = fun ω ↦
        ((Nat.card (fromIndexedEdges (contractedEndpts hq hN)
            (fun e ↦ decide (ω e ≤ p))).ConnectedComponent - 1 : ℕ) : ℝ) := by
      ext ω
      obtain ⟨iso⟩ := hyperbolicDisk_contractInterior_occupiedSubgraph_iso hq hN ω p
      dsimp only [K]
      rw [Nat.card_congr iso.connectedComponentEquiv]
      rfl
    have hK_int : Integrable K (uniformEdgeMeasure D) := by
      rw [hK_eq]
      exact integrable_pi_Icc_decide (uniformEdgeMeasure D) p
        (fun b ↦ ((Nat.card (fromIndexedEdges (contractedEndpts hq hN) b).ConnectedComponent - 1 :
          ℕ) : ℝ))
    have hB_int : Integrable B (uniformEdgeMeasure D) := integrable_bettiZero_sub_one D p
    have hK_exp : ∫ ω, K ω ∂(uniformEdgeMeasure D) =
        detWheelExpectedComponents p (ringWord q N) :=
      hyperbolicDisk_contractInterior_expected_eq_detWheel hq hN hp
    have hB_exp : ∫ ω, B ω ∂(uniformEdgeMeasure D) = bernPoly p := by
      have hsub : ∫ ω, B ω ∂(uniformEdgeMeasure D) =
          (∫ ω, (bettiZero D (extendThreshold D ω) p : ℝ) ∂(uniformEdgeMeasure D)) - 1 := by
        have h1 : Integrable (fun _ : ↥D.G.edgeFinset → ℝ ↦ (1 : ℝ)) (uniformEdgeMeasure D) :=
          integrable_const 1
        have h0 : Integrable (fun ω ↦ (bettiZero D (extendThreshold D ω) p : ℝ))
            (uniformEdgeMeasure D) :=
          (hB_int.add h1).congr (Filter.Eventually.of_forall fun ω ↦ by
            simp only [Pi.add_apply, B, sub_add_cancel])
        rw [show B = fun ω ↦ (bettiZero D (extendThreshold D ω) p : ℝ) - 1 from rfl,
          integral_sub h0 h1, MeasureTheory.integral_const, probReal_univ, one_smul]
      rw [hsub, expected_bettiZero_eq_bernoulli_sum D hp]
    have hle1 : ∀ ω, K ω ≤ B ω := by
      intro ω
      have hb := (hyperbolicDisk_contractInterior_bettiZero_bounds hq hN
        (extendThreshold D ω) p).1
      have hpos : 1 ≤ bettiZero D (extendThreshold D ω) p :=
        bettiZero_pos_hyperbolicDisk hq hN (extendThreshold D ω) p
      have hcast : ((bettiZero D (extendThreshold D ω) p - 1 : ℕ) : ℝ) = B ω := by
        dsimp only [B]
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [← hcast]
      dsimp only [K]
      exact_mod_cast hb
    have hle2 : ∀ ω, B ω ≤ K ω + cInt := by
      intro ω
      have hb := hyperbolicDisk_contractInterior_bettiZero_bounds hq hN (extendThreshold D ω) p
      have hpos : 1 ≤ bettiZero D (extendThreshold D ω) p :=
        bettiZero_pos_hyperbolicDisk hq hN (extendThreshold D ω) p
      have hb2 :
          (bettiZero D (extendThreshold D ω) p - 1) -
            (Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
              (occupiedSubgraph D (extendThreshold D ω) p)).ConnectedComponent - 1) ≤
            diskVertexCount q N - ringCount q N - 1 := hb.2
      have hnat : bettiZero D (extendThreshold D ω) p - 1 ≤
          (Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
            (occupiedSubgraph D (extendThreshold D ω) p)).ConnectedComponent - 1) +
            (diskVertexCount q N - ringCount q N - 1) := by omega
      have hcast : ((bettiZero D (extendThreshold D ω) p - 1 : ℕ) : ℝ) = B ω := by
        dsimp only [B]
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [← hcast]
      dsimp only [K, cInt]
      exact_mod_cast hnat
    refine ⟨?_, ?_⟩
    · rw [← hK_exp, ← hB_exp]
      exact integral_mono hK_int hB_int hle1
    · have hadd : ∫ ω, (K ω + cInt) ∂(uniformEdgeMeasure D) =
          detWheelExpectedComponents p (ringWord q N) + cInt := by
        rw [integral_add hK_int (integrable_const cInt), hK_exp, MeasureTheory.integral_const,
          probReal_univ, one_smul]
      rw [← hB_exp, ← hadd]
      exact integral_mono hB_int (hK_int.add (integrable_const cInt)) hle2
  have hcont_bern : Continuous bernPoly := by
    have hbp : ∀ b : ↥D.G.edgeFinset → Bool, Continuous (fun p : ℝ ↦ edgeBernoulliProb p b) := by
      intro b
      rw [show (fun p : ℝ ↦ edgeBernoulliProb p b) =
          fun p ↦ ∏ e : ↥D.G.edgeFinset, if b e then p else 1 - p from
        funext fun p ↦ edgeBernoulliProb_def p b]
      have hprod : ∀ s : Finset ↥D.G.edgeFinset,
          Continuous (fun p : ℝ ↦ ∏ e ∈ s, if b e then p else 1 - p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact continuous_const
        | insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          refine Continuous.mul ?_ ih
          cases b a
          · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
          · simp only [↓reduceIte]; fun_prop
      exact hprod Finset.univ
    have hsum : ∀ s : Finset (↥D.G.edgeFinset → Bool),
        Continuous (fun p : ℝ ↦ ∑ b ∈ s, edgeBernoulliProb p b *
          (Nat.card (edgeSubgraph D.G.edgeFinset b).ConnectedComponent : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hbp a).mul continuous_const).add ih
    exact (hsum Finset.univ).sub continuous_const
  have hint_det : IntervalIntegrable
      (fun p : ℝ ↦ detWheelExpectedComponents p (ringWord q N)) volume 0 1 :=
    (continuous_detWheelExpectedComponents (ringWord q N)).intervalIntegrable 0 1
  have hint_bern : IntervalIntegrable bernPoly volume 0 1 := hcont_bern.intervalIntegrable 0 1
  have hmst_eq :
      ∫ ω, mstWeight D (extendThreshold D ω) ∂(uniformEdgeMeasure D) =
        ∫ p in (0 : ℝ)..1, bernPoly p := by
    rw [expected_mstWeight_eq_integral_expected_bettiZero D]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    rw [expected_bettiZero_eq_bernoulli_sum D hp]
  have hint_lo :
      ∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord q N) ≤
        ∫ p in (0 : ℝ)..1, bernPoly p :=
    intervalIntegral.integral_mono_on zero_le_one hint_det hint_bern fun p hp ↦ (hpoint p hp).1
  have hint_hi :
      ∫ p in (0 : ℝ)..1, bernPoly p ≤
        (∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord q N)) + cInt := by
    calc ∫ p in (0 : ℝ)..1, bernPoly p
        ≤ ∫ p in (0 : ℝ)..1, (detWheelExpectedComponents p (ringWord q N) + cInt) :=
          intervalIntegral.integral_mono_on zero_le_one hint_bern
            (hint_det.add intervalIntegrable_const) fun p hp ↦ (hpoint p hp).2
      _ = (∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord q N)) + cInt := by
          rw [intervalIntegral.integral_add hint_det intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, one_smul]
  have hV_nonneg : (0 : ℝ) ≤ (diskVertexCount q N : ℝ) := Nat.cast_nonneg _
  rw [expectedMSTPerVertex_def, card_hyperbolicDiskVertex, hmst_eq]
  refine ⟨div_le_div_of_nonneg_right hint_lo hV_nonneg, ?_⟩
  rw [← add_div]
  exact div_le_div_of_nonneg_right hint_hi hV_nonneg

/-- Quantitative `muWheel` lower bound on `expectedMSTPerVertex q N` for all $q \ge 7$ and
$N \ge 2$. -/
theorem hyperbolicDisk_expectedMSTPerVertex_ge_muWheel
    {q N : ℕ} (hq : 7 ≤ q) (hN : 2 ≤ N) :
    ((ringCount q N : ℝ) / (diskVertexCount q N : ℝ)) *
        (muWheel (1 / growthRate q) - (5 / ((q : ℝ) - 5) ^ 2 + 16 / growthRate q ^ 3)) ≤
      expectedMSTPerVertex q N hq (by omega) := by
  have hr_pos : (0 : ℝ) < (ringCount q N : ℝ) := by exact_mod_cast ringCount_pos hq N
  have hV_nonneg : (0 : ℝ) ≤ (diskVertexCount q N : ℝ) := Nat.cast_nonneg _
  have habs := abs_integral_detWheel_div_sub_muWheel_le hq hN
  rw [intervalIntegral.integral_div, abs_le] at habs
  have hwheel :
      muWheel (1 / growthRate q) - (5 / ((q : ℝ) - 5) ^ 2 + 16 / growthRate q ^ 3) ≤
        (∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord q N)) /
          (ringCount q N : ℝ) := by
    linarith [habs.1]
  have hmul := mul_le_mul_of_nonneg_left hwheel (div_nonneg hr_pos.le hV_nonneg)
  have hcancel :
      ((ringCount q N : ℝ) / (diskVertexCount q N : ℝ)) *
          ((∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord q N)) /
            (ringCount q N : ℝ)) =
        (∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord q N)) /
          (diskVertexCount q N : ℝ) := by
    field_simp [hr_pos.ne']
  rw [hcancel] at hmul
  exact hmul.trans (hyperbolicDisk_expectedMSTPerVertex_bounds hq (by omega)).1

/-- Strict $q = 7$ lower bound on `expectedMSTPerVertex 7 N` from the $< 10^{-3}$ arrangement
bound (`\label{sec:bulk}`, line 185): for all $N \ge 6$,
$(r_N / V_N)(\mu_{\mathrm{wheel}}(1 / \lambda(7)) - 10^{-3}) <
  \mathrm{expectedMSTPerVertex}(7, N)$. -/
theorem hyperbolicDisk_expectedMSTPerVertex_q7_gt
    {N : ℕ} (hN : 6 ≤ N) :
    ((ringCount 7 N : ℝ) / (diskVertexCount 7 N : ℝ)) *
        (muWheel (1 / growthRate 7) - 1 / 1000) <
      expectedMSTPerVertex 7 N (by decide) (by omega) := by
  have hr_pos : (0 : ℝ) < (ringCount 7 N : ℝ) := by exact_mod_cast ringCount_pos (by decide) N
  have hV_pos : (0 : ℝ) < (diskVertexCount 7 N : ℝ) := by
    rw [diskVertexCount_def]; positivity
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have habs := detWheel_ringWord_q7_sub_muWheel_lt (n := n) (by omega : 4 ≤ n)
  rw [intervalIntegral.integral_div, abs_lt] at habs
  have hwheel :
      muWheel (1 / growthRate 7) - 1 / 1000 <
        (∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord 7 (n + 2))) /
          (ringCount 7 (n + 2) : ℝ) := by
    linarith [habs.1]
  have hmul := mul_lt_mul_of_pos_left hwheel (div_pos hr_pos hV_pos)
  have hcancel :
      ((ringCount 7 (n + 2) : ℝ) / (diskVertexCount 7 (n + 2) : ℝ)) *
          ((∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord 7 (n + 2))) /
            (ringCount 7 (n + 2) : ℝ)) =
        (∫ p in (0 : ℝ)..1, detWheelExpectedComponents p (ringWord 7 (n + 2))) /
          (diskVertexCount 7 (n + 2) : ℝ) := by
    field_simp [hr_pos.ne']
  rw [hcancel] at hmul
  exact hmul.trans_le (hyperbolicDisk_expectedMSTPerVertex_bounds (by decide) (by omega)).1

end Papers.arxiv_2609_30347
