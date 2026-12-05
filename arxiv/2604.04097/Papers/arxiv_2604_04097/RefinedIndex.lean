module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.GridBasics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Refined Index and the Gärtner–Morris–Rüst Bijection

This module formalizes the refined index $\mathrm{rf}$ and Lemma 1 (Theorem 2 of
Gärtner–Morris–Rüst 2008) from Section 1 (lines 98–102) of
Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.rfCoord`, `Papers.arxiv_2604_04097.rf`,
  `Papers.arxiv_2604_04097.rfTarget`: refined index $\mathrm{rf}(v)$ and its target box.
* `Papers.arxiv_2604_04097.IsUSO.bijOn_rf`: **Lemma 1**, proving that the refined index of
  any USO is a bijection onto $[|S_1|-1]_0 \times \cdots \times [|S_r|-1]_0$.
* `Papers.arxiv_2604_04097.IsUSO.existsUnique_isSourceIn`,
  `Papers.arxiv_2604_04097.isUSO_iff_forall_existsUnique_isSourceIn`: source uniqueness
  characterization of USOs.
* `Papers.arxiv_2604_04097.eq_of_isUSO_of_rf_eq`: uniqueness of a USO from its refined index.

## Source correspondence

* Section 1, lines 83 and 98–102: `rfCoord`, `rf`, `rfTarget`,
  `IsUSO.bijOn_rf`, `IsUSO.existsUnique_isSourceIn`, `eq_of_isUSO_of_rf_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open scoped Finset

/-! ### 4. Refined index and the Gärtner–Morris–Rüst bijection -/

section RefinedIndex

variable {r : ℕ}

/-- The out-degree $\mathrm{rf}_i(v)$ of vertex $v$ in dimension $i$ within subgrid $S$: the
number of values $c \in S_i$ such that $v \to v[i \mapsto c]$ in $O$. -/
noncomputable def rfCoord (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) : ℕ := by
  classical
  exact #{c ∈ S.blocks i | O.arc v (Function.update v i c)}

theorem rfCoord_def (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) [DecidablePred fun c ↦ O.arc v (Function.update v i c)] :
    rfCoord O S v i = #{c ∈ S.blocks i | O.arc v (Function.update v i c)} := by
  unfold rfCoord
  congr 1
  exact Finset.filter_congr_decidable (S.blocks i) _ _

/-- The refined index $\mathrm{rf}(v) = (\mathrm{rf}_1(v), \ldots, \mathrm{rf}_r(v))$ of vertex
$v$ in subgrid $S$. -/
noncomputable def rf (O : GridOrientation r) (S : Subgrid r) (v : Fin r → ℕ) : Fin r → ℕ :=
  fun i ↦ rfCoord O S v i

theorem rf_def (O : GridOrientation r) (S : Subgrid r) (v : Fin r → ℕ) :
    rf O S v = fun i ↦ rfCoord O S v i := rfl

@[simp, grind =]
theorem rf_apply (O : GridOrientation r) (S : Subgrid r) (v : Fin r → ℕ) (i : Fin r) :
    rf O S v i = rfCoord O S v i := rfl

/-- The target box $[|S_1| - 1]_0 \times \cdots \times [|S_r| - 1]_0$ for the refined index on
subgrid $S$. -/
def rfTarget (S : Subgrid r) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range #(S.blocks i)

theorem rfTarget_def (S : Subgrid r) :
    rfTarget S = Fintype.piFinset fun i ↦ Finset.range #(S.blocks i) := rfl

@[simp, grind =]
theorem mem_rfTarget {S : Subgrid r} {a : Fin r → ℕ} :
    a ∈ rfTarget S ↔ ∀ i : Fin r, a i < #(S.blocks i) := by simp [rfTarget]

/-- The target box `rfTarget S` has the same cardinality as `S.verts`. -/
theorem card_rfTarget (S : Subgrid r) : #(rfTarget S) = #S.verts := by
  simp [rfTarget, Subgrid.card_verts]

private noncomputable def outSet (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) : Finset ℕ := by
  classical exact {c ∈ S.blocks i | O.arc v (Function.update v i c)}

private noncomputable def inSet (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) : Finset ℕ := by
  classical exact {c ∈ S.blocks i | O.arc (Function.update v i c) v}

private lemma card_outSet (O : GridOrientation r) (S : Subgrid r) (v : Fin r → ℕ) (i : Fin r) :
    #(outSet O S v i) = rfCoord O S v i := rfl

private lemma self_notMem_outSet (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) : v i ∉ outSet O S v i := by
  classical simp [outSet]

private lemma self_notMem_inSet (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) : v i ∉ inSet O S v i := by
  classical simp [inSet]

private lemma disjoint_inSet_outSet (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) : Disjoint (inSet O S v i) (outSet O S v i) := by
  classical
  rw [Finset.disjoint_left]
  intro c hcin hcout
  simp only [inSet, outSet, Finset.mem_filter] at hcin hcout
  exact O.arc_asymm hcout.2 hcin.2

private lemma inSet_union_outSet (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) :
    inSet O S v i ∪ outSet O S v i = (S.blocks i).erase (v i) := by
  classical
  ext c
  simp only [inSet, outSet, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · rintro (⟨hc, harc⟩ | ⟨hc, harc⟩) <;>
      refine ⟨fun hEq ↦ by subst hEq; simp at harc, hc⟩
  · rintro ⟨hne, hc⟩
    rcases O.arc_total (adjInDim_update_right hne.symm).gridAdj with huv | hvu
    · exact Or.inr ⟨hc, huv⟩
    · exact Or.inl ⟨hc, hvu⟩

private lemma card_inSet_add_rfCoord (O : GridOrientation r) {S : Subgrid r}
    {v : Fin r → ℕ} (hv : v ∈ S.verts) (i : Fin r) :
    #(inSet O S v i) + rfCoord O S v i = #(S.blocks i) - 1 := by
  classical
  rw [← card_outSet, ← Finset.card_union_of_disjoint (disjoint_inSet_outSet O S v i),
    inSet_union_outSet, Finset.card_erase_of_mem (Subgrid.mem_verts.mp hv i)]

@[simp]
theorem rfCoord_reverse (O : GridOrientation r) {S : Subgrid r}
    {v : Fin r → ℕ} (hv : v ∈ S.verts) (i : Fin r) :
    rfCoord O.reverse S v i = #(S.blocks i) - 1 - rfCoord O S v i := by
  have h := card_inSet_add_rfCoord O hv i
  have heq : rfCoord O.reverse S v i = #(inSet O S v i) := rfl
  omega

/-- For every vertex $v \in S$, each coordinate of its refined index satisfies
$\mathrm{rf}_i(v) \le |S_i| - 1$. -/
theorem rfCoord_le_pred (O : GridOrientation r) {S : Subgrid r}
    {v : Fin r → ℕ} (hv : v ∈ S.verts) (i : Fin r) :
    rfCoord O S v i ≤ #(S.blocks i) - 1 := by
  have h := card_inSet_add_rfCoord O hv i; omega

/-- For every vertex $v \in S$, each coordinate of its refined index satisfies
$\mathrm{rf}_i(v) < |S_i|$. -/
theorem rfCoord_lt_card (O : GridOrientation r) {S : Subgrid r}
    {v : Fin r → ℕ} (hv : v ∈ S.verts) (i : Fin r) :
    rfCoord O S v i < #(S.blocks i) := by
  have hle := rfCoord_le_pred O hv i; have hpos := S.card_blocks_pos i; omega

/-- The refined index maps `S.verts` into `rfTarget S`. -/
theorem rf_mem_rfTarget {O : GridOrientation r} {S : Subgrid r}
    {v : Fin r → ℕ} (hv : v ∈ S.verts) : rf O S v ∈ rfTarget S :=
  mem_rfTarget.mpr (rfCoord_lt_card O hv)

/-- A vertex $v \in S$ is a sink in $S$ if and only if all of its coordinate updates within $S$
have no outgoing arc from $v$. -/
theorem isSinkIn_iff_forall_update_not_arc {O : GridOrientation r} {S : Subgrid r}
    {v : Fin r → ℕ} (hv : v ∈ S.verts) :
    IsSinkIn O S v ↔ ∀ i : Fin r, ∀ c ∈ S.blocks i, ¬O.arc v (Function.update v i c) := by
  rw [isSinkIn_iff_forall_not_arc]
  refine ⟨fun ⟨_, h⟩ i c hc ↦ h (Function.update v i c) ?_, fun h ↦ ⟨hv, fun w hw hvw ↦ ?_⟩⟩
  · rw [Subgrid.mem_verts]
    intro j
    obtain rfl | hji := eq_or_ne j i
    · simpa using hc
    · simpa [hji] using Subgrid.mem_verts.mp hv j
  · rcases O.arc_gridAdj hvw with ⟨i, hi⟩
    rw [hi.eq_update] at hvw
    exact h i (w i) (Subgrid.mem_verts.mp hw i) hvw

/-- A vertex $v \in S$ is a sink in $S$ if and only if its refined index is the zero vector. -/
theorem isSinkIn_iff_rf_eq_zero {O : GridOrientation r} {S : Subgrid r}
    {v : Fin r → ℕ} (hv : v ∈ S.verts) : IsSinkIn O S v ↔ rf O S v = 0 := by
  classical
  rw [isSinkIn_iff_forall_update_not_arc hv, funext_iff]
  refine ⟨fun h i ↦ ?_, fun h i c hc harc ↦ ?_⟩
  · change #(outSet O S v i) = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    simp only [outSet, Finset.mem_filter] at hc
    exact h i c hc.1 hc.2
  · have hi : #(outSet O S v i) = 0 := h i
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hi
    exact hi c (by simp [outSet, hc, harc])

/-- A vertex $v \in S$ is a source in $S$ if and only if its refined index equals
$(|S_1| - 1, \ldots, |S_r| - 1)$. -/
theorem isSourceIn_iff_rf_eq_pred {O : GridOrientation r} {S : Subgrid r}
    {v : Fin r → ℕ} (hv : v ∈ S.verts) :
    IsSourceIn O S v ↔ rf O S v = fun i ↦ #(S.blocks i) - 1 := by
  rw [← isSinkIn_reverse, isSinkIn_iff_rf_eq_zero hv, funext_iff, funext_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi : rfCoord O.reverse S v i = 0 := h i
    rw [rfCoord_reverse O hv i] at hi
    have hle := rfCoord_le_pred O hv i
    change rfCoord O S v i = #(S.blocks i) - 1
    omega
  · have hi : rfCoord O S v i = #(S.blocks i) - 1 := h i
    change rfCoord O.reverse S v i = 0
    rw [rfCoord_reverse O hv i, hi, Nat.sub_self]

private lemma sum_range_choose (n m : ℕ) :
    ∑ k ∈ Finset.range n, Nat.choose k m = Nat.choose n (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]

private lemma sum_rfTarget_prod_choose (S : Subgrid r) (b : Fin r → ℕ) :
    ∑ a ∈ rfTarget S, ∏ i : Fin r, Nat.choose (a i) (b i) =
      ∏ i : Fin r, Nat.choose #(S.blocks i) (b i + 1) := by
  unfold rfTarget
  rw [← Finset.prod_univ_sum (fun i ↦ Finset.range #(S.blocks i))
    (fun i k ↦ Nat.choose k (b i))]
  exact Finset.prod_congr rfl fun i _ ↦ sum_range_choose #(S.blocks i) (b i)

private def blocksOfSize (S : Subgrid r) (b : Fin r → ℕ) : Finset (Fin r → Finset ℕ) :=
  Fintype.piFinset fun i ↦ (S.blocks i).powersetCard (b i + 1)

private lemma mem_blocksOfSize {S : Subgrid r} {b : Fin r → ℕ} {B : Fin r → Finset ℕ} :
    B ∈ blocksOfSize S b ↔ ∀ i : Fin r, B i ⊆ S.blocks i ∧ #(B i) = b i + 1 := by
  simp [blocksOfSize, Finset.mem_powersetCard]

private lemma card_blocksOfSize (S : Subgrid r) (b : Fin r → ℕ) :
    #(blocksOfSize S b) = ∏ i : Fin r, Nat.choose #(S.blocks i) (b i + 1) := by
  simp [blocksOfSize, Fintype.card_piFinset, Finset.card_powersetCard]

private def subgridOfBlocks {S : Subgrid r} {b : Fin r → ℕ}
    (B : Fin r → Finset ℕ) (hB : B ∈ blocksOfSize S b) : Subgrid r where
  blocks := B
  nonempty i := by
    have hcard : #(B i) = b i + 1 := (mem_blocksOfSize.mp hB i).2
    exact Finset.card_pos.mp (by omega)

private lemma subgridOfBlocks_le {S : Subgrid r} {b : Fin r → ℕ}
    (B : Fin r → Finset ℕ) (hB : B ∈ blocksOfSize S b) : subgridOfBlocks B hB ≤ S :=
  fun i ↦ (mem_blocksOfSize.mp hB i).1

private noncomputable def validCoordBlocks (O : GridOrientation r) (S : Subgrid r)
    (v : Fin r → ℕ) (i : Fin r) (m : ℕ) : Finset (Finset ℕ) := by
  classical
  exact {X ∈ (S.blocks i).powersetCard (m + 1) |
    v i ∈ X ∧ ∀ c ∈ X, ¬O.arc v (Function.update v i c)}

private noncomputable def validSubgridBlocks (O : GridOrientation r) (S : Subgrid r)
    (b : Fin r → ℕ) (v : Fin r → ℕ) : Finset (Fin r → Finset ℕ) := by
  classical
  exact {B ∈ blocksOfSize S b |
    (∀ i : Fin r, v i ∈ B i) ∧ ∀ i : Fin r, ∀ c ∈ B i, ¬O.arc v (Function.update v i c)}

private lemma card_validCoordBlocks (O : GridOrientation r) (S : Subgrid r)
    {v : Fin r → ℕ} (hv : v ∈ S.verts) (i : Fin r) (m : ℕ) :
    #(validCoordBlocks O S v i m) = Nat.choose #(inSet O S v i) m := by
  classical
  have hvi : v i ∈ S.blocks i := Subgrid.mem_verts.mp hv i
  rw [← Finset.card_powersetCard m (inSet O S v i)]
  refine Finset.card_bij (fun X _ ↦ X.erase (v i)) ?_ ?_ ?_
  · intro X hX
    simp only [validCoordBlocks, Finset.mem_filter, Finset.mem_powersetCard] at hX ⊢
    rcases hX with ⟨⟨hXsub, hXcard⟩, hviX, hXarc⟩
    refine ⟨fun c hc ↦ ?_, by rw [Finset.card_erase_of_mem hviX, hXcard, Nat.add_sub_cancel]⟩
    simp only [Finset.mem_erase] at hc
    simp only [inSet, Finset.mem_filter]
    exact ⟨hXsub hc.2,
      (O.not_arc_iff_arc (adjInDim_update_right hc.1.symm).gridAdj).mp (hXarc c hc.2)⟩
  · intro X₁ hX₁ X₂ hX₂ hEq
    simp only [validCoordBlocks, Finset.mem_filter] at hX₁ hX₂
    rw [← Finset.insert_erase hX₁.2.1, ← Finset.insert_erase hX₂.2.1, hEq]
  · intro Y hY
    simp only [Finset.mem_powersetCard] at hY
    rcases hY with ⟨hYsub, hYcard⟩
    have hvnotY : v i ∉ Y := fun hmem ↦ self_notMem_inSet O S v i (hYsub hmem)
    refine ⟨insert (v i) Y, ?_, Finset.erase_insert hvnotY⟩
    simp only [validCoordBlocks, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, by rw [Finset.card_insert_of_notMem hvnotY, hYcard]⟩,
      Finset.mem_insert_self (v i) Y, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcY
      · exact hvi
      · exact (Finset.mem_filter.mp (hYsub hcY)).1
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcY
      · simp
      · exact O.arc_asymm (Finset.mem_filter.mp (hYsub hcY)).2

private lemma card_validSubgridBlocks (O : GridOrientation r) (S : Subgrid r)
    (b : Fin r → ℕ) {v : Fin r → ℕ} (hv : v ∈ S.verts) :
    #(validSubgridBlocks O S b v) = ∏ i : Fin r, Nat.choose #(inSet O S v i) (b i) := by
  classical
  have hEq : validSubgridBlocks O S b v =
      Fintype.piFinset (fun i ↦ validCoordBlocks O S v i (b i)) := by
    ext B
    simp only [validSubgridBlocks, validCoordBlocks, Finset.mem_filter, blocksOfSize,
      Fintype.mem_piFinset]
    exact ⟨fun ⟨hB, hvB, harc⟩ i ↦ ⟨hB i, hvB i, harc i⟩,
      fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩⟩
  rw [hEq, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ card_validCoordBlocks O S hv i (b i)

private lemma uso_sum_prod_choose_inSet {O : GridOrientation r} {S₀ S : Subgrid r}
    (hO : IsUSO O S₀) (hS : S ≤ S₀) (b : Fin r → ℕ) :
    ∑ v ∈ S.verts, ∏ i : Fin r, Nat.choose #(inSet O S v i) (b i) =
      ∏ i : Fin r, Nat.choose #(S.blocks i) (b i + 1) := by
  classical
  let P (v : Fin r → ℕ) (B : Fin r → Finset ℕ) : Prop :=
    (∀ i : Fin r, v i ∈ B i) ∧ ∀ i : Fin r, ∀ c ∈ B i, ¬O.arc v (Function.update v i c)
  have hP_iff : ∀ {B : Fin r → Finset ℕ} (hB : B ∈ blocksOfSize S b) (v : Fin r → ℕ),
      P v B ↔ IsSinkIn O (subgridOfBlocks B hB) v := fun hB v ↦
    ⟨fun ⟨hvB, harc⟩ ↦
      (isSinkIn_iff_forall_update_not_arc (Subgrid.mem_verts.mpr hvB)).mpr harc,
     fun hsink ↦ ⟨Subgrid.mem_verts.mp hsink.1,
      (isSinkIn_iff_forall_update_not_arc hsink.1).mp hsink⟩⟩
  rw [Finset.sum_congr rfl (fun v hv ↦ (card_validSubgridBlocks O S b hv).symm),
    ← card_blocksOfSize S b]
  symm
  rw [Finset.card_eq_sum_ones]
  have h1 : ∀ B ∈ blocksOfSize S b, (1 : ℕ) = #({v ∈ S.verts | P v B}) := by
    intro B hB
    rcases hO (subgridOfBlocks B hB) ((subgridOfBlocks_le B hB).trans hS) with ⟨v₀, hv₀, hv₀_uniq⟩
    have hv₀S : v₀ ∈ S.verts := Subgrid.verts_mono (subgridOfBlocks_le B hB) hv₀.1
    have hset : {v ∈ S.verts | P v B} = {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hPv⟩ ↦ hv₀_uniq v ((hP_iff hB v).mp hPv),
        fun hEq ↦ hEq ▸ ⟨hv₀S, (hP_iff hB v₀).mpr hv₀⟩⟩
    rw [hset, Finset.card_singleton]
  rw [Finset.sum_congr rfl h1]
  simp only [validSubgridBlocks, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- **Gärtner–Morris–Rüst Refined Index Theorem** (`\label{lemma:usoIffRifBij}`, Theorem 2 in
Gärtner–Morris–Rüst 2008): for any unique sink orientation $O$ on $S_0$ and any subgrid
$S \le S_0$, the refined index $\mathrm{rf}(O, S)$ is a bijection from $S.\mathrm{verts}$ onto
$[|S_1| - 1]_0 \times \cdots \times [|S_r| - 1]_0$. -/
theorem IsUSO.bijOn_rf {O : GridOrientation r} {S₀ S : Subgrid r}
    (hO : IsUSO O S₀) (hS : S ≤ S₀) :
    Set.BijOn (rf O S) (S.verts : Set (Fin r → ℕ)) (rfTarget S : Set (Fin r → ℕ)) := by
  classical
  let inVec (v : Fin r → ℕ) : Fin r → ℕ := fun i ↦ #(inSet O S v i)
  have hinVec_mem : ∀ v ∈ S.verts, inVec v ∈ rfTarget S := fun v hv ↦
    mem_rfTarget.mpr fun i ↦ by
      have h := card_inSet_add_rfCoord O hv i
      have hpos := S.card_blocks_pos i
      change #(inSet O S v i) < #(S.blocks i)
      omega
  let fiberCount (a : Fin r → ℕ) : ℕ := #({v ∈ S.verts | inVec v = a})
  have hsum_eq : ∀ b : Fin r → ℕ,
      ∑ a ∈ rfTarget S, fiberCount a * ∏ i : Fin r, Nat.choose (a i) (b i) =
        ∑ a ∈ rfTarget S, ∏ i : Fin r, Nat.choose (a i) (b i) := by
    intro b
    rw [sum_rfTarget_prod_choose S b, ← uso_sum_prod_choose_inSet hO hS b,
      ← Finset.sum_fiberwise_of_maps_to (s := S.verts) (t := rfTarget S) (g := inVec) hinVec_mem
        (fun v ↦ ∏ i : Fin r, Nat.choose (inVec v i) (b i))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hconst :
        ∑ v ∈ S.verts with inVec v = a, ∏ i : Fin r, Nat.choose (inVec v i) (b i) =
          ∑ _v ∈ S.verts with inVec _v = a, ∏ i : Fin r, Nat.choose (a i) (b i) :=
      Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  let N : ℕ := ∑ i : Fin r, #(S.blocks i)
  have hsum_le_N : ∀ a ∈ rfTarget S, ∑ i : Fin r, a i ≤ N := fun a ha ↦
    Finset.sum_le_sum fun i _ ↦ le_of_lt (mem_rfTarget.mp ha i)
  have hfiber_one : ∀ n : ℕ, ∀ b ∈ rfTarget S, N - ∑ i : Fin r, b i ≤ n → fiberCount b = 1 := by
    intro n
    induction n with
    | zero =>
      intro b hb hle
      have hsum_b := hsum_le_N b hb
      by_cases hr : r = 0
      · subst hr
        have hverts_card : #S.verts = 1 := by rw [Subgrid.card_verts]; simp
        have hfilt : {v ∈ S.verts | inVec v = b} = S.verts := by
          ext v
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact fun _ ↦ funext fun i ↦ Fin.elim0 i
        change #({v ∈ S.verts | inVec v = b}) = 1
        rw [hfilt, hverts_card]
      · have h0 : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
        have hlt : ∑ i : Fin r, b i < N :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ mem_rfTarget.mp hb i
        omega
    | succ n ih =>
      intro b hb hle
      have htail :
          ∑ a ∈ (rfTarget S).erase b, fiberCount a * ∏ i : Fin r, Nat.choose (a i) (b i) =
            ∑ a ∈ (rfTarget S).erase b, ∏ i : Fin r, Nat.choose (a i) (b i) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp only [Finset.mem_erase] at ha
        by_cases hprod : (∏ i : Fin r, Nat.choose (a i) (b i)) = 0
        · simp [hprod]
        · have hle_ab : ∀ i : Fin r, b i ≤ a i := fun i ↦ by
            by_contra hlt
            push Not at hlt
            exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hlt))
          have hex : ∃ i : Fin r, b i < a i := by
            by_contra hall
            push Not at hall
            exact ha.1 (funext fun i ↦ le_antisymm (hall i) (hle_ab i))
          rcases hex with ⟨i₀, hi₀⟩
          have hsum_lt : ∑ i : Fin r, b i < ∑ i : Fin r, a i :=
            Finset.sum_lt_sum (fun i _ ↦ hle_ab i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
          have hsum_a := hsum_le_N a ha.2
          have hfa : fiberCount a = 1 := ih a ha.2 (by omega)
          simp [hfa]
      have hsplitL := Finset.add_sum_erase (rfTarget S)
        (fun a ↦ fiberCount a * ∏ i : Fin r, Nat.choose (a i) (b i)) hb
      have hsplitR := Finset.add_sum_erase (rfTarget S)
        (fun a ↦ ∏ i : Fin r, Nat.choose (a i) (b i)) hb
      have hdiag : (∏ i : Fin r, Nat.choose (b i) (b i)) = 1 := by simp [Nat.choose_self]
      have htot := hsum_eq b
      rw [← hsplitL, ← hsplitR, htail, hdiag, mul_one] at htot
      exact Nat.add_right_cancel htot
  refine ⟨fun _ hv ↦ rf_mem_rfTarget hv, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ hEq
    have hinEq : inVec v₁ = inVec v₂ := funext fun i ↦ by
      have h₁ := card_inSet_add_rfCoord O hv₁ i
      have h₂ := card_inSet_add_rfCoord O hv₂ i
      have hrf : rfCoord O S v₁ i = rfCoord O S v₂ i := congrFun hEq i
      change #(inSet O S v₁ i) = #(inSet O S v₂ i)
      omega
    have hcard1 : #({v ∈ S.verts | inVec v = inVec v₁}) ≤ 1 :=
      le_of_eq (hfiber_one (N - ∑ i : Fin r, inVec v₁ i) (inVec v₁) (hinVec_mem v₁ hv₁) le_rfl)
    exact Finset.card_le_one.mp hcard1
      v₁ (Finset.mem_filter.mpr ⟨hv₁, rfl⟩) v₂ (Finset.mem_filter.mpr ⟨hv₂, hinEq.symm⟩)
  · intro k hk
    let a : Fin r → ℕ := fun i ↦ #(S.blocks i) - 1 - k i
    have ha : a ∈ rfTarget S := mem_rfTarget.mpr fun i ↦ by
      have hpos := S.card_blocks_pos i
      change #(S.blocks i) - 1 - k i < #(S.blocks i)
      omega
    rcases Finset.card_eq_one.mp (hfiber_one (N - ∑ i : Fin r, a i) a ha le_rfl) with ⟨v, hv⟩
    have hv_mem : v ∈ {v ∈ S.verts | inVec v = a} := by simp [hv]
    simp only [Finset.mem_filter] at hv_mem
    refine ⟨v, hv_mem.1, funext fun i ↦ ?_⟩
    have hadd := card_inSet_add_rfCoord O hv_mem.1 i
    have hin : #(inSet O S v i) = #(S.blocks i) - 1 - k i := congrFun hv_mem.2 i
    have hk_lt : k i < #(S.blocks i) := mem_rfTarget.mp hk i
    change rfCoord O S v i = k i
    omega

/-- **Theorem 1 of Gärtner–Morris–Rüst 2008** (Section 1, line 83): in a unique sink orientation
$O$ on $S_0$, every subgrid $S \le S_0$ contains a unique source. -/
theorem IsUSO.existsUnique_isSourceIn {O : GridOrientation r} {S₀ S : Subgrid r}
    (hO : IsUSO O S₀) (hS : S ≤ S₀) : ∃! v, IsSourceIn O S v := by
  have hbij := hO.bijOn_rf hS
  let topVec : Fin r → ℕ := fun i ↦ #(S.blocks i) - 1
  have htop : topVec ∈ rfTarget S := mem_rfTarget.mpr fun i ↦ by
    have hpos := S.card_blocks_pos i
    change #(S.blocks i) - 1 < #(S.blocks i)
    omega
  rcases hbij.2.2 htop with ⟨v, hvS, hv_eq⟩
  refine ⟨v, (isSourceIn_iff_rf_eq_pred hvS).mpr hv_eq, fun w hw ↦ ?_⟩
  exact hbij.2.1 hw.1 hvS (((isSourceIn_iff_rf_eq_pred hw.1).mp hw).trans hv_eq.symm)

/-- Reversing all arcs of a unique sink orientation yields a unique sink orientation. -/
theorem IsUSO.reverse {O : GridOrientation r} {S₀ : Subgrid r}
    (hO : IsUSO O S₀) : IsUSO O.reverse S₀ :=
  fun _ hS ↦ hO.existsUnique_isSourceIn hS

@[simp]
theorem isUSO_reverse {O : GridOrientation r} {S₀ : Subgrid r} :
    IsUSO O.reverse S₀ ↔ IsUSO O S₀ :=
  ⟨fun h ↦ h.reverse, fun h ↦ h.reverse⟩

/-- A grid orientation is a unique sink orientation on $S_0$ if and only if every subgrid
$S \le S_0$ contains a unique source. -/
theorem isUSO_iff_forall_existsUnique_isSourceIn {O : GridOrientation r} {S₀ : Subgrid r} :
    IsUSO O S₀ ↔ ∀ S ≤ S₀, ∃! v, IsSourceIn O S v :=
  isUSO_reverse.symm

/-- In a unique sink orientation on $S_0$, along any grid edge $\{u, v\}$ of dimension $i$ in
$S_0$, the arc $u \to v$ holds if and only if $\mathrm{rf}_i(v) < \mathrm{rf}_i(u)$. -/
theorem IsUSO.arc_iff_rf_lt {O : GridOrientation r} {S₀ : Subgrid r}
    (hO : IsUSO O S₀) {i : Fin r} {u v : Fin r → ℕ}
    (hu : u ∈ S₀.verts) (hv : v ∈ S₀.verts) (hadj : AdjInDim i u v) :
    O.arc u v ↔ rf O S₀ v i < rf O S₀ u i := by
  classical
  have hstep : ∀ {x y : Fin r → ℕ}, x ∈ S₀.verts → y ∈ S₀.verts →
      AdjInDim i x y → O.arc x y → rf O S₀ y i < rf O S₀ x i := by
    intro x y hx hy hxy harc
    change #(outSet O S₀ y i) < #(outSet O S₀ x i)
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨y i, ?_, self_notMem_outSet O S₀ y i⟩
      simp only [outSet, Finset.mem_filter]
      exact ⟨Subgrid.mem_verts.mp hy i, hxy.eq_update ▸ harc⟩
    · intro c hc
      simp only [outSet, Finset.mem_filter] at hc ⊢
      refine ⟨hc.1, ?_⟩
      let w : Fin r → ℕ := Function.update x i c
      have hw_eq : Function.update y i c = w := by
        ext j
        obtain rfl | hji := eq_or_ne j i
        · simp [w]
        · simp [w, hji, (hxy.2 j hji).symm]
      have hyw : O.arc y w := hw_eq ▸ hc.2
      let T : Subgrid r :=
        { blocks := fun j ↦ if j = i then {x i, y i, c} else {x j}
          nonempty := fun j ↦ by by_cases hji : j = i <;> simp [hji] }
      have hTS₀ : T ≤ S₀ := by
        intro j a ha
        obtain rfl | hji := eq_or_ne j i
        · simp only [T, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact Subgrid.mem_verts.mp hx j
          · exact Subgrid.mem_verts.mp hy j
          · exact hc.1
        · simp only [T, hji, ↓reduceIte, Finset.mem_singleton] at ha
          exact ha ▸ Subgrid.mem_verts.mp hx j
      have hxT : x ∈ T.verts := Subgrid.mem_verts.mpr fun j ↦ by
        by_cases hji : j = i <;> simp [T, hji]
      have hyT : y ∈ T.verts := Subgrid.mem_verts.mpr fun j ↦ by
        obtain rfl | hji := eq_or_ne j i
        · simp [T]
        · simp [T, hji, (hxy.2 j hji).symm]
      have hwT : w ∈ T.verts := Subgrid.mem_verts.mpr fun j ↦ by
        by_cases hji : j = i <;> simp [T, w, hji]
      rcases hO T hTS₀ with ⟨s, hs, _⟩
      have hs_cases : s = x ∨ s = y ∨ s = w := by
        have hsT := Subgrid.mem_verts.mp hs.1
        have hsi := hsT i
        simp only [T, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hsi
        have hs_other : ∀ j ≠ i, s j = x j := fun j hji ↦ by simpa [T, hji] using hsT j
        rcases hsi with h1 | h2 | h3
        · left
          ext j; obtain rfl | hji := eq_or_ne j i; · exact h1
          · exact hs_other j hji
        · right; left
          ext j; obtain rfl | hji := eq_or_ne j i; · exact h2
          · rw [hs_other j hji, hxy.2 j hji]
        · right; right
          ext j; obtain rfl | hji := eq_or_ne j i; · simpa [w] using h3
          · simpa [w, hji] using hs_other j hji
      rcases hs_cases with rfl | rfl | rfl
      · exact False.elim ((isSinkIn_iff_forall_not_arc.mp hs).2 y hyT harc)
      · exact False.elim ((isSinkIn_iff_forall_not_arc.mp hs).2 w hwT hyw)
      · have hcx : x i ≠ c := fun hEq ↦ by
          have hwx : w = x := by
            ext j
            obtain rfl | hji := eq_or_ne j i
            · simp [w, hEq]
            · simp [w, hji]
          exact O.arc_asymm harc (hwx ▸ hyw)
        exact hs.2 x hxT (adjInDim_update_right hcx).symm.gridAdj
  refine ⟨hstep hu hv hadj, fun hlt ↦ ?_⟩
  rcases O.arc_total hadj.gridAdj with huv | hvu
  · exact huv
  · exact False.elim (lt_asymm hlt (hstep hv hu hadj.symm hvu))

/-- A unique sink orientation on $S_0$ is uniquely determined by its refined index on
$S_0.\mathrm{verts}$. -/
theorem eq_of_isUSO_of_rf_eq {O₁ O₂ : GridOrientation r} {S₀ : Subgrid r}
    (hO₁ : IsUSO O₁ S₀) (hO₂ : IsUSO O₂ S₀)
    (hrf : ∀ v ∈ S₀.verts, rf O₁ S₀ v = rf O₂ S₀ v) :
    ∀ u ∈ S₀.verts, ∀ v ∈ S₀.verts, O₁.arc u v ↔ O₂.arc u v := by
  intro u hu v hv
  by_cases hadj : GridAdj u v
  · rcases hadj with ⟨i, hi⟩
    rw [hO₁.arc_iff_rf_lt hu hv hi, hO₂.arc_iff_rf_lt hu hv hi, hrf u hu, hrf v hv]
  · exact ⟨fun h ↦ False.elim (hadj (O₁.arc_gridAdj h)),
      fun h ↦ False.elim (hadj (O₂.arc_gridAdj h))⟩

end RefinedIndex

end Papers.arxiv_2604_04097
