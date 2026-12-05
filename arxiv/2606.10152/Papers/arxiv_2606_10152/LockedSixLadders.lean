module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10152.LockedSixDistrictsCore

/-!
# Pair-Locking Reduction and Monotone Ladder Paths for the Six-District Family

This module builds the pair-locking interface and the six canonical monotone ladder path functions
for `lockedSixGraph k` on top of `Papers.arxiv_2606_10152.LockedSixDistrictsCore` and
`PaperLib.Combinatorics.SimpleGraph.Districting.MonotoneLadder`:

* `PairLocked`, `pairLocked_symm`, `pairLocked_map_rot`, `pairLocked_of_ofFn_ladder`:
  the ReCom pair-locking predicate, rotational symmetry, and `List.ofFn` monotone-ladder builder.
* `pairLocked_0_4`: the non-adjacent pair `R(0), Y(1)`.
* `fnR0Rt`, `fnR1Gt`, `fnY0Yt`, `fnY1Y0Yt`, `fnY0Out`, `fnY1Out`: the six ladder path functions,
  together with their injectivity, non-jumping, decomposition, and tail-attachment lemmas.
-/

public section

namespace Papers.arxiv_2606_10152

open SimpleGraph

/-! ### 1. Pair-Locking Reduction and `List.ofFn` Monotone Ladder Builder -/

/-- Two districts `D₁` and `D₂` in `lockedSixGraph k` are pair-locked if whenever an edge crosses
between them, every balanced connected `2`-partition of `D₁ ∪ D₂` equals `{D₁, D₂}`. -/
def PairLocked (k : ℕ) (D₁ D₂ : Finset (LockedSixVertex k)) : Prop :=
  (∃ u ∈ D₁, ∃ v ∈ D₂, (lockedSixGraph k).Adj u v) →
    ∀ D₁' D₂' : Finset (LockedSixVertex k),
      Disjoint D₁' D₂' → D₁' ∪ D₂' = D₁ ∪ D₂ →
      ((lockedSixGraph k).induce (D₁' : Set (LockedSixVertex k))).Connected →
      ((lockedSixGraph k).induce (D₂' : Set (LockedSixVertex k))).Connected →
      D₁'.card = 2 * k ^ 2 → D₂'.card = 2 * k ^ 2 →
      (D₁' = D₁ ∧ D₂' = D₂) ∨ (D₁' = D₂ ∧ D₂' = D₁)

/-- Equivalence unfolding `PairLocked`. -/
theorem pairLocked_iff {k : ℕ} {D₁ D₂ : Finset (LockedSixVertex k)} :
    PairLocked k D₁ D₂ ↔
      ((∃ u ∈ D₁, ∃ v ∈ D₂, (lockedSixGraph k).Adj u v) →
        ∀ D₁' D₂' : Finset (LockedSixVertex k),
          Disjoint D₁' D₂' → D₁' ∪ D₂' = D₁ ∪ D₂ →
          ((lockedSixGraph k).induce (D₁' : Set (LockedSixVertex k))).Connected →
          ((lockedSixGraph k).induce (D₂' : Set (LockedSixVertex k))).Connected →
          D₁'.card = 2 * k ^ 2 → D₂'.card = 2 * k ^ 2 →
          (D₁' = D₁ ∧ D₂' = D₂) ∨ (D₁' = D₂ ∧ D₂' = D₁)) := by rfl

/-- `PairLocked` is symmetric in the two districts. -/
theorem pairLocked_symm {k : ℕ} {D₁ D₂ : Finset (LockedSixVertex k)}
    (h : PairLocked k D₁ D₂) : PairLocked k D₂ D₁ := by
  rintro ⟨u, hu, v, hv, huv⟩ D₁' D₂' hdisj hunion hC₁ hC₂ hc₁ hc₂
  rw [Finset.union_comm D₂ D₁] at hunion
  exact (h ⟨v, hv, u, hu, huv.symm⟩ D₁' D₂' hdisj hunion hC₁ hC₂ hc₁ hc₂).symm

/-- The rotational automorphism `lockedSixRotIso k` preserves `PairLocked` on canonical parts. -/
theorem pairLocked_map_rot {k : ℕ} {i j : Fin 6}
    (h : PairLocked k (lockedSixPart k i) (lockedSixPart k j)) :
    PairLocked k (lockedSixPart k (rotFin6 i)) (lockedSixPart k (rotFin6 j)) := by
  let e := lockedSixRotIso k
  let eInv := e.symm
  have hmap : ∀ r : Fin 6, (lockedSixPart k r).map e.toEquiv.toEmbedding =
      lockedSixPart k (rotFin6 r) := lockedSixPart_map_rot k
  have hinv_map : ∀ S : Finset (LockedSixVertex k),
      (S.map eInv.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = S := fun S ↦ by
    ext x
    simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding, eInv]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
    · intro hx; exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  rintro ⟨u, hu, v, hv, huv⟩ D₁' D₂' hdisj hunion hC₁ hC₂ hc₁ hc₂
  rw [← hmap i] at hu; rw [← hmap j] at hv
  obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
  have hcross : ∃ a ∈ lockedSixPart k i, ∃ b ∈ lockedSixPart k j, (lockedSixGraph k).Adj a b :=
    ⟨u₀, hu₀, v₀, hv₀, e.map_adj_iff.mp huv⟩
  let A := D₁'.map eInv.toEquiv.toEmbedding
  let B := D₂'.map eInv.toEquiv.toEmbedding
  have hdisjAB : Disjoint A B := (Finset.disjoint_map eInv.toEquiv.toEmbedding).mpr hdisj
  have hunionAB : A ∪ B = lockedSixPart k i ∪ lockedSixPart k j := by
    apply Finset.map_injective e.toEquiv.toEmbedding
    rw [Finset.map_union, Finset.map_union, hinv_map D₁', hinv_map D₂', hmap i, hmap j, hunion]
  have hA : ((lockedSixGraph k).induce (A : Set (LockedSixVertex k))).Connected :=
    (induceMapIso eInv D₁').connected_iff.mp hC₁
  have hB : ((lockedSixGraph k).induce (B : Set (LockedSixVertex k))).Connected :=
    (induceMapIso eInv D₂').connected_iff.mp hC₂
  have hcA : A.card = 2 * k ^ 2 := by simp [A, hc₁]
  have hcB : B.card = 2 * k ^ 2 := by simp [B, hc₂]
  rcases h hcross A B hdisjAB hunionAB hA hB hcA hcB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨by rw [← hinv_map D₁', show D₁'.map eInv.toEquiv.toEmbedding = A from rfl, h1, hmap i],
      by rw [← hinv_map D₂', show D₂'.map eInv.toEquiv.toEmbedding = B from rfl, h2, hmap j]⟩
  · right
    exact ⟨by rw [← hinv_map D₁', show D₁'.map eInv.toEquiv.toEmbedding = A from rfl, h1, hmap j],
      by rw [← hinv_map D₂', show D₂'.map eInv.toEquiv.toEmbedding = B from rfl, h2, hmap i]⟩

/-- Construct `PairLocked` for two distinct canonical parts from a tight `List.ofFn` monotone
ladder decomposition. -/
theorem pairLocked_of_ofFn_ladder {k a b : ℕ} (hk : 2 ≤ k) {i j : Fin 6} (hij : i ≠ j)
    {TailP TailQ : Finset (LockedSixVertex k)}
    {f : Fin a → LockedSixVertex k} {g : Fin b → LockedSixVertex k}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 2 * k ^ 2 + 1)
    (hf_inj : Function.Injective f) (hg_inj : Function.Injective g)
    (hD₁ : lockedSixPart k i = TailP ∪ (List.ofFn f).toFinset)
    (hD₂ : lockedSixPart k j = TailQ ∪ (List.ofFn g).toFinset)
    (hTP : Disjoint TailP (List.ofFn f).toFinset)
    (hTQ : Disjoint TailQ (List.ofFn g).toFinset)
    (hTailP : ∀ x ∈ TailP, ∀ y ∈ lockedSixPart k i ∪ lockedSixPart k j, y ∉ TailP →
      (lockedSixGraph k).Adj x y → y = f ⟨0, ha⟩)
    (hTailQ : ∀ x ∈ TailQ, ∀ y ∈ lockedSixPart k i ∪ lockedSixPart k j, y ∉ TailQ →
      (lockedSixGraph k).Adj x y → y = g ⟨0, hb⟩)
    (hnjP : ∀ p q : Fin a, (lockedSixGraph k).Adj (f p) (f q) →
      (p.1 : ℤ) - q.1 ≤ 1 ∧ (q.1 : ℤ) - p.1 ≤ 1)
    (hnjQ : ∀ p q : Fin b, (lockedSixGraph k).Adj (g p) (g q) →
      (p.1 : ℤ) - q.1 ≤ 1 ∧ (q.1 : ℤ) - p.1 ≤ 1)
    (hmono : ∀ p₁ p₂ : Fin a, ∀ q₁ q₂ : Fin b, p₁ < p₂ →
      (lockedSixGraph k).Adj (f p₁) (g q₁) → (lockedSixGraph k).Adj (f p₂) (g q₂) → q₁ ≤ q₂) :
    PairLocked k (lockedSixPart k i) (lockedSixPart k j) := by
  let P := List.ofFn f
  let Q := List.ofFn g
  have hdisj₁₂ : Disjoint (lockedSixPart k i) (lockedSixPart k j) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hij ((mem_lockedSixPart.mp hx1).symm.trans (mem_lockedSixPart.mp hx2))
  have hsubTP : TailP ⊆ lockedSixPart k i := hD₁ ▸ Finset.subset_union_left
  have hsubP : P.toFinset ⊆ lockedSixPart k i := hD₁ ▸ Finset.subset_union_right
  have hsubTQ : TailQ ⊆ lockedSixPart k j := hD₂ ▸ Finset.subset_union_left
  have hsubQ : Q.toFinset ⊆ lockedSixPart k j := hD₂ ▸ Finset.subset_union_right
  have hPnd : P.Nodup := List.nodup_ofFn.mpr hf_inj
  have hQnd : Q.Nodup := List.nodup_ofFn.mpr hg_inj
  have hPne : P ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp [P] at this; omega
  have hQne : Q ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp [Q] at this; omega
  have hheadP : P.head hPne = f ⟨0, ha⟩ := by
    rw [List.head_eq_getElem]; simp [P]
  have hheadQ : Q.head hQne = g ⟨0, hb⟩ := by
    rw [List.head_eq_getElem]; simp [Q]
  have hmP : TailP.card + P.length = 2 * k ^ 2 := by
    have hc := card_lockedSixPart hk i
    rw [hD₁, Finset.card_union_of_disjoint hTP, List.toFinset_card_of_nodup hPnd] at hc
    exact hc
  have hmQ : TailQ.card + Q.length = 2 * k ^ 2 := by
    have hc := card_lockedSixPart hk j
    rw [hD₂, Finset.card_union_of_disjoint hTQ, List.toFinset_card_of_nodup hQnd] at hc
    exact hc
  have hPlen : P.length = a := List.length_ofFn
  have hQlen : Q.length = b := List.length_ofFn
  have hL : (lockedSixGraph k).IsMonotoneLadder (lockedSixPart k i ∪ lockedSixPart k j)
      TailP TailQ P Q (2 * k ^ 2) := by
    refine ⟨?_, hTP, hdisj₁₂.mono hsubTP hsubQ, hdisj₁₂.mono hsubTP hsubTQ,
      hdisj₁₂.mono hsubP hsubQ, hdisj₁₂.mono hsubP hsubTQ, hTQ.symm, hPnd, hQnd, hPne, hQne,
      ?_, ?_, ?_, ?_, ?_, hmP, hmQ, by omega⟩
    · rw [hD₁, hD₂]; ext x; simp only [Finset.mem_union]; tauto
    · intro x hx y hy hyT hadj; rw [hheadP]; exact hTailP x hx y hy hyT hadj
    · intro x hx y hy hyT hadj; rw [hheadQ]; exact hTailQ x hx y hy hyT hadj
    · intro p q hadj
      have hp : p.1 < a := by rw [← hPlen]; exact p.2
      have hq : q.1 < a := by rw [← hPlen]; exact q.2
      have h' : (lockedSixGraph k).Adj (f ⟨p.1, hp⟩) (f ⟨q.1, hq⟩) := by
        simpa [P, List.getElem_ofFn] using hadj
      exact hnjP ⟨p.1, hp⟩ ⟨q.1, hq⟩ h'
    · intro p q hadj
      have hp : p.1 < b := by rw [← hQlen]; exact p.2
      have hq : q.1 < b := by rw [← hQlen]; exact q.2
      have h' : (lockedSixGraph k).Adj (g ⟨p.1, hp⟩) (g ⟨q.1, hq⟩) := by
        simpa [Q, List.getElem_ofFn] using hadj
      exact hnjQ ⟨p.1, hp⟩ ⟨q.1, hq⟩ h'
    · intro p₁ p₂ q₁ q₂ hp12 hadj1 hadj2
      have hp₁ : p₁.1 < a := by rw [← hPlen]; exact p₁.2
      have hp₂ : p₂.1 < a := by rw [← hPlen]; exact p₂.2
      have hq₁ : q₁.1 < b := by rw [← hQlen]; exact q₁.2
      have hq₂ : q₂.1 < b := by rw [← hQlen]; exact q₂.2
      have h1' : (lockedSixGraph k).Adj (f ⟨p₁.1, hp₁⟩) (g ⟨q₁.1, hq₁⟩) := by
        simpa [P, Q, List.getElem_ofFn] using hadj1
      have h2' : (lockedSixGraph k).Adj (f ⟨p₂.1, hp₂⟩) (g ⟨q₂.1, hq₂⟩) := by
        simpa [P, Q, List.getElem_ofFn] using hadj2
      exact hmono ⟨p₁.1, hp₁⟩ ⟨p₂.1, hp₂⟩ ⟨q₁.1, hq₁⟩ ⟨q₂.1, hq₂⟩ hp12 h1' h2'
  intro _ D₁' D₂' hdisj hunion hC₁ hC₂ hc₁ hc₂
  rw [hD₁, hD₂]
  exact hL.unique_balanced_partition hdisj hunion hC₁ hC₂ hc₁ hc₂

/-! ### 2. Non-Adjacent Pair `R(0)` vs `Y(1)` -/

/-- Districts `R(0)` and `Y(1)` share no edges and are therefore vacuously pair-locked. -/
theorem pairLocked_0_4 {k : ℕ} (hk : 2 ≤ k) :
    PairLocked k (lockedSixPart k 0) (lockedSixPart k 4) := by
  rintro ⟨u, hu, v, hv, huv⟩
  have hmem := mem_lockedSixNbrs_of_adj hk huv
  have hv4 : lockedSixColor k v = 4 := mem_lockedSixPart.mp hv
  have heq0 : lockedSixPart k 0 =
      ({.core (.R0 0), .core (.R1 0), .rcap1 0, .rcap2 0} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.rt t 0) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.gt t 2) := lockedSixPart_R_eq k 0
  rw [heq0] at hu
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at hu
  rcases hu with ((rfl | rfl | rfl | rfl) | ⟨t, rfl⟩) | ⟨t, rfl⟩
  · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hv4
  · simp only [lockedSixNbrs_core, coreNbrs_R1, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hv4
  · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp at hv4
  · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> simp at hv4
  · simp only [lockedSixNbrs_rt, List.mem_append] at hmem
    rcases hmem with (h1 | h1) | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp at hv4
    · split_ifs at h1 <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp at hv4
    · split_ifs at h1 <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp at hv4
  · simp only [lockedSixNbrs_gt, List.mem_append] at hmem
    rcases hmem with (h1 | h1) | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp at hv4
    · split_ifs at h1 <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp at hv4
    · split_ifs at h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp at hv4
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;> simp at hv4

/-! ### 3. The Six Ladder Path Functions and Shared Non-Jumping Lemmas -/

/-- Ladder path along the `rt`-arm of `R(0)`: `R0(0) → rt(0,0) → … → rcap1(0) → rcap2(0)`. -/
def fnR0Rt (k : ℕ) : Fin (k ^ 2 - 2 + 3) → LockedSixVertex k := fun i ↦
  if i.1 = 0 then .core (.R0 0)
  else if h : i.1 - 1 < k ^ 2 - 2 then .rt ⟨i.1 - 1, h⟩ 0
  else if i.1 = k ^ 2 - 2 + 1 then .rcap1 0
  else .rcap2 0

/-- Evaluation formula for `fnR0Rt`. -/
theorem fnR0Rt_apply (k : ℕ) (i : Fin (k ^ 2 - 2 + 3)) :
    fnR0Rt k i =
      if i.1 = 0 then .core (.R0 0)
      else if h : i.1 - 1 < k ^ 2 - 2 then .rt ⟨i.1 - 1, h⟩ 0
      else if i.1 = k ^ 2 - 2 + 1 then .rcap1 0
      else .rcap2 0 := by rfl

/-- Ladder path along the `gt`-arm of `R(c)`: `R0(c) → R1(c) → gt(0, c+2) → …`. -/
def fnR1Gt (k : ℕ) (c : Fin 3) : Fin (k ^ 2 - 2 + 2) → LockedSixVertex k := fun i ↦
  if h0 : i.1 = 0 then .core (.R0 c)
  else if h1 : i.1 = 1 then .core (.R1 c)
  else .gt ⟨i.1 - 2, by omega⟩ (c + 2)

/-- Evaluation formula for `fnR1Gt`. -/
theorem fnR1Gt_apply (k : ℕ) (c : Fin 3) (i : Fin (k ^ 2 - 2 + 2)) :
    fnR1Gt k c i =
      if h0 : i.1 = 0 then .core (.R0 c)
      else if h1 : i.1 = 1 then .core (.R1 c)
      else .gt ⟨i.1 - 2, by omega⟩ (c + 2) := by rfl

/-- Ladder path along the `yt`-arm of `Y(0)`: `Y0(0) → yt(0,0) → … → ycap(0)`. -/
def fnY0Yt (k : ℕ) : Fin (k ^ 2 - 2 + 2) → LockedSixVertex k := fun i ↦
  if i.1 = 0 then .core (.Y0 0)
  else if h : i.1 - 1 < k ^ 2 - 2 then .yt ⟨i.1 - 1, h⟩ 0
  else .ycap 0

/-- Evaluation formula for `fnY0Yt`. -/
theorem fnY0Yt_apply (k : ℕ) (i : Fin (k ^ 2 - 2 + 2)) :
    fnY0Yt k i =
      if i.1 = 0 then .core (.Y0 0)
      else if h : i.1 - 1 < k ^ 2 - 2 then .yt ⟨i.1 - 1, h⟩ 0
      else .ycap 0 := by rfl

/-- Ladder path along the `yt`-arm of `Y(2)`: `Y1(2) → Y0(2) → yt(0,2) → … → ycap(2)`. -/
def fnY1Y0Yt (k : ℕ) : Fin (k ^ 2 - 2 + 3) → LockedSixVertex k := fun i ↦
  if i.1 = 0 then .core (.Y1 2)
  else if i.1 = 1 then .core (.Y0 2)
  else if h : i.1 - 2 < k ^ 2 - 2 then .yt ⟨i.1 - 2, h⟩ 2
  else .ycap 2

/-- Evaluation formula for `fnY1Y0Yt`. -/
theorem fnY1Y0Yt_apply (k : ℕ) (i : Fin (k ^ 2 - 2 + 3)) :
    fnY1Y0Yt k i =
      if i.1 = 0 then .core (.Y1 2)
      else if i.1 = 1 then .core (.Y0 2)
      else if h : i.1 - 2 < k ^ 2 - 2 then .yt ⟨i.1 - 2, h⟩ 2
      else .ycap 2 := by rfl

/-- Ladder path along the outer arm of `Y(0)`: `Y1(0) → Y2(0) → yout(m-1,0) → … → yout(0,0)`. -/
def fnY0Out (k : ℕ) : Fin (k ^ 2 - 2 + 2) → LockedSixVertex k := fun i ↦
  if h0 : i.1 = 0 then .core (.Y1 0)
  else if h1 : i.1 = 1 then .core (.Y2 0)
  else .yout ⟨k ^ 2 - 2 - 1 - (i.1 - 2), by omega⟩ 0

/-- Evaluation formula for `fnY0Out`. -/
theorem fnY0Out_apply (k : ℕ) (i : Fin (k ^ 2 - 2 + 2)) :
    fnY0Out k i =
      if h0 : i.1 = 0 then .core (.Y1 0)
      else if h1 : i.1 = 1 then .core (.Y2 0)
      else .yout ⟨k ^ 2 - 2 - 1 - (i.1 - 2), by omega⟩ 0 := by rfl

/-- Ladder path along the outer arm of `Y(1)`: `Y0(1) → Y1(1) → Y2(1) → yout(m-1,1) → …`. -/
def fnY1Out (k : ℕ) : Fin (k ^ 2 - 2 + 3) → LockedSixVertex k := fun i ↦
  if h0 : i.1 = 0 then .core (.Y0 1)
  else if h1 : i.1 = 1 then .core (.Y1 1)
  else if h2 : i.1 = 2 then .core (.Y2 1)
  else .yout ⟨k ^ 2 - 2 - 1 - (i.1 - 3), by omega⟩ 1

/-- Evaluation formula for `fnY1Out`. -/
theorem fnY1Out_apply (k : ℕ) (i : Fin (k ^ 2 - 2 + 3)) :
    fnY1Out k i =
      if h0 : i.1 = 0 then .core (.Y0 1)
      else if h1 : i.1 = 1 then .core (.Y1 1)
      else if h2 : i.1 = 2 then .core (.Y2 1)
      else .yout ⟨k ^ 2 - 2 - 1 - (i.1 - 3), by omega⟩ 1 := by rfl

/-- `fnR0Rt k` is injective. -/
theorem fnR0Rt_inj (k : ℕ) : Function.Injective (fnR0Rt k) := by
  intro i j h; unfold fnR0Rt at h
  split_ifs at h <;> try cases h
  · exact Fin.ext (by omega)
  · injection h with hf; exact Fin.ext (by have := congrArg Fin.val hf; dsimp at this; omega)
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)

/-- `fnR1Gt k c` is injective. -/
theorem fnR1Gt_inj (k : ℕ) (c : Fin 3) : Function.Injective (fnR1Gt k c) := by
  intro i j h; unfold fnR1Gt at h
  split_ifs at h <;> try cases h
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · injection h with hf; exact Fin.ext (by have := congrArg Fin.val hf; dsimp at this; omega)

/-- `fnY0Yt k` is injective. -/
theorem fnY0Yt_inj (k : ℕ) : Function.Injective (fnY0Yt k) := by
  intro i j h; unfold fnY0Yt at h
  split_ifs at h <;> try cases h
  · exact Fin.ext (by omega)
  · injection h with hf; exact Fin.ext (by have := congrArg Fin.val hf; dsimp at this; omega)
  · exact Fin.ext (by omega)

/-- `fnY1Y0Yt k` is injective. -/
theorem fnY1Y0Yt_inj (k : ℕ) : Function.Injective (fnY1Y0Yt k) := by
  intro i j h; unfold fnY1Y0Yt at h
  split_ifs at h <;> try cases h
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · injection h with hf; exact Fin.ext (by have := congrArg Fin.val hf; dsimp at this; omega)
  · exact Fin.ext (by omega)

/-- `fnY0Out k` is injective. -/
theorem fnY0Out_inj (k : ℕ) : Function.Injective (fnY0Out k) := by
  intro i j h; unfold fnY0Out at h
  split_ifs at h <;> try cases h
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · injection h with hf; exact Fin.ext (by have := congrArg Fin.val hf; dsimp at this; omega)

/-- `fnY1Out k` is injective. -/
theorem fnY1Out_inj (k : ℕ) : Function.Injective (fnY1Out k) := by
  intro i j h; unfold fnY1Out at h
  split_ifs at h <;> try cases h
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · injection h with hf; exact Fin.ext (by have := congrArg Fin.val hf; dsimp at this; omega)

private lemma mem_nbrs_rt_same {k : ℕ} (hk : 2 ≤ k) {t : Fin (k ^ 2 - 2)} {c : Fin 3}
    {v : LockedSixVertex k} (hm : v ∈ lockedSixNbrs k hk (.rt t c)) :
    (v = .core (.R0 c) → t.1 = 0) ∧
    (∀ t', v = .rt t' c → (t.1 : ℤ) - t'.1 ≤ 1 ∧ (t'.1 : ℤ) - t.1 ≤ 1) ∧
    (v = .rcap1 c → t.1 + 1 = k ^ 2 - 2) ∧
    v ≠ .rcap2 c := by
  simp only [lockedSixNbrs_rt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · refine ⟨by simp, fun _ h ↦ (by cases h), by simp, by simp⟩
  · refine ⟨by simp, fun _ h ↦ (by cases h), by simp, by simp⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, fun t' h ↦ ?_, by simp, by simp⟩
        simp only [LockedSixVertex.rt.injEq, Fin.ext_iff] at h; omega
      · refine ⟨by simp, fun _ h ↦ (by cases h), by simp, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨fun _ ↦ by omega, fun _ h ↦ (by cases h), by simp, by simp⟩
      · refine ⟨by simp, fun _ h ↦ (by cases h), by simp, by simp⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, fun _ h ↦ (by cases h), by simp, by simp⟩
      · refine ⟨by simp, fun t' h ↦ ?_, by simp, by simp⟩
        simp only [LockedSixVertex.rt.injEq, Fin.ext_iff] at h; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, fun _ h ↦ (by cases h), by simp, by simp⟩
      · refine ⟨by simp, fun _ h ↦ (by cases h), fun _ ↦ by omega, by simp⟩

private lemma mem_nbrs_gt_same {k : ℕ} (hk : 2 ≤ k) {t : Fin (k ^ 2 - 2)} {c : Fin 3}
    {v : LockedSixVertex k} (hm : v ∈ lockedSixNbrs k hk (.gt t (c + 2))) :
    v ≠ .core (.R0 c) ∧
    (v = .core (.R1 c) → t.1 = 0) ∧
    (∀ t', v = .gt t' (c + 2) → (t.1 : ℤ) - t'.1 ≤ 1 ∧ (t'.1 : ℤ) - t.1 ≤ 1) := by
  simp only [lockedSixNbrs_gt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · refine ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩
  · refine ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, fun t' h ↦ ?_⟩
        simp only [LockedSixVertex.gt.injEq, Fin.ext_iff] at h; omega
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, fun _ ↦ by omega, fun _ h ↦ (by cases h)⟩
      · refine ⟨fun h ↦ by simp at h, by simp, fun _ h ↦ (by cases h)⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, fun t' h ↦ ?_⟩
        simp only [LockedSixVertex.gt.injEq, Fin.ext_iff] at h; omega
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩

private lemma mem_nbrs_yt_same {k : ℕ} (hk : 2 ≤ k) {t : Fin (k ^ 2 - 2)} {c : Fin 3}
    {v : LockedSixVertex k} (hm : v ∈ lockedSixNbrs k hk (.yt t c)) :
    v ≠ .core (.Y1 c) ∧
    (v = .core (.Y0 c) → t.1 = 0) ∧
    (∀ t', v = .yt t' c → (t.1 : ℤ) - t'.1 ≤ 1 ∧ (t'.1 : ℤ) - t.1 ≤ 1) ∧
    (v = .ycap c → t.1 + 1 = k ^ 2 - 2) := by
  simp only [lockedSixNbrs_yt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
  · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
      · refine ⟨by simp, by simp, fun t' h ↦ ?_, by simp⟩
        simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
      · refine ⟨by simp, fun _ ↦ by omega, fun _ h ↦ (by cases h), by simp⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
      · refine ⟨by simp, by simp, fun t' h ↦ ?_, by simp⟩
        simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      subst h1
      refine ⟨by simp, by simp, fun _ h ↦ (by cases h), fun _ ↦ by omega⟩

private lemma mem_nbrs_yout_same {k : ℕ} (hk : 2 ≤ k) {s : Fin (k ^ 2 - 2)} {c : Fin 3}
    {v : LockedSixVertex k} (hm : v ∈ lockedSixNbrs k hk (.yout s c)) :
    v ≠ .core (.Y0 c) ∧
    v ≠ .core (.Y1 c) ∧
    (v = .core (.Y2 c) → s.1 + 1 = k ^ 2 - 2) ∧
    (∀ s', v = .yout s' c → (s.1 : ℤ) - s'.1 ≤ 1 ∧ (s'.1 : ℤ) - s.1 ≤ 1) := by
  simp only [lockedSixNbrs_yout, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · refine ⟨by simp, by simp, by simp, fun _ h ↦ by simp at h⟩
  · refine ⟨by simp, by simp, by simp, fun _ h ↦ by simp at h⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, by simp, fun s' h ↦ ?_⟩
        simp only [LockedSixVertex.yout.injEq, Fin.ext_iff] at h; omega
      · refine ⟨by simp, by simp, by simp, fun _ h ↦ by simp at h⟩
    · simp at h1
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, by simp, fun s' h ↦ ?_⟩
        simp only [LockedSixVertex.yout.injEq, Fin.ext_iff] at h; omega
      · refine ⟨by simp, by simp, by simp, fun _ h ↦ by simp at h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, fun _ ↦ by omega, fun _ h ↦ (by cases h)⟩
      · refine ⟨by simp, by simp, fun h ↦ by simp at h, fun _ h ↦ (by cases h)⟩

/-- The `fnR0Rt` path has no chords of length `≥ 2`. -/
theorem fnR0Rt_nonjumping {k : ℕ} (hk : 2 ≤ k) (p q : Fin (k ^ 2 - 2 + 3))
    (h : (lockedSixGraph k).Adj (fnR0Rt k p) (fnR0Rt k q)) :
    (p.1 : ℤ) - q.1 ≤ 1 ∧ (q.1 : ℤ) - p.1 ≤ 1 := by
  have hm := mem_lockedSixNbrs_of_adj hk h
  unfold fnR0Rt at hm
  split_ifs at hm
  · exact absurd h.ne (by simp [fnR0Rt, *])
  · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
    simp only [LockedSixVertex.rt.injEq, Fin.ext_iff] at h1; omega
  · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · have := (mem_nbrs_rt_same hk hm).1 rfl; dsimp at this; omega
  · have := (mem_nbrs_rt_same hk hm).2.1 _ rfl; dsimp at this; omega
  · have := (mem_nbrs_rt_same hk hm).2.2.1 rfl; dsimp at this; omega
  · exact absurd rfl (mem_nbrs_rt_same hk hm).2.2.2
  · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 <;> try cases h1
    simp only [LockedSixVertex.rt.injEq, Fin.ext_iff] at h1; omega
  · exact absurd h.ne (by simp [fnR0Rt, *])
  · omega
  · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 <;> cases h1
  · omega
  · exact absurd h.ne (by simp [fnR0Rt, *])

/-- The `fnR1Gt` path has no chords of length `≥ 2`. -/
theorem fnR1Gt_nonjumping {k : ℕ} (hk : 2 ≤ k) (c : Fin 3) (p q : Fin (k ^ 2 - 2 + 2))
    (h : (lockedSixGraph k).Adj (fnR1Gt k c p) (fnR1Gt k c q)) :
    (p.1 : ℤ) - q.1 ≤ 1 ∧ (q.1 : ℤ) - p.1 ≤ 1 := by
  have hm := mem_lockedSixNbrs_of_adj hk h
  unfold fnR1Gt at hm
  split_ifs at hm
  · exact absurd h.ne (by simp [fnR1Gt, *])
  · omega
  · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
    simp at h1
  · omega
  · exact absurd h.ne (by simp [fnR1Gt, *])
  · simp only [lockedSixNbrs_core, coreNbrs_R1, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
    simp only [LockedSixVertex.gt.injEq, Fin.ext_iff] at h1; omega
  · exact absurd rfl (mem_nbrs_gt_same hk hm).1
  · have := (mem_nbrs_gt_same hk hm).2.1 rfl; dsimp at this; omega
  · have := (mem_nbrs_gt_same hk hm).2.2 _ rfl; dsimp at this; omega

/-- The `fnY0Yt` path has no chords of length `≥ 2`. -/
theorem fnY0Yt_nonjumping {k : ℕ} (hk : 2 ≤ k) (p q : Fin (k ^ 2 - 2 + 2))
    (h : (lockedSixGraph k).Adj (fnY0Yt k p) (fnY0Yt k q)) :
    (p.1 : ℤ) - q.1 ≤ 1 ∧ (q.1 : ℤ) - p.1 ≤ 1 := by
  have hm := mem_lockedSixNbrs_of_adj hk h
  unfold fnY0Yt at hm
  split_ifs at hm
  · exact absurd h.ne (by simp [fnY0Yt, *])
  · simp only [lockedSixNbrs_core, coreNbrs_Y0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
    simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h1; omega
  · simp only [lockedSixNbrs_core, coreNbrs_Y0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · have := (mem_nbrs_yt_same hk hm).2.1 rfl; dsimp at this; omega
  · have := (mem_nbrs_yt_same hk hm).2.2.1 _ rfl; dsimp at this; omega
  · have := (mem_nbrs_yt_same hk hm).2.2.2 rfl; dsimp at this; omega
  · simp only [lockedSixNbrs_ycap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_ycap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 <;> try cases h1
    simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h1; omega
  · exact absurd h.ne (by simp [fnY0Yt, *])

/-- The `fnY1Y0Yt` path has no chords of length `≥ 2`. -/
theorem fnY1Y0Yt_nonjumping {k : ℕ} (hk : 2 ≤ k) (p q : Fin (k ^ 2 - 2 + 3))
    (h : (lockedSixGraph k).Adj (fnY1Y0Yt k p) (fnY1Y0Yt k q)) :
    (p.1 : ℤ) - q.1 ≤ 1 ∧ (q.1 : ℤ) - p.1 ≤ 1 := by
  have hm := mem_lockedSixNbrs_of_adj hk h
  unfold fnY1Y0Yt at hm
  split_ifs at hm
  · exact absurd h.ne (by simp [fnY1Y0Yt, *])
  · omega
  · simp only [lockedSixNbrs_core, coreNbrs_Y1, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_core, coreNbrs_Y1, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · omega
  · exact absurd h.ne (by simp [fnY1Y0Yt, *])
  · simp only [lockedSixNbrs_core, coreNbrs_Y0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
    simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h1; omega
  · simp only [lockedSixNbrs_core, coreNbrs_Y0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · exact absurd rfl (mem_nbrs_yt_same hk hm).1
  · have := (mem_nbrs_yt_same hk hm).2.1 rfl; dsimp at this; omega
  · have := (mem_nbrs_yt_same hk hm).2.2.1 _ rfl; dsimp at this; omega
  · have := (mem_nbrs_yt_same hk hm).2.2.2 rfl; dsimp at this; omega
  · simp only [lockedSixNbrs_ycap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_ycap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_ycap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 <;> try cases h1
    simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h1; omega
  · exact absurd h.ne (by simp [fnY1Y0Yt, *])

/-- The `fnY0Out` path has no chords of length `≥ 2`. -/
theorem fnY0Out_nonjumping {k : ℕ} (hk : 2 ≤ k) (p q : Fin (k ^ 2 - 2 + 2))
    (h : (lockedSixGraph k).Adj (fnY0Out k p) (fnY0Out k q)) :
    (p.1 : ℤ) - q.1 ≤ 1 ∧ (q.1 : ℤ) - p.1 ≤ 1 := by
  have hm := mem_lockedSixNbrs_of_adj hk h
  unfold fnY0Out at hm
  split_ifs at hm
  · exact absurd h.ne (by simp [fnY0Out, *])
  · omega
  · simp only [lockedSixNbrs_core, coreNbrs_Y1, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · omega
  · exact absurd h.ne (by simp [fnY0Out, *])
  · simp only [lockedSixNbrs_core, coreNbrs_Y2, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
    · simp only [LockedSixVertex.yout.injEq, Fin.ext_iff] at h1; omega
    · simp at h1
  · exact absurd rfl (mem_nbrs_yout_same hk hm).2.1
  · have := (mem_nbrs_yout_same hk hm).2.2.1 rfl; dsimp at this; omega
  · have := (mem_nbrs_yout_same hk hm).2.2.2 _ rfl; dsimp at this; omega

/-- The `fnY1Out` path has no chords of length `≥ 2`. -/
theorem fnY1Out_nonjumping {k : ℕ} (hk : 2 ≤ k) (p q : Fin (k ^ 2 - 2 + 3))
    (h : (lockedSixGraph k).Adj (fnY1Out k p) (fnY1Out k q)) :
    (p.1 : ℤ) - q.1 ≤ 1 ∧ (q.1 : ℤ) - p.1 ≤ 1 := by
  have hm := mem_lockedSixNbrs_of_adj hk h
  unfold fnY1Out at hm
  split_ifs at hm
  · exact absurd h.ne (by simp [fnY1Out, *])
  · omega
  · simp only [lockedSixNbrs_core, coreNbrs_Y0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_core, coreNbrs_Y0, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · omega
  · exact absurd h.ne (by simp [fnY1Out, *])
  · omega
  · simp only [lockedSixNbrs_core, coreNbrs_Y1, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · simp only [lockedSixNbrs_core, coreNbrs_Y2, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · omega
  · exact absurd h.ne (by simp [fnY1Out, *])
  · simp only [lockedSixNbrs_core, coreNbrs_Y2, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
    · simp only [LockedSixVertex.yout.injEq, Fin.ext_iff] at h1; omega
    · simp at h1
  · exact absurd rfl (mem_nbrs_yout_same hk hm).1
  · exact absurd rfl (mem_nbrs_yout_same hk hm).2.1
  · have := (mem_nbrs_yout_same hk hm).2.2.1 rfl; dsimp at this; omega
  · have := (mem_nbrs_yout_same hk hm).2.2.2 _ rfl; dsimp at this; omega

/-! ### 4. Shared Decompositions and Tail Attachments -/

/-- Decomposition of `R(0)` into the `gt`-tail and the `fnR0Rt` ladder path. -/
theorem decomp_R0_rt (k : ℕ) :
    let TailP : Finset (LockedSixVertex k) :=
      {.core (.R1 0)} ∪ Finset.univ.image (fun t ↦ LockedSixVertex.gt t 2)
    lockedSixPart k 0 = TailP ∪ (List.ofFn (fnR0Rt k)).toFinset ∧
      Disjoint TailP (List.ofFn (fnR0Rt k)).toFinset := by
  intro TailP
  have hmemP : ∀ x, x ∈ (List.ofFn (fnR0Rt k)).toFinset ↔
      x = .core (.R0 0) ∨ x = .rcap1 0 ∨ x = .rcap2 0 ∨ ∃ t, x = .rt t 0 := by
    intro x
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; unfold fnR0Rt; split_ifs <;> simp
    · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [fnR0Rt]⟩
      · exact ⟨⟨k ^ 2 - 2 + 1, by omega⟩, by simp [fnR0Rt]⟩
      · exact ⟨⟨k ^ 2 - 2 + 2, by omega⟩, by simp [fnR0Rt]⟩
      · exact ⟨⟨t.1 + 1, by omega⟩, by simp [fnR0Rt, t.2]⟩
  refine ⟨?_, ?_⟩
  · have h0 : lockedSixPart k 0 =
        ({.core (.R0 0), .core (.R1 0), .rcap1 0, .rcap2 0} : Finset (LockedSixVertex k)) ∪
          Finset.univ.image (fun t ↦ LockedSixVertex.rt t 0) ∪
          Finset.univ.image (fun t ↦ LockedSixVertex.gt t 2) := lockedSixPart_R_eq k 0
    rw [h0]; ext x
    simp only [TailP, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, hmemP]
    constructor
    · rintro (((rfl | rfl | rfl | rfl) | ⟨t, rfl⟩) | ⟨t, rfl⟩) <;> tauto
    · rintro ((rfl | ⟨t, rfl⟩) | (rfl | rfl | rfl | ⟨t, rfl⟩)) <;> tauto
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hmemP] at hx2
    simp only [TailP, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hx1
    rcases hx1 with rfl | ⟨t, rfl⟩ <;> rcases hx2 with h | h | h | ⟨_, h⟩ <;> cases h

/-- Decomposition of `R(c)` into the `rt`-tail and the `fnR1Gt` ladder path. -/
theorem decomp_R_gt (k : ℕ) (c : Fin 3) :
    let Tail : Finset (LockedSixVertex k) :=
      {.rcap1 c, .rcap2 c} ∪ Finset.univ.image (fun t ↦ LockedSixVertex.rt t c)
    lockedSixPart k ⟨c.1, by omega⟩ = Tail ∪ (List.ofFn (fnR1Gt k c)).toFinset ∧
      Disjoint Tail (List.ofFn (fnR1Gt k c)).toFinset := by
  intro Tail
  have hmem : ∀ x, x ∈ (List.ofFn (fnR1Gt k c)).toFinset ↔
      x = .core (.R0 c) ∨ x = .core (.R1 c) ∨ ∃ t, x = .gt t (c + 2) := by
    intro x
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; unfold fnR1Gt; split_ifs <;> simp
    · rintro (rfl | rfl | ⟨t, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [fnR1Gt]⟩
      · exact ⟨⟨1, by omega⟩, by simp [fnR1Gt]⟩
      · exact ⟨⟨t.1 + 2, by omega⟩, by simp [fnR1Gt]⟩
  refine ⟨?_, ?_⟩
  · rw [lockedSixPart_R_eq k c]; ext x
    simp only [Tail, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, hmem]
    constructor
    · rintro (((rfl | rfl | rfl | rfl) | ⟨t, rfl⟩) | ⟨t, rfl⟩) <;> tauto
    · rintro (((rfl | rfl) | ⟨t, rfl⟩) | (rfl | rfl | ⟨t, rfl⟩)) <;> tauto
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hmem] at hx2
    simp only [Tail, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx1
    rcases hx1 with (rfl | rfl) | ⟨t, rfl⟩ <;> rcases hx2 with h | h | ⟨_, h⟩ <;> cases h

/-- Within `R(0) ∪ D_j` (`j ∈ {1, 3}`), the `gt`-tail of `R(0)` attaches only at `fnR0Rt k 0`. -/
theorem attach_tailR0_gt {k : ℕ} (hk : 2 ≤ k) {j : Fin 6} (hj : j = 1 ∨ j = 3) :
    let TailP : Finset (LockedSixVertex k) :=
      {.core (.R1 0)} ∪ Finset.univ.image (fun t ↦ LockedSixVertex.gt t 2)
    ∀ x ∈ TailP, ∀ y ∈ lockedSixPart k 0 ∪ lockedSixPart k j, y ∉ TailP →
      (lockedSixGraph k).Adj x y → y = fnR0Rt k ⟨0, by omega⟩ := by
  intro TailP x hx y hy hyT hadj
  have hm := mem_lockedSixNbrs_of_adj hk hadj
  have hy_col : lockedSixColor k y = 0 ∨ lockedSixColor k y = j := by
    simpa [Finset.mem_union, mem_lockedSixPart] using hy
  simp only [TailP, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
    true_and] at hx hyT
  push Not at hyT
  rcases hx with rfl | ⟨t, rfl⟩
  · simp only [lockedSixNbrs_core, coreNbrs_R1, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [fnR0Rt]
    · rcases hj with rfl | rfl <;> simp at hy_col
    · rcases hj with rfl | rfl <;> simp at hy_col
    · rcases hj with rfl | rfl <;> simp at hy_col
    · exact (hyT.2 _ rfl).elim
    · rcases hj with rfl | rfl <;> simp at hy_col
  · simp only [lockedSixNbrs_gt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | rfl) | h1) | h1
    · rcases hj with rfl | rfl <;> simp at hy_col
    · rcases hj with rfl | rfl <;> simp at hy_col
    · split_ifs at h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact (hyT.2 _ rfl).elim
        · rcases hj with rfl | rfl <;> simp at hy_col
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact (hyT.1 rfl).elim
        · rcases hj with rfl | rfl <;> simp at hy_col
    · split_ifs at h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact (hyT.2 _ rfl).elim
        · rcases hj with rfl | rfl <;> simp at hy_col
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;>
          (rcases hj with rfl | rfl <;> simp at hy_col)

/-- Within `D_j ∪ R(c)` (`(c, j) ∈ {(1, 0), (0, 5)}`), the `rt`-tail of `R(c)` attaches only at
`fnR1Gt k c 0`. -/
theorem attach_tailR_rt {k : ℕ} (hk : 2 ≤ k) (c : Fin 3) {j : Fin 6}
    (hj : (c = 1 ∧ j = 0) ∨ (c = 0 ∧ j = 5)) :
    let Tail : Finset (LockedSixVertex k) :=
      {.rcap1 c, .rcap2 c} ∪ Finset.univ.image (fun t ↦ LockedSixVertex.rt t c)
    ∀ x ∈ Tail, ∀ y ∈ lockedSixPart k j ∪ lockedSixPart k ⟨c.1, by omega⟩, y ∉ Tail →
      (lockedSixGraph k).Adj x y → y = fnR1Gt k c ⟨0, by omega⟩ := by
  intro Tail x hx y hy hyT hadj
  have hm := mem_lockedSixNbrs_of_adj hk hadj
  have hy_col : lockedSixColor k y = j ∨ lockedSixColor k y = ⟨c.1, by omega⟩ := by
    simpa [Finset.mem_union, mem_lockedSixPart] using hy
  simp only [Tail, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at hx hyT
  push Not at hyT
  rcases hx with (rfl | rfl) | ⟨t, rfl⟩
  · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
    · exact (hyT.2 _ rfl).elim
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
    · exact (hyT.1.2 rfl).elim
  · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
    · exact (hyT.1.1 rfl).elim
  · simp only [lockedSixNbrs_rt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | rfl) | h1) | h1
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
    · split_ifs at h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact (hyT.2 _ rfl).elim
        · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · simp [fnR1Gt]
        · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
    · split_ifs at h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
        · exact (hyT.2 _ rfl).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hy_col
        · exact (hyT.1.1 rfl).elim

end Papers.arxiv_2606_10152
