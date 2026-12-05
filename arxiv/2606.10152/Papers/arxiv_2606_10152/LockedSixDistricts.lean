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

public import Papers.arxiv_2606_10152.LockedSixLadders

/-!
# Six-District Locked Configurations on Planar Triangulations

This module completes the proof of Theorem 2 of `arXiv:2606.10152` on top
of `Papers.arxiv_2606_10152.LockedSixLadders`:

* `isLockedDistricting_lockedSixDistricting`: proves that `lockedSixDistricting k hk` is locked
  for every `k ≥ 2` by reducing all `15` unordered district pairs under `lockedSixRotIso k` to one
  non-adjacent pair (`R(0), Y(1)`) and four tight monotone ladders (`R(0)-R(1)`, `R(0)-Y(0)`,
  `R(0)-Y(2)`, `Y(0)-Y(1)`).
* `locked_six_districts_family`: the complete statement of Theorem 2 for
  every `k ≥ 6`, bundling exact vertex count `12 * k ^ 2`, straight-line planar drawing,
  triangulation face characterization, exact maximum degree `8`, and the locked `6`-districting of
  district size `2 * k ^ 2`.
-/

public section

namespace Papers.arxiv_2606_10152

open SimpleGraph
open scoped Papers.arxiv_2606_10152

/-! ### 1. Cross-Tube Adjacency Bounds for the Four Canonical Ladders -/

private lemma mem_nbrs_rt0_gt0 {k : ℕ} (hk : 2 ≤ k) {t : Fin (k ^ 2 - 2)}
    {v : LockedSixVertex k} (hm : v ∈ lockedSixNbrs k hk (.rt t 0)) :
    v ≠ .core (.R0 1) ∧
    v ≠ .core (.R1 1) ∧
    (∀ t', v = .gt t' 0 → t'.1 = t.1 ∨ t'.1 = t.1 + 1) := by
  simp only [lockedSixNbrs_rt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · refine ⟨by simp, by simp, fun t' h ↦ ?_⟩
    simp only [LockedSixVertex.gt.injEq, Fin.ext_iff] at h; omega
  · refine ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩
  · split_ifs at h1 <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, fun t' h ↦ ?_⟩
        simp only [LockedSixVertex.gt.injEq, Fin.ext_iff] at h; omega
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact ⟨by simp, by simp, fun _ h ↦ (by cases h)⟩

private lemma mem_nbrs_rt0_yt0 {k : ℕ} (hk : 2 ≤ k) {t : Fin (k ^ 2 - 2)}
    {v : LockedSixVertex k} (hm : v ∈ lockedSixNbrs k hk (.rt t 0)) :
    (v = .core (.Y0 0) → t.1 = 0) ∧
    (∀ t', v = .yt t' 0 → t'.1 = t.1 ∨ t'.1 + 1 = t.1) ∧
    (v = .ycap 0 → t.1 + 1 = k ^ 2 - 2) := by
  simp only [lockedSixNbrs_rt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · refine ⟨by simp, fun _ h ↦ (by cases h), by simp⟩
  · refine ⟨by simp, fun t' h ↦ ?_, by simp⟩
    simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h; omega
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, fun _ h ↦ (by cases h), by simp⟩
      · refine ⟨by simp, fun t' h ↦ ?_, by simp⟩
        simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, fun _ h ↦ (by cases h), by simp⟩
      · refine ⟨fun _ ↦ by omega, fun _ h ↦ (by cases h), by simp⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact ⟨by simp, fun _ h ↦ (by cases h), by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, fun _ h ↦ (by cases h), fun _ ↦ by omega⟩
      · refine ⟨by simp, fun _ h ↦ (by cases h), by simp⟩

private lemma mem_nbrs_gt2_yt2 {k : ℕ} (hk : 2 ≤ k) {t : Fin (k ^ 2 - 2)}
    {v : LockedSixVertex k} (hm : v ∈ lockedSixNbrs k hk (.gt t 2)) :
    v ≠ .core (.Y1 2) ∧
    v ≠ .core (.Y0 2) ∧
    (∀ t', v = .yt t' 2 → t'.1 = t.1 ∨ t'.1 = t.1 + 1) ∧
    (v = .ycap 2 → t.1 + 1 = k ^ 2 - 2) := by
  simp only [lockedSixNbrs_gt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
  · refine ⟨by simp, by simp, fun t' h ↦ ?_, by simp⟩
    simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h; omega
  · split_ifs at h1 <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
      · refine ⟨by simp, by simp, fun t' h ↦ ?_, by simp⟩
        simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), fun _ ↦ by omega⟩
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩
      · refine ⟨by simp, by simp, fun _ h ↦ (by cases h), by simp⟩

private lemma mem_nbrs_yout0_yout1 {k : ℕ} (hk : 2 ≤ k) {s : Fin (k ^ 2 - 2)}
    {v : LockedSixVertex k} (hm : v ∈ lockedSixNbrs k hk (.yout s 0)) :
    v ≠ .core (.Y0 1) ∧
    v ≠ .core (.Y1 1) ∧
    v ≠ .core (.Y2 1) ∧
    (∀ s', v = .yout s' 1 → s'.1 = s.1 ∨ s'.1 + 1 = s.1) := by
  simp only [lockedSixNbrs_yout, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · refine ⟨by simp, by simp, by simp, fun s' h ↦ ?_⟩
    simp only [LockedSixVertex.yout.injEq, Fin.ext_iff] at h; omega
  · refine ⟨by simp, by simp, by simp, fun _ h ↦ by simp at h⟩
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨by simp, by simp, by simp, fun _ h ↦ by simp at h⟩
      · refine ⟨by simp, by simp, by simp, fun s' h ↦ ?_⟩
        simp only [LockedSixVertex.yout.injEq, Fin.ext_iff] at h; omega
    · simp at h1
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact ⟨by simp, by simp, by simp, fun _ h ↦ by simp at h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;>
        exact ⟨by simp, by simp, by simp, fun _ h ↦ (by cases h)⟩

private lemma yout_adj_in_R0_or_Yc {k : ℕ} (hk : 2 ≤ k) {s : Fin (k ^ 2 - 2)} {c : Fin 3}
    {y : LockedSixVertex k} (hadj : (lockedSixGraph k).Adj (.yout s c) y)
    (hy : lockedSixColor k y = 0 ∨ lockedSixColor k y = ⟨3 + c.1, by omega⟩) :
    y = .core (.Y2 c) ∨ ∃ s', y = .yout s' c := by
  have hm := mem_lockedSixNbrs_of_adj hk hadj
  simp only [lockedSixNbrs_yout, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · fin_cases c <;> simp at hy
  · fin_cases c <;> simp at hy
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · exact .inr ⟨_, rfl⟩
      · fin_cases c <;> simp at hy
    · simp at h1
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · exact .inr ⟨_, rfl⟩
      · fin_cases c <;> simp at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · exact .inl rfl
      · fin_cases c <;> simp at hy

private lemma yt_adj_in_Y {k : ℕ} (hk : 2 ≤ k) {t : Fin (k ^ 2 - 2)} {c : Fin 3}
    {y : LockedSixVertex k} (hadj : (lockedSixGraph k).Adj (.yt t c) y)
    (hy : lockedSixColor k y = 3 ∨ lockedSixColor k y = 4) :
    y = .core (.Y0 c) ∨ y = .ycap c ∨ ∃ t', y = .yt t' c := by
  have hm := mem_lockedSixNbrs_of_adj hk hadj
  simp only [lockedSixNbrs_yt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | h1) | h1
  · fin_cases c <;> simp at hy
  · fin_cases c <;> simp at hy
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · fin_cases c <;> simp at hy
      · exact .inr (.inr ⟨_, rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · fin_cases c <;> simp at hy
      · exact .inl rfl
  · split_ifs at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · fin_cases c <;> simp at hy
      · exact .inr (.inr ⟨_, rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      exact .inr (.inl h1)

/-! ### 2. The Four Canonical Monotone Ladders -/

private lemma pairLocked_0_1 {k : ℕ} (hk : 2 ≤ k) :
    PairLocked k (lockedSixPart k 0) (lockedSixPart k 1) := by
  have h2 : 2 ≤ k ^ 2 := by nlinarith
  obtain ⟨hD₁, hTP⟩ := decomp_R0_rt k
  obtain ⟨hD₂, hTQ⟩ := decomp_R_gt k 1
  refine pairLocked_of_ofFn_ladder hk (by decide) (by omega) (by omega) (by omega)
    (fnR0Rt_inj k) (fnR1Gt_inj k 1) hD₁ hD₂ hTP hTQ (attach_tailR0_gt hk (.inl rfl))
    (attach_tailR_rt hk 1 (.inl ⟨rfl, rfl⟩)) (fnR0Rt_nonjumping hk) (fnR1Gt_nonjumping hk 1) ?_
  have hbound : ∀ (p : Fin (k ^ 2 - 2 + 3)) (q : Fin (k ^ 2 - 2 + 2)),
      (lockedSixGraph k).Adj (fnR0Rt k p) (fnR1Gt k 1 q) →
      (p.1 = 0 ∧ q.1 ≤ 2) ∨
      (1 ≤ p.1 ∧ p.1 < k ^ 2 - 2 ∧ p.1 + 1 ≤ q.1 ∧ q.1 ≤ p.1 + 2) ∨
      (p.1 = k ^ 2 - 2 ∧ q.1 = k ^ 2 - 2 + 1) ∨
      (k ^ 2 - 2 + 1 ≤ p.1 ∧ q.1 = k ^ 2 - 2 + 1) := by
    intro p q hadj
    have hm := mem_lockedSixNbrs_of_adj hk hadj
    simp only [fnR0Rt_apply, fnR1Gt_apply] at hm
    split_ifs at hm
    · omega
    · omega
    · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
      simp only [LockedSixVertex.gt.injEq, Fin.ext_iff] at h1; omega
    · exact absurd rfl (mem_nbrs_rt0_gt0 hk hm).1
    · exact absurd rfl (mem_nbrs_rt0_gt0 hk hm).2.1
    · have := (mem_nbrs_rt0_gt0 hk hm).2.2 _ rfl; dsimp at this; omega
    · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;> try cases h1
      simp only [LockedSixVertex.gt.injEq, Fin.ext_iff] at h1; omega
    · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 <;> try cases h1
      simp only [LockedSixVertex.gt.injEq, Fin.ext_iff] at h1; omega
  intro p₁ p₂ q₁ q₂ hp12 h1 h2'
  have hb1 := hbound p₁ q₁ h1
  have hb2 := hbound p₂ q₂ h2'
  exact Fin.le_def.mpr (by omega)

private lemma pairLocked_0_3 {k : ℕ} (hk : 2 ≤ k) :
    PairLocked k (lockedSixPart k 0) (lockedSixPart k 3) := by
  have h2 : 2 ≤ k ^ 2 := by nlinarith
  obtain ⟨hD₁, hTP⟩ := decomp_R0_rt k
  let TailQ : Finset (LockedSixVertex k) :=
    {.core (.Y1 0), .core (.Y2 0)} ∪ Finset.univ.image (fun s ↦ LockedSixVertex.yout s 0)
  have hmemQ : ∀ x, x ∈ (List.ofFn (fnY0Yt k)).toFinset ↔
      x = .core (.Y0 0) ∨ x = .ycap 0 ∨ ∃ t, x = .yt t 0 := by
    intro x
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; rw [fnY0Yt_apply]; split_ifs <;> simp
    · rintro (rfl | rfl | ⟨t, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [fnY0Yt_apply]⟩
      · exact ⟨⟨k ^ 2 - 2 + 1, by omega⟩, by simp [fnY0Yt_apply]⟩
      · exact ⟨⟨t.1 + 1, by omega⟩, by simp [fnY0Yt_apply, t.2]⟩
  have hD₂ : lockedSixPart k 3 = TailQ ∪ (List.ofFn (fnY0Yt k)).toFinset := by
    have h3 : lockedSixPart k 3 =
        ({.core (.Y0 0), .core (.Y1 0), .core (.Y2 0), .ycap 0} : Finset (LockedSixVertex k)) ∪
          Finset.univ.image (fun s ↦ LockedSixVertex.yout s 0) ∪
          Finset.univ.image (fun t ↦ LockedSixVertex.yt t 0) := lockedSixPart_Y_eq k 0
    rw [h3]; ext x
    simp only [TailQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, hmemQ]
    constructor
    · rintro (((rfl | rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨t, rfl⟩) <;> tauto
    · rintro (((rfl | rfl) | ⟨s, rfl⟩) | (rfl | rfl | ⟨t, rfl⟩)) <;> tauto
  have hTQ : Disjoint TailQ (List.ofFn (fnY0Yt k)).toFinset := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hmemQ] at hx2
    simp only [TailQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx1
    rcases hx1 with (rfl | rfl) | ⟨_, rfl⟩ <;> rcases hx2 with h | h | ⟨_, h⟩ <;> cases h
  have hTailQ : ∀ x ∈ TailQ, ∀ y ∈ lockedSixPart k 0 ∪ lockedSixPart k 3, y ∉ TailQ →
      (lockedSixGraph k).Adj x y → y = fnY0Yt k ⟨0, by omega⟩ := by
    intro x hx y hy hyT hadj
    have hm := mem_lockedSixNbrs_of_adj hk hadj
    have hy_col : lockedSixColor k y = 0 ∨ lockedSixColor k y = 3 := by
      simpa [Finset.mem_union, mem_lockedSixPart] using hy
    simp only [TailQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx hyT
    push Not at hyT
    rcases hx with (rfl | rfl) | ⟨s, rfl⟩
    · simp only [lockedSixNbrs_core, coreNbrs_Y1, List.map_cons, List.map_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hy_col
      · simp at hy_col
      · simp [fnY0Yt_apply]
      · simp at hy_col
      · exact (hyT.1.2 rfl).elim
      · simp at hy_col
    · simp only [lockedSixNbrs_core, coreNbrs_Y2, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hy_col
      · exact (hyT.1.1 rfl).elim
      · simp at hy_col
      · simp at hy_col
      · simp at hy_col
      · exact (hyT.2 _ rfl).elim
      · simp at hy_col
    · rcases yout_adj_in_R0_or_Yc hk hadj hy_col with rfl | ⟨_, rfl⟩
      · exact (hyT.1.2 rfl).elim
      · exact (hyT.2 _ rfl).elim
  refine pairLocked_of_ofFn_ladder hk (by decide) (by omega) (by omega) (by omega)
    (fnR0Rt_inj k) (fnY0Yt_inj k) hD₁ hD₂ hTP hTQ (attach_tailR0_gt hk (.inr rfl))
    hTailQ (fnR0Rt_nonjumping hk) (fnY0Yt_nonjumping hk) ?_
  have hbound : ∀ (p : Fin (k ^ 2 - 2 + 3)) (q : Fin (k ^ 2 - 2 + 2)),
      (lockedSixGraph k).Adj (fnR0Rt k p) (fnY0Yt k q) →
      (p.1 = 0 ∧ q.1 = 0) ∨
      (1 ≤ p.1 ∧ p.1 < k ^ 2 - 2 ∧ p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1) ∨
      (p.1 = k ^ 2 - 2 ∧ k ^ 2 - 2 - 1 ≤ q.1) ∨
      (k ^ 2 - 2 + 1 ≤ p.1 ∧ q.1 = k ^ 2 - 2 + 1) := by
    intro p q hadj
    have hm := mem_lockedSixNbrs_of_adj hk hadj
    simp only [fnR0Rt_apply, fnY0Yt_apply] at hm
    split_ifs at hm
    · omega
    · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · have := (mem_nbrs_rt0_yt0 hk hm).1 rfl; dsimp at this; omega
    · have := (mem_nbrs_rt0_yt0 hk hm).2.1 _ rfl; dsimp at this; omega
    · have := (mem_nbrs_rt0_yt0 hk hm).2.2 rfl; dsimp at this; omega
    · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_rcap1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;> cases h1
    · omega
    · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_rcap2, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 <;> cases h1
    · omega
  intro p₁ p₂ q₁ q₂ hp12 h1 h2'
  have hb1 := hbound p₁ q₁ h1
  have hb2 := hbound p₂ q₂ h2'
  exact Fin.le_def.mpr (by omega)

private lemma pairLocked_0_5 {k : ℕ} (hk : 2 ≤ k) :
    PairLocked k (lockedSixPart k 0) (lockedSixPart k 5) := by
  have h2 : 2 ≤ k ^ 2 := by nlinarith
  obtain ⟨hD₁, hTP⟩ := decomp_R_gt k 0
  let TailQ : Finset (LockedSixVertex k) :=
    {.core (.Y2 2)} ∪ Finset.univ.image (fun s ↦ LockedSixVertex.yout s 2)
  have hmemQ : ∀ x, x ∈ (List.ofFn (fnY1Y0Yt k)).toFinset ↔
      x = .core (.Y1 2) ∨ x = .core (.Y0 2) ∨ x = .ycap 2 ∨ ∃ t, x = .yt t 2 := by
    intro x
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; rw [fnY1Y0Yt_apply]; split_ifs <;> simp
    · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [fnY1Y0Yt_apply]⟩
      · exact ⟨⟨1, by omega⟩, by simp [fnY1Y0Yt_apply]⟩
      · exact ⟨⟨k ^ 2 - 2 + 2, by omega⟩, by simp [fnY1Y0Yt_apply]⟩
      · exact ⟨⟨t.1 + 2, by omega⟩, by simp [fnY1Y0Yt_apply, t.2]⟩
  have hD₂ : lockedSixPart k 5 = TailQ ∪ (List.ofFn (fnY1Y0Yt k)).toFinset := by
    have h5 : lockedSixPart k 5 =
        ({.core (.Y0 2), .core (.Y1 2), .core (.Y2 2), .ycap 2} : Finset (LockedSixVertex k)) ∪
          Finset.univ.image (fun s ↦ LockedSixVertex.yout s 2) ∪
          Finset.univ.image (fun t ↦ LockedSixVertex.yt t 2) := lockedSixPart_Y_eq k 2
    rw [h5]; ext x
    simp only [TailQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, hmemQ]
    constructor
    · rintro (((rfl | rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨t, rfl⟩) <;> tauto
    · rintro ((rfl | ⟨s, rfl⟩) | (rfl | rfl | rfl | ⟨t, rfl⟩)) <;> tauto
  have hTQ : Disjoint TailQ (List.ofFn (fnY1Y0Yt k)).toFinset := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hmemQ] at hx2
    simp only [TailQ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hx1
    rcases hx1 with rfl | ⟨_, rfl⟩ <;> rcases hx2 with h | h | h | ⟨_, h⟩ <;> cases h
  have hTailP : ∀ x ∈ ({.rcap1 0, .rcap2 0} : Finset (LockedSixVertex k)) ∪
        Finset.univ.image (fun t ↦ LockedSixVertex.rt t 0),
      ∀ y ∈ lockedSixPart k 0 ∪ lockedSixPart k 5,
        y ∉ ({.rcap1 0, .rcap2 0} : Finset (LockedSixVertex k)) ∪
          Finset.univ.image (fun t ↦ LockedSixVertex.rt t 0) →
      (lockedSixGraph k).Adj x y → y = fnR1Gt k 0 ⟨0, by omega⟩ := by
    intro x hx y hy hyT hadj
    exact attach_tailR_rt hk 0 (.inr ⟨rfl, rfl⟩) x hx y (by rwa [Finset.union_comm]) hyT hadj
  have hTailQ : ∀ x ∈ TailQ, ∀ y ∈ lockedSixPart k 0 ∪ lockedSixPart k 5, y ∉ TailQ →
      (lockedSixGraph k).Adj x y → y = fnY1Y0Yt k ⟨0, by omega⟩ := by
    intro x hx y hy hyT hadj
    have hm := mem_lockedSixNbrs_of_adj hk hadj
    have hy_col : lockedSixColor k y = 0 ∨ lockedSixColor k y = 5 := by
      simpa [Finset.mem_union, mem_lockedSixPart] using hy
    simp only [TailQ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hx hyT
    push Not at hyT
    rcases hx with rfl | ⟨s, rfl⟩
    · simp only [lockedSixNbrs_core, coreNbrs_Y2, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hy_col
      · simp [fnY1Y0Yt_apply]
      · simp at hy_col
      · simp at hy_col
      · simp at hy_col
      · exact (hyT.2 _ rfl).elim
      · simp at hy_col
    · rcases yout_adj_in_R0_or_Yc hk hadj hy_col with rfl | ⟨_, rfl⟩
      · exact (hyT.1 rfl).elim
      · exact (hyT.2 _ rfl).elim
  refine pairLocked_of_ofFn_ladder hk (by decide) (by omega) (by omega) (by omega)
    (fnR1Gt_inj k 0) (fnY1Y0Yt_inj k) hD₁ hD₂ hTP hTQ hTailP hTailQ
    (fnR1Gt_nonjumping hk 0) (fnY1Y0Yt_nonjumping hk) ?_
  have hbound : ∀ (p : Fin (k ^ 2 - 2 + 2)) (q : Fin (k ^ 2 - 2 + 3)),
      (lockedSixGraph k).Adj (fnR1Gt k 0 p) (fnY1Y0Yt k q) →
      (p.1 = 0 ∧ q.1 = 0) ∨
      (p.1 = 1 ∧ q.1 ≤ 2) ∨
      (2 ≤ p.1 ∧ p.1 ≤ q.1 ∧ q.1 ≤ p.1 + 1) := by
    intro p q hadj
    have hm := mem_lockedSixNbrs_of_adj hk hadj
    simp only [fnR1Gt_apply, fnY1Y0Yt_apply] at hm
    split_ifs at hm
    · omega
    · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_core, coreNbrs_R0, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · omega
    · omega
    · simp only [lockedSixNbrs_core, coreNbrs_R1, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
      simp only [LockedSixVertex.yt.injEq, Fin.ext_iff] at h1; omega
    · simp only [lockedSixNbrs_core, coreNbrs_R1, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · exact absurd rfl (mem_nbrs_gt2_yt2 hk hm).1
    · exact absurd rfl (mem_nbrs_gt2_yt2 hk hm).2.1
    · have := (mem_nbrs_gt2_yt2 hk hm).2.2.1 _ rfl; dsimp at this; omega
    · have := (mem_nbrs_gt2_yt2 hk hm).2.2.2 rfl; dsimp at this; omega
  intro p₁ p₂ q₁ q₂ hp12 h1 h2'
  have hb1 := hbound p₁ q₁ h1
  have hb2 := hbound p₂ q₂ h2'
  exact Fin.le_def.mpr (by omega)

private lemma pairLocked_3_4 {k : ℕ} (hk : 2 ≤ k) :
    PairLocked k (lockedSixPart k 3) (lockedSixPart k 4) := by
  have h2 : 2 ≤ k ^ 2 := by nlinarith
  let TailP : Finset (LockedSixVertex k) :=
    {.core (.Y0 0), .ycap 0} ∪ Finset.univ.image (fun t ↦ LockedSixVertex.yt t 0)
  let TailQ : Finset (LockedSixVertex k) :=
    {.ycap 1} ∪ Finset.univ.image (fun t ↦ LockedSixVertex.yt t 1)
  have hmemP : ∀ x, x ∈ (List.ofFn (fnY0Out k)).toFinset ↔
      x = .core (.Y1 0) ∨ x = .core (.Y2 0) ∨ ∃ s, x = .yout s 0 := by
    intro x
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; rw [fnY0Out_apply]; split_ifs <;> simp
    · rintro (rfl | rfl | ⟨s, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [fnY0Out_apply]⟩
      · exact ⟨⟨1, by omega⟩, by simp [fnY0Out_apply]⟩
      · refine ⟨⟨k ^ 2 - 2 - 1 - s.1 + 2, by omega⟩, ?_⟩
        simp only [fnY0Out_apply]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hmemQ : ∀ x, x ∈ (List.ofFn (fnY1Out k)).toFinset ↔
      x = .core (.Y0 1) ∨ x = .core (.Y1 1) ∨ x = .core (.Y2 1) ∨ ∃ s, x = .yout s 1 := by
    intro x
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; rw [fnY1Out_apply]; split_ifs <;> simp
    · rintro (rfl | rfl | rfl | ⟨s, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [fnY1Out_apply]⟩
      · exact ⟨⟨1, by omega⟩, by simp [fnY1Out_apply]⟩
      · exact ⟨⟨2, by omega⟩, by simp [fnY1Out_apply]⟩
      · refine ⟨⟨k ^ 2 - 2 - 1 - s.1 + 3, by omega⟩, ?_⟩
        simp only [fnY1Out_apply]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hD₁ : lockedSixPart k 3 = TailP ∪ (List.ofFn (fnY0Out k)).toFinset := by
    have h3 : lockedSixPart k 3 =
        ({.core (.Y0 0), .core (.Y1 0), .core (.Y2 0), .ycap 0} : Finset (LockedSixVertex k)) ∪
          Finset.univ.image (fun s ↦ LockedSixVertex.yout s 0) ∪
          Finset.univ.image (fun t ↦ LockedSixVertex.yt t 0) := lockedSixPart_Y_eq k 0
    rw [h3]; ext x
    simp only [TailP, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, hmemP]
    constructor
    · rintro (((rfl | rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨t, rfl⟩) <;> tauto
    · rintro (((rfl | rfl) | ⟨t, rfl⟩) | (rfl | rfl | ⟨s, rfl⟩)) <;> tauto
  have hD₂ : lockedSixPart k 4 = TailQ ∪ (List.ofFn (fnY1Out k)).toFinset := by
    have h4 : lockedSixPart k 4 =
        ({.core (.Y0 1), .core (.Y1 1), .core (.Y2 1), .ycap 1} : Finset (LockedSixVertex k)) ∪
          Finset.univ.image (fun s ↦ LockedSixVertex.yout s 1) ∪
          Finset.univ.image (fun t ↦ LockedSixVertex.yt t 1) := lockedSixPart_Y_eq k 1
    rw [h4]; ext x
    simp only [TailQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, hmemQ]
    constructor
    · rintro (((rfl | rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨t, rfl⟩) <;> tauto
    · rintro ((rfl | ⟨t, rfl⟩) | (rfl | rfl | rfl | ⟨s, rfl⟩)) <;> tauto
  have hTP : Disjoint TailP (List.ofFn (fnY0Out k)).toFinset := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hmemP] at hx2
    simp only [TailP, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx1
    rcases hx1 with (rfl | rfl) | ⟨_, rfl⟩ <;> rcases hx2 with h | h | ⟨_, h⟩ <;> cases h
  have hTQ : Disjoint TailQ (List.ofFn (fnY1Out k)).toFinset := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hmemQ] at hx2
    simp only [TailQ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hx1
    rcases hx1 with rfl | ⟨_, rfl⟩ <;> rcases hx2 with h | h | h | ⟨_, h⟩ <;> cases h
  have hTailP : ∀ x ∈ TailP, ∀ y ∈ lockedSixPart k 3 ∪ lockedSixPart k 4, y ∉ TailP →
      (lockedSixGraph k).Adj x y → y = fnY0Out k ⟨0, by omega⟩ := by
    intro x hx y hy hyT hadj
    have hm := mem_lockedSixNbrs_of_adj hk hadj
    have hy_col : lockedSixColor k y = 3 ∨ lockedSixColor k y = 4 := by
      simpa [Finset.mem_union, mem_lockedSixPart] using hy
    simp only [TailP, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx hyT
    push Not at hyT
    rcases hx with (rfl | rfl) | ⟨t, rfl⟩
    · simp only [lockedSixNbrs_core, coreNbrs_Y0, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hy_col
      · simp at hy_col
      · simp [fnY0Out_apply]
      · simp at hy_col
      · simp at hy_col
      · simp at hy_col
      · exact (hyT.2 _ rfl).elim
    · simp only [lockedSixNbrs_ycap, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · simp at hy_col
      · simp at hy_col
      · exact (hyT.2 _ rfl).elim
      · simp at hy_col
      · simp at hy_col
    · rcases yt_adj_in_Y hk hadj hy_col with rfl | rfl | ⟨_, rfl⟩
      · exact (hyT.1.1 rfl).elim
      · exact (hyT.1.2 rfl).elim
      · exact (hyT.2 _ rfl).elim
  have hTailQ : ∀ x ∈ TailQ, ∀ y ∈ lockedSixPart k 3 ∪ lockedSixPart k 4, y ∉ TailQ →
      (lockedSixGraph k).Adj x y → y = fnY1Out k ⟨0, by omega⟩ := by
    intro x hx y hy hyT hadj
    have hm := mem_lockedSixNbrs_of_adj hk hadj
    have hy_col : lockedSixColor k y = 3 ∨ lockedSixColor k y = 4 := by
      simpa [Finset.mem_union, mem_lockedSixPart] using hy
    simp only [TailQ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hx hyT
    push Not at hyT
    rcases hx with rfl | ⟨t, rfl⟩
    · simp only [lockedSixNbrs_ycap, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · simp at hy_col
      · simp at hy_col
      · exact (hyT.2 _ rfl).elim
      · simp at hy_col
      · simp at hy_col
    · rcases yt_adj_in_Y hk hadj hy_col with rfl | rfl | ⟨_, rfl⟩
      · simp [fnY1Out_apply]
      · exact (hyT.1 rfl).elim
      · exact (hyT.2 _ rfl).elim
  refine pairLocked_of_ofFn_ladder hk (by decide) (by omega) (by omega) (by omega)
    (fnY0Out_inj k) (fnY1Out_inj k) hD₁ hD₂ hTP hTQ hTailP hTailQ
    (fnY0Out_nonjumping hk) (fnY1Out_nonjumping hk) ?_
  have hbound : ∀ (p : Fin (k ^ 2 - 2 + 2)) (q : Fin (k ^ 2 - 2 + 3)),
      (lockedSixGraph k).Adj (fnY0Out k p) (fnY1Out k q) →
      (p.1 = 0 ∧ q.1 = 0) ∨
      (p.1 = 1 ∧ q.1 ≤ 3) ∨
      (2 ≤ p.1 ∧ p.1 + 1 ≤ q.1 ∧ q.1 ≤ p.1 + 2) := by
    intro p q hadj
    have hm := mem_lockedSixNbrs_of_adj hk hadj
    simp only [fnY0Out_apply, fnY1Out_apply] at hm
    split_ifs at hm
    · omega
    · simp only [lockedSixNbrs_core, coreNbrs_Y1, List.map_cons, List.map_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_core, coreNbrs_Y1, List.map_cons, List.map_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · simp only [lockedSixNbrs_core, coreNbrs_Y1, List.map_cons, List.map_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
    · omega
    · omega
    · omega
    · simp only [lockedSixNbrs_core, coreNbrs_Y2, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> try cases h1
      · simp at h1
      · simp only [LockedSixVertex.yout.injEq, Fin.ext_iff] at h1; omega
    · exact absurd rfl (mem_nbrs_yout0_yout1 hk hm).1
    · exact absurd rfl (mem_nbrs_yout0_yout1 hk hm).2.1
    · exact absurd rfl (mem_nbrs_yout0_yout1 hk hm).2.2.1
    · have := (mem_nbrs_yout0_yout1 hk hm).2.2.2 _ rfl; dsimp at this; omega
  intro p₁ p₂ q₁ q₂ hp12 h1 h2'
  have hb1 := hbound p₁ q₁ h1
  have hb2 := hbound p₂ q₂ h2'
  exact Fin.le_def.mpr (by omega)

/-! ### 3. Lockedness and Theorem 2 -/

private lemma pairLocked_all {k : ℕ} (hk : 2 ≤ k) (i j : Fin 6) (hij : i ≠ j) :
    PairLocked k (lockedSixPart k i) (lockedSixPart k j) := by
  have h01 := pairLocked_0_1 hk
  have h12 : PairLocked k (lockedSixPart k 1) (lockedSixPart k 2) := by
    simpa using pairLocked_map_rot h01
  have h20 : PairLocked k (lockedSixPart k 2) (lockedSixPart k 0) := by
    simpa using pairLocked_map_rot h12
  have h03 := pairLocked_0_3 hk
  have h14 : PairLocked k (lockedSixPart k 1) (lockedSixPart k 4) := by
    simpa using pairLocked_map_rot h03
  have h25 : PairLocked k (lockedSixPart k 2) (lockedSixPart k 5) := by
    simpa using pairLocked_map_rot h14
  have h04 := pairLocked_0_4 hk
  have h15 : PairLocked k (lockedSixPart k 1) (lockedSixPart k 5) := by
    simpa using pairLocked_map_rot h04
  have h23 : PairLocked k (lockedSixPart k 2) (lockedSixPart k 3) := by
    simpa using pairLocked_map_rot h15
  have h05 := pairLocked_0_5 hk
  have h13 : PairLocked k (lockedSixPart k 1) (lockedSixPart k 3) := by
    simpa using pairLocked_map_rot h05
  have h24 : PairLocked k (lockedSixPart k 2) (lockedSixPart k 4) := by
    simpa using pairLocked_map_rot h13
  have h34 := pairLocked_3_4 hk
  have h45 : PairLocked k (lockedSixPart k 4) (lockedSixPart k 5) := by
    simpa using pairLocked_map_rot h34
  have h53 : PairLocked k (lockedSixPart k 5) (lockedSixPart k 3) := by
    simpa using pairLocked_map_rot h45
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact pairLocked_symm h20
  · exact h03
  · exact h04
  · exact h05
  · exact pairLocked_symm h01
  · exact (hij rfl).elim
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h20
  · exact pairLocked_symm h12
  · exact (hij rfl).elim
  · exact h23
  · exact h24
  · exact h25
  · exact pairLocked_symm h03
  · exact pairLocked_symm h13
  · exact pairLocked_symm h23
  · exact (hij rfl).elim
  · exact h34
  · exact pairLocked_symm h53
  · exact pairLocked_symm h04
  · exact pairLocked_symm h14
  · exact pairLocked_symm h24
  · exact pairLocked_symm h34
  · exact (hij rfl).elim
  · exact h45
  · exact pairLocked_symm h05
  · exact pairLocked_symm h15
  · exact pairLocked_symm h25
  · exact h53
  · exact pairLocked_symm h45
  · exact (hij rfl).elim

/-- The `6`-districting `lockedSixDistricting k hk` is locked under ReCom moves for all `k ≥ 2`. -/
theorem isLockedDistricting_lockedSixDistricting {k : ℕ} (hk : 2 ≤ k) :
    (lockedSixGraph k).IsLockedDistricting Finset.univ (2 * k ^ 2)
      ⟨lockedSixDistricting k hk, isDistricting_lockedSixDistricting hk⟩ := by
  intro D₁ hD₁ D₂ hD₂ hne
  rw [lockedSixDistricting_parts] at hD₁ hD₂
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD₁
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD₂
  exact pairLocked_iff.mp (pairLocked_all hk i j (fun h ↦ hne (congrArg (lockedSixPart k) h)))

/-- **Theorem 2**: For every `k ≥ 6`, `lockedSixGraph k` is a planar
inner-triangulation on `12 * k ^ 2` vertices of maximum degree `8` admitting a locked `6`-district
configuration in which each district has `2 * k ^ 2` vertices. -/
theorem locked_six_districts_family {k : ℕ} (hk : 6 ≤ k) :
    Fintype.card (LockedSixVertex k) = 12 * k ^ 2 ∧
    (lockedSixGraph k).IsPlanarDrawing (lockedSixPlacement k)
      (fun u v _ ↦ _root_.Path.segment (lockedSixPlacement k u) (lockedSixPlacement k v)) ∧
    (let D := planarDrawingSet (lockedSixGraph k) (lockedSixPlacement k)
       (fun u v _ ↦ _root_.Path.segment (lockedSixPlacement k u) (lockedSixPlacement k v))
     (∀ f : ConnectedComponents ↥Dᶜ, Bornology.IsBounded (faceSet D f) →
       ∃ a b d : LockedSixVertex k, (lockedSixGraph k).IsClique {a, b, d} ∧
         0 < triOrient (lockedSixPlacement k a) (lockedSixPlacement k b)
           (lockedSixPlacement k d) ∧
         faceSet D f = openTriSet (lockedSixPlacement k a) (lockedSixPlacement k b)
           (lockedSixPlacement k d) ∧
         frontier (faceSet D f) =
           closedSegSet (lockedSixPlacement k a) (lockedSixPlacement k b) ∪
           closedSegSet (lockedSixPlacement k b) (lockedSixPlacement k d) ∪
           closedSegSet (lockedSixPlacement k d) (lockedSixPlacement k a)) ∧
     (∃ f_ext : ConnectedComponents ↥Dᶜ, ¬ Bornology.IsBounded (faceSet D f_ext))) ∧
    (lockedSixGraph k).maxDegree = 8 ∧
    ∃ (P : Finpartition (Finset.univ : Finset (LockedSixVertex k)))
      (hP : (lockedSixGraph k).IsDistricting Finset.univ (2 * k ^ 2) P),
      P.parts.card = 6 ∧
      (lockedSixGraph k).IsLockedDistricting Finset.univ (2 * k ^ 2) ⟨P, hP⟩ := by
  have hk2 : 2 ≤ k := by omega
  exact ⟨card_lockedSixVertex hk2, isPlanarDrawing_lockedSixGraph hk2,
    faces_characterization_lockedSixGraph hk2, maxDegree_lockedSixGraph hk2,
    lockedSixDistricting k hk2, isDistricting_lockedSixDistricting hk2,
    card_lockedSixDistricting_parts hk2, isLockedDistricting_lockedSixDistricting hk2⟩

end Papers.arxiv_2606_10152
