module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01007.EdgeDiscoveryPreproc
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.IntervalCases

/-!
# Edge Discovery Queries and Lemma 2

This module completes **Lemma 2** (`lemma:edge_discovery`, `main.tex:184–196`) on top of
`EdgeDiscoveryPreproc.lean`, implementing the `O(1 + occ)` worst-case query program
`edgeDiscQueryCode` and proving its exact correctness, duplicate-free output, data-structure
preservation without cleanup, and concrete joint non-vacuity witness.

## Main definitions

* `Papers.arxiv_2607_01007.edgeDiscQueryCode`: `O(1 + occ)` worst-case edge-discovery query
  program.

## Main results

* `Papers.arxiv_2607_01007.edgeDiscQueryCode_spec`: answers any `[i, j]` query in `O(1 + occ)`
  time with exact duplicate-free output matching `A.stepSet` and preserving `EdgeDiscRep`.
* `Papers.arxiv_2607_01007.lemma_edge_discovery`: **Lemma 2** (`main.tex:194–196`).
* `Papers.arxiv_2607_01007.lemma_edge_discovery_witness`: concrete non-vacuity witness on a
  4-vertex, 4-edge Wheeler NFA.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM EdReg

/-! ### Phase 2: `O(1 + occ)` Edge Discovery Query -/

/-- Loop 1 of `edgeDiscQueryCode`: for `k = 0..occ-1`, reads first-occurrence edge index
`w = tmpOut[k]`, sets `Q[k] ← L[w]`, and sets `Elo[L[w]] ← Head[w]`. -/
@[expose]
def edQueryLoop1Code : Code .standard 56 :=
  (ram[ edS0 ← #0 ]).seq
  (Code.loop (.lt edS0 edOcc)
    (ram[
      edS5 ← edTmpOut + edS0;
      edS5 ← *edS5;
      edS3 ← edL + edS5;
      edS3 ← *edS3;
      edS4 ← edQ + edS0;
      *edS4 ← edS3;
      edS5 ← edHead + edS5;
      edS5 ← *edS5;
      edS4 ← edElo + edS3;
      *edS4 ← edS5;
      edS0 ← edS0 + edOne
    ]))

/-- Loop 2 of `edgeDiscQueryCode`: for `k = 0..occ-1`, reads last-occurrence edge index
`w' = tmpOut[k]` and sets `Ehi[L[w']] ← Head[w']`. -/
@[expose]
def edQueryLoop2Code : Code .standard 56 :=
  (ram[ edS0 ← #0 ]).seq
  (Code.loop (.lt edS0 edOcc)
    (ram[
      edS5 ← edTmpOut + edS0;
      edS5 ← *edS5;
      edS3 ← edL + edS5;
      edS3 ← *edS3;
      edS5 ← edHead + edS5;
      edS5 ← *edS5;
      edS4 ← edEhi + edS3;
      *edS4 ← edS5;
      edS0 ← edS0 + edOne
    ]))

/-- Complete `O(1 + occ)` edge-discovery query program (Lemma 2, `main.tex:189–196`): given
`EdgeDiscRep A code m eb` and interval endpoints `edI = i`, `edJ = j` (`i ≤ j < n`), returns the
number of distinct outgoing labels `occ` in `edOcc`, stores their duplicate-free rank-space labels
in `Q[0..occ-1]`, and stores the exact target intervals `[Elo[a'], Ehi[a']]` for each `a' = Q[k]`.
-/
@[expose]
def edgeDiscQueryCode : Code .standard 56 :=
  (ram[
    edOne ← #1;
    edZero ← #0;
    edOutOff ← edEb + edOne;
    edS0 ← edOutOff + edI;
    edS1 ← *edS0;
    edS0 ← edJ + edOne;
    edS0 ← edOutOff + edS0;
    edS2 ← *edS0
  ]).seq
  (Code.branch (.lt edS1 edS2)
    ((ram[
      edS0 ← edEb + edN;
      edS3 ← #2;
      edL ← edS0 + edS3;
      edHead ← edL + edM;
      edS3 ← #3;
      edS4 ← edS3 * edM;
      edQ ← edL + edS4;
      edElo ← edQ + edM;
      edEhi ← edElo + edM;
      edTmpOut ← edEhi + edM;
      edS3 ← edTmpOut + edM;
      edS4 ← edS2 - edOne;
      edCN ← edM;
      edCCb ← edS3;
      edCL ← edS1;
      edCR ← edS4;
      edCOut ← edTmpOut
    ]).seq (((crqQueryCode false).rename edCrqEmbed).seq
    ((ram[ edOcc ← edCOcc ]).seq (edQueryLoop1Code.seq
    ((ram[
      edS3 ← #19;
      edS4 ← edS3 * edM;
      edS3 ← edL + edS4;
      edS4 ← #7;
      edS3 ← edS3 + edS4;
      edS4 ← edS2 - edOne;
      edCN ← edM;
      edCCb ← edS3;
      edCL ← edS1;
      edCR ← edS4;
      edCOut ← edTmpOut
    ]).seq (((crqQueryCode true).rename edCrqEmbed).seq edQueryLoop2Code))))))
    (ram[ edOcc ← #0 ]))

private theorem edQ_ne_edElo {eb n m k r : ℕ} (hk : k < m) :
    edQAddr eb n m + k ≠ edEloAddr eb n m + r := by lia
private theorem edTmp_ne_edQ {eb n m k₁ k₂ : ℕ} (hk₂ : k₂ < m) :
    edTmpOutAddr eb n m + k₁ ≠ edQAddr eb n m + k₂ := by lia
private theorem edL_ne_edQ {eb n m e k : ℕ} (he : e < m) :
    edLAddr eb n + e ≠ edQAddr eb n m + k := by lia
private theorem edH_ne_edQ {eb n m e k : ℕ} (he : e < m) :
    edHeadAddr eb n m + e ≠ edQAddr eb n m + k := by lia

private theorem edQueryLoop1_spec {n m w eb occ : ℕ}
    (hfitS : Fits w (eb + 3 * n + 35 * m + 32)) (hocc : occ ≤ m)
    {x : Data 56}
    (hOcc : x.regs edOcc = occ) (h1 : x.regs edOne = 1)
    (hL : x.regs edL = edLAddr eb n) (hH : x.regs edHead = edHeadAddr eb n m)
    (hQ : x.regs edQ = edQAddr eb n m) (hElo : x.regs edElo = edEloAddr eb n m)
    (hTmp : x.regs edTmpOut = edTmpOutAddr eb n m)
    (hw_lt : ∀ k < occ, x.mem (edTmpOutAddr eb n m + k) < m)
    (hr_lt : ∀ k < occ, x.mem (edLAddr eb n + x.mem (edTmpOutAddr eb n m + k)) < m)
    (hr_inj : ∀ k₁ k₂, k₁ < occ → k₂ < occ →
      x.mem (edLAddr eb n + x.mem (edTmpOutAddr eb n m + k₁)) =
      x.mem (edLAddr eb n + x.mem (edTmpOutAddr eb n m + k₂)) → k₁ = k₂) :
    ∃ y, ExecWithin w edQueryLoop1Code x y (13 * occ + 3) ∧
      (∀ r : Fin 56, r ≠ edS0 → r ≠ edS3 → r ≠ edS4 → r ≠ edS5 → y.regs r = x.regs r) ∧
      (∀ k < occ,
        let wk := x.mem (edTmpOutAddr eb n m + k)
        let rk := x.mem (edLAddr eb n + wk)
        y.mem (edQAddr eb n m + k) = rk ∧
        y.mem (edEloAddr eb n m + rk) = x.mem (edHeadAddr eb n m + wk)) ∧
      Modifies (Block.mk (edQAddr eb n m) (2 * m)).footprint x.mem y.mem := by
  let s₀ := x.set edS0 0
  have hs₀ : ExecWithin (B := .standard) w (ram[ edS0 ← #0 ]) x s₀ 1 :=
    ExecWithin.const (hfitS.of_le (by lia))
  let body : Code .standard 56 := ram[
    edS5 ← edTmpOut + edS0; edS5 ← *edS5; edS3 ← edL + edS5; edS3 ← *edS3;
    edS4 ← edQ + edS0; *edS4 ← edS3; edS5 ← edHead + edS5; edS5 ← *edS5;
    edS4 ← edElo + edS3; *edS4 ← edS5; edS0 ← edS0 + edOne ]
  let Inv (k : ℕ) (s : Data 56) : Prop :=
    (∀ r : Fin 56, r ≠ edS0 → r ≠ edS3 → r ≠ edS4 → r ≠ edS5 → s.regs r = x.regs r) ∧
    k ≤ occ ∧
    (∀ j < k,
      let wj := x.mem (edTmpOutAddr eb n m + j)
      let rj := x.mem (edLAddr eb n + wj)
      s.mem (edQAddr eb n m + j) = rj ∧
      s.mem (edEloAddr eb n m + rj) = x.mem (edHeadAddr eb n m + wj)) ∧
    Modifies (Block.mk (edQAddr eb n m) (2 * m)).footprint x.mem s.mem
  obtain ⟨y, hy, hInvy, _⟩ := ExecWithin.loop_count (w := w) (index := edS0) (limit := edOcc)
    (N := occ) (T := 11) (body := body) (x := s₀) Inv
    (fun s hs ↦ (hs.1 edOcc (by
      decide) (by decide) (by decide) (by decide)).trans hOcc) (by
    intro s hs hlt
    obtain ⟨hreg, _, hdone, hmod⟩ := hs
    set k := s.regs edS0 with hk_reg
    set wk := x.mem (edTmpOutAddr eb n m + k)
    set rk := x.mem (edLAddr eb n + wk)
    set vk := x.mem (edHeadAddr eb n m + wk)
    have hwk_lt : wk < m := hw_lt k hlt
    have hrk_lt : rk < m := hr_lt k hlt
    have hm_tmp : s.mem (edTmpOutAddr eb n m + k) = wk :=
      hmod _ (by simp only [Block.mem_footprint, Block.Owns]; lia)
    have hm_L : s.mem (edLAddr eb n + wk) = rk :=
      hmod _ (by simp only [Block.mem_footprint, Block.Owns]; lia)
    have hm_H : s.mem (edHeadAddr eb n m + wk) = vk :=
      hmod _ (by simp only [Block.mem_footprint, Block.Owns]; lia)
    have hs1 : s.regs edOne = 1 :=
      (hreg edOne (by decide) (by decide) (by decide) (by decide)).trans h1
    have hsL : s.regs edL = edLAddr eb n :=
      (hreg edL (by decide) (by decide) (by decide) (by decide)).trans hL
    have hsH : s.regs edHead = edHeadAddr eb n m :=
      (hreg edHead (by decide) (by decide) (by decide) (by decide)).trans hH
    have hsQ : s.regs edQ = edQAddr eb n m :=
      (hreg edQ (by decide) (by decide) (by decide) (by decide)).trans hQ
    have hsElo : s.regs edElo = edEloAddr eb n m :=
      (hreg edElo (by decide) (by decide) (by decide) (by decide)).trans hElo
    have hsTmp : s.regs edTmpOut = edTmpOutAddr eb n m :=
      (hreg edTmpOut (by decide) (by decide) (by decide) (by decide)).trans hTmp
    obtain ⟨s', hs', hs'_reg, hs'_k, hs'_mem⟩ :
        ∃ z, ExecWithin w body s z 11 ∧
          (∀ r : Fin 56, r ≠ edS0 → r ≠ edS3 → r ≠ edS4 → r ≠ edS5 → z.regs r = s.regs r) ∧
          z.regs edS0 = k + 1 ∧
          z.mem = Function.update (Function.update s.mem (edQAddr eb n m + k) rk)
            (edEloAddr eb n m + rk) vk := by
        refine WP.exists_execWithin (by
        dsimp only [body]
        wram_exec [hs1, hsL, hsH, hsQ, hsElo, hsTmp, ← hk_reg]
        · refine ⟨fun r h1 h2 h3 h4 ↦ by
          wram_simp [h1, h2, h3, h4], by wram_simp, ?_⟩
          simp only [Data.write_mem, Data.set_mem, hm_tmp, hm_L]
          rw [Function.update_of_ne (edH_ne_edQ hwk_lt), hm_H]
        all_goals exact hfitS.of_le (by
          (try rw [hm_tmp]); (try rw [hm_L]);
          lia))
    refine ⟨s', hs',
      ⟨fun r h1 h2 h3 h4 ↦ (hs'_reg r h1 h2 h3 h4).trans (hreg r h1 h2 h3 h4),
       by omega, ?_, ?_⟩, hs'_k⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [hs'_mem]
        exact ⟨by rw [Function.update_of_ne (edQ_ne_edElo (by omega)), Function.update_self],
          Function.update_self _ _ _⟩
      · have hjlt : j < k := by
          lia
        have hne_r : x.mem (edLAddr eb n + x.mem (edTmpOutAddr eb n m + j)) ≠ rk :=
          fun h ↦ hjk (hr_inj j k (by lia) hlt h)
        rw [hs'_mem]
        exact ⟨by rw [Function.update_of_ne (edQ_ne_edElo (by lia)),
            Function.update_of_ne (by lia)]; exact (hdone j hjlt).1,
          by
            rw [Function.update_of_ne (fun h ↦ hne_r (Nat.add_left_cancel h)),
            Function.update_of_ne (Ne.symm (edQ_ne_edElo (by omega)))]; exact (hdone j hjlt).2⟩
    · intro a ha
      have h1 : a ≠ edEloAddr eb n m + rk := fun h ↦ ha (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)
      have h2 : a ≠ edQAddr eb n m + k := fun h ↦ ha (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)
      rw [hs'_mem, Function.update_of_ne h1, Function.update_of_ne h2]
      exact hmod a ha)
    (by simp only [s₀, Data.set_regs, Function.update_self]; exact Nat.zero_le _)
    ⟨fun r h1 _ _ _ ↦ by
     simp only [s₀, Data.set_regs, Function.update_of_ne h1],
     by simp only [s₀, Data.set_regs, Function.update_self]; exact Nat.zero_le _,
     fun _ h ↦ by
     simp only [s₀, Data.set_regs, Function.update_self] at h; omega,
     fun _ _ ↦ rfl⟩
  have hchain := hs₀.seq hy
  rw [show s₀.regs edS0 = 0 by simp [s₀], Nat.sub_zero] at hchain
  exact ⟨y, hchain.mono (by omega), hInvy.1, hInvy.2.2.1, hInvy.2.2.2⟩

private theorem edQueryLoop2_spec {n m w eb occ : ℕ}
    (hfitS : Fits w (eb + 3 * n + 35 * m + 32)) (hocc : occ ≤ m)
    {x : Data 56}
    (hOcc : x.regs edOcc = occ) (h1 : x.regs edOne = 1)
    (hL : x.regs edL = edLAddr eb n) (hH : x.regs edHead = edHeadAddr eb n m)
    (hEhi : x.regs edEhi = edEhiAddr eb n m) (hTmp : x.regs edTmpOut = edTmpOutAddr eb n m)
    (hw_lt : ∀ k < occ, x.mem (edTmpOutAddr eb n m + k) < m)
    (hr_lt : ∀ k < occ, x.mem (edLAddr eb n + x.mem (edTmpOutAddr eb n m + k)) < m)
    (hr_inj : ∀ k₁ k₂, k₁ < occ → k₂ < occ →
      x.mem (edLAddr eb n + x.mem (edTmpOutAddr eb n m + k₁)) =
      x.mem (edLAddr eb n + x.mem (edTmpOutAddr eb n m + k₂)) → k₁ = k₂) :
    ∃ y, ExecWithin w edQueryLoop2Code x y (11 * occ + 3) ∧
      (∀ r : Fin 56, r ≠ edS0 → r ≠ edS3 → r ≠ edS4 → r ≠ edS5 → y.regs r = x.regs r) ∧
      (∀ k < occ,
        let wk := x.mem (edTmpOutAddr eb n m + k)
        let rk := x.mem (edLAddr eb n + wk)
        y.mem (edEhiAddr eb n m + rk) = x.mem (edHeadAddr eb n m + wk)) ∧
      Modifies (Block.mk (edEhiAddr eb n m) m).footprint x.mem y.mem := by
  let s₀ := x.set edS0 0
  have hs₀ : ExecWithin (B := .standard) w (ram[ edS0 ← #0 ]) x s₀ 1 :=
    ExecWithin.const (hfitS.of_le (by lia))
  let body : Code .standard 56 := ram[
    edS5 ← edTmpOut + edS0; edS5 ← *edS5; edS3 ← edL + edS5; edS3 ← *edS3;
    edS5 ← edHead + edS5; edS5 ← *edS5; edS4 ← edEhi + edS3; *edS4 ← edS5;
    edS0 ← edS0 + edOne ]
  let Inv (k : ℕ) (s : Data 56) : Prop :=
    (∀ r : Fin 56, r ≠ edS0 → r ≠ edS3 → r ≠ edS4 → r ≠ edS5 → s.regs r = x.regs r) ∧
    k ≤ occ ∧
    (∀ j < k,
      let wj := x.mem (edTmpOutAddr eb n m + j)
      let rj := x.mem (edLAddr eb n + wj)
      s.mem (edEhiAddr eb n m + rj) = x.mem (edHeadAddr eb n m + wj)) ∧
    Modifies (Block.mk (edEhiAddr eb n m) m).footprint x.mem s.mem
  obtain ⟨y, hy, hInvy, _⟩ := ExecWithin.loop_count (w := w) (index := edS0) (limit := edOcc)
    (N := occ) (T := 9) (body := body) (x := s₀) Inv
    (fun s hs ↦ (hs.1 edOcc (by
      decide) (by decide) (by decide) (by decide)).trans hOcc) (by
    intro s hs hlt
    obtain ⟨hreg, _, hdone, hmod⟩ := hs
    set k := s.regs edS0 with hk_reg
    set wk := x.mem (edTmpOutAddr eb n m + k)
    set rk := x.mem (edLAddr eb n + wk)
    set vk := x.mem (edHeadAddr eb n m + wk)
    have hwk_lt : wk < m := hw_lt k hlt
    have hrk_lt : rk < m := hr_lt k hlt
    have hm_tmp : s.mem (edTmpOutAddr eb n m + k) = wk :=
      hmod _ (by simp only [Block.mem_footprint, Block.Owns]; lia)
    have hm_L : s.mem (edLAddr eb n + wk) = rk :=
      hmod _ (by simp only [Block.mem_footprint, Block.Owns]; lia)
    have hm_H : s.mem (edHeadAddr eb n m + wk) = vk :=
      hmod _ (by simp only [Block.mem_footprint, Block.Owns]; lia)
    have hs1 : s.regs edOne = 1 :=
      (hreg edOne (by decide) (by decide) (by decide) (by decide)).trans h1
    have hsL : s.regs edL = edLAddr eb n :=
      (hreg edL (by decide) (by decide) (by decide) (by decide)).trans hL
    have hsH : s.regs edHead = edHeadAddr eb n m :=
      (hreg edHead (by decide) (by decide) (by decide) (by decide)).trans hH
    have hsEhi : s.regs edEhi = edEhiAddr eb n m :=
      (hreg edEhi (by decide) (by decide) (by decide) (by decide)).trans hEhi
    have hsTmp : s.regs edTmpOut = edTmpOutAddr eb n m :=
      (hreg edTmpOut (by decide) (by decide) (by decide) (by decide)).trans hTmp
    obtain ⟨s', hs', hs'_reg, hs'_k, hs'_mem⟩ :
        ∃ z, ExecWithin w body s z 9 ∧
          (∀ r : Fin 56, r ≠ edS0 → r ≠ edS3 → r ≠ edS4 → r ≠ edS5 → z.regs r = s.regs r) ∧
          z.regs edS0 = k + 1 ∧
          z.mem = Function.update s.mem (edEhiAddr eb n m + rk) vk := by
        refine WP.exists_execWithin (by
        dsimp only [body]
        wram_exec [hs1, hsL, hsH, hsEhi, hsTmp, ← hk_reg]
        · refine ⟨fun r h1 h2 h3 h4 ↦ by
          wram_simp [h1, h2, h3, h4], by wram_simp, ?_⟩
          simp only [Data.write_mem, Data.set_mem, hm_tmp, hm_L, hm_H]
        all_goals exact hfitS.of_le (by
          (try rw [hm_tmp]); (try rw [hm_L]);
          lia))
    refine ⟨s', hs',
      ⟨fun r h1 h2 h3 h4 ↦ (hs'_reg r h1 h2 h3 h4).trans (hreg r h1 h2 h3 h4),
       by omega, ?_, ?_⟩, hs'_k⟩
    · intro j hj
      dsimp only
      by_cases hjk : j = k
      · subst hjk; rw [hs'_mem, Function.update_self]
      · have hne_r : x.mem (edLAddr eb n + x.mem (edTmpOutAddr eb n m + j)) ≠ rk :=
          fun h ↦ hjk (hr_inj j k (by lia) hlt h)
        rw [hs'_mem, Function.update_of_ne (fun h ↦ hne_r (Nat.add_left_cancel h))]
        exact hdone j (by lia)
    · intro a ha
      have h1 : a ≠ edEhiAddr eb n m + rk := fun h ↦ ha (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)
      rw [hs'_mem, Function.update_of_ne h1]; exact hmod a ha)
    (by simp only [s₀, Data.set_regs, Function.update_self]; exact Nat.zero_le _)
    ⟨fun r h1 _ _ _ ↦ by
     simp only [s₀, Data.set_regs, Function.update_of_ne h1],
     by simp only [s₀, Data.set_regs, Function.update_self]; exact Nat.zero_le _,
     fun _ h ↦ by
     simp only [s₀, Data.set_regs, Function.update_self] at h; omega,
     fun _ _ ↦ rfl⟩
  have hchain := hs₀.seq hy
  rw [show s₀.regs edS0 = 0 by simp [s₀], Nat.sub_zero] at hchain
  exact ⟨y, hchain.mono (by omega), hInvy.1, hInvy.2.2.1, hInvy.2.2.2⟩

private theorem edQueryPtrCode_spec {n m w eb i j ie je : ℕ}
    (hfitS : Fits w (eb + 3 * n + 35 * m + 32)) (hje : je ≤ m) (hlt : ie < je)
    {s₀ : Data 56}
    (s₀N : s₀.regs edN = n) (s₀M : s₀.regs edM = m) (s₀Eb : s₀.regs edEb = eb)
    (s₀I : s₀.regs edI = i) (s₀J : s₀.regs edJ = j) (s₀1 : s₀.regs edOne = 1)
    (s₀S1 : s₀.regs edS1 = ie) (s₀S2 : s₀.regs edS2 = je) :
    let ptrCode : Code .standard 56 := ram[
      edS0 ← edEb + edN; edS3 ← #2; edL ← edS0 + edS3; edHead ← edL + edM;
      edS3 ← #3; edS4 ← edS3 * edM; edQ ← edL + edS4; edElo ← edQ + edM;
      edEhi ← edElo + edM; edTmpOut ← edEhi + edM; edS3 ← edTmpOut + edM;
      edS4 ← edS2 - edOne;
      edCN ← edM; edCCb ← edS3; edCL ← edS1; edCR ← edS4; edCOut ← edTmpOut ]
    ∃ z, ExecWithin w ptrCode s₀ z 17 ∧ z.mem = s₀.mem ∧
      z.regs edN = n ∧ z.regs edM = m ∧ z.regs edEb = eb ∧
      z.regs edI = i ∧ z.regs edJ = j ∧ z.regs edOne = 1 ∧
      z.regs edS1 = ie ∧ z.regs edS2 = je ∧
      z.regs edL = edLAddr eb n ∧ z.regs edHead = edHeadAddr eb n m ∧
      z.regs edQ = edQAddr eb n m ∧ z.regs edElo = edEloAddr eb n m ∧
      z.regs edEhi = edEhiAddr eb n m ∧ z.regs edTmpOut = edTmpOutAddr eb n m ∧
      z.regs (edCrqEmbed CRQReg.cN) = m ∧
      z.regs (edCrqEmbed CRQReg.cCb) = edCrqFirstAddr eb n m ∧
      z.regs (edCrqEmbed CRQReg.cL) = ie ∧ z.regs (edCrqEmbed CRQReg.cR) = je - 1 ∧
      z.regs (edCrqEmbed CRQReg.cOut) = edTmpOutAddr eb n m := by
  intro ptrCode
  have hL_eq : eb + n + 2 = edLAddr eb n := rfl
  have hH_eq : edLAddr eb n + m = edHeadAddr eb n m := by lia
  have hQ_eq : edLAddr eb n + 3 * m = edQAddr eb n m := by lia
  have hElo_eq : edQAddr eb n m + m = edEloAddr eb n m := by lia
  have hEhi_eq : edEloAddr eb n m + m = edEhiAddr eb n m := by lia
  have hTmp_eq : edEhiAddr eb n m + m = edTmpOutAddr eb n m := by lia
  have hCF_eq : edTmpOutAddr eb n m + m = edCrqFirstAddr eb n m := by lia
  refine WP.exists_execWithin (by
    dsimp only [ptrCode]
    wram_exec [s₀N, s₀M, s₀Eb, s₀1, s₀S1, s₀S2]
    exact ⟨rfl, by
      wram_simp [s₀N], by wram_simp [s₀M], by wram_simp [s₀Eb],
      by wram_simp [s₀I], by wram_simp [s₀J], by wram_simp [s₀1],
      by wram_simp [s₀S1], by wram_simp [s₀S2],
      by wram_simp [hL_eq], by wram_simp [hL_eq, hH_eq],
      by wram_simp [hL_eq, hQ_eq], by wram_simp [hL_eq, hQ_eq, hElo_eq],
      by wram_simp [hL_eq, hQ_eq, hElo_eq, hEhi_eq],
      by wram_simp [hL_eq, hQ_eq, hElo_eq, hEhi_eq, hTmp_eq],
      by wram_simp, by wram_simp [hL_eq, hQ_eq, hElo_eq, hEhi_eq, hTmp_eq, hCF_eq],
      by wram_simp, by wram_simp,
      by wram_simp [hL_eq, hQ_eq, hElo_eq, hEhi_eq, hTmp_eq]⟩)

private theorem edQueryPrep2_spec {n m w eb ie je : ℕ}
    (hfitS : Fits w (eb + 3 * n + 35 * m + 32)) (hje : je ≤ m) (hlt : ie < je)
    {s₄ : Data 56}
    (s₄M : s₄.regs edM = m) (s₄1 : s₄.regs edOne = 1)
    (s₄L : s₄.regs edL = edLAddr eb n) (s₄Tmp : s₄.regs edTmpOut = edTmpOutAddr eb n m)
    (s₄S1 : s₄.regs edS1 = ie) (s₄S2 : s₄.regs edS2 = je) :
    let prep2 : Code .standard 56 := ram[
      edS3 ← #19; edS4 ← edS3 * edM; edS3 ← edL + edS4; edS4 ← #7; edS3 ← edS3 + edS4;
      edS4 ← edS2 - edOne;
      edCN ← edM; edCCb ← edS3; edCL ← edS1; edCR ← edS4; edCOut ← edTmpOut ]
    ∃ z, ExecWithin w prep2 s₄ z 11 ∧ z.mem = s₄.mem ∧
      (∀ r : Fin 56, r.val < 16 → z.regs r = s₄.regs r) ∧
      z.regs (edCrqEmbed CRQReg.cN) = m ∧
      z.regs (edCrqEmbed CRQReg.cCb) = edCrqLastAddr eb n m ∧
      z.regs (edCrqEmbed CRQReg.cL) = ie ∧ z.regs (edCrqEmbed CRQReg.cR) = je - 1 ∧
      z.regs (edCrqEmbed CRQReg.cOut) = edTmpOutAddr eb n m := by
  intro prep2
  have hCL_eq : edLAddr eb n + 19 * m + 7 = edCrqLastAddr eb n m := by lia
  refine WP.exists_execWithin (by
    dsimp only [prep2]
    wram_exec [s₄M, s₄1, s₄L, s₄Tmp, s₄S1, s₄S2]
    · refine ⟨rfl, fun r hr ↦ ?_, by
        wram_simp, by wram_simp [hCL_eq],
        by wram_simp, by wram_simp, by wram_simp⟩
      have h1 : r ≠ edS3 := fun h ↦ by subst h; simp at hr
      have h2 : r ≠ edS4 := fun h ↦ by subst h; simp at hr
      have h3 : r ≠ edCN := fun h ↦ by subst h; simp [edCN, edCrqEmbed] at hr
      have h4 : r ≠ edCCb := fun h ↦ by subst h; simp [edCCb, edCrqEmbed] at hr
      have h5 : r ≠ edCL := fun h ↦ by subst h; simp [edCL, edCrqEmbed] at hr
      have h6 : r ≠ edCR := fun h ↦ by subst h; simp [edCR, edCrqEmbed] at hr
      have h7 : r ≠ edCOut := fun h ↦ by subst h; simp [edCOut, edCrqEmbed] at hr
      wram_simp [h1, h2, h3, h4, h5, h6, h7]
    all_goals exact hfitS.of_le (by lia))

private theorem ed_space_eq (eb n m : ℕ) : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by lia
private theorem ed_cf_le (eb n m : ℕ) :
    edCrqFirstAddr eb n m + crqSpace m 0 ≤ eb + 3 * n + 35 * m + 32 := by lia
private theorem ed_cl_le (eb n m : ℕ) :
    edCrqLastAddr eb n m + crqSpace m 0 ≤ eb + 3 * n + 35 * m + 32 := by lia
private theorem ed_tmp_le (eb n m : ℕ) :
    edTmpOutAddr eb n m + m ≤ eb + 3 * n + 35 * m + 32 := by lia
private theorem ed_tmp_disj_cf {eb n m a : ℕ}
    (h1 : (Block.mk (edTmpOutAddr eb n m) m).Owns a) :
    ¬ (Block.mk (edCrqFirstAddr eb n m) (11 * m + 7)).Owns a := by
  simp only [Block.Owns] at h1 ⊢; lia
private theorem ed_tmp_disj_cl {eb n m a : ℕ}
    (h1 : (Block.mk (edTmpOutAddr eb n m) m).Owns a) :
    ¬ (Block.mk (edCrqLastAddr eb n m) (11 * m + 7)).Owns a := by
  simp only [Block.Owns] at h1 ⊢; lia
private theorem ed_csr_owns_sigma (eb n m : ℕ) :
    (Block.mk eb (n + 3 * m + 2)).Owns (edSigmaAddr eb) := by simp only [Block.Owns]; lia
private theorem ed_csr_owns_L {eb n m e : ℕ} (he : e < m) :
    (Block.mk eb (n + 3 * m + 2)).Owns (edLAddr eb n + e) := by simp only [Block.Owns]; lia
private theorem ed_csr_owns_Head {eb n m e : ℕ} (he : e < m) :
    (Block.mk eb (n + 3 * m + 2)).Owns (edHeadAddr eb n m + e) := by simp only [Block.Owns]; lia
private theorem ed_csr_owns_Orig {eb n m r : ℕ} (hr : r < m) :
    (Block.mk eb (n + 3 * m + 2)).Owns (edOrigAddr eb n m + r) := by simp only [Block.Owns]; lia
private theorem ed_qelo_owns_Q {eb n m k : ℕ} (hk : k < m) :
    (Block.mk (edQAddr eb n m) (2 * m)).Owns (edQAddr eb n m + k) := by simp only [Block.Owns]; lia
private theorem ed_qelo_owns_Elo {eb n m r : ℕ} (hr : r < m) :
    (Block.mk (edQAddr eb n m) (2 * m)).Owns (edEloAddr eb n m + r) := by
  simp only [Block.Owns]; lia
private theorem ed_csr_notMem_cf_tmp {eb n m a : ℕ} (ha : (Block.mk eb (n + 3 * m + 2)).Owns a) :
    a ∉ (Block.mk (crqStkLAddr (edCrqFirstAddr eb n m) m) (2 * m)).footprint ∪
      (Block.mk (edTmpOutAddr eb n m) m).footprint := by
  intro h; simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h ha; lia
private theorem ed_csr_notMem_cl_tmp {eb n m a : ℕ} (ha : (Block.mk eb (n + 3 * m + 2)).Owns a) :
    a ∉ (Block.mk (crqStkLAddr (edCrqLastAddr eb n m) m) (2 * m)).footprint ∪
      (Block.mk (edTmpOutAddr eb n m) m).footprint := by
  intro h; simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h ha; lia
private theorem ed_csr_notMem_qelo {eb n m a : ℕ} (ha : (Block.mk eb (n + 3 * m + 2)).Owns a) :
    a ∉ (Block.mk (edQAddr eb n m) (2 * m)).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_csr_notMem_ehi {eb n m a : ℕ} (ha : (Block.mk eb (n + 3 * m + 2)).Owns a) :
    a ∉ (Block.mk (edEhiAddr eb n m) m).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_qelo_notMem_ehi {eb n m a : ℕ}
    (ha : (Block.mk (edQAddr eb n m) (2 * m)).Owns a) :
    a ∉ (Block.mk (edEhiAddr eb n m) m).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_qelo_notMem_cl_tmp {eb n m a : ℕ}
    (ha : (Block.mk (edQAddr eb n m) (2 * m)).Owns a) :
    a ∉ (Block.mk (crqStkLAddr (edCrqLastAddr eb n m) m) (2 * m)).footprint ∪
      (Block.mk (edTmpOutAddr eb n m) m).footprint := by
  intro h; simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h ha; lia
private theorem ed_cl_notMem_qelo {eb n m a : ℕ}
    (ha : (Block.mk (edCrqLastAddr eb n m) (9 * m + 7)).Owns a) :
    a ∉ (Block.mk (edQAddr eb n m) (2 * m)).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_cl_notMem_cf_tmp {eb n m a : ℕ}
    (ha : (Block.mk (edCrqLastAddr eb n m) (9 * m + 7)).Owns a) :
    a ∉ (Block.mk (crqStkLAddr (edCrqFirstAddr eb n m) m) (2 * m)).footprint ∪
      (Block.mk (edTmpOutAddr eb n m) m).footprint := by
  intro h; simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h ha; lia
private theorem ed_cl_notMem_ehi {eb n m a : ℕ}
    (ha : (Block.mk (edCrqLastAddr eb n m) (9 * m + 7)).Owns a) :
    a ∉ (Block.mk (edEhiAddr eb n m) m).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_cf_notMem_ehi {eb n m a : ℕ}
    (ha : (Block.mk (edCrqFirstAddr eb n m) (9 * m + 7)).Owns a) :
    a ∉ (Block.mk (edEhiAddr eb n m) m).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_cf_notMem_cl_tmp {eb n m a : ℕ}
    (ha : (Block.mk (edCrqFirstAddr eb n m) (9 * m + 7)).Owns a) :
    a ∉ (Block.mk (crqStkLAddr (edCrqLastAddr eb n m) m) (2 * m)).footprint ∪
      (Block.mk (edTmpOutAddr eb n m) m).footprint := by
  intro h; simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h ha; lia
private theorem ed_cf_notMem_qelo {eb n m a : ℕ}
    (ha : (Block.mk (edCrqFirstAddr eb n m) (9 * m + 7)).Owns a) :
    a ∉ (Block.mk (edQAddr eb n m) (2 * m)).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_out_notMem_ehi {eb n m a : ℕ}
    (ha : a ∉ (Block.mk eb (edSpace n m)).footprint) :
    a ∉ (Block.mk (edEhiAddr eb n m) m).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_out_notMem_cl_tmp {eb n m a : ℕ}
    (ha : a ∉ (Block.mk eb (edSpace n m)).footprint) :
    a ∉ (Block.mk (crqStkLAddr (edCrqLastAddr eb n m) m) (2 * m)).footprint ∪
      (Block.mk (edTmpOutAddr eb n m) m).footprint := by
  intro h; simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h ha; lia
private theorem ed_out_notMem_qelo {eb n m a : ℕ}
    (ha : a ∉ (Block.mk eb (edSpace n m)).footprint) :
    a ∉ (Block.mk (edQAddr eb n m) (2 * m)).footprint := by
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia
private theorem ed_out_notMem_cf_tmp {eb n m a : ℕ}
    (ha : a ∉ (Block.mk eb (edSpace n m)).footprint) :
    a ∉ (Block.mk (crqStkLAddr (edCrqFirstAddr eb n m) m) (2 * m)).footprint ∪
      (Block.mk (edTmpOutAddr eb n m) m).footprint := by
  intro h; simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h ha; lia

/-- **`O(1 + occ)` edge-discovery query specification**: given `EdgeDiscRep A code m eb` for a
Wheeler automaton `A` and any vertex interval `I : Interval n`, `edgeDiscQueryCode` runs in at most
`560 * occ + 380` Word-RAM instructions (where `occ = (intervalOutLabels A I).card`), writes the
exact duplicate-free rank-space labels into `Q[0..occ-1]`, sets `[Elo[r], Ehi[r]]` to the exact
target interval `A.stepSet I.toSet a` for `code a = orig[r]`, preserves `EdgeDiscRep` and all
input registers, and modifies only `[eb, eb + edSpace n m)`. -/
theorem edgeDiscQueryCode_spec {n m w eb : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {x : Data 56}
    (hW : A.IsWheeler) (hrep : EdgeDiscRep A code m eb x.mem)
    (I : Interval n) (hfit : Fits w (eb + edSpace n m))
    (hN : x.regs edN = n) (hM : x.regs edM = m) (hEb : x.regs edEb = eb)
    (hI : x.regs edI = I.lo.val) (hJ : x.regs edJ = I.hi.val) :
    let occ := (intervalOutLabels A I).card
    ∃ y, ExecWithin w edgeDiscQueryCode x y (560 * occ + 380) ∧
      y.regs edN = n ∧ y.regs edM = m ∧ y.regs edEb = eb ∧
      y.regs edI = I.lo.val ∧ y.regs edJ = I.hi.val ∧ y.regs edOcc = occ ∧
      (∀ k < occ,
        let r := y.mem (edQAddr eb n m + k)
        r < y.mem (edSigmaAddr eb) ∧
        ∃ a : α, code a = y.mem (edOrigAddr eb n m + r) ∧
          y.mem (edEloAddr eb n m + r) ≤ y.mem (edEhiAddr eb n m + r) ∧
          y.mem (edEhiAddr eb n m + r) < n ∧
          ∀ v : Fin n, v ∈ A.stepSet I.toSet a ↔
            y.mem (edEloAddr eb n m + r) ≤ v.val ∧ v.val ≤ y.mem (edEhiAddr eb n m + r)) ∧
      (∀ a ∈ intervalOutLabels A I,
        ∃ k < occ, y.mem (edOrigAddr eb n m + y.mem (edQAddr eb n m + k)) = code a) ∧
      (∀ k₁ k₂, k₁ < occ → k₂ < occ →
        y.mem (edQAddr eb n m + k₁) = y.mem (edQAddr eb n m + k₂) → k₁ = k₂) ∧
      EdgeDiscRep A code m eb y.mem ∧
      Modifies (Block.mk eb (edSpace n m)).footprint x.mem y.mem := by
  intro occ
  have hfitS : Fits w (eb + 3 * n + 35 * m + 32) := by
    rw [← ed_space_eq eb n m]; exact hfit
  set ie := x.mem (edOutOffAddr eb + I.lo.val)
  set je := x.mem (edOutOffAddr eb + (I.hi.val + 1))
  have hje_le : je ≤ m := by
    rw [← hrep.csr.off_end]; exact csr_off_mono_le hrep.csr (by omega) le_rfl
  have hie_le : ie ≤ je :=
    csr_off_mono_le hrep.csr (by have := Fin.le_def.1 I.le; omega) (by omega)
  -- Prefix: fetch `ie = outOff[i]`, `je = outOff[j + 1]`
  let fetchCode : Code .standard 56 := ram[
    edOne ← #1; edZero ← #0; edOutOff ← edEb + edOne; edS0 ← edOutOff + edI; edS1 ← *edS0;
    edS0 ← edJ + edOne; edS0 ← edOutOff + edS0; edS2 ← *edS0 ]
  obtain ⟨s₀, hs₀, hs₀_mem, s₀N, s₀M, s₀Eb, s₀I, s₀J, s₀1, s₀S1, s₀S2⟩ :
      ∃ z, ExecWithin w fetchCode x z 8 ∧ z.mem = x.mem ∧
        z.regs edN = n ∧ z.regs edM = m ∧ z.regs edEb = eb ∧
        z.regs edI = I.lo.val ∧ z.regs edJ = I.hi.val ∧ z.regs edOne = 1 ∧
        z.regs edS1 = ie ∧ z.regs edS2 = je := by
      refine WP.exists_execWithin (by
      dsimp only [fetchCode]
      wram_exec [hEb, hI, hJ]
      exact ⟨rfl, by
        wram_simp [hN], by wram_simp [hM], by wram_simp [hEb],
        by wram_simp [hI], by wram_simp [hJ], by wram_simp,
        by wram_simp [edOutOffAddr, ie], by wram_simp [edOutOffAddr, je]⟩)
  by_cases hlt : ie < je
  · -- Nonempty outgoing range `[ie, je - 1]`
    have hm1 : 1 ≤ m := by omega
    have hc : (Cond.lt edS1 edS2).Holds s₀ := by
      change s₀.regs edS1 < s₀.regs edS2; rw [s₀S1, s₀S2]; exact hlt
    have hcardF : (crqTargets false (fun e ↦ x.mem (edLAddr eb n + e)) ie (je - 1)).card = occ :=
      csr_crq_card_eq_outLabels false hrep.csr I hlt
    have hcardL : (crqTargets true (fun e ↦ x.mem (edLAddr eb n + e)) ie (je - 1)).card = occ :=
      csr_crq_card_eq_outLabels true hrep.csr I hlt
    have hocc_le_m : occ ≤ m := by
      rw [← hcardF, crqTargets_card_eq_distinct]
      have h1 : ((Finset.Icc ie (je - 1)).image (fun e ↦ x.mem (edLAddr eb n + e))).card ≤
          (Finset.Icc ie (je - 1)).card := Finset.card_image_le
      rw [Nat.card_Icc] at h1; omega
    -- Compute pointers and set CRQ1 arguments
    obtain ⟨s₁, hs₁, hs₁_mem', s₁N, s₁M, s₁Eb, s₁I, s₁J, s₁1, s₁S1, s₁S2,
        s₁L, s₁H, s₁Q, s₁Elo, s₁Ehi, s₁Tmp, s₁cN, s₁cCb, s₁cL, s₁cR, s₁cOut⟩ :=
      edQueryPtrCode_spec hfitS hje_le hlt s₀N s₀M s₀Eb s₀I s₀J s₀1 s₀S1 s₀S2
    have hs₁_mem : s₁.mem = x.mem := hs₁_mem'.trans hs₀_mem
    -- CRQ1: first occurrences
    have hfitCF : Fits w (edCrqFirstAddr eb n m + crqSpace m 0) :=
      hfitS.of_le (ed_cf_le eb n m)
    have hfitTmp : Fits w (edTmpOutAddr eb n m + m) :=
      hfitS.of_le (ed_tmp_le eb n m)
    have htmp_disj1 : ∀ a, (Block.mk (edTmpOutAddr eb n m) m).Owns a →
        ¬ (Block.mk (edCrqFirstAddr eb n m) (11 * m + 7)).Owns a := fun _ h1 ↦
      ed_tmp_disj_cf h1
    obtain ⟨yQ1, hyQ1, _, _, _, _, _, yQ1_occ, yQ1_ok, yQ1_cov, yQ1_inj, hrepCF1, hmodQ1⟩ :=
      crqQueryCode_spec false (n := m) (u := 0) (w := w) (cb := edCrqFirstAddr eb n m)
        (l := ie) (r := je - 1) (outBase := edTmpOutAddr eb n m)
        (A := fun e ↦ x.mem (edLAddr eb n + e))
        hm1 (by omega) (by omega) hfitCF hfitTmp htmp_disj1
        (x := s₁.comap edCrqEmbed)
        (by simpa only [Data.comap_mem, hs₁_mem] using hrep.crq_first hm1)
        s₁cN s₁cCb s₁cL s₁cR s₁cOut
    rw [hcardF] at hyQ1 yQ1_occ yQ1_ok yQ1_cov yQ1_inj
    let s₂ := yQ1.extend edCrqEmbed s₁
    have hs₂ : ExecWithin w ((crqQueryCode false).rename edCrqEmbed) s₁ s₂ (260 * occ + 150) :=
      hyQ1.rename edCrqEmbed_injective
    have hs₂_reg : ∀ r : Fin 56, r.val < 22 → s₂.regs r = s₁.regs r := fun r hr ↦ by
      dsimp only [s₂]; rw [Data.extend_regs_of_notMem]
      rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [edCrqEmbed] at this; omega
    -- Copy `edOcc ← edCOcc`
    let s₃ := s₂.set edOcc (s₂.regs edCOcc)
    have hs₃ : ExecWithin (B := .standard) w (ram[ edOcc ← edCOcc ]) s₂ s₃ 1 :=
      ExecWithin.copy
    have hs₃_occ : s₃.regs edOcc = occ := by
      simp only [s₃, Data.set_regs, Function.update_self, s₂]
      rw [Data.extend_regs_of_eq edCrqEmbed_injective yQ1 s₁ CRQReg.cOcc edCOcc rfl, yQ1_occ]
    have hs₃_reg : ∀ r : Fin 56, r.val < 22 → r ≠ edOcc → s₃.regs r = s₁.regs r := fun r hr hne ↦ by
      simp only [s₃, Data.set_regs, Function.update_of_ne hne]; exact hs₂_reg r hr
    have hs₃_mem : s₃.mem = yQ1.mem := rfl
    have hyQ1_csr : ∀ a, (Block.mk eb (n + 3 * m + 2)).Owns a → yQ1.mem a = x.mem a := fun a ha ↦ by
      rw [hmodQ1 a (ed_csr_notMem_cf_tmp ha), Data.comap_mem, hs₁_mem]
    have hyQ1_L : ∀ e < m, yQ1.mem (edLAddr eb n + e) = x.mem (edLAddr eb n + e) := fun e he ↦
      hyQ1_csr _ (ed_csr_owns_L he)
    have hyQ1_H : ∀ e < m, yQ1.mem (edHeadAddr eb n m + e) = x.mem (edHeadAddr eb n m + e) :=
      fun e he ↦ hyQ1_csr _ (ed_csr_owns_Head he)
    -- Loop 1: write `Q[k]` and `Elo[L[w]]`
    have hw1_lt' : ∀ k < occ, yQ1.mem (edTmpOutAddr eb n m + k) < m := fun k hk ↦ by
      have := (yQ1_ok k hk).2.1; omega
    have hw1_lt : ∀ k < occ, s₃.mem (edTmpOutAddr eb n m + k) < m := hw1_lt'
    have hr1_lt : ∀ k < occ, s₃.mem (edLAddr eb n + s₃.mem (edTmpOutAddr eb n m + k)) < m :=
      fun k hk ↦ by
        rw [hs₃_mem, hyQ1_L _ (hw1_lt' k hk)]
        exact lt_of_lt_of_le (hrep.csr.L_lt _ (hw1_lt' k hk)) hrep.csr.sigma_le
    have hr1_inj : ∀ k₁ k₂, k₁ < occ → k₂ < occ →
        s₃.mem (edLAddr eb n + s₃.mem (edTmpOutAddr eb n m + k₁)) =
        s₃.mem (edLAddr eb n + s₃.mem (edTmpOutAddr eb n m + k₂)) → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂ heq
      rw [hs₃_mem, hyQ1_L _ (hw1_lt' k₁ hk₁), hyQ1_L _ (hw1_lt' k₂ hk₂)] at heq
      have h1 := isCRQTarget_false_iff.1 (yQ1_ok k₁ hk₁)
      have h2 := isCRQTarget_false_iff.1 (yQ1_ok k₂ hk₂)
      have hweq : yQ1.mem (edTmpOutAddr eb n m + k₁) = yQ1.mem (edTmpOutAddr eb n m + k₂) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact h2.2.2 _ h1.1 hlt' heq
        · exact h1.2.2 _ h2.1 hgt' heq.symm
      exact yQ1_inj k₁ k₂ hk₁ hk₂ hweq
    obtain ⟨s₄, hs₄, hs₄_reg, hs₄_QElo, hmodL1⟩ := edQueryLoop1_spec hfitS hocc_le_m hs₃_occ
      ((hs₃_reg edOne (by decide) (by decide)).trans s₁1)
      ((hs₃_reg edL (by decide) (by decide)).trans s₁L)
      ((hs₃_reg edHead (by decide) (by decide)).trans s₁H)
      ((hs₃_reg edQ (by decide) (by decide)).trans s₁Q)
      ((hs₃_reg edElo (by decide) (by decide)).trans s₁Elo)
      ((hs₃_reg edTmpOut (by decide) (by decide)).trans s₁Tmp)
      hw1_lt hr1_lt hr1_inj
    have hs₄_r : ∀ r : Fin 56, r.val < 16 → r ≠ edOcc → s₄.regs r = s₁.regs r := fun r hr hne ↦
      (hs₄_reg r (fun h ↦ by
        subst h; simp at hr) (fun h ↦ by
        subst h; simp at hr)
        (fun h ↦ by
        subst h; simp at hr) (fun h ↦ by subst h; simp at hr)).trans
        (hs₃_reg r (by omega) hne)
    have hs₄_occ : s₄.regs edOcc = occ :=
      (hs₄_reg edOcc (by decide) (by decide) (by decide) (by decide)).trans hs₃_occ
    have hs₄_S1 : s₄.regs edS1 = ie :=
      (hs₄_reg edS1 (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₃_reg edS1 (by decide) (by decide)).trans s₁S1)
    have hs₄_S2 : s₄.regs edS2 = je :=
      (hs₄_reg edS2 (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₃_reg edS2 (by decide) (by decide)).trans s₁S2)
    -- Setup CRQ2 (last occurrences)
    obtain ⟨s₅, hs₅, hs₅_mem, s₅_reg, s₅cN, s₅cCb, s₅cL, s₅cR, s₅cOut⟩ :=
      edQueryPrep2_spec hfitS hje_le hlt
        ((hs₄_r edM (by decide) (by decide)).trans s₁M)
        ((hs₄_r edOne (by decide) (by decide)).trans s₁1)
        ((hs₄_r edL (by decide) (by decide)).trans s₁L)
        ((hs₄_r edTmpOut (by decide) (by decide)).trans s₁Tmp)
        hs₄_S1 hs₄_S2
    -- CRQ2: last occurrences
    have hfitCL : Fits w (edCrqLastAddr eb n m + crqSpace m 0) :=
      hfitS.of_le (ed_cl_le eb n m)
    have htmp_disj2 : ∀ a, (Block.mk (edTmpOutAddr eb n m) m).Owns a →
        ¬ (Block.mk (edCrqLastAddr eb n m) (11 * m + 7)).Owns a := fun _ h1 ↦
      ed_tmp_disj_cl h1
    have hs₅_crqL : CRQRep true (fun e ↦ x.mem (edLAddr eb n + e)) m
        (edCrqLastAddr eb n m) s₅.mem :=
      crqRep_of_eq true hm1 (hrep.crq_last hm1) (fun _ _ ↦ rfl) (fun a ha ↦ by
        rw [hs₅_mem, hmodL1 a (ed_cl_notMem_qelo ha),
          hs₃_mem, hmodQ1 a (ed_cl_notMem_cf_tmp ha), Data.comap_mem, hs₁_mem])
    obtain ⟨yQ2, hyQ2, _, _, _, _, _, _, yQ2_ok, yQ2_cov, yQ2_inj, hrepCL2, hmodQ2⟩ :=
      crqQueryCode_spec true (n := m) (u := 0) (w := w) (cb := edCrqLastAddr eb n m)
        (l := ie) (r := je - 1) (outBase := edTmpOutAddr eb n m)
        (A := fun e ↦ x.mem (edLAddr eb n + e))
        hm1 (by omega) (by omega) hfitCL hfitTmp htmp_disj2
        (x := s₅.comap edCrqEmbed) hs₅_crqL s₅cN s₅cCb s₅cL s₅cR s₅cOut
    rw [hcardL] at hyQ2 yQ2_ok yQ2_cov yQ2_inj
    let s₆ := yQ2.extend edCrqEmbed s₅
    have hs₆ : ExecWithin w ((crqQueryCode true).rename edCrqEmbed) s₅ s₆ (260 * occ + 150) :=
      hyQ2.rename edCrqEmbed_injective
    have hs₆_r : ∀ r : Fin 56, r.val < 16 → s₆.regs r = s₄.regs r := fun r hr ↦ by
      have h1 : s₆.regs r = s₅.regs r := by
        dsimp only [s₆]; rw [Data.extend_regs_of_notMem]
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [edCrqEmbed] at this; omega
      exact h1.trans (s₅_reg r hr)
    have hs₆_mem : s₆.mem = yQ2.mem := rfl
    have hyQ2_mod_s₄ : ∀ a,
        a ∉ (Block.mk (crqStkLAddr (edCrqLastAddr eb n m) m) (2 * m)).footprint ∪
          (Block.mk (edTmpOutAddr eb n m) m).footprint → yQ2.mem a = s₄.mem a := fun a ha ↦ by
      rw [hmodQ2 a ha, Data.comap_mem, hs₅_mem]
    have hs₆_csr : ∀ a, (Block.mk eb (n + 3 * m + 2)).Owns a → s₆.mem a = x.mem a := fun a ha ↦ by
      rw [hs₆_mem, hyQ2_mod_s₄ a (ed_csr_notMem_cl_tmp ha),
        hmodL1 a (ed_csr_notMem_qelo ha), hs₃_mem, hyQ1_csr a ha]
    have hyQ2_L : ∀ e < m, yQ2.mem (edLAddr eb n + e) = x.mem (edLAddr eb n + e) := fun e he ↦
      hs₆_csr _ (ed_csr_owns_L he)
    have hyQ2_H : ∀ e < m, yQ2.mem (edHeadAddr eb n m + e) = x.mem (edHeadAddr eb n m + e) :=
      fun e he ↦ hs₆_csr _ (ed_csr_owns_Head he)
    -- Loop 2: write `Ehi[L[w']]`
    have hw2_lt' : ∀ k < occ, yQ2.mem (edTmpOutAddr eb n m + k) < m := fun k hk ↦ by
      have := (yQ2_ok k hk).2.1; omega
    have hw2_lt : ∀ k < occ, s₆.mem (edTmpOutAddr eb n m + k) < m := hw2_lt'
    have hr2_lt : ∀ k < occ, s₆.mem (edLAddr eb n + s₆.mem (edTmpOutAddr eb n m + k)) < m :=
      fun k hk ↦ by
        rw [hs₆_mem, hyQ2_L _ (hw2_lt' k hk)]
        exact lt_of_lt_of_le (hrep.csr.L_lt _ (hw2_lt' k hk)) hrep.csr.sigma_le
    have hr2_inj : ∀ k₁ k₂, k₁ < occ → k₂ < occ →
        s₆.mem (edLAddr eb n + s₆.mem (edTmpOutAddr eb n m + k₁)) =
        s₆.mem (edLAddr eb n + s₆.mem (edTmpOutAddr eb n m + k₂)) → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂ heq
      rw [hs₆_mem, hyQ2_L _ (hw2_lt' k₁ hk₁), hyQ2_L _ (hw2_lt' k₂ hk₂)] at heq
      have h1 := isCRQTarget_true_iff.1 (yQ2_ok k₁ hk₁)
      have h2 := isCRQTarget_true_iff.1 (yQ2_ok k₂ hk₂)
      have hweq : yQ2.mem (edTmpOutAddr eb n m + k₁) = yQ2.mem (edTmpOutAddr eb n m + k₂) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact h1.2.2 _ hlt' h2.2.1 heq.symm
        · exact h2.2.2 _ hgt' h1.2.1 heq
      exact yQ2_inj k₁ k₂ hk₁ hk₂ hweq
    obtain ⟨y, hy, hy_reg, hy_Ehi, hmodL2⟩ := edQueryLoop2_spec hfitS hocc_le_m
      ((hs₆_r edOcc (by decide)).trans hs₄_occ)
      ((hs₆_r edOne (by decide)).trans ((hs₄_r edOne (by decide) (by decide)).trans s₁1))
      ((hs₆_r edL (by decide)).trans ((hs₄_r edL (by decide) (by decide)).trans s₁L))
      ((hs₆_r edHead (by decide)).trans ((hs₄_r edHead (by decide) (by decide)).trans s₁H))
      ((hs₆_r edEhi (by decide)).trans ((hs₄_r edEhi (by decide) (by decide)).trans s₁Ehi))
      ((hs₆_r edTmpOut (by decide)).trans ((hs₄_r edTmpOut (by decide) (by decide)).trans s₁Tmp))
      hw2_lt hr2_lt hr2_inj
    have hy_r : ∀ r : Fin 56, r.val < 16 → r ≠ edOcc → y.regs r = s₁.regs r := fun r hr hne ↦
      (hy_reg r (fun h ↦ by
        subst h; simp at hr) (fun h ↦ by
        subst h; simp at hr)
        (fun h ↦ by
        subst h; simp at hr) (fun h ↦ by subst h; simp at hr)).trans
        ((hs₆_r r hr).trans (hs₄_r r hr hne))
    have hy_occ : y.regs edOcc = occ :=
      (hy_reg edOcc (by decide) (by decide) (by decide) (by decide)).trans
        ((hs₆_r edOcc (by decide)).trans hs₄_occ)
    have hy_csr_eq : ∀ a, (Block.mk eb (n + 3 * m + 2)).Owns a → y.mem a = x.mem a := fun a ha ↦ by
      rw [hmodL2 a (ed_csr_notMem_ehi ha)]
      exact hs₆_csr a ha
    have hy_QElo : ∀ a, (Block.mk (edQAddr eb n m) (2 * m)).Owns a → y.mem a = s₄.mem a :=
      fun a ha ↦ by
        rw [hmodL2 a (ed_qelo_notMem_ehi ha), hs₆_mem, hyQ2_mod_s₄ a (ed_qelo_notMem_cl_tmp ha)]
    have hy_Q : ∀ k < occ,
        y.mem (edQAddr eb n m + k) = x.mem (edLAddr eb n + yQ1.mem (edTmpOutAddr eb n m + k)) :=
      fun k hk ↦ by
        rw [hy_QElo _ (ed_qelo_owns_Q (by omega)), (hs₄_QElo k hk).1, hs₃_mem]
        exact hyQ1_L _ (hw1_lt' k hk)
    have hy_Elo_val : ∀ k < occ,
        let wF := yQ1.mem (edTmpOutAddr eb n m + k)
        let r := x.mem (edLAddr eb n + wF)
        y.mem (edEloAddr eb n m + r) = x.mem (edHeadAddr eb n m + wF) := fun k hk ↦ by
      dsimp only
      have hr_lt := hr1_lt k hk
      rw [hs₃_mem, hyQ1_L _ (hw1_lt' k hk)] at hr_lt
      rw [hy_QElo _ (ed_qelo_owns_Elo hr_lt)]
      have h1 := (hs₄_QElo k hk).2
      rw [hs₃_mem, hyQ1_L _ (hw1_lt' k hk), hyQ1_H _ (hw1_lt' k hk)] at h1
      exact h1
    have hy_Ehi_val : ∀ k' < occ,
        let wL := yQ2.mem (edTmpOutAddr eb n m + k')
        let r := x.mem (edLAddr eb n + wL)
        y.mem (edEhiAddr eb n m + r) = x.mem (edHeadAddr eb n m + wL) := fun k' hk' ↦ by
      dsimp only
      have h1 := hy_Ehi k' hk'
      dsimp only at h1
      rw [hs₆_mem, hyQ2_L _ (hw2_lt' k' hk'), hyQ2_H _ (hw2_lt' k' hk')] at h1
      exact h1
    have hy_csr : CSREncodes A code m eb y.mem := csrEncodes_of_eq hrep.csr hy_csr_eq
    have hy_L : ∀ e < m, y.mem (edLAddr eb n + e) = x.mem (edLAddr eb n + e) := fun e he ↦
      hy_csr_eq _ (ed_csr_owns_L he)
    have hy_repCF : CRQRep false (fun e ↦ y.mem (edLAddr eb n + e)) m
        (edCrqFirstAddr eb n m) y.mem :=
      crqRep_of_eq false hm1 hrepCF1 hy_L (fun a ha ↦ by
        rw [hmodL2 a (ed_cf_notMem_ehi ha), hs₆_mem, hyQ2_mod_s₄ a (ed_cf_notMem_cl_tmp ha),
          hmodL1 a (ed_cf_notMem_qelo ha), hs₃_mem])
    have hy_repCL : CRQRep true (fun e ↦ y.mem (edLAddr eb n + e)) m
        (edCrqLastAddr eb n m) y.mem :=
      crqRep_of_eq true hm1 hrepCL2 hy_L (fun a ha ↦ by
        rw [hmodL2 a (ed_cl_notMem_ehi ha), hs₆_mem])
    have hmod_all : Modifies (Block.mk eb (edSpace n m)).footprint x.mem y.mem := by
      intro a ha
      rw [hmodL2 a (ed_out_notMem_ehi ha), hs₆_mem, hyQ2_mod_s₄ a (ed_out_notMem_cl_tmp ha),
        hmodL1 a (ed_out_notMem_qelo ha), hs₃_mem, hmodQ1 a (ed_out_notMem_cf_tmp ha),
        Data.comap_mem, hs₁_mem]
    refine ⟨y, (hs₀.seq (ExecWithin.branch_pos hc
        (hs₁.seq (hs₂.seq (hs₃.seq (hs₄.seq (hs₅.seq (hs₆.seq hy)))))))).mono (by omega),
      (hy_r edN (by decide) (by decide)).trans s₁N,
      (hy_r edM (by decide) (by decide)).trans s₁M,
      (hy_r edEb (by decide) (by decide)).trans s₁Eb,
      (hy_r edI (by decide) (by decide)).trans s₁I,
      (hy_r edJ (by decide) (by decide)).trans s₁J,
      hy_occ, ?_, ?_, ?_, ⟨hy_csr, fun _ ↦ hy_repCF, fun _ ↦ hy_repCL⟩, hmod_all⟩
    · -- Soundness & exact `A.stepSet`
      intro k hk
      set wF := yQ1.mem (edTmpOutAddr eb n m + k)
      set r := x.mem (edLAddr eb n + wF)
      have hQeq : y.mem (edQAddr eb n m + k) = r := hy_Q k hk
      have hF : IsCRQTarget false (fun e ↦ x.mem (edLAddr eb n + e)) ie (je - 1) wF := yQ1_ok k hk
      have hr_lt_sig : r < x.mem (edSigmaAddr eb) := hrep.csr.L_lt wF (by have := hF.2.1; omega)
      have hy_sig : y.mem (edSigmaAddr eb) = x.mem (edSigmaAddr eb) :=
        hy_csr_eq _ (ed_csr_owns_sigma eb n m)
      have hy_orig_r : y.mem (edOrigAddr eb n m + r) = x.mem (edOrigAddr eb n m + r) :=
        hy_csr_eq _ (ed_csr_owns_Orig (lt_of_lt_of_le hr_lt_sig hrep.csr.sigma_le))
      obtain ⟨a, ha⟩ := hrep.csr.orig_mem r hr_lt_sig
      -- Find matching last occurrence `wL` of label `r` in `[ie, je - 1]`
      let Sr := (Finset.Icc ie (je - 1)).filter (fun e ↦ x.mem (edLAddr eb n + e) = r)
      have hSr : Sr.Nonempty := ⟨wF, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hF.1, hF.2.1⟩, rfl⟩⟩
      let wL := Sr.max' hSr
      have hwL_mem : wL ∈ Sr := Sr.max'_mem hSr
      have hwL_Icc := Finset.mem_Icc.1 (Finset.mem_filter.1 hwL_mem).1
      have hwL_r : x.mem (edLAddr eb n + wL) = r := (Finset.mem_filter.1 hwL_mem).2
      have hL : IsCRQTarget true (fun e ↦ x.mem (edLAddr eb n + e)) ie (je - 1) wL := by
        refine ⟨hwL_Icc.1, hwL_Icc.2, ?_⟩
        simp only [↓reduceIte]
        intro j hj1 hj2 hLj
        have hjS : j ∈ Sr := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hj2⟩, hLj.trans hwL_r⟩
        have := Sr.le_max' j hjS
        omega
      obtain ⟨k', hk', hk'_eq⟩ := yQ2_cov wL hL
      have hElo : y.mem (edEloAddr eb n m + r) = x.mem (edHeadAddr eb n m + wF) := hy_Elo_val k hk
      have hEhi : y.mem (edEhiAddr eb n m + r) = x.mem (edHeadAddr eb n m + wL) := by
        have h := hy_Ehi_val k' hk'
        dsimp only at h
        rw [hk'_eq, hwL_r] at h
        exact h
      have hstep := csr_first_last_eq_stepSet hW hrep.csr I hlt hF hL rfl hwL_r ha
      dsimp only
      rw [hQeq, hy_sig, hy_orig_r, hElo, hEhi]
      exact ⟨hr_lt_sig, a, ha, hstep⟩
    · -- Completeness: every `a ∈ intervalOutLabels A I` is emitted
      intro a ha_mem
      obtain ⟨v, hv⟩ := mem_intervalOutLabels.1 ha_mem
      obtain ⟨u, huI, hedge⟩ := (Automaton.mem_stepSet_iff _ _ _ _).1 hv
      rw [Interval.mem_toSet, Interval.mem_iff] at huI
      obtain ⟨e₀, he1, he2, heOrig, _⟩ := hrep.csr.slot_of_edge u v a hedge
      have he_lo : ie ≤ e₀ :=
        le_trans (csr_off_mono_le hrep.csr (Fin.le_def.1 huI.1) (by omega)) he1
      have he_hi : e₀ ≤ je - 1 := by
        have := csr_off_mono_le hrep.csr (u₁ := u.val + 1) (u₂ := I.hi.val + 1)
          (Nat.add_le_add_right (Fin.le_def.1 huI.2) 1) (by omega)
        omega
      set r := x.mem (edLAddr eb n + e₀)
      let Sr := (Finset.Icc ie (je - 1)).filter (fun e ↦ x.mem (edLAddr eb n + e) = r)
      have hSr : Sr.Nonempty := ⟨e₀, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨he_lo, he_hi⟩, rfl⟩⟩
      let wF := Sr.min' hSr
      have hwF_mem : wF ∈ Sr := Sr.min'_mem hSr
      have hwF_Icc := Finset.mem_Icc.1 (Finset.mem_filter.1 hwF_mem).1
      have hwF_r : x.mem (edLAddr eb n + wF) = r := (Finset.mem_filter.1 hwF_mem).2
      have hF : IsCRQTarget false (fun e ↦ x.mem (edLAddr eb n + e)) ie (je - 1) wF := by
        refine ⟨hwF_Icc.1, hwF_Icc.2, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro j hj1 hj2 hLj
        have hjS : j ∈ Sr := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, by omega⟩, hLj.trans hwF_r⟩
        have := Sr.min'_le j hjS
        omega
      obtain ⟨k, hk, hk_eq⟩ := yQ1_cov wF hF
      refine ⟨k, hk, ?_⟩
      have hr_lt_m : r < m := lt_of_lt_of_le (hrep.csr.L_lt e₀ (by omega)) hrep.csr.sigma_le
      rw [hy_Q k hk, hk_eq, hwF_r, hy_csr_eq _ (ed_csr_owns_Orig hr_lt_m), heOrig]
    · -- Duplicate-free
      intro k₁ k₂ hk₁ hk₂ heq
      rw [hy_Q k₁ hk₁, hy_Q k₂ hk₂] at heq
      apply hr1_inj k₁ k₂ hk₁ hk₂
      rw [hs₃_mem, hyQ1_L _ (hw1_lt' k₁ hk₁), hyQ1_L _ (hw1_lt' k₂ hk₂)]
      exact heq
  · -- Empty outgoing range (`ie = je`, hence `occ = 0`)
    have hc : ¬ (Cond.lt edS1 edS2).Holds s₀ := by
      change ¬ s₀.regs edS1 < s₀.regs edS2; rw [s₀S1, s₀S2]; exact hlt
    have hocc0 : occ = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨v, hv⟩ := mem_intervalOutLabels.1 ha
      obtain ⟨u, huI, hedge⟩ := (Automaton.mem_stepSet_iff _ _ _ _).1 hv
      rw [Interval.mem_toSet, Interval.mem_iff] at huI
      obtain ⟨e, he1, he2, _, _⟩ := hrep.csr.slot_of_edge u v a hedge
      have h1 := csr_off_mono_le hrep.csr (Fin.le_def.1 huI.1) (by omega)
      have h2 := csr_off_mono_le hrep.csr (u₁ := u.val + 1) (u₂ := I.hi.val + 1)
        (Nat.add_le_add_right (Fin.le_def.1 huI.2) 1) (by omega)
      omega
    let y := s₀.set edOcc 0
    have hset : ExecWithin (B := .standard) w (ram[ edOcc ← #0 ]) s₀ y 1 :=
      ExecWithin.const (hfitS.of_le (by omega))
    refine ⟨y, (hs₀.seq (ExecWithin.branch_neg hc hset)).mono (by omega),
      by wram_simp [y, s₀N], by wram_simp [y, s₀M], by wram_simp [y, s₀Eb],
      by wram_simp [y, s₀I], by wram_simp [y, s₀J],
      by rw [hocc0]; wram_simp [y],
      fun _ hk ↦ by
      omega,
      fun a ha ↦ by
      have := Finset.card_pos.2 ⟨a, ha⟩; omega,
      fun _ _ hk _ _ ↦ by
      omega,
      by simpa only [y, Data.set_mem, hs₀_mem] using hrep,
      fun _ _ ↦ by simp only [y, Data.set_mem, hs₀_mem]⟩

/-! ### Lemma 2 (`lemma:edge_discovery`, `main.tex:194–196`) -/

/-- **Lemma 2 (`lemma:edge_discovery`, `main.tex:194–196`)**: Given a sorted Wheeler NFA `A` with
`n` vertices and `m` edges (encoded as an edge list at `eBase` via any order embedding
`code : α ↪o ℕ`), we can build the edge discovery data structure `EdgeDiscRep A code m eb` in
`O(|A|) = O(n + m)` time (`≤ 28 * n + 673 * m + 360` instructions) and `O(|A|)` space
(`3 * n + 35 * m + 32` words), supporting any vertex-interval edge-discovery query `I = [i, j]`
in `O(1 + occ)` worst-case time (`≤ 560 * occ + 380` instructions, where
`occ = (intervalOutLabels A I).card`), returning the exact duplicate-free outgoing labels and
target intervals `A.stepSet I.toSet a` without requiring cleanup between queries. -/
theorem lemma_edge_discovery {n m w eBase eb : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {x₀ : Data 56}
    (hA : A.IsWheelerNFA) (hEnc : EdgeListEncodes A code m eBase x₀.mem)
    (hfit : Fits w (eb + edSpace n m)) (hfitE : Fits w (eBase + 3 * m))
    (hE_disj : ∀ j < 3 * m, ¬ (Block.mk eb (edSpace n m)).Owns (eBase + j))
    (hN : x₀.regs edN = n) (hM : x₀.regs edM = m) (hE : x₀.regs edEBase = eBase)
    (hEb : x₀.regs edEb = eb) :
    edSpace n m = 3 * n + 35 * m + 32 ∧
    ∃ s, ExecWithin w edgeDiscPreprocCode x₀ s (28 * n + 673 * m + 360) ∧
      EdgeDiscRep A code m eb s.mem ∧
      Modifies (Block.mk eb (edSpace n m)).footprint x₀.mem s.mem ∧
      ∀ (I : Interval n) (q : Data 56),
        EdgeDiscRep A code m eb q.mem →
        q.regs edN = n → q.regs edM = m → q.regs edEb = eb →
        q.regs edI = I.lo.val → q.regs edJ = I.hi.val →
        let occ := (intervalOutLabels A I).card
        ∃ y, ExecWithin w edgeDiscQueryCode q y (560 * occ + 380) ∧
          y.regs edOcc = occ ∧
          (∀ k < occ,
            let r := y.mem (edQAddr eb n m + k)
            r < y.mem (edSigmaAddr eb) ∧
            ∃ a : α, code a = y.mem (edOrigAddr eb n m + r) ∧
              y.mem (edEloAddr eb n m + r) ≤ y.mem (edEhiAddr eb n m + r) ∧
              y.mem (edEhiAddr eb n m + r) < n ∧
              ∀ v : Fin n, v ∈ A.stepSet I.toSet a ↔
                y.mem (edEloAddr eb n m + r) ≤ v.val ∧ v.val ≤ y.mem (edEhiAddr eb n m + r)) ∧
          (∀ a ∈ intervalOutLabels A I,
            ∃ k < occ, y.mem (edOrigAddr eb n m + y.mem (edQAddr eb n m + k)) = code a) ∧
          (∀ k₁ k₂, k₁ < occ → k₂ < occ →
            y.mem (edQAddr eb n m + k₁) = y.mem (edQAddr eb n m + k₂) → k₁ = k₂) ∧
          EdgeDiscRep A code m eb y.mem := by
  have hW : A.IsWheeler := hA.isWheeler
  obtain ⟨s, hs, _, _, _, _, hrep, hmod⟩ :=
    edgeDiscPreprocCode_spec hW hEnc hfit hfitE hE_disj hN hM hE hEb
  refine ⟨rfl, s, hs, hrep, hmod, fun I q hqRep hqN hqM hqEb hqI hqJ ↦ ?_⟩
  obtain ⟨y, hy, _, _, _, _, _, hyOcc, hyOk, hyCov, hyInj, hyRep, _⟩ :=
    edgeDiscQueryCode_spec hW hqRep I hfit hqN hqM hqEb hqI hqJ
  exact ⟨y, hy, hyOcc, hyOk, hyCov, hyInj, hyRep⟩

/-! ### Joint non-vacuity witness for Lemma 2 -/

/-- Concrete 4-vertex, 4-edge Wheeler NFA (`0 -0-> 1`, `0 -0-> 2`, `1 -1-> 3`, `2 -1-> 3`)
witnessing Lemma 2: preprocessing and querying interval `[0, 1]` discovers `occ = 2` distinct
labels `{0, 1}` with non-singleton target interval `[1, 2]` on label `0` and `[3, 3]` on `1`. -/
theorem lemma_edge_discovery_witness :
    let A : Automaton (Fin 4) (Fin 2) :=
      { edges := {(0, 1, 0), (0, 2, 0), (1, 3, 1), (2, 3, 1)}
        start := 0
        accept := {3} }
    let code : Fin 2 ↪o ℕ := ⟨Fin.valEmbedding, Fin.le_def.symm⟩
    ∃ s y : Data 56,
      A.IsWheelerNFA ∧
      EdgeDiscRep A code 4 20 s.mem ∧
      y.regs edOcc = 2 ∧
      (∀ k < 2,
        let r := y.mem (edQAddr 20 4 4 + k)
        (y.mem (edOrigAddr 20 4 4 + r) = 0 ∧
          y.mem (edEloAddr 20 4 4 + r) = 1 ∧ y.mem (edEhiAddr 20 4 4 + r) = 2) ∨
        (y.mem (edOrigAddr 20 4 4 + r) = 1 ∧
          y.mem (edEloAddr 20 4 4 + r) = 3 ∧ y.mem (edEhiAddr 20 4 4 + r) = 3)) := by
  intro A code
  let I : Interval 4 := ⟨0, 1, by decide⟩
  have hA : A.IsWheelerNFA := by
    rw [Automaton.isWheelerNFA_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro u v a u' v' a' h1 h2 hlt
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | exact absurd hlt (by decide) | decide
    · intro u v u' v' a h1 h2 hlt
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩ <;>
      first | exact absurd ha (by decide) | exact absurd hlt (by decide) | decide
    · intro v v' hno hhas
      obtain ⟨u, a, hedge⟩ := (Automaton.hasInEdge_iff _ _).1 hhas
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedge
      have hv0 : v = 0 := by
        fin_cases v
        · rfl
        · exact absurd ((Automaton.hasInEdge_iff _ _).2 ⟨0, 0, by
        simp [A]⟩) hno
        · exact absurd ((Automaton.hasInEdge_iff _ _).2 ⟨0, 0, by
        simp [A]⟩) hno
        · exact absurd ((Automaton.hasInEdge_iff _ _).2 ⟨1, 1, by simp [A]⟩) hno
      subst hv0
      rcases hedge with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
    · intro hhas
      obtain ⟨u, a, hedge⟩ := (Automaton.hasInEdge_iff _ _).1 hhas
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedge
      rcases hedge with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
        exact absurd h (by decide)
  -- Unsorted edge list at `eBase = 0`: `(2,3,1), (0,2,0), (1,3,1), (0,1,0)`
  let edgeMem : ℕ → ℕ := fun a ↦
    match a with
    | 0 => 2 | 1 => 3 | 2 => 1
    | 3 => 0 | 4 => 2 | 5 => 0
    | 6 => 1 | 7 => 3 | 8 => 1
    | 9 => 0 | 10 => 1 | 11 => 0
    | _ => 0
  let x₀ : Data 56 :=
    { regs := fun r ↦ if r = edN then 4 else if r = edM then 4
        else if r = edEBase then 0 else if r = edEb then 20 else 0
      mem := edgeMem }
  have hEnc : EdgeListEncodes A code 4 0 x₀.mem := by
    refine ⟨fun k hk ↦ ?_, fun k₁ k₂ h1 h2 e1 e2 e3 ↦ ?_, fun u v a hedge ↦ ?_⟩
    · interval_cases k
      · exact ⟨2, 3, 1, rfl, rfl, rfl, by
      simp [A]⟩
      · exact ⟨0, 2, 0, rfl, rfl, rfl, by
      simp [A]⟩
      · exact ⟨1, 3, 1, rfl, rfl, rfl, by
      simp [A]⟩
      · exact ⟨0, 1, 0, rfl, rfl, rfl, by simp [A]⟩
    · interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | (simp [x₀, edgeMem] at e1 e2 e3)
    · simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedge
      rcases hedge with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨3, by
      omega, rfl, rfl, rfl⟩
      · exact ⟨1, by
      omega, rfl, rfl, rfl⟩
      · exact ⟨2, by
      omega, rfl, rfl, rfl⟩
      · exact ⟨0, by lia, rfl, rfl, rfl⟩
  have hfit : Fits 10 (20 + edSpace 4 4) := by
    exact show 20 + (3 * 4 + 35 * 4 + 32) < 2 ^ 10 by decide
  have hfitE : Fits 10 (0 + 3 * 4) := show 0 + 3 * 4 < 2 ^ 10 by decide
  have hEdisj : ∀ j < 3 * 4, ¬ (Block.mk 20 (edSpace 4 4)).Owns (0 + j) := fun j hj ho ↦ by
    simp only [Block.Owns] at ho; lia
  obtain ⟨_, s, _, hrep, _, hq⟩ := lemma_edge_discovery (w := 10) (eBase := 0) (eb := 20)
    (x₀ := x₀) hA hEnc hfit hfitE hEdisj (by decide) (by decide) (by decide) (by decide)
  let q : Data 56 :=
    { regs := fun r ↦ if r = edN then 4 else if r = edM then 4
        else if r = edEb then 20 else if r = edI then 0 else if r = edJ then 1 else 0
      mem := s.mem }
  obtain ⟨y, _, hyOcc, hyOk, _, _, _⟩ := hq I q hrep (by simp [q]) (by simp [q]) (by simp [q])
    (by simp [q, I]) (by simp [q, I])
  have hcard2 : (intervalOutLabels A I).card = 2 := by
    have hset : intervalOutLabels A I = {0, 1} := by
      ext a
      rw [mem_intervalOutLabels]
      fin_cases a
      · constructor
        · intro _; simp
        · intro _
          exact ⟨1, (Automaton.mem_stepSet_iff _ _ _ _).2 ⟨0,
            (Interval.mem_toSet _ _).2 ((Interval.mem_iff I 0).2 ⟨le_rfl, by decide⟩),
            by simp [A]⟩⟩
      · constructor
        · intro _; simp
        · intro _
          exact ⟨3, (Automaton.mem_stepSet_iff _ _ _ _).2 ⟨1,
            (Interval.mem_toSet _ _).2 ((Interval.mem_iff I 1).2 ⟨by decide, le_rfl⟩),
            by simp [A]⟩⟩
    rw [hset]; decide
  rw [hcard2] at hyOcc hyOk
  refine ⟨s, y, hA, hrep, hyOcc, fun k hk ↦ ?_⟩
  obtain ⟨_, a, ha, hle, hlt, hstep⟩ := hyOk k hk
  fin_cases a
  · refine Or.inl ⟨ha.symm, ?_, ?_⟩
    · have h1 : 1 ∈ A.stepSet I.toSet 0 := (Automaton.mem_stepSet_iff _ _ _ _).2 ⟨0,
        (Interval.mem_toSet _ _).2 ((Interval.mem_iff I 0).2 ⟨le_rfl, by decide⟩), by simp [A]⟩
      have h0 : (0 : Fin 4) ∉ A.stepSet I.toSet 0 := by
        rw [Automaton.mem_stepSet_iff]; rintro ⟨u, _, hedge⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedge
        rcases hedge with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
          exact absurd h (by decide)
      have := (hstep 1).1 h1; have := (hstep 0).not.1 h0; omega
    · have h2 : 2 ∈ A.stepSet I.toSet 0 := (Automaton.mem_stepSet_iff _ _ _ _).2 ⟨0,
        (Interval.mem_toSet _ _).2 ((Interval.mem_iff I 0).2 ⟨le_rfl, by decide⟩), by simp [A]⟩
      have h3 : (3 : Fin 4) ∉ A.stepSet I.toSet 0 := by
        rw [Automaton.mem_stepSet_iff]; rintro ⟨u, _, hedge⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedge
        rcases hedge with ⟨_, hv, ha'⟩ | ⟨_, hv, ha'⟩ | ⟨_, hv, ha'⟩ | ⟨_, hv, ha'⟩ <;>
          first | exact absurd hv (by decide) | exact absurd ha' (by decide)
      have := (hstep 2).1 h2; have := (hstep 3).not.1 h3; omega
  · refine Or.inr ⟨ha.symm, ?_, ?_⟩
    · have h3 : 3 ∈ A.stepSet I.toSet 1 := (Automaton.mem_stepSet_iff _ _ _ _).2 ⟨1,
        (Interval.mem_toSet _ _).2 ((Interval.mem_iff I 1).2 ⟨by decide, le_rfl⟩), by simp [A]⟩
      have h2 : (2 : Fin 4) ∉ A.stepSet I.toSet 1 := by
        rw [Automaton.mem_stepSet_iff]; rintro ⟨u, _, hedge⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hedge
        rcases hedge with ⟨_, hv, ha'⟩ | ⟨_, hv, ha'⟩ | ⟨_, hv, ha'⟩ | ⟨_, hv, ha'⟩ <;>
          first | exact absurd hv (by decide) | exact absurd ha' (by decide)
      have := (hstep 3).1 h3; have := (hstep 2).not.1 h2; omega
    · have h3 : 3 ∈ A.stepSet I.toSet 1 := (Automaton.mem_stepSet_iff _ _ _ _).2 ⟨1,
        (Interval.mem_toSet _ _).2 ((Interval.mem_iff I 1).2 ⟨by decide, le_rfl⟩), by simp [A]⟩
      have := (hstep 3).1 h3; omega

end Papers.arxiv_2607_01007
