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

public import Papers.arxiv_2607_01007.EdgeSortBase
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Linear-Time Rank-Space Relabelling and Sorted CSR Construction (Passes 2–3)

This module proves Passes 2 and 3 and the combined `O(n + m)` specification `edBuildCSRCode_spec`
for rank-space relabelling and `(u, a', v)`-sorted CSR construction on top of `EdgeSortBase.lean`.

## Main results

* `Papers.arxiv_2607_01007.edBuildCSRCode_spec`: builds `CSREncodes` in `O(n + m)` instructions.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM EdSortReg

private theorem edOrig_ne_edTmpR {eb n m r k : ℕ} (hr : r < m) :
    edOrigAddr eb n m + r ≠ edTmpRAddr eb n m + k := by lia

/-- Pass 2 spec: linear-scan rank-space relabelling of non-decreasing `tmpA[0..m-1]` (`1 ≤ m`). -/
private theorem edPass2Code_spec {n m w eBase eb : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (eb + edSpace n m))
    {x : Data 20} (hA_mono : ∀ p₁ p₂, p₁ ≤ p₂ → p₂ < m →
      x.mem (edTmpAAddr eb n m + p₁) ≤ x.mem (edTmpAAddr eb n m + p₂))
    (hN : x.regs sN = n) (hM : x.regs sM = m) (hE : x.regs sEBase = eBase) (hEb : x.regs sEb = eb)
    (h1 : x.regs sOne = 1) (h0 : x.regs sZero = 0)
    (hCnt : x.regs sCnt = edCntAddr eb n m) (hPos : x.regs sPos = edPosAddr eb n m)
    (hTU : x.regs sTmpU = edTmpUAddr eb n m) (hTV : x.regs sTmpV = edTmpVAddr eb n m)
    (hTA : x.regs sTmpA = edTmpAAddr eb n m) (hTR : x.regs sTmpR = edTmpRAddr eb n m) :
    ∃ y σEff, ExecWithin w edPass2Code x y (14 * m + 16) ∧
      y.regs sN = n ∧ y.regs sM = m ∧ y.regs sEBase = eBase ∧ y.regs sEb = eb ∧
      y.regs sOne = 1 ∧ y.regs sZero = 0 ∧
      y.regs sCnt = edCntAddr eb n m ∧ y.regs sPos = edPosAddr eb n m ∧
      y.regs sTmpU = edTmpUAddr eb n m ∧ y.regs sTmpV = edTmpVAddr eb n m ∧
      y.regs sTmpA = edTmpAAddr eb n m ∧ y.regs sTmpR = edTmpRAddr eb n m ∧
      1 ≤ σEff ∧ σEff ≤ m ∧ y.mem (edSigmaAddr eb) = σEff ∧
      (∀ r₁ r₂, r₁ < r₂ → r₂ < σEff →
        y.mem (edOrigAddr eb n m + r₁) < y.mem (edOrigAddr eb n m + r₂)) ∧
      (∀ r < σEff, ∃ p < m, y.mem (edOrigAddr eb n m + r) = x.mem (edTmpAAddr eb n m + p)) ∧
      (∀ p < m, y.mem (edTmpRAddr eb n m + p) < σEff ∧
        y.mem (edOrigAddr eb n m + y.mem (edTmpRAddr eb n m + p)) = x.mem (edTmpAAddr eb n m + p)) ∧
      Modifies ((Block.mk (edSigmaAddr eb) 1).footprint ∪
        (Block.mk (edOrigAddr eb n m) m).footprint ∪
        (Block.mk (edTmpRAddr eb n m) m).footprint) x.mem y.mem := by
  have hfitS : Fits w (eb + 3 * n + 35 * m + 32) := by
    have : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by lia
    rwa [← this]
  let modSet : Finset ℕ :=
    (Block.mk (edSigmaAddr eb) 1).footprint ∪ (Block.mk (edOrigAddr eb n m) m).footprint ∪
    (Block.mk (edTmpRAddr eb n m) m).footprint
  have horig_addr : eb + n + m + m + 2 = edOrigAddr eb n m := by lia
  let initCode : Code .standard 20 :=
    ram[ sAddr2 ← sEb + sN; sAddr2 ← sAddr2 + sM; sAddr2 ← sAddr2 + sM;
         sTmp2 ← #2; sAddr2 ← sAddr2 + sTmp2; sVal ← *sTmpA;
         *sAddr2 ← sVal; *sTmpR ← sZero; sSig ← #1; sI ← #1 ]
  obtain ⟨s₀, hs₀, hs₀_r, hs₀_mem⟩ :
      ∃ z, ExecWithin w initCode x z 10 ∧
        (z.regs sN = n ∧ z.regs sM = m ∧ z.regs sEBase = eBase ∧ z.regs sEb = eb ∧
         z.regs sOne = 1 ∧ z.regs sZero = 0 ∧
         z.regs sCnt = edCntAddr eb n m ∧ z.regs sPos = edPosAddr eb n m ∧
         z.regs sTmpU = edTmpUAddr eb n m ∧ z.regs sTmpV = edTmpVAddr eb n m ∧
         z.regs sTmpA = edTmpAAddr eb n m ∧ z.regs sTmpR = edTmpRAddr eb n m ∧
         z.regs sAddr2 = edOrigAddr eb n m ∧ z.regs sVal = x.mem (edTmpAAddr eb n m) ∧
         z.regs sSig = 1 ∧ z.regs sI = 1) ∧
        z.mem = Function.update
          (Function.update x.mem (edOrigAddr eb n m) (x.mem (edTmpAAddr eb n m)))
          (edTmpRAddr eb n m) 0 := by
      refine WP.exists_execWithin (by
      dsimp only [initCode]
      wram_exec [hN, hM, hEb, h0, hTA, hTR]
      exact ⟨⟨by wram_simp [hN], by
        wram_simp [hM], by wram_simp [hE], by wram_simp [hEb],
        by wram_simp [h1], by wram_simp [h0], by wram_simp [hCnt], by wram_simp [hPos],
        by wram_simp [hTU], by wram_simp [hTV], by wram_simp [hTA], by wram_simp [hTR],
        by wram_simp [horig_addr], by wram_simp, by wram_simp, by wram_simp⟩,
        by wram_simp [horig_addr]⟩)
  let RInv (k : ℕ) (s : Data 20) : Prop :=
    let sig := s.regs sSig
    s.regs sN = n ∧ s.regs sM = m ∧ s.regs sEBase = eBase ∧ s.regs sEb = eb ∧
    s.regs sOne = 1 ∧ s.regs sZero = 0 ∧
    s.regs sCnt = edCntAddr eb n m ∧ s.regs sPos = edPosAddr eb n m ∧
    s.regs sTmpU = edTmpUAddr eb n m ∧ s.regs sTmpV = edTmpVAddr eb n m ∧
    s.regs sTmpA = edTmpAAddr eb n m ∧ s.regs sTmpR = edTmpRAddr eb n m ∧
    s.regs sAddr2 = edOrigAddr eb n m ∧ 1 ≤ k ∧ k ≤ m ∧ 1 ≤ sig ∧ sig ≤ k ∧
    s.regs sVal = x.mem (edTmpAAddr eb n m + (k - 1)) ∧
    s.mem (edOrigAddr eb n m + (sig - 1)) = s.regs sVal ∧
    (∀ r₁ r₂, r₁ < r₂ → r₂ < sig →
      s.mem (edOrigAddr eb n m + r₁) < s.mem (edOrigAddr eb n m + r₂)) ∧
    (∀ r < sig, ∃ p < k, s.mem (edOrigAddr eb n m + r) = x.mem (edTmpAAddr eb n m + p)) ∧
    (∀ p < k, s.mem (edTmpRAddr eb n m + p) < sig ∧
      s.mem (edOrigAddr eb n m + s.mem (edTmpRAddr eb n m + p)) = x.mem (edTmpAAddr eb n m + p)) ∧
    Modifies modSet x.mem s.mem
  let rBody : Code .standard 20 :=
    (ram[ sAddr ← sTmpA + sI; sVal2 ← *sAddr ]).seq
    ((Code.branch (.eq sVal2 sVal)
      (ram[ sTmp ← sSig - sOne; sAddr ← sTmpR + sI; *sAddr ← sTmp ])
      (ram[ sAddr ← sAddr2 + sSig; *sAddr ← sVal2; sAddr ← sTmpR + sI; *sAddr ← sSig;
            sSig ← sSig + sOne; sVal ← sVal2 ])).seq
    (ram[ sI ← sI + sOne ]))
  have hR0 : RInv (s₀.regs sI) s₀ := by
    rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine ⟨hs₀_r.1, hs₀_r.2.1, hs₀_r.2.2.1, hs₀_r.2.2.2.1, hs₀_r.2.2.2.2.1, hs₀_r.2.2.2.2.2.1,
      hs₀_r.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.2.1,
      hs₀_r.2.2.2.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.2.2.2.2.1,
      hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.1, le_rfl, hm, by rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
      by rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
      by simpa using hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · have hne_or : edOrigAddr eb n m ≠ edTmpRAddr eb n m := by
        lia
      rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs₀_mem]
      simpa [Nat.sub_self] using
        (Function.update_of_ne hne_or _ _).trans (Function.update_self _ _ _)
    · intro r₁ r₂ h1 h2; rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h2; lia
    · intro r hr; rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
      have hr0 : r = 0 := by omega
      subst hr0
      refine ⟨0, Nat.zero_lt_one, ?_⟩
      have hne_or : edOrigAddr eb n m ≠ edTmpRAddr eb n m := by lia
      rw [hs₀_mem, Nat.add_zero, Nat.add_zero, Function.update_of_ne hne_or, Function.update_self]
    · intro p hp
      have hp0 : p = 0 := by lia
      subst hp0
      have hne_or : edOrigAddr eb n m ≠ edTmpRAddr eb n m := by lia
      rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs₀_mem, Nat.add_zero, Function.update_self,
        Nat.add_zero, Function.update_of_ne hne_or, Function.update_self]
      exact ⟨Nat.zero_lt_one, rfl⟩
    · intro a ha
      have h1 : a ≠ edTmpRAddr eb n m := fun h ↦ ha (Finset.mem_union.2 (Or.inr (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)))
      have h2 : a ≠ edOrigAddr eb n m := fun h ↦ ha (Finset.mem_union.2 (Or.inl (
        Finset.mem_union.2 (Or.inr (by simp only [Block.mem_footprint, Block.Owns, h]; lia)))))
      rw [hs₀_mem, Function.update_of_ne h1, Function.update_of_ne h2]
  obtain ⟨s₁, hs₁, hRs₁, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sM)
    (N := m) (T := 11) (body := rBody) (x := s₀) RInv (fun s hs ↦ hs.2.1) (by
    intro s hs hlt
    obtain ⟨srN, srM, srE, srEb, sr1, sr0, srCnt, srPos, srTU, srTV, srTA, srTR, srA2,
      hk1, hkle, hsig1, hsigk, hval, horigLast, hstr, hmemOrig, hrank, hmod⟩ := hs
    set k := s.regs sI with hk_reg
    set sig := s.regs sSig with hsig_reg
    have hmem_ak : s.mem (edTmpAAddr eb n m + k) = x.mem (edTmpAAddr eb n m + k) := by
      apply hmod
      intro hm
      simp only [modSet, Finset.mem_union, Block.mem_footprint, Block.Owns] at hm
      lia
    have hmono_k : x.mem (edTmpAAddr eb n m + (k - 1)) ≤ x.mem (edTmpAAddr eb n m + k) :=
      hA_mono (k - 1) k (by lia) hlt
    -- Load `val2 = tmpA[k]` (2 instrs)
    obtain ⟨u₁, hu₁, hu₁_mem, hu₁_reg, hu₁_v2⟩ :
        ∃ z, ExecWithin w (ram[ sAddr ← sTmpA + sI; sVal2 ← *sAddr ]) s z 2 ∧ z.mem = s.mem ∧
          (∀ r : Fin 20, r ≠ sAddr → r ≠ sVal2 → z.regs r = s.regs r) ∧
          z.regs sVal2 = x.mem (edTmpAAddr eb n m + k) := by
        refine WP.exists_execWithin (by
        wram_exec [srTA, ← hk_reg]
        · refine ⟨rfl, fun r h1 h2 ↦ ?_, by
          wram_simp [hmem_ak]⟩
          wram_simp [h1, h2]
        · exact hfitS.of_le (by lia))
    by_cases hsame : x.mem (edTmpAAddr eb n m + k) = x.mem (edTmpAAddr eb n m + (k - 1))
    · have hc : (Cond.eq sVal2 sVal).Holds u₁ := by
        change u₁.regs sVal2 = u₁.regs sVal
        rw [hu₁_v2, hu₁_reg sVal (by decide) (by decide), hval, hsame]
      obtain ⟨u₂, hu₂, hu₂_reg, hu₂_mem⟩ :
          ∃ z, ExecWithin w (ram[ sTmp ← sSig - sOne; sAddr ← sTmpR + sI; *sAddr ← sTmp ]) u₁ z 3 ∧
            (∀ r : Fin 20, r ≠ sTmp → r ≠ sAddr → z.regs r = u₁.regs r) ∧
            z.mem = Function.update s.mem (edTmpRAddr eb n m + k) (sig - 1) := by
        refine WP.exists_execWithin (by
          wram_exec [hu₁_reg sSig (by decide) (by decide), ← hsig_reg,
            hu₁_reg sOne (by decide) (by decide), sr1,
            hu₁_reg sTmpR (by decide) (by decide), srTR,
            hu₁_reg sI (by decide) (by decide), ← hk_reg]
          · refine ⟨fun r h1 h2 ↦ ?_, by wram_simp [hu₁_mem]⟩
            wram_simp [h1, h2]
          · exact hfitS.of_le (by lia))
      obtain ⟨s', hu₃, hu₃_mem, hu₃_reg, hu₃_I⟩ :
          ∃ z, ExecWithin w (ram[ sI ← sI + sOne ]) u₂ z 1 ∧ z.mem = u₂.mem ∧
            (∀ r : Fin 20, r ≠ sI → z.regs r = u₂.regs r) ∧ z.regs sI = k + 1 := by
        refine WP.exists_execWithin (by
          wram_exec [hu₂_reg sI (by decide) (by decide), hu₁_reg sI (by decide) (by decide),
            ← hk_reg,
            hu₂_reg sOne (by decide) (by decide), hu₁_reg sOne (by decide) (by decide), sr1]
          · refine ⟨rfl, fun r h1 ↦ ?_, by
            wram_simp⟩
            wram_simp [h1])
      have hpres : ∀ r : Fin 20, r ≠ sAddr → r ≠ sVal2 → r ≠ sTmp → r ≠ sI →
          s'.regs r = s.regs r := fun r h1 h2 h3 h4 ↦
        (hu₃_reg r h4).trans ((hu₂_reg r h3 h1).trans (hu₁_reg r h1 h2))
      refine ⟨s', (hu₁.seq ((ExecWithin.branch_pos hc hu₂).seq hu₃)).mono (by omega),
        ⟨by rw [hpres sN (by decide) (by decide) (by decide) (by decide), srN],
         by rw [hpres sM (by decide) (by decide) (by decide) (by decide), srM],
         by rw [hpres sEBase (by decide) (by decide) (by decide) (by decide), srE],
         by rw [hpres sEb (by decide) (by decide) (by decide) (by decide), srEb],
         by rw [hpres sOne (by decide) (by decide) (by decide) (by decide), sr1],
         by rw [hpres sZero (by decide) (by decide) (by decide) (by decide), sr0],
         by rw [hpres sCnt (by decide) (by decide) (by decide) (by decide), srCnt],
         by rw [hpres sPos (by decide) (by decide) (by decide) (by decide), srPos],
         by rw [hpres sTmpU (by decide) (by decide) (by decide) (by decide), srTU],
         by rw [hpres sTmpV (by decide) (by decide) (by decide) (by decide), srTV],
         by rw [hpres sTmpA (by decide) (by decide) (by decide) (by decide), srTA],
         by rw [hpres sTmpR (by decide) (by decide) (by decide) (by decide), srTR],
         by rw [hpres sAddr2 (by decide) (by decide) (by decide) (by decide), srA2],
         by omega, by omega,
         by rw [hpres sSig (by decide) (by decide) (by decide) (by decide)]; exact hsig1,
         by rw [hpres sSig (by decide) (by decide) (by decide) (by decide)]; omega,
         by rw [hpres sVal (by decide) (by decide) (by decide) (by decide), hval, ← hsame]; simp,
         ?_, ?_, ?_, ?_, ?_⟩, hu₃_I⟩
      · rw [hpres sSig (by decide) (by decide) (by decide) (by decide),
          hpres sVal (by decide) (by decide) (by decide) (by decide), hu₃_mem, hu₂_mem,
          Function.update_of_ne (edOrig_ne_edTmpR (by omega))]
        exact horigLast
      · intro r₁ r₂ h1 h2
        rw [hpres sSig (by decide) (by decide) (by decide) (by decide)] at h2
        rw [hu₃_mem, hu₂_mem,
          Function.update_of_ne (edOrig_ne_edTmpR (by omega)),
          Function.update_of_ne (edOrig_ne_edTmpR (by omega))]
        exact hstr r₁ r₂ h1 h2
      · intro r hr
        rw [hpres sSig (by decide) (by decide) (by decide) (by decide)] at hr
        obtain ⟨p, hp, hpeq⟩ := hmemOrig r hr
        refine ⟨p, by omega, ?_⟩
        rw [hu₃_mem, hu₂_mem, Function.update_of_ne (edOrig_ne_edTmpR (by omega))]
        exact hpeq
      · intro p hp
        rw [hpres sSig (by decide) (by decide) (by decide) (by decide), hu₃_mem, hu₂_mem]
        by_cases hpk : p = k
        · subst hpk
          rw [Function.update_self, Function.update_of_ne (edOrig_ne_edTmpR (by omega)),
            horigLast, hval, hsame]
          exact ⟨by omega, rfl⟩
        · have ⟨h1, h2⟩ := hrank p (by omega)
          have hne_pk : edTmpRAddr eb n m + p ≠ edTmpRAddr eb n m + k := by omega
          have hne_or : edOrigAddr eb n m + s.mem (edTmpRAddr eb n m + p) ≠
              edTmpRAddr eb n m + k := edOrig_ne_edTmpR (by omega)
          rw [Function.update_of_ne hne_pk, Function.update_of_ne hne_or]
          exact ⟨h1, h2⟩
      · intro a ha
        have hne : a ≠ edTmpRAddr eb n m + k := fun h ↦ ha (Finset.mem_union.2 (Or.inr (by
          simp only [Block.mem_footprint, Block.Owns, h]; omega)))
        rw [hu₃_mem, hu₂_mem, Function.update_of_ne hne]; exact hmod a ha
    · have hgt : x.mem (edTmpAAddr eb n m + (k - 1)) < x.mem (edTmpAAddr eb n m + k) := by
        omega
      have hc : ¬ (Cond.eq sVal2 sVal).Holds u₁ := by
        change ¬ u₁.regs sVal2 = u₁.regs sVal
        rw [hu₁_v2, hu₁_reg sVal (by decide) (by decide), hval]; exact hsame
      obtain ⟨u₂, hu₂, hu₂_reg, hu₂_sig, hu₂_val, hu₂_mem⟩ :
          ∃ z, ExecWithin w (ram[ sAddr ← sAddr2 + sSig; *sAddr ← sVal2;
                sAddr ← sTmpR + sI; *sAddr ← sSig; sSig ← sSig + sOne; sVal ← sVal2 ]) u₁ z 6 ∧
            (∀ r : Fin 20, r ≠ sAddr → r ≠ sSig → r ≠ sVal → z.regs r = u₁.regs r) ∧
            z.regs sSig = sig + 1 ∧ z.regs sVal = x.mem (edTmpAAddr eb n m + k) ∧
            z.mem = Function.update (Function.update s.mem (edOrigAddr eb n m + sig)
              (x.mem (edTmpAAddr eb n m + k))) (edTmpRAddr eb n m + k) sig := by
        refine WP.exists_execWithin (by
          wram_exec [hu₁_reg sAddr2 (by decide) (by decide), srA2,
            hu₁_reg sSig (by decide) (by decide), ← hsig_reg, hu₁_v2,
            hu₁_reg sTmpR (by decide) (by decide), srTR,
            hu₁_reg sI (by decide) (by decide), ← hk_reg,
            hu₁_reg sOne (by decide) (by decide), sr1]
          · refine ⟨fun r h1 h2 h3 ↦ ?_, by wram_simp, by wram_simp, by wram_simp [hu₁_mem]⟩
            wram_simp [h1, h2, h3]
          · exact hfitS.of_le (by lia))
      obtain ⟨s', hu₃, hu₃_mem, hu₃_reg, hu₃_I⟩ :
          ∃ z, ExecWithin w (ram[ sI ← sI + sOne ]) u₂ z 1 ∧ z.mem = u₂.mem ∧
            (∀ r : Fin 20, r ≠ sI → z.regs r = u₂.regs r) ∧ z.regs sI = k + 1 := by
        refine WP.exists_execWithin (by
          wram_exec [hu₂_reg sI (by decide) (by decide) (by decide),
            hu₁_reg sI (by decide) (by decide), ← hk_reg,
            hu₂_reg sOne (by decide) (by decide) (by decide),
            hu₁_reg sOne (by decide) (by decide), sr1]
          · refine ⟨rfl, fun r h1 ↦ ?_, by wram_simp⟩
            wram_simp [h1])
      have hpres : ∀ r : Fin 20, r ≠ sAddr → r ≠ sVal2 → r ≠ sSig → r ≠ sVal → r ≠ sI →
          s'.regs r = s.regs r := fun r h1 h2 h3 h4 h5 ↦
        (hu₃_reg r h5).trans ((hu₂_reg r h1 h3 h4).trans (hu₁_reg r h1 h2))
      have hs'_sig : s'.regs sSig = sig + 1 := (hu₃_reg sSig (by decide)).trans hu₂_sig
      have hs'_val : s'.regs sVal = x.mem (edTmpAAddr eb n m + k) :=
        (hu₃_reg sVal (by decide)).trans hu₂_val
      refine ⟨s', (hu₁.seq ((ExecWithin.branch_neg hc hu₂).seq hu₃)).mono (by lia),
        ⟨by rw [hpres sN (by decide) (by decide) (by decide) (by decide) (by decide), srN],
         by rw [hpres sM (by decide) (by decide) (by decide) (by decide) (by decide), srM],
         by rw [hpres sEBase (by decide) (by decide) (by decide) (by decide) (by decide), srE],
         by rw [hpres sEb (by decide) (by decide) (by decide) (by decide) (by decide), srEb],
         by rw [hpres sOne (by decide) (by decide) (by decide) (by decide) (by decide), sr1],
         by rw [hpres sZero (by decide) (by decide) (by decide) (by decide) (by decide), sr0],
         by rw [hpres sCnt (by decide) (by decide) (by decide) (by decide) (by decide), srCnt],
         by rw [hpres sPos (by decide) (by decide) (by decide) (by decide) (by decide), srPos],
         by rw [hpres sTmpU (by decide) (by decide) (by decide) (by decide) (by decide), srTU],
         by rw [hpres sTmpV (by decide) (by decide) (by decide) (by decide) (by decide), srTV],
         by rw [hpres sTmpA (by decide) (by decide) (by decide) (by decide) (by decide), srTA],
         by rw [hpres sTmpR (by decide) (by decide) (by decide) (by decide) (by decide), srTR],
         by rw [hpres sAddr2 (by decide) (by decide) (by decide) (by decide) (by decide), srA2],
         by omega, by omega, by rw [hs'_sig]; omega, by rw [hs'_sig]; omega,
         by rw [hs'_val]; simp, ?_, ?_, ?_, ?_, ?_⟩, hu₃_I⟩
      · rw [hs'_sig, hs'_val, hu₃_mem, hu₂_mem, Nat.add_sub_cancel,
          Function.update_of_ne (edOrig_ne_edTmpR (by omega)), Function.update_self]
      · intro r₁ r₂ h1 h2
        rw [hs'_sig] at h2
        have hne1 := edOrig_ne_edTmpR (eb := eb) (n := n) (m := m) (k := k) (r := r₁) (by omega)
        have hne2 := edOrig_ne_edTmpR (eb := eb) (n := n) (m := m) (k := k) (r := r₂) (by omega)
        rw [hu₃_mem, hu₂_mem, Function.update_of_ne hne1, Function.update_of_ne hne2]
        by_cases hr2 : r₂ = sig
        · subst hr2
          rw [Function.update_self, Function.update_of_ne (by omega)]
          by_cases hr1 : r₁ = sig - 1
          · subst hr1; rw [horigLast, hval]; exact hgt
          · exact lt_trans (hstr r₁ (sig - 1) (by omega) (by omega))
              (by rw [horigLast, hval]; exact hgt)
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hstr r₁ r₂ h1 (by omega)
      · intro r hr
        rw [hs'_sig] at hr
        have hne_rt := edOrig_ne_edTmpR (eb := eb) (n := n) (m := m) (k := k) (r := r) (by omega)
        rw [hu₃_mem, hu₂_mem, Function.update_of_ne hne_rt]
        by_cases hreq : r = sig
        · subst hreq; rw [Function.update_self]; exact ⟨k, by omega, rfl⟩
        · rw [Function.update_of_ne (by omega)]
          obtain ⟨p, hp, hpeq⟩ := hmemOrig r (by omega)
          exact ⟨p, by omega, hpeq⟩
      · intro p hp
        rw [hs'_sig, hu₃_mem, hu₂_mem]
        by_cases hpk : p = k
        · subst hpk
          have hne_os :=
            edOrig_ne_edTmpR (eb := eb) (n := n) (m := m) (k := k) (r := sig) (by omega)
          rw [Function.update_self, Function.update_of_ne hne_os, Function.update_self]
          exact ⟨by omega, rfl⟩
        · have ⟨h1, h2⟩ := hrank p (by omega)
          have hne_pk : edTmpRAddr eb n m + p ≠ edTmpRAddr eb n m + k := by omega
          have hne_to : edTmpRAddr eb n m + p ≠ edOrigAddr eb n m + sig :=
            (edOrig_ne_edTmpR (by omega)).symm
          have hne_or : edOrigAddr eb n m + s.mem (edTmpRAddr eb n m + p) ≠
              edTmpRAddr eb n m + k := edOrig_ne_edTmpR (by omega)
          have hne_os : edOrigAddr eb n m + s.mem (edTmpRAddr eb n m + p) ≠
              edOrigAddr eb n m + sig := by omega
          rw [Function.update_of_ne hne_pk, Function.update_of_ne hne_to,
            Function.update_of_ne hne_or, Function.update_of_ne hne_os]
          exact ⟨by omega, h2⟩
      · intro a ha
        have h1 : a ≠ edTmpRAddr eb n m + k := fun h ↦ ha (Finset.mem_union.2 (Or.inr (by
          simp only [Block.mem_footprint, Block.Owns, h]; omega)))
        have h2 : a ≠ edOrigAddr eb n m + sig := fun h ↦ ha (Finset.mem_union.2 (Or.inl (
          Finset.mem_union.2 (Or.inr (by simp only [Block.mem_footprint, Block.Owns, h]; omega)))))
        rw [hu₃_mem, hu₂_mem, Function.update_of_ne h1, Function.update_of_ne h2]
        exact hmod a ha)
    (by rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hm) hR0
  -- Final store `*sEb ← sSig` (1 instr)
  have hst : ExecWithin (B :=
    .standard) w (ram[ *sEb ← sSig ]) s₁ (s₁.write eb (s₁.regs sSig)) 1 := by
    have h := ExecWithin.store (B := .standard) (w := w) (a := sEb) (s := sSig) (x := s₁)
    rwa [hRs₁.2.2.2.1] at h
  have hchain := hs₀.seq (hs₁.seq hst)
  rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hchain
  refine ⟨s₁.write eb (s₁.regs sSig), s₁.regs sSig, hchain.mono (by omega),
    hRs₁.1, hRs₁.2.1, hRs₁.2.2.1, hRs₁.2.2.2.1, hRs₁.2.2.2.2.1, hRs₁.2.2.2.2.2.1,
    hRs₁.2.2.2.2.2.2.1, hRs₁.2.2.2.2.2.2.2.1, hRs₁.2.2.2.2.2.2.2.2.1,
    hRs₁.2.2.2.2.2.2.2.2.2.1, hRs₁.2.2.2.2.2.2.2.2.2.2.1, hRs₁.2.2.2.2.2.2.2.2.2.2.2.1,
    hRs₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRs₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [Data.write_mem]; exact Function.update_self eb _ _, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ h1 h2
    rw [Data.write_mem, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hRs₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁ r₂ h1 h2
  · intro r hr
    rw [Data.write_mem, Function.update_of_ne (by omega)]
    exact hRs₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr
  · intro p hp
    rw [Data.write_mem, Function.update_of_ne (by lia),
      Function.update_of_ne (by lia)]
    exact hRs₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp
  · intro a ha
    have hne : a ≠ eb := fun h ↦ ha (Finset.mem_union.2 (Or.inl (
      Finset.mem_union.2 (Or.inl (by simp only [Block.mem_footprint, Block.Owns, h]; lia)))))
    rw [Data.write_mem, Function.update_of_ne hne]
    exact hRs₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a ha

/-- One scatter step (`sc1; sc2`) of Pass 3. -/
private theorem edPass3ScatterStep_spec {n m w eb p slot : ℕ}
    (hfitS : Fits w (eb + 3 * n + 35 * m + 32))
    {s : Data 20} (h1 : s.regs sOne = 1) (h0 : s.regs sZero = 0)
    (hN : s.regs sN = n) (hM : s.regs sM = m) (hEb : s.regs sEb = eb)
    (hCnt : s.regs sCnt = edCntAddr eb n m) (hPos : s.regs sPos = edPosAddr eb n m)
    (hTU : s.regs sTmpU = edTmpUAddr eb n m) (hTV : s.regs sTmpV = edTmpVAddr eb n m)
    (hTR : s.regs sTmpR = edTmpRAddr eb n m)
    (hLreg : s.regs sTmp = edLAddr eb n) (hHreg : s.regs sSig = edHeadAddr eb n m)
    (hI : s.regs sI = p)
    {uVal rVal vVal : ℕ} (hp : p < m) (hu : uVal < n) (hslot : slot < m)
    (hmU : s.mem (edTmpUAddr eb n m + p) = uVal)
    (hmR : s.mem (edTmpRAddr eb n m + p) = rVal)
    (hmV : s.mem (edTmpVAddr eb n m + p) = vVal)
    (hmPos : s.mem (edPosAddr eb n m + uVal) = slot) :
    let sc1 : Code .standard 20 := ram[
      sAddr ← sTmpU + sI; sVal ← *sAddr; sAddr2 ← sPos + sVal; sVal2 ← *sAddr2;
      sTmp2 ← sVal2 + sOne; *sAddr2 ← sTmp2 ]
    let sc2 : Code .standard 20 := ram[
      sAddr ← sTmpR + sI; sVal ← *sAddr; sAddr2 ← sTmp + sVal2; *sAddr2 ← sVal;
      sAddr ← sTmpV + sI; sVal ← *sAddr; sAddr2 ← sSig + sVal2; *sAddr2 ← sVal;
      sI ← sI + sOne ]
    ∃ s', ExecWithin w (sc1.seq sc2) s s' 15 ∧
      (s'.regs sN = n ∧ s'.regs sM = m ∧ s'.regs sEb = eb ∧ s'.regs sOne = 1 ∧
       s'.regs sZero = 0 ∧ s'.regs sCnt = edCntAddr eb n m ∧ s'.regs sPos = edPosAddr eb n m ∧
       s'.regs sTmpU = edTmpUAddr eb n m ∧ s'.regs sTmpV = edTmpVAddr eb n m ∧
       s'.regs sTmpR = edTmpRAddr eb n m) ∧
      s'.regs sTmp = edLAddr eb n ∧ s'.regs sSig = edHeadAddr eb n m ∧ s'.regs sI = p + 1 ∧
      s'.mem = Function.update (Function.update
        (Function.update s.mem (edPosAddr eb n m + uVal) (slot + 1))
        (edLAddr eb n + slot) rVal) (edHeadAddr eb n m + slot) vVal := by
  intro sc1 sc2
  obtain ⟨w₁, hw₁, hw₁_B, hw₁_L, hw₁_H, hw₁_I, hw₁_v2, hw₁_mem⟩ :
      ∃ z, ExecWithin w sc1 s z 6 ∧
        (z.regs sN = n ∧ z.regs sM = m ∧ z.regs sEb = eb ∧ z.regs sOne = 1 ∧
         z.regs sZero = 0 ∧ z.regs sCnt = edCntAddr eb n m ∧ z.regs sPos = edPosAddr eb n m ∧
         z.regs sTmpU = edTmpUAddr eb n m ∧ z.regs sTmpV = edTmpVAddr eb n m ∧
         z.regs sTmpR = edTmpRAddr eb n m) ∧
        z.regs sTmp = edLAddr eb n ∧ z.regs sSig = edHeadAddr eb n m ∧
        z.regs sI = p ∧ z.regs sVal2 = slot ∧
        z.mem = Function.update s.mem (edPosAddr eb n m + uVal) (slot + 1) := by
      refine WP.exists_execWithin (by
      dsimp only [sc1]
      wram_exec [h1, hPos, hTU, hI]
      · exact ⟨⟨by wram_simp [hN], by
          wram_simp [hM], by wram_simp [hEb], by wram_simp [h1],
          by wram_simp [h0], by wram_simp [hCnt], by wram_simp [hPos], by wram_simp [hTU],
          by wram_simp [hTV], by wram_simp [hTR]⟩,
          by wram_simp [hLreg], by wram_simp [hHreg], by wram_simp [hI],
          by wram_simp [hmU, hmPos], by wram_simp [hmU, hmPos]⟩
      all_goals exact hfitS.of_le (by
        (try rw [hmU]); (try rw [hmPos]);
        lia))
  have hw₁_r : w₁.mem (edTmpRAddr eb n m + p) = rVal := by
    rw [hw₁_mem, Function.update_of_ne (by lia), hmR]
  have hw₁_v : w₁.mem (edTmpVAddr eb n m + p) = vVal := by
    rw [hw₁_mem, Function.update_of_ne (by lia), hmV]
  obtain ⟨s', hw₂, hw₂_B, hw₂_L, hw₂_H, hw₂_I, hw₂_mem⟩ :
      ∃ z, ExecWithin w sc2 w₁ z 9 ∧
        (z.regs sN = n ∧ z.regs sM = m ∧ z.regs sEb = eb ∧ z.regs sOne = 1 ∧
         z.regs sZero = 0 ∧ z.regs sCnt = edCntAddr eb n m ∧ z.regs sPos = edPosAddr eb n m ∧
         z.regs sTmpU = edTmpUAddr eb n m ∧ z.regs sTmpV = edTmpVAddr eb n m ∧
         z.regs sTmpR = edTmpRAddr eb n m) ∧
        z.regs sTmp = edLAddr eb n ∧ z.regs sSig = edHeadAddr eb n m ∧ z.regs sI = p + 1 ∧
        z.mem = Function.update (Function.update w₁.mem (edLAddr eb n + slot) rVal)
          (edHeadAddr eb n m + slot) vVal := by
      refine WP.exists_execWithin (by
      dsimp only [sc2]
      wram_exec [hw₁_B.2.2.2.1, hw₁_B.2.2.2.2.2.2.2.2.2, hw₁_B.2.2.2.2.2.2.2.2.1,
        hw₁_L, hw₁_H, hw₁_I, hw₁_v2]
      · refine ⟨⟨by wram_simp [hw₁_B.1], by
          wram_simp [hw₁_B.2.1], by wram_simp [hw₁_B.2.2.1],
          by wram_simp [hw₁_B.2.2.2.1], by wram_simp [hw₁_B.2.2.2.2.1],
          by wram_simp [hw₁_B.2.2.2.2.2.1], by wram_simp [hw₁_B.2.2.2.2.2.2.1],
          by wram_simp [hw₁_B.2.2.2.2.2.2.2.1], by wram_simp [hw₁_B.2.2.2.2.2.2.2.2.1],
          by wram_simp [hw₁_B.2.2.2.2.2.2.2.2.2]⟩,
          by wram_simp [hw₁_L], by wram_simp [hw₁_H], by wram_simp, ?_⟩
        simp only [Data.write_mem, Data.set_mem, hw₁_r]
        rw [Function.update_of_ne (by lia), hw₁_v]
      all_goals exact hfitS.of_le (by
        lia))
  exact ⟨s', hw₁.seq hw₂, hw₂_B, hw₂_L, hw₂_H, hw₂_I, by rw [hw₂_mem, hw₁_mem]⟩

private theorem edOut_ne_edHead {eb n m u s : ℕ} (hu : u ≤ n) :
    edOutOffAddr eb + u ≠ edHeadAddr eb n m + s := by lia
private theorem edOut_ne_edL {eb n u s : ℕ} (hu : u ≤ n) :
    edOutOffAddr eb + u ≠ edLAddr eb n + s := by lia
private theorem edOut_ne_edPos {eb n m u v : ℕ} (hu : u ≤ n) :
    edOutOffAddr eb + u ≠ edPosAddr eb n m + v := by lia
private theorem edPos_ne_edHead {eb n m u s : ℕ} (hs : s < m) :
    edPosAddr eb n m + u ≠ edHeadAddr eb n m + s := by lia
private theorem edPos_ne_edL {eb n m u s : ℕ} (hs : s < m) :
    edPosAddr eb n m + u ≠ edLAddr eb n + s := by lia
private theorem edL_ne_edHead {eb n m s₁ s₂ : ℕ} (hs₁ : s₁ < m) :
    edLAddr eb n + s₁ ≠ edHeadAddr eb n m + s₂ := by lia
private theorem edL_ne_edPos {eb n m s u : ℕ} (hs : s < m) :
    edLAddr eb n + s ≠ edPosAddr eb n m + u := by lia
private theorem edHead_ne_edL {eb n m s₁ s₂ : ℕ} (hs₂ : s₂ < m) :
    edHeadAddr eb n m + s₁ ≠ edLAddr eb n + s₂ := by lia
private theorem edHead_ne_edPos {eb n m s u : ℕ} (hs : s < m) :
    edHeadAddr eb n m + s ≠ edPosAddr eb n m + u := by lia
private theorem edHead_mem_mod {eb n m s : ℕ} (hs : s < m) :
    edHeadAddr eb n m + s ∈ (Block.mk (edOutOffAddr eb) (n + 1 + 2 * m)).footprint ∪
      (Block.mk (edCntAddr eb n m) (2 * n)).footprint :=
  Finset.mem_union.2 (Or.inl (by simp only [Block.mem_footprint, Block.Owns]; lia))
private theorem edL_mem_mod {eb n m s : ℕ} (hs : s < m) :
    edLAddr eb n + s ∈ (Block.mk (edOutOffAddr eb) (n + 1 + 2 * m)).footprint ∪
      (Block.mk (edCntAddr eb n m) (2 * n)).footprint :=
  Finset.mem_union.2 (Or.inl (by simp only [Block.mem_footprint, Block.Owns]; lia))
private theorem edPos_mem_mod {eb n m u : ℕ} (hu : u < n) :
    edPosAddr eb n m + u ∈ (Block.mk (edOutOffAddr eb) (n + 1 + 2 * m)).footprint ∪
      (Block.mk (edCntAddr eb n m) (2 * n)).footprint :=
  Finset.mem_union.2 (Or.inr (by simp only [Block.mem_footprint, Block.Owns]; lia))

/-- Pass 3 sub-loop 4 (scatter): scatters `(tmpR[p], tmpV[p])` into `(L, Head)` using `pos`. -/
private theorem edPass3Scatter_spec {n m w eb : ℕ}
    (hfit : Fits w (eb + edSpace n m))
    {x s₃ : Data 20} (hU_lt : ∀ p < m, x.mem (edTmpUAddr eb n m + p) < n)
    (hN : s₃.regs sN = n) (hM : s₃.regs sM = m) (hEb : s₃.regs sEb = eb)
    (h1 : s₃.regs sOne = 1) (h0 : s₃.regs sZero = 0)
    (hCnt : s₃.regs sCnt = edCntAddr eb n m) (hPos : s₃.regs sPos = edPosAddr eb n m)
    (hTU : s₃.regs sTmpU = edTmpUAddr eb n m) (hTV : s₃.regs sTmpV = edTmpVAddr eb n m)
    (hTR : s₃.regs sTmpR = edTmpRAddr eb n m)
    (hAddr : s₃.regs sAddr = edOutOffAddr eb)
    (hTmp : s₃.regs sTmp = bucketStart (fun p ↦ x.mem (edTmpUAddr eb n m + p)) m n)
    (houtpos : ∀ u < n,
      s₃.mem (edOutOffAddr eb + u) = bucketStart (fun p ↦ x.mem (edTmpUAddr eb n m + p)) m u ∧
      s₃.mem (edPosAddr eb n m + u) = bucketStart (fun p ↦ x.mem (edTmpUAddr eb n m + p)) m u)
    (hmod0 : Modifies ((Block.mk (edOutOffAddr eb) (n + 1 + 2 * m)).footprint ∪
      (Block.mk (edCntAddr eb n m) (2 * n)).footprint) x.mem s₃.mem) :
    let keyU : ℕ → ℕ := fun p ↦ x.mem (edTmpUAddr eb n m + p)
    let midCode : Code .standard 20 :=
      ram[ sAddr2 ← sAddr + sN; *sAddr2 ← sTmp; sTmp ← sEb + sN; sTmp2 ← #2;
           sTmp ← sTmp + sTmp2; sSig ← sTmp + sM; sI ← #0 ]
    let sc1 : Code .standard 20 :=
      ram[ sAddr ← sTmpU + sI; sVal ← *sAddr; sAddr2 ← sPos + sVal;
           sVal2 ← *sAddr2; sTmp2 ← sVal2 + sOne; *sAddr2 ← sTmp2 ]
    let sc2 : Code .standard 20 :=
      ram[ sAddr ← sTmpR + sI; sVal ← *sAddr; sAddr2 ← sTmp + sVal2; *sAddr2 ← sVal;
           sAddr ← sTmpV + sI; sVal ← *sAddr; sAddr2 ← sSig + sVal2; *sAddr2 ← sVal;
           sI ← sI + sOne ]
    ∃ y, ExecWithin w (midCode.seq (Code.loop (.lt sI sM) (sc1.seq sc2))) s₃ y (17 * m + 9) ∧
      (∀ u ≤ n, y.mem (edOutOffAddr eb + u) = bucketStart keyU m u) ∧
      (∀ p < m,
        let e := sortSlot keyU m p
        y.mem (edLAddr eb n + e) = x.mem (edTmpRAddr eb n m + p) ∧
        y.mem (edHeadAddr eb n m + e) = x.mem (edTmpVAddr eb n m + p)) ∧
      Modifies ((Block.mk (edOutOffAddr eb) (n + 1 + 2 * m)).footprint ∪
        (Block.mk (edCntAddr eb n m) (2 * n)).footprint) x.mem y.mem := by
  intro keyU midCode sc1 sc2
  have hfitS : Fits w (eb + 3 * n + 35 * m + 32) := by
    have : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by lia
    rwa [← this]
  let modSet : Finset ℕ :=
    (Block.mk (edOutOffAddr eb) (n + 1 + 2 * m)).footprint ∪
    (Block.mk (edCntAddr eb n m) (2 * n)).footprint
  have htmp_not_mod : ∀ a,
      (Block.mk (edTmpUAddr eb n m) (4 * m)).Owns a → a ∉ modSet := by
    intro a ha hm
    simp only [modSet, Finset.mem_union, Block.mem_footprint, Block.Owns] at hm
    simp only [Block.Owns] at ha
    lia
  let BaseRegs (s : Data 20) : Prop :=
    s.regs sN = n ∧ s.regs sM = m ∧ s.regs sEb = eb ∧ s.regs sOne = 1 ∧ s.regs sZero = 0 ∧
    s.regs sCnt = edCntAddr eb n m ∧ s.regs sPos = edPosAddr eb n m ∧
    s.regs sTmpU = edTmpUAddr eb n m ∧ s.regs sTmpV = edTmpVAddr eb n m ∧
    s.regs sTmpR = edTmpRAddr eb n m
  have hL_eq : eb + n + 2 = edLAddr eb n := by lia
  have hH_eq : edLAddr eb n + m = edHeadAddr eb n m := by lia
  obtain ⟨t₀, ht₀, ht₀_B, ht₀_L, ht₀_H, ht₀_I, ht₀_mem⟩ :
      ∃ z, ExecWithin w midCode s₃ z 7 ∧ BaseRegs z ∧
        z.regs sTmp = edLAddr eb n ∧ z.regs sSig = edHeadAddr eb n m ∧ z.regs sI = 0 ∧
        z.mem = Function.update s₃.mem (edOutOffAddr eb + n) (bucketStart keyU m n) := by
      refine WP.exists_execWithin (by
      dsimp only [midCode]
      wram_exec [hN, hM, hEb, hAddr, hTmp]
      · exact ⟨⟨by wram_simp [hN], by
          wram_simp [hM], by wram_simp [hEb],
          by wram_simp [h1], by wram_simp [h0], by wram_simp [hCnt], by wram_simp [hPos],
          by wram_simp [hTU], by wram_simp [hTV], by wram_simp [hTR]⟩,
          by wram_simp [hL_eq], by wram_simp [hL_eq, hH_eq], by wram_simp, rfl⟩
      · exact hfitS.of_le (by lia))
  let SInv (k : ℕ) (s : Data 20) : Prop :=
    BaseRegs s ∧ k ≤ m ∧ s.regs sTmp = edLAddr eb n ∧ s.regs sSig = edHeadAddr eb n m ∧
    (∀ u ≤ n, s.mem (edOutOffAddr eb + u) = bucketStart keyU m u) ∧
    (∀ u < n, s.mem (edPosAddr eb n m + u) = bucketStart keyU m u + countLt keyU k u) ∧
    (∀ p < k,
      let e := sortSlot keyU m p
      s.mem (edLAddr eb n + e) = x.mem (edTmpRAddr eb n m + p) ∧
      s.mem (edHeadAddr eb n m + e) = x.mem (edTmpVAddr eb n m + p)) ∧
    Modifies modSet x.mem s.mem
  have hS0 : SInv (t₀.regs sI) t₀ := by
    rw [ht₀_I]
    refine ⟨ht₀_B, Nat.zero_le _, ht₀_L, ht₀_H, ?_, ?_, fun _ h ↦ by
    lia, ?_⟩
    · intro u hu
      rw [ht₀_mem]
      by_cases hun : u = n
      · subst hun; simp
      · rw [Function.update_of_ne (by omega)]; exact (houtpos u (by omega)).1
    · intro u hu
      rw [ht₀_mem, Function.update_of_ne (by lia),
        countLt_zero, Nat.add_zero]
      exact (houtpos u hu).2
    · intro a ha
      have hne : a ≠ edOutOffAddr eb + n := fun h ↦ ha (Finset.mem_union.2 (Or.inl (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)))
      rw [ht₀_mem, Function.update_of_ne hne]; exact hmod0 a ha
  obtain ⟨y, hy, hSy, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sM)
    (N := m) (T := 15) (body := sc1.seq sc2) (x := t₀) SInv (fun s hs ↦ hs.1.2.1) (by
    intro s hs hlt
    obtain ⟨hB, _, hLreg, hHreg, hout, hpos, hscat, hmod⟩ := hs
    set p := s.regs sI with hp_reg
    have hmem_u : s.mem (edTmpUAddr eb n m + p) = keyU p :=
      hmod _ (htmp_not_mod _ (by simp only [Block.Owns]; lia))
    have hmem_r : s.mem (edTmpRAddr eb n m + p) = x.mem (edTmpRAddr eb n m + p) :=
      hmod _ (htmp_not_mod _ (by simp only [Block.Owns]; lia))
    have hmem_v : s.mem (edTmpVAddr eb n m + p) = x.mem (edTmpVAddr eb n m + p) :=
      hmod _ (htmp_not_mod _ (by simp only [Block.Owns]; lia))
    have hU_lt' : ∀ p < m, keyU p < n := hU_lt
    have hup_lt : keyU p < n := hU_lt' p hlt
    set slot := sortSlot keyU m p
    have hslot_eq : s.mem (edPosAddr eb n m + keyU p) = slot := hpos (keyU p) hup_lt
    have hslot_lt : slot < m := sortSlot_lt hU_lt' hlt
    obtain ⟨s', hstep, hw₂_B, hw₂_L, hw₂_H, hw₂_I, hw₂_mem⟩ :=
      edPass3ScatterStep_spec hfitS hB.2.2.2.1 hB.2.2.2.2.1 hB.1 hB.2.1 hB.2.2.1
        hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1
        hB.2.2.2.2.2.2.2.2.2 hLreg hHreg hp_reg.symm hlt hup_lt hslot_lt hmem_u hmem_r hmem_v
        hslot_eq
    refine ⟨s', hstep, ⟨hw₂_B, Nat.succ_le_of_lt hlt, hw₂_L, hw₂_H, ?_, ?_, ?_, ?_⟩, hw₂_I⟩
    · intro u hu
      rw [hw₂_mem, Function.update_of_ne (edOut_ne_edHead hu),
        Function.update_of_ne (edOut_ne_edL hu), Function.update_of_ne (edOut_ne_edPos hu)]
      exact hout u hu
    · intro u hu
      rw [hw₂_mem, Function.update_of_ne (edPos_ne_edHead hslot_lt),
        Function.update_of_ne (edPos_ne_edL hslot_lt), countLt_succ]
      by_cases hueq : u = keyU p
      · subst hueq
        simp only [Function.update_self, ↓reduceIte, slot, sortSlot_eq_add]; omega
      · rw [Function.update_of_ne (fun h ↦ hueq (Nat.add_left_cancel h)), hpos u hu]
        simp only [show keyU p ≠ u from Ne.symm hueq, ↓reduceIte, Nat.add_zero]
    · intro p' hp'
      by_cases hpeq : p' = p
      · subst hpeq
        rw [hw₂_mem]
        exact ⟨by rw [Function.update_of_ne (edL_ne_edHead hslot_lt), Function.update_self],
          Function.update_self _ _ _⟩
      · have hp'_lt_p : p' < p := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hp') hpeq
        have hne_slot : sortSlot keyU m p' ≠ slot :=
          fun h ↦ hpeq (sortSlot_inj (lt_trans hp'_lt_p hlt) hlt h)
        have hp'_lt : sortSlot keyU m p' < m := sortSlot_lt hU_lt' (lt_trans hp'_lt_p hlt)
        rw [hw₂_mem]
        exact ⟨by rw [Function.update_of_ne (edL_ne_edHead hp'_lt),
            Function.update_of_ne (fun h ↦ hne_slot (Nat.add_left_cancel h)),
            Function.update_of_ne (edL_ne_edPos hp'_lt)]
                  exact (hscat p' hp'_lt_p).1,
          by
            rw [Function.update_of_ne (fun h ↦ hne_slot (Nat.add_left_cancel h)),
              Function.update_of_ne (edHead_ne_edL hslot_lt),
              Function.update_of_ne (edHead_ne_edPos hp'_lt)]
            exact (hscat p' hp'_lt_p).2⟩
    · intro a ha
      rw [hw₂_mem,
        Function.update_of_ne (fun h ↦ ha (by rw [h]; exact edHead_mem_mod hslot_lt)),
        Function.update_of_ne (fun h ↦ ha (by rw [h]; exact edL_mem_mod hslot_lt)),
        Function.update_of_ne (fun h ↦ ha (by rw [h]; exact edPos_mem_mod hup_lt))]
      exact hmod a ha)
    (by rw [ht₀_I]; exact Nat.zero_le _) hS0
  have hchain := ht₀.seq hy
  rw [ht₀_I, Nat.sub_zero] at hchain
  exact ⟨y, hchain.mono (by omega), hSy.2.2.2.2.1, hSy.2.2.2.2.2.2.1, hSy.2.2.2.2.2.2.2⟩

/-- Pass 3 spec: stable counting sort of `(tmpU, tmpV, tmpR)` by tail `tmpU[p] ∈ [0, n)` into
`outOff[0..n]`, `L[0..m-1]`, `Head[0..m-1]`. -/
private theorem edPass3Code_spec {n m w eb : ℕ}
    (hfit : Fits w (eb + edSpace n m))
    {x : Data 20} (hU_lt : ∀ p < m, x.mem (edTmpUAddr eb n m + p) < n)
    (hN : x.regs sN = n) (hM : x.regs sM = m) (hEb : x.regs sEb = eb)
    (h1 : x.regs sOne = 1) (h0 : x.regs sZero = 0)
    (hCnt : x.regs sCnt = edCntAddr eb n m) (hPos : x.regs sPos = edPosAddr eb n m)
    (hTU : x.regs sTmpU = edTmpUAddr eb n m) (hTV : x.regs sTmpV = edTmpVAddr eb n m)
    (hTR : x.regs sTmpR = edTmpRAddr eb n m) :
    let keyU : ℕ → ℕ := fun p ↦ x.mem (edTmpUAddr eb n m + p)
    ∃ y, ExecWithin w edPass3Code x y (15 * n + 26 * m + 22) ∧
      (∀ u ≤ n, y.mem (edOutOffAddr eb + u) = bucketStart keyU m u) ∧
      (∀ p < m,
        let e := sortSlot keyU m p
        y.mem (edLAddr eb n + e) = x.mem (edTmpRAddr eb n m + p) ∧
        y.mem (edHeadAddr eb n m + e) = x.mem (edTmpVAddr eb n m + p)) ∧
      Modifies ((Block.mk (edOutOffAddr eb) (n + 1 + 2 * m)).footprint ∪
        (Block.mk (edCntAddr eb n m) (2 * n)).footprint) x.mem y.mem := by
  intro keyU
  have hfitS : Fits w (eb + 3 * n + 35 * m + 32) := by
    have : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by lia
    rwa [← this]
  let modSet : Finset ℕ :=
    (Block.mk (edOutOffAddr eb) (n + 1 + 2 * m)).footprint ∪
    (Block.mk (edCntAddr eb n m) (2 * n)).footprint
  have htmp_not_mod : ∀ a,
      (Block.mk (edTmpUAddr eb n m) (4 * m)).Owns a → a ∉ modSet := by
    intro a ha hm
    simp only [modSet, Finset.mem_union, Block.mem_footprint, Block.Owns] at hm
    simp only [Block.Owns] at ha
    lia
  let BaseRegs (s : Data 20) : Prop :=
    s.regs sN = n ∧ s.regs sM = m ∧ s.regs sEb = eb ∧ s.regs sOne = 1 ∧ s.regs sZero = 0 ∧
    s.regs sCnt = edCntAddr eb n m ∧ s.regs sPos = edPosAddr eb n m ∧
    s.regs sTmpU = edTmpUAddr eb n m ∧ s.regs sTmpV = edTmpVAddr eb n m ∧
    s.regs sTmpR = edTmpRAddr eb n m
  -- Sub-loop 1: zero `cnt[0..n-1]`
  have hz0 : ExecWithin (B := .standard) w (ram[ sI ← #0 ]) x (x.set sI 0) 1 :=
    ExecWithin.const (hfitS.of_le (by lia))
  let zBody : Code .standard 20 := ram[ sAddr ← sCnt + sI; *sAddr ← sZero; sI ← sI + sOne ]
  let ZInv (k : ℕ) (s : Data 20) : Prop :=
    BaseRegs s ∧ k ≤ n ∧ (∀ u < k, s.mem (edCntAddr eb n m + u) = 0) ∧ Modifies modSet x.mem s.mem
  obtain ⟨s₁, hs₁, hZs₁, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sN)
    (N := n) (T := 3) (body := zBody) (x := x.set sI 0) ZInv (fun s hs ↦ hs.1.1) (by
    intro s hs hlt
    obtain ⟨hB, _, hzero, hmod⟩ := hs
    set u := s.regs sI with hu_reg
    refine WP.exists_execWithin (by
      dsimp only [zBody]
      wram_exec [hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, ← hu_reg]
      · refine ⟨⟨⟨by wram_simp [hB.1], by
            wram_simp [hB.2.1], by wram_simp [hB.2.2.1],
            by wram_simp [hB.2.2.2.1], by wram_simp [hB.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2]⟩,
            by omega, ?_, ?_⟩, by wram_simp [← hu_reg]⟩
        · intro u' hu'
          by_cases heq : u' = u
          · subst heq; wram_simp
          · wram_simp [show edCntAddr eb n m + u' ≠ edCntAddr eb n m + u by lia]
            exact hzero u' (by lia)
        · intro a ha
          have hne : a ≠ edCntAddr eb n m + u := fun h ↦ ha (Finset.mem_union.2 (Or.inr (by
            simp only [Block.mem_footprint, Block.Owns, h]; lia)))
          wram_simp [hne]; exact hmod a ha
      · exact hfitS.of_le (by lia)))
    (by wram_simp; exact Nat.zero_le _)
    ⟨⟨by wram_simp [hN], by
      wram_simp [hM], by wram_simp [hEb], by wram_simp [h1],
      by wram_simp [h0], by wram_simp [hCnt], by wram_simp [hPos], by wram_simp [hTU],
      by wram_simp [hTV], by wram_simp [hTR]⟩, by wram_simp; exact Nat.zero_le _,
     fun _ h ↦ by wram_simp at h, fun _ _ ↦ rfl⟩
  -- Sub-loop 2: count tails `tmpU[p]`
  have hc0 : ExecWithin (B := .standard) w (ram[ sI ← #0 ]) s₁ (s₁.set sI 0) 1 :=
    ExecWithin.const (hfitS.of_le (by lia))
  let cBody : Code .standard 20 :=
    ram[ sAddr ← sTmpU + sI; sVal ← *sAddr; sAddr2 ← sCnt + sVal; sVal2 ← *sAddr2;
         sVal2 ← sVal2 + sOne; *sAddr2 ← sVal2; sI ← sI + sOne ]
  let CInv (k : ℕ) (s : Data 20) : Prop :=
    BaseRegs s ∧ k ≤ m ∧ (∀ u < n, s.mem (edCntAddr eb n m + u) = countLt keyU k u) ∧
    Modifies modSet x.mem s.mem
  obtain ⟨s₂, hs₂, hCs₂, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sM)
    (N := m) (T := 7) (body := cBody) (x := s₁.set sI 0) CInv (fun s hs ↦ hs.1.2.1) (by
    intro s hs hlt
    obtain ⟨hB, _, hcnt, hmod⟩ := hs
    set p := s.regs sI with hp_reg
    have hmem_u : s.mem (edTmpUAddr eb n m + p) = keyU p :=
      hmod _ (htmp_not_mod _ (by simp only [Block.Owns]; lia))
    have hup_lt : keyU p < n := hU_lt p hlt
    have hcnt_le : countLt keyU p (keyU p) ≤ p := countLt_le keyU p (keyU p)
    refine WP.exists_execWithin (by
      dsimp only [cBody]
      wram_exec [hB.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, ← hp_reg]
      · refine ⟨⟨⟨by wram_simp [hB.1], by
            wram_simp [hB.2.1], by wram_simp [hB.2.2.1],
            by wram_simp [hB.2.2.2.1], by wram_simp [hB.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2]⟩,
            by omega, ?_, ?_⟩, by wram_simp [← hp_reg]⟩
        · intro u hu
          rw [countLt_succ]
          by_cases hueq : u = keyU p
          · subst hueq; wram_simp [hmem_u, hcnt _ hup_lt]
          · have hne : edCntAddr eb n m + u ≠ edCntAddr eb n m + keyU p := by
              lia
            have hne' : keyU p ≠ u := Ne.symm hueq
            wram_simp [hmem_u, hne, hne']; exact hcnt u hu
        · intro a ha
          have hne : a ≠ edCntAddr eb n m + keyU p := fun h ↦ ha (Finset.mem_union.2 (Or.inr (by
            simp only [Block.mem_footprint, Block.Owns, h]; lia)))
          wram_simp [hmem_u, hne]; exact hmod a ha
      all_goals exact hfitS.of_le (by
        (try rw [hmem_u]); (try rw [hcnt _ hup_lt]);
        lia)))
    (by wram_simp; exact Nat.zero_le _)
    ⟨⟨by wram_simp [hZs₁.1.1], by
      wram_simp [hZs₁.1.2.1], by wram_simp [hZs₁.1.2.2.1],
      by wram_simp [hZs₁.1.2.2.2.1], by wram_simp [hZs₁.1.2.2.2.2.1],
      by wram_simp [hZs₁.1.2.2.2.2.2.1], by wram_simp [hZs₁.1.2.2.2.2.2.2.1],
      by wram_simp [hZs₁.1.2.2.2.2.2.2.2.1], by wram_simp [hZs₁.1.2.2.2.2.2.2.2.2.1],
      by wram_simp [hZs₁.1.2.2.2.2.2.2.2.2.2]⟩,
     by wram_simp; exact Nat.zero_le _,
     fun u hu ↦ by wram_simp [countLt_zero]; exact hZs₁.2.2.1 u hu, hZs₁.2.2.2⟩
  -- Sub-loop 3: prefix sums into `outOff[0..n-1]` and `pos[0..n-1]`
  let pInit : Code .standard 20 := ram[ sI ← #0; sTmp ← #0; sAddr ← sEb + sOne ]
  obtain ⟨p₀, hp₀, hp₀_mem, hp₀_B, hp₀_I, hp₀_T, hp₀_A⟩ :
      ∃ z, ExecWithin w pInit s₂ z 3 ∧ z.mem = s₂.mem ∧
        BaseRegs z ∧ z.regs sI = 0 ∧ z.regs sTmp = 0 ∧ z.regs sAddr = edOutOffAddr eb := by
      refine WP.exists_execWithin (by
      dsimp only [pInit]
      wram_exec [hCs₂.1.2.2.1, hCs₂.1.2.2.2.1]
      exact ⟨rfl, ⟨by wram_simp [hCs₂.1.1], by
        wram_simp [hCs₂.1.2.1], by wram_simp [hCs₂.1.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.1], by wram_simp [hCs₂.1.2.2.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.2.2.1], by wram_simp [hCs₂.1.2.2.2.2.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.2.2.2.2.1], by wram_simp [hCs₂.1.2.2.2.2.2.2.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.2.2.2.2.2.2]⟩, by wram_simp, by wram_simp,
        by wram_simp [edOutOffAddr]⟩)
  let pBody : Code .standard 20 :=
    ram[ sAddr2 ← sAddr + sI; *sAddr2 ← sTmp; sAddr2 ← sPos + sI; *sAddr2 ← sTmp;
         sAddr2 ← sCnt + sI; sVal ← *sAddr2; sTmp ← sTmp + sVal; sI ← sI + sOne ]
  let PInv (u : ℕ) (s : Data 20) : Prop :=
    BaseRegs s ∧ u ≤ n ∧ s.regs sAddr = edOutOffAddr eb ∧ s.regs sTmp = bucketStart keyU m u ∧
    (∀ u' < n, s.mem (edCntAddr eb n m + u') = countLt keyU m u') ∧
    (∀ u' < u, s.mem (edOutOffAddr eb + u') = bucketStart keyU m u' ∧
      s.mem (edPosAddr eb n m + u') = bucketStart keyU m u') ∧
    Modifies modSet x.mem s.mem
  obtain ⟨s₃, hs₃, hPs₃, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sN)
    (N := n) (T := 8) (body := pBody) (x := p₀) PInv (fun s hs ↦ hs.1.1) (by
    intro s hs hlt
    obtain ⟨hB, _, hA, htmp, hcnt, houtpos, hmod⟩ := hs
    set u := s.regs sI with hu_reg
    have hnext_le : bucketStart keyU m (u + 1) ≤ m :=
      le_trans (bucketStart_mono (by omega)) (le_of_eq (bucketStart_end hU_lt))
    refine WP.exists_execWithin (by
      dsimp only [pBody]
      wram_exec [hB.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hA, htmp, ← hu_reg]
      · refine ⟨⟨⟨by wram_simp [hB.1], by
            wram_simp [hB.2.1], by wram_simp [hB.2.2.1],
            by wram_simp [hB.2.2.2.1], by wram_simp [hB.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2]⟩,
            by lia, by wram_simp [hA], ?_, ?_, ?_, ?_⟩, by wram_simp [← hu_reg]⟩
        · have hne1 : edCntAddr eb n m + u ≠ edPosAddr eb n m + u := by
            lia
          have hne2 : edCntAddr eb n m + u ≠ edOutOffAddr eb + u := by lia
          wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne1,
            Function.update_of_ne hne2, hcnt u hlt, bucketStart_succ]
        · intro u' hu'
          have hne1 : edCntAddr eb n m + u' ≠ edPosAddr eb n m + u := by lia
          have hne2 : edCntAddr eb n m + u' ≠ edOutOffAddr eb + u := by lia
          wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne1,
            Function.update_of_ne hne2]
          exact hcnt u' hu'
        · intro u' hu'
          by_cases heq : u' = u
          · subst heq
            have hne1 : edOutOffAddr eb + u ≠ edPosAddr eb n m + u := by lia
            wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne1,
              Function.update_self]
          · have hne1 : edOutOffAddr eb + u' ≠ edPosAddr eb n m + u := by
              lia
            have hne2 : edOutOffAddr eb + u' ≠ edOutOffAddr eb + u := by lia
            have hne3 : edPosAddr eb n m + u' ≠ edPosAddr eb n m + u := by lia
            have hne4 : edPosAddr eb n m + u' ≠ edOutOffAddr eb + u := by lia
            wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne1,
              Function.update_of_ne hne2, Function.update_of_ne hne3, Function.update_of_ne hne4]
            exact houtpos u' (by lia)
        · intro a ha
          have h1 : a ≠ edPosAddr eb n m + u := fun h ↦ ha (Finset.mem_union.2 (Or.inr (by
            simp only [Block.mem_footprint, Block.Owns, h]; lia)))
          have h2 : a ≠ edOutOffAddr eb + u := fun h ↦ ha (Finset.mem_union.2 (Or.inl (by
            simp only [Block.mem_footprint, Block.Owns, h]; lia)))
          wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne h1,
            Function.update_of_ne h2]; exact hmod a ha
      all_goals exact hfitS.of_le (by
        (try simp only [Data.write_mem, Data.set_mem])
        (try rw [Function.update_of_ne (by lia)])
        (try rw [Function.update_of_ne (by lia)])
        (try rw [hcnt u hlt]); (try rw [← bucketStart_succ])
        lia)))
    (by rw [hp₀_I]; exact Nat.zero_le _)
    ⟨hp₀_B, by
     rw [hp₀_I]; exact Nat.zero_le _, hp₀_A, by rw [hp₀_I, hp₀_T, bucketStart_zero],
     fun u hu ↦ by
     rw [hp₀_mem]; exact hCs₂.2.2.1 u hu,
     fun _ h ↦ by rw [hp₀_I] at h; omega, by rw [hp₀_mem]; exact hCs₂.2.2.2⟩
  -- Sub-loop 4: store `outOff[n]` and scatter `(tmpR[p], tmpV[p])` into `(L, Head)`
  obtain ⟨y, hy, hout, hscat, hmod⟩ := edPass3Scatter_spec hfit hU_lt hPs₃.1.1 hPs₃.1.2.1
    hPs₃.1.2.2.1 hPs₃.1.2.2.2.1 hPs₃.1.2.2.2.2.1 hPs₃.1.2.2.2.2.2.1 hPs₃.1.2.2.2.2.2.2.1
    hPs₃.1.2.2.2.2.2.2.2.1 hPs₃.1.2.2.2.2.2.2.2.2.1 hPs₃.1.2.2.2.2.2.2.2.2.2 hPs₃.2.2.1
    hPs₃.2.2.2.1 hPs₃.2.2.2.2.2.1 hPs₃.2.2.2.2.2.2
  have hchain := hz0.seq (hs₁.seq (hc0.seq (hs₂.seq (hp₀.seq (hs₃.seq hy)))))
  rw [show (x.set sI 0).regs sI = 0 by wram_simp, show (s₁.set sI 0).regs sI = 0 by wram_simp,
    hp₀_I, Nat.sub_zero, Nat.sub_zero] at hchain
  exact ⟨y, hchain.mono (by omega), hout, hscat, hmod⟩

/-- **Complete `O(n + m)` rank-space relabelling and sorted CSR construction**: given a Wheeler
NFA `A` encoded by an unsorted edge list `EdgeListEncodes A code m eBase x.mem`, `edBuildCSRCode`
constructs `CSREncodes A code m eb y.mem` in at most `28 * n + 73 * m + 75` Word-RAM instructions,
modifying only `[eb, eb + edSpace n m)`. -/
theorem edBuildCSRCode_spec {n m w eBase eb : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {x : Data 20}
    (hW : A.IsWheeler) (hEnc : EdgeListEncodes A code m eBase x.mem)
    (hfit : Fits w (eb + edSpace n m)) (hfitE : Fits w (eBase + 3 * m))
    (hE_disj : ∀ j < 3 * m, ¬ (Block.mk eb (edSpace n m)).Owns (eBase + j))
    (hN : x.regs sN = n) (hM : x.regs sM = m) (hE : x.regs sEBase = eBase) (hEb : x.regs sEb = eb) :
    ∃ y, ExecWithin w edBuildCSRCode x y (28 * n + 73 * m + 75) ∧
      CSREncodes A code m eb y.mem ∧
      Modifies (Block.mk eb (edSpace n m)).footprint x.mem y.mem := by
  have hfitS : Fits w (eb + 3 * n + 35 * m + 32) := by
    have : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by lia
    rwa [← this]
  obtain ⟨s₀, hs₀, hs₀_mem, s₀N, s₀M, s₀E, s₀Eb, s₀1, s₀0, s₀Cnt, s₀Pos, s₀TU, s₀TV, s₀TA, s₀TR⟩ :=
    edInitPtrsCode_spec hfit hN hM hE hEb
  by_cases hm0 : m = 0
  · subst hm0
    have hc : (Cond.eq sM sZero).Holds s₀ := by change s₀.regs sM = s₀.regs sZero; rw [s₀M, s₀0]
    let zInit : Code .standard 20 :=
      ram[ *sEb ← sZero; sAddr ← sEb + sOne; sI ← #0; sTmp ← sN + sOne ]
    obtain ⟨s₁, hs₁, hs₁_r, hs₁_mem⟩ :
        ∃ z, ExecWithin w zInit s₀ z 4 ∧
          (z.regs sAddr = edOutOffAddr eb ∧ z.regs sZero = 0 ∧ z.regs sOne = 1 ∧
           z.regs sI = 0 ∧ z.regs sTmp = n + 1) ∧
          z.mem = Function.update x.mem (edSigmaAddr eb) 0 := by
        refine WP.exists_execWithin (by
        dsimp only [zInit]
        wram_exec [s₀N, s₀Eb, s₀1, s₀0]
        exact ⟨⟨by wram_simp [edOutOffAddr], by
          wram_simp [s₀0], by wram_simp [s₀1],
          by wram_simp, by wram_simp⟩,
          by wram_simp [hs₀_mem, edSigmaAddr]⟩)
    let zBody : Code .standard 20 := ram[ sAddr2 ← sAddr + sI; *sAddr2 ← sZero; sI ← sI + sOne ]
    let ZInv (k : ℕ) (s : Data 20) : Prop :=
      s.regs sAddr = edOutOffAddr eb ∧ s.regs sZero = 0 ∧ s.regs sOne = 1 ∧
      s.regs sTmp = n + 1 ∧ k ≤ n + 1 ∧ s.mem (edSigmaAddr eb) = 0 ∧
      (∀ u < k, s.mem (edOutOffAddr eb + u) = 0) ∧
      Modifies (Block.mk eb (edSpace n 0)).footprint x.mem s.mem
    obtain ⟨y, hy, hZy, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sTmp)
      (N := n + 1) (T := 3) (body := zBody) (x := s₁) ZInv (fun s hs ↦ hs.2.2.2.1) (by
      intro s hs hlt
      obtain ⟨hA, h0, h1, hT, _, hsig, hzero, hmod⟩ := hs
      set u := s.regs sI with hu_reg
      have hne_so : edSigmaAddr eb ≠ edOutOffAddr eb + u := by lia
      refine WP.exists_execWithin (by
        dsimp only [zBody]
        wram_exec [hA, h0, h1, ← hu_reg]
        · refine ⟨⟨by wram_simp [hA], by
            wram_simp [h0], by wram_simp [h1], by wram_simp [hT],
            by lia,
            by wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne_so, hsig],
            ?_, ?_⟩, by wram_simp [← hu_reg]⟩
          · intro u' hu'
            by_cases heq : u' = u
            · subst heq; wram_simp [Data.write_mem, Data.set_mem, Function.update_self]
            · have hne_uu : edOutOffAddr eb + u' ≠ edOutOffAddr eb + u := by
                lia
              wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne_uu]
              exact hzero u' (by lia)
          · intro a ha
            have hne : a ≠ edOutOffAddr eb + u := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h]; lia)
            wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne]
            exact hmod a ha
        · exact hfitS.of_le (by lia)))
      (by rw [hs₁_r.2.2.2.1]; exact Nat.zero_le _)
      ⟨hs₁_r.1, hs₁_r.2.1, hs₁_r.2.2.1, hs₁_r.2.2.2.2, by
       rw [hs₁_r.2.2.2.1]; exact Nat.zero_le _,
       by rw [hs₁_mem, Function.update_self], fun _ h ↦ by
       rw [hs₁_r.2.2.2.1] at h; omega,
       fun a ha ↦ by
         have hne : a ≠ edSigmaAddr eb := fun h ↦ ha (by
           simp only [Block.mem_footprint, Block.Owns, h]; lia)
         rw [hs₁_mem, Function.update_of_ne hne]⟩
    have hhy := hs₁.seq hy
    rw [hs₁_r.2.2.2.1, Nat.sub_zero] at hhy
    refine ⟨y, (hs₀.seq (ExecWithin.branch_pos hc hhy)).mono (by lia),
      ⟨by rw [hZy.2.2.2.2.2.1], fun h ↦ by
       omega, fun _ ↦ hZy.2.2.2.2.2.1,
       by simpa using hZy.2.2.2.2.2.2.1 0 (by omega),
       hZy.2.2.2.2.2.2.1 n (by omega),
       fun u hu ↦ by
       rw [hZy.2.2.2.2.2.2.1 u (by omega), hZy.2.2.2.2.2.2.1 (u + 1) (by omega)],
       fun _ _ _ h ↦ by
       rw [hZy.2.2.2.2.2.1] at h; omega,
       fun _ h ↦ by
       rw [hZy.2.2.2.2.2.1] at h; omega,
       fun _ h ↦ by
       omega, fun _ h ↦ by omega,
       fun u e h1 h2 ↦ by
       rw [hZy.2.2.2.2.2.2.1 (u.val + 1) (by omega)] at h2; omega,
       fun u v a hedge ↦ by
       obtain ⟨k, hk, _⟩ := hEnc.2.2 u v a hedge; omega,
       fun u hu e₁ e₂ h1 h2 h3 ↦ by
         rw [hZy.2.2.2.2.2.2.1 (u + 1) (by omega)] at h3; omega⟩, hZy.2.2.2.2.2.2.2⟩
  · -- `1 ≤ m`: run Passes 1, 2, 3
    have hm1 : 1 ≤ m := by omega
    have hc : ¬ (Cond.eq sM sZero).Holds s₀ := by
      change ¬ s₀.regs sM = s₀.regs sZero; rw [s₀M, s₀0]; exact hm0
    have hE_sub : ∀ j < 3 * m, ¬ (Block.mk (edCntAddr eb n m) (2 * n + 3 * m)).Owns (eBase + j) :=
      fun j hj ho ↦ hE_disj j hj (by
        simp only [Block.Owns] at ho
        simp only [Block.Owns]; lia)
    have hV_lt : ∀ k < m, s₀.mem (eBase + 3 * k + 1) < n := fun k hk ↦ by
      rw [hs₀_mem]; obtain ⟨_, v, _, _, hv, _, _⟩ := hEnc.1 k hk; rw [hv]; exact v.isLt
    -- Pass 1
    obtain ⟨s₁, hs₁, s₁N, s₁M, s₁E, s₁Eb, s₁1, s₁0, s₁Cnt, s₁Pos, s₁TU, s₁TV, s₁TA, s₁TR,
        hp1, hmod₁⟩ := edPass1Code_spec hfit hfitE hE_sub hV_lt
      s₀N s₀M s₀E s₀Eb s₀1 s₀0 s₀Cnt s₀Pos s₀TU s₀TV s₀TA s₀TR
    set keyV : ℕ → ℕ := fun k ↦ x.mem (eBase + 3 * k + 1)
    have hkeyV_eq : (fun k ↦ s₀.mem (eBase + 3 * k + 1)) = keyV := by funext k; rw [hs₀_mem]
    rw [hkeyV_eq] at hp1
    have hkeyV_lt : ∀ k < m, keyV k < n := fun k hk ↦ by
      dsimp only [keyV]; rw [← hs₀_mem]; exact hV_lt k hk
    -- Strict W1 guarantees `tmpA` is non-decreasing after head-sort!
    have hp1_edge : ∀ p < m, ∃ (u v : Fin n) (a : α),
        s₁.mem (edTmpUAddr eb n m + p) = u.val ∧ s₁.mem (edTmpVAddr eb n m + p) = v.val ∧
        s₁.mem (edTmpAAddr eb n m + p) = code a ∧ (u, v, a) ∈ A.edges := by
      intro p hp
      obtain ⟨k, hk, hslot⟩ := sortSlot_surj hkeyV_lt (p := p) hp
      have htri := hp1 k hk
      rw [hslot, hs₀_mem] at htri
      obtain ⟨u, v, a, hu, hv, ha, hedge⟩ := hEnc.1 k hk
      exact ⟨u, v, a, htri.1.trans hu, htri.2.1.trans hv, htri.2.2.trans ha, hedge⟩
    have hp1_V_mono : ∀ p₁ p₂, p₁ ≤ p₂ → p₂ < m →
        s₁.mem (edTmpVAddr eb n m + p₁) ≤ s₁.mem (edTmpVAddr eb n m + p₂) := by
      intro p₁ p₂ h12 hp2
      obtain ⟨k₁, hk₁, hs1⟩ := sortSlot_surj hkeyV_lt (p := p₁) (by lia)
      obtain ⟨k₂, hk₂, hs2⟩ := sortSlot_surj hkeyV_lt (p := p₂) hp2
      have hst := sortSlot_stable hk₁ hk₂ (by rw [hs1, hs2]; exact h12)
      have hv1 := (hp1 k₁ hk₁).2.1; rw [hs1, hs₀_mem] at hv1
      have hv2 := (hp1 k₂ hk₂).2.1; rw [hs2, hs₀_mem] at hv2
      rw [hv1, hv2]
      dsimp only [keyV] at hst
      rcases hst with hlt | ⟨heq, _⟩ <;> omega
    have hA_mono : ∀ p₁ p₂, p₁ ≤ p₂ → p₂ < m →
        s₁.mem (edTmpAAddr eb n m + p₁) ≤ s₁.mem (edTmpAAddr eb n m + p₂) := by
      intro p₁ p₂ h12 hp2
      obtain ⟨u₁, v₁, a₁, _, hv₁, ha₁, he₁⟩ := hp1_edge p₁ (by lia)
      obtain ⟨u₂, v₂, a₂, _, hv₂, ha₂, he₂⟩ := hp1_edge p₂ hp2
      have hv_le : v₁ ≤ v₂ := Fin.le_def.2 (by rw [← hv₁, ← hv₂]; exact hp1_V_mono p₁ p₂ h12 hp2)
      have ha_le : a₁ ≤ a₂ := by
        by_contra hgt
        push Not at hgt
        exact absurd (hW.w1 u₂ v₂ a₂ u₁ v₁ a₁ he₂ he₁ hgt) (not_lt.2 hv_le)
      rw [ha₁, ha₂]
      exact code.monotone ha_le
    -- Pass 2
    obtain ⟨s₂, σEff, hs₂, s₂N, s₂M, _, s₂Eb, s₂1, s₂0, s₂Cnt, s₂Pos, s₂TU, s₂TV, _, s₂TR,
        hσ1, hσm, hσMem, hOrigStr, hOrigMem, hRank, hmod₂⟩ :=
      edPass2Code_spec hm1 hfit hA_mono s₁N s₁M s₁E s₁Eb s₁1 s₁0 s₁Cnt s₁Pos s₁TU s₁TV s₁TA s₁TR
    have hs₂_U : ∀ p < m, s₂.mem (edTmpUAddr eb n m + p) = s₁.mem (edTmpUAddr eb n m + p) :=
      fun p hp ↦ hmod₂ _ (by
        intro h
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h; lia)
    have hs₂_V : ∀ p < m, s₂.mem (edTmpVAddr eb n m + p) = s₁.mem (edTmpVAddr eb n m + p) :=
      fun p hp ↦ hmod₂ _ (by
        intro h
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h; lia)
    have hU_lt : ∀ p < m, s₂.mem (edTmpUAddr eb n m + p) < n := fun p hp ↦ by
      rw [hs₂_U p hp]; obtain ⟨u, _, _, hu, _, _, _⟩ := hp1_edge p hp; rw [hu]; exact u.isLt
    -- Pass 3
    obtain ⟨y, hs₃, hOutOff, hp3, hmod₃⟩ :=
      edPass3Code_spec hfit hU_lt s₂N s₂M s₂Eb s₂1 s₂0 s₂Cnt s₂Pos s₂TU s₂TV s₂TR
    set keyU : ℕ → ℕ := fun p ↦ s₂.mem (edTmpUAddr eb n m + p)
    have hy_sigma : y.mem (edSigmaAddr eb) = σEff := by
        rw [hmod₃ _ (by
        intro h
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h; lia), hσMem]
    have hy_orig : ∀ r < σEff, y.mem (edOrigAddr eb n m + r) = s₂.mem (edOrigAddr eb n m + r) :=
      fun r hr ↦ hmod₃ _ (by
        intro h
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h; lia)
    refine ⟨y, (hs₀.seq (ExecWithin.branch_neg hc (hs₁.seq (hs₂.seq hs₃)))).mono (by lia),
      ⟨by rw [hy_sigma]; exact hσm,
       fun _ ↦ by
       rw [hy_sigma]; exact hσ1,
       fun h ↦ by
       omega,
       by simpa [bucketStart_zero] using hOutOff 0 (Nat.zero_le n),
       by rw [hOutOff n le_rfl, bucketStart_end hU_lt],
       fun u hu ↦ by
       rw [hOutOff u (by omega), hOutOff (u + 1) (by omega), bucketStart_succ]; omega,
       fun r₁ r₂ h1 h2 ↦ by
         rw [hy_sigma] at h2
         rw [hy_orig r₁ (by omega), hy_orig r₂ h2]; exact hOrigStr r₁ r₂ h1 h2,
       fun r hr ↦ by
         rw [hy_sigma] at hr
         rw [hy_orig r hr]
         obtain ⟨p, hp, hpeq⟩ := hOrigMem r hr
         obtain ⟨_, _, a, _, _, ha, _⟩ := hp1_edge p hp
         exact ⟨a, ha.symm.trans hpeq.symm⟩,
       fun e he ↦ by
         rw [hy_sigma]
         obtain ⟨p, hp, hslot⟩ := sortSlot_surj hU_lt he
         rw [← hslot, (hp3 p hp).1]; exact (hRank p hp).1,
       fun e he ↦ by
         obtain ⟨p, hp, hslot⟩ := sortSlot_surj hU_lt he
         rw [← hslot, (hp3 p hp).2, hs₂_V p hp]
         obtain ⟨_, v, _, _, hv, _, _⟩ := hp1_edge p hp; rw [hv]; exact v.isLt,
       ?_, ?_, ?_⟩, ?_⟩
    · -- `edge_of_slot`
      intro u e he1 he2
      have he_lt : e < m := by
        have h1 := hOutOff (u.val + 1) (by omega)
        have h2 := bucketStart_mono (key := keyU) (m := m) (v₁ := u.val + 1) (v₂ := n) (by omega)
        rw [bucketStart_end hU_lt] at h2; omega
      obtain ⟨p, hp, hslot⟩ := sortSlot_surj hU_lt he_lt
      have hku : keyU p = u.val := by
        rw [← sortSlot_mem_bucket_iff hU_lt hp u.isLt, hslot,
          ← hOutOff u.val (by omega), ← hOutOff (u.val + 1) (by omega)]
        exact ⟨he1, he2⟩
      obtain ⟨u', v, a, hu', hv', ha', hedge⟩ := hp1_edge p hp
      have hu_eq : u' = u := Fin.ext (by rw [← hu', ← hs₂_U p hp]; exact hku)
      subst hu_eq
      refine ⟨v, a, ?_, ?_, hedge⟩
      · rw [← hslot, (hp3 p hp).2, hs₂_V p hp, hv']
      · rw [← hslot, (hp3 p hp).1, hy_orig _ (hRank p hp).1, (hRank p hp).2, ha']
    · -- `slot_of_edge`
      intro u v a hedge
      obtain ⟨k, hk, hku, hkv, hka⟩ := hEnc.2.2 u v a hedge
      set p := sortSlot keyV m k
      have hp : p < m := sortSlot_lt hkeyV_lt hk
      have htri := hp1 k hk
      rw [hs₀_mem] at htri
      have hku_p : keyU p = u.val := by dsimp only [keyU]; rw [hs₂_U p hp, htri.1, hku]
      set e := sortSlot keyU m p
      have he_mem := (sortSlot_mem_bucket_iff hU_lt hp u.isLt).2 hku_p
      refine ⟨e, by
        rw [hOutOff u.val (by omega)]; exact he_mem.1,
        by rw [hOutOff (u.val + 1) (by omega)]; exact he_mem.2, ?_, ?_⟩
      · rw [(hp3 p hp).1, hy_orig _ (hRank p hp).1, (hRank p hp).2, htri.2.2, hka]
      · rw [(hp3 p hp).2, hs₂_V p hp, htri.2.1, hkv]
    · -- `sorted_within`
      intro u hu e₁ e₂ he1 he12 he2
      have he2_lt : e₂ < m := by
        have h1 := hOutOff (u + 1) (by omega)
        have h2 := bucketStart_mono (key := keyU) (m := m) (v₁ := u + 1) (v₂ := n) (by omega)
        rw [bucketStart_end hU_lt] at h2; omega
      obtain ⟨p₁, hp₁, hs1⟩ := sortSlot_surj hU_lt (p := e₁) (by omega)
      obtain ⟨p₂, hp₂, hs2⟩ := sortSlot_surj hU_lt (p := e₂) he2_lt
      have hku1 : keyU p₁ = u :=
        (sortSlot_mem_bucket_iff hU_lt hp₁ hu).1 (by
          rw [hs1, ← hOutOff u (by omega), ← hOutOff (u + 1) (by omega)]; exact ⟨he1, by omega⟩)
      have hku2 : keyU p₂ = u :=
        (sortSlot_mem_bucket_iff hU_lt hp₂ hu).1 (by
          rw [hs2, ← hOutOff u (by omega), ← hOutOff (u + 1) (by omega)]; exact ⟨by omega, he2⟩)
      have hp12 : p₁ ≤ p₂ := by
        dsimp only [keyU] at hku1 hku2
        rcases sortSlot_stable hp₁ hp₂ (by rw [hs1, hs2]; exact he12) with hlt | ⟨_, hle⟩
        · omega
        · exact hle
      rw [← hs1, ← hs2, (hp3 p₁ hp₁).1, (hp3 p₂ hp₂).1, (hp3 p₁ hp₁).2, (hp3 p₂ hp₂).2,
        hs₂_V p₁ hp₁, hs₂_V p₂ hp₂]
      have hA12 := hA_mono p₁ p₂ hp12 hp₂
      have hV12 := hp1_V_mono p₁ p₂ hp12 hp₂
      have hr1_lt := (hRank p₁ hp₁).1
      have hr2_lt := (hRank p₂ hp₂).1
      by_cases hreq : s₂.mem (edTmpRAddr eb n m + p₁) = s₂.mem (edTmpRAddr eb n m + p₂)
      · exact Or.inr ⟨hreq, hV12⟩
      · refine Or.inl ?_
        by_contra hge
        have hlt21 : s₂.mem (edTmpRAddr eb n m + p₂) < s₂.mem (edTmpRAddr eb n m + p₁) := by lia
        have hstr' := hOrigStr _ _ hlt21 hr1_lt
        rw [(hRank p₁ hp₁).2, (hRank p₂ hp₂).2] at hstr'
        lia
    · -- `Modifies`
      intro a ha
      simp only [Block.mem_footprint, Block.Owns] at ha
      rw [hmod₃ a (by
          intro h
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h; lia),
        hmod₂ a (by
          intro h
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at h; lia),
        hmod₁ a (by simp only [Block.mem_footprint, Block.Owns]; lia), hs₀_mem]

end Papers.arxiv_2607_01007
