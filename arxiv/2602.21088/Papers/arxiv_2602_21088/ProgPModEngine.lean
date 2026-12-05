module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.ProgPModDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of the Catalytic In-Place `P^{(ℓ)}_{i, j}` Engine (`ProgPModEngine`)

Proves `progPMod_correct`: running the non-recursive catalytic state machine `ProgPModState`
against an abstract edge oracle `edge : ℕ → ℕ → Bool` executes `progPModSigned` in place on
`B = baseQBits q ((r + 2) * blockLen n k)` catalytic bits while preserving `ProgPModBounded`
and accessing only catalytic bit indices `< B`.

## Main results

* `Papers.arxiv_2602_21088.progPMod_correct`: exact in-place execution of `progPModSigned`
  on `B = baseQBits q ((r + 2) * blockLen n k)` catalytic bits.
-/

public section

namespace Papers.arxiv_2602_21088

open Finset

private theorem baseQDecode_baseQEncode_fun {q m : ℕ} (hq : 0 < q) (regs : Fin m → Fin q) :
    baseQDecode q m hq (baseQEncode q m regs) = regs :=
  funext (baseQDecode_baseQEncode hq regs)

private abbrev progPModSmax (n ℓ k q r : ℕ) : ℕ :=
  max (max n ℓ) (max k (max q (max (r + 2) (baseQBits q ((r + 2) * blockLen n k)))))

private abbrev progPModP (n s t ℓ k q r : ℕ) (rootAdd : Bool) : ProgParams :=
  ((n, s, t, ℓ, k, q), (r, blockLen n k, baseQBits q ((r + 2) * blockLen n k), rootAdd))

private theorem progPModRun_one_of_not_done (edge : ℕ → ℕ → Bool) {st : ProgPModState}
    (h : progPModDone st = false) (cat : ℤ → Bool) :
    progPModRun edge st cat 1 =
      (progPModStep st (edge (progPModEdgeQuery st).1 (progPModEdgeQuery st).2)
          (cat (progPModCatIdx st : ℤ)),
       Function.update cat (progPModCatIdx st : ℤ)
         (progPModCatWrite st (cat (progPModCatIdx st : ℤ)))) := by
  rw [progPModRun_one, progPModStepCfg_of_not_done edge h]

private theorem progPModRun_one_pure (edge : ℕ → ℕ → Bool) (P : ProgParams)
    (sub vS uS : ℕ) (desc : Bool) (cur : ProgCur) (fr rv : RawStack) (op : BaseQOpState)
    (cat : ℤ → Bool) (hsub : sub ≠ 4) :
    progPModRun edge (P, (((sub, vS, uS), (desc, false)), cur), ((fr, rv), op)) cat 1 =
      (progPModStep (P, (((sub, vS, uS), (desc, false)), cur), ((fr, rv), op))
         (edge (progPModEdgeQuery (P, (((sub, vS, uS), (desc, false)), cur), ((fr, rv), op))).1
               (progPModEdgeQuery (P, (((sub, vS, uS), (desc, false)), cur), ((fr, rv), op))).2)
         (cat 0), cat) := by
  rw [progPModRun_one_of_not_done edge rfl, progPModCatIdx_eq, progPModCatWrite_eq]
  simp [hsub]

private theorem progPMod_mkBnd {n s t ℓ k q r : ℕ} (hs : s < n) (ht : t < n) (hk : 1 ≤ k)
    (rootAdd : Bool) (sub vS uS : ℕ) (desc done : Bool) (cL cI cJ cU cV cR : ℕ) (cA : Bool)
    (fr rv : RawStack) (op : BaseQOpState)
    (hsub : sub ≤ 4) (hvS : vS ≤ blockLen n k) (huS : uS ≤ blockLen n k)
    (hcL : cL ≤ ℓ) (hcI : cI ≤ progPModSmax n ℓ k q r) (hcJ : cJ ≤ progPModSmax n ℓ k q r)
    (hcU : cU ≤ r + 1) (hcV : cV ≤ r + 1) (hcR : cR ≤ r)
    (hlen : fr.length + rv.length ≤ r)
    (hfr : ∀ f ∈ fr, f.1 ≤ 2 ∧ f.2 ≤ k) (hrv : ∀ f ∈ rv, f.1 ≤ 2 ∧ f.2 ≤ k)
    (hop : BaseQOpBounded (baseQFieldCap q ((r + 2) * blockLen n k)) op) :
    ProgPModBounded (progPModSmax n ℓ k q r) (baseQFieldCap q ((r + 2) * blockLen n k)) r k
      (progPModP n s t ℓ k q r rootAdd,
        (((sub, vS, uS), (desc, done)), ((cL, cI, cJ, cU, cV, cR), cA)), ((fr, rv), op)) := by
  have hblk_le : blockLen n k ≤ n := blockLen_le hk
  rw [ProgPModBounded_iff]
  dsimp only [progPModSmax, progPModP]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    hsub, by omega, by omega, by omega, hcI, hcJ, by omega, by omega, by omega,
    hlen, hfr, hrv, hop⟩

/-- Helper: executing `BaseQOpState` inside `ProgPModState` during `sub = 4`. -/
private theorem progPMod_sim_op (edge : ℕ → ℕ → Bool) (P : ProgParams)
    (vSlot uSlot : ℕ) (cur : ProgCur) (frames : RawStack) (op0 : BaseQOpState)
    (cat : ℤ → Bool) {T : ℕ}
    (hpre : ∀ t < T, baseQOpDone (baseQOpRun op0 cat t).1 = false) :
    ∀ t < T,
      progPModRun edge (P, (((4, vSlot, uSlot), (false, false)), cur), ((frames, []), op0)) cat t =
      ((P, (((4, vSlot, uSlot), (false, false)), cur), ((frames, []), (baseQOpRun op0 cat t).1)),
        (baseQOpRun op0 cat t).2) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [progPModRun_succ, ih (by omega)]
    have hpre_t := hpre t (by omega)
    have hpre_s := hpre (t + 1) ht
    have hop_s : baseQOpRun op0 cat (t + 1) =
        (baseQOpStep (baseQOpRun op0 cat t).1
          ((baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)),
         Function.update (baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)
          (baseQOpCatWrite (baseQOpRun op0 cat t).1
            ((baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)))) := by
      rw [baseQOpRun_succ, baseQOpStepCfg_of_not_done hpre_t]
    have hst_s : baseQOpStep (baseQOpRun op0 cat t).1
        ((baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)) =
        (baseQOpRun op0 cat (t + 1)).1 := by simpa using congrArg Prod.fst hop_s.symm
    have hcat_s : Function.update (baseQOpRun op0 cat t).2
        (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)
        (baseQOpCatWrite (baseQOpRun op0 cat t).1
          ((baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ))) =
        (baseQOpRun op0 cat (t + 1)).2 := by simpa using congrArg Prod.snd hop_s.symm
    rw [progPModStepCfg_of_not_done edge rfl]
    dsimp only
    rw [progPModCatIdx_eq, progPModCatWrite_eq, progPModStep_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, decide_true, Bool.and_self,
      show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
      show (4 : ℕ) ≠ 3 by decide, hst_s, hcat_s, hpre_s]

/-- Execute one `(vSlot, uSlot)` pair inside `sub = 3, 4` for a valid `RegUpdate`. -/
private theorem progPMod_base_pair {n s t ℓ k q r : ℕ} (adj : Fin n → Fin n → Bool)
    (edge : ℕ → ℕ → Bool)
    (hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), edge u v = adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hn : 1 ≤ n) (hs : s < n) (ht : t < n) (hk : 1 ≤ k) (hq : 2 ≤ q) (rootAdd : Bool)
    (cur : ProgCur) (frames : RawStack) (op : BaseQOpState)
    (vS uS : ℕ) (hvS : vS < blockLen n k) (huS : uS < blockLen n k)
    (curLen_le : cur.1.1 ≤ ℓ)
    (curI_le : cur.1.2.1 ≤ progPModSmax n ℓ k q r)
    (curJ_le : cur.1.2.2.1 ≤ progPModSmax n ℓ k q r)
    (hU_lt : cur.1.2.2.2.1 < r + 2) (hV_lt : cur.1.2.2.2.2.1 < r + 2)
    (hR_le : cur.1.2.2.2.2.2 ≤ r)
    (hfr_len : frames.length ≤ r) (hfr_ok : ∀ f ∈ frames, f.1 ≤ 2 ∧ f.2 ≤ k)
    (hop_bnd : BaseQOpBounded (baseQFieldCap q ((r + 2) * blockLen n k)) op)
    (catCur : ℤ → Bool)
    (hxCur : catReadNat catCur (baseQBits q ((r + 2) * blockLen n k)) <
      q ^ ((r + 2) * blockLen n k)) :
    let m := (r + 2) * blockLen n k
    let B := baseQBits q m
    let P := progPModP n s t ℓ k q r rootAdd
    let curI := cur.1.2.1
    let curJ := cur.1.2.2.1
    let curU := cur.1.2.2.2.1
    let curV := cur.1.2.2.2.2.1
    let curAdd := cur.2
    let u := uS * k + curI % k
    let v := vS * k + curJ % k
    let regs := baseQDecode q m (by omega) (catReadNat catCur B)
    let stBlocks := blocksOfRegs regs
    let stBlocks' : ModBlockState (r + 2) n k q :=
      if hu : u < n then
        if hv : v < n then
          if adj ⟨u, hu⟩ ⟨v, hv⟩ = true then
            fun b lam =>
              if b.val = curV ∧ lam.val = vS then
                stBlocks b lam +
                  (if curAdd then (1 : ZMod q) else -1) *
                    stBlocks ⟨curU, hU_lt⟩ ⟨uS, huS⟩
              else stBlocks b lam
          else stBlocks
        else stBlocks
      else stBlocks
    let nextCtrl : ProgCtrl :=
      if uS + 1 < blockLen n k then ((3, vS, uS + 1), (false, false))
      else if vS + 1 < blockLen n k then ((3, vS + 1, 0), (false, false))
      else ((0, 0, 0), (false, false))
    ∃ (Tp : ℕ) (opEnd : BaseQOpState),
      BaseQOpBounded (baseQFieldCap q m) opEnd ∧
      (∀ i < Tp,
        progPModDone (progPModRun edge
          (P, (((3, vS, uS), (false, false)), cur), ((frames, []), op)) catCur i).1 = false ∧
        progPModCatIdx (progPModRun edge
          (P, (((3, vS, uS), (false, false)), cur), ((frames, []), op)) catCur i).1 < B ∧
        ProgPModBounded (progPModSmax n ℓ k q r) (baseQFieldCap q m) r k (progPModRun edge
          (P, (((3, vS, uS), (false, false)), cur), ((frames, []), op)) catCur i).1) ∧
      progPModRun edge (P, (((3, vS, uS), (false, false)), cur), ((frames, []), op)) catCur Tp =
        ((P, (nextCtrl, cur), ((frames, []), opEnd)),
          catWriteNat catCur B (baseQEncode q m
            (regsOfBlocks (by omega) (blockLen_pos hn hk) stBlocks'))) := by
  rcases cur with ⟨⟨curLen, curI, curJ, curU, curV, curR⟩, curAdd⟩
  dsimp only at curLen_le curI_le curJ_le hU_lt hV_lt hR_le ⊢
  set blk := blockLen n k
  set m := (r + 2) * blk
  set B := baseQBits q m
  set P := progPModP n s t ℓ k q r rootAdd
  have hblk_pos : 1 ≤ blk := blockLen_pos hn hk
  have hm_pos : 1 ≤ m := by dsimp only [m]; nlinarith
  have hB_pos : 1 ≤ B := baseQBits_pos hq hm_pos
  have hq0 : 0 < q := by omega
  set u := uS * k + curI % k
  set v := vS * k + curJ % k
  set st0 : ProgPModState :=
    (P, (((3, vS, uS), (false, false)), ((curLen, curI, curJ, curU, curV, curR), curAdd)),
      ((frames, []), op))
  have hEdgeQ : progPModEdgeQuery st0 = (if u < n then u else 0, if v < n then v else 0) := rfl
  have hcatW3 : progPModCatWrite st0 (catCur ((0 : ℕ) : ℤ)) = catCur ((0 : ℕ) : ℤ) := rfl
  have hcatI3 : progPModCatIdx st0 = 0 := rfl
  by_cases hok : ∃ (hu : u < n) (hv : v < n), adj ⟨u, hu⟩ ⟨v, hv⟩ = true
  · obtain ⟨hu, hv, hadj⟩ := hok
    have hEB : edge (progPModEdgeQuery st0).1 (progPModEdgeQuery st0).2 = true := by
      rw [hEdgeQ, ite_eq_left hu, ite_eq_left hv, hedge u v hu hv, hadj]
    set dstIdx := curV * blk + vS
    set srcIdx := curU * blk + uS
    have hdst_lt : dstIdx < m := regIdx_lt hV_lt hvS
    have hsrc_lt : srcIdx < m := regIdx_lt hU_lt huS
    have hstep0 : progPModRun edge st0 catCur 1 =
        ((P, (((4, vS, uS), (false, false)), ((curLen, curI, curJ, curU, curV, curR), curAdd)),
          ((frames, []), baseQOpInit q B 2 dstIdx srcIdx 0 (!curAdd))), catCur) := by
      rw [progPModRun_one_of_not_done edge rfl, hcatI3, hcatW3, Function.update_eq_self, hEB]
      dsimp only [st0]; rw [progPModStep_eq]; dsimp only [P]
      simp only [Bool.false_eq_true, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      rw [ite_eq_left ⟨hu, hv, trivial⟩]
    obtain ⟨Top', hOpD, hOpP, hOpB, hOpC, _⟩ :=
      baseQOp_correct (!curAdd) hq hm_pos (by omega : (2 : ℕ) ≤ 2) hdst_lt hsrc_lt
        (by omega : 0 < q) catCur hxCur
    have hTop'_pos : 0 < Top' := by
      by_contra h0; have : Top' = 0 := by omega
      rw [this, baseQOpRun_zero] at hOpD
      rw [baseQOpDone_init] at hOpD; exact Bool.false_ne_true hOpD
    set opInit := baseQOpInit q B 2 dstIdx srcIdx 0 (!curAdd)
    have hsim := progPMod_sim_op edge P vS uS
      ((curLen, curI, curJ, curU, curV, curR), curAdd) frames opInit catCur
      (fun i hi => (hOpP i hi).1)
    have hopL : baseQOpRun opInit catCur Top' =
        (baseQOpStep (baseQOpRun opInit catCur (Top' - 1)).1
          ((baseQOpRun opInit catCur (Top' - 1)).2
            (baseQOpCatIdx (baseQOpRun opInit catCur (Top' - 1)).1 : ℤ)),
         Function.update (baseQOpRun opInit catCur (Top' - 1)).2
          (baseQOpCatIdx (baseQOpRun opInit catCur (Top' - 1)).1 : ℤ)
          (baseQOpCatWrite (baseQOpRun opInit catCur (Top' - 1)).1
            ((baseQOpRun opInit catCur (Top' - 1)).2
              (baseQOpCatIdx (baseQOpRun opInit catCur (Top' - 1)).1 : ℤ)))) := by
      conv_lhs => rw [show Top' = (Top' - 1) + 1 by omega, baseQOpRun_succ]
      rw [baseQOpStepCfg_of_not_done (hOpP (Top' - 1) (by omega)).1]
    have hstL : baseQOpStep (baseQOpRun opInit catCur (Top' - 1)).1
        ((baseQOpRun opInit catCur (Top' - 1)).2
          (baseQOpCatIdx (baseQOpRun opInit catCur (Top' - 1)).1 : ℤ)) =
        (baseQOpRun opInit catCur Top').1 := by simpa using congrArg Prod.fst hopL.symm
    have hcatL : Function.update (baseQOpRun opInit catCur (Top' - 1)).2
        (baseQOpCatIdx (baseQOpRun opInit catCur (Top' - 1)).1 : ℤ)
        (baseQOpCatWrite (baseQOpRun opInit catCur (Top' - 1)).1
          ((baseQOpRun opInit catCur (Top' - 1)).2
            (baseQOpCatIdx (baseQOpRun opInit catCur (Top' - 1)).1 : ℤ))) =
        (baseQOpRun opInit catCur Top').2 := by simpa using congrArg Prod.snd hopL.symm
    have hOpD' : baseQOpDone (baseQOpRun opInit catCur Top').1 = true := hOpD
    have hOpC_blocks : (baseQOpRun opInit catCur Top').2 =
        catWriteNat catCur B (baseQEncode q m
          (regsOfBlocks hq0 hblk_pos
            (fun b lam =>
              if b.val = curV ∧ lam.val = vS then
                blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B)) b lam +
                  (if curAdd then (1 : ZMod q) else -1) *
                    blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B))
                      ⟨curU, hU_lt⟩ ⟨uS, huS⟩
              else blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B)) b lam))) := by
      have h0 : (baseQOpRun opInit catCur Top').2 =
          catWriteNat catCur B
            (baseQUpdateVal q (catReadNat catCur B) dstIdx
              ((catReadNat catCur B / q ^ srcIdx) % q) (!curAdd)) := by
        simpa [opInit, B] using hOpC
      rw [h0]
      congr 1
      set regs := baseQDecode q m hq0 (catReadNat catCur B)
      have hsrc_v : (catReadNat catCur B / q ^ srcIdx) % q = (regs ⟨srcIdx, hsrc_lt⟩).val := rfl
      have hspec := baseQUpdateVal_spec hq0 hdst_lt hxCur (regs ⟨srcIdx, hsrc_lt⟩).isLt (!curAdd)
      rw [hsrc_v, ← baseQEncode_baseQDecode hq0 hspec.1]
      congr 1
      have hupd_eq : baseQDecode q m hq0
          (baseQUpdateVal q (catReadNat catCur B) dstIdx (regs ⟨srcIdx, hsrc_lt⟩).val (!curAdd)) =
          regsOfBlocks hq0 hblk_pos (blocksOfRegs (baseQDecode q m hq0
            (baseQUpdateVal q (catReadNat catCur B) dstIdx
              (regs ⟨srcIdx, hsrc_lt⟩).val (!curAdd)))) :=
        (regsOfBlocks_blocksOfRegs hq0 hblk_pos _).symm
      rw [hupd_eq]
      congr 1
      have hfun : baseQDecode q m hq0
          (baseQUpdateVal q (catReadNat catCur B) dstIdx (regs ⟨srcIdx, hsrc_lt⟩).val (!curAdd)) =
          fun j : Fin m =>
            if j.val = dstIdx then
              ⟨if !curAdd then ((regs j).val + q - (regs ⟨srcIdx, hsrc_lt⟩).val) % q
               else ((regs j).val + (regs ⟨srcIdx, hsrc_lt⟩).val) % q,
               by split_ifs <;> exact Nat.mod_lt _ hq0⟩
            else regs j := by
        funext j; exact hspec.2 j
      rw [hfun]
      exact blocksOfRegs_update_reg hq0 hV_lt hU_lt hvS huS curAdd regs
    refine ⟨1 + Top', (baseQOpRun opInit catCur Top').1, hOpB Top' le_rfl, fun i hi => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · refine ⟨rfl, ?_, progPMod_mkBnd hs ht hk rootAdd 3 vS uS false false curLen curI curJ
          curU curV curR curAdd frames [] op (by omega) hvS.le huS.le curLen_le curI_le curJ_le
          (by omega) (by omega) hR_le (by simpa using hfr_len) hfr_ok (by simp) hop_bnd⟩
        change progPModCatIdx st0 < B
        rw [hcatI3]; omega
      · rw [show i = 1 + (i - 1) by omega, progPModRun_add, hstep0, hsim (i - 1) (by omega)]
        refine ⟨rfl, ?_, progPMod_mkBnd hs ht hk rootAdd 4 vS uS false false curLen curI curJ
          curU curV curR curAdd frames [] _ (by omega) hvS.le huS.le curLen_le curI_le curJ_le
          (by omega) (by omega) hR_le (by simpa using hfr_len) hfr_ok (by simp)
          (hOpB (i - 1) (by omega))⟩
        rw [progPModCatIdx_eq]
        simp only [Bool.not_false, decide_true, Bool.and_self, ↓reduceIte]
        exact (hOpP (i - 1) (by omega)).2
    · rw [progPModRun_add, hstep0]
      conv_lhs => rw [show Top' = (Top' - 1) + 1 by omega, progPModRun_succ]
      rw [hsim (Top' - 1) (by omega)]
      rw [progPModStepCfg_of_not_done edge rfl]
      dsimp only
      rw [progPModCatIdx_eq, progPModCatWrite_eq, progPModStep_eq]
      simp only [P, Bool.false_eq_true, ↓reduceIte, Bool.not_false, decide_true, Bool.and_self,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, hstL, hcatL, hOpD', hu, hv, hadj, ↓reduceDIte]
      rw [hOpC_blocks]
      by_cases hu1 : uS + 1 < blk
      · simp only [hu1, ↓reduceIte, blk, m, B]
      · by_cases hv1 : vS + 1 < blk <;> simp only [hu1, hv1, ↓reduceIte, blk, m, B]
  · have hnot : ¬ (u < n ∧ v < n ∧
        edge (progPModEdgeQuery st0).1 (progPModEdgeQuery st0).2 = true) := by
      rintro ⟨hu, hv, heb⟩
      rw [hEdgeQ, ite_eq_left hu, ite_eq_left hv, hedge u v hu hv] at heb
      exact hok ⟨hu, hv, heb⟩
    have hst_id :
        (if hu : u < n then if hv : v < n then if adj ⟨u, hu⟩ ⟨v, hv⟩ = true then
          fun b lam => if b.val = curV ∧ lam.val = vS then
            blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B)) b lam +
              (if curAdd then (1 : ZMod q) else -1) *
                blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B)) ⟨curU, hU_lt⟩ ⟨uS, huS⟩
            else blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B)) b lam
          else blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B))
          else blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B))
          else blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B))) =
        blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B)) := by
      by_cases hu : u < n
      · by_cases hv : v < n
        · by_cases hadj : adj ⟨u, hu⟩ ⟨v, hv⟩ = true
          · exfalso; exact hok ⟨hu, hv, hadj⟩
          · simp only [hu, hv, ↓reduceDIte]
            rw [ite_eq_right hadj]
        · simp only [hu, hv, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte]
    have hcat_same : catWriteNat catCur B (baseQEncode q m
        (regsOfBlocks hq0 hblk_pos (blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B))))) =
        catCur := by
      rw [regsOfBlocks_blocksOfRegs hq0 hblk_pos, baseQEncode_baseQDecode hq0 hxCur]
      exact catWriteNat_catReadNat catCur B
    refine ⟨1, op, hop_bnd, fun i hi => ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨rfl, ?_, progPMod_mkBnd hs ht hk rootAdd 3 vS uS false false curLen curI curJ
        curU curV curR curAdd frames [] op (by omega) hvS.le huS.le curLen_le curI_le curJ_le
        (by omega) (by omega) hR_le (by simpa using hfr_len) hfr_ok (by simp) hop_bnd⟩
      change progPModCatIdx st0 < B
      rw [hcatI3]; omega
    · rw [hst_id, hcat_same]
      rw [progPModRun_one_of_not_done edge rfl, hcatI3, hcatW3, Function.update_eq_self]
      rw [progPModStep_eq]
      simp only [st0, P, Bool.false_eq_true, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      rw [ite_eq_right hnot]
      by_cases hu1 : uS + 1 < blk
      · simp only [hu1, ↓reduceIte, blk]
      · by_cases hv1 : vS + 1 < blk <;> simp only [hu1, hv1, ↓reduceIte, blk]

/-- Execute an entire base update `RegUpdate` (`sub = 3, 4` across all `(vS, uS)`). -/
private theorem progPMod_base_all {n s t ℓ k q r : ℕ} (adj : Fin n → Fin n → Bool)
    (edge : ℕ → ℕ → Bool)
    (hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), edge u v = adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hn : 1 ≤ n) (hs : s < n) (ht : t < n) (hk : 1 ≤ k) (hq : 2 ≤ q) (rootAdd : Bool)
    (cur : ProgCur) (frames : RawStack) (op : BaseQOpState)
    (curLen_le : cur.1.1 ≤ ℓ)
    (curI_le : cur.1.2.1 ≤ progPModSmax n ℓ k q r)
    (curJ_le : cur.1.2.2.1 ≤ progPModSmax n ℓ k q r)
    (hU_ne_V : cur.1.2.2.2.1 ≠ cur.1.2.2.2.2.1)
    (hU_lt : cur.1.2.2.2.1 < r + 2) (hV_lt : cur.1.2.2.2.2.1 < r + 2)
    (hR_le : cur.1.2.2.2.2.2 ≤ r)
    (hfr_len : frames.length ≤ r) (hfr_ok : ∀ f ∈ frames, f.1 ≤ 2 ∧ f.2 ≤ k)
    (hop_bnd : BaseQOpBounded (baseQFieldCap q ((r + 2) * blockLen n k)) op)
    (catCur : ℤ → Bool)
    (hxCur : catReadNat catCur (baseQBits q ((r + 2) * blockLen n k)) <
      q ^ ((r + 2) * blockLen n k)) :
    let m := (r + 2) * blockLen n k
    let B := baseQBits q m
    let P := progPModP n s t ℓ k q r rootAdd
    let ru : RegUpdate := ⟨cur.2, cur.1.2.2.2.1, cur.1.2.2.2.2.1, cur.1.2.1, cur.1.2.2.1⟩
    let stBlocks := blocksOfRegs (baseQDecode q m (by omega) (catReadNat catCur B))
    let stBlocks' := applyBaseOp adj (by omega : 0 < k) ru stBlocks
    ∃ (Tb : ℕ) (opEnd : BaseQOpState),
      BaseQOpBounded (baseQFieldCap q m) opEnd ∧
      (∀ i < Tb,
        progPModDone (progPModRun edge
          (P, (((3, 0, 0), (false, false)), cur), ((frames, []), op)) catCur i).1 = false ∧
        progPModCatIdx (progPModRun edge
          (P, (((3, 0, 0), (false, false)), cur), ((frames, []), op)) catCur i).1 < B ∧
        ProgPModBounded (progPModSmax n ℓ k q r) (baseQFieldCap q m) r k (progPModRun edge
          (P, (((3, 0, 0), (false, false)), cur), ((frames, []), op)) catCur i).1) ∧
      progPModRun edge (P, (((3, 0, 0), (false, false)), cur), ((frames, []), op)) catCur Tb =
        ((P, (((0, 0, 0), (false, false)), cur), ((frames, []), opEnd)),
          catWriteNat catCur B (baseQEncode q m
            (regsOfBlocks (by omega) (blockLen_pos hn hk) stBlocks'))) := by
  rcases cur with ⟨⟨curLen, curI, curJ, curU, curV, curR⟩, curAdd⟩
  dsimp only at curLen_le curI_le curJ_le hU_ne_V hU_lt hV_lt hR_le ⊢
  set blk := blockLen n k
  set m := (r + 2) * blk
  set B := baseQBits q m
  set Smax := progPModSmax n ℓ k q r
  set cap := baseQFieldCap q m
  set P := progPModP n s t ℓ k q r rootAdd
  set cur : ProgCur := ((curLen, curI, curJ, curU, curV, curR), curAdd)
  set sign : ZMod q := if curAdd then 1 else -1
  have hblk_pos : 1 ≤ blk := blockLen_pos hn hk
  have hq0 : 0 < q := by omega
  have hqm_le : q ^ m ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (q ^ m)
  set stInit : ModBlockState (r + 2) n k q :=
    blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B))
  -- Inner loop over `uS = 0 .. blk - 1` for a fixed `vS < blk`.
  have hinner : ∀ (vS : ℕ) (hvS : vS < blk) (stV : ModBlockState (r + 2) n k q)
      (opIn : BaseQOpState) (catIn : ℤ → Bool),
      BaseQOpBounded cap opIn →
      catIn = catWriteNat catCur B (baseQEncode q m (regsOfBlocks hq0 hblk_pos stV)) →
      let v := vS * k + curJ % k
      let delta : ZMod q :=
        if hv : v < n then
          sign * ∑ u : Fin n, if u.val % k = curI % k ∧ adj u ⟨v, hv⟩ = true
            then stV ⟨curU, hU_lt⟩ (slotOf (by omega : 0 < k) u) else 0
        else 0
      let stOut : ModBlockState (r + 2) n k q := fun b lam =>
        if b.val = curV ∧ lam.val = vS then stV b lam + delta else stV b lam
      let nextCtrl : ProgCtrl :=
        if vS + 1 < blk then ((3, vS + 1, 0), (false, false))
        else ((0, 0, 0), (false, false))
      ∃ (Tv : ℕ) (opOut : BaseQOpState),
        BaseQOpBounded cap opOut ∧
        (∀ i < Tv,
          progPModDone (progPModRun edge
            (P, (((3, vS, 0), (false, false)), cur), ((frames, []), opIn)) catIn i).1 = false ∧
          progPModCatIdx (progPModRun edge
            (P, (((3, vS, 0), (false, false)), cur), ((frames, []), opIn)) catIn i).1 < B ∧
          ProgPModBounded Smax cap r k (progPModRun edge
            (P, (((3, vS, 0), (false, false)), cur), ((frames, []), opIn)) catIn i).1) ∧
        progPModRun edge (P, (((3, vS, 0), (false, false)), cur), ((frames, []), opIn)) catIn Tv =
          ((P, (nextCtrl, cur), ((frames, []), opOut)),
            catWriteNat catCur B (baseQEncode q m (regsOfBlocks hq0 hblk_pos stOut))) := by
    intro vS hvS stV opIn catIn hopIn hcatIn
    dsimp only
    set v := vS * k + curJ % k
    let partSum (cnt : ℕ) : ZMod q :=
      ∑ uS ∈ Finset.range cnt,
        if hu : uS * k + curI % k < n then
          if hv : v < n then
            if adj ⟨uS * k + curI % k, hu⟩ ⟨v, hv⟩ = true then
              sign * stV ⟨curU, hU_lt⟩
                (slotOf (by omega : 0 < k) ⟨uS * k + curI % k, hu⟩)
            else 0
          else 0
        else 0
    let stAt (cnt : ℕ) : ModBlockState (r + 2) n k q := fun b lam =>
      if b.val = curV ∧ lam.val = vS then stV b lam + partSum cnt else stV b lam
    have hstAt_u : ∀ cnt (lam : Fin blk), stAt cnt ⟨curU, hU_lt⟩ lam = stV ⟨curU, hU_lt⟩ lam := by
      intro cnt lam; simp [stAt, hU_ne_V]
    have hwalk : ∀ cnt ≤ blk,
        ∃ (Tc : ℕ) (opC : BaseQOpState),
          BaseQOpBounded cap opC ∧
          (∀ i < Tc,
            progPModDone (progPModRun edge
              (P, (((3, vS, 0), (false, false)), cur), ((frames, []), opIn)) catIn i).1 = false ∧
            progPModCatIdx (progPModRun edge
              (P, (((3, vS, 0), (false, false)), cur), ((frames, []), opIn)) catIn i).1 < B ∧
            ProgPModBounded Smax cap r k (progPModRun edge
              (P, (((3, vS, 0), (false, false)), cur), ((frames, []), opIn)) catIn i).1) ∧
          progPModRun edge (P, (((3, vS, 0), (false, false)), cur), ((frames, []), opIn)) catIn Tc =
            ((P, (if cnt < blk then ((3, vS, cnt), (false, false))
                  else if vS + 1 < blk then ((3, vS + 1, 0), (false, false))
                  else ((0, 0, 0), (false, false)), cur), ((frames, []), opC)),
              catWriteNat catCur B (baseQEncode q m (regsOfBlocks hq0 hblk_pos (stAt cnt)))) := by
      intro cnt hcnt
      induction cnt with
      | zero =>
        refine ⟨0, opIn, hopIn, fun i hi => by omega, ?_⟩
        have h0 : stAt 0 = stV := by funext b lam; simp [stAt, partSum]
        rw [h0, ← hcatIn, ite_eq_left (by omega : 0 < blk)]; rfl
      | succ cnt ih =>
        obtain ⟨Tc, opC, hopC, hpreC, hrunC⟩ := ih (by omega)
        have hclt : cnt < blk := by omega
        rw [ite_eq_left hclt] at hrunC
        set catC := catWriteNat catCur B (baseQEncode q m (regsOfBlocks hq0 hblk_pos (stAt cnt)))
        have hxC_lt : baseQEncode q m (regsOfBlocks hq0 hblk_pos (stAt cnt)) < q ^ m :=
          baseQEncode_lt hq0 _
        have hreadC : catReadNat catC B = baseQEncode q m (regsOfBlocks hq0 hblk_pos (stAt cnt)) :=
          catReadNat_catWriteNat (lt_of_lt_of_le hxC_lt hqm_le)
        have hdecC : blocksOfRegs (baseQDecode q m hq0 (catReadNat catC B)) = stAt cnt := by
          rw [hreadC, baseQDecode_baseQEncode_fun hq0, blocksOfRegs_regsOfBlocks hq0 hblk_pos]
        obtain ⟨Tp, opP, hopP, hpreP, hrunP⟩ :=
          progPMod_base_pair adj edge hedge hn hs ht hk hq rootAdd cur frames opC vS cnt hvS hclt
            curLen_le curI_le curJ_le hU_lt hV_lt hR_le hfr_len hfr_ok hopC catC
            (by rw [hreadC]; exact hxC_lt)
        have hnext_eq :
            (if hu : cnt * k + curI % k < n then
              if hv : v < n then
                if adj ⟨cnt * k + curI % k, hu⟩ ⟨v, hv⟩ = true then
                  fun b lam =>
                    if b.val = curV ∧ lam.val = vS then
                      stAt cnt b lam + sign * stAt cnt ⟨curU, hU_lt⟩ ⟨cnt, hclt⟩
                    else stAt cnt b lam
                else stAt cnt
              else stAt cnt
            else stAt cnt) = stAt (cnt + 1) := by
          by_cases hu : cnt * k + curI % k < n
          · by_cases hv : v < n
            · by_cases hadj : adj ⟨cnt * k + curI % k, hu⟩ ⟨v, hv⟩ = true
              · have hslot_eq : slotOf (by omega : 0 < k) ⟨cnt * k + curI % k, hu⟩ =
                    ⟨cnt, hclt⟩ := by
                  apply Fin.ext
                  change (cnt * k + curI % k) / k = cnt
                  rw [mul_comm cnt k, Nat.mul_add_div (by omega : 0 < k),
                    Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero]
                rw [dite_eq_left hu, dite_eq_left hv, ite_eq_left hadj]
                funext b lam
                rw [hstAt_u cnt ⟨cnt, hclt⟩]
                dsimp only [stAt, partSum]
                rw [Finset.sum_range_succ, dite_eq_left hu, dite_eq_left hv, ite_eq_left hadj,
                  hslot_eq]
                by_cases hbv : b.val = curV ∧ lam.val = vS
                · rw [ite_eq_left hbv, ite_eq_left hbv, ite_eq_left hbv, add_assoc]
                · rw [ite_eq_right hbv, ite_eq_right hbv, ite_eq_right hbv]
              · rw [dite_eq_left hu, dite_eq_left hv, ite_eq_right hadj]
                funext b lam
                dsimp only [stAt, partSum]
                rw [Finset.sum_range_succ, dite_eq_left hu, dite_eq_left hv, ite_eq_right hadj,
                  add_zero]
            · rw [dite_eq_left hu, dite_eq_right hv]
              funext b lam
              dsimp only [stAt, partSum]
              rw [Finset.sum_range_succ, dite_eq_left hu, dite_eq_right hv, add_zero]
          · rw [dite_eq_right hu]
            funext b lam
            dsimp only [stAt, partSum]
            rw [Finset.sum_range_succ, dite_eq_right hu, add_zero]
        refine ⟨Tc + Tp, opP, hopP, fun i hi => ?_, ?_⟩
        · rcases lt_or_ge i Tc with hlt | hge
          · exact hpreC i hlt
          · rw [show i = Tc + (i - Tc) by omega, progPModRun_add, hrunC]
            exact hpreP (i - Tc) (by omega)
        · rw [progPModRun_add, hrunC, hrunP]
          dsimp only [cur, sign] at hnext_eq hdecC ⊢
          rw [hdecC, hnext_eq, catWriteNat_catWriteNat]
    obtain ⟨Tv, opOut, hopOut, hpreV, hrunV⟩ := hwalk blk le_rfl
    rw [ite_eq_right (lt_irrefl blk)] at hrunV
    have hst_final : stAt blk = fun b lam =>
        if b.val = curV ∧ lam.val = vS then
          stV b lam +
            if hv : v < n then
              sign * ∑ u : Fin n, if u.val % k = curI % k ∧ adj u ⟨v, hv⟩ = true
                then stV ⟨curU, hU_lt⟩ (slotOf (by omega : 0 < k) u) else 0
            else 0
        else stV b lam := by
      funext b lam
      dsimp only [stAt]
      by_cases hbv : b.val = curV ∧ lam.val = vS
      · rw [ite_eq_left hbv, ite_eq_left hbv]
        congr 1
        by_cases hv : v < n
        · simp only [hv, ↓reduceDIte, Finset.mul_sum]
          dsimp only [partSum]
          rw [← Finset.sum_filter_of_ne (s := Finset.range blk)
            (p := fun uS => uS * k + curI % k < n)
            (fun uS _ hne => by
              by_contra hnot; exact hne (by simp [hnot]))]
          rw [← Finset.sum_filter_of_ne (s := Finset.univ)
            (p := fun u : Fin n => u.val % k = curI % k)
            (fun u _ hne => by
              by_contra hnot; exact hne (by simp [hnot]))]
          refine Finset.sum_bij
            (fun uS huS => (⟨uS * k + curI % k, (Finset.mem_filter.mp huS).2⟩ : Fin n))
            (fun uS huS => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              show (uS * k + curI % k) % k = curI % k by
                rw [mul_comm uS k, Nat.mul_add_mod, Nat.mod_mod]⟩)
            (fun a _ b _ heq => by
              have hval : a * k + curI % k = b * k + curI % k := congrArg Fin.val heq
              have hmul : a * k = b * k := by omega
              exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hmul)
            (fun u hu => by
              have hres : u.val % k = curI % k := (Finset.mem_filter.mp hu).2
              have hdiv_lt : u.val / k < blk := div_lt_blockLen u.isLt (by omega : 0 < k)
              have hu_eq : u.val / k * k + curI % k = u.val := by
                rw [← hres, mul_comm]; exact Nat.div_add_mod u.val k
              refine ⟨u.val / k, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hdiv_lt, by rw [hu_eq]; exact u.isLt⟩, Fin.ext hu_eq⟩)
            (fun uS huS => by
              have hu : uS * k + curI % k < n := (Finset.mem_filter.mp huS).2
              have hmod : (uS * k + curI % k) % k = curI % k := by
                rw [mul_comm uS k, Nat.mul_add_mod, Nat.mod_mod]
              simp only [hu, hv, ↓reduceDIte, hmod, true_and]
              by_cases hadj : adj ⟨uS * k + curI % k, hu⟩ ⟨v, hv⟩ = true
              · rw [ite_eq_left hadj, ite_eq_left hadj]
              · rw [ite_eq_right hadj, ite_eq_right hadj, mul_zero])
        · simp [partSum, hv]
      · rw [ite_eq_right hbv, ite_eq_right hbv]
    exact ⟨Tv, opOut, hopOut, hpreV, by rw [hrunV, hst_final]⟩
  -- Outer loop over `vS = 0 .. blk - 1`
  let stAfterV (cnt : ℕ) : ModBlockState (r + 2) n k q := fun b lam =>
    if b.val = curV ∧ lam.val < cnt then
      if hv : lam.val * k + curJ % k < n then
        stInit b lam + sign *
          ∑ u : Fin n, if u.val % k = curI % k ∧ adj u ⟨lam.val * k + curJ % k, hv⟩ = true
            then stInit ⟨curU, hU_lt⟩ (slotOf (by omega : 0 < k) u) else 0
      else stInit b lam
    else stInit b lam
  have houter : ∀ cnt ≤ blk,
      ∃ (Tv : ℕ) (opV : BaseQOpState),
        BaseQOpBounded cap opV ∧
        (∀ i < Tv,
          progPModDone (progPModRun edge
            (P, (((3, 0, 0), (false, false)), cur), ((frames, []), op)) catCur i).1 = false ∧
          progPModCatIdx (progPModRun edge
            (P, (((3, 0, 0), (false, false)), cur), ((frames, []), op)) catCur i).1 < B ∧
          ProgPModBounded Smax cap r k (progPModRun edge
            (P, (((3, 0, 0), (false, false)), cur), ((frames, []), op)) catCur i).1) ∧
        progPModRun edge (P, (((3, 0, 0), (false, false)), cur), ((frames, []), op)) catCur Tv =
          ((P, (if cnt < blk then ((3, cnt, 0), (false, false))
                else ((0, 0, 0), (false, false)), cur), ((frames, []), opV)),
            catWriteNat catCur B (baseQEncode q m (regsOfBlocks hq0 hblk_pos (stAfterV cnt)))) := by
    intro cnt hcnt
    induction cnt with
    | zero =>
      refine ⟨0, op, hop_bnd, fun i hi => by omega, ?_⟩
      have h0 : stAfterV 0 = stInit := by funext b lam; simp [stAfterV]
      have hc0 : catWriteNat catCur B (baseQEncode q m (regsOfBlocks hq0 hblk_pos stInit)) =
          catCur := by
        dsimp only [stInit]
        rw [regsOfBlocks_blocksOfRegs hq0 hblk_pos, baseQEncode_baseQDecode hq0 hxCur]
        exact catWriteNat_catReadNat catCur B
      rw [h0, hc0, ite_eq_left (by omega : 0 < blk)]; rfl
    | succ cnt ih =>
      obtain ⟨Tv, opV, hopV, hpreV, hrunV⟩ := ih (by omega)
      have hclt : cnt < blk := by omega
      rw [ite_eq_left hclt] at hrunV
      set catV := catWriteNat catCur B
        (baseQEncode q m (regsOfBlocks hq0 hblk_pos (stAfterV cnt)))
      obtain ⟨T1, op1, hop1, hpre1, hrun1⟩ :=
        hinner cnt hclt (stAfterV cnt) opV catV hopV rfl
      have hnext_v : (fun b lam =>
          if b.val = curV ∧ lam.val = cnt then
            stAfterV cnt b lam +
              if hv : cnt * k + curJ % k < n then
                sign * ∑ u : Fin n, if u.val % k = curI % k ∧ adj u ⟨cnt * k + curJ % k, hv⟩ = true
                  then stAfterV cnt ⟨curU, hU_lt⟩ (slotOf (by omega : 0 < k) u) else 0
              else 0
          else stAfterV cnt b lam) = stAfterV (cnt + 1) := by
        funext b lam
        have hu_eq : ∀ u : Fin n, stAfterV cnt ⟨curU, hU_lt⟩ (slotOf (by omega : 0 < k) u) =
            stInit ⟨curU, hU_lt⟩ (slotOf (by omega : 0 < k) u) := fun u => by
          simp [stAfterV, hU_ne_V]
        simp_rw [hu_eq]
        by_cases hb : b.val = curV
        · by_cases hl : lam.val = cnt
          · subst hl
            simp only [hb, and_self, ↓reduceIte, stAfterV, lt_irrefl, and_false,
              Nat.lt_succ_self]
            by_cases hv : lam.val * k + curJ % k < n
            · simp only [hv, ↓reduceDIte]
            · simp only [hv, ↓reduceDIte, add_zero]
          · by_cases hlt : lam.val < cnt
            · simp [hb, hl, hlt, stAfterV, show lam.val < cnt + 1 by omega]
            · simp [hb, hl, hlt, stAfterV, show ¬ lam.val < cnt + 1 by omega]
        · simp [hb, stAfterV]
      refine ⟨Tv + T1, op1, hop1, fun i hi => ?_, ?_⟩
      · rcases lt_or_ge i Tv with hlt | hge
        · exact hpreV i hlt
        · rw [show i = Tv + (i - Tv) by omega, progPModRun_add, hrunV]
          exact hpre1 (i - Tv) (by omega)
      · rw [progPModRun_add, hrunV, hrun1, hnext_v]
  obtain ⟨Tb, opEnd, hopEnd, hpreB, hrunB⟩ := houter blk le_rfl
  rw [ite_eq_right (lt_irrefl blk)] at hrunB
  have hfinal_eq : stAfterV blk =
      applyBaseOp adj (by omega : 0 < k) ⟨curAdd, curU, curV, curI, curJ⟩ stInit := by
    funext b lam
    dsimp only [stAfterV, sign]
    rw [applyBaseOp_of_lt adj (by omega : 0 < k) ⟨curAdd, curU, curV, curI, curJ⟩ hU_lt hV_lt,
      baseUpdateMod_eq_update]
    dsimp only
    by_cases hb : b.val = curV
    · have hbeq : b = ⟨curV, hV_lt⟩ := Fin.ext hb
      subst hbeq
      have hlam : lam.val < blk := lam.isLt
      simp only [hlam, and_self, ↓reduceIte, Function.update_self]
    · have hbne : b ≠ ⟨curV, hV_lt⟩ := fun h => hb (congrArg Fin.val h)
      simp only [hb, false_and, ↓reduceIte, Function.update_of_ne hbne]
  exact ⟨Tb, opEnd, hopEnd, hpreB, by rw [hrunB, hfinal_eq]⟩

/-- Simulate one step of `stackExecStep` (unwind + rewind + optional base update). -/
private theorem progPMod_sim_stack_step {n s t ℓ k q r : ℕ} (adj : Fin n → Fin n → Bool)
    (edge : ℕ → ℕ → Bool)
    (hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), edge u v = adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hn : 1 ≤ n) (hs : s < n) (ht : t < n) (hk : 1 ≤ k) (hq : 2 ≤ q) (rootAdd : Bool)
    (se : StackExecState) (cur : ProgCur) (op : BaseQOpState) (catCur : ℤ → Bool)
    (hnd : se.done = false) (hlen : se.frames.length ≤ r) (hmid : ∀ f ∈ se.frames, f.mid < k)
    (hcL : cur.1.1 ≤ ℓ)
    (hcI : cur.1.2.1 ≤ progPModSmax n ℓ k q r)
    (hcJ : cur.1.2.2.1 ≤ progPModSmax n ℓ k q r)
    (hcU : cur.1.2.2.2.1 ≤ r + 1) (hcV : cur.1.2.2.2.2.1 ≤ r + 1) (hcR : cur.1.2.2.2.2.2 ≤ r)
    (hop : BaseQOpBounded (baseQFieldCap q ((r + 2) * blockLen n k)) op)
    (hxC : catReadNat catCur (baseQBits q ((r + 2) * blockLen n k)) <
      q ^ ((r + 2) * blockLen n k))
    (hruValid : let res := stackExecStep k rootAdd ℓ s t 0 1 r se
      ∀ ru ∈ res.2.toList, ru.srcBlk ≠ ru.dstBlk ∧ ru.srcBlk < r + 2 ∧ ru.dstBlk < r + 2) :
    let m := (r + 2) * blockLen n k
    let B := baseQBits q m
    let P := progPModP n s t ℓ k q r rootAdd
    let res := stackExecStep k rootAdd ℓ s t 0 1 r se
    let stBlocks := blocksOfRegs (baseQDecode q m (by omega) (catReadNat catCur B))
    let stBlocks' := res.2.toList.foldl (fun st ru => applyBaseOp adj (by omega) ru st) stBlocks
    ∃ (Ts : ℕ) (cur' : ProgCur) (op' : BaseQOpState),
      cur'.1.1 ≤ ℓ ∧ cur'.1.2.1 ≤ progPModSmax n ℓ k q r ∧ cur'.1.2.2.1 ≤ progPModSmax n ℓ k q r ∧
      cur'.1.2.2.2.1 ≤ r + 1 ∧ cur'.1.2.2.2.2.1 ≤ r + 1 ∧ cur'.1.2.2.2.2.2 ≤ r ∧
      BaseQOpBounded (baseQFieldCap q m) op' ∧
      (∀ i < Ts,
        progPModDone (progPModRun edge
          (P, (((0, 0, 0), (se.descending, false)), cur),
            ((encodeFrames se.frames, []), op)) catCur i).1 = false ∧
        progPModCatIdx (progPModRun edge
          (P, (((0, 0, 0), (se.descending, false)), cur),
            ((encodeFrames se.frames, []), op)) catCur i).1 < B ∧
        ProgPModBounded (progPModSmax n ℓ k q r) (baseQFieldCap q m) r k (progPModRun edge
          (P, (((0, 0, 0), (se.descending, false)), cur),
            ((encodeFrames se.frames, []), op)) catCur i).1) ∧
      progPModRun edge
        (P, (((0, 0, 0), (se.descending, false)), cur),
          ((encodeFrames se.frames, []), op)) catCur Ts =
        ((P, (((0, 0, 0), (res.1.descending, res.1.done)), cur'),
          ((encodeFrames res.1.frames, []), op')),
          catWriteNat catCur B (baseQEncode q m
            (regsOfBlocks (by omega) (blockLen_pos hn hk) stBlocks'))) := by
  dsimp only
  set blk := blockLen n k
  set m := (r + 2) * blk
  set B := baseQBits q m
  set Smax := progPModSmax n ℓ k q r
  set cap := baseQFieldCap q m
  set P := progPModP n s t ℓ k q r rootAdd
  have hblk_pos : 1 ≤ blk := blockLen_pos hn hk
  have hm_pos : 1 ≤ m := by dsimp only [m]; nlinarith
  have hB_pos : 1 ≤ B := baseQBits_pos hq hm_pos
  have hq0 : 0 < q := by omega
  have hS_n : n ≤ Smax := by dsimp only [Smax, progPModSmax]; omega
  have hS_k : k ≤ Smax := by dsimp only [Smax, progPModSmax]; omega
  have hfr_ok : ∀ f ∈ encodeFrames se.frames, f.1 ≤ 2 ∧ f.2 ≤ k := by
    intro f hf
    rw [encodeFrames_eq_map, List.mem_map] at hf
    obtain ⟨sf, hsf, rfl⟩ := hf
    exact ⟨by omega, (hmid sf hsf).le⟩
  have hcat_id : catWriteNat catCur B (baseQEncode q ((r + 2) * blockLen n k)
      (regsOfBlocks hq0 hblk_pos
        (blocksOfRegs (baseQDecode q ((r + 2) * blockLen n k) hq0 (catReadNat catCur B))))) =
      catCur := by
    rw [regsOfBlocks_blocksOfRegs hq0 hblk_pos, baseQEncode_baseQDecode hq0 hxC]
    exact catWriteNat_catReadNat catCur B
  have hcatIdx0 : ∀ sub vS uS desc cur' fr rv op', sub ≠ 4 →
      progPModCatIdx (progPModRun edge
        (P, (((sub, vS, uS), (desc, false)), cur'), ((fr, rv), op')) catCur 0).1 < B := by
    intro sub vS uS desc cur' fr rv op' hne
    rw [progPModRun_zero, progPModCatIdx_eq]
    dsimp only
    rw [ite_eq_right (by simp [hne])]
    omega
  cases hdesc : se.descending
  · -- Returning (`descending = false`): 1 step.
    refine ⟨1, cur, op, hcL, hcI, hcJ, hcU, hcV, hcR, hop, fun i hi => ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨rfl, hcatIdx0 0 0 0 false cur (encodeFrames se.frames) [] op (by decide),
        progPMod_mkBnd hs ht hk rootAdd 0 0 0 false false cur.1.1 cur.1.2.1 cur.1.2.2.1
          cur.1.2.2.2.1 cur.1.2.2.2.2.1 cur.1.2.2.2.2.2 cur.2 (encodeFrames se.frames) [] op
          (by omega) (by omega) (by omega) hcL hcI hcJ hcU hcV hcR
          (by rw [List.length_nil, add_zero, length_encodeFrames]; exact hlen) hfr_ok (by simp) hop⟩
    · rcases se with ⟨frames, desc, done⟩
      dsimp only at hnd hdesc; subst hnd hdesc
      cases frames with
      | nil =>
        rw [stackExecStep_of_ascending _ _ _ _ _ _ _ _ rfl rfl]
        rw [progPModRun_one_pure edge P 0 0 0 false cur (encodeFrames []) [] op catCur (by decide)]
        rw [progPModStep_eq, encodeFrames_nil]
        simp only [Option.toList_none, List.foldl_nil, Bool.false_eq_true, ↓reduceIte,
          List.isEmpty_nil]
        rw [hcat_id]
      | cons f rest =>
        rcases f with ⟨⟨st, hst⟩, mid⟩
        rw [stackExecStep_of_ascending _ _ _ _ _ _ _ _ rfl rfl]
        rw [progPModRun_one_pure edge P 0 0 0 false cur (encodeFrames (⟨⟨st, hst⟩, mid⟩ :: rest)) []
          op catCur (by decide)]
        rw [progPModStep_eq, encodeFrames_cons]
        simp only [P, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons,
          List.tail_cons]
        match st with
        | 0 => simp [encodeFrames_cons, hcat_id]
        | 1 => simp [encodeFrames_cons, hcat_id]
        | 2 =>
          by_cases hmk : mid + 1 < k <;> simp [hmk, encodeFrames_cons, hcat_id]
        | _ + 3 => omega
  · -- Descending (`descending = true`): 1 (enter sub=1) + unwind + 1 + rewind + 1 (+ optional base)
    set fr0 := encodeFrames se.frames
    have hfr0_len : fr0.length ≤ r := by rw [length_encodeFrames]; exact hlen
    have hstep_enter : progPModRun edge
        (P, (((0, 0, 0), (true, false)), cur), ((fr0, []), op)) catCur 1 =
        ((P, (((1, 0, 0), (true, false)), cur), ((fr0, []), op)), catCur) := by
      rw [progPModRun_one_pure edge P 0 0 0 true cur fr0 [] op catCur (by decide), progPModStep_eq]
      simp
    -- Unwind `fr0 → fr0.reverse` in `fr0.length` steps.
    have hunwind : ∀ (xs ys : RawStack),
        xs.length + ys.length ≤ r →
        (∀ f ∈ xs, f.1 ≤ 2 ∧ f.2 ≤ k) → (∀ f ∈ ys, f.1 ≤ 2 ∧ f.2 ≤ k) →
        (∀ i < xs.length,
          progPModDone (progPModRun edge
            (P, (((1, 0, 0), (true, false)), cur), ((xs, ys), op)) catCur i).1 = false ∧
          progPModCatIdx (progPModRun edge
            (P, (((1, 0, 0), (true, false)), cur), ((xs, ys), op)) catCur i).1 < B ∧
          ProgPModBounded Smax cap r k (progPModRun edge
            (P, (((1, 0, 0), (true, false)), cur), ((xs, ys), op)) catCur i).1) ∧
        progPModRun edge (P, (((1, 0, 0), (true, false)), cur), ((xs, ys), op)) catCur xs.length =
          ((P, (((1, 0, 0), (true, false)), cur), (([], xs.reverse ++ ys), op)), catCur) := by
      intro xs
      induction xs with
      | nil => intro ys _ _ _; exact ⟨fun i hi => by simp at hi, by simp [progPModRun_zero]⟩
      | cons x xs' ih =>
        intro ys hxy hx hy
        have hx0 := hx x (by simp)
        have hxs' : ∀ f ∈ xs', f.1 ≤ 2 ∧ f.2 ≤ k := fun f hf => hx f (by simp [hf])
        have hy' : ∀ f ∈ x :: ys, f.1 ≤ 2 ∧ f.2 ≤ k := by
          intro f hf; simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · exact hx0
          · exact hy f hf
        have h1 : progPModRun edge
            (P, (((1, 0, 0), (true, false)), cur), ((x :: xs', ys), op)) catCur 1 =
            ((P, (((1, 0, 0), (true, false)), cur), ((xs', x :: ys), op)), catCur) := by
          rw [progPModRun_one_pure edge P 1 0 0 true cur (x :: xs') ys op catCur (by decide),
            progPModStep_eq]
          simp
        obtain ⟨hpre', hrun'⟩ := ih (x :: ys) (by simp at hxy ⊢; omega) hxs' hy'
        refine ⟨fun i hi => ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos i with rfl | hipos
          · exact ⟨rfl, hcatIdx0 1 0 0 true cur (x :: xs') ys op (by decide),
              progPMod_mkBnd hs ht hk rootAdd 1 0 0 true false cur.1.1 cur.1.2.1 cur.1.2.2.1
                cur.1.2.2.2.1 cur.1.2.2.2.2.1 cur.1.2.2.2.2.2 cur.2 (x :: xs') ys op
                (by omega) (by omega) (by omega) hcL hcI hcJ hcU hcV hcR hxy hx hy hop⟩
          · rw [show i = 1 + (i - 1) by omega, progPModRun_add, h1]
            exact hpre' (i - 1) (by simp at hi; omega)
        · rw [List.length_cons, show xs'.length + 1 = 1 + xs'.length by omega, progPModRun_add,
            h1, hrun']
          simp [List.reverse_cons]
    obtain ⟨hunwPre, hunwRun⟩ := hunwind fr0 [] (by simpa using hfr0_len) hfr_ok (by simp)
    rw [List.append_nil] at hunwRun
    -- Transition `sub = 1 → sub = 2` (1 step).
    set curRoot : ProgCur := ((ℓ, s, t, 0, 1, r), rootAdd)
    have hstep12 : progPModRun edge
        (P, (((1, 0, 0), (true, false)), cur), (([], fr0.reverse), op)) catCur 1 =
        ((P, (((2, 0, 0), (true, false)), curRoot), (([], fr0.reverse), op)), catCur) := by
      rw [progPModRun_one_pure edge P 1 0 0 true cur [] fr0.reverse op catCur (by decide),
        progPModStep_eq]
      simp [P, curRoot]
    -- Rewind `fr0.reverse → fr0` computing `evalFrameStep` in `fr0.length` steps.
    have hrewind : ∀ (rv fr : RawStack) (c : ProgCur),
        fr.length + rv.length ≤ r →
        (∀ f ∈ fr, f.1 ≤ 2 ∧ f.2 ≤ k) → (∀ f ∈ rv, f.1 ≤ 2 ∧ f.2 ≤ k) →
        c.1.1 ≤ ℓ → c.1.2.1 ≤ Smax → c.1.2.2.1 ≤ Smax →
        c.1.2.2.2.1 ≤ r + 1 → c.1.2.2.2.2.1 ≤ r + 1 → c.1.2.2.2.2.2 ≤ r →
        let cEnd := rv.foldl evalFrameStep c
        cEnd.1.1 ≤ ℓ ∧ cEnd.1.2.1 ≤ Smax ∧ cEnd.1.2.2.1 ≤ Smax ∧
        cEnd.1.2.2.2.1 ≤ r + 1 ∧ cEnd.1.2.2.2.2.1 ≤ r + 1 ∧ cEnd.1.2.2.2.2.2 ≤ r ∧
        (∀ i < rv.length,
          progPModDone (progPModRun edge
            (P, (((2, 0, 0), (true, false)), c), ((fr, rv), op)) catCur i).1 = false ∧
          progPModCatIdx (progPModRun edge
            (P, (((2, 0, 0), (true, false)), c), ((fr, rv), op)) catCur i).1 < B ∧
          ProgPModBounded Smax cap r k (progPModRun edge
            (P, (((2, 0, 0), (true, false)), c), ((fr, rv), op)) catCur i).1) ∧
        progPModRun edge (P, (((2, 0, 0), (true, false)), c), ((fr, rv), op)) catCur rv.length =
          ((P, (((2, 0, 0), (true, false)), cEnd), ((rv.reverse ++ fr, []), op)), catCur) := by
      intro rv
      induction rv with
      | nil =>
        intro fr c _ _ _ c1 c2 c3 c4 c5 c6
        exact ⟨c1, c2, c3, c4, c5, c6, fun i hi => by simp at hi, by simp [progPModRun_zero]⟩
      | cons f rv' ih =>
        intro fr c hlen' hfr' hrv' c1 c2 c3 c4 c5 c6
        have hf0 := hrv' f (by simp)
        have hrv'' : ∀ g ∈ rv', g.1 ≤ 2 ∧ g.2 ≤ k := fun g hg => hrv' g (by simp [hg])
        have hfr'' : ∀ g ∈ f :: fr, g.1 ≤ 2 ∧ g.2 ≤ k := by
          intro g hg; simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · exact hf0
          · exact hfr' g hg
        have hc' : (evalFrameStep c f).1.1 ≤ ℓ ∧ (evalFrameStep c f).1.2.1 ≤ Smax ∧
            (evalFrameStep c f).1.2.2.1 ≤ Smax ∧ (evalFrameStep c f).1.2.2.2.1 ≤ r + 1 ∧
            (evalFrameStep c f).1.2.2.2.2.1 ≤ r + 1 ∧ (evalFrameStep c f).1.2.2.2.2.2 ≤ r := by
          rcases c with ⟨⟨cL, cI, cJ, cU, cV, cR⟩, cA⟩
          rcases f with ⟨fs, fm⟩
          simp only [evalFrameStep_eq, ceilHalf_eq_div, floorHalf_eq_div] at c1 c2 c3 c4 c5 c6 hf0 ⊢
          split_ifs <;>
            (dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
        have h1 : progPModRun edge
            (P, (((2, 0, 0), (true, false)), c), ((fr, f :: rv'), op)) catCur 1 =
            ((P, (((2, 0, 0), (true, false)), evalFrameStep c f), ((f :: fr, rv'), op)),
              catCur) := by
          rw [progPModRun_one_pure edge P 2 0 0 true c fr (f :: rv') op catCur (by decide),
            progPModStep_eq]
          simp
        obtain ⟨e1, e2, e3, e4, e5, e6, hpre', hrun'⟩ :=
          ih (f :: fr) (evalFrameStep c f) (by simp at hlen' ⊢; omega) hfr'' hrv''
            hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2.1 hc'.2.2.2.2.2
        refine ⟨e1, e2, e3, e4, e5, e6, fun i hi => ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos i with rfl | hipos
          · exact ⟨rfl, hcatIdx0 2 0 0 true c fr (f :: rv') op (by decide),
              progPMod_mkBnd hs ht hk rootAdd 2 0 0 true false c.1.1 c.1.2.1 c.1.2.2.1
                c.1.2.2.2.1 c.1.2.2.2.2.1 c.1.2.2.2.2.2 c.2 fr (f :: rv') op
                (by omega) (by omega) (by omega) c1 c2 c3 c4 c5 c6 hlen' hfr' hrv' hop⟩
          · rw [show i = 1 + (i - 1) by omega, progPModRun_add, h1]
            exact hpre' (i - 1) (by simp at hi; omega)
        · rw [List.length_cons, show rv'.length + 1 = 1 + rv'.length by omega, progPModRun_add,
            h1, hrun']
          simp [List.reverse_cons]
    have hfr0_rev_ok : ∀ f ∈ fr0.reverse, f.1 ≤ 2 ∧ f.2 ≤ k := fun f hf =>
      hfr_ok f (List.mem_reverse.mp hf)
    obtain ⟨e1, e2, e3, e4, e5, e6, hrewPre, hrewRun⟩ :=
      hrewind fr0.reverse [] curRoot (by simpa using hfr0_len) (by simp) hfr0_rev_ok
        le_rfl (show s ≤ Smax by omega) (show t ≤ Smax by omega)
        (show 0 ≤ r + 1 by omega) (show 1 ≤ r + 1 by omega) le_rfl
    rw [List.reverse_reverse, List.append_nil] at hrewRun
    set curE := fr0.reverse.foldl evalFrameStep curRoot
    have hcurE_eq : curE =
        let (isAdd, cL, cI, cJ, cU, cV, cR) := evalControlPath rootAdd ℓ s t 0 1 r se.frames
        ((cL, cI, cJ, cU, cV, cR), isAdd) :=
      foldl_evalFrameStep_eq_evalControlPath rootAdd ℓ s t 0 1 r se.frames
    -- Prefix run to `sub = 2, rev = []` in `Tpre = 1 + fr0.length + 1 + fr0.length` steps.
    set Tpre := 1 + fr0.length + 1 + fr0.length
    have hreach_pre : progPModRun edge
        (P, (((0, 0, 0), (true, false)), cur), ((fr0, []), op)) catCur Tpre =
        ((P, (((2, 0, 0), (true, false)), curE), ((fr0, []), op)), catCur) := by
      dsimp only [Tpre]
      rw [progPModRun_add, progPModRun_add, progPModRun_add, hstep_enter, hunwRun, hstep12]
      simpa [List.length_reverse] using hrewRun
    have hpre_inv : ∀ i < Tpre,
        progPModDone (progPModRun edge
          (P, (((0, 0, 0), (true, false)), cur), ((fr0, []), op)) catCur i).1 = false ∧
        progPModCatIdx (progPModRun edge
          (P, (((0, 0, 0), (true, false)), cur), ((fr0, []), op)) catCur i).1 < B ∧
        ProgPModBounded Smax cap r k (progPModRun edge
          (P, (((0, 0, 0), (true, false)), cur), ((fr0, []), op)) catCur i).1 := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact ⟨rfl, hcatIdx0 0 0 0 true cur fr0 [] op (by decide),
          progPMod_mkBnd hs ht hk rootAdd 0 0 0 true false cur.1.1 cur.1.2.1 cur.1.2.2.1
            cur.1.2.2.2.1 cur.1.2.2.2.2.1 cur.1.2.2.2.2.2 cur.2 fr0 [] op
            (by omega) (by omega) (by omega) hcL hcI hcJ hcU hcV hcR
            (by simpa using hfr0_len) hfr_ok (by simp) hop⟩
      · by_cases h1 : i < 1 + fr0.length
        · rw [show i = 1 + (i - 1) by omega, progPModRun_add, hstep_enter]
          exact hunwPre (i - 1) (by omega)
        · by_cases h2 : i = 1 + fr0.length
          · subst h2
            rw [progPModRun_add, hstep_enter, hunwRun]
            exact ⟨rfl, hcatIdx0 1 0 0 true cur [] fr0.reverse op (by decide),
              progPMod_mkBnd hs ht hk rootAdd 1 0 0 true false cur.1.1 cur.1.2.1 cur.1.2.2.1
                cur.1.2.2.2.1 cur.1.2.2.2.2.1 cur.1.2.2.2.2.2 cur.2 [] fr0.reverse op
                (by omega) (by omega) (by omega) hcL hcI hcJ hcU hcV hcR
                (by simpa using hfr0_len) (by simp) hfr0_rev_ok hop⟩
          · rw [show i = (1 + fr0.length + 1) + (i - (1 + fr0.length + 1)) by omega,
              progPModRun_add, progPModRun_add, progPModRun_add, hstep_enter, hunwRun, hstep12]
            exact hrewPre (i - (1 + fr0.length + 1)) (by simp [Tpre] at hi ⊢; omega)
    -- Dispatch on `curE.1.1` (`curLen`) from `sub = 2, rev = []`.
    rcases hev : evalControlPath rootAdd ℓ s t 0 1 r se.frames with
      ⟨cA, cL, cI, cJ, cU, cV, cR⟩
    rw [hev] at hcurE_eq
    dsimp only at hcurE_eq
    have hse_eq : stackExecStep k rootAdd ℓ s t 0 1 r se =
        if cL = 0 then ({ se with descending := false }, none)
        else if cL = 1 then ({ se with descending := false }, some ⟨cA, cU, cV, cI, cJ⟩)
        else if 0 < cR ∧ 0 < k then
          ({ frames := ⟨⟨0, by decide⟩, 0⟩ :: se.frames, descending := true, done := false }, none)
        else ({ se with descending := false }, none) := by
      rw [stackExecStep_of_descending _ _ _ _ _ _ _ _ hnd hdesc, hev]
    have hcurE_bnd : ProgPModBounded Smax cap r k
        (P, (((2, 0, 0), (true, false)), curE), ((fr0, []), op)) :=
      progPMod_mkBnd hs ht hk rootAdd 2 0 0 true false curE.1.1 curE.1.2.1 curE.1.2.2.1
        curE.1.2.2.2.1 curE.1.2.2.2.2.1 curE.1.2.2.2.2.2 curE.2 fr0 [] op
        (by omega) (by omega) (by omega) e1 e2 e3 e4 e5 e6
        (by simpa using hfr0_len) hfr_ok (by simp) hop
    by_cases hL0 : cL = 0
    · refine ⟨Tpre + 1, curE, op, e1, e2, e3, e4, e5, e6, hop, fun i hi => ?_, ?_⟩
      · rcases lt_or_ge i Tpre with hlt | hge
        · exact hpre_inv i hlt
        · have : i = Tpre := by omega
          subst this; rw [hreach_pre]
          exact ⟨rfl, by rw [progPModCatIdx_eq]; simp; omega, hcurE_bnd⟩
      · rw [progPModRun_add, hreach_pre, hse_eq, ite_eq_left hL0, hcurE_eq]
        rw [progPModRun_one_pure edge P 2 0 0 true _ fr0 [] op catCur (by decide), progPModStep_eq]
        simp [hL0, hnd, hcat_id, fr0]
    · by_cases hL1 : cL = 1
      · have hru_in : (⟨cA, cU, cV, cI, cJ⟩ : RegUpdate) ∈
            (stackExecStep k rootAdd ℓ s t 0 1 r se).2.toList := by
          rw [hse_eq, ite_eq_right hL0, ite_eq_left hL1]; simp
        obtain ⟨hUV, hU_lt, hV_lt⟩ := hruValid _ hru_in
        have hstep23 : progPModRun edge
            (P, (((2, 0, 0), (true, false)), curE), ((fr0, []), op)) catCur 1 =
            ((P, (((3, 0, 0), (false, false)), curE), ((fr0, []), op)), catCur) := by
          rw [hcurE_eq]
          rw [progPModRun_one_pure edge P 2 0 0 true _ fr0 [] op catCur (by decide),
            progPModStep_eq]
          simp [hL1]
        have hUV' : curE.1.2.2.2.1 ≠ curE.1.2.2.2.2.1 := by rw [hcurE_eq]; exact hUV
        have hU_lt' : curE.1.2.2.2.1 < r + 2 := by rw [hcurE_eq]; exact hU_lt
        have hV_lt' : curE.1.2.2.2.2.1 < r + 2 := by rw [hcurE_eq]; exact hV_lt
        obtain ⟨Tb, opEnd, hopEnd, hpreB, hrunB⟩ :=
          progPMod_base_all adj edge hedge hn hs ht hk hq rootAdd curE fr0 op e1 e2 e3 hUV' hU_lt'
            hV_lt' e6 hfr0_len hfr_ok hop catCur hxC
        refine ⟨Tpre + 1 + Tb, curE, opEnd, e1, e2, e3, e4, e5, e6, hopEnd, fun i hi => ?_, ?_⟩
        · by_cases h1 : i < Tpre
          · exact hpre_inv i h1
          · by_cases h2 : i = Tpre
            · subst h2; rw [hreach_pre]
              exact ⟨rfl, by rw [progPModCatIdx_eq]; simp; omega, hcurE_bnd⟩
            · rw [show i = (Tpre + 1) + (i - (Tpre + 1)) by omega, progPModRun_add,
                progPModRun_add, hreach_pre, hstep23]
              exact hpreB (i - (Tpre + 1)) (by omega)
        · rw [progPModRun_add, progPModRun_add, hreach_pre, hstep23, hrunB, hse_eq,
            ite_eq_right hL0, ite_eq_left hL1]
          simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, hnd, fr0, hcurE_eq,
            P, B, m, blk]
      · refine ⟨Tpre + 1, curE, op, e1, e2, e3, e4, e5, e6, hop, fun i hi => ?_, ?_⟩
        · rcases lt_or_ge i Tpre with hlt | hge
          · exact hpre_inv i hlt
          · have : i = Tpre := by omega
            subst this; rw [hreach_pre]
            exact ⟨rfl, by rw [progPModCatIdx_eq]; simp; omega, hcurE_bnd⟩
        · rw [progPModRun_add, hreach_pre, hse_eq, ite_eq_right hL0, ite_eq_right hL1, hcurE_eq]
          by_cases hrk : 0 < cR ∧ 0 < k
          · rw [progPModRun_one_pure edge P 2 0 0 true _ fr0 [] op catCur (by decide),
              progPModStep_eq]
            simp [P, hL0, hL1, hrk, hcat_id, fr0, encodeFrames_cons]
          · rw [progPModRun_one_pure edge P 2 0 0 true _ fr0 [] op catCur (by decide),
              progPModStep_eq]
            simp [P, hL0, hL1, hrk, hnd, hcat_id, fr0]

/-- **Correctness of `ProgPModState`**: executes `progPModSigned` in place on
`B = baseQBits q ((r + 2) * blockLen n k)` catalytic bits holding `x = catReadNat cat B < q ^ m`,
querying only `edge u v` with `u < n, v < n`, accessing only catalytic indices `< B`, and keeping
every workspace state within `ProgPModBounded Smax (baseQFieldCap q m) r k`. -/
theorem progPMod_correct {n s t ℓ k q r : ℕ} (adj : Fin n → Fin n → Bool)
    (edge : ℕ → ℕ → Bool)
    (hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), edge u v = adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hn : 1 ≤ n) (hs : s < n) (ht : t < n) (hk : 1 ≤ k) (hq : 2 ≤ q)
    (rootAdd : Bool) (cat : ℤ → Bool)
    (hx : catReadNat cat (baseQBits q ((r + 2) * blockLen n k)) <
      q ^ ((r + 2) * blockLen n k)) :
    let blk := blockLen n k
    let m := (r + 2) * blk
    let B := baseQBits q m
    let Smax := max (max n ℓ) (max k (max q (max (r + 2) B)))
    let cap := baseQFieldCap q m
    let st0 := progPModInit n s t ℓ k q r blk B rootAdd
    let initBlocks : ModBlockState (r + 2) n k q :=
      blocksOfRegs (baseQDecode q m (by omega) (catReadNat cat B))
    let finalBlocks : ModBlockState (r + 2) n k q :=
      progPModSigned adj (by omega : 0 < k) (if rootAdd then 1 else -1) ℓ s t
        ⟨0, by omega⟩ ⟨1, by omega⟩ r (canonicalWs r (r + 2) le_rfl) initBlocks
    ∃ T,
      progPModDone (progPModRun edge st0 cat T).1 = true ∧
      (∀ i < T, progPModDone (progPModRun edge st0 cat i).1 = false ∧
        progPModCatIdx (progPModRun edge st0 cat i).1 < B) ∧
      (∀ i ≤ T, ProgPModBounded Smax cap r k (progPModRun edge st0 cat i).1) ∧
      (progPModRun edge st0 cat T).2 =
        catWriteNat cat B (baseQEncode q m
          (regsOfBlocks (by omega) (blockLen_pos hn hk) finalBlocks)) := by
  dsimp only
  set blk := blockLen n k
  set m := (r + 2) * blk
  set B := baseQBits q m
  set Smax := max (max n ℓ) (max k (max q (max (r + 2) B)))
  set cap := baseQFieldCap q m
  set P : ProgParams := ((n, s, t, ℓ, k, q), (r, blk, B, rootAdd))
  have hblk_pos : 1 ≤ blk := blockLen_pos hn hk
  have hm_pos : 1 ≤ m := by dsimp only [m]; nlinarith
  have hqm_le : q ^ m ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (q ^ m)
  have hq0 : 0 < q := by omega
  have hS_n : n ≤ Smax := by dsimp only [Smax]; omega
  have hop0_bnd : BaseQOpBounded cap (baseQOpInit 0 0 0 0 0 0 false) :=
    baseQOpInit_zero_bounded hq hm_pos
  obtain ⟨hRootEnd, hRootFold, hRootInv⟩ :=
    runStackExec_root adj (by omega : 0 < k) rootAdd ℓ s t 0 1 r le_rfl (by omega) (by omega)
      (blocksOfRegs (baseQDecode q m hq0 (catReadNat cat B)))
  have hAllValid : ∀ ru ∈ (runStackExec k rootAdd ℓ s t 0 1 r (subtreeSteps k ℓ r + 1)
      ⟨[], true, false⟩).2, ru.srcBlk ≠ ru.dstBlk ∧ ru.srcBlk < r + 2 ∧ ru.dstBlk < r + 2 := by
    have htrace_eq : (runStackExec k rootAdd ℓ s t 0 1 r (subtreeSteps k ℓ r + 1)
        ⟨[], true, false⟩).2 = progTrace k rootAdd ℓ s t 0 1 r := by
      obtain ⟨hsub, _⟩ := runStackExec_subtree (by omega : 0 < k) rootAdd ℓ s t 0 1 r [] rfl
      have hlast : runStackExec k rootAdd ℓ s t 0 1 r 1 ⟨[], false, false⟩ =
          (⟨[], false, true⟩, []) := by
        rw [runStackExec_succ, stackExecStep_of_ascending _ _ _ _ _ _ _ _ rfl rfl]
        simp [runStackExec_zero]
      rw [runStackExec_add, hsub, hlast]; simp
    rw [htrace_eq]
    exact progTrace_valid rootAdd ℓ s t 0 1 r (by omega) (by omega) (by omega) le_rfl
      (fun idx _ => ⟨by omega, by omega⟩)
  set Nsteps := subtreeSteps k ℓ r + 1
  set initBlocks : ModBlockState (r + 2) n k q :=
    blocksOfRegs (baseQDecode q m hq0 (catReadNat cat B))
  have hchain : ∀ step ≤ Nsteps,
      let se := (runStackExec k rootAdd ℓ s t 0 1 r step ⟨[], true, false⟩).1
      let ops := (runStackExec k rootAdd ℓ s t 0 1 r step ⟨[], true, false⟩).2
      let stCur := ops.foldl (fun st ru => applyBaseOp adj (by omega) ru st) initBlocks
      ∃ (T : ℕ) (cur : ProgCur) (op : BaseQOpState),
        cur.1.1 ≤ ℓ ∧ cur.1.2.1 ≤ Smax ∧ cur.1.2.2.1 ≤ Smax ∧
        cur.1.2.2.2.1 ≤ r + 1 ∧ cur.1.2.2.2.2.1 ≤ r + 1 ∧ cur.1.2.2.2.2.2 ≤ r ∧
        BaseQOpBounded cap op ∧
        (∀ i < T,
          progPModDone (progPModRun edge (progPModInit n s t ℓ k q r blk B rootAdd) cat i).1 =
            false ∧
          progPModCatIdx (progPModRun edge (progPModInit n s t ℓ k q r blk B rootAdd) cat i).1 <
            B ∧
          ProgPModBounded Smax cap r k
            (progPModRun edge (progPModInit n s t ℓ k q r blk B rootAdd) cat i).1) ∧
        progPModRun edge (progPModInit n s t ℓ k q r blk B rootAdd) cat T =
          ((P, (((0, 0, 0), (se.descending, se.done)), cur),
            ((encodeFrames se.frames, []), op)),
            catWriteNat cat B (baseQEncode q m (regsOfBlocks hq0 hblk_pos stCur))) := by
    intro step hstep
    induction step with
    | zero =>
      refine ⟨0, ((ℓ, s, t, 0, 1, r), rootAdd), baseQOpInit 0 0 0 0 0 0 false,
        le_rfl, show s ≤ Smax by omega, show t ≤ Smax by omega,
        show 0 ≤ r + 1 by omega, show 1 ≤ r + 1 by omega, le_rfl, hop0_bnd,
        fun i hi => by omega, ?_⟩
      have hcat0 : catWriteNat cat B (baseQEncode q m (regsOfBlocks hq0 hblk_pos initBlocks)) =
          cat := by
        dsimp only [initBlocks]
        rw [regsOfBlocks_blocksOfRegs hq0 hblk_pos, baseQEncode_baseQDecode hq0 hx]
        exact catWriteNat_catReadNat cat B
      simp [runStackExec_zero, progPModRun_zero, progPModInit_eq, encodeFrames_nil, P, hcat0]
    | succ step ih =>
      obtain ⟨T, cur, op, hcL, hcI, hcJ, hcU, hcV, hcR, hop, hpreT, hrunT⟩ := ih (by omega)
      set se := (runStackExec k rootAdd ℓ s t 0 1 r step ⟨[], true, false⟩).1
      set ops := (runStackExec k rootAdd ℓ s t 0 1 r step ⟨[], true, false⟩).2
      set stCur := ops.foldl (fun st ru => applyBaseOp adj (by omega) ru st) initBlocks
      set catCur := catWriteNat cat B (baseQEncode q m (regsOfBlocks hq0 hblk_pos stCur))
      obtain ⟨hnd, hlen, hmid⟩ := hRootInv step (by omega)
      have hxCur_lt : baseQEncode q m (regsOfBlocks hq0 hblk_pos stCur) < q ^ m :=
        baseQEncode_lt hq0 _
      have hreadCur : catReadNat catCur B = baseQEncode q m (regsOfBlocks hq0 hblk_pos stCur) :=
        catReadNat_catWriteNat (lt_of_lt_of_le hxCur_lt hqm_le)
      have hdecCur : blocksOfRegs (baseQDecode q m hq0 (catReadNat catCur B)) = stCur := by
        rw [hreadCur, baseQDecode_baseQEncode_fun hq0, blocksOfRegs_regsOfBlocks hq0 hblk_pos]
      have hstep_split : runStackExec k rootAdd ℓ s t 0 1 r (step + 1) ⟨[], true, false⟩ =
          ((stackExecStep k rootAdd ℓ s t 0 1 r se).1,
            ops ++ (stackExecStep k rootAdd ℓ s t 0 1 r se).2.toList) := by
        rw [runStackExec_add]
        simp [runStackExec_succ, runStackExec_zero, se, ops]
      have hru_valid : ∀ ru ∈ (stackExecStep k rootAdd ℓ s t 0 1 r se).2.toList,
          ru.srcBlk ≠ ru.dstBlk ∧ ru.srcBlk < r + 2 ∧ ru.dstBlk < r + 2 := by
        intro ru hru
        apply hAllValid
        have hsub_all : runStackExec k rootAdd ℓ s t 0 1 r Nsteps ⟨[], true, false⟩ =
            ((runStackExec k rootAdd ℓ s t 0 1 r (Nsteps - (step + 1))
                (runStackExec k rootAdd ℓ s t 0 1 r (step + 1) ⟨[], true, false⟩).1).1,
              (runStackExec k rootAdd ℓ s t 0 1 r (step + 1) ⟨[], true, false⟩).2 ++
              (runStackExec k rootAdd ℓ s t 0 1 r (Nsteps - (step + 1))
                (runStackExec k rootAdd ℓ s t 0 1 r (step + 1) ⟨[], true, false⟩).1).2) := by
          conv_lhs => rw [show Nsteps = (step + 1) + (Nsteps - (step + 1)) by omega]
          exact runStackExec_add k rootAdd ℓ s t 0 1 r (step + 1) (Nsteps - (step + 1)) _
        rw [hsub_all, hstep_split]
        simp [hru]
      obtain ⟨Ts, cur', op', e1, e2, e3, e4, e5, e6, hop', hpreS, hrunS⟩ :=
        progPMod_sim_stack_step adj edge hedge hn hs ht hk hq rootAdd se cur op catCur
          hnd hlen hmid hcL hcI hcJ hcU hcV hcR hop (by rw [hreadCur]; exact hxCur_lt) hru_valid
      refine ⟨T + Ts, cur', op', e1, e2, e3, e4, e5, e6, hop', fun i hi => ?_, ?_⟩
      · rcases lt_or_ge i T with hlt | hge
        · exact hpreT i hlt
        · rw [show i = T + (i - T) by omega, progPModRun_add, hrunT]
          dsimp only; rw [hnd]
          exact hpreS (i - T) (by omega)
      · rw [progPModRun_add, hrunT]
        dsimp only; rw [hnd]
        rw [hrunS, hstep_split, List.foldl_append, hdecCur, catWriteNat_catWriteNat]
  obtain ⟨Ttot, curEnd, opEnd, e1, e2, e3, e4, e5, e6, hopEnd, hpreTot, hrunTot⟩ :=
    hchain Nsteps le_rfl
  rw [hRootEnd, hRootFold] at hrunTot
  refine ⟨Ttot, by rw [hrunTot]; rfl, fun i hi => ⟨(hpreTot i hi).1, (hpreTot i hi).2.1⟩,
    fun i hi => ?_, by rw [hrunTot]⟩
  · rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hpreTot i hlt).2.2
    · rw [hrunTot]
      exact progPMod_mkBnd hs ht hk rootAdd 0 0 0 false true curEnd.1.1 curEnd.1.2.1 curEnd.1.2.2.1
        curEnd.1.2.2.2.1 curEnd.1.2.2.2.2.1 curEnd.1.2.2.2.2.2 curEnd.2 (encodeFrames []) [] opEnd
        (by omega) (by omega) (by omega) e1 e2 e3 e4 e5 e6
        (by simp [encodeFrames_nil]) (by simp [encodeFrames_nil]) (by simp) hopEnd

end Papers.arxiv_2602_21088
