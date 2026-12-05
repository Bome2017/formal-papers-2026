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

public import Papers.arxiv_2607_01007.ColoredRangePreproc
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.IntervalCases

/-!
# Muthukrishnan's Colored Range Queries (Theorem 2 & Appendix A)

This module completes **Theorem 2** (`thm:muthukrishnan`, `main.tex:171–173`, Appendix A
`main.tex:374–385`) and its last-occurrence dual (`main.tex:185`), implementing the iterative
explicit-stack `O(1 + occ)` query program on top of `CRQRep` from `ColoredRangePreproc.lean`.

## Main definitions

* `Papers.arxiv_2607_01007.crqQueryCode`: iterative explicit-stack `O(1 + occ)` query program.

## Main results

* `Papers.arxiv_2607_01007.crqQueryCode_spec`: answers any `[l, r]` query in `O(1 + occ)`
  instructions with exact duplicate-free output matching `IsCRQTarget` and preserving `CRQRep`.
* `Papers.arxiv_2607_01007.thm_muthukrishnan`: **Theorem 2** (`O(n)` preprocessing time/space
  for `u ≤ c * n`, `O(1 + occ)` first-occurrence queries).
* `Papers.arxiv_2607_01007.crqLast_spec`: last-occurrence dual used by Lemma 2.
* `Papers.arxiv_2607_01007.thm_muthukrishnan_witness`: concrete joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM CRQReg

/-! ### Phase 2: Iterative `O(1 + occ)` Query with Explicit Stack -/

/-- Branch condition testing whether `cS1 = P[w]` (or `S[w]`) certifies that `w` is a target in
`[l, r]`: `P[w] < l + 1` (`isLast = false`) or `r < S[w]` (`isLast = true`). -/
@[expose]
def crqEmitCond (isLast : Bool) : Cond 34 :=
  if isLast then .lt cR cS1 else .lt cS1 cL1

/-- Body of the explicit-stack CRQ query loop (`≤ 120` instructions per iteration). -/
@[expose]
def crqQueryBodyCode (isLast : Bool) : Code .standard 34 :=
  (ram[
    cTop ← cTop - cOne;
    cS0 ← cStkL + cTop;
    cQL ← *cS0;
    cS0 ← cStkR + cTop;
    cQR ← *cS0
  ]).seq (((rmqQueryCode isLast).rename rmqEmbed).seq
  ((ram[
    cS0 ← cCb + cQW;
    cS1 ← *cS0
  ]).seq (Code.branch (crqEmitCond isLast)
    ((ram[
      cS0 ← cOut + cOcc;
      *cS0 ← cQW;
      cOcc ← cOcc + cOne
    ]).seq ((Code.branch (.lt cQL cQW)
      (ram[
        cS0 ← cStkL + cTop;
        *cS0 ← cQL;
        cS1 ← cQW - cOne;
        cS0 ← cStkR + cTop;
        *cS0 ← cS1;
        cTop ← cTop + cOne
      ])
      (ram[ cTop ← cTop ])).seq
    (Code.branch (.lt cQW cQR)
      (ram[
        cS1 ← cQW + cOne;
        cS0 ← cStkL + cTop;
        *cS0 ← cS1;
        cS0 ← cStkR + cTop;
        *cS0 ← cQR;
        cTop ← cTop + cOne
      ])
      (ram[ cTop ← cTop ]))))
    (ram[ cTop ← cTop ]))))

/-- Complete `O(1 + occ)` worst-case colored-range query program: given `CRQRep isLast A n cb`,
range `[cL, cR] ⊆ [0, n)`, and output buffer `cOut`, writes the `occ` duplicate-free target
indices into `[outBase, outBase + occ)` and returns `occ` in `cOcc`. -/
@[expose]
def crqQueryCode (isLast : Bool) : Code .standard 34 :=
  (ram[
    cOne ← #1;
    cZero ← #0;
    cL1 ← cL + cOne;
    cS0 ← #9;
    cS1 ← cS0 * cN;
    cS2 ← #7;
    cStkL ← cCb + cS1;
    cStkL ← cStkL + cS2;
    cStkR ← cStkL + cN;
    cQA ← cCb;
    cQN ← cN;
    cQWb ← cCb + cN;
    *cStkL ← cL;
    *cStkR ← cR;
    cTop ← #1;
    cOcc ← #0
  ]).seq (Code.loop (.lt cZero cTop) (crqQueryBodyCode isLast))

/-- Helper: pairwise disjoint nonempty subintervals of `[l, r]` have cardinality at most
`r - l + 1` (and their combined count with a disjoint set of emitted points is at most `r - l + 1`).
-/
private theorem card_disjoint_intervals_le {l r top occ : ℕ}
    {a b out : ℕ → ℕ}
    (hsub : ∀ p < top, l ≤ a p ∧ a p ≤ b p ∧ b p ≤ r)
    (hdisj : ∀ p q, p < top → q < top → p ≠ q → b p < a q ∨ b q < a p)
    (hout_in : ∀ k < occ, l ≤ out k ∧ out k ≤ r)
    (hout_inj : ∀ k₁ k₂, k₁ < occ → k₂ < occ → out k₁ = out k₂ → k₁ = k₂)
    (hout_disj : ∀ k < occ, ∀ p < top, out k < a p ∨ b p < out k) :
    top + occ ≤ r - l + 1 := by
  -- Map `k < occ` to `out k` and `p < top` to `a p`; all `top + occ` values lie in `Icc l r`
  -- and are pairwise distinct!
  let f : Fin (top + occ) → ℕ := fun idx ↦
    if h : idx.val < top then a idx.val else out (idx.val - top)
  have hmem : ∀ idx : Fin (top + occ), f idx ∈ Finset.Icc l r := by
    intro idx
    dsimp only [f]
    split_ifs with h
    · have := hsub idx.val h; exact Finset.mem_Icc.2 ⟨this.1, le_trans this.2.1 this.2.2⟩
    · have := hout_in (idx.val - top) (by omega); exact Finset.mem_Icc.2 this
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · by_contra hne
      have hne' : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      have hdi := hdisj i.val j.val hi hj hne'
      have hsi := hsub i.val hi
      have hsj := hsub j.val hj
      omega
    · have hdo := hout_disj (j.val - top) (by omega) i.val hi
      have hsi := hsub i.val hi
      omega
    · have hdo := hout_disj (i.val - top) (by omega) j.val hj
      have hsj := hsub j.val hj
      omega
    · have heq := hout_inj (i.val - top) (j.val - top) (by omega) (by omega) hij
      exact Fin.ext (by omega)
  have hcard : (Finset.univ.image f).card ≤ (Finset.Icc l r).card := by
    refine Finset.card_le_card (fun x hx ↦ ?_)
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.1 hx
    exact hmem idx
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Nat.card_Icc] at hcard
  omega

/-- Modifying only the scratch stack `[cb + 9*n + 7, cb + 11*n + 7)` and disjoint output buffer
`[outBase, outBase + n)` preserves `CRQRep`. -/
private theorem crqRep_of_modifies (isLast : Bool) {n cb outBase : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n)
    (hout_disj : ∀ a, (Block.mk outBase n).Owns a → ¬ (Block.mk cb (11 * n + 7)).Owns a)
    {mem mem' : ℕ → ℕ} (hrep : CRQRep isLast A n cb mem)
    (hmod : Modifies ((Block.mk (crqStkLAddr cb n) (2 * n)).footprint ∪
      (Block.mk outBase n).footprint) mem mem') :
    CRQRep isLast A n cb mem' := by
  have hro_not_mod : ∀ a, (Block.mk cb (9 * n + 7)).Owns a →
      a ∉ ((Block.mk (crqStkLAddr cb n) (2 * n)).footprint ∪
        (Block.mk outBase n).footprint) := by
    intro a ha hm
    simp only [Finset.mem_union, Block.mem_footprint] at hm
    rcases hm with h1 | h2
    · simp only [Block.Owns] at h1 ha; lia
    · exact hout_disj a h2 (by simp only [Block.Owns] at ha ⊢; lia)
  have hps_eq : ∀ i < n, mem' (crqPSAddr cb + i) = mem (crqPSAddr cb + i) := fun i hi ↦
    hmod _ (hro_not_mod _ (by simp only [Block.Owns]; lia))
  have hrmq_eq : ∀ a, (Block.mk (crqRmqAddr cb n) (rmqSpace n)).Owns a → mem' a = mem a :=
    fun a ha ↦ hmod a (hro_not_mod a (by simp only [Block.Owns] at ha ⊢; lia))
  refine ⟨fun i hi ↦ by
    rw [hps_eq i hi]; exact hrep.ps_ok i hi,
    ⟨by rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]; exact hrep.rmq_ok.hdr_b,
     by rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]; exact hrep.rmq_ok.hdr_twoB,
     by rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]; exact hrep.rmq_ok.hdr_m,
     by rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]; exact hrep.rmq_ok.hdr_L,
     fun v hv1 hv2 ↦ by
       have := rmqTwoB_le hn
       rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]
       exact hrep.rmq_ok.lsb_ok v hv1 hv2,
     fun k hk1 hk2 ↦ by
       have := rmqM_le hn
       rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]
       exact hrep.rmq_ok.log_ok k hk1 hk2,
     fun r' hr' ↦ by
       have hmeq : mem' (rmqMaskAddr (crqRmqAddr cb n) n + r') =
           mem (rmqMaskAddr (crqRmqAddr cb n) n + r') :=
         hrmq_eq _ (by simp only [Block.Owns]; lia)
       have ⟨h1, h2⟩ := hrep.rmq_ok.mask_ok r' hr'
       dsimp only
       rw [hmeq]
       refine ⟨h1, fun offL hoffL ↦ ?_⟩
       have ⟨hp, hd⟩ := h2 offL hoffL
       refine ⟨hp, fun d hlsb ↦ ?_⟩
       have ⟨hle, hopt⟩ := hd d hlsb
       refine ⟨hle, fun t ht1 ht2 ↦ ?_⟩
       have hidx_lt : r' / rmqB n * rmqB n + offL + d < n := by
         have hdm : r' / rmqB n * rmqB n + r' % rmqB n = r' := by
           rw [Nat.mul_comm]; exact Nat.div_add_mod r' (rmqB n)
         omega
       rw [hps_eq _ hidx_lt, hps_eq t (by omega)]
       exact hopt t ht1 ht2,
     fun k hk j hj ↦ by
       have hmL := rmqM_mul_L_lt hn
       have hkm : k * rmqM n + j < rmqM n * rmqL n := by
         have h1 : (k + 1) * rmqM n ≤ rmqL n * rmqM n := Nat.mul_le_mul_right _ (by lia)
         rw [Nat.add_mul, one_mul] at h1
         have : j < rmqM n := by have := Nat.two_pow_pos k; lia
         have hcomm : rmqL n * rmqM n = rmqM n * rmqL n := Nat.mul_comm _ _
         lia
       have hmeq : mem' (rmqStAddr (crqRmqAddr cb n) n + k * rmqM n + j) =
           mem (rmqStAddr (crqRmqAddr cb n) n + k * rmqM n + j) :=
         hrmq_eq _ (by simp only [Block.Owns]; lia)
       rw [hmeq]
       have ⟨h1, h2, h3⟩ := hrep.rmq_ok.st_ok k hk j hj
       refine ⟨h1, h2, fun t ht1 ht2 ↦ ?_⟩
       have hidx_lt : mem (rmqStAddr (crqRmqAddr cb n) n + k * rmqM n + j) < n :=
         lt_of_lt_of_le h2 (Nat.min_le_left _ _)
       have ht_lt : t < n := lt_of_lt_of_le ht2 (Nat.min_le_left _ _)
       rw [hps_eq _ hidx_lt, hps_eq t ht_lt]
       exact h3 t ht1 ht2⟩⟩

/-- Loop invariant for the explicit-stack `O(1 + occ)` colored-range query loop. -/
private def CRQQueryInv (isLast : Bool) (A : ℕ → ℕ) (n cb l r outBase : ℕ)
    (initMem : ℕ → ℕ) (s : Data 34) : Prop :=
  let top := s.regs cTop
  let kOcc := s.regs cOcc
  s.regs cN = n ∧ s.regs cCb = cb ∧ s.regs cL = l ∧ s.regs cR = r ∧ s.regs cOut = outBase ∧
  s.regs cOne = 1 ∧ s.regs cZero = 0 ∧ s.regs cL1 = l + 1 ∧
  s.regs cStkL = crqStkLAddr cb n ∧ s.regs cStkR = crqStkRAddr cb n ∧
  s.regs cQA = cb ∧ s.regs cQN = n ∧ s.regs cQWb = crqRmqAddr cb n ∧
  (∀ p < top, l ≤ s.mem (crqStkLAddr cb n + p) ∧
    s.mem (crqStkLAddr cb n + p) ≤ s.mem (crqStkRAddr cb n + p) ∧
    s.mem (crqStkRAddr cb n + p) ≤ r) ∧
  (∀ p q, p < top → q < top → p ≠ q →
    s.mem (crqStkRAddr cb n + p) < s.mem (crqStkLAddr cb n + q) ∨
    s.mem (crqStkRAddr cb n + q) < s.mem (crqStkLAddr cb n + p)) ∧
  (∀ k < kOcc, IsCRQTarget isLast A l r (s.mem (outBase + k))) ∧
  (∀ k₁ k₂, k₁ < kOcc → k₂ < kOcc → s.mem (outBase + k₁) = s.mem (outBase + k₂) → k₁ = k₂) ∧
  (∀ k < kOcc, ∀ p < top,
    s.mem (outBase + k) < s.mem (crqStkLAddr cb n + p) ∨
    s.mem (crqStkRAddr cb n + p) < s.mem (outBase + k)) ∧
  (∀ w', IsCRQTarget isLast A l r w' →
    (∃ k < kOcc, s.mem (outBase + k) = w') ∨
    (∃ p < top, s.mem (crqStkLAddr cb n + p) ≤ w' ∧ w' ≤ s.mem (crqStkRAddr cb n + p))) ∧
  Modifies ((Block.mk (crqStkLAddr cb n) (2 * n)).footprint ∪
    (Block.mk outBase n).footprint) initMem s.mem

private theorem crqQueryInv_occ_le {isLast : Bool} {A : ℕ → ℕ} {n cb l r outBase : ℕ}
    {initMem : ℕ → ℕ} {s : Data 34} (hs : CRQQueryInv isLast A n cb l r outBase initMem s) :
    s.regs cOcc ≤ (crqTargets isLast A l r).card := by
  have hmem : ∀ idx : Fin (s.regs cOcc), s.mem (outBase + idx.val) ∈ crqTargets isLast A l r :=
    fun idx ↦ mem_crqTargets.2 (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx.val idx.isLt)
  have hinj : Function.Injective (fun idx : Fin (s.regs cOcc) ↦ s.mem (outBase + idx.val)) :=
    fun i j hij ↦ Fin.ext (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i.val j.val i.isLt j.isLt hij)
  have hc : (Finset.univ.image (fun idx : Fin (s.regs cOcc) ↦ s.mem (outBase + idx.val))).card ≤
      (crqTargets isLast A l r).card := by
    refine Finset.card_le_card (fun v hv ↦ ?_)
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.1 hv
    exact hmem idx
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc
  exact hc

/-- Helper spec for popping the top interval `(a, b)` from the query stack. -/
private theorem crqPop_spec {n u w cb top : ℕ} (hfitC : Fits w (cb + 11 * n + u + 7))
    (hpos : 0 < top) (htop : top ≤ n) {s : Data 34}
    (hOne : s.regs cOne = 1) (hStkL : s.regs cStkL = crqStkLAddr cb n)
    (hStkR : s.regs cStkR = crqStkRAddr cb n) (hTop : s.regs cTop = top) :
    let popCode : Code .standard 34 :=
      ram[ cTop ← cTop - cOne; cS0 ← cStkL + cTop; cQL ← *cS0; cS0 ← cStkR + cTop; cQR ← *cS0 ]
    ∃ u₁, ExecWithin w popCode s u₁ 5 ∧ u₁.mem = s.mem ∧
      (∀ reg : Fin 34, reg ≠ cTop → reg ≠ cS0 → reg ≠ cQL → reg ≠ cQR →
        u₁.regs reg = s.regs reg) ∧
      u₁.regs cTop = top - 1 ∧
      u₁.regs cQL = s.mem (crqStkLAddr cb n + (top - 1)) ∧
      u₁.regs cQR = s.mem (crqStkRAddr cb n + (top - 1)) := by
      refine WP.exists_execWithin (by
    wram_exec [hOne, hStkL, hStkR, hTop]
    · refine ⟨rfl, fun reg h1 h2 h3 h4 ↦ ?_, by
      wram_simp, by wram_simp, by wram_simp⟩
      wram_simp [h1, h2, h3, h4]
    all_goals exact hfitC.of_le (by lia))

/-- Helper spec for loading `PS[wIdx]` into `cS1`. -/
private theorem crqLoadPS_spec {n u w cb wIdx : ℕ} (hfitC : Fits w (cb + 11 * n + u + 7))
    (hw : wIdx < n) {u₂ : Data 34} (hCb : u₂.regs cCb = cb) (hQW : u₂.regs cQW = wIdx) :
    ∃ u₃, ExecWithin w (ram[ cS0 ← cCb + cQW; cS1 ← *cS0 ]) u₂ u₃ 2 ∧ u₃.mem = u₂.mem ∧
      (∀ reg : Fin 34, reg ≠ cS0 → reg ≠ cS1 → u₃.regs reg = u₂.regs reg) ∧
      u₃.regs cS1 = u₂.mem (crqPSAddr cb + wIdx) := by
  have _ := hfitC
  refine WP.exists_execWithin (by
    wram_exec [hCb, hQW]
    refine ⟨rfl, fun reg h1 h2 ↦ ?_, by wram_simp [crqPSAddr]⟩
    wram_simp [h1, h2])

/-- Helper spec for emitting `wIdx` into `out[kOcc]` and incrementing `cOcc`. -/
private theorem crqEmit_spec {n w outBase kOcc wIdx : ℕ}
    (hfitOut : Fits w (outBase + n))
    (hk : kOcc < n) {u₃ : Data 34} (hOut : u₃.regs cOut = outBase)
    (hOcc : u₃.regs cOcc = kOcc) (hOne : u₃.regs cOne = 1) (hQW : u₃.regs cQW = wIdx) :
    ∃ u₄, ExecWithin w (ram[ cS0 ← cOut + cOcc; *cS0 ← cQW; cOcc ← cOcc + cOne ]) u₃ u₄ 3 ∧
      (∀ reg : Fin 34, reg ≠ cS0 → reg ≠ cOcc → u₄.regs reg = u₃.regs reg) ∧
      u₄.regs cOcc = kOcc + 1 ∧
      u₄.mem = Function.update u₃.mem (outBase + kOcc) wIdx := by
  refine WP.exists_execWithin (by
    wram_exec [hOut, hOcc, hOne, hQW]
    refine ⟨fun reg h1 h2 ↦ ?_, by wram_simp, by wram_simp⟩
    wram_simp [h1, h2])

/-- Helper spec for pushing `[a, wIdx - 1]` onto the query stack when `a < wIdx`. -/
private theorem crqPushL_spec {n u w cb a wIdx top : ℕ}
    (hfitC : Fits w (cb + 11 * n + u + 7))
    (hpos : 0 < top) (htop : top ≤ n) (hw_lt : wIdx < n)
    {u₄ : Data 34} (hStkL : u₄.regs cStkL = crqStkLAddr cb n)
    (hStkR : u₄.regs cStkR = crqStkRAddr cb n)
    (hTop : u₄.regs cTop = top - 1) (hQL : u₄.regs cQL = a)
    (hQW : u₄.regs cQW = wIdx) (hOne : u₄.regs cOne = 1) :
    let pushL : Code .standard 34 :=
      Code.branch (.lt cQL cQW)
        (ram[ cS0 ← cStkL + cTop; *cS0 ← cQL; cS1 ← cQW - cOne;
              cS0 ← cStkR + cTop; *cS0 ← cS1; cTop ← cTop + cOne ])
        (ram[ cTop ← cTop ])
    let top₁ := if a < wIdx then top else top - 1
    ∃ u₅, ExecWithin w pushL u₄ u₅ 8 ∧
      (∀ reg : Fin 34, reg ≠ cS0 → reg ≠ cS1 → reg ≠ cTop → u₅.regs reg = u₄.regs reg) ∧
      u₅.regs cTop = top₁ ∧
      (∀ addr, addr ≠ crqStkLAddr cb n + (top - 1) → addr ≠ crqStkRAddr cb n + (top - 1) →
        u₅.mem addr = u₄.mem addr) ∧
      (a < wIdx → u₅.mem (crqStkLAddr cb n + (top - 1)) = a ∧
        u₅.mem (crqStkRAddr cb n + (top - 1)) = wIdx - 1) ∧
      (¬ a < wIdx → u₅.mem = u₄.mem) := by
  intro pushL top₁
  by_cases hL_lt : a < wIdx
  · have hcL : (Cond.lt cQL cQW).Holds u₄ := by
      change u₄.regs cQL < u₄.regs cQW; rw [hQL, hQW]; exact hL_lt
    obtain ⟨u₅, hu₅, hu₅_reg, hu₅_top, hu₅_mem⟩ :
        ∃ z, ExecWithin w (ram[ cS0 ← cStkL + cTop; *cS0 ← cQL; cS1 ← cQW - cOne;
              cS0 ← cStkR + cTop; *cS0 ← cS1; cTop ← cTop + cOne ]) u₄ z 6 ∧
          (∀ reg : Fin 34, reg ≠ cS0 → reg ≠ cS1 → reg ≠ cTop → z.regs reg = u₄.regs reg) ∧
          z.regs cTop = top ∧
          z.mem = Function.update (Function.update u₄.mem
            (crqStkLAddr cb n + (top - 1)) a) (crqStkRAddr cb n + (top - 1)) (wIdx - 1) := by
        refine WP.exists_execWithin (by
        wram_exec [hStkL, hStkR, hTop, hQL, hQW, hOne]
        · refine ⟨fun reg h1 h2 h3 ↦ ?_, by
          wram_simp; lia, by wram_simp⟩
          wram_simp [h1, h2, h3]
        all_goals exact hfitC.of_le (by lia))
    refine ⟨u₅, (ExecWithin.branch_pos hcL hu₅).mono (by omega), hu₅_reg,
      by simp only [top₁, hL_lt, ↓reduceIte]; exact hu₅_top,
      fun addr h1 h2 ↦ by
      rw [hu₅_mem, Function.update_of_ne h2, Function.update_of_ne h1],
      fun _ ↦ by
        rw [hu₅_mem]
        exact ⟨by rw [Function.update_of_ne (by lia),
          Function.update_self], Function.update_self _ _ _⟩,
      fun h ↦ absurd hL_lt h⟩
  · have hcL : ¬ (Cond.lt cQL cQW).Holds u₄ := by
      change ¬ u₄.regs cQL < u₄.regs cQW; rw [hQL, hQW]; exact hL_lt
    have hcp : ExecWithin (B := .standard) w (ram[ cTop ← cTop ]) u₄
        (u₄.set cTop (top - 1)) 1 := by
      have h := ExecWithin.copy (B := .standard) (w := w) (d := cTop) (s := cTop) (x := u₄)
      rwa [hTop] at h
    exact ⟨u₄.set cTop (top - 1), (ExecWithin.branch_neg hcL hcp).mono (by omega),
      fun reg _ _ h3 ↦ Data.set_regs_of_ne h3 _,
      by simp only [top₁, hL_lt, ↓reduceIte]; wram_simp,
      fun _ _ _ ↦ rfl, fun h ↦ absurd h hL_lt, fun _ ↦ rfl⟩

/-- Helper spec for pushing `[wIdx + 1, b]` onto the query stack when `wIdx < b`. -/
private theorem crqPushR_spec {n u w cb wIdx b top₁ : ℕ}
    (hfitC : Fits w (cb + 11 * n + u + 7))
    (hb_lt : b < n) (htop₁_lt : wIdx < b → top₁ < n)
    {u₅ : Data 34} (hStkL : u₅.regs cStkL = crqStkLAddr cb n)
    (hStkR : u₅.regs cStkR = crqStkRAddr cb n)
    (hTop : u₅.regs cTop = top₁) (hQW : u₅.regs cQW = wIdx)
    (hQR : u₅.regs cQR = b) (hOne : u₅.regs cOne = 1) :
    let pushR : Code .standard 34 :=
      Code.branch (.lt cQW cQR)
        (ram[ cS1 ← cQW + cOne; cS0 ← cStkL + cTop; *cS0 ← cS1;
              cS0 ← cStkR + cTop; *cS0 ← cQR; cTop ← cTop + cOne ])
        (ram[ cTop ← cTop ])
    let top₂ := if wIdx < b then top₁ + 1 else top₁
    ∃ u₆, ExecWithin w pushR u₅ u₆ 8 ∧
      (∀ reg : Fin 34, reg ≠ cS0 → reg ≠ cS1 → reg ≠ cTop → u₆.regs reg = u₅.regs reg) ∧
      u₆.regs cTop = top₂ ∧
      (∀ addr, addr ≠ crqStkLAddr cb n + top₁ → addr ≠ crqStkRAddr cb n + top₁ →
        u₆.mem addr = u₅.mem addr) ∧
      (wIdx < b → u₆.mem (crqStkLAddr cb n + top₁) = wIdx + 1 ∧
        u₆.mem (crqStkRAddr cb n + top₁) = b) ∧
      (¬ wIdx < b → u₆.mem = u₅.mem) := by
  intro pushR top₂
  by_cases hR_lt : wIdx < b
  · have htop₁_n : top₁ < n := htop₁_lt hR_lt
    have hcR : (Cond.lt cQW cQR).Holds u₅ := by
      change u₅.regs cQW < u₅.regs cQR; rw [hQW, hQR]; exact hR_lt
    obtain ⟨u₆, hu₆, hu₆_reg, hu₆_top, hu₆_mem⟩ :
        ∃ z, ExecWithin w (ram[ cS1 ← cQW + cOne; cS0 ← cStkL + cTop; *cS0 ← cS1;
              cS0 ← cStkR + cTop; *cS0 ← cQR; cTop ← cTop + cOne ]) u₅ z 6 ∧
          (∀ reg : Fin 34, reg ≠ cS0 → reg ≠ cS1 → reg ≠ cTop → z.regs reg = u₅.regs reg) ∧
          z.regs cTop = top₁ + 1 ∧
          z.mem = Function.update (Function.update u₅.mem
            (crqStkLAddr cb n + top₁) (wIdx + 1)) (crqStkRAddr cb n + top₁) b := by
        refine WP.exists_execWithin (by
        wram_exec [hStkL, hStkR, hTop, hQW, hQR, hOne]
        · refine ⟨fun reg h1 h2 h3 ↦ ?_, by
          wram_simp, by wram_simp⟩
          wram_simp [h1, h2, h3]
        all_goals exact hfitC.of_le (by lia))
    refine ⟨u₆, (ExecWithin.branch_pos hcR hu₆).mono (by omega), hu₆_reg,
      by simp only [top₂, hR_lt, ↓reduceIte]; exact hu₆_top,
      fun addr h1 h2 ↦ by
      rw [hu₆_mem, Function.update_of_ne h2, Function.update_of_ne h1],
      fun _ ↦ by
        rw [hu₆_mem]
        exact ⟨by rw [Function.update_of_ne (by lia),
          Function.update_self], Function.update_self _ _ _⟩,
      fun h ↦ absurd hR_lt h⟩
  · have hcR : ¬ (Cond.lt cQW cQR).Holds u₅ := by
      change ¬ u₅.regs cQW < u₅.regs cQR; rw [hQW, hQR]; exact hR_lt
    have hcp : ExecWithin (B := .standard) w (ram[ cTop ← cTop ]) u₅
        (u₅.set cTop top₁) 1 := by
      have h := ExecWithin.copy (B := .standard) (w := w) (d := cTop) (s := cTop) (x := u₅)
      rwa [hTop] at h
    exact ⟨u₅.set cTop top₁, (ExecWithin.branch_neg hcR hcp).mono (by omega),
      fun reg _ _ h3 ↦ Data.set_regs_of_ne h3 _,
      by simp only [top₂, hR_lt, ↓reduceIte]; wram_simp,
      fun _ _ _ ↦ rfl, fun h ↦ absurd h hR_lt, fun _ ↦ rfl⟩

/-- Combinatorial bounds on emitting a new target `wIdx ∈ [a, b]` from the top stack interval:
`kOcc < (crqTargets isLast A l r).card`, and if both subintervals are non-empty then `top + 1 ≤ n`.
-/
private theorem crqQueryInv_emit_bounds (isLast : Bool) {n cb l r outBase wIdx : ℕ}
    {A initMem : ℕ → ℕ} (hr : r < n) {s : Data 34}
    (hs : CRQQueryInv isLast A n cb l r outBase initMem s)
    (htop_pos : 0 < s.regs cTop)
    (hw_lo : s.mem (crqStkLAddr cb n + (s.regs cTop - 1)) ≤ wIdx)
    (hw_hi : wIdx ≤ s.mem (crqStkRAddr cb n + (s.regs cTop - 1)))
    (hw_target : IsCRQTarget isLast A l r wIdx) :
    (∀ k < s.regs cOcc, s.mem (outBase + k) ≠ wIdx) ∧
    s.regs cOcc < (crqTargets isLast A l r).card ∧
    (s.mem (crqStkLAddr cb n + (s.regs cTop - 1)) < wIdx →
      wIdx < s.mem (crqStkRAddr cb n + (s.regs cTop - 1)) → s.regs cTop + 1 ≤ n) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsub, hdisj, hout_ok, hout_inj,
    hout_disj_stk, _, _⟩ := hs
  set top := s.regs cTop
  set kOcc := s.regs cOcc
  set a := s.mem (crqStkLAddr cb n + (top - 1))
  set b := s.mem (crqStkRAddr cb n + (top - 1))
  have hab := hsub (top - 1) (by lia)
  have hw_new : ∀ k < kOcc, s.mem (outBase + k) ≠ wIdx := fun k hk heq ↦ by
    have hdo := hout_disj_stk k hk (top - 1) (by lia)
    rw [heq] at hdo; lia
  refine ⟨hw_new, ?_, ?_⟩
  · let f : Fin (kOcc + 1) → ℕ := fun idx ↦
      if h : idx.val < kOcc then s.mem (outBase + idx.val) else wIdx
    have hmem : ∀ idx, f idx ∈ crqTargets isLast A l r := fun idx ↦ by
      dsimp only [f]; split_ifs with h
      · exact mem_crqTargets.2 (hout_ok idx.val h)
      · exact mem_crqTargets.2 hw_target
    have hinj : Function.Injective f := fun i j hij ↦ by
      dsimp only [f] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (hout_inj i.val j.val hi hj hij)
      · exact absurd hij (hw_new i.val hi)
      · exact absurd hij.symm (hw_new j.val hj)
      · exact Fin.ext (by omega)
    have hc : (Finset.univ.image f).card ≤ (crqTargets isLast A l r).card := by
      refine Finset.card_le_card (fun v hv ↦ ?_)
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.1 hv; exact hmem idx
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc
    exact hc
  · intro h1 h2
    let a' : ℕ → ℕ := fun p ↦ if p < top - 1 then s.mem (crqStkLAddr cb n + p)
      else if p = top - 1 then a else wIdx + 1
    let b' : ℕ → ℕ := fun p ↦ if p < top - 1 then s.mem (crqStkRAddr cb n + p)
      else if p = top - 1 then wIdx - 1 else b
    let out' : ℕ → ℕ := fun k ↦ if k < kOcc then s.mem (outBase + k) else wIdx
    have hcb := card_disjoint_intervals_le (l := l) (r := r) (top := top + 1) (occ := kOcc + 1)
      (a := a') (b := b') (out := out')
      (fun p hp ↦ by
        dsimp only [a', b']; split_ifs with hp1 hp2
        · exact hsub p (by omega)
        · omega
        · omega)
      (fun p q hp hq hne ↦ by
        dsimp only [a', b']
        by_cases hp1 : p < top - 1 <;> by_cases hq1 : q < top - 1
        · simp only [hp1, hq1, ↓reduceIte]; exact hdisj p q (by lia) (by lia) hne
        · simp only [hp1, hq1, ↓reduceIte]
          have hd := hdisj p (top - 1) (by lia) (by lia) (by lia)
          split_ifs <;> omega
        · simp only [hp1, hq1, ↓reduceIte]
          have hd := hdisj (top - 1) q (by lia) (by lia) (by lia)
          split_ifs <;> omega
        · simp only [hp1, hq1, ↓reduceIte]; split_ifs <;> omega)
      (fun k hk ↦ by
        dsimp only [out']; split_ifs with hk1
        · exact ⟨(hout_ok k hk1).1, (hout_ok k hk1).2.1⟩
        · exact ⟨hw_target.1, hw_target.2.1⟩)
      (fun k₁ k₂ hk₁ hk₂ heq ↦ by
        dsimp only [out'] at heq
        split_ifs at heq with h1' h2' h2'
        · exact hout_inj k₁ k₂ h1' h2' heq
        · exact absurd heq (hw_new k₁ h1')
        · exact absurd heq.symm (hw_new k₂ h2')
        · omega)
      (fun k hk p hp ↦ by
        dsimp only [out', a', b']
        by_cases hk1 : k < kOcc <;> by_cases hp1 : p < top - 1
        · simp only [hk1, hp1, ↓reduceIte]; exact hout_disj_stk k hk1 p (by omega)
        · simp only [hk1, hp1, ↓reduceIte]
          have hd := hout_disj_stk k hk1 (top - 1) (by omega)
          split_ifs <;> omega
        · simp only [hk1, hp1, ↓reduceIte]
          have hd := hdisj p (top - 1) (by lia) (by lia) (by lia)
          omega
        · simp only [hk1, hp1, ↓reduceIte]; split_ifs <;> omega)
    omega

/-- Pure memory/stack restoration for `CRQQueryInv` after emitting `wIdx` and pushing non-empty
subintervals `[a, wIdx - 1]` and `[wIdx + 1, b]`. -/
private theorem crqQueryInv_emit_restore (isLast : Bool) {n cb l r outBase wIdx : ℕ}
    {A initMem : ℕ → ℕ} {s u₆ : Data 34}
    (hs : CRQQueryInv isLast A n cb l r outBase initMem s)
    (htop_pos : 0 < s.regs cTop)
    (hw_lo : s.mem (crqStkLAddr cb n + (s.regs cTop - 1)) ≤ wIdx)
    (hw_hi : wIdx ≤ s.mem (crqStkRAddr cb n + (s.regs cTop - 1)))
    (hw_target : IsCRQTarget isLast A l r wIdx)
    (hw_new : ∀ k < s.regs cOcc, s.mem (outBase + k) ≠ wIdx)
    (hu₆_low : ∀ reg : Fin 34, reg.val < 14 → reg ≠ cTop → reg ≠ cOcc → u₆.regs reg = s.regs reg)
    (hu₆_qa : u₆.regs cQA = cb) (hu₆_qn : u₆.regs cQN = n)
    (hu₆_qwb : u₆.regs cQWb = crqRmqAddr cb n)
    (hu₆_occ : u₆.regs cOcc = s.regs cOcc + 1)
    (hu₆_top : u₆.regs cTop =
      (if wIdx < s.mem (crqStkRAddr cb n + (s.regs cTop - 1))
        then (if s.mem (crqStkLAddr cb n + (s.regs cTop - 1)) < wIdx
              then s.regs cTop else s.regs cTop - 1) + 1
        else if s.mem (crqStkLAddr cb n + (s.regs cTop - 1)) < wIdx
             then s.regs cTop else s.regs cTop - 1))
    (hstk_cases :
      let top := s.regs cTop
      let a := s.mem (crqStkLAddr cb n + (top - 1))
      let b := s.mem (crqStkRAddr cb n + (top - 1))
      let top₁ := if a < wIdx then top else top - 1
      let top₂ := if wIdx < b then top₁ + 1 else top₁
      ∀ p < top₂,
        (p < top - 1 ∧ u₆.mem (crqStkLAddr cb n + p) = s.mem (crqStkLAddr cb n + p) ∧
          u₆.mem (crqStkRAddr cb n + p) = s.mem (crqStkRAddr cb n + p)) ∨
        (a < wIdx ∧ p = top - 1 ∧ u₆.mem (crqStkLAddr cb n + p) = a ∧
          u₆.mem (crqStkRAddr cb n + p) = wIdx - 1) ∨
        (wIdx < b ∧ p = top₁ ∧ u₆.mem (crqStkLAddr cb n + p) = wIdx + 1 ∧
          u₆.mem (crqStkRAddr cb n + p) = b))
    (hout_u6 : ∀ k < s.regs cOcc + 1,
      u₆.mem (outBase + k) = if k = s.regs cOcc then wIdx else s.mem (outBase + k))
    (hu₆_mod : Modifies ((Block.mk (crqStkLAddr cb n) (2 * n)).footprint ∪
      (Block.mk outBase n).footprint) initMem u₆.mem) :
    CRQQueryInv isLast A n cb l r outBase initMem u₆ := by
  have ⟨srN, srCb, srL, srR, srOut, sr1, sr0, srL1, srStkL, srStkR, _, _, _,
    hsub, hdisj, hout_ok, hout_inj, hout_disj_stk, hcov, _⟩ := hs
  set top := s.regs cTop
  set kOcc := s.regs cOcc
  set a := s.mem (crqStkLAddr cb n + (top - 1))
  set b := s.mem (crqStkRAddr cb n + (top - 1))
  set top₁ := if a < wIdx then top else top - 1
  set top₂ := if wIdx < b then top₁ + 1 else top₁
  have hab := hsub (top - 1) (by lia)
  refine ⟨by rw [hu₆_low cN (by decide) (by decide) (by decide), srN],
    by rw [hu₆_low cCb (by decide) (by decide) (by decide), srCb],
    by rw [hu₆_low cL (by decide) (by decide) (by decide), srL],
    by rw [hu₆_low cR (by decide) (by decide) (by decide), srR],
    by rw [hu₆_low cOut (by decide) (by decide) (by decide), srOut],
    by rw [hu₆_low cOne (by decide) (by decide) (by decide), sr1],
    by rw [hu₆_low cZero (by decide) (by decide) (by decide), sr0],
    by rw [hu₆_low cL1 (by decide) (by decide) (by decide), srL1],
    by rw [hu₆_low cStkL (by decide) (by decide) (by decide), srStkL],
    by rw [hu₆_low cStkR (by decide) (by decide) (by decide), srStkR],
    hu₆_qa, hu₆_qn, hu₆_qwb, ?_, ?_, ?_, ?_, ?_, ?_, hu₆_mod⟩
  · intro p hp; rw [hu₆_top] at hp
    rcases hstk_cases p hp with ⟨hp1, hL, hR⟩ | ⟨hLt, _, hL, hR⟩ | ⟨hRt, _, hL, hR⟩
    · rw [hL, hR]; exact hsub p (by omega)
    · rw [hL, hR]; omega
    · rw [hL, hR]; omega
  · intro p q hp hq hne; rw [hu₆_top] at hp hq
    rcases hstk_cases p hp with
      ⟨hp1, hLp, hRp⟩ | ⟨hLtp, hpeq, hLp, hRp⟩ | ⟨hRtp, hpeq, hLp, hRp⟩ <;>
    rcases hstk_cases q hq with
      ⟨hq1, hLq, hRq⟩ | ⟨hLtq, hqeq, hLq, hRq⟩ | ⟨hRtq, hqeq, hLq, hRq⟩
    · rw [hLp, hRp, hLq, hRq]; exact hdisj p q (by lia) (by lia) hne
    · rw [hLp, hRp, hLq, hRq]
      have := hdisj p (top - 1) (by lia) (by lia) (by lia); lia
    · rw [hLp, hRp, hLq, hRq]
      have := hdisj p (top - 1) (by lia) (by lia) (by lia); lia
    · rw [hLp, hRp, hLq, hRq]
      have := hdisj (top - 1) q (by lia) (by lia) (by lia); lia
    · omega
    · rw [hLp, hRp, hLq, hRq]; omega
    · rw [hLp, hRp, hLq, hRq]
      have := hdisj (top - 1) q (by lia) (by lia) (by lia); lia
    · rw [hLp, hRp, hLq, hRq]; omega
    · omega
  · intro k hk; rw [hu₆_occ] at hk; rw [hout_u6 k hk]
    split_ifs with hkeq
    · exact hw_target
    · exact hout_ok k (by omega)
  · intro k₁ k₂ hk₁ hk₂ heq; rw [hu₆_occ] at hk₁ hk₂
    rw [hout_u6 k₁ hk₁, hout_u6 k₂ hk₂] at heq
    split_ifs at heq with h1 h2 h2
    · omega
    · exact absurd heq.symm (hw_new k₂ (by omega))
    · exact absurd heq (hw_new k₁ (by omega))
    · exact hout_inj k₁ k₂ (by omega) (by omega) heq
  · intro k hk p hp; rw [hu₆_occ] at hk; rw [hu₆_top] at hp; rw [hout_u6 k hk]
    rcases hstk_cases p hp with ⟨hp1, hLp, hRp⟩ | ⟨hLtp, _, hLp, hRp⟩ | ⟨hRtp, _, hLp, hRp⟩
    · rw [hLp, hRp]; split_ifs with hkeq
      · have := hdisj (top - 1) p (by lia) (by lia) (by lia); lia
      · exact hout_disj_stk k (by omega) p (by omega)
    · rw [hLp, hRp]; split_ifs with hkeq
      · omega
      · have := hout_disj_stk k (by omega) (top - 1) (by omega); omega
    · rw [hLp, hRp]; split_ifs with hkeq
      · omega
      · have := hout_disj_stk k (by omega) (top - 1) (by omega); omega
  · intro w' hw'
    rw [hu₆_occ, hu₆_top]
    rcases hcov w' hw' with ⟨k, hk, hkeq⟩ | ⟨p, hp, hlo, hhi⟩
    · refine Or.inl ⟨k, by
      omega, ?_⟩
      rw [hout_u6 k (by omega)]; simp only [show k ≠ kOcc by omega, ↓reduceIte]; exact hkeq
    · by_cases hptop : p < top - 1
      · have hp_t2 : p < top₂ := by
          dsimp only [top₂, top₁]; split_ifs <;> omega
        rcases hstk_cases p hp_t2 with ⟨_, h1, h2⟩ | ⟨_, hpeq, _, _⟩ | ⟨_, hpeq, _, _⟩
        · exact Or.inr ⟨p, hp_t2, by
        rw [h1]; exact hlo, by rw [h2]; exact hhi⟩
        · omega
        · change p = top₁ at hpeq
          have : top - 1 ≤ top₁ := by dsimp only [top₁]; split_ifs <;> omega
          omega
      · have hpeq : p = top - 1 := by
          omega
        subst hpeq
        by_cases hw'eq : w' = wIdx
        · exact Or.inl ⟨kOcc, by
        omega, by rw [hout_u6 kOcc (by omega)]; simp [hw'eq]⟩
        · rcases lt_or_gt_of_ne hw'eq with hlt | hgt
          · have hL_lt : a < wIdx := by
              omega
            have ht_t2 : top - 1 < top₂ := by
              dsimp only [top₂, top₁]; simp only [hL_lt, ↓reduceIte]; split_ifs <;> omega
            rcases hstk_cases (top - 1) ht_t2 with
              ⟨h1, _, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h1, _, _⟩
            · omega
            · exact Or.inr ⟨top - 1, ht_t2, by
            rw [h1]; exact hlo, by rw [h2]; omega⟩
            · change top - 1 = top₁ at h1
              have : top₁ = top := by simp only [top₁, hL_lt, ↓reduceIte]
              omega
          · have hR_lt : wIdx < b := by
              omega
            have ht_t2 : top₁ < top₂ := by simp only [top₂, hR_lt, ↓reduceIte]; omega
            rcases hstk_cases top₁ ht_t2 with
              ⟨h1, _, _⟩ | ⟨hLt, h1, _, _⟩ | ⟨_, _, h1, h2⟩
            · have : top - 1 ≤ top₁ := by
                dsimp only [top₁]; split_ifs <;> omega
              omega
            · change a < wIdx at hLt
              have : top₁ = top := by simp only [top₁, hLt, ↓reduceIte]
              omega
            · exact Or.inr ⟨top₁, ht_t2, by rw [h1]; omega, by rw [h2]; exact hhi⟩

/-- Emit-and-push branch of `crqQueryBodyCode`: emits `wIdx` and pushes non-empty subintervals
`[a, wIdx - 1]` and `[wIdx + 1, b]`, restoring `CRQQueryInv` and strictly decreasing `Φ`. -/
private theorem crqQueryBodyEmit_spec (isLast : Bool) {n u w cb l r outBase wIdx : ℕ}
    {A initMem : ℕ → ℕ} (hr : r < n)
    (hfitC : Fits w (cb + 11 * n + u + 7)) (hfitOut : Fits w (outBase + n))
    (hout_disj : ∀ a, (Block.mk outBase n).Owns a → ¬ (Block.mk cb (11 * n + 7)).Owns a)
    {s u₃ : Data 34} (hs : CRQQueryInv isLast A n cb l r outBase initMem s)
    (htop_pos : 0 < s.regs cTop)
    (hw_lo : s.mem (crqStkLAddr cb n + (s.regs cTop - 1)) ≤ wIdx)
    (hw_hi : wIdx ≤ s.mem (crqStkRAddr cb n + (s.regs cTop - 1)))
    (hw_target : IsCRQTarget isLast A l r wIdx)
    (hu₃_mem : u₃.mem = s.mem)
    (hu₃_low : ∀ reg : Fin 34, reg.val < 14 → reg ≠ cTop → u₃.regs reg = s.regs reg)
    (hu₃_top : u₃.regs cTop = s.regs cTop - 1)
    (hu₃_qa : u₃.regs cQA = cb) (hu₃_qn : u₃.regs cQN = n)
    (hu₃_qwb : u₃.regs cQWb = crqRmqAddr cb n)
    (hu₃_ql : u₃.regs cQL = s.mem (crqStkLAddr cb n + (s.regs cTop - 1)))
    (hu₃_qr : u₃.regs cQR = s.mem (crqStkRAddr cb n + (s.regs cTop - 1)))
    (hu₃_qw : u₃.regs cQW = wIdx) :
    let emitBranch : Code .standard 34 :=
      (ram[ cS0 ← cOut + cOcc; *cS0 ← cQW; cOcc ← cOcc + cOne ]).seq
      ((Code.branch (.lt cQL cQW)
        (ram[ cS0 ← cStkL + cTop; *cS0 ← cQL; cS1 ← cQW - cOne;
              cS0 ← cStkR + cTop; *cS0 ← cS1; cTop ← cTop + cOne ])
        (ram[ cTop ← cTop ])).seq
      (Code.branch (.lt cQW cQR)
        (ram[ cS1 ← cQW + cOne; cS0 ← cStkL + cTop; *cS0 ← cS1;
              cS0 ← cStkR + cTop; *cS0 ← cQR; cTop ← cTop + cOne ])
        (ram[ cTop ← cTop ])))
    let occ := (crqTargets isLast A l r).card
    let Φ : Data 34 → ℕ := fun d ↦ 130 * (2 * (occ - d.regs cOcc) + d.regs cTop)
    ∃ u₆, ExecWithin w emitBranch u₃ u₆ (3 + (8 + 8)) ∧
      CRQQueryInv isLast A n cb l r outBase initMem u₆ ∧
      5 + (90 + (2 + (3 + (8 + 8) + 1))) + 2 + Φ u₆ ≤ Φ s := by
  intro emitBranch occ Φ
  let modSet : Finset ℕ :=
    (Block.mk (crqStkLAddr cb n) (2 * n)).footprint ∪ (Block.mk outBase n).footprint
  have ⟨_, _, _, _, srOut, sr1, _, _, srStkL, srStkR, _, _, _,
    hsub, hdisj, hout_ok, hout_inj, hout_disj_stk, _, hmod⟩ := hs
  set top := s.regs cTop
  set kOcc := s.regs cOcc with hocc_reg
  have hcard_bound : top + kOcc ≤ r - l + 1 :=
    card_disjoint_intervals_le hsub hdisj
      (fun k hk ↦ ⟨(hout_ok k hk).1, (hout_ok k hk).2.1⟩) hout_inj hout_disj_stk
  have htop_le_n : top ≤ n := by lia
  set a := s.mem (crqStkLAddr cb n + (top - 1))
  set b := s.mem (crqStkRAddr cb n + (top - 1))
  have hab := hsub (top - 1) (by lia)
  have ⟨hw_new, hkOcc_lt_occ, hboth_bound⟩ :=
    crqQueryInv_emit_bounds isLast hr hs htop_pos hw_lo hw_hi hw_target
  -- Step 4a: emit `wIdx`
  obtain ⟨u₄, hu₄, hu₄_reg, hu₄_occ, hu₄_mem'⟩ :=
    crqEmit_spec (kOcc := kOcc) (wIdx := wIdx) hfitOut (by lia)
      (by rw [hu₃_low cOut (by decide) (by decide), srOut])
      (by rw [hu₃_low cOcc (by decide) (by decide), ← hocc_reg])
      (by rw [hu₃_low cOne (by decide) (by decide), sr1]) hu₃_qw
  have hu₄_mem : u₄.mem = Function.update s.mem (outBase + kOcc) wIdx := by rw [hu₄_mem', hu₃_mem]
  -- Step 4b: optionally push `[a, wIdx - 1]`
  set top₁ := if a < wIdx then top else top - 1
  obtain ⟨u₅, hu₅, hu₅_reg, hu₅_top, hu₅_ne, hu₅_L, _⟩ :=
    crqPushL_spec (a := a) (wIdx := wIdx) hfitC htop_pos htop_le_n (by lia)
      (by rw [hu₄_reg cStkL (by decide) (by decide), hu₃_low cStkL (by decide) (by decide), srStkL])
      (by rw [hu₄_reg cStkR (by decide) (by decide), hu₃_low cStkR (by decide) (by decide), srStkR])
      (by rw [hu₄_reg cTop (by decide) (by decide), hu₃_top])
      (by rw [hu₄_reg cQL (by decide) (by decide), hu₃_ql])
      (by rw [hu₄_reg cQW (by decide) (by decide), hu₃_qw])
      (by rw [hu₄_reg cOne (by decide) (by decide), hu₃_low cOne (by decide) (by decide), sr1])
  have hu₅_old : ∀ p < top - 1,
      u₅.mem (crqStkLAddr cb n + p) = s.mem (crqStkLAddr cb n + p) ∧
      u₅.mem (crqStkRAddr cb n + p) = s.mem (crqStkRAddr cb n + p) := by
    intro p hp
    have hneO_L : crqStkLAddr cb n + p ≠ outBase + kOcc := fun h ↦
      hout_disj (outBase + kOcc) (by simp only [Block.Owns]; lia)
        (by simp only [Block.Owns, ← h]; lia)
    have hneO_R : crqStkRAddr cb n + p ≠ outBase + kOcc := fun h ↦
      hout_disj (outBase + kOcc) (by simp only [Block.Owns]; lia)
        (by simp only [Block.Owns, ← h]; lia)
    have hL1 : crqStkLAddr cb n + p ≠ crqStkLAddr cb n + (top - 1) :=
      Nat.ne_of_lt (Nat.add_lt_add_left hp _)
    have hL2 : crqStkLAddr cb n + p ≠ crqStkRAddr cb n + (top - 1) := by lia
    have hR1 : crqStkRAddr cb n + p ≠ crqStkLAddr cb n + (top - 1) := by lia
    have hR2 : crqStkRAddr cb n + p ≠ crqStkRAddr cb n + (top - 1) :=
      Nat.ne_of_lt (Nat.add_lt_add_left hp _)
    exact ⟨by rw [hu₅_ne _ hL1 hL2, hu₄_mem, Function.update_of_ne hneO_L],
      by rw [hu₅_ne _ hR1 hR2, hu₄_mem, Function.update_of_ne hneO_R]⟩
  have hu₅_out : ∀ k < kOcc + 1, u₅.mem (outBase + k) = u₄.mem (outBase + k) := by
    intro k hk
    refine hu₅_ne (outBase + k) ?_ ?_
    · intro h; exact hout_disj (outBase + k) (by simp only [Block.Owns]; lia)
        (by simp only [Block.Owns, h]; lia)
    · intro h; exact hout_disj (outBase + k) (by simp only [Block.Owns]; lia)
        (by simp only [Block.Owns, h]; lia)
  have hu₅_mod : Modifies modSet initMem u₅.mem := by
    intro addr ha
    have h1 : addr ≠ crqStkLAddr cb n + (top - 1) := fun h ↦ ha (Finset.mem_union.2 (Or.inl (by
      simp only [Block.mem_footprint, Block.Owns, h]; lia)))
    have h2 : addr ≠ crqStkRAddr cb n + (top - 1) := fun h ↦ ha (Finset.mem_union.2 (Or.inl (by
      simp only [Block.mem_footprint, Block.Owns, h]; lia)))
    have h3 : addr ≠ outBase + kOcc := fun h ↦ ha (Finset.mem_union.2 (Or.inr (by
      simp only [Block.mem_footprint, Block.Owns, h]; lia)))
    rw [hu₅_ne addr h1 h2, hu₄_mem, Function.update_of_ne h3]; exact hmod addr ha
  -- Step 4c: optionally push `[wIdx + 1, b]`
  set top₂ := if wIdx < b then top₁ + 1 else top₁
  have htop₁_lt_n : wIdx < b → top₁ < n := fun hR_lt ↦ by
    by_cases hL_lt : a < wIdx
    · simp only [top₁, hL_lt, ↓reduceIte]; have := hboth_bound hL_lt hR_lt; omega
    · simp only [top₁, hL_lt, ↓reduceIte]; omega
  obtain ⟨u₆, hu₆, hu₆_reg, hu₆_top, hu₆_ne, hu₆_R, hu₆_nor⟩ :=
    crqPushR_spec (wIdx := wIdx) (b := b) hfitC (by lia) htop₁_lt_n
      (by
            rw [hu₅_reg cStkL (by decide) (by decide) (by decide),
            hu₄_reg cStkL (by decide) (by decide), hu₃_low cStkL (by decide) (by decide), srStkL])
      (by
            rw [hu₅_reg cStkR (by decide) (by decide) (by decide),
            hu₄_reg cStkR (by decide) (by decide), hu₃_low cStkR (by decide) (by decide), srStkR])
      hu₅_top
      (by
            rw [hu₅_reg cQW (by decide) (by decide) (by decide),
            hu₄_reg cQW (by decide) (by decide), hu₃_qw])
      (by
            rw [hu₅_reg cQR (by decide) (by decide) (by decide),
            hu₄_reg cQR (by decide) (by decide), hu₃_qr])
      (by
            rw [hu₅_reg cOne (by decide) (by decide) (by decide),
            hu₄_reg cOne (by decide) (by decide), hu₃_low cOne (by decide) (by decide), sr1])
  have hu₆_old : ∀ p < top₁,
      u₆.mem (crqStkLAddr cb n + p) = u₅.mem (crqStkLAddr cb n + p) ∧
      u₆.mem (crqStkRAddr cb n + p) = u₅.mem (crqStkRAddr cb n + p) := by
    intro p hp
    by_cases hR_lt : wIdx < b
    · have htop₁_n := htop₁_lt_n hR_lt
      exact ⟨hu₆_ne (crqStkLAddr cb n + p) (Nat.ne_of_lt (Nat.add_lt_add_left hp _))
          (by lia),
        hu₆_ne (crqStkRAddr cb n + p) (by lia)
          (Nat.ne_of_lt (Nat.add_lt_add_left hp _))⟩
    · rw [hu₆_nor hR_lt]; exact ⟨rfl, rfl⟩
  have hu₆_out : ∀ k < kOcc + 1, u₆.mem (outBase + k) = u₄.mem (outBase + k) := by
    intro k hk
    by_cases hR_lt : wIdx < b
    · have htop₁_n := htop₁_lt_n hR_lt
      rw [hu₆_ne (outBase + k) (fun h ↦ hout_disj (outBase + k) (by simp only [Block.Owns]; lia)
          (by simp only [Block.Owns, h]; lia))
        (fun h ↦ hout_disj (outBase + k) (by simp only [Block.Owns]; lia)
          (by simp only [Block.Owns, h]; lia)), hu₅_out k hk]
    · rw [hu₆_nor hR_lt, hu₅_out k hk]
  have hu₆_mod : Modifies modSet initMem u₆.mem := by
    by_cases hR_lt : wIdx < b
    · have htop₁_n := htop₁_lt_n hR_lt
      intro addr ha
      have h1 : addr ≠ crqStkLAddr cb n + top₁ := fun h ↦ ha (Finset.mem_union.2 (Or.inl (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)))
      have h2 : addr ≠ crqStkRAddr cb n + top₁ := fun h ↦ ha (Finset.mem_union.2 (Or.inl (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)))
      rw [hu₆_ne addr h1 h2]; exact hu₅_mod addr ha
    · rw [hu₆_nor hR_lt]; exact hu₅_mod
  have hstk_cases : ∀ p < top₂,
      (p < top - 1 ∧ u₆.mem (crqStkLAddr cb n + p) = s.mem (crqStkLAddr cb n + p) ∧
        u₆.mem (crqStkRAddr cb n + p) = s.mem (crqStkRAddr cb n + p)) ∨
      (a < wIdx ∧ p = top - 1 ∧ u₆.mem (crqStkLAddr cb n + p) = a ∧
        u₆.mem (crqStkRAddr cb n + p) = wIdx - 1) ∨
      (wIdx < b ∧ p = top₁ ∧ u₆.mem (crqStkLAddr cb n + p) = wIdx + 1 ∧
        u₆.mem (crqStkRAddr cb n + p) = b) := by
    intro p hp
    by_cases hp1 : p < top - 1
    · have hp_t1 : p < top₁ := by
        by_cases hL : a < wIdx
        · simp only [top₁, hL, ↓reduceIte]; exact Nat.lt_of_lt_of_le hp1 (Nat.sub_le _ _)
        · simp only [top₁, hL, ↓reduceIte]; exact hp1
      have ⟨h1, h2⟩ := hu₆_old p hp_t1
      have ⟨h3, h4⟩ := hu₅_old p hp1
      exact Or.inl ⟨hp1, h1.trans h3, h2.trans h4⟩
    · by_cases hp2 : p < top₁
      · have hL_lt : a < wIdx := by
          by_contra h; simp only [top₁, h, ↓reduceIte] at hp2; exact hp1 hp2
        have hpeq : p = top - 1 := by
          simp only [top₁, hL_lt, ↓reduceIte] at hp2
          exact Nat.le_antisymm (Nat.le_sub_one_of_lt hp2) (Nat.le_of_not_lt hp1)
        have ⟨h1, h2⟩ := hu₆_old p hp2
        have ⟨h3, h4⟩ := hu₅_L hL_lt
        exact Or.inr (Or.inl ⟨hL_lt, hpeq, by rw [h1, hpeq, h3], by rw [h2, hpeq, h4]⟩)
      · have hR_lt : wIdx < b := by
          by_contra h; simp only [top₂, h, ↓reduceIte] at hp; exact hp2 hp
        have hpeq : p = top₁ := by
          simp only [top₂, hR_lt, ↓reduceIte] at hp
          exact Nat.le_antisymm (Nat.lt_succ_iff.1 hp) (Nat.le_of_not_lt hp2)
        have ⟨h3, h4⟩ := hu₆_R hR_lt
        exact Or.inr (Or.inr ⟨hR_lt, hpeq, by rw [hpeq, h3], by rw [hpeq, h4]⟩)
  have hout_u6 : ∀ k < kOcc + 1, u₆.mem (outBase + k) =
      if k = kOcc then wIdx else s.mem (outBase + k) := by
    intro k hk
    rw [hu₆_out k hk, hu₄_mem]
    by_cases hkeq : k = kOcc
    · subst hkeq; simp
    · simp [hkeq]
  have hu₆_low : ∀ reg : Fin 34, reg.val < 14 → reg ≠ cTop → reg ≠ cOcc →
      u₆.regs reg = s.regs reg := fun reg hlt hnt hno ↦
    (hu₆_reg reg (by intro h; subst h; exact absurd hlt (by decide))
      (by intro h; subst h; exact absurd hlt (by decide)) hnt).trans
    ((hu₅_reg reg (by intro h; subst h; exact absurd hlt (by decide))
      (by intro h; subst h; exact absurd hlt (by decide)) hnt).trans
    ((hu₄_reg reg (by intro h; subst h; exact absurd hlt (by decide)) hno).trans
      (hu₃_low reg hlt hnt)))
  have hu₆_occ : u₆.regs cOcc = kOcc + 1 :=
    (hu₆_reg cOcc (by decide) (by decide) (by decide)).trans
    ((hu₅_reg cOcc (by decide) (by decide) (by decide)).trans hu₄_occ)
  refine ⟨u₆, hu₄.seq (hu₅.seq hu₆),
    crqQueryInv_emit_restore isLast hs htop_pos hw_lo hw_hi hw_target hw_new hu₆_low
      (by
            rw [hu₆_reg cQA (by decide) (by decide) (by decide),
            hu₅_reg cQA (by decide) (by decide) (by decide),
            hu₄_reg cQA (by decide) (by decide), hu₃_qa])
      (by
            rw [hu₆_reg cQN (by decide) (by decide) (by decide),
            hu₅_reg cQN (by decide) (by decide) (by decide),
            hu₄_reg cQN (by decide) (by decide), hu₃_qn])
      (by
            rw [hu₆_reg cQWb (by decide) (by decide) (by decide),
            hu₅_reg cQWb (by decide) (by decide) (by decide),
            hu₄_reg cQWb (by decide) (by decide), hu₃_qwb])
      hu₆_occ hu₆_top hstk_cases hout_u6 hu₆_mod, ?_⟩
  dsimp only [Φ]
  rw [hu₆_occ, hu₆_top]
  have htop₂_le : top₂ ≤ top + 1 := by
    have h1 : top₁ ≤ top := by
      by_cases hL : a < wIdx
      · simp only [top₁, hL, ↓reduceIte]; exact le_rfl
      · simp only [top₁, hL, ↓reduceIte]; exact Nat.sub_le _ _
    by_cases hR : wIdx < b
    · simp only [top₂, hR, ↓reduceIte]; exact Nat.add_le_add_right h1 1
    · simp only [top₂, hR, ↓reduceIte]; exact Nat.le_trans h1 (Nat.le_succ _)
  exact (by
    omega : ∀ {o k t t₂ : ℕ}, k < o → t₂ ≤ t + 1 →
    5 + (90 + (2 + (3 + (8 + 8) + 1))) + 2 + 130 * (2 * (o - (k + 1)) + t₂) ≤
      130 * (2 * (o - k) + t)) hkOcc_lt_occ htop₂_le

/-- One iteration of `crqQueryBodyCode isLast`: preserves `CRQQueryInv` and decreases the potential
`130 * (2 * (occ - s.regs cOcc) + s.regs cTop)` by at least the exact instruction cost. -/
private theorem crqQueryBody_spec (isLast : Bool) {n u w cb l r outBase : ℕ} {A : ℕ → ℕ}
    {initMem : ℕ → ℕ} (hn : 1 ≤ n) (hr : r < n)
    (hfit : Fits w (cb + crqSpace n u)) (hfitOut : Fits w (outBase + n))
    (hout_disj : ∀ a, (Block.mk outBase n).Owns a → ¬ (Block.mk cb (11 * n + 7)).Owns a)
    (hrep : CRQRep isLast A n cb initMem)
    {s : Data 34} (hs : CRQQueryInv isLast A n cb l r outBase initMem s)
    (hc : (Cond.lt cZero cTop).Holds s) :
    let occ := (crqTargets isLast A l r).card
    let Φ : Data 34 → ℕ := fun d ↦ 130 * (2 * (occ - d.regs cOcc) + d.regs cTop)
    ∃ s' cost, ExecWithin w (crqQueryBodyCode isLast) s s' cost ∧
      CRQQueryInv isLast A n cb l r outBase initMem s' ∧
      cost + 2 + Φ s' ≤ Φ s := by
  intro occ Φ
  have hfitC : Fits w (cb + 11 * n + u + 7) := by
    have : cb + crqSpace n u = cb + 11 * n + u + 7 := by lia
    rwa [← this]
  have hfit_rmq : Fits w (crqRmqAddr cb n + rmqSpace n) :=
    hfitC.of_le (by lia)
  have hfit_ps : Fits w (cb + n) := hfitC.of_le (by lia)
  have ⟨srN, srCb, srL, srR, srOut, sr1, sr0, srL1, srStkL, srStkR, srQA, srQN, srQWb,
    hsub, hdisj, hout_ok, hout_inj, hout_disj_stk, hcov, hmod⟩ := hs
  set top := s.regs cTop with htop_reg
  have htop_pos : 0 < top := by change s.regs cZero < s.regs cTop at hc; rw [sr0] at hc; exact hc
  have hcard_bound : top + s.regs cOcc ≤ r - l + 1 :=
    card_disjoint_intervals_le hsub hdisj
      (fun k hk ↦ ⟨(hout_ok k hk).1, (hout_ok k hk).2.1⟩) hout_inj hout_disj_stk
  have htop_le_n : top ≤ n := by lia
  set a := s.mem (crqStkLAddr cb n + (top - 1))
  set b := s.mem (crqStkRAddr cb n + (top - 1))
  have hab := hsub (top - 1) (by lia)
  have hrep_s := crqRep_of_modifies isLast hn hout_disj hrep hmod
  -- Step 1: pop `(a, b)` into `(cQL, cQR)` and decrement `cTop` (5 instructions)
  obtain ⟨u₁, hu₁, hu₁_mem, hu₁_reg, hu₁_top, hu₁_ql, hu₁_qr⟩ :=
    crqPop_spec hfitC htop_pos htop_le_n sr1 srStkL srStkR htop_reg.symm
  -- Step 2: run `rmqQueryCode isLast` on `[a, b]` (≤ 90 instructions)
  obtain ⟨u₂Rmq, wIdx, hu₂Rmq, hu₂_rmq_mem, hu₂_qA, hu₂_qN, hu₂_qWb, hu₂_qL, hu₂_qR, hu₂_qOut,
      hw_lo, hw_hi, hw_opt⟩ :=
    rmqQueryCode_spec isLast (n := n) (w := w) (aBase := cb) (wb := crqRmqAddr cb n)
      (l := a) (r := b) (A := fun i ↦ s.mem (crqPSAddr cb + i))
      hn hfit_rmq hfit_ps hab.2.1 (by lia) (x := Data.comap rmqEmbed u₁)
      (by rw [Data.comap_mem, hu₁_mem]; exact hrep_s.rmq_ok)
      (fun i _ ↦ by
      change u₁.mem (cb + i) = s.mem (cb + i); rw [hu₁_mem])
      (by
          change u₁.regs cQA = cb
          rw [hu₁_reg cQA (by decide) (by decide) (by decide) (by decide), srQA])
      (by
          change u₁.regs cQN = n
          rw [hu₁_reg cQN (by decide) (by decide) (by decide) (by decide), srQN])
      (by
          change u₁.regs cQWb = crqRmqAddr cb n
          rw [hu₁_reg cQWb (by decide) (by decide) (by decide) (by decide), srQWb])
      (by change u₁.regs cQL = a; exact hu₁_ql)
      (by change u₁.regs cQR = b; exact hu₁_qr)
  let u₂ := u₂Rmq.extend rmqEmbed u₁
  have hu₂ : ExecWithin w ((rmqQueryCode isLast).rename rmqEmbed) u₁ u₂ 90 :=
    hu₂Rmq.rename rmqEmbed_injective
  have hu₂_mem : u₂.mem = s.mem := by change u₂Rmq.mem = s.mem; exact hu₂_rmq_mem.trans hu₁_mem
  have hu₂_low : ∀ reg : Fin 34, reg.val < 14 → u₂.regs reg = u₁.regs reg := fun reg hreg ↦
    Data.extend_regs_of_forall_ne u₂Rmq u₁ reg (fun j hj ↦ by
    have := congrArg Fin.val hj; simp only [rmqEmbed] at this; omega)
  have hu₂_qa : u₂.regs cQA = cb :=
    (Data.extend_regs_of_eq rmqEmbed_injective u₂Rmq u₁ _ _ rfl).trans hu₂_qA
  have hu₂_qn : u₂.regs cQN = n :=
    (Data.extend_regs_of_eq rmqEmbed_injective u₂Rmq u₁ _ _ rfl).trans hu₂_qN
  have hu₂_qwb : u₂.regs cQWb = crqRmqAddr cb n :=
    (Data.extend_regs_of_eq rmqEmbed_injective u₂Rmq u₁ _ _ rfl).trans hu₂_qWb
  have hu₂_ql : u₂.regs cQL = a :=
    (Data.extend_regs_of_eq rmqEmbed_injective u₂Rmq u₁ _ _ rfl).trans hu₂_qL
  have hu₂_qr : u₂.regs cQR = b :=
    (Data.extend_regs_of_eq rmqEmbed_injective u₂Rmq u₁ _ _ rfl).trans hu₂_qR
  have hu₂_qw : u₂.regs cQW = wIdx :=
    (Data.extend_regs_of_eq rmqEmbed_injective u₂Rmq u₁ _ _ rfl).trans hu₂_qOut
  have hu₂_eq_s : ∀ reg : Fin 34, reg.val < 14 → reg ≠ cTop → u₂.regs reg = s.regs reg :=
    fun reg hlt hnt ↦ (hu₂_low reg hlt).trans (hu₁_reg reg hnt
      (by intro h; subst h; exact absurd hlt (by decide))
      (by intro h; subst h; exact absurd hlt (by decide))
      (by intro h; subst h; exact absurd hlt (by decide)))
  have hu₂_top : u₂.regs cTop = top - 1 := (hu₂_low cTop (by decide)).trans hu₁_top
  -- Step 3: load `val = PS[wIdx]` into `cS1` (2 instructions)
  set val := s.mem (crqPSAddr cb + wIdx)
  obtain ⟨u₃, hu₃, hu₃_mem', hu₃_reg, hu₃_val'⟩ :=
    crqLoadPS_spec (wIdx := wIdx) hfitC (by lia)
      (by rw [hu₂_eq_s cCb (by decide) (by decide), srCb]) hu₂_qw
  have hu₃_mem : u₃.mem = s.mem := hu₃_mem'.trans hu₂_mem
  have hu₃_val : u₃.regs cS1 = val := by rw [hu₃_val', hu₂_mem]
  -- Equivalence: `(crqEmitCond isLast).Holds u₃ ↔ IsCRQTarget isLast A l r wIdx`
  have hemit_iff : (crqEmitCond isLast).Holds u₃ ↔ IsCRQTarget isLast A l r wIdx := by
    have hps_w := hrep_s.ps_ok wIdx (by omega)
    cases isLast
    · simp only [crqEmitCond, Bool.false_eq_true, ↓reduceIte]
      change u₃.regs cS1 < u₃.regs cL1 ↔ _
      rw [hu₃_val, hu₃_reg cL1 (by decide) (by decide),
        hu₂_eq_s cL1 (by decide) (by decide), srL1]
      simp only [Bool.false_eq_true, ↓reduceIte] at hps_w
      rw [← isPredVal_le_iff (by omega) (by omega) hps_w]
      omega
    · simp only [crqEmitCond, ↓reduceIte]
      change u₃.regs cR < u₃.regs cS1 ↔ _
      rw [hu₃_val, hu₃_reg cR (by decide) (by decide), hu₂_eq_s cR (by decide) (by decide), srR]
      simp only [↓reduceIte] at hps_w
      exact isSuccVal_gt_iff (by omega) (by omega) hr hps_w
  -- Helper: `s` registers for `u₃`
  have hu₃_low : ∀ reg : Fin 34, reg.val < 14 → reg ≠ cTop → u₃.regs reg = s.regs reg :=
    fun reg hlt hnt ↦ (hu₃_reg reg (by intro h; subst h; exact absurd hlt (by decide))
      (by intro h; subst h; exact absurd hlt (by decide))).trans (hu₂_eq_s reg hlt hnt)
  have hu₃_top : u₃.regs cTop = top - 1 :=
    (hu₃_reg cTop (by decide) (by decide)).trans hu₂_top
  have hu₃_qa : u₃.regs cQA = cb := (hu₃_reg cQA (by decide) (by decide)).trans hu₂_qa
  have hu₃_qn : u₃.regs cQN = n := (hu₃_reg cQN (by decide) (by decide)).trans hu₂_qn
  have hu₃_qwb : u₃.regs cQWb = crqRmqAddr cb n :=
    (hu₃_reg cQWb (by decide) (by decide)).trans hu₂_qwb
  have hu₃_ql : u₃.regs cQL = a := (hu₃_reg cQL (by decide) (by decide)).trans hu₂_ql
  have hu₃_qr : u₃.regs cQR = b := (hu₃_reg cQR (by decide) (by decide)).trans hu₂_qr
  have hu₃_qw : u₃.regs cQW = wIdx := (hu₃_reg cQW (by decide) (by decide)).trans hu₂_qw
  -- Branch on `crqEmitCond isLast`
  by_cases hemit : (crqEmitCond isLast).Holds u₃
  · -- Case 1: Emit `wIdx` and push non-empty subintervals `[a, wIdx - 1]` & `[wIdx + 1, b]`
    obtain ⟨u₆, hu₆_ex, hInv6, hPhi6⟩ :=
      crqQueryBodyEmit_spec isLast hr hfitC hfitOut hout_disj hs htop_pos hw_lo hw_hi
        (hemit_iff.1 hemit) hu₃_mem hu₃_low hu₃_top hu₃_qa hu₃_qn hu₃_qwb hu₃_ql hu₃_qr hu₃_qw
    exact ⟨u₆, 5 + (90 + (2 + (3 + (8 + 8) + 1))),
      hu₁.seq (hu₂.seq (hu₃.seq (ExecWithin.branch_pos hemit hu₆_ex))), hInv6, hPhi6⟩
  · -- Case 2: Prune — `[a, b]` has ZERO targets!
    have hno_target : ∀ t, a ≤ t → t ≤ b → ¬ IsCRQTarget isLast A l r t := by
      intro t ht1 ht2 htarget
      apply hemit
      rw [hemit_iff]
      have hopt := hw_opt t ht1 ht2
      have hps_w := hrep_s.ps_ok wIdx (by omega)
      have hps_t := hrep_s.ps_ok t (by omega)
      cases isLast
      · simp only [Bool.false_eq_true, ↓reduceIte] at hps_w hps_t
        have ht_le : s.mem (crqPSAddr cb + t) ≤ l :=
          (isPredVal_le_iff (by lia) (by lia) hps_t).2 htarget
        have hw_le : s.mem (crqPSAddr cb + wIdx) ≤ l := le_trans hopt ht_le
        exact (isPredVal_le_iff (by lia) (by lia) hps_w).1 hw_le
      · simp only [↓reduceIte] at hps_w hps_t
        have ht_gt : r < s.mem (crqPSAddr cb + t) :=
          (isSuccVal_gt_iff (by lia) (by lia) hr hps_t).2 htarget
        have hw_gt : r < s.mem (crqPSAddr cb + wIdx) := lt_of_lt_of_le ht_gt hopt
        exact (isSuccVal_gt_iff (by lia) (by lia) hr hps_w).1 hw_gt
    have hcp : ExecWithin (B := .standard) w (ram[ cTop ← cTop ]) u₃
        (u₃.set cTop (top - 1)) 1 := by
      have h := ExecWithin.copy (B := .standard) (w := w) (d := cTop) (s := cTop) (x := u₃)
      rwa [hu₃_top] at h
    let u' := u₃.set cTop (top - 1)
    have hu'_mem : u'.mem = s.mem := hu₃_mem
    have hu'_top : u'.regs cTop = top - 1 := by wram_simp [u']
    have hu'_low : ∀ reg : Fin 34, reg.val < 14 → reg ≠ cTop → u'.regs reg = s.regs reg :=
      fun reg hlt hnt ↦ (Data.set_regs_of_ne hnt _).trans (hu₃_low reg hlt hnt)
    refine ⟨u', 5 + (90 + (2 + 3)),
      hu₁.seq (hu₂.seq (hu₃.seq (ExecWithin.branch_neg hemit hcp))), ?_, ?_⟩
    · refine ⟨by rw [hu'_low cN (by decide) (by decide), srN],
        by rw [hu'_low cCb (by decide) (by decide), srCb],
        by rw [hu'_low cL (by decide) (by decide), srL],
        by rw [hu'_low cR (by decide) (by decide), srR],
        by rw [hu'_low cOut (by decide) (by decide), srOut],
        by rw [hu'_low cOne (by decide) (by decide), sr1],
        by rw [hu'_low cZero (by decide) (by decide), sr0],
        by rw [hu'_low cL1 (by decide) (by decide), srL1],
        by rw [hu'_low cStkL (by decide) (by decide), srStkL],
        by rw [hu'_low cStkR (by decide) (by decide), srStkR],
        by rw [Data.set_regs_of_ne (by decide), hu₃_qa],
        by rw [Data.set_regs_of_ne (by decide), hu₃_qn],
        by rw [Data.set_regs_of_ne (by decide), hu₃_qwb],
        fun p hp ↦ by
        rw [hu'_mem]; exact hsub p (by rw [hu'_top] at hp; omega),
        fun p q hp hq hne ↦ by
          rw [hu'_mem]
          exact hdisj p q (by rw [hu'_top] at hp; lia) (by rw [hu'_top] at hq; lia) hne,
        fun k hk ↦ by
          rw [hu'_mem]; rw [hu'_low cOcc (by decide) (by decide)] at hk; exact hout_ok k hk,
        fun k₁ k₂ hk₁ hk₂ heq ↦ by
          rw [hu'_mem] at heq; rw [hu'_low cOcc (by decide) (by decide)] at hk₁ hk₂
          exact hout_inj k₁ k₂ hk₁ hk₂ heq,
        fun k hk p hp ↦ by
          rw [hu'_mem]; rw [hu'_low cOcc (by decide) (by decide)] at hk
          exact hout_disj_stk k hk p (by rw [hu'_top] at hp; omega),
        ?_, by rw [hu'_mem]; exact hmod⟩
      intro w' hw'
      rw [hu'_mem, hu'_low cOcc (by decide) (by decide)]
      rcases hcov w' hw' with ⟨k, hk, hkeq⟩ | ⟨p, hp, hlo, hhi⟩
      · exact Or.inl ⟨k, hk, hkeq⟩
      · by_cases hptop : p = top - 1
        · subst hptop; exact absurd hw' (hno_target w' hlo hhi)
        · exact Or.inr ⟨p, by rw [hu'_top]; omega, hlo, hhi⟩
    · dsimp only [Φ]
      rw [hu'_low cOcc (by decide) (by decide), hu'_top]
      omega

/-- **`O(1 + occ)` worst-case colored-range query specification**: given `CRQRep isLast A n cb`,
`l ≤ r < n`, and an output buffer `[outBase, outBase + n)` disjoint from the workspace,
`crqQueryCode isLast` runs in at most `260 * occ + 150` Word-RAM instructions (where `occ` is the
number of distinct elements in `A[l..r]`), writes the exact duplicate-free target indices into
`[outBase, outBase + occ)`, preserves `CRQRep` and all input registers, and modifies only the
scratch stack `[cb + 9*n + 7, cb + 11*n + 7)` and `[outBase, outBase + n)`. -/
theorem crqQueryCode_spec (isLast : Bool) {n u w cb l r outBase : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hlr : l ≤ r) (hr : r < n)
    (hfit : Fits w (cb + crqSpace n u)) (hfitOut : Fits w (outBase + n))
    (hout_disj : ∀ a, (Block.mk outBase n).Owns a → ¬ (Block.mk cb (11 * n + 7)).Owns a)
    {x : Data 34} (hrep : CRQRep isLast A n cb x.mem)
    (hN : x.regs cN = n) (hCb : x.regs cCb = cb)
    (hL : x.regs cL = l) (hR : x.regs cR = r) (hOut : x.regs cOut = outBase) :
    let occ := (crqTargets isLast A l r).card
    ∃ y, ExecWithin w (crqQueryCode isLast) x y (260 * occ + 150) ∧
      y.regs cN = n ∧ y.regs cCb = cb ∧ y.regs cL = l ∧ y.regs cR = r ∧ y.regs cOut = outBase ∧
      y.regs cOcc = occ ∧
      (∀ k < occ, IsCRQTarget isLast A l r (y.mem (outBase + k))) ∧
      (∀ w', IsCRQTarget isLast A l r w' → ∃ k < occ, y.mem (outBase + k) = w') ∧
      (∀ k₁ k₂, k₁ < occ → k₂ < occ → y.mem (outBase + k₁) = y.mem (outBase + k₂) → k₁ = k₂) ∧
      CRQRep isLast A n cb y.mem ∧
      Modifies ((Block.mk (crqStkLAddr cb n) (2 * n)).footprint ∪
        (Block.mk outBase n).footprint) x.mem y.mem := by
  intro occ
  have hfitC : Fits w (cb + 11 * n + u + 7) := by
    have : cb + crqSpace n u = cb + 11 * n + u + 7 := by lia
    rwa [← this]
  have hstkL_addr : cb + 9 * n + 7 = crqStkLAddr cb n := by lia
  have hstkR_addr : crqStkLAddr cb n + n = crqStkRAddr cb n := by lia
  let initCode : Code .standard 34 :=
    ram[
      cOne ← #1; cZero ← #0; cL1 ← cL + cOne; cS0 ← #9; cS1 ← cS0 * cN;
      cS2 ← #7; cStkL ← cCb + cS1; cStkL ← cStkL + cS2; cStkR ← cStkL + cN;
      cQA ← cCb; cQN ← cN; cQWb ← cCb + cN; *cStkL ← cL; *cStkR ← cR;
      cTop ← #1; cOcc ← #0
    ]
  obtain ⟨s₀, hs₀, hs₀_r, hs₀_mem⟩ :
      ∃ z, ExecWithin w initCode x z 16 ∧
        (z.regs cN = n ∧ z.regs cCb = cb ∧ z.regs cL = l ∧ z.regs cR = r ∧ z.regs cOut = outBase ∧
         z.regs cOne = 1 ∧ z.regs cZero = 0 ∧ z.regs cL1 = l + 1 ∧
         z.regs cStkL = crqStkLAddr cb n ∧ z.regs cStkR = crqStkRAddr cb n ∧
         z.regs cQA = cb ∧ z.regs cQN = n ∧ z.regs cQWb = crqRmqAddr cb n ∧
         z.regs cTop = 1 ∧ z.regs cOcc = 0) ∧
        z.mem = Function.update (Function.update x.mem (crqStkLAddr cb n) l)
          (crqStkRAddr cb n) r := by
      refine WP.exists_execWithin (by
      dsimp only [initCode]
      wram_exec [hN, hCb, hL, hR]
      exact ⟨⟨by wram_simp [hN], by
        wram_simp [hCb], by wram_simp [hL], by wram_simp [hR],
        by wram_simp [hOut], by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hstkL_addr], by wram_simp [hstkL_addr, hstkR_addr],
        by wram_simp, by wram_simp, by wram_simp [crqRmqAddr], by wram_simp, by wram_simp⟩,
        by wram_simp [hstkL_addr, hstkR_addr]⟩)
  have hInv0 : CRQQueryInv isLast A n cb l r outBase x.mem s₀ := by
    refine ⟨hs₀_r.1, hs₀_r.2.1, hs₀_r.2.2.1, hs₀_r.2.2.2.1, hs₀_r.2.2.2.2.1,
      hs₀_r.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.1,
      hs₀_r.2.2.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.2.2.1,
      hs₀_r.2.2.2.2.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.2.2.2.2.1,
      hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp
      have hp0 : p = 0 := by omega
      subst hp0
      have hne : crqStkLAddr cb n ≠ crqStkRAddr cb n := by lia
      simp only [Nat.add_zero, hs₀_mem, Function.update_self, Function.update_of_ne hne]
      exact ⟨le_rfl, hlr, le_rfl⟩
    · intro p q hp hq hne
      rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp hq; lia
    · intro k hk; rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hk; lia
    · intro k₁ _ hk₁; rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hk₁; lia
    · intro k hk; rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hk; omega
    · intro w' hw'
      refine Or.inr ⟨0, by rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; lia, ?_⟩
      have hne : crqStkLAddr cb n ≠ crqStkRAddr cb n := by lia
      simp only [Nat.add_zero, hs₀_mem, Function.update_self, Function.update_of_ne hne]
      exact ⟨hw'.1, hw'.2.1⟩
    · intro a ha
      have h1 : a ≠ crqStkRAddr cb n := fun h ↦ ha (Finset.mem_union.2 (Or.inl (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)))
      have h2 : a ≠ crqStkLAddr cb n := fun h ↦ ha (Finset.mem_union.2 (Or.inl (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)))
      rw [hs₀_mem, Function.update_of_ne h1, Function.update_of_ne h2]
  let Φ (s : Data 34) : ℕ := 130 * (2 * (occ - s.regs cOcc) + s.regs cTop)
  obtain ⟨y, hy, hInvy, hstopy⟩ := ExecWithin.loop_potential (w := w) (cond := .lt cZero cTop)
    (body := crqQueryBodyCode isLast) (CRQQueryInv isLast A n cb l r outBase x.mem) Φ
    (fun _ hs hc ↦ crqQueryBody_spec isLast hn hr hfit hfitOut hout_disj hrep hs hc) hInv0
  -- Termination: `y.regs cTop = 0`, so every target is emitted, hence `y.regs cOcc = occ`!
  have hy_top : y.regs cTop = 0 := by
    change ¬ y.regs cZero < y.regs cTop at hstopy
    rw [hInvy.2.2.2.2.2.2.1] at hstopy; omega
  have hy_cov : ∀ w', IsCRQTarget isLast A l r w' →
      ∃ k < y.regs cOcc, y.mem (outBase + k) = w' := fun w' hw' ↦ by
    rcases hInvy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w' hw' with h1 | ⟨p, hp, _⟩
    · exact h1
    · omega
  have hy_occ_ge : occ ≤ y.regs cOcc := by
    have hsub_img : crqTargets isLast A l r ⊆
        Finset.univ.image (fun idx : Fin (y.regs cOcc) ↦ y.mem (outBase + idx.val)) := by
      intro w' hw'
      obtain ⟨k, hk, hkeq⟩ := hy_cov w' (mem_crqTargets.1 hw')
      exact Finset.mem_image.2 ⟨⟨k, hk⟩, Finset.mem_univ _, hkeq⟩
    have hc := Finset.card_le_card hsub_img
    exact hc.trans (Finset.card_image_le.trans (by simp))
  have hy_occ : y.regs cOcc = occ := le_antisymm (crqQueryInv_occ_le hInvy) hy_occ_ge
  have hchain : ExecWithin w (crqQueryCode isLast) x y (16 + (Φ s₀ + 2)) := hs₀.seq hy
  have hbound : 16 + (Φ s₀ + 2) ≤ 260 * occ + 150 := by
    dsimp only [Φ]
    rw [hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs₀_r.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    omega
  refine ⟨y, hchain.mono hbound, hInvy.1, hInvy.2.1, hInvy.2.2.1, hInvy.2.2.2.1, hInvy.2.2.2.2.1,
    hy_occ, ?_, ?_, ?_,
    crqRep_of_modifies isLast hn hout_disj hrep hInvy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hInvy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro k hk; exact hInvy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (by omega)
  · intro w' hw'; obtain ⟨k, hk, hkeq⟩ := hy_cov w' hw'; exact ⟨k, by
  omega, hkeq⟩
  · intro k₁ k₂ hk₁ hk₂ heq
    exact hInvy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k₁ k₂ (by omega) (by omega) heq

/-! ### Theorem 2 (Muthukrishnan 2002) and Last-Occurrence Dual -/

/-- **Theorem 2 (`thm:muthukrishnan`, `main.tex:171–173`, Appendix A `main.tex:374–385`)**:
For any array `A[0..n-1]` over universe `[0, u)` with `u ≤ c * n` (`O(n)` universe):
1. Preprocessing (`crqPreprocCode false`) runs in `O(n)` Word-RAM time (`≤ (295 + 5*c) * n + 115`
   instructions) and `O(n)` space (`(11 + c) * n + 7` words);
2. Any colored range query `[l, r] ⊆ [0, n)` (`crqQueryCode false`) runs in `O(1 + occ)` time
   (`≤ 260 * occ + 150` instructions, where `occ = ((Finset.Icc l r).image A).card` is the number
   of distinct elements in `A[l..r]`), outputting the exact duplicate-free indices of the first
   occurrence of every distinct element in `A[l..r]`, while preserving the data structure for
   subsequent queries. -/
theorem thm_muthukrishnan {n u c w aBase cb : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hu_lin : u ≤ c * n) (hA_lt : ∀ i < n, A i < u)
    (hfit : Fits w (cb + crqSpace n u)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk cb (crqSpace n u)).Owns (aBase + i))
    {x₀ : Data 34} (hA : x₀.regs cA = aBase) (hN : x₀.regs cN = n)
    (hU : x₀.regs cU = u) (hCb : x₀.regs cCb = cb)
    (hmemA : ∀ i < n, x₀.mem (aBase + i) = A i) :
    crqSpace n u ≤ (11 + c) * n + 7 ∧
    ∃ s, ExecWithin w (crqPreprocCode false) x₀ s ((295 + 5 * c) * n + 115) ∧
      CRQRep false A n cb s.mem ∧
      Modifies (Block.mk cb (crqSpace n u)).footprint x₀.mem s.mem ∧
      ∀ (l r outBase : ℕ) (q : Data 34),
        l ≤ r → r < n → Fits w (outBase + n) →
        (∀ a, (Block.mk outBase n).Owns a → ¬ (Block.mk cb (11 * n + 7)).Owns a) →
        CRQRep false A n cb q.mem →
        q.regs cN = n → q.regs cCb = cb → q.regs cL = l → q.regs cR = r → q.regs cOut = outBase →
        let occ := ((Finset.Icc l r).image A).card
        ∃ y, ExecWithin w (crqQueryCode false) q y (260 * occ + 150) ∧
          y.regs cOcc = occ ∧
          (∀ k < occ, l ≤ y.mem (outBase + k) ∧ y.mem (outBase + k) ≤ r ∧
            ∀ j, l ≤ j → j < y.mem (outBase + k) → A j ≠ A (y.mem (outBase + k))) ∧
          (∀ w', l ≤ w' → w' ≤ r → (∀ j, l ≤ j → j < w' → A j ≠ A w') →
            ∃ k < occ, y.mem (outBase + k) = w') ∧
          (∀ k₁ k₂, k₁ < occ → k₂ < occ →
            y.mem (outBase + k₁) = y.mem (outBase + k₂) → k₁ = k₂) ∧
          CRQRep false A n cb y.mem := by
  have hspace : crqSpace n u ≤ (11 + c) * n + 7 := by rw [Nat.add_mul]; lia
  obtain ⟨s, hs, hrep, hmod⟩ :=
    crqPreprocCode_spec false hn hu hA_lt hfit hfitA hA_disj hA hN hU hCb hmemA
  have htime : 295 * n + 5 * u + 115 ≤ (295 + 5 * c) * n + 115 := by
    rw [Nat.add_mul, Nat.mul_assoc]; lia
  refine ⟨hspace, s, hs.mono htime, hrep, hmod, ?_⟩
  intro l r outBase q hlr hr hfitOut hout_disj hqRep hqN hqCb hqL hqR hqOut
  have hcard := crqTargets_card_eq_distinct false A l r
  obtain ⟨y, hy, _, _, _, _, _, hyOcc, hyOk, hyCov, hyInj, hyRep, _⟩ :=
    crqQueryCode_spec false hn hlr hr hfit hfitOut hout_disj hqRep hqN hqCb hqL hqR hqOut
  rw [hcard] at hy hyOcc hyOk hyCov hyInj
  exact ⟨y, hy, hyOcc,
    fun k hk ↦ isCRQTarget_false_iff.1 (hyOk k hk),
    fun w' h1 h2 h3 ↦ hyCov w' (isCRQTarget_false_iff.2 ⟨h1, h2, h3⟩),
    hyInj, hyRep⟩

/-- **Last-occurrence dual (`main.tex:185`)**: symmetric `O(n)`-space/time preprocessing and
`O(1 + occ)`-time queries returning the exact last occurrence of each distinct element in
`A[l..r]` (used alongside Theorem 2 in Lemma 2 edge discovery). -/
theorem crqLast_spec {n u c w aBase cb : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hu_lin : u ≤ c * n) (hA_lt : ∀ i < n, A i < u)
    (hfit : Fits w (cb + crqSpace n u)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk cb (crqSpace n u)).Owns (aBase + i))
    {x₀ : Data 34} (hA : x₀.regs cA = aBase) (hN : x₀.regs cN = n)
    (hU : x₀.regs cU = u) (hCb : x₀.regs cCb = cb)
    (hmemA : ∀ i < n, x₀.mem (aBase + i) = A i) :
    crqSpace n u ≤ (11 + c) * n + 7 ∧
    ∃ s, ExecWithin w (crqPreprocCode true) x₀ s ((295 + 5 * c) * n + 115) ∧
      CRQRep true A n cb s.mem ∧
      Modifies (Block.mk cb (crqSpace n u)).footprint x₀.mem s.mem ∧
      ∀ (l r outBase : ℕ) (q : Data 34),
        l ≤ r → r < n → Fits w (outBase + n) →
        (∀ a, (Block.mk outBase n).Owns a → ¬ (Block.mk cb (11 * n + 7)).Owns a) →
        CRQRep true A n cb q.mem →
        q.regs cN = n → q.regs cCb = cb → q.regs cL = l → q.regs cR = r → q.regs cOut = outBase →
        let occ := ((Finset.Icc l r).image A).card
        ∃ y, ExecWithin w (crqQueryCode true) q y (260 * occ + 150) ∧
          y.regs cOcc = occ ∧
          (∀ k < occ, l ≤ y.mem (outBase + k) ∧ y.mem (outBase + k) ≤ r ∧
            ∀ j, y.mem (outBase + k) < j → j ≤ r → A j ≠ A (y.mem (outBase + k))) ∧
          (∀ w', l ≤ w' → w' ≤ r → (∀ j, w' < j → j ≤ r → A j ≠ A w') →
            ∃ k < occ, y.mem (outBase + k) = w') ∧
          (∀ k₁ k₂, k₁ < occ → k₂ < occ →
            y.mem (outBase + k₁) = y.mem (outBase + k₂) → k₁ = k₂) ∧
          CRQRep true A n cb y.mem := by
  have hspace : crqSpace n u ≤ (11 + c) * n + 7 := by rw [Nat.add_mul]; lia
  obtain ⟨s, hs, hrep, hmod⟩ :=
    crqPreprocCode_spec true hn hu hA_lt hfit hfitA hA_disj hA hN hU hCb hmemA
  have htime : 295 * n + 5 * u + 115 ≤ (295 + 5 * c) * n + 115 := by
    rw [Nat.add_mul, Nat.mul_assoc]; lia
  refine ⟨hspace, s, hs.mono htime, hrep, hmod, ?_⟩
  intro l r outBase q hlr hr hfitOut hout_disj hqRep hqN hqCb hqL hqR hqOut
  have hcard := crqTargets_card_eq_distinct true A l r
  obtain ⟨y, hy, _, _, _, _, _, hyOcc, hyOk, hyCov, hyInj, hyRep, _⟩ :=
    crqQueryCode_spec true hn hlr hr hfit hfitOut hout_disj hqRep hqN hqCb hqL hqR hqOut
  rw [hcard] at hy hyOcc hyOk hyCov hyInj
  exact ⟨y, hy, hyOcc,
    fun k hk ↦ isCRQTarget_true_iff.1 (hyOk k hk),
    fun w' h1 h2 h3 ↦ hyCov w' (isCRQTarget_true_iff.2 ⟨h1, h2, h3⟩),
    hyInj, hyRep⟩

/-! ### Joint non-vacuity witness for Theorem 2 -/

/-- Joint non-vacuity witness for Theorem 2: on `A = [2, 0, 2, 1, 0, 2]` (`n = 6, u = 3`),
preprocessing and querying `[1, 5]` returns `occ = 3` distinct first occurrences `{1, 2, 3}` (and
the last-occurrence dual returns `{3, 4, 5}`). -/
theorem thm_muthukrishnan_witness :
    let A : ℕ → ℕ := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 0 | _ => 2
    ∃ s yF yL : Data 34,
      ExecWithin 10 (crqPreprocCode false)
        { regs := fun r ↦ if r = cA then 0 else if r = cN then 6
            else if r = cU then 3 else if r = cCb then 10 else 0
          mem := fun a ↦ if a < 6 then A a else 0 } s 1915 ∧
      CRQRep false A 6 10 s.mem ∧
      yF.regs cOcc = 3 ∧
      (∀ k < 3, yF.mem (100 + k) ∈ ({1, 2, 3} : Finset ℕ)) ∧
      yL.regs cOcc = 3 ∧
      (∀ k < 3, yL.mem (100 + k) ∈ ({3, 4, 5} : Finset ℕ)) := by
  intro A
  let x₀ : Data 34 :=
    { regs := fun r ↦ if r = cA then 0 else if r = cN then 6
        else if r = cU then 3 else if r = cCb then 10 else 0
      mem := fun a ↦ if a < 6 then A a else 0 }
  have hfit : Fits 10 (10 + crqSpace 6 3) := by exact show 10 + (11 * 6 + 3 + 7) < 2 ^ 10 by decide
  have hfitA : Fits 10 (0 + 6) := show 0 + 6 < 2 ^ 10 by decide
  have hfitOut : Fits 10 (100 + 6) := show 100 + 6 < 2 ^ 10 by decide
  have hAlt : ∀ i < 6, A i < 3 := fun i hi ↦ by interval_cases i <;> decide
  have hAdisj : ∀ i < 6, ¬ (Block.mk 10 (crqSpace 6 3)).Owns (0 + i) := fun i hi ho ↦ by
    simp only [Block.Owns] at ho; lia
  have houtDisj : ∀ a, (Block.mk 100 6).Owns a → ¬ (Block.mk 10 (11 * 6 + 7)).Owns a :=
    fun a h1 h2 ↦ by simp only [Block.Owns] at h1 h2; lia
  obtain ⟨_, s, hs, hrepF, _, hqF⟩ := thm_muthukrishnan (n := 6) (u := 3) (c := 1) (w := 10)
    (aBase := 0) (cb := 10) (A := A) (by lia) (by lia) (by lia) hAlt hfit hfitA hAdisj
    (x₀ := x₀) (by decide) (by decide) (by decide) (by decide) (fun i hi ↦ by simp [x₀, hi])
  obtain ⟨_, sL, _, hrepL, _, hqL⟩ := crqLast_spec (n := 6) (u := 3) (c := 1) (w := 10)
    (aBase := 0) (cb := 10) (A := A) (by lia) (by lia) (by lia) hAlt hfit hfitA hAdisj
    (x₀ := x₀) (by decide) (by decide) (by decide) (by decide) (fun i hi ↦ by simp [x₀, hi])
  let qF : Data 34 :=
    { regs := fun r ↦ if r = cN then 6 else if r = cCb then 10
        else if r = cL then 1 else if r = cR then 5 else if r = cOut then 100 else 0
      mem := s.mem }
  let qL : Data 34 :=
    { regs := fun r ↦ if r = cN then 6 else if r = cCb then 10
        else if r = cL then 1 else if r = cR then 5 else if r = cOut then 100 else 0
      mem := sL.mem }
  obtain ⟨yF, _, hyFOcc, hyFOk, _, _, _⟩ := hqF 1 5 100 qF (by lia) (by lia) hfitOut houtDisj
    hrepF (by simp [qF]) (by simp [qF]) (by simp [qF]) (by simp [qF]) (by simp [qF])
  obtain ⟨yL, _, hyLOcc, hyLOk, _, _, _⟩ := hqL 1 5 100 qL (by lia) (by lia) hfitOut houtDisj
    hrepL (by simp [qL]) (by simp [qL]) (by simp [qL]) (by simp [qL]) (by simp [qL])
  have hcard3 : ((Finset.Icc 1 5).image A).card = 3 := by decide
  rw [hcard3] at hyFOcc hyFOk hyLOcc hyLOk
  refine ⟨s, yF, yL, hs.mono (by omega), hrepF, hyFOcc, ?_, hyLOcc, ?_⟩
  · intro k hk
    have ⟨h1, h2, h3⟩ := hyFOk k hk
    have hw : yF.mem (100 + k) = 1 ∨ yF.mem (100 + k) = 2 ∨ yF.mem (100 + k) = 3 := by
      set v := yF.mem (100 + k)
      interval_cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl (h3 1 (by omega) (by omega))
      · exact absurd rfl (h3 2 (by omega) (by omega))
    rcases hw with h | h | h <;> simp [h]
  · intro k hk
    have ⟨h1, h2, h3⟩ := hyLOk k hk
    have hw : yL.mem (100 + k) = 3 ∨ yL.mem (100 + k) = 4 ∨ yL.mem (100 + k) = 5 := by
      set v := yL.mem (100 + k)
      interval_cases v
      · exact absurd rfl (h3 4 (by omega) (by omega))
      · exact absurd rfl (h3 5 (by omega) (by omega))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hw with h | h | h <;> simp [h]

end Papers.arxiv_2607_01007
