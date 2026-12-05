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

public import Papers.arxiv_2607_01007.RMQ
public import CslibFrontier.Computability.WordRAM.RegisterFrame
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Finset.Max

/-!
# Muthukrishnan's Colored Range Queries (Theorem 2 & Appendix A)

This module formalizes **Theorem 2** (`thm:muthukrishnan`, `main.tex:171–173`, Appendix A
`main.tex:374–385`) together with its last-occurrence dual (`main.tex:185`), unconditionally on the
standard Word-RAM (`Cslib.WordRAM.Code .standard 34`) using the `O(n)`-preprocessing / `O(1)`-query
RMQ engine from `RMQ.lean`.

## Main definitions

* `Papers.arxiv_2607_01007.IsCRQTarget`: exact first-occurrence (`isLast = false`) and
  last-occurrence (`isLast = true`) predicate on `A[l..r]`.
* `Papers.arxiv_2607_01007.crqSpace`: total workspace size `11 * n + u + 7` words.
* `Papers.arxiv_2607_01007.CRQRep`: representation invariant storing predecessor array `P`
  (resp. successor array `S`) and its `RMQRep`.
* `Papers.arxiv_2607_01007.crqPreprocCode`, `Papers.arxiv_2607_01007.crqQueryCode`:
  Word-RAM preprocessing and iterative explicit-stack query programs.

## Main results

* `Papers.arxiv_2607_01007.crqPreprocCode_spec`: builds `CRQRep` in `O(n + u)` instructions.
* `Papers.arxiv_2607_01007.crqQueryCode_spec`: answers any `[l, r]` query in `O(1 + occ)`
  instructions with exact duplicate-free output matching `IsCRQTarget` and preserving `CRQRep`.
* `Papers.arxiv_2607_01007.thm_muthukrishnan`: **Theorem 2** (`O(n)` preprocessing time/space
  for `u ≤ c * n`, `O(1 + occ)` first-occurrence queries).
* `Papers.arxiv_2607_01007.crqLast_spec`: last-occurrence dual used by Lemma 2.
* `Papers.arxiv_2607_01007.thm_muthukrishnan_witness`: concrete joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM

/-! ### Specification predicates, layout, and `CRQRep` -/

/-- Index `w ∈ [l, r]` is a colored-range query target: first occurrence of `A w` in `[l, r]`
(`isLast = false`) or last occurrence of `A w` in `[l, r]` (`isLast = true`). -/
@[expose]
def IsCRQTarget (isLast : Bool) (A : ℕ → ℕ) (l r w : ℕ) : Prop :=
  l ≤ w ∧ w ≤ r ∧
  if isLast then (∀ j, w < j → j ≤ r → A j ≠ A w)
  else (∀ j, l ≤ j → j < w → A j ≠ A w)

theorem isCRQTarget_false_iff {A : ℕ → ℕ} {l r w : ℕ} :
    IsCRQTarget false A l r w ↔ l ≤ w ∧ w ≤ r ∧ ∀ j, l ≤ j → j < w → A j ≠ A w :=
  Iff.rfl

theorem isCRQTarget_true_iff {A : ℕ → ℕ} {l r w : ℕ} :
    IsCRQTarget true A l r w ↔ l ≤ w ∧ w ≤ r ∧ ∀ j, w < j → j ≤ r → A j ≠ A w :=
  Iff.rfl

/-- Finite set of all colored-range query target indices in `[l, r]`. -/
@[expose]
noncomputable def crqTargets (isLast : Bool) (A : ℕ → ℕ) (l r : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (IsCRQTarget isLast A l r) (Classical.decPred _) (Finset.Icc l r)

theorem mem_crqTargets {isLast : Bool} {A : ℕ → ℕ} {l r w : ℕ} :
    w ∈ crqTargets isLast A l r ↔ IsCRQTarget isLast A l r w := by
  simp only [crqTargets, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨h.1, h.2.1⟩, h⟩

/-- The number of first (or last) occurrences in `[l, r]` equals the number of distinct values
`(Finset.Icc l r).image A`. -/
theorem crqTargets_card_eq_distinct (isLast : Bool) (A : ℕ → ℕ) (l r : ℕ) :
    (crqTargets isLast A l r).card = ((Finset.Icc l r).image A).card := by
  classical
  refine Finset.card_bij (fun w _ ↦ A w) ?_ ?_ ?_
  · intro w hw
    rw [mem_crqTargets] at hw
    exact Finset.mem_image.2 ⟨w, Finset.mem_Icc.2 ⟨hw.1, hw.2.1⟩, rfl⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [mem_crqTargets] at hw₁ hw₂
    cases isLast
    · simp only [IsCRQTarget, Bool.false_eq_true, ↓reduceIte] at hw₁ hw₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hw₂.2.2 w₁ hw₁.1 hlt heq
      · exact hw₁.2.2 w₂ hw₂.1 hgt heq.symm
    · simp only [IsCRQTarget, ↓reduceIte] at hw₁ hw₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hw₁.2.2 w₂ hlt hw₂.2.1 heq.symm
      · exact hw₂.2.2 w₁ hgt hw₁.2.1 heq
  · intro c hc
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hc
    let S := (Finset.Icc l r).filter (fun j ↦ A j = A j₀)
    have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨hj₀, rfl⟩⟩
    cases isLast
    · let w := S.min' hS
      have hwS : w ∈ S := S.min'_mem hS
      have hwIcc : w ∈ Finset.Icc l r := (Finset.mem_filter.1 hwS).1
      have ⟨hwl, hwr⟩ := Finset.mem_Icc.1 hwIcc
      have hwA : A w = A j₀ := (Finset.mem_filter.1 hwS).2
      refine ⟨w, mem_crqTargets.2 ?_, hwA⟩
      refine ⟨hwl, hwr, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro j hj1 hj2 hAj
      have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, by omega⟩, hAj.trans hwA⟩
      have hle : w ≤ j := S.min'_le j hjS
      omega
    · let w := S.max' hS
      have hwS : w ∈ S := S.max'_mem hS
      have hwIcc : w ∈ Finset.Icc l r := (Finset.mem_filter.1 hwS).1
      have ⟨hwl, hwr⟩ := Finset.mem_Icc.1 hwIcc
      have hwA : A w = A j₀ := (Finset.mem_filter.1 hwS).2
      refine ⟨w, mem_crqTargets.2 ?_, hwA⟩
      refine ⟨hwl, hwr, ?_⟩
      simp only [↓reduceIte]
      intro j hj1 hj2 hAj
      have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hj2⟩, hAj.trans hwA⟩
      have hle : j ≤ w := S.le_max' j hjS
      omega

/-- Exact predecessor value `P[i]`: `0` if `A[i]` has no earlier occurrence, else `p + 1` for the
largest `p < i` with `A[p] = A[i]`. -/
@[expose]
def IsPredVal (A : ℕ → ℕ) (i val : ℕ) : Prop :=
  val ≤ i ∧
  (val = 0 → ∀ j < i, A j ≠ A i) ∧
  (0 < val → A (val - 1) = A i ∧ ∀ j, val - 1 < j → j < i → A j ≠ A i)

/-- Exact successor value `S[i]`: `n` if `A[i]` has no later occurrence in `[0, n)`, else the
smallest `q > i` with `q < n` and `A[q] = A[i]`. -/
@[expose]
def IsSuccVal (A : ℕ → ℕ) (n i val : ℕ) : Prop :=
  i < val ∧ val ≤ n ∧
  (val = n → ∀ j, i < j → j < n → A j ≠ A i) ∧
  (val < n → A val = A i ∧ ∀ j, i < j → j < val → A j ≠ A i)

theorem isPredVal_le_iff {A : ℕ → ℕ} {l r w val : ℕ} (hlw : l ≤ w) (hwr : w ≤ r)
    (hp : IsPredVal A w val) :
    val ≤ l ↔ IsCRQTarget false A l r w := by
  have hp1 := hp.1
  simp only [IsCRQTarget, Bool.false_eq_true, ↓reduceIte, hlw, hwr, true_and]
  constructor
  · intro hle j hj1 hj2
    by_cases hv0 : val = 0
    · exact hp.2.1 hv0 j hj2
    · exact (hp.2.2 (by omega)).2 j (by omega) hj2
  · intro hfirst
    by_cases hv0 : val = 0
    · omega
    · have ⟨hAeq, _⟩ := hp.2.2 (by omega)
      by_contra hgt
      exact hfirst (val - 1) (by omega) (by omega) hAeq

theorem isSuccVal_gt_iff {A : ℕ → ℕ} {n l r w val : ℕ} (hlw : l ≤ w) (hwr : w ≤ r) (hrn : r < n)
    (hs : IsSuccVal A n w val) :
    r < val ↔ IsCRQTarget true A l r w := by
  have hs1 := hs.1
  have hs2 := hs.2.1
  simp only [IsCRQTarget, ↓reduceIte, hlw, hwr, true_and]
  constructor
  · intro hgt j hj1 hj2
    by_cases hvn : val = n
    · exact hs.2.2.1 hvn j hj1 (by omega)
    · exact (hs.2.2.2 (by omega)).2 j hj1 (by omega)
  · intro hlast
    by_cases hvn : val = n
    · omega
    · have ⟨hAeq, _⟩ := hs.2.2.2 (by omega)
      by_contra hle
      exact hlast val hs1 (by omega) hAeq

theorem isPredVal_of_eq {A₁ A₂ : ℕ → ℕ} {i p : ℕ} (h : IsPredVal A₁ i p)
    (heq : ∀ j ≤ i, A₁ j = A₂ j) : IsPredVal A₂ i p := by
  have hp1 := h.1
  exact ⟨hp1, fun h0 j hj ↦ by
    rw [← heq j (by omega), ← heq i le_rfl]; exact h.2.1 h0 j hj,
    fun hp ↦ ⟨by rw [← heq (p - 1) (by omega), ← heq i le_rfl]; exact (h.2.2 hp).1,
      fun j h1 h2 ↦ by rw [← heq j (by omega), ← heq i le_rfl]; exact (h.2.2 hp).2 j h1 h2⟩⟩

theorem isSuccVal_of_eq {A₁ A₂ : ℕ → ℕ} {n i s : ℕ} (h : IsSuccVal A₁ n i s) (hi : i < n)
    (heq : ∀ j < n, A₁ j = A₂ j) : IsSuccVal A₂ n i s :=
  ⟨h.1, h.2.1, fun hm j h1 h2 ↦ by
    rw [← heq j h2, ← heq i hi]; exact h.2.2.1 hm j h1 h2,
    fun hlt ↦ ⟨by rw [← heq s hlt, ← heq i hi]; exact (h.2.2.2 hlt).1,
      fun j h1 h2 ↦ by rw [← heq j (by omega), ← heq i hi]; exact (h.2.2.2 hlt).2 j h1 h2⟩⟩

/-- Base address of predecessor/successor array `P`/`S` inside `CRQRep`. -/
abbrev crqPSAddr (cb : ℕ) : ℕ := cb
/-- Base address of the embedded RMQ workspace inside `CRQRep`. -/
abbrev crqRmqAddr (cb n : ℕ) : ℕ := cb + n
/-- Base address of the explicit-stack left-endpoint array inside `CRQRep`. -/
abbrev crqStkLAddr (cb n : ℕ) : ℕ := cb + 9 * n + 7
/-- Base address of the explicit-stack right-endpoint array inside `CRQRep`. -/
abbrev crqStkRAddr (cb n : ℕ) : ℕ := cb + 10 * n + 7
/-- Base address of the `last[v]` scratch array used during CRQ preprocessing. -/
abbrev crqLastAddr (cb n : ℕ) : ℕ := cb + 11 * n + 7
/-- Total word footprint of `CRQRep` for length `n` and universe `u`. -/
abbrev crqSpace (n u : ℕ) : ℕ := 11 * n + u + 7

/-- Complete memory representation invariant for `O(1 + occ)` colored range queries
(`isLast = false` for first occurrences via `P` + RMQ-min; `isLast = true` for last occurrences
via `S` + RMQ-max). -/
structure CRQRep (isLast : Bool) (A : ℕ → ℕ) (n cb : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Exact predecessor/successor array stored at `[cb, cb + n)`. -/
  ps_ok : ∀ i < n,
    if isLast then IsSuccVal A n i (mem (crqPSAddr cb + i))
    else IsPredVal A i (mem (crqPSAddr cb + i))
  /-- RMQ structure on `P` (min) or `S` (max) stored at `[cb + n, cb + 9*n + 7)`. -/
  rmq_ok : RMQRep isLast (fun i ↦ mem (crqPSAddr cb + i)) n (crqRmqAddr cb n) mem

/-! ### Register bank (`Fin 34`) with disjoint embedded RMQ bank `14..33` -/

namespace CRQReg

/-- Base address of input array `A`. -/ abbrev cA : Fin 34 := ⟨0, by decide⟩
/-- Length `n` of input array `A`. -/ abbrev cN : Fin 34 := ⟨1, by decide⟩
/-- Universe upper bound `u` on entries of `A`. -/ abbrev cU : Fin 34 := ⟨2, by decide⟩
/-- Base address `cb` of the `CRQRep` workspace. -/ abbrev cCb : Fin 34 := ⟨3, by decide⟩
/-- Query left endpoint `l`. -/ abbrev cL : Fin 34 := ⟨4, by decide⟩
/-- Query right endpoint `r`. -/ abbrev cR : Fin 34 := ⟨5, by decide⟩
/-- Base address of the query output buffer. -/ abbrev cOut : Fin 34 := ⟨6, by decide⟩
/-- Output occurrence count `occ`. -/ abbrev cOcc : Fin 34 := ⟨7, by decide⟩
/-- Explicit-stack height `top`. -/ abbrev cTop : Fin 34 := ⟨8, by decide⟩
/-- Base address of stack left endpoints. -/ abbrev cStkL : Fin 34 := ⟨9, by decide⟩
/-- Base address of stack right endpoints. -/ abbrev cStkR : Fin 34 := ⟨10, by decide⟩
/-- Shifted threshold `l + 1`. -/ abbrev cL1 : Fin 34 := ⟨11, by decide⟩
/-- Constant register `1`. -/ abbrev cOne : Fin 34 := ⟨12, by decide⟩
/-- Constant register `0`. -/ abbrev cZero : Fin 34 := ⟨13, by decide⟩

/-- Disjoint embedding of the 20-register RMQ bank into registers `14..33`. -/
@[expose]
def rmqEmbed (i : Fin 20) : Fin 34 := ⟨14 + i.val, by omega⟩

theorem rmqEmbed_injective : Function.Injective rmqEmbed := fun i j h ↦ by
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [rmqEmbed] at this
  omega

/-- Embedded RMQ array base register. -/ abbrev cQA : Fin 34 := rmqEmbed RMQQueryReg.qA
/-- Embedded RMQ length register. -/ abbrev cQN : Fin 34 := rmqEmbed RMQQueryReg.qN
/-- Embedded RMQ workspace base register. -/ abbrev cQWb : Fin 34 := rmqEmbed RMQQueryReg.qWb
/-- Embedded RMQ left endpoint register. -/ abbrev cQL : Fin 34 := rmqEmbed RMQQueryReg.qL
/-- Embedded RMQ right endpoint register. -/ abbrev cQR : Fin 34 := rmqEmbed RMQQueryReg.qR
/-- Embedded RMQ output index register. -/ abbrev cQW : Fin 34 := rmqEmbed RMQQueryReg.qOut
/-- Scratch register `cS0`. -/ abbrev cS0 : Fin 34 := ⟨20, by decide⟩
/-- Scratch register `cS1`. -/ abbrev cS1 : Fin 34 := ⟨21, by decide⟩
/-- Scratch register `cS2`. -/ abbrev cS2 : Fin 34 := ⟨22, by decide⟩
/-- Scratch register `cS3`. -/ abbrev cS3 : Fin 34 := ⟨23, by decide⟩

end CRQReg

open CRQReg

/-! ### Phase 1: `O(n + u)` Preprocessing (`P`/`S` array + RMQ) -/

/-- Build predecessor array `P[0..n-1]` (`isLast = false`) or successor array `S[0..n-1]`
(`isLast = true`) at `cb` using scratch array `last[0..u-1]` at `cb + 11 * n + 7`. -/
@[expose]
def crqBuildPSCode (isLast : Bool) : Code .standard 34 :=
  if isLast then
    -- Compute `lastBase = cb + 11*n + 7`, fill `last[0..u-1] ← n`, then backward scan `n-1..0`
    (ram[
      cOne ← #1;
      cZero ← #0;
      cS0 ← #11;
      cS1 ← cS0 * cN;
      cS2 ← #7;
      cL1 ← cCb + cS1;
      cL1 ← cL1 + cS2;
      cS0 ← #0
    ]).seq ((Code.loop (.lt cS0 cU)
      (ram[
        cS1 ← cL1 + cS0;
        *cS1 ← cN;
        cS0 ← cS0 + cOne
      ])).seq ((ram[
      cS0 ← cN
    ]).seq (Code.loop (.lt cZero cS0)
      (ram[
        cS0 ← cS0 - cOne;
        cS1 ← cA + cS0;
        cS2 ← *cS1;
        cS1 ← cL1 + cS2;
        cS3 ← *cS1;
        *cS1 ← cS0;
        cS1 ← cCb + cS0;
        *cS1 ← cS3
      ]))))
  else
    -- Compute `lastBase = cb + 11*n + 7`, fill `last[0..u-1] ← 0`, then forward scan `0..n-1`
    (ram[
      cOne ← #1;
      cZero ← #0;
      cS0 ← #11;
      cS1 ← cS0 * cN;
      cS2 ← #7;
      cL1 ← cCb + cS1;
      cL1 ← cL1 + cS2;
      cS0 ← #0
    ]).seq ((Code.loop (.lt cS0 cU)
      (ram[
        cS1 ← cL1 + cS0;
        *cS1 ← cZero;
        cS0 ← cS0 + cOne
      ])).seq ((ram[
      cS0 ← #0
    ]).seq (Code.loop (.lt cS0 cN)
      (ram[
        cS1 ← cA + cS0;
        cS2 ← *cS1;
        cS1 ← cL1 + cS2;
        cS3 ← *cS1;
        cS2 ← cS0 + cOne;
        *cS1 ← cS2;
        cS1 ← cCb + cS0;
        *cS1 ← cS3;
        cS0 ← cS0 + cOne
      ]))))

/-- Complete `O(n + u)` colored-range query preprocessor (`isLast = false` for Theorem 2,
`isLast = true` for last-occurrence dual). -/
@[expose]
def crqPreprocCode (isLast : Bool) : Code .standard 34 :=
  (crqBuildPSCode isLast).seq
    ((ram[
      cQA ← cCb;
      cQN ← cN;
      cQWb ← cCb + cN
    ]).seq ((rmqPreprocCode isLast).rename rmqEmbed))

private theorem crqBuildPSCode_spec (isLast : Bool) {n u w aBase cb : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hA_lt : ∀ i < n, A i < u)
    (hfit : Fits w (cb + crqSpace n u)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk cb (crqSpace n u)).Owns (aBase + i))
    {x : Data 34} (hA : x.regs cA = aBase) (hN : x.regs cN = n)
    (hU : x.regs cU = u) (hCb : x.regs cCb = cb)
    (hmemA : ∀ i < n, x.mem (aBase + i) = A i) :
    ∃ y, ExecWithin w (crqBuildPSCode isLast) x y (11 * n + 5 * u + 20) ∧
      y.regs cA = aBase ∧ y.regs cN = n ∧ y.regs cU = u ∧ y.regs cCb = cb ∧
      (∀ i < n,
        if isLast then IsSuccVal A n i (y.mem (crqPSAddr cb + i))
        else IsPredVal A i (y.mem (crqPSAddr cb + i))) ∧
      Modifies (Block.mk cb (crqSpace n u)).footprint x.mem y.mem := by
  have hfitC : Fits w (cb + 11 * n + u + 7) := by
    have : cb + crqSpace n u = cb + 11 * n + u + 7 := by unfold crqSpace; omega
    rwa [← this]
  have hlast_addr : cb + 11 * n + 7 = crqLastAddr cb n := by unfold crqLastAddr; omega
  -- Shared setup (8 instructions)
  let initCode : Code .standard 34 :=
    ram[ cOne ← #1; cZero ← #0; cS0 ← #11; cS1 ← cS0 * cN;
         cS2 ← #7; cL1 ← cCb + cS1; cL1 ← cL1 + cS2; cS0 ← #0 ]
  obtain ⟨s₀, hs₀, hs₀_mem, hs₀_A, hs₀_N, hs₀_U, hs₀_Cb, hs₀_1, hs₀_0, hs₀_L1, hs₀_S0⟩ :
      ∃ z, ExecWithin w initCode x z 8 ∧ z.mem = x.mem ∧
        z.regs cA = aBase ∧ z.regs cN = n ∧ z.regs cU = u ∧ z.regs cCb = cb ∧
        z.regs cOne = 1 ∧ z.regs cZero = 0 ∧ z.regs cL1 = crqLastAddr cb n ∧ z.regs cS0 = 0 := by
      refine WP.exists_execWithin (by
      dsimp only [initCode]
      wram_exec [hN, hCb]
      exact ⟨rfl, by
        wram_simp [hA], by wram_simp [hN], by wram_simp [hU], by wram_simp [hCb],
        by wram_simp, by wram_simp, by wram_simp [hlast_addr], by wram_simp⟩)
  cases isLast
  · -- `isLast = false`: predecessor array `P`
    dsimp only [crqBuildPSCode, Bool.false_eq_true, ↓reduceIte]
    -- Loop 1: zero `last[0..u-1]`
    let ZInv (k : ℕ) (s : Data 34) : Prop :=
      s.regs cA = aBase ∧ s.regs cN = n ∧ s.regs cU = u ∧ s.regs cCb = cb ∧
      s.regs cOne = 1 ∧ s.regs cZero = 0 ∧ s.regs cL1 = crqLastAddr cb n ∧ k ≤ u ∧
      (∀ c < k, s.mem (crqLastAddr cb n + c) = 0) ∧
      Modifies (Block.mk cb (crqSpace n u)).footprint x.mem s.mem
    let zBody : Code .standard 34 := ram[ cS1 ← cL1 + cS0; *cS1 ← cZero; cS0 ← cS0 + cOne ]
    have hZ0 : ZInv (s₀.regs cS0) s₀ := by
      rw [hs₀_S0]
      exact ⟨hs₀_A, hs₀_N, hs₀_U, hs₀_Cb, hs₀_1, hs₀_0, hs₀_L1, Nat.zero_le _,
        fun _ h ↦ by omega, by rw [hs₀_mem]; exact fun _ _ ↦ rfl⟩
    obtain ⟨s₁, hs₁, hZs₁, _⟩ := ExecWithin.loop_count (w := w) (index := cS0) (limit := cU)
      (N := u) (T := 3) (body := zBody) ZInv (fun s hs ↦ hs.2.2.1) (by
      intro s hs hlt
      obtain ⟨srA, srN, srU, srCb, sr1, sr0, srL1, _, hzero, hmod⟩ := hs
      set c := s.regs cS0 with hc_reg
      refine WP.exists_execWithin (by
        dsimp only [zBody]
        wram_exec [sr1, sr0, srL1, ← hc_reg]
        · refine ⟨⟨by wram_simp [srA], by
            wram_simp [srN], by wram_simp [srU],
            by wram_simp [srCb], by wram_simp [sr1], by wram_simp [sr0], by wram_simp [srL1],
            by omega, ?_, ?_⟩, by wram_simp [← hc_reg]⟩
          · intro c' hc'
            by_cases hceq : c' = c
            · subst hceq; wram_simp
            · have hne : crqLastAddr cb n + c' ≠ crqLastAddr cb n + c := by
                omega
              wram_simp [hne]; exact hzero c' (by omega)
          · intro a ha
            have hne : a ≠ crqLastAddr cb n + c := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h, crqLastAddr, crqSpace]; omega)
            wram_simp [hne]; exact hmod a ha))
      (by rw [hs₀_S0]; exact Nat.zero_le _) hZ0
    -- Reset `cS0 ← 0` (1 instr)
    obtain ⟨s₂, hs₂, hs₂_mem, hs₂_r⟩ :
        ∃ z, ExecWithin (B := .standard) w (ram[ cS0 ← #0 ]) s₁ z 1 ∧ z.mem = s₁.mem ∧
          (z.regs cA = aBase ∧ z.regs cN = n ∧ z.regs cU = u ∧ z.regs cCb = cb ∧
           z.regs cOne = 1 ∧ z.regs cL1 = crqLastAddr cb n ∧ z.regs cS0 = 0) := by
        refine WP.exists_execWithin (by
        wram_exec
        exact ⟨rfl, by
          wram_simp [hZs₁.1], by wram_simp [hZs₁.2.1], by wram_simp [hZs₁.2.2.1],
          by wram_simp [hZs₁.2.2.2.1], by wram_simp [hZs₁.2.2.2.2.1],
          by wram_simp [hZs₁.2.2.2.2.2.2.1], by wram_simp⟩)
    -- Loop 2: forward scan `i = 0 .. n - 1`
    let FInv (k : ℕ) (s : Data 34) : Prop :=
      s.regs cA = aBase ∧ s.regs cN = n ∧ s.regs cU = u ∧ s.regs cCb = cb ∧
      s.regs cOne = 1 ∧ s.regs cL1 = crqLastAddr cb n ∧ k ≤ n ∧
      (∀ c < u,
        let v := s.mem (crqLastAddr cb n + c)
        v ≤ k ∧ (v = 0 → ∀ j < k, A j ≠ c) ∧
        (0 < v → A (v - 1) = c ∧ ∀ j, v - 1 < j → j < k → A j ≠ c)) ∧
      (∀ i < k, IsPredVal A i (s.mem (crqPSAddr cb + i))) ∧
      Modifies (Block.mk cb (crqSpace n u)).footprint x.mem s.mem
    let fBody : Code .standard 34 :=
      ram[ cS1 ← cA + cS0; cS2 ← *cS1; cS1 ← cL1 + cS2; cS3 ← *cS1;
           cS2 ← cS0 + cOne; *cS1 ← cS2; cS1 ← cCb + cS0; *cS1 ← cS3; cS0 ← cS0 + cOne ]
    have hF0 : FInv (s₂.regs cS0) s₂ := by
      rw [hs₂_r.2.2.2.2.2.2]
      refine ⟨hs₂_r.1, hs₂_r.2.1, hs₂_r.2.2.1, hs₂_r.2.2.2.1, hs₂_r.2.2.2.2.1,
        hs₂_r.2.2.2.2.2.1, Nat.zero_le _, ?_, fun _ h ↦ by
        omega,
        by rw [hs₂_mem]; exact hZs₁.2.2.2.2.2.2.2.2.2⟩
      intro c hc
      rw [hs₂_mem, hZs₁.2.2.2.2.2.2.2.2.1 c hc]
      exact ⟨le_rfl, fun _ _ h ↦ by omega, fun h ↦ by omega⟩
    obtain ⟨y, hy, hFy, _⟩ := ExecWithin.loop_count (w := w) (index := cS0) (limit := cN)
      (N := n) (T := 9) (body := fBody) FInv (fun s hs ↦ hs.2.1) (by
      intro s hs hlt
      obtain ⟨srA, srN, srU, srCb, sr1, srL1, _, hlast, hpred, hmod⟩ := hs
      set i := s.regs cS0 with hi_reg
      have hmemAi : s.mem (aBase + i) = A i := by
        rw [hmod (aBase + i) (by rw [Block.mem_footprint]; exact hA_disj i hlt)]; exact hmemA i hlt
      have hAi_lt : A i < u := hA_lt i hlt
      have hne_last_ps : crqLastAddr cb n + A i ≠ crqPSAddr cb + i := by
        unfold crqLastAddr crqPSAddr; omega
      refine WP.exists_execWithin (by
        dsimp only [fBody]
        wram_exec [srA, srCb, sr1, srL1, ← hi_reg]
        · refine ⟨⟨by wram_simp [srA], by
            wram_simp [srN], by wram_simp [srU],
            by wram_simp [srCb], by wram_simp [sr1], by wram_simp [srL1], by omega, ?_, ?_, ?_⟩,
            by wram_simp [← hi_reg]⟩
          · intro c hc
            have hne_ps : crqLastAddr cb n + c ≠ cb + i := by unfold crqLastAddr; omega
            by_cases hceq : c = A i
            · subst hceq
              wram_simp [hmemAi, hne_ps]
              exact ⟨le_rfl, False.elim, fun _ j hj1 hj2 ↦ by omega⟩
            · have hne_l : crqLastAddr cb n + c ≠ crqLastAddr cb n + A i := by
                omega
              wram_simp [hmemAi, hne_ps, hne_l]
              have ⟨hv1, hv2, hv3⟩ := hlast c hc
              refine ⟨by omega, fun h0 j hj ↦ ?_, fun hpos ↦ ?_⟩
              · by_cases hji : j = i
                · subst hji; exact Ne.symm hceq
                · exact hv2 h0 j (by omega)
              · refine ⟨(hv3 hpos).1, fun j hj1 hj2 ↦ ?_⟩
                by_cases hji : j = i
                · subst hji; exact Ne.symm hceq
                · exact (hv3 hpos).2 j hj1 (by omega)
          · intro j hj
            by_cases hji : j = i
            · rw [hji]
              wram_simp [crqPSAddr, hmemAi]
              exact hlast (A i) hAi_lt
            · have hne1 : crqPSAddr cb + j ≠ cb + i := by
                unfold crqPSAddr; omega
              have hne2 : crqPSAddr cb + j ≠ crqLastAddr cb n + A i := by
                unfold crqPSAddr crqLastAddr; omega
              wram_simp [hmemAi, hne1, hne2]
              exact hpred j (by omega)
          · intro a ha
            have h1 : a ≠ cb + i := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h, crqSpace]; omega)
            have h2 : a ≠ crqLastAddr cb n + A i := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h, crqLastAddr, crqSpace]; omega)
            wram_simp [hmemAi, h1, h2]
            exact hmod a ha))
      (by rw [hs₂_r.2.2.2.2.2.2]; exact Nat.zero_le _) hF0
    have hchain := hs₀.seq (hs₁.seq (hs₂.seq hy))
    rw [hs₀_S0, hs₂_r.2.2.2.2.2.2, Nat.sub_zero, Nat.sub_zero] at hchain
    exact ⟨y, hchain.mono (by omega), hFy.1, hFy.2.1, hFy.2.2.1, hFy.2.2.2.1,
      fun i hi ↦ by
      simp only [Bool.false_eq_true, ↓reduceIte]; exact hFy.2.2.2.2.2.2.2.2.1 i hi,
      hFy.2.2.2.2.2.2.2.2.2⟩
  · -- `isLast = true`: successor array `S`
    dsimp only [crqBuildPSCode, ↓reduceIte]
    -- Loop 1: fill `last[0..u-1] ← n`
    let NInv (k : ℕ) (s : Data 34) : Prop :=
      s.regs cA = aBase ∧ s.regs cN = n ∧ s.regs cU = u ∧ s.regs cCb = cb ∧
      s.regs cOne = 1 ∧ s.regs cZero = 0 ∧ s.regs cL1 = crqLastAddr cb n ∧ k ≤ u ∧
      (∀ c < k, s.mem (crqLastAddr cb n + c) = n) ∧
      Modifies (Block.mk cb (crqSpace n u)).footprint x.mem s.mem
    let nBody : Code .standard 34 := ram[ cS1 ← cL1 + cS0; *cS1 ← cN; cS0 ← cS0 + cOne ]
    have hN0 : NInv (s₀.regs cS0) s₀ := by
      rw [hs₀_S0]
      exact ⟨hs₀_A, hs₀_N, hs₀_U, hs₀_Cb, hs₀_1, hs₀_0, hs₀_L1, Nat.zero_le _,
        fun _ h ↦ by omega, by rw [hs₀_mem]; exact fun _ _ ↦ rfl⟩
    obtain ⟨s₁, hs₁, hNs₁, _⟩ := ExecWithin.loop_count (w := w) (index := cS0) (limit := cU)
      (N := u) (T := 3) (body := nBody) NInv (fun s hs ↦ hs.2.2.1) (by
      intro s hs hlt
      obtain ⟨srA, srN, srU, srCb, sr1, sr0, srL1, _, hfill, hmod⟩ := hs
      set c := s.regs cS0 with hc_reg
      refine WP.exists_execWithin (by
        dsimp only [nBody]
        wram_exec [srN, sr1, srL1, ← hc_reg]
        · refine ⟨⟨by wram_simp [srA], by
            wram_simp [srN], by wram_simp [srU],
            by wram_simp [srCb], by wram_simp [sr1], by wram_simp [sr0], by wram_simp [srL1],
            by omega, ?_, ?_⟩, by wram_simp [← hc_reg]⟩
          · intro c' hc'
            by_cases hceq : c' = c
            · subst hceq; wram_simp
            · have hne : crqLastAddr cb n + c' ≠ crqLastAddr cb n + c := by
                omega
              wram_simp [hne]; exact hfill c' (by omega)
          · intro a ha
            have hne : a ≠ crqLastAddr cb n + c := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h, crqLastAddr, crqSpace]; omega)
            wram_simp [hne]; exact hmod a ha))
      (by rw [hs₀_S0]; exact Nat.zero_le _) hN0
    -- Set `cS0 ← n` (1 instr)
    obtain ⟨s₂, hs₂, hs₂_mem, hs₂_r⟩ :
        ∃ z, ExecWithin (B := .standard) w (ram[ cS0 ← cN ]) s₁ z 1 ∧ z.mem = s₁.mem ∧
          (z.regs cA = aBase ∧ z.regs cN = n ∧ z.regs cU = u ∧ z.regs cCb = cb ∧
           z.regs cOne = 1 ∧ z.regs cZero = 0 ∧ z.regs cL1 = crqLastAddr cb n ∧
           z.regs cS0 = n) := by
        refine WP.exists_execWithin (by
        wram_exec [hNs₁.2.1]
        exact ⟨rfl, by
          wram_simp [hNs₁.1], by wram_simp [hNs₁.2.1], by wram_simp [hNs₁.2.2.1],
          by wram_simp [hNs₁.2.2.2.1], by wram_simp [hNs₁.2.2.2.2.1],
          by wram_simp [hNs₁.2.2.2.2.2.1], by wram_simp [hNs₁.2.2.2.2.2.2.1], by wram_simp⟩)
    -- Loop 2: backward scan `s.regs cS0` from `n` down to `0`
    let BInv (s : Data 34) : Prop :=
      let rem := s.regs cS0
      s.regs cA = aBase ∧ s.regs cN = n ∧ s.regs cU = u ∧ s.regs cCb = cb ∧
      s.regs cOne = 1 ∧ s.regs cZero = 0 ∧ s.regs cL1 = crqLastAddr cb n ∧ rem ≤ n ∧
      (∀ c < u,
        let v := s.mem (crqLastAddr cb n + c)
        rem ≤ v ∧ v ≤ n ∧ (v = n → ∀ j, rem ≤ j → j < n → A j ≠ c) ∧
        (v < n → A v = c ∧ ∀ j, rem ≤ j → j < v → A j ≠ c)) ∧
      (∀ i, rem ≤ i → i < n → IsSuccVal A n i (s.mem (crqPSAddr cb + i))) ∧
      Modifies (Block.mk cb (crqSpace n u)).footprint x.mem s.mem
    let bBody : Code .standard 34 :=
      ram[ cS0 ← cS0 - cOne; cS1 ← cA + cS0; cS2 ← *cS1; cS1 ← cL1 + cS2;
           cS3 ← *cS1; *cS1 ← cS0; cS1 ← cCb + cS0; *cS1 ← cS3 ]
    have hB0 : BInv s₂ := by
      refine ⟨hs₂_r.1, hs₂_r.2.1, hs₂_r.2.2.1, hs₂_r.2.2.2.1, hs₂_r.2.2.2.2.1,
        hs₂_r.2.2.2.2.2.1, hs₂_r.2.2.2.2.2.2.1, by rw [hs₂_r.2.2.2.2.2.2.2], ?_,
        fun i hi1 hi2 ↦ by
        rw [hs₂_r.2.2.2.2.2.2.2] at hi1; omega,
        by rw [hs₂_mem]; exact hNs₁.2.2.2.2.2.2.2.2.2⟩
      intro c hc
      rw [hs₂_mem, hNs₁.2.2.2.2.2.2.2.2.1 c hc, hs₂_r.2.2.2.2.2.2.2]
      exact ⟨le_rfl, le_rfl, fun _ j hj1 hj2 ↦ by omega, fun h ↦ by omega⟩
    obtain ⟨y, hy, hBy, hstopB⟩ := ExecWithin.loop_invariant (w := w) (cond := .lt cZero cS0)
      (body := bBody) (T := 8) BInv (fun s ↦ s.regs cS0) (by
      intro s hs hc
      obtain ⟨srA, srN, srU, srCb, sr1, sr0, srL1, hrem_le, hnxt, hsucc, hmod⟩ := hs
      set rem := s.regs cS0 with hrem_reg
      have hrem_pos : 0 < rem := by change s.regs cZero < s.regs cS0 at hc; rw [sr0] at hc; exact hc
      set i := rem - 1
      have hi_lt : i < n := by omega
      have hmemAi : s.mem (aBase + i) = A i := by
        rw [hmod (aBase + i) (by rw [Block.mem_footprint]; exact hA_disj i hi_lt)]
        exact hmemA i hi_lt
      have hAi_lt : A i < u := hA_lt i hi_lt
      refine WP.exists_execWithin (by
        dsimp only [bBody]
        wram_exec [srA, srCb, sr1, srL1, ← hrem_reg]
        · refine ⟨⟨by wram_simp [srA], by
            wram_simp [srN], by wram_simp [srU],
            by wram_simp [srCb], by wram_simp [sr1], by wram_simp [sr0], by wram_simp [srL1],
            by wram_simp; omega, ?_, ?_, ?_⟩, by wram_simp; omega⟩
          · intro c hc
            have hne_ps : crqLastAddr cb n + c ≠ cb + i := by unfold crqLastAddr; omega
            by_cases hceq : c = A i
            · subst hceq
              wram_simp [i, hmemAi, hne_ps]
              exact ⟨le_rfl, by omega, fun h ↦ by omega, fun _ j hj1 hj2 ↦ by omega⟩
            · have hne_l : crqLastAddr cb n + c ≠ crqLastAddr cb n + A i := by
                omega
              wram_simp [i, hmemAi, hne_ps, hne_l]
              have ⟨hv1, hv2, hv3, hv4⟩ := hnxt c hc
              refine ⟨by omega, hv2, fun hvn j hj1 hj2 ↦ ?_, fun hvlt ↦ ?_⟩
              · by_cases hji : j = i
                · subst hji; exact Ne.symm hceq
                · exact hv3 hvn j (by omega) hj2
              · refine ⟨(hv4 hvlt).1, fun j hj1 hj2 ↦ ?_⟩
                by_cases hji : j = i
                · subst hji; exact Ne.symm hceq
                · exact (hv4 hvlt).2 j (by omega) hj2
          · intro j hj1 hj2
            wram_simp at hj1
            by_cases hji : j = i
            · subst hji
              wram_simp [crqPSAddr, i, hmemAi]
              have ⟨hv1, hv2, hv3, hv4⟩ := hnxt (A (rem - 1)) hAi_lt
              refine ⟨by omega, hv2, fun hvn j' hj'1 hj'2 ↦ hv3 hvn j' (by omega) hj'2,
                fun hvlt ↦ ⟨(hv4 hvlt).1, fun j' hj'1 hj'2 ↦ (hv4 hvlt).2 j' (by omega) hj'2⟩⟩
            · have hne1 : crqPSAddr cb + j ≠ cb + i := by
                unfold crqPSAddr; omega
              have hne2 : crqPSAddr cb + j ≠ crqLastAddr cb n + A i := by
                unfold crqPSAddr crqLastAddr; omega
              wram_simp [i, hmemAi, hne1, hne2]
              exact hsucc j (by omega) hj2
          · intro a ha
            have h1 : a ≠ cb + i := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h, crqSpace]; omega)
            have h2 : a ≠ crqLastAddr cb n + A i := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h, crqLastAddr, crqSpace]; omega)
            wram_simp [i, hmemAi, h1, h2]
            exact hmod a ha)) hB0
    have hy0 : y.regs cS0 = 0 := by
      change ¬ y.regs cZero < y.regs cS0 at hstopB
      rw [hBy.2.2.2.2.2.1] at hstopB; omega
    have hchain := hs₀.seq (hs₁.seq (hs₂.seq hy))
    rw [hs₀_S0, hs₂_r.2.2.2.2.2.2.2, Nat.sub_zero] at hchain
    exact ⟨y, hchain.mono (by omega), hBy.1, hBy.2.1, hBy.2.2.1, hBy.2.2.2.1,
      fun i hi ↦ by
      simp only [↓reduceIte]; exact hBy.2.2.2.2.2.2.2.2.2.1 i (by omega) hi,
      hBy.2.2.2.2.2.2.2.2.2.2⟩

/-- **Linear-time CRQ preprocessing**: builds `CRQRep isLast A n cb y.mem` in at most
`295 * n + 5 * u + 115` Word-RAM instructions and `11 * n + u + 7` words of space. -/
theorem crqPreprocCode_spec (isLast : Bool) {n u w aBase cb : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hA_lt : ∀ i < n, A i < u)
    (hfit : Fits w (cb + crqSpace n u)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk cb (crqSpace n u)).Owns (aBase + i))
    {x : Data 34} (hA : x.regs cA = aBase) (hN : x.regs cN = n)
    (hU : x.regs cU = u) (hCb : x.regs cCb = cb)
    (hmemA : ∀ i < n, x.mem (aBase + i) = A i) :
    ∃ y, ExecWithin w (crqPreprocCode isLast) x y (295 * n + 5 * u + 115) ∧
      CRQRep isLast A n cb y.mem ∧
      Modifies (Block.mk cb (crqSpace n u)).footprint x.mem y.mem := by
  have hfitC : Fits w (cb + 11 * n + u + 7) := by
    have : cb + crqSpace n u = cb + 11 * n + u + 7 := by unfold crqSpace; lia
    rwa [← this]
  obtain ⟨s₁, hs₁, s₁A, s₁N, s₁U, s₁Cb, hps, hmod₁⟩ :=
    crqBuildPSCode_spec isLast hn hu hA_lt hfit hfitA hA_disj hA hN hU hCb hmemA
  -- Load RMQ arguments into embedded bank `14..16` (3 instructions)
  let loadArgs : Code .standard 34 := ram[ cQA ← cCb; cQN ← cN; cQWb ← cCb + cN ]
  obtain ⟨s₂, hs₂, hs₂_mem, hs₂_qa, hs₂_qn, hs₂_qwb⟩ :
      ∃ z, ExecWithin w loadArgs s₁ z 3 ∧ z.mem = s₁.mem ∧
        z.regs cQA = cb ∧ z.regs cQN = n ∧ z.regs cQWb = crqRmqAddr cb n := by
      refine WP.exists_execWithin (by
      dsimp only [loadArgs]
      wram_exec [s₁N, s₁Cb]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp [crqRmqAddr]⟩)
  -- Run `rmqPreprocCode isLast` on `PS[0..n-1]` at `cb` with workspace `cb + n`
  have hfit_rmq : Fits w (crqRmqAddr cb n + rmqSpace n) := hfitC.of_le (by unfold crqRmqAddr; lia)
  have hfit_ps : Fits w (cb + n) := hfitC.of_le (by lia)
  have hps_disj : ∀ i < n, ¬ (Block.mk (crqRmqAddr cb n) (rmqSpace n)).Owns (cb + i) :=
    fun i hi ho ↦ by have := ho.1; dsimp only [crqRmqAddr] at this; lia
  obtain ⟨yRmq, hyRmq, hRmqRep, hmodRmq⟩ :=
    rmqPreprocCode_spec isLast (n := n) (w := w) (aBase := cb) (wb := crqRmqAddr cb n)
      (A := fun i ↦ s₁.mem (crqPSAddr cb + i)) hn hfit_rmq hfit_ps hps_disj
      (x := s₂.comap rmqEmbed)
      (by change s₂.regs cQA = cb; exact hs₂_qa)
      (by change s₂.regs cQN = n; exact hs₂_qn)
      (by change s₂.regs cQWb = crqRmqAddr cb n; exact hs₂_qwb)
      (fun i _ ↦ by change s₂.mem (cb + i) = s₁.mem (crqPSAddr cb + i); rw [hs₂_mem, crqPSAddr])
  let y := yRmq.extend rmqEmbed s₂
  have hy_exec : ExecWithin w ((rmqPreprocCode isLast).rename rmqEmbed) s₂ y (284 * n + 88) :=
    hyRmq.rename rmqEmbed_injective
  have hps_preserved : ∀ i < n, y.mem (crqPSAddr cb + i) = s₁.mem (crqPSAddr cb + i) := by
    intro i hi
    change yRmq.mem (crqPSAddr cb + i) = s₁.mem (crqPSAddr cb + i)
    rw [hmodRmq (crqPSAddr cb + i) (by
      simp only [Block.mem_footprint, Block.Owns, crqPSAddr, crqRmqAddr]; lia)]
    exact congrFun hs₂_mem _
  have hfull : ExecWithin w (crqPreprocCode isLast) x y
      ((11 * n + 5 * u + 20) + (3 + (284 * n + 88))) :=
    hs₁.seq (hs₂.seq hy_exec)
  refine ⟨y, hfull.mono (by lia), ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [hps_preserved i hi]; exact hps i hi
  · -- `y.mem` equals `yRmq.mem`, and `y.mem (cb + i) = s₁.mem (cb + i)` for `i < n`
    have heqA : ∀ i < n, yRmq.mem (crqPSAddr cb + i) = s₁.mem (crqPSAddr cb + i) := by
      simpa only [y, Data.extend_mem] using hps_preserved
    dsimp only [y]
    rw [Data.extend_mem]
    refine ⟨hRmqRep.hdr_b, hRmqRep.hdr_twoB, hRmqRep.hdr_m, hRmqRep.hdr_L,
      hRmqRep.lsb_ok, hRmqRep.log_ok, ?_, ?_⟩
    · intro r hr
      have ⟨h1, h2⟩ := hRmqRep.mask_ok r hr
      refine ⟨h1, fun offL hoffL ↦ ?_⟩
      have ⟨hp, hd⟩ := h2 offL hoffL
      refine ⟨hp, fun d hlsb ↦ ?_⟩
      have ⟨hle, hopt⟩ := hd d hlsb
      refine ⟨hle, fun t ht1 ht2 ↦ ?_⟩
      have hidx_lt : r / rmqB n * rmqB n + offL + d < n := by
        have hdm : r / rmqB n * rmqB n + r % rmqB n = r := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod r (rmqB n)
        omega
      dsimp only
      rw [heqA _ hidx_lt, heqA t (by omega)]
      exact hopt t ht1 ht2
    · intro k hk j hj
      have ⟨h1, h2, h3⟩ := hRmqRep.st_ok k hk j hj
      refine ⟨h1, h2, fun t ht1 ht2 ↦ ?_⟩
      have hidx_lt : yRmq.mem (rmqStAddr (crqRmqAddr cb n) n + k * rmqM n + j) < n :=
        lt_of_lt_of_le h2 (Nat.min_le_left _ _)
      have ht_lt : t < n := lt_of_lt_of_le ht2 (Nat.min_le_left _ _)
      rw [heqA _ hidx_lt, heqA t ht_lt]
      exact h3 t ht1 ht2
  · intro a ha
    change yRmq.mem a = x.mem a
    simp only [Block.mem_footprint, Block.Owns, crqSpace] at ha
    rw [hmodRmq a (by simp only [Block.mem_footprint, Block.Owns, crqRmqAddr]; lia),
      Data.comap_mem, hs₂_mem,
      hmod₁ a (by simp only [Block.mem_footprint, Block.Owns, crqSpace]; lia)]


end Papers.arxiv_2607_01007
