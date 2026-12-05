module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.RadixMerge
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming Layered Dynamic Programming Multi-Tape TM Engine

This module combines `flatMapList`, `radixSort`, and `mergeSorted` from `RadixMerge.lean` into a
general multi-layer streaming DP engine (`dpLayerStep`, `layeredDP`) and linear weight summation
(`sumWeights`), achieving $O(S_{\max} \cdot \mathrm{poly}(l_{\max}))$ multi-tape TM time with
zero quadratic blowup in the table size $S_{\max}$.

## Main definitions

* `dpLayerStep`: one expand–radixSort–merge layer transition.
* `layeredDP`: `steps`-fold iteration of `dpLayerStep`.
* `sumWeights`: linear streaming sum of all entry weights in a DP table.

## Main results

* `dpLayerStep_spec`, `dpLayerStep_inO`: correctness and linear-in-table-size TM time bound for one
  DP layer.
* `layeredDP_inO`: multi-layer TM time bound proportional to `Smax * poly(lMax, steps, keyLen)`.
* `sumWeights_inO`: linear-in-table-size TM weight summation bound.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

section StreamingEngine

/-! ### Layered DP step, multi-layer iteration, and linear weight summation -/

/-- One layer transition of the streaming layered-DP engine: expand each `(key, weight)` entry via
`expand`, radix-sort on `keyLen` bits, and merge equal keys while dropping zero weights. -/
def dpLayerStep {σ : Type} (expand : σ × Entry → List Entry) (ctx : σ) (keyLen : ℕ)
    (L : List Entry) : List Entry :=
  mergeSorted (radixSort keyLen (flatMapList expand ctx L))

/-- Run `steps` layers of the streaming layered-DP engine starting from `initL`. -/
def layeredDP {σ : Type} (expand : σ × Entry → List Entry) (steps : ℕ) (ctx : σ) (keyLen : ℕ)
    (initL : List Entry) : List Entry :=
  (dpLayerStep expand ctx keyLen)^[steps] initL

/-- Zero-step equation for `layeredDP`. -/
theorem layeredDP_zero {σ : Type} (expand : σ × Entry → List Entry) (ctx : σ) (keyLen : ℕ)
    (initL : List Entry) : layeredDP expand 0 ctx keyLen initL = initL := by rfl

/-- Step equation for `layeredDP`. -/
theorem layeredDP_succ {σ : Type} (expand : σ × Entry → List Entry) (steps : ℕ) (ctx : σ)
    (keyLen : ℕ) (initL : List Entry) :
    layeredDP expand (steps + 1) ctx keyLen initL =
      dpLayerStep expand ctx keyLen (layeredDP expand steps ctx keyLen initL) := by
  unfold layeredDP
  rw [Function.iterate_succ_apply']

/-- Complete semantic specification of one layer transition `dpLayerStep`. -/
theorem dpLayerStep_spec {σ : Type} (expand : σ × Entry → List Entry) (ctx : σ) (keyLen : ℕ)
    (L : List Entry) (hlen : ∀ e ∈ L, ∀ e' ∈ expand (ctx, e), e'.1.length = keyLen) :
    let L' := dpLayerStep expand ctx keyLen L
    (∀ k, listWeight L' k = (L.map fun e => listWeight (expand (ctx, e)) k).sum) ∧
    L'.Pairwise (fun a b => ofBits a.1 < ofBits b.1) ∧
    (L'.map Prod.fst).Nodup ∧
    (∀ e ∈ L', 0 < e.2 ∧ e.1.length = keyLen) ∧
    (∀ k, k ∈ L'.map Prod.fst ↔ 0 < (L.map fun e => listWeight (expand (ctx, e)) k).sum) := by
  set E := flatMapList expand ctx L
  have hElen : ∀ e' ∈ E, e'.1.length = keyLen := by
    intro e' he'
    simp only [E, flatMapList_eq, List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    exact hlen e he e' he'
  have hRlen : ∀ e' ∈ radixSort keyLen E, e'.1.length = keyLen := fun e' he' =>
    hElen e' ((radixSort_perm keyLen E).subset he')
  have hRsort := radixSort_sorted hElen
  obtain ⟨hwt, hpw, hnd, hpos, hmem⟩ := mergeSorted_spec hRlen hRsort
  have hwtEq : ∀ k, listWeight (radixSort keyLen E) k =
      (L.map fun e => listWeight (expand (ctx, e)) k).sum := fun k => by
    rw [listWeight_perm (radixSort_perm keyLen E)]
    dsimp only [E]
    rw [flatMapList_eq]
    exact listWeight_flatMap L (fun e => expand (ctx, e)) k
  refine ⟨fun k => (hwt k).trans (hwtEq k), hpw, hnd, hpos, fun k => ?_⟩
  unfold dpLayerStep
  rw [hmem k, hwtEq k]

/-- Single-layer `ComputableInO` bound for `dpLayerStep` given any polytime `expand` callback. -/
theorem dpLayerStep_inO {σ : Type} {encS : σ ↪ List Bool}
    {expand : σ × Entry → List Entry}
    (hexpand : ComputableInPolyTime expand (encPair encS encEntry) (encList encEntry)) :
    ∃ d : ℕ, ComputableInO
      (fun p : (σ × ℕ) × List Entry => (p.1, dpLayerStep expand p.1.1 p.1.2 p.2))
      (encPair (encPair encS encUnary) (encList encEntry))
      (encPair (encPair encS encUnary) (encList encEntry))
      (fun p =>
        let E := flatMapList expand p.1.1 p.2
        let B := (encS p.1.1).length + p.1.2 + maxElemLen encEntry p.2 +
          maxElemLen encEntry E + E.length.size + 1
        (encList encEntry p.2).length + (encList encEntry E).length +
          (p.2.length + E.length + 1) * B ^ d)
      (fun p =>
        let E := flatMapList expand p.1.1 p.2
        let B := (encS p.1.1).length + p.1.2 + maxElemLen encEntry p.2 +
          maxElemLen encEntry E + E.length.size + 1
        (encList encEntry p.2).length + (encList encEntry E).length +
          (p.2.length + E.length + 1) * B ^ d) := by
  let encIn := encPair (encPair encS encUnary) (encList encEntry)
  obtain ⟨d₁, hflat⟩ := flatMapList_inO hexpand
  obtain ⟨d₂, hrad⟩ := radixSort_inO
  obtain ⟨d₃, hmerge⟩ := mergeSorted_inO
  have hctx : ComputableInO (fun p : (σ × ℕ) × List Entry => p.1.1) encIn encS
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    (ComputableInO.fst encS encUnary).comp_linear (ComputableInO.fst _ _)
  have hkl : ComputableInO (fun p : (σ × ℕ) × List Entry => p.1.2) encIn encUnary
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    (ComputableInO.snd encS encUnary).comp_linear (ComputableInO.fst _ _)
  have hL : ComputableInO (fun p : (σ × ℕ) × List Entry => p.2) encIn (encList encEntry)
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.snd _ _
  have hE : ComputableInO (fun p : (σ × ℕ) × List Entry => flatMapList expand p.1.1 p.2)
      encIn (encList encEntry)
      (fun p => (encIn p).length +
        (p.2.length + 1) * (max (encS p.1.1).length (maxElemLen encEntry p.2) + 1) ^ d₁)
      (fun p => (encIn p).length +
        (p.2.length + 1) * (max (encS p.1.1).length (maxElemLen encEntry p.2) + 1) ^ d₁) := by
    have hcomp := hflat.comp (hctx.prod hL)
    refine hcomp.mono 4 (fun p => ?_) (fun p => ?_) <;>
    · dsimp only [Function.comp_apply]
      have hlen : (encPair encS (encList encEntry) (p.1.1, p.2)).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]
        omega
      omega
  have hSort := hrad.comp (hkl.prod hE)
  have hMerged := hmerge.comp hSort
  have hFinal := (ComputableInO.fst (encPair encS encUnary) (encList encEntry)).prod hMerged
  let D := max (max d₁ (max (d₂ + 1) d₃)) 2
  refine ⟨D, hFinal.mono 32 (fun p => ?_) (fun p => ?_)⟩ <;>
  · dsimp only [Function.comp_apply, dpLayerStep]
    set E := flatMapList expand p.1.1 p.2
    set B := (encS p.1.1).length + p.1.2 + maxElemLen encEntry p.2 +
      maxElemLen encEntry E + E.length.size + 1
    have hperm := radixSort_perm p.1.2 E
    rw [hperm.length_eq, length_encList_perm encEntry hperm, maxElemLen_perm encEntry hperm]
    have hD2 : 2 ≤ D := le_max_right _ _
    have hD1 : 1 ≤ D := by omega
    have hBge1 : 1 ≤ B := by omega
    have hd1D : d₁ ≤ D := by omega
    have hd21D : d₂ + 1 ≤ D := by omega
    have hd3D : d₃ ≤ D := by omega
    have hlenIn : (encIn p).length ≤ 4 * B + (encList encEntry p.2).length := by
      simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]
      omega
    have hB_le_BD : B ≤ B ^ D := Nat.le_self_pow (by omega) B
    have hp1 : (max (encS p.1.1).length (maxElemLen encEntry p.2) + 1) ^ d₁ ≤ B ^ D :=
      (Nat.pow_le_pow_left (by omega) d₁).trans (Nat.pow_le_pow_right hBge1 hd1D)
    have hp2 : (p.1.2 + maxElemLen encEntry E + 1) ^ d₂ ≤ B ^ d₂ :=
      Nat.pow_le_pow_left (by omega) d₂
    have hp2' : (p.1.2 + 1) * (p.1.2 + maxElemLen encEntry E + 1) ^ d₂ ≤ B ^ D := by
      calc (p.1.2 + 1) * (p.1.2 + maxElemLen encEntry E + 1) ^ d₂
          ≤ B * B ^ d₂ := Nat.mul_le_mul (by omega) hp2
        _ = B ^ (d₂ + 1) := (pow_succ' B d₂).symm
        _ ≤ B ^ D := Nat.pow_le_pow_right hBge1 hd21D
    have hp3 : (maxElemLen encEntry E + E.length.size + 1) ^ d₃ ≤ B ^ D :=
      (Nat.pow_le_pow_left (by omega) d₃).trans (Nat.pow_le_pow_right hBge1 hd3D)
    have hmul1 : (p.2.length + 1) *
        (max (encS p.1.1).length (maxElemLen encEntry p.2) + 1) ^ d₁ ≤
        (p.2.length + E.length + 1) * B ^ D :=
      Nat.mul_le_mul (by omega) hp1
    have hmul2 : (p.1.2 + 1) * ((encList encEntry E).length +
        (E.length + 1) * (p.1.2 + maxElemLen encEntry E + 1) ^ d₂) ≤
        (encList encEntry E).length * B + (p.2.length + E.length + 1) * B ^ D := by
      have h1 : (p.1.2 + 1) * (encList encEntry E).length ≤ (encList encEntry E).length * B := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      have h2 : (p.1.2 + 1) * ((E.length + 1) * (p.1.2 + maxElemLen encEntry E + 1) ^ d₂) ≤
          (p.2.length + E.length + 1) * B ^ D := by
        calc _ = (E.length + 1) * ((p.1.2 + 1) * (p.1.2 + maxElemLen encEntry E + 1) ^ d₂) := by
              ring
          _ ≤ (p.2.length + E.length + 1) * B ^ D := Nat.mul_le_mul (by omega) hp2'
      rw [mul_add]
      exact Nat.add_le_add h1 h2
    have hEncE : (encList encEntry E).length ≤ E.length * (2 * B + 1) :=
      length_encList_le encEntry E (fun e he =>
        (length_le_maxElemLen_of_mem encEntry he).trans (by omega))
    have hEncEB : (encList encEntry E).length * B ≤ 3 * ((p.2.length + E.length + 1) * B ^ D) := by
      have hB2 : (2 * B + 1) * B ≤ 3 * B ^ D := by
        have hsq : B * B ≤ B ^ D := by
          rw [← sq]; exact Nat.pow_le_pow_right hBge1 hD2
        nlinarith
      calc (encList encEntry E).length * B
          ≤ (E.length * (2 * B + 1)) * B := Nat.mul_le_mul_right B hEncE
        _ = E.length * ((2 * B + 1) * B) := mul_assoc _ _ _
        _ ≤ (p.2.length + E.length + 1) * (3 * B ^ D) := Nat.mul_le_mul (by omega) hB2
        _ = 3 * ((p.2.length + E.length + 1) * B ^ D) := by ring
    have hEncE_le : (encList encEntry E).length ≤ 3 * ((p.2.length + E.length + 1) * B ^ D) :=
      (Nat.le_mul_of_pos_right _ hBge1).trans hEncEB
    have hmul3 : (E.length + 1) * (maxElemLen encEntry E + E.length.size + 1) ^ d₃ ≤
        (p.2.length + E.length + 1) * B ^ D :=
      Nat.mul_le_mul (by omega) hp3
    have hmul2' : (E.length + 1) * (p.1.2 + maxElemLen encEntry E + 1) ^ d₂ ≤
        (p.2.length + E.length + 1) * B ^ D := by
      have hp2'' : (p.1.2 + maxElemLen encEntry E + 1) ^ d₂ ≤ B ^ D :=
        hp2.trans (Nat.pow_le_pow_right hBge1 (by omega))
      exact Nat.mul_le_mul (by omega) hp2''
    have hBD_le : B ≤ (p.2.length + E.length + 1) * B ^ D :=
      hB_le_BD.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [encIn] at hlenIn ⊢
    omega

/-- **Multi-layer streaming DP `ComputableInO` theorem:** iterates `dpLayerStep` for `steps x`
layers, achieving total time $O(T_{\mathrm{init}} + (\mathrm{steps} + 1) \cdot (S_{\max} + 1)
\cdot (l_{\max} + 1)^D)$ with zero $S_{\max}^2$ blowup! -/
theorem layeredDP_inO {γ σ : Type} [Inhabited σ]
    {encIn : γ ↪ List Bool} {encS : σ ↪ List Bool}
    {expand : σ × Entry → List Entry}
    (hexpand : ComputableInPolyTime expand (encPair encS encEntry) (encList encEntry))
    {steps keyLen : γ → ℕ} {ctx : γ → σ} {initL : γ → List Entry}
    {T₀ S₀ Smax lMax : γ → ℕ}
    (hsteps : ComputableInO steps encIn encNat T₀ S₀)
    (hctx : ComputableInO ctx encIn encS T₀ S₀)
    (hkeyLen : ComputableInO keyLen encIn encUnary T₀ S₀)
    (hinitL : ComputableInO initL encIn (encList encEntry) T₀ S₀)
    (hLayerLen : ∀ x, ∀ k ≤ steps x,
      (layeredDP expand k (ctx x) (keyLen x) (initL x)).length ≤ Smax x)
    (hExpLen : ∀ x, ∀ k ≤ steps x,
      (flatMapList expand (ctx x) (layeredDP expand k (ctx x) (keyLen x) (initL x))).length ≤
        (lMax x + 1) * (Smax x + 1))
    (hElemBound : ∀ x, ∀ k ≤ steps x,
      maxElemLen encEntry (layeredDP expand k (ctx x) (keyLen x) (initL x)) ≤ lMax x ∧
      maxElemLen encEntry
        (flatMapList expand (ctx x) (layeredDP expand k (ctx x) (keyLen x) (initL x))) ≤ lMax x)
    (hCtxBound : ∀ x, (encS (ctx x)).length ≤ lMax x ∧ keyLen x ≤ lMax x ∧
      ((lMax x + 1) * (Smax x + 1)).size ≤ lMax x ∧ steps x ≤ lMax x) :
    ∃ D : ℕ, ComputableInO
      (fun x => layeredDP expand (steps x) (ctx x) (keyLen x) (initL x))
      encIn (encList encEntry)
      (fun x => T₀ x + (steps x + 1) * (Smax x + 1) * (lMax x + 1) ^ D)
      (fun x => S₀ x + (Smax x + 1) * (lMax x + 1) ^ D) := by
  obtain ⟨d, hstep⟩ := dpLayerStep_inO hexpand
  let encState := encPair (encPair encS encUnary) (encList encEntry)
  let stepFn : (σ × ℕ) × List Entry → (σ × ℕ) × List Entry :=
    fun p => (p.1, dpLayerStep expand p.1.1 p.1.2 p.2)
  have hstepIter : ∀ x k, stepFn^[k] ((ctx x, keyLen x), initL x) =
      ((ctx x, keyLen x), layeredDP expand k (ctx x) (keyLen x) (initL x)) := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepFn, layeredDP, Function.iterate_succ_apply']
  have hinit : ComputableInO (fun x => ((ctx x, keyLen x), initL x)) encIn encState
      (fun x => T₀ x) (fun x => S₀ x) :=
    ((hctx.prod hkeyLen).prod hinitL).mono 3 (fun _ => by omega) (fun _ => by omega)
  let D := d + 3
  have hStepBound : ∀ x k, k ≤ steps x →
      let q := stepFn^[k] ((ctx x, keyLen x), initL x)
      (encList encEntry q.2).length +
        (encList encEntry (flatMapList expand q.1.1 q.2)).length +
        (q.2.length + (flatMapList expand q.1.1 q.2).length + 1) *
          ((encS q.1.1).length + q.1.2 + maxElemLen encEntry q.2 +
            maxElemLen encEntry (flatMapList expand q.1.1 q.2) +
            (flatMapList expand q.1.1 q.2).length.size + 1) ^ d ≤
      10 * 6 ^ d * ((Smax x + 1) * (lMax x + 1) ^ D) := by
    intro x k hk
    dsimp only
    rw [hstepIter x k]
    set Lk := layeredDP expand k (ctx x) (keyLen x) (initL x)
    set Ek := flatMapList expand (ctx x) Lk
    have hLkLen : Lk.length ≤ Smax x := hLayerLen x k hk
    have hEkLen : Ek.length ≤ (lMax x + 1) * (Smax x + 1) := hExpLen x k hk
    obtain ⟨hMLk, hMEk⟩ := hElemBound x k hk
    change maxElemLen encEntry Lk ≤ lMax x at hMLk
    change maxElemLen encEntry Ek ≤ lMax x at hMEk
    obtain ⟨hCtxL, hKeyL, hSzL, _⟩ := hCtxBound x
    have hSzEk : Ek.length.size ≤ lMax x := (Nat.size_le_size hEkLen).trans hSzL
    have hB : (encS (ctx x)).length + keyLen x + maxElemLen encEntry Lk +
        maxElemLen encEntry Ek + Ek.length.size + 1 ≤ 6 * (lMax x + 1) := by omega
    have hBd : ((encS (ctx x)).length + keyLen x + maxElemLen encEntry Lk +
        maxElemLen encEntry Ek + Ek.length.size + 1) ^ d ≤
        6 ^ d * (lMax x + 1) ^ d :=
      (Nat.pow_le_pow_left hB d).trans_eq (mul_pow 6 (lMax x + 1) d)
    have hEncLk : (encList encEntry Lk).length ≤ Smax x * (2 * lMax x + 1) :=
      (length_encList_le encEntry Lk fun e he =>
        (length_le_maxElemLen_of_mem encEntry he).trans hMLk).trans
        (Nat.mul_le_mul_right _ hLkLen)
    have hEncEk : (encList encEntry Ek).length ≤
        ((lMax x + 1) * (Smax x + 1)) * (2 * lMax x + 1) :=
      (length_encList_le encEntry Ek fun e he =>
        (length_le_maxElemLen_of_mem encEntry he).trans hMEk).trans
        (Nat.mul_le_mul_right _ hEkLen)
    have h6pos : 1 ≤ 6 ^ d := Nat.one_le_pow d 6 (by omega)
    have hLge1 : 1 ≤ lMax x + 1 := Nat.succ_pos _
    have hPow1 : (lMax x + 1) ^ 2 ≤ (lMax x + 1) ^ D :=
      Nat.pow_le_pow_right hLge1 (by omega)
    have hPowd1 : (lMax x + 1) * (lMax x + 1) ^ d ≤ (lMax x + 1) ^ D := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hLge1 (by omega)
    have hT1 : (encList encEntry Lk).length ≤ 2 * ((Smax x + 1) * (lMax x + 1) ^ D) := by
      have h1 : 2 * lMax x + 1 ≤ 2 * (lMax x + 1) ^ 2 := by nlinarith
      calc (encList encEntry Lk).length
          ≤ Smax x * (2 * lMax x + 1) := hEncLk
        _ ≤ (Smax x + 1) * (2 * (lMax x + 1) ^ D) :=
            Nat.mul_le_mul (by omega) (h1.trans (Nat.mul_le_mul_left 2 hPow1))
        _ = 2 * ((Smax x + 1) * (lMax x + 1) ^ D) := by ring
    have hT2 : (encList encEntry Ek).length ≤ 2 * ((Smax x + 1) * (lMax x + 1) ^ D) := by
      have h1 : (lMax x + 1) * (2 * lMax x + 1) ≤ 2 * (lMax x + 1) ^ 2 := by nlinarith
      calc (encList encEntry Ek).length
          ≤ (Smax x + 1) * ((lMax x + 1) * (2 * lMax x + 1)) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using hEncEk
        _ ≤ (Smax x + 1) * (2 * (lMax x + 1) ^ D) :=
            Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left 2 hPow1))
        _ = 2 * ((Smax x + 1) * (lMax x + 1) ^ D) := by ring
    have hT3 : (Lk.length + Ek.length + 1) *
        ((encS (ctx x)).length + keyLen x + maxElemLen encEntry Lk +
          maxElemLen encEntry Ek + Ek.length.size + 1) ^ d ≤
        2 * 6 ^ d * ((Smax x + 1) * (lMax x + 1) ^ D) := by
      have hlenSum : Lk.length + Ek.length + 1 ≤ 2 * (lMax x + 1) * (Smax x + 1) := by
        have hS1 : Smax x + 1 ≤ (lMax x + 1) * (Smax x + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        calc Lk.length + Ek.length + 1
            ≤ (Smax x + 1) + (lMax x + 1) * (Smax x + 1) := by omega
          _ ≤ (lMax x + 1) * (Smax x + 1) + (lMax x + 1) * (Smax x + 1) :=
              Nat.add_le_add_right hS1 _
          _ = 2 * (lMax x + 1) * (Smax x + 1) := by ring
      calc _ ≤ (2 * (lMax x + 1) * (Smax x + 1)) * (6 ^ d * (lMax x + 1) ^ d) :=
            Nat.mul_le_mul hlenSum hBd
        _ = 2 * 6 ^ d * ((Smax x + 1) * ((lMax x + 1) * (lMax x + 1) ^ d)) := by ring
        _ ≤ 2 * 6 ^ d * ((Smax x + 1) * (lMax x + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPowd1)
    set U := (Smax x + 1) * (lMax x + 1) ^ D
    set C := 6 ^ d
    nlinarith
  have hiter := ComputableInO.iterate
    (encIn := encIn) (encB := encState)
    (n := steps) (init := fun x => ((ctx x, keyLen x), initL x)) (step := stepFn)
    (R := fun x => 10 * 6 ^ d * ((Smax x + 1) * (lMax x + 1) ^ D))
    (Q := fun x => 10 * 6 ^ d * ((Smax x + 1) * (lMax x + 1) ^ D))
    (B := fun x => 10 * ((Smax x + 1) * (lMax x + 1) ^ D))
    hsteps hinit hstep hStepBound hStepBound
    (fun x k hk => by
      rw [hstepIter x k]
      set Lk := layeredDP expand k (ctx x) (keyLen x) (initL x)
      have hLkLen := hLayerLen x k hk
      obtain ⟨hMLk, _⟩ := hElemBound x k hk
      obtain ⟨hCtxL, hKeyL, _, _⟩ := hCtxBound x
      have hEncLk : (encList encEntry Lk).length ≤ Smax x * (2 * lMax x + 1) :=
        (length_encList_le encEntry Lk fun e he =>
          (length_le_maxElemLen_of_mem encEntry he).trans hMLk).trans
          (Nat.mul_le_mul_right _ hLkLen)
      have hLge1 : 1 ≤ lMax x + 1 := Nat.succ_pos _
      have hPow2 : (lMax x + 1) ^ 2 ≤ (lMax x + 1) ^ D :=
        Nat.pow_le_pow_right hLge1 (by omega)
      have h1 : 2 * lMax x + 1 ≤ 2 * (lMax x + 1) ^ 2 := by nlinarith
      have hT1 : (encList encEntry Lk).length ≤ 2 * ((Smax x + 1) * (lMax x + 1) ^ D) := by
        calc (encList encEntry Lk).length
            ≤ Smax x * (2 * lMax x + 1) := hEncLk
          _ ≤ (Smax x + 1) * (2 * (lMax x + 1) ^ D) :=
              Nat.mul_le_mul (by omega) (h1.trans (Nat.mul_le_mul_left 2 hPow2))
          _ = 2 * ((Smax x + 1) * (lMax x + 1) ^ D) := by ring
      have hL1 : lMax x + 1 ≤ (Smax x + 1) * (lMax x + 1) ^ D := by
        have h1' : lMax x + 1 ≤ (lMax x + 1) ^ D := Nat.le_self_pow (by omega) _
        exact h1'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      simp only [encState, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  have hout := ComputableInO.snd' hiter
  have hout' : ComputableInO
      (fun x => layeredDP expand (steps x) (ctx x) (keyLen x) (initL x))
      encIn (encList encEntry)
      (fun x => T₀ x + T₀ x + (steps x + 1) * (10 * 6 ^ d * ((Smax x + 1) * (lMax x + 1) ^ D) +
        10 * ((Smax x + 1) * (lMax x + 1) ^ D) + ((encNat (steps x)).length + 1) ^ 2))
      (fun x => S₀ x + S₀ x + 10 * 6 ^ d * ((Smax x + 1) * (lMax x + 1) ^ D) +
        10 * ((Smax x + 1) * (lMax x + 1) ^ D) + (encNat (steps x)).length) := by
    convert hout using 1
    funext x
    rw [hstepIter x (steps x)]
  refine ⟨D, hout'.mono (30 * 6 ^ d + 30) (fun x => ?_) (fun x => ?_)⟩
  · obtain ⟨_, _, _, hStepL⟩ := hCtxBound x
    have hnat : (encNat (steps x)).length ≤ lMax x := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self _).trans hStepL
    have hnatSq : ((encNat (steps x)).length + 1) ^ 2 ≤ (Smax x + 1) * (lMax x + 1) ^ D := by
      have h1 : ((encNat (steps x)).length + 1) ^ 2 ≤ (lMax x + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h2 : (lMax x + 1) ^ 2 ≤ (lMax x + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h6pos : 1 ≤ 6 ^ d := Nat.one_le_pow d 6 (by omega)
    set Y := (Smax x + 1) * (lMax x + 1) ^ D
    have hinner : 10 * 6 ^ d * Y + 10 * Y + ((encNat (steps x)).length + 1) ^ 2 ≤
        (21 * 6 ^ d) * Y := by nlinarith
    have hmul := Nat.mul_le_mul_left (steps x + 1) hinner
    have hassoc : (steps x + 1) * ((21 * 6 ^ d) * Y) =
        (21 * 6 ^ d) * ((steps x + 1) * (Smax x + 1) * (lMax x + 1) ^ D) := by
      dsimp only [Y]; ring
    set Z := (steps x + 1) * (Smax x + 1) * (lMax x + 1) ^ D
    set C := 6 ^ d
    nlinarith
  · obtain ⟨_, _, _, hStepL⟩ := hCtxBound x
    have hnat : (encNat (steps x)).length ≤ (Smax x + 1) * (lMax x + 1) ^ D := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : (steps x).size ≤ lMax x + 1 := (Nat.size_le_self _).trans (by omega)
      have h2 : lMax x + 1 ≤ (lMax x + 1) ^ D := Nat.le_self_pow (by omega) _
      exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h6pos : 1 ≤ 6 ^ d := Nat.one_le_pow d 6 (by omega)
    nlinarith

/-- Linear-pass streaming weight sum of an entry list `L`. -/
def sumWeights (L : List Entry) : ℕ :=
  (L.map Prod.snd).sum

/-- Semantic equation for `sumWeights`. -/
theorem sumWeights_eq (L : List Entry) : sumWeights L = (L.map Prod.snd).sum := by rfl

private def sumNext (p : ℕ × Option Entry) : ℕ :=
  match p.2 with
  | none => p.1
  | some e => p.1 + e.2

private def sumEmit (p : ℕ × Option Entry) : List ℕ :=
  match p.2 with
  | none => [p.1]
  | some _ => []

private theorem streamList_sumEmit_eq (L : List Entry) (acc : ℕ) :
    streamList sumNext sumEmit acc (L.map some ++ [none]) = [acc + (L.map Prod.snd).sum] := by
  induction L generalizing acc with
  | nil => simp [streamList_cons, streamList_nil, sumEmit]
  | cons e rest ih =>
    simp only [List.map_cons, List.cons_append, streamList_cons, sumEmit, sumNext, List.nil_append,
      List.sum_cons, ih, Nat.add_assoc]

private theorem streamState_sumNext_le :
    ∀ (L : List (Option Entry)) (acc : ℕ) (j : ℕ), j ≤ L.length →
      streamState acc sumNext L j ≤
        acc + (L.map fun o => match o with | none => 0 | some e => e.2).sum := by
  intro L
  induction L with
  | nil =>
    intro acc j hj
    have hj0 : j = 0 := by simp only [List.length_nil, Nat.le_zero] at hj; exact hj
    subst hj0
    simp [streamState]
  | cons o rest ih =>
    intro acc j hj
    cases j with
    | zero => simp [streamState]
    | succ j =>
      have hj' : j ≤ rest.length := by simp only [List.length_cons] at hj; omega
      have hst : streamState acc sumNext (o :: rest) (j + 1) =
          streamState (sumNext (acc, o)) sumNext rest j := by simp [streamState]
      rw [hst]
      have hrec := ih (sumNext (acc, o)) j hj'
      cases o with
      | none =>
        simp only [sumNext, List.map_cons, List.sum_cons, zero_add] at hrec ⊢
        exact hrec
      | some e =>
        simp only [sumNext, List.map_cons, List.sum_cons] at hrec ⊢
        omega

/-- **Linear-pass binary weight summation `ComputableInO` bound.** -/
theorem sumWeights_inO :
    ∃ d : ℕ, ComputableInO sumWeights (encList encEntry) encNat
      (fun L => (encList encEntry L).length +
        (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ d)
      (fun L => (encList encEntry L).length +
        (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ d) := by
  obtain ⟨dm, hm⟩ := flatMapList_inO
    (encA := encEntry) (encS := encUnit) (encB := encOption encEntry)
    (f := fun p : Unit × Entry => [some p.2])
    (ComputableInPolyTime.cons'
      ((ComputableInPolyTime.optionSome encEntry).comp (ComputableInPolyTime.snd encUnit encEntry))
      (ComputableInPolyTime.const []))
  have hmapEq : ∀ L : List Entry,
      flatMapList (fun p : Unit × Entry => [some p.2]) () L = L.map some := fun L => by
    rw [flatMapList_eq]
    induction L with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.singleton_append, List.map_cons]
      exact congrArg (some a :: ·) ih
  have hprep1 : ComputableInO (fun L : List Entry => L.map some)
      (encList encEntry) (encList (encOption encEntry))
      (fun L => (encList encEntry L).length + (L.length + 1) * (maxElemLen encEntry L + 1) ^ dm)
      (fun L => (encList encEntry L).length +
        (L.length + 1) * (maxElemLen encEntry L + 1) ^ dm) := by
    have hcomp := hm.comp ((ComputableInO.const ()).prod
      (ComputableInO.of_eq (encIn := encList encEntry) (encMid := encList encEntry) fun _ => rfl))
    refine (hcomp.mono 4 (fun L => ?_) (fun L => ?_)).of_enc_eq
      (fun L => congrArg (encList (encOption encEntry)) (hmapEq L).symm) <;>
    · simp only [length_encPair, encUnit_apply, List.length_nil, Nat.zero_max]
      omega
  have hprep : ComputableInO (fun L : List Entry => ((0 : ℕ), L.map some ++ [none]))
      (encList encEntry) (encPair encNat (encList (encOption encEntry)))
      (fun L => (encList encEntry L).length + (L.length + 1) * (maxElemLen encEntry L + 1) ^ dm)
      (fun L => (encList encEntry L).length +
        (L.length + 1) * (maxElemLen encEntry L + 1) ^ dm) := by
    have happ : ComputableInO (fun L : List Entry => L.map some ++ [none])
        (encList encEntry) (encList (encOption encEntry)) _ _ :=
      hprep1.append (ComputableInO.const ([none] : List (Option Entry)))
        (fun L => encList_append (encOption encEntry) (L.map some) [none])
    exact ((ComputableInO.const (0 : ℕ)).prod happ).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hnextPT : ComputableInPolyTime sumNext (encPair encNat (encOption encEntry)) encNat := by
    have h := ComputableInPolyTime.optionElimWithInput
      (encA := encPair encNat (encOption encEntry)) (encB := encEntry) (encC := encNat)
      (value := fun p : ℕ × Option Entry => p.2)
      (fallback := fun p => p.1)
      (body := fun p e => p.1 + e.2)
      (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.binary_add'
        ((ComputableInPolyTime.fst encNat (encOption encEntry)).comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd encBits encNat).comp (ComputableInPolyTime.snd _ _)))
    convert h using 1
    funext ⟨acc, o⟩
    cases o <;> rfl
  have hemitPT : ComputableInPolyTime sumEmit
      (encPair encNat (encOption encEntry)) (encList encNat) := by
    have h := ComputableInPolyTime.optionElimWithInput
      (encA := encPair encNat (encOption encEntry)) (encB := encEntry) (encC := encList encNat)
      (value := fun p : ℕ × Option Entry => p.2)
      (fallback := fun p => [p.1])
      (body := fun _ _ => [])
      (by fun_prop)
      (ComputableInPolyTime.cons' (ComputableInPolyTime.fst encNat (encOption encEntry))
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
    convert h using 1
    funext ⟨acc, o⟩
    cases o <;> rfl
  let lMax : ℕ × List (Option Entry) → ℕ := fun p =>
    maxElemLen (encOption encEntry) p.2 + p.2.length.size + p.1.size + 4
  obtain ⟨ds, hs⟩ := streamList_inO (encA := encOption encEntry) (encS := encNat) (encB := encNat)
    hnextPT hemitPT (lMax := lMax)
    (fun p j hj => by
      have hle := streamState_sumNext_le p.2 p.1 j hj
      let M := maxElemLen (encOption encEntry) p.2 + p.1.size
      let ws : List ℕ := p.1 :: p.2.map fun o => match o with | none => 0 | some e => e.2
      have hws : ∀ x ∈ ws, x.size ≤ M := fun x hx => by
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · dsimp only [M]; omega
        · rw [List.mem_map] at hx
          obtain ⟨o, ho, rfl⟩ := hx
          cases o with
          | none => simp
          | some e =>
            have hl := length_le_maxElemLen_of_mem (encOption encEntry) ho
            rw [encOption_some, List.length_cons, length_encEntry_le_of_key_weight] at hl
            dsimp only [M]; omega
      have hsz := Nat.size_sum_le (l := ws) (b := M) hws
      have hlen1 : (p.2.length + 1).size ≤ p.2.length.size + 1 :=
        Nat.size_le.mpr (by
          have hlt := Nat.lt_size_self p.2.length
          have h1 := Nat.one_le_two_pow (n := p.2.length.size)
          rw [pow_succ]; omega)
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : (streamState p.1 sumNext p.2 j).size ≤ ws.sum.size := Nat.size_le_size hle
      simp only [ws, List.length_cons, List.length_map] at hsz h1
      dsimp only [lMax, M] at hsz h1 ⊢
      omega)
    (fun p j hj => by
      have h1 := length_le_maxElemLen_of_mem (encOption encEntry) (List.getElem_mem hj)
      dsimp only [lMax]
      omega)
  have hhead : ComputableInO (fun l : List ℕ => l.headD 0) (encList encNat) encNat
      (fun l => (encList encNat l).length) (fun l => (encList encNat l).length) :=
    ComputableInO.of_linear (ListEncoding.headD (enc₁ := encNat) (enc := encList encNat) 0)
  have hcomp := hhead.comp_linear (hs.comp hprep)
  have hEq : ∀ L : List Entry,
      (streamList sumNext sumEmit 0 (L.map some ++ [none])).headD 0 = sumWeights L := fun L => by
    rw [streamList_sumEmit_eq]
    simp [sumWeights]
  let D := max dm ds
  have hlenSome : ∀ L : List Entry,
      (encList (encOption encEntry) (L.map some ++ [none])).length ≤
        3 * (encList encEntry L).length + 3 := by
    intro L
    rw [encList_append, List.length_append, length_encList, length_encList, length_encList]
    simp only [List.map_map, Function.comp_def, encOption_some, List.length_cons,
      List.map_singleton, encOption_none, List.length_nil, List.sum_singleton]
    have hsum : (L.map fun a => 2 * ((encEntry a).length + 1) + 1).sum ≤
        3 * (L.map fun a => 2 * (encEntry a).length + 1).sum := by
      induction L with
      | nil => simp
      | cons a rest ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
    omega
  have hmaxSome : ∀ L : List Entry,
      maxElemLen (encOption encEntry) (L.map some ++ [none]) ≤ maxElemLen encEntry L + 1 := by
    intro L
    refine maxElemLen_le_of_forall (encOption encEntry) fun o ho => ?_
    rw [List.mem_append] at ho
    rcases ho with ho | ho
    · rw [List.mem_map] at ho
      obtain ⟨e, he, rfl⟩ := ho
      rw [encOption_some, List.length_cons]
      have := length_le_maxElemLen_of_mem encEntry he
      omega
    · rw [List.mem_singleton] at ho; subst ho; simp [encOption_none]
  refine ⟨D, (hcomp.mono (16 * 8 ^ D + 16) (fun L => ?_) (fun L => ?_)).of_enc_eq
    (fun L => congrArg encNat (hEq L).symm)⟩ <;>
  · dsimp only [Function.comp_apply, lMax]
    rw [length_encPair]
    dsimp only
    rw [encNat_apply, Nat.zero_bits, List.length_nil]
    have hlen1 := hlenSome L
    have hmax1 := hmaxSome L
    have hlenList : (L.map some ++ [none]).length = L.length + 1 := by simp
    rw [hlenList]
    have hsz1 : (L.length + 1).size ≤ L.length.size + 1 :=
      Nat.size_le.mpr (by
        have hlt := Nat.lt_size_self L.length
        have h1 := Nat.one_le_two_pow (n := L.length.size)
        rw [pow_succ]; omega)
    have hlMaxLe : maxElemLen (encOption encEntry) (L.map some ++ [none]) +
        (L.length + 1).size + (0 : ℕ).size + 4 + 1 ≤
        8 * (maxElemLen encEntry L + L.length.size + 1) := by simp; omega
    have hpowS : (maxElemLen (encOption encEntry) (L.map some ++ [none]) +
        (L.length + 1).size + (0 : ℕ).size + 4 + 1) ^ ds ≤
        8 ^ D * (maxElemLen encEntry L + L.length.size + 1) ^ D := by
      calc _ ≤ (8 * (maxElemLen encEntry L + L.length.size + 1)) ^ ds :=
            Nat.pow_le_pow_left hlMaxLe ds
        _ = 8 ^ ds * (maxElemLen encEntry L + L.length.size + 1) ^ ds := mul_pow _ _ _
        _ ≤ 8 ^ D * (maxElemLen encEntry L + L.length.size + 1) ^ D :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    have hpowM : (maxElemLen encEntry L + 1) ^ dm ≤
        (maxElemLen encEntry L + L.length.size + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) dm).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hmulM := Nat.mul_le_mul_left (L.length + 1) hpowM
    have hmulS : (L.length + 1 + 1) * (maxElemLen (encOption encEntry) (L.map some ++ [none]) +
        (L.length + 1).size + (0 : ℕ).size + 4 + 1) ^ ds ≤
        2 * 8 ^ D * ((L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D) := by
      have h1 : L.length + 1 + 1 ≤ 2 * (L.length + 1) := by omega
      calc _ ≤ (2 * (L.length + 1)) * (8 ^ D * (maxElemLen encEntry L + L.length.size + 1) ^ D) :=
            Nat.mul_le_mul h1 hpowS
        _ = 2 * 8 ^ D * ((L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D) := by
            ring
    have h8pos : 1 ≤ 8 ^ D := Nat.one_le_pow D 8 (by omega)
    set A := (encList encEntry L).length
    set B := (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D
    set C := 8 ^ D
    nlinarith

end StreamingEngine

end Papers.arxiv_2608_19505
