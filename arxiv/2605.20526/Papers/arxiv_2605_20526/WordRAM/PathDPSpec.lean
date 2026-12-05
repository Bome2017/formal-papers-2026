module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20526.WordRAM.PathDPBest
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Correctness of Phase 4 (`dpProg`)

Proves full functional correctness (`dpProg_spec`) for Phase 4 of Algorithm 1
(`Fast-Path-Broadcast`) from Sections 4.5–4.6 of Kleitos Papadopoulos,
*An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination* (`arXiv:2605.20526`).

## Main results

* `dpProg_spec`: given `HoldsCompAndReq H rho s.mem` for a connected graph `H` on `Fin c.s`
  (`2 ≤ c.s`, `rho = graphRadius H < c.s`), `dpProg` returns `pathBroadcastDominationNumber H`,
  leaves an `IsOptimalPathBroadcast H` at `[c.outBase, c.outBase + c.s)`, preserves `[0, c.wsBase)`
  and `[c.wsBase + pathScratch c.s, ∞)`, and preserves `s.frontier`.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section DPSpecHelpers

private theorem slotIdx_decode {s v p o : ℕ} (hp : p < s) (ho : o < 2) :
    let cur := (v * s + p) * 2 + o
    cur / 2 = v * s + p ∧ (cur / 2) / s = v ∧ (cur / 2) % s = p := by
  have hs : 0 < s := by omega
  have h1 : ((v * s + p) * 2 + o) / 2 = v * s + p := by omega
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, mul_comm v s, Nat.mul_add_div hs, Nat.div_eq_of_lt hp, Nat.add_zero]
  · rw [h1, mul_comm v s, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

private theorem slotIdx_inj {s v₁ p₁ o₁ v₂ p₂ o₂ : ℕ}
    (hp₁ : p₁ < s) (ho₁ : o₁ < 2) (hp₂ : p₂ < s) (ho₂ : o₂ < 2)
    (h : (v₁ * s + p₁) * 2 + o₁ = (v₂ * s + p₂) * 2 + o₂) :
    v₁ = v₂ ∧ p₁ = p₂ ∧ o₁ = o₂ := by
  have ho : o₁ = o₂ := by omega
  have h1 := slotIdx_decode (v := v₁) hp₁ ho₁
  have h2 := slotIdx_decode (v := v₂) hp₂ ho₂
  have hv : v₁ = v₂ := by rw [← h1.2.1, ← h2.2.1, h]
  have hp : p₁ = p₂ := by rw [← h1.2.2, ← h2.2.2, h]
  exact ⟨hv, hp, ho⟩

private theorem slotIdx_lt {s v p o : ℕ} (hv : v < s) (hp : p < s) (ho : o < 2) :
    (v * s + p) * 2 + o < 2 * (s * s) := by
  have := List.mul_add_lt_sq hv hp; omega

private theorem compSz_lt_dpDist {c : PathCtx} {v p o : ℕ}
    (hv : v < c.s) (hp : p < c.s) (ho : o < 2) :
    c.compSzBase + (v * c.s + p) * 2 + o < c.dpDistBase := by
  have := slotIdx_lt hv hp ho
  have := c.layout_spec; omega

private theorem dpDist_lt_dpPred {c : PathCtx} {v p o : ℕ}
    (hv : v < c.s) (hp : p < c.s) (ho : o < 2) :
    c.dpDistBase + (v * c.s + p) * 2 + o < c.dpPredBase := by
  have := slotIdx_lt hv hp ho
  have := c.layout_spec; omega

private theorem dpPred_lt_out {c : PathCtx} {v p o : ℕ}
    (hv : v < c.s) (hp : p < c.s) (ho : o < 2) :
    c.dpPredBase + (v * c.s + p) * 2 + o < c.outBase := by
  have := slotIdx_lt hv hp ho
  have := c.layout_spec; omega

/-- A nonempty chain in `stateDigraph H` starting at a source state and ending at `τ`. -/
private def IsSourcePathTo {V : Type*} (H : SimpleGraph V) (P : List (OrientedState H))
    (τ : OrientedState H) : Prop :=
  ∃ hne : P ≠ [], P.IsChain (stateDigraph H).Adj ∧ (P.head hne).IsSource ∧ P.getLast hne = τ

/-- Every `OrientedState H` on `Fin s` has `Nat.card σ.leftSide < s`, because `σ.center` lies in
`σ.ball`, which is disjoint from `σ.leftSide`. -/
private theorem card_leftSide_lt {s : ℕ} {H : SimpleGraph (Fin s)} (σ : OrientedState H) :
    Nat.card σ.leftSide < s := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hlt : (Finset.univ.filter fun u : Fin s => u ∈ σ.leftSide) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hm : σ.center ∈ Finset.univ.filter fun u : Fin s => u ∈ σ.leftSide := by
      rw [heq]; exact Finset.mem_univ _
    exact Set.disjoint_left.mp σ.disjoint_left_ball (Finset.mem_filter.mp hm).2
      (mem_closedBall_self H σ.center σ.radius)
  simpa [Fintype.card_fin] using Finset.card_lt_card hlt

/-- Soundness invariant at layer `sz`: all finite `dpDist` values are `≤ s^2 + 1`, and every
reachable slot `(v, p, o)` (`dpDist ≤ s^2`) is either a seeded source (`dpPred = 2 s^2`) or
backed by a predecessor slot `u` in layer `≤ sz` with a `stateDigraph H` arc `σ_u → σ` and exact
additive distance `dpDist[σ] = dpDist[σ_u] + p`. -/
private def DPSoundAt {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ} {mem₀ : ℕ → ℕ}
    (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    (sz : ℕ) (mem : ℕ → ℕ) : Prop :=
  (∀ (v : Fin c.s) (p o : ℕ), IsValidSlot c rho mem₀ v p o →
    mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ≤ c.s * c.s + 1) ∧
  (∀ (v : Fin c.s) (p o : ℕ) (hval : IsValidSlot c rho mem₀ v p o),
    mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ≤ c.s * c.s →
    (mem (c.dpPredBase + (v.1 * c.s + p) * 2 + o) = 2 * (c.s * c.s) ∧
      (decodeSlot hH hrho htbl hval).IsSource ∧
      mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) = p) ∨
    (∃ (u : Fin c.s) (pu ou : ℕ) (hu : IsValidSlot c rho mem₀ u pu ou),
      mem (c.dpPredBase + (v.1 * c.s + p) * 2 + o) = (u.1 * c.s + pu) * 2 + ou ∧
      mem₀ (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) ≤ sz ∧
      (stateDigraph H).Adj (decodeSlot hH hrho htbl hu) (decodeSlot hH hrho htbl hval) ∧
      mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) ≤ c.s * c.s ∧
      mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) =
        mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) + p))

private theorem dpSoundAt_mono {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ} {mem₀ : ℕ → ℕ}
    {hH : H.Connected} {hrho : rho < c.s} {htbl : HoldsCompAndReq H rho mem₀}
    {sz₁ sz₂ : ℕ} (hle : sz₁ ≤ sz₂) {mem : ℕ → ℕ}
    (hs : DPSoundAt hH hrho htbl sz₁ mem) : DPSoundAt hH hrho htbl sz₂ mem := by
  refine ⟨hs.1, fun v p o hv hd => ?_⟩
  rcases hs.2 v p o hv hd with hsrc | ⟨u, pu, ou, hu, hpr, hsz, hadj, hdu, heq⟩
  · exact Or.inl hsrc
  · exact Or.inr ⟨u, pu, ou, hu, hpr, hsz.trans hle, hadj, hdu, heq⟩

/-- Completeness invariant after finishing layers `0, ..., szDone - 1`: every source-to-`τ` path `P`
whose penultimate state (when `P.length ≥ 2`) has `|L| < szDone` has `dpDist[τ] ≤ weight(P)`. -/
private def DPComplete {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ} {mem₀ : ℕ → ℕ}
    (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    (szDone : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (w : Fin c.s) (q o' : ℕ) (hw : IsValidSlot c rho mem₀ w q o') (P : List (OrientedState H)),
    IsSourcePathTo H P (decodeSlot hH hrho htbl hw) →
    (∀ h2 : 2 ≤ P.length, Nat.card (P[P.length - 2]'(by omega)).leftSide < szDone) →
    mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o') ≤ statePathWeight P

private theorem dpComplete_of_le {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ} {mem₀ : ℕ → ℕ}
    {hH : H.Connected} {hrho : rho < c.s} {htbl : HoldsCompAndReq H rho mem₀}
    {szDone : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hcomp : DPComplete hH hrho htbl szDone mem₁)
    (hle : ∀ idx < 2 * (c.s * c.s), mem₂ (c.dpDistBase + idx) ≤ mem₁ (c.dpDistBase + idx)) :
    DPComplete hH hrho htbl szDone mem₂ := fun w q o' hw P hP hpen => by
  have hidx := slotIdx_lt w.2 (lt_of_le_of_lt hw.2.1 hrho) hw.2.2.1
  have h1 := hle ((w.1 * c.s + q) * 2 + o') hidx
  rw [← Nat.add_assoc] at h1
  exact h1.trans (hcomp w q o' hw P hP hpen)

/-! ### Step 1: Specification of `dpInitProg` -/

private theorem dpInitProg_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    (hH : H.Connected) (hrho : rho < c.s) {s : Memory.State}
    (htbl : HoldsCompAndReq H rho s.mem) :
    let s1 := (Memory.spec 0).clientState s (dpInitProg (c, rho))
    s1.frontier = s.frontier ∧
    (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s1.mem a = s.mem a) ∧
    DPSoundAt hH hrho htbl 0 s1.mem ∧
    DPComplete hH hrho htbl 0 s1.mem := by
  set t1 := (Memory.spec 0).clientState s
    (fillRangeProg ((c.dpDistBase, c.s * c.s + 1), 2 * (c.s * c.s)))
  set t2 := (Memory.spec 0).clientState t1
    (fillRangeProg ((c.dpPredBase, 2 * (c.s * c.s)), 2 * (c.s * c.s)))
  have hf1 := fillRangeProg_spec c.dpDistBase (c.s * c.s + 1) (2 * (c.s * c.s)) s
  have hf2 := fillRangeProg_spec c.dpPredBase (2 * (c.s * c.s)) (2 * (c.s * c.s)) t1
  have ht2_fr : t2.frontier = s.frontier := hf2.1.trans hf1.1
  have ht2_out : ∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → t2.mem a = s.mem a := by
    intro a ha
    have hlo := c.layout_spec
    have hne2 : a < c.dpPredBase ∨ c.dpPredBase + 2 * (c.s * c.s) ≤ a := by omega
    have hne1 : a < c.dpDistBase ∨ c.dpDistBase + 2 * (c.s * c.s) ≤ a := by omega
    exact (hf2.2.2 a hne2).trans (hf1.2.2 a hne1)
  have ht2_dist : ∀ idx < 2 * (c.s * c.s), t2.mem (c.dpDistBase + idx) = c.s * c.s + 1 := by
    intro idx hidx
    rw [hf2.2.2 _ (Or.inl (by have := c.layout_spec; omega)), hf1.2.1 idx hidx]
  have ht2_pred : ∀ idx < 2 * (c.s * c.s), t2.mem (c.dpPredBase + idx) = 2 * (c.s * c.s) :=
    fun idx hidx => hf2.2.1 idx hidx
  -- Invariant over `(v, p)` seeding: every slot `(u, pu, ou)` has exact seeded distance if already
  -- visited, and `c.s * c.s + 1` otherwise; `dpPred` and everything outside
  -- `[dpDistBase, dpPredBase)` remain untouched.
  have hslot_step : ∀ (v p o : ℕ) (hv : v < c.s) (hp : p < c.s) (ho : o < 2) (t : Memory.State),
      (∀ a < c.dpDistBase, t.mem a = s.mem a) →
      let t' := (Memory.spec 0).clientState t (dpSeedSlot ((c, v, p), o))
      t'.frontier = t.frontier ∧
      (∀ a, a ≠ c.dpDistBase + (v * c.s + p) * 2 + o → t'.mem a = t.mem a) ∧
      t'.mem (c.dpDistBase + (v * c.s + p) * 2 + o) =
        if s.mem (c.compSzBase + (v * c.s + p) * 2 + o) = 0 then p
        else t.mem (c.dpDistBase + (v * c.s + p) * 2 + o) := by
    intro v p o hv hp ho t hpre
    dsimp only
    rw [dpSeedSlot_eval, hpre _ (compSz_lt_dpDist hv hp ho)]
    split_ifs
    · exact ⟨rfl, fun a ha => Function.update_of_ne ha _ _, Function.update_self _ _ _⟩
    · exact ⟨rfl, fun _ _ => rfl, rfl⟩
  have hP_inv : ∀ (v : ℕ) (hv : v < c.s) (rem p : ℕ) (t : Memory.State),
      1 ≤ p → p + rem = rho + 1 →
      t.frontier = s.frontier →
      (∀ a, (a < c.dpDistBase ∨ c.dpPredBase ≤ a) → t.mem a = t2.mem a) →
      (∀ u : Fin c.s, ∀ pu ou, IsValidSlot c rho s.mem u pu ou →
        t.mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) =
          if (u.1 < v ∨ (u.1 = v ∧ pu < p)) ∧
              s.mem (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) = 0
          then pu else c.s * c.s + 1) →
      let t' := (Memory.spec 0).clientState t (iterate dpSeedPStep (c, v) rem p)
      t'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.dpPredBase ≤ a) → t'.mem a = t2.mem a) ∧
      (∀ u : Fin c.s, ∀ pu ou, IsValidSlot c rho s.mem u pu ou →
        t'.mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) =
          if (u.1 < v ∨ (u.1 = v ∧ pu < p + rem)) ∧
              s.mem (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) = 0
          then pu else c.s * c.s + 1) := by
    intro v hv rem
    induction rem with
    | zero => intro p t _ _ hfr hout hval; simpa [iterate] using ⟨hfr, hout, hval⟩
    | succ r ih =>
      intro p t hp1 hsum hfr hout hval
      have hp_lt : p < c.s := by omega
      have hpre : ∀ a < c.dpDistBase, t.mem a = s.mem a := fun a ha =>
        (hout a (Or.inl ha)).trans (ht2_out a (Or.inl ha))
      dsimp only
      rw [show iterate dpSeedPStep (c, v) (r + 1) p =
          dpSeedPStep ((c, v), p) >>= iterate dpSeedPStep (c, v) r from rfl,
        clientState_bind, dpSeedPStep_result]
      set t' := (Memory.spec 0).clientState t (dpSeedPStep ((c, v), p))
      have hstep : t'.frontier = s.frontier ∧
          (∀ a, (a < c.dpDistBase ∨ c.dpPredBase ≤ a) → t'.mem a = t2.mem a) ∧
          (∀ u : Fin c.s, ∀ pu ou, IsValidSlot c rho s.mem u pu ou →
            t'.mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) =
              if (u.1 < v ∨ (u.1 = v ∧ pu < p + 1)) ∧
                  s.mem (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) = 0
              then pu else c.s * c.s + 1) := by
        have hkap_lt : c.kappaBase + v * c.s + p < c.dpDistBase := by
          have := List.mul_add_lt_sq hv hp_lt
          have := c.layout_spec; omega
        have ht'_eq : t' = if s.mem (c.kappaBase + v * c.s + p) ≤ 2 then
            (Memory.spec 0).clientState
              ((Memory.spec 0).clientState t (dpSeedSlot ((c, v, p), 0)))
              (dpSeedSlot ((c, v, p), 1))
          else t := by
          change (Memory.spec 0).clientState t (dpSeedPStep ((c, v), p)) = _
          rw [dpSeedPStep_state, hpre _ hkap_lt]
        rw [ht'_eq]
        by_cases hkap : s.mem (c.kappaBase + v * c.s + p) ≤ 2
        · simp only [hkap, ↓reduceIte]
          have hs0 := hslot_step v p 0 hv hp_lt (by omega) t hpre
          set tm := (Memory.spec 0).clientState t (dpSeedSlot ((c, v, p), 0))
          have hprem : ∀ a < c.dpDistBase, tm.mem a = s.mem a := fun a ha =>
            (hs0.2.1 a (by omega)).trans (hpre a ha)
          have hs1 := hslot_step v p 1 hv hp_lt (by omega) tm hprem
          have hlt0 := dpDist_lt_dpPred (c := c) hv hp_lt (by omega : 0 < 2)
          have hlt1 := dpDist_lt_dpPred (c := c) hv hp_lt (by omega : 1 < 2)
          refine ⟨hs1.1.trans (hs0.1.trans hfr), fun a ha => ?_, fun u pu ou hu => ?_⟩
          · rw [hs1.2.1 a (by omega), hs0.2.1 a (by omega), hout a ha]
          · have hpu_lt : pu < c.s := lt_of_le_of_lt hu.2.1 hrho
            by_cases hmatch : u.1 = v ∧ pu = p
            · obtain ⟨rfl, rfl⟩ := hmatch
              have ho_cases : ou = 0 ∨ ou = 1 := by have := hu.2.2.1; omega
              rcases ho_cases with rfl | rfl
              · rw [hs1.2.1 (c.dpDistBase + (u.1 * c.s + pu) * 2 + 0) (by omega),
                  hs0.2.2, hval u pu 0 hu]
                split_ifs <;> omega
              · rw [hs1.2.2, hs0.2.1 (c.dpDistBase + (u.1 * c.s + pu) * 2 + 1) (by omega),
                  hval u pu 1 hu]
                split_ifs <;> omega
            · have hne0 : c.dpDistBase + (u.1 * c.s + pu) * 2 + ou ≠
                  c.dpDistBase + (v * c.s + p) * 2 + 0 := fun heq => by
                have heq' : (u.1 * c.s + pu) * 2 + ou = (v * c.s + p) * 2 + 0 := by omega
                have hinj := slotIdx_inj hpu_lt hu.2.2.1 hp_lt (by omega) heq'
                exact hmatch ⟨hinj.1, hinj.2.1⟩
              have hne1 : c.dpDistBase + (u.1 * c.s + pu) * 2 + ou ≠
                  c.dpDistBase + (v * c.s + p) * 2 + 1 := fun heq => by
                have heq' : (u.1 * c.s + pu) * 2 + ou = (v * c.s + p) * 2 + 1 := by omega
                have hinj := slotIdx_inj hpu_lt hu.2.2.1 hp_lt (by omega) heq'
                exact hmatch ⟨hinj.1, hinj.2.1⟩
              rw [hs1.2.1 _ hne1, hs0.2.1 _ hne0, hval u pu ou hu]
              have hiff : (u.1 < v ∨ u.1 = v ∧ pu < p) ↔ (u.1 < v ∨ u.1 = v ∧ pu < p + 1) := by
                omega
              simp only [hiff]
        · simp only [hkap, ↓reduceIte]
          refine ⟨hfr, hout, fun u pu ou hu => ?_⟩
          rw [hval u pu ou hu]
          have hne : ¬ (u.1 = v ∧ pu = p) := fun ⟨hv_eq, hp_eq⟩ => by
            have hk := hu.2.2.2; rw [hv_eq, hp_eq] at hk; exact hkap hk
          have hiff : (u.1 < v ∨ u.1 = v ∧ pu < p) ↔ (u.1 < v ∨ u.1 = v ∧ pu < p + 1) := by omega
          simp only [hiff]
      have hrec := ih (p + 1) t' (by omega) (by omega) hstep.1 hstep.2.1 hstep.2.2
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
  have hV_inv : ∀ (rem v : ℕ) (t : Memory.State), v + rem = c.s →
      t.frontier = s.frontier →
      (∀ a, (a < c.dpDistBase ∨ c.dpPredBase ≤ a) → t.mem a = t2.mem a) →
      (∀ u : Fin c.s, ∀ pu ou, IsValidSlot c rho s.mem u pu ou →
        t.mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) =
          if u.1 < v ∧ s.mem (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) = 0
          then pu else c.s * c.s + 1) →
      let t' := (Memory.spec 0).clientState t (iterate dpSeedVStep (c, rho) rem v)
      t'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.dpPredBase ≤ a) → t'.mem a = t2.mem a) ∧
      (∀ u : Fin c.s, ∀ pu ou, IsValidSlot c rho s.mem u pu ou →
        t'.mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) =
          if u.1 < v + rem ∧ s.mem (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) = 0
          then pu else c.s * c.s + 1) := by
    intro rem
    induction rem with
    | zero => intro v t _ hfr hout hval; simpa [iterate] using ⟨hfr, hout, hval⟩
    | succ r ih =>
      intro v t hsum hfr hout hval
      dsimp only
      rw [show iterate dpSeedVStep (c, rho) (r + 1) v =
          dpSeedVStep ((c, rho), v) >>= iterate dpSeedVStep (c, rho) r from rfl,
        clientState_bind, dpSeedVStep_result]
      set t' := (Memory.spec 0).clientState t (dpSeedVStep ((c, rho), v))
      have hP := hP_inv v (by omega) rho 1 t le_rfl (by omega) hfr hout (fun u pu ou hu => by
        rw [hval u pu ou hu]
        have hiff : (u.1 < v ∨ u.1 = v ∧ pu < 1) ↔ u.1 < v := by have := hu.1; omega
        simp only [hiff])
      have hst : t'.frontier = s.frontier ∧
          (∀ a, (a < c.dpDistBase ∨ c.dpPredBase ≤ a) → t'.mem a = t2.mem a) ∧
          (∀ u : Fin c.s, ∀ pu ou, IsValidSlot c rho s.mem u pu ou →
            t'.mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) =
              if u.1 < v + 1 ∧ s.mem (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) = 0
              then pu else c.s * c.s + 1) := by
        dsimp only [t']
        rw [dpSeedVStep_state]
        refine ⟨hP.1, hP.2.1, fun u pu ou hu => ?_⟩
        rw [hP.2.2 u pu ou hu]
        have hiff : (u.1 < v ∨ u.1 = v ∧ pu < 1 + rho) ↔ u.1 < v + 1 := by
          have := hu.2.1; omega
        simp only [hiff]
      have hrec := ih (v + 1) t' (by omega) hst.1 hst.2.1 hst.2.2
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
  have hall := hV_inv c.s 0 t2 (Nat.zero_add _) ht2_fr (fun _ _ => rfl) (fun u pu ou hu => by
    have hidx := slotIdx_lt u.2 (lt_of_le_of_lt hu.2.1 hrho) hu.2.2.1
    have h1 := ht2_dist ((u.1 * c.s + pu) * 2 + ou) hidx
    rw [← Nat.add_assoc] at h1
    simpa using h1)
  change let s' := (Memory.spec 0).clientState s (dpInitProg (c, rho)); _
  rw [dpInitProg_state]
  refine ⟨hall.1, fun a ha => ?_, ⟨?_, ?_⟩, ?_⟩
  · have h1 : a < c.dpDistBase ∨ c.dpPredBase ≤ a := by
      have := c.layout_spec
      rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]
    exact (hall.2.1 a h1).trans (ht2_out a ha)
  · intro v p o hv
    rw [hall.2.2 v p o hv]
    have hp_lt : p < c.s := lt_of_le_of_lt hv.2.1 hrho
    split_ifs
    · nlinarith
    · exact le_rfl
  · intro v p o hv hd
    rw [hall.2.2 v p o hv] at hd ⊢
    have hvu : v.1 < 0 + c.s := by omega
    by_cases hsz : s.mem (c.compSzBase + (v.1 * c.s + p) * 2 + o) = 0
    · left
      simp only [hvu, hsz, and_self, ↓reduceIte]
      have hidx := slotIdx_lt v.2 (lt_of_le_of_lt hv.2.1 hrho) hv.2.2.1
      have hpr := ht2_pred ((v.1 * c.s + p) * 2 + o) hidx
      rw [← Nat.add_assoc] at hpr
      have hge : c.dpPredBase ≤ c.dpPredBase + (v.1 * c.s + p) * 2 + o := by omega
      exact ⟨(hall.2.1 _ (Or.inr hge)).trans hpr,
        (decodeSlot_properties hH hrho htbl hv).1.mpr hsz, trivial⟩
    · simp only [hsz, and_false, ↓reduceIte] at hd; omega
  · intro w q o' hw P hP hpen
    obtain ⟨hne, hchain, hsrc, hlast⟩ := hP
    have hlen1 : P.length = 1 := by
      have hpos := List.length_pos_of_ne_nil hne
      by_contra hne1
      exact absurd (hpen (by omega)) (Nat.not_lt_zero _)
    have hPeq : P = [decodeSlot hH hrho htbl hw] := by
      cases P with
      | nil => exact absurd rfl hne
      | cons a tl =>
        cases tl with
        | nil => simp only [List.getLast_singleton] at hlast; rw [hlast]
        | cons _ _ => simp at hlen1
    have hsrc' : (decodeSlot hH hrho htbl hw).IsSource := by
      subst hPeq; simpa using hsrc
    have hsz0 : s.mem (c.compSzBase + (w.1 * c.s + q) * 2 + o') = 0 :=
      (decodeSlot_properties hH hrho htbl hw).1.mp hsrc'
    rw [hall.2.2 w q o' hw]
    have hwu : w.1 < 0 + c.s := by omega
    simp only [hwu, hsz0, and_self, ↓reduceIte, hPeq, statePathWeight_singleton, decodeSlot_radius]
    exact le_rfl

/-! ### Step 2: Specification of `dpRelaxProg` -/

/-- Shared monotonicity, frozen-layer preservation, and soundness invariant across Phase 4
relaxation steps. -/
private def RelaxStepInv {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem₀ : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    (sz : ℕ) (mOld mNew : ℕ → ℕ) : Prop :=
  (∀ idx < 2 * (c.s * c.s), mNew (c.dpDistBase + idx) ≤ mOld (c.dpDistBase + idx)) ∧
  (∀ (u : Fin c.s) (pu ou : ℕ), IsValidSlot c rho mem₀ u pu ou →
    mem₀ (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) ≤ sz →
    mNew (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) =
      mOld (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou)) ∧
  DPSoundAt hH hrho htbl sz mNew

private theorem relaxStepInv_refl {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem₀ : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    (sz : ℕ) {m : ℕ → ℕ} (hsnd : DPSoundAt hH hrho htbl sz m) :
    RelaxStepInv hH hrho htbl sz m m :=
  ⟨fun _ _ => le_rfl, fun _ _ _ _ _ => rfl, hsnd⟩

private theorem relaxStepInv_trans {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem₀ : ℕ → ℕ} {hH : H.Connected} {hrho : rho < c.s} {htbl : HoldsCompAndReq H rho mem₀}
    {sz : ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h12 : RelaxStepInv hH hrho htbl sz m₁ m₂)
    (h23 : RelaxStepInv hH hrho htbl sz m₂ m₃) :
    RelaxStepInv hH hrho htbl sz m₁ m₃ :=
  ⟨fun idx hidx => (h23.1 idx hidx).trans (h12.1 idx hidx),
   fun u pu ou hu hszu => (h23.2.1 u pu ou hu hszu).trans (h12.2.1 u pu ou hu hszu),
   h23.2.2⟩

/-- Monotonicity, frozen-layer preservation, and soundness preservation for a single
`dpRelaxWrite` call on a valid arc `(v, p, o) → (w, q, o')`. -/
private theorem dpRelaxWrite_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho sz : ℕ}
    {mem₀ : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    {v w : Fin c.s} {p o q o' dcur : ℕ}
    (hv : IsValidSlot c rho mem₀ v p o) (hw : IsValidSlot c rho mem₀ w q o')
    (hszv : mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + o) = sz)
    (hdist : mem₀ (c.distBase + v.1 * c.s + w.1) = p + q + 1)
    (hlbl1 : mem₀ (c.compLblBase + (v.1 * c.s + p) * c.s + w.1) = (1 - o) + 1)
    (hlbl2 : mem₀ (c.compLblBase + (w.1 * c.s + q) * c.s + v.1) = o' + 1)
    {t : Memory.State} (hpre : ∀ a < c.dpDistBase, t.mem a = mem₀ a)
    (hdcur_eq : dcur = t.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o))
    (hdcur_le : dcur ≤ c.s * c.s)
    (hsnd : DPSoundAt hH hrho htbl sz t.mem) :
    let t' := (Memory.spec 0).clientState t (dpRelaxWrite ((c, v.1, p, o, dcur), (w.1, q, o')))
    RelaxStepInv hH hrho htbl sz t.mem t'.mem ∧
    ((stateDigraph H).Adj (decodeSlot hH hrho htbl hv) (decodeSlot hH hrho htbl hw) →
      t'.mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o') ≤ dcur + q) := by
  have hp_lt : p < c.s := lt_of_le_of_lt hv.2.1 hrho
  have hq_lt : q < c.s := lt_of_le_of_lt hw.2.1 hrho
  have hreq1_lt : c.reqBase + ((v.1 * c.s + p) * 2 + (1 - o)) * c.s + w.1 < c.dpDistBase := by
    have h1 := List.mul_add_lt_sq v.2 hp_lt
    have h2 : (v.1 * c.s + p) * 2 + (1 - o) < 2 * (c.s * c.s) := by have := hv.2.2.1; omega
    have h3 : (((v.1 * c.s + p) * 2 + (1 - o)) + 1) * c.s ≤ 2 * (c.s * c.s) * c.s :=
      Nat.mul_le_mul_right c.s h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h3
    have := c.layout_spec; omega
  have hreq2_lt : c.reqBase + ((w.1 * c.s + q) * 2 + o') * c.s + v.1 < c.dpDistBase := by
    have h1 := List.mul_add_lt_sq w.2 hq_lt
    have h2 : (w.1 * c.s + q) * 2 + o' < 2 * (c.s * c.s) := by have := hw.2.2.1; omega
    have h3 : (((w.1 * c.s + q) * 2 + o') + 1) * c.s ≤ 2 * (c.s * c.s) * c.s :=
      Nat.mul_le_mul_right c.s h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h3
    have := c.layout_spec; omega
  dsimp only
  rw [dpRelaxWrite_state, hpre _ hreq1_lt, hpre _ hreq2_lt]
  by_cases hreq : mem₀ (c.reqBase + ((v.1 * c.s + p) * 2 + (1 - o)) * c.s + w.1) ≤ q ∧
      mem₀ (c.reqBase + ((w.1 * c.s + q) * 2 + o') * c.s + v.1) ≤ p
  · simp only [hreq, and_self, ↓reduceIte]
    have hadj : (stateDigraph H).Adj (decodeSlot hH hrho htbl hv) (decodeSlot hH hrho htbl hw) :=
      (decodeSlot_adj_iff hH hrho htbl hv hw).mpr ⟨hdist, hlbl1, hlbl2, hreq.1, hreq.2⟩
    have hsz_lt : sz < mem₀ (c.compSzBase + (w.1 * c.s + q) * 2 + o') := by
      have hcard := stateDigraph_leftSide_card_lt hH hadj
      rw [(decodeSlot_properties hH hrho htbl hv).2.2,
        (decodeSlot_properties hH hrho htbl hw).2.2, hszv] at hcard
      exact hcard
    by_cases himp : dcur + q < t.mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o')
    · simp only [himp, ↓reduceIte]
      let dAddr := c.dpDistBase + (w.1 * c.s + q) * 2 + o'
      let pAddr := c.dpPredBase + (w.1 * c.s + q) * 2 + o'
      have hd_lt_p : dAddr < c.dpPredBase := dpDist_lt_dpPred w.2 hq_lt hw.2.2.1
      have hp_ge_p : c.dpPredBase ≤ pAddr := by dsimp only [pAddr]; omega
      have hne_dp : dAddr ≠ pAddr := by omega
      have hcand_le : dcur + q ≤ c.s * c.s := by
        have hold := hsnd.1 w q o' hw; omega
      have hupd_dist : ∀ idx < 2 * (c.s * c.s),
          (Function.update (Function.update t.mem dAddr (dcur + q)) pAddr
            ((v.1 * c.s + p) * 2 + o)) (c.dpDistBase + idx) =
          if c.dpDistBase + idx = dAddr then dcur + q else t.mem (c.dpDistBase + idx) := by
        intro idx hidx
        have hnep : c.dpDistBase + idx ≠ pAddr := by
          dsimp only [pAddr]; have := c.layout_spec; omega
        rw [Function.update_of_ne hnep]
        by_cases hEq : c.dpDistBase + idx = dAddr
        · simp only [hEq, ↓reduceIte, Function.update_self]
        · simp only [hEq, ↓reduceIte, Function.update_of_ne hEq]
      have hne_of_sz : ∀ (u : Fin c.s) (pu ou : ℕ), IsValidSlot c rho mem₀ u pu ou →
          mem₀ (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) ≤ sz →
          c.dpDistBase + (u.1 * c.s + pu) * 2 + ou ≠ dAddr := fun u pu ou hu hszu heq => by
        dsimp only [dAddr] at heq
        have heq' : (u.1 * c.s + pu) * 2 + ou = (w.1 * c.s + q) * 2 + o' := by omega
        have hinj := slotIdx_inj (lt_of_le_of_lt hu.2.1 hrho) hu.2.2.1 hq_lt hw.2.2.1 heq'
        have h1 : mem₀ (c.compSzBase + (u.1 * c.s + pu) * 2 + ou) =
            mem₀ (c.compSzBase + (w.1 * c.s + q) * 2 + o') := by
          rw [hinj.1, hinj.2.1, hinj.2.2]
        omega
      refine ⟨⟨fun idx hidx => ?_, fun u pu ou hu hszu => ?_, ⟨?_, ?_⟩⟩, fun _ => ?_⟩
      · rw [hupd_dist idx hidx]; split_ifs with hEq
        · rw [hEq]; exact le_of_lt himp
        · exact le_rfl
      · have hidx := slotIdx_lt u.2 (lt_of_le_of_lt hu.2.1 hrho) hu.2.2.1
        have h1 := hupd_dist ((u.1 * c.s + pu) * 2 + ou) hidx
        rw [← Nat.add_assoc] at h1
        have hne := hne_of_sz u pu ou hu hszu
        rw [h1]; simp only [hne, ↓reduceIte]
      · intro u pu ou hu
        have hidx := slotIdx_lt u.2 (lt_of_le_of_lt hu.2.1 hrho) hu.2.2.1
        have h1 := hupd_dist ((u.1 * c.s + pu) * 2 + ou) hidx
        rw [← Nat.add_assoc] at h1
        rw [h1]; split_ifs
        · omega
        · exact hsnd.1 u pu ou hu
      · intro u pu ou hu hd'
        have hidx := slotIdx_lt u.2 (lt_of_le_of_lt hu.2.1 hrho) hu.2.2.1
        have h1 := hupd_dist ((u.1 * c.s + pu) * 2 + ou) hidx
        rw [← Nat.add_assoc] at h1
        by_cases hEq : c.dpDistBase + (u.1 * c.s + pu) * 2 + ou = dAddr
        · have hEq' : (u.1 * c.s + pu) * 2 + ou = (w.1 * c.s + q) * 2 + o' := by
            dsimp only [dAddr] at hEq; omega
          obtain ⟨hu_eq, rfl, rfl⟩ :=
            slotIdx_inj (lt_of_le_of_lt hu.2.1 hrho) hu.2.2.1 hq_lt hw.2.2.1 hEq'
          have huf : u = w := Fin.ext hu_eq
          subst huf
          right
          refine ⟨v, p, o, hv, ?_, by omega, hadj, ?_, ?_⟩
          · exact Function.update_self pAddr _ _
          · have hidxv := slotIdx_lt v.2 hp_lt hv.2.2.1
            have hv1 := hupd_dist ((v.1 * c.s + p) * 2 + o) hidxv
            rw [← Nat.add_assoc] at hv1
            have hnev := hne_of_sz v p o hv (by omega)
            rw [hv1]; simp only [hnev, ↓reduceIte, ← hdcur_eq]; exact hdcur_le
          · have hidxv := slotIdx_lt v.2 hp_lt hv.2.2.1
            have hv1 := hupd_dist ((v.1 * c.s + p) * 2 + o) hidxv
            rw [← Nat.add_assoc] at hv1
            have hnev := hne_of_sz v p o hv (by omega)
            rw [h1, hv1]; simp only [hEq, hnev, ↓reduceIte, ← hdcur_eq]
        · rw [h1] at hd' ⊢; simp only [hEq, ↓reduceIte] at hd' ⊢
          have hnep : c.dpPredBase + (u.1 * c.s + pu) * 2 + ou ≠ pAddr := fun hpEq =>
            hEq (by dsimp only [dAddr, pAddr] at *; omega)
          have hned : c.dpPredBase + (u.1 * c.s + pu) * 2 + ou ≠ dAddr := by omega
          rw [Function.update_of_ne hnep, Function.update_of_ne hned]
          rcases hsnd.2 u pu ou hu hd' with
            hsrc | ⟨u₀, pu₀, ou₀, hu₀, hpr₀, hsz₀, hadj₀, hdu₀, heq₀⟩
          · exact Or.inl hsrc
          · right
            have hidx0 := slotIdx_lt u₀.2 (lt_of_le_of_lt hu₀.2.1 hrho) hu₀.2.2.1
            have h0 := hupd_dist ((u₀.1 * c.s + pu₀) * 2 + ou₀) hidx0
            rw [← Nat.add_assoc] at h0
            have hne0 := hne_of_sz u₀ pu₀ ou₀ hu₀ hsz₀
            refine ⟨u₀, pu₀, ou₀, hu₀, hpr₀, hsz₀, hadj₀, ?_, ?_⟩
            · rw [h0]; simp only [hne0, ↓reduceIte]; exact hdu₀
            · rw [h0]; simp only [hne0, ↓reduceIte]; exact heq₀
      · rw [Function.update_of_ne hne_dp, Function.update_self]
    · simp only [himp, ↓reduceIte]
      exact ⟨relaxStepInv_refl hH hrho htbl sz hsnd, fun _ => by omega⟩
  · simp only [hreq, ↓reduceIte]
    refine ⟨relaxStepInv_refl hH hrho htbl sz hsnd, fun hadj => ?_⟩
    have hcond := (decodeSlot_adj_iff hH hrho htbl hv hw).mp hadj
    exact absurd ⟨hcond.2.2.2.1, hcond.2.2.2.2⟩ hreq

/-- Exact invariant for one `dpRelaxWStep` call from valid slot `(v, p, o)` in layer `sz`. -/
private theorem dpRelaxWStep_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho sz : ℕ}
    {mem₀ : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    {v w : Fin c.s} {p o dcur : ℕ}
    (hv : IsValidSlot c rho mem₀ v p o)
    (hszv : mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + o) = sz)
    {t : Memory.State} (hpre : ∀ a < c.dpDistBase, t.mem a = mem₀ a)
    (hdcur_eq : dcur = t.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o))
    (hdcur_le : dcur ≤ c.s * c.s)
    (hsnd : DPSoundAt hH hrho htbl sz t.mem) :
    let t' := (Memory.spec 0).clientState t (dpRelaxWStep ((c, rho, v.1, p, o, dcur), w.1))
    RelaxStepInv hH hrho htbl sz t.mem t'.mem ∧
    (∀ (q o' : ℕ) (hw : IsValidSlot c rho mem₀ w q o'),
      (stateDigraph H).Adj (decodeSlot hH hrho htbl hv) (decodeSlot hH hrho htbl hw) →
      t'.mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o') ≤ dcur + q) := by
  have hp_lt : p < c.s := lt_of_le_of_lt hv.2.1 hrho
  have hcomp_lt : ∀ a b u, a < c.s → b < c.s → u < c.s →
      c.compLblBase + (a * c.s + b) * c.s + u < c.dpDistBase := fun a b u ha hb hu => by
    have h1 := List.mul_add_lt_sq ha hb
    have h2 : (a * c.s + b + 1) * c.s ≤ c.s * c.s * c.s := Nat.mul_le_mul_right c.s h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    have := c.layout_spec; omega
  have hdist_lt : c.distBase + v.1 * c.s + w.1 < c.dpDistBase := by
    have := List.mul_add_lt_sq v.2 w.2
    have := c.layout_spec; omega
  dsimp only
  rw [dpRelaxWStep_state, hpre _ (hcomp_lt v.1 p w.1 v.2 hp_lt w.2)]
  by_cases hlbl1 : mem₀ (c.compLblBase + (v.1 * c.s + p) * c.s + w.1) = (1 - o) + 1
  · simp only [hlbl1, ↓reduceIte]
    rw [hpre _ hdist_lt]
    by_cases hdist : p + 2 ≤ mem₀ (c.distBase + v.1 * c.s + w.1) ∧
        mem₀ (c.distBase + v.1 * c.s + w.1) ≤ p + rho + 1
    · simp only [hdist, and_self, ↓reduceIte]
      set q0 := mem₀ (c.distBase + v.1 * c.s + w.1) - p - 1
      have hq0_lt : q0 < c.s := by omega
      have hkap_lt : c.kappaBase + w.1 * c.s + q0 < c.dpDistBase := by
        have := List.mul_add_lt_sq w.2 hq0_lt
        have := c.layout_spec; omega
      rw [dpRelaxWInner_state, hpre _ hkap_lt]
      by_cases hkap : mem₀ (c.kappaBase + w.1 * c.s + q0) ≤ 2
      · simp only [hkap, ↓reduceIte]
        rw [hpre _ (hcomp_lt w.1 q0 v.1 w.2 hq0_lt v.2)]
        by_cases hlbl2 : 1 ≤ mem₀ (c.compLblBase + (w.1 * c.s + q0) * c.s + v.1) ∧
            mem₀ (c.compLblBase + (w.1 * c.s + q0) * c.s + v.1) ≤ 2
        · simp only [hlbl2, and_self, ↓reduceIte]
          set o0 := mem₀ (c.compLblBase + (w.1 * c.s + q0) * c.s + v.1) - 1
          have hw0 : IsValidSlot c rho mem₀ w q0 o0 := ⟨by omega, by omega, by omega, hkap⟩
          have hrw := dpRelaxWrite_spec hH hrho htbl hv hw0 hszv (by omega) hlbl1 (by omega)
            hpre hdcur_eq hdcur_le hsnd
          refine ⟨hrw.1, fun q o' hw hadj => ?_⟩
          have hcond := (decodeSlot_adj_iff hH hrho htbl hv hw).mp hadj
          have hq_eq : q = q0 := by omega
          subst hq_eq
          have ho'_eq : o' = o0 := by
            have := hcond.2.2.1; omega
          subst ho'_eq
          exact hrw.2 hadj
        · simp only [hlbl2, ↓reduceIte]
          refine ⟨relaxStepInv_refl hH hrho htbl sz hsnd, fun q o' hw hadj => ?_⟩
          have hcond := (decodeSlot_adj_iff hH hrho htbl hv hw).mp hadj
          have hq_eq : q = q0 := by omega
          subst hq_eq
          have := hw.2.2.1; have := hcond.2.2.1; omega
      · simp only [hkap, ↓reduceIte]
        refine ⟨relaxStepInv_refl hH hrho htbl sz hsnd, fun q o' hw hadj => ?_⟩
        have hcond := (decodeSlot_adj_iff hH hrho htbl hv hw).mp hadj
        have hq_eq : q = q0 := by omega
        subst hq_eq; exact absurd hw.2.2.2 hkap
    · simp only [hdist, ↓reduceIte]
      refine ⟨relaxStepInv_refl hH hrho htbl sz hsnd, fun q o' hw hadj => ?_⟩
      have hcond := (decodeSlot_adj_iff hH hrho htbl hv hw).mp hadj
      have := hw.1; have := hw.2.1; omega
  · simp only [hlbl1, ↓reduceIte]
    refine ⟨relaxStepInv_refl hH hrho htbl sz hsnd, fun q o' hw hadj => ?_⟩
    exact absurd ((decodeSlot_adj_iff hH hrho htbl hv hw).mp hadj).2.1 hlbl1

/-- Invariant for `dpRelaxSlot ((c, rho, sz, v.1, p), o)` on a valid slot `(v, p, o)`. -/
private theorem dpRelaxSlot_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho sz : ℕ}
    {mem₀ : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    {v : Fin c.s} {p o : ℕ} (hv : IsValidSlot c rho mem₀ v p o)
    {t : Memory.State} (hpre : ∀ a < c.dpDistBase, t.mem a = mem₀ a)
    (hsnd : DPSoundAt hH hrho htbl sz t.mem) :
    let t' := (Memory.spec 0).clientState t (dpRelaxSlot ((c, rho, sz, v.1, p), o))
    RelaxStepInv hH hrho htbl sz t.mem t'.mem ∧
    (mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + o) = sz →
      t.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ≤ c.s * c.s →
      ∀ (w : Fin c.s) (q o' : ℕ) (hw : IsValidSlot c rho mem₀ w q o'),
        (stateDigraph H).Adj (decodeSlot hH hrho htbl hv) (decodeSlot hH hrho htbl hw) →
        t'.mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o') ≤
          t.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) + q) := by
  have hp_lt : p < c.s := lt_of_le_of_lt hv.2.1 hrho
  change let t' := (Memory.spec 0).clientState t (dpRelaxSlot ((c, rho, sz, v.1, p), o)); _
  rw [dpRelaxSlot_state, hpre _ (compSz_lt_dpDist v.2 hp_lt hv.2.2.1)]
  by_cases hszv : mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + o) = sz
  · simp only [hszv, ↓reduceIte]
    set dcur := t.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o)
    by_cases hdcur : dcur ≤ c.s * c.s
    · simp only [hdcur, ↓reduceIte]
      have hloop := iterate_invariant_of dpRelaxWStep (c, rho, v.1, p, o, dcur)
        (fun rem wIdx u =>
          wIdx + rem = c.s ∧
          (∀ a < c.dpDistBase, u.mem a = mem₀ a) ∧
          RelaxStepInv hH hrho htbl sz t.mem u.mem ∧
          (∀ (w : Fin c.s) (q o' : ℕ) (hw : IsValidSlot c rho mem₀ w q o'),
            w.1 < wIdx →
            (stateDigraph H).Adj (decodeSlot hH hrho htbl hv) (decodeSlot hH hrho htbl hw) →
            u.mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o') ≤ dcur + q))
        (fun rem wIdx u ⟨hsum, hpreu, hinvu, hdone⟩ => by
          have hw_lt : wIdx < c.s := by omega
          let hwf : Fin c.s := ⟨wIdx, hw_lt⟩
          have hdcur_u : dcur = u.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) :=
            (hinvu.2.1 v p o hv (by omega)).symm
          have hst := dpRelaxWStep_spec hH hrho htbl (w := hwf) hv hszv hpreu hdcur_u hdcur
            hinvu.2.2
          have hfrm := dpRelaxWStep_frame (v := v.1) (p := p) (o := o) (dcur := dcur) hrho hw_lt u
          rw [dpRelaxWStep_result]
          refine ⟨by omega, fun a ha => (hfrm.2 a (Or.inl ha)).trans (hpreu a ha),
            relaxStepInv_trans hinvu hst.1, fun w q o' hw hlt hadj => ?_⟩
          by_cases heq : w.1 = wIdx
          · have hweq : w = hwf := Fin.ext heq; subst hweq
            exact hst.2 q o' hw hadj
          · have hidx := slotIdx_lt w.2 (lt_of_le_of_lt hw.2.1 hrho) hw.2.2.1
            have h1 := hst.1.1 ((w.1 * c.s + q) * 2 + o') hidx
            rw [← Nat.add_assoc] at h1
            exact h1.trans (hdone w q o' hw (by omega) hadj))
        (n := c.s) (a := 0) (s := t)
        ⟨Nat.zero_add _, hpre, relaxStepInv_refl hH hrho htbl sz hsnd,
          fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      refine ⟨hloop.2.2.1, fun _ _ w q o' hw hadj =>
        hloop.2.2.2 w q o' hw (by omega) hadj⟩
    · simp only [hdcur, ↓reduceIte]
      exact ⟨relaxStepInv_refl hH hrho htbl sz hsnd, fun _ h => h.elim⟩
  · simp only [hszv, ↓reduceIte]
    exact ⟨relaxStepInv_refl hH hrho htbl sz hsnd, fun h => h.elim⟩

/-- Specification of one full topological layer `dpRelaxSzStep ((c, rho), sz)`: preserves
`DPSoundAt sz` and advances `DPComplete sz` to `DPComplete (sz + 1)`. -/
private theorem dpRelaxSzStep_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho sz : ℕ}
    {mem₀ : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    {t : Memory.State} (hpre : ∀ a < c.dpDistBase, t.mem a = mem₀ a)
    (hsnd : DPSoundAt hH hrho htbl sz t.mem)
    (hcomp : DPComplete hH hrho htbl sz t.mem) :
    let t' := (Memory.spec 0).clientState t (dpRelaxSzStep ((c, rho), sz))
    (∀ idx < 2 * (c.s * c.s), t'.mem (c.dpDistBase + idx) ≤ t.mem (c.dpDistBase + idx)) ∧
    DPSoundAt hH hrho htbl (sz + 1) t'.mem ∧
    DPComplete hH hrho htbl (sz + 1) t'.mem := by
  -- Track all arcs out of slots `(v, p, o)` visited in layer `sz` with `dpDist ≤ c.s * c.s`.
  have hP_loop : ∀ (v : Fin c.s) (u : Memory.State),
      (∀ a < c.dpDistBase, u.mem a = mem₀ a) →
      DPSoundAt hH hrho htbl sz u.mem →
      let u' := (Memory.spec 0).clientState u (iterate dpRelaxPStep (c, rho, sz, v.1) rho 1)
      (∀ idx < 2 * (c.s * c.s), u'.mem (c.dpDistBase + idx) ≤ u.mem (c.dpDistBase + idx)) ∧
      (∀ (z : Fin c.s) (pz oz : ℕ), IsValidSlot c rho mem₀ z pz oz →
        mem₀ (c.compSzBase + (z.1 * c.s + pz) * 2 + oz) ≤ sz →
        u'.mem (c.dpDistBase + (z.1 * c.s + pz) * 2 + oz) =
          u.mem (c.dpDistBase + (z.1 * c.s + pz) * 2 + oz)) ∧
      DPSoundAt hH hrho htbl sz u'.mem ∧
      (∀ (p o : ℕ) (hv : IsValidSlot c rho mem₀ v p o),
        mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + o) = sz →
        u.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ≤ c.s * c.s →
        ∀ (w : Fin c.s) (q o' : ℕ) (hw : IsValidSlot c rho mem₀ w q o'),
          (stateDigraph H).Adj (decodeSlot hH hrho htbl hv) (decodeSlot hH hrho htbl hw) →
          u'.mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o') ≤
            u.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) + q) := by
    intro v u hpreu hsndu
    have hinv := iterate_invariant_of dpRelaxPStep (c, rho, sz, v.1)
      (fun rem p x =>
        1 ≤ p ∧ p + rem = rho + 1 ∧
        (∀ a < c.dpDistBase, x.mem a = mem₀ a) ∧
        (∀ idx < 2 * (c.s * c.s), x.mem (c.dpDistBase + idx) ≤ u.mem (c.dpDistBase + idx)) ∧
        (∀ (z : Fin c.s) (pz oz : ℕ), IsValidSlot c rho mem₀ z pz oz →
          mem₀ (c.compSzBase + (z.1 * c.s + pz) * 2 + oz) ≤ sz →
          x.mem (c.dpDistBase + (z.1 * c.s + pz) * 2 + oz) =
            u.mem (c.dpDistBase + (z.1 * c.s + pz) * 2 + oz)) ∧
        DPSoundAt hH hrho htbl sz x.mem ∧
        (∀ (p₀ o₀ : ℕ) (hv : IsValidSlot c rho mem₀ v p₀ o₀),
          p₀ < p →
          mem₀ (c.compSzBase + (v.1 * c.s + p₀) * 2 + o₀) = sz →
          u.mem (c.dpDistBase + (v.1 * c.s + p₀) * 2 + o₀) ≤ c.s * c.s →
          ∀ (w : Fin c.s) (q o' : ℕ) (hw : IsValidSlot c rho mem₀ w q o'),
            (stateDigraph H).Adj (decodeSlot hH hrho htbl hv) (decodeSlot hH hrho htbl hw) →
            x.mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o') ≤
              u.mem (c.dpDistBase + (v.1 * c.s + p₀) * 2 + o₀) + q))
      (fun rem p x ⟨hp1, hsum, hprex, hmonox, hfrzx, hsndx, hdonex⟩ => by
        have hp_lt : p < c.s := by omega
        have hkap_lt : c.kappaBase + v.1 * c.s + p < c.dpDistBase := by
          have := List.mul_add_lt_sq v.2 hp_lt
          have := c.layout_spec; omega
        rw [dpRelaxPStep_result, dpRelaxPStep_state, hprex _ hkap_lt]
        by_cases hkap : mem₀ (c.kappaBase + v.1 * c.s + p) ≤ 2
        · simp only [hkap, ↓reduceIte]
          have hv0 : IsValidSlot c rho mem₀ v p 0 := ⟨hp1, by omega, by omega, hkap⟩
          have hv1 : IsValidSlot c rho mem₀ v p 1 := ⟨hp1, by omega, by omega, hkap⟩
          have hs0 := dpRelaxSlot_spec hH hrho htbl hv0 hprex hsndx
          have hf0 := dpRelaxSlot_frame (sz := sz) (v := v.1) (p := p) (o := 0) hrho x
          set xm := (Memory.spec 0).clientState x (dpRelaxSlot ((c, rho, sz, v.1, p), 0))
          have hprem : ∀ a < c.dpDistBase, xm.mem a = mem₀ a := fun a ha =>
            (hf0.2 a (Or.inl ha)).trans (hprex a ha)
          have hs1 := dpRelaxSlot_spec hH hrho htbl hv1 hprem hs0.1.2.2
          have hf1 := dpRelaxSlot_frame (sz := sz) (v := v.1) (p := p) (o := 1) hrho xm
          refine ⟨by omega, by omega, fun a ha => (hf1.2 a (Or.inl ha)).trans (hprem a ha),
            fun idx hidx => (hs1.1.1 idx hidx).trans ((hs0.1.1 idx hidx).trans (hmonox idx hidx)),
            fun z pz oz hz hszz =>
              (hs1.1.2.1 z pz oz hz hszz).trans ((hs0.1.2.1 z pz oz hz hszz).trans
                (hfrzx z pz oz hz hszz)),
            hs1.1.2.2, fun p₀ o₀ hv hlt hsz0 hdu0 w q o' hw hadj => ?_⟩
          have hidxw := slotIdx_lt w.2 (lt_of_le_of_lt hw.2.1 hrho) hw.2.2.1
          by_cases hpeq : p₀ = p
          · subst hpeq
            have ho_cases : o₀ = 0 ∨ o₀ = 1 := by have := hv.2.2.1; omega
            rcases ho_cases with rfl | rfl
            · have h1 := hs1.1.1 ((w.1 * c.s + q) * 2 + o') hidxw
              rw [← Nat.add_assoc] at h1
              have hfx := hfrzx v p₀ 0 hv0 (by omega)
              exact h1.trans (by
                have := hs0.2 hsz0 (by rw [hfx]; exact hdu0) w q o' hw hadj
                rwa [hfx] at this)
            · have hfx := (hs0.1.2.1 v p₀ 1 hv1 (by omega)).trans (hfrzx v p₀ 1 hv1 (by omega))
              have := hs1.2 hsz0 (by rw [hfx]; exact hdu0) w q o' hw hadj
              rwa [hfx] at this
          · have h1 := (hs1.1.1 ((w.1 * c.s + q) * 2 + o') hidxw).trans
              (hs0.1.1 ((w.1 * c.s + q) * 2 + o') hidxw)
            rw [← Nat.add_assoc] at h1
            exact h1.trans (hdonex p₀ o₀ hv (by omega) hsz0 hdu0 w q o' hw hadj)
        · simp only [hkap, ↓reduceIte]
          refine ⟨by omega, by omega, hprex, hmonox, hfrzx, hsndx,
            fun p₀ o₀ hv hlt hsz0 hdu0 w q o' hw hadj => ?_⟩
          have hne : p₀ ≠ p := fun heq => hkap (heq ▸ hv.2.2.2)
          exact hdonex p₀ o₀ hv (by omega) hsz0 hdu0 w q o' hw hadj)
      (n := rho) (a := 1) (s := u)
      ⟨le_rfl, by omega, hpreu, fun _ _ => le_rfl, fun _ _ _ _ _ => rfl, hsndu,
        fun _ _ hv hlt => by have := hv.1; omega⟩
    exact ⟨hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
      fun p o hv hsz0 hdu0 w q o' hw hadj =>
        hinv.2.2.2.2.2.2 p o hv (by have := hv.2.1; omega) hsz0 hdu0 w q o' hw hadj⟩
  have hV_loop := iterate_invariant_of dpRelaxVStep (c, rho, sz)
    (fun rem v u =>
      v + rem = c.s ∧
      (∀ a < c.dpDistBase, u.mem a = mem₀ a) ∧
      (∀ idx < 2 * (c.s * c.s), u.mem (c.dpDistBase + idx) ≤ t.mem (c.dpDistBase + idx)) ∧
      (∀ (z : Fin c.s) (pz oz : ℕ), IsValidSlot c rho mem₀ z pz oz →
        mem₀ (c.compSzBase + (z.1 * c.s + pz) * 2 + oz) ≤ sz →
        u.mem (c.dpDistBase + (z.1 * c.s + pz) * 2 + oz) =
          t.mem (c.dpDistBase + (z.1 * c.s + pz) * 2 + oz)) ∧
      DPSoundAt hH hrho htbl sz u.mem ∧
      (∀ (v₀ : Fin c.s) (p₀ o₀ : ℕ) (hv : IsValidSlot c rho mem₀ v₀ p₀ o₀),
        v₀.1 < v →
        mem₀ (c.compSzBase + (v₀.1 * c.s + p₀) * 2 + o₀) = sz →
        t.mem (c.dpDistBase + (v₀.1 * c.s + p₀) * 2 + o₀) ≤ c.s * c.s →
        ∀ (w : Fin c.s) (q o' : ℕ) (hw : IsValidSlot c rho mem₀ w q o'),
          (stateDigraph H).Adj (decodeSlot hH hrho htbl hv) (decodeSlot hH hrho htbl hw) →
          u.mem (c.dpDistBase + (w.1 * c.s + q) * 2 + o') ≤
            t.mem (c.dpDistBase + (v₀.1 * c.s + p₀) * 2 + o₀) + q))
    (fun rem v u ⟨hsum, hpreu, hmonou, hfrzu, hsndu, hdoneu⟩ => by
      have hv_lt : v < c.s := by omega
      let hvf : Fin c.s := ⟨v, hv_lt⟩
      have hP := hP_loop hvf u hpreu hsndu
      have hfV := dpRelaxVStep_frame (sz := sz) (v := v) hrho u
      rw [dpRelaxVStep_result, dpRelaxVStep_state]
      refine ⟨by omega, fun a ha => by
          have h2 := hfV.2 a (Or.inl ha)
          rw [dpRelaxVStep_state] at h2
          exact h2.trans (hpreu a ha),
        fun idx hidx => (hP.1 idx hidx).trans (hmonou idx hidx),
        fun z pz oz hz hszz => (hP.2.1 z pz oz hz hszz).trans (hfrzu z pz oz hz hszz),
        hP.2.2.1, fun v₀ p₀ o₀ hv hlt hsz0 hdt0 w q o' hw hadj => ?_⟩
      by_cases hveq : v₀.1 = v
      · have hfeq : v₀ = hvf := Fin.ext hveq; subst hfeq
        have hfu := hfrzu hvf p₀ o₀ hv (by omega)
        have := hP.2.2.2 p₀ o₀ hv hsz0 (by rw [hfu]; exact hdt0) w q o' hw hadj
        rwa [hfu] at this
      · have hidxw := slotIdx_lt w.2 (lt_of_le_of_lt hw.2.1 hrho) hw.2.2.1
        have h1 := hP.1 ((w.1 * c.s + q) * 2 + o') hidxw
        rw [← Nat.add_assoc] at h1
        exact h1.trans (hdoneu v₀ p₀ o₀ hv (by omega) hsz0 hdt0 w q o' hw hadj))
    (n := c.s) (a := 0) (s := t)
    ⟨Nat.zero_add _, hpre, fun _ _ => le_rfl, fun _ _ _ _ _ => rfl, hsnd,
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  change let t' := (Memory.spec 0).clientState t (dpRelaxSzStep ((c, rho), sz)); _
  rw [dpRelaxSzStep_state]
  refine ⟨hV_loop.2.2.1, dpSoundAt_mono (Nat.le_succ sz) hV_loop.2.2.2.2.1, ?_⟩
  -- Prove `DPComplete (sz + 1)`.
  intro w q o' hw P hP hpen
  by_cases hlen : 2 ≤ P.length
  · have hlt_succ := hpen hlen
    by_cases hlt_sz : Nat.card (P[P.length - 2]'(by omega)).leftSide < sz
    · exact dpComplete_of_le hcomp hV_loop.2.2.1 w q o' hw P hP (fun _ => hlt_sz)
    · have hcard_eq : Nat.card (P[P.length - 2]'(by omega)).leftSide = sz := by omega
      obtain ⟨hne, hchain, hsrc, hlast⟩ := hP
      set σ := P[P.length - 2]'(by omega)
      set P_pref := P.dropLast
      have hlen_pref : P_pref.length = P.length - 1 := List.length_dropLast
      have hpref_ne : P_pref ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hP_split : P = P_pref ++ [decodeSlot hH hrho htbl hw] := by
        rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
      have hpref_chain : P_pref.IsChain (stateDigraph H).Adj := by
        rw [hP_split] at hchain; exact (List.isChain_append.mp hchain).1
      have hpref_head : (P_pref.head hpref_ne).IsSource := by
        have hhd' : P.head hne = P_pref.head hpref_ne := by
          simp only [List.head_eq_getElem]
          have h0 : P[0]'(List.length_pos_of_ne_nil hne) =
              (P_pref ++ [decodeSlot hH hrho htbl hw])[0]'(by
                rw [← hP_split]; exact List.length_pos_of_ne_nil hne) := by
            simp [hP_split]
          rw [h0, List.getElem_append_left (List.length_pos_of_ne_nil hpref_ne)]
        rwa [← hhd']
      have hpref_last : P_pref.getLast hpref_ne = σ := by
        rw [List.getLast_eq_getElem hpref_ne]
        have hdl : P_pref[P_pref.length - 1]'(by omega) = P[P_pref.length - 1]'(by omega) :=
          List.getElem_dropLast (by rw [List.length_dropLast]; omega)
        rw [hdl]; congr 1; omega
      have harc : (stateDigraph H).Adj σ (decodeSlot hH hrho htbl hw) := by
        have h1 := List.isChain_iff_getElem.mp hchain (P.length - 2) (by omega)
        have h2 : P[P.length - 2 + 1]'(by omega) = decodeSlot hH hrho htbl hw := by
          rw [← hlast, List.getLast_eq_getElem hne]; congr 1; omega
        rwa [h2] at h1
      obtain ⟨o, hv, hdec_v⟩ := exists_slot_decodeSlot_eq hH hrho htbl σ
      have hsz_v : mem₀ (c.compSzBase + (σ.center.1 * c.s + σ.radius) * 2 + o) = sz := by
        rw [← (decodeSlot_properties hH hrho htbl hv).2.2, hdec_v]; exact hcard_eq
      have hpref_pen : ∀ h2 : 2 ≤ P_pref.length,
          Nat.card (P_pref[P_pref.length - 2]'(by omega)).leftSide < sz := by
        intro h2
        have ha : (stateDigraph H).Adj (P_pref[P_pref.length - 2]'(by omega)) σ := by
          have h1 := List.isChain_iff_getElem.mp hpref_chain (P_pref.length - 2) (by omega)
          have hlast' : P_pref[P_pref.length - 2 + 1]'(by omega) = σ := by
            rw [← hpref_last, List.getLast_eq_getElem hpref_ne]; congr 1; omega
          rwa [hlast'] at h1
        rw [← hcard_eq]; exact stateDigraph_leftSide_card_lt hH ha
      have hd_pref : t.mem (c.dpDistBase + (σ.center.1 * c.s + σ.radius) * 2 + o) ≤
          statePathWeight P_pref :=
        hcomp σ.center σ.radius o hv P_pref ⟨hpref_ne, hpref_chain, hpref_head,
          hpref_last.trans hdec_v.symm⟩ hpref_pen
      have hwt_le : statePathWeight P_pref ≤ c.s * c.s := by
        have h1 := (statePath_length_and_weight_le hH hpref_chain).2
        rw [Fintype.card_fin, ← htbl.1] at h1
        exact h1.trans (Nat.mul_le_mul_left c.s (le_of_lt hrho))
      have hrelaxed := hV_loop.2.2.2.2.2 σ.center σ.radius o hv
        (by have := hV_loop.1; have := σ.center.isLt; omega) hsz_v
        (hd_pref.trans hwt_le) w q o' hw (by rw [hdec_v]; exact harc)
      have hwt_eq : statePathWeight P = statePathWeight P_pref + q := by
        rw [hP_split, statePathWeight_append, statePathWeight_singleton, decodeSlot_radius]
      omega
  · exact dpComplete_of_le hcomp hV_loop.2.2.1 w q o' hw P hP (fun h2 => absurd h2 hlen)

private theorem dpRelaxProg_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem₀ : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s) (htbl : HoldsCompAndReq H rho mem₀)
    {s : Memory.State} (hpre : ∀ a < c.dpDistBase, s.mem a = mem₀ a)
    (hsnd : DPSoundAt hH hrho htbl 0 s.mem) (hcomp : DPComplete hH hrho htbl 0 s.mem) :
    let s' := (Memory.spec 0).clientState s (dpRelaxProg (c, rho))
    s'.frontier = s.frontier ∧
    (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s'.mem a = s.mem a) ∧
    DPSoundAt hH hrho htbl c.s s'.mem ∧
    DPComplete hH hrho htbl c.s s'.mem := by
  have hloop := iterate_invariant_of dpRelaxSzStep (c, rho)
    (fun rem sz t =>
      sz + rem = c.s ∧ t.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → t.mem a = s.mem a) ∧
      DPSoundAt hH hrho htbl sz t.mem ∧ DPComplete hH hrho htbl sz t.mem)
    (fun rem sz t ⟨hsum, hfr, hfrm, hsndt, hcompt⟩ => by
      have hpret : ∀ a < c.dpDistBase, t.mem a = mem₀ a := fun a ha =>
        (hfrm a (Or.inl ha)).trans (hpre a ha)
      have hst := dpRelaxSzStep_spec hH hrho htbl hpret hsndt hcompt
      have hfs := dpRelaxSzStep_frame (sz := sz) hrho t
      rw [dpRelaxSzStep_result]
      exact ⟨by omega, hfs.1.trans hfr, fun a ha => (hfs.2 a ha).trans (hfrm a ha),
        hst.2.1, hst.2.2⟩)
    (n := c.s) (a := 0) (s := s) ⟨Nat.zero_add _, rfl, fun _ _ => rfl, hsnd, hcomp⟩
  change let s' := (Memory.spec 0).clientState s (dpRelaxProg (c, rho)); _
  rw [dpRelaxProg_state]
  have hsz_eq : 0 + c.s = c.s := Nat.zero_add _
  refine ⟨hloop.2.1, hloop.2.2.1, ?_, ?_⟩
  · exact dpSoundAt_mono (by omega) hloop.2.2.2.1
  · intro w q o' hw P hP hpen
    exact hloop.2.2.2.2 w q o' hw P hP (fun h2 => by have := hpen h2; omega)

/-! ### Step 3: Reconstructing a source-to-`τ` chain from `DPSoundAt` -/

private theorem exists_sourcePath_of_dpSound {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem₀ dpMem : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s)
    (htbl : HoldsCompAndReq H rho mem₀) (hsnd : DPSoundAt hH hrho htbl c.s dpMem) :
    ∀ (k : ℕ) (v : Fin c.s) (p o : ℕ) (hv : IsValidSlot c rho mem₀ v p o),
      mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + o) ≤ k →
      dpMem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ≤ c.s * c.s →
      ∃ P : List (OrientedState H),
        IsSourcePathTo H P (decodeSlot hH hrho htbl hv) ∧
        statePathWeight P = dpMem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) := by
  intro k
  induction k with
  | zero =>
    intro v p o hv hsz hd
    rcases hsnd.2 v p o hv hd with ⟨_, hsrc, hdp⟩ | ⟨u, pu, ou, hu, _, _, hadj, _, _⟩
    · exact ⟨[decodeSlot hH hrho htbl hv], ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
        hsrc, rfl⟩, by simp [hdp]⟩
    · have hlt := stateDigraph_leftSide_card_lt hH hadj
      rw [(decodeSlot_properties hH hrho htbl hv).2.2] at hlt; omega
  | succ k ih =>
    intro v p o hv hsz hd
    rcases hsnd.2 v p o hv hd with ⟨_, hsrc, hdp⟩ | ⟨u, pu, ou, hu, _, _, hadj, hdu, heq⟩
    · exact ⟨[decodeSlot hH hrho htbl hv], ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
        hsrc, rfl⟩, by simp [hdp]⟩
    · have hlt := stateDigraph_leftSide_card_lt hH hadj
      rw [(decodeSlot_properties hH hrho htbl hu).2.2,
        (decodeSlot_properties hH hrho htbl hv).2.2] at hlt
      obtain ⟨Pu, ⟨hne, hch, hsrc, hlast⟩, hwt⟩ := ih u pu ou hu (by omega) hdu
      refine ⟨Pu ++ [decodeSlot hH hrho htbl hv], ⟨List.append_ne_nil_of_right_ne_nil Pu
        (List.cons_ne_nil _ _), ?_, ?_, List.getLast_append_singleton Pu⟩, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast hne] at hx
        have hxe : x = decodeSlot hH hrho htbl hu := (Option.some.inj hx).symm.trans hlast
        have hye : y = decodeSlot hH hrho htbl hv := by simpa [eq_comm] using hy
        rw [hxe, hye]; exact hadj
      · rw [List.head_append_of_ne_nil hne]; exact hsrc
      · rw [statePathWeight_append, statePathWeight_singleton, decodeSlot_radius, hwt, heq]

/-! ### Step 4: Specification of `dpBestSinkProg` -/

private theorem dpBestSinkProg_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem₀ : ℕ → ℕ} (hs2 : 2 ≤ c.s) (hH : H.Connected) (hrho : rho < c.s)
    (htbl : HoldsCompAndReq H rho mem₀) {s : Memory.State}
    (hpre : ∀ a < c.dpDistBase, s.mem a = mem₀ a)
    (hsnd : DPSoundAt hH hrho htbl c.s s.mem)
    (hcomp : DPComplete hH hrho htbl c.s s.mem) :
    let res := (Memory.spec 0).clientResult s (dpBestSinkProg (c, rho))
    (Memory.spec 0).clientState s (dpBestSinkProg (c, rho)) = s ∧
    res.1 = pathBroadcastDominationNumber H ∧
    ∃ (v : Fin c.s) (p o : ℕ) (hv : IsValidSlot c rho mem₀ v p o),
      res.2 = (v.1 * c.s + p) * 2 + o ∧
      (decodeSlot hH hrho htbl hv).IsSink ∧
      s.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) = res.1 ∧
      res.1 ≤ c.s * c.s := by
  have : Nontrivial (Fin c.s) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  -- Every valid sink has `dpDist ≥ γ_path(H)`.
  have hsink_ge : ∀ (v : Fin c.s) (p o : ℕ) (hv : IsValidSlot c rho mem₀ v p o),
      (decodeSlot hH hrho htbl hv).IsSink →
      pathBroadcastDominationNumber H ≤ s.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) := by
    intro v p o hv hsnk
    by_cases hd : s.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ≤ c.s * c.s
    · have hsz_lt : mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + o) < c.s := by
        rw [← (decodeSlot_properties hH hrho htbl hv).2.2]; exact card_leftSide_lt _
      obtain ⟨P, ⟨hne, hch, hsrc, hlast⟩, hwt⟩ :=
        exists_sourcePath_of_dpSound hH hrho htbl hsnd c.s v p o hv (by omega) hd
      have hsts : IsSourceToSinkPath H P := ⟨hne, hch, hsrc, by rwa [hlast]⟩
      obtain ⟨hpath, hcost⟩ := statePathBroadcast_sound hH hsts
      rw [← hwt, ← hcost]
      exact pathBroadcastDominationNumber_le_cost hpath
    · obtain ⟨f, hf⟩ := exists_optimalPathBroadcast hH
      obtain ⟨P₀, hP₀, hP₀w⟩ := exists_statePath_of_optimalPathBroadcast hH hf
      have hwt_le : statePathWeight P₀ ≤ c.s * c.s := by
        have h1 := (statePath_length_and_weight_le hH hP₀.chain).2
        rw [Fintype.card_fin, ← htbl.1] at h1
        exact h1.trans (Nat.mul_le_mul_left c.s (le_of_lt hrho))
      rw [← hf.cost_eq, ← hP₀w]; omega
  -- Existence of an optimal sink slot with `dpDist ≤ γ_path(H) ≤ c.s * c.s`.
  have hex_opt : ∃ (v₀ : Fin c.s) (p₀ o₀ : ℕ) (hv₀ : IsValidSlot c rho mem₀ v₀ p₀ o₀),
      (decodeSlot hH hrho htbl hv₀).IsSink ∧
      s.mem (c.dpDistBase + (v₀.1 * c.s + p₀) * 2 + o₀) = pathBroadcastDominationNumber H ∧
      pathBroadcastDominationNumber H ≤ c.s * c.s := by
    obtain ⟨f, hf⟩ := exists_optimalPathBroadcast hH
    obtain ⟨P₀, hP₀, hP₀w⟩ := exists_statePath_of_optimalPathBroadcast hH hf
    set τ₀ := P₀.getLast hP₀.nonempty
    obtain ⟨o₀, hv₀, hdec₀⟩ := exists_slot_decodeSlot_eq hH hrho htbl τ₀
    have hsnk₀ : (decodeSlot hH hrho htbl hv₀).IsSink := by rw [hdec₀]; exact hP₀.last_isSink
    have hle₀ : s.mem (c.dpDistBase + (τ₀.center.1 * c.s + τ₀.radius) * 2 + o₀) ≤
        statePathWeight P₀ :=
      hcomp τ₀.center τ₀.radius o₀ hv₀ P₀ ⟨hP₀.nonempty, hP₀.chain, hP₀.head_isSource,
        hdec₀.symm⟩ (fun _ => card_leftSide_lt _)
    have hge₀ := hsink_ge τ₀.center τ₀.radius o₀ hv₀ hsnk₀
    have hwt_le : statePathWeight P₀ ≤ c.s * c.s := by
      have h1 := (statePath_length_and_weight_le hH hP₀.chain).2
      rw [Fintype.card_fin, ← htbl.1] at h1
      exact h1.trans (Nat.mul_le_mul_left c.s (le_of_lt hrho))
    rw [hP₀w, hf.cost_eq] at hle₀ hwt_le
    exact ⟨τ₀.center, τ₀.radius, o₀, hv₀, hsnk₀, le_antisymm hle₀ hge₀, hwt_le⟩
  -- Best-accumulator invariant across the `(v, p, o)` scan.
  let BestInv (bc bi : ℕ) (visited : Fin c.s → ℕ → Prop) : Prop :=
    (bc = c.s * c.s + 1 ∨
      ∃ (u : Fin c.s) (pu ou : ℕ) (hu : IsValidSlot c rho mem₀ u pu ou),
        bi = (u.1 * c.s + pu) * 2 + ou ∧ (decodeSlot hH hrho htbl hu).IsSink ∧
        s.mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou) = bc ∧ bc ≤ c.s * c.s) ∧
    (∀ (u : Fin c.s) (pu ou : ℕ) (hu : IsValidSlot c rho mem₀ u pu ou),
      visited u pu → (decodeSlot hH hrho htbl hu).IsSink →
      bc ≤ s.mem (c.dpDistBase + (u.1 * c.s + pu) * 2 + ou))
  have hslot_step : ∀ (v : Fin c.s) (p o bc bi : ℕ) (hv : IsValidSlot c rho mem₀ v p o)
      (P : Fin c.s → ℕ → Prop), BestInv bc bi P →
      let r := (Memory.spec 0).clientResult s (dpBestSlot ((c, v.1, p, o), (bc, bi)))
      BestInv r.1 r.2 P ∧ r.1 ≤ bc ∧
      ((decodeSlot hH hrho htbl hv).IsSink →
        r.1 ≤ s.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o)) := by
    intro v p o bc bi hv P hbi
    have hp_lt : p < c.s := lt_of_le_of_lt hv.2.1 hrho
    have hev := dpBestSlot_eval c v.1 p o bc bi s
    dsimp only at hev ⊢
    rw [hev.1, hpre _ (compSz_lt_dpDist v.2 hp_lt (by have := hv.2.2.1; omega))]
    by_cases hcond : mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + (1 - o)) = 0 ∧
        s.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) < bc
    · simp only [hcond, and_self, ↓reduceIte]
      have hsnk : (decodeSlot hH hrho htbl hv).IsSink :=
        (decodeSlot_properties hH hrho htbl hv).2.1.mpr hcond.1
      have hle_sq : s.mem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ≤ c.s * c.s := by
        rcases hbi.1 with hinf | ⟨_, _, _, _, _, _, _, hsq⟩ <;> omega
      exact ⟨⟨Or.inr ⟨v, p, o, hv, rfl, hsnk, rfl, hle_sq⟩,
          fun u pu ou hu hvis hs => (le_of_lt hcond.2).trans (hbi.2 u pu ou hu hvis hs)⟩,
        le_of_lt hcond.2, fun _ => le_rfl⟩
    · simp only [hcond, ↓reduceIte]
      refine ⟨hbi, le_rfl, fun hsnk => ?_⟩
      have hsz0 := (decodeSlot_properties hH hrho htbl hv).2.1.mp hsnk
      by_contra hlt; exact hcond ⟨hsz0, by omega⟩
  have hP_inv : ∀ (v : Fin c.s) (bc bi : ℕ), BestInv bc bi (fun u _ => u.1 < v.1) →
      let r := (Memory.spec 0).clientResult s (iterate dpBestPStep (c, v.1) rho (1, bc, bi))
      BestInv r.2.1 r.2.2 (fun u _ => u.1 < v.1 + 1) ∧
      (Memory.spec 0).clientState s (iterate dpBestPStep (c, v.1) rho (1, bc, bi)) = s := by
    intro v bc bi hbi0
    have hinv := iterate_invariant_of dpBestPStep (c, v.1)
      (fun rem q t => t = s ∧ 1 ≤ q.1 ∧ q.1 + rem = rho + 1 ∧
        BestInv q.2.1 q.2.2 (fun u pu => u.1 < v.1 ∨ (u.1 = v.1 ∧ pu < q.1)))
      (fun rem q t ⟨ht, hp1, hsum, hbi⟩ => by
        subst ht
        have hp_lt : q.1 < c.s := by omega
        have hst_s := dpBestPStep_state c v.1 q.1 q.2.1 q.2.2 t
        have hkap_lt : c.kappaBase + v.1 * c.s + q.1 < c.dpDistBase := by
          have := List.mul_add_lt_sq v.2 hp_lt
          have := c.layout_spec; omega
        refine ⟨hst_s.2, by rw [hst_s.1]; omega, by rw [hst_s.1]; omega, ?_⟩
        rw [dpBestPStep_result, hpre _ hkap_lt]
        by_cases hkap : mem₀ (c.kappaBase + v.1 * c.s + q.1) ≤ 2
        · simp only [hkap, ↓reduceIte]
          have hv0 : IsValidSlot c rho mem₀ v q.1 0 := ⟨hp1, by omega, by omega, hkap⟩
          have hv1 : IsValidSlot c rho mem₀ v q.1 1 := ⟨hp1, by omega, by omega, hkap⟩
          have hs0 := hslot_step v q.1 0 q.2.1 q.2.2 hv0 _ hbi
          set r1 := (Memory.spec 0).clientResult t (dpBestSlot ((c, v.1, q.1, 0), (q.2.1, q.2.2)))
          have hs1 := hslot_step v q.1 1 r1.1 r1.2 hv1 _ hs0.1
          refine ⟨hs1.1.1, fun u pu ou hu hvis hsnk => ?_⟩
          by_cases hmatch : u.1 = v.1 ∧ pu = q.1
          · have huf : u = v := Fin.ext hmatch.1; subst huf; obtain rfl := hmatch.2
            have ho_cases : ou = 0 ∨ ou = 1 := by have := hu.2.2.1; omega
            rcases ho_cases with rfl | rfl
            · exact hs1.2.1.trans (hs0.2.2 hsnk)
            · exact hs1.2.2 hsnk
          · exact hs1.1.2 u pu ou hu (by rcases hvis with h | ⟨h1, h2⟩ <;> omega) hsnk
        · simp only [hkap, ↓reduceIte]
          refine ⟨hbi.1, fun u pu ou hu hvis hsnk => ?_⟩
          have hne : ¬ (u.1 = v.1 ∧ pu = q.1) := fun ⟨h1, h2⟩ => by
            have hk := hu.2.2.2; rw [h1, h2] at hk; exact hkap hk
          exact hbi.2 u pu ou hu (by rcases hvis with h | ⟨h1, h2⟩ <;> omega) hsnk)
      (n := rho) (a := (1, bc, bi)) (s := s)
      ⟨rfl, le_rfl, by omega, ⟨hbi0.1, fun u pu ou hu hvis hsnk =>
        hbi0.2 u pu ou hu (by
          rcases hvis with h | ⟨_, h2⟩
          · exact h
          · have := hu.1; omega) hsnk⟩⟩
    have hq1 : ((Memory.spec 0).clientResult s
        (iterate dpBestPStep (c, v.1) rho (1, bc, bi))).1 = rho + 1 := by
      have := hinv.2.2.1; omega
    refine ⟨⟨hinv.2.2.2.1, fun u pu ou hu hlt hsnk => ?_⟩, hinv.1⟩
    exact hinv.2.2.2.2 u pu ou hu (by have := hu.2.1; omega) hsnk
  have hV_inv := iterate_invariant_of dpBestVStep (c, rho)
    (fun rem q t => t = s ∧ q.1 + rem = c.s ∧
      BestInv q.2.1 q.2.2 (fun u _ => u.1 < q.1))
    (fun rem q t ⟨ht, hsum, hbi⟩ => by
      subst ht
      have hst_s := dpBestVStep_state c rho q.1 q.2.1 q.2.2 t
      have hP := hP_inv ⟨q.1, by omega⟩ q.2.1 q.2.2 hbi
      refine ⟨hst_s.2, by rw [hst_s.1]; omega, ?_⟩
      rw [dpBestVStep_result]
      exact hP.1)
    (n := c.s) (a := (0, c.s * c.s + 1, 2 * (c.s * c.s))) (s := s)
    ⟨rfl, Nat.zero_add _, ⟨Or.inl rfl, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  have hbsp := dpBestSinkProg_eval c rho s
  dsimp only at hbsp ⊢
  rw [hbsp.1, hbsp.2]
  obtain ⟨v₀, p₀, o₀, hv₀, hsnk₀, hopt_eq, hopt_le⟩ := hex_opt
  have hbc_le : ((Memory.spec 0).clientResult s (iterate dpBestVStep (c, rho) c.s
      (0, c.s * c.s + 1, 2 * (c.s * c.s)))).2.1 ≤ pathBroadcastDominationNumber H := by
    rw [← hopt_eq]
    have hq1 : ((Memory.spec 0).clientResult s (iterate dpBestVStep (c, rho) c.s
        (0, c.s * c.s + 1, 2 * (c.s * c.s)))).1 = c.s := by have := hV_inv.2.1; omega
    exact hV_inv.2.2.2 v₀ p₀ o₀ hv₀ (by rw [hq1]; exact v₀.2) hsnk₀
  rcases hV_inv.2.2.1 with hinf | ⟨u, pu, ou, hu, hbi, hsnk, hdu, hsq⟩
  · omega
  · have hge := hsink_ge u pu ou hu hsnk
    have heq : ((Memory.spec 0).clientResult s (iterate dpBestVStep (c, rho) c.s
        (0, c.s * c.s + 1, 2 * (c.s * c.s)))).2.1 = pathBroadcastDominationNumber H := by omega
    exact ⟨hV_inv.1, heq, u, pu, ou, hu, hbi, hsnk, hdu, hsq⟩

/-! ### Step 5: Specification of `dpReconstructProg` and full `dpProg_spec` -/

private theorem dpRecon_loop_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem₀ dpMem : ℕ → ℕ} (hH : H.Connected) (hrho : rho < c.s)
    (htbl : HoldsCompAndReq H rho mem₀) (hsnd : DPSoundAt hH hrho htbl c.s dpMem) :
    ∀ (k rem : ℕ) (v : Fin c.s) (p o : ℕ) (hv : IsValidSlot c rho mem₀ v p o)
      (t : Memory.State),
      mem₀ (c.compSzBase + (v.1 * c.s + p) * 2 + o) ≤ k →
      k + 1 ≤ rem →
      dpMem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ≤ c.s * c.s →
      (∀ a, c.dpDistBase ≤ a → a < c.outBase → t.mem a = dpMem a) →
      ∃ P : List (OrientedState H),
        IsSourcePathTo H P (decodeSlot hH hrho htbl hv) ∧
        statePathWeight P = dpMem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) ∧
        let t' := (Memory.spec 0).clientState t
          (iterate dpReconStep c rem ((v.1 * c.s + p) * 2 + o))
        t'.frontier = t.frontier ∧
        (∀ a, (a < c.outBase ∨ c.outBase + c.s ≤ a) → t'.mem a = t.mem a) ∧
        (∀ u : Fin c.s, t'.mem (c.outBase + u.1) =
          if (∃ σ ∈ P, σ.center = u) then statePathBroadcast P u else t.mem (c.outBase + u.1)) := by
  have hnoop : ∀ (r cur : ℕ) (u : Memory.State), 2 * (c.s * c.s) ≤ cur →
      (Memory.spec 0).clientState u (iterate dpReconStep c r cur) = u := by
    intro r
    induction r with
    | zero => intro _ _ _; rfl
    | succ r' ih =>
      intro cur u hge
      change (Memory.spec 0).clientState u (dpReconStep (c, cur) >>= iterate dpReconStep c r') = u
      rw [clientState_bind]
      have hev := dpReconStep_eval c cur u
      have hnot : ¬ cur < 2 * (c.s * c.s) := by omega
      simp only [hnot, ↓reduceIte] at hev
      rw [hev.1, hev.2]; exact ih cur u hge
  intro k
  induction k with
  | zero =>
    intro rem v p o hv t hsz hrem hd hdp
    obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
    have hp_lt : p < c.s := lt_of_le_of_lt hv.2.1 hrho
    have hcur_lt : (v.1 * c.s + p) * 2 + o < 2 * (c.s * c.s) := slotIdx_lt v.2 hp_lt hv.2.2.1
    have hdec := slotIdx_decode (v := v.1) hp_lt hv.2.2.1
    rcases hsnd.2 v p o hv hd with ⟨hpr, hsrc, hdp_eq⟩ | ⟨u, pu, ou, hu, _, _, hadj, _, _⟩
    · set σ := decodeSlot hH hrho htbl hv
      refine ⟨[σ], ⟨List.cons_ne_nil _ _, List.isChain_singleton _, hsrc, rfl⟩,
        by simp [σ, hdp_eq], ?_⟩
      dsimp only
      rw [show iterate dpReconStep c (r + 1) ((v.1 * c.s + p) * 2 + o) =
          dpReconStep (c, (v.1 * c.s + p) * 2 + o) >>= iterate dpReconStep c r from rfl,
        clientState_bind]
      have hev := dpReconStep_eval c ((v.1 * c.s + p) * 2 + o) t
      simp only [hcur_lt, ↓reduceIte] at hev
      have hpr_lt : c.dpPredBase + ((v.1 * c.s + p) * 2 + o) < c.outBase := by
        have := dpPred_lt_out (c := c) v.2 hp_lt hv.2.2.1; omega
      have hpr_ge : c.dpDistBase ≤ c.dpPredBase + ((v.1 * c.s + p) * 2 + o) := by
        have := c.layout_spec; omega
      have hres_eq : (Memory.spec 0).clientResult t
          (dpReconStep (c, (v.1 * c.s + p) * 2 + o)) = 2 * (c.s * c.s) := by
        rw [hev.1, Function.update_of_ne (by omega), hdp _ hpr_ge hpr_lt, ← Nat.add_assoc, hpr]
      rw [hres_eq, hev.2, hnoop r _ _ le_rfl]
      refine ⟨rfl, fun a ha => Function.update_of_ne (by rw [hdec.2.1]; omega) _ _, fun u => ?_⟩
      rw [hdec.2.1, hdec.2.2]
      by_cases huv : u = v
      · subst huv
        have hex : ∃ τ ∈ ([σ] : List (OrientedState H)), τ.center = u :=
          ⟨σ, by simp, decodeSlot_center ..⟩
        simp only [hex, ↓reduceIte, Function.update_self]
        have hc := statePathBroadcast_apply_of_mem hH (List.isChain_singleton σ) (σ := σ) (by simp)
        simpa [σ] using hc.symm
      · have hno : ¬ ∃ τ ∈ ([σ] : List (OrientedState H)), τ.center = u := by
          rintro ⟨τ, hτ, hc⟩; simp only [List.mem_singleton] at hτ; subst hτ
          exact huv (hc.symm.trans (decodeSlot_center ..))
        simp only [hno, ↓reduceIte]
        exact Function.update_of_ne (fun h => huv (Fin.ext (by omega))) _ _
    · have hlt := stateDigraph_leftSide_card_lt hH hadj
      rw [(decodeSlot_properties hH hrho htbl hv).2.2] at hlt; omega
  | succ k ih =>
    intro rem v p o hv t hsz hrem hd hdp
    obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
    have hp_lt : p < c.s := lt_of_le_of_lt hv.2.1 hrho
    have hcur_lt : (v.1 * c.s + p) * 2 + o < 2 * (c.s * c.s) := slotIdx_lt v.2 hp_lt hv.2.2.1
    have hdec := slotIdx_decode (v := v.1) hp_lt hv.2.2.1
    set σ := decodeSlot hH hrho htbl hv
    have hstep_ev := dpReconStep_eval c ((v.1 * c.s + p) * 2 + o) t
    simp only [hcur_lt, ↓reduceIte] at hstep_ev
    have hpr_lt : c.dpPredBase + ((v.1 * c.s + p) * 2 + o) < c.outBase := by
      have := dpPred_lt_out (c := c) v.2 hp_lt hv.2.2.1; omega
    have hpr_ge : c.dpDistBase ≤ c.dpPredBase + ((v.1 * c.s + p) * 2 + o) := by
      have := c.layout_spec; omega
    have hnext_eq : (Memory.spec 0).clientResult t
        (dpReconStep (c, (v.1 * c.s + p) * 2 + o)) =
        dpMem (c.dpPredBase + (v.1 * c.s + p) * 2 + o) := by
      rw [hstep_ev.1, Function.update_of_ne (by omega), hdp _ hpr_ge hpr_lt, ← Nat.add_assoc]
    rcases hsnd.2 v p o hv hd with ⟨hpr, hsrc, hdp_eq⟩ | ⟨u, pu, ou, hu, hpr, _, hadj, hdu, heq⟩
    · refine ⟨[σ], ⟨List.cons_ne_nil _ _, List.isChain_singleton _, hsrc, rfl⟩,
        by simp [σ, hdp_eq], ?_⟩
      dsimp only
      rw [show iterate dpReconStep c (r + 1) ((v.1 * c.s + p) * 2 + o) =
          dpReconStep (c, (v.1 * c.s + p) * 2 + o) >>= iterate dpReconStep c r from rfl,
        clientState_bind, hnext_eq, hpr, hstep_ev.2, hnoop r _ _ le_rfl]
      refine ⟨rfl, fun a ha => Function.update_of_ne (by rw [hdec.2.1]; omega) _ _, fun x => ?_⟩
      rw [hdec.2.1, hdec.2.2]
      by_cases hxv : x = v
      · subst hxv
        have hex : ∃ τ ∈ ([σ] : List (OrientedState H)), τ.center = x :=
          ⟨σ, by simp, decodeSlot_center ..⟩
        simp only [hex, ↓reduceIte, Function.update_self]
        have hc := statePathBroadcast_apply_of_mem hH (List.isChain_singleton σ) (σ := σ) (by simp)
        simpa [σ] using hc.symm
      · have hno : ¬ ∃ τ ∈ ([σ] : List (OrientedState H)), τ.center = x := by
          rintro ⟨τ, hτ, hc⟩; simp only [List.mem_singleton] at hτ; subst hτ
          exact hxv (hc.symm.trans (decodeSlot_center ..))
        simp only [hno, ↓reduceIte]
        exact Function.update_of_ne (fun h => hxv (Fin.ext (by omega))) _ _
    · have hlt := stateDigraph_leftSide_card_lt hH hadj
      rw [(decodeSlot_properties hH hrho htbl hu).2.2,
        (decodeSlot_properties hH hrho htbl hv).2.2] at hlt
      set t1 : Memory.State := ⟨Function.update t.mem (c.outBase + v.1) p, t.frontier⟩
      have hst1_eq : (Memory.spec 0).clientState t
          (dpReconStep (c, (v.1 * c.s + p) * 2 + o)) = t1 := by
        rw [hstep_ev.2, hdec.2.1, hdec.2.2]
      have hdp1 : ∀ a, c.dpDistBase ≤ a → a < c.outBase → t1.mem a = dpMem a := fun a h1 h2 =>
        (Function.update_of_ne (by omega) _ _).trans (hdp a h1 h2)
      obtain ⟨Pu, ⟨hne, hch, hsrc, hlast⟩, hwt, hfr', hout', hmem'⟩ :=
        ih r u pu ou hu t1 (by omega) (by omega) hdu hdp1
      set P := Pu ++ [σ]
      have hP_ne : P ≠ [] := List.append_ne_nil_of_right_ne_nil Pu (List.cons_ne_nil _ _)
      have hP_ch : P.IsChain (stateDigraph H).Adj := by
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast hne] at hx
        have hxe : x = decodeSlot hH hrho htbl hu := (Option.some.inj hx).symm.trans hlast
        have hye : y = σ := by simpa [eq_comm] using hy
        rw [hxe, hye]; exact hadj
      have hP_src : (P.head hP_ne).IsSource := by
        rw [List.head_append_of_ne_nil hne]; exact hsrc
      have hP_wt : statePathWeight P = dpMem (c.dpDistBase + (v.1 * c.s + p) * 2 + o) := by
        rw [statePathWeight_append, statePathWeight_singleton, decodeSlot_radius, hwt, heq]
      refine ⟨P, ⟨hP_ne, hP_ch, hP_src, List.getLast_append_singleton Pu⟩, hP_wt, ?_⟩
      dsimp only
      rw [show iterate dpReconStep c (r + 1) ((v.1 * c.s + p) * 2 + o) =
          dpReconStep (c, (v.1 * c.s + p) * 2 + o) >>= iterate dpReconStep c r from rfl,
        clientState_bind, hnext_eq, hpr, hst1_eq]
      refine ⟨hfr', fun a ha => (hout' a ha).trans (Function.update_of_ne (by omega) _ _),
        fun x => ?_⟩
      rw [hmem' x]
      by_cases hexu : ∃ τ ∈ Pu, τ.center = x
      · obtain ⟨τ, hτu, hτc⟩ := hexu
        have hexP : ∃ τ' ∈ P, τ'.center = x := ⟨τ, List.mem_append_left _ hτu, hτc⟩
        simp only [hexP, show ∃ τ ∈ Pu, τ.center = x from ⟨τ, hτu, hτc⟩, ↓reduceIte]
        rw [← hτc, statePathBroadcast_apply_of_mem hH hch hτu,
          statePathBroadcast_apply_of_mem hH hP_ch (List.mem_append_left _ hτu)]
      · simp only [hexu, ↓reduceIte]
        by_cases hxv : x = v
        · subst hxv
          have hexP : ∃ τ' ∈ P, τ'.center = x :=
            ⟨σ, List.mem_append_right _ (by simp), decodeSlot_center ..⟩
          simp only [hexP, ↓reduceIte, t1, Function.update_self]
          have hc := statePathBroadcast_apply_of_mem hH hP_ch (σ := σ)
            (List.mem_append_right _ (by simp))
          simpa [σ] using hc.symm
        · have hnoP : ¬ ∃ τ' ∈ P, τ'.center = x := by
            rintro ⟨τ', hτ'P, hτ'c⟩
            rcases List.mem_append.mp hτ'P with h1 | h2
            · exact hexu ⟨τ', h1, hτ'c⟩
            · simp only [List.mem_singleton] at h2; subst h2
              exact hxv (hτ'c.symm.trans (decodeSlot_center ..))
          simp only [hnoP, ↓reduceIte, t1]
          exact Function.update_of_ne (fun h => hxv (Fin.ext (by omega))) _ _

/-- **Full specification of Phase 4 (`dpProg`)**: given `HoldsCompAndReq H rho s.mem` for a
connected graph `H` on `Fin c.s` (`2 ≤ c.s`, `rho = graphRadius H < c.s`), `dpProg (c, rho)`
returns `pathBroadcastDominationNumber H`, writes an `IsOptimalPathBroadcast H` to
`[c.outBase, c.outBase + c.s)`, preserves memory outside `[c.dpDistBase, c.outBase + c.s)`, and
preserves `s.frontier`. -/
theorem dpProg_spec {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    (hs2 : 2 ≤ c.s) (hH : H.Connected) (hrho : rho < c.s) {s : Memory.State}
    (htbl : HoldsCompAndReq H rho s.mem) :
    let res := (Memory.spec 0).clientResult s (dpProg (c, rho))
    let s' := (Memory.spec 0).clientState s (dpProg (c, rho))
    res = pathBroadcastDominationNumber H ∧
    IsOptimalPathBroadcast H (fun v : Fin c.s => s'.mem (c.outBase + v.1)) ∧
    s'.frontier = s.frontier ∧
    (∀ a, (a < c.dpDistBase ∨ c.outBase + c.s ≤ a) → s'.mem a = s.mem a) := by
  have h1 := dpInitProg_spec hH hrho htbl
  set s1 := (Memory.spec 0).clientState s (dpInitProg (c, rho))
  have h2 := dpRelaxProg_spec hH hrho htbl (s := s1)
    (fun a ha => h1.2.1 a (Or.inl ha)) h1.2.2.1 h1.2.2.2
  set s2 := (Memory.spec 0).clientState s1 (dpRelaxProg (c, rho))
  have hpre2 : ∀ a < c.dpDistBase, s2.mem a = s.mem a := fun a ha =>
    (h2.2.1 a (Or.inl ha)).trans (h1.2.1 a (Or.inl ha))
  have h3 := dpBestSinkProg_spec hs2 hH hrho htbl hpre2 h2.2.2.1 h2.2.2.2
  set best := (Memory.spec 0).clientResult s2 (dpBestSinkProg (c, rho))
  obtain ⟨v, p, o, hv, hbi, hsnk, hdv, hsq⟩ := h3.2.2
  -- Analyze `dpReconstructProg (c, best.2)` starting from `s2`.
  have hfill := fillRangeProg_spec c.outBase 0 c.s s2
  set t0 := (Memory.spec 0).clientState s2 (fillRangeProg ((c.outBase, 0), c.s))
  have hsz_lt : s.mem (c.compSzBase + (v.1 * c.s + p) * 2 + o) < c.s := by
    rw [← (decodeSlot_properties hH hrho htbl hv).2.2]; exact card_leftSide_lt _
  have hdp0 : ∀ a, c.dpDistBase ≤ a → a < c.outBase → t0.mem a = s2.mem a := fun a _ hlt =>
    hfill.2.2 a (Or.inl hlt)
  obtain ⟨P, ⟨hne, hch, hsrc, hlast⟩, hwt, hfr_r, hout_r, hmem_r⟩ :=
    dpRecon_loop_spec hH hrho htbl h2.2.2.1 (c.s - 1) c.s v p o hv t0 (by omega) (by omega)
      (by omega) hdp0
  have hsts : IsSourceToSinkPath H P := ⟨hne, hch, hsrc, by rwa [hlast]⟩
  obtain ⟨hpath, hcost⟩ := statePathBroadcast_sound hH hsts
  have hdpev := dpProg_eval c rho s
  dsimp only at hdpev ⊢
  rw [hdpev.1, hdpev.2, h3.1, dpReconstructProg_state, hbi]
  have hf_eq : (fun u : Fin c.s =>
      ((Memory.spec 0).clientState t0
        (iterate dpReconStep c c.s ((v.1 * c.s + p) * 2 + o))).mem (c.outBase + u.1)) =
      statePathBroadcast P := by
    funext u
    rw [hmem_r u]
    split_ifs with hex
    · rfl
    · rw [hfill.2.1 u.1 u.2]
      symm
      exact statePathBroadcast_apply_of_not_mem (fun σ hσ hc => hex ⟨σ, hσ, hc⟩)
  refine ⟨h3.2.1, ?_, hfr_r.trans (hfill.1.trans (h2.1.trans h1.1)), fun a ha => ?_⟩
  · rw [hf_eq]
    refine ⟨hpath, ?_⟩
    rw [hcost, hwt, hdv, h3.2.1]
  · have ha_out : a < c.outBase ∨ c.outBase + c.s ≤ a := by
      rcases ha with h | h
      · exact Or.inl (lt_of_lt_of_le h (by have := c.layout_spec; omega))
      · exact Or.inr h
    have ha_dp : a < c.dpDistBase ∨ c.outBase ≤ a := by
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    exact (hout_r a ha_out).trans ((hfill.2.2 a ha_out).trans
      ((h2.2.1 a ha_dp).trans (h1.2.1 a ha_dp)))

end DPSpecHelpers

end Papers.arxiv_2605_20526
