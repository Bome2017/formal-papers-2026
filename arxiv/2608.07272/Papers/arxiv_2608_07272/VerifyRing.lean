module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youlong Ding, "Linear-Time Verification of
   Rings and Fields", arXiv:2608.07272, https://arxiv.org/abs/2608.07272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07272.VerifyRingSpec
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Ring Verification: Algorithms 2 & 3 and Theorems 1.1, 5.1, 5.2

This module assembles the complete deterministic linear-time (`O(n²)`) Word-RAM verifiers for
biadditivity / distributivity (Algorithm 2, `alg:bilinear`, `main.tex:521-548`) and finite rings
(Algorithm 3, `alg:main`, `main.tex:627-641`) from Youlong Ding, *"Linear-Time Verification of
Rings and Fields"* (`arXiv:2608.07272`), establishing Theorems 5.1 (`thm:bilinear`), 5.2
(`thm:main`), and 1.1 (`thm:intro-main`), together with a `Cslib.WordRAM.UniformLinearTime`
certificate.

## Main definitions

* `Papers.arxiv_2608_07272.verifyDistributiveFullCore`,
  `Papers.arxiv_2608_07272.verifyDistributiveFullProg`: end-to-end Word-RAM distributivity
  verifier executing Algorithm 1 (`verifyAbelianCore`) followed by Algorithm 2
  (`verifyDistributiveProg`).
* `Papers.arxiv_2608_07272.verifyRingCore`, `Papers.arxiv_2608_07272.verifyRingProg`:
  complete Word-RAM implementation of Algorithm 3 (`alg:main`).

## Main results

* `Papers.arxiv_2608_07272.verifyRingCore_spec`: full soundness, completeness, and preserved
  `AbelianCertLoaded` certificate of `verifyRingCore`.
* `Papers.arxiv_2608_07272.thm_bilinear`: Theorem 5.1 (`thm:bilinear`, `main.tex:550-555`).
* `Papers.arxiv_2608_07272.thm_main`: Theorem 5.2 (`thm:main`, `main.tex:674-677`).
* `Papers.arxiv_2608_07272.thm_intro_main`: Theorem 1.1 (`thm:intro-main`, `main.tex:117-119`).
* `Papers.arxiv_2608_07272.uniformLinearTime_ring`: `UniformLinearTime .standard` certificate
  for finite ring verification.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 1. Certificate Preservation & Ring Characterization Helpers -/

/-- Preserves `AbelianCertLoaded base A` across memory transitions that leave the metadata,
generators, orders, `τ`, and `σ` tables untouched and preserve `OrdersAndStridesLoaded`. -/
theorem abelianCertLoaded_of_preserves {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {s t : Memory.State} (h : AbelianCertLoaded base A s)
    (hpres : ∀ a,
      (outGBase base n ≤ a ∧ a < strideBase base n) ∨
      (tauBase base n ≤ a ∧ a < rowRBase base n) ∨
      (metaBase base n ≤ a ∧ a < metaBase base n + 2) →
      t.mem a = s.mem a)
    (hord_t : OrdersAndStridesLoaded base n
      (fun i : Fin (s.mem (metaBase base n + 0)) => s.mem (outDBase base n + i.1)) t) :
    AbelianCertLoaded base A t :=
  h.of_preserves hpres hord_t

private theorem isRingTable_iff_parts {n : ℕ} (A M : Fin n → Fin n → Fin n) :
    IsRingTable A M ↔
      IsAbelianGroupTable A ∧ (∀ x y z, M (M x y) z = M x (M y z)) ∧ IsBiadditive A M := by
  rw [isRingTable_iff_nonempty_nonUnitalRing]
  constructor
  · rintro ⟨R, hA, hM⟩
    refine ⟨(isAbelianGroupTable_iff_nonempty_addCommGroup A).mpr ⟨R.toAddCommGroup, hA⟩,
      fun x y z => by simp only [← hM]; exact R.mul_assoc x y z, ?_⟩
    rw [isBiadditive_iff]
    exact ⟨fun x y z => by simp only [← hA, ← hM]; exact R.left_distrib x y z,
      fun x y z => by simp only [← hA, ← hM]; exact R.right_distrib y z x⟩
  · rintro ⟨hAb, hassoc, hbi⟩
    obtain ⟨G, hG⟩ := (isAbelianGroupTable_iff_nonempty_addCommGroup A).mp hAb
    have hld := hbi.left_distrib
    have hrd := hbi.right_distrib
    have hzero_idem : ∀ u : Fin n, G.add u u = u → u = G.zero := fun u hu => by
      have h1 : G.add G.zero u = u := G.zero_add u
      have h2 : G.add (G.neg u) u = G.zero := G.neg_add_cancel u
      have h3 : G.add (G.add (G.neg u) u) u = G.add (G.neg u) (G.add u u) := G.add_assoc _ _ _
      rw [h2, h1, hu, h2] at h3
      exact h3
    have hzeroMul : ∀ x, M G.zero x = G.zero := fun x =>
      hzero_idem (M G.zero x) (by
        rw [hG, ← hrd x G.zero G.zero, ← hG]
        exact congrArg (M · x) (G.add_zero G.zero))
    have hmulZero : ∀ x, M x G.zero = G.zero := fun x =>
      hzero_idem (M x G.zero) (by
        rw [hG, ← hld x G.zero G.zero, ← hG]
        exact congrArg (M x) (G.add_zero G.zero))
    let R : NonUnitalRing (Fin n) :=
      { G with
        mul := M
        mul_assoc := hassoc
        left_distrib := fun x y z => by
          change M x (G.add y z) = G.add (M x y) (M x z)
          simp only [hG]; exact hld x y z
        right_distrib := fun x y z => by
          change M (G.add x y) z = G.add (M x z) (M y z)
          simp only [hG]; exact hrd z x y
        zero_mul := hzeroMul
        mul_zero := hmulZero }
    exact ⟨R, hG, fun _ _ => rfl⟩

/-! ### 2. End-to-End Distributivity Verifier (`verifyDistributiveFullProg`) -/

/-- Core Word-RAM routine for Theorem 5.1 (`thm:bilinear`): certifies `A` with Algorithm 1
(`verifyAbelianCore`) and then verifies biadditivity of `M` via Algorithm 2
(`verifyDistributiveProg`). -/
@[expose] def verifyDistributiveFullCore : (ℕ × ℕ) → Memory.Prog ℕ
  | (base, n) => do
    let okA ← verifyAbelianCore (base, n)
    if okA = 1 ∧ 1 ≤ n then do
      let k ← Memory.read (metaBase base n + 0)
      let z ← Memory.read (metaBase base n + 1)
      if k ≤ n ∧ z < n then do
        let resOrd ← checkOrdersAndStridesProg ((base, n), k)
        if resOrd.1 = 1 ∧ resOrd.2 = n then
          verifyDistributiveProg ((base, n), (k, z))
        else pure 0
      else pure 0
    else pure 0

/-- Standalone Word-RAM entry point for Theorem 5.1 (`thm:bilinear`) reading `n` from cell `1`
and allocating `ringScratch n` words of dirty scratch memory. -/
@[expose] def verifyDistributiveFullProg : Unit → Memory.Prog ℕ
  | () => do
    let n ← Memory.read 1
    let base ← Memory.allocDirty (ringScratch n)
    verifyDistributiveFullCore (base, n)

theorem verifyDistributiveFullCore_realizes :
    Realizes .exact verifyDistributiveFullCore
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        2 + 2 * (d.2 * d.2) ≤ d.1 ∧ Fits w (d.1 + ringScratch d.2))
      (fun _ _ => 0) := by
  unfold verifyDistributiveFullCore
  realize [verifyAbelianCore_realizes, checkOrdersAndStridesProg_realizes,
    verifyDistributiveProg_realizes]
  all_goals
    rcases d with ⟨base, n⟩
    dsimp only at *
    first
    | omega
    | exact h.2.of_le (by grind)

theorem verifyDistributiveFullProg_realizes :
    Realizes .exact verifyDistributiveFullProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        2 + 2 * (s.mem 1 * s.mem 1) ≤ s.frontier ∧
        Fits w (s.frontier + ringScratch (s.mem 1)))
      (fun _ _ => 0) := by
  unfold verifyDistributiveFullProg
  realize [verifyDistributiveFullCore_realizes]
  all_goals
    first
    | exact h.1
    | exact h.2
    | exact h.2.of_le (by grind)

theorem validHistory_verifyDistributiveFullCore {w base n : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (verifyDistributiveFullCore (base, n))) := by
  have hsAb : AbelianMemReady w base n s :=
    ⟨hs.1, by have := hs.2.1; omega,
      by have := hs.2.2; grind⟩
  unfold verifyDistributiveFullCore
  refine validHistory_bind_ringReady hs (validHistory_verifyAbelianCore hsAb) fun _ s1 hs1 => ?_
  refine validHistory_ite (fun hA => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have := hs1.2.2; grind) ?_
  refine validHistory_read_bind
    (by have := hs1.2.2; grind) ?_
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  have hs1Ab : AbelianMemReady w base n s1 :=
    ⟨hs1.1, by have := hs1.2.1; omega,
      by have := hs1.2.2; grind⟩
  refine validHistory_bind_ringReady hs1 (validHistory_checkOrdersAndStridesProg hs1Ab hc.1)
    fun _ s2 hs2 => ?_
  exact validHistory_ite (fun _ => validHistory_verifyDistributiveProg hs2)
    (fun _ => validHistory_pure _ _ _)

theorem memoryCost_verifyDistributiveFullCore_le (base n : ℕ) (s : Memory.State) :
    memoryCost (verifyDistributiveFullCore (base, n)) s ≤ 2250 * (n * n + 1) := by
  unfold verifyDistributiveFullCore; dsimp only
  rw [memoryCost_bind']
  have hcA := memoryCost_verifyAbelianCore_le base n s
  let s1 := (Memory.spec 0).clientState s (verifyAbelianCore (base, n))
  by_cases hA : (Memory.spec 0).clientResult s (verifyAbelianCore (base, n)) = 1 ∧ 1 ≤ n
  · rw [ite_eq_left hA, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    let k := s1.mem (metaBase base n + 0)
    let z := s1.mem (metaBase base n + 1)
    by_cases hc : k ≤ n ∧ z < n
    · rw [ite_eq_left hc, memoryCost_bind']
      have hcOrd := memoryCost_checkOrdersAndStridesProg_le base n k s1
      have hspecOrd := checkOrdersAndStridesProg_spec (base := base) (n := n) hc.1 s1
      let s2 := (Memory.spec 0).clientState s1 (checkOrdersAndStridesProg ((base, n), k))
      by_cases hOrd : ((Memory.spec 0).clientResult s1
          (checkOrdersAndStridesProg ((base, n), k))).1 = 1 ∧
          ((Memory.spec 0).clientResult s1
          (checkOrdersAndStridesProg ((base, n), k))).2 = n
      · rw [ite_eq_left hOrd]
        have hord2 := hspecOrd.2 hOrd
        have hcD := memoryCost_verifyDistributiveProg_le (z := z) hord2
        have hn_le : n ≤ n * n := Nat.le_mul_self n
        dsimp only [s2, s1, k, z] at hc hcD hcOrd ⊢
        omega
      · rw [ite_eq_right hOrd, memoryCost_pure]
        have hn_le : n ≤ n * n := Nat.le_mul_self n
        dsimp only [s1, k] at hc hcOrd ⊢
        omega
    · rw [ite_eq_right hc, memoryCost_pure]; omega
  · rw [ite_eq_right hA, memoryCost_pure]; omega

theorem verifyDistributiveFullCore_spec {n base : ℕ} {A M : Fin n → Fin n → Fin n}
    (hbase : 2 + 2 * (n * n) ≤ base) {s : Memory.State} (hR : RingTablesLoaded A M s) :
    let res := (Memory.spec 0).clientResult s (verifyDistributiveFullCore (base, n))
    res ≤ 1 ∧ (res = 1 ↔ IsAbelianGroupTable A ∧ IsBiadditive A M) := by
  unfold verifyDistributiveFullCore; dsimp only
  rw [clientResult_bind]
  have hAb := verifyAbelianCore_spec (A := A) (base := base) (by omega) hR.1
  dsimp only at hAb
  let s1 := (Memory.spec 0).clientState s (verifyAbelianCore (base, n))
  by_cases hokA : (Memory.spec 0).clientResult s (verifyAbelianCore (base, n)) = 1
  · have hAbT : IsAbelianGroupTable A := hAb.2.1.mp hokA
    have hCert1 : AbelianCertLoaded base A s1 := hAb.2.2 hokA
    rw [ite_eq_left ⟨hokA, hCert1.1⟩, clientResult_bind_read, clientResult_bind_read]
    have hR1 : RingTablesLoaded A M s1 :=
      ringTablesLoaded_of_preserves hR fun a ha =>
        preservesAt_verifyAbelianCore (by omega) s
    let k := s1.mem (metaBase base n + 0)
    let z := s1.mem (metaBase base n + 1)
    have hc : k ≤ n ∧ z < n :=
      ⟨le_trans hCert1.2.1 (Nat.log_le_self 2 n), hCert1.2.2.1⟩
    rw [ite_eq_left hc, clientResult_bind]
    have hspecOrd := checkOrdersAndStridesProg_spec (base := base) (n := n) hc.1 s1
    have hOrd : ((Memory.spec 0).clientResult s1
        (checkOrdersAndStridesProg ((base, n), k))).1 = 1 ∧
        ((Memory.spec 0).clientResult s1
        (checkOrdersAndStridesProg ((base, n), k))).2 = n := by
      rw [hspecOrd.1]
      exact ⟨hCert1.2.2.2.1.1, hCert1.2.2.2.2.2.2.1, hCert1.2.2.2.1.2.1⟩
    rw [ite_eq_left hOrd]
    let s2 := (Memory.spec 0).clientState s1 (checkOrdersAndStridesProg ((base, n), k))
    have hpres2 : ∀ a, a < strideBase base n ∨ aDigBase base n ≤ a → s2.mem a = s1.mem a :=
      fun a ha => preservesAt_checkOrdersAndStridesProg ha hc.1 s1
    have hR2 : RingTablesLoaded A M s2 :=
      ringTablesLoaded_of_preserves hR1 fun a ha =>
        hpres2 a (Or.inl (by grind))
    have hCert2 : AbelianCertLoaded base A s2 :=
      abelianCertLoaded_of_preserves hCert1 (fun a ha => by
        rcases ha with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hpres2 a (Or.inl h)
        · exact hpres2 a (Or.inr (by grind))
        · exact hpres2 a (Or.inr (by grind)))
        (hspecOrd.2 hOrd)
    have hk2 : s2.mem (metaBase base n + 0) = k :=
      hpres2 _ (Or.inr (by grind))
    have hz2 : s2.mem (metaBase base n + 1) = z :=
      hpres2 _ (Or.inr (by grind))
    have hD := verifyDistributiveProg_spec hbase hR2 hCert2
    dsimp only at hD
    rw [hk2, hz2] at hD
    exact ⟨hD.1, hD.2.trans ⟨fun hbi => ⟨hAbT, hbi⟩, fun h => h.2⟩⟩
  · have hnot : ¬((Memory.spec 0).clientResult s (verifyAbelianCore (base, n)) = 1 ∧ 1 ≤ n) :=
      fun h => hokA h.1
    rw [ite_eq_right hnot, clientResult_pure]
    refine ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one, fun h => ?_⟩⟩
    exact absurd (hAb.2.1.mpr h.1) hokA

/-! ### 3. Complete Algorithm 3 (`verifyRingCore` & `verifyRingProg`) -/

/-- Complete Word-RAM implementation of Algorithm 3 (`alg:main`, `main.tex:627-641`):
1. runs Algorithm 1 (`verifyAbelianCore`) to certify `([n], A)` and materialize `k, z, d, g, τ, σ`;
2. confirms `OrdersAndStridesLoaded` on `k` (certifying `k ≤ Nat.log 2 n` unconditionally);
3. runs Algorithm 2 (`verifyDistributiveProg`) to verify both distributive laws in `O(n²)` ops;
4. runs `checkGenAssocProg` to verify `M(M(g_i, g_j), g_l) = M(g_i, M(g_j, g_l))` in `O(k³)` ops. -/
@[expose] def verifyRingCore : (ℕ × ℕ) → Memory.Prog ℕ
  | (base, n) => do
    let okA ← verifyAbelianCore (base, n)
    if okA = 1 ∧ 1 ≤ n then do
      let k ← Memory.read (metaBase base n + 0)
      let z ← Memory.read (metaBase base n + 1)
      if k ≤ n ∧ z < n then do
        let resOrd ← checkOrdersAndStridesProg ((base, n), k)
        if resOrd.1 = 1 ∧ resOrd.2 = n then do
          let okD ← verifyDistributiveProg ((base, n), (k, z))
          if okD = 1 then
            checkGenAssocProg ((base, n), k)
          else pure 0
        else pure 0
      else pure 0
    else pure 0

/-- Standalone Word-RAM entry point for Algorithm 3 (`alg:main`), reading `n` from cell `1`
and allocating `ringScratch n` dirty scratch words starting at `frontier = 2 + 2 * n²`. -/
@[expose] def verifyRingProg : Unit → Memory.Prog ℕ
  | () => do
    let n ← Memory.read 1
    let base ← Memory.allocDirty (ringScratch n)
    verifyRingCore (base, n)

theorem verifyRingCore_realizes :
    Realizes .exact verifyRingCore
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        2 + 2 * (d.2 * d.2) ≤ d.1 ∧ Fits w (d.1 + ringScratch d.2))
      (fun _ _ => 0) := by
  unfold verifyRingCore
  realize [verifyAbelianCore_realizes, checkOrdersAndStridesProg_realizes,
    verifyDistributiveProg_realizes, checkGenAssocProg_realizes]
  all_goals
    rcases d with ⟨base, n⟩
    dsimp only at *
    first
    | omega
    | exact h.2.of_le (by grind)

theorem verifyRingProg_realizes :
    Realizes .exact verifyRingProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        2 + 2 * (s.mem 1 * s.mem 1) ≤ s.frontier ∧
        Fits w (s.frontier + ringScratch (s.mem 1)))
      (fun _ _ => 0) := by
  unfold verifyRingProg
  realize [verifyRingCore_realizes]
  all_goals
    first
    | exact h.1
    | exact h.2
    | exact h.2.of_le (by grind)

theorem preservesAt_verifyRingCore {a base n : ℕ} (ha : a < base) :
    PreservesAt a (verifyRingCore (base, n)) := by
  unfold verifyRingCore; dsimp only
  refine preservesAt_bind (preservesAt_verifyAbelianCore ha) fun okA => ?_
  by_cases hA : okA = 1 ∧ 1 ≤ n
  · rw [ite_eq_left hA]
    refine preservesAt_bind (fun _ => rfl) fun k => preservesAt_bind (fun _ => rfl) fun z => ?_
    by_cases hc : k ≤ n ∧ z < n
    · rw [ite_eq_left hc]
      refine preservesAt_bind
        (preservesAt_checkOrdersAndStridesProg
          (Or.inl (by grind)) hc.1) fun resOrd => ?_
      by_cases hOrd : resOrd.1 = 1 ∧ resOrd.2 = n
      · rw [ite_eq_left hOrd]
        refine preservesAt_bind
          (preservesAt_verifyDistributiveProg
            (Or.inl (by grind))) fun okD => ?_
        by_cases hD : okD = 1
        · rw [ite_eq_left hD]; intro t; rw [clientState_checkGenAssocProg]
        · rw [ite_eq_right hD]; exact fun _ => rfl
      · rw [ite_eq_right hOrd]; exact fun _ => rfl
    · rw [ite_eq_right hc]; exact fun _ => rfl
  · rw [ite_eq_right hA]; exact fun _ => rfl

theorem validHistory_verifyRingCore {w base n : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (verifyRingCore (base, n))) := by
  have hsAb : AbelianMemReady w base n s :=
    ⟨hs.1, by have := hs.2.1; omega,
      by have := hs.2.2; grind⟩
  unfold verifyRingCore
  refine validHistory_bind_ringReady hs (validHistory_verifyAbelianCore hsAb) fun _ s1 hs1 => ?_
  refine validHistory_ite (fun hA => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have := hs1.2.2; grind) ?_
  refine validHistory_read_bind
    (by have := hs1.2.2; grind) ?_
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  have hs1Ab : AbelianMemReady w base n s1 :=
    ⟨hs1.1, by have := hs1.2.1; omega,
      by have := hs1.2.2; grind⟩
  refine validHistory_bind_ringReady hs1 (validHistory_checkOrdersAndStridesProg hs1Ab hc.1)
    fun _ s2 hs2 => ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_ringReady hs2 (validHistory_verifyDistributiveProg hs2)
    fun _ s3 hs3 => ?_
  exact validHistory_ite (fun _ => validHistory_checkGenAssocProg hs3)
    (fun _ => validHistory_pure _ _ _)

/-- Unconditional `O(n²)` memory-operation bound for `verifyRingCore` on EVERY memory state. -/
theorem memoryCost_verifyRingCore_le (base n : ℕ) (s : Memory.State) :
    memoryCost (verifyRingCore (base, n)) s ≤ 2400 * (n * n + 1) := by
  unfold verifyRingCore; dsimp only
  rw [memoryCost_bind']
  have hcA := memoryCost_verifyAbelianCore_le base n s
  let s1 := (Memory.spec 0).clientState s (verifyAbelianCore (base, n))
  by_cases hA : (Memory.spec 0).clientResult s (verifyAbelianCore (base, n)) = 1 ∧ 1 ≤ n
  · rw [ite_eq_left hA, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    let k := s1.mem (metaBase base n + 0)
    let z := s1.mem (metaBase base n + 1)
    by_cases hc : k ≤ n ∧ z < n
    · rw [ite_eq_left hc, memoryCost_bind']
      have hcOrd := memoryCost_checkOrdersAndStridesProg_le base n k s1
      have hspecOrd := checkOrdersAndStridesProg_spec (base := base) (n := n) hc.1 s1
      let s2 := (Memory.spec 0).clientState s1 (checkOrdersAndStridesProg ((base, n), k))
      by_cases hOrd : ((Memory.spec 0).clientResult s1
          (checkOrdersAndStridesProg ((base, n), k))).1 = 1 ∧
          ((Memory.spec 0).clientResult s1
          (checkOrdersAndStridesProg ((base, n), k))).2 = n
      · rw [ite_eq_left hOrd, memoryCost_bind']
        have hord2 := hspecOrd.2 hOrd
        have hk_log : k ≤ Nat.log 2 n := length_le_log_of_two_le hord2.1 hord2.2.1
        have hcD := memoryCost_verifyDistributiveProg_le (z := z) hord2
        let s3 := (Memory.spec 0).clientState s2 (verifyDistributiveProg ((base, n), (k, z)))
        have hcAssoc := memoryCost_checkGenAssocProg_le (base := base) hk_log s3
        have hn_le : n ≤ n * n := Nat.le_mul_self n
        split_ifs
        · dsimp only [s3, s2, s1, k, z] at hc hcAssoc hcD hcOrd ⊢
          omega
        · rw [memoryCost_pure]
          dsimp only [s2, s1, k, z] at hc hcD hcOrd ⊢
          omega
      · rw [ite_eq_right hOrd, memoryCost_pure]
        have hn_le : n ≤ n * n := Nat.le_mul_self n
        dsimp only [s1, k] at hc hcOrd ⊢
        omega
    · rw [ite_eq_right hc, memoryCost_pure]; omega
  · rw [ite_eq_right hA, memoryCost_pure]; omega

theorem memoryCost_verifyRingProg_le {n : ℕ} (s : Memory.State) (hn : s.mem 1 = n) :
    memoryCost (verifyRingProg ()) s ≤ 2400 * (n * n + 1) + 2 := by
  unfold verifyRingProg
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hn,
    memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
  have hc := memoryCost_verifyRingCore_le s.frontier n ⟨s.mem, s.frontier + ringScratch n⟩
  omega

/-- Full soundness, completeness, and certificate-preservation specification of `verifyRingCore`:
returns a `0`/`1` bit equal to `1` iff `IsRingTable A M`, and on acceptance preserves both
`RingTablesLoaded A M` and `AbelianCertLoaded base A` in memory. -/
theorem verifyRingCore_spec {n base : ℕ} {A M : Fin n → Fin n → Fin n}
    (hbase : 2 + 2 * (n * n) ≤ base) {s : Memory.State} (hR : RingTablesLoaded A M s) :
    let prog := verifyRingCore (base, n)
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    res ≤ 1 ∧ (res = 1 ↔ IsRingTable A M) ∧
    (res = 1 → RingTablesLoaded A M s' ∧ AbelianCertLoaded base A s') := by
  unfold verifyRingCore; dsimp only
  rw [clientResult_bind, clientState_bind]
  have hAb := verifyAbelianCore_spec (A := A) (base := base) (by omega) hR.1
  dsimp only at hAb
  let s1 := (Memory.spec 0).clientState s (verifyAbelianCore (base, n))
  by_cases hokA : (Memory.spec 0).clientResult s (verifyAbelianCore (base, n)) = 1
  · have hAbT : IsAbelianGroupTable A := hAb.2.1.mp hokA
    have hCert1 : AbelianCertLoaded base A s1 := hAb.2.2 hokA
    rw [ite_eq_left ⟨hokA, hCert1.1⟩, clientResult_bind_read, clientState_bind_read,
      clientResult_bind_read, clientState_bind_read]
    have hR1 : RingTablesLoaded A M s1 :=
      ringTablesLoaded_of_preserves hR fun a ha =>
        preservesAt_verifyAbelianCore (by omega) s
    let k := s1.mem (metaBase base n + 0)
    let z := s1.mem (metaBase base n + 1)
    have hc : k ≤ n ∧ z < n :=
      ⟨le_trans hCert1.2.1 (Nat.log_le_self 2 n), hCert1.2.2.1⟩
    rw [ite_eq_left hc, clientResult_bind, clientState_bind]
    have hspecOrd := checkOrdersAndStridesProg_spec (base := base) (n := n) hc.1 s1
    have hOrd : ((Memory.spec 0).clientResult s1
        (checkOrdersAndStridesProg ((base, n), k))).1 = 1 ∧
        ((Memory.spec 0).clientResult s1
        (checkOrdersAndStridesProg ((base, n), k))).2 = n := by
      rw [hspecOrd.1]
      exact ⟨hCert1.2.2.2.1.1, hCert1.2.2.2.2.2.2.1, hCert1.2.2.2.1.2.1⟩
    rw [ite_eq_left hOrd, clientResult_bind, clientState_bind]
    let s2 := (Memory.spec 0).clientState s1 (checkOrdersAndStridesProg ((base, n), k))
    have hpres2 : ∀ a, a < strideBase base n ∨ aDigBase base n ≤ a → s2.mem a = s1.mem a :=
      fun a ha => preservesAt_checkOrdersAndStridesProg ha hc.1 s1
    have hR2 : RingTablesLoaded A M s2 :=
      ringTablesLoaded_of_preserves hR1 fun a ha =>
        hpres2 a (Or.inl (by grind))
    have hCert2 : AbelianCertLoaded base A s2 :=
      abelianCertLoaded_of_preserves hCert1 (fun a ha => by
        rcases ha with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hpres2 a (Or.inl h)
        · exact hpres2 a (Or.inr (by grind))
        · exact hpres2 a (Or.inr (by grind)))
        (hspecOrd.2 hOrd)
    have hk2 : s2.mem (metaBase base n + 0) = k :=
      hpres2 _ (Or.inr (by grind))
    have hz2 : s2.mem (metaBase base n + 1) = z :=
      hpres2 _ (Or.inr (by grind))
    have hD := verifyDistributiveProg_spec hbase hR2 hCert2
    dsimp only at hD
    rw [hk2, hz2] at hD
    let s3 := (Memory.spec 0).clientState s2 (verifyDistributiveProg ((base, n), (k, z)))
    by_cases hokD : (Memory.spec 0).clientResult s2 (verifyDistributiveProg ((base, n), (k, z))) = 1
    · rw [ite_eq_left hokD]
      have hbi : IsBiadditive A M := hD.2.mp hokD
      have hpres3 : ∀ a, a < aDigBase base n ∨ (zDigBase base n ≤ a ∧ a < rowRBase base n) ∨
          (metaBase base n ≤ a ∧ a < cArrBase base n) → s3.mem a = s2.mem a :=
        fun a ha => preservesAt_verifyDistributiveProg ha s2
      have hR3 : RingTablesLoaded A M s3 :=
        ringTablesLoaded_of_preserves hR2 fun a ha =>
          hpres3 a (Or.inl (by grind))
      have hCert3 : AbelianCertLoaded base A s3 :=
        abelianCertLoaded_of_preserves hCert2 (fun a ha => by
          rcases ha with ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hpres3 a (Or.inl (by grind))
          · exact hpres3 a (Or.inr (Or.inl ⟨by grind, h2⟩))
          · exact hpres3 a (Or.inr (Or.inr ⟨h1,
              by grind⟩)))
          (ordersAndStridesLoaded_of_preserves hCert2.2.2.2.1 fun a _ ha2 =>
            hpres3 a (Or.inl ha2))
      have hk3 : s3.mem (metaBase base n + 0) = k :=
        (hpres3 _ (Or.inr (Or.inr (by
          grind)))).trans hk2
      have hCert3_copy : AbelianCertLoaded base A s3 := hCert3
      set d3 : Fin k → ℕ := fun i => s3.mem (outDBase base n + i.1)
      obtain ⟨_, _, _, _, _, _, _, instNe, σ, _, _, _, hgen3, hhom3⟩ := hCert3.unpack hk3 rfl
      let g : Fin k → Fin n := fun i => σ.symm (unitVec d3 i)
      have hAssoc := checkGenAssocProg_spec ⟨hCert1.1, hc.1⟩ g hR3 (fun i => (hgen3 i).symm)
      dsimp only at hAssoc
      let M_T : TupleGroup d3 → TupleGroup d3 → TupleGroup d3 :=
        fun a b => σ (M (σ.symm a) (σ.symm b))
      have hbiT : IsBiadditive (· + ·) M_T := by
        rw [isBiadditive_iff]
        refine ⟨fun a b c => ?_, fun a b c => ?_⟩
        · dsimp only [M_T]
          have hbc : A (σ.symm b) (σ.symm c) = σ.symm (b + c) := by
            apply σ.injective
            rw [hhom3, σ.apply_symm_apply, σ.apply_symm_apply, σ.apply_symm_apply]
          rw [← hbc, hbi.left_distrib, hhom3]
        · dsimp only [M_T]
          have hbc : A (σ.symm b) (σ.symm c) = σ.symm (b + c) := by
            apply σ.injective
            rw [hhom3, σ.apply_symm_apply, σ.apply_symm_apply, σ.apply_symm_apply]
          rw [← hbc, hbi.right_distrib, hhom3]
      have hassoc_iff : (∀ x y z : Fin n, M (M x y) z = M x (M y z)) ↔
          ∀ i j l : Fin k, M (M (g i) (g j)) (g l) = M (g i) (M (g j) (g l)) := by
        have hT := assoc_iff_generators (AddEquiv.refl (TupleGroup d3)) M_T hbiT
        dsimp only [AddEquiv.refl_symm, AddEquiv.refl_apply] at hT
        constructor
        · intro h i j l; exact h (g i) (g j) (g l)
        · intro hgen_a x y z
          have hTgen : ∀ i j l : Fin k,
              M_T (M_T (unitVec d3 i) (unitVec d3 j)) (unitVec d3 l) =
                M_T (unitVec d3 i) (M_T (unitVec d3 j) (unitVec d3 l)) := fun i j l => by
            dsimp only [M_T]
            rw [σ.symm_apply_apply, σ.symm_apply_apply]
            exact congrArg σ (hgen_a i j l)
          have hTall := hT.mpr hTgen (σ x) (σ y) (σ z)
          dsimp only [M_T] at hTall
          rw [σ.symm_apply_apply, σ.symm_apply_apply, σ.symm_apply_apply,
            σ.symm_apply_apply, σ.symm_apply_apply] at hTall
          exact σ.injective hTall
      refine ⟨hAssoc.1, ?_, fun _ => ?_⟩
      · rw [hAssoc.2, isRingTable_iff_parts, ← hassoc_iff]
        exact ⟨fun h => ⟨hAbT, h, hbi⟩, fun h => h.2.1⟩
      · rw [clientState_checkGenAssocProg]
        exact ⟨hR3, hCert3_copy⟩
    · rw [ite_eq_right hokD, clientResult_pure, clientState_pure]
      refine ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one, fun hRing => ?_⟩,
        fun h => absurd h Nat.zero_ne_one⟩
      exact absurd (hD.2.mpr ((isRingTable_iff_parts A M).mp hRing).2.2) hokD
  · have hnot : ¬((Memory.spec 0).clientResult s (verifyAbelianCore (base, n)) = 1 ∧ 1 ≤ n) :=
      fun h => hokA h.1
    rw [ite_eq_right hnot, clientResult_pure, clientState_pure]
    refine ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one, fun hRing => ?_⟩,
      fun h => absurd h Nat.zero_ne_one⟩
    exact absurd (hAb.2.1.mpr ((isRingTable_iff_parts A M).mp hRing).1) hokA

/-! ### 4. Workspace Fit Inequality & Theorems 5.1, 5.2, 1.1, `UniformLinearTime` -/

/-- Workspace fit inequality: `ringWorkspace n < (1 + 2 * (n * n) + 1) ^ 6` for every `n : ℕ`. -/
theorem ringWorkspace_lt_pow (n : ℕ) :
    ringWorkspace n < (1 + 2 * (n * n) + 1) ^ 6 := by
  have hws : ringWorkspace n = 2 + 2 * (n * n) + (2 * (n * n) + 20 * n + 20) := by grind
  rw [hws]
  by_cases hn0 : n = 0
  · subst hn0; decide
  · by_cases hn1 : n = 1
    · subst hn1; decide
    · have hn2 : 2 ≤ n := by omega
      have hpow3 : (2 * (n * n) + 2) ^ 3 =
          (2 * (n * n) + 2) * (2 * (n * n) + 2) * (2 * (n * n) + 2) := by ring
      have hsq2 : 10 ≤ 2 * (n * n) + 2 := by nlinarith
      have hsq2_2 : 100 ≤ (2 * (n * n) + 2) * (2 * (n * n) + 2) := by nlinarith
      have hlin : 4 * (n * n) + 20 * n + 22 ≤ 12 * (2 * (n * n) + 2) := by nlinarith
      have h2 : 4 * (n * n) + 20 * n + 22 < (2 * (n * n) + 2) ^ 3 := by
        rw [hpow3]; nlinarith
      have h3 : (2 * (n * n) + 2) ^ 3 ≤ (2 * (n * n) + 2) ^ 6 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : 1 + 2 * (n * n) + 1 = 2 * (n * n) + 2 := by omega
      rw [h4]; omega

/-- **Theorem 5.1 (`thm:bilinear`, `main.tex:550-555`)**:
There exists a fixed, width-blind (`¬prog.ReadsWidth`), rand-free (`prog.IsRandFree`),
deterministic standard-basis Word-RAM program `prog : Program .standard r` and constant `C` such
that for every `n`, every finite abelian-group addition table `A : Fin n → Fin n → Fin n`
(`IsAbelianGroupTable A`), every multiplication table `M : Fin n → Fin n → Fin n`, and every word
size `w` with `Fits w (ringWorkspace n)`, `prog` (certifying `A` via Algorithm 1 and executing
Algorithm 2) halts in at most `C * (n * n + 1)` instructions with output `v ≤ 1` satisfying
`v = 1 ↔ IsBiadditive A M`. -/
theorem thm_bilinear :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {n : ℕ} (A M : Fin n → Fin n → Fin n) (w : ℕ),
        IsAbelianGroupTable A →
        Fits w (ringWorkspace n) →
        ∃ v y steps,
          Runs w prog (State.init (encodeRingInput A M)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          steps + 1 ≤ C * (n * n + 1) ∧
          v ≤ 1 ∧ (v = 1 ↔ IsBiadditive A M) := by
  obtain ⟨r, C₀, pc, prog₀, hnw₀, _fr, _out, hrun⟩ :=
    verifyDistributiveFullProg_realizes.exists_standard_basis_init_program_state_from_words
      (i := ⟨0, by decide⟩)
  refine ⟨r, C₀ * 2255 + 10, pc, stripRand prog₀,
    not_readsWidth_stripRand hnw₀, isRandFree_stripRand prog₀, ?_⟩
  intro n A M w hAb hw
  set words := encodeRingInput A M
  have hlen : words.length = 1 + 2 * (n * n) := length_encodeRingInput A M
  have hfr_init : (Memory.State.init words).frontier = 2 + 2 * (n * n) := by
    change words.length + 1 = 2 + 2 * (n * n); omega
  have hfit_len : Fits w (words.length + 1) :=
    hw.of_le (by grind)
  have hin : InputFits w words := inputFits_encodeRingInput A M hw
  have hL0 : RingTablesLoaded A M (Memory.State.init words) := ringTablesLoaded_init A M
  have hsafe :
      2 + 2 * ((Memory.State.init words).mem 1 * (Memory.State.init words).mem 1) ≤
        (Memory.State.init words).frontier ∧
      Fits w ((Memory.State.init words).frontier +
        ringScratch ((Memory.State.init words).mem 1)) := by
    rw [hL0.1.1, hfr_init]; exact ⟨le_rfl, hw⟩
  have hvh : (Memory.spec w).ValidHistory (Memory.State.init words)
      ((Memory.spec w).clientHistory (Memory.State.init words)
        (verifyDistributiveFullProg ())) := by
    unfold verifyDistributiveFullProg
    refine validHistory_read_bind (by rw [hfr_init]; omega) ?_
    rw [hL0.1.1]
    refine validHistory_allocDirty_bind (by rw [hfr_init]; exact hw) ?_
    rw [hfr_init]
    have hready : RingMemReady w (2 + 2 * (n * n)) n
        ⟨(Memory.State.init words).mem, 2 + 2 * (n * n) + ringScratch n⟩ :=
      ⟨⟨hw, (Memory.wellFormed_init hin hfit_len).mem_fits⟩, le_rfl, le_rfl⟩
    exact validHistory_verifyDistributiveFullCore hready
  obtain ⟨y, steps, hruns, hhalt, _, _, hsteps_le⟩ :=
    hrun w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hfit_len hin hsafe hvh
  let sAlloc : Memory.State :=
    ⟨(Memory.State.init words).mem, 2 + 2 * (n * n) + ringScratch n⟩
  have heval :
      (Memory.spec 0).clientResult (Memory.State.init words) (verifyDistributiveFullProg ()) =
        (Memory.spec 0).clientResult sAlloc (verifyDistributiveFullCore (2 + 2 * (n * n), n)) := by
    unfold verifyDistributiveFullProg
    rw [clientResult_bind_read, hL0.1.1,
      clientResult_bind, clientResult_allocDirty, clientState_allocDirty, hfr_init]
  have hspec := verifyDistributiveFullCore_spec (A := A) (M := M) (base := 2 + 2 * (n * n))
    le_rfl (s := sAlloc) hL0
  have hres_eq :
      (Memory.spec w).clientResult (Memory.State.init words) (verifyDistributiveFullProg ()) =
        (Memory.spec 0).clientResult sAlloc (verifyDistributiveFullCore (2 + 2 * (n * n), n)) :=
    (memory_clientResult_width_indep w _ _).trans heval
  have hcost_prog : memoryCost (verifyDistributiveFullProg ()) (Memory.State.init words) ≤
      2250 * (n * n + 1) + 2 := by
    unfold verifyDistributiveFullProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hL0.1.1,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    have hc := memoryCost_verifyDistributiveFullCore_le (Memory.State.init words).frontier n
      ⟨(Memory.State.init words).mem, (Memory.State.init words).frontier + ringScratch n⟩
    omega
  have hstep_bound : steps + 1 ≤ (C₀ * 2255 + 10) * (n * n + 1) := by
    have h1 : memoryCost (verifyDistributiveFullProg ()) (Memory.State.init words) + 0 + 1 ≤
        2255 * (n * n + 1) := by omega
    have h2 : C₀ * (memoryCost (verifyDistributiveFullProg ()) (Memory.State.init words) + 0 + 1) ≤
        C₀ * (2255 * (n * n + 1)) := Nat.mul_le_mul_left C₀ h1
    nlinarith
  refine ⟨(Memory.spec 0).clientResult sAlloc (verifyDistributiveFullCore (2 + 2 * (n * n), n)),
    y, steps, runs_stripRand hruns, ?_, hstep_bound, hspec.1,
    hspec.2.trans ⟨fun h => h.2, fun hbi => ⟨hAb, hbi⟩⟩⟩
  have hhalt' := step_stripRand_of_halt hhalt
  rw [hres_eq] at hhalt'
  exact hhalt'

/-- **Theorem 5.2 (`thm:main`, `main.tex:674-677`)**:
There exists a fixed, width-blind (`¬prog.ReadsWidth`), rand-free (`prog.IsRandFree`),
deterministic standard-basis Word-RAM program `prog : Program .standard r` and constant `C` such
that for every `n`, every pair of `n × n` tables `A, M : Fin n → Fin n → Fin n`, and every word
size `w` with `Fits w (ringWorkspace n)`, `prog` (Algorithm 3, `alg:main`) halts within
`C * (n * n + 1)` instructions with output `v ≤ 1` satisfying `v = 1 ↔ IsRingTable A M` (and on
acceptance preserves `RingTablesLoaded A M` and `AbelianCertLoaded (2 + 2 * n²) A`). -/
theorem thm_main :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r,
      ∀ {n : ℕ} (A M : Fin n → Fin n → Fin n) (w : ℕ),
        Fits w (ringWorkspace n) →
        ∃ v y steps,
          Runs w prog (State.init (encodeRingInput A M)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          steps + 1 ≤ C * (n * n + 1) ∧
          v ≤ 1 ∧ (v = 1 ↔ IsRingTable A M) ∧
          (v = 1 →
            RingTablesLoaded A M (memoryState frontier y) ∧
            AbelianCertLoaded (2 + 2 * (n * n)) A (memoryState frontier y)) := by
  obtain ⟨r, C₀, pc, prog₀, hnw₀, frontier, _out, hrun⟩ :=
    verifyRingProg_realizes.exists_standard_basis_init_program_state_from_words
      (i := ⟨0, by decide⟩)
  refine ⟨r, C₀ * 2405 + 10, pc, stripRand prog₀,
    not_readsWidth_stripRand hnw₀, isRandFree_stripRand prog₀, frontier, ?_⟩
  intro n A M w hw
  set words := encodeRingInput A M
  have hlen : words.length = 1 + 2 * (n * n) := length_encodeRingInput A M
  have hfr_init : (Memory.State.init words).frontier = 2 + 2 * (n * n) := by
    change words.length + 1 = 2 + 2 * (n * n); omega
  have hfit_len : Fits w (words.length + 1) :=
    hw.of_le (by grind)
  have hin : InputFits w words := inputFits_encodeRingInput A M hw
  have hL0 : RingTablesLoaded A M (Memory.State.init words) := ringTablesLoaded_init A M
  have hsafe :
      2 + 2 * ((Memory.State.init words).mem 1 * (Memory.State.init words).mem 1) ≤
        (Memory.State.init words).frontier ∧
      Fits w ((Memory.State.init words).frontier +
        ringScratch ((Memory.State.init words).mem 1)) := by
    rw [hL0.1.1, hfr_init]; exact ⟨le_rfl, hw⟩
  have hvh : (Memory.spec w).ValidHistory (Memory.State.init words)
      ((Memory.spec w).clientHistory (Memory.State.init words) (verifyRingProg ())) := by
    unfold verifyRingProg
    refine validHistory_read_bind (by rw [hfr_init]; omega) ?_
    rw [hL0.1.1]
    refine validHistory_allocDirty_bind (by rw [hfr_init]; exact hw) ?_
    rw [hfr_init]
    have hready : RingMemReady w (2 + 2 * (n * n)) n
        ⟨(Memory.State.init words).mem, 2 + 2 * (n * n) + ringScratch n⟩ :=
      ⟨⟨hw, (Memory.wellFormed_init hin hfit_len).mem_fits⟩, le_rfl, le_rfl⟩
    exact validHistory_verifyRingCore hready
  obtain ⟨y, steps, hruns, hhalt, hmem_eq, _, hsteps_le⟩ :=
    hrun w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hfit_len hin hsafe hvh
  let sAlloc : Memory.State :=
    ⟨(Memory.State.init words).mem, 2 + 2 * (n * n) + ringScratch n⟩
  have heval :
      (Memory.spec 0).clientResult (Memory.State.init words) (verifyRingProg ()) =
        (Memory.spec 0).clientResult sAlloc (verifyRingCore (2 + 2 * (n * n), n)) ∧
      (Memory.spec 0).clientState (Memory.State.init words) (verifyRingProg ()) =
        (Memory.spec 0).clientState sAlloc (verifyRingCore (2 + 2 * (n * n), n)) := by
    unfold verifyRingProg
    rw [clientResult_bind_read, clientState_bind_read, hL0.1.1,
      clientResult_bind, clientState_bind,
      clientResult_allocDirty, clientState_allocDirty, hfr_init]
    exact ⟨rfl, rfl⟩
  have hspec := verifyRingCore_spec (A := A) (M := M) (base := 2 + 2 * (n * n))
    le_rfl (s := sAlloc) hL0
  have hres_eq : (Memory.spec w).clientResult (Memory.State.init words) (verifyRingProg ()) =
      (Memory.spec 0).clientResult sAlloc (verifyRingCore (2 + 2 * (n * n), n)) :=
    (memory_clientResult_width_indep w _ _).trans heval.1
  have hst_eq : (Memory.spec w).clientState (Memory.State.init words) (verifyRingProg ()) =
      (Memory.spec 0).clientState sAlloc (verifyRingCore (2 + 2 * (n * n), n)) :=
    (memory_clientState_width_indep w _ _).trans heval.2
  have hcost_prog : memoryCost (verifyRingProg ()) (Memory.State.init words) ≤
      2400 * (n * n + 1) + 2 := memoryCost_verifyRingProg_le _ hL0.1.1
  have hstep_bound : steps + 1 ≤ (C₀ * 2405 + 10) * (n * n + 1) := by
    have h1 : memoryCost (verifyRingProg ()) (Memory.State.init words) + 0 + 1 ≤
        2405 * (n * n + 1) := by omega
    have h2 : C₀ * (memoryCost (verifyRingProg ()) (Memory.State.init words) + 0 + 1) ≤
        C₀ * (2405 * (n * n + 1)) := Nat.mul_le_mul_left C₀ h1
    nlinarith
  refine ⟨(Memory.spec 0).clientResult sAlloc (verifyRingCore (2 + 2 * (n * n), n)),
    y, steps, runs_stripRand hruns, ?_, hstep_bound, hspec.1, hspec.2.1, ?_⟩
  · have hhalt' := step_stripRand_of_halt hhalt
    rw [hres_eq] at hhalt'
    exact hhalt'
  · intro hv1
    rw [hmem_eq, hst_eq]
    exact hspec.2.2 hv1

/-- `Cslib.WordRAM.UniformLinearTime` certificate for finite ring verification
(Theorems 1.1 & 5.2, `thm:intro-main` & `thm:main`). -/
theorem uniformLinearTime_ring :
    UniformLinearTime .standard RingTableInstance.Yes
      (fun _ => RingTableInstance.encode) (fun x => x.encode.length) := by
  obtain ⟨r, C, pc, prog, _, _, _, hthm⟩ := thm_main
  refine ⟨C, 6, by decide, r, prog, ?_,
    inputAdmissible_of_widthIndependent RingTableInstance.encode
      (fun x => logWidth 6 x.encode.length)⟩
  intro x w hw _
  have hfit : Fits w (ringWorkspace x.n) := by
    have h1 : Fits (logWidth 6 x.encode.length) (ringWorkspace x.n) :=
      fits_of_lt_pow (by
        change ringWorkspace x.n < ((encodeRingInput x.A x.M).length + 1) ^ 6
        rw [length_encodeRingInput]; exact ringWorkspace_lt_pow x.n)
    exact h1.mono hw
  obtain ⟨v, y, steps, hruns, hhalt, hsteps, hv1, hiff, _⟩ := hthm x.A x.M w hfit
  have hsz : x.n * x.n + 1 ≤ x.encode.length + 1 := by
    change x.n * x.n + 1 ≤ (encodeRingInput x.A x.M).length + 1
    rw [length_encodeRingInput]; omega
  exact ⟨v, steps + 1, ⟨⟨pc, y⟩, steps, hruns, hhalt, rfl⟩,
    hsteps.trans (Nat.mul_le_mul_left C hsz), hv1, hiff⟩

/-- **Theorem 1.1 (`thm:intro-main`, `main.tex:117-119`)**:
Given a finite set `S` of `n` elements (indexed by `Fin n`) together with binary operation tables
`A, M : Fin n → Fin n → Fin n`, there exists a deterministic, width-blind, rand-free
standard-basis Word-RAM algorithm deciding whether `(S, A, M)` forms a ring in `O(n²)` time. -/
theorem thm_intro_main :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {n : ℕ} (A M : Fin n → Fin n → Fin n) (w : ℕ),
        Fits w (ringWorkspace n) →
        ∃ v y steps,
          Runs w prog (State.init (encodeRingInput A M)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          steps + 1 ≤ C * (n * n + 1) ∧
          v ≤ 1 ∧ (v = 1 ↔ IsRingTable A M) := by
  obtain ⟨r, C, pc, prog, hnw, hrf, _, hthm⟩ := thm_main
  exact ⟨r, C, pc, prog, hnw, hrf, fun A M w hw =>
    let ⟨v, y, steps, hr, hh, hs, hv, hiff, _⟩ := hthm A M w hw
    ⟨v, y, steps, hr, hh, hs, hv, hiff⟩⟩

end Papers.arxiv_2608_07272
