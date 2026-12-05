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

public import Papers.arxiv_2608_07272.VerifyAbelianSpec
public import Papers.arxiv_2608_07272.CyclicDecomp
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Abelian Group Verification (Algorithm 1 & Theorem 4.1)

This module assembles Algorithm 1 (`alg:verifyabelian`, `main.tex:414-437`) of Youlong Ding,
*"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`), proves soundness,
completeness, and unconditional `O(n²)` complexity, and exports Theorem 4.1 (`thm:abelian`,
`main.tex:439-458`) together with the `Cslib.WordRAM.UniformLinearTime` decision certificate.

## Main definitions

* `Papers.arxiv_2608_07272.AbelianCertLoaded`: memory certificate produced by Algorithm 1 on
  acceptance (`k ≤ log n`, orders `d_i`, strides, isomorphism `σ : Fin n ≃ TupleGroup d`,
  tables `τ = σ⁻¹` and `σ`, generators `g_i = τ(e_i)`, and identity `0 = τ(0)`).
* `Papers.arxiv_2608_07272.verifyAbelianCore`, `Papers.arxiv_2608_07272.verifyAbelianProg`:
  complete Word-RAM implementation of Algorithm 1.

## Main results

* `Papers.arxiv_2608_07272.verifyAbelianCore_spec`: full soundness and completeness of Algorithm 1
  producing `AbelianCertLoaded`.
* `Papers.arxiv_2608_07272.thm_abelian`: Theorem 4.1 (`thm:abelian`, `main.tex:439-458`).
* `Papers.arxiv_2608_07272.uniformLinearTime_abelian`: `UniformLinearTime .standard` certificate
  for finite abelian-group table verification.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 1. Algorithm 1 (`verifyAbelianCore` & `verifyAbelianProg`) -/

/-- Core of Algorithm 1 (`alg:verifyabelian`, `main.tex:414-437`) operating inside allocated scratch
space starting at `base`. Returns `1` iff `A` is an abelian group table, and on acceptance
materializes `k = meta[0]`, `0 = meta[1]`, `d_i = outD[i]`, `stride[i]`, `g_i = outG[i] = τ(e_i)`,
`τ[0..n-1]`, and `σ[0..n-1]`. Runs unconditionally in `O(n²)` operations on every input. -/
@[expose] def verifyAbelianCore : (ℕ × ℕ) → Memory.Prog ℕ
  | (base, n) => do
    if n = 0 then pure 0
    else if n = 1 then do
      let a00 ← Memory.read (addAddr 1 0 0)
      if a00 = 0 then do
        Memory.write (tauBase base 1 + 0) 0
        Memory.write (sigmaBase base 1 + 0) 0
        Memory.write (metaBase base 1 + 0) 0
        Memory.write (metaBase base 1 + 1) 0
        pure 1
      else pure 0
    else do
      let resD ← cyclicDecompCore (base, n)
      if resD.1 = 1 ∧ resD.2.1 ≤ n then do
        let k := resD.2.1
        let resOrd ← checkOrdersAndStridesProg ((base, n), k)
        if resOrd.1 = 1 ∧ resOrd.2 = n then do
          let resZ ← findZeroProg n
          if resZ.1 = 1 ∧ resZ.2 < n then do
            let z := resZ.2
            Memory.write (metaBase base n + 0) k
            Memory.write (metaBase base n + 1) z
            let okTau ← buildOdometerTableProg
              (((base, n), (aDigBase base n, outGBase base n)), (tauBase base n, (k, z)))
            if okTau = 1 then do
              let okBij ← checkTauBijectionProg ((base, n), k)
              if okBij = 1 then
                checkAddTableProg ((base, n), k)
              else pure 0
            else pure 0
          else pure 0
        else pure 0
      else pure 0

/-- Standalone Word-RAM program for Algorithm 1 (`alg:verifyabelian`) reading `n` from address `1`
and allocating `abelianScratch n` words. -/
@[expose] def verifyAbelianProg : Unit → Memory.Prog ℕ
  | () => do
    let n ← Memory.read 1
    let base ← Memory.allocDirty (abelianScratch n)
    verifyAbelianCore (base, n)

theorem verifyAbelianCore_realizes :
    Realizes .exact verifyAbelianCore
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        2 + d.2 * d.2 ≤ d.1 ∧ Fits w (d.1 + abelianScratch d.2))
      (fun _ _ => 0) := by
  unfold verifyAbelianCore
  realize [cyclicDecompCore_realizes, checkOrdersAndStridesProg_realizes, findZeroProg_realizes,
    buildOdometerTableProg_realizes, checkTauBijectionProg_realizes, checkAddTableProg_realizes]
  all_goals
    rcases d with ⟨base, n⟩
    dsimp only at *
    first
    | omega
    | exact h.2
    | exact h.2.of_le (by grind)

theorem verifyAbelianProg_realizes :
    Realizes .exact verifyAbelianProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        2 + s.mem 1 * s.mem 1 ≤ s.frontier ∧
        Fits w (s.frontier + abelianScratch (s.mem 1)))
      (fun _ _ => 0) := by
  unfold verifyAbelianProg
  realize [verifyAbelianCore_realizes]
  all_goals
    first
    | exact h.1
    | exact h.2
    | exact h.2.of_le (by grind)

theorem preservesAt_verifyAbelianCore {a base n : ℕ} (ha : a < base) :
    PreservesAt a (verifyAbelianCore (base, n)) := by
  unfold verifyAbelianCore; dsimp only
  by_cases h0 : n = 0
  · rw [ite_eq_left h0]; exact fun _ => rfl
  · rw [ite_eq_right h0]
    by_cases h1 : n = 1
    · rw [ite_eq_left h1]
      refine preservesAt_bind (fun _ => rfl) fun _ => ?_
      split_ifs
      · intro t
        rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_bind_write, clientState_pure]
        dsimp only
        rw [Function.update_of_ne (by grind),
          Function.update_of_ne (by grind),
          Function.update_of_ne (by grind),
          Function.update_of_ne (by grind)]
      · exact fun _ => rfl
    · rw [ite_eq_right h1]
      refine preservesAt_bind (preservesAt_cyclicDecompCore (Or.inl ha)) fun resD => ?_
      by_cases hD : resD.1 = 1 ∧ resD.2.1 ≤ n
      · rw [ite_eq_left hD]
        refine preservesAt_bind
          (preservesAt_checkOrdersAndStridesProg
            (Or.inl (by grind)) hD.2) fun resOrd => ?_
        by_cases hOrd : resOrd.1 = 1 ∧ resOrd.2 = n
        · rw [ite_eq_left hOrd]
          refine preservesAt_bind (fun t => by rw [clientState_findZeroProg]) fun resZ => ?_
          by_cases hZ : resZ.1 = 1 ∧ resZ.2 < n
          · rw [ite_eq_left hZ]
            refine preservesAt_bind (fun t => by
                rw [clientState_write]
                exact Function.update_of_ne (by grind) _ _) fun _ =>
              preservesAt_bind (fun t => by
                rw [clientState_write]
                exact Function.update_of_ne (by grind) _ _) fun _ =>
              preservesAt_bind
                (preservesAt_buildOdometerTableProg
                  (Or.inl (by grind))
                  (Or.inl (by grind))) fun okTau => ?_
            by_cases hT : okTau = 1
            · rw [ite_eq_left hT]
              refine preservesAt_bind
                (preservesAt_checkTauBijectionProg
                  (Or.inl (by grind))
                  (Or.inl (by grind))) fun okBij => ?_
              by_cases hB : okBij = 1
              · rw [ite_eq_left hB]
                exact preservesAt_checkAddTableProg (Or.inl (by grind))
              · rw [ite_eq_right hB]; exact fun _ => rfl
            · rw [ite_eq_right hT]; exact fun _ => rfl
          · rw [ite_eq_right hZ]; exact fun _ => rfl
        · rw [ite_eq_right hOrd]; exact fun _ => rfl
      · rw [ite_eq_right hD]; exact fun _ => rfl

theorem validHistory_verifyAbelianCore {w base n : ℕ} {s : Memory.State}
    (hs : AbelianMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (verifyAbelianCore (base, n))) := by
  unfold verifyAbelianCore
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun h0 => ?_)
  refine validHistory_ite (fun h1 => ?_) (fun h1 => ?_)
  · subst h1
    have hfr := hs.2.2; have hbase := hs.2.1
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_write_bind (by grind)
      (fits_zero w) ?_
    refine validHistory_write_bind (by grind)
      (fits_zero w) ?_
    refine validHistory_write_bind (by grind)
      (fits_zero w) ?_
    exact validHistory_write_bind (by grind)
      (fits_zero w) (validHistory_pure _ _ _)
  · refine validHistory_bind_abelianReady hs
        (validHistory_cyclicDecompCore hs (hs.1.frontier_fits.of_le hs.2.2))
      fun resD s1 hs1 => ?_
    refine validHistory_ite (fun hD => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_abelianReady hs1 (validHistory_checkOrdersAndStridesProg hs1 hD.2)
      fun resOrd s2 hs2 => ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    have hfz : (Memory.spec w).ValidHistory s2
        ((Memory.spec w).clientHistory s2 (findZeroProg n)) :=
      validHistory_findZeroProg (by have := hs2.2.1; have := hs2.2.2; omega)
    refine validHistory_bind_abelianReady hs2 hfz fun resZ s3 hs3 => ?_
    refine validHistory_ite (fun hZ => ?_) (fun _ => validHistory_pure _ _ _)
    have hfr3 := hs3.2.2
    have hfit_k : Fits w resD.2.1 :=
      hs3.1.frontier_fits.of_le (by grind)
    have hfit_z : Fits w resZ.2 :=
      hs3.1.frontier_fits.of_le (by grind)
    refine validHistory_write_bind (by grind) hfit_k ?_
    have hs4 := abelianMemReady_write hs3 (metaBase base n + 0) resD.2.1 hfit_k
    refine validHistory_write_bind (by grind) hfit_z ?_
    have hs5 := abelianMemReady_write hs4 (metaBase base n + 1) resZ.2 hfit_z
    have hbot := validHistory_buildOdometerTableProg (w := w)
      (base := base) (n := n) (digBase := aDigBase base n) (elemBase := outGBase base n)
      (dstBase := tauBase base n) (k := resD.2.1) (z := resZ.2)
      hs5.1 hs5.2.2
      (by have := hs5.2.2; grind)
      (by have := hs5.2.2; grind)
      (by have := hs5.2.2; grind)
      (by have := hs5.2.1; have := hs5.2.2; grind)
    refine validHistory_bind_abelianReady hs5 hbot fun okTau s6 hs6 => ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_abelianReady hs6 (validHistory_checkTauBijectionProg hs6)
      fun okBij s7 hs7 => ?_
    refine validHistory_ite (fun _ => validHistory_checkAddTableProg hs7)
      (fun _ => validHistory_pure _ _ _)

/-- Unconditional `O(n²)` memory-operation bound for `verifyAbelianCore` on EVERY memory state. -/
theorem memoryCost_verifyAbelianCore_le (base n : ℕ) (s : Memory.State) :
    memoryCost (verifyAbelianCore (base, n)) s ≤ 2000 * (n * n + 1) := by
  unfold verifyAbelianCore; dsimp only
  by_cases h0 : n = 0
  · rw [ite_eq_left h0, memoryCost_pure]; omega
  · rw [ite_eq_right h0]
    by_cases h1 : n = 1
    · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
          memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
        omega
      · rw [memoryCost_pure]; omega
    · rw [ite_eq_right h1, memoryCost_bind']
      have hc_dec : memoryCost (cyclicDecompCore (base, n)) s ≤
          300 * (n + 1) * (Nat.log 2 n + 1) ^ 2 + 10 :=
        memoryCost_cyclicDecompCore_le (base, n) s
      have hlog_sq : (n + 1) * (Nat.log 2 n + 1) ^ 2 ≤ 6 * (n * n) := by
        have hsq := log_add_one_sq_le (n := n) (by omega)
        have hn2 : 2 ≤ n := by omega
        have h1 : (n + 1) * (Nat.log 2 n + 1) ^ 2 ≤ (n + 1) * (4 * n) :=
          Nat.mul_le_mul_left (n + 1) hsq
        nlinarith
      have hc_dec' : memoryCost (cyclicDecompCore (base, n)) s ≤ 1800 * (n * n) + 10 := by
        nlinarith
      let resD := (Memory.spec 0).clientResult s (cyclicDecompCore (base, n))
      let s1 := (Memory.spec 0).clientState s (cyclicDecompCore (base, n))
      by_cases hD : resD.1 = 1 ∧ resD.2.1 ≤ n
      · rw [ite_eq_left hD, memoryCost_bind']
        have hc_ord := memoryCost_checkOrdersAndStridesProg_le base n resD.2.1 s1
        have hspec_ord := checkOrdersAndStridesProg_spec (base := base) (n := n) hD.2 s1
        let s2 := (Memory.spec 0).clientState s1
          (checkOrdersAndStridesProg ((base, n), resD.2.1))
        by_cases hOrd : ((Memory.spec 0).clientResult s1
            (checkOrdersAndStridesProg ((base, n), resD.2.1))).1 = 1 ∧
            ((Memory.spec 0).clientResult s1
            (checkOrdersAndStridesProg ((base, n), resD.2.1))).2 = n
        · rw [ite_eq_left hOrd, memoryCost_bind']
          have hord2 := hspec_ord.2 hOrd
          have hc_z := memoryCost_findZeroProg_le n s2
          rw [clientState_findZeroProg]
          by_cases hZ : ((Memory.spec 0).clientResult s2 (findZeroProg n)).1 = 1 ∧
              ((Memory.spec 0).clientResult s2 (findZeroProg n)).2 < n
          · rw [ite_eq_left hZ, memoryCost_bind', memoryCost_write, memoryCost_bind',
              memoryCost_write, memoryCost_bind', clientState_write, clientState_write]
            let s3 : Memory.State :=
              ⟨Function.update
                (Function.update s2.mem (metaBase base n + 0) resD.2.1)
                (metaBase base n + 1) ((Memory.spec 0).clientResult s2 (findZeroProg n)).2,
                s2.frontier⟩
            have hord3 : OrdersAndStridesLoaded base n (fun i : Fin resD.2.1 =>
                s1.mem (outDBase base n + i.1)) s3 :=
              ordersAndStridesLoaded_of_preserves hord2 fun x _ hx2 => by
                dsimp only [s3]
                rw [Function.update_of_ne (by grind),
                  Function.update_of_ne (by grind)]
            have hc_tau := memoryCost_buildOdometerTableProg_le
              (digBase := aDigBase base n) (elemBase := outGBase base n)
              (dstBase := tauBase base n)
              (z := ((Memory.spec 0).clientResult s2 (findZeroProg n)).2)
              (Or.inl (by grind))
              (Or.inr (by grind))
              (Or.inr (by grind))
              (Or.inr (by grind))
              (Or.inl (by grind))
              hord3
            let s4 := (Memory.spec 0).clientState s3
              (buildOdometerTableProg (((base, n), (aDigBase base n, outGBase base n)),
                (tauBase base n, (resD.2.1,
                  ((Memory.spec 0).clientResult s2 (findZeroProg n)).2))))
            have hord4 : OrdersAndStridesLoaded base n (fun i : Fin resD.2.1 =>
                s1.mem (outDBase base n + i.1)) s4 :=
              ordersAndStridesLoaded_of_preserves hord3 fun x _ hx2 =>
                preservesAt_buildOdometerTableProg
                  (Or.inl hx2) (Or.inl (by grind)) s3
            by_cases hTau : (Memory.spec 0).clientResult s3
                (buildOdometerTableProg (((base, n), (aDigBase base n, outGBase base n)),
                  (tauBase base n, (resD.2.1,
                    ((Memory.spec 0).clientResult s2 (findZeroProg n)).2)))) = 1
            · rw [ite_eq_left hTau, memoryCost_bind']
              have hc_bij := memoryCost_checkTauBijectionProg_le base n resD.2.1 s4
              let s5 := (Memory.spec 0).clientState s4 (checkTauBijectionProg ((base, n), resD.2.1))
              have hord5 : OrdersAndStridesLoaded base n (fun i : Fin resD.2.1 =>
                  s1.mem (outDBase base n + i.1)) s5 :=
                ordersAndStridesLoaded_of_preserves hord4 fun x hx1 hx2 =>
                  preservesAt_checkTauBijectionProg
                    (Or.inr hx1)
                    (Or.inl (by grind)) s4
              by_cases hBij : (Memory.spec 0).clientResult s4
                  (checkTauBijectionProg ((base, n), resD.2.1)) = 1
              · rw [ite_eq_left hBij]
                have hc_add := memoryCost_checkAddTableProg_le hord5
                have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
                have hk_le : resD.2.1 ≤ n := hD.2
                dsimp only [s5, s4, s3, s2, s1, resD] at hc_add hc_bij hc_tau hc_z hc_ord hk_le ⊢
                omega
              · rw [ite_eq_right hBij, memoryCost_pure]
                have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
                have hk_le : resD.2.1 ≤ n := hD.2
                dsimp only [s4, s3, s2, s1, resD] at hc_bij hc_tau hc_z hc_ord hk_le ⊢
                omega
            · rw [ite_eq_right hTau, memoryCost_pure]
              have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
              have hk_le : resD.2.1 ≤ n := hD.2
              dsimp only [s3, s2, s1, resD] at hc_tau hc_z hc_ord hk_le ⊢
              omega
          · rw [ite_eq_right hZ, memoryCost_pure]
            have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
            have hk_le : resD.2.1 ≤ n := hD.2
            dsimp only [s2, s1, resD] at hc_z hc_ord hk_le ⊢
            omega
        · rw [ite_eq_right hOrd, memoryCost_pure]
          have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
          have hk_le : resD.2.1 ≤ n := hD.2
          dsimp only [s1, resD] at hc_ord hk_le ⊢
          omega
      · rw [ite_eq_right hD, memoryCost_pure]; omega

theorem memoryCost_verifyAbelianProg_le {n : ℕ} (s : Memory.State) (hn : s.mem 1 = n) :
    memoryCost (verifyAbelianProg ()) s ≤ 2000 * (n * n + 1) + 2 := by
  unfold verifyAbelianProg
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hn,
    memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
  have hc := memoryCost_verifyAbelianCore_le s.frontier n ⟨s.mem, s.frontier + abelianScratch n⟩
  omega

/-! ### 2. Certified Memory Output Predicate and Algorithm 1 Correctness -/

/-- Certified abelian-group coordinate system materialized in scratch memory starting at `base`
upon acceptance of `verifyAbelianCore`: packages `k ≤ Nat.log 2 n`, orders `d_i ≥ 2` with
`∏ d_i = n`, strides, bijection `σ : Fin n ≃ TupleGroup d`, tables `σ` and `τ = σ⁻¹`, identity
`z = τ(0)`, and generators `g_i = τ(e_i)`. -/
@[expose] def AbelianCertLoaded {n : ℕ} (base : ℕ) (A : Fin n → Fin n → Fin n)
    (s : Memory.State) : Prop :=
  let k := s.mem (metaBase base n + 0)
  let z := s.mem (metaBase base n + 1)
  let d : Fin k → ℕ := fun i => s.mem (outDBase base n + i.1)
  1 ≤ n ∧ k ≤ Nat.log 2 n ∧ z < n ∧
  OrdersAndStridesLoaded base n d s ∧
  (∀ r < n, s.mem (tauBase base n + r) < n) ∧
  (∀ x < n, s.mem (sigmaBase base n + x) < n) ∧
  (∀ i : Fin k, s.mem (outGBase base n + i.1) < n) ∧
  ∃ (_ : ∀ i, NeZero (d i)) (σ : Fin n ≃ TupleGroup d),
    (∀ x : Fin n, s.mem (sigmaBase base n + x.1) = mixedRadixRank d (σ x)) ∧
    (∀ a : TupleGroup d, s.mem (tauBase base n + mixedRadixRank d a) = (σ.symm a).1) ∧
    (σ.symm 0).1 = z ∧
    (∀ i : Fin k, (σ.symm (unitVec d i)).1 = s.mem (outGBase base n + i.1)) ∧
    (∀ x y : Fin n, σ (A x y) = σ x + σ y)

/-- Any state satisfying `AbelianCertLoaded base A s` certifies `IsAbelianGroupTable A`. -/
theorem AbelianCertLoaded.isAbelianGroupTable {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {s : Memory.State} (h : AbelianCertLoaded base A s) : IsAbelianGroupTable A := by
  obtain ⟨_, _, _, _, _, _, _, instNe, σ, _, _, _, _, hhom⟩ := h
  rw [isAbelianGroupTable_iff_nonempty_addCommGroup]
  let G : AddCommGroup (Fin n) := Equiv.addCommGroup σ
  refine ⟨G, fun x y => ?_⟩
  apply σ.injective
  rw [hhom x y]
  exact Equiv.apply_symm_apply σ (σ x + σ y)

private theorem abelianCertLoaded_of_meta_eq {n base k z : ℕ} {A : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} {s : Memory.State}
    (hk : s.mem (metaBase base n + 0) = k) (hz : s.mem (metaBase base n + 1) = z)
    (hd : ∀ i : Fin k, s.mem (outDBase base n + i.1) = d i)
    (hn : 1 ≤ n) (hk_log : k ≤ Nat.log 2 n) (hz_lt : z < n)
    (hord : OrdersAndStridesLoaded base n d s)
    (htau_lt : ∀ r < n, s.mem (tauBase base n + r) < n)
    (hsig_lt : ∀ x < n, s.mem (sigmaBase base n + x) < n)
    (hgen_lt : ∀ i : Fin k, s.mem (outGBase base n + i.1) < n)
    (instNe : ∀ i, NeZero (d i)) (σ : Fin n ≃ TupleGroup d)
    (hsig : ∀ x : Fin n, s.mem (sigmaBase base n + x.1) = mixedRadixRank d (σ x))
    (htau : ∀ a : TupleGroup d, s.mem (tauBase base n + mixedRadixRank d a) = (σ.symm a).1)
    (h0 : (σ.symm 0).1 = z)
    (hgen : ∀ i : Fin k, (σ.symm (unitVec d i)).1 = s.mem (outGBase base n + i.1))
    (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y) :
    AbelianCertLoaded base A s := by
  dsimp only [AbelianCertLoaded]
  generalize s.mem (metaBase base n + 0) = k' at hk
  generalize s.mem (metaBase base n + 1) = z' at hz
  subst hk; subst hz
  obtain rfl : d = fun i : Fin k' => s.mem (outDBase base n + i.1) := (funext hd).symm
  exact ⟨hn, hk_log, hz_lt, hord, htau_lt, hsig_lt, hgen_lt, instNe, σ,
    hsig, htau, h0, hgen, hhom⟩

/-- Unpacks an `AbelianCertLoaded base A s` witness at explicit `k = meta[0]` and `z = meta[1]`. -/
theorem AbelianCertLoaded.unpack {n base k z : ℕ} {A : Fin n → Fin n → Fin n}
    {s : Memory.State} (h : AbelianCertLoaded base A s)
    (hk : s.mem (metaBase base n + 0) = k) (hz : s.mem (metaBase base n + 1) = z) :
    let d : Fin k → ℕ := fun i => s.mem (outDBase base n + i.1)
    1 ≤ n ∧ k ≤ Nat.log 2 n ∧ z < n ∧ OrdersAndStridesLoaded base n d s ∧
    (∀ r < n, s.mem (tauBase base n + r) < n) ∧
    (∀ x < n, s.mem (sigmaBase base n + x) < n) ∧
    (∀ i : Fin k, s.mem (outGBase base n + i.1) < n) ∧
    ∃ (_ : ∀ i, NeZero (d i)) (σ : Fin n ≃ TupleGroup d),
      (∀ x : Fin n, s.mem (sigmaBase base n + x.1) = mixedRadixRank d (σ x)) ∧
      (∀ a : TupleGroup d, s.mem (tauBase base n + mixedRadixRank d a) = (σ.symm a).1) ∧
      (σ.symm 0).1 = z ∧
      (∀ i : Fin k, (σ.symm (unitVec d i)).1 = s.mem (outGBase base n + i.1)) ∧
      (∀ x y : Fin n, σ (A x y) = σ x + σ y) := by
  dsimp only [AbelianCertLoaded] at h; subst hk; subst hz; exact h

/-- Preserves `AbelianCertLoaded base A` across memory transitions that leave the metadata,
generators, orders, `τ`, and `σ` tables untouched and preserve `OrdersAndStridesLoaded`. -/
theorem AbelianCertLoaded.of_preserves {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {s t : Memory.State} (h : AbelianCertLoaded base A s)
    (hpres : ∀ a,
      (outGBase base n ≤ a ∧ a < strideBase base n) ∨
      (tauBase base n ≤ a ∧ a < rowRBase base n) ∨
      (metaBase base n ≤ a ∧ a < metaBase base n + 2) →
      t.mem a = s.mem a)
    (hord_t : OrdersAndStridesLoaded base n
      (fun i : Fin (s.mem (metaBase base n + 0)) => s.mem (outDBase base n + i.1)) t) :
    AbelianCertLoaded base A t := by
  dsimp only [AbelianCertLoaded] at h ⊢
  have hm0 : t.mem (metaBase base n + 0) = s.mem (metaBase base n + 0) :=
    hpres _ (Or.inr (Or.inr (by omega)))
  have hm1 : t.mem (metaBase base n + 1) = s.mem (metaBase base n + 1) :=
    hpres _ (Or.inr (Or.inr (by omega)))
  generalize hk_eq : s.mem (metaBase base n + 0) = k at h hord_t hm0
  generalize hz_eq : s.mem (metaBase base n + 1) = z at h hm1
  rw [hm0, hm1]
  rcases h with ⟨hn, hk_log, hz_lt, _, htau_lt, hsig_lt, hgen_lt,
    instNe, σ, hsig, htau, h0, hgen, hhom⟩
  have hk_le : k ≤ n := le_trans hk_log (Nat.log_le_self 2 n)
  have hd_eq : (fun i : Fin k => t.mem (outDBase base n + i.1)) =
      (fun i : Fin k => s.mem (outDBase base n + i.1)) :=
    funext fun i => hpres _ (Or.inl (by grind))
  have hgen_eq : ∀ i : Fin k, t.mem (outGBase base n + i.1) = s.mem (outGBase base n + i.1) :=
    fun i => hpres _ (Or.inl (by grind))
  have htau_eq : ∀ r < n, t.mem (tauBase base n + r) = s.mem (tauBase base n + r) :=
    fun r hr => hpres _ (Or.inr (Or.inl (by grind)))
  have hsig_eq : ∀ x < n, t.mem (sigmaBase base n + x) = s.mem (sigmaBase base n + x) :=
    fun x hx => hpres _ (Or.inr (Or.inl (by grind)))
  suffices hgoal : ∀ d' : Fin k → ℕ, d' = (fun i : Fin k => s.mem (outDBase base n + i.1)) →
      1 ≤ n ∧ k ≤ Nat.log 2 n ∧ z < n ∧ OrdersAndStridesLoaded base n d' t ∧
      (∀ r < n, t.mem (tauBase base n + r) < n) ∧
      (∀ x < n, t.mem (sigmaBase base n + x) < n) ∧
      (∀ i : Fin k, t.mem (outGBase base n + i.1) < n) ∧
      ∃ (_ : ∀ i, NeZero (d' i)) (σ' : Fin n ≃ TupleGroup d'),
        (∀ x : Fin n, t.mem (sigmaBase base n + x.1) = mixedRadixRank d' (σ' x)) ∧
        (∀ a : TupleGroup d', t.mem (tauBase base n + mixedRadixRank d' a) = (σ'.symm a).1) ∧
        (σ'.symm 0).1 = z ∧
        (∀ i : Fin k, (σ'.symm (unitVec d' i)).1 = t.mem (outGBase base n + i.1)) ∧
        (∀ x y : Fin n, σ' (A x y) = σ' x + σ' y) from
    hgoal (fun i : Fin k => t.mem (outDBase base n + i.1)) hd_eq
  rintro _ rfl
  refine ⟨hn, hk_log, hz_lt, hord_t,
    fun r hr => (htau_eq r hr).symm ▸ htau_lt r hr,
    fun x hx => (hsig_eq x hx).symm ▸ hsig_lt x hx,
    fun i => (hgen_eq i).symm ▸ hgen_lt i,
    instNe, σ, fun x => (hsig_eq x.1 x.2).trans (hsig x),
    fun a => ?_, h0, fun i => (hgen i).trans (hgen_eq i).symm, hhom⟩
  have hd_pos : ∀ i : Fin k, 0 < s.mem (outDBase base n + i.1) :=
    fun i => by have h := hord_t.1 i; dsimp only at h; omega
  have hrk : mixedRadixRank (fun i : Fin k => s.mem (outDBase base n + i.1)) a < n :=
    lt_of_lt_of_eq (mixedRadixRank_lt hd_pos a) hord_t.2.1
  exact (htau_eq _ hrk).trans (htau a)

private def verifyAbelianTail (base n : ℕ) (resD : ℕ × ℕ × ℕ) : Memory.Prog ℕ :=
  if resD.1 = 1 ∧ resD.2.1 ≤ n then do
    let k := resD.2.1
    let resOrd ← checkOrdersAndStridesProg ((base, n), k)
    if resOrd.1 = 1 ∧ resOrd.2 = n then do
      let resZ ← findZeroProg n
      if resZ.1 = 1 ∧ resZ.2 < n then do
        let z := resZ.2
        Memory.write (metaBase base n + 0) k
        Memory.write (metaBase base n + 1) z
        let okTau ← buildOdometerTableProg
          (((base, n), (aDigBase base n, outGBase base n)), (tauBase base n, (k, z)))
        if okTau = 1 then do
          let okBij ← checkTauBijectionProg ((base, n), k)
          if okBij = 1 then checkAddTableProg ((base, n), k) else pure 0
        else pure 0
      else pure 0
    else pure 0
  else pure 0

private theorem verifyAbelianTail_res_le_one (base n : ℕ) (resD : ℕ × ℕ × ℕ) (s1 : Memory.State) :
    (Memory.spec 0).clientResult s1 (verifyAbelianTail base n resD) ≤ 1 := by
  unfold verifyAbelianTail
  by_cases hD : resD.1 = 1 ∧ resD.2.1 ≤ n
  · rw [ite_eq_left hD, clientResult_bind]
    split_ifs
    · rw [clientResult_bind]
      split_ifs
      · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind]
        split_ifs
        · rw [clientResult_bind]
          split_ifs
          · exact checkAddTableProg_res_le_one base n resD.2.1 _
          · rw [clientResult_pure]; exact Nat.zero_le 1
        · rw [clientResult_pure]; exact Nat.zero_le 1
      · rw [clientResult_pure]; exact Nat.zero_le 1
    · rw [clientResult_pure]; exact Nat.zero_le 1
  · rw [ite_eq_right hD, clientResult_pure]; exact Nat.zero_le 1

private theorem verifyAbelianTail_sound {n base : ℕ} {A : Fin n → Fin n → Fin n}
    (hn2 : 2 ≤ n) (hbase : 2 + n * n ≤ base) (resD : ℕ × ℕ × ℕ)
    {s1 : Memory.State} (hL1 : TableLoaded A s1)
    (hok : (Memory.spec 0).clientResult s1 (verifyAbelianTail base n resD) = 1) :
    AbelianCertLoaded base A ((Memory.spec 0).clientState s1 (verifyAbelianTail base n resD)) := by
  unfold verifyAbelianTail at hok ⊢
  have hD : resD.1 = 1 ∧ resD.2.1 ≤ n := by
    by_contra h; rw [ite_eq_right h, clientResult_pure] at hok; exact Nat.zero_ne_one hok
  rw [ite_eq_left hD] at hok ⊢
  dsimp only at hok ⊢
  rw [clientResult_bind] at hok
  rw [clientState_bind]
  let k := resD.2.1
  let d : Fin k → ℕ := fun i => s1.mem (outDBase base n + i.1)
  let s2 := (Memory.spec 0).clientState s1 (checkOrdersAndStridesProg ((base, n), k))
  have hOrd : ((Memory.spec 0).clientResult s1
      (checkOrdersAndStridesProg ((base, n), k))).1 = 1 ∧
      ((Memory.spec 0).clientResult s1
      (checkOrdersAndStridesProg ((base, n), k))).2 = n := by
    by_contra h; rw [ite_eq_right h, clientResult_pure] at hok; exact Nat.zero_ne_one hok
  rw [ite_eq_left hOrd, clientResult_bind, clientState_findZeroProg] at hok
  rw [ite_eq_left hOrd, clientState_bind, clientState_findZeroProg]
  have hord2 : OrdersAndStridesLoaded base n d s2 :=
    (checkOrdersAndStridesProg_spec hD.2 s1).2 hOrd
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord2.1 i; omega
  have instNe : ∀ i, NeZero (d i) := fun i => ⟨(hd_pos i).ne'⟩
  have hlt_rk : ∀ a : TupleGroup d, mixedRadixRank d a < n :=
    fun a => lt_of_lt_of_eq (mixedRadixRank_lt hd_pos a) hord2.2.1
  have hlt_pp : ∀ i : Fin k, prefixProd d i.1 < n :=
    fun i => lt_of_lt_of_eq (prefixProd_lt_prod hord2.1 i) hord2.2.1
  have hL2 : TableLoaded A s2 :=
    ⟨(preservesAt_checkOrdersAndStridesProg
        (Or.inl (by grind)) hD.2 s1).trans hL1.1,
     fun x y => by
       have hxy : addAddr n x.1 y.1 < strideBase base n := by
         nlinarith [x.2, y.2]
       exact (preservesAt_checkOrdersAndStridesProg (Or.inl hxy) hD.2 s1).trans (hL1.2 x y)⟩
  have hZ : ((Memory.spec 0).clientResult s2 (findZeroProg n)).1 = 1 ∧
      ((Memory.spec 0).clientResult s2 (findZeroProg n)).2 < n := by
    by_contra h; rw [ite_eq_right h, clientResult_pure] at hok; exact Nat.zero_ne_one hok
  rw [ite_eq_left hZ] at hok ⊢
  rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind] at hok
  rw [clientState_bind_write, clientState_bind_write, clientState_bind]
  let z := ((Memory.spec 0).clientResult s2 (findZeroProg n)).2
  let s3 : Memory.State :=
    ⟨Function.update (Function.update s2.mem (metaBase base n + 0) k)
      (metaBase base n + 1) z, s2.frontier⟩
  have hpres3 : ∀ a < metaBase base n, s3.mem a = s2.mem a := fun a ha => by
    dsimp only [s3]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hL3 : TableLoaded A s3 :=
    ⟨(hpres3 1 (by grind)).trans hL2.1,
     fun x y => by
       have hxy : addAddr n x.1 y.1 < metaBase base n := by
         nlinarith [x.2, y.2]
       exact (hpres3 _ hxy).trans (hL2.2 x y)⟩
  have hord3 : OrdersAndStridesLoaded base n d s3 :=
    ordersAndStridesLoaded_of_preserves hord2 fun x _ hx2 =>
      hpres3 x (by grind)
  have hmeta30 : s3.mem (metaBase base n + 0) = k := by
    dsimp only [s3]; rw [Function.update_of_ne (by omega), Function.update_self]
  have hmeta31 : s3.mem (metaBase base n + 1) = z := by
    dsimp only [s3]; rw [Function.update_self]
  let progTau := buildOdometerTableProg
    (((base, n), (aDigBase base n, outGBase base n)), (tauBase base n, (k, z)))
  let s4 := (Memory.spec 0).clientState s3 progTau
  have hTau : (Memory.spec 0).clientResult s3 progTau = 1 := by
    by_contra h; rw [ite_eq_right h, clientResult_pure] at hok; exact Nat.zero_ne_one hok
  rw [ite_eq_left hTau, clientResult_bind] at hok
  rw [ite_eq_left hTau, clientState_bind]
  have hpres4 : ∀ a, (a < aDigBase base n ∨ aDigBase base n + k ≤ a) →
      (a < tauBase base n ∨ tauBase base n + n ≤ a) → s4.mem a = s3.mem a :=
    fun a ha1 ha2 => preservesAt_buildOdometerTableProg ha1 ha2 s3
  have hL4 : TableLoaded A s4 :=
    ⟨(hpres4 1 (Or.inl (by grind))
        (Or.inl (by grind))).trans hL3.1,
     fun x y => by
       have hxy : addAddr n x.1 y.1 < aDigBase base n := by
         nlinarith [x.2, y.2]
       exact (hpres4 _ (Or.inl hxy)
         (Or.inl (by grind))).trans (hL3.2 x y)⟩
  have hord4 : OrdersAndStridesLoaded base n d s4 :=
    ordersAndStridesLoaded_of_preserves hord3 fun x _ hx2 =>
      hpres4 x (Or.inl hx2) (Or.inl (by grind))
  have htau40 : s4.mem (tauBase base n + 0) = z :=
    buildOdometerTableProg_entry_zero (by omega) hD.2 hZ.2
      (Or.inr (by grind)) s3
  let s5 := (Memory.spec 0).clientState s4 (checkTauBijectionProg ((base, n), k))
  have hBij : (Memory.spec 0).clientResult s4 (checkTauBijectionProg ((base, n), k)) = 1 := by
    by_contra h; rw [ite_eq_right h, clientResult_pure] at hok; exact Nat.zero_ne_one hok
  rw [ite_eq_left hBij] at hok ⊢
  obtain ⟨_, _, τ, hτ5, hσ5, hgen5⟩ := (checkTauBijectionProg_spec hord4).1 hBij
  have hpres5 : ∀ a, (a < outGBase base n ∨ outDBase base n ≤ a) →
      (a < sigmaBase base n ∨ rowRBase base n ≤ a) → s5.mem a = s4.mem a :=
    fun a ha1 ha2 => preservesAt_checkTauBijectionProg ha1 ha2 s4
  have hL5 : TableLoaded A s5 :=
    ⟨(hpres5 1 (Or.inl (by grind))
        (Or.inl (by grind))).trans hL4.1,
     fun x y => by
       have hxy : addAddr n x.1 y.1 < outGBase base n := by
         nlinarith [x.2, y.2]
       exact (hpres5 _ (Or.inl hxy)
         (Or.inl (by grind))).trans (hL4.2 x y)⟩
  have hord5 : OrdersAndStridesLoaded base n d s5 :=
    ordersAndStridesLoaded_of_preserves hord4 fun x hx1 hx2 =>
      hpres5 x (Or.inr hx1) (Or.inl (by grind))
  have hadd_ok := (checkAddTableProg_spec (by omega) hbase τ hL5 hord5 hτ5).mp hok
  let s6 := (Memory.spec 0).clientState s5 (checkAddTableProg ((base, n), k))
  have hpres6 : ∀ a, a < aDigBase base n ∨ tauBase base n ≤ a → s6.mem a = s5.mem a :=
    fun a ha => preservesAt_checkAddTableProg ha s5
  have hmeta60 : s6.mem (metaBase base n + 0) = k :=
    (hpres6 _ (Or.inr (by grind))).trans
      ((hpres5 _ (Or.inr (by grind))
        (Or.inr (by grind))).trans
      ((hpres4 _ (Or.inr (by grind))
        (Or.inr (by grind))).trans hmeta30))
  have hmeta61 : s6.mem (metaBase base n + 1) = z :=
    (hpres6 _ (Or.inr (by grind))).trans
      ((hpres5 _ (Or.inr (by grind))
        (Or.inr (by grind))).trans
      ((hpres4 _ (Or.inr (by grind))
        (Or.inr (by grind))).trans hmeta31))
  have hord6 : OrdersAndStridesLoaded base n d s6 :=
    ordersAndStridesLoaded_of_preserves hord5 fun x _ hx2 => hpres6 x (Or.inl hx2)
  have hτ6 : ∀ r : Fin n, s6.mem (tauBase base n + r.1) = (τ r).1 :=
    fun r => (hpres6 _ (Or.inr (by omega))).trans (hτ5 r)
  have hσ6 : ∀ x : Fin n, s6.mem (sigmaBase base n + x.1) = (τ.symm x).1 :=
    fun x => (hpres6 _ (Or.inr (by grind))).trans (hσ5 x)
  have hgen6 : ∀ i : Fin k, s6.mem (outGBase base n + i.1) =
      (τ ⟨prefixProd d i.1, hlt_pp i⟩).1 :=
    fun i => (hpres6 _ (Or.inl (by grind))).trans (hgen5 i)
  have htau60 : (τ ⟨0, by omega⟩).1 = z := by
    have := hτ5 ⟨0, by omega⟩
    rw [hpres5 _ (Or.inr (by grind))
      (Or.inl (by grind)), htau40] at this
    exact this.symm
  let eqMR : Fin n ≃ TupleGroup d :=
    { toFun := fun r => mixedRadixTuple d r.1
      invFun := fun a => ⟨mixedRadixRank d a, hlt_rk a⟩
      left_inv := fun r => Fin.ext (mixedRadixRank_mixedRadixTuple hd_pos
        (lt_of_lt_of_eq r.2 hord2.2.1.symm))
      right_inv := fun a => mixedRadixTuple_mixedRadixRank hd_pos a }
  let σ : Fin n ≃ TupleGroup d := τ.symm.trans eqMR
  exact abelianCertLoaded_of_meta_eq (k := k) (z := z) (d := d) (s := s6)
    hmeta60 hmeta61 hord6.2.2.1 (by omega)
    (length_le_log_of_two_le hord2.1 hord2.2.1) hZ.2 hord6
    (fun r hr => by rw [hτ6 ⟨r, hr⟩]; exact (τ ⟨r, hr⟩).2)
    (fun x hx => by rw [hσ6 ⟨x, hx⟩]; exact (τ.symm ⟨x, hx⟩).2)
    (fun i => by rw [hgen6 i]; exact (τ _).2) instNe σ
    (fun x => by
      rw [hσ6 x]
      exact (mixedRadixRank_mixedRadixTuple hd_pos
        (lt_of_lt_of_eq (τ.symm x).2 hord2.2.1.symm)).symm)
    (fun a => hτ6 ⟨mixedRadixRank d a, hlt_rk a⟩)
    (by
      change (τ ⟨mixedRadixRank d 0, _⟩).1 = z
      have hfin : (⟨mixedRadixRank d 0, hlt_rk 0⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (mixedRadixRank_zero hd_pos)
      rw [hfin, htau60])
    (fun i => by
      rw [hgen6 i]
      change (τ ⟨mixedRadixRank d (unitVec d i), _⟩).1 = _
      exact congrArg (fun x => (τ x).1) (Fin.ext (mixedRadixRank_unitVec hord2.1 i)))
    (fun x y => by
      have hxy := hadd_ok (σ x) (σ y)
      have hτ_eq : ∀ u : TupleGroup d, ∀ hu : mixedRadixRank d u < n,
          τ ⟨mixedRadixRank d u, hu⟩ = τ (eqMR.symm u) :=
        fun _ _ => rfl
      have hx_eq : τ (eqMR.symm (σ x)) = x := by
        change τ (eqMR.symm (eqMR (τ.symm x))) = x
        rw [eqMR.symm_apply_apply, τ.apply_symm_apply]
      have hy_eq : τ (eqMR.symm (σ y)) = y := by
        change τ (eqMR.symm (eqMR (τ.symm y))) = y
        rw [eqMR.symm_apply_apply, τ.apply_symm_apply]
      rw [hτ_eq (σ x), hτ_eq (σ y), hx_eq, hy_eq, hτ_eq (σ x + σ y)] at hxy
      change eqMR (τ.symm (A x y)) = σ x + σ y
      rw [hxy, τ.symm_apply_apply]
      exact eqMR.apply_symm_apply (σ x + σ y))

private theorem verifyAbelianCore_complete_ge2 {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hn2 : 2 ≤ n) (hbase : 2 + n * n ≤ base)
    {s : Memory.State} (hL : TableLoaded A s) :
    (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState s (cyclicDecompCore (base, n)))
      (verifyAbelianTail base n ((Memory.spec 0).clientResult s (cyclicDecompCore (base, n)))) =
      1 := by
  let _ : Fintype α := Fintype.ofEquiv (Fin n) e.symm
  let resD := (Memory.spec 0).clientResult s (cyclicDecompCore (base, n))
  let s1 := (Memory.spec 0).clientState s (cyclicDecompCore (base, n))
  have hcomp := cyclicDecompCore_complete e hA (by omega) hbase hL
  dsimp only at hcomp
  rcases hcomp with
    ⟨hresD1, hk_log, _, _, _, hL1, d, g, hd_ge2, hprod, hord_g, hinj, hG_mem, hD_mem⟩
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hd_ge2 i; omega
  have instNe : ∀ i, NeZero (d i) := fun i => ⟨(hd_pos i).ne'⟩
  have hk_le : resD.2.1 ≤ n := le_trans hk_log (Nat.log_le_self 2 n)
  let φ0 : TupleGroup d ≃+ α :=
    AddEquiv.ofBijective (evalSpanHom (d := d) g hord_g) <| by
      refine (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun c₁ c₂ h => hinj (by simpa only [evalSpanHom_apply] using h), ?_⟩
      change Fintype.card (∀ j : Fin _, ZMod (d j)) = Fintype.card α
      rw [Fintype.card_pi, Fintype.card_congr e, Fintype.card_fin]
      simp_rw [ZMod.card]; exact hprod
  let φ : TupleGroup d ≃ Fin n := φ0.toEquiv.trans e
  have hφu : ∀ i : Fin resD.2.1, φ (unitVec d i) = e (g i) := fun i => by
    change e (evalSpanHom (d := d) g hord_g (unitVec d i)) = e (g i)
    rw [evalSpanHom_apply, evalSpan_unitVec hd_ge2 g i]
  have hφhom : ∀ a b : TupleGroup d, A (φ a) (φ b) = φ (a + b) := fun a b => by
    change A (e (φ0 a)) (e (φ0 b)) = e (φ0 (a + b))
    rw [hA, φ0.map_add]
  unfold verifyAbelianTail
  rw [ite_eq_left ⟨hresD1, hk_le⟩, clientResult_bind]
  let k := resD.2.1
  let s2 := (Memory.spec 0).clientState s1 (checkOrdersAndStridesProg ((base, n), k))
  have hspecOrd := checkOrdersAndStridesProg_spec (base := base) (n := n) hk_le s1
  have hd_fun : (fun i : Fin k => s1.mem (outDBase base n + i.1)) = d := funext hD_mem
  have hOrd : ((Memory.spec 0).clientResult s1
      (checkOrdersAndStridesProg ((base, n), k))).1 = 1 ∧
      ((Memory.spec 0).clientResult s1
      (checkOrdersAndStridesProg ((base, n), k))).2 = n := by
    rw [hspecOrd.1, hd_fun]
    exact ⟨hd_ge2, fun i => by rw [hG_mem i]; exact (e (g i)).2, hprod⟩
  have hord2 : OrdersAndStridesLoaded base n d s2 := by
    have := hspecOrd.2 hOrd; rwa [hd_fun] at this
  have hog_eq : outGBase base n = base + 9 * (n + 1) := rfl
  have hod_eq : outDBase base n = base + 10 * (n + 1) := rfl
  have hst_eq : strideBase base n = base + 11 * (n + 1) := rfl
  have had_eq : aDigBase base n = base + 12 * (n + 1) := rfl
  have htau_eq : tauBase base n = base + 15 * (n + 1) := rfl
  have hsig_eq : sigmaBase base n = base + 16 * (n + 1) := rfl
  have hmet_eq : metaBase base n = base + 19 * (n + 1) := rfl
  have hadd_lt : ∀ x y : Fin n, addAddr n x.1 y.1 < base := fun x y => by
    have : addAddr n x.1 y.1 = 2 + x.1 * n + y.1 := rfl
    nlinarith [x.2, y.2]
  have hL2 : TableLoaded A s2 :=
    ⟨(preservesAt_checkOrdersAndStridesProg
        (Or.inl (by omega)) hk_le s1).trans hL1.1,
     fun x y =>
       (preservesAt_checkOrdersAndStridesProg
         (Or.inl (lt_trans (hadd_lt x y) (by omega))) hk_le s1).trans (hL1.2 x y)⟩
  have hG2 : ∀ j : Fin k, s2.mem (outGBase base n + j.1) = (e (g j)).1 := fun j =>
    (preservesAt_checkOrdersAndStridesProg
      (Or.inl (by omega)) hk_le s1).trans (hG_mem j)
  rw [ite_eq_left hOrd, clientResult_bind, clientState_findZeroProg]
  have hfz : (Memory.spec 0).clientResult s2 (findZeroProg n) = (1, (φ 0).1) :=
    findZeroProg_complete φ hφhom hL2 (by omega)
  rw [hfz, ite_eq_left ⟨rfl, (φ 0).2⟩,
    clientResult_bind_write, clientResult_bind_write, clientResult_bind]
  let s3 : Memory.State :=
    ⟨Function.update (Function.update s2.mem (metaBase base n + 0) k)
      (metaBase base n + 1) (φ 0).1, s2.frontier⟩
  have hpres3 : ∀ a < metaBase base n, s3.mem a = s2.mem a := fun a ha => by
    dsimp only [s3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hL3 : TableLoaded A s3 :=
    ⟨(hpres3 1 (by omega)).trans hL2.1,
     fun x y => (hpres3 _ (lt_trans (hadd_lt x y) (by omega))).trans (hL2.2 x y)⟩
  have hord3 : OrdersAndStridesLoaded base n d s3 :=
    ordersAndStridesLoaded_of_preserves hord2 fun x _ hx2 =>
      hpres3 x (by omega)
  have hG3 : ∀ j : Fin k, s3.mem (outGBase base n + j.1) = (e (g j)).1 := fun j =>
    (hpres3 _ (by omega)).trans (hG2 j)
  have hbot := buildOdometerTableProg_spec (base := base) (n := n)
    (digBase := aDigBase base n) (elemBase := outGBase base n) (dstBase := tauBase base n)
    (k := k) (z := (φ 0).1) (A := A) (d := d) (by omega)
    (Or.inl (by omega))
    (Or.inl (by omega))
    (Or.inr (by omega))
    (Or.inr (by omega))
    (Or.inr (by omega))
    (Or.inr (by omega))
    (Or.inl (by omega))
    (by omega) (by omega)
    (fun j => e (g j)) φ rfl (fun t j => by rw [← hφu j, hφhom]) hL3 hord3 hG3
  dsimp only at hbot
  let progTau := buildOdometerTableProg
    (((base, n), (aDigBase base n, outGBase base n)), (tauBase base n, (k, (φ 0).1)))
  let s4 := (Memory.spec 0).clientState s3 progTau
  rw [hbot.1, ite_eq_left rfl, clientResult_bind]
  have hpres4 : ∀ a, (a < aDigBase base n ∨ aDigBase base n + k ≤ a) →
      (a < tauBase base n ∨ tauBase base n + n ≤ a) → s4.mem a = s3.mem a :=
    fun a ha1 ha2 => preservesAt_buildOdometerTableProg ha1 ha2 s3
  have hL4 : TableLoaded A s4 :=
    ⟨(hpres4 1 (Or.inl (by omega))
        (Or.inl (by omega))).trans hL3.1,
     fun x y =>
       (hpres4 _ (Or.inl (lt_trans (hadd_lt x y) (by omega)))
         (Or.inl (lt_trans (hadd_lt x y) (by omega)))).trans (hL3.2 x y)⟩
  have hord4 : OrdersAndStridesLoaded base n d s4 :=
    ordersAndStridesLoaded_of_preserves hord3 fun x _ hx2 =>
      hpres4 x (Or.inl hx2) (Or.inl (by omega))
  have hlt_rk : ∀ a : TupleGroup d, mixedRadixRank d a < n :=
    fun a => lt_of_lt_of_eq (mixedRadixRank_lt hd_pos a) hprod
  let eqMR : Fin n ≃ TupleGroup d :=
    { toFun := fun r => mixedRadixTuple d r.1
      invFun := fun a => ⟨mixedRadixRank d a, hlt_rk a⟩
      left_inv := fun r => Fin.ext (mixedRadixRank_mixedRadixTuple hd_pos
        (lt_of_lt_of_eq r.2 hprod.symm))
      right_inv := fun a => mixedRadixTuple_mixedRadixRank hd_pos a }
  let τ : Fin n ≃ Fin n := eqMR.trans φ
  have hτ4 : ∀ r : Fin n, s4.mem (tauBase base n + r.1) = (τ r).1 :=
    fun r => hbot.2 r.1 r.2
  have hBij : (Memory.spec 0).clientResult s4 (checkTauBijectionProg ((base, n), k)) = 1 :=
    (checkTauBijectionProg_spec hord4).2 ⟨τ, hτ4⟩
  rw [hBij, ite_eq_left rfl]
  let s5 := (Memory.spec 0).clientState s4 (checkTauBijectionProg ((base, n), k))
  have hpres5 : ∀ a, (a < outGBase base n ∨ outDBase base n ≤ a) →
      (a < sigmaBase base n ∨ rowRBase base n ≤ a) → s5.mem a = s4.mem a :=
    fun a ha1 ha2 => preservesAt_checkTauBijectionProg ha1 ha2 s4
  have hL5 : TableLoaded A s5 :=
    ⟨(hpres5 1 (Or.inl (by omega))
        (Or.inl (by omega))).trans hL4.1,
     fun x y =>
       (hpres5 _ (Or.inl (lt_trans (hadd_lt x y) (by omega)))
         (Or.inl (lt_trans (hadd_lt x y) (by omega)))).trans (hL4.2 x y)⟩
  have hord5 : OrdersAndStridesLoaded base n d s5 :=
    ordersAndStridesLoaded_of_preserves hord4 fun x hx1 hx2 =>
      hpres5 x (Or.inr hx1) (Or.inl (by omega))
  have hτ5 : ∀ r : Fin n, s5.mem (tauBase base n + r.1) = (τ r).1 := fun r =>
    (hpres5 _ (Or.inr (by omega))
      (Or.inl (by omega))).trans (hτ4 r)
  rw [checkAddTableProg_spec (by omega) hbase τ hL5 hord5 hτ5]
  intro a b
  have hτ_eq : ∀ u : TupleGroup d, ∀ hu : mixedRadixRank d u < n,
      τ ⟨mixedRadixRank d u, hu⟩ = φ u := by
    intro u hu
    change φ (mixedRadixTuple d (mixedRadixRank d u)) = φ u
    rw [mixedRadixTuple_mixedRadixRank hd_pos]
  rw [hτ_eq a, hτ_eq b, hτ_eq (a + b)]
  exact hφhom a b

/-- Full soundness and completeness of `verifyAbelianCore`:
returns a `0`/`1` bit equal to `1` iff `IsAbelianGroupTable A`, and on acceptance leaves
`AbelianCertLoaded base A` in scratch memory. -/
theorem verifyAbelianCore_spec {n base : ℕ} {A : Fin n → Fin n → Fin n}
    (hbase : 2 + n * n ≤ base) {s : Memory.State} (hL : TableLoaded A s) :
    let prog := verifyAbelianCore (base, n)
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    res ≤ 1 ∧ (res = 1 ↔ IsAbelianGroupTable A) ∧
    (res = 1 → AbelianCertLoaded base A s') := by
  unfold verifyAbelianCore; dsimp only
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left rfl, clientResult_pure, clientState_pure]
    refine ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one, fun hAb => ?_⟩,
      fun h => absurd h Nat.zero_ne_one⟩
    obtain ⟨G, _⟩ := (isAbelianGroupTable_iff_nonempty_addCommGroup A).mp hAb
    exact Fin.elim0 (@Zero.zero (Fin 0) G.toZero)
  · rw [ite_eq_right h0]
    by_cases h1 : n = 1
    · subst h1
      rw [ite_eq_left rfl, clientResult_bind_read, clientState_bind_read]
      have ha00 : s.mem (addAddr 1 0 0) = (A ⟨0, by decide⟩ ⟨0, by decide⟩).1 :=
        hL.2 ⟨0, by decide⟩ ⟨0, by decide⟩
      have h0eq : (A ⟨0, by decide⟩ ⟨0, by decide⟩).1 = 0 :=
        Nat.lt_one_iff.mp (A ⟨0, by decide⟩ ⟨0, by decide⟩).2
      rw [ha00, h0eq, ite_eq_left rfl,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write,
        clientResult_pure, clientState_pure]
      have hAb1 : IsAbelianGroupTable A := by
        rw [isAbelianGroupTable_iff_nonempty_addCommGroup]
        let e1 : Fin 1 ≃ Unit :=
          { toFun := fun _ => Unit.unit
            invFun := fun _ => ⟨0, by decide⟩
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _ }
        exact ⟨Equiv.addCommGroup e1, fun _ _ => Subsingleton.elim _ _⟩
      refine ⟨le_rfl, ⟨fun _ => hAb1, fun _ => rfl⟩, fun _ => ?_⟩
      let s1 : Memory.State :=
        ⟨Function.update (Function.update (Function.update (Function.update s.mem
          (tauBase base 1 + 0) 0) (sigmaBase base 1 + 0) 0) (metaBase base 1 + 0) 0)
          (metaBase base 1 + 1) 0, s.frontier⟩
      have hm0 : s1.mem (metaBase base 1 + 0) = 0 := by
        dsimp only [s1]; rw [Function.update_of_ne (by omega), Function.update_self]
      have hm1 : s1.mem (metaBase base 1 + 1) = 0 := by
        dsimp only [s1]; rw [Function.update_self]
      have htau0 : s1.mem (tauBase base 1 + 0) = 0 := by
        dsimp only [s1]
        rw [Function.update_of_ne (by grind),
          Function.update_of_ne (by grind),
          Function.update_of_ne (by grind),
          Function.update_self]
      have hsig0 : s1.mem (sigmaBase base 1 + 0) = 0 := by
        dsimp only [s1]
        rw [Function.update_of_ne (by grind),
          Function.update_of_ne (by grind),
          Function.update_self]
      let d0 : Fin 0 → ℕ := Fin.elim0
      let σ0 : Fin 1 ≃ TupleGroup d0 :=
        { toFun := fun _ => fun i => Fin.elim0 i
          invFun := fun _ => ⟨0, by decide⟩
          left_inv := fun x => Subsingleton.elim _ _
          right_inv := fun a => funext fun i => Fin.elim0 i }
      exact abelianCertLoaded_of_meta_eq (k := 0) (z := 0) (d := d0) (s := s1)
        hm0 hm1 (fun i => Fin.elim0 i) le_rfl (Nat.zero_le _) (by decide)
        ⟨fun i => Fin.elim0 i, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        (fun r hr => by obtain rfl : r = 0 := (by omega); rw [htau0]; decide)
        (fun x hx => by obtain rfl : x = 0 := (by omega); rw [hsig0]; decide)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) σ0
        (fun x => by
          have hx : x.1 = 0 := Nat.lt_one_iff.mp x.2
          have hσx : σ0 x = 0 := funext fun i => Fin.elim0 i
          rw [hx, hsig0, hσx]
          exact (@mixedRadixRank_zero 0 d0 (fun i => Fin.elim0 i)).symm)
        (fun a => by
          have ha0 : a = 0 := funext fun i => Fin.elim0 i
          subst ha0
          rw [@mixedRadixRank_zero 0 d0 (fun i => Fin.elim0 i), htau0]
          rfl)
        rfl (fun i => Fin.elim0 i) (fun _ _ => funext fun i => Fin.elim0 i)
    · rw [ite_eq_right h1, clientResult_bind, clientState_bind]
      have hn2 : 2 ≤ n := by omega
      let resD := (Memory.spec 0).clientResult s (cyclicDecompCore (base, n))
      let s1 := (Memory.spec 0).clientState s (cyclicDecompCore (base, n))
      have hL1 : TableLoaded A s1 :=
        ⟨(preservesAt_cyclicDecompCore (Or.inl (by omega)) s).trans hL.1, fun x y => by
          have hxy : addAddr n x.1 y.1 < base := by nlinarith [x.2, y.2]
          exact (preservesAt_cyclicDecompCore (Or.inl hxy) s).trans (hL.2 x y)⟩
      change (Memory.spec 0).clientResult s1 (verifyAbelianTail base n resD) ≤ 1 ∧
        ((Memory.spec 0).clientResult s1 (verifyAbelianTail base n resD) = 1 ↔
          IsAbelianGroupTable A) ∧
        ((Memory.spec 0).clientResult s1 (verifyAbelianTail base n resD) = 1 →
          AbelianCertLoaded base A
            ((Memory.spec 0).clientState s1 (verifyAbelianTail base n resD)))
      have hsound : (Memory.spec 0).clientResult s1 (verifyAbelianTail base n resD) = 1 →
          AbelianCertLoaded base A
            ((Memory.spec 0).clientState s1 (verifyAbelianTail base n resD)) :=
        verifyAbelianTail_sound hn2 hbase resD hL1
      refine ⟨verifyAbelianTail_res_le_one base n resD s1,
        ⟨fun hok => (hsound hok).isAbelianGroupTable, fun hAb => ?_⟩, hsound⟩
      obtain ⟨G, hG⟩ := (isAbelianGroupTable_iff_nonempty_addCommGroup A).mp hAb
      exact @verifyAbelianCore_complete_ge2 n base A (Fin n) G (Equiv.refl (Fin n))
        (fun x y => (hG x y).symm) hn2 hbase s hL

/-! ### 3. Theorem 4.1 (`thm:abelian`) and `UniformLinearTime` -/

/-- Workspace fit inequality: `abelianWorkspace n < (1 + n * n + 1) ^ 6` for every `n : ℕ`. -/
theorem abelianWorkspace_lt_pow (n : ℕ) :
    abelianWorkspace n < (1 + n * n + 1) ^ 6 := by
  have hws : abelianWorkspace n = 2 + n * n + (20 * n + 20) := by grind
  rw [hws]
  by_cases hn0 : n = 0
  · subst hn0; decide
  · by_cases hn1 : n = 1
    · subst hn1; decide
    · have hn2 : 2 ≤ n := by omega
      have hpow3 : (n * n + 2) ^ 3 = (n * n + 2) * (n * n + 2) * (n * n + 2) := by ring
      have hsq2 : 6 ≤ n * n + 2 := by nlinarith
      have hsq2_2 : 36 ≤ (n * n + 2) * (n * n + 2) := by nlinarith
      have hlin : n * n + 20 * n + 22 ≤ 17 * (n * n + 2) := by nlinarith
      have h2 : n * n + 20 * n + 22 < (n * n + 2) ^ 3 := by
        rw [hpow3]; nlinarith
      have h3 : (n * n + 2) ^ 3 ≤ (n * n + 2) ^ 6 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : 1 + n * n + 1 = n * n + 2 := by omega
      rw [h4]; omega

/-- **Theorem 4.1 (`thm:abelian`, `main.tex:439-458`)**:
There exists a fixed, width-blind (`¬prog.ReadsWidth`), rand-free (`prog.IsRandFree`),
deterministic standard-basis Word-RAM program `prog : Program .standard r` and constant `C` such
that on every `n × n` table `A : Fin n → Fin n → Fin n` and every word size `w` with
`Fits w (abelianWorkspace n)`, `prog` halts within `C * (n * n + 1)` instructions with output
`v ≤ 1` satisfying `v = 1 ↔ IsAbelianGroupTable A`, and on acceptance (`v = 1`) materializes
in scratch memory (`base = 2 + n * n`) the certified cyclic decomposition `d_1, …, d_k`
(`k ≤ Nat.log 2 n`), isomorphism `σ : Fin n ≃ TupleGroup d`, inverse `τ = σ⁻¹`, generators
`g_i = τ(e_i)`, and additive identity `0 = τ(0)` (`AbelianCertLoaded (2 + n * n) A`). -/
theorem thm_abelian :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r,
      ∀ {n : ℕ} (A : Fin n → Fin n → Fin n) (w : ℕ),
        Fits w (abelianWorkspace n) →
        ∃ v y steps,
          Runs w prog (State.init (encodeAbelianInput A)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          steps + 1 ≤ C * (n * n + 1) ∧
          v ≤ 1 ∧ (v = 1 ↔ IsAbelianGroupTable A) ∧
          (v = 1 → AbelianCertLoaded (2 + n * n) A (memoryState frontier y)) := by
  obtain ⟨r, C₀, pc, prog₀, hnw₀, frontier, _out, hrun⟩ :=
    verifyAbelianProg_realizes.exists_standard_basis_init_program_state_from_words
      (i := ⟨0, by decide⟩)
  refine ⟨r, C₀ * 2005 + 10, pc, stripRand prog₀,
    not_readsWidth_stripRand hnw₀, isRandFree_stripRand prog₀, frontier, ?_⟩
  intro n A w hw
  set words := encodeAbelianInput A
  have hlen : words.length = 1 + n * n := length_encodeAbelianInput A
  have hfr_init : (Memory.State.init words).frontier = 2 + n * n := by
    change words.length + 1 = 2 + n * n; omega
  have hfit_len : Fits w (words.length + 1) :=
    hw.of_le (by grind)
  have hin : InputFits w words := inputFits_encodeAbelianInput A (hw.of_le (by
    grind))
  have hL0 : TableLoaded A (Memory.State.init words) := tableLoaded_init_abelian A
  have hsafe :
      2 + (Memory.State.init words).mem 1 * (Memory.State.init words).mem 1 ≤
        (Memory.State.init words).frontier ∧
      Fits w ((Memory.State.init words).frontier +
        abelianScratch ((Memory.State.init words).mem 1)) := by
    rw [hL0.1, hfr_init]; exact ⟨le_rfl, hw⟩
  have hvh : (Memory.spec w).ValidHistory (Memory.State.init words)
      ((Memory.spec w).clientHistory (Memory.State.init words) (verifyAbelianProg ())) := by
    unfold verifyAbelianProg
    refine validHistory_read_bind (by rw [hfr_init]; omega) ?_
    rw [hL0.1]
    refine validHistory_allocDirty_bind (by rw [hfr_init]; exact hw) ?_
    rw [hfr_init]
    have hready : AbelianMemReady w (2 + n * n) n
        ⟨(Memory.State.init words).mem, 2 + n * n + abelianScratch n⟩ :=
      ⟨⟨hw, (Memory.wellFormed_init hin hfit_len).mem_fits⟩, le_rfl, le_rfl⟩
    exact validHistory_verifyAbelianCore hready
  obtain ⟨y, steps, hruns, hhalt, hmem_eq, _, hsteps_le⟩ :=
    hrun w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hfit_len hin hsafe hvh
  let sAlloc : Memory.State := ⟨(Memory.State.init words).mem, 2 + n * n + abelianScratch n⟩
  have heval :
      (Memory.spec 0).clientResult (Memory.State.init words) (verifyAbelianProg ()) =
        (Memory.spec 0).clientResult sAlloc (verifyAbelianCore (2 + n * n, n)) ∧
      (Memory.spec 0).clientState (Memory.State.init words) (verifyAbelianProg ()) =
        (Memory.spec 0).clientState sAlloc (verifyAbelianCore (2 + n * n, n)) := by
    unfold verifyAbelianProg
    rw [clientResult_bind_read, clientState_bind_read, hL0.1,
      clientResult_bind, clientState_bind,
      clientResult_allocDirty, clientState_allocDirty, hfr_init]
    exact ⟨rfl, rfl⟩
  have hspec := verifyAbelianCore_spec (A := A) (base := 2 + n * n) le_rfl (s := sAlloc) hL0
  have hres_eq : (Memory.spec w).clientResult (Memory.State.init words) (verifyAbelianProg ()) =
      (Memory.spec 0).clientResult sAlloc (verifyAbelianCore (2 + n * n, n)) :=
    (memory_clientResult_width_indep w _ _).trans heval.1
  have hst_eq : (Memory.spec w).clientState (Memory.State.init words) (verifyAbelianProg ()) =
      (Memory.spec 0).clientState sAlloc (verifyAbelianCore (2 + n * n, n)) :=
    (memory_clientState_width_indep w _ _).trans heval.2
  have hcost_prog : memoryCost (verifyAbelianProg ()) (Memory.State.init words) ≤
      2000 * (n * n + 1) + 2 := memoryCost_verifyAbelianProg_le _ hL0.1
  have hstep_bound : steps + 1 ≤ (C₀ * 2005 + 10) * (n * n + 1) := by
    have h1 : memoryCost (verifyAbelianProg ()) (Memory.State.init words) + 0 + 1 ≤
        2005 * (n * n + 1) := by omega
    have h2 : C₀ * (memoryCost (verifyAbelianProg ()) (Memory.State.init words) + 0 + 1) ≤
        C₀ * (2005 * (n * n + 1)) := Nat.mul_le_mul_left C₀ h1
    nlinarith
  refine ⟨(Memory.spec 0).clientResult sAlloc (verifyAbelianCore (2 + n * n, n)),
    y, steps, runs_stripRand hruns, ?_, hstep_bound, hspec.1, hspec.2.1, ?_⟩
  · have hhalt' := step_stripRand_of_halt hhalt
    rw [hres_eq] at hhalt'
    exact hhalt'
  · intro hv1
    rw [hmem_eq, hst_eq]
    exact hspec.2.2 hv1

/-- `Cslib.WordRAM.UniformLinearTime` certificate for finite abelian-group verification
(Theorem 4.1, `thm:abelian`). -/
theorem uniformLinearTime_abelian :
    UniformLinearTime .standard AbelianTableInstance.Yes
      (fun _ => AbelianTableInstance.encode) (fun x => x.encode.length) := by
  obtain ⟨r, C, pc, prog, _, _, _, hthm⟩ := thm_abelian
  refine ⟨C, 6, by decide, r, prog, ?_,
    inputAdmissible_of_widthIndependent AbelianTableInstance.encode
      (fun x => logWidth 6 x.encode.length)⟩
  intro x w hw _
  have hfit : Fits w (abelianWorkspace x.n) := by
    have h1 : Fits (logWidth 6 x.encode.length) (abelianWorkspace x.n) :=
      fits_of_lt_pow (by
        change abelianWorkspace x.n < ((encodeAbelianInput x.A).length + 1) ^ 6
        rw [length_encodeAbelianInput]; exact abelianWorkspace_lt_pow x.n)
    exact h1.mono hw
  obtain ⟨v, y, steps, hruns, hhalt, hsteps, hv1, hiff, _⟩ := hthm x.A w hfit
  have hsz : x.n * x.n + 1 ≤ x.encode.length + 1 := by
    change x.n * x.n + 1 ≤ (encodeAbelianInput x.A).length + 1
    rw [length_encodeAbelianInput]; omega
  exact ⟨v, steps + 1, ⟨⟨pc, y⟩, steps, hruns, hhalt, rfl⟩,
    hsteps.trans (Nat.mul_le_mul_left C hsz), hv1, hiff⟩

end Papers.arxiv_2608_07272
