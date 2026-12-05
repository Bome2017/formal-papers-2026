/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "VA-DAR: A PQC-Ready,
   Vendor-Agnostic Deterministic Artifact Resolution for Serverless, Enumeration-Resistant
   Wallet Recovery", arXiv:2603.02690, https://arxiv.org/abs/2603.02690. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02690.OptionAMappingIntegrityReal

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Card

/-!
# Option A Mapping Integrity Security Proofs (Remark 3)

This module proves the ideal-PRF guessing bound (`≤ Q / 2 ^ outLen n`) and combines it with
KDF decoupling and the real-game coupling (`OptionAMappingIntegrityReal.lean`) to prove the
Option A mapping-integrity security theorems (Remark 3, `main.tex:714-720`):

* `remark_option_a_mapping_integrity`
* `remark_option_a_mapping_integrity_minEntropy`
* `remark_option_a_mapping_integrity_negligible`

## Main results

* `Papers.arxiv_2603_02690.remark_option_a_mapping_integrity`
* `Papers.arxiv_2603_02690.remark_option_a_mapping_integrity_minEntropy`
* `Papers.arxiv_2603_02690.remark_option_a_mapping_integrity_negligible`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

private lemma pmf_map_pure_sec {α β : Type} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map]

private lemma pmf_fmap_eq_map {α β : Type} (f : α → β) (p : PMF α) :
    (f <$> p) = p.map f := rfl

private lemma beq_eq_decide_eq_sec :
    (fun a b : List Bool => a == b) = (fun a b : List Bool => decide (a = b)) := by
  funext a b; by_cases h : a = b <;> simp [h]

private lemma mem_eraseDupsBy_beq_sec {l : List (List Bool)} {x : List Bool} :
    x ∈ l.eraseDupsBy (fun a b => a == b) ↔ x ∈ l := by
  rw [beq_eq_decide_eq_sec]; exact List.mem_eraseDupsBy_eq

private lemma nodup_eraseDupsBy_beq_sec (l : List (List Bool)) :
    (l.eraseDupsBy (fun a b => a == b)).Nodup := by
  rw [beq_eq_decide_eq_sec]; exact List.nodup_eraseDupsBy_eq l

/-! ### Ideal PRF Game Upper Bound (`≤ Q / 2 ^ outLen n`) -/

private lemma lazyRandomFunctionOracle_of_none (inLen outLen : ℕ) (x : List Bool)
    (cache : RandomOracle.Cache (fun _ : BitString inLen => BitString outLen))
    (hlen : x.length = inLen) (hnone : cache (BitString.ofList inLen x) = none) :
    (lazyRandomFunctionOracle inLen outLen x).run cache =
    (PMF.uniformOfFintype (BitString outLen)).map fun y =>
      (List.ofFn y, Function.update cache (BitString.ofList inLen x) (some y)) := by
  classical
  simp only [lazyRandomFunctionOracle, randomFunctionQuery, hlen, ↓reduceIte,
    ProbOracleComp.query, OracleComp.interpret_map, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_map]
  change PMF.map (fun p => (List.ofFn p.1, p.2))
    (RandomOracle.answer (fun _ => PMF.uniformOfFintype (BitString outLen))
      (BitString.ofList inLen x) cache) = _
  rw [RandomOracle.answer_of_none _ cache _ hnone, PMF.map_comp]
  rfl

private lemma eval_uniform_hit_le (out : ℕ) (S : List (List Bool)) :
    ((PMF.uniformOfFintype (BitString out)).map
      (fun y => S.any fun t => t == List.ofFn y)) true ≤
    (S.length : ℝ≥0∞) / (2 ^ out : ℝ≥0∞) := by
  classical
  have hcard : Fintype.card (BitString out) = 2 ^ out := by
    simp [BitString, Fintype.card_fin, Fintype.card_bool]
  let P : BitString out → Prop := fun y => S.any (fun t => t == List.ofFn y) = true
  have hsum : ((PMF.uniformOfFintype (BitString out)).map
      (fun y => S.any fun t => t == List.ofFn y)) true =
      ((Finset.univ.filter (fun y : BitString out => P y)).card : ℝ≥0∞) / (2 ^ out : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype]
    trans (∑ y : BitString out, if P y then ((Fintype.card (BitString out) : ℝ≥0∞))⁻¹ else 0)
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hpy : P y
      · have hpy' : true = (S.any fun t => t == List.ofFn y) := hpy.symm
        simp [hpy, hpy', PMF.uniformOfFintype_apply]
      · have hpy' : ¬(true = (S.any fun t => t == List.ofFn y)) := fun h => hpy h.symm
        simp [hpy, hpy']
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow,
        Nat.cast_ofNat, div_eq_mul_inv]
  rw [hsum]
  have hle : (Finset.univ.filter (fun y : BitString out => P y)).card ≤ S.length := by
    have hinj : Set.InjOn (List.ofFn (α := Bool) (n := out))
        (↑(Finset.univ.filter (fun y : BitString out => P y)) : Set (BitString out)) := by
      intro a _ b _ hab
      have h1 := congrArg (BitString.ofList out) hab
      simpa only [BitString.ofList_ofFn] using h1
    have hsub : (Finset.univ.filter (fun y : BitString out => P y)).image List.ofFn ⊆
        S.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      have hpy : S.any (fun t => t == List.ofFn y) = true := (Finset.mem_filter.mp hy).2
      rw [List.any_eq_true] at hpy
      rcases hpy with ⟨t, ht, hteq⟩
      rw [beq_iff_eq] at hteq
      exact List.mem_toFinset.mpr (hteq ▸ ht)
    calc (Finset.univ.filter (fun y : BitString out => P y)).card
        = ((Finset.univ.filter (fun y : BitString out => P y)).image List.ofFn).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.toFinset.card := Finset.card_le_card hsub
      _ ≤ S.length := List.toFinset_card_le S
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hle) _

private lemma filter_contains_cons_length (cands : List (List Bool × List Bool))
    (x : List Bool) (tl : List (List Bool)) (hx : x ∉ tl) :
    (cands.filter fun c => (x :: tl).contains c.1).length =
    (cands.filter fun c => c.1 == x).length + (cands.filter fun c => tl.contains c.1).length := by
  induction cands with
  | nil => simp
  | cons c rest ih =>
      simp only [List.filter_cons]
      have hhead : (x :: tl).contains c.1 = ((c.1 == x) || tl.contains c.1) := by
        by_cases h : c.1 = x <;> simp [h]
      rw [hhead]
      by_cases hcx : c.1 = x
      · have hnt : tl.contains c.1 = false := by
          rw [hcx]; exact List.contains_iff_mem.not.mpr hx |> Bool.eq_false_iff.mpr
        have hcxT : (c.1 == x) = true := beq_iff_eq.mpr hcx
        simp only [hcxT, hnt, Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have hcxF : (c.1 == x) = false := beq_eq_false_iff_ne.mpr hcx
        simp only [hcxF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        by_cases hct : tl.contains c.1 = true
        · simp only [hct, ↓reduceIte, List.length_cons]; omega
        · simp only [Bool.eq_false_iff.mpr hct, Bool.false_eq_true, ↓reduceIte]; exact ih

private lemma eval_optAPostLoop_lazy_le (inLen outLen : ℕ → ℕ) (n : ℕ)
    (cands : List (List Bool × List Bool)) (xs : List (List Bool))
    (cache : RandomOracle.Cache (fun _ : BitString (inLen n) => BitString (outLen n)))
    (hnodup : xs.Nodup)
    (hfresh : ∀ x ∈ xs, x.length = inLen n ∧ cache (BitString.ofList (inLen n) x) = none) :
    (((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun req => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
      (xs.mapM fun x => List.take (outLen n) <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), x))).run cache).map
      fun res => (xs.zip res.1).any fun pair =>
        cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2)) true ≤
    ((cands.filter fun c => xs.contains c.1).length : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
  induction xs generalizing cache with
  | nil =>
      simp [OracleComp.interpret_pure, StateT.run_pure]
  | cons x tl ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hxNotMem, hnodupTl⟩
      have hxFresh := hfresh x (List.mem_cons_self ..)
      have hstep := lazyRandomFunctionOracle_of_none (inLen n) (outLen n) x cache
        hxFresh.1 hxFresh.2
      simp only [List.mapM_cons, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure, hstep,
        pmf_fmap_eq_map, PMF.map_comp, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.bind_map, pmf_map_pure_sec, Function.comp_def,
        List.zip_cons_cons, List.any_cons]
      have hsplit : ∀ (y : BitString (outLen n)),
          (List.take (outLen n) (List.ofFn y)) = List.ofFn y := fun y =>
        List.take_of_length_le (by simp)
      simp_rw [hsplit]
      have hbound :
          (((PMF.uniformOfFintype (BitString (outLen n))).bind fun y =>
            ((OracleComp.interpret
              (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
                (fun req => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
              (tl.mapM fun z => List.take (outLen n) <$> ProbOracleComp.query
                (spec := fun _ : Unit × List Bool => List Bool) ((), z))).run
                (Function.update cache (BitString.ofList (inLen n) x) (some y))).map fun res =>
              (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) ||
              (tl.zip res.1).any fun pair =>
                cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2)) true) ≤
          ((PMF.uniformOfFintype (BitString (outLen n))).map fun y =>
            cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) true +
          ((cands.filter fun c => tl.contains c.1).length : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
        rw [PMF.bind_apply, PMF.map_apply]
        have hterm : ∀ y : BitString (outLen n),
            (PMF.uniformOfFintype (BitString (outLen n)) y) *
              (((OracleComp.interpret
                (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
                  (fun req => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
                (tl.mapM fun z => List.take (outLen n) <$> ProbOracleComp.query
                  (spec := fun _ : Unit × List Bool => List Bool) ((), z))).run
                  (Function.update cache (BitString.ofList (inLen n) x) (some y))).map fun res =>
                (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) ||
                (tl.zip res.1).any fun pair =>
                  cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2)) true ≤
            (if true = (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) then
              PMF.uniformOfFintype (BitString (outLen n)) y else 0) +
            (PMF.uniformOfFintype (BitString (outLen n)) y) *
              (((cands.filter fun c => tl.contains c.1).length : ℝ≥0∞) /
                (2 ^ outLen n : ℝ≥0∞)) := by
          intro y
          by_cases hhit : (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) = true
          · simp only [hhit, Bool.true_or, ↓reduceIte]
            calc PMF.uniformOfFintype (BitString (outLen n)) y * _
                ≤ PMF.uniformOfFintype (BitString (outLen n)) y * 1 :=
                  mul_le_mul_right (PMF.coe_le_one _ true) _
              _ = PMF.uniformOfFintype (BitString (outLen n)) y := mul_one _
              _ ≤ _ := le_self_add
          · have hhitF : (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) = false :=
              Bool.eq_false_iff.mpr hhit
            simp only [hhitF, Bool.false_or, Bool.true_eq_false, ↓reduceIte, zero_add]
            refine mul_le_mul_right ?_ _
            refine ih (Function.update cache (BitString.ofList (inLen n) x) (some y))
              hnodupTl fun z hz => ?_
            have hzFresh := hfresh z (List.mem_cons_of_mem _ hz)
            refine ⟨hzFresh.1, ?_⟩
            have hne : BitString.ofList (inLen n) z ≠ BitString.ofList (inLen n) x := by
              intro heq
              have h1 := congrArg List.ofFn heq
              rw [BitString.ofFn_ofList hzFresh.1, BitString.ofFn_ofList hxFresh.1] at h1
              exact hxNotMem (h1 ▸ hz)
            rw [Function.update_of_ne hne, hzFresh.2]
        calc ∑' y, _
            ≤ ∑' y, ((if true = (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) then
                PMF.uniformOfFintype (BitString (outLen n)) y else 0) +
              (PMF.uniformOfFintype (BitString (outLen n)) y) *
                (((cands.filter fun c => tl.contains c.1).length : ℝ≥0∞) /
                  (2 ^ outLen n : ℝ≥0∞))) :=
              tsum_le_tsum hterm
          _ = (∑' y, if true = (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) then
                PMF.uniformOfFintype (BitString (outLen n)) y else 0) +
              (∑' y, PMF.uniformOfFintype (BitString (outLen n)) y) *
                (((cands.filter fun c => tl.contains c.1).length : ℝ≥0∞) /
                  (2 ^ outLen n : ℝ≥0∞)) := by
              rw [tsum_add, ENNReal.tsum_mul_right]
          _ = _ := by
              rw [PMF.tsum_coe, one_mul]
              congr 1
              exact tsum_congr fun y => by
                by_cases h : (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) = true <;>
                  simp [h]
      have hhitLe :
          ((PMF.uniformOfFintype (BitString (outLen n))).map fun y =>
            cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) true ≤
          ((cands.filter fun c => c.1 == x).length : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
        have heqFn : (fun y : BitString (outLen n) =>
            cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) =
            (fun y : BitString (outLen n) =>
              ((cands.filter fun c => c.1 == x).map Prod.snd).any fun t => t == List.ofFn y) := by
          funext y
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          constructor
          · rintro ⟨c, hc, hcond⟩
            simp only [Bool.and_eq_true] at hcond
            exact ⟨c.2, List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hcond.1⟩, rfl⟩, hcond.2⟩
          · rintro ⟨t, ht, hteq⟩
            rcases List.mem_map.mp ht with ⟨c, hc, rfl⟩
            rcases List.mem_filter.mp hc with ⟨hcm, hcx⟩
            exact ⟨c, hcm, by simp [hcx, hteq]⟩
        rw [heqFn]
        simpa only [List.length_map] using
          eval_uniform_hit_le (outLen n) ((cands.filter fun c => c.1 == x).map Prod.snd)
      have hbodyEq :
          ((PMF.uniformOfFintype (BitString (outLen n))).bind fun y =>
            ((OracleComp.interpret
              (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
                (fun req => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
              (tl.mapM fun z => List.take (outLen n) <$> ProbOracleComp.query
                (spec := fun _ : Unit × List Bool => List Bool) ((), z))).run
                (Function.update cache (BitString.ofList (inLen n) x) (some y))).bind fun res =>
              PMF.pure ((cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) ||
                (tl.zip res.1).any fun pair =>
                  cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2))) =
          ((PMF.uniformOfFintype (BitString (outLen n))).bind fun y =>
            ((OracleComp.interpret
              (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
                (fun req => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
              (tl.mapM fun z => List.take (outLen n) <$> ProbOracleComp.query
                (spec := fun _ : Unit × List Bool => List Bool) ((), z))).run
                (Function.update cache (BitString.ofList (inLen n) x) (some y))).map fun res =>
              (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) ||
              (tl.zip res.1).any fun pair =>
                cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2)) := by
        simp [PMF.map, Function.comp_def]
      calc _ = ((PMF.uniformOfFintype (BitString (outLen n))).bind fun y =>
              ((OracleComp.interpret
                (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
                  (fun req => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
                (tl.mapM fun z => List.take (outLen n) <$> ProbOracleComp.query
                  (spec := fun _ : Unit × List Bool => List Bool) ((), z))).run
                  (Function.update cache (BitString.ofList (inLen n) x) (some y))).map fun res =>
                (cands.any fun c => (c.1 == x) && (c.2 == List.ofFn y)) ||
                (tl.zip res.1).any fun pair =>
                  cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2)) true :=
            congrArg (· true) hbodyEq
        _ ≤ _ := hbound
        _ ≤ ((cands.filter fun c => c.1 == x).length : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) +
            ((cands.filter fun c => tl.contains c.1).length : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) :=
          add_le_add_left hhitLe _
        _ = ((cands.filter fun c => (x :: tl).contains c.1).length : ℝ≥0∞) /
              (2 ^ outLen n : ℝ≥0∞) := by
          rw [← ENNReal.add_div, ← Nat.cast_add, filter_contains_cons_length cands x tl hxNotMem]

private def OptALazyInv (inLen outLen : ℕ → ℕ) (n : ℕ) (didStar : List Bool)
    (reg : RegistryState) (cands : List (List Bool × List Bool))
    (cache : RandomOracle.Cache (fun _ : BitString (inLen n) => BitString (outLen n))) : Prop :=
  (∃ old, registryLookup reg didStar = some old ∧ old.tombstoned = false ∧
    ∀ x : BitString (inLen n), cache x ≠ none →
      ∃ cid v com, v ≤ old.ver ∧ (authMessage didStar cid v com).length < inLen n ∧
        List.ofFn x = optAPad (inLen n) (authMessage didStar cid v com)) ∧
  (∀ c ∈ cands, c.1.length = inLen n ∧ cache (BitString.ofList (inLen n) c.1) = none)

private lemma optA_cache_none_of_gt_ver {inLen outLen : ℕ → ℕ} {n : ℕ} {didStar : List Bool}
    {old : RegistryRecord}
    {cache : RandomOracle.Cache (fun _ : BitString (inLen n) => BitString (outLen n))}
    (hcache : ∀ x : BitString (inLen n), cache x ≠ none →
      ∃ cid v com, v ≤ old.ver ∧ (authMessage didStar cid v com).length < inLen n ∧
        List.ofFn x = optAPad (inLen n) (authMessage didStar cid v com))
    {msg : List Bool} (hmsgLen : msg.length < inLen n)
    (hdisj : ∀ cid v com, v ≤ old.ver → msg ≠ authMessage didStar cid v com) :
    cache (BitString.ofList (inLen n) (optAPad (inLen n) msg)) = none := by
  by_contra hne
  obtain ⟨cid, v, com, hv, hlen', heq⟩ := hcache _ hne
  rw [BitString.ofFn_ofList (optAPad_length hmsgLen)] at heq
  exact hdisj cid v com hv (optAPad_injective hmsgLen hlen' heq)

private lemma eval_interpret_sample_pmf_optA {SState α : Type}
    (h : Unit × List Bool → StateT SState PMF (List Bool)) (p : ProbComp α) (s : SState) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) h)
      (ProbOracleComp.sample p)).run s =
    (ProbComp.eval p).map fun a => (a, s) := by
  induction p using OracleComp.induction with
  | pure a => simp [ProbOracleComp.sample, ProbComp.eval_pure]
  | query_bind k cont ih =>
      have hq' : (OracleComp.query k : ProbComp (Fin (k + 1))) = ProbComp.unifFin k := rfl
      have hsample_q : ProbOracleComp.sample (ProbComp.unifFin k) =
          (OracleComp.query (Sum.inl k) : WordOracleComp Unit (Fin (k + 1))) := by
        simp [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute, OracleComp.query,
          bind_pure]
      simp only [PFunctor.FreeM.bind_eq_bind, hq', ProbOracleComp.sample_bind,
        OracleComp.interpret_bind, StateT.run_bind, hsample_q, OracleComp.interpret_query,
        OracleComp.sumHandler, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_unifFin,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x

private lemma mapOptAPrfHandler_inl_false_sec (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool) :
    (mapOptAPrfHandler inLen outLen verCap n didStar (Sum.inl false, arg)).run
      ((cA, cH), (reg, (cands, won))) =
    ProbOracleComp.sample
      ((fun r => (r.1, ((r.2, cH), (reg, (cands, won))))) <$>
        memoize (fun _ => BitString.sampleList n) arg cA) := rfl

private lemma mapOptAPrfHandler_inl_true_sec (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool) :
    (mapOptAPrfHandler inLen outLen verCap n didStar (Sum.inl true, arg)).run
      ((cA, cH), (reg, (cands, won))) =
    ProbOracleComp.sample
      ((fun r => (r.1, ((cA, r.2), (reg, (cands, won))))) <$>
        memoize (fun _ => BitString.sampleList n) arg cH) := rfl

private lemma mapOptAPrfHandler_inr_true_sec (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool) :
    (mapOptAPrfHandler inLen outLen verCap n didStar (Sum.inr true, arg)).run
      ((cA, cH), (reg, (cands, won))) =
    let op := decodeRegistryOp arg
    if op.targetDid == didStar then
      let cands' :=
        if optAIsStructValidWrite (inLen n) didStar reg op then
          (optAPad (inLen n) op.authPayload, op.authProof) :: cands
        else cands
      pure (encBool false, ((cA, cH), (reg, (cands', won))))
    else
      let (acc, reg') := applyRegistryOpCompact (fun _ _ _ => true) reg op
      pure (encBool acc, ((cA, cH), (reg', (cands, won)))) := rfl

private lemma mapOptAPrfHandler_inr_false_sec (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar arg : List Bool) (cA cH : KdfCache) (reg : RegistryState)
    (cands : List (List Bool × List Bool)) (won : Bool) :
    (mapOptAPrfHandler inLen outLen verCap n didStar (Sum.inr false, arg)).run
      ((cA, cH), (reg, (cands, won))) =
    let cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
    match registryLookup reg didStar with
    | some old =>
        if !old.tombstoned && decide (old.ver < 2 + verCap n) then
          let newVer := old.ver + 1
          let msg := authMessage didStar cc.1 newVer cc.2
          if decide (msg.length < inLen n) then
            let padded := optAPad (inLen n) msg
            (fun tag =>
              let hit := cands.any fun c => (c.1 == padded) && (c.2 == tag)
              let cands' := cands.filter fun c => c.1 != padded
              let reg' := registryReplace reg didStar
                (RegistryRecord.mk cc.1 newVer cc.2 old.pkOwner tag false none)
              (encPair encNat encBits (newVer, tag),
                ((cA, cH), (reg', (cands', won || hit))))) <$>
              (List.take (outLen n) <$> ProbOracleComp.query ((), padded))
          else pure (encPair encNat encBits (newVer, []), ((cA, cH), (reg, (cands, won))))
        else pure ([], ((cA, cH), (reg, (cands, won))))
    | none => pure ([], ((cA, cH), (reg, (cands, won)))) := rfl

private noncomputable def optALazyPost (outLen : ℕ → ℕ) (n : ℕ) {α : Type}
    (out : α × OptAPrfState) : WordOracleComp Unit Bool := do
  let cs := out.2.2.2.1
  let w := out.2.2.2.2
  let u := (cs.map Prod.fst).eraseDupsBy (fun a b => a == b)
  let tags ← u.mapM fun x => List.take (outLen n) <$> ProbOracleComp.query ((), x)
  return w || (u.zip tags).any fun pair =>
    cs.any fun c => (c.1 == pair.1) && (c.2 == pair.2)

private lemma interpret_optAPrfHandler_query_bind (inLen outLen verCap : ℕ → ℕ) (n : ℕ)
    (didStar : List Bool) {α : Type}
    (q : ℕ ⊕ ((Bool ⊕ Bool) × List Bool))
    (cont : probOracleSpec (fun _ : (Bool ⊕ Bool) × List Bool => List Bool) q →
      WordOracleComp (Bool ⊕ Bool) α)
    (st : OptAPrfState) :
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mapOptAPrfHandler inLen outLen verCap n didStar))
      (PFunctor.FreeM.bind (OracleComp.query q) cont)).run st =
    ((OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (mapOptAPrfHandler inLen outLen verCap n didStar) q).run st) >>= fun p =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mapOptAPrfHandler inLen outLen verCap n didStar))
        (cont p.1)).run p.2 := by
  rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
    StateT.run_bind]

private lemma eval_runOptAPrfLazyBody_le (inLen outLen verCap : ℕ → ℕ) (n Q : ℕ)
    (didStar : List Bool) {α : Type}
    (prog : WordOracleComp (Bool ⊕ Bool) α) (hq : ProbOracleComp.IsQueryBounded prog Q)
    (cA cH : KdfCache) (reg : RegistryState) (cands : List (List Bool × List Bool)) (won : Bool)
    (cache : RandomOracle.Cache (fun _ : BitString (inLen n) => BitString (outLen n)))
    (hinv : OptALazyInv inLen outLen n didStar reg cands cache) :
    (((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun req => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
      (((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mapOptAPrfHandler inLen outLen verCap n didStar))
        prog).run ((cA, cH), (reg, (cands, won)))) >>= optALazyPost outLen n)).run cache).map
      Prod.fst) true ≤
    if won then 1 else ((cands.length + Q : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
  induction prog using OracleComp.induction generalizing Q cA cH reg cands won cache with
  | pure a =>
      by_cases hw : won = true
      · simp only [hw, ↓reduceIte]; exact PMF.coe_le_one _ true
      · have hwF : won = false := Bool.eq_false_iff.mpr hw
        simp only [hwF, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure, StateT.run_pure,
          pure_bind, optALazyPost, Bool.false_or, OracleComp.interpret_bind, StateT.run_bind,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, pmf_map_pure_sec]
        set u := (cands.map Prod.fst).eraseDupsBy (fun a b => a == b)
        have hnodup : u.Nodup := nodup_eraseDupsBy_beq_sec (cands.map Prod.fst)
        have hfresh : ∀ x ∈ u,
            x.length = inLen n ∧ cache (BitString.ofList (inLen n) x) = none := by
          intro x hx
          have hmem : x ∈ cands.map Prod.fst := mem_eraseDupsBy_beq_sec.mp hx
          rcases List.mem_map.mp hmem with ⟨c, hc, rfl⟩
          exact hinv.2 c hc
        have hfiltEq : cands.filter (fun c => u.contains c.1) = cands := by
          refine List.filter_eq_self.mpr fun c hc => ?_
          exact List.contains_iff_mem.mpr
            (mem_eraseDupsBy_beq_sec.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
        have hpost := eval_optAPostLoop_lazy_le inLen outLen n cands u cache hnodup hfresh
        rw [hfiltEq] at hpost
        have hpost' :
            (((OracleComp.interpret
              (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
                (fun req => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
              (u.mapM fun x => List.take (outLen n) <$> ProbOracleComp.query
                (spec := fun _ : Unit × List Bool => List Bool) ((), x))).run cache).bind
              fun res => PMF.pure ((u.zip res.1).any fun pair =>
                cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2))) true ≤
            ((cands.length : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
          simpa only [PMF.map, Function.comp_def] using hpost
        exact hpost'.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.le_add_right _ Q)) _)
  | query_bind q cont ih =>
      by_cases hw : won = true
      · simp only [hw, ↓reduceIte]; exact PMF.coe_le_one _ true
      · have hwF : won = false := Bool.eq_false_iff.mpr hw
        subst hwF
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hql := OracleComp.IsCostBounded.liftBind_iff.mp hq
        cases q with
        | inl k =>
            have hqk : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q := fun x => by
              simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
            rw [interpret_optAPrfHandler_query_bind]
            dsimp only [OracleComp.sumHandler]
            simp only [StateT.run_lift, bind_assoc, pure_bind]
            rw [OracleComp.interpret_bind, StateT.run_bind,
              eval_interpret_sample_pmf_optA, ProbComp.eval_unifFin]
            simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
            rw [PMF.bind_apply]
            calc ∑' x, ProbComp.unifOracle k x * _
                ≤ ∑' x, ProbComp.unifOracle k x *
                    (((cands.length + Q : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞)) := by
                  refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
                  simpa only [Bool.false_eq_true, ↓reduceIte] using
                    ih x Q (hqk x) cA cH reg cands false cache hinv
              _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        | inr req =>
            rcases Q with _ | Q'
            · exact False.elim (by simpa using hql.1)
            have hqr : ∀ x, ProbOracleComp.IsQueryBounded (cont x) Q' := fun x => by
              simpa [ProbOracleComp.IsQueryBounded] using hql.2 x
            rcases req with ⟨ch, arg⟩
            cases ch with
            | inl kdfCh =>
                cases kdfCh with
                | false =>
                    rw [interpret_optAPrfHandler_query_bind]
                    dsimp only [OracleComp.sumHandler]
                    rw [mapOptAPrfHandler_inl_false_sec, bind_assoc, OracleComp.interpret_bind,
                      StateT.run_bind, eval_interpret_sample_pmf_optA, ProbComp.eval_map]
                    simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                      Function.comp_def]
                    rw [PMF.bind_apply]
                    calc ∑' r, _ * _
                        ≤ ∑' r,
                            (ProbComp.eval (memoize (fun _ => BitString.sampleList n) arg cA) r) *
                            (((cands.length + Q' : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞)) := by
                          refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
                          simpa only [Bool.false_eq_true, ↓reduceIte] using
                            ih r.1 Q' (hqr r.1) r.2 cH reg cands false cache hinv
                      _ = ((cands.length + Q' : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
                          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                      _ ≤ _ := ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
                | true =>
                    rw [interpret_optAPrfHandler_query_bind]
                    dsimp only [OracleComp.sumHandler]
                    rw [mapOptAPrfHandler_inl_true_sec, bind_assoc, OracleComp.interpret_bind,
                      StateT.run_bind, eval_interpret_sample_pmf_optA, ProbComp.eval_map]
                    simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                      Function.comp_def]
                    rw [PMF.bind_apply]
                    calc ∑' r, _ * _
                        ≤ ∑' r,
                            (ProbComp.eval (memoize (fun _ => BitString.sampleList n) arg cH) r) *
                            (((cands.length + Q' : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞)) := by
                          refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
                          simpa only [Bool.false_eq_true, ↓reduceIte] using
                            ih r.1 Q' (hqr r.1) cA r.2 reg cands false cache hinv
                      _ = ((cands.length + Q' : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
                          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                      _ ≤ _ := ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
            | inr regCh =>
                cases regCh with
                | true =>
                    rw [interpret_optAPrfHandler_query_bind]
                    dsimp only [OracleComp.sumHandler]
                    rw [mapOptAPrfHandler_inr_true_sec, bind_assoc]
                    set op := decodeRegistryOp arg
                    by_cases htEq : (op.targetDid == didStar) = true
                    · simp only [htEq, ↓reduceIte]
                      by_cases hval : optAIsStructValidWrite (inLen n) didStar reg op = true
                      · simp only [hval, ↓reduceIte, pure_bind]
                        have hinv' : OptALazyInv inLen outLen n didStar reg
                            ((optAPad (inLen n) op.authPayload, op.authProof) :: cands) cache := by
                          refine ⟨hinv.1, fun c hc => ?_⟩
                          rcases List.mem_cons.mp hc with rfl | hc'
                          · rcases hinv.1 with ⟨old, hlook, _, hcache⟩
                            have hltp : op.authPayload.length < inLen n := by
                              simp only [optAIsStructValidWrite_eq, Bool.and_eq_true,
                                decide_eq_true_eq] at hval
                              exact hval.1.2
                            refine ⟨optAPad_length hltp, optA_cache_none_of_gt_ver hcache hltp ?_⟩
                            intro cid v com hv heq
                            simp only [optAIsStructValidWrite_eq, hlook, Bool.and_eq_true] at hval
                            cases hop : op with
                            | create _ _ _ _ _ => rw [hop] at hval; simp at hval
                            | update d c ver m a =>
                                rw [hop] at hval heq
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
                                rw [RegistryOp.authPayload_update] at heq
                                have hveq := (authMessage_injective heq).2.2.1
                                omega
                            | delete d ver rd a =>
                                rw [hop] at heq
                                rw [RegistryOp.authPayload_delete] at heq
                                exact authMessage_ne_deleteMessage didStar cid com d v ver rd
                                  heq.symm
                          · exact hinv.2 c hc'
                        have hstep := ih (encBool false) Q' (hqr _) cA cH reg _ false cache hinv'
                        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hstep
                        exact hstep.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
                      · simp only [Bool.eq_false_iff.mpr hval, Bool.false_eq_true, ↓reduceIte,
                          pure_bind]
                        have hstep := ih (encBool false) Q' (hqr _) cA cH reg cands false cache hinv
                        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                        exact hstep.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
                    · have htd : op.targetDid ≠ didStar := beq_eq_false_iff_ne.mp
                        (Bool.eq_false_iff.mpr htEq)
                      simp only [Bool.eq_false_iff.mpr htEq, Bool.false_eq_true, ↓reduceIte,
                        pure_bind]
                      have hinv' : OptALazyInv inLen outLen n didStar
                          (applyRegistryOpCompact (fun _ _ _ => true) reg op).2 cands cache := by
                        refine ⟨?_, hinv.2⟩
                        rcases hinv.1 with ⟨old, hlook, htomb, hcache⟩
                        have hrefl : RegObsEq reg reg := by
                          intro d; cases registryLookup reg d <;> simp [recObsEq_refl]
                        obtain ⟨_, hobs1⟩ :=
                          applyRegistryOp_obsEq (fun _ _ _ => true) hrefl op
                        have hpres := registryLookup_applyRegistryOp_of_ne (fun _ _ _ => true) reg
                          op htd
                        have hlook1 : registryLookup
                            (applyRegistryOp (fun _ _ _ => true) reg op).2 didStar = some old :=
                          hpres.trans hlook
                        have hlook2 := hobs1 didStar
                        rw [hlook1] at hlook2
                        cases h2 : registryLookup
                            (applyRegistryOpCompact (fun _ _ _ => true) reg op).2 didStar with
                        | none => rw [h2] at hlook2; cases hlook2
                        | some old₂ =>
                            rw [h2] at hlook2
                            rcases hlook2 with ⟨_, hvEq, _, _, htEq'⟩
                            exact ⟨old₂, rfl, htEq' ▸ htomb, fun x hx => by
                              rcases hcache x hx with ⟨cid, v, com, hv, hlt, heq⟩
                              exact ⟨cid, v, com, hvEq ▸ hv, hlt, heq⟩⟩
                      have hstep := ih
                        (encBool (applyRegistryOpCompact (fun _ _ _ => true) reg op).1)
                        Q' (hqr _) cA cH _ cands false cache hinv'
                      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                      exact hstep.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
                | false =>
                    rcases hinv.1 with ⟨old, hlook, htomb, hcache⟩
                    rw [interpret_optAPrfHandler_query_bind]
                    dsimp only [OracleComp.sumHandler]
                    rw [mapOptAPrfHandler_inr_false_sec, hlook, bind_assoc]
                    dsimp only
                    by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap n)) = true
                    · simp only [hok, ↓reduceIte]
                      set cc := (Decoder.pair Decoder.bits Decoder.bits).decode arg
                      set newVer := old.ver + 1
                      set msg := authMessage didStar cc.1 newVer cc.2
                      by_cases hltm : msg.length < inLen n
                      · set padded := optAPad (inLen n) msg
                        have hpadLen : padded.length = inLen n := optAPad_length hltm
                        have hnone : cache (BitString.ofList (inLen n) padded) = none :=
                          optA_cache_none_of_gt_ver hcache hltm fun cid v com hv heq => by
                            have hveq := (authMessage_injective heq).2.2.1; omega
                        have hlazy := lazyRandomFunctionOracle_of_none (inLen n) (outLen n)
                          padded cache hpadLen hnone
                        simp only [hltm, decide_true, ↓reduceIte, Bool.false_or,
                          map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
                          ProbOracleComp.query]
                        rw [OracleComp.interpret_bind, OracleComp.interpret_query]
                        dsimp only [OracleComp.sumHandler]
                        rw [StateT.run_bind, hlazy]
                        simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
                          Function.comp_def]
                        have htakeY : ∀ y : BitString (outLen n),
                            List.take (outLen n) (List.ofFn y) = List.ofFn y := fun y =>
                          List.take_of_length_le (by simp)
                        simp_rw [htakeY]
                        rw [PMF.bind_apply]
                        set candsHit := cands.filter fun c => c.1 == padded
                        set candsRem := cands.filter fun c => c.1 != padded
                        have hsumLen : candsHit.length + candsRem.length = cands.length := by
                          dsimp only [candsHit, candsRem]
                          generalize cands = cs
                          induction cs with
                          | nil => simp
                          | cons c rest ihC =>
                              simp only [List.filter_cons]
                              by_cases hc : c.1 = padded <;> simp [hc] <;> omega
                        have hhitLe :
                            (∑' y : BitString (outLen n),
                              if true = (cands.any fun c =>
                                  (c.1 == padded) && (c.2 == List.ofFn y)) then
                                PMF.uniformOfFintype (BitString (outLen n)) y else 0) ≤
                            (candsHit.length : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
                          have h1 : (∑' y : BitString (outLen n),
                              if true = (cands.any fun c =>
                                  (c.1 == padded) && (c.2 == List.ofFn y)) then
                                PMF.uniformOfFintype (BitString (outLen n)) y else 0) =
                              ((PMF.uniformOfFintype (BitString (outLen n))).map fun y =>
                                (candsHit.map Prod.snd).any fun t => t == List.ofFn y) true := by
                            rw [PMF.map_apply]
                            congr 1; funext y
                            have heqB :
                                (cands.any fun c => (c.1 == padded) && (c.2 == List.ofFn y)) =
                                ((candsHit.map Prod.snd).any fun t => t == List.ofFn y) := by
                              rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
                              constructor
                              · rintro ⟨c, hc, hcond⟩
                                simp only [Bool.and_eq_true] at hcond
                                exact ⟨c.2, List.mem_map.mpr
                                  ⟨c, List.mem_filter.mpr ⟨hc, hcond.1⟩, rfl⟩, hcond.2⟩
                              · rintro ⟨t, ht, hteq⟩
                                rcases List.mem_map.mp ht with ⟨c, hc, rfl⟩
                                rcases List.mem_filter.mp hc with ⟨hcm, hcx⟩
                                exact ⟨c, hcm, by simp [hcx, hteq]⟩
                            by_cases h :
                                ((candsHit.map Prod.snd).any fun t => t == List.ofFn y) = true <;>
                              simp [heqB, h]
                          rw [h1]
                          simpa only [List.length_map] using
                            eval_uniform_hit_le (outLen n) (candsHit.map Prod.snd)
                        calc ∑' y, _
                            ≤ ∑' y, ((if true = (cands.any fun c =>
                                  (c.1 == padded) && (c.2 == List.ofFn y)) then
                                PMF.uniformOfFintype (BitString (outLen n)) y else 0) +
                              PMF.uniformOfFintype (BitString (outLen n)) y *
                                (((candsRem.length + Q' : ℕ) : ℝ≥0∞) /
                                  (2 ^ outLen n : ℝ≥0∞))) := by
                              refine tsum_le_tsum fun y => ?_
                              by_cases hhit : (cands.any fun c =>
                                  (c.1 == padded) && (c.2 == List.ofFn y)) = true
                              · simp only [hhit, ↓reduceIte]
                                calc PMF.uniformOfFintype (BitString (outLen n)) y * _
                                    ≤ PMF.uniformOfFintype (BitString (outLen n)) y * 1 :=
                                      mul_le_mul_right (PMF.coe_le_one _ true) _
                                  _ = PMF.uniformOfFintype (BitString (outLen n)) y := mul_one _
                                  _ ≤ _ := le_self_add
                              · have hhitF : (cands.any fun c =>
                                    (c.1 == padded) && (c.2 == List.ofFn y)) = false :=
                                  Bool.eq_false_iff.mpr hhit
                                simp only [hhitF, Bool.true_eq_false, ↓reduceIte, zero_add]
                                refine mul_le_mul_right ?_ _
                                set reg' := registryReplace reg didStar
                                  (RegistryRecord.mk cc.1 newVer cc.2 old.pkOwner
                                    (List.ofFn y) false none)
                                set cache' := Function.update cache
                                  (BitString.ofList (inLen n) padded) (some y)
                                have hinv' :
                                    OptALazyInv inLen outLen n didStar reg' candsRem cache' := by
                                  refine ⟨⟨_, by
                                      rw [registryLookup_registryReplace_eq,
                                        registryLookup_registrySet_self],
                                    rfl, fun x hx => ?_⟩, fun c hc => ?_⟩
                                  · by_cases hxe : x = BitString.ofList (inLen n) padded
                                    · subst hxe
                                      exact ⟨cc.1, newVer, cc.2, le_rfl, hltm,
                                        BitString.ofFn_ofList hpadLen⟩
                                    · dsimp only [cache'] at hx
                                      rw [Function.update_of_ne hxe] at hx
                                      rcases hcache x hx with ⟨cid, v, com, hv, hlt, heq⟩
                                      exact ⟨cid, v, com, by dsimp only [newVer]; omega, hlt, heq⟩
                                  · rcases List.mem_filter.mp hc with ⟨hcm, hcne⟩
                                    have hcf := hinv.2 c hcm
                                    refine ⟨hcf.1, ?_⟩
                                    have hne : BitString.ofList (inLen n) c.1 ≠
                                        BitString.ofList (inLen n) padded := by
                                      intro heq
                                      have h1 := congrArg List.ofFn heq
                                      rw [BitString.ofFn_ofList hcf.1,
                                        BitString.ofFn_ofList hpadLen] at h1
                                      simp [h1] at hcne
                                    dsimp only [cache']
                                    rw [Function.update_of_ne hne, hcf.2]
                                simpa only [Bool.false_eq_true, ↓reduceIte] using
                                  ih (encPair encNat encBits (newVer, List.ofFn y)) Q' (hqr _)
                                    cA cH reg' candsRem false cache' hinv'
                          _ = (∑' y, if true = (cands.any fun c =>
                                  (c.1 == padded) && (c.2 == List.ofFn y)) then
                                PMF.uniformOfFintype (BitString (outLen n)) y else 0) +
                              (((candsRem.length + Q' : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞)) := by
                              rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                          _ ≤ (candsHit.length : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) +
                              ((candsRem.length + Q' : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) :=
                              add_le_add_left hhitLe _
                          _ ≤ ((cands.length + (Q' + 1) : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
                              rw [← ENNReal.add_div, ← Nat.cast_add]
                              exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
                      · simp only [hltm, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
                        have hstep := ih (encPair encNat encBits (newVer, [])) Q' (hqr _)
                          cA cH reg cands false cache hinv
                        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                        exact hstep.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
                    · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte,
                        pure_bind]
                      have hstep := ih [] Q' (hqr _) cA cH reg cands false cache hinv
                      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                      exact hstep.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)

private lemma succProbability_le_advantage_add_optA (p q : PMF Bool) :
    Game.succProbability p ≤ Game.advantage p q + Game.succProbability q := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Game.coe_advantage]
  linarith [le_abs_self ((Game.succProbability p : ℝ) - Game.succProbability q)]

private lemma succProbability_prfIdealGame_mapOptAToPrfDistinguisher_le
    (inLen outLen verCap : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) (n Q : ℕ)
    (hq : ∀ kIdx initTag, kIdx.length = n → initTag.length ≤ outLen n →
      ProbOracleComp.IsQueryBounded
        (A n (encOptAView (didFromKey inLen hmac ctxDid normId n kIdx,
          initCid n, initCommit n, initTag))) Q) :
    Game.succProbability (ProbComp.eval (prfIdealGame inLen outLen
      (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n)) ≤
    (Q : ℝ≥0) / (2 : ℝ≥0) ^ outLen n := by
  have hle :
      (ProbComp.eval (prfIdealGame inLen outLen
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n))
        true ≤ ((Q : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞) := by
    rw [prfIdealGame_eq_lazy, mapOptAToPrfDistinguisher_eq]
    rw [OracleComp.interpret_bind, StateT.run_bind, eval_interpret_sample_pmf_optA,
      BitString.eval_sampleList]
    simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_apply]
    calc ∑' kIdx, BitString.uniformList n kIdx * _
        ≤ ∑' kIdx, BitString.uniformList n kIdx * (((Q : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞)) := by
          refine tsum_le_tsum fun kIdx => ?_
          by_cases hk : BitString.uniformList n kIdx = 0
          · simp [hk]
          · refine mul_le_mul_right ?_ _
            have hkLen : kIdx.length = n :=
              BitString.length_of_mem_support_uniformList (by rw [PMF.mem_support_iff]; exact hk)
            set did := didFromKey inLen hmac ctxDid normId n kIdx
            set m₁ := authMessage did (initCid n) 1 (initCommit n)
            let rec₀ : RegistryRecord :=
              { cid := initCid n, ver := 1, commit := initCommit n, pkOwner := [], auth := [],
                tombstoned := false, redirect := none }
            have hrec₀ : registryLookup (mapOptAInitReg did (initCid n) (initCommit n)) did =
                some rec₀ := by
              simp [mapOptAInitReg_eq, registryLookup_registrySet_self, rec₀]
            by_cases hlt1 : m₁.length < inLen n
            · have hpad1 := optAPad_length hlt1
              have hlazy1 := lazyRandomFunctionOracle_of_none (inLen n) (outLen n)
                (optAPad (inLen n) m₁) (fun _ => none) hpad1 rfl
              simp only [hlt1, decide_true, ↓reduceIte, ProbOracleComp.query]
              rw [OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_query]
              dsimp only [OracleComp.sumHandler]
              rw [StateT.run_bind, StateT.run_map, hlazy1]
              simp only [pmf_fmap_eq_map, PMF.map_comp, PMF.monad_bind_eq_bind, PMF.map_bind,
                PMF.bind_map, Function.comp_def]
              rw [PMF.bind_apply]
              calc ∑' y, PMF.uniformOfFintype (BitString (outLen n)) y * _
                  ≤ ∑' y, PMF.uniformOfFintype (BitString (outLen n)) y *
                      (((Q : ℕ) : ℝ≥0∞) / (2 ^ outLen n : ℝ≥0∞)) := by
                    refine tsum_le_tsum fun y => mul_le_mul_right ?_ _
                    have hinv0 : OptALazyInv inLen outLen n did
                        (mapOptAInitReg did (initCid n) (initCommit n)) []
                        (Function.update (fun _ => none)
                          (BitString.ofList (inLen n) (optAPad (inLen n) m₁)) (some y)) := by
                      refine ⟨⟨rec₀, hrec₀, rfl, fun x hx => ?_⟩, fun _ hc => nomatch hc⟩
                      by_cases hxe : x = BitString.ofList (inLen n) (optAPad (inLen n) m₁)
                      · subst hxe
                        exact ⟨initCid n, 1, initCommit n, le_rfl, hlt1,
                          BitString.ofFn_ofList hpad1⟩
                      · rw [Function.update_of_ne hxe] at hx; exact absurd rfl hx
                    have hq0 := hq kIdx (List.take (outLen n) (List.ofFn y)) hkLen
                      (List.length_take_le _ _)
                    have hmain := eval_runOptAPrfLazyBody_le inLen outLen verCap n Q did _ hq0 [] []
                      (mapOptAInitReg did (initCid n) (initCommit n)) [] false _ hinv0
                    simp only [List.length_nil, zero_add, Bool.false_eq_true, ↓reduceIte] at hmain
                    exact hmain
                _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind,
                StateT.run_pure]
              simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
              have hinv0 : OptALazyInv inLen outLen n did
                  (mapOptAInitReg did (initCid n) (initCommit n)) [] (fun _ => none) :=
                ⟨⟨rec₀, hrec₀, rfl, fun _ hx => absurd rfl hx⟩, fun _ hc => nomatch hc⟩
              have hq0 := hq kIdx [] hkLen (by simp)
              have hmain := eval_runOptAPrfLazyBody_le inLen outLen verCap n Q did _ hq0 [] []
                (mapOptAInitReg did (initCid n) (initCommit n)) [] false (fun _ => none) hinv0
              simp only [List.length_nil, zero_add, Bool.false_eq_true, ↓reduceIte] at hmain
              exact hmain
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [← ENNReal.coe_le_coe]
  simp only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_div (pow_ne_zero (outLen n) two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  exact hle

/-! ### Main Option A Mapping Integrity Theorems (Remark 3) -/

/-- **Remark 3 — Finite-Security Option A Mapping Integrity (`main.tex:714-720`)**.
With passphrase-derived `(K_idx, K_reg)` and sound HMAC verification under `K_reg`, every
`Q`-query adversary `A` has mapping-integrity advantage bounded by the PRF distinguishing
advantage of `mapOptAToPrfDistinguisher`, the Argon2id inversion advantage of
`mapOptAToArgonInverter`, and the statistical collision/guessing terms
`Q / 2^n + Q / 2^(outLen n)`. -/
theorem remark_option_a_mapping_integrity
    (inLen outLen verCap : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (hLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length)
    (A : MapDAdversary) (n Q : ℕ) (hQcap : Q ≤ verCap n)
    (hq : ∀ kIdx initTag, kIdx.length = n → initTag.length ≤ outLen n →
      ProbOracleComp.IsQueryBounded
        (A n (encOptAView (didFromKey inLen hmac ctxDid normId n kIdx,
          initCid n, initCommit n, initTag))) Q) :
    mapOptAAdvantage inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n ≤
    Game.advantage
      (ProbComp.eval (prfRealGame inLen hmac
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n))
      (ProbComp.eval (prfIdealGame inLen outLen
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A)
        n)) +
    argon2idOwAdvantage passphraseDist saltLookup paramsLookup
      (mapOptAToArgonInverter inLen hmac verCap saltLookup paramsLookup
        ctxDid normId initCid initCommit A) n +
    (Q : ℝ≥0) / (2 : ℝ≥0) ^ n + (Q : ℝ≥0) / (2 : ℝ≥0) ^ outLen n := by
  have hqProg : ∀ kIdx kReg, kIdx.length = n → kReg.length = n →
      ProbOracleComp.IsQueryBounded
        (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg) Q := by
    intro kIdx kReg hkIdx hkReg
    refine hq kIdx _ hkIdx ?_
    rw [optATag_eq]
    dsimp only [prfOracle]
    split_ifs with hlt hpad
    · rw [← hkReg]; exact le_of_eq (hLen kReg _ (by rwa [hkReg]))
    · simp
    · simp
  let extra (kIdx kReg : List Bool) :=
    mapOptAStoppedHandler inLen hmac verCap n (didFromKey inLen hmac ctxDid normId n kIdx) kReg
  let prog (kIdx kReg : List Bool) : WordOracleComp (Bool ⊕ Bool) Unit :=
    if (kIdx.length == n) && (kReg.length == n) then
      mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg
    else pure ()
  let e0 (kIdx _kReg : List Bool) : MapState :=
    (mapOptAInitReg (didFromKey inLen hmac ctxDid normId n kIdx) (initCid n) (initCommit n), none)
  have hqGuarded : ∀ kIdx kReg, ProbOracleComp.IsQueryBounded (prog kIdx kReg) Q := by
    intro kIdx kReg
    dsimp only [prog]
    split_ifs with hlen
    · simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      exact hqProg kIdx kReg hlen.1 hlen.2
    · exact OracleComp.IsCostBounded.pure () Q
  have hdec := kdf_decoupling_advantage_le n Q passphraseDist saltLookup paramsLookup
    extra prog e0 (fun _ _ r => r.2.2.isSome) hqGuarded
  dsimp only at hdec
  have hreal_eq_raw := eval_mapOptAGame_eq_stopped inLen verCap hmac passphraseDist saltLookup
    paramsLookup ctxDid normId initCid initCommit A n Q hQcap hqProg
  have hreal_eq :
      ProbComp.eval (mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId initCid initCommit A n) =
      ProbComp.eval (do
        let passphrase ← passphraseDist n
        let kLookup ← BitString.sampleList n
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg)
          [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]
          (hkdfTargetCache kLookup kIdx kReg) (e0 kIdx kReg)
        return res.2.2.2.2.isSome) := by
    rw [hreal_eq_raw]
    simp only [ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
    have h1 := BitString.length_of_mem_support_uniformList hkIdx
    have h2 := BitString.length_of_mem_support_uniformList hkReg
    simp [prog, extra, e0, h1, h2]
  have hmon_eq :
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup
        (fun _ targetKey => do
          let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
          let kReg ← ProbOracleComp.sample (BitString.sampleList n)
          runKdfMonitor n (saltLookup n) (paramsLookup n) targetKey
            (extra kIdx kReg) (prog kIdx kReg) (e0 kIdx kReg)) n =
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup
        (mapOptAToArgonInverter inLen hmac verCap saltLookup paramsLookup
          ctxDid normId initCid initCommit A) n := by
    rw [argon2idOwAdvantage_eq, argon2idOwAdvantage_eq]
    congr 1
    simp only [argon2idInversionGame_eq, mapOptAToArgonInverter_eq, runKdfMonitor_eq,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_lift, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun passphrase _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun targetKey htKey => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
    have hkIdxLen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
    have hkRegLen : kReg.length = n := BitString.length_of_mem_support_uniformList hkReg
    have htLen : targetKey.length = n := BitString.length_of_mem_support_uniformList htKey
    simp only [prog, hkIdxLen, hkRegLen, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hrun := runMapOptAMonitor_eq_runKdfMonitor inLen verCap hmac n (saltLookup n)
      (paramsLookup n) targetKey (didFromKey inLen hmac ctxDid normId n kIdx) kReg
      (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg) none [] (e0 kIdx kReg)
      [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), targetKey)]
      (by intro e he; simp only [List.mem_singleton] at he; rw [he]; exact htLen)
    have hbind := congrArg (fun ν => ν.bind fun out =>
      (ProbComp.eval (memoize (fun _ => BitString.sampleList n)
        (encArgonQuery (out.1, saltLookup n, paramsLookup n)) out.2)).bind
        fun check => PMF.pure (check.1 == targetKey)) hrun.symm
    simpa only [extra, e0, mapOptAProg_eq, PMF.bind_map, Function.comp_def] using hbind
  set decoupledGame : ProbComp Bool := do
    let kIdx ← BitString.sampleList n
    let kReg ← BitString.sampleList n
    let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
    return res.2.2.2.2.isSome
  have hdec_eq_unguarded :
      ProbComp.eval decoupledGame =
      ProbComp.eval (do
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let did := didFromKey inLen hmac ctxDid normId n kIdx
        let res ← runKdf n (mapOptAStoppedHandler inLen hmac verCap n did kReg)
          (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg)
          [] [] (mapOptAInitReg did (initCid n) (initCommit n), none)
        return res.2.2.2.2.isSome) := by
    simp only [decoupledGame, ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
    have h1 := BitString.length_of_mem_support_uniformList hkIdx
    have h2 := BitString.length_of_mem_support_uniformList hkReg
    simp [prog, extra, e0, h1, h2]
  have hdec_le_real :
      Game.succProbability (ProbComp.eval decoupledGame) ≤
      Game.succProbability (ProbComp.eval (prfRealGame inLen hmac
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A)
        n)) := by
    rw [hdec_eq_unguarded]
    exact decoupledOptA_le_prfRealGame inLen outLen verCap hmac ctxDid normId
      initCid initCommit hLen A n
  have hideal_le := succProbability_prfIdealGame_mapOptAToPrfDistinguisher_le
    inLen outLen verCap hmac ctxDid normId initCid initCommit A n Q hq
  have hreal_le_prf := succProbability_le_advantage_add_optA
    (ProbComp.eval (prfRealGame inLen hmac
      (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n))
    (ProbComp.eval (prfIdealGame inLen outLen
      (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n))
  have hdiff := succProbability_le_advantage_add_optA
    (ProbComp.eval (mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n))
    (ProbComp.eval decoupledGame)
  rw [← hreal_eq, hmon_eq] at hdec
  rw [mapOptAAdvantage_eq]
  calc Game.succProbability (ProbComp.eval (mapOptAGame inLen hmac passphraseDist saltLookup
        paramsLookup ctxDid normId initCid initCommit A n))
      ≤ Game.advantage (ProbComp.eval (mapOptAGame inLen hmac passphraseDist saltLookup
          paramsLookup ctxDid normId initCid initCommit A n))
          (ProbComp.eval decoupledGame) +
        Game.succProbability (ProbComp.eval decoupledGame) := hdiff
    _ ≤ (argon2idOwAdvantage passphraseDist saltLookup paramsLookup
          (mapOptAToArgonInverter inLen hmac verCap saltLookup paramsLookup
            ctxDid normId initCid initCommit A) n + (Q : ℝ≥0) / 2 ^ n) +
        (Game.advantage (ProbComp.eval (prfRealGame inLen hmac
            (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId
              initCid initCommit A) n))
          (ProbComp.eval (prfIdealGame inLen outLen
            (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId
              initCid initCommit A) n)) +
          (Q : ℝ≥0) / 2 ^ outLen n) :=
        add_le_add hdec (hdec_le_real.trans (hreal_le_prf.trans (add_le_add_right hideal_le _)))
    _ = _ := by ring

/-- **Remark 3 — Min-Entropy Option A Mapping Integrity (`main.tex:714-720`)**.
When the passphrase distribution has min-entropy at least `μ` bits, the Argon2id inversion term
specializes to the explicit guessing bound `Q / 2^μ`. -/
theorem remark_option_a_mapping_integrity_minEntropy
    (inLen outLen verCap : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (hLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length)
    (A : MapDAdversary) (n Q : ℕ) (μ : ℝ)
    (hQcap : Q ≤ verCap n)
    (hq : ∀ kIdx initTag, kIdx.length = n → initTag.length ≤ outLen n →
      ProbOracleComp.IsQueryBounded
        (A n (encOptAView (didFromKey inLen hmac ctxDid normId n kIdx,
          initCid n, initCommit n, initTag))) Q)
    (hμ : μ ≤ Cslib.Probability.PMF.minEntropy (ProbComp.eval (passphraseDist n))) :
    (mapOptAAdvantage inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n : ℝ) ≤
    (Game.advantage
      (ProbComp.eval (prfRealGame inLen hmac
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n))
      (ProbComp.eval (prfIdealGame inLen outLen
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A)
        n)) : ℝ) +
    (Q : ℝ) * (2 : ℝ) ^ (-μ) + (Q : ℝ) / (2 : ℝ) ^ n + (Q : ℝ) / (2 : ℝ) ^ outLen n := by
  have hqProg : ∀ kIdx kReg, kIdx.length = n → kReg.length = n →
      ProbOracleComp.IsQueryBounded
        (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg) Q := by
    intro kIdx kReg hkIdx hkReg
    refine hq kIdx _ hkIdx ?_
    rw [optATag_eq]
    dsimp only [prfOracle]
    split_ifs with hlt hpad
    · rw [← hkReg]; exact le_of_eq (hLen kReg _ (by rwa [hkReg]))
    · simp
    · simp
  let extra (kIdx kReg : List Bool) :=
    mapOptAStoppedHandler inLen hmac verCap n (didFromKey inLen hmac ctxDid normId n kIdx) kReg
  let prog (kIdx kReg : List Bool) : WordOracleComp (Bool ⊕ Bool) Unit :=
    if (kIdx.length == n) && (kReg.length == n) then
      mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg
    else pure ()
  let e0 (kIdx _kReg : List Bool) : MapState :=
    (mapOptAInitReg (didFromKey inLen hmac ctxDid normId n kIdx) (initCid n) (initCommit n), none)
  have hqGuarded : ∀ kIdx kReg, ProbOracleComp.IsQueryBounded (prog kIdx kReg) Q := by
    intro kIdx kReg
    dsimp only [prog]
    split_ifs with hlen
    · simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      exact hqProg kIdx kReg hlen.1 hlen.2
    · exact OracleComp.IsCostBounded.pure () Q
  have hdec := kdf_decoupling_advantage_le_minEntropy n Q passphraseDist saltLookup paramsLookup
    extra prog e0 (fun _ _ r => r.2.2.isSome) hqGuarded hμ
  dsimp only at hdec
  have hreal_eq_raw := eval_mapOptAGame_eq_stopped inLen verCap hmac passphraseDist saltLookup
    paramsLookup ctxDid normId initCid initCommit A n Q hQcap hqProg
  have hreal_eq :
      ProbComp.eval (mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId initCid initCommit A n) =
      ProbComp.eval (do
        let passphrase ← passphraseDist n
        let kLookup ← BitString.sampleList n
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg)
          [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]
          (hkdfTargetCache kLookup kIdx kReg) (e0 kIdx kReg)
        return res.2.2.2.2.isSome) := by
    rw [hreal_eq_raw]
    simp only [ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
    have h1 := BitString.length_of_mem_support_uniformList hkIdx
    have h2 := BitString.length_of_mem_support_uniformList hkReg
    simp [prog, extra, e0, h1, h2]
  set decoupledGame : ProbComp Bool := do
    let kIdx ← BitString.sampleList n
    let kReg ← BitString.sampleList n
    let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
    return res.2.2.2.2.isSome
  have hdec_eq_unguarded :
      ProbComp.eval decoupledGame =
      ProbComp.eval (do
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let did := didFromKey inLen hmac ctxDid normId n kIdx
        let res ← runKdf n (mapOptAStoppedHandler inLen hmac verCap n did kReg)
          (mapOptAProg inLen hmac ctxDid normId initCid initCommit A n kIdx kReg)
          [] [] (mapOptAInitReg did (initCid n) (initCommit n), none)
        return res.2.2.2.2.isSome) := by
    simp only [decoupledGame, ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kReg hkReg => ?_
    have h1 := BitString.length_of_mem_support_uniformList hkIdx
    have h2 := BitString.length_of_mem_support_uniformList hkReg
    simp [prog, extra, e0, h1, h2]
  have hdec_le_real :
      Game.succProbability (ProbComp.eval decoupledGame) ≤
      Game.succProbability (ProbComp.eval (prfRealGame inLen hmac
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A)
        n)) := by
    rw [hdec_eq_unguarded]
    exact decoupledOptA_le_prfRealGame inLen outLen verCap hmac ctxDid normId
      initCid initCommit hLen A n
  have hideal_le := succProbability_prfIdealGame_mapOptAToPrfDistinguisher_le
    inLen outLen verCap hmac ctxDid normId initCid initCommit A n Q hq
  have hreal_le_prf := succProbability_le_advantage_add_optA
    (ProbComp.eval (prfRealGame inLen hmac
      (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n))
    (ProbComp.eval (prfIdealGame inLen outLen
      (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n))
  have hdec_real :
      (Game.succProbability (ProbComp.eval decoupledGame) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (prfRealGame inLen hmac
          (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId
            initCid initCommit A) n))
        (ProbComp.eval (prfIdealGame inLen outLen
          (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId
            initCid initCommit A) n)) : ℝ) +
      (Q : ℝ) / (2 : ℝ) ^ outLen n := by
    exact_mod_cast hdec_le_real.trans (hreal_le_prf.trans (add_le_add_right hideal_le _))
  have hdiff : (mapOptAAdvantage inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A n : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
          ctxDid normId initCid initCommit A n))
        (ProbComp.eval decoupledGame) : ℝ) +
      (Game.succProbability (ProbComp.eval decoupledGame) : ℝ) := by
    exact_mod_cast succProbability_le_advantage_add_optA
      (ProbComp.eval (mapOptAGame inLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId initCid initCommit A n))
      (ProbComp.eval decoupledGame)
  rw [← hreal_eq] at hdec
  linarith

/-- **Remark 3 — Asymptotic Option A Mapping Integrity (`main.tex:714-720`)**.
Under `PseudorandomFunctionOver inLen outLen hmac`, `Argon2idOneWay`, and negligible random-tag
collision probability `1 / 2^(outLen n)`, every uniform strict oracle-PPT adversary playing the
Option A mapping-integrity game has negligible advantage. -/
theorem remark_option_a_mapping_integrity_negligible
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (hPRF : PseudorandomFunctionOver inLen outLen hmac)
    (hOutNeg : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ outLen n)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits)
    (hinitCid : ComputableInPolyTime initCid encUnary encBits)
    (hinitCommit : ComputableInPolyTime initCommit encUnary encBits)
    (hOW : Argon2idOneWay passphraseDist saltLookup paramsLookup)
    {A : MapDAdversary} (hA : IsOraclePPT (encFinEnum Unit) A) :
    Negligible (mapOptAAdvantage inLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId initCid initCommit A) := by
  have houtLen : ComputableInPolyTime outLen encUnary encUnary := hPRF.outLen_polyTime hinLen
  obtain ⟨ca, da, hqA⟩ := hA.query_bounds
  obtain ⟨ch, dh, hlenH⟩ := hPRF.polyTime.polyBounded_length.exists_le
  obtain ⟨cctx, dctx, hlenCtx⟩ := hctx.polyBounded_length.exists_le
  obtain ⟨cnorm, dnorm, hlenNorm⟩ := hnorm.polyBounded_length.exists_le
  obtain ⟨cc, dc, hlenC⟩ := hinitCid.polyBounded_length.exists_le
  obtain ⟨cm, dm, hlenM⟩ := hinitCommit.polyBounded_length.exists_le
  obtain ⟨co, do_, hlenO⟩ := houtLen.polyBounded_length.exists_le
  let dinB (n : ℕ) := 2 * (cctx * (n + 1) ^ dctx) + 1 + cnorm * (n + 1) ^ dnorm
  let dB (n : ℕ) := ch * (2 * n + 1 + dinB n + 1) ^ dh
  let cB (n : ℕ) := cc * (n + 1) ^ dc
  let mB (n : ℕ) := cm * (n + 1) ^ dm
  let oB (n : ℕ) := co * (n + 1) ^ do_
  let viewB (n : ℕ) := 2 * dB n + 2 * cB n + 2 * mB n + oB n + 10
  let verCap (n : ℕ) := ca * (n + viewB n + 2) ^ da
  have hverCapPoly : ComputableInPolyTime verCap encUnary encUnary := by
    dsimp only [verCap, viewB, oB, mB, cB, dB, dinB]; polytime
  have hverCapPB : PolynomiallyBounded verCap := by
    obtain ⟨cq, dq, hqpb⟩ := hverCapPoly.polyBounded_length.exists_le
    refine PolynomiallyBounded.of_forall_le cq dq fun n => ?_
    simpa only [encUnary_apply, List.length_replicate] using hqpb n
  have hDistPPT : IsOraclePPT encBool
      (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) :=
    isOraclePPT_mapOptAToPrfDistinguisher hinLen houtLen hverCapPoly hPRF.polyTime
      hctx hnorm hinitCid hinitCommit hA
  have hInvPPT : IsOraclePPT encBits
      (mapOptAToArgonInverter inLen hmac verCap saltLookup paramsLookup
        ctxDid normId initCid initCommit A) :=
    isOraclePPT_mapOptAToArgonInverter hinLen hverCapPoly hPRF.polyTime hsalt hparams
      hctx hnorm hinitCid hinitCommit hA
  have hPRF_neg : Negligible (fun n => Game.advantage
      (ProbComp.eval (prfRealGame inLen hmac
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) n))
      (ProbComp.eval (prfIdealGame inLen outLen
        (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A)
        n))) :=
    hPRF.secure _ hDistPPT
  have hOW_neg := hOW _ hInvPPT
  have herr_neg : Negligible (fun n => (verCap n : ℝ≥0) / 2 ^ n) :=
    negligible_poly_div_two_pow hverCapPB
  have htag_neg : Negligible (fun n => (verCap n : ℝ≥0) / 2 ^ outLen n) := by
    simpa only [mul_one_div] using hOutNeg.polynomiallyBounded_mul hverCapPB
  have hsum_neg := ((hPRF_neg.add_fun hOW_neg).add_fun herr_neg).add_fun htag_neg
  refine negligible_of_le hsum_neg fun n => ?_
  refine remark_option_a_mapping_integrity inLen outLen verCap hmac passphraseDist saltLookup
    paramsLookup ctxDid normId initCid initCommit hPRF.length_eq A n (verCap n) le_rfl ?_
  intro kIdx initTag hkIdx htagL
  have hq0 := (hqA n (encOptAView (didFromKey inLen hmac ctxDid normId n kIdx,
    initCid n, initCommit n, initTag))).1
  have hctxL : (ctxDid n).length ≤ cctx * (n + 1) ^ dctx := by
    simpa [encUnary_apply, List.length_replicate, encBits_apply] using hlenCtx n
  have hnormL : (normId n).length ≤ cnorm * (n + 1) ^ dnorm := by
    simpa [encUnary_apply, List.length_replicate, encBits_apply] using hlenNorm n
  have hdinL : (didInput ctxDid normId n).length ≤ dinB n := by
    dsimp only [dinB]
    rw [didInput_eq_discoveryIdInput, discoveryIdInput_eq_encPair, length_encPair]; simp; omega
  have hdl : (didFromKey inLen hmac ctxDid normId n kIdx).length ≤ dB n := by
    dsimp only [dB]
    rw [didFromKey_eq]; dsimp only [prfOracle]
    split_ifs
    · have hh := hlenH (kIdx, didInput ctxDid normId n)
      simp only [length_encPair, encBits_apply] at hh
      exact hh.trans (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (by omega) dh))
    · simp
  have hcl : (initCid n).length ≤ cB n := by
    simpa [cB, encUnary_apply, List.length_replicate, encBits_apply] using hlenC n
  have hml : (initCommit n).length ≤ mB n := by
    simpa [mB, encUnary_apply, List.length_replicate, encBits_apply] using hlenM n
  have hol : outLen n ≤ oB n := by
    simpa [oB, encUnary_apply, List.length_replicate] using hlenO n
  have hvl : (encOptAView (didFromKey inLen hmac ctxDid normId n kIdx,
      initCid n, initCommit n, initTag)).length ≤ viewB n := by
    dsimp only [viewB]; simp only [encOptAView_apply, length_encPair, encBits_apply]; omega
  exact hq0.mono (Nat.mul_le_mul_left ca (Nat.pow_le_pow_left (by omega) da))

end Papers.arxiv_2603_02690
