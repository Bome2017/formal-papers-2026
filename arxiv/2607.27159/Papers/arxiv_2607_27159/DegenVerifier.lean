module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import Papers.arxiv_2607_27159.DegenLeaf

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verifier Iteration and Analysis for `Lemma lem:degen` (`main.tex:255-338`)

This module defines the outer seeded randomized verifier `degenVerifier` of `Lemma lem:degen`
(*Speedup for many mostly-light neighborhoods*, `main.tex:255-338`), running `2 ^ L_max`
independent trials across `B ^ L_max` branches with a single-shot `preprocessForcing` table, and
proves its unconditional soundness, one-sided error `≤ 1 / 2`, and multi-tape TM complexity whose
coin-length exponent `d_w` is independent of `D_lam`.

Parameter selection and the final `lemma_degen_raw` / `lemma_degen` theorems live in `Degen.lean`.

## Main definitions

* `Papers.arxiv_2607_27159.degenVerifierStep`: one `(trial, branch)` step of `degenVerifier`.
* `Papers.arxiv_2607_27159.degenVerifier`: full seeded randomized verifier of `Lemma lem:degen`.

## Main results

* `Papers.arxiv_2607_27159.degenVerifier_sound`: unconditional soundness.
* `Papers.arxiv_2607_27159.degenVerifier_complete_prob`: one-sided rejection error `≤ 1 / 2`.
* `Papers.arxiv_2607_27159.computableInO_degenVerifier`: multi-tape TM complexity with
  `D_lam`-independent coin-length exponent `d_w`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-! ### Iteration step `degenVerifierStep` and full verifier `degenVerifier` -/

/-- One iteration step of `degenVerifier`: evaluates trial `idx / B_pow`, branch `idx % B_pow`
via `degenWalk` + `degenEvalLeaf`, preserving `H`, context, and the `found` flag. -/
def degenVerifierStep (k num den d c : ℕ) (alg_z : ListColorInstance → Bool)
    (st : ForcingTable × (((ProfileInput k × (ℕ × ℕ)) × (List Bool × ℕ)) × (ℕ × Bool))) :
    ForcingTable × (((ProfileInput k × (ℕ × ℕ)) × (List Bool × ℕ)) × (ℕ × Bool)) :=
  let H := st.1
  let ctx := st.2.1
  let idx := st.2.2.1
  let found := st.2.2.2
  if found then (H, (ctx, (idx + 1, true)))
  else
    let x := ctx.1.1
    let thresh := ctx.1.2.1
    let L_max := ctx.1.2.2
    let w := ctx.2.1
    let B_pow := ctx.2.2
    let W_leaf := degenWalk k num den d c x thresh L_max w (idx / B_pow) (idx % B_pow)
    let hit := degenEvalLeaf k num den d alg_z H x thresh W_leaf
    (H, (ctx, (idx + 1, hit)))

/-- Exact invariant of `j` iterations of `degenVerifierStep`. -/
theorem degenVerifierStep_iter_spec (k num den d c : ℕ) (alg_z : ListColorInstance → Bool)
    (H : ForcingTable) (ctx : (ProfileInput k × (ℕ × ℕ)) × (List Bool × ℕ)) (j : ℕ) :
    let st := (degenVerifierStep k num den d c alg_z)^[j] (H, (ctx, (0, false)))
    st.1 = H ∧ st.2.1 = ctx ∧ st.2.2.1 = j ∧
    (st.2.2.2 = true ↔ ∃ m < j,
      degenEvalLeaf k num den d alg_z H ctx.1.1 ctx.1.2.1
        (degenWalk k num den d c ctx.1.1 ctx.1.2.1 ctx.1.2.2 ctx.2.1
          (m / ctx.2.2) (m % ctx.2.2)) = true) := by
  induction j with
  | zero => simp
  | succ j ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    set prev := (degenVerifierStep k num den d c alg_z)^[j] (H, (ctx, (0, false)))
    obtain ⟨h1, h2, h3, h4⟩ := ih
    cases hf : prev.2.2.2
    · simp only [degenVerifierStep, h1, h2, h3, hf, Bool.false_eq_true, ↓reduceIte, true_and]
      constructor
      · intro hhit; exact ⟨j, Nat.lt_succ_self j, hhit⟩
      · rintro ⟨m, hm, hhit⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact absurd (h4.mpr ⟨m, hlt, hhit⟩) (by rw [hf]; decide)
        · exact hhit
    · simp only [degenVerifierStep, h1, h2, h3, hf, ↓reduceIte, true_and, true_iff]
      obtain ⟨m, hm, hhit⟩ := h4.mp hf
      exact ⟨m, hm.trans (Nat.lt_succ_self j), hhit⟩

/-- Factored multi-tape TM complexity of `degenVerifierStep`, keeping `H` linear and `d_sm`
independent of `D_lam`. -/
private theorem computableInO_degenVerifierStep (k num den d c : ℕ) (hk : 1 ≤ k)
    (alg_z : ListColorInstance → Bool) (Tz Sz : ListColorInstance → ℕ) (R_z : ℕ → ℕ)
    (halg : ComputableInO alg_z encListColorInstance encBool Tz Sz)
    (hRz : ∀ inst, inst.lists.length = inst.G.n → (∀ l ∈ inst.lists, l.length = k) →
      Tz inst ≤ R_z inst.G.n ∧ Sz inst ≤ R_z inst.G.n)
    (hRz_mono : Monotone R_z) :
    let encCtx := encPair (encPair (encProfileInput k) (encPair encUnary encUnary))
      (encPair encBits encNat)
    let encSmall := encPair encCtx (encPair encNat encBool)
    let encSt := encPair encForcingTable encSmall
    ∃ d_sm d_e, ComputableInO (degenVerifierStep k num den d c alg_z) encSt encSt
      (fun st =>
        (2 ^ (st.2.1.1.1.G.n - st.2.1.1.2.1) + st.1.length +
          (k ^ (2 ^ k * st.2.1.1.2.1) + 1) * (R_z st.2.1.1.1.G.n + 1) + 1) *
        (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 +
          st.2.1.1.2.1 + 1) ^ d_e +
        ((encSmall st.2).length + 1) ^ d_sm + (encForcingTable st.1).length)
      (fun st =>
        (2 ^ (st.2.1.1.1.G.n - st.2.1.1.2.1) + st.1.length +
          (k ^ (2 ^ k * st.2.1.1.2.1) + 1) * (R_z st.2.1.1.1.G.n + 1) + 1) *
        (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 +
          st.2.1.1.2.1 + 1) ^ d_e +
        ((encSmall st.2).length + 1) ^ d_sm + (encForcingTable st.1).length) := by
  let encCtx := encPair (encPair (encProfileInput k) (encPair encUnary encUnary))
    (encPair encBits encNat)
  let encSmall := encPair encCtx (encPair encNat encBool)
  let encSt := encPair encForcingTable encSmall
  let SmallTy := ((ProfileInput k × (ℕ × ℕ)) × (List Bool × ℕ)) × (ℕ × Bool)
  have hctx : ComputableInPolyTime (fun s : SmallTy => s.1) encSmall encCtx := fst _ _
  have hidx : ComputableInPolyTime (fun s : SmallTy => s.2.1) encSmall encNat :=
    (fst _ _).comp (snd _ _)
  have hfound : ComputableInPolyTime (fun s : SmallTy => s.2.2) encSmall encBool :=
    (snd _ _).comp (snd _ _)
  have hidx1 : ComputableInPolyTime (fun s : SmallTy => s.2.1 + 1) encSmall encNat :=
    binary_add' hidx (const 1)
  have hbrT_sm : ComputableInPolyTime (fun s : SmallTy => (s.1, (s.2.1 + 1, true)))
      encSmall encSmall := hctx.prod (hidx1.prod (const true))
  have hx : ComputableInPolyTime (fun s : SmallTy => s.1.1.1) encSmall (encProfileInput k) :=
    (fst _ _).comp ((fst _ _).comp hctx)
  have hth : ComputableInPolyTime (fun s : SmallTy => s.1.1.2.1) encSmall encUnary :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hctx))
  have hL : ComputableInPolyTime (fun s : SmallTy => s.1.1.2.2) encSmall encUnary :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp hctx))
  have hw : ComputableInPolyTime (fun s : SmallTy => s.1.2.1) encSmall encBits :=
    (fst _ _).comp ((snd _ _).comp hctx)
  have hBpow : ComputableInPolyTime (fun s : SmallTy => s.1.2.2) encSmall encNat :=
    (snd _ _).comp ((snd _ _).comp hctx)
  have hwalkArg : ComputableInPolyTime
      (fun s : SmallTy => ((s.1.1.1, (s.1.1.2.1, s.1.1.2.2)),
        (s.1.2.1, (s.2.1 / s.1.2.2, s.2.1 % s.1.2.2))))
      encSmall
      (encPair (encPair (encProfileInput k) (encPair encUnary encUnary))
        (encPair encBits (encPair encNat encNat))) :=
    (hx.prod (hth.prod hL)).prod (hw.prod ((binary_div' hidx hBpow).prod (binary_mod' hidx hBpow)))
  have hWleaf := (computableInPolyTime_degenWalk k num den d c).comp hwalkArg
  have hleafSm : ComputableInPolyTime
      (fun s : SmallTy => ((s.1.1.1, s.1.1.2.1),
        degenWalk k num den d c s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.1.2.1
          (s.2.1 / s.1.2.2) (s.2.1 % s.1.2.2)))
      encSmall (encPair (encPair (encProfileInput k) encUnary) (encList encBits)) :=
    (hx.prod hth).prod hWleaf
  obtain ⟨d_f, _, hf_deg⟩ := hfound.exists_degree
  obtain ⟨d_t, _, ht_deg⟩ := hbrT_sm.exists_degree
  obtain ⟨d_c, _, hc_deg⟩ := hctx.exists_degree
  obtain ⟨d_i, _, hi_deg⟩ := hidx1.exists_degree
  obtain ⟨d_ls, _, hls_deg⟩ := hleafSm.exists_degree
  obtain ⟨d_e0, heval⟩ :=
    computableInO_degenEvalLeaf k num den d hk alg_z Tz Sz R_z halg hRz hRz_mono
  have hfst : ComputableInO (fun st : ForcingTable × SmallTy => st.1) encSt encForcingTable
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ComputableInO.fst encForcingTable encSmall
  have hsnd : ComputableInO (fun st : ForcingTable × SmallTy => st.2) encSt encSmall
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ComputableInO.snd encForcingTable encSmall
  have hhit := heval.comp (hfst.prod (hls_deg.inO.comp hsnd))
  have hbrT := hfst.prod (ht_deg.inO.comp hsnd)
  have hbrF := hfst.prod ((hc_deg.inO.comp hsnd).prod ((hi_deg.inO.comp hsnd).prod hhit))
  have hraw : ComputableInO (degenVerifierStep k num den d c alg_z) encSt encSt _ _ :=
    (ComputableInO.ite (hf_deg.inO.comp hsnd) hbrT hbrF).of_enc_eq fun _ => rfl
  let d_sm := max (max (max d_f d_t) (max d_c d_i)) (max d_ls 2)
  let d_e := max d_e0 2
  let K := (2 ^ k + 8) ^ (d_e + 1) * 32 + 64
  refine ⟨d_sm, d_e, hraw.mono K (fun st => ?_) (fun st => ?_)⟩
  all_goals
    set x := st.2.1.1.1
    set thresh := st.2.1.1.2.1
    set L_max := st.2.1.1.2.2
    set w := st.2.1.2.1
    set B_pow := st.2.1.2.2
    set idx := st.2.2.1
    set W_leaf := degenWalk k num den d c x thresh L_max w (idx / B_pow) (idx % B_pow)
    set M := x.G.n + listMax (fun e => e.1.length + e.2.length) st.1 + thresh + 1
    set U := 2 ^ (x.G.n - thresh) + st.1.length +
      (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) + 1
    set LS := (encSmall st.2).length + 1
    set EH := (encForcingTable st.1).length
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hLS1 : 1 ≤ LS := Nat.succ_pos _
    have hW_wf := degenWalk_wf k num den d c x thresh L_max w (idx / B_pow) (idx % B_pow)
    have hW_lm : listMax List.length W_leaf ≤ x.G.n :=
      listMax_le fun m hm => (hW_wf.2 m hm).le
    have hW_arg : x.G.n + listMax (fun e => e.1.length + e.2.length) st.1 +
        W_leaf.length + listMax List.length W_leaf + thresh + 1 ≤ (2 ^ k + 2) * M := by
      rw [hW_wf.1]
      have h2kM : 2 ^ k ≤ 2 ^ k * M := Nat.le_mul_of_pos_right _ hM1
      have hdist : (2 ^ k + 2) * M = 2 ^ k * M + 2 * M := by ring
      have h2M : 2 * M = 2 * x.G.n + 2 * listMax (fun e => e.1.length + e.2.length) st.1 +
          2 * thresh + 2 := by dsimp only [M]; ring
      omega
    have hW_pow : (x.G.n + listMax (fun e => e.1.length + e.2.length) st.1 +
        W_leaf.length + listMax List.length W_leaf + thresh + 1) ^ d_e0 ≤
        (2 ^ k + 2) ^ d_e0 * M ^ d_e := by
      calc _ ≤ ((2 ^ k + 2) * M) ^ d_e0 := Nat.pow_le_pow_left hW_arg d_e0
        _ = (2 ^ k + 2) ^ d_e0 * M ^ d_e0 := Nat.mul_pow _ _ _
        _ ≤ (2 ^ k + 2) ^ d_e0 * M ^ d_e :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega))
    have heval_bd :
        (2 ^ (x.G.n - thresh) + st.1.length +
          (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) + 1) *
        (x.G.n + listMax (fun e => e.1.length + e.2.length) st.1 +
          W_leaf.length + listMax List.length W_leaf + thresh + 1) ^ d_e0 ≤
        (2 ^ k + 2) ^ d_e0 * (U * M ^ d_e) := by
      calc _ ≤ U * ((2 ^ k + 2) ^ d_e0 * M ^ d_e) := Nat.mul_le_mul_left U hW_pow
        _ = (2 ^ k + 2) ^ d_e0 * (U * M ^ d_e) := by ring
    have hLSp : ∀ q, q ≤ d_sm → LS ^ q ≤ LS ^ d_sm := fun q hq => Nat.pow_le_pow_right hLS1 hq
    have hf_b := hLSp d_f (by omega)
    have ht_b := hLSp d_t (by omega)
    have hc_b := hLSp d_c (by omega)
    have hi_b := hLSp d_i (by omega)
    have hls_b := hLSp d_ls (by omega)
    have hLS_self : LS ≤ LS ^ d_sm := Nat.le_self_pow (by omega) LS
    have hSt_len : (encSt st).length ≤ 2 * EH + LS ^ d_sm := by
      dsimp only [encSt]; rw [length_encPair]; dsimp only [EH, LS] at hLS_self ⊢; omega
    have hK_ge : (2 ^ k + 2) ^ d_e0 ≤ (2 ^ k + 8) ^ (d_e + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hK_bd : (2 ^ k + 2) ^ d_e0 * (U * M ^ d_e) + 32 * LS ^ d_sm + 32 * EH ≤
        K * (U * M ^ d_e + LS ^ d_sm + EH + 1) := by
      have h1 : (2 ^ k + 2) ^ d_e0 ≤ K := hK_ge.trans (by dsimp only [K]; omega)
      have h2 : 32 ≤ K := by dsimp only [K]; omega
      have h3 := Nat.mul_le_mul_right (U * M ^ d_e) h1
      have h4 := Nat.mul_le_mul_right (LS ^ d_sm) h2
      have h5 := Nat.mul_le_mul_right EH h2
      have h6 : K * (U * M ^ d_e + LS ^ d_sm + EH + 1) =
          K * (U * M ^ d_e) + K * LS ^ d_sm + K * EH + K := by ring
      omega
    dsimp only [Function.comp_apply, encSt] at hSt_len ⊢
    dsimp only [EH, LS, U, M, W_leaf, x, thresh, L_max, w, B_pow, idx] at *
    split_ifs <;> omega

/-- Full seeded randomized verifier of `Lemma lem:degen` (`main.tex:255-338`). -/
def degenVerifier (k num den d c D_lam : ℕ) (alg_z : ListColorInstance → Bool)
    (p : ProfileInput k × List Bool) : Bool :=
  let x := p.1
  let w := p.2
  if x.G.n = 0 then true
  else
    let thresh := (x.G.n + D_lam - 1) / D_lam
    let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    let B := degenBranchFactor k d c
    let B_pow := B ^ L_max
    let total := (2 * B) ^ L_max
    let H := preprocessForcing k num den x
    let init := (H, (((x, (thresh, L_max)), (w, B_pow)), (0, false)))
    ((degenVerifierStep k num den d c alg_z)^[total] init).2.2.2

/-- Exact acceptance characterization of `degenVerifier` for `1 ≤ x.G.n`. -/
theorem degenVerifier_eq_true_iff {k num den d c D_lam : ℕ}
    {alg_z : ListColorInstance → Bool} {x : ProfileInput k} (hn : 1 ≤ x.G.n) (w : List Bool) :
    let thresh := (x.G.n + D_lam - 1) / D_lam
    let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    let B := degenBranchFactor k d c
    degenVerifier k num den d c D_lam alg_z (x, w) = true ↔
      ∃ rep < 2 ^ L_max, ∃ code < B ^ L_max,
        degenEvalLeaf k num den d alg_z (preprocessForcing k num den x) x thresh
          (degenWalk k num den d c x thresh L_max w rep code) = true := by
  intro thresh L_max B
  have hBpos : 0 < B := degenBranchFactor_pos k d c
  have hBpow_pos : 0 < B ^ L_max := Nat.pow_pos hBpos
  have hne0 : x.G.n ≠ 0 := by omega
  dsimp only [degenVerifier]
  simp only [hne0, ↓reduceIte]
  rw [(degenVerifierStep_iter_spec k num den d c alg_z (preprocessForcing k num den x)
    (((x, (thresh, L_max)), (w, B ^ L_max))) ((2 * B) ^ L_max)).2.2.2]
  constructor
  · rintro ⟨m, hm, hhit⟩
    have hm_lt : m < 2 ^ L_max * B ^ L_max := by rwa [Nat.mul_pow] at hm
    refine ⟨m / B ^ L_max, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),
      m % B ^ L_max, Nat.mod_lt m hBpow_pos, hhit⟩
  · rintro ⟨rep, hrep, code, hcode, hhit⟩
    refine ⟨rep * B ^ L_max + code, ?_, ?_⟩
    · rw [Nat.mul_pow]
      have h1 : rep + 1 ≤ 2 ^ L_max := hrep
      have h2 := Nat.mul_le_mul_right (B ^ L_max) h1
      rw [Nat.add_mul, one_mul] at h2
      omega
    · have hdiv : (rep * B ^ L_max + code) / B ^ L_max = rep := by
        rw [Nat.mul_comm, Nat.mul_add_div hBpow_pos, Nat.div_eq_of_lt hcode, add_zero]
      have hmod : (rep * B ^ L_max + code) % B ^ L_max = code := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcode]
      rwa [hdiv, hmod]

/-- Unconditional soundness of `degenVerifier`: if it accepts, `G` is `k`-colorable. -/
theorem degenVerifier_sound {k num den d c D_lam : ℕ} (hk : 1 ≤ k)
    {alg_z : ListColorInstance → Bool}
    (hsound_z : ∀ inst, alg_z inst = true → HasListColoringAdj k inst)
    {x : ProfileInput k} {w : List Bool}
    (hacc : degenVerifier k num den d c D_lam alg_z (x, w) = true) :
    Nonempty (x.G.toSimpleGraph.Coloring (Fin k)) := by
  by_cases hn0 : x.G.n = 0
  · exact ⟨SimpleGraph.Coloring.mk (fun v => absurd v.isLt (by omega))
      (fun {v} => absurd v.isLt (by omega))⟩
  · obtain ⟨_, _, _, _, hhit⟩ := (degenVerifier_eq_true_iff (by omega) w).mp hacc
    exact degenEvalLeaf_sound hk hsound_z hhit

/-- One-sided completeness probability of `degenVerifier`: on every `yes`-instance of
`degenPromise k d c (η_q : ℝ)`, at most half of the coin strings of length `degenCoinLen`
reject. -/
theorem degenVerifier_complete_prob {k d c D_lam : ℕ} {η_q : ℚ} (hk : 1 ≤ k) (hη1 : η_q < 1 / 2)
    (hcd : c < d) (hD8 : 2 ^ (k + 3) ≤ D_lam)
    {alg_z : ListColorInstance → Bool}
    (hcorr_z : ∀ inst, isFracBounded 2 d inst.G = true →
      (alg_z inst = true ↔ HasListColoringAdj k inst))
    {x : ProfileInput k} (hmem : x ∈ (degenPromise k d c (η_q : ℝ)).yes) :
    let num := (1 / 2 - η_q).num.toNat
    let den := (1 / 2 - η_q).den
    (acceptCount (fun p => !degenVerifier k num den d c D_lam alg_z p) x
      (degenCoinLen k d c D_lam x) : ℝ) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (degenCoinLen k d c D_lam x) := by
  intro num den
  classical
  by_cases hn0 : x.G.n = 0
  · have hlen0 : degenCoinLen k d c D_lam x = 0 := degenCoinLen_of_zero hn0
    rw [hlen0]
    have hacc0 : acceptCount (fun p => !degenVerifier k num den d c D_lam alg_z p) x 0 = 0 := by
      rw [acceptCount_eq_zero_iff]; intro w; simp [degenVerifier, hn0]
    rw [hacc0]; norm_num
  · have hn : 1 ≤ x.G.n := by omega
    have hD1 : 1 ≤ D_lam := Nat.one_le_two_pow.trans hD8
    set thresh := (x.G.n + D_lam - 1) / D_lam
    set L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    set B := degenBranchFactor k d c
    set b := L_max * (x.G.n + 10)
    set m := 2 ^ L_max
    have hL1 : 1 ≤ L_max := Nat.succ_pos _
    have hm1 : 1 ≤ m := Nat.one_le_two_pow
    have hlen_eq : degenCoinLen k d c D_lam x = m * b := degenCoinLen_of_ne_zero hn0
    rw [hlen_eq]
    obtain ⟨col, hcol_p, hfrac⟩ := mem_degenPromise_yes.mp hmem
    let P_trial : List Bool → Bool := fun u =>
      decide (∃ code < B ^ L_max,
        degenEvalLeaf k num den d alg_z (preprocessForcing k num den x) x thresh
          (degenWalk k num den d c x thresh L_max u 0 code) = true)
    have hV_imp : ∀ w : List Bool, w.length = m * b →
        degenVerifier k num den d c D_lam alg_z (x, w) = false →
        ∀ i < m, P_trial ((w.drop (i * b)).take b) = false := by
      intro w hw hf i hi
      by_contra hne
      have ht : P_trial ((w.drop (i * b)).take b) = true := Bool.eq_true_of_not_eq_false hne
      simp only [P_trial, decide_eq_true_eq] at ht
      obtain ⟨code, hcode, hhit⟩ := ht
      have hw_ge : (i + 1) * b ≤ w.length := by
        rw [hw]; exact Nat.mul_le_mul_right b hi
      have hslice := degenWalk_slice_eq (num := num) (den := den) (d := d) (c := c)
        x thresh L_max w i code hw_ge hL1
      rw [← hslice] at hhit
      have hacc := (degenVerifier_eq_true_iff (D_lam := D_lam) hn w).mpr ⟨i, hi, code, hcode, hhit⟩
      rw [hf] at hacc; exact Bool.false_ne_true hacc
    have hfail_nat := acceptCount_repeat_blocks_fail_le P_trial x b m
      (degenVerifier k num den d c D_lam alg_z) hV_imp
    have htrial := degenTrial_prob_ge (D_lam := D_lam) hη1 hcd hD8 hn hfrac
    set Good := Finset.univ.filter fun u : Fin b → Bool => P_trial (List.ofFn u) = true
    set Bad := Finset.univ.filter fun u : Fin b → Bool => P_trial (List.ofFn u) = false
    have hGood_ge : (1 / 2 : ℝ) ^ L_max * (2 : ℝ) ^ b ≤ (Good.card : ℝ) := by
      refine htrial.trans ?_
      exact_mod_cast Finset.card_le_card fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good, P_trial,
          decide_eq_true_eq] at hu ⊢
        obtain ⟨code, hcode, hcons, hbase⟩ := hu
        exact ⟨code, hcode, degenEvalLeaf_complete hk hD1 hcorr_z hn hcol_p hcons hbase⟩
    have hpart : Bad.card + Good.card = 2 ^ b := by
      have h1 : Bad = Finset.univ.filter fun u : Fin b → Bool =>
          ¬ (P_trial (List.ofFn u) = true) :=
        Finset.filter_congr fun u _ => by cases P_trial (List.ofFn u) <;> simp
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin b → Bool)))
        (p := fun u => P_trial (List.ofFn u) = true)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h2
      rw [h1, add_comm]
      exact h2
    have hBad_le : (Bad.card : ℝ) ≤ (1 - 1 / (m : ℝ)) * (2 : ℝ) ^ b := by
      have hsum_r : (Bad.card : ℝ) + (Good.card : ℝ) = (2 : ℝ) ^ b := by exact_mod_cast hpart
      have hm_eq : (1 / (m : ℝ)) = (1 / 2 : ℝ) ^ L_max := by
        dsimp only [m]; rw [one_div_pow]; push_cast; rfl
      rw [hm_eq]; linarith
    have hnonneg : (0 : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_nonneg _
    have hpow_le : ((Bad.card : ℝ)) ^ m ≤ ((1 - 1 / (m : ℝ)) * (2 : ℝ) ^ b) ^ m :=
      pow_le_pow_left₀ hnonneg hBad_le m
    have hfail_r :
        (acceptCount (fun p => !degenVerifier k num den d c D_lam alg_z p) x (m * b) : ℝ) ≤
          (Bad.card : ℝ) ^ m := by exact_mod_cast hfail_nat
    calc (acceptCount (fun p => !degenVerifier k num den d c D_lam alg_z p) x (m * b) : ℝ)
        ≤ (Bad.card : ℝ) ^ m := hfail_r
      _ ≤ ((1 - 1 / (m : ℝ)) * (2 : ℝ) ^ b) ^ m := hpow_le
      _ = (1 - 1 / (m : ℝ)) ^ m * (2 : ℝ) ^ (m * b) := by
          rw [mul_pow, ← pow_mul, mul_comm b m]
      _ ≤ Real.exp (-1) * (2 : ℝ) ^ (m * b) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have h1m_le : (1 / (m : ℝ)) ≤ 1 := by
            rw [div_le_one hm_pos]; exact_mod_cast hm1
          have hmul1 : (1 : ℝ) ≤ (m : ℝ) * (1 / (m : ℝ)) := by
            rw [mul_one_div_cancel hm_pos.ne']
          exact mul_le_mul_of_nonneg_right
            (one_sub_pow_le_exp_neg_one h1m_le hmul1) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m * b) :=
          mul_le_mul_of_nonneg_right exp_neg_one_lt_half.le (by positivity)

private theorem degenVerifier_mono_bound (k num den d c D_lam d_0 d_tot d_xthL d_Bp d_prep
    d_sm d_e : ℕ) (R_z : ℕ → ℕ) (hD1 : 1 ≤ D_lam) :
    let d_w := max d_sm 1
    let d_x := max (max d_0 d_tot) (max d_xthL d_Bp)
    let d_p := max (max (max d_e d_prep) (2 * d_w + 4)) (2 * d_x + 4)
    let B := degenBranchFactor k d c
    let C_sm := 16 * (5 * k + 32) + 16 * (2 ^ k + d + 2) * ((2 * B).size + 2) + 128
    let C_H := 2 ^ k * (4 * k + 16) + 16
    let encIn := encPair (encProfileInput k) encBits
    let R_it (p : ProfileInput k × List Bool) : ℕ :=
      let x := p.1
      let thresh := (x.G.n + D_lam - 1) / D_lam
      let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
      (2 ^ (x.G.n - thresh) + 2 ^ k * Sx + (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) + 1) *
        ((k + 4) * (x.G.n + 1)) ^ d_e +
      (C_sm * (p.2.length + 1) * (x.G.n + 1) ^ 2) ^ d_sm +
      C_H * (Sx + 1) * (x.G.n + 1)
    let B_it (p : ProfileInput k × List Bool) : ℕ :=
      let x := p.1
      let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
      2 * (C_H * (Sx + 1) * (x.G.n + 1)) + C_sm * (p.2.length + 1) * (x.G.n + 1) ^ 2 + 1
    ∃ K, ∀ p : ProfileInput k × List Bool,
      let x := p.1
      let thresh := (x.G.n + D_lam - 1) / D_lam
      let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
      let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
      let U := ((2 * B) ^ L_max + 1) *
        (2 ^ (x.G.n - thresh) + Sx + (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) +
          (p.2.length + 1) ^ d_w + 1) * (x.G.n + 1) ^ d_p
      (encIn p).length + ((encProfileInput k x).length + 1) ^ d_0 +
        (if decide (x.G.n = 0) = true then (encIn p).length
         else
           ((encIn p).length + ((encProfileInput k x).length + 1) ^ d_tot +
             ((encIn p).length + (Sx + 1) * (x.G.n + 1) ^ d_prep +
               ((encIn p).length + ((encProfileInput k x).length + 1) ^ d_xthL +
                 ((encIn p).length +
                   ((encIn p).length + ((encProfileInput k x).length + 1) ^ d_Bp)) +
                 (encIn p).length)) +
             ((2 * B) ^ L_max + 1) *
               (R_it p + B_it p + ((encNat ((2 * B) ^ L_max)).length + 1) ^ 2)) +
           (4 * B_it p + 4)) ≤ K * (U + 1) := by
  intro d_w d_x d_p B C_sm C_H encIn R_it B_it
  let Q_c := (5 * k + 32) ^ (d_x + 1) + 2 ^ k * (k + 4) ^ d_e + C_sm ^ (d_w + 1) + C_H +
    (2 ^ k + d + 2) ^ 2 * ((2 * B).size + 2) ^ 2 + 2 ^ k + 64
  let K := 128 * Q_c + 256
  refine ⟨K, fun ⟨x, w⟩ => ?_⟩
  dsimp only
  set thresh := (x.G.n + D_lam - 1) / D_lam
  set L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
  set Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
  set N := x.G.n + 1
  set W_core := 2 ^ (x.G.n - thresh) + Sx + (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) +
    (w.length + 1) ^ d_w + 1
  set U := ((2 * B) ^ L_max + 1) * W_core * N ^ d_p
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hNp : 1 ≤ N ^ d_p := Nat.one_le_pow _ _ hN1
  have hWc1 : 1 ≤ W_core := Nat.succ_pos _
  have hTB1 : 1 ≤ (2 * B) ^ L_max + 1 := Nat.succ_pos _
  have hQ1 : 1 ≤ Q_c := (by decide : 1 ≤ 64).trans (Nat.le_add_left 64 _)
  have hth_le : thresh ≤ N := by
    have h1 : x.G.n + D_lam - 1 ≤ x.G.n + D_lam := by omega
    calc thresh ≤ (x.G.n + D_lam) / D_lam := Nat.div_le_div_right h1
      _ = x.G.n / D_lam + 1 := Nat.add_div_right x.G.n (by omega)
      _ ≤ N := Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have hL1 : L_max ≤ (2 ^ k + d + 2) * N := by
    have h1 : (2 ^ k * thresh + (d - c) - 1) / (d - c) ≤ 2 ^ k * thresh + d :=
      (Nat.div_le_self _ _).trans (by omega)
    have h2 : 2 ^ k * thresh ≤ 2 ^ k * N := Nat.mul_le_mul_left (2 ^ k) hth_le
    have hd_le : d ≤ d * N := Nat.le_mul_of_pos_right d hN1
    have hdist : (2 ^ k + d + 2) * N = 2 ^ k * N + d * N + 2 * N := by ring
    dsimp only [L_max]; omega
  have hSx_Wc : Sx + 1 ≤ W_core := by
    have h1 : Sx ≤ 2 ^ (x.G.n - thresh) + Sx := Nat.le_add_left _ _
    have h2 : Sx ≤ 2 ^ (x.G.n - thresh) + Sx + (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) +
        (w.length + 1) ^ d_w := h1.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
    exact Nat.succ_le_succ h2
  have hpw_Wc : w.length + 1 ≤ W_core := by
    have h1 : w.length + 1 ≤ (w.length + 1) ^ d_w := Nat.le_self_pow (by omega) _
    exact (h1.trans (Nat.le_add_left _ _)).trans (Nat.le_succ _)
  have hpw_pow_Wc : (w.length + 1) ^ d_sm ≤ W_core := by
    have h1 : (w.length + 1) ^ d_sm ≤ (w.length + 1) ^ d_w :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    exact (h1.trans (Nat.le_add_left _ _)).trans (Nat.le_succ _)
  have hU_ge_N : N ^ d_p ≤ U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hTB1 hWc1)
  have hU_ge_Wc : W_core * N ^ d_p ≤ U := by
    dsimp only [U]
    calc W_core * N ^ d_p = 1 * W_core * N ^ d_p := by ring
      _ ≤ ((2 * B) ^ L_max + 1) * W_core * N ^ d_p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hTB1)
  have hQ_5k : (5 * k + 32) ^ (d_x + 1) ≤ Q_c := by
    dsimp only [Q_c]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _) |>.trans
      (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans
      (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  have hQ_2k : 2 ^ k * (k + 4) ^ d_e ≤ Q_c := by
    dsimp only [Q_c]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _) |>.trans
      (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans
      (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  have hQ_Csm : C_sm ^ (d_w + 1) ≤ Q_c := by
    dsimp only [Q_c]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _) |>.trans
      (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  have hQ_CH : C_H ≤ Q_c := by
    dsimp only [Q_c]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _) |>.trans
      (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  have hQ_sq : (2 ^ k + d + 2) ^ 2 * ((2 * B).size + 2) ^ 2 ≤ Q_c := by
    dsimp only [Q_c]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  have hLx := length_encProfileInput_poly k x
  have hLx_p : ∀ q, q ≤ d_x → ((encProfileInput k x).length + 1) ^ q ≤ Q_c * U := fun q hq => by
    have h1 : ((encProfileInput k x).length + 1) ^ q ≤ (5 * k + 32) ^ (d_x + 1) * N ^ d_p := by
      calc _ ≤ ((5 * k + 32) * N ^ 2) ^ q := Nat.pow_le_pow_left hLx q
        _ = (5 * k + 32) ^ q * N ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (5 * k + 32) ^ (d_x + 1) * N ^ d_p :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
              (Nat.pow_le_pow_right hN1 (by omega))
    exact h1.trans (Nat.mul_le_mul hQ_5k hU_ge_N)
  have h0_b := hLx_p d_0 (by omega)
  have htot_b := hLx_p d_tot (by omega)
  have hxthL_b := hLx_p d_xthL (by omega)
  have hBp_b := hLx_p d_Bp (by omega)
  have hIn_le : (encIn (x, w)).length ≤ 4 * (Q_c * U) := by
    dsimp only [encIn]; rw [length_encPair, encBits_apply]; dsimp only
    have h1 : (encProfileInput k x).length + 1 ≤ Q_c * U := by
      have ha : (5 * k + 32) * N ^ 2 ≤ (5 * k + 32) ^ (d_x + 1) * N ^ d_p :=
        Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right hN1 (by omega))
      exact hLx.trans (ha.trans (Nat.mul_le_mul hQ_5k hU_ge_N))
    have h2 : w.length ≤ Q_c * U :=
      ((Nat.le_succ _).trans hpw_Wc |>.trans (Nat.le_mul_of_pos_right _ hNp) |>.trans
        hU_ge_Wc).trans (Nat.le_mul_of_pos_left _ hQ1)
    omega
  have hprep_b : (Sx + 1) * N ^ d_prep ≤ U :=
    (Nat.mul_le_mul hSx_Wc (Nat.pow_le_pow_right hN1 (by omega))).trans hU_ge_Wc
  have hH_enc_b : C_H * (Sx + 1) * N ≤ Q_c * (W_core * N ^ d_p) := by
    calc C_H * (Sx + 1) * N = C_H * ((Sx + 1) * N) := by ring
      _ ≤ Q_c * (W_core * N ^ d_p) :=
          Nat.mul_le_mul hQ_CH (Nat.mul_le_mul hSx_Wc (Nat.le_self_pow (by omega) N))
  have hsm_b : C_sm * (w.length + 1) * N ^ 2 ≤ Q_c * (W_core * N ^ d_p) := by
    have hCsm1 : C_sm ≤ Q_c := (Nat.le_self_pow (by omega) C_sm).trans hQ_Csm
    calc C_sm * (w.length + 1) * N ^ 2 = C_sm * ((w.length + 1) * N ^ 2) := by ring
      _ ≤ Q_c * (W_core * N ^ d_p) :=
          Nat.mul_le_mul hCsm1 (Nat.mul_le_mul hpw_Wc (Nat.pow_le_pow_right hN1 (by omega)))
  have hsm_pow_b : (C_sm * (w.length + 1) * N ^ 2) ^ d_sm ≤ Q_c * (W_core * N ^ d_p) := by
    have h1 : C_sm ^ d_sm ≤ Q_c :=
      (Nat.pow_le_pow_right (by dsimp only [C_sm]; omega) (by omega)).trans hQ_Csm
    calc _ = C_sm ^ d_sm * ((w.length + 1) ^ d_sm * N ^ (2 * d_sm)) := by
          rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, mul_assoc]
      _ ≤ Q_c * (W_core * N ^ d_p) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul hpw_pow_Wc (Nat.pow_le_pow_right hN1 (by omega)))
  have hR1_b :
      (2 ^ (x.G.n - thresh) + 2 ^ k * Sx + (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) + 1) *
      ((k + 4) * N) ^ d_e ≤ Q_c * (W_core * N ^ d_p) := by
    have h1 : 2 ^ (x.G.n - thresh) + 2 ^ k * Sx + (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) +
        1 ≤ 2 ^ k * W_core := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have ha : 2 ^ (x.G.n - thresh) ≤ 2 ^ k * 2 ^ (x.G.n - thresh) :=
        Nat.le_mul_of_pos_left _ h2k
      have hb : (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) ≤
          2 ^ k * ((k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1)) := Nat.le_mul_of_pos_left _ h2k
      have hdist : 2 ^ k * W_core =
          2 ^ k * 2 ^ (x.G.n - thresh) + 2 ^ k * Sx +
          2 ^ k * ((k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1)) +
          2 ^ k * (w.length + 1) ^ d_w + 2 ^ k * 1 := by dsimp only [W_core]; ring
      omega
    have h2 : ((k + 4) * N) ^ d_e ≤ (k + 4) ^ d_e * N ^ d_p := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega))
    calc _ ≤ (2 ^ k * W_core) * ((k + 4) ^ d_e * N ^ d_p) := Nat.mul_le_mul h1 h2
      _ = (2 ^ k * (k + 4) ^ d_e) * (W_core * N ^ d_p) := by ring
      _ ≤ Q_c * (W_core * N ^ d_p) := Nat.mul_le_mul_right _ hQ_2k
  have hR_it_b : R_it (x, w) ≤ 3 * (Q_c * (W_core * N ^ d_p)) := by
    change _ + _ + _ ≤ _
    have h := Nat.add_le_add (Nat.add_le_add hR1_b hsm_pow_b) hH_enc_b
    exact h.trans (by ring_nf; exact le_rfl)
  have hB_it_b : B_it (x, w) ≤ 4 * (Q_c * (W_core * N ^ d_p)) := by
    change 2 * _ + _ + 1 ≤ _
    have h1 : 1 ≤ Q_c * (W_core * N ^ d_p) := Nat.mul_pos hQ1 (Nat.mul_pos hWc1 hNp)
    have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hH_enc_b) hsm_b) h1
    exact h.trans (by ring_nf; exact le_rfl)
  have htot_enc : ((encNat ((2 * B) ^ L_max)).length + 1) ^ 2 ≤ Q_c * (W_core * N ^ d_p) := by
    have hlen : (encNat ((2 * B) ^ L_max)).length ≤ L_max * (2 * B).size + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : (2 * B) ^ L_max < 2 ^ (L_max * (2 * B).size + 1) := by
        calc (2 * B) ^ L_max ≤ (2 ^ (2 * B).size) ^ L_max :=
              Nat.pow_le_pow_left (Nat.lt_size_self _).le _
          _ = 2 ^ ((2 * B).size * L_max) := by rw [← pow_mul]
          _ = 2 ^ (L_max * (2 * B).size) := by rw [Nat.mul_comm]
          _ < 2 ^ (L_max * (2 * B).size + 1) :=
              Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      exact Nat.size_le.mpr h1
    have h1 : (encNat ((2 * B) ^ L_max)).length + 1 ≤
        (2 ^ k + d + 2) * ((2 * B).size + 2) * N := by
      have hmul : L_max * (2 * B).size ≤ (2 ^ k + d + 2) * N * (2 * B).size :=
        Nat.mul_le_mul_right (2 * B).size hL1
      have hpos : 2 ≤ 2 * ((2 ^ k + d + 2) * N) := by
        have : 1 ≤ (2 ^ k + d + 2) * N := Nat.mul_pos (Nat.le_add_left 1 _) hN1
        omega
      calc (encNat ((2 * B) ^ L_max)).length + 1 ≤ L_max * (2 * B).size + 2 := by omega
        _ ≤ (2 ^ k + d + 2) * N * (2 * B).size + 2 * ((2 ^ k + d + 2) * N) :=
            Nat.add_le_add hmul hpos
        _ = (2 ^ k + d + 2) * ((2 * B).size + 2) * N := by ring
    have h2 : ((encNat ((2 * B) ^ L_max)).length + 1) ^ 2 ≤
        (2 ^ k + d + 2) ^ 2 * ((2 * B).size + 2) ^ 2 * N ^ 2 := by
      calc _ ≤ ((2 ^ k + d + 2) * ((2 * B).size + 2) * N) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (2 ^ k + d + 2) ^ 2 * ((2 * B).size + 2) ^ 2 * N ^ 2 := by ring
    exact h2.trans (Nat.mul_le_mul hQ_sq
      ((Nat.pow_le_pow_right hN1 (by omega)).trans (Nat.le_mul_of_pos_left _ hWc1)))
  have hloop_b : ((2 * B) ^ L_max + 1) *
      (R_it (x, w) + B_it (x, w) + ((encNat ((2 * B) ^ L_max)).length + 1) ^ 2) ≤
      8 * (Q_c * U) := by
    have hbody : R_it (x, w) + B_it (x, w) + ((encNat ((2 * B) ^ L_max)).length + 1) ^ 2 ≤
        8 * (Q_c * (W_core * N ^ d_p)) := by
      have h := Nat.add_le_add (Nat.add_le_add hR_it_b hB_it_b) htot_enc
      exact h.trans (by ring_nf; exact le_rfl)
    calc _ ≤ ((2 * B) ^ L_max + 1) * (8 * (Q_c * (W_core * N ^ d_p))) :=
          Nat.mul_le_mul_left _ hbody
      _ = 8 * (Q_c * U) := by dsimp only [U]; ring
  have hB_U : B_it (x, w) ≤ 4 * (Q_c * U) := hB_it_b.trans (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_left Q_c hU_ge_Wc))
  have hK_bd : 64 * (Q_c * U) + 32 * U + 64 ≤ K * (U + 1) := by
    have h1 : 64 * Q_c + 32 ≤ K := by dsimp only [K]; omega
    calc 64 * (Q_c * U) + 32 * U + 64 = (64 * Q_c + 32) * U + 64 := by ring
      _ ≤ K * U + K := Nat.add_le_add (Nat.mul_le_mul_right U h1) (by dsimp only [K]; omega)
      _ = K * (U + 1) := by ring
  clear hth_le hL1 hSx_Wc hpw_Wc hpw_pow_Wc hU_ge_N hU_ge_Wc hQ_5k hQ_2k hQ_Csm hQ_CH hQ_sq
    hLx hLx_p hH_enc_b hsm_b hsm_pow_b hR1_b hR_it_b hB_it_b htot_enc hN1 hNp hWc1 hTB1 hQ1
  split_ifs <;> omega

/-- Multi-tape TM complexity of `degenVerifier`: the coin-length exponent `d_w` is independent of
`D_lam`, while the polynomial degree `d_p` on `(n + 1)` may depend on `D_lam`. -/
theorem computableInO_degenVerifier (k num den d c : ℕ) (hk : 1 ≤ k)
    (alg_z : ListColorInstance → Bool) (Tz Sz : ListColorInstance → ℕ) (R_z : ℕ → ℕ)
    (halg : ComputableInO alg_z encListColorInstance encBool Tz Sz)
    (hRz : ∀ inst, inst.lists.length = inst.G.n → (∀ l ∈ inst.lists, l.length = k) →
      Tz inst ≤ R_z inst.G.n ∧ Sz inst ≤ R_z inst.G.n)
    (hRz_mono : Monotone R_z) :
    ∃ d_w, ∀ D_lam, 1 ≤ D_lam → ∃ d_p,
      ComputableInO (degenVerifier k num den d c D_lam alg_z)
        (encPair (encProfileInput k) encBits) encBool
        (fun p =>
          let x := p.1
          let thresh := (x.G.n + D_lam - 1) / D_lam
          let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
          let B := degenBranchFactor k d c
          let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
          ((2 * B) ^ L_max + 1) *
            (2 ^ (x.G.n - thresh) + Sx +
              (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) +
              (p.2.length + 1) ^ d_w + 1) * (x.G.n + 1) ^ d_p)
        (fun p =>
          let x := p.1
          let thresh := (x.G.n + D_lam - 1) / D_lam
          let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
          let B := degenBranchFactor k d c
          let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
          ((2 * B) ^ L_max + 1) *
            (2 ^ (x.G.n - thresh) + Sx +
              (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) +
              (p.2.length + 1) ^ d_w + 1) * (x.G.n + 1) ^ d_p) := by
  obtain ⟨d_sm, d_e, hstep_o⟩ :=
    computableInO_degenVerifierStep k num den d c hk alg_z Tz Sz R_z halg hRz hRz_mono
  refine ⟨max d_sm 1, fun D_lam hD1 => ?_⟩
  let d_w := max d_sm 1
  let B := degenBranchFactor k d c
  let encIn := encPair (encProfileInput k) encBits
  let encCtx := encPair (encPair (encProfileInput k) (encPair encUnary encUnary))
    (encPair encBits encNat)
  let encSmall := encPair encCtx (encPair encNat encBool)
  let encSt := encPair encForcingTable encSmall
  obtain ⟨d_prep, hprep⟩ := computableInO_preprocessForcing k num den
  have hn := computableInPolyTime_adjGraph_n_unary.comp (computableInPolyTime_profileInput_G k)
  have hn0 : ComputableInPolyTime (fun x : ProfileInput k => decide (x.G.n = 0))
      (encProfileInput k) encBool :=
    (unary_beq hn (const 0)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hth : ComputableInPolyTime (fun x : ProfileInput k => (x.G.n + D_lam - 1) / D_lam)
      (encProfileInput k) encUnary :=
    (unary_div_const D_lam).comp (unary_sub' (unary_add' hn (const D_lam)) (const 1))
  have hL : ComputableInPolyTime
      (fun x : ProfileInput k =>
        (2 ^ k * ((x.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1)
      (encProfileInput k) encUnary :=
    unary_add' ((unary_div_const (d - c)).comp
      (unary_sub' (unary_add' (unary_mul' (const (2 ^ k)) hth) (const (d - c))) (const 1)))
      (const 1)
  have hxthL : ComputableInPolyTime
      (fun x : ProfileInput k =>
        (x, ((x.G.n + D_lam - 1) / D_lam,
          (2 ^ k * ((x.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1)))
      (encProfileInput k) (encPair (encProfileInput k) (encPair encUnary encUnary)) :=
    id'.prod (hth.prod hL)
  have hBpow : ComputableInPolyTime
      (fun x : ProfileInput k =>
        B ^ ((2 ^ k * ((x.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1))
      (encProfileInput k) encNat := binary_pow' (const B) hL
  have htot : ComputableInPolyTime
      (fun x : ProfileInput k =>
        (2 * B) ^ ((2 ^ k * ((x.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1))
      (encProfileInput k) encNat := binary_pow' (const (2 * B)) hL
  obtain ⟨d_0, _, h0_deg⟩ := hn0.exists_degree
  obtain ⟨d_xthL, _, hxthL_deg⟩ := hxthL.exists_degree
  obtain ⟨d_Bp, _, hBp_deg⟩ := hBpow.exists_degree
  obtain ⟨d_tot, _, htot_deg⟩ := htot.exists_degree
  have hxfst : ComputableInO (fun p : ProfileInput k × List Bool => p.1) encIn (encProfileInput k)
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.fst (encProfileInput k) encBits
  have hwsnd : ComputableInO (fun p : ProfileInput k × List Bool => p.2) encIn encBits
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.snd (encProfileInput k) encBits
  have hcount_o := htot_deg.inO.comp hxfst
  have hH_o := hprep.comp hxfst
  have hinit_o := hH_o.prod
    (((hxthL_deg.inO.comp hxfst).prod (hwsnd.prod (hBp_deg.inO.comp hxfst))).prod
      (ComputableInO.const (encIn := encIn) (encMid := encPair encNat encBool) (0, false)))
  let C_sm := 16 * (5 * k + 32) + 16 * (2 ^ k + d + 2) * ((2 * B).size + 2) + 128
  let C_H := 2 ^ k * (4 * k + 16) + 16
  have hth_le_n : ∀ x : ProfileInput k, (x.G.n + D_lam - 1) / D_lam ≤ x.G.n + 1 := fun x => by
    have h1 : x.G.n + D_lam - 1 ≤ x.G.n + D_lam := by omega
    calc (x.G.n + D_lam - 1) / D_lam ≤ (x.G.n + D_lam) / D_lam := Nat.div_le_div_right h1
      _ = x.G.n / D_lam + 1 := Nat.add_div_right x.G.n (by omega)
      _ ≤ x.G.n + 1 := Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have hL_le_n : ∀ x : ProfileInput k,
      (2 ^ k * ((x.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1 ≤
        (2 ^ k + d + 2) * (x.G.n + 1) := fun x => by
    have h1 : (2 ^ k * ((x.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) ≤
        2 ^ k * ((x.G.n + D_lam - 1) / D_lam) + d :=
      (Nat.div_le_self _ _).trans (by omega)
    have h2 : 2 ^ k * ((x.G.n + D_lam - 1) / D_lam) ≤ 2 ^ k * (x.G.n + 1) :=
      Nat.mul_le_mul_left (2 ^ k) (hth_le_n x)
    have hd_le : d ≤ d * (x.G.n + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos _)
    have hdist : (2 ^ k + d + 2) * (x.G.n + 1) =
        2 ^ k * (x.G.n + 1) + d * (x.G.n + 1) + 2 * (x.G.n + 1) := by ring
    omega
  have hH_enc_le : ∀ x : ProfileInput k,
      let H := preprocessForcing k num den x
      let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
      (encForcingTable H).length ≤ C_H * (Sx + 1) * (x.G.n + 1) ∧
      H.length ≤ 2 ^ k * Sx ∧
      listMax (fun e => e.1.length + e.2.length) H ≤ k + x.G.n := by
    intro x H Sx
    obtain ⟨hHlen, hHw⟩ := preprocessForcing_bounds k num den x
    have hlm : listMax (fun e => e.1.length + e.2.length) H ≤ k + x.G.n :=
      listMax_le fun e he => by obtain ⟨h1, h2⟩ := hHw e he; omega
    have henc : (encForcingTable H).length ≤ C_H * (Sx + 1) * (x.G.n + 1) := by
      rw [encForcingTable_apply]
      have h1 := length_encList_le (encPair encBits encBits) H (b := 2 * k + x.G.n + 1)
        fun e he => by
          rw [length_encPair, encBits_apply, encBits_apply]
          obtain ⟨he1, he2⟩ := hHw e he; omega
      have h2 : 2 * (2 * k + x.G.n + 1) + 1 ≤ (4 * k + 16) * (x.G.n + 1) := by
        have hk_le : 4 * k ≤ 4 * k * (x.G.n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hdist : (4 * k + 16) * (x.G.n + 1) = 4 * k * (x.G.n + 1) + 16 * x.G.n + 16 := by ring
        omega
      calc (encList (encPair encBits encBits) H).length
          ≤ H.length * (2 * (2 * k + x.G.n + 1) + 1) := h1
        _ ≤ (2 ^ k * Sx) * ((4 * k + 16) * (x.G.n + 1)) := Nat.mul_le_mul hHlen h2
        _ = (2 ^ k * (4 * k + 16)) * Sx * (x.G.n + 1) := by ring
        _ ≤ C_H * (Sx + 1) * (x.G.n + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by dsimp only [C_H]; omega) (Nat.le_succ Sx))
    exact ⟨henc, hHlen, hlm⟩
  have hsmall_len : ∀ (p : ProfileInput k × List Bool) (j : ℕ),
      let x := p.1
      let thresh := (x.G.n + D_lam - 1) / D_lam
      let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
      j ≤ (2 * B) ^ L_max →
      let st := (degenVerifierStep k num den d c alg_z)^[j]
        (preprocessForcing k num den x, (((x, (thresh, L_max)), (p.2, B ^ L_max)), (0, false)))
      (encSmall st.2).length + 1 ≤ C_sm * (p.2.length + 1) * (x.G.n + 1) ^ 2 := by
    rintro ⟨x, w⟩ j; dsimp only; intro hj
    set thresh := (x.G.n + D_lam - 1) / D_lam
    set L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    set st := (degenVerifierStep k num den d c alg_z)^[j]
      (preprocessForcing k num den x, (((x, (thresh, L_max)), (w, B ^ L_max)), (0, false)))
    obtain ⟨_, h2, h3, _⟩ := degenVerifierStep_iter_spec k num den d c alg_z
      (preprocessForcing k num den x) (((x, (thresh, L_max)), (w, B ^ L_max))) j
    have h23 : st.2 = (((x, (thresh, L_max)), (w, B ^ L_max)), (j, st.2.2.2)) :=
      Prod.ext h2 (Prod.ext h3 rfl)
    rw [h23]
    simp only [encSmall, encCtx, length_encPair, encUnary_apply, encBits_apply, encBool_apply,
      List.length_replicate, List.length_singleton]
    have hxp := length_encProfileInput_poly k x
    have hth1 : thresh ≤ x.G.n + 1 := hth_le_n x
    have hL1 : L_max ≤ (2 ^ k + d + 2) * (x.G.n + 1) := hL_le_n x
    have hBp_sz : (encNat (B ^ L_max)).length ≤ L_max * (2 * B).size + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : B ^ L_max < 2 ^ (L_max * (2 * B).size + 1) := by
        calc B ^ L_max ≤ (2 * B) ^ L_max := Nat.pow_le_pow_left (by omega) _
          _ ≤ (2 ^ (2 * B).size) ^ L_max := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
          _ = 2 ^ ((2 * B).size * L_max) := by rw [← pow_mul]
          _ = 2 ^ (L_max * (2 * B).size) := by rw [Nat.mul_comm]
          _ < 2 ^ (L_max * (2 * B).size + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      exact Nat.size_le.mpr h1
    have hj_sz : (encNat j).length ≤ L_max * (2 * B).size + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : (2 * B) ^ L_max < 2 ^ (L_max * (2 * B).size + 1) := by
        calc (2 * B) ^ L_max ≤ (2 ^ (2 * B).size) ^ L_max :=
              Nat.pow_le_pow_left (Nat.lt_size_self _).le _
          _ = 2 ^ ((2 * B).size * L_max) := by rw [← pow_mul]
          _ = 2 ^ (L_max * (2 * B).size) := by rw [Nat.mul_comm]
          _ < 2 ^ (L_max * (2 * B).size + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      exact (Nat.size_le_size hj).trans (Nat.size_le.mpr h1)
    have hN1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
    have hN2 : x.G.n + 1 ≤ (x.G.n + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hN1
    have hpw : 1 ≤ (x.G.n + 1) ^ 2 := hN1.trans hN2
    have hL_mul : L_max * (2 * B).size ≤ (2 ^ k + d + 2) * (2 * B).size * (x.G.n + 1) := by
      calc _ ≤ ((2 ^ k + d + 2) * (x.G.n + 1)) * (2 * B).size := Nat.mul_le_mul_right _ hL1
        _ = (2 ^ k + d + 2) * (2 * B).size * (x.G.n + 1) := by ring
    have hC_ge : 16 * (5 * k + 32) * (x.G.n + 1) ^ 2 +
        16 * (2 ^ k + d + 2) * ((2 * B).size + 2) * (x.G.n + 1) ^ 2 +
        128 * (w.length + 1) * (x.G.n + 1) ^ 2 ≤
        C_sm * (w.length + 1) * (x.G.n + 1) ^ 2 := by
      have h1 : 1 ≤ w.length + 1 := Nat.succ_pos _
      have h2 := Nat.mul_le_mul_left
        (16 * (5 * k + 32) + 16 * (2 ^ k + d + 2) * ((2 * B).size + 2))
        (Nat.le_mul_of_pos_left ((x.G.n + 1) ^ 2) h1)
      have h3 : C_sm * (w.length + 1) * (x.G.n + 1) ^ 2 =
          (16 * (5 * k + 32) + 16 * (2 ^ k + d + 2) * ((2 * B).size + 2)) *
            ((w.length + 1) * (x.G.n + 1) ^ 2) +
          128 * (w.length + 1) * (x.G.n + 1) ^ 2 := by dsimp only [C_sm]; ring
      have h4 : (16 * (5 * k + 32) + 16 * (2 ^ k + d + 2) * ((2 * B).size + 2)) *
          (x.G.n + 1) ^ 2 =
          16 * (5 * k + 32) * (x.G.n + 1) ^ 2 +
          16 * (2 ^ k + d + 2) * ((2 * B).size + 2) * (x.G.n + 1) ^ 2 := by ring
      omega
    have hsum1 : 8 * (encProfileInput k x).length ≤ 16 * (5 * k + 32) * (x.G.n + 1) ^ 2 := by
      have h1 : 16 * (5 * k + 32) * (x.G.n + 1) ^ 2 =
          16 * ((5 * k + 32) * (x.G.n + 1) ^ 2) := by ring
      omega
    have hsum2 : 8 * thresh + 8 * L_max + 8 * (encNat (B ^ L_max)).length +
        8 * (encNat j).length ≤
        16 * (2 ^ k + d + 2) * ((2 * B).size + 2) * (x.G.n + 1) ^ 2 := by
      have hpos : 2 ≤ 2 ^ k + d + 2 := Nat.le_add_left 2 _
      have hA : 8 * (x.G.n + 1) + 16 ≤ 24 * (x.G.n + 1) := by omega
      have hB : 24 * (x.G.n + 1) + 8 * ((2 ^ k + d + 2) * (x.G.n + 1)) ≤
          32 * (2 ^ k + d + 2) * (x.G.n + 1) := by
        have h1 : 24 * (x.G.n + 1) ≤ 24 * (2 ^ k + d + 2) * (x.G.n + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 24 (by omega))
        have h2 : 32 * (2 ^ k + d + 2) * (x.G.n + 1) =
            24 * (2 ^ k + d + 2) * (x.G.n + 1) + 8 * ((2 ^ k + d + 2) * (x.G.n + 1)) := by ring
        omega
      have hdist : 16 * (2 ^ k + d + 2) * ((2 * B).size + 2) * (x.G.n + 1) =
          16 * ((2 ^ k + d + 2) * (2 * B).size * (x.G.n + 1)) +
          32 * (2 ^ k + d + 2) * (x.G.n + 1) := by ring
      have hle1 : 8 * thresh + 8 * L_max + 8 * (encNat (B ^ L_max)).length +
          8 * (encNat j).length ≤
          16 * (2 ^ k + d + 2) * ((2 * B).size + 2) * (x.G.n + 1) := by omega
      exact hle1.trans (Nat.mul_le_mul_left _ hN2)
    have hsum3 : 8 * w.length + 64 ≤ 128 * (w.length + 1) * (x.G.n + 1) ^ 2 := by
      have h1 : 8 * w.length + 64 ≤ 128 * (w.length + 1) := by omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hpw)
    omega
  let R_it (p : ProfileInput k × List Bool) : ℕ :=
    let x := p.1
    let thresh := (x.G.n + D_lam - 1) / D_lam
    let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
    (2 ^ (x.G.n - thresh) + 2 ^ k * Sx + (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) + 1) *
      ((k + 4) * (x.G.n + 1)) ^ d_e +
    (C_sm * (p.2.length + 1) * (x.G.n + 1) ^ 2) ^ d_sm +
    C_H * (Sx + 1) * (x.G.n + 1)
  let B_it (p : ProfileInput k × List Bool) : ℕ :=
    let x := p.1
    let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
    2 * (C_H * (Sx + 1) * (x.G.n + 1)) + C_sm * (p.2.length + 1) * (x.G.n + 1) ^ 2 + 1
  have hstep_uni : ∀ (p : ProfileInput k × List Bool) (j : ℕ),
      let x := p.1
      let thresh := (x.G.n + D_lam - 1) / D_lam
      let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
      j ≤ (2 * B) ^ L_max →
      let st := (degenVerifierStep k num den d c alg_z)^[j]
        (preprocessForcing k num den x, (((x, (thresh, L_max)), (p.2, B ^ L_max)), (0, false)))
      (2 ^ (st.2.1.1.1.G.n - st.2.1.1.2.1) + st.1.length +
        (k ^ (2 ^ k * st.2.1.1.2.1) + 1) * (R_z st.2.1.1.1.G.n + 1) + 1) *
      (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 +
        st.2.1.1.2.1 + 1) ^ d_e +
      ((encSmall st.2).length + 1) ^ d_sm + (encForcingTable st.1).length ≤ R_it p ∧
      (encSt st).length ≤ B_it p := by
    rintro ⟨x, w⟩ j; dsimp only; intro hj
    set thresh := (x.G.n + D_lam - 1) / D_lam
    set L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    set st := (degenVerifierStep k num den d c alg_z)^[j]
      (preprocessForcing k num den x, (((x, (thresh, L_max)), (w, B ^ L_max)), (0, false)))
    obtain ⟨h1, h2, _, _⟩ := degenVerifierStep_iter_spec k num den d c alg_z
      (preprocessForcing k num den x) (((x, (thresh, L_max)), (w, B ^ L_max))) j
    obtain ⟨hHenc, hHlen, hHlm⟩ := hH_enc_le x
    have hsm := hsmall_len (x, w) j hj
    have hth1 : thresh ≤ x.G.n + 1 := hth_le_n x
    have hsm_pow : ((encSmall st.2).length + 1) ^ d_sm ≤
        (C_sm * (w.length + 1) * (x.G.n + 1) ^ 2) ^ d_sm := Nat.pow_le_pow_left hsm d_sm
    have hM_le : x.G.n + listMax (fun e => e.1.length + e.2.length)
        (preprocessForcing k num den x) + thresh + 1 ≤ (k + 4) * (x.G.n + 1) := by
      have hk_le : k ≤ k * (x.G.n + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos _)
      have hdist : (k + 4) * (x.G.n + 1) = k * (x.G.n + 1) + 4 * x.G.n + 4 := by ring
      omega
    have hterm1 :
        (2 ^ (st.2.1.1.1.G.n - st.2.1.1.2.1) + st.1.length +
          (k ^ (2 ^ k * st.2.1.1.2.1) + 1) * (R_z st.2.1.1.1.G.n + 1) + 1) *
        (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 +
          st.2.1.1.2.1 + 1) ^ d_e ≤
        (2 ^ (x.G.n - thresh) + 2 ^ k *
          (∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) +
          (k ^ (2 ^ k * thresh) + 1) * (R_z x.G.n + 1) + 1) *
        ((k + 4) * (x.G.n + 1)) ^ d_e := by
      rw [h1, h2]; dsimp only
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hM_le d_e)
    refine ⟨?_, ?_⟩
    · dsimp only [R_it]
      exact Nat.add_le_add (Nat.add_le_add hterm1 hsm_pow) (by rw [h1]; exact hHenc)
    · dsimp only [encSt, B_it]; rw [length_encPair, h1, Nat.add_right_comm]
      exact Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left 2 hHenc) ((Nat.le_succ _).trans hsm)) 1
  have _ : Inhabited (ProfileInput k) :=
    ⟨⟨⟨0, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ hi _ _ => absurd hi (Nat.not_lt_zero _)⟩, ⟨fun _ => 0, by simp⟩⟩⟩
  have hiter := ComputableInO.iterate hcount_o hinit_o hstep_o (R := R_it) (Q := R_it) (B := B_it)
    (fun p j hj => (hstep_uni p j hj).1)
    (fun p j hj => (hstep_uni p j hj).1)
    (fun p j hj => (hstep_uni p j hj).2)
  have hext : ComputableInO
      (fun st : ForcingTable × (((ProfileInput k × (ℕ × ℕ)) × (List Bool × ℕ)) × (ℕ × Bool)) =>
        st.2.2.2) encSt encBool
      (fun st => 4 * (encSt st).length + 4) (fun st => 4 * (encSt st).length + 4) := by
    have h1 := (ComputableInO.snd encNat encBool).comp
      ((ComputableInO.snd encCtx (encPair encNat encBool)).comp
        (ComputableInO.snd encForcingTable encSmall))
    refine h1.mono 1 (fun st => ?_) (fun st => ?_)
    all_goals
      dsimp only [Function.comp_apply, encSt, encSmall]
      rw [length_encPair, length_encPair]
      omega
  have hiter_ext := hext.comp hiter
  have hfin : ComputableInO (degenVerifier k num den d c D_lam alg_z) encIn encBool _ _ :=
    (ComputableInO.ite (h0_deg.inO.comp hxfst)
      (ComputableInO.const (encIn := encIn) (encMid := encBool) true) hiter_ext).of_enc_eq
      fun p => by
        dsimp only [degenVerifier, Function.comp_apply]
        by_cases h : p.1.G.n = 0 <;> simp [h, B]
  let d_x := max (max d_0 d_tot) (max d_xthL d_Bp)
  let d_p := max (max (max d_e d_prep) (2 * d_w + 4)) (2 * d_x + 4)
  obtain ⟨K, hbd_both⟩ :=
    degenVerifier_mono_bound k num den d c D_lam d_0 d_tot d_xthL d_Bp d_prep d_sm d_e R_z hD1
  refine ⟨d_p, hfin.mono K (fun p => ?_) (fun p => ?_)⟩
  · have h := hbd_both p
    have hstF := (hstep_uni p ((2 * B) ^
      ((2 ^ k * ((p.1.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1)) le_rfl).2
    dsimp only [Function.comp_apply, R_it, B_it, B, C_sm, C_H, encIn, d_x, d_p, d_w] at h hstF ⊢
    split_ifs at h ⊢ <;> omega
  · have h := hbd_both p
    have hstF := (hstep_uni p ((2 * B) ^
      ((2 ^ k * ((p.1.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1)) le_rfl).2
    have hnat_sq : (encNat ((2 * B) ^
        ((2 ^ k * ((p.1.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1))).length ≤
        ((encNat ((2 * B) ^
          ((2 ^ k * ((p.1.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1))).length +
          1) ^ 2 := by
      rw [sq]; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hsub_loop : R_it p + B_it p +
        (encNat ((2 * B) ^
          ((2 ^ k * ((p.1.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1))).length ≤
        ((2 * B) ^
          ((2 ^ k * ((p.1.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1) + 1) *
          (R_it p + B_it p +
            ((encNat ((2 * B) ^
              ((2 ^ k * ((p.1.G.n + D_lam - 1) / D_lam) + (d - c) - 1) / (d - c) + 1))).length +
              1) ^ 2) :=
      (Nat.add_le_add_left hnat_sq _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [Function.comp_apply, R_it, B_it, B, C_sm, C_H, encIn, d_x, d_p, d_w]
      at h hstF hsub_loop ⊢
    split_ifs at h ⊢ <;> omega

end Papers.arxiv_2607_27159
