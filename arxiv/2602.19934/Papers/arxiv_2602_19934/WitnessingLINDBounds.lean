module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.WitnessingLINDModel
import Papers.arxiv_2602_19934.WitnessingLINDCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Nat.Size

/-!
# Size, Round-Count, and Emitted-Query Bounds for the Sequential Student Interpreter

This module proves uniform bit-size, cache-entry-size, emitted-query-size, and `poly(b)`
round-count bounds for the dynamic-cursor interpreter `evalStageFunc` / `evalSeqTerm`
(`WitnessingLINDModel.lean`), together with the encoding-length envelope `length_seqStateEnc_le`
and the emitted-query round lower bound `evalSeqTerm_emitted_gt`.
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Encoding for `SeqEvalState = ℕ × List (ℕ × ℕ) × Option (List Bool)` with unary round counter.
-/
abbrev seqStateEnc : SeqEvalState ↪ List Bool :=
  encPair encUnary (encPair cacheEnc (encOption encBits))

/-- Input encoding for stage-`k` function evaluators `(x₀, hist, st, args)`. -/
abbrev seqFuncInEnc (m : ℕ) :
    (ℕ × List (List (List Bool)) × SeqEvalState × (Fin m → ℕ)) ↪ List Bool :=
  encPair encNat (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat m)))

theorem length_seqFuncInEnc {m : ℕ}
    (p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin m → ℕ)) :
    (seqFuncInEnc m p).length =
      2 * p.1.size + 1 + (2 * (encList (encList encBits) p.2.1).length + 1 +
        (2 * (seqStateEnc p.2.2.1).length + 1 + (encFinVec encNat m p.2.2.2).length)) := by
  simp only [seqFuncInEnc, length_encPair, length_encNat_eq_size]

/-- Input encoding for colimit term evaluators `(x₀, hist, st)`. -/
abbrev seqTermInEnc : (ℕ × List (List (List Bool)) × SeqEvalState) ↪ List Bool :=
  encPair encNat (encPair (encList (encList encBits)) seqStateEnc)


theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem sum_size_le_length_encFinVec {m : ℕ} (v : Fin m → ℕ) :
    ∑ j : Fin m, (v j).size ≤ (encFinVec encNat m v).length := by
  rw [encFinVec_apply]
  have h1 := sum_length_le_length_encList encNat (List.ofFn v)
  have h2 : ((List.ofFn v).map fun a => (encNat a).length).sum = ∑ j : Fin m, (v j).size := by
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => length_encNat_eq_size (v j)
  rw [h2] at h1
  exact h1

theorem list_length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega


/-! ### Unconditional bit-size, cache-size, and `poly(b)` round-count bounds -/

/-- Uniform state-transition bounds on `SeqEvalState` relative to input size parameter `N` and
bound function `b`. -/
def StateBounds (b : PVFunc 0 1) (N : ℕ) (st st' : SeqEvalState) (Cq Dq M E : ℕ) : Prop :=
  st.1 ≤ st'.1 ∧
  st'.1 - st.1 ≤ M * (b.fn ![N] + 1) ^ E ∧
  (∃ suf : List (ℕ × ℕ), st'.2.1 = st.2.1 ++ suf ∧
    ∀ p ∈ suf, p.1.size ≤ Cq * (N + 1) ^ Dq ∧ p.2.size ≤ Cq * (N + 1) ^ Dq) ∧
  (st.2.2 = none → ∀ q, st'.2.2 = some q → q.length ≤ Cq * (N + 1) ^ Dq) ∧
  (st.2.2.isSome = true → st' = st)

theorem stateBounds_rounds_le {b : PVFunc 0 1} {N Cq Dq M E : ℕ} {st st' : SeqEvalState}
    (h : StateBounds b N st st' Cq Dq M E) : st'.1 - st.1 ≤ M * (b.fn ![N] + 1) ^ E :=
  h.2.1

theorem stateBounds_refl (b : PVFunc 0 1) (N : ℕ) (st : SeqEvalState) :
    StateBounds b N st st 0 0 0 0 :=
  ⟨le_rfl, by simp, ⟨[], by simp, fun _ h => by simp at h⟩,
    (fun hs _ hq => by rw [hs] at hq; cases hq), fun _ => rfl⟩

theorem stateBounds_mono {b : PVFunc 0 1} (hb : IsValidBound b)
    {N N' C₁ D₁ M₁ E₁ C₂ D₂ M₂ E₂ : ℕ} {st st' : SeqEvalState}
    (h : StateBounds b N st st' C₁ D₁ M₁ E₁)
    (hN : N ≤ N') (hC : C₁ ≤ C₂) (hD : D₁ ≤ D₂) (hM : M₁ ≤ M₂) (hE : E₁ ≤ E₂) :
    StateBounds b N' st st' C₂ D₂ M₂ E₂ := by
  have hpol : C₁ * (N + 1) ^ D₁ ≤ C₂ * (N' + 1) ^ D₂ :=
    Nat.mul_le_mul hC ((Nat.pow_le_pow_left (by omega) D₁).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hD))
  have hbN : b.fn ![N] + 1 ≤ b.fn ![N'] + 1 := Nat.add_le_add_right (hb.mono N N' hN) 1
  have hrnd : M₁ * (b.fn ![N] + 1) ^ E₁ ≤ M₂ * (b.fn ![N'] + 1) ^ E₂ :=
    Nat.mul_le_mul hM ((Nat.pow_le_pow_left hbN E₁).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hE))
  rcases h with ⟨h1, h2, ⟨suf, hsuf, hmem⟩, hq, hnoop⟩
  exact ⟨h1, h2.trans hrnd,
    ⟨suf, hsuf, fun p hp => ⟨(hmem p hp).1.trans hpol, (hmem p hp).2.trans hpol⟩⟩,
    fun hs q hqs => (hq hs q hqs).trans hpol, hnoop⟩

theorem stateBounds_trans {b : PVFunc 0 1} {N C₁ D₁ M₁ E₁ C₂ D₂ M₂ E₂ : ℕ}
    {s₁ s₂ s₃ : SeqEvalState}
    (h₁ : StateBounds b N s₁ s₂ C₁ D₁ M₁ E₁) (h₂ : StateBounds b N s₂ s₃ C₂ D₂ M₂ E₂) :
    StateBounds b N s₁ s₃ (max C₁ C₂) (max D₁ D₂) (M₁ + M₂) (max E₁ E₂) := by
  have h1p : C₁ * (N + 1) ^ D₁ ≤ max C₁ C₂ * (N + 1) ^ max D₁ D₂ :=
    Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have h2p : C₂ * (N + 1) ^ D₂ ≤ max C₁ C₂ * (N + 1) ^ max D₁ D₂ :=
    Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  have h1r : M₁ * (b.fn ![N] + 1) ^ E₁ ≤ M₁ * (b.fn ![N] + 1) ^ max E₁ E₂ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have h2r : M₂ * (b.fn ![N] + 1) ^ E₂ ≤ M₂ * (b.fn ![N] + 1) ^ max E₁ E₂ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  rcases h₁ with ⟨a1, a2, ⟨sf1, hsf1, hm1⟩, aq, anoop⟩
  rcases h₂ with ⟨b1, b2, ⟨sf2, hsf2, hm2⟩, bq, bnoop⟩
  refine ⟨a1.trans b1, ?_, ⟨sf1 ++ sf2, by rw [hsf2, hsf1, List.append_assoc], fun p hp => ?_⟩,
    fun hs q hq => ?_, fun hs => by have h := anoop hs; rw [h] at bnoop; exact bnoop hs⟩
  · have hadd : s₃.1 - s₁.1 = (s₃.1 - s₂.1) + (s₂.1 - s₁.1) := by omega
    rw [hadd, add_mul]; omega
  · rcases List.mem_append.mp hp with h | h
    · exact ⟨(hm1 p h).1.trans h1p, (hm1 p h).2.trans h1p⟩
    · exact ⟨(hm2 p h).1.trans h2p, (hm2 p h).2.trans h2p⟩
  · cases h2e : s₂.2.2 with
    | none => exact (bq h2e q hq).trans h2p
    | some q' =>
      have heq := bnoop (by simp [h2e])
      rw [heq, h2e] at hq
      cases hq
      exact (aq hs q h2e).trans h1p

theorem stateBounds_comp_poly {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n])) (C₀ D₀ Cq Dq M E : ℕ) :
    ∃ Cq' Dq' M' E' : ℕ, ∀ {N N' : ℕ} {st st' : SeqEvalState},
      N' ≤ C₀ * (N + 1) ^ D₀ → StateBounds b N' st st' Cq Dq M E →
      StateBounds b N st st' Cq' Dq' M' E' := by
  obtain ⟨Mb, Eb, hMb⟩ := hasSquarePolyDoubling_comp_poly (fun u v huv => hb.mono u v huv) hsq C₀ D₀
  refine ⟨Cq * (C₀ + 1) ^ Dq, D₀ * Dq, M * Mb ^ E, Eb * E, fun {N N' st st'} hle h => ?_⟩
  have hN1 : N' + 1 ≤ (C₀ + 1) * (N + 1) ^ D₀ := by
    have hpos : 1 ≤ (N + 1) ^ D₀ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hpol : Cq * (N' + 1) ^ Dq ≤ Cq * (C₀ + 1) ^ Dq * (N + 1) ^ (D₀ * Dq) := by
    calc Cq * (N' + 1) ^ Dq ≤ Cq * ((C₀ + 1) * (N + 1) ^ D₀) ^ Dq :=
          Nat.mul_le_mul_left Cq (Nat.pow_le_pow_left hN1 Dq)
      _ = Cq * (C₀ + 1) ^ Dq * (N + 1) ^ (D₀ * Dq) := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hbN : b.fn ![N'] + 1 ≤ Mb * (b.fn ![N] + 1) ^ Eb :=
    (Nat.add_le_add_right (hb.mono _ _ hle) 1).trans (hMb N)
  have hrnd : M * (b.fn ![N'] + 1) ^ E ≤ M * Mb ^ E * (b.fn ![N] + 1) ^ (Eb * E) := by
    calc M * (b.fn ![N'] + 1) ^ E ≤ M * (Mb * (b.fn ![N] + 1) ^ Eb) ^ E :=
          Nat.mul_le_mul_left M (Nat.pow_le_pow_left hbN E)
      _ = M * Mb ^ E * (b.fn ![N] + 1) ^ (Eb * E) := by rw [mul_pow, ← pow_mul, mul_assoc]
  rcases h with ⟨h1, h2, ⟨suf, hsuf, hmem⟩, hq, hnoop⟩
  exact ⟨h1, h2.trans hrnd,
    ⟨suf, hsuf, fun p hp => ⟨(hmem p hp).1.trans hpol, (hmem p hp).2.trans hpol⟩⟩,
    fun hs q hqs => (hq hs q hqs).trans hpol, hnoop⟩

/-- Combined bit-size and state-transition bounds for all stage-`k` function symbols. -/
def StageBounds {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2) (k : ℕ) : Prop :=
  ∀ {m : ℕ} (f : PVSeqFuncStage i k m),
    ∃ Cv Dv Cq Dq M E : ℕ, ∀ x₀ hist st args,
      let N := x₀.size + ∑ j : Fin m, (args j).size
      let res := evalStageFunc b tBound k f x₀ hist st args
      res.1.size ≤ Cv * (N + 1) ^ Dv ∧ StateBounds b N st res.2 Cq Dq M E

private theorem evalSeqVecAux_bounds {k : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    {es : Fin k → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState}
    {x₀ : ℕ} {N : ℕ}
    (hes : ∀ j : Fin k, ∃ Cv Dv Cq Dq M E : ℕ, ∀ hist st,
      (es j x₀ hist st).1.size ≤ Cv * (N + 1) ^ Dv ∧
      StateBounds b N st (es j x₀ hist st).2 Cq Dq M E) :
    ∃ Cv Dv Cq Dq M E : ℕ, ∀ hist st,
      (∑ j : Fin k, ((evalSeqVecAux es x₀ hist st).1 j).size) ≤ Cv * (N + 1) ^ Dv ∧
      StateBounds b N st (evalSeqVecAux es x₀ hist st).2 Cq Dq M E := by
  induction k with
  | zero =>
    refine ⟨0, 0, 0, 0, 0, 0, fun _ st => ⟨by simp, stateBounds_refl b N st⟩⟩
  | succ k ih =>
    obtain ⟨Cv0, Dv0, Cq0, Dq0, M0, E0, h0⟩ := hes 0
    obtain ⟨Cvr, Dvr, Cqr, Dqr, Mr, Er, hr⟩ := ih (es := fun j => es j.succ) (fun j => hes j.succ)
    refine ⟨Cv0 + Cvr, max Dv0 Dvr, max Cq0 Cqr, max Dq0 Dqr, M0 + Mr, max E0 Er, fun hist st => ?_⟩
    simp only [evalSeqVecAux_succ]
    split_ifs with hstop
    · refine ⟨by simp, stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
    · have h0' := h0 hist st
      have hr' := hr hist (es 0 x₀ hist st).2
      refine ⟨?_, stateBounds_trans h0'.2 hr'.2⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have ha : (es 0 x₀ hist st).1.size ≤ Cv0 * (N + 1) ^ max Dv0 Dvr :=
        h0'.1.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hb' : ∑ j : Fin k, ((evalSeqVecAux (fun j => es j.succ) x₀ hist
          (es 0 x₀ hist st).2).1 j).size ≤ Cvr * (N + 1) ^ max Dv0 Dvr :=
        hr'.1.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      rw [add_mul]; omega

theorem evalStageTermAux_bounds {i k : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n])) {tBound : PVFunc i 2}
    (hk : StageBounds b tBound k) {α : Type} [Fintype α] (t : (PVSeqLangStage i k).Term α) :
    ∃ Cv Dv Cq Dq M E : ℕ, ∀ x₀ hist st (v : α → ℕ),
      let N := x₀.size + ∑ a : α, (v a).size
      let res := evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st
      res.1.size ≤ Cv * (N + 1) ^ Dv ∧ StateBounds b N st res.2 Cq Dq M E := by
  induction t with
  | var a =>
    refine ⟨1, 1, 0, 0, 0, 0, fun x₀ hist st v => ?_⟩
    simp only [evalStageTermAux_var]
    split_ifs
    · exact ⟨by simp, stateBounds_refl b _ st⟩
    · refine ⟨?_, stateBounds_refl b _ st⟩
      have hle : (v a).size ≤ ∑ a' : α, (v a').size :=
        Finset.single_le_sum (f := fun a' => (v a').size) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      simp only [one_mul, pow_one]; omega
  | func f ts ih =>
    rename_i l
    choose CvT DvT CqT DqT MT ET hT using ih
    obtain ⟨CvF, DvF, CqF, DqF, MF, EF, hF⟩ := hk f
    let Csum := ∑ j : Fin l, CvT j
    let Dsum := Finset.univ.sup DvT
    let CqA := Finset.univ.sup CqT
    let DqA := Finset.univ.sup DqT
    let MA := ∑ j : Fin l, MT j
    let EA := Finset.univ.sup ET
    let Cargs := Csum + 1
    let Dargs := max Dsum 1
    obtain ⟨CqF', DqF', MF', EF', hLift⟩ :=
      stateBounds_comp_poly hb hsq Cargs Dargs CqF DqF MF EF
    refine ⟨CvF * (Cargs + 1) ^ DvF, Dargs * DvF, max CqA CqF', max DqA DqF', MA + MF',
      max EA EF', fun x₀ hist st v => ?_⟩
    let N := x₀.size + ∑ a : α, (v a).size
    have hvec : ∀ (r : ℕ) (ts' : Fin r → (PVSeqLangStage i k).Term α)
        (Cs Ds Cqs Dqs Ms Es : Fin r → ℕ),
        (∀ j hist' st',
          (evalStageTermAux (evalStageFunc b tBound k) v (ts' j) x₀ hist' st').1.size ≤
            Cs j * (N + 1) ^ Ds j ∧
          StateBounds b N st'
            (evalStageTermAux (evalStageFunc b tBound k) v (ts' j) x₀ hist' st').2
            (Cqs j) (Dqs j) (Ms j) (Es j)) →
        ∀ hist' st',
          (∑ j : Fin r,
            ((evalSeqVecAux (fun j => evalStageTermAux (evalStageFunc b tBound k) v (ts' j))
              x₀ hist' st').1 j).size) ≤ (∑ j : Fin r, Cs j) * (N + 1) ^ (Finset.univ.sup Ds) ∧
          StateBounds b N st'
            (evalSeqVecAux (fun j => evalStageTermAux (evalStageFunc b tBound k) v (ts' j))
              x₀ hist' st').2
            (Finset.univ.sup Cqs) (Finset.univ.sup Dqs)
            (∑ j : Fin r, Ms j) (Finset.univ.sup Es) := by
      intro r
      induction r with
      | zero =>
        intro _ _ _ _ _ _ _ _ _ st'
        exact ⟨by simp, stateBounds_refl b N st'⟩
      | succ r ihr =>
        intro ts' Cs Ds Cqs Dqs Ms Es hAll hist' st'
        simp only [evalSeqVecAux_succ]
        split_ifs with hstop
        · exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b N st') le_rfl (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
        · have h0 := hAll 0 hist' st'
          have hRest := ihr (fun j => ts' j.succ) (fun j => Cs j.succ) (fun j => Ds j.succ)
            (fun j => Cqs j.succ) (fun j => Dqs j.succ) (fun j => Ms j.succ) (fun j => Es j.succ)
            (fun j => hAll j.succ) hist'
            (evalStageTermAux (evalStageFunc b tBound k) v (ts' 0) x₀ hist' st').2
          have hsupD0 : Ds 0 ≤ Finset.univ.sup Ds := Finset.le_sup (Finset.mem_univ 0)
          have hsupDr : Finset.univ.sup (fun j : Fin r => Ds j.succ) ≤ Finset.univ.sup Ds :=
            Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ j.succ)
          have hsupCq0 : Cqs 0 ≤ Finset.univ.sup Cqs := Finset.le_sup (Finset.mem_univ 0)
          have hsupCqr : Finset.univ.sup (fun j : Fin r => Cqs j.succ) ≤ Finset.univ.sup Cqs :=
            Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ j.succ)
          have hsupDq0 : Dqs 0 ≤ Finset.univ.sup Dqs := Finset.le_sup (Finset.mem_univ 0)
          have hsupDqr : Finset.univ.sup (fun j : Fin r => Dqs j.succ) ≤ Finset.univ.sup Dqs :=
            Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ j.succ)
          have hsupE0 : Es 0 ≤ Finset.univ.sup Es := Finset.le_sup (Finset.mem_univ 0)
          have hsupEr : Finset.univ.sup (fun j : Fin r => Es j.succ) ≤ Finset.univ.sup Es :=
            Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ j.succ)
          refine ⟨?_, ?_⟩
          · rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := Cs), add_mul]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have ha := h0.1.trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.succ_pos _) hsupD0))
            have hb' := hRest.1.trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.succ_pos _) hsupDr))
            exact Nat.add_le_add ha hb'
          · have htr := stateBounds_trans h0.2 hRest.2
            refine stateBounds_mono hb htr le_rfl (max_le hsupCq0 hsupCqr)
              (max_le hsupDq0 hsupDqr) ?_ (max_le hsupE0 hsupEr)
            rw [Fin.sum_univ_succ (f := Ms)]
    have hArgs := hvec l ts CvT DvT CqT DqT MT ET (fun j hist' st' => hT j x₀ hist' st' v) hist st
    refine (congrArg (fun r => r.1.size ≤ CvF * (Cargs + 1) ^ DvF * (N + 1) ^ (Dargs * DvF) ∧
      StateBounds b N st r.2 (max CqA CqF') (max DqA DqF') (MA + MF') (max EA EF'))
      (evalStageTermAux_func (evalStageFunc b tBound k) v f ts x₀ hist st)).mpr ?_
    dsimp only
    split_ifs with h1 h2
    · exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
    · exact ⟨by simp, stateBounds_mono hb hArgs.2 le_rfl (le_max_left _ _) (le_max_left _ _)
        (Nat.le_add_right _ _) (le_max_left _ _)⟩
    · set rArgs := evalSeqVecAux (fun j => evalStageTermAux (evalStageFunc b tBound k) v (ts j))
        x₀ hist st
      have hRes := hF x₀ hist rArgs.2 rArgs.1
      have hNargs : x₀.size + ∑ j : Fin l, (rArgs.1 j).size ≤ Cargs * (N + 1) ^ Dargs := by
        have hx : x₀.size ≤ (N + 1) ^ Dargs := by
          calc x₀.size ≤ N + 1 := by omega
            _ = (N + 1) ^ 1 := (pow_one _).symm
            _ ≤ (N + 1) ^ Dargs := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
        have hsum : ∑ j : Fin l, (rArgs.1 j).size ≤ Csum * (N + 1) ^ Dargs :=
          hArgs.1.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
        dsimp only [Cargs]; rw [add_mul, one_mul]; omega
      have hNargs1 : x₀.size + ∑ j : Fin l, (rArgs.1 j).size + 1 ≤
          (Cargs + 1) * (N + 1) ^ Dargs := by
        have hpos : 1 ≤ (N + 1) ^ Dargs := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      refine ⟨?_, stateBounds_trans hArgs.2 (hLift hNargs hRes.2)⟩
      calc (evalStageFunc b tBound k f x₀ hist rArgs.2 rArgs.1).1.size
          ≤ CvF * (x₀.size + ∑ j : Fin l, (rArgs.1 j).size + 1) ^ DvF := hRes.1
        _ ≤ CvF * ((Cargs + 1) * (N + 1) ^ Dargs) ^ DvF :=
            Nat.mul_le_mul_left CvF (Nat.pow_le_pow_left hNargs1 DvF)
        _ = CvF * (Cargs + 1) ^ DvF * (N + 1) ^ (Dargs * DvF) := by
            rw [mul_pow, ← pow_mul, mul_assoc]

theorem evalStageQFAux_bounds {i k : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n])) {tBound : PVFunc i 2}
    (hk : StageBounds b tBound k) {α : Type} [Fintype α] :
    ∀ {r : ℕ} (φ : (PVSeqLangStage i k).BoundedFormula α r),
      ∃ Cq Dq M E : ℕ, ∀ x₀ hist st (v : α → ℕ) (xs : Fin r → ℕ),
        let N := x₀.size + ∑ a : α, (v a).size + ∑ j : Fin r, (xs j).size
        StateBounds b N st (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st).2
          Cq Dq M E := by
  intro r φ
  induction φ with
  | falsum =>
    exact ⟨0, 0, 0, 0, fun _ _ st _ _ => stateBounds_refl b _ st⟩
  | equal t₁ t₂ =>
    obtain ⟨_, _, Cq1, Dq1, M1, E1, h1⟩ := evalStageTermAux_bounds hb hsq hk t₁
    obtain ⟨_, _, Cq2, Dq2, M2, E2, h2⟩ := evalStageTermAux_bounds hb hsq hk t₂
    refine ⟨max Cq1 Cq2, max Dq1 Dq2, M1 + M2, max E1 E2, fun x₀ hist st v xs => ?_⟩
    simp only [evalStageQFAux_equal]
    split_ifs
    · exact stateBounds_mono hb (stateBounds_refl b _ st) le_rfl (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _)
    · have hsum : x₀.size + ∑ u : α ⊕ Fin _, (Sum.elim v xs u).size =
          x₀.size + ∑ a : α, (v a).size + ∑ j : Fin _, (xs j).size := by
        rw [Fintype.sum_sum_type, add_assoc]; rfl
      have hb1 := (h1 x₀ hist st (Sum.elim v xs)).2
      have hb2 := (h2 x₀ hist (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₁
        x₀ hist st).2 (Sum.elim v xs)).2
      rw [hsum] at hb1 hb2
      exact stateBounds_trans hb1 hb2
  | rel R ts =>
    cases R
    obtain ⟨_, _, Cq1, Dq1, M1, E1, h1⟩ := evalStageTermAux_bounds hb hsq hk (ts 0)
    obtain ⟨_, _, Cq2, Dq2, M2, E2, h2⟩ := evalStageTermAux_bounds hb hsq hk (ts 1)
    refine ⟨max Cq1 Cq2, max Dq1 Dq2, M1 + M2, max E1 E2, fun x₀ hist st v xs => ?_⟩
    simp only [evalStageQFAux_rel]
    split_ifs
    · exact stateBounds_mono hb (stateBounds_refl b _ st) le_rfl (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _)
    · have hsum : x₀.size + ∑ u : α ⊕ Fin _, (Sum.elim v xs u).size =
          x₀.size + ∑ a : α, (v a).size + ∑ j : Fin _, (xs j).size := by
        rw [Fintype.sum_sum_type, add_assoc]; rfl
      have hb1 := (h1 x₀ hist st (Sum.elim v xs)).2
      have hb2 := (h2 x₀ hist (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 0)
        x₀ hist st).2 (Sum.elim v xs)).2
      rw [hsum] at hb1 hb2
      exact stateBounds_trans hb1 hb2
  | imp φ₁ φ₂ ih1 ih2 =>
    obtain ⟨Cq1, Dq1, M1, E1, h1⟩ := ih1
    obtain ⟨Cq2, Dq2, M2, E2, h2⟩ := ih2
    refine ⟨max Cq1 Cq2, max Dq1 Dq2, M1 + M2, max E1 E2, fun x₀ hist st v xs => ?_⟩
    simp only [evalStageQFAux_imp]
    split_ifs
    · exact stateBounds_mono hb (stateBounds_refl b _ st) le_rfl (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _)
    · exact stateBounds_trans (h1 x₀ hist st v xs) (h2 x₀ hist _ v xs)
  | all _ _ =>
    exact ⟨0, 0, 0, 0, fun _ _ st _ _ => stateBounds_refl b _ st⟩

theorem stageBounds_all {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n])) (tBound : PVFunc i 2) :
    ∀ k : ℕ, StageBounds b tBound k := by
  obtain ⟨cT, dT, hT⟩ := pvFunc_size_poly_bound tBound
  intro k
  induction k with
  | zero =>
    intro m f
    cases f with
    | pv g =>
      obtain ⟨cG, dG, hG⟩ := pvFunc_size_poly_bound g
      refine ⟨cG, dG, 0, 0, 0, 0, fun x₀ hist st args => ?_⟩
      simp only [evalStageFunc_pv]
      split_ifs
      · exact ⟨by simp, stateBounds_refl b _ st⟩
      · refine ⟨(hG args).trans (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (by omega) dG)),
          stateBounds_refl b _ st⟩
    | alpha =>
      refine ⟨cT, dT, max 1 cT, max 1 dT, 1, 0, fun x₀ hist st args => ?_⟩
      let N := x₀.size + ∑ j : Fin 2, (args j).size
      have harg0 : (args 1).size ≤ N := by
        have : ∑ j : Fin 2, (args j).size = (args 0).size + (args 1).size := Fin.sum_univ_two _
        omega
      have htSz : (tBound.fn ![x₀, args 1]).size ≤ cT * (N + 1) ^ dT := by
        have h1 := hT ![x₀, args 1]
        have h2 : ∑ j : Fin 2, (![x₀, args 1] j).size = x₀.size + (args 1).size := by
          rw [Fin.sum_univ_two]; rfl
        rw [h2] at h1
        have h3 : x₀.size + (args 1).size ≤ N := by
          have : ∑ j : Fin 2, (args j).size = (args 0).size + (args 1).size := Fin.sum_univ_two _
          omega
        exact h1.trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by omega) dT))
      have hargBig : (args 1).size ≤ max 1 cT * (N + 1) ^ max 1 dT := by
        calc (args 1).size ≤ 1 * (N + 1) ^ 1 := by simp; omega
          _ ≤ max 1 cT * (N + 1) ^ max 1 dT :=
              Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _)
                (le_max_left _ _))
      have htBig : (tBound.fn ![x₀, args 1]).size ≤ max 1 cT * (N + 1) ^ max 1 dT :=
        htSz.trans (Nat.mul_le_mul (le_max_right _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      simp only [evalStageFunc_alpha]
      split_ifs with h1 h2 h3
      · exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
      · refine ⟨(Nat.size_le_size (Nat.min_le_right _ _)).trans htSz,
          Nat.le_succ _, by simp, ⟨[(args 1, min _ _)], rfl, fun p hp => ?_⟩,
          (fun _ _ hq => by cases hq), fun hs => (h1 hs).elim⟩
        simp only [List.mem_singleton] at hp; rw [hp]
        exact ⟨hargBig, (Nat.size_le_size (Nat.min_le_right _ _)).trans htBig⟩
      · refine ⟨by simp, Nat.le_succ _, by simp, ⟨[], by simp, fun _ h => by simp at h⟩,
          fun _ q hq => ?_, fun hs => (h1 hs).elim⟩
        cases hq
        have hcb : (codeToBits0 (args 1)).length ≤ 1 * (N + 1) ^ 1 := by
          have := length_codeToBits0_le (args 1); simp only [one_mul, pow_one]; omega
        exact hcb.trans (Nat.mul_le_mul (le_max_left _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      · exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
  | succ k ih =>
    intro m f
    cases f with
    | lift f' => exact ih f'
    | @iter m' stepT bndT =>
      obtain ⟨CvB, DvB, CqB, DqB, MB, EB, hB⟩ := evalStageTermAux_bounds hb hsq ih bndT
      obtain ⟨_, _, CqS, DqS, MS, ES, hS⟩ := evalStageTermAux_bounds hb hsq ih stepT
      let Cw := CvB + 1
      let Dw := max DvB 1
      let CstepArg := Cw + 1
      obtain ⟨CqS', DqS', MS', ES', hLiftS⟩ :=
        stateBounds_comp_poly hb hsq CstepArg Dw CqS DqS MS ES
      let CqAll := max CqS' CqB
      let DqAll := max DqS' DqB
      let MStep := MS' + MB
      let EStep := max ES' EB
      refine ⟨Cw, Dw, CqAll, DqAll, MStep, EStep + 1, fun x₀ hist st args => ?_⟩
      let N := x₀.size + ∑ j : Fin (m' + 3), (args j).size
      refine (congrArg (fun r => r.1.size ≤ Cw * (N + 1) ^ Dw ∧
        StateBounds b N st r.2 CqAll DqAll MStep (EStep + 1))
        (evalStageFunc_iter b tBound stepT bndT x₀ hist st args)).mpr ?_
      set a : Fin m' → ℕ := fun j => args j.castSucc.castSucc.castSucc
      set x := args (Fin.last m').castSucc.castSucc
      set w₀ := args (Fin.last (m' + 1)).castSucc
      set n := args (Fin.last (m' + 2))
      have hNdecomp : N = x₀.size + (∑ j : Fin m', (a j).size) + x.size + w₀.size + n.size := by
        dsimp only [N, a, x, w₀, n]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        omega
      by_cases h1 : st.2.2.isSome
      · simp only [h1, ↓reduceIte]
        exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : n ≤ b.fn ![x.size]
        · simp only [h2, ↓reduceIte]
          have hcnt : boundedNatToUnary x.size n = n :=
            boundedNatToUnary_eq (h2.trans (hb.le_id x.size))
          let stepF : ℕ × ℕ × SeqEvalState → ℕ × ℕ × SeqEvalState := fun s =>
            if s.2.2.2.2.isSome then (s.1 + 1, 0, s.2.2)
            else
              let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1, s.2.1])
                stepT x₀ hist s.2.2
              let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1 + 1])
                bndT x₀ hist r1.2
              (s.1 + 1, min r1.1 r2.1, r2.2)
          have hind : ∀ c : ℕ, c ≤ n →
              (iterFun c stepF (0, w₀, st)).1 = c ∧
              ((iterFun c stepF (0, w₀, st)).2.1).size ≤ Cw * (N + 1) ^ Dw ∧
              StateBounds b N st (iterFun c stepF (0, w₀, st)).2.2
                CqAll DqAll (c * MStep) EStep := by
            intro c
            induction c with
            | zero =>
              intro _
              rw [iterFun_zero]
              refine ⟨rfl, ?_, stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
                (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
              have hw : w₀.size ≤ (N + 1) ^ Dw := by
                calc w₀.size ≤ N + 1 := by omega
                  _ = (N + 1) ^ 1 := (pow_one _).symm
                  _ ≤ (N + 1) ^ Dw := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
              dsimp only [Cw]; rw [add_mul, one_mul]; omega
            | succ c ihc =>
              intro hc
              obtain ⟨hFst, hVal, hSt⟩ := ihc (Nat.le_of_succ_le hc)
              rw [iterFun_succ]
              set prev := iterFun c stepF (0, w₀, st)
              dsimp only [stepF]
              by_cases hstop : prev.2.2.2.2.isSome
              · simp only [hstop, ↓reduceIte]
                refine ⟨by omega, by simp, stateBounds_mono hb hSt le_rfl le_rfl le_rfl ?_ le_rfl⟩
                rw [Nat.succ_mul]; omega
              · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
                have hcLeX : c + 1 ≤ x.size := hc.trans (h2.trans (hb.le_id x.size))
                have hPrevLeX : (prev.1 + 1).size ≤ x.size :=
                  (nat_size_le_self _).trans (by omega)
                have hPrev0LeX : prev.1.size ≤ x.size := (nat_size_le_self _).trans (by omega)
                have hStepN : x₀.size +
                  ∑ u : Fin m' ⊕ Fin 2, (Sum.elim a ![prev.1, prev.2.1] u).size
                    ≤ CstepArg * (N + 1) ^ Dw := by
                  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
                  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  have hN1 : N ≤ (N + 1) ^ Dw := by
                    calc N ≤ N + 1 := Nat.le_succ N
                      _ = (N + 1) ^ 1 := (pow_one _).symm
                      _ ≤ (N + 1) ^ Dw := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
                  dsimp only [CstepArg]; rw [add_mul, one_mul]; omega
                have hBndN : x₀.size + ∑ u : Fin m' ⊕ Fin 1, (Sum.elim a ![prev.1 + 1] u).size
                    ≤ N := by
                  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
                  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
                  omega
                set r1 := evalStageTermAux (evalStageFunc b tBound k)
                  (Sum.elim a ![prev.1, prev.2.1]) stepT x₀ hist prev.2.2
                have hs1 := (hS x₀ hist prev.2.2 (Sum.elim a ![prev.1, prev.2.1])).2
                have hs1L := hLiftS hStepN hs1
                have hb2 := hB x₀ hist r1.2 (Sum.elim a ![prev.1 + 1])
                have hb2St := stateBounds_mono hb hb2.2 hBndN le_rfl le_rfl le_rfl le_rfl
                have hOneStep := stateBounds_trans hs1L hb2St
                have hAll := stateBounds_trans hSt hOneStep
                refine ⟨by omega, ?_, ?_⟩
                · set r2 := evalStageTermAux (evalStageFunc b tBound k)
                    (Sum.elim a ![prev.1 + 1]) bndT x₀ hist r1.2
                  have hmin : (min r1.1 r2.1).size ≤ r2.1.size :=
                    Nat.size_le_size (Nat.min_le_right _ _)
                  have hbv : r2.1.size ≤ CvB * (N + 1) ^ DvB :=
                    hb2.1.trans (Nat.mul_le_mul_left CvB (Nat.pow_le_pow_left (by omega) DvB))
                  exact (hmin.trans hbv).trans (Nat.mul_le_mul (Nat.le_succ _)
                    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
                · refine stateBounds_mono hb hAll le_rfl (max_le le_rfl le_rfl)
                    (max_le le_rfl le_rfl) ?_ (max_le le_rfl le_rfl)
                  rw [Nat.succ_mul]
          have hfin := hind n le_rfl
          rw [hcnt]
          have hnLeB : n ≤ b.fn ![N] + 1 :=
            (h2.trans (hb.mono _ _ (by omega))).trans (Nat.le_succ _)
          have hStFin : StateBounds b N st (iterFun n stepF (0, w₀, st)).2.2
              CqAll DqAll MStep (EStep + 1) := by
            rcases hfin.2.2 with ⟨a1, a2, a3, a4, a5⟩
            refine ⟨a1, ?_, a3, a4, a5⟩
            calc _ ≤ n * MStep * (b.fn ![N] + 1) ^ EStep := a2
              _ ≤ (b.fn ![N] + 1) * MStep * (b.fn ![N] + 1) ^ EStep :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnLeB)
              _ = MStep * (b.fn ![N] + 1) ^ (EStep + 1) := by rw [pow_succ]; ring
          split_ifs
          · exact ⟨by simp, hStFin⟩
          · exact ⟨hfin.2.1, hStFin⟩
        · simp only [h2, ↓reduceIte]
          exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
    | @search m' ψ hψ =>
      let ψ' : (PVSeqLangStage i k).BoundedFormula (Fin m') 1 := ψ
      have hψ' : ψ'.IsQF := hψ
      obtain ⟨CqQ, DqQ, MQ, EQ, hQ⟩ := evalStageQFAux_bounds hb hsq ih ψ'
      refine ⟨1, 1, CqQ, DqQ, MQ + MQ, EQ + 1, fun x₀ hist st args => ?_⟩
      let N := x₀.size + ∑ j : Fin (m' + 1), (args j).size
      let a : Fin m' → ℕ := fun j => args j.castSucc
      let x := args (Fin.last m')
      let B := b.fn ![x.size]
      have hNdecomp : N = x₀.size + (∑ j : Fin m', (a j).size) + x.size := by
        dsimp only [N, a, x]; rw [Fin.sum_univ_castSucc]; omega
      refine (congrArg (fun r => r.1.size ≤ 1 * (N + 1) ^ 1 ∧
        StateBounds b N st r.2 CqQ DqQ (MQ + MQ) (EQ + 1))
        (evalStageFunc_search b tBound ψ' hψ' x₀ hist st args)).mpr ?_
      by_cases h1 : st.2.2.isSome
      · simp only [h1, ↓reduceIte]
        exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hB : boundedNatToUnary x.size B = B := boundedNatToUnary_eq (hb.le_id x.size)
        rw [hB]
        let stepF : ℕ × Option ℕ × SeqEvalState → ℕ × Option ℕ × SeqEvalState := fun s =>
          if s.2.2.2.2.isSome then (s.1 + 1, s.2.1, s.2.2)
          else if s.2.1.isSome then (s.1 + 1, s.2.1, s.2.2)
          else
            let r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1] x₀ hist s.2.2
            let r1 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1 + 1] x₀ hist r0.2
            if r1.2.2.2.isSome then (s.1 + 1, none, r1.2)
            else (s.1 + 1, if r0.1 && !r1.1 then some s.1 else none, r1.2)
        have hind : ∀ c : ℕ, c ≤ B →
            (iterFun c stepF (0, none, st)).1 = c ∧
            (∀ j, (iterFun c stepF (0, none, st)).2.1 = some j → j < c) ∧
            StateBounds b N st (iterFun c stepF (0, none, st)).2.2
              CqQ DqQ (c * (MQ + MQ)) EQ := by
          intro c
          induction c with
          | zero =>
            intro _
            rw [iterFun_zero]
            exact ⟨rfl, (fun _ h => by cases h),
              stateBounds_mono hb (stateBounds_refl b N st) le_rfl
                (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
          | succ c ihc =>
            intro hc
            obtain ⟨hFst, hFd, hSt⟩ := ihc (Nat.le_of_succ_le hc)
            rw [iterFun_succ]
            set prev := iterFun c stepF (0, none, st)
            dsimp only [stepF]
            by_cases hA : prev.2.2.2.2.isSome
            · simp only [hA, ↓reduceIte]
              refine ⟨by omega, fun j hj => Nat.lt_succ_of_lt (hFd j hj),
                stateBounds_mono hb hSt le_rfl le_rfl le_rfl ?_ le_rfl⟩
              rw [Nat.succ_mul]; omega
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]
              by_cases hFdS : prev.2.1.isSome
              · simp only [hFdS, ↓reduceIte]
                refine ⟨by omega, fun j hj => Nat.lt_succ_of_lt (hFd j hj),
                  stateBounds_mono hb hSt le_rfl le_rfl le_rfl ?_ le_rfl⟩
                rw [Nat.succ_mul]; omega
              · simp only [hFdS, Bool.false_eq_true, ↓reduceIte]
                have hcLeX : c + 1 ≤ x.size := hc.trans (hb.le_id x.size)
                have hN0 : x₀.size + ∑ j : Fin m', (a j).size + ∑ j : Fin 1, (![prev.1] j).size
                    ≤ N := by
                  rw [Fin.sum_univ_one]; simp only [Matrix.cons_val_zero]
                  have := (nat_size_le_self prev.1).trans (by omega : prev.1 ≤ x.size); omega
                have hN1 : x₀.size + ∑ j : Fin m', (a j).size +
                    ∑ j : Fin 1, (![prev.1 + 1] j).size ≤ N := by
                  rw [Fin.sum_univ_one]; simp only [Matrix.cons_val_zero]
                  have := (nat_size_le_self (prev.1 + 1)).trans (by omega : prev.1 + 1 ≤ x.size)
                  omega
                set r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1] x₀ hist prev.2.2
                have h0 := stateBounds_mono hb (hQ x₀ hist prev.2.2 a ![prev.1]) hN0 le_rfl le_rfl
                  le_rfl le_rfl
                have h1' := stateBounds_mono hb (hQ x₀ hist r0.2 a ![prev.1 + 1]) hN1 le_rfl le_rfl
                  le_rfl le_rfl
                have hStep := stateBounds_trans h0 h1'
                have hAll := stateBounds_trans hSt hStep
                have hAll' : StateBounds b N st
                    (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1 + 1] x₀ hist r0.2).2
                    CqQ DqQ ((c + 1) * (MQ + MQ)) EQ := by
                  refine stateBounds_mono hb hAll le_rfl (max_le le_rfl (max_le le_rfl le_rfl))
                    (max_le le_rfl (max_le le_rfl le_rfl)) ?_
                    (max_le le_rfl (max_le le_rfl le_rfl))
                  rw [Nat.succ_mul]
                split_ifs with hq hr
                · exact ⟨by omega, (fun _ h => by cases h), hAll'⟩
                · exact ⟨by omega, (fun j hj => by cases hj; omega), hAll'⟩
                · exact ⟨by omega, (fun _ h => by cases h), hAll'⟩
        have hfin := hind B le_rfl
        have hBLe : B ≤ b.fn ![N] + 1 := (hb.mono _ _ (by omega)).trans (Nat.le_succ _)
        have hStFin : StateBounds b N st (iterFun B stepF (0, none, st)).2.2
            CqQ DqQ (MQ + MQ) (EQ + 1) := by
          rcases hfin.2.2 with ⟨a1, a2, a3, a4, a5⟩
          refine ⟨a1, ?_, a3, a4, a5⟩
          calc _ ≤ B * (MQ + MQ) * (b.fn ![N] + 1) ^ EQ := a2
            _ ≤ (b.fn ![N] + 1) * (MQ + MQ) * (b.fn ![N] + 1) ^ EQ :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBLe)
            _ = (MQ + MQ) * (b.fn ![N] + 1) ^ (EQ + 1) := by rw [pow_succ]; ring
        have hValLe : ((iterFun B stepF (0, none, st)).2.1.getD B).size ≤ 1 * (N + 1) ^ 1 := by
          simp only [one_mul, pow_one]
          have hleB : (iterFun B stepF (0, none, st)).2.1.getD B ≤ B := by
            cases hfd : (iterFun B stepF (0, none, st)).2.1 with
            | none => exact le_rfl
            | some j => exact Nat.le_of_lt (hfin.2.1 j hfd)
          have := (nat_size_le_self _).trans (hleB.trans (hb.le_id x.size))
          omega
        split_ifs
        · exact ⟨by simp, hStFin⟩
        · exact ⟨hValLe, hStFin⟩

/-- Uniform round-count and size bounds for a unary colimit `PVSeqLang i`-term `s`. -/
theorem evalSeqTerm_bounds {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n])) (tBound : PVFunc i 2)
    (s : (PVSeqLang i).Term (Fin 1)) :
    ∃ Cv Dv Cq Dq M E : ℕ, ∀ x₀ hist st,
      (evalSeqTerm b tBound s x₀ hist st).1.size ≤ Cv * (x₀.size + 1) ^ Dv ∧
      StateBounds b x₀.size st (evalSeqTerm b tBound s x₀ hist st).2 Cq Dq M E := by
  induction s with
  | var _ =>
    refine ⟨1, 1, 0, 0, 0, 0, fun x₀ _ st => ?_⟩
    simp only [evalSeqTerm_var]
    split_ifs
    · exact ⟨by simp, stateBounds_refl b x₀.size st⟩
    · exact ⟨by simp, stateBounds_refl b x₀.size st⟩
  | func f ts ih =>
    cases f with
    | mk k g =>
      rename_i l
      choose CvT DvT CqT DqT MT ET hT using ih
      obtain ⟨CvF, DvF, CqF, DqF, MF, EF, hF⟩ := stageBounds_all hb hsq tBound k g
      let Csum := ∑ j : Fin l, CvT j
      let Dsum := Finset.univ.sup DvT
      let CqA := Finset.univ.sup CqT
      let DqA := Finset.univ.sup DqT
      let MA := ∑ j : Fin l, MT j
      let EA := Finset.univ.sup ET
      let Cargs := Csum + 1
      let Dargs := max Dsum 1
      obtain ⟨CqF', DqF', MF', EF', hLift⟩ :=
        stateBounds_comp_poly hb hsq Cargs Dargs CqF DqF MF EF
      refine ⟨CvF * (Cargs + 1) ^ DvF, Dargs * DvF, max CqA CqF', max DqA DqF', MA + MF',
        max EA EF', fun x₀ hist st => ?_⟩
      have hvec : ∀ (r : ℕ) (ts' : Fin r → (PVSeqLang i).Term (Fin 1))
          (Cs Ds Cqs Dqs Ms Es : Fin r → ℕ),
          (∀ j hist' st',
            (evalSeqTerm b tBound (ts' j) x₀ hist' st').1.size ≤ Cs j * (x₀.size + 1) ^ Ds j ∧
            StateBounds b x₀.size st' (evalSeqTerm b tBound (ts' j) x₀ hist' st').2
              (Cqs j) (Dqs j) (Ms j) (Es j)) →
          ∀ hist' st',
            (∑ j : Fin r,
              ((evalSeqVecAux (fun j => evalSeqTerm b tBound (ts' j)) x₀ hist' st').1 j).size) ≤
              (∑ j : Fin r, Cs j) * (x₀.size + 1) ^ (Finset.univ.sup Ds) ∧
            StateBounds b x₀.size st'
              (evalSeqVecAux (fun j => evalSeqTerm b tBound (ts' j)) x₀ hist' st').2
              (Finset.univ.sup Cqs) (Finset.univ.sup Dqs)
              (∑ j : Fin r, Ms j) (Finset.univ.sup Es) := by
        intro r
        induction r with
        | zero => intro _ _ _ _ _ _ _ _ _ st'; exact ⟨by simp, stateBounds_refl b x₀.size st'⟩
        | succ r ihr =>
          intro ts' Cs Ds Cqs Dqs Ms Es hAll hist' st'
          simp only [evalSeqVecAux_succ]
          split_ifs
          · exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b x₀.size st') le_rfl
              (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
          · have h0 := hAll 0 hist' st'
            have hRest := ihr (fun j => ts' j.succ) (fun j => Cs j.succ) (fun j => Ds j.succ)
              (fun j => Cqs j.succ) (fun j => Dqs j.succ) (fun j => Ms j.succ) (fun j => Es j.succ)
              (fun j => hAll j.succ) hist' (evalSeqTerm b tBound (ts' 0) x₀ hist' st').2
            refine ⟨?_, ?_⟩
            · rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := Cs), add_mul]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have ha := h0.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
                (Finset.le_sup (f := Ds) (Finset.mem_univ 0))))
              have hb' := hRest.1.trans (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos _)
                  (Finset.sup_le fun j _ => Finset.le_sup (f := Ds) (Finset.mem_univ j.succ))))
              exact Nat.add_le_add ha hb'
            · refine stateBounds_mono hb (stateBounds_trans h0.2 hRest.2) le_rfl
                (max_le (Finset.le_sup (f := Cqs) (Finset.mem_univ 0))
                  (Finset.sup_le fun j _ => Finset.le_sup (f := Cqs) (Finset.mem_univ j.succ)))
                (max_le (Finset.le_sup (f := Dqs) (Finset.mem_univ 0))
                  (Finset.sup_le fun j _ => Finset.le_sup (f := Dqs) (Finset.mem_univ j.succ)))
                (by rw [Fin.sum_univ_succ (f := Ms)])
                (max_le (Finset.le_sup (f := Es) (Finset.mem_univ 0))
                  (Finset.sup_le fun j _ => Finset.le_sup (f := Es) (Finset.mem_univ j.succ)))
      have hArgs := hvec l ts CvT DvT CqT DqT MT ET (fun j hist' st' => hT j x₀ hist' st') hist st
      simp only [evalSeqTerm_func]
      split_ifs with h1 h2
      · exact ⟨by simp, stateBounds_mono hb (stateBounds_refl b x₀.size st) le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
      · exact ⟨by simp, stateBounds_mono hb hArgs.2 le_rfl (le_max_left _ _) (le_max_left _ _)
          (Nat.le_add_right _ _) (le_max_left _ _)⟩
      · set rArgs := evalSeqVecAux (fun j => evalSeqTerm b tBound (ts j)) x₀ hist st
        have hRes := hF x₀ hist rArgs.2 rArgs.1
        have hNargs : x₀.size + ∑ j : Fin l, (rArgs.1 j).size ≤ Cargs * (x₀.size + 1) ^ Dargs := by
          have hx : x₀.size ≤ (x₀.size + 1) ^ Dargs :=
            (Nat.le_succ _).trans ((pow_one _).symm.le.trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
          have hsum : ∑ j : Fin l, (rArgs.1 j).size ≤ Csum * (x₀.size + 1) ^ Dargs :=
            hArgs.1.trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Dsum 1)))
          dsimp only [Cargs]; rw [add_mul, one_mul]; omega
        have hNargs1 : x₀.size + ∑ j : Fin l, (rArgs.1 j).size + 1 ≤
            (Cargs + 1) * (x₀.size + 1) ^ Dargs := by
          have hpos : 1 ≤ (x₀.size + 1) ^ Dargs := Nat.one_le_pow _ _ (Nat.succ_pos _)
          nlinarith
        refine ⟨?_, stateBounds_trans hArgs.2 (hLift hNargs hRes.2)⟩
        calc (evalStageFunc b tBound k g x₀ hist rArgs.2 rArgs.1).1.size
            ≤ CvF * (x₀.size + ∑ j : Fin l, (rArgs.1 j).size + 1) ^ DvF := hRes.1
          _ ≤ CvF * ((Cargs + 1) * (x₀.size + 1) ^ Dargs) ^ DvF :=
              Nat.mul_le_mul_left CvF (Nat.pow_le_pow_left hNargs1 DvF)
          _ = CvF * (Cargs + 1) ^ DvF * (x₀.size + 1) ^ (Dargs * DvF) := by
              rw [mul_pow, ← pow_mul, mul_assoc]

/-! ### Encoding-length bound from `TraceStep` + `StateBounds` -/

theorem length_seqStateEnc_le {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {x₀ N Cq Dq M E : ℕ} {hist : List (List (List Bool))} {st st' : SeqEvalState}
    (htr : TraceStep tBound x₀ hist st st') (hbnd : StateBounds b N st st' Cq Dq M E) :
    (seqStateEnc st').length ≤
      (14 * Cq + 14) * ((seqStateEnc st).length + (encList (encList encBits) hist).length + N + 1) ^
        (Dq + 2) := by
  let L := (seqStateEnc st).length + (encList (encList encBits) hist).length + N
  have hL_st : (seqStateEnc st).length ≤ L := by omega
  have hL_hist : hist.length ≤ L :=
    (list_length_le_encList (encList encBits) hist).trans (by omega)
  have hL_N : N ≤ L := by omega
  have hstLen : (seqStateEnc st).length =
      2 * st.1 + 1 + (2 * (cacheEnc st.2.1).length + 1 + (encOption encBits st.2.2).length) := by
    simp only [seqStateEnc, length_encPair, encUnary_apply, List.length_replicate]
  have hst'Len : (seqStateEnc st').length =
      2 * st'.1 + 1 + (2 * (cacheEnc st'.2.1).length + 1 + (encOption encBits st'.2.2).length) := by
    simp only [seqStateEnc, length_encPair, encUnary_apply, List.length_replicate]
  have hr1 : st'.1 ≤ L + 1 := by
    cases hst2 : st.2.2 with
    | none =>
      have := htr.2.2.2 hst2
      have hst1 : st.1 ≤ L := by omega
      omega
    | some q =>
      have heq := htr.2.2.1 (by simp [hst2])
      rw [heq]; omega
  rcases htr.2.1 with ⟨suf1, hsuf1, hlen1, _, _⟩
  rcases hbnd.2.2.1 with ⟨suf2, hsuf2, hmem2⟩
  have hsufEq : suf1 = suf2 := List.append_cancel_left (hsuf1.symm.trans hsuf2)
  subst hsufEq
  have hcSuf : (cacheEnc suf1).length ≤ suf1.length * (6 * Cq * (N + 1) ^ Dq + 3) := by
    rw [length_cacheEnc]
    have haux : ∀ l : List (ℕ × ℕ),
        (∀ p ∈ l, p.1.size ≤ Cq * (N + 1) ^ Dq ∧ p.2.size ≤ Cq * (N + 1) ^ Dq) →
        (l.map fun a => 2 * (encPair encNat encNat a).length + 1).sum ≤
          l.length * (6 * Cq * (N + 1) ^ Dq + 3) := by
      intro l hl
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hp := hl p (List.mem_cons_self ..)
        have hplen : (encPair encNat encNat p).length = 2 * p.1.size + 1 + p.2.size := by
          simp only [length_encPair, length_encNat_eq_size]
        have hl' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [hplen, add_mul, one_mul]; nlinarith
    exact haux suf1 hmem2
  have hc' : (cacheEnc st'.2.1).length ≤ L + L * (6 * Cq * (L + 1) ^ Dq + 3) := by
    rw [hsuf1, cacheEnc_append, List.length_append]
    have hc0 : (cacheEnc st.2.1).length ≤ L := by omega
    have hlenL : suf1.length ≤ L := (hlen1.trans (Nat.sub_le _ _)).trans hL_hist
    have hpowL : (N + 1) ^ Dq ≤ (L + 1) ^ Dq := Nat.pow_le_pow_left (by omega) Dq
    have h1 : (cacheEnc suf1).length ≤ L * (6 * Cq * (L + 1) ^ Dq + 3) :=
      hcSuf.trans (Nat.mul_le_mul hlenL (by nlinarith))
    exact Nat.add_le_add hc0 h1
  have hopt' : (encOption encBits st'.2.2).length ≤ L + Cq * (L + 1) ^ Dq + 1 := by
    cases hst2 : st.2.2 with
    | none =>
      cases hst2' : st'.2.2 with
      | none => simp [encOption_none]
      | some q =>
        simp only [encOption_some, List.length_cons, encBits_apply]
        have hq := hbnd.2.2.2.1 hst2 q hst2'
        have hpowL : (N + 1) ^ Dq ≤ (L + 1) ^ Dq := Nat.pow_le_pow_left (by omega) Dq
        have : Cq * (N + 1) ^ Dq ≤ Cq * (L + 1) ^ Dq := Nat.mul_le_mul_left Cq hpowL
        omega
    | some q =>
      have heq := htr.2.2.1 (by simp [hst2])
      rw [heq]; omega
  have hpowPos : 1 ≤ (L + 1) ^ Dq := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow2 : (L + 1) ^ (Dq + 2) = (L + 1) * (L + 1) * (L + 1) ^ Dq := by
    rw [pow_add, pow_two]; ring
  rw [hst'Len]
  have hstep : 2 * st'.1 + 1 + (2 * (cacheEnc st'.2.1).length + 1 +
      (encOption encBits st'.2.2).length) ≤
      12 * Cq * L * (L + 1) ^ Dq + Cq * (L + 1) ^ Dq + 11 * L + 5 := by nlinarith
  have hbig : 12 * Cq * L * (L + 1) ^ Dq + Cq * (L + 1) ^ Dq + 11 * L + 5 ≤
      (14 * Cq + 14) * ((L + 1) * (L + 1) * (L + 1) ^ Dq) := by
    have h1 : 1 ≤ (L + 1) * (L + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hLsq : L ≤ (L + 1) * (L + 1) := by nlinarith
    have h2 : L * (L + 1) ^ Dq ≤ (L + 1) * (L + 1) * (L + 1) ^ Dq :=
      Nat.mul_le_mul_right ((L + 1) ^ Dq) hLsq
    have h3 : (L + 1) ^ Dq ≤ (L + 1) * (L + 1) * (L + 1) ^ Dq :=
      Nat.le_mul_of_pos_left _ h1
    have h4 : L ≤ (L + 1) * (L + 1) * (L + 1) ^ Dq :=
      (Nat.le_mul_of_pos_right L hpowPos).trans h2
    have h5 : 1 ≤ (L + 1) * (L + 1) * (L + 1) ^ Dq := hpowPos.trans h3
    nlinarith
  rw [hpow2]
  exact hstep.trans hbig


/-! ### Emitted-query round lower bound and `thm_lind_witness` (`witnessing.tex:194-205`) -/

theorem evalStageFunc_emitted_gt {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (tBound : PVFunc i 2) :
    ∀ k {m : ℕ} (f : PVSeqFuncStage i k m) x₀ hist st args,
      st.2.2 = none → (evalStageFunc b tBound k f x₀ hist st args).2.2.2.isSome = true →
      hist.length < (evalStageFunc b tBound k f x₀ hist st args).2.1 := by
  have hvec : ∀ {r : ℕ} {es : Fin r → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState}
      {x₀ hist},
      (∀ j st, TraceStep tBound x₀ hist st (es j x₀ hist st).2) →
      (∀ j st, st.2.2 = none → (es j x₀ hist st).2.2.2.isSome = true →
        hist.length < (es j x₀ hist st).2.1) →
      ∀ st, st.2.2 = none → (evalSeqVecAux es x₀ hist st).2.2.2.isSome = true →
      hist.length < (evalSeqVecAux es x₀ hist st).2.1 := by
    intro r
    induction r with
    | zero => intro _ _ _ _ _ st hs hsome; simp [evalSeqVecAux_zero, hs] at hsome
    | succ r ihr =>
      intro es x₀ hist htr hem st hs hsome
      simp only [evalSeqVecAux_succ, hs, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at hsome ⊢
      cases h0 : (es 0 x₀ hist st).2.2.2 with
      | some q =>
        have hlt := hem 0 st hs (by simp [h0])
        have hle := (evalSeqVecAux_trace_fixed (fun j => htr j.succ) (es 0 x₀ hist st).2).1
        omega
      | none =>
        exact ihr (es := fun j => es j.succ) (fun j => htr j.succ) (fun j => hem j.succ)
          _ h0 hsome
  have hterm : ∀ {k α} (hk : ∀ {m} (f : PVSeqFuncStage i k m) x₀ hist st args,
      st.2.2 = none → (evalStageFunc b tBound k f x₀ hist st args).2.2.2.isSome = true →
      hist.length < (evalStageFunc b tBound k f x₀ hist st args).2.1)
      (v : α → ℕ) (t : (PVSeqLangStage i k).Term α) x₀ hist st,
      st.2.2 = none →
      (evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st).2.2.2.isSome = true →
      hist.length < (evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st).2.1 := by
    intro k α hk v t
    induction t with
    | var _ => intro _ _ st hs hsome; simp [evalStageTermAux_var, hs] at hsome
    | func f ts ih =>
      intro x₀ hist st hs hsome
      have hEv := evalStageTermAux_func (evalStageFunc b tBound k) v f ts x₀ hist st
      replace hsome := (congrArg (fun r => r.2.2.2.isSome = true) hEv).mp hsome
      refine (congrArg (fun r => hist.length < r.2.1) hEv).mpr ?_
      simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
      have htrA : ∀ j st', TraceStep tBound x₀ hist st'
          (evalStageTermAux (evalStageFunc b tBound k) v (ts j) x₀ hist st').2 :=
        fun j st' => evalStageTermAux_trace hb tBound k v (ts j) x₀ hist st'
      split_ifs at hsome ⊢ with hargs
      · exact hvec htrA (fun j st' => ih j x₀ hist st') st hs hargs
      · have hargsN :
            (evalSeqVecAux (fun j => evalStageTermAux (evalStageFunc b tBound k) v (ts j))
              x₀ hist st).2.2.2 = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa using hargs)
        exact hk f x₀ hist _ _ hargsN hsome
  have hqf : ∀ {k α r} (hk : ∀ {m} (f : PVSeqFuncStage i k m) x₀ hist st args,
      st.2.2 = none → (evalStageFunc b tBound k f x₀ hist st args).2.2.2.isSome = true →
      hist.length < (evalStageFunc b tBound k f x₀ hist st args).2.1)
      (v : α → ℕ) (φ : (PVSeqLangStage i k).BoundedFormula α r) xs x₀ hist st,
      st.2.2 = none →
      (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st).2.2.2.isSome = true →
      hist.length < (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st).2.1 := by
    intro k α r hk v φ
    induction φ with
    | falsum => intro _ _ _ st hs hsome; simp [evalStageQFAux_falsum, hs] at hsome
    | equal t₁ t₂ =>
      intro xs x₀ hist st hs hsome
      simp only [evalStageQFAux_equal, hs, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at hsome ⊢
      cases h1 :
          (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₁ x₀ hist st).2.2.2 with
      | some q =>
        have hlt := hterm hk (Sum.elim v xs) t₁ x₀ hist st hs (by simp [h1])
        have hle := (evalStageTermAux_trace hb tBound k (Sum.elim v xs) t₂ x₀ hist
          (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₁ x₀ hist st).2).1
        omega
      | none => exact hterm hk (Sum.elim v xs) t₂ x₀ hist _ h1 hsome
    | rel R ts =>
      cases R
      intro xs x₀ hist st hs hsome
      simp only [evalStageQFAux_rel, hs, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at hsome ⊢
      cases h1 :
          (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 0) x₀ hist st).2.2.2 with
      | some q =>
        have hlt := hterm hk (Sum.elim v xs) (ts 0) x₀ hist st hs (by simp [h1])
        have hle := (evalStageTermAux_trace hb tBound k (Sum.elim v xs) (ts 1) x₀ hist
          (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 0) x₀ hist st).2).1
        omega
      | none => exact hterm hk (Sum.elim v xs) (ts 1) x₀ hist _ h1 hsome
    | imp φ₁ φ₂ ih1 ih2 =>
      intro xs x₀ hist st hs hsome
      simp only [evalStageQFAux_imp, hs, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at hsome ⊢
      cases h1 : (evalStageQFAux (evalStageFunc b tBound k) v φ₁ xs x₀ hist st).2.2.2 with
      | some q =>
        have hlt := ih1 xs x₀ hist st hs (by simp [h1])
        have hle := (evalStageQFAux_trace hb tBound k v φ₂ xs x₀ hist
          (evalStageQFAux (evalStageFunc b tBound k) v φ₁ xs x₀ hist st).2).1
        omega
      | none => exact ih2 xs x₀ hist _ h1 hsome
    | all _ _ => intro _ _ _ st hs hsome; simp [evalStageQFAux_all, hs] at hsome
  intro k
  induction k with
  | zero =>
    intro m f x₀ hist st args hs hsome
    cases f with
    | pv g => simp [evalStageFunc_pv, hs] at hsome
    | alpha =>
      simp only [evalStageFunc_alpha, hs, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at hsome ⊢
      split_ifs at hsome ⊢ with h1 h2
      · simp at hsome
      · dsimp only; omega
      · simp [hs] at hsome
  | succ k ih =>
    intro m f x₀ hist st args hs hsome
    cases f with
    | lift f' => exact ih f' x₀ hist st args hs hsome
    | @iter m' stepT bndT =>
      let stepT' : (PVSeqLangStage i k).Term (Fin m' ⊕ Fin 2) := stepT
      let bndT' : (PVSeqLangStage i k).Term (Fin m' ⊕ Fin 1) := bndT
      have hEv := evalStageFunc_iter b tBound stepT' bndT' x₀ hist st args
      replace hsome := (congrArg (fun r => r.2.2.2.isSome = true) hEv).mp hsome
      refine (congrArg (fun r => hist.length < r.2.1) hEv).mpr ?_
      simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
      set a : Fin m' → ℕ := fun j => args j.castSucc.castSucc.castSucc
      set x := args (Fin.last m').castSucc.castSucc
      set w₀ := args (Fin.last (m' + 1)).castSucc
      set n := args (Fin.last (m' + 2))
      by_cases hn : n ≤ b.fn ![x.size]
      · simp only [hn, ↓reduceIte] at hsome ⊢
        let stepF : ℕ × ℕ × SeqEvalState → ℕ × ℕ × SeqEvalState := fun s =>
          if s.2.2.2.2.isSome then (s.1 + 1, 0, s.2.2)
          else
            let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1, s.2.1])
              stepT' x₀ hist s.2.2
            let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1 + 1])
              bndT' x₀ hist r1.2
            (s.1 + 1, min r1.1 r2.1, r2.2)
        have hind : ∀ c : ℕ, (iterFun c stepF (0, w₀, st)).2.2.2.2.isSome = true →
            hist.length < (iterFun c stepF (0, w₀, st)).2.2.1 := by
          intro c
          induction c with
          | zero => rw [iterFun_zero]; simp [hs]
          | succ c ihc =>
            rw [iterFun_succ]
            set prev := iterFun c stepF (0, w₀, st)
            dsimp only [stepF]
            cases hp : prev.2.2.2.2 with
            | some q => intro _; exact ihc (by simp [hp])
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              intro hcs
              cases h1 : (evalStageTermAux (evalStageFunc b tBound k)
                  (Sum.elim a ![prev.1, prev.2.1]) stepT' x₀ hist prev.2.2).2.2.2 with
              | some q =>
                have hlt := hterm ih (Sum.elim a ![prev.1, prev.2.1]) stepT' x₀ hist prev.2.2 hp
                  (by simp [h1])
                have hle := (evalStageTermAux_trace hb tBound k (Sum.elim a ![prev.1 + 1]) bndT'
                  x₀ hist (evalStageTermAux (evalStageFunc b tBound k)
                    (Sum.elim a ![prev.1, prev.2.1]) stepT' x₀ hist prev.2.2).2).1
                omega
              | none => exact hterm ih (Sum.elim a ![prev.1 + 1]) bndT' x₀ hist _ h1 hcs
        have hfinS :
            (iterFun (boundedNatToUnary x.size n) stepF (0, w₀, st)).2.2.2.2.isSome = true := by
          split_ifs at hsome with hq <;> exact hsome
        have hres := hind (boundedNatToUnary x.size n) hfinS
        split_ifs <;> exact hres
      · simp [hn, hs] at hsome
    | @search m' ψ hψ =>
      let ψ' : (PVSeqLangStage i k).BoundedFormula (Fin m') 1 := ψ
      have hψ' : ψ'.IsQF := hψ
      have hEv := evalStageFunc_search b tBound ψ' hψ' x₀ hist st args
      replace hsome := (congrArg (fun r => r.2.2.2.isSome = true) hEv).mp hsome
      refine (congrArg (fun r => hist.length < r.2.1) hEv).mpr ?_
      simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
      set a : Fin m' → ℕ := fun j => args j.castSucc
      set x := args (Fin.last m')
      let stepF : ℕ × Option ℕ × SeqEvalState → ℕ × Option ℕ × SeqEvalState := fun s =>
        if s.2.2.2.2.isSome then (s.1 + 1, s.2.1, s.2.2)
        else if s.2.1.isSome then (s.1 + 1, s.2.1, s.2.2)
        else
          let r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1] x₀ hist s.2.2
          let r1 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1 + 1] x₀ hist r0.2
          if r1.2.2.2.isSome then (s.1 + 1, none, r1.2)
          else (s.1 + 1, if r0.1 && !r1.1 then some s.1 else none, r1.2)
      have hind : ∀ c : ℕ, (iterFun c stepF (0, none, st)).2.2.2.2.isSome = true →
          hist.length < (iterFun c stepF (0, none, st)).2.2.1 := by
        intro c
        induction c with
        | zero => rw [iterFun_zero]; simp [hs]
        | succ c ihc =>
          rw [iterFun_succ]
          set prev := iterFun c stepF (0, none, st)
          dsimp only [stepF]
          cases hp : prev.2.2.2.2 with
          | some q => intro _; exact ihc (by simp [hp])
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            by_cases hfd : prev.2.1.isSome
            · simp [hfd, hp]
            · simp only [hfd, Bool.false_eq_true, ↓reduceIte]
              intro hcs
              have hr1S : (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1 + 1] x₀ hist
                  (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1] x₀ hist
                    prev.2.2).2).2.2.2.isSome = true := by
                split_ifs at hcs <;> exact hcs
              have hr1Gt : hist.length < (evalStageQFAux (evalStageFunc b tBound k) a ψ'
                  ![prev.1 + 1] x₀ hist (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1]
                    x₀ hist prev.2.2).2).2.1 := by
                cases h0 : (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1] x₀ hist
                    prev.2.2).2.2.2 with
                | some q =>
                  have hlt := hqf ih a ψ' ![prev.1] x₀ hist prev.2.2 hp (by simp [h0])
                  have hle := (evalStageQFAux_trace hb tBound k a ψ' ![prev.1 + 1] x₀ hist
                    (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1] x₀ hist
                      prev.2.2).2).1
                  omega
                | none => exact hqf ih a ψ' ![prev.1 + 1] x₀ hist _ h0 hr1S
              split_ifs; exact hr1Gt
      have hfinS : (iterFun (boundedNatToUnary x.size (b.fn ![x.size])) stepF
          (0, none, st)).2.2.2.2.isSome = true := by
        split_ifs at hsome <;> exact hsome
      have hres := hind (boundedNatToUnary x.size (b.fn ![x.size])) hfinS
      split_ifs <;> exact hres

theorem evalSeqTerm_emitted_gt {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (tBound : PVFunc i 2) (s : (PVSeqLang i).Term (Fin 1)) (x₀ : ℕ)
    (hist : List (List (List Bool))) (st : SeqEvalState) (hs : st.2.2 = none)
    (hsome : (evalSeqTerm b tBound s x₀ hist st).2.2.2.isSome = true) :
    hist.length < (evalSeqTerm b tBound s x₀ hist st).2.1 := by
  induction s generalizing st with
  | var _ => simp [evalSeqTerm_var, hs] at hsome
  | func f ts ih =>
    cases f with
    | mk k g =>
      rename_i l
      simp only [evalSeqTerm_func, hs, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at hsome ⊢
      have hvecEm : ∀ {r : ℕ} (ts' : Fin r → (PVSeqLang i).Term (Fin 1)),
          (∀ j st', st'.2.2 = none →
            (evalSeqTerm b tBound (ts' j) x₀ hist st').2.2.2.isSome = true →
            hist.length < (evalSeqTerm b tBound (ts' j) x₀ hist st').2.1) →
          ∀ st', st'.2.2 = none →
          (evalSeqVecAux (fun j => evalSeqTerm b tBound (ts' j)) x₀ hist st').2.2.2.isSome =
            true →
          hist.length <
            (evalSeqVecAux (fun j => evalSeqTerm b tBound (ts' j)) x₀ hist st').2.1 := by
        intro r
        induction r with
        | zero => intro _ _ st' hs' hsm; simp [evalSeqVecAux_zero, hs'] at hsm
        | succ r ihr =>
          intro ts' ih' st' hs' hsm
          simp only [evalSeqVecAux_succ, hs', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            at hsm ⊢
          cases h0 : (evalSeqTerm b tBound (ts' 0) x₀ hist st').2.2.2 with
          | some q =>
            have hlt := ih' 0 st' hs' (by simp [h0])
            have hle := (evalSeqVecAux_trace_fixed (tBound := tBound)
              (fun j s' => (evalSeqTerm_correct hb tBound (ts' j.succ)).1 x₀ hist s')
              (evalSeqTerm b tBound (ts' 0) x₀ hist st').2).1
            omega
          | none =>
            exact ihr (fun j => ts' j.succ) (fun j => ih' j.succ) _ h0 hsm
      split_ifs at hsome ⊢ with hargs
      · exact hvecEm ts ih st hs hargs
      · have hargsN :
            (evalSeqVecAux (fun j => evalSeqTerm b tBound (ts j)) x₀ hist st).2.2.2 = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa using hargs)
        exact evalStageFunc_emitted_gt hb tBound k g x₀ hist _ _ hargsN hsome

end Papers.arxiv_2602_19934
