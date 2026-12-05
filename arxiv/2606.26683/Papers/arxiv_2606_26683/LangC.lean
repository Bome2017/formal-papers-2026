module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Andreas Malcher, Matthias
   Wendlandt, "On some Open Problems for Finite Automata with Translucent Input Letters",
   arXiv:2606.26683, https://arxiv.org/abs/2606.26683, DOI: https://doi.org/10.4204/EPTCS.446.5.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26683.Defs

import Papers.arxiv_2606_26683.Pumping
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Unified Non-Acceptance Lemma for `L_c` and `(L'_c)*`

This module defines the three-letter alphabet `ABHash = {a, b, #}` and proves the unified
non-acceptance criterion (`not_isNRNFAwtlLanguage_of_lcSpec`) underlying both Lemma 2
(`lem:lc-not-nrnfawtl`) and Theorem 4 (`theo:nr-not-closed-star`) of Kutrib, Malcher, and
Wendlandt (`arXiv:2606.26683`).

## Main definitions

* `Papers.arxiv_2606_26683.ABHash`: the alphabet `{a, b, #}`.
* `Papers.arxiv_2606_26683.LcSpec`: abstract membership/non-membership specification satisfied
  by both `L_c = L_{c,1} · L_{c,2}` and `(L_{c,1} ∪ L_{c,2})*`.

## Main results

* `not_isNRNFAwtlLanguage_of_lcSpec`: no language satisfying `LcSpec` belongs to `ℒ(nrNFAwtl)`.
-/

namespace Papers.arxiv_2606_26683

public section

/-- Three-letter alphabet `{a, b, #}` used in Section 3.1 and Theorem 8. -/
inductive ABHash : Type where
  /-- Input symbol `a`. -/
  | a
  /-- Input symbol `b`. -/
  | b
  /-- Separator symbol `#`. -/
  | hash
  deriving DecidableEq

/-- `Fintype` instance for `ABHash`. -/
instance instFintypeABHash : Fintype ABHash :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .hash
      invFun := fun | .a => 0 | .b => 1 | .hash => 2
      left_inv := fun ⟨i, hi⟩ => by match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      right_inv := fun c => by cases c <;> rfl }

/-- Membership/non-membership interface satisfied by both `L_c` and `(L'_c)*` on test words
`a^n #^n a^n # a^m b^m` and the eight perturbed families appearing in the proof of Lemma 2. -/
structure LcSpec (L : Language ABHash) : Prop where
  /-- Test word `a^n #^n a^n # a^m b^m ∈ L` for all `n, m ≥ 1`. -/
  mem_base : ∀ n m, 1 ≤ n → 1 ≤ m →
    List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a ++
      .hash :: (List.replicate m .a ++ List.replicate m .b) ∈ L
  /-- Shortening prefix `a^n` or suffix `b^m` (or both) leaves `L`. -/
  not_mem_prefix_suffix : ∀ n m d e, 1 ≤ n → 1 ≤ m → d < n → e ≤ m → (0 < d ∨ 0 < e) →
    List.replicate (n - d) .a ++ List.replicate n .hash ++ List.replicate n .a ++
      .hash :: (List.replicate m .a ++ List.replicate (m - e) .b) ∉ L
  /-- Adding one `a` to the prefix leaves `L`. -/
  not_mem_prefix_succ : ∀ n m, 1 ≤ n → 1 ≤ m →
    List.replicate (n + 1) .a ++ List.replicate n .hash ++ List.replicate n .a ++
      .hash :: (List.replicate m .a ++ List.replicate m .b) ∉ L
  /-- Shortening `#^n` leaves `L`. -/
  not_mem_hash_short : ∀ n m d, 1 ≤ n → 1 ≤ m → 0 < d → d < n →
    List.replicate n .a ++ List.replicate (n - d) .hash ++ List.replicate n .a ++
      .hash :: (List.replicate m .a ++ List.replicate m .b) ∉ L
  /-- Shortening the second `a^n` block leaves `L`. -/
  not_mem_midA_short : ∀ n m d, 1 ≤ n → 1 ≤ m → 0 < d → d < n →
    List.replicate n .a ++ List.replicate n .hash ++ List.replicate (n - d) .a ++
      .hash :: (List.replicate m .a ++ List.replicate m .b) ∉ L
  /-- Shortening `a^m` leaves `L`. -/
  not_mem_am_short : ∀ n m d, 1 ≤ n → 1 ≤ m → 0 < d → d < m →
    List.replicate n .a ++ List.replicate n .hash ++ List.replicate n .a ++
      .hash :: (List.replicate (m - d) .a ++ List.replicate m .b) ∉ L
  /-- Case 1.1.1 word `a^n #^n a^z # a^(m + n - z) b^m ∉ L`. -/
  not_mem_case111 : ∀ n m z, 1 ≤ n → 1 ≤ m → 0 < z → z < n →
    List.replicate n .a ++ List.replicate n .hash ++ List.replicate z .a ++
      .hash :: (List.replicate (m + n - z) .a ++ List.replicate m .b) ∉ L
  /-- Case 1.1.2 word `a^n #^(n-1) a^z # a^(n-z) # a^m b^m ∉ L`. -/
  not_mem_case112 : ∀ n m z, 2 ≤ n → 1 ≤ m → 0 < z → z < n →
    List.replicate n .a ++ List.replicate (n - 1) .hash ++ List.replicate z .a ++
      .hash :: (List.replicate (n - z) .a ++
        .hash :: (List.replicate m .a ++ List.replicate m .b)) ∉ L
  /-- Case 1.2 word `a^(n-1) #^y a #^(n-y) a^n # a^m b^m ∉ L`. -/
  not_mem_case12 : ∀ n m y, 2 ≤ n → 1 ≤ m → 0 < y → y < n - 1 →
    List.replicate (n - 1) .a ++ List.replicate y .hash ++
      .a :: (List.replicate (n - y) .hash ++ List.replicate n .a ++
        .hash :: (List.replicate m .a ++ List.replicate m .b)) ∉ L

/-! ### Step-counted helpers -/

private theorem nrStepN_trans {Q α : Type} {M : TranslucentNFA Q α}
    {n₁ n₂ : ℕ} {c₁ c₂ c₃ : NRConfig Q α}
    (h₁ : NRStepN M n₁ c₁ c₂) (h₂ : NRStepN M n₂ c₂ c₃) :
    NRStepN M (n₁ + n₂) c₁ c₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact NRStepN.step hs (ih h₂)

private theorem pureLetterChain_to_nrStepN {Q α : Type} {M : TranslucentNFA Q α}
    {a : α} {q p : Q} {k m : ℕ} (h : PureLetterChain M a q p k)
    (hm : k ≤ m) (u suffix : List α) :
    NRStepN M k (.running u q (List.replicate m a ++ suffix))
      (.running u p (List.replicate (m - k) a ++ suffix)) := by
  induction h generalizing m with
  | refl q => simp [NRStepN.refl]
  | @step q₀ q₁ _ _ ha hs hrest ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have h1 : NRStep M (.running u q₀ (List.replicate (m' + 1) a ++ suffix))
          (.running u q₁ (List.replicate m' a ++ suffix)) := by
        simpa [List.replicate_succ] using
          NRStep.consume (M := M) u q₀ q₁ [] a (List.replicate m' a ++ suffix)
            (fun _ h => by cases h) ha hs
      rw [Nat.succ_sub_succ]
      exact NRStepN.step h1 (ih (Nat.le_of_succ_le_succ hm))

private theorem extract_pureLetterChain_stepN {Q α : Type} {M : TranslucentNFA Q α}
    {a : α} {u suffix : List α} {q : Q} {m N : ℕ}
    (hrun : NRStepN M N (.running u q (List.replicate m a ++ suffix)) .accept) :
    ∃ k ≤ m, ∃ p : Q,
      k ≤ N ∧
      PureLetterChain M a q p k ∧
      NRStepN M (N - k) (.running u p (List.replicate (m - k) a ++ suffix)) .accept ∧
      (k = m ∨ a ∈ M.translucent p) := by
  induction m generalizing q N with
  | zero => exact ⟨0, le_rfl, q, Nat.zero_le _, PureLetterChain.refl q, hrun, Or.inl rfl⟩
  | succ m ih =>
    by_cases ha : a ∈ M.translucent q
    · exact ⟨0, Nat.zero_le _, q, Nat.zero_le _, PureLetterChain.refl q, by simpa using hrun,
        Or.inr ha⟩
    · cases hrun with
      | step hstep hrest =>
        rcases TranslucentNFA.nrStep_running_cases hstep with
          ⟨q', x, b, y, hw, hc_eq, hx, hb, hq'⟩ |
          ⟨_, _, _, hvt, _, _⟩ |
          ⟨_, hvt, _⟩
        · cases x with
          | nil =>
            simp only [List.replicate_succ, List.cons_append, List.nil_append,
              List.cons.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            rw [hc_eq, List.append_nil] at hrest
            obtain ⟨k, hkm, p, hkN, hchain, hp_run, hterm⟩ := ih hrest
            refine ⟨k + 1, Nat.succ_le_succ hkm, p, Nat.succ_le_succ hkN,
              PureLetterChain.step ha hq' hchain, ?_, ?_⟩
            · simpa [Nat.succ_sub_succ] using hp_run
            · rcases hterm with rfl | hta
              · exact Or.inl rfl
              · exact Or.inr hta
          | cons c x' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hw
            exact absurd (hw.1 ▸ hx c List.mem_cons_self) ha
        · exact absurd (hvt a (by simp [List.replicate_succ])) ha
        · exact absurd (hvt a (by simp [List.replicate_succ])) ha

private theorem mem_of_nrSteps {Q : Type} {M : TranslucentNFA Q ABHash} {L : Language ABHash}
    (hL : M.nrLanguage = L) {w : List ABHash}
    (h : NRSteps M (.running [] M.start w) .accept) : w ∈ L := by
  rw [← hL, TranslucentNFA.mem_nrLanguage_iff]
  exact TranslucentNFA.nrSteps_accept_iff_plus.1 h

private theorem abhash_no_b {l : List ABHash} (hb : ABHash.b ∉ l) :
    ∀ c ∈ l, c = .a ∨ c = .hash := fun c hc => by
  cases c with | a => exact Or.inl rfl | b => exact absurd hc hb | hash => exact Or.inr rfl

/-! ### Case-2 sweep traces with explicit step counts -/

private structure SweepRecord (Q : Type) where
  target : Q
  steps : ℕ
  dx : ℕ
  db : ℕ

private inductive Case2Step {Q : Type} (M : TranslucentNFA Q ABHash) :
    Q → SweepRecord Q → Prop where
  | skipAll {q q₁ r : Q} {dx : ℕ} {targets : Set Q}
      (ha : PureLetterChain M .a q q₁ dx)
      (hta : ABHash.a ∈ M.translucent q₁)
      (hth : ABHash.hash ∈ M.translucent q₁)
      (htb : ABHash.b ∈ M.translucent q₁)
      (hend : M.endStep q₁ = .returnTo targets)
      (hr : r ∈ targets) :
      Case2Step M q ⟨r, dx + 1, dx, 0⟩
  | jumpB {q q₁ q₂ q₃ r : Q} {dx db₀ : ℕ} {targets : Set Q}
      (ha : PureLetterChain M .a q q₁ dx)
      (hta : ABHash.a ∈ M.translucent q₁)
      (hth : ABHash.hash ∈ M.translucent q₁)
      (hnb : ABHash.b ∉ M.translucent q₁)
      (hq₂ : q₂ ∈ M.step q₁ .b)
      (hb : PureLetterChain M .b q₂ q₃ db₀)
      (htb₃ : ABHash.b ∈ M.translucent q₃)
      (hend : M.endStep q₃ = .returnTo targets)
      (hr : r ∈ targets) :
      Case2Step M q ⟨r, dx + 1 + db₀ + 1, dx, db₀ + 1⟩

private theorem Case2Step.steps_pos {Q : Type} {M : TranslucentNFA Q ABHash}
    {q : Q} {rec : SweepRecord Q} (h : Case2Step M q rec) : 0 < rec.steps := by
  cases h <;> dsimp <;> omega

private theorem Case2Step.to_nrStepN {Q : Type} {M : TranslucentNFA Q ABHash}
    {q : Q} {rec : SweepRecord Q} (h : Case2Step M q rec)
    (m₁ m₂ : ℕ) (hm₁ : rec.dx < m₁) (hm₂ : rec.db < m₂)
    {mid : List ABHash} (hmid : ∀ c ∈ mid, c = .a ∨ c = .hash) :
    NRStepN M rec.steps
      (.running [] q (List.replicate m₁ .a ++ mid ++ List.replicate m₂ .b))
      (.running [] rec.target
        (List.replicate (m₁ - rec.dx) .a ++ mid ++ List.replicate (m₂ - rec.db) .b)) := by
  cases h with
  | @skipAll q₁ r dx targets ha hta hth htb hend hr =>
    dsimp at hm₁ hm₂ ⊢
    have s1 : NRStepN M dx
        (.running [] q (List.replicate m₁ .a ++ (mid ++ List.replicate m₂ .b)))
        (.running [] q₁ (List.replicate (m₁ - dx) .a ++ (mid ++ List.replicate m₂ .b))) :=
      pureLetterChain_to_nrStepN ha (by omega) [] _
    have s2 : NRStep M
        (.running [] q₁ (List.replicate (m₁ - dx) .a ++ (mid ++ List.replicate m₂ .b)))
        (.running [] r (List.replicate (m₁ - dx) .a ++ (mid ++ List.replicate m₂ .b))) := by
      simpa using NRStep.returnEnd (M := M) [] q₁ r _ targets
        (fun z _ => by cases z <;> assumption) hend hr
    simpa [List.append_assoc] using nrStepN_trans s1 (NRStepN.step s2 (NRStepN.refl _))
  | @jumpB q₁ q₂ q₃ r dx db₀ targets ha hta hth hnb hq₂ hb htb₃ hend hr =>
    dsimp at hm₁ hm₂ ⊢
    have s1 : NRStepN M dx
        (.running [] q (List.replicate m₁ .a ++ (mid ++ List.replicate m₂ .b)))
        (.running [] q₁ (List.replicate (m₁ - dx) .a ++ (mid ++ List.replicate m₂ .b))) :=
      pureLetterChain_to_nrStepN ha (by omega) [] _
    have hm2_split : m₂ = (m₂ - 1) + 1 := by omega
    have hmid_tr : ∀ c ∈ List.replicate (m₁ - dx) ABHash.a ++ mid, c ∈ M.translucent q₁ := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact (List.mem_replicate.1 hc).2 ▸ hta
      · rcases hmid c hc with rfl | rfl
        · exact hta
        · exact hth
    have s2 : NRStep M
        (.running [] q₁ (List.replicate (m₁ - dx) .a ++ (mid ++ List.replicate m₂ .b)))
        (.running (List.replicate (m₁ - dx) .a ++ mid) q₂ (List.replicate (m₂ - 1) .b)) := by
      have hst := NRStep.consume (M := M) [] q₁ q₂ (List.replicate (m₁ - dx) .a ++ mid) .b
        (List.replicate (m₂ - 1) .b) hmid_tr hnb hq₂
      rw [List.append_assoc, List.nil_append] at hst
      rw [hm2_split, List.replicate_succ]
      exact hst
    have s3 : NRStepN M db₀
        (.running (List.replicate (m₁ - dx) .a ++ mid) q₂ (List.replicate (m₂ - 1) .b))
        (.running (List.replicate (m₁ - dx) .a ++ mid) q₃
          (List.replicate (m₂ - (db₀ + 1)) .b)) := by
      have heq : m₂ - 1 - db₀ = m₂ - (db₀ + 1) := by omega
      rw [← heq]
      simpa using pureLetterChain_to_nrStepN hb (m := m₂ - 1) (by omega)
        (List.replicate (m₁ - dx) .a ++ mid) []
    have s4 : NRStep M
        (.running (List.replicate (m₁ - dx) .a ++ mid) q₃ (List.replicate (m₂ - (db₀ + 1)) .b))
        (.running [] r
          (List.replicate (m₁ - dx) .a ++ mid ++ List.replicate (m₂ - (db₀ + 1)) .b)) :=
      NRStep.returnEnd (M := M) _ q₃ r _ targets
        (fun z hz => (List.mem_replicate.1 hz).2 ▸ htb₃) hend hr
    have hcomb := nrStepN_trans (nrStepN_trans s1 (NRStepN.step s2 (NRStepN.refl _)))
      (nrStepN_trans s3 (NRStepN.step s4 (NRStepN.refl _)))
    have hstep_eq : dx + 1 + (db₀ + 1) = dx + 1 + db₀ + 1 := by omega
    rw [hstep_eq] at hcomb
    simpa [List.append_assoc] using hcomb

private def traceSteps {Q : Type} (ts : List (SweepRecord Q)) : ℕ :=
  (ts.map SweepRecord.steps).sum

private def traceDx {Q : Type} (ts : List (SweepRecord Q)) : ℕ :=
  (ts.map SweepRecord.dx).sum

private def traceDb {Q : Type} (ts : List (SweepRecord Q)) : ℕ :=
  (ts.map SweepRecord.db).sum

private def Case2Trace {Q : Type} (M : TranslucentNFA Q ABHash) :
    Q → Q → List (SweepRecord Q) → Prop
  | q, r, [] => q = r
  | q, r, rec :: rest => Case2Step M q rec ∧ Case2Trace M rec.target r rest

private theorem Case2Trace.append {Q : Type} {M : TranslucentNFA Q ABHash}
    {q₁ q₂ q₃ : Q} {ts₁ ts₂ : List (SweepRecord Q)}
    (h₁ : Case2Trace M q₁ q₂ ts₁) (h₂ : Case2Trace M q₂ q₃ ts₂) :
    Case2Trace M q₁ q₃ (ts₁ ++ ts₂) := by
  induction ts₁ generalizing q₁ with
  | nil => cases h₁; exact h₂
  | cons rec rest ih => exact ⟨h₁.1, ih h₁.2⟩

private theorem Case2Trace.to_nrStepN {Q : Type} {M : TranslucentNFA Q ABHash}
    {q r : Q} {ts : List (SweepRecord Q)} (h : Case2Trace M q r ts)
    (m₁ m₂ : ℕ) (hm₁ : traceDx ts < m₁) (hm₂ : traceDb ts < m₂)
    {mid : List ABHash} (hmid : ∀ c ∈ mid, c = .a ∨ c = .hash) :
    NRStepN M (traceSteps ts)
      (.running [] q (List.replicate m₁ .a ++ mid ++ List.replicate m₂ .b))
      (.running [] r
        (List.replicate (m₁ - traceDx ts) .a ++ mid ++ List.replicate (m₂ - traceDb ts) .b)) := by
  induction ts generalizing q m₁ m₂ with
  | nil =>
    cases h
    simp [traceSteps, traceDx, traceDb, NRStepN.refl]
  | cons rec rest ih =>
    have hdx_cons : traceDx (rec :: rest) = rec.dx + traceDx rest := rfl
    have hdb_cons : traceDb (rec :: rest) = rec.db + traceDb rest := rfl
    have hst_cons : traceSteps (rec :: rest) = rec.steps + traceSteps rest := rfl
    rw [hdx_cons] at hm₁ ⊢
    rw [hdb_cons] at hm₂ ⊢
    rw [hst_cons]
    have s1 := h.1.to_nrStepN m₁ m₂ (by omega) (by omega) hmid
    have s2 := ih h.2 (m₁ - rec.dx) (m₂ - rec.db) (by omega) (by omega)
    simpa [Nat.sub_sub] using nrStepN_trans s1 s2

private theorem Case2Trace.steps_ge_len {Q : Type} {M : TranslucentNFA Q ABHash}
    {q r : Q} {ts : List (SweepRecord Q)} (h : Case2Trace M q r ts) :
    ts.length ≤ traceSteps ts := by
  induction ts generalizing q with
  | nil => simp [traceSteps]
  | cons rec rest ih =>
    have hst : traceSteps (rec :: rest) = rec.steps + traceSteps rest := rfl
    rw [hst, List.length_cons]
    have hpos := h.1.steps_pos
    have hrest := ih h.2
    omega

private theorem traceDx_le_mul {Q : Type} {K : ℕ} (ts : List (SweepRecord Q))
    (h : ∀ r ∈ ts, r.dx < K ∧ r.db ≤ K) : traceDx ts ≤ ts.length * K := by
  induction ts with
  | nil => simp [traceDx]
  | cons r rs ih =>
    have hdx : traceDx (r :: rs) = r.dx + traceDx rs := rfl
    rw [hdx, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := (h r List.mem_cons_self).1
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem traceDb_le_mul {Q : Type} {K : ℕ} (ts : List (SweepRecord Q))
    (h : ∀ r ∈ ts, r.dx < K ∧ r.db ≤ K) : traceDb ts ≤ ts.length * K := by
  induction ts with
  | nil => simp [traceDb]
  | cons r rs ih =>
    have hdb : traceDb (r :: rs) = r.db + traceDb rs := rfl
    rw [hdb, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := (h r List.mem_cons_self).2
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem Case2Trace.stateAt_split {Q : Type} {M : TranslucentNFA Q ABHash}
    {q r : Q} {ts : List (SweepRecord Q)} (h : Case2Trace M q r ts) :
    ∀ i ≤ ts.length,
      let s := match (ts.take i).getLast? with | none => q | some rec => rec.target
      Case2Trace M q s (ts.take i) ∧ Case2Trace M s r (ts.drop i) := by
  induction ts generalizing q with
  | nil =>
    intro i hi
    have hi0 : i = 0 := Nat.le_zero.1 hi
    subst hi0
    exact ⟨rfl, h⟩
  | cons rec rest ih =>
    intro i hi
    cases i with
    | zero => exact ⟨rfl, h⟩
    | succ i' =>
      have hi' : i' ≤ rest.length := Nat.le_of_succ_le_succ hi
      have hsub := ih h.2 i' hi'
      have hlast : ((rec :: rest).take (i' + 1)).getLast? =
          match (rest.take i').getLast? with
          | none => some rec
          | some r' => some r' := by
        simp only [List.take_succ_cons]
        cases hrt : rest.take i' with
        | nil => simp
        | cons x xs =>
          simp only [List.getLast?_cons_cons,
            List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
      cases hrt : (rest.take i').getLast? with
      | none =>
        simp only [hlast, hrt] at hsub ⊢
        exact ⟨⟨h.1, hsub.1⟩, hsub.2⟩
      | some r' =>
        simp only [hlast, hrt] at hsub ⊢
        exact ⟨⟨h.1, hsub.1⟩, hsub.2⟩

private theorem list_three_way {α : Type} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    l = l.take i ++ (l.drop i).take (j - i) ++ l.drop j := by
  have ha : (l.drop i).take (j - i) ++ (l.drop i).drop (j - i) = l.drop i :=
    List.take_append_drop _ _
  have hb : (l.drop i).drop (j - i) = l.drop j := by
    rw [List.drop_drop]; congr 1; omega
  rw [hb] at ha
  rw [List.append_assoc, ha, List.take_append_drop]

private theorem traceDx_split {Q : Type} (ts : List (SweepRecord Q)) {i j : ℕ} (hij : i ≤ j) :
    traceDx (ts.take i ++ ts.drop j) + traceDx ((ts.drop i).take (j - i)) = traceDx ts := by
  conv_rhs => rw [list_three_way ts hij]
  simp only [traceDx, List.map_append, List.sum_append]
  omega

private theorem traceDb_split {Q : Type} (ts : List (SweepRecord Q)) {i j : ℕ} (hij : i ≤ j) :
    traceDb (ts.take i ++ ts.drop j) + traceDb ((ts.drop i).take (j - i)) = traceDb ts := by
  conv_rhs => rw [list_three_way ts hij]
  simp only [traceDb, List.map_append, List.sum_append]
  omega

private theorem traceSteps_split {Q : Type} (ts : List (SweepRecord Q)) {i j : ℕ} (hij : i ≤ j) :
    traceSteps (ts.take i ++ ts.drop j) + traceSteps ((ts.drop i).take (j - i)) =
      traceSteps ts := by
  conv_rhs => rw [list_three_way ts hij]
  simp only [traceSteps, List.map_append, List.sum_append]
  omega

/-! ### Factored Case 1 subcases (Case 1.2, Case 1.1.2, Case 1.1.1, Case 1) -/

/-- Case 1.2: `{a, #} ⊆ τ(r₁)` after reading `y₀ + 1` `#`'s. -/
private theorem lc_case12 {Q : Type} {M : TranslucentNFA Q ABHash}
    {L : Language ABHash} (hL : M.nrLanguage = L) (hSpec : LcSpec L)
    {n m X B x₁ y₀ : ℕ} {r₁ : Q}
    (hn : X + x₁ + y₀ + 4 ≤ n) (hm : B + 2 ≤ m)
    (hta : ABHash.a ∈ M.translucent r₁) (hth : ABHash.hash ∈ M.translucent r₁)
    (hr₁_acc : NRStepsPlus M
      (.running (List.replicate (n - X - x₁) .a) r₁
        (List.replicate (n - 1 - y₀) .hash ++
          (List.replicate n .a ++ .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))
      .accept)
    (hpre12 : NRSteps M
      (.running [] M.start
        (List.replicate (n - 1) .a ++ List.replicate (y₀ + 1) .hash ++
          .a :: (List.replicate (n - (y₀ + 1)) .hash ++ List.replicate n .a ++
            .hash :: (List.replicate m .a ++ List.replicate m .b))))
      (.running (List.replicate (n - 1 - X - x₁) .a) r₁
        (.a :: (List.replicate (n - (y₀ + 1)) .hash ++ List.replicate n .a ++
          .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))) :
    False := by
  set y₁ := y₀ + 1
  have hmerge_a : List.replicate (n - 1 - X - x₁) ABHash.a ++ [.a] =
      List.replicate (n - X - x₁) .a := by
    have heq : n - 1 - X - x₁ + 1 = n - X - x₁ := by omega
    rw [← heq, List.replicate_succ']
  obtain ⟨_, _, hrun⟩ := exists_nrStepN_of_nrStepsPlus hr₁_acc
  cases hrun with
  | step hstep hrest =>
    rcases TranslucentNFA.nrStep_running_cases hstep with
      ⟨r₂, x, c, y, hv, hc_eq, hx, hc, hr₂⟩ |
      ⟨r₀, targets, hc_eq, hvt, hend, hr₀⟩ |
      ⟨_, hvt, hend⟩
    · have hc_b : c = .b := by
        cases c with | a => exact absurd hta hc | hash => exact absurd hth hc | b => rfl
      subst hc_b
      have hmid_tr : ∀ z ∈ List.replicate (n - 1 - y₀) ABHash.hash ++ List.replicate n .a ++
          .hash :: List.replicate m .a, z ∈ M.translucent r₁ := fun z hz => by
        rcases abhash_no_b (by simp) z hz with rfl | rfl <;> assumption
      have hmb : m - B = (m - B - 1) + 1 := by omega
      have hv' : (List.replicate (n - 1 - y₀) .hash ++ List.replicate n .a ++
          .hash :: List.replicate m .a) ++ .b :: List.replicate (m - B - 1) .b = x ++ .b :: y := by
        rw [← hv, hmb, List.replicate_succ]; simp [List.append_assoc]
      obtain ⟨hx_eq, _, hy_eq⟩ := TranslucentNFA.list_split_first_visible hmid_tr hc hx hc hv'
      subst hx_eq
      have hy_rep : .b :: y = List.replicate (m - B) .b := by
        rw [← hy_eq]; conv_rhs => rw [hmb, List.replicate_succ]
      have hmid12_tr : ∀ z ∈ ABHash.a :: (List.replicate (n - y₁) .hash ++
          List.replicate n .a ++ .hash :: List.replicate m .a), z ∈ M.translucent r₁ := by
        intro z hz; rcases abhash_no_b (by simp) z hz with rfl | rfl <;> assumption
      have hstep12 : NRStep M
          (.running (List.replicate (n - 1 - X - x₁) .a) r₁
            (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))
          (.running (List.replicate (n - 1 - X - x₁) .a ++
              (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
                .hash :: List.replicate m .a))) r₂ y) := by
        have hre : ABHash.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
            .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)) =
            (ABHash.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
              .hash :: List.replicate m .a)) ++ .b :: y := by
          rw [hy_rep]; simp [List.append_assoc]
        rw [hre]; exact NRStep.consume (M := M) _ r₁ r₂ _ .b y hmid12_tr hc hr₂
      have hleft_eq : List.replicate (n - 1 - X - x₁) ABHash.a ++
          (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
            .hash :: List.replicate m .a)) =
          List.replicate (n - X - x₁) .a ++
            (List.replicate (n - 1 - y₀) .hash ++ List.replicate n .a ++
              .hash :: List.replicate m .a) := by
        have heq_y : n - y₁ = n - 1 - y₀ := by omega
        rw [heq_y, ← hmerge_a]; simp [List.append_assoc]
      rw [hleft_eq] at hstep12; rw [hc_eq] at hrest
      exact hSpec.not_mem_case12 n m y₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre12.trans (Relation.ReflTransGen.head hstep12 hrest.to_nrSteps)))
    · have htb : ABHash.b ∈ M.translucent r₁ := hvt .b (by simp [List.mem_replicate]; omega)
      have hstep12 : NRStep M
          (.running (List.replicate (n - 1 - X - x₁) .a) r₁
            (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))
          (.running [] r₀
            (List.replicate (n - 1 - X - x₁) .a ++
              (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
                .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))) :=
        NRStep.returnEnd (M := M) _ r₁ r₀ _ targets
          (fun z _ => by cases z <;> assumption) hend hr₀
      have htape_eq : List.replicate (n - 1 - X - x₁) ABHash.a ++
          (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
            .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))) =
          List.replicate (n - X - x₁) .a ++
            (List.replicate (n - 1 - y₀) .hash ++
              (List.replicate n .a ++
                .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))) := by
        have heq_y : n - y₁ = n - 1 - y₀ := by omega
        rw [heq_y, ← hmerge_a]; simp [List.append_assoc]
      rw [htape_eq] at hstep12
      rw [hc_eq] at hrest
      exact hSpec.not_mem_case12 n m y₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre12.trans (Relation.ReflTransGen.head hstep12 hrest.to_nrSteps)))
    · have htb : ABHash.b ∈ M.translucent r₁ := hvt .b (by simp [List.mem_replicate]; omega)
      have hstep12 : NRStep M
          (.running (List.replicate (n - 1 - X - x₁) .a) r₁
            (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))) .accept :=
        NRStep.acceptEnd (M := M) _ r₁ _ (fun z _ => by cases z <;> assumption) hend
      exact hSpec.not_mem_case12 n m y₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre12.trans (Relation.ReflTransGen.single hstep12)))

/-- Case 1.1.2: `{a, #} ⊆ τ(q₅)` after reading `z₀ + 1` copies of `a` from the second `a^n`. -/
private theorem lc_case112 {Q : Type} {M : TranslucentNFA Q ABHash}
    {L : Language ABHash} (hL : M.nrLanguage = L) (hSpec : LcSpec L)
    {n m X B x₁ y₀ z₀ : ℕ} {q₅ : Q}
    (hn : X + x₁ + y₀ + z₀ + 4 ≤ n) (hm : B + 2 ≤ m)
    (hta : ABHash.a ∈ M.translucent q₅) (hth : ABHash.hash ∈ M.translucent q₅)
    (hq₅_acc : NRStepsPlus M
      (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₅
        (List.replicate (n - 1 - z₀) .a ++
          .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))) .accept)
    (hpre112 : NRSteps M
      (.running [] M.start
        (List.replicate n .a ++ List.replicate (n - 1) .hash ++ List.replicate (z₀ + 1) .a ++
          .hash :: (List.replicate (n - (z₀ + 1)) .a ++
            .hash :: (List.replicate m .a ++ List.replicate m .b))))
      (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - 1 - y₀) .hash) q₅
        (.hash :: (List.replicate (n - (z₀ + 1)) .a ++
          .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))) :
    False := by
  set z₁ := z₀ + 1
  have hmerge_h : List.replicate (n - 1 - 1 - y₀) ABHash.hash ++ [.hash] =
      List.replicate (n - 1 - y₀) .hash := by
    have heq : n - 1 - 1 - y₀ + 1 = n - 1 - y₀ := by omega
    rw [← heq, List.replicate_succ']
  obtain ⟨_, _, hrun⟩ := exists_nrStepN_of_nrStepsPlus hq₅_acc
  cases hrun with
  | step hstep hrest =>
    rcases TranslucentNFA.nrStep_running_cases hstep with
      ⟨q₆, x, c, y, hv, hc_eq, hx, hc, hq₆⟩ |
      ⟨p₀, targets, hc_eq, hvt, hend, hp₀⟩ |
      ⟨_, hvt, hend⟩
    · have hc_b : c = .b := by
        cases c with | a => exact absurd hta hc | hash => exact absurd hth hc | b => rfl
      subst hc_b
      have hmid_tr : ∀ z ∈ List.replicate (n - 1 - z₀) ABHash.a ++ .hash :: List.replicate m .a,
          z ∈ M.translucent q₅ := fun z hz => by
        rcases abhash_no_b (by simp) z hz with rfl | rfl <;> assumption
      have hmb : m - B = (m - B - 1) + 1 := by omega
      have hv' : (List.replicate (n - 1 - z₀) .a ++ .hash :: List.replicate m .a) ++
          .b :: List.replicate (m - B - 1) .b = x ++ .b :: y := by
        rw [← hv, hmb, List.replicate_succ]; simp [List.append_assoc]
      obtain ⟨hx_eq, _, hy_eq⟩ := TranslucentNFA.list_split_first_visible hmid_tr hc hx hc hv'
      subst hx_eq
      have hy_rep : .b :: y = List.replicate (m - B) .b := by
        rw [← hy_eq]; conv_rhs => rw [hmb, List.replicate_succ]
      have hmid112_tr : ∀ z ∈ ABHash.hash :: (List.replicate (n - z₁) .a ++
          .hash :: List.replicate m .a), z ∈ M.translucent q₅ := fun z hz => by
        rcases abhash_no_b (by simp) z hz with rfl | rfl <;> assumption
      have hstep112 : NRStep M
          (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - 1 - y₀) .hash) q₅
            (.hash :: (List.replicate (n - z₁) .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))
          (.running ((List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - 1 - y₀) .hash) ++
              (.hash :: (List.replicate (n - z₁) .a ++ .hash :: List.replicate m .a))) q₆ y) := by
        have hre : ABHash.hash :: (List.replicate (n - z₁) .a ++
            .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)) =
            (ABHash.hash :: (List.replicate (n - z₁) .a ++ .hash :: List.replicate m .a)) ++
              .b :: y := by
          rw [hy_rep]; simp [List.append_assoc]
        rw [hre]; exact NRStep.consume (M := M) _ q₅ q₆ _ .b y hmid112_tr hc hq₆
      have hleft_eq : (List.replicate (n - X - x₁) ABHash.a ++
          List.replicate (n - 1 - 1 - y₀) .hash) ++
          (.hash :: (List.replicate (n - z₁) .a ++ .hash :: List.replicate m .a)) =
          (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) ++
            (List.replicate (n - 1 - z₀) .a ++ .hash :: List.replicate m .a) := by
        have heq_z : n - z₁ = n - 1 - z₀ := by omega
        rw [heq_z, ← hmerge_h]; simp [List.append_assoc]
      rw [hleft_eq] at hstep112
      rw [hc_eq] at hrest
      exact hSpec.not_mem_case112 n m z₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre112.trans (Relation.ReflTransGen.head hstep112 hrest.to_nrSteps)))
    · have htb : ABHash.b ∈ M.translucent q₅ := hvt .b (by simp [List.mem_replicate]; omega)
      have hstep112 : NRStep M
          (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - 1 - y₀) .hash) q₅
            (.hash :: (List.replicate (n - z₁) .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))
          (.running [] p₀
            ((List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - 1 - y₀) .hash) ++
              (.hash :: (List.replicate (n - z₁) .a ++
                .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))) :=
        NRStep.returnEnd (M := M) _ q₅ p₀ _ targets
          (fun z _ => by cases z <;> assumption) hend hp₀
      have htape_eq : (List.replicate (n - X - x₁) ABHash.a ++
          List.replicate (n - 1 - 1 - y₀) .hash) ++
          (.hash :: (List.replicate (n - z₁) .a ++
            .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))) =
          (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) ++
            (List.replicate (n - 1 - z₀) .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)) := by
        have heq_z : n - z₁ = n - 1 - z₀ := by omega
        rw [heq_z, ← hmerge_h]; simp [List.append_assoc]
      rw [htape_eq] at hstep112
      rw [hc_eq] at hrest
      exact hSpec.not_mem_case112 n m z₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre112.trans (Relation.ReflTransGen.head hstep112 hrest.to_nrSteps)))
    · have htb : ABHash.b ∈ M.translucent q₅ := hvt .b (by simp [List.mem_replicate]; omega)
      have hstep112 : NRStep M
          (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - 1 - y₀) .hash) q₅
            (.hash :: (List.replicate (n - z₁) .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))) .accept :=
        NRStep.acceptEnd (M := M) _ q₅ _ (fun z _ => by cases z <;> assumption) hend
      exact hSpec.not_mem_case112 n m z₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre112.trans (Relation.ReflTransGen.single hstep112)))

/-- Case 1.1.1: `a ∈ τ(p₄)` after jumping over `a^(n - z₁)`, consuming `#`, and reading `l₁`
copies of `a` from `a^m`. -/
private theorem lc_case111 {Q : Type} {M : TranslucentNFA Q ABHash}
    {L : Language ABHash} (hL : M.nrLanguage = L) (hSpec : LcSpec L)
    {n m X B x₁ y₀ z₀ l₁ : ℕ} {p₄ : Q}
    (hn : X + x₁ + y₀ + z₀ + 4 ≤ n) (hm : B + l₁ + 2 ≤ m)
    (hta_p₄ : ABHash.a ∈ M.translucent p₄)
    (hp₄_acc : NRStepsPlus M
      (.running
        (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash ++
          List.replicate (n - 1 - z₀) .a) p₄
        (List.replicate (m - l₁) .a ++ List.replicate (m - B) .b)) .accept)
    (hpre111 : NRSteps M
      (.running [] M.start
        (List.replicate n .a ++ List.replicate n .hash ++ List.replicate (z₀ + 1) .a ++
          .hash :: (List.replicate (m + n - (z₀ + 1)) .a ++ List.replicate m .b)))
      (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) p₄
        (List.replicate (m + n - (z₀ + 1) - l₁) .a ++ List.replicate (m - B) .b))) :
    False := by
  set z₁ := z₀ + 1
  have hmerge_am : List.replicate (n - 1 - z₀) ABHash.a ++ List.replicate (m - l₁) .a =
      List.replicate (m + n - z₁ - l₁) .a := by
    rw [← List.replicate_add]; congr 1; omega
  obtain ⟨_, _, hrun⟩ := exists_nrStepN_of_nrStepsPlus hp₄_acc
  cases hrun with
  | step hstep hrest =>
    rcases TranslucentNFA.nrStep_running_cases hstep with
      ⟨p₅, x₅, c₅, y₅, hv₅, hc5_eq, hx₅, hc₅, hp₅⟩ |
      ⟨p₀, targets, hc5_eq, hvt₅, hend₅, hp₀⟩ |
      ⟨_, hvt₅, hend₅⟩
    · obtain ⟨x₅', rfl, hsuf₅⟩ := replicate_prefix_of_first_visible hta_p₄ hx₅ hc₅ hv₅
      have hc₅_b : c₅ = .b := by
        have : c₅ ∈ List.replicate (m - B) ABHash.b := by rw [hsuf₅]; simp
        exact (List.mem_replicate.1 this).2
      subst hc₅_b
      have hx₅'_nil : x₅' = [] := by
        cases x₅' with
        | nil => rfl
        | cons d ds =>
          have hd_b : d = .b := by
            have : d ∈ List.replicate (m - B) ABHash.b := by rw [hsuf₅]; simp
            exact (List.mem_replicate.1 this).2
          subst hd_b
          exact absurd (hx₅ .b (by simp)) hc₅
      subst hx₅'_nil
      have hstep111 : NRStep M
          (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) p₄
            (List.replicate (m + n - z₁ - l₁) .a ++ List.replicate (m - B) .b))
          (.running
            ((List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) ++
              List.replicate (m + n - z₁ - l₁) .a) p₅ y₅) := by
        rw [hsuf₅]
        exact NRStep.consume (M := M) _ p₄ p₅ (List.replicate (m + n - z₁ - l₁) .a)
          .b y₅ (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta_p₄) hc₅ hp₅
      rw [hc5_eq] at hrest
      have hrest' : NRSteps M
          (.running
            ((List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) ++
              List.replicate (m + n - z₁ - l₁) .a) p₅ y₅) .accept := by
        rw [← hmerge_am]
        simpa [List.append_assoc] using hrest.to_nrSteps
      exact hSpec.not_mem_case111 n m z₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre111.trans (Relation.ReflTransGen.head hstep111 hrest')))
    · have htb_p₄ : ABHash.b ∈ M.translucent p₄ :=
        hvt₅ .b (List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩))
      have hstep111 : NRStep M
          (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) p₄
            (List.replicate (m + n - z₁ - l₁) .a ++ List.replicate (m - B) .b))
          (.running [] p₀
            ((List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) ++
              (List.replicate (m + n - z₁ - l₁) .a ++ List.replicate (m - B) .b))) :=
        NRStep.returnEnd (M := M) _ p₄ p₀ _ targets (fun z hz => by
          simp only [List.mem_append, List.mem_replicate] at hz
          rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hta_p₄
          · exact htb_p₄) hend₅ hp₀
      rw [hc5_eq] at hrest
      have hrest' : NRSteps M
          (.running [] p₀
            ((List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) ++
              (List.replicate (m + n - z₁ - l₁) .a ++ List.replicate (m - B) .b))) .accept := by
        rw [← hmerge_am]
        simp only [List.append_assoc] at hrest ⊢
        exact hrest.to_nrSteps
      exact hSpec.not_mem_case111 n m z₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre111.trans (Relation.ReflTransGen.head hstep111 hrest')))
    · have htb_p₄ : ABHash.b ∈ M.translucent p₄ :=
        hvt₅ .b (List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩))
      have hstep111 : NRStep M
          (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) p₄
            (List.replicate (m + n - z₁ - l₁) .a ++ List.replicate (m - B) .b)) .accept :=
        NRStep.acceptEnd (M := M) _ p₄ _ (fun z hz => by
          simp only [List.mem_append, List.mem_replicate] at hz
          rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hta_p₄
          · exact htb_p₄) hend₅
      exact hSpec.not_mem_case111 n m z₁ (by omega) (by omega) (by omega) (by omega)
        (mem_of_nrSteps hL (hpre111.trans (Relation.ReflTransGen.single hstep111)))

/-- Case 1 contradiction (after jumping from prefix `a^n` to the first `#` of `#^n`). -/
private theorem lc_case1_contradiction {Q : Type} [Fintype Q] {M : TranslucentNFA Q ABHash}
    {L : Language ABHash} (hL : M.nrLanguage = L) (hSpec : LcSpec L)
    {n m X B x₁ : ℕ} {s₀ q₁ q₂ : Q} {ts : List (SweepRecord Q)}
    (hn : X + 3 * Fintype.card Q + 5 ≤ n) (hm : B + Fintype.card Q + 2 ≤ m)
    (htrace : Case2Trace M M.start s₀ ts) (hX : traceDx ts = X) (hB : traceDb ts = B)
    (hcx₁ : PureLetterChain M .a s₀ q₁ x₁) (hx₁_lt : x₁ < Fintype.card Q)
    (hta₁ : ABHash.a ∈ M.translucent q₁) (hnh₁ : ABHash.hash ∉ M.translucent q₁)
    (hq₂ : q₂ ∈ M.step q₁ .hash)
    (hq₂_acc : NRStepsPlus M
      (.running (List.replicate (n - X - x₁) .a) q₂
        (List.replicate (n - 1) .hash ++ List.replicate n .a ++
          .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))) .accept) :
    False := by
  set K := Fintype.card Q
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hreach_q₂ : ∀ (m₁ : ℕ) (mid_h : ℕ) (tail_mid : List ABHash),
      X + x₁ < m₁ → 1 ≤ mid_h → (∀ c ∈ tail_mid, c = .a ∨ c = .hash) →
      NRSteps M
        (.running [] M.start
          (List.replicate m₁ .a ++
            (List.replicate mid_h .hash ++ tail_mid) ++ List.replicate m .b))
        (.running (List.replicate (m₁ - X - x₁) .a) q₂
          (List.replicate (mid_h - 1) .hash ++ (tail_mid ++ List.replicate (m - B) .b))) := by
    intro m₁ mid_h tail_mid hm₁ hmh htm
    have hmid_all : ∀ c ∈ List.replicate mid_h ABHash.hash ++ tail_mid, c = .a ∨ c = .hash := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact Or.inr (List.mem_replicate.1 hc).2
      · exact htm c hc
    have s1 := (htrace.to_nrStepN m₁ m (by omega) (by omega) hmid_all).to_nrSteps
    rw [hX, hB] at s1
    have s2 : NRSteps M
        (.running [] s₀
          (List.replicate (m₁ - X) .a ++
            ((List.replicate mid_h .hash ++ tail_mid) ++ List.replicate (m - B) .b)))
        (.running [] q₁
          (List.replicate (m₁ - X - x₁) .a ++
            ((List.replicate mid_h .hash ++ tail_mid) ++ List.replicate (m - B) .b))) :=
      hcx₁.to_nrSteps (by omega) [] _
    have hmh_split : mid_h = (mid_h - 1) + 1 := by omega
    have s3 : NRStep M
        (.running [] q₁
          (List.replicate (m₁ - X - x₁) .a ++
            ((List.replicate mid_h .hash ++ tail_mid) ++ List.replicate (m - B) .b)))
        (.running (List.replicate (m₁ - X - x₁) .a) q₂
          (List.replicate (mid_h - 1) .hash ++ (tail_mid ++ List.replicate (m - B) .b))) := by
      rw [hmh_split, List.replicate_succ]
      have hstep0 := NRStep.consume (M := M) [] q₁ q₂
        (List.replicate (m₁ - X - x₁) .a) .hash
        (List.replicate (mid_h - 1) .hash ++ (tail_mid ++ List.replicate (m - B) .b))
        (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta₁) hnh₁ hq₂
      simpa [List.append_assoc] using hstep0
    have s1' : NRSteps M
        (.running [] M.start
          (List.replicate m₁ .a ++
            (List.replicate mid_h .hash ++ tail_mid) ++ List.replicate m .b))
        (.running [] s₀
          (List.replicate (m₁ - X) .a ++
            ((List.replicate mid_h .hash ++ tail_mid) ++ List.replicate (m - B) .b))) := by
      simpa [List.append_assoc] using s1
    exact s1'.trans (s2.trans (Relation.ReflTransGen.single s3))
  have hq₂_acc' : NRStepsPlus M
      (.running (List.replicate (n - X - x₁) .a) q₂
        (List.replicate (n - 1) .hash ++
          (List.replicate n .a ++ .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))
      .accept := by
    simpa [List.append_assoc] using hq₂_acc
  obtain ⟨y₀, hy₀_le, r₁, hcy, hr₁_acc, hterm_y⟩ := extract_pureLetterChain hq₂_acc'
  by_cases hbig_y : K ≤ y₀
  · obtain ⟨y₀', hy₀'_lt, hy₀'_diff, hcy'⟩ := hcy.pump hbig_y
    set d := y₀ - y₀'
    have s1 := hreach_q₂ n (n - d) (List.replicate n .a ++ .hash :: List.replicate m .a)
      (by omega) (by omega) (abhash_no_b (by simp))
    have s2 : NRSteps M
        (.running (List.replicate (n - X - x₁) .a) q₂
          (List.replicate (n - d - 1) .hash ++
            (List.replicate n .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))
        (.running (List.replicate (n - X - x₁) .a) r₁
          (List.replicate (n - 1 - y₀) .hash ++
            (List.replicate n .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))) := by
      have heq : n - d - 1 - y₀' = n - 1 - y₀ := by omega
      rw [← heq]
      exact hcy'.to_nrSteps (by omega) _ _
    have htot := (by simpa [List.append_assoc] using s1 : NRSteps M _ _).trans
      (s2.trans hr₁_acc.to_reflTransGen)
    exact hSpec.not_mem_hash_short n m d hn1 hm1 (by omega) (by omega)
      (mem_of_nrSteps hL (by simpa [List.append_assoc] using htot))
  · push Not at hbig_y
    have hth_r₁ : ABHash.hash ∈ M.translucent r₁ := by
      rcases hterm_y with rfl | hth
      · omega
      · exact hth
    by_cases hta_r₁ : ABHash.a ∈ M.translucent r₁
    · set y₁ := y₀ + 1
      have s1 := hreach_q₂ (n - 1) y₁
        (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
          .hash :: List.replicate m .a)) (by omega) (by omega) (abhash_no_b (by simp))
      have s2 : NRSteps M
          (.running (List.replicate (n - 1 - X - x₁) .a) q₂
            (List.replicate (y₁ - 1) .hash ++
              (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
                .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))))
          (.running (List.replicate (n - 1 - X - x₁) .a) r₁
            (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))) := by
        have hsub : y₁ - 1 - y₀ = 0 := by omega
        have hstep := hcy.to_nrSteps (m := y₁ - 1) (by omega)
          (List.replicate (n - 1 - X - x₁) .a)
          (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
            .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))
        rw [hsub, List.replicate_zero, List.nil_append] at hstep
        exact hstep
      have hpre12 : NRSteps M
          (.running [] M.start
            (List.replicate (n - 1) .a ++ List.replicate y₁ .hash ++
              .a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
                .hash :: (List.replicate m .a ++ List.replicate m .b))))
          (.running (List.replicate (n - 1 - X - x₁) .a) r₁
            (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))) := by
        have s1' : NRSteps M
            (.running [] M.start
              (List.replicate (n - 1) .a ++ List.replicate y₁ .hash ++
                .a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
                  .hash :: (List.replicate m .a ++ List.replicate m .b))))
            (.running (List.replicate (n - 1 - X - x₁) .a) q₂
              (List.replicate (y₁ - 1) .hash ++
                (.a :: (List.replicate (n - y₁) .hash ++ List.replicate n .a ++
                  .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))) := by
          simpa [List.append_assoc] using s1
        exact s1'.trans s2
      exact lc_case12 hL hSpec (by omega) (by omega) hta_r₁ hth_r₁ hr₁_acc hpre12
    · obtain ⟨_, _, hrun_r₁⟩ := exists_nrStepN_of_nrStepsPlus hr₁_acc
      cases hrun_r₁ with
      | step hstep_r₁ hrest_r₁ =>
        rcases TranslucentNFA.nrStep_running_cases hstep_r₁ with
          ⟨q₃, x, c, y, hv, hc_eq, hx, hc, hq₃⟩ |
          ⟨_, _, _, hvt, _, _⟩ |
          ⟨_, hvt, _⟩
        · obtain ⟨x', rfl, hsuf⟩ := replicate_prefix_of_first_visible hth_r₁ hx hc hv
          have hx'_nil : x' = [] := by
            cases x' with
            | nil => rfl
            | cons d ds =>
              have hn_split : n = (n - 1) + 1 := by omega
              rw [hn_split, List.replicate_succ, List.cons_append, List.cons_append,
                List.cons.injEq] at hsuf
              exact absurd (hsuf.1 ▸ hx d (by simp)) hta_r₁
          subst hx'_nil
          have hca_y : c = .a ∧ y = List.replicate (n - 1) .a ++
              .hash :: (List.replicate m .a ++ List.replicate (m - B) .b) := by
            have hn_split : n = (n - 1) + 1 := by omega
            rw [hn_split, List.replicate_succ, List.cons_append, List.nil_append,
              List.cons.injEq] at hsuf
            exact ⟨hsuf.1.symm, hsuf.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hca_y
          rw [hc_eq] at hrest_r₁
          have hq₃_acc : NRStepsPlus M
              (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₃
                (List.replicate (n - 1) .a ++
                  .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))) .accept :=
            TranslucentNFA.nrSteps_accept_iff_plus.1 (by simpa using hrest_r₁.to_nrSteps)
          obtain ⟨z₀, hz₀_le, q₅, hcz, hq₅_acc, hterm_z⟩ := extract_pureLetterChain hq₃_acc
          have hreach_q₅ : ∀ (mid_h mid_a : ℕ) (tail_after_a : List ABHash),
              1 + y₀ ≤ mid_h → 1 + z₀ ≤ mid_a → (∀ c ∈ tail_after_a, c = .a ∨ c = .hash) →
              NRSteps M
                (.running [] M.start
                  (List.replicate n .a ++
                    (List.replicate mid_h .hash ++ (List.replicate mid_a .a ++ tail_after_a)) ++
                    List.replicate m .b))
                (.running (List.replicate (n - X - x₁) .a ++ List.replicate (mid_h - 1 - y₀) .hash)
                  q₅
                  (List.replicate (mid_a - 1 - z₀) .a ++
                    (tail_after_a ++ List.replicate (m - B) .b))) := by
            intro mid_h mid_a tail_after_a hmh hma hta_tail
            have htm : ∀ c ∈ List.replicate mid_a ABHash.a ++ tail_after_a,
                c = .a ∨ c = .hash := by
              intro c hc
              rcases List.mem_append.1 hc with hc | hc
              · exact Or.inl (List.mem_replicate.1 hc).2
              · exact hta_tail c hc
            have s1 := hreach_q₂ n mid_h (List.replicate mid_a .a ++ tail_after_a)
              (by omega) (by omega) htm
            have s2 := hcy.to_nrSteps (m := mid_h - 1) (by omega)
              (List.replicate (n - X - x₁) .a)
              (List.replicate mid_a .a ++ tail_after_a ++ List.replicate (m - B) .b)
            have hma_split : mid_a = (mid_a - 1) + 1 := by omega
            have s3 : NRStep M
                (.running (List.replicate (n - X - x₁) .a) r₁
                  (List.replicate (mid_h - 1 - y₀) .hash ++
                    (List.replicate mid_a .a ++ tail_after_a ++ List.replicate (m - B) .b)))
                (.running (List.replicate (n - X - x₁) .a ++ List.replicate (mid_h - 1 - y₀) .hash)
                  q₃
                  (List.replicate (mid_a - 1) .a ++
                    (tail_after_a ++ List.replicate (m - B) .b))) := by
              rw [hma_split, List.replicate_succ]
              have hst := NRStep.consume (M := M) (List.replicate (n - X - x₁) .a) r₁ q₃
                (List.replicate (mid_h - 1 - y₀) .hash) .a
                (List.replicate (mid_a - 1) .a ++ (tail_after_a ++ List.replicate (m - B) .b))
                (fun z hz => (List.mem_replicate.1 hz).2 ▸ hth_r₁) hta_r₁ hq₃
              simpa [List.append_assoc] using hst
            have s4 := hcz.to_nrSteps (m := mid_a - 1) (by omega)
              (List.replicate (n - X - x₁) .a ++ List.replicate (mid_h - 1 - y₀) .hash)
              (tail_after_a ++ List.replicate (m - B) .b)
            have s1' : NRSteps M
                (.running [] M.start
                  (List.replicate n .a ++
                    (List.replicate mid_h .hash ++ (List.replicate mid_a .a ++ tail_after_a)) ++
                    List.replicate m .b))
                (.running (List.replicate (n - X - x₁) .a) q₂
                  (List.replicate (mid_h - 1) .hash ++
                    (List.replicate mid_a .a ++ tail_after_a ++ List.replicate (m - B) .b))) := by
              simpa [List.append_assoc] using s1
            exact s1'.trans (s2.trans (Relation.ReflTransGen.head s3 s4))
          by_cases hbig_z : K ≤ z₀
          · obtain ⟨z₀', hz₀'_lt, hz₀'_diff, hcz'⟩ := hcz.pump hbig_z
            set d := z₀ - z₀'
            have s1 := hreach_q₂ n n (List.replicate (n - d) .a ++ .hash :: List.replicate m .a)
              (by omega) (by omega) (abhash_no_b (by simp))
            have s2 := hcy.to_nrSteps (m := n - 1) (by omega)
              (List.replicate (n - X - x₁) .a)
              (List.replicate (n - d) .a ++
                .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))
            have hnd_split : n - d = (n - d - 1) + 1 := by omega
            have s3 : NRStep M
                (.running (List.replicate (n - X - x₁) .a) r₁
                  (List.replicate (n - 1 - y₀) .hash ++
                    (List.replicate (n - d) .a ++
                      .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))))
                (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₃
                  (List.replicate (n - d - 1) .a ++
                    .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))) := by
              rw [hnd_split, List.replicate_succ]
              have hst := NRStep.consume (M := M) (List.replicate (n - X - x₁) .a) r₁ q₃
                (List.replicate (n - 1 - y₀) .hash) .a
                (List.replicate (n - d - 1) .a ++
                  .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))
                (fun z hz => (List.mem_replicate.1 hz).2 ▸ hth_r₁) hta_r₁ hq₃
              simpa [List.append_assoc] using hst
            have s4 : NRSteps M
                (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₃
                  (List.replicate (n - d - 1) .a ++
                    .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))
                (.running (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₅
                  (List.replicate (n - 1 - z₀) .a ++
                    .hash :: (List.replicate m .a ++ List.replicate (m - B) .b))) := by
              have heq : n - d - 1 - z₀' = n - 1 - z₀ := by omega
              rw [← heq]
              exact hcz'.to_nrSteps (by omega) _ _
            have htot := (by simpa [List.append_assoc] using s1 : NRSteps M _ _).trans
              (s2.trans (Relation.ReflTransGen.head s3 (s4.trans hq₅_acc.to_reflTransGen)))
            exact hSpec.not_mem_midA_short n m d hn1 hm1 (by omega) (by omega)
              (mem_of_nrSteps hL (by simpa [List.append_assoc] using htot))
          · push Not at hbig_z
            have hta_q₅ : ABHash.a ∈ M.translucent q₅ := by
              rcases hterm_z with rfl | hta
              · omega
              · exact hta
            set z₁ := z₀ + 1
            by_cases hth_q₅ : ABHash.hash ∈ M.translucent q₅
            · have hpre112 : NRSteps M
                  (.running [] M.start
                    (List.replicate n .a ++ List.replicate (n - 1) .hash ++ List.replicate z₁ .a ++
                      .hash :: (List.replicate (n - z₁) .a ++
                        .hash :: (List.replicate m .a ++ List.replicate m .b))))
                  (.running
                    (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - 1 - y₀) .hash) q₅
                    (.hash :: (List.replicate (n - z₁) .a ++
                      .hash :: (List.replicate m .a ++ List.replicate (m - B) .b)))) := by
                have s := hreach_q₅ (n - 1) z₁
                  (.hash :: (List.replicate (n - z₁) .a ++ .hash :: List.replicate m .a))
                  (by omega) (by omega) (abhash_no_b (by simp))
                have hz_zero : z₁ - 1 - z₀ = 0 := by omega
                simpa [hz_zero, List.append_assoc] using s
              exact lc_case112 hL hSpec (by omega) (by omega) hta_q₅ hth_q₅ hq₅_acc hpre112
            · obtain ⟨_, _, hrun_q₅⟩ := exists_nrStepN_of_nrStepsPlus hq₅_acc
              cases hrun_q₅ with
              | step hstep_q₅ hrest_q₅ =>
                rcases TranslucentNFA.nrStep_running_cases hstep_q₅ with
                  ⟨q₄, x, c, y, hv, hc_eq, hx, hc, hq₄⟩ |
                  ⟨_, _, _, hvt, _, _⟩ |
                  ⟨_, hvt, _⟩
                · obtain ⟨x', rfl, hsuf⟩ := replicate_prefix_of_first_visible hta_q₅ hx hc hv
                  have hx'_nil : x' = [] := by
                    cases x' with
                    | nil => rfl
                    | cons d ds =>
                      simp only [List.cons_append, List.cons.injEq] at hsuf
                      exact absurd (hsuf.1 ▸ hx d (by simp)) hth_q₅
                  subst hx'_nil
                  simp only [List.nil_append, List.cons.injEq] at hsuf
                  obtain ⟨rfl, rfl⟩ := hsuf
                  rw [hc_eq] at hrest_q₅
                  have hq₄_acc : NRStepsPlus M
                      (.running
                        (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash ++
                          List.replicate (n - 1 - z₀) .a) q₄
                        (List.replicate m .a ++ List.replicate (m - B) .b)) .accept :=
                    TranslucentNFA.nrSteps_accept_iff_plus.1
                      (by simpa [List.append_assoc] using hrest_q₅.to_nrSteps)
                  obtain ⟨l₁, hl₁_le, p₄, hcl₁, hp₄_acc, hterm_l₁⟩ :=
                    extract_pureLetterChain hq₄_acc
                  by_cases hbig_l₁ : K ≤ l₁
                  · obtain ⟨l₁', hl₁'_lt, hl₁'_diff, hcl₁'⟩ := hcl₁.pump hbig_l₁
                    set d := l₁ - l₁'
                    have s1 := hreach_q₅ n n (.hash :: List.replicate (m - d) .a)
                      (by omega) (by omega) (abhash_no_b (by simp))
                    have s2 : NRStep M
                        (.running
                          (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₅
                          (List.replicate (n - 1 - z₀) .a ++
                            .hash :: (List.replicate (m - d) .a ++ List.replicate (m - B) .b)))
                        (.running
                          (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash ++
                            List.replicate (n - 1 - z₀) .a) q₄
                          (List.replicate (m - d) .a ++ List.replicate (m - B) .b)) :=
                      NRStep.consume (M := M) _ q₅ q₄ (List.replicate (n - 1 - z₀) .a) .hash _
                        (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta_q₅) hth_q₅ hq₄
                    have s3 : NRSteps M
                        (.running
                          (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash ++
                            List.replicate (n - 1 - z₀) .a) q₄
                          (List.replicate (m - d) .a ++ List.replicate (m - B) .b))
                        (.running
                          (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash ++
                            List.replicate (n - 1 - z₀) .a) p₄
                          (List.replicate (m - l₁) .a ++ List.replicate (m - B) .b)) := by
                      have heq : m - d - l₁' = m - l₁ := by omega
                      rw [← heq]
                      exact hcl₁'.to_nrSteps (by omega) _ _
                    have htot := (by simpa [List.append_assoc] using s1 : NRSteps M _ _).trans
                      (Relation.ReflTransGen.head s2 (s3.trans hp₄_acc.to_reflTransGen))
                    exact hSpec.not_mem_am_short n m d hn1 hm1 (by omega) (by omega)
                      (mem_of_nrSteps hL (by simpa [List.append_assoc] using htot))
                  · push Not at hbig_l₁
                    have hta_p₄ : ABHash.a ∈ M.translucent p₄ := by
                      rcases hterm_l₁ with rfl | hta
                      · omega
                      · exact hta
                    have hpre111 : NRSteps M
                        (.running [] M.start
                          (List.replicate n .a ++ List.replicate n .hash ++ List.replicate z₁ .a ++
                            .hash :: (List.replicate (m + n - z₁) .a ++ List.replicate m .b)))
                        (.running
                          (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) p₄
                          (List.replicate (m + n - z₁ - l₁) .a ++ List.replicate (m - B) .b)) := by
                      have s1 := hreach_q₅ n z₁ (.hash :: List.replicate (m + n - z₁) .a)
                        (by omega) (by omega) (abhash_no_b (by simp))
                      have hz_zero : z₁ - 1 - z₀ = 0 := by omega
                      have s1' : NRSteps M
                          (.running [] M.start
                            (List.replicate n .a ++ List.replicate n .hash ++
                              List.replicate z₁ .a ++
                              .hash :: (List.replicate (m + n - z₁) .a ++ List.replicate m .b)))
                          (.running
                            (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₅
                            (.hash ::
                              (List.replicate (m + n - z₁) .a ++ List.replicate (m - B) .b))) := by
                        simpa [hz_zero, List.append_assoc] using s1
                      have s2 : NRStep M
                          (.running
                            (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₅
                            (.hash ::
                              (List.replicate (m + n - z₁) .a ++ List.replicate (m - B) .b)))
                          (.running
                            (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash) q₄
                            (List.replicate (m + n - z₁) .a ++ List.replicate (m - B) .b)) := by
                        simpa using NRStep.consume (M := M)
                          (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash)
                          q₅ q₄ [] .hash
                          (List.replicate (m + n - z₁) .a ++ List.replicate (m - B) .b)
                          (fun _ h => by cases h) hth_q₅ hq₄
                      have s3 := hcl₁.to_nrSteps (m := m + n - z₁) (by omega)
                        (List.replicate (n - X - x₁) .a ++ List.replicate (n - 1 - y₀) .hash)
                        (List.replicate (m - B) .b)
                      exact s1'.trans (Relation.ReflTransGen.head s2 s3)
                    exact lc_case111 hL hSpec (by omega) (by omega) hta_p₄ hp₄_acc hpre111
                · exact absurd (hvt .hash (by simp)) hth_q₅
                · exact absurd (hvt .hash (by simp)) hth_q₅
        · exact absurd (hvt .a (by simp [List.mem_replicate]; omega)) hta_r₁
        · exact absurd (hvt .a (by simp [List.mem_replicate]; omega)) hta_r₁

/-! ### Case-2 pigeonhole & sweep induction, and unified non-acceptance theorem -/

private theorem lc_case2_pigeonhole {Q : Type} [Fintype Q] {M : TranslucentNFA Q ABHash}
    {L : Language ABHash} (hL : M.nrLanguage = L) (hSpec : LcSpec L)
    {n Nmin nRem : ℕ} {s₀ : Q} {ts : List (SweepRecord Q)}
    (hKK : Fintype.card Q * Fintype.card Q + 3 * Fintype.card Q + 5 ≤ n)
    (hmin : ∀ N' < Nmin, ¬ NRStepN M N'
      (.running [] M.start
        (List.replicate n .a ++
          (List.replicate n .hash ++ List.replicate n .a ++ .hash :: List.replicate n .a) ++
          List.replicate n .b)) .accept)
    (hlen : ts.length = Fintype.card Q)
    (htrace : Case2Trace M M.start s₀ ts)
    (hbd : ∀ r ∈ ts, r.dx < Fintype.card Q ∧ r.db ≤ Fintype.card Q)
    (hsteps : traceSteps ts + nRem = Nmin)
    (hrem : NRStepN M nRem
      (.running [] s₀
        (List.replicate (n - traceDx ts) .a ++
          (List.replicate n .hash ++ List.replicate n .a ++ .hash :: List.replicate n .a) ++
          List.replicate (n - traceDb ts) .b)) .accept) :
    False := by
  set K := Fintype.card Q
  have hn1 : 1 ≤ n := by omega
  let midBase : List ABHash :=
    List.replicate n .hash ++ List.replicate n .a ++ .hash :: List.replicate n .a
  have hmidBase : ∀ c ∈ midBase, c = .a ∨ c = .hash := abhash_no_b (by simp [midBase])
  have hdx_le : traceDx ts ≤ K * K := by simpa [hlen] using traceDx_le_mul ts hbd
  have hdb_le : traceDb ts ≤ K * K := by simpa [hlen] using traceDb_le_mul ts hbd
  let st : Fin (K + 1) → Q := fun i =>
    match (ts.take i.val).getLast? with | none => M.start | some rec => rec.target
  obtain ⟨i, j, hij, hst⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt st (by simp [K] : Fintype.card Q < Fintype.card _)
  have hsplice : ∀ (a b : Fin (K + 1)), a.val < b.val → st a = st b → False := by
    intro a b hab hstab
    have hsp_a := htrace.stateAt_split a.val (by omega)
    have hsp_b := htrace.stateAt_split b.val (by omega)
    have hsp_b2 : Case2Trace M (st a) s₀ (ts.drop b.val) := by rw [hstab]; exact hsp_b.2
    have hts' : Case2Trace M M.start s₀ (ts.take a.val ++ ts.drop b.val) := hsp_a.1.append hsp_b2
    set midSlice := (ts.drop a.val).take (b.val - a.val)
    have hmid_steps : 0 < traceSteps midSlice := by
      have hge := ((hsp_a.2).stateAt_split (b.val - a.val) (by simp; omega)).1.steps_ge_len
      change midSlice.length ≤ traceSteps midSlice at hge
      have hml : midSlice.length = b.val - a.val := by simp [midSlice]; omega
      omega
    have hdx_eq := traceDx_split ts (Nat.le_of_lt hab)
    have hdb_eq := traceDb_split ts (Nat.le_of_lt hab)
    have hst_eq := traceSteps_split ts (Nat.le_of_lt hab)
    change traceSteps (ts.take a.val ++ ts.drop b.val) + traceSteps midSlice = traceSteps ts
      at hst_eq
    set d := traceDx midSlice
    set e := traceDb midSlice
    have hs_run := hts'.to_nrStepN (n - d) (n - e) (by omega) (by omega) hmidBase
    have hsub1 : n - d - traceDx (ts.take a.val ++ ts.drop b.val) = n - traceDx ts := by omega
    have hsub2 : n - e - traceDb (ts.take a.val ++ ts.drop b.val) = n - traceDb ts := by omega
    rw [hsub1, hsub2] at hs_run
    have htot := nrStepN_trans hs_run hrem
    by_cases hde : 0 < d ∨ 0 < e
    · exact hSpec.not_mem_prefix_suffix n n d e hn1 hn1 (by omega) (by omega) hde
        (mem_of_nrSteps hL (by simpa [midBase, List.append_assoc] using htot.to_nrSteps))
    · push Not at hde
      have hd0 : d = 0 := Nat.le_zero.1 hde.1
      have he0 : e = 0 := Nat.le_zero.1 hde.2
      rw [hd0, he0, Nat.sub_zero] at htot
      exact hmin (traceSteps (ts.take a.val ++ ts.drop b.val) + nRem) (by omega) htot
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
  · exact hsplice i j hlt hst
  · exact hsplice j i hlt hst.symm

private theorem lc_case2_sweep {Q : Type} [Fintype Q] {M : TranslucentNFA Q ABHash}
    {L : Language ABHash} (hL : M.nrLanguage = L) (hSpec : LcSpec L)
    {n Nmin nRem : ℕ} {s₀ : Q} {ts : List (SweepRecord Q)}
    (hdx_bound : traceDx ts + 3 * Fintype.card Q + 5 ≤ n)
    (hdb_bound : traceDb ts + 3 * Fintype.card Q + 5 ≤ n)
    (htrace : Case2Trace M M.start s₀ ts)
    (hbd : ∀ r ∈ ts, r.dx < Fintype.card Q ∧ r.db ≤ Fintype.card Q)
    (hsteps : traceSteps ts + nRem = Nmin)
    (hrem : NRStepN M nRem
      (.running [] s₀
        (List.replicate (n - traceDx ts) .a ++
          (List.replicate n .hash ++ List.replicate n .a ++ .hash :: List.replicate n .a) ++
          List.replicate (n - traceDb ts) .b)) .accept) :
    ∃ (r : Q) (rec : SweepRecord Q) (nRem' : ℕ),
      Case2Trace M M.start r (ts ++ [rec]) ∧
      (∀ z ∈ ts ++ [rec], z.dx < Fintype.card Q ∧ z.db ≤ Fintype.card Q) ∧
      traceSteps (ts ++ [rec]) + nRem' = Nmin ∧
      NRStepN M nRem'
        (.running [] r
          (List.replicate (n - traceDx (ts ++ [rec])) .a ++
            (List.replicate n .hash ++ List.replicate n .a ++ .hash :: List.replicate n .a) ++
            List.replicate (n - traceDb (ts ++ [rec])) .b)) .accept := by
  set K := Fintype.card Q
  have hn1 : 1 ≤ n := by omega
  let midBase : List ABHash :=
    List.replicate n .hash ++ List.replicate n .a ++ .hash :: List.replicate n .a
  have hmidBase : ∀ c ∈ midBase, c = .a ∨ c = .hash := abhash_no_b (by simp [midBase])
  have hrem' : NRStepN M nRem
      (.running [] s₀
        (List.replicate (n - traceDx ts) .a ++ (midBase ++ List.replicate (n - traceDb ts) .b)))
      .accept := by simpa [midBase, List.append_assoc] using hrem
  obtain ⟨x₁, hx₁_le, q₁, hx₁_nRem, hcx₁, hq₁_run, hterm₁⟩ := extract_pureLetterChain_stepN hrem'
  by_cases hbig_x₁ : K ≤ x₁
  · exfalso
    obtain ⟨x₁', hx₁'_lt, _, hcx₁'⟩ := hcx₁.pump hbig_x₁
    set d := x₁ - x₁'
    have s1 := (htrace.to_nrStepN (n - d) n (by omega) (by omega) hmidBase).to_nrSteps
    have heq : n - d - traceDx ts - x₁' = n - traceDx ts - x₁ := by omega
    have s2 := heq ▸ hcx₁'.to_nrSteps (m := n - d - traceDx ts) (by omega) []
      (midBase ++ List.replicate (n - traceDb ts) ABHash.b)
    have htot := (by simpa [List.append_assoc] using s1 : NRSteps M _ _).trans
      (s2.trans hq₁_run.to_nrSteps)
    exact hSpec.not_mem_prefix_suffix n n d 0 hn1 hn1 (by omega) (Nat.zero_le _) (Or.inl (by omega))
      (mem_of_nrSteps hL (by simpa [midBase, List.append_assoc] using htot))
  · push Not at hbig_x₁
    have hta₁ : ABHash.a ∈ M.translucent q₁ := by
      rcases hterm₁ with rfl | hta
      · omega
      · exact hta
    generalize hn₁_eq : nRem - x₁ = n₁ at hq₁_run
    cases hq₁_run with
    | @step n₁' _ _ _ hstep₁ hrest₁ =>
      rcases TranslucentNFA.nrStep_running_cases hstep₁ with
        ⟨q₂, x, c, y, hv, hc_eq, hx, hc, hq₂⟩ |
        ⟨r, targets, hc_eq, hvt, hend, hr⟩ |
        ⟨_, hvt, hend⟩
      · obtain ⟨x', rfl, hsuf⟩ := replicate_prefix_of_first_visible hta₁ hx hc hv
        by_cases hth₁ : ABHash.hash ∈ M.translucent q₁
        · have hc_b : c = .b := by
            cases c with | a => exact absurd hta₁ hc | hash => exact absurd hth₁ hc | b => rfl
          subst hc_b
          have hmid_tr : ∀ z ∈ midBase, z ∈ M.translucent q₁ := fun z hz => by
            rcases hmidBase z hz with rfl | rfl <;> assumption
          have hnb_split : n - traceDb ts = (n - traceDb ts - 1) + 1 := by omega
          have hnb_rep : List.replicate (n - traceDb ts) ABHash.b =
              .b :: List.replicate (n - traceDb ts - 1) .b := by
            conv_lhs => rw [hnb_split, List.replicate_succ]
          have hsuf' : midBase ++ .b :: List.replicate (n - traceDb ts - 1) .b = x' ++ .b :: y := by
            rw [← hsuf, hnb_rep]
          obtain ⟨hx'_eq, _, hy_eq⟩ := TranslucentNFA.list_split_first_visible hmid_tr hc
            (fun z hz => hx z (by simp [hz])) hc hsuf'
          subst hx'_eq; subst hy_eq
          rw [hc_eq] at hrest₁
          have hq₂_run : NRStepN M n₁'
              (.running (List.replicate (n - traceDx ts - x₁) .a ++ midBase) q₂
                (List.replicate (n - traceDb ts - 1) .b ++ [])) .accept := by
            simpa [List.append_assoc] using hrest₁
          obtain ⟨db₀, hdb₀_le, q₃, hdb₀_n, hcb, hq₃_run, hterm_b⟩ :=
            extract_pureLetterChain_stepN hq₂_run
          simp only [List.append_nil] at hq₃_run
          by_cases hbig_b : K ≤ db₀
          · exfalso
            obtain ⟨db₀', hdb₀'_lt, _, hcb'⟩ := hcb.pump hbig_b
            set e := db₀ - db₀'
            have s1 := (htrace.to_nrStepN n (n - e) (by omega) (by omega) hmidBase).to_nrSteps
            have s2 := hcx₁.to_nrSteps (m := n - traceDx ts) (by omega) []
              (midBase ++ List.replicate (n - e - traceDb ts) .b)
            have hne_split : n - e - traceDb ts = (n - e - traceDb ts - 1) + 1 := by omega
            have hne_rep : List.replicate (n - e - traceDb ts) ABHash.b =
                .b :: List.replicate (n - e - traceDb ts - 1) .b := by
              conv_lhs => rw [hne_split, List.replicate_succ]
            have s3 : NRStep M
                (.running [] q₁
                  (List.replicate (n - traceDx ts - x₁) .a ++
                    (midBase ++ List.replicate (n - e - traceDb ts) .b)))
                (.running (List.replicate (n - traceDx ts - x₁) .a ++ midBase) q₂
                  (List.replicate (n - e - traceDb ts - 1) .b)) := by
              have hst := NRStep.consume (M := M) [] q₁ q₂
                (List.replicate (n - traceDx ts - x₁) .a ++ midBase) .b
                (List.replicate (n - e - traceDb ts - 1) .b)
                (fun z hz => by
                  rcases List.mem_append.1 hz with hz | hz
                  · exact (List.mem_replicate.1 hz).2 ▸ hta₁
                  · exact hmid_tr z hz) hc hq₂
              rw [List.append_assoc, List.nil_append] at hst
              rw [hne_rep]
              exact hst
            have heq : n - e - traceDb ts - 1 - db₀' = n - traceDb ts - 1 - db₀ := by omega
            have s4 : NRSteps M
                (.running (List.replicate (n - traceDx ts - x₁) .a ++ midBase) q₂
                  (List.replicate (n - e - traceDb ts - 1) .b))
                (.running (List.replicate (n - traceDx ts - x₁) .a ++ midBase) q₃
                  (List.replicate (n - traceDb ts - 1 - db₀) .b)) := by
              rw [← heq]
              simpa using hcb'.to_nrSteps (m := n - e - traceDb ts - 1) (by omega)
                (List.replicate (n - traceDx ts - x₁) .a ++ midBase) []
            have htot := (by simpa [List.append_assoc] using s1 : NRSteps M _ _).trans
              (s2.trans (Relation.ReflTransGen.head s3 (s4.trans hq₃_run.to_nrSteps)))
            exact hSpec.not_mem_prefix_suffix n n 0 e hn1 hn1 (Nat.zero_lt_of_lt hn1) (by omega)
              (Or.inr (by omega))
              (mem_of_nrSteps hL (by simpa [midBase, List.append_assoc] using htot))
          · push Not at hbig_b
            have htb₃ : ABHash.b ∈ M.translucent q₃ := by
              rcases hterm_b with rfl | htb
              · omega
              · exact htb
            generalize hn₂_eq : n₁' - db₀ = n₂ at hq₃_run
            cases hq₃_run with
            | @step n₂' _ _ _ hstep₃ hrest₃ =>
              rcases TranslucentNFA.nrStep_running_cases hstep₃ with
                ⟨_, _, cb, _, hvb, _, _, hcb_not, _⟩ |
                ⟨r, targets, hc3_eq, _, hend₃, hr⟩ |
                ⟨_, _, hend₃⟩
              · exfalso
                have hcb_eq : cb = .b :=
                  (List.mem_replicate.1 (by rw [hvb]; simp :
                    cb ∈ List.replicate (n - traceDb ts - 1 - db₀) ABHash.b)).2
                subst hcb_eq; exact absurd htb₃ hcb_not
              · let sw : SweepRecord Q := ⟨r, x₁ + 1 + db₀ + 1, x₁, db₀ + 1⟩
                have htrace' : Case2Trace M M.start r (ts ++ [sw]) :=
                  htrace.append ⟨Case2Step.jumpB hcx₁ hta₁ hth₁ hc hq₂ hcb htb₃ hend₃ hr, rfl⟩
                rw [hc3_eq] at hrest₃
                have hdx' : traceDx (ts ++ [sw]) = traceDx ts + x₁ := by simp [traceDx, sw]
                have hdb' : traceDb (ts ++ [sw]) = traceDb ts + (db₀ + 1) := by simp [traceDb, sw]
                have hst' : traceSteps (ts ++ [sw]) = traceSteps ts + (x₁ + 1 + db₀ + 1) := by
                  simp [traceSteps, sw]
                refine ⟨r, sw, n₂', htrace', fun z hz => ?_, by omega, ?_⟩
                · rcases List.mem_append.1 hz with hz | hz
                  · exact hbd z hz
                  · simp only [List.mem_singleton] at hz; subst hz
                    exact ⟨hbig_x₁, by dsimp [sw]; omega⟩
                · have h1 : n - traceDx ts - x₁ = n - traceDx (ts ++ [sw]) := by omega
                  have h2 : n - traceDb ts - 1 - db₀ = n - traceDb (ts ++ [sw]) := by omega
                  simpa [midBase, h1, h2, List.append_assoc] using hrest₃
              · exfalso
                have s1 := (htrace.to_nrStepN (n + 1) n (by omega) (by omega) hmidBase).to_nrSteps
                have s2 := hcx₁.to_nrSteps (m := n + 1 - traceDx ts) (by omega) []
                  (midBase ++ List.replicate (n - traceDb ts) .b)
                have s3 : NRStep M
                    (.running [] q₁
                      (List.replicate (n + 1 - traceDx ts - x₁) .a ++
                        (midBase ++ List.replicate (n - traceDb ts) .b)))
                    (.running (List.replicate (n + 1 - traceDx ts - x₁) .a ++ midBase) q₂
                      (List.replicate (n - traceDb ts - 1) .b)) := by
                  have hst := NRStep.consume (M := M) [] q₁ q₂
                    (List.replicate (n + 1 - traceDx ts - x₁) .a ++ midBase) .b
                    (List.replicate (n - traceDb ts - 1) .b)
                    (fun z hz => by
                      rcases List.mem_append.1 hz with hz | hz
                      · exact (List.mem_replicate.1 hz).2 ▸ hta₁
                      · exact hmid_tr z hz) hc hq₂
                  rw [List.append_assoc, List.nil_append] at hst
                  rw [hnb_rep]
                  exact hst
                have s4 : NRSteps M
                    (.running (List.replicate (n + 1 - traceDx ts - x₁) .a ++ midBase) q₂
                      (List.replicate (n - traceDb ts - 1) .b))
                    (.running (List.replicate (n + 1 - traceDx ts - x₁) .a ++ midBase) q₃
                      (List.replicate (n - traceDb ts - 1 - db₀) .b)) := by
                  simpa using hcb.to_nrSteps hdb₀_le
                    (List.replicate (n + 1 - traceDx ts - x₁) .a ++ midBase) []
                have s5 := NRStep.acceptEnd (M := M)
                  (List.replicate (n + 1 - traceDx ts - x₁) .a ++ midBase) q₃
                  (List.replicate (n - traceDb ts - 1 - db₀) .b)
                  (fun z hz => (List.mem_replicate.1 hz).2 ▸ htb₃) hend₃
                have htot := (by simpa [List.append_assoc] using s1 : NRSteps M _ _).trans
                  (s2.trans (Relation.ReflTransGen.head s3
                    (s4.trans (Relation.ReflTransGen.single s5))))
                exact hSpec.not_mem_prefix_succ n n hn1 hn1
                  (mem_of_nrSteps hL (by simpa [midBase, List.append_assoc] using htot))
        · exfalso
          have hrep : List.replicate n ABHash.hash = .hash :: List.replicate (n - 1) .hash := by
            have hn_split : n = (n - 1) + 1 := by omega
            conv_lhs => rw [hn_split, List.replicate_succ]
          have hx'_nil : x' = [] := by
            cases x' with
            | nil => rfl
            | cons d ds =>
              simp only [midBase, List.append_assoc, hrep, List.cons_append, List.cons.injEq]
                at hsuf
              exact absurd (hsuf.1 ▸ hx d (by simp)) hth₁
          subst hx'_nil
          have hc_y : c = .hash ∧
              y = List.replicate (n - 1) .hash ++ List.replicate n .a ++
                .hash :: (List.replicate n .a ++ List.replicate (n - traceDb ts) .b) := by
            simp only [midBase, List.append_assoc, List.nil_append, hrep, List.cons_append,
              List.cons.injEq] at hsuf
            exact ⟨hsuf.1.symm, by simpa [List.append_assoc] using hsuf.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hc_y
          rw [hc_eq] at hrest₁
          have hq₂_acc : NRStepsPlus M
              (.running (List.replicate (n - traceDx ts - x₁) .a) q₂
                (List.replicate (n - 1) .hash ++ List.replicate n .a ++
                  .hash :: (List.replicate n .a ++ List.replicate (n - traceDb ts) .b)))
              .accept :=
            TranslucentNFA.nrSteps_accept_iff_plus.1 (by simpa using hrest₁.to_nrSteps)
          exact lc_case1_contradiction hL hSpec (X := traceDx ts) (B := traceDb ts)
            (by omega) (by omega) htrace rfl rfl hcx₁ hbig_x₁ hta₁ hth₁ hq₂ hq₂_acc
      · have hth₁ : ABHash.hash ∈ M.translucent q₁ := hvt .hash (by simp [midBase])
        have htb₁ : ABHash.b ∈ M.translucent q₁ :=
          hvt .b (by simp [List.mem_replicate]; omega)
        let sw : SweepRecord Q := ⟨r, x₁ + 1, x₁, 0⟩
        have htrace' : Case2Trace M M.start r (ts ++ [sw]) :=
          htrace.append ⟨Case2Step.skipAll hcx₁ hta₁ hth₁ htb₁ hend hr, rfl⟩
        rw [hc_eq] at hrest₁
        have hdx' : traceDx (ts ++ [sw]) = traceDx ts + x₁ := by simp [traceDx, sw]
        have hdb' : traceDb (ts ++ [sw]) = traceDb ts := by simp [traceDb, sw]
        have hst' : traceSteps (ts ++ [sw]) = traceSteps ts + (x₁ + 1) := by simp [traceSteps, sw]
        refine ⟨r, sw, n₁', htrace', fun z hz => ?_, by omega, ?_⟩
        · rcases List.mem_append.1 hz with hz | hz
          · exact hbd z hz
          · simp only [List.mem_singleton] at hz; subst hz; exact ⟨hbig_x₁, Nat.zero_le _⟩
        · have h1 : n - traceDx ts - x₁ = n - traceDx (ts ++ [sw]) := by omega
          simpa [midBase, h1, hdb', List.append_assoc] using hrest₁
      · exfalso
        have hth₁ : ABHash.hash ∈ M.translucent q₁ := hvt .hash (by simp [midBase])
        have htb₁ : ABHash.b ∈ M.translucent q₁ :=
          hvt .b (by simp [List.mem_replicate]; omega)
        have s1 := (htrace.to_nrStepN (n + 1) n (by omega) (by omega) hmidBase).to_nrSteps
        have s2 := hcx₁.to_nrSteps (m := n + 1 - traceDx ts) (by omega) []
          (midBase ++ List.replicate (n - traceDb ts) .b)
        have s3 := NRStep.acceptEnd (M := M) [] q₁
          (List.replicate (n + 1 - traceDx ts - x₁) .a ++
            (midBase ++ List.replicate (n - traceDb ts) .b))
          (fun z _ => by cases z <;> assumption) hend
        have htot := (by simpa [List.append_assoc] using s1 : NRSteps M _ _).trans
          (s2.trans (Relation.ReflTransGen.single s3))
        exact hSpec.not_mem_prefix_succ n n hn1 hn1
          (mem_of_nrSteps hL (by simpa [midBase, List.append_assoc] using htot))

/-- No language satisfying `LcSpec` (in particular neither `L_c` nor `(L'_c)*`) is accepted by
any `nrNFAwtl`. -/
theorem not_isNRNFAwtlLanguage_of_lcSpec {L : Language ABHash} (hSpec : LcSpec L) :
    ¬ IsNRNFAwtlLanguage L := by
  classical
  rw [isNRNFAwtlLanguage_iff]
  rintro ⟨Q, _, M, hL⟩
  set K := Fintype.card Q
  set n := K * (K + 1) + 3 * K + 5
  have hn_eq : n = K * (K + 1) + 3 * K + 5 := rfl
  have hKK : K * K + 3 * K + 5 ≤ n := by nlinarith
  have hn1 : 1 ≤ n := by omega
  let wBase : List ABHash := List.replicate n .a ++
    (List.replicate n .hash ++ List.replicate n .a ++ .hash :: List.replicate n .a) ++
    List.replicate n .b
  have hwBase_mem : wBase ∈ M.nrLanguage := by
    rw [hL]; simpa [wBase, List.append_assoc] using hSpec.mem_base n n hn1 hn1
  have hex_N : ∃ N, NRStepN M N (.running [] M.start wBase) .accept := by
    rw [TranslucentNFA.mem_nrLanguage_iff] at hwBase_mem
    obtain ⟨N, _, hN⟩ := exists_nrStepN_of_nrStepsPlus hwBase_mem
    exact ⟨N, hN⟩
  set Nmin := Nat.find hex_N
  have hNmin : NRStepN M Nmin (.running [] M.start wBase) .accept := Nat.find_spec hex_N
  have hmin : ∀ N' < Nmin, ¬ NRStepN M N' (.running [] M.start wBase) .accept :=
    fun N' hlt => Nat.find_min hex_N hlt
  suffices ∀ rem t, t + rem = K →
      ∀ (s₀ : Q) (ts : List (SweepRecord Q)) (nRem : ℕ),
        ts.length = t → Case2Trace M M.start s₀ ts →
        (∀ r ∈ ts, r.dx < K ∧ r.db ≤ K) → traceSteps ts + nRem = Nmin →
        NRStepN M nRem
          (.running [] s₀
            (List.replicate (n - traceDx ts) .a ++
              (List.replicate n .hash ++ List.replicate n .a ++ .hash :: List.replicate n .a) ++
              List.replicate (n - traceDb ts) .b)) .accept →
        False by
    exact this K 0 (Nat.zero_add K) M.start [] Nmin rfl rfl (fun _ h => by cases h)
      (by simp [traceSteps]) (by simpa [traceDx, traceDb, wBase] using hNmin)
  intro rem
  induction rem with
  | zero =>
    intro t ht s₀ ts nRem hlen htrace hbd hsteps hrem
    exact lc_case2_pigeonhole hL hSpec hKK hmin (by omega) htrace hbd hsteps hrem
  | succ rem ih =>
    intro t ht s₀ ts nRem hlen htrace hbd hsteps hrem
    have hdx_le : traceDx ts ≤ t * K := by simpa [hlen] using traceDx_le_mul ts hbd
    have hdb_le : traceDb ts ≤ t * K := by simpa [hlen] using traceDb_le_mul ts hbd
    have htK : t * K ≤ K * K := Nat.mul_le_mul_right K (by omega)
    obtain ⟨r, sw, nRem', htrace', hbd', hsteps', hrem'⟩ :=
      lc_case2_sweep hL hSpec (by omega) (by omega) htrace hbd hsteps hrem
    exact ih (t + 1) (by omega) r (ts ++ [sw]) nRem' (by simp [hlen]) htrace' hbd' hsteps' hrem'

end

end Papers.arxiv_2606_26683
