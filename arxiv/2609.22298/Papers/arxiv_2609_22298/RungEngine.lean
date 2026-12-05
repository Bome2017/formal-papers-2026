module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Frontier Certificates for Erdős Problem 414", arXiv:2609.22298 (v1),
   https://arxiv.org/abs/2609.22298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22298.Certificate
public import Papers.arxiv_2609_22298.Primorial10009

/-!
# Packed Frontier Certificate Replay Engine (`arXiv:2609.22298v1`, Sections 3–4)

This module provides a low-recursion-depth packed factorization and two-phase frontier replay
engine that constructs witness lists `win above : List (ℕ × ℕ)` satisfying the hypotheses of
`tau_eq_of_pairs` (`tau_of_pairs`) and Theorem 3.1 (`coal_below_of_cert`) from
`Papers.«arxiv-2609.22298».Certificate`, certifying Theorem 4.1 (`coal_below_1e5`,
`coal_below_1e6`, `coal_below_1e7`, `coal_below_1e8`) through the Lean 4 kernel under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_22298

/-! ### 1. Coprimality Propagation Across Modular Products -/

/-- If `(a * b) % P` is coprime to `P`, then both `a` and `b` are coprime to `P`. -/
theorem coprime_of_mul_mod_coprime {a b P : ℕ} (h : Nat.Coprime ((a * b) % P) P) :
    Nat.Coprime a P ∧ Nat.Coprime b P := by
  have hab : Nat.Coprime (a * b) P := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    exact h
  exact Nat.coprime_mul_iff_left.mp hab

/-! ### 2. Packed Node Factorization Decoder and Soundness via `tau_eq_of_pairs` -/

/-- Decodes a 3-bit index `0..7` into one of the first eight primes `2, 3, 5, 7, 11, 13, 17, 19`. -/
@[expose]
def decodeTinyPrime : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | _ => 19

/-- Advances packed bit-stream word `w` past one hint slot if `w % 2 == 1`, or leaves `w`
unchanged if `w % 2 == 0`. -/
@[expose]
def nextHintWord (w : ℕ) : ℕ :=
  if w % 2 == 0 then
    w
  else
    let w1 := w / 2
    if w1 % 2 == 0 then
      w / 256
    else
      w / 2097152

/-- Advances `w` past 2 hint slots (short-circuiting immediately if `w % 2 == 0`). -/
@[expose]
def nextHintWord2 (w : ℕ) : ℕ :=
  if w % 2 == 0 then w else nextHintWord (nextHintWord w)

/-- Advances `w` past 4 hint slots (short-circuiting immediately if `w % 2 == 0`). -/
@[expose]
def nextHintWord4 (w : ℕ) : ℕ :=
  if w % 2 == 0 then w else nextHintWord2 (nextHintWord2 w)

/-- Advances `w` past one entire node (up to 8 hint slots plus the 1-bit stop marker). -/
@[expose]
def nextNodeWord (w : ℕ) : ℕ :=
  (if w % 2 == 0 then w else nextHintWord4 (nextHintWord4 w)) / 2

/-- Advances `w` past 2 encoded nodes. -/
@[expose]
def nextNodeWord2 (w : ℕ) : ℕ :=
  nextNodeWord (nextNodeWord w)

/-- Advances `w` past 4 encoded nodes. -/
@[expose]
def nextNodeWord4 (w : ℕ) : ℕ :=
  nextNodeWord2 (nextNodeWord2 w)

/-- Node decoder state during factorization of `n`:
`(m, d, lastP, midP, largeP, ok)` where `m` is the unfactored cofactor, `d` is the accumulated
divisor count $\prod (e_i + 1)$, `lastP` is the last prime factor, `midP` accumulates prime
factors in $(863, 10009]$, `largeP` accumulates prime factors in $(10009, 10037^2)$, and `ok`
records validity. -/
structure NodeState where
  /-- Remaining unfactored quotient of `n`. -/
  m : ℕ
  /-- Accumulated divisor count $\prod (e_i + 1)$. -/
  d : ℕ
  /-- Largest prime factor processed so far (starts at `1`). -/
  lastP : ℕ
  /-- Product of prime factors in $(863, 10009]$. -/
  midP : ℕ
  /-- Product of prime factors in $(10009, 10037^2)$. -/
  largeP : ℕ
  /-- Cumulative boolean validity flag. -/
  ok : Bool

/-- Applies a single candidate prime-power factor `(p, e)` to `st : NodeState`. -/
@[expose]
def applyPair (p e : ℕ) (st : NodeState) : NodeState :=
  let pe := p ^ e
  let okOrder := decide (st.lastP < p) && decide (0 < e) && decide (st.m % pe = 0)
  if p < 877 then
    let okP := ExplicitPrimeAbundancy.isPrimeSmall p
    ⟨st.m / pe, st.d * (e + 1), p, st.midP, st.largeP, st.ok && okOrder && okP⟩
  else if p ≤ 10009 then
    ⟨st.m / pe, st.d * (e + 1), p, st.midP * p, st.largeP, st.ok && okOrder⟩
  else
    let okP := decide (p < 10037 * 10037)
    ⟨st.m / pe, st.d * (e + 1), p, st.midP, st.largeP * p, st.ok && okOrder && okP⟩

/-- Ghost specification predicate for `st : NodeState` on target integer `n`:
when `st.ok = true` and `st.midP`, `st.largeP` are coprime to their respective primorials, there
exists a list `ps : List (ℕ × ℕ)` of strictly decreasing prime-exponent pairs bounded by
`st.lastP` such that `st.m * ∏ p^e = n` and `st.d = ∏ (e + 1)`. -/
def NodeInv (n : ℕ) (st : NodeState) : Prop :=
  st.ok = true →
    Nat.Coprime st.midP ExplicitPrimeAbundancy.primorial863 →
    Nat.Coprime st.largeP primorial10009 →
    ∃ ps : List (ℕ × ℕ),
      ps.Pairwise (fun a b => b.1 < a.1) ∧
      (∀ qf ∈ ps, Nat.Prime qf.1 ∧ qf.1 ≤ st.lastP) ∧
      st.m * (ps.map (fun qf : ℕ × ℕ => qf.1 ^ qf.2)).prod = n ∧
      st.d = (ps.map (fun qf : ℕ × ℕ => qf.2 + 1)).prod

/-- The initial state `⟨n, 1, 1, 1, 1, true⟩` satisfies `NodeInv n` via the empty list `[]`. -/
private theorem nodeInv_init (n : ℕ) : NodeInv n ⟨n, 1, 1, 1, 1, true⟩ := by
  intro _ _ _
  exact ⟨[], List.Pairwise.nil, by simp, by simp, rfl⟩

/-- `applyPair p e` preserves `NodeInv n`. -/
private theorem applyPair_spec {n : ℕ} (p e : ℕ) {st : NodeState} (hinv : NodeInv n st) :
    NodeInv n (applyPair p e st) := by
  intro hok hmid hlarge
  have hstep :
      st.ok = true ∧ st.lastP < p ∧ 0 < e ∧ st.m % (p ^ e) = 0 ∧ p.Prime ∧
        Nat.Coprime st.midP ExplicitPrimeAbundancy.primorial863 ∧
        Nat.Coprime st.largeP primorial10009 ∧
        (applyPair p e st).m = st.m / (p ^ e) ∧
        (applyPair p e st).d = st.d * (e + 1) ∧
        (applyPair p e st).lastP = p := by
    by_cases hp1 : p < 877
    · simp only [applyPair, hp1, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hok hmid hlarge
      obtain ⟨⟨hok0, ⟨hlt, he0⟩, hmod⟩, hsm⟩ := hok
      have hp : p.Prime := (ExplicitPrimeAbundancy.isPrimeSmall_iff hp1).mp hsm
      exact ⟨hok0, hlt, he0, hmod, hp, hmid, hlarge,
        by simp [applyPair, hp1], by simp [applyPair, hp1], by simp [applyPair, hp1]⟩
    · by_cases hp2 : p ≤ 10009
      · simp only [applyPair, hp1, hp2, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hok hmid hlarge
        obtain ⟨hok0, ⟨hlt, he0⟩, hmod⟩ := hok
        obtain ⟨hmid0, hcop_p⟩ := Nat.coprime_mul_iff_left.mp hmid
        have hp : p.Prime :=
          ExplicitPrimeAbundancy.prime_of_coprime_primorial863 (by omega) (by omega) hcop_p
        exact ⟨hok0, hlt, he0, hmod, hp, hmid0, hlarge,
          by simp [applyPair, hp1, hp2], by simp [applyPair, hp1, hp2],
          by simp [applyPair, hp1, hp2]⟩
      · simp only [applyPair, hp1, hp2, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hok hmid hlarge
        obtain ⟨⟨hok0, ⟨hlt, he0⟩, hmod⟩, hhi⟩ := hok
        obtain ⟨hlarge0, hcop_p⟩ := Nat.coprime_mul_iff_left.mp hlarge
        have hp : p.Prime := prime_of_coprime_primorial10009 (by omega) hhi hcop_p
        exact ⟨hok0, hlt, he0, hmod, hp, hmid, hlarge0,
          by simp [applyPair, hp1, hp2], by simp [applyPair, hp1, hp2],
          by simp [applyPair, hp1, hp2]⟩
  obtain ⟨hok0, hlt, _, hmod, hp, hmid0, hlarge0, hm_eq, hd_eq, hlast_eq⟩ := hstep
  obtain ⟨ps, hsort, hprime, hprod, hd⟩ := hinv hok0 hmid0 hlarge0
  refine ⟨(p, e) :: ps, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun qf hqf => lt_of_le_of_lt (hprime qf hqf).2 hlt, hsort⟩
  · intro qf hqf
    rw [hlast_eq]
    rcases List.mem_cons.mp hqf with rfl | hqf'
    · exact ⟨hp, le_rfl⟩
    · exact ⟨(hprime qf hqf').1, le_of_lt (lt_of_le_of_lt (hprime qf hqf').2 hlt)⟩
  · rw [hm_eq, List.map_cons, List.prod_cons, ← mul_assoc,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod), hprod]
  · rw [hd_eq, hd, List.map_cons, List.prod_cons, mul_comm]

/-- Every value returned by `decodeTinyPrime` is prime. -/
theorem decodeTinyPrime_prime (idx : ℕ) : (decodeTinyPrime idx).Prime := by
  match idx with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | _ + 7 =>
    change Nat.Prime 19
    decide

/-- Applies a tiny prime-power factor `(decodeTinyPrime idx, e1 + 1)` directly to `st : NodeState`
without redundant primality or range checks. -/
@[expose]
def applyTinyPair (idx e1 : ℕ) (st : NodeState) : NodeState :=
  let p := decodeTinyPrime idx
  let e := e1 + 1
  let pe := p ^ e
  let okOrder := decide (st.lastP < p) && decide (st.m % pe = 0)
  ⟨st.m / pe, st.d * (e + 1), p, st.midP, st.largeP, st.ok && okOrder⟩

/-- `applyTinyPair idx e1` preserves `NodeInv n`. -/
private theorem applyTinyPair_spec {n : ℕ} (idx e1 : ℕ) {st : NodeState} (hinv : NodeInv n st) :
    NodeInv n (applyTinyPair idx e1 st) := by
  intro hok hmid hlarge
  dsimp only [applyTinyPair] at hok hmid hlarge
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hok0, hlt, hmod⟩ := hok
  obtain ⟨ps, hsort, hprime, hprod, hd⟩ := hinv hok0 hmid hlarge
  have hp : (decodeTinyPrime idx).Prime := decodeTinyPrime_prime idx
  refine ⟨(decodeTinyPrime idx, e1 + 1) :: ps, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_cons]
    exact ⟨fun qf hqf => lt_of_le_of_lt (hprime qf hqf).2 hlt, hsort⟩
  · intro qf hqf
    rcases List.mem_cons.mp hqf with rfl | hqf'
    · exact ⟨hp, le_rfl⟩
    · exact ⟨(hprime qf hqf').1, le_of_lt (lt_of_le_of_lt (hprime qf hqf').2 hlt)⟩
  · dsimp only [applyTinyPair]
    rw [List.map_cons, List.prod_cons, ← mul_assoc,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod), hprod]
  · dsimp only [applyTinyPair]
    rw [hd, List.map_cons, List.prod_cons, mul_comm]

/-- Decodes and applies one hint pair from `w` if `w % 2 == 1`, or leaves `st` unchanged if
`w % 2 == 0`. -/
@[expose]
def stepHint (st : NodeState) (w : ℕ) : NodeState :=
  if w % 2 == 0 then
    st
  else
    let w1 := w / 2
    if w1 % 2 == 0 then
      let code := (w1 / 2) % 64
      applyTinyPair (code % 8) (code / 8) st
    else
      let code := (w1 / 2) % 524288
      applyPair (code / 32) (code % 32) st

/-- `stepHint` preserves `NodeInv n`. -/
private theorem stepHint_spec {n : ℕ} {st : NodeState} (w : ℕ) (hinv : NodeInv n st) :
    NodeInv n (stepHint st w) := by
  dsimp only [stepHint]
  split_ifs
  · exact hinv
  · exact applyTinyPair_spec _ _ hinv
  · exact applyPair_spec _ _ hinv

/-- Executes up to 2 hint steps (short-circuiting if `w % 2 == 0`). -/
@[expose]
def stepHint2 (st : NodeState) (w : ℕ) : NodeState :=
  if w % 2 == 0 then st else stepHint (stepHint st w) (nextHintWord w)

private theorem stepHint2_spec {n : ℕ} {st : NodeState} (w : ℕ) (hinv : NodeInv n st) :
    NodeInv n (stepHint2 st w) := by
  dsimp only [stepHint2]
  split_ifs
  · exact hinv
  · exact stepHint_spec _ (stepHint_spec w hinv)

/-- Executes up to 4 hint steps (short-circuiting if `w % 2 == 0`). -/
@[expose]
def stepHint4 (st : NodeState) (w : ℕ) : NodeState :=
  if w % 2 == 0 then st else stepHint2 (stepHint2 st w) (nextHintWord2 w)

private theorem stepHint4_spec {n : ℕ} {st : NodeState} (w : ℕ) (hinv : NodeInv n st) :
    NodeInv n (stepHint4 st w) := by
  dsimp only [stepHint4]
  split_ifs
  · exact hinv
  · exact stepHint2_spec _ (stepHint2_spec w hinv)

/-- Executes up to 8 hint steps (short-circuiting if `w % 2 == 0`). -/
@[expose]
def stepHint8 (st : NodeState) (w : ℕ) : NodeState :=
  if w % 2 == 0 then st else stepHint4 (stepHint4 st w) (nextHintWord4 w)

private theorem stepHint8_spec {n : ℕ} {st : NodeState} (w : ℕ) (hinv : NodeInv n st) :
    NodeInv n (stepHint8 st w) := by
  dsimp only [stepHint8]
  split_ifs
  · exact hinv
  · exact stepHint4_spec _ (stepHint4_spec w hinv)

/-- Decodes a single node `n` from packed bit-stream word `w` (up to 8 hint pairs plus optional
prime cofactor `m > 1`), returning `(d, midP, largeP, ok)`. -/
@[expose]
def decodeNode (n w : ℕ) : ℕ × ℕ × ℕ × Bool :=
  let s0 : NodeState := ⟨n, 1, 1, 1, 1, true⟩
  let s7 := stepHint8 s0 w
  let s8 := if 1 < s7.m then applyPair s7.m 1 s7 else s7
  (s8.d, s8.midP, s8.largeP, s8.ok && (s8.m == 1))

/-- Soundness of `decodeNode` via `tau_eq_of_pairs`: if `decodeNode n w` succeeds and its
accumulated medium and large prime products are coprime to `primorial863` and `primorial10009`,
then `(decodeNode n w).1 = tau n`. -/
theorem decodeNode_spec (n w : ℕ)
    (hok : (decodeNode n w).2.2.2 = true)
    (hmid : Nat.Coprime (decodeNode n w).2.1 ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (decodeNode n w).2.2.1 primorial10009) :
    (decodeNode n w).1 = tau n := by
  let s0 : NodeState := ⟨n, 1, 1, 1, 1, true⟩
  let s7 := stepHint8 s0 w
  let s8 := if 1 < s7.m then applyPair s7.m 1 s7 else s7
  have hinv7 : NodeInv n s7 := stepHint8_spec w (nodeInv_init n)
  have hinv8 : NodeInv n s8 := by
    dsimp only [s8]
    split_ifs
    · exact applyPair_spec _ _ hinv7
    · exact hinv7
  change (s8.ok && (s8.m == 1)) = true at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨ps, hsort, hprime, hprod, hd⟩ := hinv8 hok.1 hmid hlarge
  rw [hok.2, one_mul] at hprod
  change s8.d = tau n
  rw [hd]
  exact (tau_eq_of_pairs hsort (fun p hp => (hprime p hp).1) hprod).symm

/-! ### 3. Two-Phase Replay Composition (`ValidWinRun` and `ValidAboveRun`) -/

/-- `winPend` composition over list append. -/
theorem winPend_append {N : ℕ} :
    ∀ (win₁ win₂ : List (ℕ × ℕ)) {cur : ℕ} {pend pend₁ pend₂ : List ℕ},
      winPend N cur win₁ pend = some pend₁ →
      winPend N (cur + win₁.length) win₂ pend₁ = some pend₂ →
      winPend N cur (win₁ ++ win₂) pend = some pend₂
  | [], win₂, cur, pend, pend₁, pend₂, h1, h2 => by
    simp only [winPend, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | (m, d) :: tl, win₂, cur, pend, pend₁, pend₂, h1, h2 => by
    dsimp only [winPend, List.cons_append] at h1 ⊢
    by_cases hmeq : (m == cur) = true
    · simp only [hmeq, ↓reduceIte] at h1 ⊢
      have hlen : cur + ((m, d) :: tl).length = (cur + 1) + tl.length := by
        simp only [List.length_cons]
        omega
      rw [hlen] at h2
      exact winPend_append tl win₂ h1 h2
    · simp [hmeq] at h1

/-- `abovePend` composition over list append. -/
theorem abovePend_append :
    ∀ (above₁ above₂ : List (ℕ × ℕ)) {pend pend₁ pend₂ : List ℕ},
      abovePend above₁ pend = some pend₁ →
      abovePend above₂ pend₁ = some pend₂ →
      abovePend (above₁ ++ above₂) pend = some pend₂
  | [], above₂, pend, pend₁, pend₂, h1, h2 => by
    simp only [abovePend, Option.some.injEq] at h1
    subst h1
    exact h2
  | (x, d) :: tl, above₂, pend, pend₁, pend₂, h1, h2 => by
    cases pend with
    | nil => simp [abovePend] at h1
    | cons head tail =>
      dsimp only [abovePend, List.cons_append] at h1 ⊢
      by_cases hxeq : (x == head) = true
      · simp only [hxeq, ↓reduceIte] at h1 ⊢
        exact abovePend_append tl above₂ h1 h2
      · simp [hxeq] at h1

/-- Ghost existence of a certified window segment `win : List (ℕ × ℕ)` advancing `(cur, pend)` to
`(cur', pend')` under `winPend N`. -/
def ValidWinRun (N cur : ℕ) (pend : List ℕ) (cur' : ℕ) (pend' : List ℕ) : Prop :=
  ∃ win : List (ℕ × ℕ),
    cur' = cur + win.length ∧
    (∀ p ∈ win, p.2 = tau p.1) ∧
    winPend N cur win pend = some pend'

/-- Reflexivity of `ValidWinRun`. -/
theorem validWinRun_refl (N cur : ℕ) (pend : List ℕ) :
    ValidWinRun N cur pend cur pend :=
  ⟨[], by simp, by simp, rfl⟩

/-- Transitivity of `ValidWinRun` via `winPend_append`. -/
theorem ValidWinRun.trans {N cur₀ cur₁ cur₂ : ℕ} {pend₀ pend₁ pend₂ : List ℕ}
    (h1 : ValidWinRun N cur₀ pend₀ cur₁ pend₁)
    (h2 : ValidWinRun N cur₁ pend₁ cur₂ pend₂) :
    ValidWinRun N cur₀ pend₀ cur₂ pend₂ := by
  obtain ⟨win₁, hlen₁, htau₁, hrun₁⟩ := h1
  obtain ⟨win₂, hlen₂, htau₂, hrun₂⟩ := h2
  refine ⟨win₁ ++ win₂, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact htau₁ p hp1
    · exact htau₂ p hp2
  · rw [hlen₁] at hrun₂
    exact winPend_append win₁ win₂ hrun₁ hrun₂

/-- Ghost existence of a certified above-window segment `above : List (ℕ × ℕ)` advancing `pend`
to `pend'` under `abovePend`. -/
def ValidAboveRun (pend pend' : List ℕ) : Prop :=
  ∃ above : List (ℕ × ℕ),
    (∀ p ∈ above, p.2 = tau p.1) ∧
    abovePend above pend = some pend'

/-- Reflexivity of `ValidAboveRun`. -/
theorem validAboveRun_refl (pend : List ℕ) :
    ValidAboveRun pend pend :=
  ⟨[], by simp, rfl⟩

/-- Transitivity of `ValidAboveRun` via `abovePend_append`. -/
theorem ValidAboveRun.trans {pend₀ pend₁ pend₂ : List ℕ}
    (h1 : ValidAboveRun pend₀ pend₁)
    (h2 : ValidAboveRun pend₁ pend₂) :
    ValidAboveRun pend₀ pend₂ := by
  obtain ⟨above₁, htau₁, hrun₁⟩ := h1
  obtain ⟨above₂, htau₂, hrun₂⟩ := h2
  refine ⟨above₁ ++ above₂, ?_, abovePend_append above₁ above₂ hrun₁ hrun₂⟩
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact htau₁ p hp1
  · exact htau₂ p hp2

/-! ### 4. Packed Word and Batch Runners (`List.rec`, Zero `.brecOn`) -/

/-- Replay state across the window and above phases. -/
structure ReplayState where
  /-- Current window integer (in window phase). -/
  cur : ℕ
  /-- Sorted duplicate-free pending list of orbit points $\ge N$. -/
  pend : List ℕ
  /-- Accumulated product of medium prime factors modulo `primorial863`. -/
  mid : ℕ
  /-- Accumulated product of large prime factors modulo `primorial10009`. -/
  large : ℕ
  /-- Cumulative validity flag. -/
  ok : Bool

/-- Direct `List.rec` implementation of `insertPend` (avoiding `List.brecOn` in kernel WHNF). -/
@[expose]
def fastInsertPend (y : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ)
    [y]
    (fun x xs ih =>
      if y < x then
        y :: x :: xs
      else if y == x then
        x :: xs
      else
        x :: ih)
    l

@[simp]
theorem fastInsertPend_eq (y : ℕ) (l : List ℕ) :
    fastInsertPend y l = insertPend y l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (if y < x then y :: x :: xs else if y == x then x :: xs else x :: fastInsertPend y xs) =
      (if y < x then y :: x :: xs else if y == x then x :: xs else x :: insertPend y xs)
    rw [ih]

/-- Executes one window-phase node step on `st : ReplayState` and word `w` (accumulating `mid` and
`large` by plain multiplication within a word). -/
@[expose]
def stepWinNode (N : ℕ) (st : ReplayState) (w : ℕ) : ReplayState :=
  let res := decodeNode st.cur w
  let nxt := st.cur + res.1
  let pend' := if N ≤ nxt then fastInsertPend nxt st.pend else st.pend
  ⟨st.cur + 1, pend', st.mid * res.2.1, st.large * res.2.2.1, st.ok && res.2.2.2⟩

/-- Soundness of `stepWinNode`. -/
private theorem stepWinNode_spec (N : ℕ) (st : ReplayState) (w : ℕ)
    (hok : (stepWinNode N st w).ok = true)
    (hmid : Nat.Coprime (stepWinNode N st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepWinNode N st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidWinRun N st.cur st.pend (stepWinNode N st w).cur (stepWinNode N st w).pend := by
  change (st.ok && (decodeNode st.cur w).2.2.2) = true at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hmid0, hmidP⟩ := Nat.coprime_mul_iff_left.mp hmid
  obtain ⟨hlarge0, hlargeP⟩ := Nat.coprime_mul_iff_left.mp hlarge
  have htau : (decodeNode st.cur w).1 = tau st.cur :=
    decodeNode_spec st.cur w hok.2 hmidP hlargeP
  refine ⟨hok.1, hmid0, hlarge0, [(st.cur, (decodeNode st.cur w).1)], rfl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact htau
  · change (if st.cur == st.cur then
        some (if N ≤ st.cur + (decodeNode st.cur w).1 then
          insertPend (st.cur + (decodeNode st.cur w).1) st.pend else st.pend)
      else none) =
        some (stepWinNode N st w).pend
    simp only [stepWinNode, fastInsertPend_eq, beq_self_eq_true, ↓reduceIte]

/-- Executes 2 window-phase node steps via binary composition. -/
@[expose]
def stepWin2 (N : ℕ) (st : ReplayState) (w : ℕ) : ReplayState :=
  stepWinNode N (stepWinNode N st w) (nextNodeWord w)

private theorem stepWin2_spec (N : ℕ) (st : ReplayState) (w : ℕ)
    (hok : (stepWin2 N st w).ok = true)
    (hmid : Nat.Coprime (stepWin2 N st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepWin2 N st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidWinRun N st.cur st.pend (stepWin2 N st w).cur (stepWin2 N st w).pend := by
  obtain ⟨hok1, hmid1, hlarge1, hrun2⟩ :=
    stepWinNode_spec N (stepWinNode N st w) (nextNodeWord w) hok hmid hlarge
  obtain ⟨hok0, hmid0, hlarge0, hrun1⟩ := stepWinNode_spec N st w hok1 hmid1 hlarge1
  exact ⟨hok0, hmid0, hlarge0, hrun1.trans hrun2⟩

/-- Executes 4 window-phase node steps via binary composition. -/
@[expose]
def stepWin4 (N : ℕ) (st : ReplayState) (w : ℕ) : ReplayState :=
  stepWin2 N (stepWin2 N st w) (nextNodeWord2 w)

private theorem stepWin4_spec (N : ℕ) (st : ReplayState) (w : ℕ)
    (hok : (stepWin4 N st w).ok = true)
    (hmid : Nat.Coprime (stepWin4 N st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepWin4 N st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidWinRun N st.cur st.pend (stepWin4 N st w).cur (stepWin4 N st w).pend := by
  obtain ⟨hok1, hmid1, hlarge1, hrun2⟩ :=
    stepWin2_spec N (stepWin2 N st w) (nextNodeWord2 w) hok hmid hlarge
  obtain ⟨hok0, hmid0, hlarge0, hrun1⟩ := stepWin2_spec N st w hok1 hmid1 hlarge1
  exact ⟨hok0, hmid0, hlarge0, hrun1.trans hrun2⟩

/-- Executes 8 window-phase node steps from a single 8-node word `w`, reducing `mid`
modulo `primorial863` and `large` modulo `primorial10009` at the end of the word. -/
@[expose]
def stepWin8 (N : ℕ) (st : ReplayState) (w : ℕ) : ReplayState :=
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, st.ok⟩
  let s8 := stepWin4 N (stepWin4 N s0 w) (nextNodeWord4 w)
  ⟨s8.cur, s8.pend,
    (st.mid * s8.mid) % ExplicitPrimeAbundancy.primorial863,
    (st.large * s8.large) % primorial10009,
    s8.ok⟩

/-- Soundness of `stepWin8`. -/
private theorem stepWin8_spec (N : ℕ) (st : ReplayState) (w : ℕ)
    (hok : (stepWin8 N st w).ok = true)
    (hmid : Nat.Coprime (stepWin8 N st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepWin8 N st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidWinRun N st.cur st.pend (stepWin8 N st w).cur (stepWin8 N st w).pend := by
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, st.ok⟩
  obtain ⟨hmid_st, hmid8⟩ := coprime_of_mul_mod_coprime hmid
  obtain ⟨hlarge_st, hlarge8⟩ := coprime_of_mul_mod_coprime hlarge
  obtain ⟨hok1, hmid1, hlarge1, hrun2⟩ :=
    stepWin4_spec N (stepWin4 N s0 w) (nextNodeWord4 w) hok hmid8 hlarge8
  obtain ⟨hok0, _, _, hrun1⟩ := stepWin4_spec N s0 w hok1 hmid1 hlarge1
  exact ⟨hok0, hmid_st, hlarge_st, hrun1.trans hrun2⟩

/-- Executes one above-phase node step on `st : ReplayState` and word `w`. -/
@[expose]
def stepAboveNode (st : ReplayState) (w : ℕ) : ReplayState :=
  let head := st.pend.headD 0
  let res := decodeNode head w
  let pend' := fastInsertPend (head + res.1) st.pend.tail
  ⟨st.cur, pend', st.mid * res.2.1, st.large * res.2.2.1,
    st.ok && !st.pend.isEmpty && res.2.2.2⟩

/-- Soundness of `stepAboveNode`. -/
private theorem stepAboveNode_spec (st : ReplayState) (w : ℕ)
    (hok : (stepAboveNode st w).ok = true)
    (hmid : Nat.Coprime (stepAboveNode st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepAboveNode st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidAboveRun st.pend (stepAboveNode st w).pend := by
  cases hpend : st.pend with
  | nil =>
    simp [stepAboveNode, hpend] at hok
  | cons head tail =>
    have hok' : (st.ok && (decodeNode head w).2.2.2) = true := by
      simpa [stepAboveNode, hpend] using hok
    have hmid' :
        Nat.Coprime (st.mid * (decodeNode head w).2.1) ExplicitPrimeAbundancy.primorial863 := by
      simpa [stepAboveNode, hpend] using hmid
    have hlarge' :
        Nat.Coprime (st.large * (decodeNode head w).2.2.1) primorial10009 := by
      simpa [stepAboveNode, hpend] using hlarge
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨hmid0, hmidP⟩ := Nat.coprime_mul_iff_left.mp hmid'
    obtain ⟨hlarge0, hlargeP⟩ := Nat.coprime_mul_iff_left.mp hlarge'
    have htau : (decodeNode head w).1 = tau head :=
      decodeNode_spec head w hok'.2 hmidP hlargeP
    refine ⟨hok'.1, hmid0, hlarge0, [(head, (decodeNode head w).1)], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact htau
    · change (if head == head then
          some (insertPend (head + (decodeNode head w).1) tail) else none) =
          some (stepAboveNode st w).pend
      simp only [stepAboveNode, hpend, List.headD_cons, List.tail_cons, fastInsertPend_eq,
        beq_self_eq_true, ↓reduceIte]

/-- Executes 2 above-phase node steps via binary composition. -/
@[expose]
def stepAbove2 (st : ReplayState) (w : ℕ) : ReplayState :=
  stepAboveNode (stepAboveNode st w) (nextNodeWord w)

private theorem stepAbove2_spec (st : ReplayState) (w : ℕ)
    (hok : (stepAbove2 st w).ok = true)
    (hmid : Nat.Coprime (stepAbove2 st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepAbove2 st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidAboveRun st.pend (stepAbove2 st w).pend := by
  obtain ⟨hok1, hmid1, hlarge1, hrun2⟩ :=
    stepAboveNode_spec (stepAboveNode st w) (nextNodeWord w) hok hmid hlarge
  obtain ⟨hok0, hmid0, hlarge0, hrun1⟩ := stepAboveNode_spec st w hok1 hmid1 hlarge1
  exact ⟨hok0, hmid0, hlarge0, hrun1.trans hrun2⟩

/-- Executes 4 above-phase node steps via binary composition. -/
@[expose]
def stepAbove4 (st : ReplayState) (w : ℕ) : ReplayState :=
  stepAbove2 (stepAbove2 st w) (nextNodeWord2 w)

private theorem stepAbove4_spec (st : ReplayState) (w : ℕ)
    (hok : (stepAbove4 st w).ok = true)
    (hmid : Nat.Coprime (stepAbove4 st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepAbove4 st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidAboveRun st.pend (stepAbove4 st w).pend := by
  obtain ⟨hok1, hmid1, hlarge1, hrun2⟩ :=
    stepAbove2_spec (stepAbove2 st w) (nextNodeWord2 w) hok hmid hlarge
  obtain ⟨hok0, hmid0, hlarge0, hrun1⟩ := stepAbove2_spec st w hok1 hmid1 hlarge1
  exact ⟨hok0, hmid0, hlarge0, hrun1.trans hrun2⟩

/-- Executes 8 above-phase node steps from a single 8-node word `w`, reducing `mid`
modulo `primorial863` and `large` modulo `primorial10009` at the end of the word. -/
@[expose]
def stepAbove8 (st : ReplayState) (w : ℕ) : ReplayState :=
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, st.ok⟩
  let s8 := stepAbove4 (stepAbove4 s0 w) (nextNodeWord4 w)
  ⟨s8.cur, s8.pend,
    (st.mid * s8.mid) % ExplicitPrimeAbundancy.primorial863,
    (st.large * s8.large) % primorial10009,
    s8.ok⟩

/-- Soundness of `stepAbove8`. -/
private theorem stepAbove8_spec (st : ReplayState) (w : ℕ)
    (hok : (stepAbove8 st w).ok = true)
    (hmid : Nat.Coprime (stepAbove8 st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepAbove8 st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidAboveRun st.pend (stepAbove8 st w).pend := by
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, st.ok⟩
  obtain ⟨hmid_st, hmid8⟩ := coprime_of_mul_mod_coprime hmid
  obtain ⟨hlarge_st, hlarge8⟩ := coprime_of_mul_mod_coprime hlarge
  obtain ⟨hok1, hmid1, hlarge1, hrun2⟩ :=
    stepAbove4_spec (stepAbove4 s0 w) (nextNodeWord4 w) hok hmid8 hlarge8
  obtain ⟨hok0, _, _, hrun1⟩ := stepAbove4_spec s0 w hok1 hmid1 hlarge1
  exact ⟨hok0, hmid_st, hlarge_st, hrun1.trans hrun2⟩

/-- Direct `List.rec` left fold (avoiding `List.brecOn` overhead in kernel WHNF). -/
@[expose]
def fastFoldl {α : Type*} {β : Type*} (f : α → β → α) (init : α) (l : List β) : α :=
  List.rec (motive := fun _ => α → α)
    (fun acc => acc)
    (fun hd _ ih acc => ih (f acc hd))
    l init

/-- Reconstructs a multi-precision natural number from 256-bit (64-hex-digit) big-endian chunks
using `fastFoldl`. -/
@[expose]
def packHex256 (chunks : List ℕ) : ℕ :=
  fastFoldl (fun acc c => acc * (2 ^ 256) + c) 0 chunks

/-- Single single-node window step with modular reduction (used for the $\le 7$ tail nodes). -/
@[expose]
def stepWin1 (N : ℕ) (st : ReplayState) (w : ℕ) : ReplayState :=
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, st.ok⟩
  let s1 := stepWinNode N s0 w
  ⟨s1.cur, s1.pend,
    (st.mid * s1.mid) % ExplicitPrimeAbundancy.primorial863,
    (st.large * s1.large) % primorial10009,
    s1.ok⟩

/-- Soundness of `stepWin1`. -/
private theorem stepWin1_spec (N : ℕ) (st : ReplayState) (w : ℕ)
    (hok : (stepWin1 N st w).ok = true)
    (hmid : Nat.Coprime (stepWin1 N st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepWin1 N st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidWinRun N st.cur st.pend (stepWin1 N st w).cur (stepWin1 N st w).pend := by
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, st.ok⟩
  obtain ⟨hmid_st, hmid1⟩ := coprime_of_mul_mod_coprime hmid
  obtain ⟨hlarge_st, hlarge1⟩ := coprime_of_mul_mod_coprime hlarge
  obtain ⟨hok0, _, _, hrun1⟩ := stepWinNode_spec N s0 w hok hmid1 hlarge1
  exact ⟨hok0, hmid_st, hlarge_st, hrun1⟩

/-- Single single-node above step with modular reduction (used for the $\le 7$ tail nodes). -/
@[expose]
def stepAbove1 (st : ReplayState) (w : ℕ) : ReplayState :=
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, st.ok⟩
  let s1 := stepAboveNode s0 w
  ⟨s1.cur, s1.pend,
    (st.mid * s1.mid) % ExplicitPrimeAbundancy.primorial863,
    (st.large * s1.large) % primorial10009,
    s1.ok⟩

/-- Soundness of `stepAbove1`. -/
private theorem stepAbove1_spec (st : ReplayState) (w : ℕ)
    (hok : (stepAbove1 st w).ok = true)
    (hmid : Nat.Coprime (stepAbove1 st w).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepAbove1 st w).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidAboveRun st.pend (stepAbove1 st w).pend := by
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, st.ok⟩
  obtain ⟨hmid_st, hmid1⟩ := coprime_of_mul_mod_coprime hmid
  obtain ⟨hlarge_st, hlarge1⟩ := coprime_of_mul_mod_coprime hlarge
  obtain ⟨hok0, _, _, hrun1⟩ := stepAboveNode_spec s0 w hok hmid1 hlarge1
  exact ⟨hok0, hmid_st, hlarge_st, hrun1⟩

/-- Generic `fastFoldl` soundness for any window-phase step function `f`. -/
private theorem fastFoldl_win_spec {β : Type*} (N : ℕ) (f : ReplayState → β → ReplayState)
    (hf : ∀ (st : ReplayState) (x : β),
      (f st x).ok = true →
      Nat.Coprime (f st x).mid ExplicitPrimeAbundancy.primorial863 →
      Nat.Coprime (f st x).large primorial10009 →
      st.ok = true ∧
        Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
        Nat.Coprime st.large primorial10009 ∧
        ValidWinRun N st.cur st.pend (f st x).cur (f st x).pend) :
    ∀ (l : List β) (st : ReplayState),
      (fastFoldl f st l).ok = true →
      Nat.Coprime (fastFoldl f st l).mid ExplicitPrimeAbundancy.primorial863 →
      Nat.Coprime (fastFoldl f st l).large primorial10009 →
      st.ok = true ∧
        Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
        Nat.Coprime st.large primorial10009 ∧
        ValidWinRun N st.cur st.pend (fastFoldl f st l).cur (fastFoldl f st l).pend
  | [], st, hok, hmid, hlarge =>
    ⟨hok, hmid, hlarge, validWinRun_refl N st.cur st.pend⟩
  | hd :: tl, st, hok, hmid, hlarge => by
    obtain ⟨hok1, hmid1, hlarge1, hrun_tl⟩ :=
      fastFoldl_win_spec N f hf tl (f st hd) hok hmid hlarge
    obtain ⟨hok0, hmid0, hlarge0, hrun_hd⟩ := hf st hd hok1 hmid1 hlarge1
    exact ⟨hok0, hmid0, hlarge0, hrun_hd.trans hrun_tl⟩

/-- Generic `fastFoldl` soundness for any above-phase step function `f`. -/
private theorem fastFoldl_above_spec {β : Type*} (f : ReplayState → β → ReplayState)
    (hf : ∀ (st : ReplayState) (x : β),
      (f st x).ok = true →
      Nat.Coprime (f st x).mid ExplicitPrimeAbundancy.primorial863 →
      Nat.Coprime (f st x).large primorial10009 →
      st.ok = true ∧
        Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
        Nat.Coprime st.large primorial10009 ∧
        ValidAboveRun st.pend (f st x).pend) :
    ∀ (l : List β) (st : ReplayState),
      (fastFoldl f st l).ok = true →
      Nat.Coprime (fastFoldl f st l).mid ExplicitPrimeAbundancy.primorial863 →
      Nat.Coprime (fastFoldl f st l).large primorial10009 →
      st.ok = true ∧
        Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
        Nat.Coprime st.large primorial10009 ∧
        ValidAboveRun st.pend (fastFoldl f st l).pend
  | [], st, hok, hmid, hlarge =>
    ⟨hok, hmid, hlarge, validAboveRun_refl st.pend⟩
  | hd :: tl, st, hok, hmid, hlarge => by
    obtain ⟨hok1, hmid1, hlarge1, hrun_tl⟩ :=
      fastFoldl_above_spec f hf tl (f st hd) hok hmid hlarge
    obtain ⟨hok0, hmid0, hlarge0, hrun_hd⟩ := hf st hd hok1 hmid1 hlarge1
    exact ⟨hok0, hmid0, hlarge0, hrun_hd.trans hrun_tl⟩

/-- Full two-phase packed frontier certificate checker:
runs 2-level batched 8-node words `winBatches` + tail `winTail` for the window $[N - W, N)$,
verifies `cur == N`, runs 2-level batched 8-node words `aboveBatches` + tail `aboveTail` for the
above phase, verifies `pend == [t]` and `ok == true`, and certifies coprimality of the accumulated
medium and large prime products against `primorial863` and `primorial10009` via modular inverses
`u863` and `u10009`. -/
@[expose]
def checkPackedCert (N W t u863 u10009 : ℕ)
    (winBatches : List (List ℕ)) (winTail : List ℕ)
    (aboveBatches : List (List ℕ)) (aboveTail : List ℕ) : Bool :=
  let s0 : ReplayState := ⟨N - W, [], 1, 1, true⟩
  let s1 := fastFoldl (fun st b => fastFoldl (stepWin8 N) st b) s0 winBatches
  let s2 := fastFoldl (stepWin1 N) s1 winTail
  let s3 := fastFoldl (fun st b => fastFoldl stepAbove8 st b) s2 aboveBatches
  let s4 := fastFoldl stepAbove1 s3 aboveTail
  s4.ok && (s2.cur == N) && (s4.pend == [t]) &&
    ((u863 * s4.mid) % ExplicitPrimeAbundancy.primorial863 == 1) &&
    ((u10009 * s4.large) % primorial10009 == 1)

/-- **Master bridge theorem (`coal_below_of_packedCert`)**:
If `4 * N ≤ W ^ 2`, `W < N`, and `checkPackedCert` evaluates to `true`, then there exist witness
lists `win above : List (ℕ × ℕ)` satisfying `certOk N W t win above = true` and all $\tau$
conditions of `coal_below_of_cert` (Theorem 3.1), so $a \sim b$ for all $0 < a, b < N$. -/
theorem coal_below_of_packedCert {N W t u863 u10009 : ℕ}
    {winBatches : List (List ℕ)} {winTail : List ℕ}
    {aboveBatches : List (List ℕ)} {aboveTail : List ℕ}
    (hW : 4 * N ≤ W ^ 2) (hWN : W < N)
    (hchk : checkPackedCert N W t u863 u10009 winBatches winTail aboveBatches aboveTail = true)
    {a b : ℕ} (ha0 : 0 < a) (haN : a < N) (hb0 : 0 < b) (hbN : b < N) :
    Coal a b := by
  let s0 : ReplayState := ⟨N - W, [], 1, 1, true⟩
  let s1 := fastFoldl (fun st b => fastFoldl (stepWin8 N) st b) s0 winBatches
  let s2 := fastFoldl (stepWin1 N) s1 winTail
  let s3 := fastFoldl (fun st b => fastFoldl stepAbove8 st b) s2 aboveBatches
  let s4 := fastFoldl stepAbove1 s3 aboveTail
  change (s4.ok && (s2.cur == N) && (s4.pend == [t]) &&
    ((u863 * s4.mid) % ExplicitPrimeAbundancy.primorial863 == 1) &&
    ((u10009 * s4.large) % primorial10009 == 1)) = true at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hok4, hcur2⟩, hpend4⟩, hinv863⟩, hinv10009⟩ := hchk
  have hmid4 : Nat.Coprime s4.mid ExplicitPrimeAbundancy.primorial863 :=
    ExplicitPrimeAbundancy.coprime_of_mul_mod_primorial863 hinv863
  have hlarge4 : Nat.Coprime s4.large primorial10009 :=
    coprime_of_mul_mod_primorial10009 hinv10009
  obtain ⟨hok3, hmid3, hlarge3, habove_tail⟩ :=
    fastFoldl_above_spec stepAbove1 stepAbove1_spec aboveTail s3 hok4 hmid4 hlarge4
  obtain ⟨hok2, hmid2, hlarge2, habove_batches⟩ :=
    fastFoldl_above_spec (fun st b => fastFoldl stepAbove8 st b)
      (fun st b => fastFoldl_above_spec stepAbove8 stepAbove8_spec b st)
      aboveBatches s2 hok3 hmid3 hlarge3
  obtain ⟨hok1, hmid1, hlarge1, hwin_tail⟩ :=
    fastFoldl_win_spec N (stepWin1 N) (stepWin1_spec N) winTail s1 hok2 hmid2 hlarge2
  obtain ⟨_, _, _, hwin_batches⟩ :=
    fastFoldl_win_spec N (fun st b => fastFoldl (stepWin8 N) st b)
      (fun st b => fastFoldl_win_spec N (stepWin8 N) (stepWin8_spec N) b st)
      winBatches s0 hok1 hmid1 hlarge1
  obtain ⟨win, hwin_len, hwin_tau, hwin_run⟩ := hwin_batches.trans hwin_tail
  obtain ⟨above, habove_tau, habove_run⟩ := habove_batches.trans habove_tail
  have hlen_eq : win.length = W := by
    have : N = (N - W) + win.length := hcur2.symm.trans hwin_len
    omega
  have hcert : certOk N W t win above = true := by
    change ((win.length == W) &&
      match winPend N (N - W) win [] with
      | none => false
      | some pend₁ =>
        match abovePend above pend₁ with
        | some [t'] => t' == t
        | _ => false) = true
    rw [hlen_eq, hwin_run]
    dsimp only
    rw [habove_run, hpend4]
    simp only [beq_self_eq_true, Bool.and_self]
  exact coal_below_of_cert hW hWN hwin_tau habove_tau hcert ha0 haN hb0 hbN

/-- Runs a single checkpointed window batch `b = (cur', pend', words)`, resetting `.cur` and
`.pend` to the explicit literals `b.1` and `b.2.1` after verifying `s1.cur == b.1` and
`s1.pend == b.2.1` so recursion depth never accumulates across batches. -/
@[expose]
def stepWinBatch (N : ℕ) (st : ReplayState) (b : ℕ × List ℕ × List ℕ) : ReplayState :=
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, true⟩
  let s1 := fastFoldl (stepWin8 N) s0 b.2.2
  ⟨b.1, b.2.1,
    (st.mid * s1.mid) % ExplicitPrimeAbundancy.primorial863,
    (st.large * s1.large) % primorial10009,
    st.ok && s1.ok && (s1.cur == b.1) && (s1.pend == b.2.1)⟩

/-- Soundness of `stepWinBatch`. -/
private theorem stepWinBatch_spec (N : ℕ) (st : ReplayState) (b : ℕ × List ℕ × List ℕ)
    (hok : (stepWinBatch N st b).ok = true)
    (hmid : Nat.Coprime (stepWinBatch N st b).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepWinBatch N st b).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidWinRun N st.cur st.pend (stepWinBatch N st b).cur (stepWinBatch N st b).pend := by
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, true⟩
  let s1 := fastFoldl (stepWin8 N) s0 b.2.2
  change (st.ok && s1.ok && (s1.cur == b.1) && (s1.pend == b.2.1)) = true at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hok0, hok1⟩, hcur1⟩, hpend1⟩ := hok
  obtain ⟨hmid_st, hmid1⟩ := coprime_of_mul_mod_coprime hmid
  obtain ⟨hlarge_st, hlarge1⟩ := coprime_of_mul_mod_coprime hlarge
  obtain ⟨_, _, _, hrun⟩ :=
    fastFoldl_win_spec N (stepWin8 N) (stepWin8_spec N) b.2.2 s0 hok1 hmid1 hlarge1
  change ValidWinRun N st.cur st.pend s1.cur s1.pend at hrun
  rw [hcur1, hpend1] at hrun
  exact ⟨hok0, hmid_st, hlarge_st, hrun⟩

/-- Runs a single checkpointed above-phase batch `b = (pend', words)`, resetting `.pend` to the
explicit literal `b.1` after verifying `s1.pend == b.1` so recursion depth never accumulates
across batches. -/
@[expose]
def stepAboveBatch (st : ReplayState) (b : List ℕ × List ℕ) : ReplayState :=
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, true⟩
  let s1 := fastFoldl stepAbove8 s0 b.2
  ⟨st.cur, b.1,
    (st.mid * s1.mid) % ExplicitPrimeAbundancy.primorial863,
    (st.large * s1.large) % primorial10009,
    st.ok && s1.ok && (s1.pend == b.1)⟩

/-- Soundness of `stepAboveBatch`. -/
private theorem stepAboveBatch_spec (st : ReplayState) (b : List ℕ × List ℕ)
    (hok : (stepAboveBatch st b).ok = true)
    (hmid : Nat.Coprime (stepAboveBatch st b).mid ExplicitPrimeAbundancy.primorial863)
    (hlarge : Nat.Coprime (stepAboveBatch st b).large primorial10009) :
    st.ok = true ∧
      Nat.Coprime st.mid ExplicitPrimeAbundancy.primorial863 ∧
      Nat.Coprime st.large primorial10009 ∧
      ValidAboveRun st.pend (stepAboveBatch st b).pend := by
  let s0 : ReplayState := ⟨st.cur, st.pend, 1, 1, true⟩
  let s1 := fastFoldl stepAbove8 s0 b.2
  change (st.ok && s1.ok && (s1.pend == b.1)) = true at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hok0, hok1⟩, hpend1⟩ := hok
  obtain ⟨hmid_st, hmid1⟩ := coprime_of_mul_mod_coprime hmid
  obtain ⟨hlarge_st, hlarge1⟩ := coprime_of_mul_mod_coprime hlarge
  obtain ⟨_, _, _, hrun⟩ :=
    fastFoldl_above_spec stepAbove8 stepAbove8_spec b.2 s0 hok1 hmid1 hlarge1
  change ValidAboveRun st.pend s1.pend at hrun
  rw [hpend1] at hrun
  exact ⟨hok0, hmid_st, hlarge_st, hrun⟩

/-- Checks a composable window-phase segment advancing `(cur₀, pend₀)` to `(cur₁, pend₁)` via
checkpointed batches. -/
@[expose]
def checkWinSegment (N cur₀ : ℕ) (pend₀ : List ℕ) (cur₁ : ℕ) (pend₁ : List ℕ)
    (u863 u10009 : ℕ) (winBatches : List (ℕ × List ℕ × List ℕ)) (winTail : List ℕ) : Bool :=
  let s0 : ReplayState := ⟨cur₀, pend₀, 1, 1, true⟩
  let s1 := fastFoldl (stepWinBatch N) s0 winBatches
  let s2 := fastFoldl (stepWin1 N) s1 winTail
  s2.ok && (s2.cur == cur₁) && (s2.pend == pend₁) &&
    ((u863 * s2.mid) % ExplicitPrimeAbundancy.primorial863 == 1) &&
    ((u10009 * s2.large) % primorial10009 == 1)

/-- Soundness of `checkWinSegment`: produces a `ValidWinRun N cur₀ pend₀ cur₁ pend₁`. -/
theorem validWinRun_of_checkWinSegment {N cur₀ : ℕ} {pend₀ : List ℕ} {cur₁ : ℕ} {pend₁ : List ℕ}
    {u863 u10009 : ℕ} {winBatches : List (ℕ × List ℕ × List ℕ)} {winTail : List ℕ}
    (hchk : checkWinSegment N cur₀ pend₀ cur₁ pend₁ u863 u10009 winBatches winTail = true) :
    ValidWinRun N cur₀ pend₀ cur₁ pend₁ := by
  let s0 : ReplayState := ⟨cur₀, pend₀, 1, 1, true⟩
  let s1 := fastFoldl (stepWinBatch N) s0 winBatches
  let s2 := fastFoldl (stepWin1 N) s1 winTail
  change (s2.ok && (s2.cur == cur₁) && (s2.pend == pend₁) &&
    ((u863 * s2.mid) % ExplicitPrimeAbundancy.primorial863 == 1) &&
    ((u10009 * s2.large) % primorial10009 == 1)) = true at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hok2, hcur2⟩, hpend2⟩, hinv863⟩, hinv10009⟩ := hchk
  have hmid2 : Nat.Coprime s2.mid ExplicitPrimeAbundancy.primorial863 :=
    ExplicitPrimeAbundancy.coprime_of_mul_mod_primorial863 hinv863
  have hlarge2 : Nat.Coprime s2.large primorial10009 :=
    coprime_of_mul_mod_primorial10009 hinv10009
  obtain ⟨hok1, hmid1, hlarge1, hwin_tail⟩ :=
    fastFoldl_win_spec N (stepWin1 N) (stepWin1_spec N) winTail s1 hok2 hmid2 hlarge2
  obtain ⟨_, _, _, hwin_batches⟩ :=
    fastFoldl_win_spec N (stepWinBatch N) (stepWinBatch_spec N) winBatches s0 hok1 hmid1 hlarge1
  have hrun := hwin_batches.trans hwin_tail
  rw [hcur2, hpend2] at hrun
  exact hrun

/-- Checks a composable above-phase segment advancing `pend₀` to `pend₁` via checkpointed
batches. -/
@[expose]
def checkAboveSegment (pend₀ pend₁ : List ℕ) (u863 u10009 : ℕ)
    (aboveBatches : List (List ℕ × List ℕ)) (aboveTail : List ℕ) : Bool :=
  let s0 : ReplayState := ⟨0, pend₀, 1, 1, true⟩
  let s1 := fastFoldl stepAboveBatch s0 aboveBatches
  let s2 := fastFoldl stepAbove1 s1 aboveTail
  s2.ok && (s2.pend == pend₁) &&
    ((u863 * s2.mid) % ExplicitPrimeAbundancy.primorial863 == 1) &&
    ((u10009 * s2.large) % primorial10009 == 1)

/-- Soundness of `checkAboveSegment`: produces a `ValidAboveRun pend₀ pend₁`. -/
theorem validAboveRun_of_checkAboveSegment {pend₀ pend₁ : List ℕ}
    {u863 u10009 : ℕ} {aboveBatches : List (List ℕ × List ℕ)} {aboveTail : List ℕ}
    (hchk : checkAboveSegment pend₀ pend₁ u863 u10009 aboveBatches aboveTail = true) :
    ValidAboveRun pend₀ pend₁ := by
  let s0 : ReplayState := ⟨0, pend₀, 1, 1, true⟩
  let s1 := fastFoldl stepAboveBatch s0 aboveBatches
  let s2 := fastFoldl stepAbove1 s1 aboveTail
  change (s2.ok && (s2.pend == pend₁) &&
    ((u863 * s2.mid) % ExplicitPrimeAbundancy.primorial863 == 1) &&
    ((u10009 * s2.large) % primorial10009 == 1)) = true at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hok2, hpend2⟩, hinv863⟩, hinv10009⟩ := hchk
  have hmid2 : Nat.Coprime s2.mid ExplicitPrimeAbundancy.primorial863 :=
    ExplicitPrimeAbundancy.coprime_of_mul_mod_primorial863 hinv863
  have hlarge2 : Nat.Coprime s2.large primorial10009 :=
    coprime_of_mul_mod_primorial10009 hinv10009
  obtain ⟨hok1, hmid1, hlarge1, habove_tail⟩ :=
    fastFoldl_above_spec stepAbove1 stepAbove1_spec aboveTail s1 hok2 hmid2 hlarge2
  obtain ⟨_, _, _, habove_batches⟩ :=
    fastFoldl_above_spec stepAboveBatch stepAboveBatch_spec aboveBatches s0 hok1 hmid1 hlarge1
  have hrun := habove_batches.trans habove_tail
  rw [hpend2] at hrun
  exact hrun

/-- Concludes `Coal a b` for all $0 < a, b < N$ from a composed `ValidWinRun N (N - W) [] N pend₁`
and `ValidAboveRun pend₁ [t]` via Theorem 3.1 (`coal_below_of_cert`). -/
theorem coal_below_of_validRuns {N W t : ℕ} {pend₁ : List ℕ}
    (hW : 4 * N ≤ W ^ 2) (hWN : W < N)
    (hwin : ValidWinRun N (N - W) [] N pend₁)
    (habove : ValidAboveRun pend₁ [t])
    {a b : ℕ} (ha0 : 0 < a) (haN : a < N) (hb0 : 0 < b) (hbN : b < N) :
    Coal a b := by
  obtain ⟨win, hwin_len, hwin_tau, hwin_run⟩ := hwin
  obtain ⟨above, habove_tau, habove_run⟩ := habove
  have hlen_eq : win.length = W := by omega
  have hcert : certOk N W t win above = true := by
    change ((win.length == W) &&
      match winPend N (N - W) win [] with
      | none => false
      | some pend₁ =>
        match abovePend above pend₁ with
        | some [t'] => t' == t
        | _ => false) = true
    rw [hlen_eq, hwin_run]
    dsimp only
    rw [habove_run]
    simp only [beq_self_eq_true, Bool.and_self]
  exact coal_below_of_cert hW hWN hwin_tau habove_tau hcert ha0 haN hb0 hbN

end Papers.arxiv_2609_22298
