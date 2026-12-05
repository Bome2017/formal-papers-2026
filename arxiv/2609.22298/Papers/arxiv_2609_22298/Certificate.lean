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

public import Papers.arxiv_2609_22298.Elementary

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith

/-!
# The Frontier Certificate and Soundness Theorem (`arXiv:2609.22298v1`, Section 3)

This module formalizes Section 3 ("The frontier certificate") of Mian and Siddique,
*Kernel-Checked Frontier Certificates for Erdős Problem 414* (`arXiv:2609.22298v1`):

- **Window entry lemma (`exists_iterate_mem_window`)**: When $4N \le W^2$, every positive integer
  $a < N$ has an orbit point $h^{[k]}(a)$ in the window $[N - W, N)$, and its last orbit point
  below $N$ lies in $[N - W, N)$ so its crossing point in $F_N$ is the successor of a window
  element (`exists_iterate_mem_window_and_crossing`).
- **Window coalescence reduction (`coal_of_window`)**: If every window element $m \in [N - W, N)$
  coalesces with $t$, then every positive $a < N$ coalesces with $t$.
- **Two-phase certificate replay (`insertPend`, `winPend`, `abovePend`, `certOk`)** and
  **Theorem 3.1 (`\label{thm:cert}`, `coal_below_of_cert`)**: Soundness of the two-phase frontier
  certificate via the above-phase invariant (`abovePend_sound`) and window-phase invariant
  (`winPend_sound`).
- **Factorization certificate for $\tau(n)$ (`tau_of_pairs`)**: A list of prime-exponent pairs
  $(p, e)$ with strictly decreasing prime heads and product $n = \prod p^e$ satisfies
  $\tau(n) = \prod (e + 1)$.
-/

public section

namespace Papers.arxiv_2609_22298

/-! ### 1. Window Entry and Window Coalescence Reduction -/

/-- Auxiliary descending induction on $N - a$: when $4N \le W^2$, every $a \in (0, N)$ reaches the
window $[N - W, N)$ after finitely many steps of $h$. -/
private theorem exists_iterate_mem_window_aux {N W : ℕ} (hW : 4 * N ≤ W ^ 2) :
    ∀ d a : ℕ, N - a ≤ d → 0 < a → a < N → ∃ k : ℕ, N - W ≤ (h^[k]) a ∧ (h^[k]) a < N
  | 0, a, hd, _, haN => by omega
  | d + 1, a, hd, ha0, haN => by
    by_cases hwin : N - W ≤ a
    · exact ⟨0, hwin, haN⟩
    · have hlt : a < N - W := by omega
      have htau : tau a < W := tau_lt_of_lt hW haN
      have hha_gt : a < h a := lt_h ha0
      have hha_lt : h a < N := by
        rw [h_eq_add_tau]
        omega
      obtain ⟨k, hk1, hk2⟩ :=
        exists_iterate_mem_window_aux hW d (h a) (by omega) (h_pos ha0) hha_lt
      refine ⟨k + 1, ?_, ?_⟩
      · simpa only [Function.iterate_succ_apply] using hk1
      · simpa only [Function.iterate_succ_apply] using hk2

/-- **Window entry lemma (`arXiv:2609.22298v1`, Section 3, line 90, `exists_iterate_mem_window`)**:
If $4N \le W^2$, every positive integer $a < N$ has an iterate $h^{[k]}(a)$ in the window
$[N - W, N)$. -/
theorem exists_iterate_mem_window {N W a : ℕ} (hW : 4 * N ≤ W ^ 2) (ha0 : 0 < a) (haN : a < N) :
    ∃ k : ℕ, N - W ≤ (h^[k]) a ∧ (h^[k]) a < N :=
  exists_iterate_mem_window_aux hW (N - a) a le_rfl ha0 haN

/-- Furthermore, the last orbit point of $a \in (0, N)$ below $N$ lies in the window $[N - W, N)$,
so its successor $h(m) \ge N$ belongs to the crossing set $F_N$ (`arXiv:2609.22298v1`, Section 3,
line 90). -/
theorem exists_iterate_mem_window_and_crossing {N W a : ℕ} (hW : 4 * N ≤ W ^ 2)
    (ha0 : 0 < a) (haN : a < N) :
    ∃ k : ℕ, N - W ≤ (h^[k]) a ∧ (h^[k]) a < N ∧ N ≤ h ((h^[k]) a) ∧
      h ((h^[k]) a) ∈ crossingSet N := by
  have haux :
      ∀ d x : ℕ, N - x ≤ d → 0 < x → x < N →
        ∃ k : ℕ, N - W ≤ (h^[k]) x ∧ (h^[k]) x < N ∧ N ≤ h ((h^[k]) x) := by
    intro d
    induction d with
    | zero =>
      intro x hd _ hxN
      omega
    | succ d ih =>
      intro x hd hx0 hxN
      have htau : tau x < W := tau_lt_of_lt hW hxN
      have hhx_gt : x < h x := lt_h hx0
      by_cases hcross : N ≤ h x
      · refine ⟨0, ?_, hxN, hcross⟩
        simp only [Function.iterate_zero, id_eq]
        rw [h_eq_add_tau] at hcross
        omega
      · push Not at hcross
        obtain ⟨k, hk1, hk2, hk3⟩ := ih (h x) (by omega) (h_pos hx0) hcross
        refine ⟨k + 1, ?_, ?_, ?_⟩
        · simpa only [Function.iterate_succ_apply] using hk1
        · simpa only [Function.iterate_succ_apply] using hk2
        · simpa only [Function.iterate_succ_apply] using hk3
  obtain ⟨k, hk1, hk2, hk3⟩ := haux (N - a) a le_rfl ha0 haN
  refine ⟨k, hk1, hk2, hk3, ?_⟩
  rw [mem_crossingSet]
  exact ⟨(h^[k]) a, hk2, hk3, rfl⟩

/-- **Window coalescence reduction (`arXiv:2609.22298v1`, Section 3, line 90, `coal_of_window`)**:
If $4N \le W^2$ and every integer $m \in [N - W, N)$ in the window coalesces with $t$, then every
positive integer $a < N$ coalesces with $t$. -/
theorem coal_of_window {N W t : ℕ} (hW : 4 * N ≤ W ^ 2)
    (hwin : ∀ m : ℕ, N - W ≤ m → m < N → Coal m t)
    {a : ℕ} (ha0 : 0 < a) (haN : a < N) :
    Coal a t := by
  obtain ⟨k, hk1, hk2⟩ := exists_iterate_mem_window hW ha0 haN
  exact coal_trans (coal_iterate a k) (hwin ((h^[k]) a) hk1 hk2)

/-! ### 2. Two-Phase Frontier Certificate Replay (`certOk`) and Soundness (`coal_below_of_cert`) -/

/-- Inserts `y` into a sorted duplicate-free pending list `pend : List ℕ` (`arXiv:2609.22298v1`,
Section 3, line 92). -/
@[expose]
def insertPend (y : ℕ) : List ℕ → List ℕ
  | [] => [y]
  | x :: xs =>
    if y < x then y :: x :: xs
    else if y == x then x :: xs
    else x :: insertPend y xs

/-- The inserted element `y` always belongs to `insertPend y pend`. -/
theorem mem_insertPend_self (y : ℕ) (pend : List ℕ) :
    y ∈ insertPend y pend := by
  induction pend with
  | nil => simp [insertPend]
  | cons x xs ih =>
    simp only [insertPend]
    split_ifs with hlt heq
    · simp
    · have hyx : y = x := Nat.eq_of_beq_eq_true heq
      simp [hyx]
    · exact List.mem_cons_of_mem x ih

/-- Existing members of `pend` remain in `insertPend y pend`. -/
theorem mem_insertPend_of_mem (y : ℕ) {z : ℕ} {pend : List ℕ} (hz : z ∈ pend) :
    z ∈ insertPend y pend := by
  induction pend with
  | nil => contradiction
  | cons x xs ih =>
    simp only [insertPend]
    rcases List.mem_cons.mp hz with rfl | hxs
    · split_ifs with hlt heq
      · exact List.mem_cons_of_mem y List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_self
    · split_ifs with hlt heq
      · exact List.mem_cons_of_mem y (List.mem_cons_of_mem x hxs)
      · exact List.mem_cons_of_mem x hxs
      · exact List.mem_cons_of_mem x (ih hxs)

/-- Complete membership characterization for `insertPend y pend`. -/
@[simp]
theorem mem_insertPend {y z : ℕ} {pend : List ℕ} :
    z ∈ insertPend y pend ↔ z = y ∨ z ∈ pend := by
  constructor
  · intro hz
    induction pend with
    | nil =>
      simp only [insertPend, List.mem_singleton] at hz
      exact Or.inl hz
    | cons x xs ih =>
      simp only [insertPend] at hz
      split_ifs at hz with hlt heq
      · rcases List.mem_cons.mp hz with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr hrest
      · exact Or.inr hz
      · rcases List.mem_cons.mp hz with rfl | hrest
        · exact Or.inr List.mem_cons_self
        · rcases ih hrest with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem x hmem)
  · rintro (rfl | hz)
    · exact mem_insertPend_self z pend
    · exact mem_insertPend_of_mem y hz

/-- Window-phase certificate replay (`arXiv:2609.22298v1`, Section 3, line 92): walks the listed
window pairs `(m, d) ∈ win` starting at expected integer `cur`, checks `m == cur`, inserts
`m + d` into `pend` if `N ≤ m + d`, and advances to `cur + 1`. -/
@[expose]
def winPend (N cur : ℕ) : List (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | [], pend => some pend
  | (m, d) :: rest, pend =>
    if m == cur then
      let nxt := m + d
      let pend' := if N ≤ nxt then insertPend nxt pend else pend
      winPend N (cur + 1) rest pend'
    else
      none

/-- Above-phase certificate replay (`arXiv:2609.22298v1`, Section 3, line 92): at each listed node
`(x, d) ∈ above`, verifies that `pend` is non-empty with head `x`, removes `x`, and inserts
`x + d` into the remaining pending list. -/
@[expose]
def abovePend : List (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | [], pend => some pend
  | (x, d) :: rest, pend =>
    match pend with
    | [] => none
    | head :: tail =>
      if x == head then
        abovePend rest (insertPend (x + d) tail)
      else
        none

/-- Two-phase frontier certificate checker `certOk` (`arXiv:2609.22298v1`, Section 3, line 92):
verifies that `win` has length `W`, runs `winPend N (N - W) win []`, runs `abovePend above`, and
checks that the final pending list is `[t]`. -/
@[expose]
def certOk (N W t : ℕ) (win above : List (ℕ × ℕ)) : Bool :=
  (win.length == W) &&
    match winPend N (N - W) win [] with
    | none => false
    | some pend₁ =>
      match abovePend above pend₁ with
      | some [t'] => t' == t
      | _ => false

/-- **Above-phase invariant (`arXiv:2609.22298v1`, proof of Theorem 3.1, `abovePend_sound`)**:
if `abovePend above pend = some pend'`, every pair `(x, d) ∈ above` has `d = tau x`, and every
integer in `pend'` coalesces with `t`, then every integer in `pend` coalesces with `t`. -/
theorem abovePend_sound {above : List (ℕ × ℕ)} {pend pend' : List ℕ} {t : ℕ}
    (habove : ∀ p ∈ above, p.2 = tau p.1)
    (hrun : abovePend above pend = some pend')
    (hfinal : ∀ z ∈ pend', Coal z t) :
    ∀ z ∈ pend, Coal z t := by
  induction above generalizing pend with
  | nil =>
    simp only [abovePend, Option.some.injEq] at hrun
    subst hrun
    exact hfinal
  | cons hd tl ih =>
    rcases hd with ⟨x, d⟩
    cases pend with
    | nil =>
      simp [abovePend] at hrun
    | cons head tail =>
      dsimp only [abovePend] at hrun
      by_cases hxeq : (x == head) = true
      · simp only [hxeq, ↓reduceIte] at hrun
        have hx : x = head := Nat.eq_of_beq_eq_true hxeq
        subst hx
        have hd_tau : d = tau x := habove (x, d) List.mem_cons_self
        have hstep : ∀ z ∈ insertPend (x + d) tail, Coal z t :=
          ih (fun p hp => habove p (List.mem_cons_of_mem (x, d) hp)) hrun
        intro z hz
        rcases List.mem_cons.mp hz with rfl | htail
        · have hmem : h z ∈ insertPend (z + d) tail := by
            rw [h_eq_add_tau, ← hd_tau]
            exact mem_insertPend_self (z + d) tail
          exact coal_trans (coal_h z) (hstep (h z) hmem)
        · exact hstep z (mem_insertPend_of_mem (x + d) htail)
      · simp [hxeq] at hrun

/-- If `winPend N cur win pend = some pend'`, then every element already in `pend` remains in
`pend'`. -/
private theorem winPend_sub {N cur : ℕ} {win : List (ℕ × ℕ)} {pend pend' : List ℕ}
    (hrun : winPend N cur win pend = some pend') :
    ∀ z ∈ pend, z ∈ pend' := by
  induction win generalizing cur pend with
  | nil =>
    simp only [winPend, Option.some.injEq] at hrun
    subst hrun
    exact fun _ hz => hz
  | cons hd tl ih =>
    rcases hd with ⟨m, d⟩
    dsimp only [winPend] at hrun
    by_cases hmeq : (m == cur) = true
    · simp only [hmeq, ↓reduceIte] at hrun
      intro z hz
      apply ih hrun
      split_ifs
      · exact mem_insertPend_of_mem (m + d) hz
      · exact hz
    · simp [hmeq] at hrun

/-- **Window-phase invariant (`arXiv:2609.22298v1`, proof of Theorem 3.1, `winPend_sound`)**:
if `winPend N cur win pend = some pend'`, `0 < cur`, `cur + win.length = N`, every `(m, d) ∈ win`
has `d = tau m`, and every element of `pend'` coalesces with `t`, then every integer
$m \in [\mathrm{cur}, N)$ coalesces with `t`. -/
theorem winPend_sound {N cur : ℕ} {win : List (ℕ × ℕ)} {pend pend' : List ℕ} {t : ℕ}
    (hcur : 0 < cur)
    (hlen : cur + win.length = N)
    (hwin : ∀ p ∈ win, p.2 = tau p.1)
    (hrun : winPend N cur win pend = some pend')
    (hpend' : ∀ z ∈ pend', Coal z t) :
    ∀ m : ℕ, cur ≤ m → m < N → Coal m t := by
  induction win generalizing cur pend with
  | nil =>
    simp only [List.length_nil, add_zero] at hlen
    intro m hm1 hm2
    omega
  | cons hd tl ih =>
    rcases hd with ⟨m₀, d⟩
    dsimp only [winPend] at hrun
    by_cases hmeq : (m₀ == cur) = true
    · simp only [hmeq, ↓reduceIte] at hrun
      have hm₀ : m₀ = cur := Nat.eq_of_beq_eq_true hmeq
      subst hm₀
      have hd_tau : d = tau m₀ := hwin (m₀, d) List.mem_cons_self
      have hlen' : (m₀ + 1) + tl.length = N := by
        simp only [List.length_cons] at hlen
        omega
      have htl : ∀ m : ℕ, m₀ + 1 ≤ m → m < N → Coal m t :=
        ih (by omega) hlen' (fun p hp => hwin p (List.mem_cons_of_mem (m₀, d) hp)) hrun
      intro m hm1 hm2
      rcases eq_or_lt_of_le hm1 with rfl | hgt
      · have hhm : h m₀ = m₀ + d := by
          rw [h_eq_add_tau, hd_tau]
        by_cases hcross : N ≤ m₀ + d
        · have hmem_pend' : m₀ + d ∈ pend' := by
            apply winPend_sub hrun
            simp only [hcross, ↓reduceIte]
            exact mem_insertPend_self (m₀ + d) pend
          rw [← hhm] at hmem_pend'
          exact coal_trans (coal_h m₀) (hpend' (h m₀) hmem_pend')
        · push Not at hcross
          have hd_pos : 0 < d := by
            rw [hd_tau]
            exact tau_pos hcur
          have hhm_coal : Coal (h m₀) t := by
            rw [hhm]
            exact htl (m₀ + d) (by omega) hcross
          exact coal_trans (coal_h m₀) hhm_coal
      · exact htl m hgt hm2
    · simp [hmeq] at hrun

/-- **Theorem 3.1 (`\label{thm:cert}`, `coal_below_of_cert`)**: Let $4N \le W^2$ and $W < N$.
If the listed $\tau$ values for the window and for the nodes above are correct and the replay
`certOk N W t win above` passes, then $a \sim b$ for all $0 < a, b < N$. -/
theorem coal_below_of_cert {N W t : ℕ} {win above : List (ℕ × ℕ)}
    (hW : 4 * N ≤ W ^ 2) (hWN : W < N)
    (hwin : ∀ p ∈ win, p.2 = tau p.1)
    (habove : ∀ p ∈ above, p.2 = tau p.1)
    (hok : certOk N W t win above = true)
    {a b : ℕ} (ha0 : 0 < a) (haN : a < N) (hb0 : 0 < b) (hbN : b < N) :
    Coal a b := by
  simp only [certOk, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hlen, hreplay⟩
  cases hwin_run : winPend N (N - W) win [] with
  | none =>
    rw [hwin_run] at hreplay
    simp at hreplay
  | some pend₁ =>
    rw [hwin_run] at hreplay
    dsimp only at hreplay
    cases habove_run : abovePend above pend₁ with
    | none =>
      rw [habove_run] at hreplay
      simp at hreplay
    | some pend₂ =>
      rw [habove_run] at hreplay
      cases pend₂ with
      | nil => simp at hreplay
      | cons t' rest =>
        cases rest with
        | nil =>
          simp only [beq_iff_eq] at hreplay
          subst hreplay
          have hpend₁ : ∀ z ∈ pend₁, Coal z t' := by
            refine abovePend_sound habove habove_run ?_
            intro z hz
            simp only [List.mem_singleton] at hz
            subst hz
            exact coal_refl z
          have hwindow_all : ∀ m : ℕ, N - W ≤ m → m < N → Coal m t' := by
            refine winPend_sound (by omega) (by omega) hwin hwin_run hpend₁
          have ha_t : Coal a t' := coal_of_window hW hwindow_all ha0 haN
          have hb_t : Coal b t' := coal_of_window hW hwindow_all hb0 hbN
          exact coal_trans ha_t (coal_symm hb_t)
        | cons _ _ => simp at hreplay

/-! ### 3. Factorization Certificate for $\tau(n)$ (`tau_of_pairs`) -/

/-- If a prime $p$ is strictly greater than every first coordinate in `ps` and every first
coordinate in `ps` is prime, then $p^e$ is coprime to $\prod_{(q, f) \in \mathrm{ps}} q^f$. -/
private theorem coprime_pow_prod_of_gt {p e : ℕ} {ps : List (ℕ × ℕ)}
    (hp : p.Prime)
    (hgt : ∀ qf ∈ ps, qf.1 < p)
    (hprime : ∀ qf ∈ ps, Nat.Prime qf.1) :
    Nat.Coprime (p ^ e) (ps.map (fun qf : ℕ × ℕ => qf.1 ^ qf.2)).prod := by
  induction ps with
  | nil => simp
  | cons qf tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hq_prime : qf.1.Prime := hprime qf List.mem_cons_self
    have hqp_lt : qf.1 < p := hgt qf List.mem_cons_self
    have hcop_pq : Nat.Coprime p qf.1 :=
      (Nat.coprime_primes hp hq_prime).mpr (ne_of_gt hqp_lt)
    have hcop_pow : Nat.Coprime (p ^ e) (qf.1 ^ qf.2) :=
      (hcop_pq.pow_left e).pow_right qf.2
    exact hcop_pow.mul_right
      (ih (fun r hr => hgt r (List.mem_cons_of_mem qf hr))
          (fun r hr => hprime r (List.mem_cons_of_mem qf hr)))

/-- **Factorization certificate for $\tau(n)$ (`arXiv:2609.22298v1`, Section 3, line 103,
`tau_of_pairs`)**: A list `ps : List (ℕ × ℕ)` of prime-exponent pairs $(p, e)$ with strictly
decreasing prime heads satisfies
$\tau\left(\prod_{(p, e) \in \mathrm{ps}} p^e\right) = \prod_{(p, e) \in \mathrm{ps}} (e + 1)$. -/
theorem tau_of_pairs {ps : List (ℕ × ℕ)}
    (hsort : ps.Pairwise (fun a b => b.1 < a.1))
    (hprime : ∀ p ∈ ps, Nat.Prime p.1) :
    ((ps.map (fun p : ℕ × ℕ => p.1 ^ p.2)).prod).divisors.card =
      (ps.map (fun p : ℕ × ℕ => p.2 + 1)).prod := by
  induction ps with
  | nil => simp
  | cons pe tl ih =>
    rcases pe with ⟨p, e⟩
    rw [List.pairwise_cons] at hsort
    rcases hsort with ⟨hgt, hsort_tl⟩
    have hp : p.Prime := hprime (p, e) List.mem_cons_self
    have hprime_tl : ∀ qf ∈ tl, Nat.Prime qf.1 :=
      fun qf hqf => hprime qf (List.mem_cons_of_mem (p, e) hqf)
    have hcop : Nat.Coprime (p ^ e) (tl.map (fun qf : ℕ × ℕ => qf.1 ^ qf.2)).prod :=
      coprime_pow_prod_of_gt hp hgt hprime_tl
    simp only [List.map_cons, List.prod_cons]
    rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map,
      Finset.card_range, ih hsort_tl hprime_tl]

/-- Version of `tau_of_pairs` stated directly for `tau n` when
`(ps.map (fun p => p.1 ^ p.2)).prod = n`. -/
theorem tau_eq_of_pairs {n : ℕ} {ps : List (ℕ × ℕ)}
    (hsort : ps.Pairwise (fun a b => b.1 < a.1))
    (hprime : ∀ p ∈ ps, Nat.Prime p.1)
    (hprod : (ps.map (fun p : ℕ × ℕ => p.1 ^ p.2)).prod = n) :
    tau n = (ps.map (fun p : ℕ × ℕ => p.2 + 1)).prod := by
  rw [← hprod, tau_def]
  exact tau_of_pairs hsort hprime

end Papers.arxiv_2609_22298
