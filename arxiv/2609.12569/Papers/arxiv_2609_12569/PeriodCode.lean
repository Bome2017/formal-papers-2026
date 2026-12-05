module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12569.PeriodicTilings

/-!
# Binary/Ternary Period Coding and Combinatorial Period Collapse (`arXiv:2609.12569`)

Combinatorial bijections explaining the factor $3 \cdot 2^{k-2}$ in the period-collapse theorem
for endpoint-periodic RM-tilings $\mathcal{T}_n^{(k)}$, corresponding to Sections 5.3–5.5 of
`main.tex` (`arXiv:2609.12569`).

Away from resets, the maximum admissible tile length grows by one ($L_k(n) = L_k(n-1) + 1$),
giving an explicit binary bijection $\mathcal{T}_n^{(k)} \simeq \mathcal{T}_{n-1}^{(k)} \times
\{0, 1\}$ (`0` appends a tile of length $1$; `1` extends the final tile by $1$). Across a reset
where $L_k(m+1) = 2$, combining the reset step with the preceding step yields a ternary bijection
$\mathcal{T}_{m+1}^{(k)} \simeq \mathcal{T}_{m-1}^{(k)} \times \{0, 1, 2\}$ for $m \ge 2$ and
$(m + 2) \bmod k = 0$. Chaining one ternary reset transition with $k - 2$ binary transitions across
any complete period $\{n+1, \dots, n+k\}$ for $n \ge k - 1$ gives
$\mathcal{T}_{n+k}^{(k)} \simeq \mathcal{T}_n^{(k)} \times \{0, 1, 2\} \times \{0, 1\}^{k-2}$ and
recovers the period-collapse identity $R_{n+k}^{(k)} = 3 \cdot 2^{k-2} R_n^{(k)}$ combinatorially.

## Main declarations

* `RotatingMemoryFib.RMTiling.extendLast`, `RotatingMemoryFib.RMTiling.extendLast_def`,
  `RotatingMemoryFib.RMTiling.lastLen_extendLast`, `RotatingMemoryFib.RMTiling.shortenLast`,
  `RotatingMemoryFib.RMTiling.shortenLast_def`, `RotatingMemoryFib.RMTiling.lastLen_shortenLast`,
  `RotatingMemoryFib.RMTiling.extendLast_shortenLast`,
  `RotatingMemoryFib.RMTiling.shortenLast_extendLast`: lengthening and shortening the final tile at
  non-reset endpoints.
* `RotatingMemoryFib.rmTilingBinaryEquiv`, `RotatingMemoryFib.rmTilingBinaryEquiv_def`,
  `RotatingMemoryFib.rmTilingBinaryEquiv_apply_of_lastLen_eq_one`,
  `RotatingMemoryFib.rmTilingBinaryEquiv_apply_of_two_le_lastLen`,
  `RotatingMemoryFib.rmTilingBinaryEquiv_symm_apply_zero`,
  `RotatingMemoryFib.rmTilingBinaryEquiv_symm_apply_one`,
  `RotatingMemoryFib.card_rmTiling_eq_two_mul`: binary doubling bijection at non-reset endpoints
  and cardinality consequence $T_n^{(k)} = 2 T_{n-1}^{(k)}$.
* `RotatingMemoryFib.ternary_reset_counterexample_two_one`,
  `RotatingMemoryFib.ternary_reset_counterexample_four_three`,
  `RotatingMemoryFib.ternary_reset_counterexample_three_one`: counterexamples to the unshifted
  congruence condition and missing lower bound in the ternary reset statement.
* `RotatingMemoryFib.mod_add_one_ne_zero_of_mod_add_two`,
  `RotatingMemoryFib.rmTilingTernaryEquiv`, `RotatingMemoryFib.rmTilingTernaryEquiv_def`,
  `RotatingMemoryFib.rmTilingTernaryEquiv_apply_of_lastLen_eq_two`,
  `RotatingMemoryFib.rmTilingTernaryEquiv_apply_of_lastLen_eq_one`,
  `RotatingMemoryFib.rmTilingTernaryEquiv_symm_apply_zero`,
  `RotatingMemoryFib.rmTilingTernaryEquiv_symm_apply_succ`,
  `RotatingMemoryFib.card_rmTiling_ternary_of_mod_add_two`,
  `RotatingMemoryFib.card_rmTiling_ternary_of_mod_add_one`: sharp ternary reset bijection and
  its cardinality identities.
* `RotatingMemoryFib.rmTilingIterBinaryEquiv`, `RotatingMemoryFib.rmTilingIterBinaryEquiv_zero`,
  `RotatingMemoryFib.rmTilingIterBinaryEquiv_symm_zero`,
  `RotatingMemoryFib.rmTilingIterBinaryEquiv_succ_apply`,
  `RotatingMemoryFib.card_rmTiling_add_eq_two_pow_mul`: iterated binary coding across consecutive
  non-reset steps.
* `RotatingMemoryFib.two_le_of_sub_one_le_of_mod_add_two_eq_zero`,
  `RotatingMemoryFib.mod_add_step_ne_zero_of_mod_add_two_eq_zero`,
  `RotatingMemoryFib.mod_add_left_ne_zero_of_mod_add_two_ne_zero`,
  `RotatingMemoryFib.mod_add_mid_eq_zero_of_mod_add_two_ne_zero`,
  `RotatingMemoryFib.mod_add_right_ne_zero_of_mod_add_two_ne_zero`,
  `RotatingMemoryFib.rmTilingPeriodEquiv`, `RotatingMemoryFib.rmTilingPeriodEquiv_of_mod_eq_zero`,
  `RotatingMemoryFib.rmTilingPeriodEquiv_of_mod_ne_zero`,
  `RotatingMemoryFib.rmTilingPeriodEquiv_def`, `RotatingMemoryFib.card_rmTiling_add_period`,
  `RotatingMemoryFib.rotatingMemoryFib_add_period_of_period_code`: complete-period bijection
  $\mathcal{T}_{n+k}^{(k)} \simeq \mathcal{T}_n^{(k)} \times \{0, 1, 2\} \times \{0, 1\}^{k-2}$
  and combinatorial recovery of the period-collapse theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Sections 5.3–5.5):
* Theorem `\label{thm:binary-bijection}` (Section 5.3): `RotatingMemoryFib.rmTilingBinaryEquiv`,
  `RotatingMemoryFib.card_rmTiling_eq_two_mul`.
* Proposition `\label{prop:ternary-reset}` (Section 5.4):
  `RotatingMemoryFib.ternary_reset_counterexample_two_one`,
  `RotatingMemoryFib.ternary_reset_counterexample_four_three`,
  `RotatingMemoryFib.ternary_reset_counterexample_three_one`,
  `RotatingMemoryFib.rmTilingTernaryEquiv`,
  `RotatingMemoryFib.card_rmTiling_ternary_of_mod_add_two`,
  `RotatingMemoryFib.card_rmTiling_ternary_of_mod_add_one`.
* Theorem `\label{thm:period-code}` (Section 5.5):
  `RotatingMemoryFib.rmTilingIterBinaryEquiv`, `RotatingMemoryFib.rmTilingPeriodEquiv`,
  `RotatingMemoryFib.card_rmTiling_add_period`,
  `RotatingMemoryFib.rotatingMemoryFib_add_period_of_period_code`.

-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

/-! ### Binary Extension and Shortening at Non-Reset Endpoints -/

section BinaryBijection

private theorem rmTiling_dropLast_of_eq_cast_appendLast {k m₁ m₂ j : ℕ}
    (hm : m₁ + j = m₂) (a : RMTiling k m₁) (b : RMTiling k m₂)
    (hj1 : 1 ≤ j) (hj2 : j ≤ endpointMaxLen k (m₁ + j))
    (hab : RMTiling.cast hm (a.appendLast (j := j) hj1 hj2) = b)
    (hb1 : 1 ≤ m₂) :
    RMTiling.cast
        (by
          have hlen := RMTiling.lastLen_cast hm (a.appendLast (j := j) hj1 hj2) (by omega) hb1
          rw [RMTiling.lastLen_appendLast, hab] at hlen
          rw [hlen]
          exact (congrArg (fun x ↦ x - j) hm.symm).trans (Nat.add_sub_cancel m₁ j))
        (b.dropLast hb1) =
      a := by
  subst hm
  rw [RMTiling.cast_rfl] at hab
  subst hab
  exact RMTiling.dropLast_appendLast a hj1 hj2

private theorem rmTiling_cast_appendLast_cast {k m₁ m₂ j₁ j₂ n : ℕ}
    (hm : m₁ = m₂) (hj : j₁ = j₂) (hn : m₂ + j₂ = n)
    (t : RMTiling k m₁)
    (h1 : 1 ≤ j₁) (h2 : j₁ ≤ endpointMaxLen k (m₁ + j₁))
    (h1' : 1 ≤ j₂) (h2' : j₂ ≤ endpointMaxLen k (m₂ + j₂)) :
    RMTiling.cast hn ((RMTiling.cast hm t).appendLast (j := j₂) h1' h2') =
      RMTiling.cast (by rw [hm, hj, hn]) (t.appendLast (j := j₁) h1 h2) := by
  subst hm
  subst hj
  subst hn
  simp

private theorem rmTiling_appendLast_congr {k m₁ m₂ j₁ j₂ n : ℕ}
    (hm : m₁ = m₂) (hj : j₁ = j₂) (hn : m₁ + j₁ = n)
    (a : RMTiling k m₁) (b : RMTiling k m₂) (hab : RMTiling.cast hm a = b)
    (h1 : 1 ≤ j₁) (h2 : j₁ ≤ endpointMaxLen k (m₁ + j₁))
    (h1' : 1 ≤ j₂) (h2' : j₂ ≤ endpointMaxLen k (m₂ + j₂)) :
    RMTiling.cast hn (a.appendLast (j := j₁) h1 h2) =
      RMTiling.cast (by rw [← hm, ← hj, hn]) (b.appendLast (j := j₂) h1' h2') := by
  subst hm
  subst hj
  subst hn
  rw [RMTiling.cast_rfl] at hab
  subst hab
  simp

namespace RMTiling

/-- Extend the final tile of `u : RMTiling k (n - 1)` by `1` unit at a non-reset endpoint `n ≥ 2`
with `(n + 1) % k ≠ 0`. -/
def extendLast {k n : ℕ} (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (u : RMTiling k (n - 1)) : RMTiling k n :=
  RMTiling.cast (by have := u.lastLen_le (by omega); omega)
    ((u.dropLast (by omega)).appendLast (j := u.lastLen (by omega) + 1) (by omega) (by
      have hle := u.lastLen_le (by omega)
      have hmax := u.lastLen_le_endpointMaxLen (by omega)
      rw [show n - 1 - u.lastLen (by omega) + (u.lastLen (by omega) + 1) = n by omega,
        endpointMaxLen_eq_pred_add_one (by omega) hmod]
      exact Nat.succ_le_succ hmax))

/-- Explicit definition of `RMTiling.extendLast`. -/
theorem extendLast_def {k n : ℕ} (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (u : RMTiling k (n - 1)) :
    u.extendLast hn hmod =
      RMTiling.cast (by have := u.lastLen_le (by omega); omega)
        ((u.dropLast (by omega)).appendLast (j := u.lastLen (by omega) + 1) (by omega) (by
          have hle := u.lastLen_le (by omega)
          have hmax := u.lastLen_le_endpointMaxLen (by omega)
          rw [show n - 1 - u.lastLen (by omega) + (u.lastLen (by omega) + 1) = n by omega,
            endpointMaxLen_eq_pred_add_one (by omega) hmod]
          exact Nat.succ_le_succ hmax)) :=
  rfl

/-- Extending the final tile by `1` increases `lastLen` by `1`. -/
@[simp, grind =]
theorem lastLen_extendLast {k n : ℕ} (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (u : RMTiling k (n - 1)) :
    (u.extendLast hn hmod).lastLen (by omega) = u.lastLen (by omega) + 1 := by
  have hle := u.lastLen_le (by omega)
  rw [extendLast_def, RMTiling.lastLen_cast _ _ (by omega) (by omega), RMTiling.lastLen_appendLast]

/-- Shorten the final tile of `t : RMTiling k n` of length at least `2` by `1` unit at a non-reset
endpoint `n ≥ 2` with `(n + 1) % k ≠ 0`. -/
def shortenLast {k n : ℕ} (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (t : RMTiling k n) (hj : 2 ≤ t.lastLen (by omega)) : RMTiling k (n - 1) :=
  RMTiling.cast (by have := t.lastLen_le (by omega); omega)
    ((t.dropLast (by omega)).appendLast (j := t.lastLen (by omega) - 1) (by omega) (by
      have hle := t.lastLen_le (by omega)
      have hmax := t.lastLen_le_endpointMaxLen (by omega)
      rw [show n - t.lastLen (by omega) + (t.lastLen (by omega) - 1) = n - 1 by omega]
      rw [endpointMaxLen_eq_pred_add_one (by omega) hmod] at hmax
      omega))

/-- Explicit definition of `RMTiling.shortenLast`. -/
theorem shortenLast_def {k n : ℕ} (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (t : RMTiling k n) (hj : 2 ≤ t.lastLen (by omega)) :
    t.shortenLast hn hmod hj =
      RMTiling.cast (by have := t.lastLen_le (by omega); omega)
        ((t.dropLast (by omega)).appendLast (j := t.lastLen (by omega) - 1) (by omega) (by
          have hle := t.lastLen_le (by omega)
          have hmax := t.lastLen_le_endpointMaxLen (by omega)
          rw [show n - t.lastLen (by omega) + (t.lastLen (by omega) - 1) = n - 1 by omega]
          rw [endpointMaxLen_eq_pred_add_one (by omega) hmod] at hmax
          omega)) :=
  rfl

/-- Shortening the final tile by `1` decreases `lastLen` by `1`. -/
@[simp, grind =]
theorem lastLen_shortenLast {k n : ℕ} (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (t : RMTiling k n) (hj : 2 ≤ t.lastLen (by omega)) :
    (t.shortenLast hn hmod hj).lastLen (by omega) = t.lastLen (by omega) - 1 := by
  have hle := t.lastLen_le (by omega)
  rw [shortenLast_def, RMTiling.lastLen_cast _ _ (by omega) (by omega), RMTiling.lastLen_appendLast]

/-- Extending after shortening the final tile recovers the original tiling. -/
@[simp]
theorem extendLast_shortenLast {k n : ℕ} (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (t : RMTiling k n) (hj : 2 ≤ t.lastLen (by omega)) :
    (t.shortenLast hn hmod hj).extendLast hn hmod = t := by
  let u := t.shortenLast hn hmod hj
  have hlen_u : u.lastLen (by omega) = t.lastLen (by omega) - 1 :=
    lastLen_shortenLast hn hmod t hj
  have hle_t : t.lastLen (by omega) ≤ n := t.lastLen_le (by omega)
  have hdrop :
      RMTiling.cast (by rw [hlen_u]; omega) (u.dropLast (by omega)) = t.dropLast (by omega) :=
    rmTiling_dropLast_of_eq_cast_appendLast (by omega) (t.dropLast (by omega)) u (by omega)
      (by
        have hmax := t.lastLen_le_endpointMaxLen (by omega)
        rw [show n - t.lastLen (by omega) + (t.lastLen (by omega) - 1) = n - 1 by omega]
        rw [endpointMaxLen_eq_pred_add_one (by omega) hmod] at hmax
        omega)
      (shortenLast_def hn hmod t hj).symm (by omega)
  have hlen_succ : u.lastLen (by omega) + 1 = t.lastLen (by omega) := by omega
  have hbound :
      u.lastLen (by omega) + 1 ≤
        endpointMaxLen k (n - 1 - u.lastLen (by omega) + (u.lastLen (by omega) + 1)) := by
    have hle_u := u.lastLen_le (by omega)
    have hmax := u.lastLen_le_endpointMaxLen (by omega)
    rw [show n - 1 - u.lastLen (by omega) + (u.lastLen (by omega) + 1) = n by omega,
      endpointMaxLen_eq_pred_add_one (by omega) hmod]
    exact Nat.succ_le_succ hmax
  rw [extendLast_def]
  change
    RMTiling.cast _ ((u.dropLast (by omega)).appendLast (j := u.lastLen (by omega) + 1) _ _) = t
  refine (rmTiling_appendLast_congr (hm := by rw [hlen_u]; omega) (hj := hlen_succ)
    (hn := by rw [hlen_u]; omega) (a := u.dropLast (by omega)) (b := t.dropLast (by omega))
    hdrop (h1 := by omega) (h2 := hbound) (h1' := t.lastLen_pos (by omega))
    (h2' := by
      rw [Nat.sub_add_cancel hle_t]
      exact t.lastLen_le_endpointMaxLen (by omega))).trans ?_
  exact RMTiling.appendLast_dropLast t (by omega)

/-- Shortening after extending the final tile recovers the original tiling. -/
@[simp]
theorem shortenLast_extendLast {k n : ℕ} (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (u : RMTiling k (n - 1)) (hj : 2 ≤ (u.extendLast hn hmod).lastLen (by omega)) :
    (u.extendLast hn hmod).shortenLast hn hmod hj = u := by
  let t := u.extendLast hn hmod
  have hlen_t : t.lastLen (by omega) = u.lastLen (by omega) + 1 :=
    lastLen_extendLast hn hmod u
  have hle_u : u.lastLen (by omega) ≤ n - 1 := u.lastLen_le (by omega)
  have hdrop :
      RMTiling.cast (by rw [hlen_t]; omega) (t.dropLast (by omega)) = u.dropLast (by omega) :=
    rmTiling_dropLast_of_eq_cast_appendLast (by omega) (u.dropLast (by omega)) t (by omega)
      (by
        have hmax := u.lastLen_le_endpointMaxLen (by omega)
        rw [show n - 1 - u.lastLen (by omega) + (u.lastLen (by omega) + 1) = n by omega,
          endpointMaxLen_eq_pred_add_one (by omega) hmod]
        exact Nat.succ_le_succ hmax)
      (extendLast_def hn hmod u).symm (by omega)
  have h2t : 2 ≤ t.lastLen (by omega) := hj
  have hlen_pred : t.lastLen (by omega) - 1 = u.lastLen (by omega) := by omega
  have hbound :
      t.lastLen (by omega) - 1 ≤
        endpointMaxLen k (n - t.lastLen (by omega) + (t.lastLen (by omega) - 1)) := by
    have hle_t := t.lastLen_le (by omega)
    have hmax := t.lastLen_le_endpointMaxLen (by omega)
    rw [show n - t.lastLen (by omega) + (t.lastLen (by omega) - 1) = n - 1 by omega]
    rw [endpointMaxLen_eq_pred_add_one (by omega) hmod] at hmax
    omega
  rw [shortenLast_def]
  change
    RMTiling.cast _ ((t.dropLast (by omega)).appendLast (j := t.lastLen (by omega) - 1) _ _) = u
  refine (rmTiling_appendLast_congr (hm := by rw [hlen_t]; omega) (hj := hlen_pred)
    (hn := by rw [hlen_t]; omega) (a := t.dropLast (by omega)) (b := u.dropLast (by omega))
    hdrop (h1 := by omega) (h2 := hbound) (h1' := u.lastLen_pos (by omega))
    (h2' := by
      rw [Nat.sub_add_cancel hle_u]
      exact u.lastLen_le_endpointMaxLen (by omega))).trans ?_
  exact RMTiling.appendLast_dropLast u (by omega)

end RMTiling

private theorem endpointMaxLen_eq_pred_add_one_of_two_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hmod : (n + 1) % k ≠ 0) :
    endpointMaxLen k n = endpointMaxLen k (n - 1) + 1 := by
  have hk0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  have hlt : (n + 1) % k < k := Nat.mod_lt (n + 1) hk0
  have hpos : 1 ≤ (n + 1) % k := Nat.pos_of_ne_zero hmod
  have hdiv : k * ((n + 1) / k) + (n + 1) % k = n + 1 := Nat.div_add_mod (n + 1) k
  have hpred : (n - 1) + 1 = k * ((n + 1) / k) + ((n + 1) % k - 1) := by omega
  rw [endpointMaxLen_eq, endpointMaxLen_eq, hpred, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (by omega : (n + 1) % k - 1 < k)]
  omega

/-- Explicit binary bijection `RMTiling k n ≃ RMTiling k (n - 1) × Fin 2` for `k ≥ 2`, `n ≥ 2`,
and `(n + 1) % k ≠ 0`: bit `0` appends a length-`1` tile and bit `1` extends the final tile by
`1` unit. -/
def rmTilingBinaryEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0) :
    RMTiling k n ≃ RMTiling k (n - 1) × Fin 2 where
  toFun t :=
    if h : t.lastLen (by omega) = 1 then
      (RMTiling.cast (by omega) (t.dropLast (by omega)), 0)
    else
      (t.shortenLast hn hmod (by have := t.lastLen_pos (by omega); omega), 1)
  invFun
    | (u, 0) =>
      RMTiling.cast (by omega)
        (u.appendLast (j := 1) (by decide)
          (le_trans (by decide) (two_le_endpointMaxLen k (n - 1 + 1))))
    | (u, 1) => u.extendLast hn hmod
  left_inv t := by
    have hle := t.lastLen_le (by omega)
    dsimp only
    split_ifs with h
    · refine (rmTiling_cast_appendLast_cast (m₂ := n - 1) (j₁ := t.lastLen (by omega))
        (j₂ := 1) (n := n) (hm := by omega) (hj := h) (hn := by omega)
        (t := t.dropLast (by omega))
        (h1 := t.lastLen_pos (by omega))
        (h2 := by
          rw [Nat.sub_add_cancel hle]
          exact t.lastLen_le_endpointMaxLen (by omega))
        (h1' := by decide)
        (h2' := by
          rw [show n - 1 + 1 = n by omega,
            endpointMaxLen_eq_pred_add_one_of_two_le hk (by omega) hmod]
          exact Nat.le_add_left 1 _)).trans ?_
      exact RMTiling.appendLast_dropLast t (by omega)
    · exact RMTiling.extendLast_shortenLast hn hmod t _
  right_inv p := by
    rcases p with ⟨u, b⟩
    fin_cases b
    · have hlen :
          (RMTiling.cast (by omega : n - 1 + 1 = n)
              (u.appendLast (j := 1) (by decide)
                (le_trans (by decide) (two_le_endpointMaxLen k (n - 1 + 1))))).lastLen
              (by omega) = 1 := by
        rw [RMTiling.lastLen_cast (by omega) _ (by omega) (by omega), RMTiling.lastLen_appendLast]
      dsimp only
      rw [dite_eq_left hlen]
      refine Prod.ext ?_ rfl
      exact rmTiling_dropLast_of_eq_cast_appendLast (by omega) u _ (by decide)
        (le_trans (by decide) (two_le_endpointMaxLen k (n - 1 + 1))) rfl (by omega)
    · have hlen : 2 ≤ (u.extendLast hn hmod).lastLen (by omega) := by
        rw [RMTiling.lastLen_extendLast]
        have := u.lastLen_pos (by omega)
        omega
      have hne : (u.extendLast hn hmod).lastLen (by omega) ≠ 1 := by omega
      dsimp only
      rw [dite_eq_right hne]
      exact Prod.ext (RMTiling.shortenLast_extendLast hn hmod u hlen) rfl

/-- Explicit definition of `rmTilingBinaryEquiv`. -/
theorem rmTilingBinaryEquiv_def {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hmod : (n + 1) % k ≠ 0)
    (t : RMTiling k n) :
    rmTilingBinaryEquiv hk hn hmod t =
      if h : t.lastLen (by omega) = 1 then
        (RMTiling.cast (by omega) (t.dropLast (by omega)), 0)
      else
        (t.shortenLast hn hmod (by have := t.lastLen_pos (by omega); omega), 1) :=
  rfl

/-- Evaluation of `rmTilingBinaryEquiv` when the final tile has length `1`. -/
theorem rmTilingBinaryEquiv_apply_of_lastLen_eq_one {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hmod : (n + 1) % k ≠ 0) {t : RMTiling k n} (h : t.lastLen (by omega) = 1) :
    rmTilingBinaryEquiv hk hn hmod t =
      (RMTiling.cast (by omega) (t.dropLast (by omega)), 0) := by
  rw [rmTilingBinaryEquiv_def, dite_eq_left h]

/-- Evaluation of `rmTilingBinaryEquiv` when the final tile has length at least `2`. -/
theorem rmTilingBinaryEquiv_apply_of_two_le_lastLen {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hmod : (n + 1) % k ≠ 0) {t : RMTiling k n} (h : 2 ≤ t.lastLen (by omega)) :
    rmTilingBinaryEquiv hk hn hmod t = (t.shortenLast hn hmod h, 1) := by
  have hne : t.lastLen (by omega) ≠ 1 := by omega
  rw [rmTilingBinaryEquiv_def, dite_eq_right hne]

/-- Inverse evaluation of `rmTilingBinaryEquiv` at bit `0`: appends a tile of length `1`. -/
@[simp]
theorem rmTilingBinaryEquiv_symm_apply_zero {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hmod : (n + 1) % k ≠ 0) (u : RMTiling k (n - 1)) :
    (rmTilingBinaryEquiv hk hn hmod).symm (u, 0) =
      RMTiling.cast (by omega)
        (u.appendLast (j := 1) (by decide)
          (le_trans (by decide) (two_le_endpointMaxLen k (n - 1 + 1)))) :=
  rfl

/-- Inverse evaluation of `rmTilingBinaryEquiv` at bit `1`: extends the final tile by `1`. -/
@[simp]
theorem rmTilingBinaryEquiv_symm_apply_one {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hmod : (n + 1) % k ≠ 0) (u : RMTiling k (n - 1)) :
    (rmTilingBinaryEquiv hk hn hmod).symm (u, 1) = u.extendLast hn hmod :=
  rfl

/-- At non-reset endpoints (`k ≥ 2`, `n ≥ 2`, `(n + 1) % k ≠ 0`), the number of RM-tilings
doubles: `Fintype.card (RMTiling k n) = 2 * Fintype.card (RMTiling k (n - 1))`. -/
theorem card_rmTiling_eq_two_mul {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hmod : (n + 1) % k ≠ 0) :
    Fintype.card (RMTiling k n) = 2 * Fintype.card (RMTiling k (n - 1)) := by
  rw [Fintype.card_congr (rmTilingBinaryEquiv hk hn hmod), Fintype.card_prod, Fintype.card_fin,
    mul_comm]

end BinaryBijection

/-! ### Ternary Reset Transition, Counterexamples, and Repaired Bijection -/

section TernaryReset

/-- Counterexample at `k = 2, m = 1` under the unshifted congruence `(m + 1) % k = 0`:
`endpointMaxLen 2 2 = 3`, `|T_2^(2)| = 2`, and `|T_0^(2) × Fin 3| = 3`. -/
theorem ternary_reset_counterexample_two_one :
    (1 + 1) % 2 = 0 ∧ endpointMaxLen 2 2 = 3 ∧
      Fintype.card (RMTiling 2 2) = 2 ∧ Fintype.card (RMTiling 2 0 × Fin 3) = 3 := by
  refine ⟨by decide, by rw [endpointMaxLen_eq], ?_, ?_⟩
  · rw [card_rmTiling_eq_rotatingMemoryFib]
    have h := congrArg (fun l : List ℕ ↦ l[3]?) table_row_two
    simpa using h
  · simp

/-- Counterexample at `k = 4, m = 3` under the unshifted congruence `(m + 1) % k = 0`:
`endpointMaxLen 4 4 = 3`, `|T_4^(4)| = 6`, and `|T_3^(4)| + |T_2^(4)| = 5`. -/
theorem ternary_reset_counterexample_four_three :
    (3 + 1) % 4 = 0 ∧ endpointMaxLen 4 4 = 3 ∧
      Fintype.card (RMTiling 4 4) = 6 ∧
        Fintype.card (RMTiling 4 3) + Fintype.card (RMTiling 4 2) = 5 := by
  refine ⟨by decide, by rw [endpointMaxLen_eq], ?_, ?_⟩
  · rw [card_rmTiling_eq_rotatingMemoryFib]
    have h := congrArg (fun l : List ℕ ↦ l[5]?) table_row_four
    simpa using h
  · rw [card_rmTiling_eq_rotatingMemoryFib, card_rmTiling_eq_rotatingMemoryFib,
      rotatingMemoryFib_self_of_four_le (by decide),
      rotatingMemoryFib_initial_lt (by decide) (by decide) (by decide)]
    norm_num

/-- Counterexample at `k = 3, m = 1` showing that `2 ≤ m` is necessary even under `(m + 2) % k = 0`:
`(1 + 2) % 3 = 0` and `endpointMaxLen 3 2 = 2`, yet `|T_2^(3)| = 2` and
`|T_0^(3) × Fin 3| = 3`. -/
theorem ternary_reset_counterexample_three_one :
    (1 + 2) % 3 = 0 ∧ endpointMaxLen 3 2 = 2 ∧
      Fintype.card (RMTiling 3 2) = 2 ∧ Fintype.card (RMTiling 3 0 × Fin 3) = 3 := by
  refine ⟨by decide, by rw [endpointMaxLen_eq], ?_, ?_⟩
  · rw [card_rmTiling_eq_rotatingMemoryFib, rotatingMemoryFib_three_three]
  · simp

/-- For `k ≥ 2`, `(m + 2) % k = 0` implies `(m + 1) % k ≠ 0`. -/
theorem mod_add_one_ne_zero_of_mod_add_two {k m : ℕ} (hk : 2 ≤ k) (hmod : (m + 2) % k = 0) :
    (m + 1) % k ≠ 0 := by
  intro h0
  have hdvd1 : k ∣ m + 1 := Nat.dvd_of_mod_eq_zero h0
  have hdvd2 : k ∣ m + 2 := Nat.dvd_of_mod_eq_zero hmod
  have hdvd_one : k ∣ 1 := by
    have hsub : m + 2 - (m + 1) = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hdvd2 hdvd1
  have hle := Nat.le_of_dvd Nat.zero_lt_one hdvd_one
  omega

/-- Sharp ternary bijection across a reset: for `k ≥ 2`, `m ≥ 2`, and `(m + 2) % k = 0`,
`RMTiling k (m + 1) ≃ RMTiling k (m - 1) × Fin 3`. Symbol `0` corresponds to a final tile of
length `2`, while symbols `1` and `2` correspond to a final tile of length `1` combined with the
binary code at `m`. -/
def rmTilingTernaryEquiv {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmod : (m + 2) % k = 0) :
    RMTiling k (m + 1) ≃ RMTiling k (m - 1) × Fin 3 where
  toFun t :=
    if h : t.lastLen (by omega) = 2 then
      (RMTiling.cast (by omega) (t.dropLast (by omega)), 0)
    else
      let p :=
        rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)
          (RMTiling.cast (by
            have hpos := t.lastLen_pos (by omega)
            have hmax := t.lastLen_le_endpointMaxLen (by omega)
            rw [endpointMaxLen_succ_of_mod_eq_zero hmod] at hmax
            omega) (t.dropLast (by omega)))
      (p.1, p.2.succ)
  invFun
    | (v, 0) =>
      RMTiling.cast (by omega)
        (v.appendLast (j := 2) (by decide) (two_le_endpointMaxLen k (m - 1 + 2)))
    | (v, 1) =>
      ((rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)).symm
          (v, 0)).appendLast (j := 1) (by decide)
        (le_trans (by decide) (two_le_endpointMaxLen k (m + 1)))
    | (v, 2) =>
      ((rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)).symm
          (v, 1)).appendLast (j := 1) (by decide)
        (le_trans (by decide) (two_le_endpointMaxLen k (m + 1)))
  left_inv t := by
    have hpos := t.lastLen_pos (by omega)
    have hmax := t.lastLen_le_endpointMaxLen (by omega)
    rw [endpointMaxLen_succ_of_mod_eq_zero hmod] at hmax
    have hle := t.lastLen_le (by omega)
    dsimp only
    split_ifs with h
    · refine (rmTiling_cast_appendLast_cast (m₂ := m - 1) (j₁ := t.lastLen (by omega))
        (j₂ := 2) (n := m + 1) (hm := by omega) (hj := h) (hn := by omega)
        (t := t.dropLast (by omega))
        (h1 := hpos)
        (h2 := by
          rw [Nat.sub_add_cancel hle]
          exact t.lastLen_le_endpointMaxLen (by omega))
        (h1' := by decide) (h2' := two_le_endpointMaxLen k (m - 1 + 2))).trans ?_
      exact RMTiling.appendLast_dropLast t (by omega)
    · have h1 : t.lastLen (by omega) = 1 := by omega
      let e := rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)
      let u := RMTiling.cast (by omega : m + 1 - t.lastLen (by omega) = m) (t.dropLast (by omega))
      rcases hx : e u with ⟨v, b⟩
      have hu : e.symm (v, b) = u := (Equiv.symm_apply_eq e).mpr hx.symm
      have happ :
          u.appendLast (j := 1) (by decide)
              (le_trans (by decide) (two_le_endpointMaxLen k (m + 1))) = t :=
        (rmTiling_cast_appendLast_cast (m₂ := m) (j₁ := t.lastLen (by omega))
          (j₂ := 1) (n := m + 1) (hm := by omega) (hj := h1) (hn := rfl)
          (t := t.dropLast (by omega)) (h1 := hpos)
          (h2 := by rw [Nat.sub_add_cancel hle]; exact t.lastLen_le_endpointMaxLen (by omega))
          (h1' := by decide)
          (h2' := le_trans (by decide) (two_le_endpointMaxLen k (m + 1)))).trans
          (RMTiling.appendLast_dropLast t (by omega))
      rcases b with ⟨_ | _ | b, hb⟩
      · have hb0 : (⟨0, hb⟩ : Fin 2) = 0 := rfl
        have hs : (⟨0, hb⟩ : Fin 2).succ = 1 := rfl
        rw [hb0] at hu
        rw [hs]
        dsimp only
        rwa [hu]
      · have hb1 : (⟨0 + 1, hb⟩ : Fin 2) = 1 := rfl
        have hs : (⟨0 + 1, hb⟩ : Fin 2).succ = 2 := rfl
        rw [hb1] at hu
        rw [hs]
        dsimp only
        rwa [hu]
      · omega
  right_inv p := by
    rcases p with ⟨v, c⟩
    fin_cases c
    · have hlen :
          (RMTiling.cast (by omega : m - 1 + 2 = m + 1)
              (v.appendLast (j := 2) (by decide)
                (two_le_endpointMaxLen k (m - 1 + 2)))).lastLen (by omega) = 2 := by
        rw [RMTiling.lastLen_cast (by omega) _ (by omega) (by omega), RMTiling.lastLen_appendLast]
      dsimp only
      rw [dite_eq_left hlen]
      refine Prod.ext ?_ rfl
      exact rmTiling_dropLast_of_eq_cast_appendLast (by omega) v _ (by decide)
        (two_le_endpointMaxLen k (m - 1 + 2)) rfl (by omega)
    · have hlen :
          (((rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)).symm
                (v, 0)).appendLast (j := 1) (by decide)
              (le_trans (by decide) (two_le_endpointMaxLen k (m + 1)))).lastLen
              (by omega) = 1 :=
        RMTiling.lastLen_appendLast _ _ _
      have hne :
          (((rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)).symm
                (v, 0)).appendLast (j := 1) (by decide)
              (le_trans (by decide) (two_le_endpointMaxLen k (m + 1)))).lastLen
              (by omega) ≠ 2 := by
        omega
      dsimp only
      rw [dite_eq_right hne, RMTiling.dropLast_appendLast, Equiv.apply_symm_apply]
      rfl
    · have hlen :
          (((rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)).symm
                (v, 1)).appendLast (j := 1) (by decide)
              (le_trans (by decide) (two_le_endpointMaxLen k (m + 1)))).lastLen
              (by omega) = 1 :=
        RMTiling.lastLen_appendLast _ _ _
      have hne :
          (((rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)).symm
                (v, 1)).appendLast (j := 1) (by decide)
              (le_trans (by decide) (two_le_endpointMaxLen k (m + 1)))).lastLen
              (by omega) ≠ 2 := by
        omega
      dsimp only
      rw [dite_eq_right hne, RMTiling.dropLast_appendLast, Equiv.apply_symm_apply]
      rfl

/-- Explicit definition of `rmTilingTernaryEquiv`. -/
theorem rmTilingTernaryEquiv_def {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmod : (m + 2) % k = 0)
    (t : RMTiling k (m + 1)) :
    rmTilingTernaryEquiv hk hm hmod t =
      if h : t.lastLen (by omega) = 2 then
        (RMTiling.cast (by omega) (t.dropLast (by omega)), 0)
      else
        let p :=
          rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)
            (RMTiling.cast (by
              have hpos := t.lastLen_pos (by omega)
              have hmax := t.lastLen_le_endpointMaxLen (by omega)
              rw [endpointMaxLen_succ_of_mod_eq_zero hmod] at hmax
              omega) (t.dropLast (by omega)))
        (p.1, p.2.succ) :=
  rfl

/-- Evaluation of `rmTilingTernaryEquiv` when the final tile has length `2`. -/
theorem rmTilingTernaryEquiv_apply_of_lastLen_eq_two {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hmod : (m + 2) % k = 0) {t : RMTiling k (m + 1)} (h : t.lastLen (by omega) = 2) :
    rmTilingTernaryEquiv hk hm hmod t =
      (RMTiling.cast (by omega) (t.dropLast (by omega)), 0) := by
  rw [rmTilingTernaryEquiv_def, dite_eq_left h]

/-- Evaluation of `rmTilingTernaryEquiv` when the final tile has length `1`. -/
theorem rmTilingTernaryEquiv_apply_of_lastLen_eq_one {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hmod : (m + 2) % k = 0) {t : RMTiling k (m + 1)} (h : t.lastLen (by omega) = 1) :
    rmTilingTernaryEquiv hk hm hmod t =
      let p :=
        rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)
          (RMTiling.cast (by omega) (t.dropLast (by omega)))
      (p.1, p.2.succ) := by
  have hne : t.lastLen (by omega) ≠ 2 := by omega
  rw [rmTilingTernaryEquiv_def, dite_eq_right hne]

/-- Inverse evaluation of `rmTilingTernaryEquiv` at symbol `0`: appends a tile of length `2`. -/
@[simp]
theorem rmTilingTernaryEquiv_symm_apply_zero {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hmod : (m + 2) % k = 0) (v : RMTiling k (m - 1)) :
    (rmTilingTernaryEquiv hk hm hmod).symm (v, 0) =
      RMTiling.cast (by omega)
        (v.appendLast (j := 2) (by decide) (two_le_endpointMaxLen k (m - 1 + 2))) :=
  rfl

/-- Inverse evaluation of `rmTilingTernaryEquiv` at symbol `b.succ` (`1` or `2`): applies the
inverse binary bijection at `m` and appends a tile of length `1`. -/
@[simp]
theorem rmTilingTernaryEquiv_symm_apply_succ {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hmod : (m + 2) % k = 0) (v : RMTiling k (m - 1)) (b : Fin 2) :
    (rmTilingTernaryEquiv hk hm hmod).symm (v, b.succ) =
      ((rmTilingBinaryEquiv hk hm (mod_add_one_ne_zero_of_mod_add_two hk hmod)).symm
          (v, b)).appendLast (j := 1) (by decide)
        (le_trans (by decide) (two_le_endpointMaxLen k (m + 1))) := by
  fin_cases b <;> rfl

/-- Cardinality consequence of the ternary reset bijection: for `k ≥ 2`, `m ≥ 2`, and
`(m + 2) % k = 0`, `Fintype.card (RMTiling k (m + 1)) = 3 * Fintype.card (RMTiling k (m - 1))`. -/
theorem card_rmTiling_ternary_of_mod_add_two {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hmod : (m + 2) % k = 0) :
    Fintype.card (RMTiling k (m + 1)) = 3 * Fintype.card (RMTiling k (m - 1)) := by
  rw [Fintype.card_congr (rmTilingTernaryEquiv hk hm hmod), Fintype.card_prod, Fintype.card_fin,
    mul_comm]

/-- Reindexed cardinality consequence at reset endpoint `m`: for `k ≥ 2`, `m ≥ 3`, and
`(m + 1) % k = 0`, `Fintype.card (RMTiling k m) = 3 * Fintype.card (RMTiling k (m - 2))`. -/
theorem card_rmTiling_ternary_of_mod_add_one {k m : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m)
    (hmod : (m + 1) % k = 0) :
    Fintype.card (RMTiling k m) = 3 * Fintype.card (RMTiling k (m - 2)) := by
  have hm1 : 2 ≤ m - 1 := by omega
  have hmod' : (m - 1 + 2) % k = 0 := by
    rw [show m - 1 + 2 = m + 1 by omega]
    exact hmod
  have hcard := card_rmTiling_ternary_of_mod_add_two hk hm1 hmod'
  rwa [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] at hcard

end TernaryReset

/-! ### Iterated Binary Coding and Complete-Period Bijection -/

section PeriodCode

/-- Iterated binary step bijection across `t` consecutive non-reset endpoints: for `k ≥ 2`,
`m ≥ 1`, and `(m + i + 1) % k ≠ 0` for all `1 ≤ i ≤ t`,
`RMTiling k (m + t) ≃ RMTiling k m × (Fin t → Fin 2)`. -/
def rmTilingIterBinaryEquiv {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∀ (t : ℕ), (∀ i, 1 ≤ i → i ≤ t → (m + i + 1) % k ≠ 0) →
      RMTiling k (m + t) ≃ RMTiling k m × (Fin t → Fin 2)
  | 0, _ =>
    { toFun := fun x ↦ (x, Fin.elim0)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _) }
  | t + 1, hno =>
    let ih := rmTilingIterBinaryEquiv hk hm t (fun i hi1 hit ↦ hno i hi1 (by omega))
    let step :=
      (rmTilingBinaryEquiv hk (by omega : 2 ≤ m + (t + 1)) (hno (t + 1) (by omega) le_rfl)).trans
        (Equiv.prodCongr (RMTiling.cast (by omega : m + (t + 1) - 1 = m + t)) (Equiv.refl _))
    let snocEquiv : (Fin t → Fin 2) × Fin 2 ≃ (Fin (t + 1) → Fin 2) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun q ↦ (Fin.init q, q (Fin.last t))
        left_inv := fun p ↦
          Prod.ext (Fin.init_snoc (α := fun _ ↦ Fin 2) p.2 p.1)
            (Fin.snoc_last (α := fun _ ↦ Fin 2) p.2 p.1)
        right_inv := fun q ↦ Fin.snoc_init_self q }
    step.trans
      ((Equiv.prodCongr ih (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl _) snocEquiv)))

/-- Evaluation of `rmTilingIterBinaryEquiv` at `t = 0`. -/
@[simp]
theorem rmTilingIterBinaryEquiv_zero {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hno : ∀ i, 1 ≤ i → i ≤ 0 → (m + i + 1) % k ≠ 0) (x : RMTiling k (m + 0)) :
    rmTilingIterBinaryEquiv hk hm 0 hno x = (x, Fin.elim0) :=
  rfl

/-- Inverse evaluation of `rmTilingIterBinaryEquiv` at `t = 0`. -/
@[simp]
theorem rmTilingIterBinaryEquiv_symm_zero {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hno : ∀ i, 1 ≤ i → i ≤ 0 → (m + i + 1) % k ≠ 0) (p : RMTiling k m × (Fin 0 → Fin 2)) :
    (rmTilingIterBinaryEquiv hk hm 0 hno).symm p = p.1 :=
  rfl

/-- Step equation for `rmTilingIterBinaryEquiv` at `t + 1`. -/
theorem rmTilingIterBinaryEquiv_succ_apply {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hno : ∀ i, 1 ≤ i → i ≤ t + 1 → (m + i + 1) % k ≠ 0) (x : RMTiling k (m + (t + 1))) :
    rmTilingIterBinaryEquiv hk hm (t + 1) hno x =
      let q :=
        rmTilingBinaryEquiv hk (by omega : 2 ≤ m + (t + 1)) (hno (t + 1) (by omega) le_rfl) x
      let r := rmTilingIterBinaryEquiv hk hm t (fun i hi1 hit ↦ hno i hi1 (by omega))
        (RMTiling.cast (by omega) q.1)
      (r.1, Fin.snoc r.2 q.2) :=
  rfl

/-- Cardinality consequence of `rmTilingIterBinaryEquiv`: across `t` consecutive non-reset steps,
`Fintype.card (RMTiling k (m + t)) = 2 ^ t * Fintype.card (RMTiling k m)`. -/
theorem card_rmTiling_add_eq_two_pow_mul {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hno : ∀ i, 1 ≤ i → i ≤ t → (m + i + 1) % k ≠ 0) :
    Fintype.card (RMTiling k (m + t)) = 2 ^ t * Fintype.card (RMTiling k m) := by
  rw [Fintype.card_congr (rmTilingIterBinaryEquiv hk hm t hno), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- If `k ≥ 2`, `k - 1 ≤ n`, and `(n + 2) % k = 0`, then `2 ≤ n`. -/
theorem two_le_of_sub_one_le_of_mod_add_two_eq_zero {k n : ℕ} (hk : 2 ≤ k)
    (hn : k - 1 ≤ n) (hmod : (n + 2) % k = 0) :
    2 ≤ n := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  rcases q with _ | _ | q
  · simp at hq
  · simp only [Nat.reduceAdd, mul_one] at hq
    omega
  · have hmul : 2 * 2 ≤ k * (q + 1 + 1) := Nat.mul_le_mul hk (by omega)
    omega

/-- If `(n + 2) % k = 0` and `1 ≤ i ≤ k - 1`, then `(n + 1 + i + 1) % k ≠ 0`. -/
theorem mod_add_step_ne_zero_of_mod_add_two_eq_zero {k n i : ℕ} (hmod : (n + 2) % k = 0)
    (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    (n + 1 + i + 1) % k ≠ 0 := by
  have hsum : n + 1 + i + 1 = (n + 2) + i := by omega
  rw [hsum, Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- If `k ≥ 2`, `(n + 2) % k ≠ 0`, and `1 ≤ i ≤ k - (n + 2) % k - 1`, then `(n + i + 1) % k ≠ 0`. -/
theorem mod_add_left_ne_zero_of_mod_add_two_ne_zero {k n i : ℕ} (hk : 2 ≤ k)
    (hmod : (n + 2) % k ≠ 0) (hi1 : 1 ≤ i) (hia : i ≤ k - (n + 2) % k - 1) :
    (n + i + 1) % k ≠ 0 := by
  have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
  have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
  have hdiv : k * ((n + 2) / k) + (n + 2) % k = n + 2 := Nat.div_add_mod (n + 2) k
  have hsum : n + i + 1 = k * ((n + 2) / k) + ((n + 2) % k + i - 1) := by omega
  have hlt : (n + 2) % k + i - 1 < k := by omega
  rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- If `(n + 2) % k ≠ 0` and `k ≥ 2`, then `(n + (k - (n + 2) % k - 1) + 1 + 2) % k = 0`. -/
theorem mod_add_mid_eq_zero_of_mod_add_two_ne_zero {k n : ℕ} (hk : 2 ≤ k)
    (hmod : (n + 2) % k ≠ 0) :
    (n + (k - (n + 2) % k - 1) + 1 + 2) % k = 0 := by
  have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
  have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
  have hdiv : k * ((n + 2) / k) + (n + 2) % k = n + 2 := Nat.div_add_mod (n + 2) k
  have hsum : n + (k - (n + 2) % k - 1) + 1 + 2 = k * ((n + 2) / k + 1) := by
    rw [Nat.mul_add, mul_one]
    omega
  rw [hsum, Nat.mul_mod_right]

/-- If `k ≥ 2`, `(n + 2) % k ≠ 0`, and `1 ≤ i ≤ (n + 2) % k - 1`, then
`(n + (k - (n + 2) % k - 1) + 2 + i + 1) % k ≠ 0`. -/
theorem mod_add_right_ne_zero_of_mod_add_two_ne_zero {k n i : ℕ} (hk : 2 ≤ k)
    (hmod : (n + 2) % k ≠ 0) (hi1 : 1 ≤ i) (hib : i ≤ (n + 2) % k - 1) :
    (n + (k - (n + 2) % k - 1) + 2 + i + 1) % k ≠ 0 := by
  have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
  have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
  have hdiv : k * ((n + 2) / k) + (n + 2) % k = n + 2 := Nat.div_add_mod (n + 2) k
  have hsum : n + (k - (n + 2) % k - 1) + 2 + i + 1 = k * ((n + 2) / k + 1) + i := by
    rw [Nat.mul_add, mul_one]
    omega
  have hlt : i < k := by omega
  rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- Complete-period coding bijection: for every `k ≥ 2` and `n ≥ k - 1`,
`RMTiling k (n + k) ≃ RMTiling k n × Fin 3 × (Fin (k - 2) → Fin 2)`. -/
def rmTilingPeriodEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n) :
    RMTiling k (n + k) ≃ RMTiling k n × Fin 3 × (Fin (k - 2) → Fin 2) :=
  if hmod : (n + 2) % k = 0 then
    have hn2 : 2 ≤ n := two_le_of_sub_one_le_of_mod_add_two_eq_zero hk hn hmod
    have hmod_n : (n + 1) % k ≠ 0 := mod_add_one_ne_zero_of_mod_add_two hk hmod
    let eIter : RMTiling k (n + k) ≃ RMTiling k (n + 1) × (Fin (k - 1) → Fin 2) :=
      (RMTiling.cast (by omega : n + k = n + 1 + (k - 1))).trans
        (rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n + 1) (k - 1)
          (fun _ hi1 hik ↦ mod_add_step_ne_zero_of_mod_add_two_eq_zero hmod hi1 hik))
    let eTern : RMTiling k (n + 1) ≃ RMTiling k (n - 1) × Fin 3 :=
      rmTilingTernaryEquiv hk hn2 hmod
    let eCast : (Fin (k - 1) → Fin 2) ≃ (Fin (k - 2 + 1) → Fin 2) :=
      Equiv.cast (congrArg (fun m ↦ Fin m → Fin 2) (by omega : k - 1 = k - 2 + 1))
    let eSuccLeft : (Fin (k - 2 + 1) → Fin 2) ≃ Fin 2 × (Fin (k - 2) → Fin 2) :=
      { toFun := fun q ↦ (q 0, Fin.tail q)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun q ↦ Fin.cons_self_tail q
        right_inv := fun p ↦ Prod.ext rfl (Fin.tail_cons (α := fun _ ↦ Fin 2) p.1 p.2) }
    let eSwap :
        (RMTiling k (n - 1) × Fin 3) × (Fin 2 × (Fin (k - 2) → Fin 2)) ≃
          (RMTiling k (n - 1) × Fin 2) × Fin 3 × (Fin (k - 2) → Fin 2) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    eIter.trans
      ((Equiv.prodCongr eTern (eCast.trans eSuccLeft)).trans
        (eSwap.trans
          (Equiv.prodCongr (rmTilingBinaryEquiv hk hn2 hmod_n).symm (Equiv.refl _))))
  else
    have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
    have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
    let a := k - (n + 2) % k - 1
    let b := (n + 2) % k - 1
    have hab : a + b = k - 2 := by omega
    let eRight : RMTiling k (n + k) ≃ RMTiling k (n + a + 2) × (Fin b → Fin 2) :=
      (RMTiling.cast (by omega : n + k = n + a + 2 + b)).trans
        (rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n + a + 2) b
          (fun _ hi1 hib ↦ mod_add_right_ne_zero_of_mod_add_two_ne_zero hk hmod hi1 hib))
    let eMid : RMTiling k (n + a + 2) ≃ RMTiling k (n + a) × Fin 3 :=
      (RMTiling.cast (by omega : n + a + 2 = n + a + 1 + 1)).trans
        ((rmTilingTernaryEquiv hk (by omega : 2 ≤ n + a + 1)
            (mod_add_mid_eq_zero_of_mod_add_two_ne_zero hk hmod)).trans
          (Equiv.prodCongr (RMTiling.cast (by omega : n + a + 1 - 1 = n + a)) (Equiv.refl _)))
    let eLeft : RMTiling k (n + a) ≃ RMTiling k n × (Fin a → Fin 2) :=
      rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n) a
        (fun _ hi1 hia ↦ mod_add_left_ne_zero_of_mod_add_two_ne_zero hk hmod hi1 hia)
    let eReassoc :
        ((RMTiling k n × (Fin a → Fin 2)) × Fin 3) × (Fin b → Fin 2) ≃
          RMTiling k n × Fin 3 × ((Fin a → Fin 2) × (Fin b → Fin 2)) :=
      { toFun := fun p ↦ (p.1.1.1, (p.1.2, (p.1.1.2, p.2)))
        invFun := fun q ↦ (((q.1, q.2.2.1), q.2.1), q.2.2.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eCombine : (Fin a → Fin 2) × (Fin b → Fin 2) ≃ (Fin (k - 2) → Fin 2) :=
      (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) (Fin 2)).symm.trans
        ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans
          (Equiv.cast (congrArg (fun m ↦ Fin m → Fin 2) hab)))
    eRight.trans
      ((Equiv.prodCongr eMid (Equiv.refl _)).trans
        ((Equiv.prodCongr (Equiv.prodCongr eLeft (Equiv.refl _)) (Equiv.refl _)).trans
          (eReassoc.trans
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) eCombine)))))

private theorem fin_cast_arrow_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin m₁ → Fin 2)
    (j : Fin m₂) :
    (Equiv.cast (congrArg (fun m ↦ Fin m → Fin 2) h) f) j = f ⟨j, by omega⟩ := by
  subst h
  rfl

private theorem fin_cast_arrow_symm_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin m₂ → Fin 2)
    (j : Fin m₁) :
    ((Equiv.cast (congrArg (fun m ↦ Fin m → Fin 2) h)).symm f) j = f ⟨j, by omega⟩ := by
  subst h
  rfl

/-- Explicit pointwise formula for `rmTilingPeriodEquiv` when `(n + 2) % k = 0`. -/
theorem rmTilingPeriodEquiv_of_mod_eq_zero {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n)
    (hmod : (n + 2) % k = 0) (t : RMTiling k (n + k)) :
    rmTilingPeriodEquiv hk hn t =
      have hn2 : 2 ≤ n := two_le_of_sub_one_le_of_mod_add_two_eq_zero hk hn hmod
      have hmod_n : (n + 1) % k ≠ 0 := mod_add_one_ne_zero_of_mod_add_two hk hmod
      let p :=
        rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n + 1) (k - 1)
          (fun _ hi1 hik ↦ mod_add_step_ne_zero_of_mod_add_two_eq_zero hmod hi1 hik)
          (RMTiling.cast (by omega) t)
      let q := rmTilingTernaryEquiv hk hn2 hmod p.1
      ((rmTilingBinaryEquiv hk hn2 hmod_n).symm (q.1, p.2 ⟨0, by omega⟩),
        q.2, fun i : Fin (k - 2) ↦ p.2 ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) := by
  rw [rmTilingPeriodEquiv, dite_eq_left hmod]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
    Equiv.coe_fn_mk]
  refine Prod.ext ?_ (Prod.ext rfl (funext fun i ↦ ?_))
  · dsimp only
    congr 2
    rw [fin_cast_arrow_apply (by omega : k - 1 = k - 2 + 1)]
    rfl
  · rw [Equiv.refl_apply]
    dsimp only [Fin.tail]
    rw [fin_cast_arrow_apply (by omega : k - 1 = k - 2 + 1)]
    rfl

/-- Explicit pointwise formula for `rmTilingPeriodEquiv` when `(n + 2) % k ≠ 0`. -/
theorem rmTilingPeriodEquiv_of_mod_ne_zero {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n)
    (hmod : (n + 2) % k ≠ 0) (t : RMTiling k (n + k)) :
    rmTilingPeriodEquiv hk hn t =
      have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
      have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
      let a := k - (n + 2) % k - 1
      let b := (n + 2) % k - 1
      have hab : a + b = k - 2 := by omega
      let p₂ :=
        rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n + a + 2) b
          (fun _ hi1 hib ↦ mod_add_right_ne_zero_of_mod_add_two_ne_zero hk hmod hi1 hib)
          (RMTiling.cast (by omega) t)
      let q :=
        rmTilingTernaryEquiv hk (by omega : 2 ≤ n + a + 1)
          (mod_add_mid_eq_zero_of_mod_add_two_ne_zero hk hmod) (RMTiling.cast (by omega) p₂.1)
      let p₁ :=
        rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n) a
          (fun _ hi1 hia ↦ mod_add_left_ne_zero_of_mod_add_two_ne_zero hk hmod hi1 hia)
          (RMTiling.cast (by omega) q.1)
      (p₁.1, q.2,
        fun i : Fin (k - 2) ↦
          (finSumFinEquiv.symm ⟨(i : ℕ), by have := i.isLt; omega⟩).elim p₁.2 p₂.2) := by
  rw [rmTilingPeriodEquiv, dite_eq_right hmod]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply, Equiv.coe_fn_mk]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
  dsimp only
  have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
  have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
  rw [fin_cast_arrow_apply (by omega : k - (n + 2) % k - 1 + ((n + 2) % k - 1) = k - 2)]
  simp only [Equiv.arrowCongr_apply]
  rfl

/-- Explicit definition of `rmTilingPeriodEquiv` splitting on whether `(n + 2) % k = 0`. -/
theorem rmTilingPeriodEquiv_def {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n)
    (t : RMTiling k (n + k)) :
    rmTilingPeriodEquiv hk hn t =
      if hmod : (n + 2) % k = 0 then
        have hn2 : 2 ≤ n := two_le_of_sub_one_le_of_mod_add_two_eq_zero hk hn hmod
        have hmod_n : (n + 1) % k ≠ 0 := mod_add_one_ne_zero_of_mod_add_two hk hmod
        let p :=
          rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n + 1) (k - 1)
            (fun _ hi1 hik ↦ mod_add_step_ne_zero_of_mod_add_two_eq_zero hmod hi1 hik)
            (RMTiling.cast (by omega) t)
        let q := rmTilingTernaryEquiv hk hn2 hmod p.1
        ((rmTilingBinaryEquiv hk hn2 hmod_n).symm (q.1, p.2 ⟨0, by omega⟩),
          q.2, fun i : Fin (k - 2) ↦ p.2 ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)
      else
        have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
        have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
        let a := k - (n + 2) % k - 1
        let b := (n + 2) % k - 1
        have hab : a + b = k - 2 := by omega
        let p₂ :=
          rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n + a + 2) b
            (fun _ hi1 hib ↦ mod_add_right_ne_zero_of_mod_add_two_ne_zero hk hmod hi1 hib)
            (RMTiling.cast (by omega) t)
        let q :=
          rmTilingTernaryEquiv hk (by omega : 2 ≤ n + a + 1)
            (mod_add_mid_eq_zero_of_mod_add_two_ne_zero hk hmod) (RMTiling.cast (by omega) p₂.1)
        let p₁ :=
          rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n) a
            (fun _ hi1 hia ↦ mod_add_left_ne_zero_of_mod_add_two_ne_zero hk hmod hi1 hia)
            (RMTiling.cast (by omega) q.1)
        (p₁.1, q.2,
          fun i : Fin (k - 2) ↦
            (finSumFinEquiv.symm ⟨(i : ℕ), by have := i.isLt; omega⟩).elim p₁.2 p₂.2) := by
  by_cases hmod : (n + 2) % k = 0
  · rw [dite_eq_left hmod]
    exact rmTilingPeriodEquiv_of_mod_eq_zero hk hn hmod t
  · rw [dite_eq_right hmod]
    exact rmTilingPeriodEquiv_of_mod_ne_zero hk hn hmod t

/-- Inverse evaluation of `rmTilingPeriodEquiv` when `(n + 2) % k = 0`. -/
theorem rmTilingPeriodEquiv_symm_apply_of_mod_eq_zero {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n)
    (hmod : (n + 2) % k = 0) (p : RMTiling k n × Fin 3 × (Fin (k - 2) → Fin 2)) :
    (rmTilingPeriodEquiv hk hn).symm p =
      have hn2 : 2 ≤ n := two_le_of_sub_one_le_of_mod_add_two_eq_zero hk hn hmod
      have hmod_n : (n + 1) % k ≠ 0 := mod_add_one_ne_zero_of_mod_add_two hk hmod
      let u := (rmTilingBinaryEquiv hk hn2 hmod_n p.1).1
      let b₀ := (rmTilingBinaryEquiv hk hn2 hmod_n p.1).2
      let v := (rmTilingTernaryEquiv hk hn2 hmod).symm (u, p.2.1)
      let tail : Fin (k - 1) → Fin 2 :=
        Fin.cons b₀ p.2.2 ∘ Fin.cast (by omega : k - 1 = k - 2 + 1)
      RMTiling.cast (by omega)
        ((rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n + 1) (k - 1)
          (fun _ hi1 hik ↦ mod_add_step_ne_zero_of_mod_add_two_eq_zero hmod hi1 hik)).symm
          (v, tail)) := by
  rw [rmTilingPeriodEquiv, dite_eq_left hmod]
  simp only [Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_symm_mk, RMTiling.cast_symm]
  congr 1
  refine congrArg _ (Prod.ext rfl (funext fun i ↦ ?_))
  dsimp only
  rw [fin_cast_arrow_symm_apply (by omega : k - 1 = k - 2 + 1)]
  rfl

/-- Inverse evaluation of `rmTilingPeriodEquiv` when `(n + 2) % k ≠ 0`. -/
theorem rmTilingPeriodEquiv_symm_apply_of_mod_ne_zero {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n)
    (hmod : (n + 2) % k ≠ 0) (p : RMTiling k n × Fin 3 × (Fin (k - 2) → Fin 2)) :
    (rmTilingPeriodEquiv hk hn).symm p =
      have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
      have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
      let a := k - (n + 2) % k - 1
      let b := (n + 2) % k - 1
      have hab : a + b = k - 2 := by omega
      let f₁ : Fin a → Fin 2 := fun i ↦ p.2.2 (Fin.cast hab (finSumFinEquiv (.inl i)))
      let f₂ : Fin b → Fin 2 := fun j ↦ p.2.2 (Fin.cast hab (finSumFinEquiv (.inr j)))
      let x₁ := (rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n) a
        (fun _ hi1 hia ↦ mod_add_left_ne_zero_of_mod_add_two_ne_zero hk hmod hi1 hia)).symm
        (p.1, f₁)
      let x₂ := (rmTilingTernaryEquiv hk (by omega : 2 ≤ n + a + 1)
        (mod_add_mid_eq_zero_of_mod_add_two_ne_zero hk hmod)).symm
        (RMTiling.cast (by omega) x₁, p.2.1)
      RMTiling.cast (by omega)
        ((rmTilingIterBinaryEquiv hk (by omega : 1 ≤ n + a + 2) b
          (fun _ hi1 hib ↦ mod_add_right_ne_zero_of_mod_add_two_ne_zero hk hmod hi1 hib)).symm
          (RMTiling.cast (by omega) x₂, f₂)) := by
  rw [rmTilingPeriodEquiv, dite_eq_right hmod]
  simp only [Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    Equiv.coe_fn_symm_mk, RMTiling.cast_symm]
  have hrem1 : 1 ≤ (n + 2) % k := Nat.pos_of_ne_zero hmod
  have hremk : (n + 2) % k < k := Nat.mod_lt (n + 2) (by omega)
  let a := k - (n + 2) % k - 1
  let b := (n + 2) % k - 1
  have hab : a + b = k - 2 := by omega
  have hL :
      (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) (Fin 2)
        ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin 2))).symm
          ((Equiv.cast (congrArg (fun m ↦ Fin m → Fin 2) hab)).symm p.2.2))).1 =
        fun i ↦ p.2.2 (Fin.cast hab (finSumFinEquiv (.inl i))) := by
    funext i
    change ((Equiv.cast (congrArg (fun m ↦ Fin m → Fin 2) hab)).symm p.2.2)
      (finSumFinEquiv (.inl i)) = _
    rw [fin_cast_arrow_symm_apply hab]
    rfl
  have hR :
      (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) (Fin 2)
        ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin 2))).symm
          ((Equiv.cast (congrArg (fun m ↦ Fin m → Fin 2) hab)).symm p.2.2))).2 =
        fun j ↦ p.2.2 (Fin.cast hab (finSumFinEquiv (.inr j))) := by
    funext j
    change ((Equiv.cast (congrArg (fun m ↦ Fin m → Fin 2) hab)).symm p.2.2)
      (finSumFinEquiv (.inr j)) = _
    rw [fin_cast_arrow_symm_apply hab]
    rfl
  rw [hL, hR]

/-- Combinatorial period-collapse theorem for RM-tilings: for `k ≥ 2` and `n ≥ k - 1`,
`Fintype.card (RMTiling k (n + k)) = 3 * 2 ^ (k - 2) * Fintype.card (RMTiling k n)`. -/
theorem card_rmTiling_add_period {k n : ℕ} (hk : 2 ≤ k) (hn : k - 1 ≤ n) :
    Fintype.card (RMTiling k (n + k)) = 3 * 2 ^ (k - 2) * Fintype.card (RMTiling k n) := by
  rw [Fintype.card_congr (rmTilingPeriodEquiv hk hn), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Combinatorial recovery of the period-collapse theorem for `rotatingMemoryFib`: for `k ≥ 2`
and `n ≥ k`, `rotatingMemoryFib k (n + k) = periodMultiplier k * rotatingMemoryFib k n`. -/
theorem rotatingMemoryFib_add_period_of_period_code {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    rotatingMemoryFib k (n + k) = periodMultiplier k * rotatingMemoryFib k n := by
  have hn1 : k - 1 ≤ n - 1 := by omega
  have hcard := card_rmTiling_add_period hk hn1
  rw [card_rmTiling_eq_rotatingMemoryFib, card_rmTiling_eq_rotatingMemoryFib,
    show n - 1 + k + 1 = n + k by omega, show n - 1 + 1 = n by omega,
    ← periodMultiplier_def] at hcard
  exact hcard

end PeriodCode

end Papers.arxiv_2609_12569.RotatingMemoryFib
