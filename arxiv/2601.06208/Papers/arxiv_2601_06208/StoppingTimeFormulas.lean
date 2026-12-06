module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Bouhamidi, "An Extension of the
   Collatz Conjecture modulo $2^p+2^q$", arXiv:2601.06208 (v1),
   https://arxiv.org/abs/2601.06208. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06208.Basic
public import Mathlib.Data.ENat.Basic

/-!
# Forward Iteration and Total Stopping Time Formulas

This module formalizes Section 3 of Abderrahman Bouhamidi,
*"An Extension of the Collatz Conjecture modulo $2^p+2^q$"* (`arXiv:2601.06208v1`):

1. **Cycle minima, total stopping time, and non-divisibility counters**:
   `CollatzTriplet.cycleMinima`, `CollatzTriplet.totalStoppingTime` ($\sigma_\infty(n)$ taking
   values in $\mathbb{N} \cup \{\infty\} = \mathrm{WithTop}\ \mathbb{N}$),
   `CollatzTriplet.nonDivIndicator` ($s(n)$), `CollatzTriplet.nonDivCount` ($s_k(n)$), and the
   positive-integer invariance predicate `CollatzTriplet.MapsPosToPos`.
2. **General affine-power iteration and stopping time (Theorem 3.1)**:
   `CollatzTriplet.step_mul_pow_add`, `CollatzTriplet.step_iterate_mul_pow_add`,
   `CollatzTriplet.totalStoppingTime_mul_pow_add`, and
   `CollatzTriplet.totalStoppingTime_mul_pow_add_of_cycleMinima_le_d`.
3. **Pure prime-power families $\alpha + \kappa_0 \beta = d^{\nu_0}$ (Theorem 3.2)**:
   `CollatzTriplet.step_iterate_prime_power_sum` and
   `CollatzTriplet.totalStoppingTime_prime_power_sum`.
4. **Unit-defect families $(d, d + 1, -\kappa_0)_{\kappa_0}$ (Theorem 3.3)**:
   `CollatzTriplet.step_iterate_d_add_one`,
   `CollatzTriplet.step_iterate_d_add_one_two_d_sub_one`,
   `CollatzTriplet.totalStoppingTime_d_add_one`, and
   `CollatzTriplet.totalStoppingTime_d_add_one_two_d_sub_one`.

## Main declarations

- `CollatzTriplet.cycleMinima`, `CollatzTriplet.totalStoppingTime`,
  `CollatzTriplet.totalStoppingTime_eq_top_of_not`, `CollatzTriplet.iterate_totalStoppingTime`,
  `CollatzTriplet.lt_totalStoppingTime_not_mem`, `CollatzTriplet.totalStoppingTime_le_of_mem`,
  `CollatzTriplet.totalStoppingTime_eq_add_of_no_early_hit`.
- `CollatzTriplet.nonDivIndicator`, `CollatzTriplet.nonDivCount`,
  `CollatzTriplet.nonDivCount_zero`, `CollatzTriplet.nonDivCount_succ`.
- `CollatzTriplet.MapsPosToPos`, `CollatzTriplet.mapsPosToPos_of_κ₀_one`,
  `CollatzTriplet.d_mul_step_of_not_dvd_of_mapsPosToPos`, `CollatzTriplet.mapsPosToPos_iff`.
- `CollatzTriplet.step_mul_pow_add`, `CollatzTriplet.step_iterate_mul_pow_add`,
  `CollatzTriplet.totalStoppingTime_mul_pow_add`,
  `CollatzTriplet.totalStoppingTime_mul_pow_add_of_cycleMinima_le_d`.
- `CollatzTriplet.step_iterate_prime_power_sum`,
  `CollatzTriplet.totalStoppingTime_prime_power_sum`.
- `CollatzTriplet.step_iterate_d_add_one`,
  `CollatzTriplet.step_iterate_d_add_one_two_d_sub_one`,
  `CollatzTriplet.totalStoppingTime_d_add_one`,
  `CollatzTriplet.totalStoppingTime_d_add_one_two_d_sub_one`.

## Source correspondence

- `Bouhamidi_ArXiv.tex` (`arXiv:2601.06208v1`, Section 3):
  - Total stopping time & indicators (lines 520–535): `CollatzTriplet.cycleMinima`,
    `CollatzTriplet.totalStoppingTime`, `CollatzTriplet.nonDivIndicator`,
    `CollatzTriplet.nonDivCount`.
  - Theorem 3.1 (Eqs. (18)–(20), lines 537–550): `CollatzTriplet.step_mul_pow_add`,
    `CollatzTriplet.step_iterate_mul_pow_add`, `CollatzTriplet.totalStoppingTime_mul_pow_add`,
    `CollatzTriplet.totalStoppingTime_mul_pow_add_of_cycleMinima_le_d`.
  - Theorem 3.2 (Eqs. (21)–(22), lines 579–594): `CollatzTriplet.step_iterate_prime_power_sum`,
    `CollatzTriplet.totalStoppingTime_prime_power_sum`.
  - Theorem 3.3 (Eqs. (24)–(27), lines 625–648):
    `CollatzTriplet.step_iterate_d_add_one`, `CollatzTriplet.step_iterate_d_add_one_of_pos`,
    `CollatzTriplet.step_iterate_d_add_one_two_d_sub_one`,
    `CollatzTriplet.totalStoppingTime_d_add_one`,
    `CollatzTriplet.totalStoppingTime_d_add_one_of_pos`,
    `CollatzTriplet.totalStoppingTime_d_add_one_two_d_sub_one`.

## Formalization Notes

- In Section 3 (Theorems 3.1–3.3, Eqs. (20), (22), (26), and (27), lines 548, 589, 639, and 643),
  the additive stopping-time identities $\sigma_\infty(m) = \sigma_\infty(T^{(k)}(m)) + k$ hold
  provided the trajectory of $m$ does not enter $\{\omega_1, \ldots, \omega_{c_0}\}$ at an
  intermediate step $j < k$. When every cycle minimum satisfies $\omega \le d$ (as in $(2, 3, 1)_+$
  and $(10, 12, 8)_+$), every iterate $T^{(j)}(a d^k + n)$ for $j < k$ exceeds $d$, so no early
  cycle hit occurs (`CollatzTriplet.totalStoppingTime_mul_pow_add_of_cycleMinima_le_d`).
- As in Section 1, Theorems 3.1–3.2 require $T$ to map $\{1, 2, \ldots\}$ into $\{1, 2, \ldots\}$
  (`CollatzTriplet.MapsPosToPos`), which holds for $\kappa_0 = 1$ and for $\kappa_0 = -1$ iff
  $\alpha + (d - 1)\beta > 0$ (`CollatzTriplet.mapsPosToPos_iff`). For Theorem 3.3,
  `CollatzTriplet.mapsPosToPos_of_d_add_one` derives `MapsPosToPos` automatically from
  $\alpha = d + 1$ and $\beta = -\kappa_0$; however, Eqs. (24) and (26) (lines 627–629, 638–640)
  additionally omit the domain guard $1 \le a d^k + \kappa_0 r$ required when $k = 0$ and
  $\kappa_0 = -1$ (for $k \ge 1$, the bound holds automatically, as formalized in
  `step_iterate_d_add_one_of_pos` and `totalStoppingTime_d_add_one_of_pos`).
-/

public section

namespace Papers.arxiv_2601_06208

namespace CollatzTriplet

/-! ### 1. Cycle Minima, Total Stopping Time, Indicators, and Positivity -/

/-- The set $\{\omega_1, \ldots, \omega_{c_0}\}$ of minimal elements of all cycles associated to
a triplet $t$. -/
@[expose] def cycleMinima (t : CollatzTriplet) : Set ℕ :=
  {ω : ℕ | ∃ Ω ∈ t.cycles, 1 ≤ ω ∧ ω ∈ Ω ∧ ∀ x ∈ Ω, ω ≤ x}

/-- Definitional unfolding of `CollatzTriplet.cycleMinima`. -/
lemma cycleMinima_def (t : CollatzTriplet) :
    t.cycleMinima = {ω : ℕ | ∃ Ω ∈ t.cycles, 1 ≤ ω ∧ ω ∈ Ω ∧ ∀ x ∈ Ω, ω ≤ x} :=
  rfl

/-- Membership characterization for `CollatzTriplet.cycleMinima`. -/
@[simp, grind =]
theorem mem_cycleMinima_iff (t : CollatzTriplet) (ω : ℕ) :
    ω ∈ t.cycleMinima ↔ ∃ Ω ∈ t.cycles, 1 ≤ ω ∧ ω ∈ Ω ∧ ∀ x ∈ Ω, ω ≤ x := by rfl

/-- Every element of `t.cycleMinima` is a positive integer ($\ge 1$). -/
theorem pos_of_mem_cycleMinima {t : CollatzTriplet} {ω : ℕ} (hω : ω ∈ t.cycleMinima) :
    1 ≤ ω := by
  rcases hω with ⟨_, _, hpos, _, _⟩
  exact hpos

/-- The total stopping time $\sigma_\infty(n) \in \mathbb{N} \cup \{\infty\}$ of $n$ with respect
to $t$: the least $k \in \mathbb{N}$ such that $T^{(k)}(n) \in \{\omega_1, \ldots, \omega_{c_0}\}$,
or $\top$ ($\infty$) if no such $k$ exists. -/
@[expose] noncomputable def totalStoppingTime (t : CollatzTriplet) (n : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ k : ℕ, t.step^[k] n ∈ t.cycleMinima then (Nat.find h : WithTop ℕ) else ⊤

/-- Definitional unfolding of `CollatzTriplet.totalStoppingTime`. -/
lemma totalStoppingTime_def (t : CollatzTriplet) (n : ℕ) :
    t.totalStoppingTime n =
      by classical
        exact if h : ∃ k : ℕ, t.step^[k] n ∈ t.cycleMinima then (Nat.find h : WithTop ℕ) else ⊤ :=
  rfl

/-- When the forward trajectory of $n$ never visits `t.cycleMinima`, $\sigma_\infty(n) = \top$. -/
theorem totalStoppingTime_eq_top_of_not {t : CollatzTriplet} {n : ℕ}
    (h : ¬ ∃ k : ℕ, t.step^[k] n ∈ t.cycleMinima) :
    t.totalStoppingTime n = ⊤ := by
  classical
  rw [totalStoppingTime_def, dite_eq_right h]

/-- Characterization of when $\sigma_\infty(n) = \top$. -/
theorem totalStoppingTime_eq_top_iff (t : CollatzTriplet) (n : ℕ) :
    t.totalStoppingTime n = ⊤ ↔ ¬ ∃ k : ℕ, t.step^[k] n ∈ t.cycleMinima := by
  classical
  rw [totalStoppingTime_def]
  split_ifs with h
  · exact ⟨fun htop ↦ absurd htop (WithTop.natCast_ne_top _), fun hnot ↦ absurd h hnot⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Whenever $n$ eventually reaches `t.cycleMinima`, the iterate at the finite total stopping
time `(t.totalStoppingTime n).untopD 0` belongs to `t.cycleMinima`. -/
theorem iterate_totalStoppingTime {t : CollatzTriplet} {n : ℕ}
    (h : ∃ k : ℕ, t.step^[k] n ∈ t.cycleMinima) :
    t.step^[(t.totalStoppingTime n).untopD 0] n ∈ t.cycleMinima := by
  classical
  rw [totalStoppingTime_def, dite_eq_left h]
  exact Nat.find_spec h

/-- If $\sigma_\infty(n) = m$ for $m \in \mathbb{N}$, then $T^{(m)}(n) \in \text{cycleMinima}$. -/
theorem iterate_of_totalStoppingTime_eq {t : CollatzTriplet} {n m : ℕ}
    (hm : t.totalStoppingTime n = m) :
    t.step^[m] n ∈ t.cycleMinima := by
  have hex : ∃ k : ℕ, t.step^[k] n ∈ t.cycleMinima := by
    by_contra hnot
    rw [totalStoppingTime_eq_top_of_not hnot] at hm
    exact WithTop.top_ne_coe hm
  have hit := iterate_totalStoppingTime hex
  rw [hm] at hit
  exact hit

/-- Strict minimality: for every $k < \sigma_\infty(n)$, $T^{(k)}(n) \notin \text{cycleMinima}$. -/
theorem lt_totalStoppingTime_not_mem {t : CollatzTriplet} {n k : ℕ}
    (hk : (k : WithTop ℕ) < t.totalStoppingTime n) :
    t.step^[k] n ∉ t.cycleMinima := by
  classical
  rw [totalStoppingTime_def] at hk
  split_ifs at hk with h
  · exact Nat.find_min h (WithTop.coe_lt_coe.mp hk)
  · intro hmem
    exact h ⟨k, hmem⟩

/-- Upper bound by any hitting time: $T^{(k)}(n) \in \text{cycleMinima}$ implies
$\sigma_\infty(n) \le k$. -/
theorem totalStoppingTime_le_of_mem {t : CollatzTriplet} {n k : ℕ}
    (hk : t.step^[k] n ∈ t.cycleMinima) :
    t.totalStoppingTime n ≤ (k : WithTop ℕ) := by
  classical
  have h : ∃ j : ℕ, t.step^[j] n ∈ t.cycleMinima := ⟨k, hk⟩
  rw [totalStoppingTime_def, dite_eq_left h]
  exact WithTop.coe_le_coe.mpr (Nat.find_le hk)

/-- Prefix additivity of `totalStoppingTime`: if none of the first $k$ iterates
$T^{(0)}(n), \ldots, T^{(k-1)}(n)$ lies in `t.cycleMinima`, then
$\sigma_\infty(n) = \sigma_\infty(T^{(k)}(n)) + k$. -/
theorem totalStoppingTime_eq_add_of_no_early_hit {t : CollatzTriplet} {n k : ℕ}
    (hno : ∀ j < k, t.step^[j] n ∉ t.cycleMinima) :
    t.totalStoppingTime n = t.totalStoppingTime (t.step^[k] n) + k := by
  classical
  by_cases hk : ∃ m : ℕ, t.step^[m] (t.step^[k] n) ∈ t.cycleMinima
  · have hn : ∃ j : ℕ, t.step^[j] n ∈ t.cycleMinima := by
      rcases hk with ⟨m, hm⟩
      exact ⟨m + k, by rwa [Function.iterate_add_apply]⟩
    rw [totalStoppingTime_def, dite_eq_left hn, totalStoppingTime_def, dite_eq_left hk]
    have hge_k : k ≤ Nat.find hn := by
      by_contra! hlt
      exact hno (Nat.find hn) hlt (Nat.find_spec hn)
    have hle1 : Nat.find hk ≤ Nat.find hn - k := by
      refine Nat.find_le ?_
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge_k]
      exact Nat.find_spec hn
    have hle2 : Nat.find hn ≤ Nat.find hk + k := by
      refine Nat.find_le ?_
      rw [Function.iterate_add_apply]
      exact Nat.find_spec hk
    have heq : Nat.find hn = Nat.find hk + k := by omega
    rw [heq, Nat.cast_add]
  · have hnot_n : ¬ ∃ j : ℕ, t.step^[j] n ∈ t.cycleMinima := by
      rintro ⟨j, hj⟩
      have hj_ge : k ≤ j := by
        by_contra! hlt
        exact hno j hlt hj
      refine hk ⟨j - k, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj_ge]
      exact hj
    rw [totalStoppingTime_eq_top_of_not hnot_n, totalStoppingTime_eq_top_of_not hk, WithTop.top_add]

/-- The non-divisibility indicator $s(n) \in \{0, 1\}$: equal to $0$ if $d \mid n$ and $1$
otherwise. -/
@[expose] def nonDivIndicator (t : CollatzTriplet) (n : ℕ) : ℕ :=
  if t.d ∣ n then 0 else 1

/-- Definitional unfolding of `CollatzTriplet.nonDivIndicator`. -/
lemma nonDivIndicator_def (t : CollatzTriplet) (n : ℕ) :
    t.nonDivIndicator n = if t.d ∣ n then 0 else 1 :=
  rfl

/-- Evaluation of `nonDivIndicator` when $d \mid n$. -/
@[simp, grind =]
theorem nonDivIndicator_of_dvd (t : CollatzTriplet) {n : ℕ} (hd : t.d ∣ n) :
    t.nonDivIndicator n = 0 :=
  ite_eq_left hd

/-- Evaluation of `nonDivIndicator` when $d \nmid n$. -/
@[simp, grind =]
theorem nonDivIndicator_of_not_dvd (t : CollatzTriplet) {n : ℕ} (hnd : ¬ t.d ∣ n) :
    t.nonDivIndicator n = 1 :=
  ite_eq_right hnd

/-- The cumulative non-divisibility counter $s_k(n) = \sum_{i=0}^{k-1} s(T^{(i)}(n))$. -/
@[expose] def nonDivCount (t : CollatzTriplet) (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, t.nonDivIndicator (t.step^[i] n)

/-- Definitional unfolding of `CollatzTriplet.nonDivCount`. -/
lemma nonDivCount_def (t : CollatzTriplet) (n k : ℕ) :
    t.nonDivCount n k = ∑ i ∈ Finset.range k, t.nonDivIndicator (t.step^[i] n) :=
  rfl

/-- Base value $s_0(n) = 0$. -/
@[simp, grind =]
theorem nonDivCount_zero (t : CollatzTriplet) (n : ℕ) : t.nonDivCount n 0 = 0 := by
  simp [nonDivCount_def]

/-- Recurrence $s_{k+1}(n) = s_k(n) + s(T^{(k)}(n))$. -/
@[simp]
theorem nonDivCount_succ (t : CollatzTriplet) (n k : ℕ) :
    t.nonDivCount n (k + 1) = t.nonDivCount n k + t.nonDivIndicator (t.step^[k] n) := by
  simp [nonDivCount_def, Finset.sum_range_succ]

/-- Positivity invariance predicate for `t.step`: $T$ maps $\{1, 2, \ldots\}$ into
$\{1, 2, \ldots\}$. -/
@[expose] def MapsPosToPos (t : CollatzTriplet) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ t.step n

/-- Definitional unfolding of `CollatzTriplet.MapsPosToPos`. -/
lemma mapsPosToPos_def (t : CollatzTriplet) :
    t.MapsPosToPos = ∀ n : ℕ, 1 ≤ n → 1 ≤ t.step n :=
  rfl

/-- Iterates of `t.step` preserve $1 \le n$ under `t.MapsPosToPos`. -/
theorem MapsPosToPos.iterate {t : CollatzTriplet} (hpos : t.MapsPosToPos) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) : 1 ≤ t.step^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hpos _ ih

/-- Every triplet with $\kappa_0 = 1$ satisfies `MapsPosToPos`. -/
theorem mapsPosToPos_of_κ₀_one (t : CollatzTriplet) (hκ : t.κ₀ = 1) : t.MapsPosToPos :=
  fun _ hn ↦ t.step_pos_of_κ₀_one hκ hn

/-- Clearing-of-denominators identity $d \cdot T(n) = \alpha n + \beta [\kappa_0 n]_d$ when
`t.MapsPosToPos`, $1 \le n$, and $d \nmid n$. -/
theorem d_mul_step_of_not_dvd_of_mapsPosToPos (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    {n : ℕ} (hn : 1 ≤ n) (hnd : ¬ t.d ∣ n) :
    ((t.d : ℤ) * (t.step n : ℤ)) =
      (t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) := by
  have hstep_pos : 1 ≤ t.step n := hpos n hn
  rw [t.step_of_not_dvd hnd] at hstep_pos
  have hdiv_pos :
      0 < ((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) / (t.d : ℤ) := by
    by_contra! hle
    have h0 :
        (((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) / (t.d : ℤ)).toNat = 0 :=
      Int.toNat_of_nonpos hle
    omega
  have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
  have hnum_nonneg :
      0 ≤ (t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) := by
    by_contra! hlt
    have hdiv_nonpos :
        ((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) / (t.d : ℤ) ≤ 0 := by
      have := Int.ediv_mul_le ((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)))
        (ne_of_gt hd_pos)
      nlinarith
    omega
  exact t.d_mul_step_of_not_dvd hnd hnum_nonneg

/-- Exact characterization of `MapsPosToPos`: $T$ maps positive integers to positive integers if
and only if $\kappa_0 = 1$ or $\alpha + (d - 1)\beta > 0$. -/
theorem mapsPosToPos_iff (t : CollatzTriplet) :
    t.MapsPosToPos ↔ t.κ₀ = 1 ∨ 0 < (t.α : ℤ) + ((t.d : ℤ) - 1) * t.β := by
  constructor
  · intro hpos
    rcases t.κ₀_eq_one_or_neg_one with hκ | hκ
    · exact Or.inl hκ
    · right
      have hnd1 : ¬ t.d ∣ 1 := Nat.not_dvd_of_pos_of_lt Nat.one_pos t.two_le_d
      have hmul := t.d_mul_step_of_not_dvd_of_mapsPosToPos hpos le_rfl hnd1
      have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
      have hmod_neg1 : ((-1 : ℤ) % (t.d : ℤ)) = (t.d : ℤ) - 1 := by
        have heq : (-1 : ℤ) = (t.d : ℤ) * (-1) + ((t.d : ℤ) - 1) := by ring
        rw [heq, Int.mul_add_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hκ, Nat.cast_one, mul_one, neg_one_mul, hmod_neg1] at hmul
      have hstep1 : 1 ≤ t.step 1 := hpos 1 le_rfl
      nlinarith
  · rintro (hκ | hpos_cond)
    · exact t.mapsPosToPos_of_κ₀_one hκ
    · intro n hn
      by_cases hd : t.d ∣ n
      · rw [t.step_of_dvd hd]
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) t.d_pos
      · have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
        have hnd_z : ¬ (t.d : ℤ) ∣ (t.κ₀ * (n : ℤ)) := by
          intro hdvd
          apply hd
          apply Int.ofNat_dvd.mp
          rcases t.κ₀_eq_one_or_neg_one with hκ | hκ
          · rwa [hκ, one_mul] at hdvd
          · rw [hκ, neg_one_mul] at hdvd
            exact dvd_neg.mp hdvd
        have hmod_nonneg : 0 ≤ (t.κ₀ * (n : ℤ)) % (t.d : ℤ) :=
          Int.emod_nonneg _ (ne_of_gt hd_pos)
        have hmod_lt : (t.κ₀ * (n : ℤ)) % (t.d : ℤ) < (t.d : ℤ) :=
          Int.emod_lt_of_pos _ hd_pos
        have hmod_ne : (t.κ₀ * (n : ℤ)) % (t.d : ℤ) ≠ 0 :=
          fun h0 ↦ hnd_z (Int.dvd_of_emod_eq_zero h0)
        have hmod_ge1 : 1 ≤ (t.κ₀ * (n : ℤ)) % (t.d : ℤ) := by omega
        have hmod_le : (t.κ₀ * (n : ℤ)) % (t.d : ℤ) ≤ (t.d : ℤ) - 1 := by omega
        have hn_z : (1 : ℤ) ≤ (n : ℤ) := Nat.one_le_cast.mpr hn
        have hα_pos : (0 : ℤ) < t.α := Nat.cast_pos.mpr t.α_pos
        have hαn : (t.α : ℤ) ≤ (t.α : ℤ) * (n : ℤ) :=
          le_mul_of_one_le_right (le_of_lt hα_pos) hn_z
        have hnum_pos :
            0 < (t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) := by
          rcases le_or_gt 0 t.β with hβ_nonneg | hβ_neg
          · have hβr : 0 ≤ t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) :=
              mul_nonneg hβ_nonneg hmod_nonneg
            linarith
          · have hβr :
                ((t.d : ℤ) - 1) * t.β ≤ t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) := by
              nlinarith
            linarith
        have hmul := t.d_mul_step_of_not_dvd hd (le_of_lt hnum_pos)
        have hstep_pos : (0 : ℤ) < t.step n := by nlinarith
        exact Int.ofNat_le.mp (by omega)

/-! ### 2. Theorem 3.1: General Affine-Power Iteration and Stopping Time -/

/-- Theorem 3.1, Eq. (18) (`Bouhamidi_ArXiv.tex:539-541`): for any `MapsPosToPos` triplet,
$a \ge 1$, $k \ge 1$, and $n \ge 1$,
$$T(a d^k + n) = \alpha^{s(n)} a d^{k - 1} + T(n).$$ -/
theorem step_mul_pow_add (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    {a k n : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    t.step (a * t.d ^ k + n) = t.α ^ t.nonDivIndicator n * a * t.d ^ (k - 1) + t.step n := by
  have hpow : t.d ^ k = t.d * t.d ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hsplit : a * t.d ^ k + n = t.d * (a * t.d ^ (k - 1)) + n := by
    rw [hpow]
    ring
  by_cases hd : t.d ∣ n
  · have hd_tot : t.d ∣ (a * t.d ^ k + n) := by
      rw [hsplit]
      exact dvd_add (dvd_mul_right _ _) hd
    rw [t.nonDivIndicator_of_dvd hd, pow_zero, one_mul, t.step_of_dvd hd_tot, t.step_of_dvd hd,
      hsplit, Nat.mul_add_div t.d_pos]
  · have hnd_tot : ¬ t.d ∣ (a * t.d ^ k + n) := by
      rw [hsplit]
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).not.mpr hd
    have ha_pow : 1 ≤ a * t.d ^ k := Nat.mul_pos ha (pow_pos t.d_pos k)
    have htot_pos : 1 ≤ a * t.d ^ k + n := by omega
    rw [t.nonDivIndicator_of_not_dvd hd, pow_one]
    have hd_ne : (t.d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt t.d_pos)
    have hmul1 := t.d_mul_step_of_not_dvd_of_mapsPosToPos hpos htot_pos hnd_tot
    have hmul2 := t.d_mul_step_of_not_dvd_of_mapsPosToPos hpos hn hd
    have hmod_eq :
        ((t.κ₀ * ((a * t.d ^ k + n : ℕ) : ℤ)) % (t.d : ℤ)) =
          ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) := by
      have hexp :
          t.κ₀ * ((a * t.d ^ k + n : ℕ) : ℤ) =
            (t.d : ℤ) * (t.κ₀ * (a : ℤ) * (t.d : ℤ) ^ (k - 1)) + t.κ₀ * (n : ℤ) := by
        push_cast [hpow]
        ring
      rw [hexp, Int.mul_add_emod_self_left]
    have hcast_eq :
        ((t.d : ℤ) * (t.step (a * t.d ^ k + n) : ℤ)) =
          (t.d : ℤ) * ((t.α * a * t.d ^ (k - 1) + t.step n : ℕ) : ℤ) := by
      rw [hmul1, hmod_eq]
      push_cast [hpow]
      linarith
    exact Int.ofNat.inj (mul_left_cancel₀ hd_ne hcast_eq)

/-- Theorem 3.1, Eq. (19) (`Bouhamidi_ArXiv.tex:543-545`): for any `MapsPosToPos` triplet,
$a \ge 1$, $n \ge 1$, and $k \ge 0$,
$$T^{(k)}(a d^k + n) = \alpha^{s_k(n)} a + T^{(k)}(n).$$ -/
theorem step_iterate_mul_pow_add (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (k : ℕ) :
    t.step^[k] (a * t.d ^ k + n) = t.α ^ t.nonDivCount n k * a + t.step^[k] n := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have had : 1 ≤ a * t.d := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (ne_of_gt t.d_pos))
    have hrew : a * t.d ^ (k + 1) + n = (a * t.d) * t.d ^ k + n := by
      rw [pow_succ]
      ring
    rw [Function.iterate_succ_apply', hrew, ih had]
    have hcoeff : 1 ≤ t.α ^ t.nonDivCount n k * a :=
      Nat.mul_pos (pow_pos t.α_pos _) (by omega)
    have hstepn : 1 ≤ t.step^[k] n := hpos.iterate hn k
    have hpow1 : t.α ^ t.nonDivCount n k * (a * t.d) + t.step^[k] n =
        (t.α ^ t.nonDivCount n k * a) * t.d ^ 1 + t.step^[k] n := by
      rw [pow_one]
      ring
    rw [hpow1, t.step_mul_pow_add hpos hcoeff le_rfl hstepn, t.nonDivCount_succ,
      Function.iterate_succ_apply', pow_add]
    simp only [Nat.sub_self, pow_zero, mul_one]
    ring

/-- Theorem 3.1, Eq. (20) (`Bouhamidi_ArXiv.tex:547-549`): whenever $a d^k + n$ does not
enter `t.cycleMinima` strictly before step $k$,
$$\sigma_\infty(a d^k + n) = \sigma_\infty(\alpha^{s_k(n)} a + T^{(k)}(n)) + k.$$ -/
theorem totalStoppingTime_mul_pow_add (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (k : ℕ)
    (hno : ∀ j < k, t.step^[j] (a * t.d ^ k + n) ∉ t.cycleMinima) :
    t.totalStoppingTime (a * t.d ^ k + n) =
      t.totalStoppingTime (t.α ^ t.nonDivCount n k * a + t.step^[k] n) + k := by
  rw [t.totalStoppingTime_eq_add_of_no_early_hit hno,
    t.step_iterate_mul_pow_add hpos ha hn k]

/-- Corollary of Theorem 3.1 when every cycle minimum satisfies $\omega \le d$:
$\sigma_\infty(a d^k + n) = \sigma_\infty(\alpha^{s_k(n)} a + T^{(k)}(n)) + k$ holds
unconditionally for all $a \ge 1$, $n \ge 1$, and $k \ge 0$. -/
theorem totalStoppingTime_mul_pow_add_of_cycleMinima_le_d (t : CollatzTriplet)
    (hpos : t.MapsPosToPos) (hmin : ∀ ω ∈ t.cycleMinima, ω ≤ t.d)
    {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (k : ℕ) :
    t.totalStoppingTime (a * t.d ^ k + n) =
      t.totalStoppingTime (t.α ^ t.nonDivCount n k * a + t.step^[k] n) + k := by
  refine t.totalStoppingTime_mul_pow_add hpos ha hn k fun j hj hmem ↦ ?_
  have hle_d : t.step^[j] (a * t.d ^ k + n) ≤ t.d := hmin _ hmem
  have hk_split : k = (k - j) + j := by omega
  have hrew : a * t.d ^ k + n = (a * t.d ^ (k - j)) * t.d ^ j + n := by
    conv_lhs => rw [hk_split, pow_add]
    ring
  have had : 1 ≤ a * t.d ^ (k - j) :=
    Nat.mul_pos (by omega) (pow_pos t.d_pos _)
  rw [hrew, t.step_iterate_mul_pow_add hpos had hn j] at hle_d
  have hpow_ge_d : t.d ≤ t.d ^ (k - j) :=
    Nat.le_self_pow (by omega : k - j ≠ 0) t.d
  have hterm1 : t.d ≤ t.α ^ t.nonDivCount n j * (a * t.d ^ (k - j)) := by
    calc
      t.d = 1 * (1 * t.d) := by ring
      _ ≤ t.α ^ t.nonDivCount n j * (a * t.d ^ (k - j)) :=
        Nat.mul_le_mul (Nat.one_le_pow _ _ t.α_pos) (Nat.mul_le_mul ha hpow_ge_d)
  have hterm2 : 1 ≤ t.step^[j] n := hpos.iterate hn j
  omega

/-! ### 3. Theorem 3.2: Pure Prime-Power Families $\alpha + \kappa_0 \beta = d^{\nu_0}$ -/

private lemma κ₀_mul_κ₀ (t : CollatzTriplet) : t.κ₀ * t.κ₀ = 1 := by
  rcases t.κ₀_eq_one_or_neg_one with h | h <;> rw [h] <;> norm_num

private lemma one_sub_d_le_κ₀_mul_r (t : CollatzTriplet) {r : ℕ} (hr : r ≤ t.d - 1) :
    1 - (t.d : ℤ) ≤ t.κ₀ * (r : ℤ) := by
  have hd : (2 : ℤ) ≤ t.d := Nat.ofNat_le_cast.mpr t.two_le_d
  have hr_nonneg : (0 : ℤ) ≤ r := Nat.cast_nonneg r
  have hr_le : (r : ℤ) ≤ (t.d : ℤ) - 1 := by omega
  rcases t.κ₀_eq_one_or_neg_one with h | h <;> rw [h] <;> omega

private lemma step_mul_d_add_κ₀_mul (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    {ν₀ b r : ℕ} (hν₀ : 1 ≤ ν₀)
    (hβ : t.β = t.κ₀ * ((t.d : ℤ) ^ ν₀ - (t.α : ℤ)))
    (hb : 1 ≤ b) (hr1 : 1 ≤ r) (hr2 : r ≤ t.d - 1) :
    t.step ((b : ℤ) * (t.d : ℤ) + t.κ₀ * (r : ℤ)).toNat =
      ((b : ℤ) * (t.α : ℤ) + t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ (ν₀ - 1)).toNat := by
  have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
  have hd_ne : (t.d : ℤ) ≠ 0 := ne_of_gt hd_pos
  have hb_z : (1 : ℤ) ≤ b := Nat.one_le_cast.mpr hb
  have hκr := t.one_sub_d_le_κ₀_mul_r hr2
  have harg_pos : (1 : ℤ) ≤ (b : ℤ) * (t.d : ℤ) + t.κ₀ * (r : ℤ) := by nlinarith
  set x : ℕ := ((b : ℤ) * (t.d : ℤ) + t.κ₀ * (r : ℤ)).toNat
  have hx_cast : (x : ℤ) = (b : ℤ) * (t.d : ℤ) + t.κ₀ * (r : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have hx_pos : 1 ≤ x := Int.ofNat_le.mp (by omega)
  have hnd : ¬ t.d ∣ x := by
    intro hdvd
    obtain ⟨m, hm⟩ := Int.ofNat_dvd.mpr hdvd
    have h1 : (t.d : ℤ) * ((m : ℤ) - (b : ℤ)) = t.κ₀ * (r : ℤ) := by linarith
    have h2 : (t.d : ℤ) * (t.κ₀ * ((m : ℤ) - (b : ℤ))) = (r : ℤ) := by
      calc
        (t.d : ℤ) * (t.κ₀ * ((m : ℤ) - (b : ℤ))) =
            t.κ₀ * ((t.d : ℤ) * ((m : ℤ) - (b : ℤ))) := by ring
        _ = (t.κ₀ * t.κ₀) * (r : ℤ) := by rw [h1]; ring
        _ = (r : ℤ) := by rw [t.κ₀_mul_κ₀, one_mul]
    have hd_dvd_r : t.d ∣ r := Int.ofNat_dvd.mp ⟨t.κ₀ * ((m : ℤ) - (b : ℤ)), h2.symm⟩
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd_dvd_r
  have hmul := t.d_mul_step_of_not_dvd_of_mapsPosToPos hpos hx_pos hnd
  have hmod : ((t.κ₀ * (x : ℤ)) % (t.d : ℤ)) = (r : ℤ) := by
    have heq : t.κ₀ * (x : ℤ) = (t.d : ℤ) * (t.κ₀ * (b : ℤ)) + (r : ℤ) := by
      calc
        t.κ₀ * (x : ℤ) = (t.d : ℤ) * (t.κ₀ * (b : ℤ)) + (t.κ₀ * t.κ₀) * (r : ℤ) := by
          rw [hx_cast]; ring
        _ = (t.d : ℤ) * (t.κ₀ * (b : ℤ)) + (r : ℤ) := by rw [t.κ₀_mul_κ₀, one_mul]
    rw [heq, Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.mpr (by omega))
  have hpow_ν : (t.d : ℤ) ^ ν₀ = (t.d : ℤ) * (t.d : ℤ) ^ (ν₀ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hν₀, pow_succ']
  have hstep_z :
      (t.step x : ℤ) = (b : ℤ) * (t.α : ℤ) + t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ (ν₀ - 1) := by
    apply mul_left_cancel₀ hd_ne
    rw [hmul, hmod, hx_cast, hβ]
    calc
      (t.α : ℤ) * ((b : ℤ) * (t.d : ℤ) + t.κ₀ * (r : ℤ)) +
          t.κ₀ * ((t.d : ℤ) ^ ν₀ - (t.α : ℤ)) * (r : ℤ) =
          (t.d : ℤ) * ((b : ℤ) * (t.α : ℤ)) + t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ ν₀ := by ring
      _ = (t.d : ℤ) * ((b : ℤ) * (t.α : ℤ) + t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ (ν₀ - 1)) := by
          rw [hpow_ν]
          ring
  exact congrArg Int.toNat hstep_z

private lemma step_toNat_d_mul {t : CollatzTriplet} {z : ℤ} (hz : 1 ≤ z) :
    t.step ((t.d : ℤ) * z).toNat = z.toNat := by
  have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
  have hmul_pos : 0 ≤ (t.d : ℤ) * z := by nlinarith
  have hdvd : t.d ∣ ((t.d : ℤ) * z).toNat := by
    refine Int.ofNat_dvd.mp ⟨z, ?_⟩
    rw [Int.toNat_of_nonneg hmul_pos]
  rw [t.step_of_dvd hdvd]
  apply Int.ofNat.inj
  have hd_ne : (t.d : ℤ) ≠ 0 := ne_of_gt hd_pos
  apply mul_left_cancel₀ hd_ne
  simp only [Int.ofNat_eq_natCast]
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, Int.toNat_of_nonneg hmul_pos,
    Int.toNat_of_nonneg (by omega)]

/-- Theorem 3.2, Eq. (21) (`Bouhamidi_ArXiv.tex:581-587`): for any `MapsPosToPos`
triplet satisfying $\beta = \kappa_0(d^{\nu_0} - \alpha)$ with $\nu_0 \ge 1$, for all $a \ge 1$,
$k \ge 0$, and $1 \le r \le d - 1$ with $a d^k + \kappa_0 r \ge 1$,
$$T^{(k)}(a d^k + \kappa_0 r) = \begin{cases}
  a \alpha^{q_0} + \kappa_0 r & \text{if } \nu_0 \mid k, \\
  a \alpha^{q_0 + 1} + \kappa_0 r d^{\nu_0 - r_0} & \text{if } \nu_0 \nmid k,
\end{cases}$$
where $k = q_0 \nu_0 + r_0$ with $0 \le r_0 < \nu_0$. -/
theorem step_iterate_prime_power_sum (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    {ν₀ a k r : ℕ} (hν₀ : 1 ≤ ν₀)
    (hβ : t.β = t.κ₀ * ((t.d : ℤ) ^ ν₀ - (t.α : ℤ)))
    (ha : 1 ≤ a) (hr1 : 1 ≤ r) (hr2 : r ≤ t.d - 1)
    (hn : 1 ≤ (a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)) :
    t.step^[k] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat =
      if ν₀ ∣ k then ((a : ℤ) * (t.α : ℤ) ^ (k / ν₀) + t.κ₀ * (r : ℤ)).toNat
      else
        ((a : ℤ) * (t.α : ℤ) ^ (k / ν₀ + 1) +
          t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ (ν₀ - k % ν₀)).toNat := by
  induction k generalizing a with
  | zero =>
    have hdvd0 : ν₀ ∣ 0 := dvd_zero ν₀
    simp [hdvd0]
  | succ k ih =>
    have had : 1 ≤ a * t.d := Nat.mul_pos (by omega) t.d_pos
    have hd_z : (2 : ℤ) ≤ t.d := Nat.ofNat_le_cast.mpr t.two_le_d
    have hκr := t.one_sub_d_le_κ₀_mul_r hr2
    have hpow_ge1 : (1 : ℤ) ≤ (t.d : ℤ) ^ k := one_le_pow₀ (by omega)
    have had_z : (t.d : ℤ) ≤ ((a * t.d : ℕ) : ℤ) := by
      have ha_z : (1 : ℤ) ≤ a := Nat.one_le_cast.mpr ha
      push_cast
      nlinarith
    have hnd_ad : 1 ≤ ((a * t.d : ℕ) : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ) := by nlinarith
    have harg_eq :
        ((a : ℤ) * (t.d : ℤ) ^ (k + 1) + t.κ₀ * (r : ℤ)) =
          ((a * t.d : ℕ) : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ) := by
      push_cast [pow_succ]
      ring
    rw [Function.iterate_succ_apply', harg_eq, ih had hnd_ad]
    by_cases hdvd : ν₀ ∣ k
    · rw [ite_eq_left hdvd]
      have hrewrite_in :
          (((a * t.d : ℕ) : ℤ) * (t.α : ℤ) ^ (k / ν₀) + t.κ₀ * (r : ℤ)) =
            (((a * t.α ^ (k / ν₀) : ℕ) : ℤ) * (t.d : ℤ) + t.κ₀ * (r : ℤ)) := by
        push_cast
        ring
      have hb : 1 ≤ a * t.α ^ (k / ν₀) := Nat.mul_pos (by omega) (pow_pos t.α_pos _)
      rw [hrewrite_in, t.step_mul_d_add_κ₀_mul hpos hν₀ hβ hb hr1 hr2]
      have hmod0 : k % ν₀ = 0 := Nat.mod_eq_zero_of_dvd hdvd
      by_cases hν1 : ν₀ = 1
      · subst hν1
        rw [ite_eq_left (one_dvd _)]
        simp only [Nat.div_one, pow_succ]
        congr 1
        push_cast
        ring
      · have hν2 : 2 ≤ ν₀ := by omega
        have h1_mod : 1 % ν₀ = 1 := Nat.mod_eq_of_lt hν2
        have hsucc_mod : (k + 1) % ν₀ = 1 := by
          rw [Nat.add_mod, hmod0, zero_add, Nat.mod_mod, h1_mod]
        have hnot_dvd : ¬ ν₀ ∣ (k + 1) := by
          rw [Nat.dvd_iff_mod_eq_zero, hsucc_mod]
          exact one_ne_zero
        have hdm := Nat.div_add_mod k ν₀
        have hk1 : k + 1 = ν₀ * (k / ν₀) + 1 := by omega
        have hdiv_eq : (k + 1) / ν₀ = k / ν₀ := by
          rw [hk1, Nat.mul_add_div (by omega : 0 < ν₀), Nat.div_eq_of_lt hν2, add_zero]
        rw [ite_eq_right hnot_dvd, hdiv_eq, hsucc_mod]
        congr 1
        push_cast [pow_succ]
        ring
    · rw [ite_eq_right hdvd]
      have hr0_pos : 0 < k % ν₀ := Nat.pos_of_ne_zero (fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h))
      have hr0_lt : k % ν₀ < ν₀ := Nat.mod_lt k hν₀
      have hexp_pos : 1 ≤ ν₀ - k % ν₀ := by omega
      have hpow_split :
          (t.d : ℤ) ^ (ν₀ - k % ν₀) = (t.d : ℤ) * (t.d : ℤ) ^ (ν₀ - k % ν₀ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hexp_pos, pow_succ']
      have hfactor :
          ((a * t.d : ℕ) : ℤ) * (t.α : ℤ) ^ (k / ν₀ + 1) +
              t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ (ν₀ - k % ν₀) =
            (t.d : ℤ) * ((a : ℤ) * (t.α : ℤ) ^ (k / ν₀ + 1) +
              t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ (ν₀ - k % ν₀ - 1)) := by
        push_cast [hpow_split]
        ring
      have hquot_pos :
          1 ≤ (a : ℤ) * (t.α : ℤ) ^ (k / ν₀ + 1) +
            t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ (ν₀ - k % ν₀ - 1) := by
        have ha_z : (1 : ℤ) ≤ a := Nat.one_le_cast.mpr ha
        have hα_pos_z : (1 : ℤ) ≤ t.α := Nat.one_le_cast.mpr t.α_pos
        have ha_α : (t.α : ℤ) ≤ (a : ℤ) * (t.α : ℤ) ^ (k / ν₀ + 1) := by
          calc
            (t.α : ℤ) = 1 * (t.α : ℤ) ^ 1 := by ring
            _ ≤ (a : ℤ) * (t.α : ℤ) ^ (k / ν₀ + 1) :=
              mul_le_mul ha_z (pow_le_pow_right₀ hα_pos_z (Nat.le_add_left 1 _))
                (pow_nonneg (by omega) _) (by omega)
        rcases t.κ₀_eq_one_or_neg_one with hκ | hκ
        · rw [hκ, one_mul]
          have hnonneg : 0 ≤ (r : ℤ) * (t.d : ℤ) ^ (ν₀ - k % ν₀ - 1) :=
            mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by omega) _)
          linarith
        · have hcond := (t.mapsPosToPos_iff.mp hpos).resolve_left (by rw [hκ]; decide)
          rw [hκ] at hβ
          have hpow_ν : (t.d : ℤ) ^ ν₀ = (t.d : ℤ) * (t.d : ℤ) ^ (ν₀ - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hν₀, pow_succ']
          have hα_gt : ((t.d : ℤ) - 1) * (t.d : ℤ) ^ (ν₀ - 1) < (t.α : ℤ) := by
            have hlin :
                (t.d : ℤ) * ((t.α : ℤ) - ((t.d : ℤ) - 1) * (t.d : ℤ) ^ (ν₀ - 1)) =
                  (t.α : ℤ) + ((t.d : ℤ) - 1) * t.β := by
              rw [hβ, hpow_ν]
              ring
            nlinarith
          have hr_le : (r : ℤ) ≤ (t.d : ℤ) - 1 := by
            have := Nat.cast_le (α := ℤ).mpr hr2
            omega
          have hpow_le : (t.d : ℤ) ^ (ν₀ - k % ν₀ - 1) ≤ (t.d : ℤ) ^ (ν₀ - 1) :=
            pow_le_pow_right₀ (by omega) (by omega)
          have hsub_le :
              (r : ℤ) * (t.d : ℤ) ^ (ν₀ - k % ν₀ - 1) ≤
                ((t.d : ℤ) - 1) * (t.d : ℤ) ^ (ν₀ - 1) :=
            mul_le_mul hr_le hpow_le (pow_nonneg (by omega) _) (by omega)
          rw [hκ]
          linarith
      rw [hfactor, step_toNat_d_mul hquot_pos]
      by_cases hlast : k % ν₀ + 1 = ν₀
      · have hdm := Nat.div_add_mod k ν₀
        have hmul_eq : k + 1 = ν₀ * (k / ν₀ + 1) := by
          calc
            k + 1 = ν₀ * (k / ν₀) + k % ν₀ + 1 := by rw [hdm]
            _ = ν₀ * (k / ν₀) + ν₀ := by omega
            _ = ν₀ * (k / ν₀ + 1) := by ring
        have hdvd_succ : ν₀ ∣ (k + 1) := ⟨k / ν₀ + 1, hmul_eq⟩
        have hdiv_succ : (k + 1) / ν₀ = k / ν₀ + 1 := by
          rw [hmul_eq, Nat.mul_div_cancel_left _ hν₀]
        have hexp0 : ν₀ - k % ν₀ - 1 = 0 := by omega
        rw [ite_eq_left hdvd_succ, hdiv_succ, hexp0, pow_zero, mul_one]
      · have hr0_lt1 : k % ν₀ + 1 < ν₀ := by omega
        have hdm := Nat.div_add_mod k ν₀
        have hk1 : k + 1 = ν₀ * (k / ν₀) + (k % ν₀ + 1) := by omega
        have hmod_succ : (k + 1) % ν₀ = k % ν₀ + 1 := by
          rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt1]
        have hnot_dvd_succ : ¬ ν₀ ∣ (k + 1) := by
          rw [Nat.dvd_iff_mod_eq_zero, hmod_succ]
          exact Nat.succ_ne_zero _
        have hdiv_succ : (k + 1) / ν₀ = k / ν₀ := by
          rw [hk1, Nat.mul_add_div hν₀, Nat.div_eq_of_lt hr0_lt1, add_zero]
        rw [ite_eq_right hnot_dvd_succ, hdiv_succ, hmod_succ]
        congr 2

/-- Theorem 3.2, Eq. (22) (`Bouhamidi_ArXiv.tex:588-593`): additive stopping-time
formula for prime-power families $\beta = \kappa_0(d^{\nu_0} - \alpha)$ when no early cycle hit
occurs before step $k$. -/
theorem totalStoppingTime_prime_power_sum (t : CollatzTriplet) (hpos : t.MapsPosToPos)
    {ν₀ a k r : ℕ} (hν₀ : 1 ≤ ν₀)
    (hβ : t.β = t.κ₀ * ((t.d : ℤ) ^ ν₀ - (t.α : ℤ)))
    (ha : 1 ≤ a) (hr1 : 1 ≤ r) (hr2 : r ≤ t.d - 1)
    (hn : 1 ≤ (a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ))
    (hno : ∀ j < k,
      t.step^[j] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat ∉ t.cycleMinima) :
    t.totalStoppingTime ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat =
      if ν₀ ∣ k then
        t.totalStoppingTime ((a : ℤ) * (t.α : ℤ) ^ (k / ν₀) + t.κ₀ * (r : ℤ)).toNat + k
      else
        t.totalStoppingTime
          ((a : ℤ) * (t.α : ℤ) ^ (k / ν₀ + 1) +
            t.κ₀ * (r : ℤ) * (t.d : ℤ) ^ (ν₀ - k % ν₀)).toNat + k := by
  rw [t.totalStoppingTime_eq_add_of_no_early_hit hno,
    t.step_iterate_prime_power_sum hpos hν₀ hβ ha hr1 hr2 hn]
  split_ifs <;> rfl

/-! ### 4. Theorem 3.3: Unit-Defect Families $(d, d + 1, -\kappa_0)_{\kappa_0}$ -/

/-- Every triplet with $\alpha = d + 1$ and $\beta = -\kappa_0$ preserves positive integers. -/
theorem mapsPosToPos_of_d_add_one (t : CollatzTriplet) (hα : t.α = t.d + 1)
    (hβ : t.β = -t.κ₀) : t.MapsPosToPos := by
  rw [t.mapsPosToPos_iff]
  rcases t.κ₀_eq_one_or_neg_one with hκ | hκ
  · exact Or.inl hκ
  · right
    have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
    rw [hα, hβ, hκ]
    push_cast
    linarith

/-- Theorem 3.3, Eq. (24) (`Bouhamidi_ArXiv.tex:627-629`): for
$(d, d + 1, -\kappa_0)_{\kappa_0}$, $a \ge 1$, $k \ge 0$, and $1 \le r \le d - 1$ with
$a d^k + \kappa_0 r \ge 1$,
$$T^{(k)}(a d^k + \kappa_0 r) = a \alpha^k + \kappa_0 r.$$
The guard $1 \le a d^k + \kappa_0 r$ is only needed when $k = 0$ and $\kappa_0 = -1$ (see
`step_iterate_d_add_one_of_pos` for $k \ge 1$). -/
theorem step_iterate_d_add_one (t : CollatzTriplet) (hα : t.α = t.d + 1)
    (hβ : t.β = -t.κ₀) {a k r : ℕ} (ha : 1 ≤ a) (hr1 : 1 ≤ r) (hr2 : r ≤ t.d - 1)
    (hn : 1 ≤ (a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)) :
    t.step^[k] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat =
      ((a : ℤ) * (t.α : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat := by
  have hpos := t.mapsPosToPos_of_d_add_one hα hβ
  have hβ' : t.β = t.κ₀ * ((t.d : ℤ) ^ 1 - (t.α : ℤ)) := by
    rw [hβ, hα]
    push_cast
    ring
  have hmain := t.step_iterate_prime_power_sum hpos le_rfl hβ' ha hr1 hr2 hn
  simpa using hmain

/-- Specialization of Theorem 3.3, Eq. (24) (`Bouhamidi_ArXiv.tex:627-629`) for $k \ge 1$, where
$1 \le a d^k + \kappa_0 r$ holds automatically from $a \ge 1$ and $1 \le r \le d - 1$. -/
theorem step_iterate_d_add_one_of_pos (t : CollatzTriplet) (hα : t.α = t.d + 1)
    (hβ : t.β = -t.κ₀) {a k r : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hr1 : 1 ≤ r)
    (hr2 : r ≤ t.d - 1) :
    t.step^[k] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat =
      ((a : ℤ) * (t.α : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat := by
  have hd_z : (2 : ℤ) ≤ t.d := Nat.ofNat_le_cast.mpr t.two_le_d
  have hpow : (t.d : ℤ) ≤ (t.d : ℤ) ^ k := by
    calc (t.d : ℤ) = (t.d : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (t.d : ℤ) ^ k := pow_le_pow_right₀ (by omega) hk
  have ha_z : (1 : ℤ) ≤ a := Nat.one_le_cast.mpr ha
  have had_pow : (t.d : ℤ) ≤ (a : ℤ) * (t.d : ℤ) ^ k := by nlinarith
  have hκr := t.one_sub_d_le_κ₀_mul_r hr2
  exact t.step_iterate_d_add_one hα hβ ha hr1 hr2 (by linarith)

private lemma step_two_d_sub_one_initial (t : CollatzTriplet) (hα : t.α = t.d + 1)
    (hβ : t.β = -t.κ₀) {a k : ℕ} (ha : 1 ≤ a) (hk : 2 < k) :
    t.step^[2] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat =
      ((t.α : ℤ) * (a : ℤ) * (t.d : ℤ) ^ (k - 2) + 2 * t.κ₀).toNat := by
  have hpos := t.mapsPosToPos_of_d_add_one hα hβ
  have hd_z : (2 : ℤ) ≤ t.d := Nat.ofNat_le_cast.mpr t.two_le_d
  have hd_pos : (0 : ℤ) < t.d := by omega
  have hd_ne : (t.d : ℤ) ≠ 0 := ne_of_gt hd_pos
  have ha_z : (1 : ℤ) ≤ a := Nat.one_le_cast.mpr ha
  have hk_ge3 : 3 ≤ k := by omega
  have hpow1 : (t.d : ℤ) ^ k = (t.d : ℤ) * (t.d : ℤ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
  have hpow2 : (t.d : ℤ) ^ (k - 1) = (t.d : ℤ) * (t.d : ℤ) ^ (k - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k - 1), pow_succ']
    congr 2
  have hpow_ge4 : (4 : ℤ) ≤ (t.d : ℤ) ^ (k - 1) := by
    rw [hpow2]
    have hpow_ge2 : (2 : ℤ) ≤ (t.d : ℤ) ^ (k - 2) := by
      calc
        (2 : ℤ) ≤ (t.d : ℤ) ^ 1 := by rw [pow_one]; omega
        _ ≤ (t.d : ℤ) ^ (k - 2) := pow_le_pow_right₀ (by omega) (by omega)
    nlinarith
  have hκ_abs : -(2 * (t.d : ℤ) - 1) ≤ t.κ₀ * (2 * (t.d : ℤ) - 1) := by
    rcases t.κ₀_eq_one_or_neg_one with hκ | hκ <;> rw [hκ] <;> omega
  have harg_pos : 1 ≤ (a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1) := by
    have hterm : 4 * (t.d : ℤ) ≤ (a : ℤ) * (t.d : ℤ) ^ k := by
      rw [hpow1]
      have hmul_a : (4 : ℤ) ≤ (a : ℤ) * (t.d : ℤ) ^ (k - 1) := by nlinarith
      nlinarith
    linarith
  set x₀ : ℕ := ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat
  have hx₀_cast : (x₀ : ℤ) = (a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1) :=
    Int.toNat_of_nonneg (by omega)
  have hx₀_pos : 1 ≤ x₀ := Int.ofNat_le.mp (by omega)
  have hnd : ¬ t.d ∣ x₀ := by
    intro hdvd
    obtain ⟨m, hm⟩ := Int.ofNat_dvd.mpr hdvd
    have h1 :
        (t.d : ℤ) * ((m : ℤ) - (a : ℤ) * (t.d : ℤ) ^ (k - 1) - 2 * t.κ₀) = -t.κ₀ := by
      have : (x₀ : ℤ) = (t.d : ℤ) * ((a : ℤ) * (t.d : ℤ) ^ (k - 1) + 2 * t.κ₀) - t.κ₀ := by
        rw [hx₀_cast, hpow1]
        ring
      linarith
    have h2 :
        (t.d : ℤ) * (t.κ₀ * ((m : ℤ) - (a : ℤ) * (t.d : ℤ) ^ (k - 1) - 2 * t.κ₀)) = -1 := by
      calc
        (t.d : ℤ) * (t.κ₀ * ((m : ℤ) - (a : ℤ) * (t.d : ℤ) ^ (k - 1) - 2 * t.κ₀)) =
            t.κ₀ * ((t.d : ℤ) * ((m : ℤ) - (a : ℤ) * (t.d : ℤ) ^ (k - 1) - 2 * t.κ₀)) := by ring
        _ = -(t.κ₀ * t.κ₀) := by rw [h1]; ring
        _ = -1 := by rw [t.κ₀_mul_κ₀]
    have hd_dvd1 : (t.d : ℤ) ∣ 1 :=
      dvd_neg.mp ⟨t.κ₀ * ((m : ℤ) - (a : ℤ) * (t.d : ℤ) ^ (k - 1) - 2 * t.κ₀), h2.symm⟩
    have := Int.le_of_dvd zero_lt_one hd_dvd1
    omega
  have hmul := t.d_mul_step_of_not_dvd_of_mapsPosToPos hpos hx₀_pos hnd
  have hmod : ((t.κ₀ * (x₀ : ℤ)) % (t.d : ℤ)) = (t.d : ℤ) - 1 := by
    have heq :
        t.κ₀ * (x₀ : ℤ) =
          (t.d : ℤ) * (t.κ₀ * (a : ℤ) * (t.d : ℤ) ^ (k - 1) + 1) + ((t.d : ℤ) - 1) := by
      calc
        t.κ₀ * (x₀ : ℤ) =
            (t.d : ℤ) * (t.κ₀ * (a : ℤ) * (t.d : ℤ) ^ (k - 1)) +
              (t.κ₀ * t.κ₀) * (2 * (t.d : ℤ) - 1) := by
          rw [hx₀_cast, hpow1]
          ring
        _ = (t.d : ℤ) * (t.κ₀ * (a : ℤ) * (t.d : ℤ) ^ (k - 1) + 1) + ((t.d : ℤ) - 1) := by
          rw [t.κ₀_mul_κ₀]
          ring
    rw [heq, Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hstep1_z :
      (t.step x₀ : ℤ) =
        (t.d : ℤ) * ((t.α : ℤ) * (a : ℤ) * (t.d : ℤ) ^ (k - 2) + 2 * t.κ₀) := by
    apply mul_left_cancel₀ hd_ne
    rw [hmul, hmod, hx₀_cast, hβ]
    have hα_z : (t.α : ℤ) = (t.d : ℤ) + 1 := by exact_mod_cast hα
    rw [hα_z, hpow1, hpow2]
    ring
  have hstep1 :
      t.step x₀ =
        ((t.d : ℤ) * ((t.α : ℤ) * (a : ℤ) * (t.d : ℤ) ^ (k - 2) + 2 * t.κ₀)).toNat :=
    congrArg Int.toNat hstep1_z
  have hquot_pos : 1 ≤ (t.α : ℤ) * (a : ℤ) * (t.d : ℤ) ^ (k - 2) + 2 * t.κ₀ := by
    have hα_ge : (3 : ℤ) ≤ t.α := by omega
    have hpow_ge2 : (2 : ℤ) ≤ (t.d : ℤ) ^ (k - 2) := by
      calc
        (2 : ℤ) ≤ (t.d : ℤ) ^ 1 := by rw [pow_one]; omega
        _ ≤ (t.d : ℤ) ^ (k - 2) := pow_le_pow_right₀ (by omega) (by omega)
    have hκ_ge : -2 ≤ 2 * t.κ₀ := by
      rcases t.κ₀_eq_one_or_neg_one with hκ | hκ <;> rw [hκ] <;> omega
    have hαa : (3 : ℤ) ≤ (t.α : ℤ) * (a : ℤ) := by nlinarith
    have hterm : (6 : ℤ) ≤ (t.α : ℤ) * (a : ℤ) * (t.d : ℤ) ^ (k - 2) := by nlinarith
    linarith
  rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, step_toNat_d_mul hquot_pos]

/-- Theorem 3.3, Eq. (25) (`Bouhamidi_ArXiv.tex:631-636`): for
$(d, d + 1, -\kappa_0)_{\kappa_0}$, $a \ge 1$, and $k > 2$,
$$T^{(k)}(a d^k + \kappa_0(2d - 1)) = \begin{cases}
  a \cdot 3^{k - 2} + \kappa_0 & \text{if } d = 2, \\
  a \alpha^{k - 1} + 2 \kappa_0 & \text{if } d > 2.
\end{cases}$$ -/
theorem step_iterate_d_add_one_two_d_sub_one (t : CollatzTriplet) (hα : t.α = t.d + 1)
    (hβ : t.β = -t.κ₀) {a k : ℕ} (ha : 1 ≤ a) (hk : 2 < k) :
    t.step^[k] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat =
      if t.d = 2 then ((a : ℤ) * 3 ^ (k - 2) + t.κ₀).toNat
      else ((a : ℤ) * (t.α : ℤ) ^ (k - 1) + 2 * t.κ₀).toNat := by
  by_cases hd2 : t.d = 2
  · rw [ite_eq_left hd2]
    have hα3 : t.α = 3 := by omega
    have h3 :
        t.step^[3] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat =
          (((3 * a : ℕ) : ℤ) * (t.d : ℤ) ^ (k - 3) + t.κ₀ * (1 : ℕ)).toNat := by
      have h2 := t.step_two_d_sub_one_initial hα hβ ha hk
      have hpow_split : (t.d : ℤ) ^ (k - 2) = (t.d : ℤ) * (t.d : ℤ) ^ (k - 3) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k - 2), pow_succ']
        congr 2
      have hfactor :
          ((t.α : ℤ) * (a : ℤ) * (t.d : ℤ) ^ (k - 2) + 2 * t.κ₀) =
            (t.d : ℤ) * (((3 * a : ℕ) : ℤ) * (t.d : ℤ) ^ (k - 3) + t.κ₀ * (1 : ℕ)) := by
        rw [hpow_split, hα3, hd2]
        push_cast
        ring
      have hquot_pos : 1 ≤ ((3 * a : ℕ) : ℤ) * (t.d : ℤ) ^ (k - 3) + t.κ₀ * (1 : ℕ) := by
        have ha_z : (1 : ℤ) ≤ a := Nat.one_le_cast.mpr ha
        have hd2_z : (t.d : ℤ) = 2 := by exact_mod_cast hd2
        have hpow_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 3) := one_le_pow₀ (by decide)
        have hκ_ge : -1 ≤ t.κ₀ := by
          rcases t.κ₀_eq_one_or_neg_one with hκ | hκ <;> rw [hκ]; omega
        rw [hd2_z]
        push_cast
        have h1 : (1 : ℤ) ≤ (a : ℤ) * (2 : ℤ) ^ (k - 3) :=
          one_le_mul_of_one_le_of_one_le ha_z hpow_ge1
        have hterm : (3 : ℤ) ≤ 3 * (a : ℤ) * (2 : ℤ) ^ (k - 3) := by linarith
        omega
      rw [show (3 : ℕ) = 2 + 1 by decide, Function.iterate_succ_apply', h2, hfactor,
        step_toNat_d_mul hquot_pos]
    have hn_rem : 1 ≤ ((3 * a : ℕ) : ℤ) * (t.d : ℤ) ^ (k - 3) + t.κ₀ * (1 : ℕ) := by
      have ha_z : (1 : ℤ) ≤ a := Nat.one_le_cast.mpr ha
      have hd2_z : (t.d : ℤ) = 2 := by exact_mod_cast hd2
      have hpow_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 3) := one_le_pow₀ (by decide)
      have hκ_ge : -1 ≤ t.κ₀ := by
        rcases t.κ₀_eq_one_or_neg_one with hκ | hκ <;> rw [hκ]; omega
      rw [hd2_z]
      push_cast
      have h1 : (1 : ℤ) ≤ (a : ℤ) * (2 : ℤ) ^ (k - 3) :=
        one_le_mul_of_one_le_of_one_le ha_z hpow_ge1
      have hterm : (3 : ℤ) ≤ 3 * (a : ℤ) * (2 : ℤ) ^ (k - 3) := by linarith
      omega
    have hsplit_it :
        t.step^[k] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat =
          t.step^[k - 3]
            (t.step^[3] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : 3 ≤ k)]
    rw [hsplit_it, h3,
      t.step_iterate_d_add_one hα hβ (by omega : 1 ≤ 3 * a) le_rfl (by omega : 1 ≤ t.d - 1) hn_rem,
      hα3]
    congr 1
    have hk_exp : 1 + (k - 3) = k - 2 := by omega
    calc
      ((3 * a : ℕ) : ℤ) * (3 : ℤ) ^ (k - 3) + t.κ₀ * (1 : ℕ) =
          (a : ℤ) * ((3 : ℤ) ^ 1 * (3 : ℤ) ^ (k - 3)) + t.κ₀ := by
        push_cast
        ring
      _ = (a : ℤ) * (3 : ℤ) ^ (k - 2) + t.κ₀ := by rw [← pow_add, hk_exp]
  · rw [ite_eq_right hd2]
    have hd_ge3 : 3 ≤ t.d := by
      have := t.two_le_d
      omega
    have h2_rew :
        t.step^[2] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat =
          (((t.α * a : ℕ) : ℤ) * (t.d : ℤ) ^ (k - 2) + t.κ₀ * (2 : ℕ)).toNat := by
      rw [t.step_two_d_sub_one_initial hα hβ ha hk]
      congr 1
      push_cast
      ring
    have hn_rem : 1 ≤ ((t.α * a : ℕ) : ℤ) * (t.d : ℤ) ^ (k - 2) + t.κ₀ * (2 : ℕ) := by
      have ha_z : (1 : ℤ) ≤ a := Nat.one_le_cast.mpr ha
      have hα_ge : (4 : ℤ) ≤ t.α := by omega
      have hpow_ge1 : (1 : ℤ) ≤ (t.d : ℤ) ^ (k - 2) :=
        one_le_pow₀ (by omega : (1 : ℤ) ≤ t.d)
      have hκ_ge : -2 ≤ t.κ₀ * (2 : ℕ) := by
        rcases t.κ₀_eq_one_or_neg_one with hκ | hκ <;> rw [hκ] <;> norm_num
      push_cast
      have hαa : (4 : ℤ) ≤ (t.α : ℤ) * (a : ℤ) := by nlinarith
      have hterm : (4 : ℤ) ≤ (t.α : ℤ) * (a : ℤ) * (t.d : ℤ) ^ (k - 2) := by nlinarith
      omega
    have hsplit_it :
        t.step^[k] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat =
          t.step^[k - 2]
            (t.step^[2] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : 2 ≤ k)]
    rw [hsplit_it, h2_rew,
      t.step_iterate_d_add_one hα hβ (Nat.mul_pos t.α_pos (by omega))
        (by decide : 1 ≤ 2) (by omega : 2 ≤ t.d - 1) hn_rem]
    congr 1
    have hk_exp : 1 + (k - 2) = k - 1 := by omega
    calc
      ((t.α * a : ℕ) : ℤ) * (t.α : ℤ) ^ (k - 2) + t.κ₀ * (2 : ℕ) =
          (a : ℤ) * ((t.α : ℤ) ^ 1 * (t.α : ℤ) ^ (k - 2)) + 2 * t.κ₀ := by
        push_cast
        ring
      _ = (a : ℤ) * (t.α : ℤ) ^ (k - 1) + 2 * t.κ₀ := by rw [← pow_add, hk_exp]

/-- Theorem 3.3, Eq. (26) (`Bouhamidi_ArXiv.tex:638-640`): additive
stopping-time formula for $(d, d + 1, -\kappa_0)_{\kappa_0}$ on $a d^k + \kappa_0 r$ when no
early cycle hit occurs before step $k$. The guard $1 \le a d^k + \kappa_0 r$ is only needed when
$k = 0$ and $\kappa_0 = -1$ (see `totalStoppingTime_d_add_one_of_pos` for $k \ge 1$). -/
theorem totalStoppingTime_d_add_one (t : CollatzTriplet) (hα : t.α = t.d + 1)
    (hβ : t.β = -t.κ₀) {a k r : ℕ} (ha : 1 ≤ a) (hr1 : 1 ≤ r) (hr2 : r ≤ t.d - 1)
    (hn : 1 ≤ (a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ))
    (hno : ∀ j < k,
      t.step^[j] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat ∉ t.cycleMinima) :
    t.totalStoppingTime ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat =
      t.totalStoppingTime ((a : ℤ) * (t.α : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat + k := by
  rw [t.totalStoppingTime_eq_add_of_no_early_hit hno,
    t.step_iterate_d_add_one hα hβ ha hr1 hr2 hn]

/-- Specialization of Theorem 3.3, Eq. (26) (`Bouhamidi_ArXiv.tex:638-640`) for $k \ge 1$, where
$1 \le a d^k + \kappa_0 r$ holds automatically from $a \ge 1$ and $1 \le r \le d - 1$. -/
theorem totalStoppingTime_d_add_one_of_pos (t : CollatzTriplet) (hα : t.α = t.d + 1)
    (hβ : t.β = -t.κ₀) {a k r : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hr1 : 1 ≤ r)
    (hr2 : r ≤ t.d - 1)
    (hno : ∀ j < k,
      t.step^[j] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat ∉ t.cycleMinima) :
    t.totalStoppingTime ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat =
      t.totalStoppingTime ((a : ℤ) * (t.α : ℤ) ^ k + t.κ₀ * (r : ℤ)).toNat + k := by
  have hd_z : (2 : ℤ) ≤ t.d := Nat.ofNat_le_cast.mpr t.two_le_d
  have hpow : (t.d : ℤ) ≤ (t.d : ℤ) ^ k := by
    calc (t.d : ℤ) = (t.d : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (t.d : ℤ) ^ k := pow_le_pow_right₀ (by omega) hk
  have ha_z : (1 : ℤ) ≤ a := Nat.one_le_cast.mpr ha
  have had_pow : (t.d : ℤ) ≤ (a : ℤ) * (t.d : ℤ) ^ k := by nlinarith
  have hκr := t.one_sub_d_le_κ₀_mul_r hr2
  exact t.totalStoppingTime_d_add_one hα hβ ha hr1 hr2 (by linarith) hno

/-- Theorem 3.3, Eq. (27) (`Bouhamidi_ArXiv.tex:642-647`): additive
stopping-time formula for $(d, d + 1, -\kappa_0)_{\kappa_0}$ on $a d^k + \kappa_0(2d - 1)$
($k > 2$) when no early cycle hit occurs before step $k$. -/
theorem totalStoppingTime_d_add_one_two_d_sub_one (t : CollatzTriplet) (hα : t.α = t.d + 1)
    (hβ : t.β = -t.κ₀) {a k : ℕ} (ha : 1 ≤ a) (hk : 2 < k)
    (hno : ∀ j < k,
      t.step^[j] ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat ∉
        t.cycleMinima) :
    t.totalStoppingTime ((a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (2 * (t.d : ℤ) - 1)).toNat =
      if t.d = 2 then t.totalStoppingTime ((a : ℤ) * 3 ^ (k - 2) + t.κ₀).toNat + k
      else t.totalStoppingTime ((a : ℤ) * (t.α : ℤ) ^ (k - 1) + 2 * t.κ₀).toNat + k := by
  rw [t.totalStoppingTime_eq_add_of_no_early_hit hno,
    t.step_iterate_d_add_one_two_d_sub_one hα hβ ha hk]
  split_ifs <;> rfl

end CollatzTriplet

end Papers.arxiv_2601_06208
