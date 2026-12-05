module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baby C. J., Kamalika Bhattacharjee,
   "Algebraic Characterization of Reversible First Degree Cellular Automata over
   $\mathbb{Z}_d$", arXiv:2603.05253, https://arxiv.org/abs/2603.05253. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-!
# First Degree Cellular Automata over $\mathbb{Z}_d$: Core Definitions

Core mathematical definitions and algebraic functoriality for one-dimensional, 3-neighborhood,
$d$-state finite first-degree cellular automata (FDCAs) over $\mathbb{Z}_d$ under null boundary
conditions, following Sections 1–3 of Baby C. J. and Kamalika Bhattacharjee,
"Algebraic Characterization of Reversible First Degree Cellular Automata over $\mathbb{Z}_d$"
(`arXiv:2603.05253`).

## Main definitions

- `radical`: the radical $\mathrm{rad}(d) = \prod_{p \mid d} p$ of a natural number $d$.
- `FDCARule`: the eight parameters $\langle c_0, \dots, c_7 \rangle \in (\mathbb{Z}_d)^8$
  defining a first-degree local cellular automaton rule (Definition 2).
- `FDCARule.localRule` and `IsFirstDegreeRule`: the multilinear local rule
  $R(x, y, z) = c_0 xyz + c_1 xy + c_2 xz + c_3 yz + c_4 x + c_5 y + c_6 z + c_7 \pmod d$.
- `globalTransition` and `FDCARule.globalTransition`: the null-boundary global transition
  function $G_n : (\mathbb{Z}_d)^n \to (\mathbb{Z}_d)^n$ on $n$-cell configurations.
- `FDCARule.IsReversibleAt`, `FDCARule.IsReversible`, `FDCARule.IsStrictlyIrreversible`,
  `FDCARule.IsSemiReversible`: finite-lattice reversibility notions (Definition 1 and Section 1).
- `FDCARule.SatisfiesReversibilityConditions`: the three algebraic conditions characterizing
  reversibility for all lattice sizes $n \in \mathbb{N}$ (Section 3, Theorem 1).
- `FDCARule.map`: reduction of an FDCA rule along a ring homomorphism `ZMod d →+* ZMod m`
  for `m ∣ d`, together with CRT decomposition.
-/

public section

namespace Papers.arxiv_2603_05253

/-! ### Radical of a natural number -/

/-- The radical $\mathrm{rad}(d)$ of a natural number $d$: the product of all distinct prime
factors of $d$. -/
@[expose] def radical (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, p

/-- The radical of any natural number is strictly positive. -/
theorem radical_pos (d : ℕ) : 0 < radical d := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

/-- The radical of `d` divides `d`. -/
theorem radical_dvd_self (d : ℕ) : radical d ∣ d :=
  Nat.prod_primeFactors_dvd d

/-- For a prime `p`, `p` divides `radical d` if and only if `p` divides `d` (when `d ≠ 0`). -/
theorem prime_dvd_radical_iff {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime) :
    p ∣ radical d ↔ p ∣ d := by
  constructor
  · exact fun h ↦ dvd_trans h (radical_dvd_self d)
  · intro hpd
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩)

/-- A natural number `a` is divisible by `radical d` if and only if every prime factor of `d`
divides `a`. -/
theorem radical_dvd_iff_forall_prime_dvd {d a : ℕ} (hd : d ≠ 0) :
    radical d ∣ a ↔ ∀ p : ℕ, p.Prime → p ∣ d → p ∣ a := by
  constructor
  · intro h p hp hpd
    exact dvd_trans ((prime_dvd_radical_iff hd hp).mpr hpd) h
  · intro h
    by_cases ha : a = 0
    · subst ha
      exact dvd_zero _
    · rw [radical, Nat.prod_primeFactors_dvd_iff ha]
      intro p hp
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,
          h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), ha⟩

/-- For a prime `p`, `radical p = p`. -/
theorem radical_of_prime {p : ℕ} (hp : p.Prime) : radical p = p := by
  unfold radical
  rw [hp.primeFactors]
  simp

/-- For a prime `p` and `k ≠ 0`, `radical (p ^ k) = p`. -/
theorem radical_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : radical (p ^ k) = p := by
  unfold radical
  rw [Nat.primeFactors_pow p hk, hp.primeFactors]
  simp

/-- For coprime positive naturals `a` and `b`, `radical (a * b) = radical a * radical b`. -/
theorem radical_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    radical (a * b) = radical a * radical b := by
  unfold radical
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
  have h1 : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
  have h2 : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

/-- If `m ∣ d` and `d ≠ 0`, then `radical m ∣ radical d`. -/
theorem radical_dvd_radical_of_dvd {m d : ℕ} (hd : d ≠ 0) (hmd : m ∣ d) :
    radical m ∣ radical d := by
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hd hmd
  rw [radical_dvd_iff_forall_prime_dvd hm]
  intro p hp hpm
  exact (prime_dvd_radical_iff hd hp).mpr (dvd_trans hpm hmd)

/-- For `d ≠ 0`, `radical d = d` if and only if `d` is squarefree. -/
theorem radical_eq_self_iff_squarefree {d : ℕ} (hd : d ≠ 0) :
    radical d = d ↔ Squarefree d := by
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hpd : p ∣ d := dvd_trans (dvd_mul_left p p) hpp
    have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩
    have hprod : ∏ q ∈ d.primeFactors, q = p * ∏ q ∈ d.primeFactors.erase p, q :=
      (Finset.mul_prod_erase d.primeFactors id hmem).symm
    have hpp' : p * p ∣ p * ∏ q ∈ d.primeFactors.erase p, q := by
      rwa [← hprod, ← radical, h]
    have hdvd : p ∣ ∏ q ∈ d.primeFactors.erase p, q :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp hpp'
    have hex : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1
        exact absurd h1 hp.not_dvd_one
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro hmul
        rcases hp.dvd_mul.mp hmul with hpa | hps
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · rcases ih hps with ⟨q, hq, hpq⟩
          exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
    rcases hex (d.primeFactors.erase p) hdvd with ⟨q, hq, hpq⟩
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    exact (Finset.mem_erase.mp hq).1 heq.symm
  · exact Nat.prod_primeFactors_of_squarefree

/-- An element `a : ZMod d` is divisible by `radical d` if and only if it is nilpotent in
`ZMod d`. -/
theorem radical_dvd_val_iff_isNilpotent {d : ℕ} [NeZero d] (a : ZMod d) :
    radical d ∣ a.val ↔ IsNilpotent a := by
  have hd : d ≠ 0 := NeZero.ne d
  constructor
  · intro h
    refine ⟨d, ?_⟩
    have hdvd : d ∣ a.val ^ d :=
      dvd_trans (Nat.dvd_prod_primeFactors_pow_self hd) (pow_dvd_pow_of_dvd h d)
    rw [← ZMod.natCast_zmod_val a, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hdvd
  · rintro ⟨k, hk⟩
    rw [← ZMod.natCast_zmod_val a, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hk
    rw [radical_dvd_iff_forall_prime_dvd hd]
    intro p hp hpd
    exact hp.dvd_of_dvd_pow (dvd_trans hpd hk)

/-- For `a b : ZMod d`, `radical d` divides `(a * b).val` if and only if it divides
`a.val * b.val`. -/
theorem radical_dvd_mul_val_iff {d : ℕ} (a b : ZMod d) :
    radical d ∣ (a * b).val ↔ radical d ∣ a.val * b.val := by
  by_cases hd : d = 0
  · subst hd
    simp [ZMod.val_mul']
  · rw [ZMod.val_mul]
    have hr : radical d ∣ d := radical_dvd_self d
    have hmod := Nat.div_add_mod (a.val * b.val) d
    constructor
    · intro h
      rw [← hmod]
      exact dvd_add (dvd_mul_of_dvd_left hr _) h
    · intro h
      have h1 : radical d ∣ d * (a.val * b.val / d) := dvd_mul_of_dvd_left hr _
      exact (Nat.dvd_add_right h1).mp (hmod.symm ▸ h)

/-! ### First-degree cellular automata and global transition functions -/

/-- The eight parameters $\langle c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7 \rangle \in
(\mathbb{Z}_d)^8$ characterizing a first-degree cellular automaton rule over $\mathbb{Z}_d$
(Definition 2). -/
@[ext]
structure FDCARule (d : ℕ) where
  /-- Coefficient $c_0$ of the cubic term $xyz$. -/
  c0 : ZMod d
  /-- Coefficient $c_1$ of the quadratic term $xy$. -/
  c1 : ZMod d
  /-- Coefficient $c_2$ of the quadratic term $xz$. -/
  c2 : ZMod d
  /-- Coefficient $c_3$ of the quadratic term $yz$. -/
  c3 : ZMod d
  /-- Coefficient $c_4$ of the left-neighbor linear term $x$. -/
  c4 : ZMod d
  /-- Coefficient $c_5$ of the center-cell linear term $y$. -/
  c5 : ZMod d
  /-- Coefficient $c_6$ of the right-neighbor linear term $z$. -/
  c6 : ZMod d
  /-- Constant additive term $c_7$. -/
  c7 : ZMod d
  deriving DecidableEq

instance (d : ℕ) : Inhabited (FDCARule d) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- The local rule $R : (\mathbb{Z}_d)^3 \to \mathbb{Z}_d$ of a first-degree cellular automaton
(Definition 2):
$$R(x, y, z) = c_0 xyz + c_1 xy + c_2 xz + c_3 yz + c_4 x + c_5 y + c_6 z + c_7 \pmod d.$$ -/
@[expose] def FDCARule.localRule {d : ℕ} (r : FDCARule d) (x y z : ZMod d) : ZMod d :=
  r.c0 * x * y * z + r.c1 * x * y + r.c2 * x * z + r.c3 * y * z +
    r.c4 * x + r.c5 * y + r.c6 * z + r.c7

/-- A 3-neighborhood cellular automaton rule $R : (\mathbb{Z}_d)^3 \to \mathbb{Z}_d$ is of
first degree if it can be represented in the form of Definition 2. -/
def IsFirstDegreeRule {d : ℕ} (R : ZMod d → ZMod d → ZMod d → ZMod d) : Prop :=
  ∃ r : FDCARule d, R = r.localRule

/-- The map sending an `FDCARule d` to its local rule function is injective: the eight parameters
in $\mathbb{Z}_d$ are uniquely determined by evaluating $R$ on $\{0, 1\}^3$. -/
theorem FDCARule.localRule_injective {d : ℕ} :
    Function.Injective (FDCARule.localRule (d := d)) := by
  intro r s h
  have hev : ∀ x y z : ZMod d, r.localRule x y z = s.localRule x y z :=
    fun x y z ↦ congrFun (congrFun (congrFun h x) y) z
  have h000 := hev 0 0 0
  have h100 := hev 1 0 0
  have h010 := hev 0 1 0
  have h001 := hev 0 0 1
  have h110 := hev 1 1 0
  have h101 := hev 1 0 1
  have h011 := hev 0 1 1
  have h111 := hev 1 1 1
  simp only [FDCARule.localRule, mul_zero, add_zero, zero_add, mul_one]
    at h000 h100 h010 h001 h110 h101 h011 h111
  have hc7 : r.c7 = s.c7 := h000
  have hc4 : r.c4 = s.c4 := by
    have := congrArg (· - r.c7) h100
    simpa [hc7] using this
  have hc5 : r.c5 = s.c5 := by
    have := congrArg (· - r.c7) h010
    simpa [hc7] using this
  have hc6 : r.c6 = s.c6 := by
    have := congrArg (· - r.c7) h001
    simpa [hc7] using this
  have hc1 : r.c1 = s.c1 := by
    have := congrArg (· - (r.c4 + r.c5 + r.c7)) h110
    simpa [hc4, hc5, hc7, add_assoc] using this
  have hc2 : r.c2 = s.c2 := by
    have := congrArg (· - (r.c4 + r.c6 + r.c7)) h101
    simpa [hc4, hc6, hc7, add_assoc] using this
  have hc3 : r.c3 = s.c3 := by
    have := congrArg (· - (r.c5 + r.c6 + r.c7)) h011
    simpa [hc5, hc6, hc7, add_assoc] using this
  have hc0 : r.c0 = s.c0 := by
    have := congrArg (· - (r.c1 + r.c2 + r.c3 + r.c4 + r.c5 + r.c6 + r.c7)) h111
    simpa [hc1, hc2, hc3, hc4, hc5, hc6, hc7, add_assoc] using this
  ext <;> assumption

/-- An FDCA rule is linear if all nonlinear coefficients $c_0, c_1, c_2, c_3$ vanish in
$\mathbb{Z}_d$. -/
def FDCARule.IsLinear {d : ℕ} (r : FDCARule d) : Prop :=
  r.c0 = 0 ∧ r.c1 = 0 ∧ r.c2 = 0 ∧ r.c3 = 0

/-- Characterization of `FDCARule.IsLinear`. -/
theorem FDCARule.isLinear_iff {d : ℕ} (r : FDCARule d) :
    r.IsLinear ↔ r.c0 = 0 ∧ r.c1 = 0 ∧ r.c2 = 0 ∧ r.c3 = 0 :=
  Iff.rfl

/-- The left neighbor of cell `i` in an `n`-cell configuration under null boundary conditions. -/
@[expose] def leftNeighbor {d n : ℕ} (u : Fin n → ZMod d) (i : Fin n) : ZMod d :=
  if _ : 0 < i.val then u ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0

/-- At the leftmost cell (`i.val = 0`), the null-boundary left neighbor is `0`. -/
theorem leftNeighbor_of_zero {d n : ℕ} (u : Fin n → ZMod d) {i : Fin n} (hi : i.val = 0) :
    leftNeighbor u i = 0 := by
  have hnot : ¬ 0 < i.val := by omega
  simp only [leftNeighbor, hnot, ↓reduceDIte]

/-- At any interior or right-boundary cell (`0 < i.val`), the left neighbor is `u (i - 1)`. -/
theorem leftNeighbor_of_pos {d n : ℕ} (u : Fin n → ZMod d) {i : Fin n} (hi : 0 < i.val) :
    leftNeighbor u i = u ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  simp only [leftNeighbor, hi, ↓reduceDIte]

/-- For the all-zero configuration, every cell has left neighbor `0`. -/
theorem leftNeighbor_zero_config {d n : ℕ} (i : Fin n) :
    leftNeighbor (0 : Fin n → ZMod d) i = 0 := by
  dsimp [leftNeighbor]
  split_ifs <;> rfl

/-- The right neighbor of cell `i` in an `n`-cell configuration under null boundary conditions. -/
@[expose] def rightNeighbor {d n : ℕ} (u : Fin n → ZMod d) (i : Fin n) : ZMod d :=
  if h : i.val + 1 < n then u ⟨i.val + 1, h⟩ else 0

/-- At any interior or left-boundary cell (`i.val + 1 < n`), the right neighbor is `u (i + 1)`. -/
theorem rightNeighbor_of_lt {d n : ℕ} (u : Fin n → ZMod d) {i : Fin n} (hi : i.val + 1 < n) :
    rightNeighbor u i = u ⟨i.val + 1, hi⟩ := by
  simp only [rightNeighbor, hi, ↓reduceDIte]

/-- At the rightmost cell (`¬ i.val + 1 < n`), the null-boundary right neighbor is `0`. -/
theorem rightNeighbor_of_not_lt {d n : ℕ} (u : Fin n → ZMod d) {i : Fin n}
    (hi : ¬ i.val + 1 < n) : rightNeighbor u i = 0 := by
  simp only [rightNeighbor, hi, ↓reduceDIte]

/-- For the all-zero configuration, every cell has right neighbor `0`. -/
theorem rightNeighbor_zero_config {d n : ℕ} (i : Fin n) :
    rightNeighbor (0 : Fin n → ZMod d) i = 0 := by
  dsimp [rightNeighbor]
  split_ifs <;> rfl

/-- The global transition function $G_n : (\mathbb{Z}_d)^n \to (\mathbb{Z}_d)^n$ of a
3-neighborhood cellular automaton with local rule $R$ on an $n$-cell lattice under null
boundary conditions (Section 2). -/
@[expose] def globalTransition {d : ℕ} (R : ZMod d → ZMod d → ZMod d → ZMod d) (n : ℕ)
    (u : Fin n → ZMod d) : Fin n → ZMod d :=
  fun i ↦ R (leftNeighbor u i) (u i) (rightNeighbor u i)

/-- The global transition function $G_n : (\mathbb{Z}_d)^n \to (\mathbb{Z}_d)^n$ of an FDCA
rule `r` under null boundary conditions. -/
@[expose] def FDCARule.globalTransition {d : ℕ} (r : FDCARule d) (n : ℕ) :
    (Fin n → ZMod d) → (Fin n → ZMod d) :=
  Papers.arxiv_2603_05253.globalTransition r.localRule n

/-- Pointwise evaluation formula for an FDCA global transition function. -/
theorem FDCARule.globalTransition_apply {d n : ℕ} (r : FDCARule d) (u : Fin n → ZMod d)
    (i : Fin n) :
    r.globalTransition n u i = r.localRule (leftNeighbor u i) (u i) (rightNeighbor u i) :=
  rfl

/-- Polynomial expansion of the local rule `FDCARule.localRule` for a linear FDCA rule
(`c0 = c1 = c2 = c3 = 0`). -/
theorem FDCARule.localRule_of_isLinear {d : ℕ} {r : FDCARule d} (hl : r.IsLinear)
    (x y z : ZMod d) :
    r.localRule x y z = r.c4 * x + r.c5 * y + r.c6 * z + r.c7 := by
  rcases hl with ⟨hc0, hc1, hc2, hc3⟩
  simp only [FDCARule.localRule, hc0, hc1, hc2, hc3, zero_mul, zero_add]

/-- Integer-lift evaluation of `FDCARule.localRule` modulo `d`. -/
theorem FDCARule.intCast_val_localRule {d : ℕ} [NeZero d] (r : FDCARule d) (x y z : ZMod d) :
    (((r.c0.val : ℤ) * (x.val : ℤ) * (y.val : ℤ) * (z.val : ℤ) +
      (r.c1.val : ℤ) * (x.val : ℤ) * (y.val : ℤ) +
      (r.c2.val : ℤ) * (x.val : ℤ) * (z.val : ℤ) +
      (r.c3.val : ℤ) * (y.val : ℤ) * (z.val : ℤ) +
      (r.c4.val : ℤ) * (x.val : ℤ) +
      (r.c5.val : ℤ) * (y.val : ℤ) +
      (r.c6.val : ℤ) * (z.val : ℤ) +
      (r.c7.val : ℤ) : ℤ) : ZMod d) = r.localRule x y z := by
  simp only [FDCARule.localRule, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- Evaluation of the 1-cell FDCA transition function at cell `0`. -/
theorem FDCARule.globalTransition_one_zero {d : ℕ} (r : FDCARule d) (u : Fin 1 → ZMod d) :
    r.globalTransition 1 u 0 = r.c5 * u 0 + r.c7 := by
  simp only [FDCARule.globalTransition, Papers.arxiv_2603_05253.globalTransition,
    FDCARule.localRule, leftNeighbor, rightNeighbor]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, mul_zero, zero_mul,
    add_zero, zero_add]

/-- Evaluation of the 2-cell FDCA transition function at cell `0`. -/
theorem FDCARule.globalTransition_two_zero {d : ℕ} (r : FDCARule d) (u : Fin 2 → ZMod d) :
    r.globalTransition 2 u ⟨0, by decide⟩ =
      r.c3 * u 0 * u 1 + r.c5 * u 0 + r.c6 * u 1 + r.c7 := by
  simp only [FDCARule.globalTransition, Papers.arxiv_2603_05253.globalTransition,
    FDCARule.localRule, leftNeighbor, rightNeighbor]
  simp only [lt_self_iff_false, ↓reduceDIte, Nat.one_lt_ofNat, mul_zero,
    zero_mul, zero_add, add_zero]
  rfl

/-- Evaluation of the 2-cell FDCA transition function at cell `1`. -/
theorem FDCARule.globalTransition_two_one {d : ℕ} (r : FDCARule d) (u : Fin 2 → ZMod d) :
    r.globalTransition 2 u ⟨1, by decide⟩ =
      r.c1 * u 0 * u 1 + r.c4 * u 0 + r.c5 * u 1 + r.c7 := by
  simp only [FDCARule.globalTransition, Papers.arxiv_2603_05253.globalTransition,
    FDCARule.localRule, leftNeighbor, rightNeighbor]
  simp only [Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self, Nat.reduceAdd, lt_self_iff_false,
    mul_zero, add_zero, zero_add]
  rfl

/-- Evaluation of the 3-cell FDCA transition function at cell `0`. -/
theorem FDCARule.globalTransition_three_zero {d : ℕ} (r : FDCARule d) (u : Fin 3 → ZMod d) :
    r.globalTransition 3 u ⟨0, by decide⟩ =
      r.c3 * u 0 * u 1 + r.c5 * u 0 + r.c6 * u 1 + r.c7 := by
  simp only [FDCARule.globalTransition, Papers.arxiv_2603_05253.globalTransition,
    FDCARule.localRule, leftNeighbor, rightNeighbor]
  simp only [lt_self_iff_false, ↓reduceDIte, Nat.one_lt_ofNat, mul_zero,
    zero_mul, zero_add, add_zero]
  rfl

/-- Evaluation of the 3-cell FDCA transition function at cell `1`. -/
theorem FDCARule.globalTransition_three_one {d : ℕ} (r : FDCARule d) (u : Fin 3 → ZMod d) :
    r.globalTransition 3 u ⟨1, by decide⟩ =
      r.c0 * u 0 * u 1 * u 2 + r.c1 * u 0 * u 1 + r.c2 * u 0 * u 2 + r.c3 * u 1 * u 2 +
        r.c4 * u 0 + r.c5 * u 1 + r.c6 * u 2 + r.c7 := by
  simp only [FDCARule.globalTransition, Papers.arxiv_2603_05253.globalTransition,
    FDCARule.localRule, leftNeighbor, rightNeighbor]
  simp only [Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self, Nat.reduceAdd, Nat.reduceLT]
  rfl

/-- Evaluation of the 3-cell FDCA transition function at cell `2`. -/
theorem FDCARule.globalTransition_three_two {d : ℕ} (r : FDCARule d) (u : Fin 3 → ZMod d) :
    r.globalTransition 3 u ⟨2, by decide⟩ =
      r.c1 * u 1 * u 2 + r.c4 * u 1 + r.c5 * u 2 + r.c7 := by
  simp only [FDCARule.globalTransition, Papers.arxiv_2603_05253.globalTransition,
    FDCARule.localRule, leftNeighbor, rightNeighbor]
  simp only [Nat.ofNat_pos, ↓reduceDIte, Nat.reduceSub, Nat.reduceAdd, lt_self_iff_false,
    mul_zero, add_zero, zero_add]
  rfl

/-- Evaluation of a purely `c2, c5, c7` local rule (`c0 = c1 = c3 = c4 = c6 = 0`). -/
theorem FDCARule.localRule_of_c2_c5 {d : ℕ} {r : FDCARule d}
    (hc0 : r.c0 = 0) (hc1 : r.c1 = 0) (hc3 : r.c3 = 0) (hc4 : r.c4 = 0) (hc6 : r.c6 = 0)
    (x y z : ZMod d) :
    r.localRule x y z = r.c2 * x * z + r.c5 * y + r.c7 := by
  simp only [FDCARule.localRule, hc0, hc1, hc3, hc4, hc6, zero_mul, zero_add, add_zero]

/-- A finite FDCA of lattice size `n` is reversible if its global transition function $G_n$ is
bijective (Definition 1). -/
def FDCARule.IsReversibleAt {d : ℕ} (r : FDCARule d) (n : ℕ) : Prop :=
  Function.Bijective (r.globalTransition n)

/-- Reversibility at lattice size `n` is equivalent to bijectivity of `r.globalTransition n`. -/
theorem FDCARule.isReversibleAt_iff_bijective {d : ℕ} (r : FDCARule d) (n : ℕ) :
    r.IsReversibleAt n ↔ Function.Bijective (r.globalTransition n) :=
  Iff.rfl

/-- A reversible FDCA at lattice size `n` has injective global transition function. -/
theorem FDCARule.IsReversibleAt.injective {d n : ℕ} {r : FDCARule d} (h : r.IsReversibleAt n) :
    Function.Injective (r.globalTransition n) :=
  h.1

/-- A reversible FDCA at lattice size `n` has surjective global transition function. -/
theorem FDCARule.IsReversibleAt.surjective {d n : ℕ} {r : FDCARule d} (h : r.IsReversibleAt n) :
    Function.Surjective (r.globalTransition n) :=
  h.2

/-- Definition 1 equivalence: `r` is reversible at lattice size `n` if and only if every
configuration `y` has a unique predecessor `x` under `r.globalTransition n`. -/
theorem FDCARule.isReversibleAt_iff_existsUnique {d : ℕ} (r : FDCARule d) (n : ℕ) :
    r.IsReversibleAt n ↔ ∀ y : Fin n → ZMod d, ∃! x : Fin n → ZMod d,
      r.globalTransition n x = y :=
  Function.bijective_iff_existsUnique _

/-- On the finite configuration space `(Fin n → ZMod d)` (`d ≠ 0`), reversibility at `n` is
equivalent to injectivity of `r.globalTransition n`. -/
theorem FDCARule.isReversibleAt_iff_injective {d : ℕ} [NeZero d] (r : FDCARule d) (n : ℕ) :
    r.IsReversibleAt n ↔ Function.Injective (r.globalTransition n) :=
  (Finite.injective_iff_bijective (f := r.globalTransition n)).symm

/-- Every FDCA rule is trivially reversible at lattice size `0`. -/
theorem FDCARule.isReversibleAt_zero {d : ℕ} (r : FDCARule d) : r.IsReversibleAt 0 := by
  refine ⟨fun u v _ ↦ funext fun i ↦ Fin.elim0 i, fun y ↦ ⟨y, funext fun i ↦ Fin.elim0 i⟩⟩

/-- An FDCA rule is reversible if it is reversible for every lattice size $n \in \mathbb{N}$
(Sections 1–2). -/
def FDCARule.IsReversible {d : ℕ} (r : FDCARule d) : Prop :=
  ∀ n : ℕ, r.IsReversibleAt n

/-- Characterization of global reversibility as reversibility at every lattice size `n`. -/
theorem FDCARule.isReversible_iff {d : ℕ} (r : FDCARule d) :
    r.IsReversible ↔ ∀ n : ℕ, r.IsReversibleAt n :=
  Iff.rfl

/-- If an FDCA rule is reversible, it is reversible at any specific lattice size `n`. -/
theorem FDCARule.IsReversible.at {d : ℕ} {r : FDCARule d} (h : r.IsReversible) (n : ℕ) :
    r.IsReversibleAt n :=
  h n

/-- Reversibility for all `n : ℕ` is equivalent to reversibility for all positive `n`. -/
theorem FDCARule.isReversible_iff_forall_pos {d : ℕ} (r : FDCARule d) :
    r.IsReversible ↔ ∀ n : ℕ, 0 < n → r.IsReversibleAt n := by
  constructor
  · intro h n _
    exact h n
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact r.isReversibleAt_zero
    · exact h n hn

/-- An FDCA rule is strictly irreversible if it is irreversible for every positive lattice size
$n \ge 1$ (Section 1). -/
def FDCARule.IsStrictlyIrreversible {d : ℕ} (r : FDCARule d) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ r.IsReversibleAt n

/-- Characterization of strict irreversibility. -/
theorem FDCARule.isStrictlyIrreversible_iff {d : ℕ} (r : FDCARule d) :
    r.IsStrictlyIrreversible ↔ ∀ n : ℕ, 0 < n → ¬ r.IsReversibleAt n :=
  Iff.rfl

/-- An FDCA rule is semi-reversible if it is reversible for some positive lattice size and
irreversible for some positive lattice size (Section 1). -/
def FDCARule.IsSemiReversible {d : ℕ} (r : FDCARule d) : Prop :=
  (∃ n : ℕ, 0 < n ∧ r.IsReversibleAt n) ∧ (∃ n : ℕ, 0 < n ∧ ¬ r.IsReversibleAt n)

/-- Characterization of semi-reversibility. -/
theorem FDCARule.isSemiReversible_iff {d : ℕ} (r : FDCARule d) :
    r.IsSemiReversible ↔
      (∃ n : ℕ, 0 < n ∧ r.IsReversibleAt n) ∧ (∃ n : ℕ, 0 < n ∧ ¬ r.IsReversibleAt n) :=
  Iff.rfl

/-- The three algebraic reversibility conditions of Section 3 and Theorem 1 for an FDCA rule
over $\mathbb{Z}_d$:
1. $\gcd(c_5, d) = 1$,
2. $c_0, c_1, c_2, c_3 \equiv 0 \pmod{\mathrm{rad}(d)}$,
3. $c_4 \cdot c_6 \equiv 0 \pmod{\mathrm{rad}(d)}$. -/
def FDCARule.SatisfiesReversibilityConditions {d : ℕ} (r : FDCARule d) : Prop :=
  Nat.gcd r.c5.val d = 1 ∧
    radical d ∣ r.c0.val ∧
    radical d ∣ r.c1.val ∧
    radical d ∣ r.c2.val ∧
    radical d ∣ r.c3.val ∧
    radical d ∣ r.c4.val * r.c6.val

/-- Expanded characterization of `FDCARule.SatisfiesReversibilityConditions`. -/
theorem FDCARule.satisfiesReversibilityConditions_iff {d : ℕ} (r : FDCARule d) :
    r.SatisfiesReversibilityConditions ↔
      Nat.gcd r.c5.val d = 1 ∧
        radical d ∣ r.c0.val ∧
        radical d ∣ r.c1.val ∧
        radical d ∣ r.c2.val ∧
        radical d ∣ r.c3.val ∧
        radical d ∣ r.c4.val * r.c6.val :=
  Iff.rfl

/-! ### Reduction modulo divisors and CRT decomposition -/

/-- Reduction of an FDCA rule over $\mathbb{Z}_d$ to an FDCA rule over $\mathbb{Z}_m$ along the
canonical ring homomorphism `ZMod.castHom hmd (ZMod m)` whenever `m ∣ d`. -/
@[expose] def FDCARule.map {d m : ℕ} (hmd : m ∣ d) (r : FDCARule d) : FDCARule m where
  c0 := ZMod.castHom hmd (ZMod m) r.c0
  c1 := ZMod.castHom hmd (ZMod m) r.c1
  c2 := ZMod.castHom hmd (ZMod m) r.c2
  c3 := ZMod.castHom hmd (ZMod m) r.c3
  c4 := ZMod.castHom hmd (ZMod m) r.c4
  c5 := ZMod.castHom hmd (ZMod m) r.c5
  c6 := ZMod.castHom hmd (ZMod m) r.c6
  c7 := ZMod.castHom hmd (ZMod m) r.c7

/-- Evaluating the local rule commutes with reduction modulo a divisor `m ∣ d`. -/
theorem FDCARule.localRule_map {d m : ℕ} (hmd : m ∣ d) (r : FDCARule d) (x y z : ZMod d) :
    (r.map hmd).localRule (ZMod.castHom hmd (ZMod m) x) (ZMod.castHom hmd (ZMod m) y)
        (ZMod.castHom hmd (ZMod m) z) =
      ZMod.castHom hmd (ZMod m) (r.localRule x y z) := by
  simp only [FDCARule.localRule, FDCARule.map, map_add, map_mul]

/-- The global transition function commutes with pointwise reduction modulo `m ∣ d`. -/
theorem FDCARule.globalTransition_map {d m : ℕ} (hmd : m ∣ d) (r : FDCARule d) (n : ℕ)
    (u : Fin n → ZMod d) :
    (r.map hmd).globalTransition n (fun i ↦ ZMod.castHom hmd (ZMod m) (u i)) =
      fun i ↦ ZMod.castHom hmd (ZMod m) (r.globalTransition n u i) := by
  funext i
  simp only [FDCARule.globalTransition, Papers.arxiv_2603_05253.globalTransition, leftNeighbor,
    rightNeighbor]
  split_ifs
  · exact r.localRule_map hmd _ _ _
  · rw [← map_zero (ZMod.castHom hmd (ZMod m))]
    exact r.localRule_map hmd _ _ _
  · rw [← map_zero (ZMod.castHom hmd (ZMod m))]
    exact r.localRule_map hmd _ _ _
  · rw [← map_zero (ZMod.castHom hmd (ZMod m))]
    exact r.localRule_map hmd _ _ _

/-- Reversibility at lattice size `n` descends along any divisor `m ∣ d` (`m ≠ 0`). -/
theorem FDCARule.IsReversibleAt.map {d m : ℕ} [NeZero m] {hmd : m ∣ d} {r : FDCARule d} {n : ℕ}
    (hr : r.IsReversibleAt n) : (r.map hmd).IsReversibleAt n := by
  have hsurj : Function.Surjective ((r.map hmd).globalTransition n) := by
    intro y
    have hcast : Function.Surjective (ZMod.castHom hmd (ZMod m)) := ZMod.castHom_surjective hmd
    have hlift : ∃ y' : Fin n → ZMod d, ∀ i, ZMod.castHom hmd (ZMod m) (y' i) = y i := by
      choose f hf using fun i ↦ hcast (y i)
      exact ⟨f, hf⟩
    rcases hlift with ⟨y', hy'⟩
    rcases hr.2 y' with ⟨x', hx'⟩
    refine ⟨fun i ↦ ZMod.castHom hmd (ZMod m) (x' i), ?_⟩
    rw [r.globalTransition_map hmd n x', hx']
    exact funext hy'
  exact (Finite.surjective_iff_bijective (f := (r.map hmd).globalTransition n)).mp hsurj

/-- Reversibility for all lattice sizes descends along any divisor `m ∣ d` (`m ≠ 0`). -/
theorem FDCARule.IsReversible.map {d m : ℕ} [NeZero m] {hmd : m ∣ d} {r : FDCARule d}
    (hr : r.IsReversible) : (r.map hmd).IsReversible :=
  fun n ↦ (hr n).map

/-- Chinese Remainder Theorem decomposition for global transitions: for coprime `a` and `b`,
reversibility at lattice size `n` over `ZMod (a * b)` is equivalent to simultaneous
reversibility over `ZMod a` and `ZMod b`. -/
theorem FDCARule.isReversibleAt_mul_iff_of_coprime {a b : ℕ} [NeZero a] [NeZero b]
    (hcop : a.Coprime b) (r : FDCARule (a * b)) (n : ℕ) :
    r.IsReversibleAt n ↔
      (r.map (dvd_mul_right a b)).IsReversibleAt n ∧
        (r.map (dvd_mul_left b a)).IsReversibleAt n := by
  have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  constructor
  · intro hr
    exact ⟨hr.map, hr.map⟩
  · rintro ⟨ha, hb⟩
    rw [r.isReversibleAt_iff_injective]
    intro u v huv
    have hfa : (r.map (dvd_mul_right a b)).globalTransition n
          (fun i ↦ ZMod.castHom (dvd_mul_right a b) (ZMod a) (u i)) =
        (r.map (dvd_mul_right a b)).globalTransition n
          (fun i ↦ ZMod.castHom (dvd_mul_right a b) (ZMod a) (v i)) := by
      rw [r.globalTransition_map, r.globalTransition_map, huv]
    have hfb : (r.map (dvd_mul_left b a)).globalTransition n
          (fun i ↦ ZMod.castHom (dvd_mul_left b a) (ZMod b) (u i)) =
        (r.map (dvd_mul_left b a)).globalTransition n
          (fun i ↦ ZMod.castHom (dvd_mul_left b a) (ZMod b) (v i)) := by
      rw [r.globalTransition_map, r.globalTransition_map, huv]
    have hua := ha.1 hfa
    have hub := hb.1 hfb
    have hfst : (RingHom.fst (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_right a b) (ZMod a) := Subsingleton.elim _ _
    have hsnd : (RingHom.snd (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_left b a) (ZMod b) := Subsingleton.elim _ _
    funext i
    apply (ZMod.chineseRemainder hcop).injective
    apply Prod.ext
    · have h1 := congrArg (fun f ↦ f (u i)) hfst
      have h2 := congrArg (fun f ↦ f (v i)) hfst
      exact (h1.trans (congrFun hua i)).trans h2.symm
    · have h1 := congrArg (fun f ↦ f (u i)) hsnd
      have h2 := congrArg (fun f ↦ f (v i)) hsnd
      exact (h1.trans (congrFun hub i)).trans h2.symm

/-- If `r` satisfies the three reversibility conditions over `ZMod d`, then its reduction
`r.map hmd` satisfies them over `ZMod m` for any divisor `m ∣ d` (`d ≠ 0`). -/
theorem FDCARule.SatisfiesReversibilityConditions.map {d m : ℕ} [NeZero d] [NeZero m]
    {hmd : m ∣ d} {r : FDCARule d} (hr : r.SatisfiesReversibilityConditions) :
    (r.map hmd).SatisfiesReversibilityConditions := by
  have hd : d ≠ 0 := NeZero.ne d
  have hcast_dvd : ∀ x : ZMod d, radical d ∣ x.val →
      radical m ∣ (ZMod.castHom hmd (ZMod m) x).val := by
    intro x hx
    have hval : (ZMod.castHom hmd (ZMod m) x).val = x.val % m := by
      calc (ZMod.castHom hmd (ZMod m) x).val
          = (ZMod.castHom hmd (ZMod m) (x.val : ZMod d)).val := by rw [ZMod.natCast_zmod_val]
        _ = (x.val : ZMod m).val := by rw [map_natCast]
        _ = x.val % m := ZMod.val_natCast m x.val
    rw [hval]
    have hrm_m : radical m ∣ m := radical_dvd_self m
    have hrm_x : radical m ∣ x.val := dvd_trans (radical_dvd_radical_of_dvd hd hmd) hx
    have hmod := Nat.div_add_mod x.val m
    have h1 : radical m ∣ m * (x.val / m) := dvd_mul_of_dvd_left hrm_m _
    exact (Nat.dvd_add_right h1).mp (hmod.symm ▸ hrm_x)
  rcases hr with ⟨hc5, hc0, hc1, hc2, hc3, hc46⟩
  refine ⟨?_, hcast_dvd _ hc0, hcast_dvd _ hc1, hcast_dvd _ hc2, hcast_dvd _ hc3, ?_⟩
  · have hunit : IsUnit r.c5 := by
      rw [← ZMod.natCast_zmod_val r.c5, ZMod.isUnit_iff_coprime]
      exact hc5
    have hunit_m : IsUnit (r.map hmd).c5 := hunit.map (ZMod.castHom hmd (ZMod m))
    rw [← ZMod.natCast_zmod_val (r.map hmd).c5, ZMod.isUnit_iff_coprime] at hunit_m
    exact hunit_m
  · rw [← radical_dvd_mul_val_iff]
    have hmul : (r.map hmd).c4 * (r.map hmd).c6 = ZMod.castHom hmd (ZMod m) (r.c4 * r.c6) := by
      simp [FDCARule.map, map_mul]
    rw [hmul]
    exact hcast_dvd (r.c4 * r.c6) ((radical_dvd_mul_val_iff r.c4 r.c6).mpr hc46)

end Papers.arxiv_2603_05253
