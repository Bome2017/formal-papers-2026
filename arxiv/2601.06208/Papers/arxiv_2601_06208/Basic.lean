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

public import PaperLib.NumberTheory.Collatz.StoppingTime
public import Mathlib.Data.Set.Card

/-!
# General Collatz-Like Triplets, Cycles, Admissibility, and Base Cases

This module formalizes Section 1 of Abderrahman Bouhamidi, *"An Extension of the Collatz
Conjecture modulo $2^p+2^q$"* (`arXiv:2601.06208v1`):

1. **General Collatz-like triplets and step maps**: `CollatzTriplet` encoding parameters
   $(d, \alpha, \beta)_{\kappa_0}$ with $\alpha > d \ge 2$, $\beta \in \mathbb{Z}$,
   $\kappa_0 \in \{+1, -1\}$, $d \nmid \alpha$, $d \nmid \beta$, and the integer well-definedness
   condition $\alpha + \kappa_0 \beta > (\kappa_0 - 1)/2$ and $d \mid (\alpha + \kappa_0 \beta)$,
   together with the associated map `CollatzTriplet.step`.
2. **Trajectories, cycles, and admissibility**: `CollatzTriplet.trajectory`,
   `CollatzTriplet.IsCycle`, `CollatzTriplet.cycles`, `CollatzTriplet.IsAdmissible`,
   `CollatzTriplet.IsWeaklyAdmissible`, `CollatzTriplet.IsStronglyAdmissible`, and
   `CollatzTriplet.HasOrder`, along with boundedness vs. cycle-entry characterizations.
3. **Classical Collatz and modulo-10 cases**: `classicalCollatzTriplet` $(2, 3, 1)_+$ (proved
   equivalent to `Nat.collatzStep` and `Nat.CollatzConjecture`) and `modTenTriplet` $(10, 12, 8)_+$
   with its cycle $\Omega(4) = (4 \to 8 \to 16 \to 24 \to 32 \to 40 \to 4)$ and sample trajectories
   from $75$ and $135$.

## Main declarations

- `Papers.arxiv_2601_06208.CollatzTriplet`, `CollatzTriplet.step`, `CollatzTriplet.step_zero`,
  `CollatzTriplet.step_of_dvd`, `CollatzTriplet.step_of_not_dvd`,
  `CollatzTriplet.step_pos_of_κ₀_one`, `CollatzTriplet.step_iterate_pos_of_κ₀_one`.
- `CollatzTriplet.trajectory`, `CollatzTriplet.IsCycle`, `CollatzTriplet.cycles`,
  `CollatzTriplet.IsAdmissible`, `CollatzTriplet.IsWeaklyAdmissible`,
  `CollatzTriplet.IsStronglyAdmissible`, `CollatzTriplet.HasOrder`,
  `CollatzTriplet.exists_cycle_of_bddAbove_trajectory`,
  `CollatzTriplet.isStronglyAdmissible_of_hits_cycles`.
- `classicalCollatzTriplet`, `classicalCollatzTriplet_step_eq`,
  `classicalCollatzTripletConjecture_iff_collatzConjecture`.
- `modTenStep`, `modTenStep_eq_reduced`, `modTenTriplet`, `modTenTriplet_step_eq`,
  `ModTenCollatzConjecture`, `ModTenTripletConjecture`,
  `modTenCollatzConjecture_of_modTenTripletConjecture`.

## Source correspondence

- `Bouhamidi_ArXiv.tex` (`arXiv:2601.06208v1`, Section 1):
  - Eq. (1) (`Bouhamidi_ArXiv.tex:103-108`): `classicalCollatzTriplet`,
    `classicalCollatzTriplet_step_eq`.
  - Conjecture 1.1 (`Bouhamidi_ArXiv.tex:122-130`), Eqs. (2)–(3) (`133-145`), and
    Conjecture 1.3 (`209-212`): `modTenStep`, `modTenStep_eq_reduced`, `ModTenCollatzConjecture`,
    `modTenTriplet`, `ModTenTripletConjecture`.
  - Eqs. (4)–(5) (`Bouhamidi_ArXiv.tex:170-180`): `CollatzTriplet`, `CollatzTriplet.step`.
  - Definition 1.1 (`Bouhamidi_ArXiv.tex:190-199`): `CollatzTriplet.IsAdmissible`,
    `CollatzTriplet.IsWeaklyAdmissible`, `CollatzTriplet.IsStronglyAdmissible`,
    `CollatzTriplet.HasOrder`.

## Formalization notes

- In Section 1 (Eq. (5), `Bouhamidi_ArXiv.tex:177-180`), the condition $\alpha + \kappa_0 \beta >
  (\kappa_0 - 1)/2$ and $d \mid (\alpha + \kappa_0 \beta)$ is stated to be necessary and
  sufficient for $T$ to map $\{1, 2, \ldots\}$ into $\{1, 2, \ldots\}$. For $\kappa_0 = 1$ (and for
  $\kappa_0 = -1$ whenever $\alpha + (d - 1)\beta > 0$) this holds; for $\kappa_0 = -1$ and
  $\beta < 0$ (such as $(d, \alpha, \beta) = (3, 4, -2)$), $T(1)$ can vanish. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_06208

private lemma iterate_mul_period {f : ℕ → ℕ} {x k : ℕ} (hper : f^[k] x = x) (q : ℕ) :
    f^[q * k] x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]

private lemma iterate_mod_period {f : ℕ → ℕ} {x k : ℕ} (hper : f^[k] x = x) (m : ℕ) :
    f^[m % k] x = f^[m] x := by
  calc
    f^[m % k] x = f^[m % k] (f^[m / k * k] x) := by rw [iterate_mul_period hper]
    _ = f^[m % k + k * (m / k)] x := by rw [← Function.iterate_add_apply, Nat.mul_comm]
    _ = f^[m] x := by rw [Nat.mod_add_div m k]

/-! ### 1. General Collatz-Like Triplets and Step Operator -/

/-- A general Collatz-like parameter triplet $(d, \alpha, \beta)_{\kappa_0}$ with
$\alpha > d \ge 2$, $\beta \in \mathbb{Z}$, $\kappa_0 \in \{+1, -1\}$, $d \nmid \alpha$,
$d \nmid \beta$, and $\alpha + \kappa_0 \beta > (\kappa_0 - 1)/2$ divisible by $d$. -/
@[ext]
structure CollatzTriplet where
  /-- The modulus $d \ge 2$. -/
  d : ℕ
  /-- The multiplicative factor $\alpha > d$. -/
  α : ℕ
  /-- The additive remainder coefficient $\beta \in \mathbb{Z}$. -/
  β : ℤ
  /-- The sign parameter $\kappa_0 \in \{+1, -1\}$. -/
  κ₀ : ℤ
  /-- Lower bound $2 \le d$. -/
  two_le_d : 2 ≤ d
  /-- Strict dominance $d < \alpha$. -/
  d_lt_α : d < α
  /-- Non-divisibility $d \nmid \alpha$. -/
  not_d_dvd_α : ¬ d ∣ α
  /-- Non-divisibility $d \nmid \beta$. -/
  not_d_dvd_β : ¬ (d : ℤ) ∣ β
  /-- Sign constraint $\kappa_0 \in \{+1, -1\}$. -/
  κ₀_eq_one_or_neg_one : κ₀ = 1 ∨ κ₀ = -1
  /-- Positivity condition $\alpha + \kappa_0 \beta > (\kappa_0 - 1)/2$. -/
  cond_pos : (κ₀ - 1) / 2 < (α : ℤ) + κ₀ * β
  /-- Divisibility condition $d \mid (\alpha + \kappa_0 \beta)$. -/
  cond_dvd : (d : ℤ) ∣ ((α : ℤ) + κ₀ * β)

namespace CollatzTriplet

/-- Positivity of the modulus $d$ of a `CollatzTriplet`. -/
theorem d_pos (t : CollatzTriplet) : 0 < t.d :=
  lt_of_lt_of_le (by decide) t.two_le_d

/-- Positivity of the multiplier $\alpha$ of a `CollatzTriplet`. -/
theorem α_pos (t : CollatzTriplet) : 0 < t.α :=
  lt_trans t.d_pos t.d_lt_α

/-- The generalized Collatz-like map $T : \mathbb{N} \to \mathbb{N}$ associated to a triplet
$(d, \alpha, \beta)_{\kappa_0}$, extended by $T(0) = 0$ and given on $n \ge 1$ by
$T(n) = n / d$ if $d \mid n$ and $(\alpha n + \beta [\kappa_0 n]_d) / d$ otherwise. -/
@[expose]
def step (t : CollatzTriplet) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if t.d ∣ n then n / t.d
  else (((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) / (t.d : ℤ)).toNat

/-- Definitional unfolding of `CollatzTriplet.step`. -/
lemma step_def (t : CollatzTriplet) (n : ℕ) :
    t.step n =
      if n = 0 then 0
      else if t.d ∣ n then n / t.d
      else (((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) / (t.d : ℤ)).toNat :=
  rfl

/-- Evaluation of `CollatzTriplet.step` at `0`. -/
@[simp, grind =]
theorem step_zero (t : CollatzTriplet) : t.step 0 = 0 := by
  simp [step_def]

/-- Evaluation of `CollatzTriplet.step` on multiples of $d$. -/
theorem step_of_dvd (t : CollatzTriplet) {n : ℕ} (hd : t.d ∣ n) : t.step n = n / t.d := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [step_def, hn, hd]

/-- Evaluation of `CollatzTriplet.step` on non-multiples of $d$. -/
theorem step_of_not_dvd (t : CollatzTriplet) {n : ℕ} (hnd : ¬ t.d ∣ n) :
    t.step n =
      (((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) / (t.d : ℤ)).toNat := by
  have hn : n ≠ 0 := by rintro rfl; exact hnd (dvd_zero t.d)
  simp [step_def, hn, hnd]

/-- Exact divisibility of the integer numerator $\alpha n + \beta [\kappa_0 n]_d$ by $d$ for every
`CollatzTriplet`. -/
theorem d_dvd_numerator (t : CollatzTriplet) (n : ℕ) :
    (t.d : ℤ) ∣ ((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) := by
  have hmod :
      (t.d : ℤ) ∣ (((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) - t.κ₀ * (n : ℤ)) := by
    rw [Int.emod_def]
    refine ⟨-(t.κ₀ * (n : ℤ) / (t.d : ℤ)), ?_⟩
    ring
  have hlin :
      (t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) =
        ((t.α : ℤ) + t.κ₀ * t.β) * (n : ℤ) +
          t.β * (((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) - t.κ₀ * (n : ℤ)) := by
    rcases t.κ₀_eq_one_or_neg_one with h | h <;> rw [h] <;> ring
  rw [hlin]
  exact dvd_add (dvd_mul_of_dvd_left t.cond_dvd _) (dvd_mul_of_dvd_right hmod _)

/-- Exact clearing-of-denominators identity when the integer numerator is nonnegative:
$d \cdot T(n) = \alpha n + \beta [\kappa_0 n]_d$. -/
theorem d_mul_step_of_not_dvd (t : CollatzTriplet) {n : ℕ} (hnd : ¬ t.d ∣ n)
    (hnonneg : 0 ≤ (t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) :
    ((t.d : ℤ) * (t.step n : ℤ)) =
      (t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) := by
  rw [t.step_of_not_dvd hnd]
  have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
  have hdiv_nonneg :
      0 ≤ ((t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ))) / (t.d : ℤ) :=
    Int.ediv_nonneg hnonneg (le_of_lt hd_pos)
  rw [Int.toNat_of_nonneg hdiv_nonneg]
  exact Int.mul_ediv_cancel' (t.d_dvd_numerator n)

/-- Strict positivity of the integer numerator for $\kappa_0 = 1$ and $d \nmid n$. -/
theorem numerator_pos_of_κ₀_one (t : CollatzTriplet) (hκ : t.κ₀ = 1) {n : ℕ}
    (hnd : ¬ t.d ∣ n) :
    0 < (t.α : ℤ) * (n : ℤ) + t.β * ((t.κ₀ * (n : ℤ)) % (t.d : ℤ)) := by
  have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
  have hmod_nonneg : 0 ≤ (n : ℤ) % (t.d : ℤ) := Int.emod_nonneg _ (ne_of_gt hd_pos)
  have hmod_ne : (n : ℤ) % (t.d : ℤ) ≠ 0 := by
    intro h0
    apply hnd
    exact Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero h0)
  have hmod_pos : 1 ≤ (n : ℤ) % (t.d : ℤ) := by omega
  have hq_nonneg : 0 ≤ (n : ℤ) / (t.d : ℤ) :=
    Int.ediv_nonneg (Nat.cast_nonneg n) (le_of_lt hd_pos)
  have hdecomp : (n : ℤ) = (t.d : ℤ) * ((n : ℤ) / (t.d : ℤ)) + (n : ℤ) % (t.d : ℤ) :=
    (Int.mul_ediv_add_emod (n : ℤ) (t.d : ℤ)).symm
  have hαβ : 1 ≤ (t.α : ℤ) + t.β := by
    have hc := t.cond_pos
    rw [hκ] at hc
    norm_num at hc
    omega
  have hα_nonneg : (0 : ℤ) ≤ t.α := Nat.cast_nonneg t.α
  have hterm1 : 0 ≤ (t.α : ℤ) * ((t.d : ℤ) * ((n : ℤ) / (t.d : ℤ))) :=
    mul_nonneg hα_nonneg (mul_nonneg (le_of_lt hd_pos) hq_nonneg)
  have hterm2 : 1 ≤ ((t.α : ℤ) + t.β) * ((n : ℤ) % (t.d : ℤ)) :=
    one_le_mul_of_one_le_of_one_le hαβ hmod_pos
  rw [hκ, one_mul]
  calc
    (0 : ℤ) < 0 + 1 := by decide
    _ ≤ (t.α : ℤ) * ((t.d : ℤ) * ((n : ℤ) / (t.d : ℤ))) +
          ((t.α : ℤ) + t.β) * ((n : ℤ) % (t.d : ℤ)) := add_le_add hterm1 hterm2
    _ = (t.α : ℤ) * ((t.d : ℤ) * ((n : ℤ) / (t.d : ℤ)) + (n : ℤ) % (t.d : ℤ)) +
          t.β * ((n : ℤ) % (t.d : ℤ)) := by ring
    _ = (t.α : ℤ) * (n : ℤ) + t.β * ((n : ℤ) % (t.d : ℤ)) := by rw [← hdecomp]

/-- For $\kappa_0 = 1$, `CollatzTriplet.step` maps positive integers to positive integers. -/
theorem step_pos_of_κ₀_one (t : CollatzTriplet) (hκ : t.κ₀ = 1) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ t.step n := by
  by_cases hd : t.d ∣ n
  · rw [t.step_of_dvd hd]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) t.d_pos
  · have hnum := t.numerator_pos_of_κ₀_one hκ hd
    have hmul := t.d_mul_step_of_not_dvd hd (le_of_lt hnum)
    have hd_pos : (0 : ℤ) < t.d := Nat.cast_pos.mpr t.d_pos
    have hstep_pos : (0 : ℤ) < t.step n := by nlinarith
    exact Int.ofNat_le.mp (by omega)

/-- Iterates of `CollatzTriplet.step` preserve $1 \le n$ when $\kappa_0 = 1$. -/
theorem step_iterate_pos_of_κ₀_one (t : CollatzTriplet) (hκ : t.κ₀ = 1) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) : 1 ≤ t.step^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact t.step_pos_of_κ₀_one hκ ih

/-! ### 2. Trajectories, Cycles, and Admissibility (Definition 1.1) -/

/-- The forward trajectory $\Gamma(n) = \{n, T(n), T^{(2)}(n), \ldots\}$ of $n$ under
`CollatzTriplet.step`. -/
@[expose]
def trajectory (t : CollatzTriplet) (n : ℕ) : Set ℕ :=
  Set.range fun k : ℕ ↦ t.step^[k] n

/-- Definitional equality for `CollatzTriplet.trajectory`. -/
lemma trajectory_def (t : CollatzTriplet) (n : ℕ) :
    t.trajectory n = Set.range fun k : ℕ ↦ t.step^[k] n :=
  rfl

/-- Membership characterization for `CollatzTriplet.trajectory`. -/
@[simp, grind =]
theorem mem_trajectory_iff (t : CollatzTriplet) (n x : ℕ) :
    x ∈ t.trajectory n ↔ ∃ k : ℕ, t.step^[k] n = x := by rfl

/-- Every starting value belongs to its own trajectory. -/
theorem self_mem_trajectory (t : CollatzTriplet) (n : ℕ) : n ∈ t.trajectory n :=
  ⟨0, rfl⟩

/-- On `ℕ`, a trajectory is bounded above if and only if it is finite. -/
theorem bddAbove_trajectory_iff_finite (t : CollatzTriplet) (n : ℕ) :
    BddAbove (t.trajectory n) ↔ (t.trajectory n).Finite := by
  constructor
  · rintro ⟨B, hB⟩
    refine (Set.finite_Iic B).subset ?_
    intro x hx
    exact hB hx
  · intro hfin
    exact hfin.bddAbove

/-- A finite subset $\Omega \subseteq \mathbb{N}_{\ge 1}$ is a cycle of length $k = \#\Omega \ge 1$
associated to $t$ when $\Omega = \{\omega, T(\omega), \dots, T^{(k-1)}(\omega)\}$ with
$\omega = \min \Omega \ge 1$, $\#\Omega = k$, and $T^{(k)}(\omega) = \omega$. -/
@[expose]
def IsCycle (t : CollatzTriplet) (Ω : Finset ℕ) : Prop :=
  ∃ ω : ℕ, 1 ≤ ω ∧ 1 ≤ Ω.card ∧
    Ω = (Finset.range Ω.card).image (fun j ↦ t.step^[j] ω) ∧
    t.step^[Ω.card] ω = ω ∧
    ∀ x ∈ Ω, ω ≤ x

/-- Definitional equality for `CollatzTriplet.IsCycle`. -/
lemma isCycle_def (t : CollatzTriplet) (Ω : Finset ℕ) :
    t.IsCycle Ω =
      (∃ ω : ℕ, 1 ≤ ω ∧ 1 ≤ Ω.card ∧
        Ω = (Finset.range Ω.card).image (fun j ↦ t.step^[j] ω) ∧
        t.step^[Ω.card] ω = ω ∧
        ∀ x ∈ Ω, ω ≤ x) :=
  rfl

/-- Helper constructor for a cycle of explicit length $k \ge 1$ starting at its minimum $\omega$. -/
theorem isCycle_of_cycle_data (t : CollatzTriplet) {ω k : ℕ} (hω : 1 ≤ ω) (hk : 1 ≤ k)
    (hcard : ((Finset.range k).image (fun j ↦ t.step^[j] ω)).card = k)
    (hper : t.step^[k] ω = ω)
    (hmin : ∀ j < k, ω ≤ t.step^[j] ω) :
    t.IsCycle ((Finset.range k).image (fun j ↦ t.step^[j] ω)) := by
  refine ⟨ω, hω, ?_, ?_, ?_, ?_⟩
  · rw [hcard]; exact hk
  · rw [hcard]
  · rw [hcard]; exact hper
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact hmin j (Finset.mem_range.mp hj)

/-- Every element $x$ in a cycle $\Omega$ satisfies $T^{(\#\Omega)}(x) = x$. -/
theorem IsCycle.iterate_card_eq_self {t : CollatzTriplet} {Ω : Finset ℕ} (hΩ : t.IsCycle Ω)
    {x : ℕ} (hx : x ∈ Ω) : t.step^[Ω.card] x = x := by
  rcases hΩ with ⟨ω, -, -, hΩeq, hper, -⟩
  rw [hΩeq] at hx
  rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]

/-- Every element in a cycle is positive ($\ge 1$). -/
theorem IsCycle.pos_of_mem {t : CollatzTriplet} {Ω : Finset ℕ} (hΩ : t.IsCycle Ω)
    {x : ℕ} (hx : x ∈ Ω) : 1 ≤ x := by
  rcases hΩ with ⟨ω, hω, -, -, -, hmin⟩
  exact le_trans hω (hmin x hx)

/-- The set $\mathrm{Cycl}(d, \alpha, \beta)_{\pm}$ of cycles associated to a triplet $t$. -/
@[expose]
def cycles (t : CollatzTriplet) : Set (Finset ℕ) :=
  {Ω : Finset ℕ | t.IsCycle Ω}

/-- Membership in `CollatzTriplet.cycles`. -/
@[simp, grind =]
theorem mem_cycles_iff (t : CollatzTriplet) (Ω : Finset ℕ) :
    Ω ∈ t.cycles ↔ t.IsCycle Ω := by rfl

/-- Definition 1.1(1): a triplet $(d, \alpha, \beta)_{\pm}$ is **admissible** if and only if it has
at least one cycle ($1 \le \#\mathrm{Cycl}(d, \alpha, \beta)_{\pm}$). -/
@[expose]
def IsAdmissible (t : CollatzTriplet) : Prop :=
  t.cycles.Nonempty

/-- Definition 1.1(2): a triplet $(d, \alpha, \beta)_{\pm}$ is **weakly admissible** if and only if
it is admissible and has finitely many cycles ($1 \le \#\mathrm{Cycl}(d, \alpha, \beta)_{\pm} <
+\infty$). -/
@[expose]
def IsWeaklyAdmissible (t : CollatzTriplet) : Prop :=
  t.IsAdmissible ∧ t.cycles.Finite

/-- Definition 1.1(3): a triplet $(d, \alpha, \beta)_{\pm}$ is **strongly admissible** if and only
if it is weakly admissible and has no divergent trajectory (every trajectory starting at $n \ge 1$
is bounded above). -/
@[expose]
def IsStronglyAdmissible (t : CollatzTriplet) : Prop :=
  t.IsWeaklyAdmissible ∧ ∀ n : ℕ, 1 ≤ n → BddAbove (t.trajectory n)

/-- A triplet has **order** $c \in \mathbb{N}$ when $\mathrm{Cycl}(d, \alpha, \beta)_{\pm}$ is
finite of cardinality $c$. -/
@[expose]
def HasOrder (t : CollatzTriplet) (c : ℕ) : Prop :=
  t.cycles.Finite ∧ t.cycles.ncard = c

private lemma exists_periodic_segment_of_finite_trajectory (t : CollatzTriplet) (n₀ : ℕ)
    (hfin : (t.trajectory n₀).Finite) :
    ∃ a k : ℕ, 1 ≤ k ∧ t.step^[k] (t.step^[a] n₀) = t.step^[a] n₀ := by
  have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ t.step^[k] n₀) := by
    intro hinj
    exact Set.infinite_range_of_injective hinj hfin
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨a, b, hab_eq, hab_ne⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · refine ⟨a, b - a, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show b - a + a = b by omega, hab_eq]
  · exact absurd rfl hab_ne
  · refine ⟨b, a - b, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show a - b + b = a by omega, hab_eq.symm]

/-- Every bounded trajectory of a triplet with $\kappa_0 = 1$ starting at $n_0 \ge 1$ eventually
enters a cycle $\Omega \in \mathrm{Cycl}(t)$. -/
theorem exists_cycle_of_bddAbove_trajectory (t : CollatzTriplet) (hκ : t.κ₀ = 1)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hbdd : BddAbove (t.trajectory n₀)) :
    ∃ Ω ∈ t.cycles, ∃ a : ℕ, t.step^[a] n₀ ∈ Ω := by
  have hfin_traj : (t.trajectory n₀).Finite :=
    (t.bddAbove_trajectory_iff_finite n₀).mp hbdd
  obtain ⟨a, p, hp, hper_a⟩ := exists_periodic_segment_of_finite_trajectory t n₀ hfin_traj
  obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℕ, x₀ = t.step^[a] n₀ := ⟨_, rfl⟩
  have hx₀_pos : 1 ≤ x₀ := hx₀_def ▸ t.step_iterate_pos_of_κ₀_one hκ hn₀ a
  have hper_x₀ : t.step^[p] x₀ = x₀ := hx₀_def ▸ hper_a
  classical
  have hex : ∃ m ≥ 1, t.step^[m] x₀ = x₀ := ⟨p, hp, hper_x₀⟩
  let k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ t.step^[k] x₀ = x₀ := Nat.find_spec hex
  let S := (Finset.range k).image (fun j ↦ t.step^[j] x₀)
  have hS_inj : Set.InjOn (fun j ↦ t.step^[j] x₀) (Finset.range k) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
    · have hstep_i : t.step^[k - i] (t.step^[j] x₀) = t.step^[k - i] (t.step^[i] x₀) := by
        dsimp only at hij
        rw [hij]
      have h1 : k - i + j = (j - i) + k := by omega
      have h2 : k - i + i = k := by omega
      rw [← Function.iterate_add_apply, h1, Function.iterate_add_apply, hk_spec.2,
        ← Function.iterate_add_apply, h2, hk_spec.2] at hstep_i
      exact Nat.find_min hex (by omega) ⟨by omega, hstep_i⟩
    · exact hne rfl
    · have hstep_j : t.step^[k - j] (t.step^[i] x₀) = t.step^[k - j] (t.step^[j] x₀) := by
        dsimp only at hij
        rw [hij]
      have h1 : k - j + i = (i - j) + k := by omega
      have h2 : k - j + j = k := by omega
      rw [← Function.iterate_add_apply, h1, Function.iterate_add_apply, hk_spec.2,
        ← Function.iterate_add_apply, h2, hk_spec.2] at hstep_j
      exact Nat.find_min hex (by omega) ⟨by omega, hstep_j⟩
  have hS_card : S.card = k := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have hS_nonempty : S.Nonempty := by rw [← Finset.card_pos, hS_card]; exact hk_spec.1
  let ω := S.min' hS_nonempty
  have hω_mem : ω ∈ S := Finset.min'_mem S hS_nonempty
  rcases Finset.mem_image.mp hω_mem with ⟨j₀, hj₀, hj₀_eq⟩
  have hS_eq_ω : S = (Finset.range k).image (fun j ↦ t.step^[j] ω) := by
    ext y
    simp only [S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(j + k - j₀) % k, Nat.mod_lt _ hk_spec.1, ?_⟩
      rw [← hj₀_eq, ← Function.iterate_add_apply, ← iterate_mod_period hk_spec.2]
      have hj₀_lt : j₀ < k := Finset.mem_range.mp hj₀
      have hcong : ((j + k - j₀) % k + j₀) % k = j % k := by
        calc
          ((j + k - j₀) % k + j₀) % k = (j + k - j₀ + j₀) % k := by simp [Nat.add_mod]
          _ = (j + k) % k := by congr 1; omega
          _ = j % k := Nat.add_mod_right j k
      rw [hcong, iterate_mod_period hk_spec.2]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(j + j₀) % k, Nat.mod_lt _ hk_spec.1, ?_⟩
      rw [← hj₀_eq, ← Function.iterate_add_apply, iterate_mod_period hk_spec.2]
  have hS_cyc : t.IsCycle S := by
    rw [hS_eq_ω]
    refine t.isCycle_of_cycle_data ?_ hk_spec.1 ?_ ?_ ?_
    · rw [← hj₀_eq]
      exact t.step_iterate_pos_of_κ₀_one hκ hx₀_pos j₀
    · rw [← hS_eq_ω]; exact hS_card
    · rw [← hj₀_eq, ← Function.iterate_add_apply, Nat.add_comm k j₀,
        Function.iterate_add_apply, hk_spec.2]
    · intro j hj
      have hmem : t.step^[j] ω ∈ S := by
        rw [hS_eq_ω]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      exact Finset.min'_le S _ hmem
  refine ⟨S, hS_cyc, a, ?_⟩
  rw [← hx₀_def]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_spec.1, rfl⟩

/-- If a triplet has a finite nonempty collection of cycles `C` such that every $n \ge 1$
eventually hits some $\Omega \in C$, then `t` is strongly admissible with `t.cycles = C`. -/
theorem isStronglyAdmissible_of_hits_cycles (t : CollatzTriplet)
    (C : Finset (Finset ℕ)) (hC_nonempty : C.Nonempty)
    (hC_cyc : ∀ Ω ∈ C, t.IsCycle Ω)
    (hhits : ∀ n : ℕ, 1 ≤ n → ∃ Ω ∈ C, ∃ k : ℕ, t.step^[k] n ∈ Ω) :
    t.IsStronglyAdmissible ∧ t.cycles = (C : Set (Finset ℕ)) := by
  have hcyc_eq : t.cycles = (C : Set (Finset ℕ)) := by
    ext Ω
    simp only [mem_cycles_iff, Finset.mem_coe]
    constructor
    · intro hΩ
      rcases hΩ with ⟨ω, hω, hk, hΩeq, hper, -⟩
      obtain ⟨Ω', hΩ'C, m, hm⟩ := hhits ω hω
      rcases hC_cyc Ω' hΩ'C with ⟨ω', -, hk', hΩ'eq, hper', -⟩
      have hm_mod : t.step^[m % Ω.card] ω ∈ Ω' := by
        rwa [iterate_mod_period hper]
      have hΩ_sub_Ω' : Ω ⊆ Ω' := by
        intro z hz
        rw [hΩeq] at hz
        rcases Finset.mem_image.mp hz with ⟨j, -, rfl⟩
        rw [hΩ'eq] at hm_mod ⊢
        rcases Finset.mem_image.mp hm_mod with ⟨i, -, hi_eq⟩
        refine Finset.mem_image.mpr
          ⟨((j + Ω.card - m % Ω.card) + i) % Ω'.card,
            Finset.mem_range.mpr (Nat.mod_lt _ hk'), ?_⟩
        have hmod_lt : m % Ω.card < Ω.card := Nat.mod_lt _ hk
        rw [iterate_mod_period hper', Function.iterate_add_apply, hi_eq,
          ← Function.iterate_add_apply,
          show j + Ω.card - m % Ω.card + m % Ω.card = j + Ω.card by omega,
          Function.iterate_add_apply, hper]
      have hΩ'_sub_Ω : Ω' ⊆ Ω := by
        intro z hz
        rw [hΩ'eq] at hz hm_mod
        rcases Finset.mem_image.mp hm_mod with ⟨i₀, hi₀, hi₀_eq⟩
        rcases Finset.mem_image.mp hz with ⟨j, -, rfl⟩
        have hi₀_lt : i₀ < Ω'.card := Finset.mem_range.mp hi₀
        have hreach : t.step^[Ω'.card - i₀ + j] (t.step^[m % Ω.card] ω) = t.step^[j] ω' := by
          rw [← hi₀_eq, ← Function.iterate_add_apply,
            show Ω'.card - i₀ + j + i₀ = j + Ω'.card by omega,
            Function.iterate_add_apply, hper']
        rw [← hreach, ← Function.iterate_add_apply]
        conv_lhs => rw [hΩeq]
        refine Finset.mem_image.mpr
          ⟨(Ω'.card - i₀ + j + m % Ω.card) % Ω.card, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
        rw [iterate_mod_period hper]
      have heq_sets : Ω = Ω' := Finset.Subset.antisymm hΩ_sub_Ω' hΩ'_sub_Ω
      rwa [heq_sets]
    · intro hΩC
      exact hC_cyc Ω hΩC
  rcases hC_nonempty with ⟨Ω₀, hΩ₀⟩
  refine ⟨⟨⟨⟨Ω₀, by rw [hcyc_eq]; exact hΩ₀⟩, ?_⟩, ?_⟩, hcyc_eq⟩
  · rw [hcyc_eq]; exact C.finite_toSet
  · intro n₀ hn₀
    obtain ⟨Ω, hΩC, k₀, hk₀⟩ := hhits n₀ hn₀
    rcases hC_cyc Ω hΩC with ⟨ω, -, hk, hΩeq, hper, -⟩
    let B := max (Finset.sup (Finset.range (k₀ + 1)) fun j ↦ t.step^[j] n₀)
      (Finset.sup Ω id)
    refine ⟨B, ?_⟩
    rintro x ⟨m, rfl⟩
    dsimp only
    by_cases hm : m ≤ k₀
    · exact le_trans
        (Finset.le_sup (s := Finset.range (k₀ + 1)) (f := fun j ↦ t.step^[j] n₀)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
        (le_max_left _ _)
    · rw [hΩeq] at hk₀
      rcases Finset.mem_image.mp hk₀ with ⟨i₀, -, hi₀_eq⟩
      have hsplit : m = (m - k₀) + k₀ := by omega
      have hstep_eq : t.step^[m] n₀ = t.step^[m - k₀ + i₀] ω := by
        conv_lhs => rw [hsplit]
        rw [Function.iterate_add_apply, ← hi₀_eq, ← Function.iterate_add_apply]
      rw [hstep_eq]
      have hmem_Ω : t.step^[m - k₀ + i₀] ω ∈ Ω := by
        rw [hΩeq]
        refine Finset.mem_image.mpr
          ⟨(m - k₀ + i₀) % Ω.card, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
        rw [iterate_mod_period hper]
      exact le_trans (Finset.le_sup (s := Ω) (f := id) hmem_Ω) (le_max_right _ _)

end CollatzTriplet

/-! ### 3. Classical Collatz Triplet $(2, 3, 1)_+$ -/

open PaperLib

/-- The classical Collatz triplet $(2, 3, 1)_+$. -/
@[expose]
def classicalCollatzTriplet : CollatzTriplet where
  d := 2
  α := 3
  β := 1
  κ₀ := 1
  two_le_d := by decide
  d_lt_α := by decide
  not_d_dvd_α := by decide
  not_d_dvd_β := by decide
  κ₀_eq_one_or_neg_one := Or.inl rfl
  cond_pos := by decide
  cond_dvd := by decide

/-- On every $n \in \mathbb{N}$, `classicalCollatzTriplet.step n` coincides with the compressed
Collatz step `Nat.collatzStep n`. -/
theorem classicalCollatzTriplet_step_eq (n : ℕ) :
    classicalCollatzTriplet.step n = Nat.collatzStep n := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hev : Even n
    · have hd : (2 : ℕ) ∣ n := even_iff_two_dvd.mp hev
      rw [classicalCollatzTriplet.step_of_dvd hd, Nat.collatzStep_of_even hev]
      rfl
    · have hnd : ¬ (2 : ℕ) ∣ n := fun h ↦ hev (even_iff_two_dvd.mpr h)
      rw [classicalCollatzTriplet.step_of_not_dvd hnd,
        Nat.collatzStep_of_odd (Nat.not_even_iff_odd.mp hev)]
      have hmod1 : (n : ℤ) % 2 = 1 := by
        rcases Nat.not_even_iff_odd.mp hev with ⟨m, rfl⟩
        omega
      dsimp [classicalCollatzTriplet]
      omega

/-- Iterate agreement between `classicalCollatzTriplet.step` and `Nat.collatzStep`. -/
theorem classicalCollatzTriplet_step_iterate_eq (k n : ℕ) :
    classicalCollatzTriplet.step^[k] n = Nat.collatzStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      classicalCollatzTriplet_step_eq, ih]

/-- The trivial cycle $\Omega(1) = \{1, 2\}$ of length $2$ for $(2, 3, 1)_+$. -/
theorem classicalCollatzTriplet_isCycle_trivial :
    classicalCollatzTriplet.IsCycle ({1, 2} : Finset ℕ) := by
  have heq : ({1, 2} : Finset ℕ) =
      (Finset.range 2).image (fun j ↦ classicalCollatzTriplet.step^[j] 1) := by
    decide
  rw [heq]
  refine classicalCollatzTriplet.isCycle_of_cycle_data (by decide) (by decide)
    (by decide) (by decide) ?_
  intro j hj
  rcases j with _ | _ | j
  · decide
  · decide
  · omega

/-- Conjecture 1.2 (classical Collatz conjecture in triplet form): $(2, 3, 1)_+$ is strongly
admissible of order $1$ with unique cycle $\{1, 2\}$. -/
@[expose]
def ClassicalCollatzTripletConjecture : Prop :=
  classicalCollatzTriplet.IsStronglyAdmissible ∧
    classicalCollatzTriplet.HasOrder 1 ∧
    classicalCollatzTriplet.cycles = {({1, 2} : Finset ℕ)}

/-- Equivalence between `ClassicalCollatzTripletConjecture` (Conjecture 1.2) and the canonical
`Nat.CollatzConjecture`. -/
theorem classicalCollatzTripletConjecture_iff_collatzConjecture :
    ClassicalCollatzTripletConjecture ↔ Nat.CollatzConjecture := by
  constructor
  · rintro ⟨⟨-, hbdd⟩, -, hcyc⟩
    rw [Nat.collatzConjecture_iff_exists_zero_le]
    intro n₀ hn₀
    obtain ⟨Ω, hΩ, a, ha⟩ :=
      classicalCollatzTriplet.exists_cycle_of_bddAbove_trajectory rfl hn₀ (hbdd n₀ hn₀)
    rw [hcyc, Set.mem_singleton_iff] at hΩ
    subst hΩ
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha1 | ha2
    · exact ⟨a, by rw [← classicalCollatzTriplet_step_iterate_eq, ha1]⟩
    · refine ⟨a + 1, ?_⟩
      rw [Function.iterate_succ_apply', ← classicalCollatzTriplet_step_iterate_eq, ha2]
      decide
  · intro hcol
    have hmain := classicalCollatzTriplet.isStronglyAdmissible_of_hits_cycles
      {({1, 2} : Finset ℕ)} (Finset.singleton_nonempty _)
      (by
        intro Ω hΩ
        rw [Finset.mem_singleton] at hΩ
        subst hΩ
        exact classicalCollatzTriplet_isCycle_trivial)
      (by
        intro n₀ hn₀
        obtain ⟨k, -, hk⟩ := hcol n₀ hn₀
        refine ⟨{1, 2}, Finset.mem_singleton.mpr rfl, k, ?_⟩
        rw [classicalCollatzTriplet_step_iterate_eq, hk]
        decide)
    rcases hmain with ⟨hstrong, hcyc⟩
    refine ⟨hstrong, ⟨?_, ?_⟩, ?_⟩
    · rw [hcyc, Finset.coe_singleton]; exact Set.finite_singleton _
    · rw [hcyc, Finset.coe_singleton]; exact Set.ncard_singleton _
    · simpa using hcyc

/-! ### 4. The Modulo-10 Operator and Triplet $(10, 12, 8)_+$ -/

/-- The modulo-$10$ Collatz-like operator $T : \mathbb{N} \to \mathbb{N}$:
$T(n) = n / 10$ if $10 \mid n$, and $(12 n + 8 (n \bmod 10)) / 10$ otherwise (with $T(0) = 0$). -/
@[expose]
def modTenStep (n : ℕ) : ℕ :=
  if n % 10 = 0 then n / 10 else (12 * n + 8 * (n % 10)) / 10

/-- Definitional unfolding of `modTenStep`. -/
lemma modTenStep_def (n : ℕ) :
    modTenStep n = if n % 10 = 0 then n / 10 else (12 * n + 8 * (n % 10)) / 10 :=
  rfl

/-- Evaluation of `modTenStep` at `0`. -/
@[simp, grind =]
theorem modTenStep_zero : modTenStep 0 = 0 := by
  simp [modTenStep_def]

/-- Reduced form of `modTenStep`:
$T(n) = n / 10$ if $10 \mid n$, and $(6 n + 4 (n \bmod 10)) / 5$ otherwise. -/
theorem modTenStep_eq_reduced (n : ℕ) :
    modTenStep n = if n % 10 = 0 then n / 10 else (6 * n + 4 * (n % 10)) / 5 := by
  rw [modTenStep_def]
  split_ifs
  · rfl
  · omega

/-- Conjecture 1.1: starting from any positive integer $n \ge 1$,
iterating `modTenStep` eventually reaches $4$. -/
@[expose]
def ModTenCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, modTenStep^[k] n = 4

/-- The triplet $(10, 12, 8)_+$ corresponding to `modTenStep`. -/
@[expose]
def modTenTriplet : CollatzTriplet where
  d := 10
  α := 12
  β := 8
  κ₀ := 1
  two_le_d := by decide
  d_lt_α := by decide
  not_d_dvd_α := by decide
  not_d_dvd_β := by decide
  κ₀_eq_one_or_neg_one := Or.inl rfl
  cond_pos := by decide
  cond_dvd := by decide

/-- On every $n \in \mathbb{N}$, `modTenTriplet.step n` coincides with `modTenStep n`. -/
theorem modTenTriplet_step_eq (n : ℕ) : modTenTriplet.step n = modTenStep n := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hd : (10 : ℕ) ∣ n
    · have hmod : n % 10 = 0 := Nat.mod_eq_zero_of_dvd hd
      rw [modTenTriplet.step_of_dvd hd, modTenStep_def, ite_eq_left hmod]
      rfl
    · have hmod : n % 10 ≠ 0 := fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
      rw [modTenTriplet.step_of_not_dvd hd, modTenStep_def, ite_eq_right hmod]
      dsimp [modTenTriplet]
      rw [one_mul]
      omega

/-- Iterate agreement between `modTenTriplet.step` and `modTenStep`. -/
theorem modTenTriplet_step_iterate_eq (k n : ℕ) :
    modTenTriplet.step^[k] n = modTenStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      modTenTriplet_step_eq, ih]

/-- The trivial cycle $\Omega(4) = \{4, 8, 16, 24, 32, 40\}$ of length $6$ for $(10, 12, 8)_+$. -/
theorem modTenTriplet_isCycle_trivial :
    modTenTriplet.IsCycle ({4, 8, 16, 24, 32, 40} : Finset ℕ) := by
  have heq : ({4, 8, 16, 24, 32, 40} : Finset ℕ) =
      (Finset.range 6).image (fun j ↦ modTenTriplet.step^[j] 4) := by
    decide
  rw [heq]
  refine modTenTriplet.isCycle_of_cycle_data (by decide) (by decide)
    (by decide) (by decide) ?_
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | j
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · omega

/-- Trajectory verification from Section 1: $n = 75$ reaches $4$ in $10$ steps under
`modTenStep`. -/
theorem modTenStep_iterate_75 : modTenStep^[10] 75 = 4 := by
  decide

/-- Trajectory verification from Section 1: $n = 135$ reaches $4$ in $48$ steps under
`modTenStep`. -/
theorem modTenStep_iterate_135 : modTenStep^[48] 135 = 4 := by
  decide

/-- Conjecture 1.3: $(10, 12, 8)_+$ is strongly admissible of order $1$
with unique cycle $\Omega(4) = \{4, 8, 16, 24, 32, 40\}$. -/
@[expose]
def ModTenTripletConjecture : Prop :=
  modTenTriplet.IsStronglyAdmissible ∧
    modTenTriplet.HasOrder 1 ∧
    modTenTriplet.cycles = {({4, 8, 16, 24, 32, 40} : Finset ℕ)}

/-- `ModTenTripletConjecture` (Conjecture 1.3) implies `ModTenCollatzConjecture`
(Conjecture 1.1). -/
theorem modTenCollatzConjecture_of_modTenTripletConjecture
    (h : ModTenTripletConjecture) : ModTenCollatzConjecture := by
  rcases h with ⟨⟨-, hbdd⟩, -, hcyc⟩
  intro n₀ hn₀
  obtain ⟨Ω, hΩ, a, ha⟩ :=
    modTenTriplet.exists_cycle_of_bddAbove_trajectory rfl hn₀ (hbdd n₀ hn₀)
  rw [hcyc, Set.mem_singleton_iff] at hΩ
  subst hΩ
  have heq_img : ({4, 8, 16, 24, 32, 40} : Finset ℕ) =
      (Finset.range 6).image (fun j ↦ modTenStep^[j] 4) := by decide
  rw [heq_img] at ha
  rcases Finset.mem_image.mp ha with ⟨j, hj, hj_eq⟩
  have hj_lt : j < 6 := Finset.mem_range.mp hj
  rw [modTenTriplet_step_iterate_eq] at hj_eq
  refine ⟨(6 - j) + a, ?_⟩
  rw [Function.iterate_add_apply, ← hj_eq, ← Function.iterate_add_apply,
    show 6 - j + j = 6 by omega]
  decide

end Papers.arxiv_2601_06208
