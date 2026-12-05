module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of the
   Enots Wolley Sequence", arXiv:2609.18054, https://arxiv.org/abs/2609.18054. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18054.Setup
public import Papers.arxiv_2609_18054.AnalyticEstimates
public import Papers.arxiv_2609_18054.TargetDynamics
public import Papers.arxiv_2609_18054.Recurrence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.PrimeFin

/-!
# Cutoffs, Good Sources, and Exceptional-Value Bounds

Formalizes the record-scale cutoffs, large-prime counting invariant `kappa`, target-part
decomposition `targetPart`, the `IsGoodSource` predicate, and the first exceptional-value
bounds (large target parts, repeated large primes, and fourth-moment transfer) for the
Enots--Wolley sequence `ewSeq` (`arXiv:2609.18054`).

## Main declarations
- Cutoffs & counting invariants: `cutoffL`, `cutoffL_def`, `cutoffY`, `cutoffY_def`, `cutoffK`,
  `cutoffK_def`, `kappa`, `kappa_def`, `kappa_zero`, `kappa_one`, `kappa_le_omega`,
  `kappa_eq_kappa_of_primeSupport`, `kappa_mul_prime_of_le`, `kappa_mul_prime_of_lt_of_dvd`,
  `kappa_mul_prime_of_lt_of_not_dvd`, `kappa_mul_of_primeSupport_subset_le`, `kappa_exchange_eq`,
  `targetPart`, `targetPart_def`, `targetPart_pos`, `targetPart_dvd`,
  `primeSupport_targetPart_of_isTFull`, `targetPart_mem_fullTargetParts`,
  `coprime_div_targetPart_rad`, `targetPart_mul_of_coprime_rad`,
  `targetPart_eq_self_of_mem_fullTargetParts`.
- Good sources: `IsGoodSource`, `isGoodSource_def`, `goodSourceIndices`, `goodSourceIndices_def`,
  `mem_goodSourceIndices_iff`, `goodCount`, `goodCount_def`, `goodCount_le_fullCount`.
- Exceptional-value bounds: `exists_card_isTFull_cutoffK_lt_le`, `exists_card_sq_prime_dvd_le`,
  `fourth_moment_transfer`.

## Source correspondence
- `04-arithmetic-exceptions.tex`:
  - `\label{eq:cutoffs}`: `cutoffL`, `cutoffY`, `cutoffK`.
  - `\label{eq:kappa}`: `kappa`.
  - `\label{def:good-source}`: `IsGoodSource`, `goodSourceIndices`, `goodCount`.
  - `\label{lem:large-target-parts}`: `exists_card_isTFull_cutoffK_lt_le`.
  - `\label{lem:repeated-large-primes}`: `exists_card_sq_prime_dvd_le`.
  - `\label{lem:moment-transfer}`: `fourth_moment_transfer`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter Finset

namespace Papers.arxiv_2609_18054

section CutoffsAndCounting

/-- Record-scale logarithmic cutoff `L(X) = log (log X)`. -/
noncomputable def cutoffL (X : ℝ) : ℝ :=
  Real.log (Real.log X)

/-- Defining equation for `cutoffL`. -/
lemma cutoffL_def (X : ℝ) : cutoffL X = Real.log (Real.log X) := rfl

/-- Record-scale prime cutoff `Y(X) = (log X) ^ 3`. -/
noncomputable def cutoffY (X : ℝ) : ℝ :=
  (Real.log X) ^ 3

/-- Defining equation for `cutoffY`. -/
lemma cutoffY_def (X : ℝ) : cutoffY X = (Real.log X) ^ 3 := rfl

/-- Record-scale target-part cutoff `K(X) = L(X) ^ 4`. -/
noncomputable def cutoffK (X : ℝ) : ℝ :=
  (cutoffL X) ^ 4

/-- Defining equation for `cutoffK`. -/
lemma cutoffK_def (X : ℝ) : cutoffK X = (cutoffL X) ^ 4 := rfl

/-- Number `κ_Y(n)` of distinct prime divisors `r > Y` of `n`. -/
noncomputable def kappa (Y : ℝ) (n : ℕ) : ℕ :=
  ((primeSupport n).filter (fun (r : ℕ) ↦ Y < (r : ℝ))).card

/-- Defining equation for `kappa`. -/
lemma kappa_def (Y : ℝ) (n : ℕ) :
    kappa Y n = ((primeSupport n).filter (fun (r : ℕ) ↦ Y < (r : ℝ))).card := rfl

/-- `kappa Y 0 = 0`. -/
@[simp, grind =]
lemma kappa_zero (Y : ℝ) : kappa Y 0 = 0 := by
  simp [kappa_def]

/-- `kappa Y 1 = 0`. -/
@[simp, grind =]
lemma kappa_one (Y : ℝ) : kappa Y 1 = 0 := by
  simp [kappa_def]

/-- `kappa Y n ≤ omega n`. -/
lemma kappa_le_omega (Y : ℝ) (n : ℕ) : kappa Y n ≤ omega n := by
  classical
  rw [kappa_def, omega_eq_card_primeSupport]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- `kappa Y` depends only on `primeSupport`. -/
lemma kappa_eq_kappa_of_primeSupport {Y : ℝ} {m n : ℕ}
    (h : primeSupport m = primeSupport n) : kappa Y m = kappa Y n := by
  classical
  simp [kappa_def, h]

private lemma primeSupport_mul_prime_of_ne_zero {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    primeSupport (n * p) = insert p (primeSupport n) := by
  ext q
  rw [Finset.mem_insert, mem_primeSupport_of_ne_zero (Nat.mul_ne_zero hn hp.ne_zero),
    mem_primeSupport_of_ne_zero hn]
  constructor
  · rintro ⟨hq, hdvd⟩
    rcases hq.dvd_mul.mp hdvd with hqn | hqp
    · exact Or.inr ⟨hq, hqn⟩
    · exact Or.inl ((Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one)
  · rintro (hq_eq | ⟨hq, hqn⟩)
    · rw [hq_eq]
      exact ⟨hp, dvd_mul_left p n⟩
    · exact ⟨hq, dvd_mul_of_dvd_left hqn p⟩

/-- Multiplying a nonzero integer by a prime `t ≤ Y` preserves `kappa Y`. -/
lemma kappa_mul_prime_of_le {Y : ℝ} {n t : ℕ} (ht : t.Prime) (htY : (t : ℝ) ≤ Y) (hn : n ≠ 0) :
    kappa Y (n * t) = kappa Y n := by
  classical
  rw [kappa_def, kappa_def, primeSupport_mul_prime_of_ne_zero ht hn]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hqn, hqY⟩
    · exact absurd htY (not_le_of_gt hqY)
    · exact ⟨hqn, hqY⟩
  · rintro ⟨hqn, hqY⟩
    exact ⟨Or.inr hqn, hqY⟩

/-- Multiplying a nonzero integer by a prime `r` that already divides it preserves `kappa Y`. -/
lemma kappa_mul_prime_of_lt_of_dvd {Y : ℝ} {n r : ℕ} (hr : r.Prime) (hdvd : r ∣ n) (hn : n ≠ 0) :
    kappa Y (n * r) = kappa Y n := by
  apply kappa_eq_kappa_of_primeSupport
  rw [primeSupport_mul_prime_of_ne_zero hr hn, Finset.insert_eq_of_mem]
  exact mem_primeSupport_of_ne_zero hn |>.mpr ⟨hr, hdvd⟩

/-- Multiplying a nonzero integer by a fresh prime `ℓ > Y` increases `kappa Y` by `1`. -/
lemma kappa_mul_prime_of_lt_of_not_dvd {Y : ℝ} {n ℓ : ℕ} (hℓ : ℓ.Prime) (hℓY : Y < (ℓ : ℝ))
    (hndvd : ¬ ℓ ∣ n) (hn : n ≠ 0) :
    kappa Y (n * ℓ) = kappa Y n + 1 := by
  classical
  rw [kappa_def, kappa_def, primeSupport_mul_prime_of_ne_zero hℓ hn]
  have hfilt : (insert ℓ (primeSupport n)).filter (fun (r : ℕ) ↦ Y < (r : ℝ)) =
      insert ℓ ((primeSupport n).filter (fun (r : ℕ) ↦ Y < (r : ℝ))) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hqn, hqY⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hqn, hqY⟩
    · rintro (rfl | ⟨hqn, hqY⟩)
      · exact ⟨Or.inl rfl, hℓY⟩
      · exact ⟨Or.inr hqn, hqY⟩
  rw [hfilt, Finset.card_insert_of_notMem]
  intro hmem
  exact hndvd (mem_primeSupport_of_ne_zero hn |>.mp (Finset.mem_filter.mp hmem).1).2

/-- Multiplying `d ≠ 0` by `c ≠ 0` whose prime factors are all `≤ Y` preserves `kappa Y`. -/
lemma kappa_mul_of_primeSupport_subset_le {Y : ℝ} {c d : ℕ} (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hcY : ∀ t ∈ primeSupport c, (t : ℝ) ≤ Y) :
    kappa Y (c * d) = kappa Y d := by
  classical
  have hsupp : primeSupport (c * d) = primeSupport c ∪ primeSupport d := by
    rw [primeSupport_def, Nat.primeFactors_mul hc0 hd0, ← primeSupport_def, ← primeSupport_def]
  rw [kappa_def, kappa_def, hsupp]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hqc | hqd, hqY⟩
    · exact absurd (hcY q hqc) (not_le_of_gt hqY)
    · exact ⟨hqd, hqY⟩
  · rintro ⟨hqd, hqY⟩
    exact ⟨Or.inr hqd, hqY⟩

/-- Exchange invariance for `kappa`: replacing a prime `r > Y` (with `r ∣ c * d * r` of
multiplicity `1`) and target part `c` (all primes `≤ Y`) by a prime `t` (`t ≤ Y`) and fresh
prime `ℓ > Y` preserves `kappa Y`. -/
lemma kappa_exchange_eq {Y : ℝ} {c d r t ℓ : ℕ} (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hcY : ∀ s ∈ primeSupport c, (s : ℝ) ≤ Y)
    (ht : t.Prime) (htY : (t : ℝ) ≤ Y)
    (hr : r.Prime) (hrY : Y < (r : ℝ)) (hrd : ¬ r ∣ d)
    (hℓ : ℓ.Prime) (hℓY : Y < (ℓ : ℝ)) (hℓd : ¬ ℓ ∣ d) :
    kappa Y (t * d * ℓ) = kappa Y (c * d * r) := by
  have htd0 : t * d ≠ 0 := Nat.mul_ne_zero ht.ne_zero hd0
  have hcd0 : c * d ≠ 0 := Nat.mul_ne_zero hc0 hd0
  have hℓtd : ¬ ℓ ∣ t * d := by
    intro hdvd
    rcases hℓ.dvd_mul.mp hdvd with hℓt | hℓd'
    · have hteq : ℓ = t := (Nat.dvd_prime ht).mp hℓt |>.resolve_left hℓ.ne_one
      linarith [show (ℓ : ℝ) = (t : ℝ) by exact_mod_cast hteq]
    · exact hℓd hℓd'
  have hrcd : ¬ r ∣ c * d := by
    intro hdvd
    rcases hr.dvd_mul.mp hdvd with hrc | hrd'
    · have hrmem : r ∈ primeSupport c := mem_primeSupport_of_ne_zero hc0 |>.mpr ⟨hr, hrc⟩
      linarith [hcY r hrmem]
    · exact hrd hrd'
  rw [kappa_mul_prime_of_lt_of_not_dvd hℓ hℓY hℓtd htd0,
    kappa_mul_prime_of_lt_of_not_dvd hr hrY hrcd hcd0]
  rw [mul_comm t d, kappa_mul_prime_of_le ht htY hd0,
    kappa_mul_of_primeSupport_subset_le hc0 hd0 hcY]

/-- The `T`-part `∏ t ∈ T, t ^ v_t(n)` of `n` supported on the primes in `T`. -/
def targetPart (T : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ t ∈ T, t ^ (n.factorization t)

/-- Defining equation for `targetPart`. -/
lemma targetPart_def (T : Finset ℕ) (n : ℕ) :
    targetPart T n = ∏ t ∈ T, t ^ (n.factorization t) := rfl

/-- `targetPart T n` is always positive. -/
lemma targetPart_pos (T : Finset ℕ) (n : ℕ) : 0 < targetPart T n := by
  rw [targetPart_def]
  refine Finset.prod_pos fun t _ ↦ ?_
  by_cases ht : t = 0
  · subst ht
    simp [Nat.factorization_zero_right]
  · exact pow_pos (Nat.pos_of_ne_zero ht) _

/-- For `n ≠ 0`, `targetPart T n` divides `n`. -/
lemma targetPart_dvd {T : Finset ℕ} {n : ℕ} (hn : n ≠ 0) : targetPart T n ∣ n := by
  classical
  rw [targetPart_def]
  have hsplit : (∏ t ∈ T, t ^ (n.factorization t)) =
      ∏ t ∈ T ∩ n.primeFactors, t ^ (n.factorization t) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun t ↦ t ∈ n.primeFactors)]
    have hfilt : T.filter (fun t ↦ t ∈ n.primeFactors) = T ∩ n.primeFactors := by
      ext t; simp
    have hrest : (∏ t ∈ T.filter (fun t ↦ t ∉ n.primeFactors), t ^ (n.factorization t)) = 1 := by
      refine Finset.prod_eq_one fun t ht ↦ ?_
      have hnot : t ∉ n.factorization.support := by
        rw [Nat.support_factorization]
        exact (Finset.mem_filter.mp ht).2
      rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
    rw [hfilt, hrest, mul_one]
  rw [hsplit]
  have hn_eq : ∏ t ∈ n.primeFactors, t ^ (n.factorization t) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn
  conv_rhs => rw [← hn_eq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right

private lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ ∏ t ∈ s, f t ↔ ∃ t ∈ s, p ∣ f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Finset.mem_insert_self a s, ha⟩)
      (fun ⟨t, ht, hpt⟩ ↦ ⟨t, Finset.mem_insert_of_mem ht, hpt⟩),
      fun ⟨t, ht, hpt⟩ ↦ (Finset.mem_insert.mp ht).elim (fun h ↦ Or.inl (h ▸ hpt))
        (fun ht' ↦ Or.inr ⟨t, ht', hpt⟩)⟩

/-- For a `T`-full integer `n` (with `T` consisting of primes),
`primeSupport (targetPart T n) = T`. -/
lemma primeSupport_targetPart_of_isTFull {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {n : ℕ}
    (hfull : IsTFull T n) : primeSupport (targetPart T n) = T := by
  classical
  have hpos : targetPart T n ≠ 0 := (targetPart_pos T n).ne'
  ext q
  rw [mem_primeSupport_of_ne_zero hpos, targetPart_def]
  constructor
  · rintro ⟨hq, hdvd⟩
    obtain ⟨t, ht, hqt⟩ :=
      (prime_dvd_finset_prod_iff hq T (fun t ↦ t ^ n.factorization t)).mp hdvd
    have hq_dvd_t : q ∣ t := hq.dvd_of_dvd_pow hqt
    rwa [(Nat.dvd_prime (hT t ht)).mp hq_dvd_t |>.resolve_left hq.ne_one]
  · intro hq
    refine ⟨hT q hq, ?_⟩
    have hmem : q ∈ primeSupport n := hfull hq
    have hn0 : n ≠ 0 := (mem_primeSupport.mp hmem).2.2
    have h1 : 1 ≤ n.factorization q :=
      (hT q hq).dvd_iff_one_le_factorization hn0 |>.mp (mem_primeSupport.mp hmem).2.1
    exact dvd_trans (dvd_pow_self q (by omega)) (Finset.dvd_prod_of_mem _ hq)

/-- For a `T`-full integer `n`, `targetPart T n ∈ fullTargetParts T`. -/
lemma targetPart_mem_fullTargetParts {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {n : ℕ}
    (hfull : IsTFull T n) : targetPart T n ∈ fullTargetParts T :=
  ⟨targetPart_pos T n, primeSupport_targetPart_of_isTFull hT hfull⟩

/-- Dividing a nonzero integer `n` by `targetPart T n` leaves an integer coprime to `rad T`. -/
lemma coprime_div_targetPart_rad {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {n : ℕ}
    (hn : n ≠ 0) : Nat.Coprime (n / targetPart T n) (rad T) := by
  refine Nat.coprime_of_dvd fun p hp hdvd_div hdvd_rad ↦ ?_
  have hp_mem : p ∈ primeSupport (rad T) :=
    mem_primeSupport_of_ne_zero (rad_pos_of_prime hT).ne' |>.mpr ⟨hp, hdvd_rad⟩
  rw [primeSupport_rad_of_prime hT] at hp_mem
  have hp_pow_dvd : p ^ (n.factorization p) ∣ targetPart T n := by
    rw [targetPart_def]
    exact Finset.dvd_prod_of_mem _ hp_mem
  have hmul : p ^ (n.factorization p + 1) ∣ n := by
    calc p ^ (n.factorization p + 1)
        = p * p ^ (n.factorization p) := by rw [pow_succ']
      _ ∣ (n / targetPart T n) * targetPart T n := mul_dvd_mul hdvd_div hp_pow_dvd
      _ = n := Nat.div_mul_cancel (targetPart_dvd hn)
  have hle : n.factorization p + 1 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn).mp hmul
  omega

/-- If `c ≠ 0` has `primeSupport c ⊆ T` and `d ≠ 0` is coprime to `rad T`, then
`targetPart T (c * d) = c`. -/
lemma targetPart_mul_of_coprime_rad {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {c d : ℕ}
    (hc : primeSupport c ⊆ T) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hcop : Nat.Coprime d (rad T)) :
    targetPart T (c * d) = c := by
  classical
  rw [targetPart_def]
  have hfact : ∀ t ∈ T, (c * d).factorization t = c.factorization t := by
    intro t ht
    rw [Nat.factorization_mul hc0 hd0, Finsupp.coe_add, Pi.add_apply]
    have ht_pr : t.Prime := hT t ht
    have hcop_td : Nat.Coprime d t := hcop.coprime_dvd_right (Finset.dvd_prod_of_mem _ ht)
    have hndvd : ¬ t ∣ d := fun h ↦ ht_pr.not_dvd_one (hcop_td ▸ Nat.dvd_gcd h (dvd_refl t))
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  have hprod_eq : ∏ t ∈ T, t ^ (c * d).factorization t = ∏ t ∈ T, t ^ c.factorization t :=
    Finset.prod_congr rfl fun t ht ↦ by rw [hfact t ht]
  rw [hprod_eq, ← Finset.prod_subset hc]
  · rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hc0
  · intro t _ hnt
    have hnot : t ∉ c.factorization.support := by
      rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]

/-- If `c ∈ fullTargetParts T`, then `targetPart T c = c`. -/
lemma targetPart_eq_self_of_mem_fullTargetParts {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {c : ℕ}
    (hc : c ∈ fullTargetParts T) : targetPart T c = c := by
  have hc0 : c ≠ 0 := by have := hc.1; omega
  have hcop : Nat.Coprime 1 (rad T) := Nat.coprime_one_left _
  simpa using targetPart_mul_of_coprime_rad hT (le_of_eq hc.2) hc0 one_ne_zero hcop

end CutoffsAndCounting

section GoodSources

/-- A `T`-full integer `f` is a good source with cutoffs `(Y, K)` if its target part is at most
`K`, no prime `r > Y` has `r ^ 2 ∣ f`, and `f` has at least `4` distinct prime divisors `r > Y`. -/
def IsGoodSource (T : Finset ℕ) (Y K : ℝ) (f : ℕ) : Prop :=
  (targetPart T f : ℝ) ≤ K ∧ (∀ r : ℕ, r.Prime → Y < (r : ℝ) → ¬ r ^ 2 ∣ f) ∧ 4 ≤ kappa Y f

/-- Definitional unfolding of `IsGoodSource`. -/
lemma isGoodSource_def (T : Finset ℕ) (Y K : ℝ) (f : ℕ) :
    IsGoodSource T Y K f ↔
      (targetPart T f : ℝ) ≤ K ∧ (∀ r : ℕ, r.Prime → Y < (r : ℝ) → ¬ r ^ 2 ∣ f) ∧
        4 ≤ kappa Y f :=
  Iff.rfl

/-- Decidability of `IsGoodSource`. -/
noncomputable instance instDecidableIsGoodSource (T : Finset ℕ) (Y K : ℝ) (f : ℕ) :
    Decidable (IsGoodSource T Y K f) :=
  Classical.propDecidable _

/-- Finset of indices `i ∈ (m, N]` whose term `ewSeq i` is `T`-full and a good source at record
scale `X = p * ewSeq N`. -/
noncomputable def goodSourceIndices (T : Finset ℕ) (p m N : ℕ) : Finset ℕ :=
  (Finset.Ioc m N).filter (fun i ↦
    IsTFull T (ewSeq i) ∧
      IsGoodSource T (cutoffY ((p : ℝ) * (ewSeq N : ℝ)))
        (cutoffK ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq i))

/-- Definitional unfolding of `goodSourceIndices`. -/
lemma goodSourceIndices_def (T : Finset ℕ) (p m N : ℕ) :
    goodSourceIndices T p m N =
      (Finset.Ioc m N).filter (fun i ↦
        IsTFull T (ewSeq i) ∧
          IsGoodSource T (cutoffY ((p : ℝ) * (ewSeq N : ℝ)))
            (cutoffK ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq i)) :=
  rfl

/-- Membership characterization for `goodSourceIndices`. -/
lemma mem_goodSourceIndices_iff {T : Finset ℕ} {p m N i : ℕ} :
    i ∈ goodSourceIndices T p m N ↔
      m < i ∧ i ≤ N ∧ IsTFull T (ewSeq i) ∧
        IsGoodSource T (cutoffY ((p : ℝ) * (ewSeq N : ℝ)))
          (cutoffK ((p : ℝ) * (ewSeq N : ℝ))) (ewSeq i) := by
  simp only [goodSourceIndices_def, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-- Number `G_N` of good-source indices in `(m, N]` at proper-record scale `p * ewSeq N`. -/
noncomputable def goodCount (T : Finset ℕ) (p m N : ℕ) : ℕ :=
  (goodSourceIndices T p m N).card

/-- Definitional unfolding of `goodCount`. -/
lemma goodCount_def (T : Finset ℕ) (p m N : ℕ) :
    goodCount T p m N = (goodSourceIndices T p m N).card := rfl

/-- `goodCount T p m N ≤ fullCount T N`. -/
lemma goodCount_le_fullCount (T : Finset ℕ) (p m N : ℕ) :
    goodCount T p m N ≤ fullCount T N := by
  rw [goodCount_def, fullCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rcases Finset.mem_filter.mp hi with ⟨hi_ioc, hi_full, _⟩
  rcases Finset.mem_Ioc.mp hi_ioc with ⟨hmi, hiN⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hiN⟩, hi_full⟩

end GoodSources

section ExceptionalBounds

private lemma le_cutoffL_of_exp_exp_le {M X : ℝ}
    (hX : Real.exp (Real.exp M) ≤ X) : M ≤ cutoffL X := by
  have hlogX : Real.exp M ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hll : M ≤ Real.log (Real.log X) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogX
  simpa [cutoffL_def] using hll

private lemma card_Icc_dvd_le_div {M d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 M).filter (fun n ↦ d ∣ n)).card ≤ M / d := by
  have hsub : (Finset.Icc 1 M).filter (fun n ↦ d ∣ n) ⊆
      (Finset.Icc 1 (M / d)).image (fun k ↦ d * k) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, k, rfl⟩
    rcases Finset.mem_Icc.mp hn_icc with ⟨h1, hM⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      omega
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hM)
  calc ((Finset.Icc 1 M).filter (fun n ↦ d ∣ n)).card
      ≤ ((Finset.Icc 1 (M / d)).image (fun k ↦ d * k)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (M / d)).card := Finset.card_image_le
    _ = M / d := by simp

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (B : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion B, f a ≤ ∑ i ∈ s, ∑ a ∈ B i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ a ∈ B i ∪ s.biUnion B, f a ≤ ∑ a ∈ B i, f a + ∑ a ∈ s.biUnion B, f a := by
      have hinter := Finset.sum_union_inter (s₁ := B i) (s₂ := s.biUnion B) (f := f)
      have hnn : 0 ≤ ∑ a ∈ B i ∩ s.biUnion B, f a := Finset.sum_nonneg fun a _ ↦ hf a
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

private lemma card_fullTargetParts_le {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) {u : ℝ}
    (hu : 1 ≤ u) :
    (((Finset.Icc 1 ⌊u⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T)).card : ℝ) ≤
      (Real.log u / Real.log 2) ^ T.card := by
  classical
  set M : ℕ := ⌊Real.log u / Real.log 2⌋₊
  let E : Finset (∀ t ∈ T, ℕ) := T.pi (fun _ ↦ Finset.Icc 1 M)
  let val : (∀ t ∈ T, ℕ) → ℕ := fun f ↦ ∏ t ∈ T.attach, t.1 ^ f t.1 t.2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_nn : 0 ≤ Real.log u / Real.log 2 :=
    div_nonneg (Real.log_nonneg hu) hlog2_pos.le
  have hsub : (Finset.Icc 1 ⌊u⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T) ⊆ E.image val := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_icc, hc_ftp⟩
    rcases Finset.mem_Icc.mp hc_icc with ⟨hc1, hcu⟩
    have hc0 : c ≠ 0 := by omega
    refine Finset.mem_image.mpr ⟨fun t _ ↦ c.factorization t, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro t ht
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have ht_mem : t ∈ c.primeFactors := by rw [hc_ftp.2]; exact ht
        exact (hT t ht).dvd_iff_one_le_factorization hc0 |>.mp
          (Nat.dvd_of_mem_primeFactors ht_mem)
      · have h2t : 2 ≤ t := (hT t ht).two_le
        have hpow_le : 2 ^ c.factorization t ≤ c := by
          calc 2 ^ c.factorization t ≤ t ^ c.factorization t := Nat.pow_le_pow_left h2t _
            _ ≤ c := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd c t)
        have hpow_R : (2 : ℝ) ^ c.factorization t ≤ u := by
          have hc_R : (c : ℝ) ≤ u := (Nat.cast_le.mpr hcu).trans (Nat.floor_le (by linarith))
          have hpow_R0 : ((2 ^ c.factorization t : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hpow_le
          push_cast at hpow_R0
          exact hpow_R0.trans hc_R
        have hlog_le : (c.factorization t : ℝ) * Real.log 2 ≤ Real.log u := by
          have h1 := Real.log_le_log (pow_pos zero_lt_two _) hpow_R
          rwa [Real.log_pow] at h1
        exact Nat.le_floor ((le_div_iff₀ hlog2_pos).mpr hlog_le)
    · dsimp only [val]
      rw [Finset.prod_attach T (fun t ↦ t ^ c.factorization t), ← hc_ftp.2,
        ← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hc0
  have hcard_nat :
      ((Finset.Icc 1 ⌊u⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T)).card ≤ M ^ T.card := by
    calc ((Finset.Icc 1 ⌊u⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T)).card
        ≤ (E.image val).card := Finset.card_le_card hsub
      _ ≤ E.card := Finset.card_image_le
      _ = ∏ _t ∈ T, (Finset.Icc 1 M).card := by rw [Finset.card_pi]
      _ = M ^ T.card := by simp
  have hM_le : (M : ℝ) ≤ Real.log u / Real.log 2 := Nat.floor_le hlog_nn
  calc (((Finset.Icc 1 ⌊u⌋₊).filter (fun c ↦ 1 ≤ c ∧ c.primeFactors = T)).card : ℝ)
      ≤ ((M ^ T.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (M : ℝ) ^ T.card := by push_cast; rfl
    _ ≤ (Real.log u / Real.log 2) ^ T.card :=
        pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le T.card

private lemma summable_succ_pow_mul_half (s : ℕ) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ s * (1 / 2 : ℝ) ^ j) := by
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ s * (1 / 2 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one s (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hsum
  have hmul : Summable (fun j : ℕ ↦ (2 : ℝ) • (((j + 1 : ℕ) : ℝ) ^ s * (1 / 2 : ℝ) ^ (j + 1))) :=
    hshift.const_smul (2 : ℝ)
  refine hmul.congr fun j ↦ ?_
  rw [smul_eq_mul, pow_succ']
  ring

/-- Large target parts are rare: for fixed `T` (primes, `|T| ≥ 2`) and `ε > 0`, for all large `X`
the number of `T`-full integers `1 ≤ n ≤ X` with `targetPart T n > cutoffK X` is at most
`ε * (X / (cutoffL X) ^ 2)`. -/
theorem exists_card_isTFull_cutoffK_lt_le {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (((Finset.Icc 1 ⌊X⌋₊).filter
        (fun n ↦ IsTFull T n ∧ cutoffK X < (targetPart T n : ℝ))).card : ℝ) ≤
        ε * (X / (cutoffL X) ^ 2) := by
  classical
  set s : ℕ := T.card
  have hs_pos : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) hcard
  have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  set S_pow : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ s * (1 / 2 : ℝ) ^ j
  have hS_summ := summable_succ_pow_mul_half s
  have hS_nn : 0 ≤ S_pow := tsum_nonneg fun _ ↦ by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := 1 + 8 * (s : ℝ) / Real.log 2
  have hA_pos : 0 < A := by positivity
  set M : ℝ := max 1 (S_pow * A ^ s / ε)
  set X₀ : ℝ := max 16 (Real.exp (Real.exp M))
  refine ⟨X₀, le_max_left _ _, fun X hX ↦ ?_⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hL_ge_M : M ≤ cutoffL X :=
    le_cutoffL_of_exp_exp_le ((le_max_right _ _).trans hX)
  have hL1 : 1 ≤ cutoffL X := (le_max_left _ _).trans hL_ge_M
  have hL_pos : 0 < cutoffL X := by linarith
  have hK1 : 1 ≤ cutoffK X := by
    rw [cutoffK_def]
    exact one_le_pow₀ hL1
  have hK_pos : 0 < cutoffK X := by linarith
  set S_n := (Finset.Icc 1 ⌊X⌋₊).filter
    (fun n ↦ IsTFull T n ∧ cutoffK X < (targetPart T n : ℝ))
  set C := (Finset.Icc 1 ⌊X⌋₊).filter
    (fun (c : ℕ) ↦ 1 ≤ c ∧ c.primeFactors = T ∧ cutoffK X < (c : ℝ))
  have hS_sub : S_n ⊆ C.biUnion (fun c ↦ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ c ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hn_full, hn_gtK⟩
    rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnX⟩
    have hc_ftp : targetPart T n ∈ fullTargetParts T := targetPart_mem_fullTargetParts hT hn_full
    have hc_dvd : targetPart T n ∣ n := targetPart_dvd (by omega)
    have hc_le : targetPart T n ≤ ⌊X⌋₊ := (Nat.le_of_dvd (by omega) hc_dvd).trans hnX
    refine Finset.mem_biUnion.mpr ⟨targetPart T n, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hc_ftp.1, hc_le⟩, hc_ftp.1, hc_ftp.2, hn_gtK⟩
    · exact Finset.mem_filter.mpr ⟨hn_icc, hc_dvd⟩
  have hS_le_X_sum : (S_n.card : ℝ) ≤ X * ∑ c ∈ C, (1 : ℝ) / (c : ℝ) := by
    have hcard_sum : (S_n.card : ℝ) ≤
        ∑ c ∈ C, (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ c ∣ n)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
    refine hcard_sum.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
    have hdiv_le : ((⌊X⌋₊ / c : ℕ) : ℝ) ≤ X / (c : ℝ) := by
      rw [le_div_iff₀ hc_pos]
      have h1 : ((⌊X⌋₊ / c : ℕ) : ℝ) * (c : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ c
      exact h1.trans (Nat.floor_le hX_pos.le)
    calc (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ c ∣ n)).card : ℝ)
        ≤ ((⌊X⌋₊ / c : ℕ) : ℝ) := by exact_mod_cast card_Icc_dvd_le_div hc1
      _ ≤ X / (c : ℝ) := hdiv_le
      _ = X * (1 / (c : ℝ)) := by ring
  let B : ℕ → Finset ℕ := fun j ↦
    C.filter (fun c ↦ (2 : ℝ) ^ j * cutoffK X < (c : ℝ) ∧
      (c : ℝ) ≤ (2 : ℝ) ^ (j + 1) * cutoffK X)
  have hC_sub : C ⊆ (Finset.range (⌊X⌋₊ + 1)).biUnion B := by
    intro c hc
    have hc_icc := (Finset.mem_filter.mp hc).1
    have hc_gtK := (Finset.mem_filter.mp hc).2.2.2
    have hc_le_floor : c ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hc_icc).2
    let S_j := (Finset.range (⌊X⌋₊ + 1)).filter
      (fun j ↦ (c : ℝ) ≤ (2 : ℝ) ^ (j + 1) * cutoffK X)
    have hfloor_mem : ⌊X⌋₊ ∈ S_j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      have hpow_mono : 2 ^ ⌊X⌋₊ ≤ 2 ^ (⌊X⌋₊ + 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)
      have h1 : c < 2 ^ (⌊X⌋₊ + 1) :=
        lt_of_le_of_lt hc_le_floor (lt_of_lt_of_le Nat.lt_two_pow_self hpow_mono)
      have h2 : (c : ℝ) ≤ (2 : ℝ) ^ (⌊X⌋₊ + 1) := by exact_mod_cast h1.le
      exact h2.trans (le_mul_of_one_le_right (by positivity) hK1)
    let j := S_j.min' ⟨⌊X⌋₊, hfloor_mem⟩
    have hj_mem := S_j.min'_mem ⟨⌊X⌋₊, hfloor_mem⟩
    have hj_range := (Finset.mem_filter.mp hj_mem).1
    have hj_hi := (Finset.mem_filter.mp hj_mem).2
    have hj_lo : (2 : ℝ) ^ j * cutoffK X < (c : ℝ) := by
      by_cases hj0 : j = 0
      · rw [hj0]; simpa using hc_gtK
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        let k := j - 1
        have hk_lt : k < j := Nat.sub_lt hj1 zero_lt_one
        have hk_range : k ∈ Finset.range (⌊X⌋₊ + 1) :=
          Finset.mem_range.mpr (lt_trans hk_lt (Finset.mem_range.mp hj_range))
        have hk_not : k ∉ S_j := fun hmem ↦
          not_le_of_gt hk_lt (Finset.min'_le S_j k hmem)
        have hnot_le : ¬ (c : ℝ) ≤ (2 : ℝ) ^ (k + 1) * cutoffK X := fun hle ↦
          hk_not (Finset.mem_filter.mpr ⟨hk_range, hle⟩)
        rw [show j = k + 1 by omega]
        exact lt_of_not_ge hnot_le
    exact Finset.mem_biUnion.mpr ⟨j, hj_range, Finset.mem_filter.mpr ⟨hc, hj_lo, hj_hi⟩⟩
  have hsum_C_le : ∑ c ∈ C, (1 : ℝ) / (c : ℝ) ≤
      ∑ j ∈ Finset.range (⌊X⌋₊ + 1),
        (1 / ((2 : ℝ) ^ j * cutoffK X)) *
          ((1 + Real.log (cutoffK X) / Real.log 2) ^ s * ((j + 1 : ℕ) : ℝ) ^ s) := by
    calc ∑ c ∈ C, (1 : ℝ) / (c : ℝ)
        ≤ ∑ c ∈ (Finset.range (⌊X⌋₊ + 1)).biUnion B, (1 : ℝ) / (c : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hC_sub fun _ _ _ ↦ by positivity
      _ ≤ ∑ j ∈ Finset.range (⌊X⌋₊ + 1), ∑ c ∈ B j, (1 : ℝ) / (c : ℝ) :=
          sum_biUnion_le_of_nonneg _ B _ fun _ ↦ by positivity
      _ ≤ ∑ j ∈ Finset.range (⌊X⌋₊ + 1),
            (1 / ((2 : ℝ) ^ j * cutoffK X)) *
              ((1 + Real.log (cutoffK X) / Real.log 2) ^ s * ((j + 1 : ℕ) : ℝ) ^ s) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hterm : ∑ c ∈ B j, (1 : ℝ) / (c : ℝ) ≤
              ((B j).card : ℝ) * (1 / ((2 : ℝ) ^ j * cutoffK X)) := by
            calc ∑ c ∈ B j, (1 : ℝ) / (c : ℝ)
                ≤ ∑ _c ∈ B j, (1 / ((2 : ℝ) ^ j * cutoffK X)) := by
                  refine Finset.sum_le_sum fun c hc ↦ ?_
                  exact one_div_le_one_div_of_le (by positivity)
                    (Finset.mem_filter.mp hc).2.1.le
              _ = ((B j).card : ℝ) * (1 / ((2 : ℝ) ^ j * cutoffK X)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hB_sub : B j ⊆
              (Finset.Icc 1 ⌊(2 : ℝ) ^ (j + 1) * cutoffK X⌋₊).filter
                (fun c ↦ 1 ≤ c ∧ c.primeFactors = T) := by
            intro c hc
            have hc_filt := Finset.mem_filter.mp hc
            have hcC := Finset.mem_filter.mp hc_filt.1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hcC.2.1, Nat.le_floor hc_filt.2.2⟩, hcC.2.1, hcC.2.2.1⟩
          have hu_ge1 : 1 ≤ (2 : ℝ) ^ (j + 1) * cutoffK X := by
            have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
            nlinarith
          have hB_card : ((B j).card : ℝ) ≤
              (Real.log ((2 : ℝ) ^ (j + 1) * cutoffK X) / Real.log 2) ^ s := by
            have h1 : ((B j).card : ℝ) ≤
                (((Finset.Icc 1 ⌊(2 : ℝ) ^ (j + 1) * cutoffK X⌋₊).filter
                  (fun c ↦ 1 ≤ c ∧ c.primeFactors = T)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hB_sub
            exact h1.trans (card_fullTargetParts_le hT hu_ge1)
          have hlog_bd : Real.log ((2 : ℝ) ^ (j + 1) * cutoffK X) / Real.log 2 ≤
              (1 + Real.log (cutoffK X) / Real.log 2) * ((j + 1 : ℕ) : ℝ) := by
            rw [Real.log_mul (by positivity) hK_pos.ne', Real.log_pow, add_div,
              mul_div_cancel_right₀ _ hlog2_pos.ne']
            have hlogK_nn : 0 ≤ Real.log (cutoffK X) / Real.log 2 :=
              div_nonneg (Real.log_nonneg hK1) hlog2_pos.le
            have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
            push_cast
            nlinarith
          have hB_pow : ((B j).card : ℝ) ≤
              (1 + Real.log (cutoffK X) / Real.log 2) ^ s * ((j + 1 : ℕ) : ℝ) ^ s := by
            have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ (j + 1) * cutoffK X) / Real.log 2 :=
              div_nonneg (Real.log_nonneg hu_ge1) hlog2_pos.le
            calc ((B j).card : ℝ)
                ≤ (Real.log ((2 : ℝ) ^ (j + 1) * cutoffK X) / Real.log 2) ^ s := hB_card
              _ ≤ ((1 + Real.log (cutoffK X) / Real.log 2) * ((j + 1 : ℕ) : ℝ)) ^ s :=
                  pow_le_pow_left₀ hlog_nn hlog_bd s
              _ = (1 + Real.log (cutoffK X) / Real.log 2) ^ s * ((j + 1 : ℕ) : ℝ) ^ s :=
                  mul_pow _ _ _
          calc ∑ c ∈ B j, (1 : ℝ) / (c : ℝ)
              ≤ ((B j).card : ℝ) * (1 / ((2 : ℝ) ^ j * cutoffK X)) := hterm
            _ ≤ ((1 + Real.log (cutoffK X) / Real.log 2) ^ s * ((j + 1 : ℕ) : ℝ) ^ s) *
                  (1 / ((2 : ℝ) ^ j * cutoffK X)) := by gcongr
            _ = (1 / ((2 : ℝ) ^ j * cutoffK X)) *
                  ((1 + Real.log (cutoffK X) / Real.log 2) ^ s * ((j + 1 : ℕ) : ℝ) ^ s) := by
                ring
  have hsum_dyadic : ∑ c ∈ C, (1 : ℝ) / (c : ℝ) ≤
      ((1 + Real.log (cutoffK X) / Real.log 2) ^ s / cutoffK X) * S_pow := by
    refine hsum_C_le.trans ?_
    have hfactor : (∑ j ∈ Finset.range (⌊X⌋₊ + 1),
          (1 / ((2 : ℝ) ^ j * cutoffK X)) *
            ((1 + Real.log (cutoffK X) / Real.log 2) ^ s * ((j + 1 : ℕ) : ℝ) ^ s)) =
        ((1 + Real.log (cutoffK X) / Real.log 2) ^ s / cutoffK X) *
          ∑ j ∈ Finset.range (⌊X⌋₊ + 1), ((j + 1 : ℕ) : ℝ) ^ s * (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_div_pow]
      ring
    rw [hfactor]
    have hpart_le : ∑ j ∈ Finset.range (⌊X⌋₊ + 1), ((j + 1 : ℕ) : ℝ) ^ s * (1 / 2 : ℝ) ^ j ≤
        S_pow :=
      hS_summ.sum_le_tsum (Finset.range (⌊X⌋₊ + 1)) fun j _ ↦ by positivity
    have hfactor_nn : 0 ≤ (1 + Real.log (cutoffK X) / Real.log 2) ^ s / cutoffK X :=
      div_nonneg (pow_nonneg (add_nonneg zero_le_one
        (div_nonneg (Real.log_nonneg hK1) hlog2_pos.le)) _) hK_pos.le
    exact mul_le_mul_of_nonneg_left hpart_le hfactor_nn
  set α : ℝ := 1 / (2 * (s : ℝ))
  have hα_pos : 0 < α := by positivity
  have hlogL_le : Real.log (cutoffL X) ≤ 2 * (s : ℝ) * (cutoffL X) ^ α := by
    have hrp_pos : 0 < (cutoffL X) ^ α := Real.rpow_pos_of_pos hL_pos α
    have h1 : Real.log ((cutoffL X) ^ α) ≤ (cutoffL X) ^ α :=
      (Real.log_le_sub_one_of_pos hrp_pos).trans (by linarith)
    rw [Real.log_rpow hL_pos] at h1
    have hα_inv : α⁻¹ = 2 * (s : ℝ) := by
      dsimp only [α]
      rw [one_div, inv_inv]
    calc Real.log (cutoffL X) = α⁻¹ * (α * Real.log (cutoffL X)) := by
          field_simp [hα_pos.ne']
      _ ≤ α⁻¹ * (cutoffL X) ^ α := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
      _ = 2 * (s : ℝ) * (cutoffL X) ^ α := by rw [hα_inv]
  have hbase_le : 1 + Real.log (cutoffK X) / Real.log 2 ≤ A * (cutoffL X) ^ α := by
    have hLα1 : 1 ≤ (cutoffL X) ^ α := Real.one_le_rpow hL1 hα_pos.le
    have hlogK_eq : Real.log (cutoffK X) = 4 * Real.log (cutoffL X) := by
      rw [cutoffK_def, Real.log_pow]; norm_num
    rw [hlogK_eq]
    calc 1 + 4 * Real.log (cutoffL X) / Real.log 2
        ≤ (cutoffL X) ^ α + 4 * (2 * (s : ℝ) * (cutoffL X) ^ α) / Real.log 2 := by
          gcongr
      _ = A * (cutoffL X) ^ α := by dsimp only [A]; ring
  have hpow_le : (1 + Real.log (cutoffK X) / Real.log 2) ^ s ≤
      A ^ s * (cutoffL X) ^ (1 / 2 : ℝ) := by
    have h_nn : 0 ≤ 1 + Real.log (cutoffK X) / Real.log 2 :=
      add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hK1) hlog2_pos.le)
    have hrp_pow : ((cutoffL X) ^ α) ^ s = (cutoffL X) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((cutoffL X) ^ α) s, ← Real.rpow_mul hL_pos.le]
      congr 1
      dsimp only [α]
      field_simp [hsR_pos.ne']
    calc (1 + Real.log (cutoffK X) / Real.log 2) ^ s
        ≤ (A * (cutoffL X) ^ α) ^ s := pow_le_pow_left₀ h_nn hbase_le s
      _ = A ^ s * ((cutoffL X) ^ α) ^ s := mul_pow _ _ _
      _ = A ^ s * (cutoffL X) ^ (1 / 2 : ℝ) := by rw [hrp_pow]
  have hL12_le : (cutoffL X) ^ (1 / 2 : ℝ) ≤ cutoffL X := by
    calc (cutoffL X) ^ (1 / 2 : ℝ) ≤ (cutoffL X) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = cutoffL X := Real.rpow_one _
  have htail_le : ((1 + Real.log (cutoffK X) / Real.log 2) ^ s / cutoffK X) * S_pow ≤
      ε / (cutoffL X) ^ 2 := by
    have hM_right : S_pow * A ^ s / ε ≤ cutoffL X := (le_max_right _ _).trans hL_ge_M
    have hSA_le : S_pow * A ^ s ≤ ε * cutoffL X := by
      have h1 := (div_le_iff₀ hε).mp hM_right
      linarith
    calc ((1 + Real.log (cutoffK X) / Real.log 2) ^ s / cutoffK X) * S_pow
        = ((1 + Real.log (cutoffK X) / Real.log 2) ^ s / (cutoffL X) ^ 4) * S_pow := by
          rw [cutoffK_def]
      _ ≤ ((A ^ s * (cutoffL X) ^ (1 / 2 : ℝ)) / (cutoffL X) ^ 4) * S_pow := by gcongr
      _ ≤ ((A ^ s * cutoffL X) / (cutoffL X) ^ 4) * S_pow := by gcongr
      _ = (S_pow * A ^ s) / (cutoffL X) ^ 3 := by
          have : cutoffL X ≠ 0 := hL_pos.ne'
          field_simp
      _ ≤ (ε * cutoffL X) / (cutoffL X) ^ 3 := by gcongr
      _ = ε / (cutoffL X) ^ 2 := by
          have : cutoffL X ≠ 0 := hL_pos.ne'
          field_simp
  calc (S_n.card : ℝ) ≤ X * ∑ c ∈ C, (1 : ℝ) / (c : ℝ) := hS_le_X_sum
    _ ≤ X * (((1 + Real.log (cutoffK X) / Real.log 2) ^ s / cutoffK X) * S_pow) :=
        mul_le_mul_of_nonneg_left hsum_dyadic hX_pos.le
    _ ≤ X * (ε / (cutoffL X) ^ 2) :=
        mul_le_mul_of_nonneg_left htail_le hX_pos.le
    _ = ε * (X / (cutoffL X) ^ 2) := by ring

/-- Repeated large primes are rare: for any `ε > 0`, for all sufficiently large `X`, the number
of positive integers `1 ≤ n ≤ X` divisible by `r ^ 2` for some prime `r > cutoffY X` is at most
`ε * (X / (cutoffL X) ^ 2)`. -/
theorem exists_card_sq_prime_dvd_le {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ((@Finset.filter ℕ (fun n ↦ ∃ r : ℕ, r.Prime ∧ cutoffY X < (r : ℝ) ∧ r ^ 2 ∣ n)
        (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊)).card : ℝ) ≤
        ε * (X / (cutoffL X) ^ 2) := by
  classical
  set M : ℝ := max 2 (4 * Real.log 4 / ε)
  set X₀ : ℝ := max 16 (Real.exp M)
  refine ⟨X₀, le_max_left _ _, fun X hX ↦ ?_⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hM_le_logX : M ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos M) ((le_max_right _ _).trans hX)
  have h2_le_logX : 2 ≤ Real.log X := (le_max_left _ _).trans hM_le_logX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h8_le_Y : (8 : ℝ) ≤ cutoffY X := by
    rw [cutoffY_def]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.log X) ^ 3 := pow_le_pow_left₀ (by norm_num) h2_le_logX 3
  have hY_gt_exp : Real.exp 1 < cutoffY X := by linarith
  have h1_le_logY : 1 ≤ Real.log (cutoffY X) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hY_gt_exp.le
    rwa [Real.log_exp] at h1
  have hL_le_logX : cutoffL X ≤ Real.log X := by
    rw [cutoffL_def]
    exact (Real.log_le_sub_one_of_pos hlogX_pos).trans (by linarith)
  have hL_nn : 0 ≤ cutoffL X := by
    rw [cutoffL_def]
    exact Real.log_nonneg (by linarith)
  set S_sq := @Finset.filter ℕ (fun n ↦ ∃ r : ℕ, r.Prime ∧ cutoffY X < (r : ℝ) ∧ r ^ 2 ∣ n)
    (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊)
  set R_sq := (Finset.Icc 1 ⌊X⌋₊).filter (fun (r : ℕ) ↦ r.Prime ∧ cutoffY X < (r : ℝ))
  have hS_sub : S_sq ⊆ R_sq.biUnion (fun r ↦ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ r ^ 2 ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, r, hr_pr, hrY, hr_dvd⟩
    rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnX⟩
    have hr_le_r2 : r ≤ r ^ 2 := by
      rw [sq]
      exact Nat.le_mul_self r
    have hr_le_floor : r ≤ ⌊X⌋₊ :=
      le_trans hr_le_r2 (le_trans (Nat.le_of_dvd (by omega) hr_dvd) hnX)
    refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pr.one_le, hr_le_floor⟩, hr_pr, hrY⟩
    · exact Finset.mem_filter.mpr ⟨hn_icc, hr_dvd⟩
  have hsum_le : (S_sq.card : ℝ) ≤
      X * ∑ r ∈ R_sq, (if r.Prime ∧ cutoffY X < (r : ℝ) then 1 / (r : ℝ) ^ 2 else 0) := by
    have hcard_sum : (S_sq.card : ℝ) ≤
        ∑ r ∈ R_sq, (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ r ^ 2 ∣ n)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
    refine hcard_sum.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_cond := (Finset.mem_filter.mp hr).2
    rw [ite_eq_left hr_cond]
    have hr2_pos_nat : 1 ≤ r ^ 2 := one_le_pow₀ hr_cond.1.one_le
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by exact_mod_cast hr2_pos_nat
    have hdiv_le : ((⌊X⌋₊ / r ^ 2 : ℕ) : ℝ) ≤ X / (r : ℝ) ^ 2 := by
      rw [le_div_iff₀ hr2_pos]
      have h1 : ((⌊X⌋₊ / r ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ (r ^ 2)
      exact h1.trans (Nat.floor_le hX_pos.le)
    calc (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ r ^ 2 ∣ n)).card : ℝ)
        ≤ ((⌊X⌋₊ / r ^ 2 : ℕ) : ℝ) := by exact_mod_cast card_Icc_dvd_le_div hr2_pos_nat
      _ ≤ X / (r : ℝ) ^ 2 := hdiv_le
      _ = X * (1 / (r : ℝ) ^ 2) := by ring
  have htsum_le : ∑ r ∈ R_sq, (if r.Prime ∧ cutoffY X < (r : ℝ) then 1 / (r : ℝ) ^ 2 else 0) ≤
      4 * Real.log 4 / (cutoffY X * Real.log (cutoffY X)) := by
    have h1 := (EulerProduct.summable_prime_gt_one_div_sq (cutoffY X)).sum_le_tsum R_sq
      fun _ _ ↦ by split_ifs <;> positivity
    exact h1.trans (EulerProduct.tsum_prime_gt_one_div_sq_le hY_gt_exp)
  have htail_le : 4 * Real.log 4 / (cutoffY X * Real.log (cutoffY X)) ≤ ε / (cutoffL X) ^ 2 := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hY_pos : 0 < cutoffY X := by linarith
    have hM_right : 4 * Real.log 4 / ε ≤ Real.log X := (le_max_right _ _).trans hM_le_logX
    have h4log4_le : 4 * Real.log 4 ≤ ε * Real.log X := by
      have h1 := (div_le_iff₀ hε).mp hM_right
      linarith
    have hL2_le : (cutoffL X) ^ 2 ≤ (Real.log X) ^ 2 :=
      pow_le_pow_left₀ hL_nn hL_le_logX 2
    calc 4 * Real.log 4 / (cutoffY X * Real.log (cutoffY X))
        ≤ 4 * Real.log 4 / (cutoffY X * 1) := by gcongr
      _ = 4 * Real.log 4 / (Real.log X) ^ 3 := by rw [mul_one, cutoffY_def]
      _ ≤ (ε * Real.log X) / (Real.log X) ^ 3 := by gcongr
      _ = ε / (Real.log X) ^ 2 := by
          have : Real.log X ≠ 0 := hlogX_pos.ne'
          field_simp
      _ ≤ ε / (cutoffL X) ^ 2 := by
          have hL_pos : 0 < cutoffL X := by
            rw [cutoffL_def]
            exact lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two h2_le_logX)
          gcongr
  calc (S_sq.card : ℝ)
      ≤ X * ∑ r ∈ R_sq, (if r.Prime ∧ cutoffY X < (r : ℝ) then 1 / (r : ℝ) ^ 2 else 0) := hsum_le
    _ ≤ X * (4 * Real.log 4 / (cutoffY X * Real.log (cutoffY X))) :=
        mul_le_mul_of_nonneg_left htsum_le hX_pos.le
    _ ≤ X * (ε / (cutoffL X) ^ 2) := mul_le_mul_of_nonneg_left htail_le hX_pos.le
    _ = ε * (X / (cutoffL X) ^ 2) := by ring

private lemma prod_primes_dvd_iff {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {n : ℕ} :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert has]
    constructor
    · intro h p hp
      rcases Finset.mem_insert.mp hp with hp_eq | hps
      · rw [hp_eq]; exact dvd_trans (dvd_mul_right a _) h
      · exact (ih hs').mp (dvd_trans (dvd_mul_left _ a) h) p hps
    · intro h
      have ha_dvd : a ∣ n := h a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ p ∈ s, p) ∣ n := (ih hs').mpr fun p hp ↦ h p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_primes ha (hs' p hp)).mpr fun heq ↦ has (heq ▸ hp)
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma card_Icc_dvd_eq_div {M d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 M).filter (fun n ↦ d ∣ n)).card = M / d := by
  have heq : (Finset.Icc 1 M).filter (fun n ↦ d ∣ n) =
      (Finset.Icc 1 (M / d)).image (fun k ↦ d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnM⟩, k, rfl⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hnM)⟩, rfl⟩
      by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      omega
    · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
      have hn1 : 1 ≤ d * k := Nat.mul_pos hd hk1
      have hnM : d * k ≤ M := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd).mp hkM
      exact ⟨⟨hn1, hnM⟩, dvd_mul_right d k⟩
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0))]
  simp

private lemma abs_nat_div_sub_real_div_le_one {X : ℝ} (hX : 0 ≤ X) {d : ℕ} (hd : 1 ≤ d) :
    |((⌊X⌋₊ / d : ℕ) : ℝ) - X / (d : ℝ)| ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [abs_sub_le_iff]
  constructor
  · have hmul : ((⌊X⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ X := by
      have h1 : ((⌊X⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ d
      exact h1.trans (Nat.floor_le hX)
    have hdiv : ((⌊X⌋₊ / d : ℕ) : ℝ) ≤ X / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hmul
    linarith
  · have hlt_nat : ⌊X⌋₊ < d * (⌊X⌋₊ / d + 1) := by
      have h1 := Nat.lt_div_mul_add (a := ⌊X⌋₊) hd
      nlinarith
    have hle_succ : ⌊X⌋₊ + 1 ≤ d * (⌊X⌋₊ / d + 1) := hlt_nat
    have hX_lt : X < (d : ℝ) * (((⌊X⌋₊ / d : ℕ) : ℝ) + 1) := by
      have hfl : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      have hcast : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) * (((⌊X⌋₊ / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast hle_succ
      push_cast at hcast
      linarith
    have hdiv : X / (d : ℝ) < ((⌊X⌋₊ / d : ℕ) : ℝ) + 1 := (div_lt_iff₀' hd_pos).mpr hX_lt
    linarith

private noncomputable def momentExp (r : Fin 4 → ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset,
    (1 / ∏ p ∈ s.image r, (p : ℝ)) * ∏ i ∈ Finset.univ \ s, (-1 / (r i : ℝ))

private lemma quadruple_transfer {r : Fin 4 → ℕ} (hr : ∀ i, (r i).Prime) {X : ℝ} (hX : 1 ≤ X) :
    |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ∏ i : Fin 4, ((if r i ∣ n then (1 : ℝ) else 0) - 1 / (r i : ℝ))) -
      X * momentExp r| ≤ 16 := by
  classical
  have hprod_exp (n : ℕ) :
      ∏ i : Fin 4, ((if r i ∣ n then (1 : ℝ) else 0) - 1 / (r i : ℝ)) =
        ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset,
          (∏ i ∈ s, (if r i ∣ n then (1 : ℝ) else 0)) *
            (∏ i ∈ Finset.univ \ s, (-1 / (r i : ℝ))) := by
    have h1 : ∀ i : Fin 4, ((if r i ∣ n then (1 : ℝ) else 0) - 1 / (r i : ℝ)) =
        (if r i ∣ n then (1 : ℝ) else 0) + (-1 / (r i : ℝ)) := fun i ↦ by ring
    simp_rw [h1]
    exact Finset.prod_add (fun i ↦ if r i ∣ n then (1 : ℝ) else 0) (fun i ↦ -1 / (r i : ℝ))
      (Finset.univ : Finset (Fin 4))
  simp_rw [hprod_exp]
  rw [Finset.sum_comm]
  rw [momentExp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_bd : ∀ s ∈ (Finset.univ : Finset (Fin 4)).powerset,
      |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (∏ i ∈ s, (if r i ∣ n then (1 : ℝ) else 0)) *
            (∏ i ∈ Finset.univ \ s, (-1 / (r i : ℝ)))) -
        X * ((1 / ∏ p ∈ s.image r, (p : ℝ)) * ∏ i ∈ Finset.univ \ s, (-1 / (r i : ℝ)))| ≤ 1 := by
    intro s _
    set D : ℕ := ∏ p ∈ s.image r, p
    have hs_pr : ∀ p ∈ s.image r, p.Prime := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact hr i
    have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      (hs_pr p hp).ne_zero)
    have hprod_ind (n : ℕ) :
        (∏ i ∈ s, (if r i ∣ n then (1 : ℝ) else 0)) = if D ∣ n then (1 : ℝ) else 0 := by
      by_cases hDn : D ∣ n
      · rw [ite_eq_left hDn]
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hri_dvd : r i ∣ n := (prod_primes_dvd_iff hs_pr).mp hDn (r i)
          (Finset.mem_image_of_mem r hi)
        exact ite_eq_left hri_dvd
      · rw [ite_eq_right hDn]
        have hex : ∃ i ∈ s, ¬ r i ∣ n := by
          by_contra hall
          push Not at hall
          apply hDn
          refine (prod_primes_dvd_iff hs_pr).mpr fun p hp ↦ ?_
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          exact hall i hi
        rcases hex with ⟨i, hi, hndvd⟩
        refine Finset.prod_eq_zero hi ?_
        exact ite_eq_right hndvd
    have hsum_ind : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (∏ i ∈ s, (if r i ∣ n then (1 : ℝ) else 0)) =
        ((⌊X⌋₊ / D : ℕ) : ℝ) := by
      simp_rw [hprod_ind]
      rw [Finset.sum_boole]
      exact_mod_cast card_Icc_dvd_eq_div hD1
    rw [← Finset.sum_mul, hsum_ind]
    have hD_cast : ((D : ℕ) : ℝ) = ∏ p ∈ s.image r, (p : ℝ) := by
      dsimp only [D]; push_cast; rfl
    set c : ℝ := ∏ i ∈ Finset.univ \ s, (-1 / (r i : ℝ))
    have hc_bd : |c| ≤ 1 := by
      dsimp only [c]
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rw [abs_div, abs_neg, abs_one]
      have hri2 : (2 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (hr i).two_le
      have hri_pos : (0 : ℝ) < (r i : ℝ) := by linarith
      rw [abs_of_pos hri_pos]
      exact div_le_one_of_le₀ (by linarith) hri_pos.le
    have hfactor : ((⌊X⌋₊ / D : ℕ) : ℝ) * c - X * ((1 / ∏ p ∈ s.image r, (p : ℝ)) * c) =
        (((⌊X⌋₊ / D : ℕ) : ℝ) - X / (D : ℝ)) * c := by
      rw [← hD_cast]
      ring
    rw [hfactor, abs_mul]
    have herr := abs_nat_div_sub_real_div_le_one (by linarith : 0 ≤ X) hD1
    calc |((⌊X⌋₊ / D : ℕ) : ℝ) - X / (D : ℝ)| * |c| ≤ 1 * 1 :=
          mul_le_mul herr hc_bd (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc |∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset, _|
      ≤ ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset,
          |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
              (∏ i ∈ s, (if r i ∣ n then (1 : ℝ) else 0)) *
                (∏ i ∈ Finset.univ \ s, (-1 / (r i : ℝ)))) -
            X * ((1 / ∏ p ∈ s.image r, (p : ℝ)) *
              ∏ i ∈ Finset.univ \ s, (-1 / (r i : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin 4)).powerset, (1 : ℝ) := Finset.sum_le_sum hterm_bd
    _ = 16 := by simp

private lemma momentExp_eq_zero_of_unique {r : Fin 4 → ℕ}
    (hu : ∃ i₀ : Fin 4, ∀ j : Fin 4, r j = r i₀ → j = i₀) : momentExp r = 0 := by
  classical
  rcases hu with ⟨i₀, hi₀⟩
  let f : Finset (Fin 4) → ℝ := fun s ↦
    (1 / ∏ p ∈ s.image r, (p : ℝ)) * ∏ i ∈ Finset.univ \ s, (-1 / (r i : ℝ))
  have hsplit : momentExp r =
      ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset.filter (fun s ↦ i₀ ∈ s), f s +
        ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset.filter (fun s ↦ i₀ ∉ s), f s := by
    rw [momentExp, ← Finset.sum_filter_add_sum_filter_not _ (fun s ↦ i₀ ∈ s)]
  have hbij : ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset.filter (fun s ↦ i₀ ∈ s), f s =
      ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset.filter (fun s ↦ i₀ ∉ s), f (insert i₀ s) := by
    refine (Finset.sum_bij (fun s _ ↦ insert i₀ s) ?_ ?_ ?_ ?_).symm
    · intro s _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_insert_self i₀ s⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := (Finset.mem_filter.mp hs₁).2
      have h2 := (Finset.mem_filter.mp hs₂).2
      ext x
      by_cases hx : x = i₀
      · subst hx; simp [h1, h2]
      · have := Finset.ext_iff.mp heq x
        simpa [Finset.mem_insert, hx] using this
    · intro t ht
      have htin := (Finset.mem_filter.mp ht).2
      refine ⟨t.erase i₀, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.notMem_erase i₀ t⟩, ?_⟩
      exact Finset.insert_erase htin
    · intro _ _; rfl
  have hneg : ∀ s ∈ (Finset.univ : Finset (Fin 4)).powerset.filter (fun s ↦ i₀ ∉ s),
      f (insert i₀ s) = -f s := by
    intro s hs
    have hnot : i₀ ∉ s := (Finset.mem_filter.mp hs).2
    have hr_not : r i₀ ∉ s.image r := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hj_eq⟩
      exact hnot (hi₀ j hj_eq ▸ hj)
    have himg : (insert i₀ s).image r = insert (r i₀) (s.image r) := by
      ext p; simp [Finset.mem_image]
    have hsdiff : Finset.univ \ s = insert i₀ (Finset.univ \ insert i₀ s) := by
      ext i
      by_cases hi0 : i = i₀
      · simp [hi0, hnot]
      · simp [hi0]
    have hnot_sdiff : i₀ ∉ Finset.univ \ insert i₀ s := by simp
    dsimp only [f]
    rw [himg, Finset.prod_insert hr_not, hsdiff, Finset.prod_insert hnot_sdiff]
    ring
  rw [hsplit, hbij, Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, neg_add_cancel]

private lemma momentExp_const {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ momentExp (fun _ ↦ p) ∧ momentExp (fun _ ↦ p) ≤ 1 / (p : ℝ) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  set x : ℝ := 1 / (p : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hx_le1 : x ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ p)) hp_pos.le
  have hprod_add : ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset,
      (∏ _i ∈ Finset.univ \ s, (-x)) = (1 - x) ^ 4 := by
    have h := Finset.prod_add (fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ : Fin 4 ↦ -x)
      (Finset.univ : Finset (Fin 4))
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h
    simp_rw [Finset.prod_const]
    rw [← h]
    ring
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin 4)).powerset,
      (1 / ∏ y ∈ s.image (fun _ : Fin 4 ↦ p), (y : ℝ)) *
          ∏ _i ∈ Finset.univ \ s, (-1 / (p : ℝ)) =
        x * (∏ _i ∈ Finset.univ \ s, (-x)) +
          (if s = ∅ then (1 - x) * (-x) ^ 4 else 0) := by
    intro s _
    by_cases hs : s = ∅
    · subst hs
      simp [x, Finset.sdiff_empty, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      have himg : s.image (fun _ : Fin 4 ↦ p) = {p} := by
        ext y
        simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
          fun hy ↦ by rcases hne with ⟨i, hi⟩; exact ⟨i, hi, hy.symm⟩⟩
      rw [himg, Finset.prod_singleton, ite_eq_right hs, add_zero]
      simp [x, one_div, neg_div]
  have hsum_eq : momentExp (fun _ ↦ p) = x * (1 - x) ^ 4 + (1 - x) * (-x) ^ 4 := by
    rw [momentExp, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      hprod_add, Finset.sum_ite_eq']
    simp
  rw [hsum_eq]
  have h0 : 0 ≤ 1 - x := by linarith
  have hpow4 : (-x) ^ 4 = x ^ 4 := by ring
  refine ⟨by rw [hpow4]; positivity, ?_⟩
  have hsub1 : (1 - x) ^ 4 ≤ 1 - x := by
    have : (1 - x) ^ 3 ≤ 1 := pow_le_one₀ h0 (by linarith)
    nlinarith
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx_nn hx_le1
  have h12 : (1 - x) * x ^ 2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg x) (by linarith)).trans hx2
  have hx4 : (1 - x) * x ^ 3 ≤ x := by nlinarith
  have hsum1 : (1 - x) ^ 4 + (1 - x) * x ^ 3 ≤ 1 := by linarith
  calc x * (1 - x) ^ 4 + (1 - x) * (-x) ^ 4
      = x * ((1 - x) ^ 4 + (1 - x) * x ^ 3) := by rw [hpow4]; ring
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left hsum1 hx_nn
    _ = x := mul_one x

private lemma momentExp_perm {r : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) :
    momentExp (r ∘ σ) = momentExp r := by
  classical
  rw [momentExp, momentExp]
  refine Finset.sum_bij (fun s _ ↦ s.image σ) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro s₁ _ s₂ _ heq
    ext i
    have h1 := Finset.ext_iff.mp heq (σ i)
    simp only [Finset.mem_image, σ.apply_eq_iff_eq, exists_eq_right] at h1
    exact h1
  · intro t _
    refine ⟨t.image σ.symm, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext i; simp [Finset.mem_image, Equiv.apply_symm_apply]
  · intro s _
    have himg : s.image (r ∘ σ) = (s.image σ).image r := by
      ext y; simp [Finset.mem_image]
    have hsdiff : Finset.univ \ s.image σ = (Finset.univ \ s).image σ := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun h ↦ ⟨σ.symm i, fun hs ↦ h ⟨σ.symm i, hs, by simp⟩, by simp⟩, ?_⟩
      rintro ⟨j, hj, hji⟩ ⟨k, hk, hki⟩
      rw [σ.injective (hji.trans hki.symm)] at hj
      exact hj hk
    rw [himg, hsdiff, Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
    rfl

private lemma sum_powerset_insert {α : Type*} [DecidableEq α] (a : α) (S : Finset α)
    (ha : a ∉ S) (g : Finset α → ℝ) :
    ∑ s ∈ (insert a S).powerset, g s = ∑ s ∈ S.powerset, (g s + g (insert a s)) := by
  have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a t))
  have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset α)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 : a ∉ s₁ := fun h ↦ ha (Finset.mem_powerset.mp hs₁ h)
    have h2 : a ∉ s₂ := fun h ↦ ha (Finset.mem_powerset.mp hs₂ h)
    ext x
    by_cases hx : x = a
    · subst hx; simp [h1, h2]
    · have := Finset.ext_iff.mp heq x
      simpa [Finset.mem_insert, hx] using this
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]

private lemma prod_sdiff_univ4 (s : Finset (Fin 4)) (g : Fin 4 → ℝ) :
    (∏ i ∈ Finset.univ \ s, g i) =
      (if (0 : Fin 4) ∈ s then 1 else g 0) * (if (1 : Fin 4) ∈ s then 1 else g 1) *
        (if (2 : Fin 4) ∈ s then 1 else g 2) * (if (3 : Fin 4) ∈ s then 1 else g 3) := by
  classical
  have hsdiff : Finset.univ \ s = Finset.univ.filter (fun i ↦ i ∉ s) := by
    ext i; simp
  rw [hsdiff, Finset.prod_filter, Fin.prod_univ_four]
  simp only [ite_not]

private lemma prod_image_ppqq (s : Finset (Fin 4)) {p q : ℕ} (hpq : p ≠ q) :
    (∏ x ∈ s.image ![p, p, q, q], (x : ℝ)) =
      (if (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s then (p : ℝ) else 1) *
        (if (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s then (q : ℝ) else 1) := by
  classical
  let P₁ : Finset ℕ := if (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s then {p} else ∅
  let P₂ : Finset ℕ := if (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s then {q} else ∅
  have himg : s.image ![p, p, q, q] = P₁ ∪ P₂ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_union, P₁, P₂]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · left; rw [ite_eq_left (Or.inl (by simpa using hi))]; exact Finset.mem_singleton_self p
      · left; rw [ite_eq_left (Or.inr (by simpa using hi))]; exact Finset.mem_singleton_self p
      · right; rw [ite_eq_left (Or.inl (by simpa using hi))]; exact Finset.mem_singleton_self q
      · right; rw [ite_eq_left (Or.inr (by simpa using hi))]; exact Finset.mem_singleton_self q
    · rintro (hy | hy)
      · by_cases h01 : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s
        · rw [ite_eq_left h01, Finset.mem_singleton] at hy
          rcases h01 with h0 | h1
          · exact ⟨0, h0, by simp [hy]⟩
          · exact ⟨1, h1, by simp [hy]⟩
        · rw [ite_eq_right h01] at hy; simp at hy
      · by_cases h23 : (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s
        · rw [ite_eq_left h23, Finset.mem_singleton] at hy
          rcases h23 with h2 | h3
          · exact ⟨2, h2, by simp [hy]⟩
          · exact ⟨3, h3, by simp [hy]⟩
        · rw [ite_eq_right h23] at hy; simp at hy
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    by_cases h01 : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s <;>
      by_cases h23 : (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s
    · simp only [P₁, P₂, ite_eq_left h01, ite_eq_left h23, Finset.mem_singleton] at hy₁ hy₂
      exact hpq (hy₁.symm.trans hy₂)
    · simp only [P₂, ite_eq_right h23, Finset.notMem_empty] at hy₂
    · simp only [P₁, ite_eq_right h01, Finset.notMem_empty] at hy₁
    · simp only [P₁, ite_eq_right h01, Finset.notMem_empty] at hy₁
  rw [himg, Finset.prod_union hdisj]
  congr 1
  · by_cases h01 : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s <;> simp [P₁, h01]
  · by_cases h23 : (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s <;> simp [P₂, h23]

private lemma momentExp_ppqq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q) :
    0 ≤ momentExp ![p, p, q, q] ∧
      momentExp ![p, p, q, q] ≤ (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have huniv4 : (Finset.univ : Finset (Fin 4)) =
      insert (0 : Fin 4) (insert 1 (insert 2 (insert 3 ∅))) := by decide
  have h_eq : momentExp ![p, p, q, q] =
      ((1 / (p : ℝ)) * (1 - 1 / (p : ℝ))) * ((1 / (q : ℝ)) * (1 - 1 / (q : ℝ))) := by
    rw [momentExp, huniv4]
    rw [sum_powerset_insert 0 _ (by decide), sum_powerset_insert 1 _ (by decide),
      sum_powerset_insert 2 _ (by decide), sum_powerset_insert 3 _ (by decide)]
    simp only [Finset.powerset_empty, Finset.sum_singleton]
    simp_rw [prod_image_ppqq _ hpq, ← huniv4, prod_sdiff_univ4]
    simp only [Finset.mem_insert, Finset.notMem_empty, or_self, or_false, or_true, true_or,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    norm_num
    field_simp [hp_pos.ne', hq_pos.ne']
    ring
  rw [h_eq]
  have hp1 : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ p)) hp_pos.le
    linarith
  have hq1 : 0 ≤ 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ q)) hq_pos.le
    linarith
  have hA_bd : (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ≤ 1 / (p : ℝ) :=
    mul_le_of_le_one_right (by positivity) (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
  have hB_bd : (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ≤ 1 / (q : ℝ) :=
    mul_le_of_le_one_right (by positivity) (by linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity])
  exact ⟨mul_nonneg (mul_nonneg (by positivity) hp1) (mul_nonneg (by positivity) hq1),
    mul_le_mul hA_bd hB_bd (by positivity) (by positivity)⟩

private lemma fin4_nonuniq_cases {r : Fin 4 → ℕ}
    (hnu : ∀ i₀ : Fin 4, ∃ j : Fin 4, r j = r i₀ ∧ j ≠ i₀) :
    (r = fun _ ↦ r 0) ∨
      (r 0 ≠ r 2 ∧ r = ![r 0, r 0, r 2, r 2]) ∨
      (r 0 ≠ r 1 ∧ r = ![r 0, r 1, r 0, r 1]) ∨
      (r 0 ≠ r 1 ∧ r = ![r 0, r 1, r 1, r 0]) := by
  have h0 : r 1 = r 0 ∨ r 2 = r 0 ∨ r 3 = r 0 := by
    obtain ⟨j, hj, hne⟩ := hnu 0
    fin_cases j <;> simp_all
  have h1 : r 0 = r 1 ∨ r 2 = r 1 ∨ r 3 = r 1 := by
    obtain ⟨j, hj, hne⟩ := hnu 1
    fin_cases j <;> simp_all
  have h2 : r 0 = r 2 ∨ r 1 = r 2 ∨ r 3 = r 2 := by
    obtain ⟨j, hj, hne⟩ := hnu 2
    fin_cases j <;> simp_all
  have h3 : r 0 = r 3 ∨ r 1 = r 3 ∨ r 2 = r 3 := by
    obtain ⟨j, hj, hne⟩ := hnu 3
    fin_cases j <;> simp_all
  by_cases h01 : r 1 = r 0 <;> by_cases h02 : r 2 = r 0
  · left; ext i; fin_cases i <;> simp <;> omega
  · right; left; refine ⟨Ne.symm h02, ?_⟩; ext i; fin_cases i <;> simp <;> omega
  · right; right; left; refine ⟨Ne.symm h01, ?_⟩; ext i; fin_cases i <;> simp <;> omega
  · right; right; right; refine ⟨Ne.symm h01, ?_⟩; ext i; fin_cases i <;> simp <;> omega

/-- Fourth-moment transfer: for a finite set `R` of primes and `X ≥ 1`, the fourth moment
`∑_{1 ≤ n ≤ X} (ν_R(n) - μ_R) ^ 4` is bounded by `X (μ_R + 3 μ_R ^ 2) + 16 |R| ^ 4`. -/
theorem fourth_moment_transfer {R : Finset ℕ} (hR : ∀ r ∈ R, r.Prime) {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ((∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) - ∑ r ∈ R, (1 : ℝ) / (r : ℝ)) ^ 4 ≤
      X * ((∑ r ∈ R, (1 : ℝ) / (r : ℝ)) + 3 * (∑ r ∈ R, (1 : ℝ) / (r : ℝ)) ^ 2) +
        16 * (R.card : ℝ) ^ 4 := by
  classical
  set T4 : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 ↦ R)
  have hpow (n : ℕ) :
      ((∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) - ∑ r ∈ R, (1 : ℝ) / (r : ℝ)) ^ 4 =
        ∑ r ∈ T4, ∏ i : Fin 4, ((if r i ∣ n then (1 : ℝ) else 0) - 1 / (r i : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [one_div]
    exact Finset.sum_pow' R (fun r ↦ (if r ∣ n then (1 : ℝ) else 0) - (r : ℝ)⁻¹) 4
  have hquad : ∑ r ∈ T4, ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ∏ i : Fin 4, ((if r i ∣ n then (1 : ℝ) else 0) - 1 / (r i : ℝ)) ≤
      X * (∑ r ∈ T4, momentExp r) + 16 * (T4.card : ℝ) := by
    have hpt : ∀ r ∈ T4,
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ∏ i : Fin 4, ((if r i ∣ n then (1 : ℝ) else 0) - 1 / (r i : ℝ)) ≤
          X * momentExp r + 16 := fun r hr ↦ by
      have hr_pr : ∀ i, (r i).Prime := fun i ↦
        hR (r i) (Fintype.mem_piFinset.mp hr i)
      exact (abs_le.mp (quadruple_transfer hr_pr hX)).2 |> fun h ↦ by linarith
    calc ∑ r ∈ T4, _
        ≤ ∑ r ∈ T4, (X * momentExp r + 16) := Finset.sum_le_sum hpt
      _ = X * (∑ r ∈ T4, momentExp r) + 16 * (T4.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  have hT4_card : (T4.card : ℝ) = (R.card : ℝ) ^ 4 := by
    dsimp only [T4]
    rw [Fintype.card_piFinset]
    simp
  set μ : ℝ := ∑ r ∈ R, (1 : ℝ) / (r : ℝ)
  let f₁ : ℕ × ℕ → (Fin 4 → ℕ) := fun pq ↦ ![pq.1, pq.1, pq.2, pq.2]
  let f₂ : ℕ × ℕ → (Fin 4 → ℕ) := fun pq ↦ ![pq.1, pq.2, pq.1, pq.2]
  let f₃ : ℕ × ℕ → (Fin 4 → ℕ) := fun pq ↦ ![pq.1, pq.2, pq.2, pq.1]
  let T4_nonuniq : Finset (Fin 4 → ℕ) :=
    T4.filter (fun r ↦ ¬ ∃ i₀ : Fin 4, ∀ j : Fin 4, r j = r i₀ → j = i₀)
  have hE_split : ∑ r ∈ T4, momentExp r = ∑ r ∈ T4_nonuniq, momentExp r := by
    rw [← Finset.sum_filter_add_sum_filter_not T4
      (fun r ↦ ∃ i₀ : Fin 4, ∀ j : Fin 4, r j = r i₀ → j = i₀) momentExp]
    have hzero : ∑ r ∈ T4.filter (fun r ↦ ∃ i₀ : Fin 4, ∀ j : Fin 4, r j = r i₀ → j = i₀),
        momentExp r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ momentExp_eq_zero_of_unique (Finset.mem_filter.mp hr).2
    rw [hzero, zero_add]
  have hsub_nonuniq : T4_nonuniq ⊆
      R.image (fun p _ ↦ p) ∪ (R.offDiag.image f₁ ∪ R.offDiag.image f₂ ∪ R.offDiag.image f₃) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrT4, hnu⟩
    have hrR : ∀ i, r i ∈ R := Fintype.mem_piFinset.mp hrT4
    push Not at hnu
    rcases fin4_nonuniq_cases hnu with hr_const | ⟨h02, hr1⟩ | ⟨h01, hr2⟩ | ⟨h01, hr3⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r 0, hrR 0, hr_const.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(r 0, r 2), Finset.mem_offDiag.mpr ⟨hrR 0, hrR 2, h02⟩, hr1.symm⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(r 0, r 1), Finset.mem_offDiag.mpr ⟨hrR 0, hrR 1, h01⟩, hr2.symm⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(r 0, r 1), Finset.mem_offDiag.mpr ⟨hrR 0, hrR 1, h01⟩, hr3.symm⟩))
  have hf2_eq (pq : ℕ × ℕ) : momentExp (f₂ pq) = momentExp (f₁ pq) := by
    have hcomp : f₂ pq = f₁ pq ∘ Equiv.swap (1 : Fin 4) 2 := by
      ext i; fin_cases i <;> simp [f₁, f₂, Equiv.swap_apply_def]
    rw [hcomp, momentExp_perm]
  have hf3_eq (pq : ℕ × ℕ) : momentExp (f₃ pq) = momentExp (f₁ pq) := by
    have hcomp : f₃ pq = f₁ pq ∘ Equiv.swap (1 : Fin 4) 3 := by
      ext i; fin_cases i <;> simp [f₁, f₃, Equiv.swap_apply_def]
    rw [hcomp, momentExp_perm]
  have hsum_union_le (A B : Finset (Fin 4 → ℕ)) (hA : ∀ r ∈ A, 0 ≤ momentExp r)
      (hB : ∀ r ∈ B, 0 ≤ momentExp r) :
      ∑ r ∈ A ∪ B, momentExp r ≤ ∑ r ∈ A, momentExp r + ∑ r ∈ B, momentExp r := by
    have hinter := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := momentExp)
    have hnn : 0 ≤ ∑ r ∈ A ∩ B, momentExp r :=
      Finset.sum_nonneg fun r hr ↦ hA r (Finset.mem_inter.mp hr).1
    linarith
  have hnn_const : ∀ r ∈ R.image (fun p (_ : Fin 4) ↦ p), 0 ≤ momentExp r := by
    rintro _ hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    exact (momentExp_const (hR p hp).two_le).1
  have hnn_f1 : ∀ r ∈ R.offDiag.image f₁, 0 ≤ momentExp r := by
    rintro _ hr
    rcases Finset.mem_image.mp hr with ⟨⟨p, q⟩, hpq, rfl⟩
    have hmem := Finset.mem_offDiag.mp hpq
    exact (momentExp_ppqq (hR p hmem.1).two_le (hR q hmem.2.1).two_le hmem.2.2).1
  have hnn_f2 : ∀ r ∈ R.offDiag.image f₂, 0 ≤ momentExp r := by
    rintro _ hr
    rcases Finset.mem_image.mp hr with ⟨⟨p, q⟩, hpq, rfl⟩
    have hmem := Finset.mem_offDiag.mp hpq
    rw [hf2_eq]
    exact (momentExp_ppqq (hR p hmem.1).two_le (hR q hmem.2.1).two_le hmem.2.2).1
  have hnn_f3 : ∀ r ∈ R.offDiag.image f₃, 0 ≤ momentExp r := by
    rintro _ hr
    rcases Finset.mem_image.mp hr with ⟨⟨p, q⟩, hpq, rfl⟩
    have hmem := Finset.mem_offDiag.mp hpq
    rw [hf3_eq]
    exact (momentExp_ppqq (hR p hmem.1).two_le (hR q hmem.2.1).two_le hmem.2.2).1
  have hnn_12 : ∀ r ∈ R.offDiag.image f₁ ∪ R.offDiag.image f₂, 0 ≤ momentExp r := fun r hr ↦
    (Finset.mem_union.mp hr).elim (hnn_f1 r) (hnn_f2 r)
  have hnn_123 : ∀ r ∈ R.offDiag.image f₁ ∪ R.offDiag.image f₂ ∪ R.offDiag.image f₃,
      0 ≤ momentExp r := fun r hr ↦
    (Finset.mem_union.mp hr).elim (hnn_12 r) (hnn_f3 r)
  have hnn_all : ∀ r ∈ R.image (fun p (_ : Fin 4) ↦ p) ∪
      (R.offDiag.image f₁ ∪ R.offDiag.image f₂ ∪ R.offDiag.image f₃), 0 ≤ momentExp r := fun r hr ↦
    (Finset.mem_union.mp hr).elim (hnn_const r) (hnn_123 r)
  have hconst_le : ∑ r ∈ R.image (fun p (_ : Fin 4) ↦ p), momentExp r ≤ μ := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ congr_fun hab 0)]
    exact Finset.sum_le_sum fun p hp ↦ (momentExp_const (hR p hp).two_le).2
  have hoff_le : ∑ pq ∈ R.offDiag, momentExp (f₁ pq) ≤ μ ^ 2 := by
    have h1 : ∑ pq ∈ R.offDiag, momentExp (f₁ pq) ≤
        ∑ pq ∈ R.offDiag, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ)) := by
      refine Finset.sum_le_sum fun ⟨p, q⟩ hpq ↦ ?_
      have hmem := Finset.mem_offDiag.mp hpq
      exact (momentExp_ppqq (hR p hmem.1).two_le (hR q hmem.2.1).two_le hmem.2.2).2
    have h2 : ∑ pq ∈ R.offDiag, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ)) ≤
        ∑ pq ∈ R ×ˢ R, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx ↦ Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hx).1,
          (Finset.mem_offDiag.mp hx).2.1⟩)
        (fun _ _ _ ↦ by positivity)
    have h3 : ∑ pq ∈ R ×ˢ R, (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ)) = μ ^ 2 := by
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, sq]
    exact h1.trans (h2.trans h3.le)
  have hf1_le : ∑ r ∈ R.offDiag.image f₁, momentExp r ≤ μ ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦
      Prod.ext (congr_fun hab 0) (congr_fun hab 2))]
    exact hoff_le
  have hf2_le : ∑ r ∈ R.offDiag.image f₂, momentExp r ≤ μ ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦
      Prod.ext (congr_fun hab 0) (congr_fun hab 1))]
    simp_rw [hf2_eq]
    exact hoff_le
  have hf3_le : ∑ r ∈ R.offDiag.image f₃, momentExp r ≤ μ ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦
      Prod.ext (congr_fun hab 0) (congr_fun hab 1))]
    simp_rw [hf3_eq]
    exact hoff_le
  have hsum_nonuniq_le : ∑ r ∈ T4_nonuniq, momentExp r ≤ μ + 3 * μ ^ 2 := by
    calc ∑ r ∈ T4_nonuniq, momentExp r
        ≤ ∑ r ∈ R.image (fun p _ ↦ p) ∪
            (R.offDiag.image f₁ ∪ R.offDiag.image f₂ ∪ R.offDiag.image f₃), momentExp r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_nonuniq (fun r hr _ ↦ hnn_all r hr)
      _ ≤ ∑ r ∈ R.image (fun p _ ↦ p), momentExp r +
            ∑ r ∈ R.offDiag.image f₁ ∪ R.offDiag.image f₂ ∪ R.offDiag.image f₃, momentExp r :=
          hsum_union_le _ _ hnn_const hnn_123
      _ ≤ ∑ r ∈ R.image (fun p _ ↦ p), momentExp r +
            (∑ r ∈ R.offDiag.image f₁ ∪ R.offDiag.image f₂, momentExp r +
              ∑ r ∈ R.offDiag.image f₃, momentExp r) := by
          gcongr; exact hsum_union_le _ _ hnn_12 hnn_f3
      _ ≤ ∑ r ∈ R.image (fun p _ ↦ p), momentExp r +
            ((∑ r ∈ R.offDiag.image f₁, momentExp r + ∑ r ∈ R.offDiag.image f₂, momentExp r) +
              ∑ r ∈ R.offDiag.image f₃, momentExp r) := by
          gcongr; exact hsum_union_le _ _ hnn_f1 hnn_f2
      _ ≤ μ + 3 * μ ^ 2 := by
          have htri : ∑ r ∈ R.offDiag.image f₁, momentExp r +
              ∑ r ∈ R.offDiag.image f₂, momentExp r +
              ∑ r ∈ R.offDiag.image f₃, momentExp r ≤ 3 * μ ^ 2 := by
            linarith [hf1_le, hf2_le, hf3_le]
          exact add_le_add hconst_le htri
  calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ((∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) - ∑ r ∈ R, (1 : ℝ) / (r : ℝ)) ^ 4
      = ∑ r ∈ T4, ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ∏ i : Fin 4, ((if r i ∣ n then (1 : ℝ) else 0) - 1 / (r i : ℝ)) := by
          rw [Finset.sum_congr rfl (fun n _ ↦ hpow n), Finset.sum_comm]
    _ ≤ X * (∑ r ∈ T4, momentExp r) + 16 * (T4.card : ℝ) := hquad
    _ ≤ X * (μ + 3 * μ ^ 2) + 16 * (R.card : ℝ) ^ 4 := by
        rw [hT4_card, hE_split]
        have hX0 : 0 ≤ X := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_nonuniq_le hX0) le_rfl

end ExceptionalBounds

end Papers.arxiv_2609_18054
