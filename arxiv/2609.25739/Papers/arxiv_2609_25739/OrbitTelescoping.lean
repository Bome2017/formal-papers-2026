module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, Abhishek Sarma, "On the
   positivity of truncated pentagonal number series and some conjectures of Merca",
   arXiv:2609.25739 (v1), https://arxiv.org/abs/2609.25739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25739/README.md.
-/

public import PaperLib.NumberTheory.QSeries.PentagonalTail
public import PaperLib.NumberTheory.QSeries.RestrictedPartition
public import Papers.arxiv_2609_25739.Defs

import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Forward-Orbit Telescoping Mechanism and Tail-Sum Correspondence

Saikia and Sarma's forward-orbit dynamical telescoping method (`arXiv:2609.25739v1`, Section 2)
for infinite products whose numerator and denominator factors link along iterates of a strictly
expanding map $e : \mathbb{N} \to \mathbb{N}$ ($m < e(m)$ for $m \ge 1$, $e(m) = c(m)\, m$),
together with the infinite-sum identification of the pentagonal tail $T_k(q)$:

- **Forward orbits (`orbit`)**: iterate positivity, linear growth $s + r \le e^{(r)}(s)$, and
  strict monotonicity `strictMono_iterate`.
- **Single-orbit telescoping (`one_sub_X_pow_mul_prod_range_geomFactor`,
  `one_sub_X_pow_mul_tprod_geomFactor`, `tprod_quot_orbit_eq_invOneSubXPow`)**: partial-product
  cancellation $(1 - q^s) \prod_{r = 0}^{N - 1} \frac{1 - q^{e^{(r+1)}(s)}}{1 - q^{e^{(r)}(s)}}
  = 1 - q^{e^{(N)}(s)}$ and infinite-product collapse to $(1 - q^s)^{-1}$ (Eq. (2.6)).
- **Disjoint-orbit cancellation (`prod_one_sub_pow_mul_boundedRestrictedSeries`,
  `prod_one_sub_pow_mul_orbit_eq`)**: regrouping the infinite product along pairwise disjoint seed
  orbits $S$ and the surviving complement $\mathbb{Z}_{\ge 1} \setminus \bigcup_{s \in S}
  \mathcal{O}_s$.
- **Tail-sum correspondence (`hasSum_pentagonalTail`, `pentagonalTail_eq_tsum`)**: equality between
  `pentagonalTail R k` and $\sum_{j \notin [-k, k-1]} (-1)^{j+k} q^{j(3j+1)/2}$.

## Main declarations

- `Papers.arxiv_2609_25739.orbit`, `Papers.arxiv_2609_25739.mem_orbit`,
  `Papers.arxiv_2609_25739.one_le_iterate`, `Papers.arxiv_2609_25739.add_le_iterate`,
  `Papers.arxiv_2609_25739.strictMono_iterate`, `Papers.arxiv_2609_25739.injective_iterate`.
- `Papers.arxiv_2609_25739.one_sub_X_pow_mul_prod_range_geomFactor`,
  `Papers.arxiv_2609_25739.hasProd_one_sub_X_pow_mul_geomFactor_orbit`,
  `Papers.arxiv_2609_25739.one_sub_X_pow_mul_tprod_geomFactor`,
  `Papers.arxiv_2609_25739.tprod_quot_orbit_eq_invOneSubXPow`.
- `Papers.arxiv_2609_25739.prod_one_sub_pow_mul_boundedRestrictedSeries`,
  `Papers.arxiv_2609_25739.prod_one_sub_pow_mul_orbit_eq`.
- `Papers.arxiv_2609_25739.hasSum_pentagonalTail`,
  `Papers.arxiv_2609_25739.hasSum_pentagonalTail_subtype`,
  `Papers.arxiv_2609_25739.pentagonalTail_eq_tsum`.

## Source correspondence

Corresponds to the orbit-telescoping mechanism of Section 2.1 (including Eq. (2.6)) and the
tail-sum rewriting of Section 2.2 in `arXiv:2609.25739v1`.
-/

public section

namespace Papers.arxiv_2609_25739

open PowerSeries Nat.Partition PaperLib.PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### Forward Orbits of Strictly Expanding Maps -/

/-- The forward orbit `{e^[r] s | r : ℕ}` of a seed `s` under an exponent map `e : ℕ → ℕ`. -/
def orbit (e : ℕ → ℕ) (s : ℕ) : Set ℕ :=
  Set.range fun r : ℕ ↦ e^[r] s

/-- Definitional unfolding of `orbit`. -/
lemma orbit_def (e : ℕ → ℕ) (s : ℕ) :
    orbit e s = Set.range fun r : ℕ ↦ e^[r] s := by rfl

@[simp, grind =]
lemma mem_orbit (e : ℕ → ℕ) (s m : ℕ) :
    m ∈ orbit e s ↔ ∃ r : ℕ, e^[r] s = m := by
  rw [orbit_def, Set.mem_range]

/-- Every seed belongs to its own forward orbit. -/
lemma mem_orbit_self (e : ℕ → ℕ) (s : ℕ) : s ∈ orbit e s := by
  rw [mem_orbit]
  exact ⟨0, rfl⟩

/-- Any iterate `e^[r] s` belongs to `orbit e s`. -/
lemma iterate_mem_orbit (e : ℕ → ℕ) (s r : ℕ) : e^[r] s ∈ orbit e s := by
  rw [mem_orbit]
  exact ⟨r, rfl⟩

/-- Forward orbits are closed under `e`. -/
lemma e_mem_orbit {e : ℕ → ℕ} {s m : ℕ} (hm : m ∈ orbit e s) : e m ∈ orbit e s := by
  rw [mem_orbit] at hm ⊢
  rcases hm with ⟨r, rfl⟩
  exact ⟨r + 1, Function.iterate_succ_apply' e r s⟩

/-- Every iterate of a positive integer under a strictly expanding map on `ℕ_{\ge 1}` is
positive. -/
lemma one_le_iterate {e : ℕ → ℕ} (he : ∀ m, 1 ≤ m → m < e m) {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    1 ≤ e^[r] s := by
  induction r with
  | zero => exact hs
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (lt_of_le_of_lt ih (he _ ih)).le

/-- Iterates of `s ≥ 1` under a strictly expanding map grow at least linearly: `s + r ≤ e^[r] s`. -/
lemma add_le_iterate {e : ℕ → ℕ} (he : ∀ m, 1 ≤ m → m < e m) {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    s + r ≤ e^[r] s := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hpos : 1 ≤ e^[r] s := one_le_iterate he hs r
    have hlt := he _ hpos
    omega

/-- Iterates of `s ≥ 1` under a strictly expanding map form a strictly increasing sequence. -/
theorem strictMono_iterate {e : ℕ → ℕ} (he : ∀ m, 1 ≤ m → m < e m) {s : ℕ} (hs : 1 ≤ s) :
    StrictMono fun r : ℕ ↦ e^[r] s :=
  strictMono_nat_of_lt_succ fun r ↦ by
    change e^[r] s < e^[r + 1] s
    rw [Function.iterate_succ_apply']
    exact he _ (one_le_iterate he hs r)

/-- Iterates of `s ≥ 1` under a strictly expanding map are injective. -/
lemma injective_iterate {e : ℕ → ℕ} (he : ∀ m, 1 ≤ m → m < e m) {s : ℕ} (hs : 1 ≤ s) :
    Function.Injective fun r : ℕ ↦ e^[r] s :=
  (strictMono_iterate he hs).injective

/-! ### Single-Orbit Telescoping and Disjoint-Orbit Cancellation -/

/-- Telescoping partial product along a single forward orbit `e^[r] s`:
`(1 - X^s) * ∏_{r < N} geomFactor R (e^[r] s) (c (e^[r] s)) = 1 - X^(e^[N] s)`. -/
theorem one_sub_X_pow_mul_prod_range_geomFactor (R : Type*) [CommRing R] {e c : ℕ → ℕ} {s : ℕ}
    (hs : 1 ≤ s) (he : ∀ m, 1 ≤ m → m < e m) (hdiv : ∀ m, 1 ≤ m → e m = c m * m) (N : ℕ) :
    (1 - (X : R⟦X⟧) ^ s) *
        ∏ r ∈ Finset.range N, geomFactor R (e^[r] s) (c (e^[r] s)) =
      1 - (X : R⟦X⟧) ^ (e^[N] s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hpos : 1 ≤ e^[N] s := one_le_iterate he hs N
    rw [one_sub_X_pow_mul_geomFactor, ← hdiv _ hpos, ← Function.iterate_succ_apply' e N s]

/-- Infinite-product telescoping along a single forward orbit `s ≥ 1`:
`HasProd (fun r ↦ if r = 0 then (1 - X^s) * geomFactor R s (c s) else geomFactor R (e^[r] s)
(c (e^[r] s))) 1` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_one_sub_X_pow_mul_geomFactor_orbit (R : Type*) [CommRing R] [TopologicalSpace R]
    {e c : ℕ → ℕ} {s : ℕ} (hs : 1 ≤ s) (he : ∀ m, 1 ≤ m → m < e m)
    (hdiv : ∀ m, 1 ≤ m → e m = c m * m) :
    HasProd
      (fun r : ℕ ↦
        if r = 0 then (1 - (X : R⟦X⟧) ^ s) * geomFactor R (e^[0] s) (c (e^[0] s))
        else geomFactor R (e^[r] s) (c (e^[r] s)))
      (1 : R⟦X⟧) := by
  have h1c : ∀ m, 1 ≤ m → 1 ≤ c m := fun m hm ↦ by
    have hlt := he m hm
    rw [hdiv m hm] at hlt
    rcases Nat.eq_zero_or_pos (c m) with hc0 | hcpos
    · simp [hc0] at hlt
    · exact hcpos
  have hF : ∀ d r, r ∉ Finset.range (d + 1) →
      (X : R⟦X⟧) ^ (d + 1) ∣
        (if r = 0 then (1 - (X : R⟦X⟧) ^ s) * geomFactor R (e^[0] s) (c (e^[0] s))
         else geomFactor R (e^[r] s) (c (e^[r] s))) - 1 := by
    intro d r hr
    rw [Finset.mem_range, not_lt] at hr
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ↓reduceIte]
    have hpos : 1 ≤ e^[r] s := one_le_iterate he hs r
    have hle : d + 1 ≤ e^[r] s := by
      have had := add_le_iterate he hs r
      omega
    exact (pow_dvd_pow (X : R⟦X⟧) hle).trans (X_pow_dvd_geomFactor_sub_one R (h1c _ hpos))
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) hF
  have hmk :
      (PowerSeries.mk fun d ↦
        (coeff d) (∏ r ∈ Finset.range (d + 1),
          if r = 0 then (1 - (X : R⟦X⟧) ^ s) * geomFactor R (e^[0] s) (c (e^[0] s))
          else geomFactor R (e^[r] s) (c (e^[r] s)))) = (1 : R⟦X⟧) := by
    ext d
    rw [coeff_mk]
    have hprod : ∏ r ∈ Finset.range (d + 1),
        (if r = 0 then (1 - (X : R⟦X⟧) ^ s) * geomFactor R (e^[0] s) (c (e^[0] s))
         else geomFactor R (e^[r] s) (c (e^[r] s))) =
        (1 - (X : R⟦X⟧) ^ s) *
          ∏ r ∈ Finset.range (d + 1), geomFactor R (e^[r] s) (c (e^[r] s)) := by
      rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp only [↓reduceIte]
      have hrest : ∏ x ∈ Finset.range d,
          (if x + 1 = 0 then (1 - (X : R⟦X⟧) ^ s) * geomFactor R (e^[0] s) (c (e^[0] s))
           else geomFactor R (e^[x + 1] s) (c (e^[x + 1] s))) =
          ∏ x ∈ Finset.range d, geomFactor R (e^[x + 1] s) (c (e^[x + 1] s)) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        simp
      rw [hrest]
      ring
    rw [hprod, one_sub_X_pow_mul_prod_range_geomFactor R hs he hdiv (d + 1)]
    have hed : d < e^[d + 1] s := by
      have had := add_le_iterate he hs (d + 1)
      omega
    rw [map_sub, coeff_X_pow, ite_eq_right hed.ne, sub_zero]
  rwa [hmk] at hp

/-- Single-orbit infinite product telescoping in `R⟦X⟧`:
`(1 - X^s) * ∏' r : ℕ, geomFactor R (e^[r] s) (c (e^[r] s)) = 1`. -/
theorem one_sub_X_pow_mul_tprod_geomFactor (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {e c : ℕ → ℕ} {s : ℕ} (hs : 1 ≤ s) (he : ∀ m, 1 ≤ m → m < e m)
    (hdiv : ∀ m, 1 ≤ m → e m = c m * m) :
    (1 - (X : R⟦X⟧) ^ s) *
        (∏' r : ℕ, geomFactor R (e^[r] s) (c (e^[r] s))) = 1 := by
  have h1c : ∀ m, 1 ≤ m → 1 ≤ c m := fun m hm ↦ by
    have hlt := he m hm
    rw [hdiv m hm] at hlt
    rcases Nat.eq_zero_or_pos (c m) with hc0 | hcpos
    · simp [hc0] at hlt
    · exact hcpos
  have hF : ∀ d r, r ∉ Finset.range (d + 1) →
      (X : R⟦X⟧) ^ (d + 1) ∣ geomFactor R (e^[r] s) (c (e^[r] s)) - 1 := by
    intro d r hr
    rw [Finset.mem_range, not_lt] at hr
    have hpos : 1 ≤ e^[r] s := one_le_iterate he hs r
    have hle : d + 1 ≤ e^[r] s := by
      have had := add_le_iterate he hs r
      omega
    exact (pow_dvd_pow (X : R⟦X⟧) hle).trans (X_pow_dvd_geomFactor_sub_one R (h1c _ hpos))
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun r : ℕ ↦ geomFactor R (e^[r] s) (c (e^[r] s))) (fun d ↦ Finset.range (d + 1)) hF
  rw [hp.tprod_eq]
  ext d
  rw [PowerSeries.coeff_mul]
  have hcut : ∀ b ≤ d,
      (coeff b) (PowerSeries.mk fun n ↦
        (coeff n) (∏ r ∈ Finset.range (n + 1), geomFactor R (e^[r] s) (c (e^[r] s)))) =
      (coeff b) (∏ r ∈ Finset.range (d + 1), geomFactor R (e^[r] s) (c (e^[r] s))) := by
    intro b hb
    rw [coeff_mk]
    exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (Nat.succ_le_succ hb))
      (fun r hr ↦ hF b r (Finset.mem_sdiff.mp hr).2)).symm
  have hsum :
      ∑ xy ∈ Finset.antidiagonal d,
        (coeff xy.1) (1 - (X : R⟦X⟧) ^ s) *
          (coeff xy.2) (PowerSeries.mk fun n ↦
            (coeff n) (∏ r ∈ Finset.range (n + 1), geomFactor R (e^[r] s) (c (e^[r] s)))) =
      ∑ xy ∈ Finset.antidiagonal d,
        (coeff xy.1) (1 - (X : R⟦X⟧) ^ s) *
          (coeff xy.2) (∏ r ∈ Finset.range (d + 1), geomFactor R (e^[r] s) (c (e^[r] s))) := by
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy2 : xy.2 ≤ d := Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_left xy.2 xy.1
    rw [hcut xy.2 hxy2]
  rw [hsum, ← PowerSeries.coeff_mul,
    one_sub_X_pow_mul_prod_range_geomFactor R hs he hdiv (d + 1)]
  have hed : d < e^[d + 1] s := by
    have had := add_le_iterate he hs (d + 1)
    omega
  rw [map_sub, coeff_X_pow, ite_eq_right hed.ne, sub_zero]

/-- Quotient single-orbit collapse
$\prod_{m \in \mathcal{O}_s} \frac{1 - q^{e(m)}}{1 - q^m} = \frac{1}{1 - q^s}$
over any Hausdorff commutative ring `R`. -/
theorem tprod_quot_orbit_eq_invOneSubXPow (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {e c : ℕ → ℕ} {s : ℕ} (hs : 1 ≤ s) (he : ∀ m, 1 ≤ m → m < e m)
    (hdiv : ∀ m, 1 ≤ m → e m = c m * m) :
    (∏' m : orbit e s, (1 - (X : R⟦X⟧) ^ e m.1) * invOneSubXPow R m.1) = invOneSubXPow R s := by
  let φ : ℕ → orbit e s := fun r ↦ ⟨e^[r] s, iterate_mem_orbit e s r⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun r₁ r₂ h ↦ injective_iterate he hs (congrArg Subtype.val h), fun m ↦ ?_⟩
    obtain ⟨r, hr⟩ := (mem_orbit e s m.1).mp m.2
    exact ⟨r, Subtype.ext hr⟩
  have hterm : ∀ r : ℕ,
      (1 - (X : R⟦X⟧) ^ e (φ r).1) * invOneSubXPow R (φ r).1 =
        geomFactor R (e^[r] s) (c (e^[r] s)) := by
    intro r
    have hpos : 1 ≤ e^[r] s := one_le_iterate he hs r
    dsimp only [φ]
    calc
      (1 - (X : R⟦X⟧) ^ e (e^[r] s)) * invOneSubXPow R (e^[r] s)
          = ((1 - (X : R⟦X⟧) ^ (e^[r] s)) * geomFactor R (e^[r] s) (c (e^[r] s))) *
              invOneSubXPow R (e^[r] s) := by
            rw [one_sub_X_pow_mul_geomFactor, ← hdiv _ hpos]
      _ = geomFactor R (e^[r] s) (c (e^[r] s)) *
            ((1 - (X : R⟦X⟧) ^ (e^[r] s)) * invOneSubXPow R (e^[r] s)) := by ring
      _ = geomFactor R (e^[r] s) (c (e^[r] s)) := by
            rw [one_sub_X_pow_mul_invOneSubXPow (Nat.ne_of_gt hpos), mul_one]
  have htprod :
      (∏' m : orbit e s, (1 - (X : R⟦X⟧) ^ e m.1) * invOneSubXPow R m.1) =
        ∏' r : ℕ, geomFactor R (e^[r] s) (c (e^[r] s)) := by
    rw [← (Equiv.ofBijective φ hφ_bij).tprod_eq]
    simp_rw [Equiv.ofBijective_apply, hterm]
  rw [htprod]
  have hmul := one_sub_X_pow_mul_tprod_geomFactor R hs he hdiv
  calc
    (∏' r : ℕ, geomFactor R (e^[r] s) (c (e^[r] s)))
        = (invOneSubXPow R s * (1 - (X : R⟦X⟧) ^ s)) *
            (∏' r : ℕ, geomFactor R (e^[r] s) (c (e^[r] s))) := by
          rw [mul_one_sub_X_pow_invOneSubXPow (Nat.ne_of_gt hs), one_mul]
    _ = invOneSubXPow R s *
          ((1 - (X : R⟦X⟧) ^ s) * (∏' r : ℕ, geomFactor R (e^[r] s) (c (e^[r] s)))) := by ring
    _ = invOneSubXPow R s := by rw [hmul, mul_one]

private lemma X_pow_dvd_prod_one_sub_sub_one (R : Type*) [CommRing R] (T : Finset ℕ)
    (g : ℕ → ℕ) {d : ℕ} (hg : ∀ s ∈ T, d + 1 ≤ g s) :
    (X : R⟦X⟧) ^ (d + 1) ∣ (∏ s ∈ T, (1 - (X : R⟦X⟧) ^ g s)) - 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha' : d + 1 ≤ g a := hg a (Finset.mem_insert_self a t)
    have ht' : ∀ s ∈ t, d + 1 ≤ g s := fun s hs ↦ hg s (Finset.mem_insert_of_mem hs)
    have hsub_a : (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ g a) - 1 := by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) ha')
    rw [show (1 - (X : R⟦X⟧) ^ g a) * (∏ s ∈ t, (1 - (X : R⟦X⟧) ^ g s)) - 1 =
      ((1 - (X : R⟦X⟧) ^ g a) - 1) * (∏ s ∈ t, (1 - (X : R⟦X⟧) ^ g s)) +
        ((∏ s ∈ t, (1 - (X : R⟦X⟧) ^ g s)) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hsub_a _) (ih ht')

/-- Disjoint-orbit cancellation: multiplying the full bounded-restricted partition series
`boundedRestrictedSeries R (fun _ ↦ True) c` by `∏ s ∈ S, (1 - X^s)` for a finite set `S` of
positive seeds with pairwise disjoint forward orbits under `e` yields
`boundedRestrictedSeries R (· ∉ ⋃ s ∈ S, orbit e s) c`. -/
theorem prod_one_sub_pow_mul_boundedRestrictedSeries (R : Type*) [CommRing R] {e c : ℕ → ℕ}
    (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s) (he : ∀ m, 1 ≤ m → m < e m)
    (hdiv : ∀ m, 1 ≤ m → e m = c m * m)
    (hdisj : (S : Set ℕ).PairwiseDisjoint (orbit e)) :
    (∏ s ∈ S, (1 - (X : R⟦X⟧) ^ s)) * boundedRestrictedSeries R (fun _ ↦ True) c =
      boundedRestrictedSeries R (fun m ↦ m ∉ ⋃ s ∈ S, orbit e s) c := by
  classical
  have hb : ∀ m, 1 ≤ m → 1 ≤ c m := fun m hm ↦ by
    have hlt := he m hm
    rw [hdiv m hm] at hlt
    rcases Nat.eq_zero_or_pos (c m) with hc0 | hcpos
    · simp [hc0] at hlt
    · exact hcpos
  ext d
  let N := d + 1
  let orbIdx (s : ℕ) : Finset ℕ := (Finset.range N).image (fun r ↦ e^[r] s - 1)
  let K : Finset ℕ := Finset.range d ∪ S.biUnion orbIdx
  have hK_range : Finset.range d ⊆ K := Finset.subset_union_left
  let K_orb := S.biUnion orbIdx
  let K_surv := K.filter fun m ↦ m + 1 ∉ ⋃ s ∈ S, orbit e s
  have hK_orb_sub : K_orb ⊆ K := Finset.subset_union_right
  have horb_mem : ∀ {m : ℕ}, m ∈ K → (m ∈ K_orb ↔ m + 1 ∈ ⋃ s ∈ S, orbit e s) := by
    intro m hm
    constructor
    · intro hm_orb
      rw [Finset.mem_biUnion] at hm_orb
      obtain ⟨s, hs, hm_s⟩ := hm_orb
      simp only [orbIdx, Finset.mem_image, Finset.mem_range] at hm_s
      obtain ⟨r, _, hr_eq⟩ := hm_s
      have hr_eq' : e^[r] s - 1 = m := hr_eq
      have hpos : 1 ≤ e^[r] s := one_le_iterate he (hS s hs) r
      rw [Set.mem_iUnion₂]
      exact ⟨s, hs, (mem_orbit e s (m + 1)).mpr ⟨r, by omega⟩⟩
    · intro hm_union
      rw [Set.mem_iUnion₂] at hm_union
      obtain ⟨s, hs, hm_s⟩ := hm_union
      obtain ⟨r, hr⟩ := (mem_orbit e s (m + 1)).mp hm_s
      have hr' : e^[r] s = m + 1 := hr
      by_cases hrN : r < N
      · rw [Finset.mem_biUnion]
        refine ⟨s, hs, ?_⟩
        simp only [orbIdx, Finset.mem_image, Finset.mem_range]
        exact ⟨r, hrN, by omega⟩
      · have hm_lt : m ∈ Finset.range d := by
          rcases Finset.mem_union.mp hm with hm_r | hm_b
          · exact hm_r
          · exact False.elim (by
              rw [Finset.mem_biUnion] at hm_b
              obtain ⟨s', hs', hm_s'⟩ := hm_b
              simp only [orbIdx, Finset.mem_image, Finset.mem_range] at hm_s'
              obtain ⟨r', hr'N, hr'eq⟩ := hm_s'
              have hr'eq' : e^[r'] s' - 1 = m := hr'eq
              have hpos' : 1 ≤ e^[r'] s' := one_le_iterate he (hS s' hs') r'
              have hmem1 : m + 1 ∈ orbit e s := (mem_orbit e s _).mpr ⟨r, hr'⟩
              have hmem2 : m + 1 ∈ orbit e s' := (mem_orbit e s' _).mpr ⟨r', by omega⟩
              have heq_ss' : s = s' := by
                by_contra hne
                exact Set.disjoint_left.mp (hdisj hs hs' hne) hmem1 hmem2
              subst heq_ss'
              have heq_r :=
                injective_iterate he (hS s hs) (hr'.trans (by omega : e^[r'] s = m + 1).symm)
              omega)
        rw [Finset.mem_range] at hm_lt
        have had := add_le_iterate he (hS s hs) r
        have hs1' := hS s hs
        omega
  have hK_split :
      ∏ m ∈ K, geomFactor R (m + 1) (c (m + 1)) =
        (∏ m ∈ K_orb, geomFactor R (m + 1) (c (m + 1))) *
          ∏ m ∈ K,
            (if m + 1 ∉ ⋃ s ∈ S, orbit e s then geomFactor R (m + 1) (c (m + 1)) else 1) := by
    have hdisj_K : Disjoint K_orb K_surv := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_filter] at hm2
      exact hm2.2 ((horb_mem (hK_orb_sub hm1)).mp hm1)
    have hunion : K_orb ∪ K_surv = K := by
      ext m
      simp only [Finset.mem_union, K_surv, Finset.mem_filter]
      constructor
      · rintro (hm | ⟨hm, _⟩)
        · exact hK_orb_sub hm
        · exact hm
      · intro hm
        by_cases hmem : m + 1 ∈ ⋃ s ∈ S, orbit e s
        · exact Or.inl ((horb_mem hm).mpr hmem)
        · exact Or.inr ⟨hm, hmem⟩
    have hsurv_prod :
        ∏ m ∈ K, (if m + 1 ∉ ⋃ s ∈ S, orbit e s then geomFactor R (m + 1) (c (m + 1)) else 1) =
          ∏ m ∈ K_surv, geomFactor R (m + 1) (c (m + 1)) := by
      rw [← Finset.prod_filter]
    rw [hsurv_prod, ← Finset.prod_union hdisj_K, hunion]
  have hK_orb_prod :
      ∏ m ∈ K_orb, geomFactor R (m + 1) (c (m + 1)) =
        ∏ s ∈ S, ∏ r ∈ Finset.range N, geomFactor R (e^[r] s) (c (e^[r] s)) := by
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hpos := one_le_iterate he (hS s hs) r
        change geomFactor R ((e^[r] s - 1) + 1) (c ((e^[r] s - 1) + 1)) =
          geomFactor R (e^[r] s) (c (e^[r] s))
        rw [Nat.sub_add_cancel hpos]
      · intro r1 _ r2 _ heq
        dsimp only at heq
        have hp1 := one_le_iterate he (hS s hs) r1
        have hp2 := one_le_iterate he (hS s hs) r2
        exact injective_iterate he (hS s hs) (by dsimp only; omega)
    · intro s1 hs1 s2 hs2 hne
      change Disjoint (orbIdx s1) (orbIdx s2)
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [orbIdx, Finset.mem_image, Finset.mem_range] at hm1 hm2
      obtain ⟨r1, _, hr1⟩ := hm1
      obtain ⟨r2, _, hr2⟩ := hm2
      have hp1 := one_le_iterate he (hS s1 hs1) r1
      have hp2 := one_le_iterate he (hS s2 hs2) r2
      exact Set.disjoint_left.mp (hdisj hs1 hs2 hne)
        (iterate_mem_orbit e s1 r1)
        ((mem_orbit e s2 _).mpr ⟨r2, by omega⟩)
  have hmul_cancel :
      (∏ s ∈ S, (1 - (X : R⟦X⟧) ^ s)) * ∏ m ∈ K_orb, geomFactor R (m + 1) (c (m + 1)) =
        ∏ s ∈ S, (1 - (X : R⟦X⟧) ^ (e^[N] s)) := by
    rw [hK_orb_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    exact one_sub_X_pow_mul_prod_range_geomFactor R (hS s hs) he hdiv N
  have hdvd_one :
      (X : R⟦X⟧) ^ (d + 1) ∣ (∏ s ∈ S, (1 - (X : R⟦X⟧) ^ (e^[N] s))) - 1 :=
    X_pow_dvd_prod_one_sub_sub_one R S (fun s ↦ e^[N] s) fun s hs ↦ by
      have had := add_le_iterate he (hS s hs) N
      have hs1' := hS s hs
      omega
  have hprod_d :
      ((∏ s ∈ S, (1 - (X : R⟦X⟧) ^ s)) * ∏ m ∈ K, geomFactor R (m + 1) (c (m + 1))).coeff d =
        ((∏ m ∈ K,
          if m + 1 ∉ ⋃ s ∈ S, orbit e s then geomFactor R (m + 1) (c (m + 1)) else 1)).coeff d := by
    rw [hK_split, ← mul_assoc, hmul_cancel]
    set P_end := ∏ s ∈ S, (1 - (X : R⟦X⟧) ^ (e^[N] s))
    set G_surv := ∏ m ∈ K,
      if m + 1 ∉ ⋃ s ∈ S, orbit e s then geomFactor R (m + 1) (c (m + 1)) else 1
    have hdvd_mul : (X : R⟦X⟧) ^ (d + 1) ∣ P_end * G_surv - G_surv := by
      rw [show P_end * G_surv - G_surv = (P_end - 1) * G_surv by ring]
      exact dvd_mul_of_dvd_left hdvd_one _
    have hc := X_pow_dvd_iff.mp hdvd_mul d (Nat.lt_succ_self d)
    rwa [map_sub, sub_eq_zero] at hc
  have hLHS :
      ((∏ s ∈ S, (1 - (X : R⟦X⟧) ^ s)) * boundedRestrictedSeries R (fun _ ↦ True) c).coeff d =
        ((∏ s ∈ S, (1 - (X : R⟦X⟧) ^ s)) * ∏ m ∈ K, geomFactor R (m + 1) (c (m + 1))).coeff d := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy2 : xy.2 ≤ d := Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_left xy.2 xy.1
    have hcoeff_all :=
      coeff_boundedRestrictedSeries_eq_prod_of_range_subset R (fun _ ↦ True) c hb hxy2 hK_range
    simp only [↓reduceIte] at hcoeff_all
    rw [hcoeff_all]
  have hRHS := coeff_boundedRestrictedSeries_eq_prod_of_range_subset R
    (fun m ↦ m ∉ ⋃ s ∈ S, orbit e s) c hb le_rfl hK_range
  rw [hLHS, hprod_d, ← hRHS]

/-- Denominator-free orbit-telescoping identity combining
`prod_one_sub_pow_mul_boundedRestrictedSeries` with `boundedRestrictedSeries_mul_pentagonalSeries`:
`(∏ s ∈ S, (1 - X^s)) * prodOneSubPow R e =
  boundedRestrictedSeries R (· ∉ ⋃ s ∈ S, orbit e s) c * pentagonalSeries R`. -/
theorem prod_one_sub_pow_mul_orbit_eq (R : Type*) [CommRing R] {e c : ℕ → ℕ}
    (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s) (he : ∀ m, 1 ≤ m → m < e m)
    (hdiv : ∀ m, 1 ≤ m → e m = c m * m)
    (hdisj : (S : Set ℕ).PairwiseDisjoint (orbit e)) :
    (∏ s ∈ S, (1 - (X : R⟦X⟧) ^ s)) * prodOneSubPow R e =
      boundedRestrictedSeries R (fun m ↦ m ∉ ⋃ s ∈ S, orbit e s) c *
        PowerSeries.pentagonalSeries R := by
  rw [← boundedRestrictedSeries_mul_pentagonalSeries R (fun m hm ↦ (he m hm).le) hdiv,
    ← mul_assoc, prod_one_sub_pow_mul_boundedRestrictedSeries R S hS he hdiv hdisj]

/-! ### Tail-Sum Correspondence -/

/-- The pentagonal tail `pentagonalTail R k` equals the infinite sum
$\sum_{j \notin [-k, k-1]} (-1)^{j+k} X^{j(3j+1)/2}$ in `PowerSeries.WithPiTopology`. -/
theorem hasSum_pentagonalTail (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    HasSum
      (fun j : ℤ ↦
        if j ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1) then (0 : R⟦X⟧)
        else (((j + (k : ℤ)).negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-j))
      (pentagonalTail R k) := by
  let g : ℤ → R⟦X⟧ := fun j ↦
    if j ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1) then (0 : R⟦X⟧)
    else (((j + (k : ℤ)).negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-j)
  have hinj : Function.Injective (fun j : ℤ ↦ pentagonal (-j)) :=
    pentagonal_injective.comp neg_injective
  have hg_eq :
      g = (fun n ↦ PowerSeries.monomial n ((pentagonalTail R k).coeff n)) ∘
        (fun j : ℤ ↦ pentagonal (-j)) := by
    funext j
    dsimp only [Function.comp_apply, g]
    rw [monomial_eq_C_mul_X_pow, coeff_pentagonalTail_pentagonal]
    have hmem_iff : -j ∈ Finset.Icc (1 - (k : ℤ)) k ↔ j ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1) := by
      simp only [Finset.mem_Icc]
      omega
    by_cases hj : j ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)
    · rw [ite_eq_left hj, ite_eq_left (hmem_iff.mpr hj), map_zero, zero_mul]
    · rw [ite_eq_right hj, ite_eq_right (mt hmem_iff.mp hj)]
      have hsgn :
          (-1 : R) ^ k * (((-j).negOnePow : ℤ) : R) = (((j + (k : ℤ)).negOnePow : ℤ) : R) := by
        have hpar : (↑(Int.negOnePow (-j)) : ℤ) * (-1 : ℤ) ^ k =
            (↑(Int.negOnePow (j + (k : ℤ))) : ℤ) := by
          rw [Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul,
            Int.coe_negOnePow_natCast]
        have hcast := congrArg (Int.castRingHom R) hpar
        simp only [map_mul, map_pow, map_neg, map_one] at hcast
        simpa [mul_comm] using hcast
      rw [hsgn, map_intCast]
  change HasSum g (pentagonalTail R k)
  rw [hg_eq, hinj.hasSum_iff]
  · exact (pentagonalTail R k).hasSum_of_monomials_self
  · intro n hn
    have hnot : n ∉ Set.range pentagonal := by
      intro ⟨r, hr⟩
      exact hn ⟨-r, by simp [hr]⟩
    rw [coeff_pentagonalTail_eq_zero_of_not_mem R k hnot, map_zero]

/-- Subtype `HasSum` form of `hasSum_pentagonalTail` indexed by
`{j : ℤ // j ∉ Finset.Icc (-k) (k - 1)}`. -/
theorem hasSum_pentagonalTail_subtype (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    HasSum
      (fun j : {j : ℤ // j ∉ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)} ↦
        (((j.1 + (k : ℤ)).negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-j.1))
      (pentagonalTail R k) := by
  have hs := hasSum_pentagonalTail R k
  let f : ℤ → R⟦X⟧ := fun j ↦
    if j ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1) then (0 : R⟦X⟧)
    else (((j + (k : ℤ)).negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-j)
  have hcomp :
      (fun j : {j : ℤ // j ∉ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)} ↦
        (((j.1 + (k : ℤ)).negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-j.1)) =
        f ∘ Subtype.val := by
    funext j
    simp only [Function.comp_apply, f, j.2, ↓reduceIte]
  rw [hcomp, Subtype.coe_injective.hasSum_iff]
  · exact hs
  · intro j hj
    have hj_mem : j ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1) := by
      by_contra hnot
      exact hj ⟨⟨j, hnot⟩, rfl⟩
    simp only [f, hj_mem, ↓reduceIte]

/-- Subtype `tsum` form of `hasSum_pentagonalTail` over `j ∉ Finset.Icc (-k) (k - 1)` in any
Hausdorff commutative ring `R`. -/
theorem pentagonalTail_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (k : ℕ) :
    pentagonalTail R k =
      ∑' j : {j : ℤ // j ∉ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)},
        (((j.1 + (k : ℤ)).negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-j.1) :=
  (hasSum_pentagonalTail_subtype R k).tsum_eq.symm

end Papers.arxiv_2609_25739
