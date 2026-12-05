module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Seewoo Lee, Ken Ono, "Formalized
   $q$-series: The Rogers-Ramanujan Identities and Beyond", arXiv:2607.01544,
   https://arxiv.org/abs/2607.01544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2607_01544.FiniteQIdentities
public import Papers.arxiv_2607_01544.StrongNonarchimedean

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Infinite $q$-Pochhammer Symbols, Infinite $q$-Binomial Theorem, and Limiting Bailey's Lemma

Formalization of infinite $q$-Pochhammer symbols, existence, functoriality, invertibility,
shifting/splitting identities, the infinite $q$-binomial theorem, the $q$-binomial series identity,
the inverse infinite $q$-Pochhammer expansion, and the limiting Bailey's lemma over complete
strongly non-archimedean commutative rings.

## Main declarations

- `qPochhammerInf`, `qPochhammerInf_def`, `qPochhammerInf_zero_left`, `qPochhammerInf_one_left`.
- `multipliable_one_sub_mul_pow`, `multipliable_one_sub_mul_pow_conditional`,
  `qPochhammerInf_eq_tprod`, `hasProd_qPochhammerInf_conditional`, `hasProd_qPochhammerInf`,
  `tendsto_qPochhammer`, `map_qPochhammerInf_of_multipliable`, `map_qPochhammerInf`.
- `isUnit_qPochhammer_of_forall_isTopologicallyNilpotent`,
  `isUnit_qPochhammer_of_isTopologicallyNilpotent`, `isUnit_qPochhammer_self`,
  `isUnit_qPochhammerInf_of_isTopologicallyNilpotent`, `isUnit_qPochhammerInf_self`,
  `tendsto_ringInverse_qPochhammer`, `tendsto_ringInverse_qPochhammer_self`,
  `tendsto_qPochhammerInf_shift_one`.
- `qPochhammerInf_eq_qPochhammer_mul`, `isUnit_qPochhammer_of_isUnit_qPochhammerInf`,
  `isUnit_qPochhammerInf_shift_of_isUnit`,
  `qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul_of_isUnit`,
  `qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul`,
  `qPochhammerInf_eq_prod_range`, `qPochhammerInf_split_counterexample_zero`.
- `qPochhammerInfInner`, `qPochhammerInfInner_def`, `summable_qPochhammerInfInner`,
  `qPochhammerInf_eq_tsum`, `summable_ringInverse_qPochhammer_mul_pow`,
  `summable_qBinomialSeries_term`, `qPochhammerInf_mul_tsum_inv_qPochhammer`,
  `ringInverse_qPochhammerInf_eq_tsum`, `qPochhammerInf_div_qPochhammerInf_eq_tsum`.
- `bailey_lemma_basic`, `summable_qBinom_qPochhammer_term`, `qBinom_qPochhammer_tsum`,
  `summable_bailey_limit_lhs`, `qBaileyLemma_limit'`, `hasSum_bailey_limit`.

## Source correspondence

- `main.tex` (`arXiv:2607.01544`):
  - §3.2 (L653–676): `qPochhammerInf`.
  - §3.3: `lem:poch-inf-exists` (L771–784), `lem:poch-inf-func` (L787–803).
  - §3.5: `lem:shift` (L928–945), `lem:split` (L946–962), `lem:binom-thm-inf` / `lem:poch-inf`
    (L989–1014), `thm:q-binomial-series` (L1017–1066), `lem:poch-inf-inv` (L1069–1085).
  - §3.6: `lem:bailey-basic` (L1308–1332), `lem:bailey-limit-2` (L1385–1402, 1467–1480),
    `lem:binomial-aux-2` (L1428–1454).

## Formalization Notes

- In `main.tex` (`arXiv:2607.01544`, `lem:split`, L948), the prose
  states the splitting identity for any $n \in \mathbb{N}$, whereas the Lean statement at L960
  includes the necessary guard `m ≠ 0`. At $m = 0$ the right-hand side is an empty product equal to
  $1$, whereas over $\mathbb{Z}$ with the discrete topology ($0$ topologically nilpotent) we have
  $(1; 0)_\infty = 0 \ne 1$ (`qPochhammerInf_split_counterexample_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2607_01544

open Filter Topology
open Finset (range)
open QAnalogue (qBinom qPochhammer)
open scoped Pointwise

/-! ### Part A: Infinite $q$-Pochhammer Symbol, Existence, Functoriality, and Units -/

section InfiniteQPochhammerDef

/-- The infinite $q$-Pochhammer symbol $(a; q)_\infty := \prod_{i = 0}^\infty (1 - a q^i)$, defined
as the conditional infinite product over $\mathbb{N}$. -/
noncomputable def qPochhammerInf {R : Type*} [TopologicalSpace R] [CommRing R] (a q : R) : R :=
  ∏'[SummationFilter.conditional ℕ] i, (1 - a * q ^ i)

/-- Explicit unfolding of `qPochhammerInf` as a conditional infinite product over `ℕ`. -/
lemma qPochhammerInf_def {R : Type*} [TopologicalSpace R] [CommRing R] (a q : R) :
    qPochhammerInf a q = ∏'[SummationFilter.conditional ℕ] i, (1 - a * q ^ i) := rfl

/-- Base evaluation $(0; q)_\infty = 1$ in any topological commutative ring. -/
@[simp] lemma qPochhammerInf_zero_left {R : Type*} [TopologicalSpace R] [CommRing R] (q : R) :
    qPochhammerInf 0 q = 1 := by simp [qPochhammerInf_def]

/-- Vanishing evaluation $(1; q)_\infty = 0$ in any Hausdorff topological commutative ring. -/
@[simp] lemma qPochhammerInf_one_left {R : Type*} [TopologicalSpace R] [T2Space R] [CommRing R]
    (q : R) : qPochhammerInf 1 q = 0 := by
  have hprod : HasProd (fun i : ℕ ↦ 1 - (1 : R) * q ^ i) 0 (SummationFilter.conditional ℕ) := by
    rw [hasProd_conditional_nat_iff]
    exact tendsto_nhds_of_eventually_eq <| Filter.eventually_atTop.mpr
      ⟨1, fun n hn ↦ Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hn) (by simp)⟩
  exact hprod.tprod_eq

end InfiniteQPochhammerDef

section ExistenceAndFunctoriality

variable {R : Type*} [CommRing R] [UniformSpace R] [CompleteSpace R]
  [StrongNonarchimedeanRing R] [IsUniformAddGroup R]

/-- Lemma `lem:poch-inf-exists`: $1 - a q^i$ is unconditionally multipliable when $q$ is
topologically nilpotent. -/
theorem multipliable_one_sub_mul_pow {a q : R} (hq : IsTopologicallyNilpotent q) :
    Multipliable (fun i : ℕ ↦ 1 - a * q ^ i) :=
  multipliable_one_sub_of_tendsto_zero <| by
    simpa only [Function.comp_def, mul_zero] using ((continuous_const_mul a).tendsto 0).comp hq

/-- Conditional multipliability of $1 - a q^i$ over $\mathbb{N}$ when $q$ is topologically
nilpotent. -/
theorem multipliable_one_sub_mul_pow_conditional {a q : R} (hq : IsTopologicallyNilpotent q) :
    Multipliable (fun i : ℕ ↦ 1 - a * q ^ i) (SummationFilter.conditional ℕ) :=
  (multipliable_one_sub_mul_pow hq).mono_filter (SummationFilter.conditional ℕ).le_atTop

/-- $(a; q)_\infty$ equals the unconditional product $\prod'_i (1 - a q^i)$ when $q$ is
topologically nilpotent. -/
theorem qPochhammerInf_eq_tprod [T2Space R] {a q : R} (hq : IsTopologicallyNilpotent q) :
    qPochhammerInf a q = ∏' i : ℕ, (1 - a * q ^ i) :=
  tprod_eq_of_multipliable_unconditional (multipliable_one_sub_mul_pow hq)

/-- Conditional `HasProd` witness for `qPochhammerInf a q` when $q$ is topologically nilpotent. -/
theorem hasProd_qPochhammerInf_conditional {a q : R} (hq : IsTopologicallyNilpotent q) :
    HasProd (fun i : ℕ ↦ 1 - a * q ^ i) (qPochhammerInf a q) (SummationFilter.conditional ℕ) :=
  (multipliable_one_sub_mul_pow_conditional hq).hasProd

/-- Unconditional `HasProd` witness for `qPochhammerInf a q` when $q$ is topologically nilpotent. -/
theorem hasProd_qPochhammerInf [T2Space R] {a q : R} (hq : IsTopologicallyNilpotent q) :
    HasProd (fun i : ℕ ↦ 1 - a * q ^ i) (qPochhammerInf a q) :=
  qPochhammerInf_eq_tprod hq ▸ (multipliable_one_sub_mul_pow hq).hasProd

/-- The finite $q$-Pochhammer partial products $(a; q)_n$ converge to $(a; q)_\infty$ as
$n \to \infty$ whenever $q$ is topologically nilpotent. -/
theorem tendsto_qPochhammer {a q : R} (hq : IsTopologicallyNilpotent q) :
    Filter.Tendsto (qPochhammer a q) Filter.atTop (𝓝 (qPochhammerInf a q)) :=
  hasProd_conditional_nat_iff.mp (hasProd_qPochhammerInf_conditional hq)

end ExistenceAndFunctoriality

/-- Any continuous ring homomorphism into a Hausdorff topological commutative ring preserves
`qPochhammerInf` whenever the source product converges conditionally. -/
theorem map_qPochhammerInf_of_multipliable {R S F : Type*} [CommRing R] [TopologicalSpace R]
    [CommRing S] [TopologicalSpace S] [T2Space S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (hf : Continuous f) {a q : R}
    (hm : Multipliable (fun i : ℕ ↦ 1 - a * q ^ i) (SummationFilter.conditional ℕ)) :
    f (qPochhammerInf a q) = qPochhammerInf (f a) (f q) := by
  rw [qPochhammerInf_def, qPochhammerInf_def, hm.map_tprod f hf]
  simp only [map_sub, map_one, map_mul, map_pow]

/-- Lemma `lem:poch-inf-func`: a continuous ring homomorphism from a complete strongly
non-archimedean commutative ring into a Hausdorff ring preserves $(a; q)_\infty$. -/
theorem map_qPochhammerInf {R S F : Type*} [CommRing R] [UniformSpace R]
    [StrongNonarchimedeanRing R] [CompleteSpace R] [IsUniformAddGroup R] [CommRing S]
    [TopologicalSpace S] [T2Space S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (hf : Continuous f) (a : R) {q : R} (hq : IsTopologicallyNilpotent q) :
    f (qPochhammerInf a q) = qPochhammerInf (f a) (f q) :=
  map_qPochhammerInf_of_multipliable f hf (multipliable_one_sub_mul_pow_conditional hq)

section UnitsAndConvergence

private lemma isTopologicallyNilpotent_mul_pow {R : Type*} [CommMonoidWithZero R]
    [TopologicalSpace R] [ContinuousMul R] {a q : R} (ha : IsTopologicallyNilpotent a)
    (hq : IsTopologicallyNilpotent q) (i : ℕ) : IsTopologicallyNilpotent (a * q ^ i) := by
  cases i with
  | zero => simpa using ha
  | succ i =>
    exact isTopologicallyNilpotent_mul_of_commute ha
      (isTopologicallyNilpotent_pow hq (Nat.succ_ne_zero i)) (Commute.all _ _)

private lemma qPochhammer_sub_one_mem_open_subrng {R : Type*} [CommRing R] [TopologicalSpace R]
    (W : OpenAddSubgroup R) (hWmul : (W : Set R) * (W : Set R) ⊆ W) {a q : R} {k : ℕ}
    (hmem : ∀ i < k, a * q ^ i ∈ W) : qPochhammer a q k - 1 ∈ W := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun i hi ↦ hmem i (Nat.lt_succ_of_lt hi)
    have hcurr := hmem k (Nat.lt_succ_self k)
    have hmul : (qPochhammer a q k - 1) * (a * q ^ k) ∈ W := hWmul (Set.mul_mem_mul hprev hcurr)
    rw [show qPochhammer a q (k + 1) - 1 =
      (qPochhammer a q k - 1) - (qPochhammer a q k - 1) * (a * q ^ k) - a * q ^ k by
        rw [QAnalogue.qPochhammer_succ_right]; ring]
    exact W.sub_mem (W.sub_mem hprev hmul) hcurr

section FiniteUnits

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]

/-- $(a; q)_k$ is a unit whenever every $a q^i$ ($i < k$) is topologically nilpotent. -/
theorem isUnit_qPochhammer_of_forall_isTopologicallyNilpotent {a q : R} {k : ℕ}
    (h : ∀ i < k, IsTopologicallyNilpotent (a * q ^ i)) : IsUnit (qPochhammer a q k) := by
  rw [QAnalogue.qPochhammer_def]
  exact Finset.prod_induction _ IsUnit (fun _ _ hx hy ↦ hx.mul hy) isUnit_one fun i hi ↦
    isUnit_one_sub_of_isTopologicallyNilpotent (h i (Finset.mem_range.mp hi))

/-- $(a; q)_k$ is a unit whenever both $a$ and $q$ are topologically nilpotent. -/
theorem isUnit_qPochhammer_of_isTopologicallyNilpotent {a q : R}
    (ha : IsTopologicallyNilpotent a) (hq : IsTopologicallyNilpotent q) (k : ℕ) :
    IsUnit (qPochhammer a q k) :=
  isUnit_qPochhammer_of_forall_isTopologicallyNilpotent fun i _ ↦
    isTopologicallyNilpotent_mul_pow ha hq i

/-- $(q; q)_k$ is a unit for every $k$ whenever $q$ is topologically nilpotent. -/
theorem isUnit_qPochhammer_self {q : R} (hq : IsTopologicallyNilpotent q) (k : ℕ) :
    IsUnit (qPochhammer q q k) := isUnit_qPochhammer_of_isTopologicallyNilpotent hq hq k

end FiniteUnits

section InfiniteUnits

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [StrongNonarchimedeanRing R] [CompleteSpace R]

private lemma hasProd_ringInverse_one_sub_mul_pow [T2Space R] {a q : R}
    (ha : IsTopologicallyNilpotent a) (hq : IsTopologicallyNilpotent q) :
    IsUnit (qPochhammerInf a q) ∧
      HasProd (fun i : ℕ ↦ Ring.inverse (1 - a * q ^ i)) (Ring.inverse (qPochhammerInf a q)) := by
  have haq : Filter.Tendsto (fun i : ℕ ↦ a * q ^ i) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((continuous_const_mul a).tendsto 0).comp hq
  have hnil := isTopologicallyNilpotent_mul_pow ha hq
  have hsub := tendsto_ringInverse_one_sub_sub_one_zero haq (Filter.Eventually.of_forall hnil)
  obtain ⟨y, hy⟩ : Multipliable (fun i : ℕ ↦ Ring.inverse (1 - a * q ^ i)) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_tendsto_zero hsub
  have hprod1 := (hasProd_qPochhammerInf (a := a) hq).mul hy
  have hfun1 : (fun i : ℕ ↦ (1 - a * q ^ i) * Ring.inverse (1 - a * q ^ i)) = fun _ ↦ 1 :=
    funext fun i ↦ Ring.mul_inverse_cancel _ (isUnit_one_sub_of_isTopologicallyNilpotent (hnil i))
  rw [hfun1] at hprod1
  have hxy : qPochhammerInf a q * y = 1 := hprod1.unique hasProd_one
  let u : Rˣ := ⟨qPochhammerInf a q, y, hxy, by rw [mul_comm]; exact hxy⟩
  exact ⟨⟨u, rfl⟩, (Ring.inverse_unit u).symm ▸ hy⟩

/-- $(a; q)_\infty$ is a unit whenever both $a$ and $q$ are topologically nilpotent. -/
theorem isUnit_qPochhammerInf_of_isTopologicallyNilpotent [T2Space R] {a q : R}
    (ha : IsTopologicallyNilpotent a) (hq : IsTopologicallyNilpotent q) :
    IsUnit (qPochhammerInf a q) := (hasProd_ringInverse_one_sub_mul_pow ha hq).1

/-- $(q; q)_\infty$ is a unit whenever $q$ is topologically nilpotent. -/
theorem isUnit_qPochhammerInf_self [T2Space R] {q : R} (hq : IsTopologicallyNilpotent q) :
    IsUnit (qPochhammerInf q q) := isUnit_qPochhammerInf_of_isTopologicallyNilpotent hq hq

/-- $(a; q)_k^{-1} \to (a; q)_\infty^{-1}$ as $k \to \infty$ when $a, q$ are topologically
nilpotent. -/
theorem tendsto_ringInverse_qPochhammer [T2Space R] {a q : R}
    (ha : IsTopologicallyNilpotent a) (hq : IsTopologicallyNilpotent q) :
    Filter.Tendsto (fun k ↦ Ring.inverse (qPochhammer a q k)) Filter.atTop
      (𝓝 (Ring.inverse (qPochhammerInf a q))) := by
  refine (hasProd_ringInverse_one_sub_mul_pow ha hq).2.tendsto_prod_nat.congr fun k ↦ ?_
  have hmul : qPochhammer a q k * ∏ i ∈ range k, Ring.inverse (1 - a * q ^ i) = 1 := by
    rw [QAnalogue.qPochhammer_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      Ring.mul_inverse_cancel _
        (isUnit_one_sub_of_isTopologicallyNilpotent (isTopologicallyNilpotent_mul_pow ha hq i))
  exact (Ring.inverse_unit (⟨qPochhammer a q k, ∏ i ∈ range k, Ring.inverse (1 - a * q ^ i), hmul,
    by rw [mul_comm]; exact hmul⟩ : Rˣ)).symm

/-- $(q; q)_k^{-1} \to (q; q)_\infty^{-1}$ as $k \to \infty$ when $q$ is topologically
nilpotent. -/
theorem tendsto_ringInverse_qPochhammer_self [T2Space R] {q : R}
    (hq : IsTopologicallyNilpotent q) :
    Filter.Tendsto (fun k ↦ Ring.inverse (qPochhammer q q k)) Filter.atTop
      (𝓝 (Ring.inverse (qPochhammerInf q q))) := tendsto_ringInverse_qPochhammer hq hq

/-- $(z q^n; q)_\infty \to 1$ as $n \to \infty$ whenever $q$ is topologically nilpotent. -/
theorem tendsto_qPochhammerInf_shift_one (z : R) {q : R} (hq : IsTopologicallyNilpotent q) :
    Filter.Tendsto (fun n : ℕ ↦ qPochhammerInf (z * q ^ n) q) Filter.atTop (𝓝 1) := by
  rw [Filter.tendsto_def]; intro U hU
  have hU0 : ((1 : R) + ·) ⁻¹' U ∈ 𝓝 (0 : R) :=
    (continuous_const_add (1 : R)).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨W, hWU, hWmul⟩ := exists_openAddSubgroup_mul_subset _ hU0
  have hzq : Filter.Tendsto (fun m : ℕ ↦ z * q ^ m) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((continuous_const_mul z).tendsto 0).comp hq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hzq (W.isOpen.mem_nhds W.zero_mem))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hmemW : qPochhammerInf (z * q ^ n) q - 1 ∈ W := by
    refine W.isClosed.mem_of_tendsto ((tendsto_qPochhammer (a := z * q ^ n) hq).sub_const 1)
      (Filter.Eventually.of_forall fun k ↦ qPochhammer_sub_one_mem_open_subrng W hWmul fun i _ ↦ ?_)
    rw [mul_assoc, ← pow_add]; exact hN (n + i) (Nat.le_trans hn (Nat.le_add_right n i))
  simpa only [Set.mem_preimage, add_sub_cancel] using hWU hmemW

end InfiniteUnits

end UnitsAndConvergence

/-! ### Part B: Shifting and Splitting Lemmas (§3.5) -/

section ShiftingAndSplitting

variable {R : Type*} [CommRing R] [UniformSpace R] [CompleteSpace R]
  [StrongNonarchimedeanRing R] [IsUniformAddGroup R] [T2Space R]

/-- Shifting factorization $(a; q)_\infty = (a; q)_m (a q^m; q)_\infty$. -/
theorem qPochhammerInf_eq_qPochhammer_mul (a : R) {q : R} (hq : IsTopologicallyNilpotent q)
    (m : ℕ) : qPochhammerInf a q = qPochhammer a q m * qPochhammerInf (a * q ^ m) q := by
  have hshift : Filter.Tendsto (fun n : ℕ ↦ m + n) Filter.atTop Filter.atTop := by
    simpa only [add_comm _ m] using Filter.tendsto_add_atTop_nat m
  have h1 : Filter.Tendsto (fun n : ℕ ↦ qPochhammer a q (m + n)) Filter.atTop
      (𝓝 (qPochhammerInf a q)) := (tendsto_qPochhammer hq).comp hshift
  have h2 := (tendsto_qPochhammer (a := a * q ^ m) hq).const_mul (qPochhammer a q m)
  rw [show (fun n : ℕ ↦ qPochhammer a q (m + n)) =
    fun n : ℕ ↦ qPochhammer a q m * qPochhammer (a * q ^ m) q n from
      funext fun n ↦ QAnalogue.qPochhammer_add a q m n] at h1
  exact tendsto_nhds_unique h1 h2

/-- If $(a; q)_\infty$ is a unit, then every finite prefix $(a; q)_m$ is a unit. -/
theorem isUnit_qPochhammer_of_isUnit_qPochhammerInf {a q : R}
    (hq : IsTopologicallyNilpotent q) (ha : IsUnit (qPochhammerInf a q)) (m : ℕ) :
    IsUnit (qPochhammer a q m) :=
  isUnit_of_mul_isUnit_left (qPochhammerInf_eq_qPochhammer_mul a hq m ▸ ha)

/-- If $(a; q)_\infty$ is a unit, then every shifted tail $(a q^m; q)_\infty$ is a unit. -/
theorem isUnit_qPochhammerInf_shift_of_isUnit {a q : R}
    (hq : IsTopologicallyNilpotent q) (ha : IsUnit (qPochhammerInf a q)) (m : ℕ) :
    IsUnit (qPochhammerInf (a * q ^ m) q) :=
  isUnit_of_mul_isUnit_right (qPochhammerInf_eq_qPochhammer_mul a hq m ▸ ha)

/-- Shifting lemma assuming only that $(a; q)_m$ is a unit:
$(a q^m; q)_\infty = (a; q)_m^{-1} (a; q)_\infty$. -/
theorem qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul_of_isUnit {a q : R}
    (hq : IsTopologicallyNilpotent q) {m : ℕ} (hm : IsUnit (qPochhammer a q m)) :
    qPochhammerInf (a * q ^ m) q = Ring.inverse (qPochhammer a q m) * qPochhammerInf a q := by
  rw [qPochhammerInf_eq_qPochhammer_mul a hq m, ← mul_assoc, Ring.inverse_mul_cancel _ hm, one_mul]

/-- Lemma `lem:shift`: when $q$ is topologically nilpotent and $(a; q)_\infty$ is a unit,
$(a q^m; q)_\infty = (a; q)_m^{-1} (a; q)_\infty$ for every $m \in \mathbb{N}$. -/
theorem qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul {a q : R}
    (hq : IsTopologicallyNilpotent q) (ha : IsUnit (qPochhammerInf a q)) (m : ℕ) :
    qPochhammerInf (a * q ^ m) q = Ring.inverse (qPochhammer a q m) * qPochhammerInf a q :=
  qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul_of_isUnit hq
    (isUnit_qPochhammer_of_isUnit_qPochhammerInf hq ha m)

private lemma qPochhammer_mul_eq_prod_range {S : Type*} [CommRing S] (a q : S) (m N : ℕ) :
    qPochhammer a q (m * N) = ∏ j ∈ range m, qPochhammer (a * q ^ j) (q ^ m) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, QAnalogue.qPochhammer_add, ih]
    simp_rw [QAnalogue.qPochhammer_succ_right, Finset.prod_mul_distrib]
    congr 1; rw [QAnalogue.qPochhammer_def]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]; ring

/-- Lemma `lem:split`: for every $m \ne 0$ and topologically nilpotent $q$,
$(a; q)_\infty = \prod_{j = 0}^{m - 1} (a q^j; q^m)_\infty$. -/
theorem qPochhammerInf_eq_prod_range {a q : R} {m : ℕ} (hm : m ≠ 0)
    (hq : IsTopologicallyNilpotent q) :
    qPochhammerInf a q = ∏ j ∈ range m, qPochhammerInf (a * q ^ j) (q ^ m) := by
  have hqm := isTopologicallyNilpotent_pow hq hm
  have hmul : Filter.Tendsto (fun N : ℕ ↦ m * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hm))⟩
  have h1 : Filter.Tendsto (fun N : ℕ ↦ qPochhammer a q (m * N)) Filter.atTop
      (𝓝 (qPochhammerInf a q)) := (tendsto_qPochhammer hq).comp hmul
  have h2 := tendsto_finsetProd (range m) fun j _ ↦ tendsto_qPochhammer (a := a * q ^ j) hqm
  rw [show (fun N : ℕ ↦ qPochhammer a q (m * N)) =
    fun N : ℕ ↦ ∏ j ∈ range m, qPochhammer (a * q ^ j) (q ^ m) N from
      funext fun N ↦ qPochhammer_mul_eq_prod_range a q m N] at h1
  exact tendsto_nhds_unique h1 h2

end ShiftingAndSplitting

/-- Errata counterexample for `lem:split` at $m = 0$ (`arXiv:2607.01544`, `main.tex` L948 vs L960):
over $\mathbb{Z}$ (discrete topology), $0$ is topologically nilpotent, yet
$(1; 0)_\infty = 0 \ne 1 = \prod_{j \in \varnothing} (1 \cdot 0^j; 0^0)_\infty$. -/
theorem qPochhammerInf_split_counterexample_zero :
    qPochhammerInf (1 : ℤ) 0 ≠
      ∏ j ∈ range 0, qPochhammerInf ((1 : ℤ) * 0 ^ j) ((0 : ℤ) ^ 0) := by simp

/-! ### Part C: Infinite $q$-Binomial Theorem, $q$-Binomial Series, and Inverse Expansion -/

section InfiniteQBinomial

private lemma tendsto_sum_mul_qPochhammer_sub_one_zero {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [StrongNonarchimedeanRing R] [CompleteSpace R] {q : R}
    (hq : IsTopologicallyNilpotent q) {u : ℕ → R} (hu : Filter.Tendsto u Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ k ∈ range (n + 1), u k * (qPochhammer (q ^ (n + 1 - k)) q k - 1))
      Filter.atTop (𝓝 0) := by
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨W, hWU, hWmul⟩ := exists_openAddSubgroup_mul_subset U hU
  have hWnhds : (W : Set R) ∈ 𝓝 (0 : R) := W.isOpen.mem_nhds W.zero_mem
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hq hWnhds)
  have hbig : ∀ d ≥ N₁, ∀ k : ℕ, qPochhammer (q ^ d) q k - 1 ∈ W := fun d hd k ↦
    qPochhammer_sub_one_mem_open_subrng W hWmul fun i _ ↦ by
      rw [← pow_add]; exact hN₁ (d + i) (Nat.le_trans hd (Nat.le_add_right d i))
  have hdiff : ∀ d ∈ range N₁,
      ∀ᶠ k in Filter.atTop, qPochhammer (q ^ d) q k - qPochhammerInf (q ^ d) q ∈ W := fun d _ ↦ by
    have hlim : Filter.Tendsto (fun k ↦ qPochhammer (q ^ d) q k - qPochhammerInf (q ^ d) q)
        Filter.atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_qPochhammer (a := q ^ d) hq).sub_const (qPochhammerInf (q ^ d) q)
    exact hlim hWnhds
  have hmulc : ∀ d ∈ range N₁,
      ∀ᶠ k in Filter.atTop, u k * (qPochhammerInf (q ^ d) q - 1) ∈ W := fun d _ ↦ by
    have hlim : Filter.Tendsto (fun k ↦ u k * (qPochhammerInf (q ^ d) q - 1))
        Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using hu.mul_const (qPochhammerInf (q ^ d) q - 1)
    exact hlim hWnhds
  have huW : ∀ᶠ k in Filter.atTop, u k ∈ W := hu hWnhds
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <|
    huW.and (((Filter.eventually_all_finset (range N₁)).mpr hdiff).and
      ((Filter.eventually_all_finset (range N₁)).mpr hmulc))
  have hsmallK : ∀ k ∈ range K,
      ∀ᶠ n in Filter.atTop, u k * (qPochhammer (q ^ (n + 1 - k)) q k - 1) ∈ W := fun k _ ↦ by
    have hqshift : Filter.Tendsto (fun n : ℕ ↦ q ^ (n + 1 - k)) Filter.atTop (𝓝 0) :=
      hq.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun n hn ↦ by omega⟩)
    have hpoch1 : Filter.Tendsto (fun n : ℕ ↦ qPochhammer (q ^ (n + 1 - k)) q k) Filter.atTop
        (𝓝 1) := by
      have hp := tendsto_finsetProd (range k) fun i _ ↦ by
        simpa only [zero_mul, sub_zero] using
          (tendsto_const_nhds (x := (1 : R))).sub (hqshift.mul_const (q ^ i))
      simpa only [QAnalogue.qPochhammer_def, Finset.prod_const_one] using hp
    have hlim : Filter.Tendsto (fun n : ℕ ↦ u k * (qPochhammer (q ^ (n + 1 - k)) q k - 1))
        Filter.atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using (hpoch1.sub_const 1).const_mul (u k)
    exact hlim hWnhds
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp ((Filter.eventually_all_finset (range K)).mpr hsmallK)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hWU <| W.toAddSubgroup.sum_mem fun k _ ↦ ?_⟩
  by_cases hk : k < K
  · exact hN n hn k (Finset.mem_range.mpr hk)
  · have hK' := hK k (Nat.le_of_not_lt hk)
    set d := n + 1 - k
    by_cases hd : d < N₁
    · have hdecomp : u k * (qPochhammer (q ^ d) q k - 1) =
          u k * (qPochhammer (q ^ d) q k - qPochhammerInf (q ^ d) q) +
            u k * (qPochhammerInf (q ^ d) q - 1) := by ring
      rw [hdecomp]
      exact W.add_mem (hWmul (Set.mul_mem_mul hK'.1 (hK'.2.1 d (Finset.mem_range.mpr hd))))
        (hK'.2.2 d (Finset.mem_range.mpr hd))
    · exact hWmul (Set.mul_mem_mul hK'.1 (hbig d (Nat.le_of_not_lt hd) k))

private lemma qBinom_eq_ringInverse_mul_qPochhammer {R : Type*} [CommRing R] {q : R}
    (hpu : ∀ m, IsUnit (qPochhammer q q m)) {n k : ℕ} (hkn : k ≤ n) :
    qBinom q n k = Ring.inverse (qPochhammer q q k) * qPochhammer (q ^ (n + 1 - k)) q k := by
  have hsplit := QAnalogue.qPochhammer_add q q (n - k) k
  rw [Nat.sub_add_cancel hkn, ← pow_succ', show n - k + 1 = n + 1 - k by omega] at hsplit
  apply ((hpu k).mul (hpu (n - k))).mul_right_cancel
  calc
    qBinom q n k * (qPochhammer q q k * qPochhammer q q (n - k))
      = qPochhammer q q n := by rw [← mul_assoc, qBinom_mul_qPochhammer_mul_qPochhammer q hkn]
    _ = qPochhammer q q (n - k) * qPochhammer (q ^ (n + 1 - k)) q k := hsplit
    _ = Ring.inverse (qPochhammer q q k) * qPochhammer (q ^ (n + 1 - k)) q k *
          (qPochhammer q q k * qPochhammer q q (n - k)) := by
      linear_combination -(qPochhammer (q ^ (n + 1 - k)) q k * qPochhammer q q (n - k)) *
        Ring.inverse_mul_cancel (qPochhammer q q k) (hpu k)

/-- General term $(q; q)_k^{-1} a^k q^{\binom{k}{2}}$ of the infinite $q$-binomial series. -/
noncomputable def qPochhammerInfInner {R : Type*} [CommRing R] (a q : R) (k : ℕ) : R :=
  Ring.inverse (qPochhammer q q k) * (a ^ k * q ^ (k.choose 2))

/-- Explicit unfolding of `qPochhammerInfInner`. -/
lemma qPochhammerInfInner_def {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    qPochhammerInfInner a q k =
      Ring.inverse (qPochhammer q q k) * (a ^ k * q ^ (k.choose 2)) := rfl

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [StrongNonarchimedeanRing R] [CompleteSpace R] [T2Space R]

/-- Unconditional summability of `qPochhammerInfInner a q` when $q$ is topologically nilpotent. -/
theorem summable_qPochhammerInfInner (a : R) {q : R} (hq : IsTopologicallyNilpotent q) :
    Summable (qPochhammerInfInner a q) := by
  rw [summable_iff_tendsto_atTop_zero]
  change Filter.Tendsto (fun k ↦ Ring.inverse (qPochhammer q q k) * (a ^ k * q ^ (k.choose 2)))
    Filter.atTop (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_ringInverse_qPochhammer_self hq).mul (tendsto_pow_mul_pow_choose_two_zero a hq)

/-- Lemma `lem:binom-thm-inf` / `lem:poch-inf` (Infinite $q$-binomial theorem):
$(a; q)_\infty = \sum_{k = 0}^\infty (q; q)_k^{-1} (-a)^k q^{\binom{k}{2}}$. -/
theorem qPochhammerInf_eq_tsum {a q : R} (hq : IsTopologicallyNilpotent q) :
    qPochhammerInf a q = ∑' k, qPochhammerInfInner (-a) q k := by
  have hsum := summable_qPochhammerInfInner (-a) hq
  have hdiff_lim := (tendsto_qPochhammer (a := a) hq).sub
    (hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hdiff_eq :
      (fun n : ℕ ↦ qPochhammer a q n - ∑ k ∈ range (n + 1), qPochhammerInfInner (-a) q k) =
        fun n : ℕ ↦ ∑ k ∈ range (n + 1),
          qPochhammerInfInner (-a) q k * (qPochhammer (q ^ (n + 1 - k)) q k - 1) :=
    funext fun n ↦ by
      rw [qPochhammer_eq_sum_qBinom a q n, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [qBinom_eq_ringInverse_mul_qPochhammer (isUnit_qPochhammer_self hq)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), qPochhammerInfInner_def]; ring
  have hdiff_zero : Filter.Tendsto
      (fun n : ℕ ↦ qPochhammer a q n - ∑ k ∈ range (n + 1), qPochhammerInfInner (-a) q k)
      Filter.atTop (𝓝 0) :=
    hdiff_eq ▸ tendsto_sum_mul_qPochhammer_sub_one_zero hq (summable_iff_tendsto_atTop_zero.mp hsum)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)

/-- Unconditional summability of $(q; q)_m^{-1} z^m$ for topologically nilpotent $z, q$. -/
theorem summable_ringInverse_qPochhammer_mul_pow {q z : R}
    (hz : IsTopologicallyNilpotent z) (hq : IsTopologicallyNilpotent q) :
    Summable (fun m : ℕ ↦ Ring.inverse (qPochhammer q q m) * z ^ m) := by
  rw [summable_iff_tendsto_atTop_zero]
  simpa only [mul_zero] using (tendsto_ringInverse_qPochhammer_self hq).mul hz

/-- Unconditional summability of $(a; q)_n (q; q)_n^{-1} z^n$ for topologically nilpotent $z, q$. -/
theorem summable_qBinomialSeries_term (a : R) {q z : R}
    (hz : IsTopologicallyNilpotent z) (hq : IsTopologicallyNilpotent q) :
    Summable (fun n : ℕ ↦ qPochhammer a q n * Ring.inverse (qPochhammer q q n) * z ^ n) := by
  rw [summable_iff_tendsto_atTop_zero]
  simpa only [mul_zero] using
    ((tendsto_qPochhammer hq).mul (tendsto_ringInverse_qPochhammer_self hq)).mul hz

/-- Cauchy-product core of the $q$-binomial series identity:
$(a z; q)_\infty \sum_{m = 0}^\infty (q; q)_m^{-1} z^m
= \sum_{n = 0}^\infty (a; q)_n (q; q)_n^{-1} z^n$. -/
theorem qPochhammerInf_mul_tsum_inv_qPochhammer {a q z : R}
    (hz : IsTopologicallyNilpotent z) (hq : IsTopologicallyNilpotent q) :
    qPochhammerInf (a * z) q * ∑' m, Ring.inverse (qPochhammer q q m) * z ^ m =
      ∑' n, qPochhammer a q n * Ring.inverse (qPochhammer q q n) * z ^ n := by
  rw [qPochhammerInf_eq_tsum (a := a * z) hq]
  have hf := summable_qPochhammerInfInner (-(a * z)) hq
  have hg := summable_ringInverse_qPochhammer_mul_pow hz hq
  rw [hf.tsum_mul_tsum_eq_tsum_sum_range hg (summable_mul_prod_of_summable hf hg)]
  refine tsum_congr fun n ↦ ?_
  have hpu := isUnit_qPochhammer_self hq
  have hinner :
      ∑ k ∈ range (n + 1), qPochhammerInfInner (-(a * z)) q k *
          (Ring.inverse (qPochhammer q q (n - k)) * z ^ (n - k)) =
        (∑ k ∈ range (n + 1), qBinom q n k * (-a) ^ k * q ^ (k.choose 2)) *
          (Ring.inverse (qPochhammer q q n) * z ^ n) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hinv : Ring.inverse (qPochhammer q q k) * Ring.inverse (qPochhammer q q (n - k)) =
        qBinom q n k * Ring.inverse (qPochhammer q q n) := by
      apply (((hpu k).mul (hpu (n - k))).mul (hpu n)).mul_right_cancel
      linear_combination
        qPochhammer q q n * (Ring.inverse (qPochhammer q q (n - k)) * qPochhammer q q (n - k)) *
          Ring.inverse_mul_cancel (qPochhammer q q k) (hpu k) +
        qPochhammer q q n * Ring.inverse_mul_cancel (qPochhammer q q (n - k)) (hpu (n - k)) -
        qBinom q n k * qPochhammer q q k * qPochhammer q q (n - k) *
          Ring.inverse_mul_cancel (qPochhammer q q n) (hpu n) -
        qBinom_mul_qPochhammer_mul_qPochhammer q hkn
    have hpow : (-(a * z)) ^ k * z ^ (n - k) = (-a) ^ k * z ^ n := by
      rw [← neg_mul, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
    rw [qPochhammerInfInner_def]
    calc
      Ring.inverse (qPochhammer q q k) * ((-(a * z)) ^ k * q ^ (k.choose 2)) *
          (Ring.inverse (qPochhammer q q (n - k)) * z ^ (n - k))
        = (Ring.inverse (qPochhammer q q k) * Ring.inverse (qPochhammer q q (n - k))) *
            ((-(a * z)) ^ k * z ^ (n - k)) * q ^ (k.choose 2) := by ring
      _ = qBinom q n k * (-a) ^ k * q ^ (k.choose 2) *
            (Ring.inverse (qPochhammer q q n) * z ^ n) := by rw [hinv, hpow]; ring
  rw [hinner, ← qPochhammer_eq_sum_qBinom a q n, mul_assoc]

/-- Lemma `lem:poch-inf-inv`: if $a$ and $q$ are topologically nilpotent, then
$(a; q)_\infty^{-1} = \sum_{n = 0}^\infty (q; q)_n^{-1} a^n$. -/
theorem ringInverse_qPochhammerInf_eq_tsum {a q : R}
    (ha : IsTopologicallyNilpotent a) (hq : IsTopologicallyNilpotent q) :
    Ring.inverse (qPochhammerInf a q) = ∑' n, Ring.inverse (qPochhammer q q n) * a ^ n := by
  have hmul := qPochhammerInf_mul_tsum_inv_qPochhammer (a := (1 : R)) ha hq
  rw [one_mul] at hmul
  have hrhs : ∑' n : ℕ, qPochhammer (1 : R) q n * Ring.inverse (qPochhammer q q n) * a ^ n = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [QAnalogue.qPochhammer_succ_left, sub_self, zero_mul, zero_mul, zero_mul]
  rw [hrhs] at hmul
  exact Ring.inverse_unit (⟨qPochhammerInf a q, ∑' n, Ring.inverse (qPochhammer q q n) * a ^ n,
    hmul, by rw [mul_comm]; exact hmul⟩ : Rˣ)

/-- Theorem `thm:q-binomial-series` ($q$-Binomial Series Identity): if $z$ and $q$ are
topologically nilpotent, then
$(a z; q)_\infty (z; q)_\infty^{-1} = \sum_{n = 0}^\infty (a; q)_n (q; q)_n^{-1} z^n$. -/
theorem qPochhammerInf_div_qPochhammerInf_eq_tsum {a q z : R}
    (hz : IsTopologicallyNilpotent z) (hq : IsTopologicallyNilpotent q) :
    qPochhammerInf (a * z) q * Ring.inverse (qPochhammerInf z q) =
      ∑' n, qPochhammer a q n * Ring.inverse (qPochhammer q q n) * z ^ n := by
  rw [ringInverse_qPochhammerInf_eq_tsum hz hq, qPochhammerInf_mul_tsum_inv_qPochhammer hz hq]

end InfiniteQBinomial

/-! ### Part D: Infinite Bailey Machinery (§3.6) -/

section InfiniteBailey

/-- Lemma `lem:bailey-basic`: abstract double-sum exchange identity underlying Bailey's lemma in
any $T_3$ topological commutative semiring. -/
theorem bailey_lemma_basic {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [T3Space R] (u v α β γ δ : ℕ → R)
    (hγ : ∀ n, Summable fun r ↦ if n ≤ r then δ r * u (r - n) * v (r + n) else 0)
    (hswap : Summable (Function.uncurry fun n r : ℕ ↦
      if n ≤ r then α n * δ r * u (r - n) * v (r + n) else 0))
    (hαβ : ∀ n, β n = ∑ r ∈ range (n + 1), α r * u (n - r) * v (n + r))
    (hγδ : ∀ n, γ n = ∑' r, if n ≤ r then δ r * u (r - n) * v (r + n) else 0) :
    (∑' n, α n * γ n) = ∑' n, β n * δ n := by
  let F : ℕ → ℕ → R := fun n r ↦ if n ≤ r then α n * δ r * u (r - n) * v (r + n) else 0
  have h1 : ∀ n, Summable (F n) := fun n ↦
    ((hγ n).mul_left (α n)).congr fun r ↦ by dsimp only [F]; split_ifs <;> ring
  have h2 : ∀ r, Summable fun n ↦ F n r := fun r ↦
    summable_of_ne_finset_zero (s := range (r + 1)) fun n hn ↦ by
      simp only [F, Finset.mem_range, Nat.lt_succ_iff] at hn ⊢; exact ite_eq_right hn
  calc
    ∑' n, α n * γ n = ∑' n, ∑' r, F n r := by
      refine tsum_congr fun n ↦ ?_
      rw [hγδ n, ← (hγ n).tsum_mul_left (α n)]
      exact tsum_congr fun r ↦ by dsimp only [F]; split_ifs <;> ring
    _ = ∑' r, ∑' n, F n r := (hswap.tsum_comm' h1 h2).symm
    _ = ∑' r, β r * δ r := by
      refine tsum_congr fun r ↦ ?_
      rw [tsum_eq_sum (s := range (r + 1)) fun n hn ↦ by
        simp only [F, Finset.mem_range, Nat.lt_succ_iff] at hn ⊢; exact ite_eq_right hn]
      rw [hαβ r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [F, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]; ring

private lemma mul_sub_one_eq_two_mul_choose_two (k : ℕ) : k * (k - 1) = 2 * k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
    cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel] at ih; linarith

private lemma tendsto_mul_comp_zero_of_tendsto {ι R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] {l : Filter ι} {f : ι → R} {c : ℕ → R} {L : R}
    (hf : Filter.Tendsto f l (𝓝 0)) (hc : Filter.Tendsto c Filter.atTop (𝓝 L)) (g : ι → ℕ) :
    Filter.Tendsto (fun i ↦ f i * c (g i)) l (𝓝 0) := by
  rw [Filter.tendsto_def]
  intro U hU
  have hmul : Filter.Tendsto (fun p : R × R ↦ p.1 * p.2) (𝓝 0 ×ˢ 𝓝 L) (𝓝 0) := by
    simpa only [nhds_prod_eq, zero_mul] using continuous_mul.tendsto ((0 : R), L)
  obtain ⟨V₁, hV₁, V₂, hV₂, hV12⟩ := Filter.mem_prod_iff.mp (hmul hU)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hc hV₂)
  have hfin : (⋂ m ∈ range M, (fun x : R ↦ x * c m) ⁻¹' U) ∈ 𝓝 (0 : R) :=
    (Filter.biInter_finset_mem (range M)).mpr fun m _ ↦
      (continuous_mul_const (c m)).continuousAt.preimage_mem_nhds
        (by simpa only [zero_mul] using hU)
  refine Filter.mem_of_superset (hf (Filter.inter_mem hV₁ hfin)) fun i hi ↦ ?_
  by_cases hg : g i < M
  · exact Set.mem_iInter₂.mp hi.2 (g i) (Finset.mem_range.mpr hg)
  · exact hV12 (Set.mk_mem_prod hi.1 (hM (g i) (Nat.le_of_not_lt hg)))

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [CompleteSpace R] [T2Space R] [StrongNonarchimedeanRing R]

/-- Unconditional summability of the summands in `qBinom_qPochhammer_tsum`. -/
theorem summable_qBinom_qPochhammer_term {q z : R} (hq : IsTopologicallyNilpotent q) :
    Summable (fun k : ℕ ↦
      z ^ k * q ^ (k * (k - 1)) * Ring.inverse (qPochhammer q q k) *
        qPochhammerInf (z * q ^ k) q) := by
  rw [summable_iff_tendsto_atTop_zero]
  have hpow : Filter.Tendsto (fun k : ℕ ↦ z ^ k * q ^ (k * (k - 1))) Filter.atTop (𝓝 0) := by
    have hq2 := isTopologicallyNilpotent_pow hq two_ne_zero
    refine (tendsto_pow_mul_pow_choose_two_zero z hq2).congr fun k ↦ ?_
    rw [← pow_mul, mul_sub_one_eq_two_mul_choose_two]
  simpa only [zero_mul, mul_one] using
    (hpow.mul (tendsto_ringInverse_qPochhammer_self hq)).mul (tendsto_qPochhammerInf_shift_one z hq)

/-- Lemma `lem:binomial-aux-2`: for every $z$ and topologically nilpotent $q$,
$\sum_{k = 0}^\infty z^k q^{k(k - 1)} (q; q)_k^{-1} (z q^k; q)_\infty = 1$. -/
theorem qBinom_qPochhammer_tsum {q z : R} (hq : IsTopologicallyNilpotent q) :
    (∑' k, z ^ k * q ^ (k * (k - 1)) * Ring.inverse (qPochhammer q q k) *
      qPochhammerInf (z * q ^ k) q) = 1 := by
  let l : ℕ → R := fun k ↦
    z ^ k * q ^ (k * (k - 1)) * Ring.inverse (qPochhammer q q k) * qPochhammerInf (z * q ^ k) q
  have hsum : Summable l := summable_qBinom_qPochhammer_term hq
  have hfinite : ∀ n : ℕ,
      ∑ k ∈ range (n + 1), l k * qPochhammer (q ^ (n + 1 - k)) q k =
        qPochhammerInf (z * q ^ n) q := fun n ↦ by
    have hterm :
        ∑ k ∈ range (n + 1), l k * qPochhammer (q ^ (n + 1 - k)) q k =
          (∑ k ∈ range (n + 1),
            z ^ k * q ^ (k * (k - 1)) * qBinom q n k * qPochhammer (z * q ^ k) q (n - k)) *
            qPochhammerInf (z * q ^ n) q := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hshift : qPochhammerInf (z * q ^ k) q =
          qPochhammer (z * q ^ k) q (n - k) * qPochhammerInf (z * q ^ n) q := by
        simpa only [mul_assoc, ← pow_add, Nat.add_sub_of_le hkn] using
          qPochhammerInf_eq_qPochhammer_mul (z * q ^ k) hq (n - k)
      dsimp only [l]
      rw [qBinom_eq_ringInverse_mul_qPochhammer (isUnit_qPochhammer_self hq) hkn, hshift]; ring
    rw [hterm, qBinom_qPochhammer_sum n z, one_mul]
  have hdiff_lim := (tendsto_qPochhammerInf_shift_one z hq).sub
    (hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hdiff_zero : Filter.Tendsto
      (fun n : ℕ ↦ qPochhammerInf (z * q ^ n) q - ∑ k ∈ range (n + 1), l k)
      Filter.atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ qPochhammerInf (z * q ^ n) q - ∑ k ∈ range (n + 1), l k) =
        fun n : ℕ ↦ ∑ k ∈ range (n + 1), l k * (qPochhammer (q ^ (n + 1 - k)) q k - 1) :=
      funext fun n ↦ by
        rw [← hfinite n, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    exact tendsto_sum_mul_qPochhammer_sub_one_zero hq (summable_iff_tendsto_atTop_zero.mp hsum)
  exact (sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)).symm

private lemma summable_bailey_limit_uncurry (a q : R) (α : ℕ → R)
    (hq : IsTopologicallyNilpotent q) (haq : IsTopologicallyNilpotent (a * q))
    (hα : Filter.Tendsto (fun r ↦ a ^ r * q ^ (r ^ 2) * α r) Filter.atTop (𝓝 0)) :
    Summable (Function.uncurry fun n r : ℕ ↦
      if n ≤ r then α n * (a ^ r * q ^ (r ^ 2)) * Ring.inverse (qPochhammer q q (r - n)) *
        Ring.inverse (qPochhammer (a * q) q (r + n)) else 0) := by
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.1 + p.2)
  have hφ : Function.Injective φ := fun _ _ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h1 (by omega)
  have hout : ∀ p : ℕ × ℕ, p ∉ Set.range φ →
      (Function.uncurry (fun n r : ℕ ↦
        if n ≤ r then α n * (a ^ r * q ^ (r ^ 2)) * Ring.inverse (qPochhammer q q (r - n)) *
          Ring.inverse (qPochhammer (a * q) q (r + n)) else 0)) p = 0 := fun p hp ↦
    ite_eq_right fun hle ↦ hp ⟨(p.1, p.2 - p.1), Prod.ext rfl (Nat.add_sub_of_le hle)⟩
  rw [← hφ.summable_iff hout, summable_iff_tendsto_cofinite_zero]
  have hA : Filter.Tendsto (fun n : ℕ ↦ a ^ n * q ^ (n ^ 2) * α n) Filter.cofinite (𝓝 0) :=
    Nat.cofinite_eq_atTop.symm ▸ hα
  have hB : Filter.Tendsto (fun k : ℕ ↦ (a * q) ^ k * Ring.inverse (qPochhammer q q k))
      Filter.cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa only [zero_mul] using haq.mul (tendsto_ringInverse_qPochhammer_self hq)
  have hstep := tendsto_mul_comp_zero_of_tendsto
    (tendsto_mul_comp_zero_of_tendsto (tendsto_mul_cofinite_zero hA hB) hq
      fun p : ℕ × ℕ ↦ 2 * p.1 * p.2 + p.2 * (p.2 - 1))
    (tendsto_ringInverse_qPochhammer haq hq) (fun p : ℕ × ℕ ↦ p.1 + p.2 + p.1)
  refine hstep.congr fun ⟨n, k⟩ ↦ ?_
  simp only [Function.comp_def, Function.uncurry_def, φ, ite_eq_left (Nat.le_add_right n k),
    Nat.add_sub_cancel_left]
  have hexp : (n + k) ^ 2 = n ^ 2 + k + (2 * n * k + k * (k - 1)) := by
    cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel]; ring
  rw [pow_add, mul_pow, hexp, pow_add, pow_add]; ring

private lemma hasSum_bailey_limit_gamma (a q : R) (hq : IsTopologicallyNilpotent q)
    (haq : IsTopologicallyNilpotent (a * q)) (n : ℕ) :
    HasSum
      (fun r : ℕ ↦ if n ≤ r then (a ^ r * q ^ (r ^ 2)) * Ring.inverse (qPochhammer q q (r - n)) *
        Ring.inverse (qPochhammer (a * q) q (r + n)) else 0)
      (Ring.inverse (qPochhammerInf (a * q) q) * (a ^ n * q ^ (n ^ 2))) := by
  have hout : ∀ r : ℕ, r ∉ Set.range (n + ·) →
      (if n ≤ r then (a ^ r * q ^ (r ^ 2)) * Ring.inverse (qPochhammer q q (r - n)) *
        Ring.inverse (qPochhammer (a * q) q (r + n)) else 0) = 0 := fun r hr ↦
    ite_eq_right fun hle ↦ hr ⟨r - n, Nat.add_sub_of_le hle⟩
  rw [← (add_right_injective n).hasSum_iff hout]
  set z : R := a * q ^ (2 * n + 1)
  have haux : HasSum (fun k : ℕ ↦ z ^ k * q ^ (k * (k - 1)) * Ring.inverse (qPochhammer q q k) *
      qPochhammerInf (z * q ^ k) q) 1 := by
    rw [← qBinom_qPochhammer_tsum (z := z) hq]
    exact (summable_qBinom_qPochhammer_term (z := z) hq).hasSum
  have hscaled := haux.mul_left (Ring.inverse (qPochhammerInf (a * q) q) * (a ^ n * q ^ (n ^ 2)))
  rw [mul_one] at hscaled
  refine hscaled.congr_fun fun k ↦ ?_
  simp only [Function.comp_def, ite_eq_left (Nat.le_add_right n k), Nat.add_sub_cancel_left]
  have hshift : Ring.inverse (qPochhammer (a * q) q (n + k + n)) =
      Ring.inverse (qPochhammerInf (a * q) q) * qPochhammerInf (z * q ^ k) q := by
    have hfac := qPochhammerInf_eq_qPochhammer_mul (a * q) hq (n + k + n)
    have harg : a * q * q ^ (n + k + n) = z * q ^ k := by
      dsimp only [z]; rw [mul_assoc a q, mul_assoc a, ← pow_succ', ← pow_add]; congr 2; omega
    rw [harg] at hfac
    have hu1 := isUnit_qPochhammerInf_of_isTopologicallyNilpotent haq hq
    have hu2 := isUnit_qPochhammer_of_isTopologicallyNilpotent haq hq (n + k + n)
    apply (hu1.mul hu2).mul_right_cancel
    linear_combination
      qPochhammerInf (a * q) q * Ring.inverse_mul_cancel (qPochhammer (a * q) q (n + k + n)) hu2 -
      qPochhammerInf (z * q ^ k) q * qPochhammer (a * q) q (n + k + n) *
        Ring.inverse_mul_cancel (qPochhammerInf (a * q) q) hu1 + hfac
  have hexp : (n + k) ^ 2 = n ^ 2 + (2 * n + 1) * k + k * (k - 1) := by
    cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel]; ring
  rw [hshift, pow_add, hexp, pow_add, pow_add]; dsimp only [z]; rw [mul_pow, ← pow_mul]; ring

/-- Summability of $\sum_{j = 0}^\infty a^j q^{j^2} \beta_j$ in `qBaileyLemma_limit'`. -/
theorem summable_bailey_limit_lhs (a q : R) (α β : ℕ → R)
    (h : IsBaileyPair a q α β) (hq : IsTopologicallyNilpotent q)
    (haq : IsTopologicallyNilpotent (a * q))
    (hα : Filter.Tendsto (fun r ↦ a ^ r * q ^ (r ^ 2) * α r) Filter.atTop (𝓝 0)) :
    Summable (fun j ↦ a ^ j * q ^ (j ^ 2) * β j) := by
  have hswap := (summable_bailey_limit_uncurry a q α hq haq hα).prod_symm
  refine (hswap.hasSum.prod_fiberwise fun j ↦ ?_).summable
  let f : ℕ → R := fun r ↦ if r ≤ j then α r * (a ^ j * q ^ (j ^ 2)) *
    Ring.inverse (qPochhammer q q (j - r)) * Ring.inverse (qPochhammer (a * q) q (j + r)) else 0
  have h0 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := range (j + 1)) (f := f) fun r hr ↦ ite_eq_right (by simpa [Nat.lt_succ_iff] using hr)
  have hsum_eq : ∑ r ∈ range (j + 1), f r = a ^ j * q ^ (j ^ 2) * β j := by
    rw [h j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [f, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]; ring
  rw [hsum_eq] at h0
  simpa only [f, Function.uncurry_def, Prod.swap_prod_mk] using h0

/-- Lemma `lem:bailey-limit-2`: limiting Bailey's lemma ($\rho_1, \rho_2 \to \infty$,
$n \to \infty$):
$\sum_{j = 0}^\infty a^j q^{j^2} \beta_j = (a q; q)_\infty^{-1} \sum_{r = 0}^\infty a^r q^{r^2}
\alpha_r$. -/
theorem qBaileyLemma_limit' (a q : R) (α β : ℕ → R) (h : IsBaileyPair a q α β)
    (hq : IsTopologicallyNilpotent q) (haq : IsTopologicallyNilpotent (a * q))
    (hα : Filter.Tendsto (fun r ↦ a ^ r * q ^ (r ^ 2) * α r) Filter.atTop (𝓝 0)) :
    (∑' j, a ^ j * q ^ (j ^ 2) * β j) =
      Ring.inverse (qPochhammerInf (a * q) q) * ∑' r, a ^ r * q ^ (r ^ 2) * α r := by
  let u : ℕ → R := fun k ↦ Ring.inverse (qPochhammer q q k)
  let v : ℕ → R := fun k ↦ Ring.inverse (qPochhammer (a * q) q k)
  let γ : ℕ → R := fun n ↦ Ring.inverse (qPochhammerInf (a * q) q) * (a ^ n * q ^ (n ^ 2))
  let δ : ℕ → R := fun n ↦ a ^ n * q ^ (n ^ 2)
  have hbasic := bailey_lemma_basic u v α β γ δ
    (fun n ↦ (hasSum_bailey_limit_gamma a q hq haq n).summable)
    (summable_bailey_limit_uncurry a q α hq haq hα) h
    (fun n ↦ (hasSum_bailey_limit_gamma a q hq haq n).tsum_eq.symm)
  calc
    ∑' j, a ^ j * q ^ (j ^ 2) * β j = ∑' j, β j * δ j := tsum_congr fun j ↦ mul_comm _ _
    _ = ∑' r, α r * γ r := hbasic.symm
    _ = ∑' r, Ring.inverse (qPochhammerInf (a * q) q) * (a ^ r * q ^ (r ^ 2) * α r) :=
      tsum_congr fun r ↦ by dsimp only [γ]; ring
    _ = Ring.inverse (qPochhammerInf (a * q) q) * ∑' r, a ^ r * q ^ (r ^ 2) * α r :=
      (summable_iff_tendsto_atTop_zero.mpr hα).tsum_mul_left _

/-- `HasSum` formulation of `qBaileyLemma_limit'` (`lem:bailey-limit-2`). -/
theorem hasSum_bailey_limit (a q : R) (α β : ℕ → R) (h : IsBaileyPair a q α β)
    (hq : IsTopologicallyNilpotent q) (haq : IsTopologicallyNilpotent (a * q))
    (hα : Filter.Tendsto (fun r ↦ a ^ r * q ^ (r ^ 2) * α r) Filter.atTop (𝓝 0)) :
    HasSum (fun j ↦ a ^ j * q ^ (j ^ 2) * β j)
      (Ring.inverse (qPochhammerInf (a * q) q) * ∑' r, a ^ r * q ^ (r ^ 2) * α r) :=
  qBaileyLemma_limit' a q α β h hq haq hα ▸ (summable_bailey_limit_lhs a q α β h hq haq hα).hasSum

end InfiniteBailey

end Papers.arxiv_2607_01544
