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
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2607_01544.FiniteQIdentities
public import Papers.arxiv_2607_01544.InfiniteQPochhammer
public import Papers.arxiv_2607_01544.StrongNonarchimedean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $q$-Hypergeometric Series, Heine's Transformation, $q$-Gauss, and $q$-Pfaff--Saalschütz

Formalization of the basic $q$-hypergeometric series ${}_r\phi_s$ and its core transformation and
summation identities over complete strongly non-archimedean commutative rings (together with a
purely algebraic unit-based form of the terminating $q$-Pfaff--Saalschütz identity over arbitrary
topological commutative rings).

## Main declarations

- `qHypergeometricInner`, `qHypergeometricInner_def`, `qHypergeometricInner_zero`,
  `qHypergeometric`, `qHypergeometric_def`: basic $q$-hypergeometric series ${}_r\phi_s$.
- `qHypergeometricInner_one_zero`, `qHypergeometricInner_two_one`,
  `qHypergeometricInner_three_two`, `qHypergeometric_one_zero_eq_tsum`,
  `qHypergeometric_two_one_eq_tsum`, `qHypergeometric_three_two_eq_tsum`: explicit term and series
  evaluations for ${}_1\phi_0$, ${}_2\phi_1$, and ${}_3\phi_2$.
- `qHypergeometric_one_zero`: the $q$-binomial series identity for ${}_1\phi_0$.
- `tendsto_ringInverse_qPochhammer_of_isUnit`, `summable_qHypergeometric_two_one`,
  `qHypergeometric_Heine_double_tsum`, `qHypergeometric_Heine_symm`,
  `qHypergeometric_Heine'`, `qHypergeometric_Heine`: Heine's transformation for ${}_2\phi_1$.
- `qHypergeometric_Gauss'`, `qHypergeometric_Gauss`: the $q$-Gauss summation identity.
- `qPochhammer_ringInverse_pow_eq_zero_of_lt`, `qPochhammer_ringInverse_pow_eq`,
  `qHypergeometric_PfaffSaalschutz_of_isUnit`, `qHypergeometric_PfaffSaalschutz`:
  terminating $q$-Pfaff--Saalschütz summation for ${}_3\phi_2$.

## Source correspondence

- `main.tex` (`arXiv:2607.01544`):
  - §3.5 (L966–986): `qHypergeometricInner`, `qHypergeometric`.
  - `thm:q-binomial-series` (L1017–1023): `qHypergeometric_one_zero`.
  - `thm:heine` (L1088–1140): `qHypergeometric_Heine_double_tsum`, `qHypergeometric_Heine_symm`,
    `qHypergeometric_Heine'`, `qHypergeometric_Heine`.
  - `eqn:gauss'` / `eqn:gauss` (L1143–1195): `qHypergeometric_Gauss'`, `qHypergeometric_Gauss`.
  - `thm:qPS-original` (L1198–1217): `qHypergeometric_PfaffSaalschutz_of_isUnit`,
    `qHypergeometric_PfaffSaalschutz`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01544

open Filter Topology
open Finset (range)
open QAnalogue (qPochhammer)

/-! ### Part A: $q$-Hypergeometric Series Definition and Basic Evaluations (§3.5) -/

section QHypergeometricDef

/-- General $n$-th summand of the $q$-hypergeometric series ${}_r\phi_s$ with quadratic-factor
exponent `e` (taken to be $s + 1 - r$ in `qHypergeometric`). -/
noncomputable def qHypergeometricInner {R : Type*} [CommRing R] (q : R) {r s : ℕ}
    (a : Fin r → R) (b : Fin s → R) (t : R) (e n : ℕ) : R :=
  (∏ i, qPochhammer (a i) q n) * Ring.inverse (qPochhammer q q n) *
    (∏ j, Ring.inverse (qPochhammer (b j) q n)) *
    ((-1) ^ n * q ^ (n.choose 2)) ^ e * t ^ n

/-- Explicit unfolding of `qHypergeometricInner`. -/
lemma qHypergeometricInner_def {R : Type*} [CommRing R] (q : R) {r s : ℕ}
    (a : Fin r → R) (b : Fin s → R) (t : R) (e n : ℕ) :
    qHypergeometricInner q a b t e n =
      (∏ i, qPochhammer (a i) q n) * Ring.inverse (qPochhammer q q n) *
        (∏ j, Ring.inverse (qPochhammer (b j) q n)) *
        ((-1) ^ n * q ^ (n.choose 2)) ^ e * t ^ n := rfl

/-- The $n = 0$ summand of any $q$-hypergeometric series equals $1$. -/
@[simp] lemma qHypergeometricInner_zero {R : Type*} [CommRing R] (q : R) {r s : ℕ}
    (a : Fin r → R) (b : Fin s → R) (t : R) (e : ℕ) :
    qHypergeometricInner q a b t e 0 = 1 := by
  simp [qHypergeometricInner_def]

/-- The basic $q$-hypergeometric series
${}_r\phi_s(a_0, \dots, a_{r - 1}; b_0, \dots, b_{s - 1}; q, t)$. -/
noncomputable def qHypergeometric {R : Type*} [CommRing R] [TopologicalSpace R]
    (q : R) {r s : ℕ} (a : Fin r → R) (b : Fin s → R) (t : R) : R :=
  ∑' n : ℕ, qHypergeometricInner q a b t (s + 1 - r) n

/-- Explicit unfolding of `qHypergeometric` as an infinite sum of `qHypergeometricInner`. -/
lemma qHypergeometric_def {R : Type*} [CommRing R] [TopologicalSpace R]
    (q : R) {r s : ℕ} (a : Fin r → R) (b : Fin s → R) (t : R) :
    qHypergeometric q a b t = ∑' n : ℕ, qHypergeometricInner q a b t (s + 1 - r) n := rfl

/-- Explicit $n$-th summand of ${}_1\phi_0(a; -; q, t)$. -/
lemma qHypergeometricInner_one_zero {R : Type*} [CommRing R] (q a t : R) (n : ℕ) :
    qHypergeometricInner q ![a] ![] t 0 n =
      qPochhammer a q n * Ring.inverse (qPochhammer q q n) * t ^ n := by
  simp [qHypergeometricInner_def]

/-- Explicit $n$-th summand of ${}_2\phi_1(a, b; c; q, t)$. -/
lemma qHypergeometricInner_two_one {R : Type*} [CommRing R] (q a b c t : R) (n : ℕ) :
    qHypergeometricInner q ![a, b] ![c] t 0 n =
      qPochhammer a q n * qPochhammer b q n * Ring.inverse (qPochhammer q q n) *
        Ring.inverse (qPochhammer c q n) * t ^ n := by
  simp [qHypergeometricInner_def, Fin.prod_univ_two]

/-- Explicit $n$-th summand of ${}_3\phi_2(a, b, c; d, f; q, t)$. -/
lemma qHypergeometricInner_three_two {R : Type*} [CommRing R] (q a b c d f t : R) (n : ℕ) :
    qHypergeometricInner q ![a, b, c] ![d, f] t 0 n =
      qPochhammer a q n * qPochhammer b q n * qPochhammer c q n *
        Ring.inverse (qPochhammer q q n) * Ring.inverse (qPochhammer d q n) *
        Ring.inverse (qPochhammer f q n) * t ^ n := by
  simp [qHypergeometricInner_def, Fin.prod_univ_three, Fin.prod_univ_two]
  ring

/-- Series expansion of ${}_1\phi_0(a; -; q, t)$. -/
theorem qHypergeometric_one_zero_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    (q a t : R) :
    qHypergeometric q ![a] ![] t =
      ∑' n : ℕ, qPochhammer a q n * Ring.inverse (qPochhammer q q n) * t ^ n := by
  rw [qHypergeometric_def]
  exact tsum_congr fun n ↦ qHypergeometricInner_one_zero q a t n

/-- Series expansion of ${}_2\phi_1(a, b; c; q, t)$. -/
theorem qHypergeometric_two_one_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    (q a b c t : R) :
    qHypergeometric q ![a, b] ![c] t =
      ∑' n : ℕ, qPochhammer a q n * qPochhammer b q n * Ring.inverse (qPochhammer q q n) *
        Ring.inverse (qPochhammer c q n) * t ^ n := by
  rw [qHypergeometric_def]
  exact tsum_congr fun n ↦ qHypergeometricInner_two_one q a b c t n

/-- Series expansion of ${}_3\phi_2(a, b, c; d, f; q, t)$. -/
theorem qHypergeometric_three_two_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    (q a b c d f t : R) :
    qHypergeometric q ![a, b, c] ![d, f] t =
      ∑' n : ℕ, qPochhammer a q n * qPochhammer b q n * qPochhammer c q n *
        Ring.inverse (qPochhammer q q n) * Ring.inverse (qPochhammer d q n) *
        Ring.inverse (qPochhammer f q n) * t ^ n := by
  rw [qHypergeometric_def]
  exact tsum_congr fun n ↦ qHypergeometricInner_three_two q a b c d f t n

/-- Theorem `thm:q-binomial-series` ($q$-Binomial Series Identity):
${}_1\phi_0(a; -; q, t) = (a t; q)_\infty (t; q)_\infty^{-1}$ whenever $t$ and $q$ are
topologically nilpotent. -/
theorem qHypergeometric_one_zero {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [StrongNonarchimedeanRing R] [CompleteSpace R] [T2Space R] {a q t : R}
    (ht : IsTopologicallyNilpotent t) (hq : IsTopologicallyNilpotent q) :
    qHypergeometric q ![a] ![] t =
      qPochhammerInf (a * t) q * Ring.inverse (qPochhammerInf t q) := by
  rw [qHypergeometric_one_zero_eq_tsum, qPochhammerInf_div_qPochhammerInf_eq_tsum ht hq]

end QHypergeometricDef

/-! ### Part B: Heine's Transformation (`thm:heine`, §3.5) -/

section HeineAndGauss

private lemma isTopologicallyNilpotent_mul_pow' {R : Type*} [CommMonoidWithZero R]
    [TopologicalSpace R] [ContinuousMul R] {a q : R} (ha : IsTopologicallyNilpotent a)
    (hq : IsTopologicallyNilpotent q) (n : ℕ) : IsTopologicallyNilpotent (a * q ^ n) := by
  cases n with
  | zero => simpa using ha
  | succ n =>
    exact isTopologicallyNilpotent_mul_of_commute ha
      (isTopologicallyNilpotent_pow hq (Nat.succ_ne_zero n)) (Commute.all _ _)

private lemma tendsto_mul_comp_zero {ι R : Type*} [Ring R] [TopologicalSpace R]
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
  [CompleteSpace R] [StrongNonarchimedeanRing R] [T2Space R]

/-- If $q$ is topologically nilpotent and $(a; q)_\infty$ is a unit, then
$(a; q)_n^{-1} \to (a; q)_\infty^{-1}$ as $n \to \infty$. -/
theorem tendsto_ringInverse_qPochhammer_of_isUnit {a q : R} (hq : IsTopologicallyNilpotent q)
    (ha : IsUnit (qPochhammerInf a q)) :
    Filter.Tendsto (fun n : ℕ ↦ Ring.inverse (qPochhammer a q n)) Filter.atTop
      (𝓝 (Ring.inverse (qPochhammerInf a q))) := by
  have heq : (fun n : ℕ ↦ Ring.inverse (qPochhammer a q n)) =
      fun n : ℕ ↦ Ring.inverse (qPochhammerInf a q) * qPochhammerInf (a * q ^ n) q :=
    funext fun n ↦ by
      rw [qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul hq ha n]
      linear_combination
        -(Ring.inverse (qPochhammer a q n) * Ring.inverse_mul_cancel (qPochhammerInf a q) ha)
  rw [heq]
  simpa only [mul_one] using
    (tendsto_qPochhammerInf_shift_one a hq).const_mul (Ring.inverse (qPochhammerInf a q))

/-- Unconditional summability of the ${}_2\phi_1(x, y; z; q, t)$ summand whenever $q, t$ are
topologically nilpotent and $(z; q)_\infty$ is a unit. -/
theorem summable_qHypergeometric_two_one {x y z q t : R} (hq : IsTopologicallyNilpotent q)
    (ht : IsTopologicallyNilpotent t) (hz : IsUnit (qPochhammerInf z q)) :
    Summable (fun n : ℕ ↦ qPochhammer x q n * qPochhammer y q n *
      Ring.inverse (qPochhammer q q n) * Ring.inverse (qPochhammer z q n) * t ^ n) := by
  rw [summable_iff_tendsto_atTop_zero]
  simpa only [mul_zero] using
    ((((tendsto_qPochhammer (a := x) hq).mul (tendsto_qPochhammer (a := y) hq)).mul
      (tendsto_ringInverse_qPochhammer_self hq)).mul
      (tendsto_ringInverse_qPochhammer_of_isUnit hq hz)).mul ht

private lemma summable_heine_prod {x a q t y : R} (hq : IsTopologicallyNilpotent q)
    (ht : IsTopologicallyNilpotent t) (hy : IsTopologicallyNilpotent y) :
    Summable (fun p : ℕ × ℕ ↦ qPochhammer x q p.1 * qPochhammer a q p.2 *
      Ring.inverse (qPochhammer q q p.1) * Ring.inverse (qPochhammer q q p.2) *
      t ^ p.1 * y ^ p.2 * q ^ (p.1 * p.2)) := by
  rw [summable_iff_tendsto_cofinite_zero]
  have hf : Filter.Tendsto
      (fun n : ℕ ↦ qPochhammer x q n * Ring.inverse (qPochhammer q q n) * t ^ n)
      Filter.cofinite (𝓝 0) :=
    Nat.cofinite_eq_atTop.symm ▸
      summable_iff_tendsto_atTop_zero.mp (summable_qBinomialSeries_term x ht hq)
  have hg : Filter.Tendsto
      (fun m : ℕ ↦ qPochhammer a q m * Ring.inverse (qPochhammer q q m) * y ^ m)
      Filter.cofinite (𝓝 0) :=
    Nat.cofinite_eq_atTop.symm ▸
      summable_iff_tendsto_atTop_zero.mp (summable_qBinomialSeries_term a hy hq)
  refine (tendsto_mul_comp_zero (tendsto_mul_cofinite_zero hf hg) hq
    (fun p : ℕ × ℕ ↦ p.1 * p.2)).congr fun ⟨n, m⟩ ↦ ?_
  dsimp only
  ring

private lemma qPochhammer_mul_ringInverse_qPochhammerInf {y q : R}
    (hy : IsTopologicallyNilpotent y) (hq : IsTopologicallyNilpotent q) (n : ℕ) :
    qPochhammer y q n * Ring.inverse (qPochhammerInf y q) =
      Ring.inverse (qPochhammerInf (y * q ^ n) q) := by
  have hyu : IsUnit (qPochhammerInf y q) := isUnit_qPochhammerInf_of_isTopologicallyNilpotent hy hq
  have hyshift : IsUnit (qPochhammerInf (y * q ^ n) q) :=
    isUnit_qPochhammerInf_shift_of_isUnit hq hyu n
  apply (hyu.mul hyshift).mul_right_cancel
  linear_combination
    qPochhammer y q n * qPochhammerInf (y * q ^ n) q *
      Ring.inverse_mul_cancel (qPochhammerInf y q) hyu -
    qPochhammerInf y q * Ring.inverse_mul_cancel (qPochhammerInf (y * q ^ n) q) hyshift -
    qPochhammerInf_eq_qPochhammer_mul y hq n

/-- Double-sum expansion underlying Heine's transformation (`main.tex` L1133):
$(a y; q)_\infty (y; q)_\infty^{-1} {}_2\phi_1(x, y; a y; q, t)
= \sum_{n, m \ge 0} (x; q)_n (a; q)_m (q; q)_n^{-1} (q; q)_m^{-1} t^n y^m q^{n m}$. -/
theorem qHypergeometric_Heine_double_tsum {x y a q t : R} (hq : IsTopologicallyNilpotent q)
    (ht : IsTopologicallyNilpotent t) (hy : IsTopologicallyNilpotent y)
    (hay : IsUnit (qPochhammerInf (a * y) q)) :
    qPochhammerInf (a * y) q * Ring.inverse (qPochhammerInf y q) *
        qHypergeometric q ![x, y] ![a * y] t =
      ∑' p : ℕ × ℕ, qPochhammer x q p.1 * qPochhammer a q p.2 *
        Ring.inverse (qPochhammer q q p.1) * Ring.inverse (qPochhammer q q p.2) *
        t ^ p.1 * y ^ p.2 * q ^ (p.1 * p.2) := by
  have hsum21 := summable_qHypergeometric_two_one (x := x) (y := y) hq ht hay
  rw [qHypergeometric_two_one_eq_tsum, ← hsum21.tsum_mul_left,
    (summable_heine_prod (x := x) (a := a) hq ht hy).tsum_prod]
  refine tsum_congr fun n ↦ ?_
  have hyqn : IsTopologicallyNilpotent (y * q ^ n) := isTopologicallyNilpotent_mul_pow' hy hq n
  have hshift_ay : qPochhammerInf (a * y) q * Ring.inverse (qPochhammer (a * y) q n) =
      qPochhammerInf (a * (y * q ^ n)) q := by
    rw [← mul_assoc, qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul hq hay n, mul_comm]
  have hshift_y := qPochhammer_mul_ringInverse_qPochhammerInf hy hq n
  calc
    qPochhammerInf (a * y) q * Ring.inverse (qPochhammerInf y q) *
        (qPochhammer x q n * qPochhammer y q n * Ring.inverse (qPochhammer q q n) *
          Ring.inverse (qPochhammer (a * y) q n) * t ^ n)
      = (qPochhammer x q n * Ring.inverse (qPochhammer q q n) * t ^ n) *
          ((qPochhammerInf (a * y) q * Ring.inverse (qPochhammer (a * y) q n)) *
            (qPochhammer y q n * Ring.inverse (qPochhammerInf y q))) := by ring
    _ = (qPochhammer x q n * Ring.inverse (qPochhammer q q n) * t ^ n) *
          (qPochhammerInf (a * (y * q ^ n)) q * Ring.inverse (qPochhammerInf (y * q ^ n) q)) := by
        rw [hshift_ay, hshift_y]
    _ = (qPochhammer x q n * Ring.inverse (qPochhammer q q n) * t ^ n) *
          ∑' m : ℕ, qPochhammer a q m * Ring.inverse (qPochhammer q q m) * (y * q ^ n) ^ m := by
        rw [qPochhammerInf_div_qPochhammerInf_eq_tsum hyqn hq]
    _ = ∑' m : ℕ, (qPochhammer x q n * Ring.inverse (qPochhammer q q n) * t ^ n) *
          (qPochhammer a q m * Ring.inverse (qPochhammer q q m) * (y * q ^ n) ^ m) :=
        ((summable_qBinomialSeries_term a hyqn hq).tsum_mul_left _).symm
    _ = ∑' m : ℕ, qPochhammer x q n * qPochhammer a q m *
          Ring.inverse (qPochhammer q q n) * Ring.inverse (qPochhammer q q m) *
          t ^ n * y ^ m * q ^ (n * m) :=
        tsum_congr fun m ↦ by rw [mul_pow, ← pow_mul]; ring

/-- Symmetric form of Heine's transformation (`main.tex` L1137):
$(a y; q)_\infty (y; q)_\infty^{-1} {}_2\phi_1(x, y; a y; q, t)
= (x t; q)_\infty (t; q)_\infty^{-1} {}_2\phi_1(a, t; x t; q, y)$. -/
theorem qHypergeometric_Heine_symm {x y a q t : R} (hq : IsTopologicallyNilpotent q)
    (ht : IsTopologicallyNilpotent t) (hy : IsTopologicallyNilpotent y)
    (hxt : IsUnit (qPochhammerInf (x * t) q)) (hay : IsUnit (qPochhammerInf (a * y) q)) :
    qPochhammerInf (a * y) q * Ring.inverse (qPochhammerInf y q) *
        qHypergeometric q ![x, y] ![a * y] t =
      qPochhammerInf (x * t) q * Ring.inverse (qPochhammerInf t q) *
        qHypergeometric q ![a, t] ![x * t] y := by
  rw [qHypergeometric_Heine_double_tsum hq ht hy hay,
    qHypergeometric_Heine_double_tsum hq hy ht hxt,
    ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun ⟨n, m⟩ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, mul_comm m n]
  ring

/-- Theorem `thm:heine` (Heine's transformation, `main.tex` L1092, L1104–1110):
${}_2\phi_1(x, y; a y; q, t) =
(y; q)_\infty (x t; q)_\infty (a y; q)_\infty^{-1} (t; q)_\infty^{-1}
{}_2\phi_1(a, t; x t; q, y)$. -/
theorem qHypergeometric_Heine' {x y a q t : R} (hq : IsTopologicallyNilpotent q)
    (ht : IsTopologicallyNilpotent t) (hy : IsTopologicallyNilpotent y)
    (hxt : IsUnit (qPochhammerInf (x * t) q)) (hay : IsUnit (qPochhammerInf (a * y) q)) :
    qHypergeometric q ![x, y] ![a * y] t =
      qPochhammerInf y q * qPochhammerInf (x * t) q *
        Ring.inverse (qPochhammerInf (a * y) q) * Ring.inverse (qPochhammerInf t q) *
        qHypergeometric q ![a, t] ![x * t] y := by
  have hyu : IsUnit (qPochhammerInf y q) := isUnit_qPochhammerInf_of_isTopologicallyNilpotent hy hq
  have hsym := congrArg (qPochhammerInf y q * Ring.inverse (qPochhammerInf (a * y) q) * ·)
    (qHypergeometric_Heine_symm hq ht hy hxt hay)
  have hcancel : qPochhammerInf y q * Ring.inverse (qPochhammerInf (a * y) q) *
      (qPochhammerInf (a * y) q * Ring.inverse (qPochhammerInf y q) *
        qHypergeometric q ![x, y] ![a * y] t) = qHypergeometric q ![x, y] ![a * y] t := by
    linear_combination
      qHypergeometric q ![x, y] ![a * y] t *
        (Ring.inverse (qPochhammerInf (a * y) q) * qPochhammerInf (a * y) q) *
        Ring.mul_inverse_cancel (qPochhammerInf y q) hyu +
      qHypergeometric q ![x, y] ![a * y] t *
        Ring.inverse_mul_cancel (qPochhammerInf (a * y) q) hay
  rw [hcancel] at hsym
  rw [hsym]
  ring

/-- Theorem `thm:heine` (Heine's transformation with general denominator $z$ and invertible $y$,
`main.tex` L1096, L1112–1118):
${}_2\phi_1(x, y; z; q, t) =
(y; q)_\infty (x t; q)_\infty (z; q)_\infty^{-1} (t; q)_\infty^{-1}
{}_2\phi_1(z y^{-1}, t; x t; q, y)$. -/
theorem qHypergeometric_Heine {x y z q t : R} (hq : IsTopologicallyNilpotent q)
    (ht : IsTopologicallyNilpotent t) (hy : IsTopologicallyNilpotent y)
    (hxt : IsUnit (qPochhammerInf (x * t) q)) (hyu : IsUnit y)
    (hzu : IsUnit (qPochhammerInf z q)) :
    qHypergeometric q ![x, y] ![z] t =
      qPochhammerInf y q * qPochhammerInf (x * t) q *
        Ring.inverse (qPochhammerInf z q) * Ring.inverse (qPochhammerInf t q) *
        qHypergeometric q ![z * Ring.inverse y, t] ![x * t] y := by
  have hz : z * Ring.inverse y * y = z := by rw [mul_assoc, Ring.inverse_mul_cancel y hyu, mul_one]
  simpa only [hz] using
    qHypergeometric_Heine' (a := z * Ring.inverse y) hq ht hy hxt (hz.symm ▸ hzu)

/-! ### Part C: $q$-Gauss Identity (`eqn:gauss'` / `eqn:gauss`, §3.5) -/

/-- $q$-Gauss identity (`eqn:gauss'`, `main.tex` L1146, L1157–1162):
${}_2\phi_1(x, y; x y t; q, t) =
(x t; q)_\infty (y t; q)_\infty (x y t; q)_\infty^{-1} (t; q)_\infty^{-1}$. -/
theorem qHypergeometric_Gauss' {x y q t : R} (hq : IsTopologicallyNilpotent q)
    (ht : IsTopologicallyNilpotent t) (hy : IsTopologicallyNilpotent y)
    (hxt : IsUnit (qPochhammerInf (x * t) q)) (hxyt : IsUnit (qPochhammerInf (x * y * t) q)) :
    qHypergeometric q ![x, y] ![x * y * t] t =
      qPochhammerInf (x * t) q * qPochhammerInf (y * t) q *
        Ring.inverse (qPochhammerInf (x * y * t) q) * Ring.inverse (qPochhammerInf t q) := by
  have hcomm : x * t * y = x * y * t := by ring
  have hheine := qHypergeometric_Heine' (a := x * t) hq ht hy hxt (hcomm.symm ▸ hxyt)
  rw [hcomm] at hheine
  have hred : qHypergeometric q ![x * t, t] ![x * t] y = qHypergeometric q ![t] ![] y := by
    rw [qHypergeometric_two_one_eq_tsum, qHypergeometric_one_zero_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    have hunit : IsUnit (qPochhammer (x * t) q n) :=
      isUnit_qPochhammer_of_isUnit_qPochhammerInf hq hxt n
    linear_combination
      (qPochhammer t q n * Ring.inverse (qPochhammer q q n) * y ^ n) *
        Ring.mul_inverse_cancel (qPochhammer (x * t) q n) hunit
  have hyu : IsUnit (qPochhammerInf y q) := isUnit_qPochhammerInf_of_isTopologicallyNilpotent hy hq
  rw [hheine, hred, qHypergeometric_one_zero hy hq, mul_comm t y]
  linear_combination
    (qPochhammerInf (x * t) q * qPochhammerInf (y * t) q *
      Ring.inverse (qPochhammerInf (x * y * t) q) * Ring.inverse (qPochhammerInf t q)) *
      Ring.mul_inverse_cancel (qPochhammerInf y q) hyu

/-- $q$-Gauss identity (`eqn:gauss`, `main.tex` L1150, L1164–1172): for invertible $x, y$,
${}_2\phi_1(x, y; z; q, z x^{-1} y^{-1}) =
(z x^{-1}; q)_\infty (z y^{-1}; q)_\infty (z; q)_\infty^{-1}
(z x^{-1} y^{-1}; q)_\infty^{-1}$. -/
theorem qHypergeometric_Gauss {x y q z : R} (hxu : IsUnit x) (hyu : IsUnit y)
    (hq : IsTopologicallyNilpotent q)
    (hzxy : IsTopologicallyNilpotent (z * Ring.inverse x * Ring.inverse y))
    (hy : IsTopologicallyNilpotent y)
    (hz : IsUnit (qPochhammerInf z q)) (hzy : IsUnit (qPochhammerInf (z * Ring.inverse y) q)) :
    qHypergeometric q ![x, y] ![z] (z * Ring.inverse x * Ring.inverse y) =
      qPochhammerInf (z * Ring.inverse x) q * qPochhammerInf (z * Ring.inverse y) q *
        Ring.inverse (qPochhammerInf z q) *
        Ring.inverse (qPochhammerInf (z * Ring.inverse x * Ring.inverse y) q) := by
  set t : R := z * Ring.inverse x * Ring.inverse y
  have hxt : x * t = z * Ring.inverse y := by
    dsimp only [t]
    linear_combination (z * Ring.inverse y) * Ring.mul_inverse_cancel x hxu
  have hyt : y * t = z * Ring.inverse x := by
    dsimp only [t]
    linear_combination (z * Ring.inverse x) * Ring.mul_inverse_cancel y hyu
  have hxyt : x * y * t = z := by
    dsimp only [t]
    linear_combination y * (z * Ring.inverse y) * Ring.mul_inverse_cancel x hxu +
      z * Ring.mul_inverse_cancel y hyu
  have h := qHypergeometric_Gauss' (x := x) (y := y) (t := t) hq hzxy hy
    (hxt.symm ▸ hzy) (hxyt.symm ▸ hz)
  rw [hxt, hyt, hxyt] at h
  rw [h]
  ring

end HeineAndGauss

/-! ### Part D: $q$-Pfaff--Saalschütz Identity (`thm:qPS-original`, §3.5) -/

section QPfaffSaalschutz

private lemma sum_range_id_eq_choose_two (k : ℕ) : ∑ i ∈ range k, i = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Vanishing of the terminating $q$-Pochhammer symbol: if $q$ is a unit and $n < k$, then
$((q^{-1})^n; q)_k = 0$. -/
theorem qPochhammer_ringInverse_pow_eq_zero_of_lt {R : Type*} [CommRing R] {q : R}
    (hqu : IsUnit q) {n k : ℕ} (hnk : n < k) :
    qPochhammer (Ring.inverse q ^ n) q k = 0 := by
  rw [QAnalogue.qPochhammer_def]
  refine Finset.prod_eq_zero (i := n) (Finset.mem_range.mpr hnk) ?_
  rw [← mul_pow, Ring.inverse_mul_cancel q hqu, one_pow, sub_self]

/-- Reversal identity for $((q^{-1})^n; q)_k$ when $q$ is a unit and $k \le n$:
$((q^{-1})^n; q)_k = (-1)^k (q^{-1})^{n k} q^{\binom{k}{2}} (q^{n + 1 - k}; q)_k$. -/
theorem qPochhammer_ringInverse_pow_eq {R : Type*} [CommRing R] {q : R} (hqu : IsUnit q)
    {n k : ℕ} (hkn : k ≤ n) :
    qPochhammer (Ring.inverse q ^ n) q k =
      (-1) ^ k * Ring.inverse q ^ (n * k) * q ^ (k.choose 2) *
        qPochhammer (q ^ (n + 1 - k)) q k := by
  rw [QAnalogue.qPochhammer_def]
  have hfactor : ∀ i ∈ range k,
      1 - Ring.inverse q ^ n * q ^ i =
        ((-1 : R) * Ring.inverse q ^ n * q ^ i) * (1 - q ^ (n - i)) := by
    intro i hi
    have hin : i ≤ n := le_trans (le_of_lt (Finset.mem_range.mp hi)) hkn
    have h1 : Ring.inverse q ^ n * q ^ i * q ^ (n - i) = 1 := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hin, ← mul_pow,
        Ring.inverse_mul_cancel q hqu, one_pow]
    linear_combination -h1
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_range,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two]
  congr 1
  rw [← Finset.prod_range_reflect, QAnalogue.qPochhammer_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  rw [← pow_add, show n - (k - 1 - j) = n + 1 - k + j by omega]

private lemma pow_mul_qPochhammer_reversal {R : Type*} [CommRing R] {q c w : R} {n : ℕ}
    (hqu : IsUnit q) (hcw : c * w = q * Ring.inverse q ^ n) {k : ℕ} (hkn : k ≤ n) :
    c ^ k * qPochhammer w q k =
      (-1) ^ k * q ^ k * Ring.inverse q ^ (n * k) * q ^ (k.choose 2) *
        qPochhammer (c * q ^ (n - k)) q k := by
  rw [QAnalogue.qPochhammer_def]
  have hfactor : ∀ i ∈ range k,
      1 - w * q ^ i = ((-1 : R) * w * q ^ i) * (1 - c * q ^ (n - 1 - i)) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have h1 : w * q ^ i * (c * q ^ (n - 1 - i)) = 1 := by
      calc
        w * q ^ i * (c * q ^ (n - 1 - i))
          = (c * w) * (q ^ i * q ^ (n - 1 - i)) := by ring
        _ = (q * Ring.inverse q ^ n) * q ^ (i + (n - 1 - i)) := by rw [hcw, ← pow_add]
        _ = Ring.inverse q ^ n * (q * q ^ (n - 1)) := by
            rw [show i + (n - 1 - i) = n - 1 by omega]; ring
        _ = Ring.inverse q ^ n * q ^ n := by
            rw [← pow_succ', show n - 1 + 1 = n by omega]
        _ = 1 := by rw [← mul_pow, Ring.inverse_mul_cancel q hqu, one_pow]
    linear_combination -h1
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_range,
    Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two]
  have hprod : ∏ i ∈ range k, (1 - c * q ^ (n - 1 - i)) =
      qPochhammer (c * q ^ (n - k)) q k := by
    rw [← Finset.prod_range_reflect, QAnalogue.qPochhammer_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [mul_assoc, ← pow_add, show n - 1 - (k - 1 - j) = n - k + j by omega]
  rw [hprod]
  have hcw_pow : c ^ k * w ^ k = q ^ k * Ring.inverse q ^ (n * k) := by
    rw [← mul_pow, hcw, mul_pow, ← pow_mul]
  linear_combination
    ((-1 : R) ^ k * q ^ (k.choose 2) * qPochhammer (c * q ^ (n - k)) q k) * hcw_pow

/-- Purely algebraic terminating $q$-Pfaff--Saalschütz identity over any topological commutative
ring `R`, requiring only unit hypotheses on the parameters and denominators up to index $n$. -/
theorem qHypergeometric_PfaffSaalschutz_of_isUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    {q : R} (x y z : R) (n : ℕ)
    (hqu : IsUnit q) (hxu : IsUnit x) (hyu : IsUnit y) (hzu : IsUnit z)
    (hqn : ∀ k ≤ n, IsUnit (qPochhammer q q k))
    (hzn : ∀ k ≤ n, IsUnit (qPochhammer z q k))
    (hxyqz : ∀ k ≤ n, IsUnit (qPochhammer (x * y * q * Ring.inverse q ^ n * Ring.inverse z) q k))
    (hzxy : IsUnit (qPochhammer (z * Ring.inverse x * Ring.inverse y) q n)) :
    qHypergeometric q ![x, y, Ring.inverse q ^ n]
        ![z, x * y * q * Ring.inverse q ^ n * Ring.inverse z] q =
      qPochhammer (z * Ring.inverse x) q n * qPochhammer (z * Ring.inverse y) q n *
        Ring.inverse (qPochhammer z q n) *
        Ring.inverse (qPochhammer (z * Ring.inverse x * Ring.inverse y) q n) := by
  set c : R := z * Ring.inverse x * Ring.inverse y
  set w : R := x * y * q * Ring.inverse q ^ n * Ring.inverse z
  rw [qHypergeometric_three_two_eq_tsum, tsum_eq_sum (s := range (n + 1))]
  · have hcw : c * w = q * Ring.inverse q ^ n := by
      dsimp only [c, w]
      linear_combination
        (y * q * Ring.inverse q ^ n * (z * Ring.inverse z) * Ring.inverse y) *
          Ring.mul_inverse_cancel x hxu +
        (q * Ring.inverse q ^ n * (z * Ring.inverse z)) * Ring.mul_inverse_cancel y hyu +
        (q * Ring.inverse q ^ n) * Ring.mul_inverse_cancel z hzu
    apply ((hqn n le_rfl).mul ((hzn n le_rfl).mul hzxy)).mul_right_cancel
    rw [Finset.sum_mul]
    have hrhs :
        qPochhammer (z * Ring.inverse x) q n * qPochhammer (z * Ring.inverse y) q n *
            Ring.inverse (qPochhammer z q n) * Ring.inverse (qPochhammer c q n) *
            (qPochhammer q q n * (qPochhammer z q n * qPochhammer c q n)) =
          qPochhammer q q n * qPochhammer (z * Ring.inverse x) q n *
            qPochhammer (z * Ring.inverse y) q n := by
      linear_combination
        (qPochhammer q q n * qPochhammer (z * Ring.inverse x) q n *
          qPochhammer (z * Ring.inverse y) q n * (Ring.inverse (qPochhammer c q n) *
            qPochhammer c q n)) * Ring.inverse_mul_cancel (qPochhammer z q n) (hzn n le_rfl) +
        (qPochhammer q q n * qPochhammer (z * Ring.inverse x) q n *
          qPochhammer (z * Ring.inverse y) q n) *
          Ring.inverse_mul_cancel (qPochhammer c q n) hzxy
    rw [hrhs, ← qPfaffSaalschutz_denom_cleared (q := q) x y z n hxu hyu]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hqsplit : Ring.inverse (qPochhammer q q k) * qPochhammer q q n =
        qPochhammer (q ^ (k + 1)) q (n - k) := by
      have hadd := QAnalogue.qPochhammer_add q q k (n - k)
      rw [Nat.add_sub_of_le hkn, ← pow_succ'] at hadd
      rw [hadd, ← mul_assoc, Ring.inverse_mul_cancel _ (hqn k hkn), one_mul]
    have hzsplit : Ring.inverse (qPochhammer z q k) * qPochhammer z q n =
        qPochhammer (z * q ^ k) q (n - k) := by
      have hadd := QAnalogue.qPochhammer_add z q k (n - k)
      rw [Nat.add_sub_of_le hkn] at hadd
      rw [hadd, ← mul_assoc, Ring.inverse_mul_cancel _ (hzn k hkn), one_mul]
    have hcsplit : qPochhammer c q n =
        qPochhammer c q (n - k) * qPochhammer (c * q ^ (n - k)) q k := by
      simpa only [Nat.sub_add_cancel hkn] using QAnalogue.qPochhammer_add c q (n - k) k
    have hrev1 := qPochhammer_ringInverse_pow_eq hqu hkn
    have hrev2 := pow_mul_qPochhammer_reversal hqu hcw hkn
    have hlink : qPochhammer (Ring.inverse q ^ n) q k * q ^ k * qPochhammer c q n =
        c ^ k * qPochhammer w q k * qPochhammer (q ^ (n + 1 - k)) q k *
          qPochhammer c q (n - k) := by
      rw [hcsplit, hrev1]
      linear_combination -(qPochhammer (q ^ (n + 1 - k)) q k * qPochhammer c q (n - k)) * hrev2
    have hwcancel : Ring.inverse (qPochhammer w q k) *
        (qPochhammer (Ring.inverse q ^ n) q k * q ^ k * qPochhammer c q n) =
        qPochhammer (q ^ (n + 1 - k)) q k * c ^ k * qPochhammer c q (n - k) := by
      rw [hlink]
      linear_combination
        (qPochhammer (q ^ (n + 1 - k)) q k * c ^ k * qPochhammer c q (n - k)) *
          Ring.inverse_mul_cancel (qPochhammer w q k) (hxyqz k hkn)
    trans qPochhammer x q k * qPochhammer y q k *
        (Ring.inverse (qPochhammer w q k) *
          (qPochhammer (Ring.inverse q ^ n) q k * q ^ k * qPochhammer c q n)) *
        (Ring.inverse (qPochhammer q q k) * qPochhammer q q n) *
        (Ring.inverse (qPochhammer z q k) * qPochhammer z q n)
    · ring
    · rw [hwcancel, hqsplit, hzsplit]; ring
  · intro k hk
    have hnk : n < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    rw [qPochhammer_ringInverse_pow_eq_zero_of_lt hqu hnk]
    ring

/-- Theorem `thm:qPS-original` ($q$-Pfaff--Saalschütz identity, `main.tex` L1198–1217):
${}_3\phi_2(x, y, q^{-n}; z, x y q^{1 - n} z^{-1}; q, q) =
(z x^{-1}; q)_n (z y^{-1}; q)_n (z; q)_n^{-1} (z x^{-1} y^{-1}; q)_n^{-1}$. -/
theorem qHypergeometric_PfaffSaalschutz {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] [StrongNonarchimedeanRing R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) (x y z : R) (n : ℕ)
    (hqu : IsUnit q) (hxu : IsUnit x) (hyu : IsUnit y) (hzu : IsUnit z)
    (hz : ∀ k, IsUnit (qPochhammer z q k))
    (hxyqz : ∀ k, IsUnit (qPochhammer (x * y * q * Ring.inverse q ^ n * Ring.inverse z) q k))
    (hzxy : IsTopologicallyNilpotent (z * Ring.inverse x * Ring.inverse y)) :
    qHypergeometric q ![x, y, Ring.inverse q ^ n]
        ![z, x * y * q * Ring.inverse q ^ n * Ring.inverse z] q =
      qPochhammer (z * Ring.inverse x) q n * qPochhammer (z * Ring.inverse y) q n *
        Ring.inverse (qPochhammer z q n) *
        Ring.inverse (qPochhammer (z * Ring.inverse x * Ring.inverse y) q n) :=
  qHypergeometric_PfaffSaalschutz_of_isUnit x y z n hqu hxu hyu hzu
    (fun k _ ↦ isUnit_qPochhammer_self hq k)
    (fun k _ ↦ hz k)
    (fun k _ ↦ hxyqz k)
    (isUnit_qPochhammer_of_isTopologicallyNilpotent hzxy hq n)

end QPfaffSaalschutz

end Papers.arxiv_2607_01544
