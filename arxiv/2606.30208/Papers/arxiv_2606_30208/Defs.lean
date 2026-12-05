module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a two-color partition series and its companions", arXiv:2606.30208v1,
   https://arxiv.org/abs/2606.30208v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.NumberTheory.QSeries.HeineTransform
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# Canonical Power Series and Partition Families for a Two-Color Partition Series

Formal power series, integer and natural coefficient extractors, strictly concave compositions,
and partition and overpartition families for George E. Andrews and Mohamed El Bachraoui,
*"On a two-color partition series and its companions"* (`arXiv:2606.30208`), formalized under
standard Lean axioms over arbitrary commutative rings `R⟦X⟧`.

## Main declarations

* `S1Series`, `s1Coeff`, `s1Count`, `strictlyConcaveComps`, `vdCount`, `vdSeries`: the main
  two-color partition series $S_1(q)$, its coefficients, and strictly concave compositions.
* `S2Series`, `ToSeries`, `toCoeff`, `toCount`, `TeSeries`, `teCoeff`, `teCount`, `CSeries`,
  `cCoeff`: the variant $S_2(q)$, odd and even companion series $T_o(q)$ and $T_e(q)$, and the
  eta-normalized series $C(q) = (q; q)_\infty T_o(q)$.
* `IsTriangular`, `tri_strictMono`, `tri_injective`, `thetaSeries`, `psiSeries`, `PSeries`,
  `GSeries`, `HSeries`: auxiliary theta, false theta, and bivariate $q$-series $\Theta(q)$,
  $\Psi(q)$, $P(q)$, $G(z)$, and $H(q)$.
* `teOverpartitions`, `beOverpartitions`, `beCount`, `firstMissingCandidate`, `aePartitions`,
  `aeCount`, `pdPartitions`, `pdCount`, `pOddCount`, `PoddSeries`, `a344650Count`, `ASeries`:
  overpartition and ordinary partition families from Section 3 and OEIS A344650.

## Source correspondence

Corresponds to Sections 1, 3, 4, and 5 of `arXiv:2606.30208`.
-/

public section

namespace Papers.arxiv_2606_30208

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Private Finite-Cutoff, Unit-Inverse, and Nonnegativity Helpers -/

section Helpers

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : (X : R⟦X⟧) ^ (d + 1) ∣ f - g) : coeff d f = coeff d g := by
  have h0 := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma cc_prod_one_sub {R : Type*} [CommRing R] {f : ℕ → R⟦X⟧}
    (hf : ∀ i, constantCoeff (f i) = 0) (n : ℕ) :
    constantCoeff (∏ i ∈ Finset.range n, (1 - f i)) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hf i]

private lemma cc_qPochhammer {R : Type*} [CommRing R] {a : R⟦X⟧} (q : R⟦X⟧)
    (ha : constantCoeff a = 0) (n : ℕ) : constantCoeff (qPochhammer a q n) = 1 := by
  rw [qPochhammer_def]; exact cc_prod_one_sub (fun i ↦ by rw [map_mul, ha, zero_mul]) n

private lemma invOfUnit_one_eq_of_mul_eq {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (h : a * b = 1) : invOfUnit a 1 = b := by
  refine (isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 ha, h]

private lemma invOfUnit_one_mul {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hab : constantCoeff (a * b) = 1 := by rw [map_mul, ha, hb, mul_one]
  refine (invOfUnit_one_eq_of_mul_eq hab ?_).symm
  rw [show a * b * (invOfUnit a 1 * invOfUnit b 1) =
    (a * invOfUnit a 1) * (b * invOfUnit b 1) by ring,
    mul_invOfUnit _ 1 ha, mul_invOfUnit _ 1 hb, mul_one]

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : R⟦X⟧} (ha : constantCoeff a = 1) :
    PowerSeries.map φ (invOfUnit a 1) = invOfUnit (PowerSeries.map φ a) 1 := by
  have hma : constantCoeff (PowerSeries.map φ a) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      ha, map_one]
  refine (invOfUnit_one_eq_of_mul_eq hma ?_).symm
  rw [← map_mul, mul_invOfUnit _ 1 ha, map_one]

private lemma dvd_X_pow_of_cc_zero {R : Type*} [CommRing R] {z : R⟦X⟧}
    (hz : constantCoeff z = 0) {d k : ℕ} (hk : d + 1 ≤ k) :
    (X : R⟦X⟧) ^ (d + 1) ∣ z ^ k :=
  (pow_dvd_pow (X : R⟦X⟧) hk).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) k)

private lemma hasSum_of_cutoff {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) :
    HasSum f (PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), f n)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ X_pow_dvd_iff.mp
    (hf d n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))) d (Nat.lt_succ_self d)

private lemma hasSum_mk_coeff {R : Type*} [CommRing R] [TopologicalSpace R] (a : ℕ → R) :
    HasSum (fun n : ℕ ↦ C (a n) * (X : R⟦X⟧) ^ n) (PowerSeries.mk a) := by
  have h := hasSum_of_cutoff (fun n : ℕ ↦ C (a n) * (X : R⟦X⟧) ^ n) fun d n hn ↦
    dvd_mul_of_dvd_right (pow_dvd_pow X hn) _
  have heq : PowerSeries.mk (fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), C (a n) * X ^ n)) =
      PowerSeries.mk a := by
    ext d; rw [coeff_mk, coeff_mk, map_sum, Finset.sum_eq_single d]
    · simp [coeff_X_pow]
    · intro b _ hbd; simp [coeff_X_pow, hbd.symm]
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  rwa [heq] at h

private def NonnegCoeffs (f : ℤ⟦X⟧) : Prop := ∀ d : ℕ, 0 ≤ coeff d f

private lemma nonnegCoeffs_one : NonnegCoeffs 1 := fun d ↦ by
  rw [coeff_one]; split_ifs <;> norm_num

private lemma nonnegCoeffs_X_pow (k : ℕ) : NonnegCoeffs ((X : ℤ⟦X⟧) ^ k) := fun d ↦ by
  rw [coeff_X_pow]; split_ifs <;> norm_num

private lemma nonnegCoeffs_add {f g : ℤ⟦X⟧} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f + g) := fun d ↦ by rw [map_add]; exact add_nonneg (hf d) (hg d)

private lemma nonnegCoeffs_mul {f g : ℤ⟦X⟧} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f * g) := fun d ↦ by
  rw [coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf x.1) (hg x.2)

private lemma nonnegCoeffs_pow {f : ℤ⟦X⟧} (hf : NonnegCoeffs f) (m : ℕ) :
    NonnegCoeffs (f ^ m) :=
  Nat.rec (by simpa using nonnegCoeffs_one)
    (fun _ ih ↦ by rw [pow_succ]; exact nonnegCoeffs_mul ih hf) m

private lemma nonnegCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧)
    (hf : ∀ i ∈ s, NonnegCoeffs (f i)) : NonnegCoeffs (∑ i ∈ s, f i) := fun d ↦ by
  rw [map_sum]; exact Finset.sum_nonneg fun i hi ↦ hf i hi d

private lemma nonnegCoeffs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧)
    (hf : ∀ i ∈ s, NonnegCoeffs (f i)) : NonnegCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonnegCoeffs_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonnegCoeffs_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma nonnegCoeffs_qPochhammer_neg_X_pow (a m : ℕ) :
    NonnegCoeffs (qPochhammer (-(X : ℤ⟦X⟧) ^ a) X m) := by
  rw [qPochhammer_def]; refine nonnegCoeffs_prod (Finset.range m) _ fun i _ ↦ ?_
  rw [neg_mul, sub_neg_eq_add, ← pow_add]
  exact nonnegCoeffs_add nonnegCoeffs_one (nonnegCoeffs_X_pow _)

private lemma nonnegCoeffs_qPochInf_neg_X_pow (a : ℕ) :
    NonnegCoeffs (qPochInf (-(X : ℤ⟦X⟧) ^ a) X) := fun d ↦ by
  rw [coeff_qPochInf]
  refine nonnegCoeffs_prod (Finset.range (d + 1)) _ (fun i _ ↦ ?_) d
  rw [neg_mul, sub_neg_eq_add, ← pow_add]
  exact nonnegCoeffs_add nonnegCoeffs_one (nonnegCoeffs_X_pow _)

private lemma nonnegCoeffs_invOfUnit_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    NonnegCoeffs (invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1) := by
  intro d
  have hcc : constantCoeff (1 - (X : ℤ⟦X⟧) ^ k) = 1 := by
    rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega), sub_zero]
  let geom : ℤ⟦X⟧ := ∑ i ∈ Finset.range (d + 1), ((X : ℤ⟦X⟧) ^ k) ^ i
  have hmul_sub : (1 - (X : ℤ⟦X⟧) ^ k) * geom = 1 - (X : ℤ⟦X⟧) ^ (k * (d + 1)) := by
    rw [← neg_sub ((X : ℤ⟦X⟧) ^ k), neg_mul, mul_comm, geom_sum_mul, neg_sub, ← pow_mul]
  have hdvd : (X : ℤ⟦X⟧) ^ (d + 1) ∣ geom - invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1 := by
    rw [show geom - invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1 =
      invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1 * ((1 - (X : ℤ⟦X⟧) ^ k) * geom - 1) by
        rw [mul_sub, mul_one, ← mul_assoc, invOfUnit_mul _ 1 hcc, one_mul],
      hmul_sub, sub_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith))) _
  rw [← coeff_eq_of_X_pow_dvd_sub hdvd]
  exact nonnegCoeffs_sum _ _ (fun i _ ↦ by rw [← pow_mul]; exact nonnegCoeffs_X_pow _) d

private lemma nonnegCoeffs_invOfUnit_prod_one_sub_X_pow (k : ℕ → ℕ) (hk : ∀ j, 1 ≤ k j)
    (M : ℕ) : NonnegCoeffs (invOfUnit (∏ j ∈ Finset.range M, (1 - (X : ℤ⟦X⟧) ^ k j)) 1) := by
  induction M with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, invOfUnit_one_eq_of_mul_eq (by simp) (one_mul 1)]
    exact nonnegCoeffs_one
  | succ M ih =>
    have hccM : constantCoeff (∏ j ∈ Finset.range M, (1 - (X : ℤ⟦X⟧) ^ k j)) = 1 :=
      cc_prod_one_sub
        (fun j ↦ by rw [map_pow, constantCoeff_X, zero_pow (by have := hk j; omega)]) M
    have hcc1 : constantCoeff (1 - (X : ℤ⟦X⟧) ^ k M) = 1 := by
      rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by have := hk M; omega), sub_zero]
    rw [Finset.prod_range_succ, ← invOfUnit_one_mul hccM hcc1]
    exact nonnegCoeffs_mul ih (nonnegCoeffs_invOfUnit_one_sub_X_pow (k M) (hk M))

end Helpers

/-! ### Main Two-Color Partition Series and Strictly Concave Compositions -/

/-- The main two-color partition series $S_1(q) := \sum_{n \ge 0} q^n (-q^{n+1}; q)_\infty^2$. -/
noncomputable def S1Series (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ n * qPochInf (-X ^ (n + 1)) X ^ 2)

theorem S1Series_def (R : Type*) [CommRing R] :
    S1Series R = PowerSeries.mk fun d ↦
      coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ n * qPochInf (-X ^ (n + 1)) X ^ 2) := by
  rfl

@[simp, grind =] theorem coeff_S1Series (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (S1Series R) =
      coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ n * qPochInf (-X ^ (n + 1)) X ^ 2) := by
  exact coeff_mk d _

@[simp, grind =] theorem constantCoeff_S1Series (R : Type*) [CommRing R] :
    constantCoeff (S1Series R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_S1Series, Finset.range_one,
    Finset.sum_singleton, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_qPochInf]
  simp

theorem map_S1Series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (S1Series R) = S1Series S := by
  ext d; rw [coeff_map, coeff_S1Series, ← coeff_map, coeff_S1Series]
  congr 1; simp only [map_sum, map_mul, map_pow, map_neg, map_X, map_qPochInf]

theorem hasSum_S1Series (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ n * qPochInf (-X ^ (n + 1)) X ^ 2) (S1Series R) := by
  exact hasSum_of_cutoff _ fun _ _ hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow X hn) _

/-- Integer coefficient $s_1(n) = [q^n] S_1(q)$ over `ℤ`. -/
noncomputable def s1Coeff (n : ℕ) : ℤ := coeff n (S1Series ℤ)

theorem s1Coeff_def (n : ℕ) : s1Coeff n = coeff n (S1Series ℤ) := by rfl

/-- Natural-number coefficient $s_1(n)$ extracted from `s1Coeff`. -/
noncomputable def s1Count (n : ℕ) : ℕ := (s1Coeff n).toNat

theorem s1Count_def (n : ℕ) : s1Count n = (s1Coeff n).toNat := by rfl

theorem s1Coeff_nonneg (n : ℕ) : 0 ≤ s1Coeff n := by
  rw [s1Coeff_def, coeff_S1Series]
  exact nonnegCoeffs_sum _ _ (fun k _ ↦ nonnegCoeffs_mul (nonnegCoeffs_X_pow k)
    (nonnegCoeffs_pow (nonnegCoeffs_qPochInf_neg_X_pow (k + 1)) 2)) n

@[simp, grind =] theorem intCast_s1Count (n : ℕ) : (s1Count n : ℤ) = s1Coeff n := by
  rw [s1Count_def]; exact Int.toNat_of_nonneg (s1Coeff_nonneg n)

@[simp low, grind =] theorem natCast_s1Count {R : Type*} [CommRing R] (n : ℕ) :
    (s1Count n : R) = coeff n (S1Series R) := by
  rw [← Int.cast_natCast, intCast_s1Count, s1Coeff_def, ← map_S1Series (Int.castRingHom R),
    coeff_map, Int.coe_castRingHom]

@[simp, grind =] theorem s1Coeff_zero : s1Coeff 0 = 1 := by
  rw [s1Coeff_def, coeff_zero_eq_constantCoeff_apply, constantCoeff_S1Series]

@[simp, grind =] theorem s1Count_zero : s1Count 0 = 1 := by
  rw [s1Count_def, s1Coeff_zero]; rfl

/-- Strictly concave compositions of `m`: triples `(t₀, t₁, t₂)` summing to `m` paired with
distinct partitions of `t₀` and `t₂` whose parts are all strictly greater than `t₁`. -/
def strictlyConcaveComps (m : ℕ) :
    Finset (Σ t : {t : Fin 3 → ℕ // t ∈ Finset.Nat.antidiagonalTuple 3 m},
      Nat.Partition (t.1 0) × Nat.Partition (t.1 2)) :=
  ((Finset.Nat.antidiagonalTuple 3 m).attach.sigma fun t ↦
    Nat.Partition.distincts (t.1 0) ×ˢ Nat.Partition.distincts (t.1 2)).filter fun x ↦
      (∀ p ∈ x.2.1.parts, x.1.1 1 < p) ∧ (∀ q ∈ x.2.2.parts, x.1.1 1 < q)

theorem strictlyConcaveComps_def (m : ℕ) :
    strictlyConcaveComps m =
      ((Finset.Nat.antidiagonalTuple 3 m).attach.sigma fun t ↦
        Nat.Partition.distincts (t.1 0) ×ˢ Nat.Partition.distincts (t.1 2)).filter fun x ↦
          (∀ p ∈ x.2.1.parts, x.1.1 1 < p) ∧ (∀ q ∈ x.2.2.parts, x.1.1 1 < q) := by
  rfl

@[simp, grind =] theorem mem_strictlyConcaveComps {m : ℕ}
    {x : Σ t : {t : Fin 3 → ℕ // t ∈ Finset.Nat.antidiagonalTuple 3 m},
      Nat.Partition (t.1 0) × Nat.Partition (t.1 2)} :
    x ∈ strictlyConcaveComps m ↔
      x.2.1 ∈ Nat.Partition.distincts (x.1.1 0) ∧
        x.2.2 ∈ Nat.Partition.distincts (x.1.1 2) ∧
        (∀ p ∈ x.2.1.parts, x.1.1 1 < p) ∧
        (∀ q ∈ x.2.2.parts, x.1.1 1 < q) := by
  simp [strictlyConcaveComps_def, and_assoc]

/-- Number $V_d(m)$ of strictly concave compositions of `m`. -/
def vdCount (m : ℕ) : ℕ := (strictlyConcaveComps m).card

theorem vdCount_def (m : ℕ) : vdCount m = (strictlyConcaveComps m).card := by rfl

/-- Generating series $v_d(q) := \sum_{m \ge 0} V_d(m) q^m$ of strictly concave compositions. -/
def vdSeries (R : Type*) [CommRing R] : R⟦X⟧ := PowerSeries.mk fun m ↦ (vdCount m : R)

theorem vdSeries_def (R : Type*) [CommRing R] :
    vdSeries R = PowerSeries.mk fun m ↦ (vdCount m : R) := by rfl

@[simp, grind =] theorem coeff_vdSeries (R : Type*) [CommRing R] (m : ℕ) :
    coeff m (vdSeries R) = (vdCount m : R) := by exact coeff_mk m _

/-! ### Companion Power Series $S_2(q)$, $T_o(q)$, $T_e(q)$, and $C(q)$ -/

/-- The variant two-color series $S_2(q) := \sum_{n \ge 1} q^{2n} (-q^{n+1}; q)_\infty^2$. -/
noncomputable def S2Series (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∑ n ∈ Finset.range (d + 1),
      (X : R⟦X⟧) ^ (2 * (n + 1)) * qPochInf (-X ^ (n + 2)) X ^ 2)

theorem S2Series_def (R : Type*) [CommRing R] :
    S2Series R = PowerSeries.mk fun d ↦
      coeff d (∑ n ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ (2 * (n + 1)) * qPochInf (-X ^ (n + 2)) X ^ 2) := by
  rfl

@[simp, grind =] theorem coeff_S2Series (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (S2Series R) =
      coeff d (∑ n ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ (2 * (n + 1)) * qPochInf (-X ^ (n + 2)) X ^ 2) := by
  exact coeff_mk d _

@[simp, grind =] theorem constantCoeff_S2Series (R : Type*) [CommRing R] :
    constantCoeff (S2Series R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_S2Series, Finset.range_one,
    Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply]
  simp

theorem map_S2Series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (S2Series R) = S2Series S := by
  ext d; rw [coeff_map, coeff_S2Series, ← coeff_map, coeff_S2Series]
  congr 1; simp only [map_sum, map_mul, map_pow, map_neg, map_X, map_qPochInf]

theorem hasSum_S2Series (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * (n + 1)) * qPochInf (-X ^ (n + 2)) X ^ 2)
      (S2Series R) := by
  exact hasSum_of_cutoff _ fun _ _ hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _

/-- The odd companion series
$T_o(q) := \sum_{m \ge 0} q^{2m} \frac{(-q; q)_{2m}}{(q; q^2)_{m+1}}$. -/
noncomputable def ToSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∑ m ∈ Finset.range (d + 1),
      (X : R⟦X⟧) ^ (2 * m) * qPochhammer (-X) X (2 * m) *
        invOfUnit (qPochhammer X (X ^ 2) (m + 1)) 1)

theorem ToSeries_def (R : Type*) [CommRing R] :
    ToSeries R = PowerSeries.mk fun d ↦
      coeff d (∑ m ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ (2 * m) * qPochhammer (-X) X (2 * m) *
          invOfUnit (qPochhammer X (X ^ 2) (m + 1)) 1) := by
  rfl

@[simp, grind =] theorem coeff_ToSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (ToSeries R) =
      coeff d (∑ m ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ (2 * m) * qPochhammer (-X) X (2 * m) *
          invOfUnit (qPochhammer X (X ^ 2) (m + 1)) 1) := by
  exact coeff_mk d _

@[simp, grind =] theorem constantCoeff_ToSeries (R : Type*) [CommRing R] :
    constantCoeff (ToSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ToSeries, Finset.range_one,
    Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply]
  simp [qPochhammer_zero]

theorem map_ToSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ToSeries R) = ToSeries S := by
  ext d; rw [coeff_map, coeff_ToSeries, ← coeff_map, coeff_ToSeries]
  congr 1; rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcc : constantCoeff (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) = 1 :=
    cc_qPochhammer (X ^ 2) constantCoeff_X (m + 1)
  simp only [map_mul, map_pow, map_neg, map_X, map_qPochhammer, map_invOfUnit_one φ hcc]

theorem hasSum_ToSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦
      (X : R⟦X⟧) ^ (2 * m) * qPochhammer (-X) X (2 * m) *
        invOfUnit (qPochhammer X (X ^ 2) (m + 1)) 1) (ToSeries R) := by
  exact hasSum_of_cutoff _ fun _ _ hm ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _) _

/-- Integer coefficient $[q^n] T_o(q)$. -/
noncomputable def toCoeff (n : ℕ) : ℤ := coeff n (ToSeries ℤ)

theorem toCoeff_def (n : ℕ) : toCoeff n = coeff n (ToSeries ℤ) := by rfl

theorem toCoeff_nonneg (n : ℕ) : 0 ≤ toCoeff n := by
  rw [toCoeff_def, coeff_ToSeries]
  refine nonnegCoeffs_sum _ _ (fun m _ ↦ ?_) n
  refine nonnegCoeffs_mul
    (nonnegCoeffs_mul (nonnegCoeffs_X_pow (2 * m))
      (by simpa using nonnegCoeffs_qPochhammer_neg_X_pow 1 (2 * m))) ?_
  have hprod : qPochhammer (X : ℤ⟦X⟧) (X ^ 2) (m + 1) =
      ∏ j ∈ Finset.range (m + 1), (1 - (X : ℤ⟦X⟧) ^ (2 * j + 1)) := by
    rw [qPochhammer_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← pow_succ']
  rw [hprod]
  exact nonnegCoeffs_invOfUnit_prod_one_sub_X_pow (fun j ↦ 2 * j + 1) (fun _ ↦ by omega) (m + 1)

/-- Natural-number coefficient $t_o(n)$ of $T_o(q)$. -/
noncomputable def toCount (n : ℕ) : ℕ := (toCoeff n).toNat

theorem toCount_def (n : ℕ) : toCount n = (toCoeff n).toNat := by rfl

@[simp, grind =] theorem intCast_toCount (n : ℕ) : (toCount n : ℤ) = toCoeff n := by
  rw [toCount_def]; exact Int.toNat_of_nonneg (toCoeff_nonneg n)

@[simp low, grind =] theorem natCast_toCount {R : Type*} [CommRing R] (n : ℕ) :
    (toCount n : R) = coeff n (ToSeries R) := by
  rw [← Int.cast_natCast, intCast_toCount, toCoeff_def, ← map_ToSeries (Int.castRingHom R),
    coeff_map, Int.coe_castRingHom]

@[simp, grind =] theorem toCoeff_zero : toCoeff 0 = 1 := by
  rw [toCoeff_def, coeff_zero_eq_constantCoeff_apply, constantCoeff_ToSeries]

@[simp, grind =] theorem toCount_zero : toCount 0 = 1 := by
  rw [toCount_def, toCoeff_zero]; rfl

/-- The even companion series
$T_e(q) := \sum_{m \ge 0} \frac{(-1; q)_{2m} q^{2m}}{(q^2; q^2)_m}$. -/
noncomputable def TeSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∑ m ∈ Finset.range (d + 1),
      qPochhammer (-1) X (2 * m) * (X : R⟦X⟧) ^ (2 * m) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1)

theorem TeSeries_def (R : Type*) [CommRing R] :
    TeSeries R = PowerSeries.mk fun d ↦
      coeff d (∑ m ∈ Finset.range (d + 1),
        qPochhammer (-1) X (2 * m) * (X : R⟦X⟧) ^ (2 * m) *
          invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) := by
  rfl

@[simp, grind =] theorem coeff_TeSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (TeSeries R) =
      coeff d (∑ m ∈ Finset.range (d + 1),
        qPochhammer (-1) X (2 * m) * (X : R⟦X⟧) ^ (2 * m) *
          invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) := by
  exact coeff_mk d _

@[simp, grind =] theorem constantCoeff_TeSeries (R : Type*) [CommRing R] :
    constantCoeff (TeSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_TeSeries, Finset.range_one,
    Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply]
  simp [qPochhammer_zero]

theorem map_TeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (TeSeries R) = TeSeries S := by
  ext d; rw [coeff_map, coeff_TeSeries, ← coeff_map, coeff_TeSeries]
  congr 1; rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcc : constantCoeff (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) = 1 :=
    cc_qPochhammer (X ^ 2) (by simp) m
  simp only [map_mul, map_pow, map_neg, map_one, map_X, map_qPochhammer, map_invOfUnit_one φ hcc]

theorem hasSum_TeSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦
      qPochhammer (-1) X (2 * m) * (X : R⟦X⟧) ^ (2 * m) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) (TeSeries R) := by
  exact hasSum_of_cutoff _ fun _ _ hm ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _) _

/-- Integer coefficient $t_e(n) = [q^n] T_e(q)$ over `ℤ`. -/
noncomputable def teCoeff (n : ℕ) : ℤ := coeff n (TeSeries ℤ)

theorem teCoeff_def (n : ℕ) : teCoeff n = coeff n (TeSeries ℤ) := by rfl

theorem teCoeff_nonneg (n : ℕ) : 0 ≤ teCoeff n := by
  rw [teCoeff_def, coeff_TeSeries]
  refine nonnegCoeffs_sum _ _ (fun m _ ↦ ?_) n
  refine nonnegCoeffs_mul
    (nonnegCoeffs_mul (by simpa using nonnegCoeffs_qPochhammer_neg_X_pow 0 (2 * m))
      (nonnegCoeffs_X_pow (2 * m))) ?_
  have hprod : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) m =
      ∏ j ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (2 * (j + 1))) := by
    rw [qPochhammer_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
  rw [hprod]
  exact nonnegCoeffs_invOfUnit_prod_one_sub_X_pow (fun j ↦ 2 * (j + 1)) (fun _ ↦ by omega) m

/-- Natural-number coefficient $t_e(n)$ of $T_e(q)$. -/
noncomputable def teCount (n : ℕ) : ℕ := (teCoeff n).toNat

theorem teCount_def (n : ℕ) : teCount n = (teCoeff n).toNat := by rfl

@[simp, grind =] theorem intCast_teCount (n : ℕ) : (teCount n : ℤ) = teCoeff n := by
  rw [teCount_def]; exact Int.toNat_of_nonneg (teCoeff_nonneg n)

@[simp low, grind =] theorem natCast_teCount {R : Type*} [CommRing R] (n : ℕ) :
    (teCount n : R) = coeff n (TeSeries R) := by
  rw [← Int.cast_natCast, intCast_teCount, teCoeff_def, ← map_TeSeries (Int.castRingHom R),
    coeff_map, Int.coe_castRingHom]

@[simp, grind =] theorem teCoeff_zero : teCoeff 0 = 1 := by
  rw [teCoeff_def, coeff_zero_eq_constantCoeff_apply, constantCoeff_TeSeries]

@[simp, grind =] theorem teCount_zero : teCount 0 = 1 := by
  rw [teCount_def, teCoeff_zero]; rfl

/-- The eta-normalized companion series $C(q) := (q; q)_\infty T_o(q)$. -/
noncomputable def CSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  qPochInf (X : R⟦X⟧) X * ToSeries R

theorem CSeries_def (R : Type*) [CommRing R] :
    CSeries R = qPochInf (X : R⟦X⟧) X * ToSeries R := by rfl

@[simp, grind =] theorem constantCoeff_CSeries (R : Type*) [CommRing R] :
    constantCoeff (CSeries R) = 1 := by simp [CSeries_def]

theorem map_CSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (CSeries R) = CSeries S := by
  rw [CSeries_def, map_mul, map_qPochInf, map_X, map_ToSeries, CSeries_def]

/-- Integer coefficient $c(n) = [q^n] C(q)$. -/
noncomputable def cCoeff (n : ℕ) : ℤ := coeff n (CSeries ℤ)

theorem cCoeff_def (n : ℕ) : cCoeff n = coeff n (CSeries ℤ) := by rfl

@[simp, grind =] theorem intCast_cCoeff {R : Type*} [CommRing R] (n : ℕ) :
    (cCoeff n : R) = coeff n (CSeries R) := by
  rw [cCoeff_def, ← map_CSeries (Int.castRingHom R), coeff_map, Int.coe_castRingHom]

@[simp, grind =] theorem cCoeff_zero : cCoeff 0 = 1 := by
  rw [cCoeff_def, coeff_zero_eq_constantCoeff_apply, constantCoeff_CSeries]

/-! ### Auxiliary Theta, False Theta, and Bivariate Series -/

/-- Predicate asserting that $n = r(r+1)/2$ for some $r \ge 0$. -/
def IsTriangular (n : ℕ) : Prop := ∃ r : ℕ, n = r * (r + 1) / 2

@[simp, grind =] theorem isTriangular_iff {n : ℕ} :
    IsTriangular n ↔ ∃ r : ℕ, n = r * (r + 1) / 2 := by rfl

/-- Strict monotonicity of the triangular numbers $r \mapsto r(r+1)/2$. -/
theorem tri_strictMono : StrictMono fun r : ℕ ↦ r * (r + 1) / 2 := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  have h1 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
  have h2 : 2 * ((r + 1) * (r + 1 + 1) / 2) = (r + 1) * (r + 1 + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1)))
  nlinarith

/-- Injectivity of the triangular-number map $r \mapsto r(r+1)/2$. -/
theorem tri_injective : Function.Injective fun r : ℕ ↦ r * (r + 1) / 2 := by
  exact tri_strictMono.injective

/-- Alternating triangular series $\Theta(q) := \sum_{r \ge 0} (-1)^r q^{r(r+1)/2}$. -/
noncomputable def thetaSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∑ r ∈ Finset.range (d + 1), (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r + 1) / 2))

theorem thetaSeries_def (R : Type*) [CommRing R] :
    thetaSeries R = PowerSeries.mk fun d ↦
      coeff d (∑ r ∈ Finset.range (d + 1), (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r + 1) / 2)) := by
  rfl

@[simp, grind =] theorem constantCoeff_thetaSeries (R : Type*) [CommRing R] :
    constantCoeff (thetaSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, thetaSeries_def, coeff_mk, Finset.range_one,
    Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply]
  simp

theorem map_thetaSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (thetaSeries R) = thetaSeries S := by
  ext d; rw [coeff_map, thetaSeries_def, thetaSeries_def, coeff_mk, ← coeff_map, coeff_mk]
  congr 1; simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_X]

private lemma le_tri (r : ℕ) : r ≤ r * (r + 1) / 2 := by
  rcases r with _ | r
  · simp
  · have h : 2 * ((r + 1) * (r + 1 + 1) / 2) = (r + 1) * (r + 1 + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1)))
    have h2 : (r + 1) * 2 ≤ (r + 1) * (r + 1 + 1) := Nat.mul_le_mul_left (r + 1) (by omega)
    omega

theorem hasSum_thetaSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun r : ℕ ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r + 1) / 2)) (thetaSeries R) := by
  exact hasSum_of_cutoff _ fun _ r hr ↦ dvd_mul_of_dvd_right (pow_dvd_pow X (hr.trans (le_tri r))) _

@[simp, grind =] theorem coeff_thetaSeries_tri (R : Type*) [CommRing R] (r : ℕ) :
    coeff (r * (r + 1) / 2) (thetaSeries R) = (-1 : R) ^ r := by
  rw [thetaSeries_def, coeff_mk, map_sum, Finset.sum_eq_single r]
  · rw [show (-1 : R⟦X⟧) ^ r = C ((-1 : R) ^ r) by simp, coeff_C_mul, coeff_X_pow_self, mul_one]
  · intro b _ hbr
    have hne : r * (r + 1) / 2 ≠ b * (b + 1) / 2 := fun h ↦ hbr (tri_injective h.symm)
    rw [show (-1 : R⟦X⟧) ^ b = C ((-1 : R) ^ b) by simp, coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · intro hr; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_tri r))) hr

theorem coeff_thetaSeries_of_not_isTriangular {R : Type*} [CommRing R] {n : ℕ}
    (h : ¬ IsTriangular n) : coeff n (thetaSeries R) = 0 := by
  rw [thetaSeries_def, coeff_mk, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : n ≠ r * (r + 1) / 2 := fun hn ↦ h ⟨r, hn⟩
  rw [show (-1 : R⟦X⟧) ^ r = C ((-1 : R) ^ r) by simp, coeff_C_mul, coeff_X_pow,
    ite_eq_right_iff.mpr fun hn ↦ absurd hn hne, mul_zero]

/-- Product series $\Psi(q) := \frac{(q^2; q^2)_\infty}{(q; q^2)_\infty}$. -/
noncomputable def psiSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * invOfUnit (qPochInf X (X ^ 2)) 1

theorem psiSeries_def (R : Type*) [CommRing R] :
    psiSeries R = qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * invOfUnit (qPochInf X (X ^ 2)) 1 := by
  rfl

theorem psiSeries_eq_ramanujanPsi (R : Type*) [CommRing R] : psiSeries R = ramanujanPsi R := by
  have hcc : constantCoeff (qPochInf (X : R⟦X⟧) (X ^ 2)) = 1 := by simp
  rw [psiSeries_def, ← qPochInf_odd_mul_ramanujanPsi R, mul_comm (qPochInf (X : R⟦X⟧) (X ^ 2)),
    mul_assoc, mul_invOfUnit _ 1 hcc, mul_one]

theorem psiSeries_eq_div (K : Type*) [Field K] :
    psiSeries K = qPochInf ((X : K⟦X⟧) ^ 2) (X ^ 2) * (qPochInf X (X ^ 2))⁻¹ := by
  have hcc : constantCoeff (qPochInf (X : K⟦X⟧) (X ^ 2)) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, psiSeries_eq_ramanujanPsi, mul_comm,
    qPochInf_odd_mul_ramanujanPsi]

theorem map_psiSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (psiSeries R) = psiSeries S := by
  ext d; rw [coeff_map, psiSeries_eq_ramanujanPsi, psiSeries_eq_ramanujanPsi]
  by_cases h : IsTriangular d
  · obtain ⟨r, rfl⟩ := h; simp [coeff_ramanujanPsi_tri]
  · rw [coeff_ramanujanPsi_eq_zero R (fun k hk ↦ h ⟨k, hk.symm⟩),
      coeff_ramanujanPsi_eq_zero S (fun k hk ↦ h ⟨k, hk.symm⟩), map_zero]

theorem hasSum_psiSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (n + 1) / 2)) (psiSeries R) := by
  rw [psiSeries_eq_ramanujanPsi]; exact hasSum_ramanujanPsi

@[simp, grind =] theorem constantCoeff_psiSeries (R : Type*) [CommRing R] :
    constantCoeff (psiSeries R) = 1 := by
  rw [psiSeries_eq_ramanujanPsi, constantCoeff_ramanujanPsi]

@[simp, grind =] theorem coeff_psiSeries_tri (R : Type*) [CommRing R] (r : ℕ) :
    coeff (r * (r + 1) / 2) (psiSeries R) = 1 := by
  rw [psiSeries_eq_ramanujanPsi, coeff_ramanujanPsi_tri]

theorem coeff_psiSeries_of_not_isTriangular {R : Type*} [CommRing R] {n : ℕ}
    (h : ¬ IsTriangular n) : coeff n (psiSeries R) = 0 := by
  rw [psiSeries_eq_ramanujanPsi]
  exact coeff_ramanujanPsi_eq_zero R fun k hk ↦ h ⟨k, hk.symm⟩

/-- Pentagonal false theta series $P(q) := \sum_{n \ge 0} q^{n(3n+1)/2}(1 - q^{2n+1})$. -/
noncomputable def PSeries (R : Type*) [CommRing R] : R⟦X⟧ := pentagonalFalseTheta R

theorem PSeries_def (R : Type*) [CommRing R] : PSeries R = pentagonalFalseTheta R := by rfl

@[simp, grind =] theorem coeff_PSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (PSeries R) =
      coeff d (∑ n ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))) := by
  exact coeff_pentagonalFalseTheta R d

@[simp, grind =] theorem constantCoeff_PSeries (R : Type*) [CommRing R] :
    constantCoeff (PSeries R) = 1 := by exact constantCoeff_pentagonalFalseTheta R

theorem map_PSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PSeries R) = PSeries S := by exact map_pentagonalFalseTheta φ

theorem hasSum_PSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)))
      (PSeries R) := by
  exact hasSum_pentagonalFalseTheta R

/-- Bivariate auxiliary series $G(z) := \sum_{n \ge 0} z^n (q^{n+1}; q)_\infty^2$. -/
noncomputable def GSeries {R : Type*} [CommRing R] (z : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    coeff d (∑ n ∈ Finset.range (d + 1), z ^ n * qPochInf ((X : R⟦X⟧) ^ (n + 1)) X ^ 2)

theorem GSeries_def {R : Type*} [CommRing R] (z : R⟦X⟧) :
    GSeries z = PowerSeries.mk fun d ↦
      coeff d (∑ n ∈ Finset.range (d + 1), z ^ n * qPochInf ((X : R⟦X⟧) ^ (n + 1)) X ^ 2) := by
  rfl

@[simp, grind =] theorem coeff_GSeries {R : Type*} [CommRing R] (z : R⟦X⟧) (d : ℕ) :
    coeff d (GSeries z) =
      coeff d (∑ n ∈ Finset.range (d + 1), z ^ n * qPochInf ((X : R⟦X⟧) ^ (n + 1)) X ^ 2) := by
  exact coeff_mk d _

theorem hasSum_GSeries {R : Type*} [CommRing R] [TopologicalSpace R] {z : R⟦X⟧}
    (hz : constantCoeff z = 0) :
    HasSum (fun n : ℕ ↦ z ^ n * qPochInf ((X : R⟦X⟧) ^ (n + 1)) X ^ 2) (GSeries z) := by
  exact hasSum_of_cutoff _ fun _ _ hn ↦ dvd_mul_of_dvd_left (dvd_X_pow_of_cc_zero hz hn) _

/-- Signed companion series $H(q) := \sum_{n \ge 0} q^n (q^{n+1}; q)_\infty^2 = G(q)$. -/
noncomputable def HSeries (R : Type*) [CommRing R] : R⟦X⟧ := GSeries (X : R⟦X⟧)

theorem HSeries_def (R : Type*) [CommRing R] : HSeries R = GSeries (X : R⟦X⟧) := by rfl

theorem GSeries_X_eq_HSeries (R : Type*) [CommRing R] : GSeries (X : R⟦X⟧) = HSeries R := by rfl

@[simp, grind =] theorem coeff_HSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (HSeries R) =
      coeff d (∑ n ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ n * qPochInf ((X : R⟦X⟧) ^ (n + 1)) X ^ 2) := by
  exact coeff_GSeries (X : R⟦X⟧) d

theorem hasSum_HSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ n * qPochInf ((X : R⟦X⟧) ^ (n + 1)) X ^ 2) (HSeries R) := by
  exact hasSum_GSeries constantCoeff_X

/-! ### Combinatorial Partition and Overpartition Families -/

/-- Overpartitions of `N` counted by $t_e(N)$ for $N \ge 1$: largest part even, only even parts
overlined, and odd parts distinct. -/
def teOverpartitions (N : ℕ) : Finset (Nat.Partition N × Finset ℕ) :=
  (Nat.Partition.overpartitions N).filter fun x ↦
    (∃ M ∈ x.1.parts.toFinset, Even M ∧ ∀ y ∈ x.1.parts.toFinset, y ≤ M) ∧
      (∀ y ∈ x.2, Even y) ∧ (∀ y ∈ x.1.parts.toFinset, Odd y → x.1.parts.count y ≤ 1)

@[simp, grind =] theorem mem_teOverpartitions {N : ℕ} {x : Nat.Partition N × Finset ℕ} :
    x ∈ teOverpartitions N ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        (∃ M ∈ x.1.parts, Even M ∧ ∀ y ∈ x.1.parts, y ≤ M) ∧
        (∀ y ∈ x.2, Even y) ∧
        (∀ y : ℕ, Odd y → x.1.parts.count y ≤ 1) := by
  simp only [teOverpartitions, Finset.mem_filter, Nat.Partition.mem_overpartitions,
    Multiset.mem_toFinset, and_congr_right_iff]
  intro _ _ _; constructor
  · intro h y hy
    by_cases hmem : y ∈ x.1.parts
    · exact h y hmem hy
    · rw [Multiset.count_eq_zero_of_notMem hmem]; omega
  · exact fun h y _ hy ↦ h y hy

/-- Overpartitions of `N` counted by $b_e(N)$: largest part even and non-overlined, only even
parts overlined, and odd parts distinct. -/
def beOverpartitions (N : ℕ) : Finset (Nat.Partition N × Finset ℕ) :=
  (Nat.Partition.overpartitions N).filter fun x ↦
    (∃ M ∈ x.1.parts.toFinset, Even M ∧ M ∉ x.2 ∧ ∀ y ∈ x.1.parts.toFinset, y ≤ M) ∧
      (∀ y ∈ x.2, Even y) ∧ (∀ y ∈ x.1.parts.toFinset, Odd y → x.1.parts.count y ≤ 1)

@[simp, grind =] theorem mem_beOverpartitions {N : ℕ} {x : Nat.Partition N × Finset ℕ} :
    x ∈ beOverpartitions N ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        (∃ M ∈ x.1.parts, Even M ∧ M ∉ x.2 ∧ ∀ y ∈ x.1.parts, y ≤ M) ∧
        (∀ y ∈ x.2, Even y) ∧
        (∀ y : ℕ, Odd y → x.1.parts.count y ≤ 1) := by
  simp only [beOverpartitions, Finset.mem_filter, Nat.Partition.mem_overpartitions,
    Multiset.mem_toFinset, and_congr_right_iff]
  intro _ _ _; constructor
  · intro h y hy
    by_cases hmem : y ∈ x.1.parts
    · exact h y hmem hy
    · rw [Multiset.count_eq_zero_of_notMem hmem]; omega
  · exact fun h y _ hy ↦ h y hy

/-- Number $b_e(N)$ of overpartitions in `beOverpartitions N`. -/
def beCount (N : ℕ) : ℕ := (beOverpartitions N).card

theorem beCount_def (N : ℕ) : beCount N = (beOverpartitions N).card := by rfl

theorem exists_missing_not_one_mod_four {N : ℕ} (p : Nat.Partition N) :
    ∃ m : ℕ, 1 ≤ m ∧ m % 4 ≠ 1 ∧ m ∉ p.parts := by
  refine ⟨4 * N + 3, by omega, by omega, fun hmem ↦ ?_⟩
  have hle : 4 * N + 3 ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
  rw [p.parts_sum] at hle; omega

/-- Smallest positive integer $m \not\equiv 1 \pmod 4$ absent from `p.parts`. -/
noncomputable def firstMissingCandidate {N : ℕ} (p : Nat.Partition N) : ℕ :=
  let _ : DecidablePred (fun m : ℕ ↦ 1 ≤ m ∧ m % 4 ≠ 1 ∧ m ∉ p.parts) := Classical.decPred _
  Nat.find (exists_missing_not_one_mod_four p)

/-- Ordinary partitions of `N` whose first missing candidate $m \not\equiv 1 \pmod 4$ satisfies
$m \equiv 3 \pmod 4$. -/
noncomputable def aePartitions (N : ℕ) : Finset (Nat.Partition N) :=
  Finset.univ.filter fun p ↦ firstMissingCandidate p % 4 = 3

/-- Number $a_e(N)$ of ordinary partitions in `aePartitions N`. -/
noncomputable def aeCount (N : ℕ) : ℕ := (aePartitions N).card

theorem aeCount_def (N : ℕ) : aeCount N = (aePartitions N).card := by rfl

@[simp, grind =] theorem mem_aePartitions_iff {N : ℕ} {p : Nat.Partition N} :
    p ∈ aePartitions N ↔
      ∃ n : ℕ, (∀ m : ℕ, 1 ≤ m → m < 4 * n + 3 → m % 4 ≠ 1 → m ∈ p.parts) ∧
        4 * n + 3 ∉ p.parts := by
  rw [aePartitions, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  let _ : DecidablePred (fun m : ℕ ↦ 1 ≤ m ∧ m % 4 ≠ 1 ∧ m ∉ p.parts) := Classical.decPred _
  change Nat.find (exists_missing_not_one_mod_four p) % 4 = 3 ↔ _
  set k := Nat.find (exists_missing_not_one_mod_four p) with hk_def
  have hspec : 1 ≤ k ∧ k % 4 ≠ 1 ∧ k ∉ p.parts := Nat.find_spec (exists_missing_not_one_mod_four p)
  constructor
  · intro hmod
    refine ⟨k / 4, fun m hm1 hmlt hm4 ↦ ?_, ?_⟩
    · by_contra hnot
      have hlt : m < k := by omega
      exact Nat.find_min (exists_missing_not_one_mod_four p) hlt ⟨hm1, hm4, hnot⟩
    · have heq : 4 * (k / 4) + 3 = k := by omega
      rw [heq]; exact hspec.2.2
  · rintro ⟨n, hprev, hmiss⟩
    have hle : k ≤ 4 * n + 3 :=
      Nat.find_min' (exists_missing_not_one_mod_four p) ⟨by omega, by omega, hmiss⟩
    have hge : 4 * n + 3 ≤ k := by
      by_contra hlt
      exact hspec.2.2 (hprev k hspec.1 (by omega) hspec.2.1)
    omega

/-- Strict partitions of `n` into exactly `k` distinct positive parts. -/
def pdPartitions (k n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter fun p ↦ p.parts.card = k

@[simp, grind =] theorem mem_pdPartitions {k n : ℕ} {p : Nat.Partition n} :
    p ∈ pdPartitions k n ↔ p ∈ Nat.Partition.distincts n ∧ p.parts.card = k := by
  exact Finset.mem_filter

/-- Number $p_d(k, n)$ of partitions of `n` into `k` distinct parts. -/
def pdCount (k n : ℕ) : ℕ := (pdPartitions k n).card

theorem pdCount_def (k n : ℕ) : pdCount k n = (pdPartitions k n).card := by rfl

private lemma card_parts_le {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have h1 : p.parts.card = (p.parts.map fun _ ↦ 1).sum := by simp
  have h2 : (p.parts.map fun _ ↦ 1).sum ≤ (p.parts.map id).sum :=
    Multiset.sum_map_le_sum_map _ _ fun a ha ↦ p.parts_pos ha
  rw [Multiset.map_id, p.parts_sum] at h2; omega

theorem pdCount_eq_zero_of_lt {k n : ℕ} (h : n < k) : pdCount k n = 0 := by
  rw [pdCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; rw [mem_pdPartitions] at hp
  have := card_parts_le p; omega

/-- Number $p_{\mathrm{odd}}(n) := \sum_{r \ge 0} p_d(2r + 1, n)$ of strict odd-length partitions
of `n`. -/
noncomputable def pOddCount (n : ℕ) : ℕ := ∑' r : ℕ, pdCount (2 * r + 1) n

theorem pOddCount_def (n : ℕ) : pOddCount n = ∑' r : ℕ, pdCount (2 * r + 1) n := by rfl

theorem pOddCount_eq_sum_range (n : ℕ) :
    pOddCount n = ∑ r ∈ Finset.range (n + 1), pdCount (2 * r + 1) n := by
  rw [pOddCount_def]
  exact tsum_eq_sum fun r hr ↦ pdCount_eq_zero_of_lt (by rw [Finset.mem_range] at hr; omega)

theorem pOddCount_eq_card_odd_distincts (n : ℕ) :
    pOddCount n = ((Nat.Partition.distincts n).filter fun p ↦ Odd p.parts.card).card := by
  rw [pOddCount_eq_sum_range]
  simp_rw [pdCount_def]
  rw [← Finset.card_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_pdPartitions, Finset.mem_filter]
    constructor
    · rintro ⟨r, _, hp, hcard⟩; exact ⟨hp, r, hcard⟩
    · rintro ⟨hp, r, hcard⟩
      have hle := card_parts_le p
      exact ⟨r, by omega, hp, hcard⟩
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂; rw [mem_pdPartitions] at hp₁ hp₂; omega

/-- Generating series $P_{\mathrm{odd}}(q) := \sum_{n \ge 0} p_{\mathrm{odd}}(n) q^n$. -/
noncomputable def PoddSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pOddCount n : R)

theorem PoddSeries_def (R : Type*) [CommRing R] :
    PoddSeries R = PowerSeries.mk fun n ↦ (pOddCount n : R) := by rfl

@[simp, grind =] theorem coeff_PoddSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (PoddSeries R) = (pOddCount n : R) := by exact coeff_mk n _

theorem map_PoddSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PoddSeries R) = PoddSeries S := by ext n; simp

theorem hasSum_PoddSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (pOddCount n : R⟦X⟧) * (X : R⟦X⟧) ^ n) (PoddSeries R) := by
  rw [PoddSeries_def]; simpa using hasSum_mk_coeff (fun n ↦ (pOddCount n : R))

/-- OEIS A344650 sequence $a(n)$: strict odd-length partitions of $2n$. -/
def a344650Count (n : ℕ) : ℕ :=
  ((Nat.Partition.distincts (2 * n)).filter fun p ↦ Odd p.parts.card).card

theorem a344650Count_def (n : ℕ) :
    a344650Count n = ((Nat.Partition.distincts (2 * n)).filter fun p ↦ Odd p.parts.card).card := by
  rfl

theorem a344650Count_eq_pOddCount (n : ℕ) : a344650Count n = pOddCount (2 * n) := by
  exact (pOddCount_eq_card_odd_distincts (2 * n)).symm

/-- Generating series $A(q) := \sum_{n \ge 0} a(n) q^n$ of OEIS A344650. -/
def ASeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (a344650Count n : R)

theorem ASeries_def (R : Type*) [CommRing R] :
    ASeries R = PowerSeries.mk fun n ↦ (a344650Count n : R) := by rfl

@[simp, grind =] theorem coeff_ASeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (ASeries R) = (a344650Count n : R) := by exact coeff_mk n _

theorem map_ASeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ASeries R) = ASeries S := by ext n; simp

theorem hasSum_ASeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (a344650Count n : R⟦X⟧) * (X : R⟦X⟧) ^ n) (ASeries R) := by
  rw [ASeries_def]; simpa using hasSum_mk_coeff (fun n ↦ (a344650Count n : R))

theorem ASeries_eq_dissect_PoddSeries (R : Type*) [CommRing R] :
    ASeries R = dissect 2 0 (PoddSeries R) := by
  ext n; rw [coeff_ASeries, coeff_dissect, add_zero, coeff_PoddSeries, a344650Count_eq_pOddCount]

end Papers.arxiv_2606_30208
