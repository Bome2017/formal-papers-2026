module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_15042.DirichletAlgebra

import Papers.arxiv_2604_15042.DirichletSeries

/-!
# Medium-Prime Inverse Euler-Factor Defects and Subset-Indexed Dirichlet Series

This module constructs single-prime inverse Euler-factor defect coefficients via iterated
exponent-monoid convolution and establishes a uniform subset-indexed multivariate Dirichlet-series
expansion for the normalized Euler product over medium-prime subsets $P \subseteq S$. Expressing
the product over $Q \in P.\mathrm{powerset}$ with $P$-independent Dirichlet coefficients $D(Q)$
avoids exchanging subset sums $\sum_{P \in S.\mathrm{powersetCard}(j)}$ with $P$-dependent
Dirichlet coefficients.

## Main declarations

- `Papers.arxiv_2604_15042.iterExpConv`, `Papers.arxiv_2604_15042.iterExpConv_def`,
  `Papers.arxiv_2604_15042.iterExpConv_zero`, `Papers.arxiv_2604_15042.iterExpConv_succ`:
  iterated exponent-monoid convolution on $(\mathbb{N}^K \times \mathbb{N}^K, +)$.
- `Papers.arxiv_2604_15042.invEulerDefectCoeff`,
  `Papers.arxiv_2604_15042.invEulerDefectCoeff_def`,
  `Papers.arxiv_2604_15042.invEulerDefectCoeff_props`: single-prime inverse Euler-factor defect
  coefficients expanding $E_{k_\ast, 1, p}(\vec{w}, \vec{w}')^{-1} - 1$ as an absolutely
  convergent local Dirichlet series with $L^1$ norm bounded by $6 K / p$.
- `Papers.arxiv_2604_15042.exists_dirichletSeries_normEuler_medium_subset`: uniform subset-indexed
  multivariate Dirichlet-series expansion for $\prod_{p > w} \widetilde{E}_{k_\ast, d_P, p}$ over
  medium-prime subsets $P \subseteq S$.

## Source correspondence

- `main__1_.tex` (v3), Subsections 6.2 and 6.4 (Lemmas
  `\label{lem:sieve-integral}` and `\label{lem:sieve-small-primes}`):
  `Papers.arxiv_2604_15042.iterExpConv`, `Papers.arxiv_2604_15042.invEulerDefectCoeff`,
  `Papers.arxiv_2604_15042.invEulerDefectCoeff_props`,
  `Papers.arxiv_2604_15042.exists_dirichletSeries_normEuler_medium_subset`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

/-! ### 1. Iterated Exponent Convolution and Inverse Euler-Factor Defect Coefficients -/

section InvEulerDefect

/-- Iterated exponent-monoid convolution on `(Fin K → ℕ) × (Fin K → ℕ)`: `0` maps to the point
mass at `(0, 0)`, and `n + 1` maps to `expConv f (iterExpConv f n)`. -/
noncomputable def iterExpConv {K : ℕ} (f : (Fin K → ℕ) × (Fin K → ℕ) → ℂ) :
    ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ
  | 0 => fun e ↦ if e = (fun _ ↦ 0, fun _ ↦ 0) then 1 else 0
  | n + 1 => expConv f (iterExpConv f n)

/-- Defining equation for `iterExpConv`. -/
lemma iterExpConv_def {K : ℕ} (f : (Fin K → ℕ) × (Fin K → ℕ) → ℂ) (n : ℕ) :
    iterExpConv f n =
      match n with
      | 0 => fun e ↦ if e = (fun _ ↦ 0, fun _ ↦ 0) then 1 else 0
      | m + 1 => expConv f (iterExpConv f m) := by cases n <;> rfl

@[simp, grind =]
lemma iterExpConv_zero {K : ℕ} (f : (Fin K → ℕ) × (Fin K → ℕ) → ℂ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    iterExpConv f 0 e = if e = (fun _ ↦ 0, fun _ ↦ 0) then 1 else 0 := rfl

@[simp, grind =]
lemma iterExpConv_succ {K : ℕ} (f : (Fin K → ℕ) × (Fin K → ℕ) → ℂ) (n : ℕ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    iterExpConv f (n + 1) e = expConv f (iterExpConv f n) e := rfl

/-- Single-prime inverse Euler-factor defect coefficient expanding
`(eulerLocalFactor K kStar 1 p w w')⁻¹ - 1` via the Neumann series of `delta0 - eulerLocalCoeff`
under exponent convolution. -/
noncomputable def invEulerDefectCoeff {K : ℕ} (kStar p : ℕ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  let A : (Fin K → ℕ) × (Fin K → ℕ) → ℂ := fun x ↦
    (if x = (fun _ ↦ 0, fun _ ↦ 0) then 1 else 0) - eulerLocalCoeff kStar 1 p x
  ∑' n : ℕ, iterExpConv A (n + 1) e

/-- Defining equation for `invEulerDefectCoeff`. -/
lemma invEulerDefectCoeff_def {K : ℕ} (kStar p : ℕ) (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    invEulerDefectCoeff kStar p e = ∑' n : ℕ, iterExpConv
      (fun x ↦ (if x = (fun _ ↦ 0, fun _ ↦ 0) then 1 else 0) - eulerLocalCoeff kStar 1 p x)
      (n + 1) e := rfl

private lemma pi_single_one_ne_zero {K : ℕ} (i : Fin K) :
    (Pi.single i 1 : Fin K → ℕ) ≠ fun _ ↦ 0 :=
  fun h ↦ by have := congrFun h i; simp at this

private lemma pi_single_one_inj {K : ℕ} {i j : Fin K}
    (h : (Pi.single i 1 : Fin K → ℕ) = Pi.single j 1) : i = j := by
  by_contra hij; have := congrFun h i; simp [Pi.single_eq_of_ne hij] at this

private lemma sum_elemExpFinset {K : ℕ} {α : Type*} [AddCommMonoid α]
    (g : (Fin K → ℕ) × (Fin K → ℕ) → α) :
    ∑ e ∈ elemExpFinset K, g e =
      g (fun _ ↦ 0, fun _ ↦ 0) + (∑ i : Fin K, g (Pi.single i 1, fun _ ↦ 0)) +
      (∑ i : Fin K, g (fun _ ↦ 0, Pi.single i 1)) +
      ∑ i : Fin K, g (Pi.single i 1, Pi.single i 1) := by
  let S0 : Finset ((Fin K → ℕ) × (Fin K → ℕ)) := {(fun _ ↦ 0, fun _ ↦ 0)}
  let S1 := (Finset.univ : Finset (Fin K)).image fun i ↦ (Pi.single i 1, (fun _ ↦ 0 : Fin K → ℕ))
  let S2 := (Finset.univ : Finset (Fin K)).image fun i ↦ ((fun _ ↦ 0 : Fin K → ℕ), Pi.single i 1)
  let S3 := (Finset.univ : Finset (Fin K)).image fun i ↦ (Pi.single i 1, Pi.single i 1)
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun e h0 h1 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨i, -, rfl⟩
    exact pi_single_one_ne_zero i (congrArg Prod.fst (Finset.mem_singleton.mp h0))
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun e h01 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨i, -, rfl⟩
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact pi_single_one_ne_zero i (congrArg Prod.snd (Finset.mem_singleton.mp h0))
    · rcases Finset.mem_image.mp h1 with ⟨_, -, hj⟩
      exact pi_single_one_ne_zero i (congrArg Prod.snd hj).symm
  have hd012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun e h012 h3 ↦ by
    rcases Finset.mem_image.mp h3 with ⟨i, -, rfl⟩
    rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact pi_single_one_ne_zero i (congrArg Prod.fst (Finset.mem_singleton.mp h0))
      · rcases Finset.mem_image.mp h1 with ⟨_, -, hj⟩
        exact pi_single_one_ne_zero i (congrArg Prod.snd hj).symm
    · rcases Finset.mem_image.mp h2 with ⟨_, -, hj⟩
      exact pi_single_one_ne_zero i (congrArg Prod.fst hj).symm
  rw [elemExpFinset_def]
  change ∑ e ∈ S0 ∪ S1 ∪ S2 ∪ S3, g e = _
  rw [Finset.sum_union hd012_3, Finset.sum_union hd01_2, Finset.sum_union hd01,
    Finset.sum_singleton,
    Finset.sum_image fun _ _ _ _ h ↦ pi_single_one_inj (congrArg Prod.fst h),
    Finset.sum_image fun _ _ _ _ h ↦ pi_single_one_inj (congrArg Prod.snd h),
    Finset.sum_image fun _ _ _ _ h ↦ pi_single_one_inj (congrArg Prod.fst h)]

private noncomputable def eulerDefectBase {K : ℕ} (kStar p : ℕ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  (if e = (fun _ ↦ 0, fun _ ↦ 0) then 1 else 0) - eulerLocalCoeff kStar 1 p e

private lemma eulerDefectBase_props {K kStar p : ℕ} (hp : p.Prime) :
    eulerDefectBase (K := K) kStar p (fun _ ↦ 0, fun _ ↦ 0) = 0 ∧
      Summable (fun e ↦ ‖eulerDefectBase (K := K) kStar p e‖) ∧
      (∑' e, ‖eulerDefectBase (K := K) kStar p e‖) = 3 * (K : ℝ) / (p : ℝ) ∧
      (∀ w w' : Fin K → ℂ,
        ∑' e, eulerDefectBase (K := K) kStar p e * dirichletMonomial w w' (expToNat p e) =
          1 - eulerLocalFactor K kStar 1 p w w') := by
  have hnd : ¬ p ∣ 1 := hp.not_dvd_one
  let z0 : (Fin K → ℕ) × (Fin K → ℕ) := (fun _ ↦ 0, fun _ ↦ 0)
  have hA0 : eulerDefectBase (K := K) kStar p z0 = 0 := by
    simp [eulerDefectBase, z0, eulerLocalCoeff_def, hnd]
  have hA_out : ∀ e ∉ elemExpFinset K, eulerDefectBase kStar p e = 0 := fun e he ↦ by
    have hne0 : e ≠ z0 := fun h ↦ he (by simp [elemExpFinset_def, h, z0])
    simp [eulerDefectBase, z0, hne0, eulerLocalCoeff_eq_zero_of_notMem kStar 1 p he]
  have hA_sum : Summable (fun e ↦ ‖eulerDefectBase (K := K) kStar p e‖) :=
    summable_of_ne_finset_zero (s := elemExpFinset K) fun e he ↦ by rw [hA_out e he, norm_zero]
  have hA_norm : ∑' e, ‖eulerDefectBase (K := K) kStar p e‖ = 3 * (K : ℝ) / (p : ℝ) := by
    rw [tsum_eq_sum (s := elemExpFinset K) fun e he ↦ by rw [hA_out e he, norm_zero],
      sum_elemExpFinset]
    have hA1 (i : Fin K) : ‖eulerDefectBase kStar p (Pi.single i 1, fun _ ↦ 0)‖ = (p : ℝ)⁻¹ := by
      have hne0 : ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) ≠ (fun _ ↦ 0, fun _ ↦ 0) :=
        fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
      have hex1 : ∃ j : Fin K, ((Pi.single i 1, fun _ ↦ 0) : (Fin K → ℕ) × (Fin K → ℕ)) =
          (Pi.single j 1, fun _ ↦ 0) := ⟨i, rfl⟩
      rw [show eulerDefectBase kStar p (Pi.single i 1, fun _ ↦ 0) = (p : ℂ)⁻¹ by
        simp only [eulerDefectBase, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right hne0,
          ite_eq_left hex1]; ring]; simp
    have hA2 (i : Fin K) : ‖eulerDefectBase kStar p (fun _ ↦ 0, Pi.single i 1)‖ = (p : ℝ)⁻¹ := by
      have hne0 : ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠ (fun _ ↦ 0, fun _ ↦ 0) :=
        fun h ↦ pi_single_one_ne_zero i (congrArg Prod.snd h)
      have hnex21 : ¬ ∃ j : Fin K, ((fun _ ↦ 0, Pi.single i 1) : (Fin K → ℕ) × (Fin K → ℕ)) =
          (Pi.single j 1, fun _ ↦ 0) :=
        fun ⟨j, hj⟩ ↦ pi_single_one_ne_zero j (congrArg Prod.fst hj).symm
      have hex2 : ∃ j : Fin K, ((fun _ ↦ 0, Pi.single i 1) : (Fin K → ℕ) × (Fin K → ℕ)) =
          (fun _ ↦ 0, Pi.single j 1) := ⟨i, rfl⟩
      rw [show eulerDefectBase kStar p (fun _ ↦ 0, Pi.single i 1) = (p : ℂ)⁻¹ by
        simp only [eulerDefectBase, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right hne0,
          ite_eq_right hnex21, ite_eq_left hex2]; ring]; simp
    have hA3 (i : Fin K) :
        ‖eulerDefectBase kStar p (Pi.single i 1, Pi.single i 1)‖ = (p : ℝ)⁻¹ := by
      have hne0 : ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠
          (fun _ ↦ 0, fun _ ↦ 0) := fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
      have hnex31 : ¬ ∃ j : Fin K, ((Pi.single i 1, Pi.single i 1) : (Fin K → ℕ) × (Fin K → ℕ)) =
          (Pi.single j 1, fun _ ↦ 0) :=
        fun ⟨_, hj⟩ ↦ pi_single_one_ne_zero i (congrArg Prod.snd hj)
      have hnex32 : ¬ ∃ j : Fin K, ((Pi.single i 1, Pi.single i 1) : (Fin K → ℕ) × (Fin K → ℕ)) =
          (fun _ ↦ 0, Pi.single j 1) :=
        fun ⟨_, hj⟩ ↦ pi_single_one_ne_zero i (congrArg Prod.fst hj)
      have hex3 : ∃ j : Fin K, ((Pi.single i 1, Pi.single i 1) : (Fin K → ℕ) × (Fin K → ℕ)) =
          (Pi.single j 1, Pi.single j 1) := ⟨i, rfl⟩
      rw [show eulerDefectBase kStar p (Pi.single i 1, Pi.single i 1) = -(p : ℂ)⁻¹ by
        simp only [eulerDefectBase, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right hne0,
          ite_eq_right hnex31, ite_eq_right hnex32, ite_eq_left hex3]; ring]; simp
    rw [show ‖eulerDefectBase (K := K) kStar p (fun _ ↦ 0, fun _ ↦ 0)‖ = 0 by rw [hA0, norm_zero]]
    simp only [zero_add, hA1, hA2, hA3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  refine ⟨hA0, hA_sum, hA_norm, fun w w' ↦ ?_⟩
  obtain ⟨_, _, he_ev⟩ := eulerLocalCoeff_props (K := K) (kStar := kStar) (dStar := 1) hp
  have hs_d0 : Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦
      (if e = z0 then (1 : ℂ) else 0) * dirichletMonomial w w' (expToNat p e)) :=
    summable_of_ne_finset_zero (s := {z0}) fun e he ↦ by simp [Finset.mem_singleton.not.mp he]
  have hs_eu : Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦
      eulerLocalCoeff kStar 1 p e * dirichletMonomial w w' (expToNat p e)) :=
    summable_of_ne_finset_zero (s := elemExpFinset K) fun e he ↦ by
      rw [eulerLocalCoeff_eq_zero_of_notMem kStar 1 p he, zero_mul]
  rw [show (∑' e, eulerDefectBase kStar p e * dirichletMonomial w w' (expToNat p e)) =
      ∑' e, ((if e = z0 then (1 : ℂ) else 0) * dirichletMonomial w w' (expToNat p e) -
        eulerLocalCoeff kStar 1 p e * dirichletMonomial w w' (expToNat p e)) from
    tsum_congr fun e ↦ by dsimp only [eulerDefectBase, z0]; ring]
  rw [hs_d0.tsum_sub hs_eu, tsum_eq_single z0 fun e he ↦ by simp [he], he_ev w w']
  simp [z0]

private lemma iterExpConv_props {K p : ℕ} (hp : p.Prime)
    {f : (Fin K → ℕ) × (Fin K → ℕ) → ℂ} (hf : Summable fun e ↦ ‖f e‖) :
    ∀ n : ℕ, Summable (fun e ↦ ‖iterExpConv f n e‖) ∧
      (∑' e, ‖iterExpConv f n e‖) ≤ (∑' e, ‖f e‖) ^ n ∧
      (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
        ∑' e, iterExpConv f n e * dirichletMonomial w w' (expToNat p e) =
          (∑' e, f e * dirichletMonomial w w' (expToNat p e)) ^ n)
  | 0 => by
    let z0 : (Fin K → ℕ) × (Fin K → ℕ) := (fun _ ↦ 0, fun _ ↦ 0)
    refine ⟨summable_of_ne_finset_zero (s := {z0}) fun e he ↦ by
        simp [iterExpConv_zero, z0, Finset.mem_singleton.not.mp he], ?_, fun w w' _ ↦ ?_⟩
    · rw [tsum_eq_single z0 fun e he ↦ by simp [iterExpConv_zero, z0, he]]
      simp [iterExpConv_zero, z0]
    · rw [tsum_eq_single z0 fun e he ↦ by simp [iterExpConv_zero, z0, he]]
      simp [iterExpConv_zero, z0]
  | n + 1 => by
    obtain ⟨hsn, hlen, hevn⟩ := iterExpConv_props hp hf n
    obtain ⟨hs_succ, hle_succ⟩ := expConv_summable_norm_and_le hf hsn
    refine ⟨hs_succ, hle_succ.trans ((mul_le_mul_of_nonneg_left hlen
      (tsum_nonneg fun _ ↦ norm_nonneg _)).trans_eq (pow_succ' _ n).symm), fun w w' hw ↦ ?_⟩
    simp_rw [iterExpConv_succ]; rw [expConv_tsum_eval hp hf hsn hw, hevn w w' hw, pow_succ']

private lemma iterExpConv_sum_summable_and_le {K : ℕ}
    {f : (Fin K → ℕ) × (Fin K → ℕ) → ℂ} (hf : Summable fun e ↦ ‖f e‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hfr : (∑' e, ‖f e‖) ≤ r) :
    Summable (fun ne : ℕ × ((Fin K → ℕ) × (Fin K → ℕ)) ↦ ‖iterExpConv f (ne.1 + 1) ne.2‖) ∧
      Summable (fun e ↦ ‖∑' n : ℕ, iterExpConv f (n + 1) e‖) ∧
      (∑' e, ‖∑' n : ℕ, iterExpConv f (n + 1) e‖) ≤ r * (1 - r)⁻¹ := by
  have hgeom : Summable (fun n : ℕ ↦ r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)
  have hn_le (n : ℕ) : (∑' e, ‖iterExpConv f (n + 1) e‖) ≤ r ^ (n + 1) :=
    ((iterExpConv_props Nat.prime_two hf (n + 1)).2.1).trans
      (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hfr (n + 1))
  have hprod : Summable (fun ne : ℕ × ((Fin K → ℕ) × (Fin K → ℕ)) ↦
      ‖iterExpConv f (ne.1 + 1) ne.2‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun n ↦ (iterExpConv_props Nat.prime_two hf (n + 1)).1,
        hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hn_le⟩
  have hpt (e : (Fin K → ℕ) × (Fin K → ℕ)) :
      ‖∑' n : ℕ, iterExpConv f (n + 1) e‖ ≤ ∑' n : ℕ, ‖iterExpConv f (n + 1) e‖ :=
    norm_tsum_le_tsum_norm (hprod.prod_symm.prod_factor e)
  have hs : Summable (fun e ↦ ‖∑' n : ℕ, iterExpConv f (n + 1) e‖) :=
    hprod.prod_symm.prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  refine ⟨hprod, hs, (hs.tsum_le_tsum hpt hprod.prod_symm.prod).trans ?_⟩
  rw [hprod.tsum_comm]
  refine ((hprod.prod).tsum_le_tsum hn_le hgeom).trans_eq ?_
  simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

/-- Zero-at-zero vanishing, `L^1` summability, `6 * K / p` norm bound, nonvanishing of the local
Euler factor, and Dirichlet-series evaluation identity `(eulerLocalFactor K kStar 1 p w w')⁻¹ - 1`
for `invEulerDefectCoeff` whenever `p` is prime, `1 ≤ K`, and `8 * K ≤ p`. -/
theorem invEulerDefectCoeff_props {K kStar p : ℕ} (hp : p.Prime)
    (hK1 : 1 ≤ K) (hKp : 8 * (K : ℝ) ≤ (p : ℝ)) :
    invEulerDefectCoeff (K := K) kStar p (fun _ ↦ 0, fun _ ↦ 0) = 0 ∧
      Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖invEulerDefectCoeff (K := K) kStar p e‖) ∧
      (∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖invEulerDefectCoeff (K := K) kStar p e‖) ≤
        6 * (K : ℝ) / (p : ℝ) ∧
      (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
        eulerLocalFactor K kStar 1 p w w' ≠ 0 ∧
          ∑' e : (Fin K → ℕ) × (Fin K → ℕ),
              invEulerDefectCoeff (K := K) kStar p e * dirichletMonomial w w' (expToNat p e) =
            (eulerLocalFactor K kStar 1 p w w')⁻¹ - 1) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  obtain ⟨hA0, hA_sum, hA_norm, hA_ev⟩ := eulerDefectBase_props (K := K) (kStar := kStar) hp
  have hinv_eq (e : (Fin K → ℕ) × (Fin K → ℕ)) : invEulerDefectCoeff kStar p e =
      ∑' n : ℕ, iterExpConv (eulerDefectBase kStar p) (n + 1) e := rfl
  let r : ℝ := 3 * (K : ℝ) / (p : ℝ)
  have hr_le : r ≤ 3 / 8 := by dsimp [r]; rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  have hr_lt : r < 1 := by linarith
  obtain ⟨hprod_sum, hinv_sum, hinv_r⟩ :=
    iterExpConv_sum_summable_and_le hA_sum (by positivity) hr_lt hA_norm.le
  have hzero : invEulerDefectCoeff (K := K) kStar p (fun _ ↦ 0, fun _ ↦ 0) = 0 := by
    rw [hinv_eq]; simp_rw [iterExpConv_succ, expConv_zero, hA0, zero_mul, tsum_zero]
  have hinv_le : (∑' e, ‖invEulerDefectCoeff (K := K) kStar p e‖) ≤ 6 * (K : ℝ) / (p : ℝ) := by
    calc (∑' e, ‖invEulerDefectCoeff (K := K) kStar p e‖)
        ≤ r * (1 - r)⁻¹ := hinv_r
      _ ≤ r * (8 / 5) := by gcongr; rw [inv_le_comm₀ (by linarith) (by positivity)]; linarith
      _ ≤ 6 * (K : ℝ) / (p : ℝ) := by
          dsimp [r]
          rw [show 3 * (K : ℝ) / (p : ℝ) * (8 / 5) = (24 / 5) * ((K : ℝ) / (p : ℝ)) by ring,
            show 6 * (K : ℝ) / (p : ℝ) = 6 * ((K : ℝ) / (p : ℝ)) by ring]
          nlinarith [div_pos (by linarith : (0 : ℝ) < K) hp0]
  refine ⟨hzero, hinv_sum, hinv_le, fun w w' hw ↦ ?_⟩
  let u : ℂ := 1 - eulerLocalFactor K kStar 1 p w w'
  have hbd (e) : ‖dirichletMonomial w w' (expToNat p e)‖ ≤ 1 :=
    norm_dirichletMonomial_expToNat_le_one hp.pos hw e
  have hu_norm : ‖u‖ ≤ r := by
    have hAe_norm : Summable (fun e ↦
        ‖eulerDefectBase (K := K) kStar p e * dirichletMonomial w w' (expToNat p e)‖) :=
      hA_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbd e)
    calc ‖u‖ = ‖∑' e, eulerDefectBase kStar p e * dirichletMonomial w w' (expToNat p e)‖ := by
          rw [hA_ev w w']
      _ ≤ ∑' e, ‖eulerDefectBase kStar p e‖ := (norm_tsum_le_tsum_norm hAe_norm).trans
          (hAe_norm.tsum_le_tsum (fun e ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbd e)) hA_sum)
      _ = r := hA_norm
  have hu_lt : ‖u‖ < 1 := hu_norm.trans_lt hr_lt
  have hE_ne : eulerLocalFactor K kStar 1 p w w' ≠ 0 := fun hE0 ↦ by
    have h1 : ‖u‖ = 1 := by simp [u, hE0]
    linarith
  refine ⟨hE_ne, ?_⟩
  have hprod_w_norm : Summable (fun ne : ℕ × ((Fin K → ℕ) × (Fin K → ℕ)) ↦
      ‖iterExpConv (eulerDefectBase (K := K) kStar p) (ne.1 + 1) ne.2 *
        dirichletMonomial w w' (expToNat p ne.2)‖) :=
    hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ne ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbd ne.2)
  rw [show (∑' e, invEulerDefectCoeff kStar p e * dirichletMonomial w w' (expToNat p e)) =
      ∑' e, ∑' n : ℕ, iterExpConv (eulerDefectBase kStar p) (n + 1) e *
        dirichletMonomial w w' (expToNat p e) from tsum_congr fun e ↦ by
    rw [hinv_eq]; exact ((hprod_sum.prod_symm.prod_factor e).of_norm.tsum_mul_right _).symm,
    hprod_w_norm.of_norm.tsum_comm]
  have hrhs_n (n : ℕ) : (∑' e, iterExpConv (eulerDefectBase kStar p) (n + 1) e *
      dirichletMonomial w w' (expToNat p e)) = u ^ (n + 1) := by
    rw [(iterExpConv_props hp hA_sum (n + 1)).2.2 w w' hw, hA_ev w w']
  simp_rw [hrhs_n, pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hu_lt,
    show 1 - u = eulerLocalFactor K kStar 1 p w w' by dsimp [u]; ring]
  dsimp [u]; rw [sub_mul, one_mul, mul_inv_cancel₀ hE_ne]

end InvEulerDefect

/-! ### 2. Uniform Subset-Indexed Dirichlet Series Expansion -/

section SubsetExpansion

private abbrev MediumSubIdx (K : ℕ) (Q : Finset ℕ) :=
  (Q → (Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ))

private def mediumMonomArg {K : ℕ} (Q : Finset ℕ) (idx : MediumSubIdx K Q) :
    (Fin K → ℕ) × (Fin K → ℕ) :=
  (fun i ↦ (∏ p : Q, p.1 ^ (idx.1 p).1 i) * idx.2.1 i,
   fun i ↦ (∏ p : Q, p.1 ^ (idx.1 p).2 i) * idx.2.2 i)

private lemma dirichletMonomial_mediumMonomArg {K : ℕ} (Q : Finset ℕ) (w w' : Fin K → ℂ)
    (idx : MediumSubIdx K Q) :
    dirichletMonomial w w' (mediumMonomArg Q idx) =
      (∏ p : Q, dirichletMonomial w w' (expToNat p.1 (idx.1 p))) *
        dirichletMonomial w w' idx.2 := by
  have hmul_mon (u v : (Fin K → ℕ) × (Fin K → ℕ)) :
      dirichletMonomial w w' (fun i ↦ u.1 i * v.1 i, fun i ↦ u.2 i * v.2 i) =
        dirichletMonomial w w' u * dirichletMonomial w w' v := by
    simp only [dirichletMonomial_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpow (a b : ℕ) (z : ℂ) : ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
      rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Complex.ofReal_natCast, Complex.ofReal_natCast]
    rw [hpow, hpow]; ring
  exact (hmul_mon (fun i ↦ ∏ p : Q, p.1 ^ (idx.1 p).1 i, fun i ↦ ∏ p : Q, p.1 ^ (idx.1 p).2 i)
    idx.2).trans (congrArg (· * _) (dirichletMonomial_primeProd w w' idx.1))

private lemma natPrime_dvd_finset_prod_iff {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ (∏ q ∈ P, q) ↔ p ∈ P := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert q t hqt ih =>
    rw [Finset.prod_insert hqt, hp.dvd_mul,
      ih (fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)), Finset.mem_insert]
    refine ⟨fun h ↦ h.imp_left fun hpq ↦ ?_, fun h ↦ h.imp_left fun hpq : p = q ↦ hpq ▸ dvd_rfl⟩
    rcases (hP q (Finset.mem_insert_self q t)).eq_one_or_self_of_dvd p hpq with h1 | rfl
    · exact absurd h1 hp.ne_one
    · rfl

/-- **Uniform subset-indexed Dirichlet-series expansion**: for any finite set `S` of primes
`p > w_cut` (with `1 ≤ K` and `8 * K ≤ w_cut`), there exists a family `D Q` of multivariate
Dirichlet-series coefficients depending only on `Q : Finset ℕ` (and **not** on the ambient
subset `P ⊆ S`) such that `∑' mm', ‖D Q mm'‖ ≤ (∏ p ∈ Q, 6 * K / p) * exp(150 * K^2 / w_cut)`
for every `Q ⊆ S`, and for every `P ⊆ S`, `∏'_{p > w_cut} normEulerLocalFactor K kStar d_P p`
factors as `(∏ p ∈ P, eulerLocalFactor K kStar d_P p) * ∑ Q ∈ P.powerset, ∑' mm', D Q mm' * ...`. -/
theorem exists_dirichletSeries_normEuler_medium_subset {K kStar : ℕ} {w_cut : ℝ}
    (hK1 : 1 ≤ K) (hKw : 8 * (K : ℝ) ≤ w_cut)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ w_cut < (p : ℝ)) :
    ∃ D : Finset ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ,
      (∀ Q ⊆ S, ∀ mm', D Q mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i) ∧
      (∀ Q ⊆ S, Summable (fun mm' ↦ ‖D Q mm'‖)) ∧
      (∀ Q ⊆ S, (∑' mm', ‖D Q mm'‖) ≤
        (∏ p ∈ Q, (6 * (K : ℝ) / (p : ℝ))) * Real.exp (150 * (K : ℝ) ^ 2 / w_cut)) ∧
      (∀ P ⊆ S, ∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
        ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)},
          normEulerLocalFactor K kStar (∏ q ∈ P, q) p.1 w w' =
          (∏ p ∈ P, eulerLocalFactor K kStar (∏ q ∈ P, q) p w w') *
            ∑ Q ∈ P.powerset, ∑' mm', D Q mm' *
              ∏ i : Fin K, (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)) := by
  obtain ⟨C₁, hC₁_pos, hC₁_one, hC₁_sum, hC₁_tail, hC₁_eval⟩ :=
    exists_dirichletSeries_normEuler_one (K := K) (kStar := kStar) hK1 hKw
  have hC₁_le : (∑' b, ‖C₁ b‖) ≤ Real.exp (150 * (K : ℝ) ^ 2 / w_cut) := by
    rw [hC₁_sum.tsum_eq_add_tsum_ite (fun _ ↦ 1, fun _ ↦ 1), hC₁_one, norm_one]; linarith
  let coeff (Q : Finset ℕ) (idx : MediumSubIdx K Q) : ℂ :=
    (∏ p : Q, invEulerDefectCoeff kStar p.1 (idx.1 p)) * C₁ idx.2
  let D (Q : Finset ℕ) (mm' : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
    ∑' idx : {idx : MediumSubIdx K Q // mediumMonomArg Q idx = mm'}, coeff Q idx.1
  have hQ_props {Q : Finset ℕ} (hQS : Q ⊆ S) :
      (∀ mm', D Q mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i) ∧ Summable (fun mm' ↦ ‖D Q mm'‖) ∧
      (∑' mm', ‖D Q mm'‖) ≤
        (∏ p ∈ Q, (6 * (K : ℝ) / (p : ℝ))) * Real.exp (150 * (K : ℝ) ^ 2 / w_cut) ∧
      (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
        ∑' mm', D Q mm' * dirichletMonomial w w' mm' =
          (∏ p ∈ Q, ((eulerLocalFactor K kStar 1 p w w')⁻¹ - 1)) *
            ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)},
              normEulerLocalFactor K kStar 1 p.1 w w') := by
    have hQp (p : ℕ) (hp : p ∈ Q) := hS p (hQS hp)
    have hmon_pos (idx : MediumSubIdx K Q) (hc : coeff Q idx ≠ 0) (i : Fin K) :
        1 ≤ (mediumMonomArg Q idx).1 i ∧ 1 ≤ (mediumMonomArg Q idx).2 i := by
      have hb_pos := hC₁_pos idx.2 (fun hb0 ↦ hc (by simp [coeff, hb0])) i
      exact ⟨Nat.mul_pos (Finset.prod_pos fun p : Q ↦ fun _ ↦ pow_pos (hQp p.1 p.2).1.pos _)
          hb_pos.1,
        Nat.mul_pos (Finset.prod_pos fun p : Q ↦ fun _ ↦ pow_pos (hQp p.1 p.2).1.pos _) hb_pos.2⟩
    have hsupp : ∀ mm', D Q mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i := fun mm' hne i ↦ by
      have hex : ∃ idx : {idx : MediumSubIdx K Q // mediumMonomArg Q idx = mm'},
          coeff Q idx.1 ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (by dsimp only [D]; simp [hall])
      rcases hex with ⟨⟨idx, rfl⟩, hc⟩; exact hmon_pos idx hc i
    obtain ⟨ha_norm, _⟩ := summable_and_tsum_finset_pi_prod Q
      (fun p e ↦ invEulerDefectCoeff (K := K) kStar p e)
      (fun p hp ↦ (invEulerDefectCoeff_props (hQp p hp).1 hK1 (hKw.trans (hQp p hp).2.le)).2.1)
    obtain ⟨_, ha_tsum⟩ := summable_and_tsum_finset_pi_prod Q
      (fun p e ↦ ‖invEulerDefectCoeff (K := K) kStar p e‖)
      (fun p hp ↦ (invEulerDefectCoeff_props (hQp p hp).1 hK1
        (hKw.trans (hQp p hp).2.le)).2.1.congr fun e ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
    have ha_le : (∑' a : Q → (Fin K → ℕ) × (Fin K → ℕ),
        ‖∏ p : Q, invEulerDefectCoeff kStar p.1 (a p)‖) ≤ ∏ p ∈ Q, (6 * (K : ℝ) / (p : ℝ)) := by
      rw [show (∑' a : Q → (Fin K → ℕ) × (Fin K → ℕ),
          ‖∏ p : Q, invEulerDefectCoeff kStar p.1 (a p)‖) =
          ∏ p ∈ Q, ∑' e, ‖invEulerDefectCoeff (K := K) kStar p e‖ by
        rw [← ha_tsum]; exact tsum_congr fun a ↦ norm_prod _ _]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun p hp ↦
        (invEulerDefectCoeff_props (hQp p hp).1 hK1 (hKw.trans (hQp p hp).2.le)).2.2.1
    have hcoeff_sum : Summable (fun idx : MediumSubIdx K Q ↦ ‖coeff Q idx‖) := by
      simpa only [coeff, norm_mul] using ha_norm.mul_of_nonneg hC₁_sum
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hcoeff_tsum_le : (∑' idx : MediumSubIdx K Q, ‖coeff Q idx‖) ≤
        (∏ p ∈ Q, (6 * (K : ℝ) / (p : ℝ))) * Real.exp (150 * (K : ℝ) ^ 2 / w_cut) := by
      rw [show (∑' idx : MediumSubIdx K Q, ‖coeff Q idx‖) =
          (∑' a : Q → (Fin K → ℕ) × (Fin K → ℕ),
            ‖∏ p : Q, invEulerDefectCoeff kStar p.1 (a p)‖) * (∑' b, ‖C₁ b‖) by
        simp_rw [coeff, norm_mul]
        exact (ha_norm.tsum_mul_tsum hC₁_sum
          (ha_norm.mul_of_nonneg hC₁_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))).symm]
      exact mul_le_mul ha_le hC₁_le (tsum_nonneg fun _ ↦ norm_nonneg _)
        (Finset.prod_nonneg fun p hp ↦ by have := (hQp p hp).1.pos; positivity)
    have hfib := hcoeff_sum.hasSum.tsum_fiberwise (mediumMonomArg Q)
    have hD_pt (mm' : (Fin K → ℕ) × (Fin K → ℕ)) :
        ‖D Q mm'‖ ≤ ∑' idx : mediumMonomArg Q ⁻¹' {mm'}, ‖coeff Q idx.1‖ :=
      norm_tsum_le_tsum_norm (hcoeff_sum.subtype _)
    have hD_sum : Summable (fun mm' ↦ ‖D Q mm'‖) :=
      hfib.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD_pt
    refine ⟨hsupp, hD_sum,
      (hD_sum.tsum_le_tsum hD_pt hfib.summable).trans (hfib.tsum_eq.trans_le hcoeff_tsum_le),
      fun w w' hw ↦ ?_⟩
    have hidx_w_norm : Summable (fun idx : MediumSubIdx K Q ↦
        ‖coeff Q idx * dirichletMonomial w w' (mediumMonomArg Q idx)‖) :=
      hcoeff_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun idx ↦ by
        by_cases hc : coeff Q idx = 0
        · simp [hc]
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_dirichletMonomial_le_one hw (hmon_pos idx hc))
    have hlhs_eq : (∑' mm', D Q mm' * dirichletMonomial w w' mm') =
        ∑' idx : MediumSubIdx K Q, coeff Q idx * dirichletMonomial w w' (mediumMonomArg Q idx) := by
      rw [← (hidx_w_norm.of_norm.hasSum.tsum_fiberwise (mediumMonomArg Q)).tsum_eq]
      refine tsum_congr fun mm' ↦ ?_
      rw [show D Q mm' * dirichletMonomial w w' mm' =
          ∑' idx : {idx : MediumSubIdx K Q // mediumMonomArg Q idx = mm'},
            coeff Q idx.1 * dirichletMonomial w w' mm' from
        (((hcoeff_sum.subtype _).of_norm).tsum_mul_right _).symm]
      exact tsum_congr fun idx ↦ by rw [idx.2]
    obtain ⟨ha_w_sum, ha_w_tsum⟩ := summable_and_tsum_finset_pi_prod Q
      (fun p e ↦ invEulerDefectCoeff kStar p e * dirichletMonomial w w' (expToNat p e))
      (fun p hp ↦ (invEulerDefectCoeff_props (hQp p hp).1 hK1
        (hKw.trans (hQp p hp).2.le)).2.1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦ by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_dirichletMonomial_expToNat_le_one (hQp p hp).1.pos hw e))
    have hb_w_sum : Summable (fun b ↦ ‖C₁ b * dirichletMonomial w w' b‖) :=
      hC₁_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun b ↦ by
        by_cases hb0 : C₁ b = 0
        · simp [hb0]
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_dirichletMonomial_le_one hw (hC₁_pos b hb0))
    rw [hlhs_eq, show (∑' idx : MediumSubIdx K Q,
        coeff Q idx * dirichletMonomial w w' (mediumMonomArg Q idx)) =
        ∑' idx : MediumSubIdx K Q, (∏ p : Q, invEulerDefectCoeff kStar p.1 (idx.1 p) *
            dirichletMonomial w w' (expToNat p.1 (idx.1 p))) *
          (C₁ idx.2 * dirichletMonomial w w' idx.2) from tsum_congr fun idx ↦ by
      rw [dirichletMonomial_mediumMonomArg, Finset.prod_mul_distrib]; dsimp only [coeff]; ring,
      ← tsum_mul_tsum_of_summable_norm ha_w_sum hb_w_sum, ha_w_tsum]
    congr 1
    · exact Finset.prod_congr rfl fun p hp ↦
        (invEulerDefectCoeff_props (hQp p hp).1 hK1 (hKw.trans (hQp p hp).2.le)).2.2.2 w w' hw |>.2
    · exact ((hC₁_eval w w' hw).trans (tsum_congr fun b ↦ by rw [← dirichletMonomial_def])).symm
  refine ⟨D, fun Q hQS ↦ (hQ_props hQS).1, fun Q hQS ↦ (hQ_props hQS).2.1,
    fun Q hQS ↦ (hQ_props hQS).2.2.1, fun P hPS w w' hw ↦ ?_⟩
  have hPp (p : ℕ) (hp : p ∈ P) := hS p (hPS hp)
  have hrhs_pow : (∑ Q ∈ P.powerset, ∑' mm', D Q mm' *
      ∏ i : Fin K, (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)) =
      (∏ p ∈ P, (eulerLocalFactor K kStar 1 p w w')⁻¹) *
        ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, normEulerLocalFactor K kStar 1 p.1 w w' := by
    rw [show (∑ Q ∈ P.powerset, ∑' mm', D Q mm' *
        ∏ i : Fin K, (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)) =
        ∑ Q ∈ P.powerset, ((∏ p ∈ Q, ((eulerLocalFactor K kStar 1 p w w')⁻¹ - 1)) *
          ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)},
            normEulerLocalFactor K kStar 1 p.1 w w') from
      Finset.sum_congr rfl fun Q hQ ↦ by
        simp_rw [← dirichletMonomial_def]
        exact (hQ_props (Finset.mem_powerset.mp hQ |>.trans hPS)).2.2.2 w w' hw,
      ← Finset.sum_mul, ← Finset.prod_one_add]
    exact congrArg (· * _) (Finset.prod_congr rfl fun p _ ↦ by ring)
  rw [hrhs_pow, ← mul_assoc, ← Finset.prod_mul_distrib]
  let P_sub : Finset {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} :=
    P.attach.map ⟨fun p ↦ ⟨p.1, hPp p.1 p.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _ = _)⟩
  have hmem_P (p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}) : p ∈ P_sub ↔ p.1 ∈ P := by
    simp only [P_sub, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨q, hqP, hqp⟩ ↦ (congrArg Subtype.val hqp : q = p.1) ▸ hqP,
      fun hpP ↦ ⟨p.1, hpP, rfl⟩⟩
  have hfin_prod : HasProd
      (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ if p.1 ∈ P then
          eulerLocalFactor K kStar (∏ q ∈ P, q) p.1 w w' * (eulerLocalFactor K kStar 1 p.1 w w')⁻¹
        else 1)
      (∏ p ∈ P, eulerLocalFactor K kStar (∏ q ∈ P, q) p w w' *
        (eulerLocalFactor K kStar 1 p w w')⁻¹) := by
    have h1 := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _) (s := P_sub)
      (f := fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ if p.1 ∈ P then
          eulerLocalFactor K kStar (∏ q ∈ P, q) p.1 w w' * (eulerLocalFactor K kStar 1 p.1 w w')⁻¹
        else 1) fun p hp ↦ ite_eq_right (mt (hmem_P p).mpr hp)
    have hval : (∏ p ∈ P_sub, if p.1 ∈ P then
          eulerLocalFactor K kStar (∏ q ∈ P, q) p.1 w w' * (eulerLocalFactor K kStar 1 p.1 w w')⁻¹
        else 1) = ∏ p ∈ P, eulerLocalFactor K kStar (∏ q ∈ P, q) p w w' *
          (eulerLocalFactor K kStar 1 p w w')⁻¹ := by
      rw [Finset.prod_map]
      have hattach := Finset.prod_attach P (fun p ↦ eulerLocalFactor K kStar (∏ q ∈ P, q) p w w' *
        (eulerLocalFactor K kStar 1 p w w')⁻¹)
      rw [← hattach]; exact Finset.prod_congr rfl fun p _ ↦ ite_eq_left p.2
    rwa [hval] at h1
  have hmult1 := multipliable_normEulerLocalFactor (kStar := kStar) hK1 hKw le_rfl (by simp) hw
  have hmul_hp : HasProd
      (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
        normEulerLocalFactor K kStar (∏ q ∈ P, q) p.1 w w')
      ((∏ p ∈ P, eulerLocalFactor K kStar (∏ q ∈ P, q) p w w' *
          (eulerLocalFactor K kStar 1 p w w')⁻¹) *
        ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, normEulerLocalFactor K kStar 1 p.1 w w') := by
    refine (hfin_prod.mul hmult1.hasProd).congr_fun fun p ↦ ?_
    by_cases hpP : p.1 ∈ P
    · rw [ite_eq_left hpP, normEulerLocalFactor_def, normEulerLocalFactor_def]
      have hE1_ne : eulerLocalFactor K kStar 1 p.1 w w' ≠ 0 :=
        (invEulerDefectCoeff_props p.2.1 hK1 (hKw.trans p.2.2.le)).2.2.2 w w' hw |>.1
      calc eulerLocalFactor K kStar (∏ q ∈ P, q) p.1 w w' * zetaLocalMultiplier p.1 w w'
          = eulerLocalFactor K kStar (∏ q ∈ P, q) p.1 w w' *
              ((eulerLocalFactor K kStar 1 p.1 w w')⁻¹ * eulerLocalFactor K kStar 1 p.1 w w') *
              zetaLocalMultiplier p.1 w w' := by rw [inv_mul_cancel₀ hE1_ne, mul_one]
        _ = eulerLocalFactor K kStar (∏ q ∈ P, q) p.1 w w' *
              (eulerLocalFactor K kStar 1 p.1 w w')⁻¹ *
              (eulerLocalFactor K kStar 1 p.1 w w' * zetaLocalMultiplier p.1 w w') := by ring
    · rw [ite_eq_right hpP, one_mul, normEulerLocalFactor_def, normEulerLocalFactor_def]
      have hndP : ¬ p.1 ∣ ∏ q ∈ P, q :=
        mt (natPrime_dvd_finset_prod_iff (fun q hq ↦ (hPp q hq).1) p.2.1).mp hpP
      rw [eulerLocalFactor_of_not_dvd hndP, eulerLocalFactor_of_not_dvd p.2.1.not_dvd_one]
  exact hmul_hp.tprod_eq

end SubsetExpansion

end Papers.arxiv_2604_15042
