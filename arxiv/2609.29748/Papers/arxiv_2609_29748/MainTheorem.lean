module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.PrimeCounting
public import Papers.arxiv_2609_29748.Defs

import PaperLib.NumberTheory.SmoothNumbers.Asymptotics
import Papers.arxiv_2609_29748.Estimates
import Papers.arxiv_2609_29748.StieltjesEstimate

/-!
# Main Smooth-Element Asymptotic Theorem and Smooth Proportion Corollary

This module formalizes Section 4 (`thm:main` and `cor:smooth-proportion`) of Giovanna De Lauri,
Dan Fretwell, and Jack Ye, *"On smooth elements in arithmetic semigroups"* (`arXiv:2609.29748`),
under standard Lean axioms.

## Main declarations

- `exists_abs_smoothCount_sub_le`, `smoothCount_sub_isBigO`: Theorem 4.1 uniform bound
  $|\Psi_G(x, y) - A_0 x^\delta \rho(\log x / \log y)| \le C x^\delta / \log x$ and `IsBigO` form
- `smoothCount_filter_neBot`: non-vacuity of the joint domain filter (`x → ∞, y ≥ 2, u ≤ U`)
- `exists_abs_smoothCount_div_elemCount_sub_dickmanRho_le`,
  `smoothCount_div_elemCount_sub_dickmanRho_isBigO`: Corollary 4.2 smooth-element proportion
  $\Psi_G(x, y) / N_G(x) = \rho(u) + O(1 / \log x)$

## Source correspondence

Corresponds to `arXiv:2609.29748` (Section 4):
- Theorem 4.1: `exists_abs_smoothCount_sub_le`, `smoothCount_sub_isBigO`,
  `smoothCount_filter_neBot`
- Corollary 4.2:
  `exists_abs_smoothCount_div_elemCount_sub_dickmanRho_le`,
  `smoothCount_div_elemCount_sub_dickmanRho_isBigO`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_29748

open Asymptotics Filter MeasureTheory NumberTheory Set
open scoped Topology

section MainTheorem

variable {G : Type*} [CommMonoid G]

private lemma rpow_eta_le_rpow_delta_div_log {x δ η : ℝ} (hx : 2 ≤ x) (hηδ : η < δ) :
    x ^ η ≤ (1 / (δ - η)) * (x ^ δ / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hα : 0 < δ - η := sub_pos.mpr hηδ
  have hlog_le : Real.log x ≤ (1 / (δ - η)) * x ^ (δ - η) := by
    have h1 : Real.log (x ^ (δ - η)) ≤ x ^ (δ - η) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans (by linarith)
    rw [Real.log_rpow hx_pos] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα, mul_comm]
    exact h1
  rw [← mul_div_assoc, le_div_iff₀ hlogx]
  calc x ^ η * Real.log x ≤ x ^ η * ((1 / (δ - η)) * x ^ (δ - η)) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hx_pos.le _)
    _ = (1 / (δ - η)) * (x ^ η * x ^ (δ - η)) := by ring
    _ = (1 / (δ - η)) * x ^ δ := by rw [← Real.rpow_add hx_pos]; congr 2; ring

/-! ### Base Range `0 < u ≤ 1` -/

private lemma smoothCount_rpow_inv_range_zero_one
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x u : ℝ, 2 ≤ x → 0 < u → u ≤ 1 →
      |(smoothCount A x (x ^ ((1 : ℝ) / u)) : ℝ) - A₀ * x ^ δ * dickmanRho u| ≤
        C * (x ^ δ / Real.log x) := by
  have ⟨_, _, _, hηδ, _⟩ := h
  obtain ⟨C_A, hCA0, hCA⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_elemCount_sub_le A h
  refine ⟨C_A / (δ - η) + 1, by positivity, fun x u hx hu0 hu1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hxy : x ≤ x ^ ((1 : ℝ) / u) := by
    have h1 : (1 : ℝ) ≤ (1 : ℝ) / u := one_le_div hu0 |>.mpr hu1
    exact (Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) h1)
  have hcount : smoothCount A x (x ^ ((1 : ℝ) / u)) = A.elemCount x :=
    smoothCount_eq_elemCount_of_le A hxy
  have hrho : dickmanRho u = 1 := dickmanRho_of_le_one hu1
  have hrpow_eta := rpow_eta_le_rpow_delta_div_log hx hηδ
  rw [hcount, hrho, mul_one]
  calc |(A.elemCount x : ℝ) - A₀ * x ^ δ|
      ≤ C_A * x ^ η := hCA x (by linarith)
    _ ≤ C_A * ((1 / (δ - η)) * (x ^ δ / Real.log x)) :=
        mul_le_mul_of_nonneg_left hrpow_eta hCA0
    _ = (C_A / (δ - η)) * (x ^ δ / Real.log x) := by ring
    _ ≤ (C_A / (δ - η) + 1) * (x ^ δ / Real.log x) := by
        have hnn : 0 ≤ x ^ δ / Real.log x := div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le
        nlinarith

/-! ### Base Range `1 < u ≤ 2` -/

/-- When $x \le y^2$, every element $g \in G$ with $|g| \le x$ that is not $y$-smooth has a unique
prime factor $p \in P$ with $|p| > y$, yielding
$N_G(x) = \Psi_G(x, y) + \sum_{y < |p| \le x} N_G(x / |p|)$. -/
private lemma elemCount_eq_smoothCount_add_sum_primeFinset (A : ArithmeticSemigroup G)
    {x y : ℝ} (hy : 1 ≤ y) (hxy2 : x ≤ y ^ 2) :
    (A.elemCount x : ℝ) = (smoothCount A x y : ℝ) +
      ∑ p ∈ (A.primeFinset x).filter (fun p ↦ y < A.norm p),
        (A.elemCount (x / A.norm p) : ℝ) := by
  classical
  let P_hi : Finset G := (A.primeFinset x).filter fun p ↦ y < A.norm p
  let fiber (p : G) : Finset G := (A.elemFinset x).filter fun g ↦ p ∣ g
  have hpart : A.elemFinset x \ smoothFinset A x y = P_hi.biUnion fiber := by
    ext g
    simp only [Finset.mem_sdiff, A.mem_elemFinset, mem_smoothFinset, Finset.mem_biUnion,
      P_hi, fiber, Finset.mem_filter, A.mem_primeFinset]
    refine ⟨fun ⟨hgx, hnot⟩ ↦ ?_, fun ⟨p, ⟨⟨hp, _⟩, hpy⟩, ⟨hgx, hpg⟩⟩ ↦ ?_⟩
    · have hnot_sm : ¬ IsSmooth A y g := fun hsm ↦ hnot ⟨hgx, hsm⟩
      rw [isSmooth_def] at hnot_sm
      push Not at hnot_sm
      obtain ⟨p, hp, hpg, hpy⟩ := hnot_sm hy
      obtain ⟨c, rfl⟩ := hpg
      have hc1 : 1 ≤ A.norm c := A.one_le_norm c
      have hp_le : A.norm p ≤ A.norm (p * c) := by
        rw [A.norm_mul]
        nlinarith [A.norm_pos p]
      exact ⟨p, ⟨⟨hp, hp_le.trans hgx⟩, hpy⟩, ⟨hgx, dvd_mul_right p c⟩⟩
    · refine ⟨hgx, fun ⟨_, hsm⟩ ↦ ?_⟩
      rw [isSmooth_def] at hsm
      linarith [hsm.2 p hp hpg]
  have hdisj : (P_hi : Set G).PairwiseDisjoint fiber := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (fiber p₁) (fiber p₂)
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    obtain ⟨hp₁_prime, hp₁_y⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂_prime, hp₂_y⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hgx, hp₁_g⟩ := Finset.mem_filter.mp hg₁
    obtain ⟨_, hp₂_g⟩ := Finset.mem_filter.mp hg₂
    obtain ⟨c, rfl⟩ := hp₁_g
    have hp₁_p : p₁ ∈ A.primes := (A.mem_primeFinset.mp hp₁_prime).1
    have hp₂_p : p₂ ∈ A.primes := (A.mem_primeFinset.mp hp₂_prime).1
    have hp₂_c : p₂ ∣ c := by
      rw [A.prime_dvd_iff_primeExponent_pos hp₂_p] at hp₂_g ⊢
      rw [A.primeExponent_mul, A.primeExponent_single hp₁_p ⟨p₂, hp₂_p⟩] at hp₂_g
      split_ifs at hp₂_g with hsub
      · exact absurd (congrArg Subtype.val hsub) hne
      · simpa using hp₂_g
    obtain ⟨d, rfl⟩ := hp₂_c
    have hprod_le : A.norm p₁ * A.norm p₂ ≤ x := by
      have hd1 : 1 ≤ A.norm d := A.one_le_norm d
      have h1 : A.norm p₁ * A.norm p₂ ≤ A.norm (p₁ * (p₂ * d)) := by
        rw [A.norm_mul, A.norm_mul]
        calc A.norm p₁ * A.norm p₂ = (A.norm p₁ * A.norm p₂) * 1 := by ring
          _ ≤ (A.norm p₁ * A.norm p₂) * A.norm d :=
              mul_le_mul_of_nonneg_left hd1 (mul_nonneg (A.norm_pos p₁).le (A.norm_pos p₂).le)
          _ = A.norm p₁ * (A.norm p₂ * A.norm d) := by ring
      exact h1.trans (A.mem_elemFinset.mp hgx)
    have hy0 : 0 ≤ y := by linarith
    nlinarith
  have hfiber_card : ∀ p ∈ P_hi, (fiber p).card = A.elemCount (x / A.norm p) := by
    intro p hp
    have hp_pos : 0 < A.norm p := A.norm_pos p
    rw [A.elemCount_def]
    refine (Finset.card_bij (fun b _ ↦ p * b) (fun b hb ↦ ?_)
      (fun b₁ _ b₂ _ h ↦ A.mul_left_cancel h) (fun g hg ↦ ?_)).symm
    · rw [Finset.mem_filter, A.mem_elemFinset]
      rw [A.mem_elemFinset, le_div_iff₀ hp_pos, mul_comm, ← A.norm_mul] at hb
      exact ⟨hb, dvd_mul_right p b⟩
    · rw [Finset.mem_filter, A.mem_elemFinset] at hg
      obtain ⟨hgx, ⟨b, rfl⟩⟩ := hg
      refine ⟨b, A.mem_elemFinset.mpr ?_, rfl⟩
      rw [le_div_iff₀ hp_pos, mul_comm, ← A.norm_mul]
      exact hgx
  have hcard_eq := Finset.card_sdiff_add_card_eq_card (smoothFinset_subset_elemFinset A x y)
  rw [hpart, Finset.card_biUnion hdisj] at hcard_eq
  have hsum_nat : (∑ p ∈ P_hi, (fiber p).card) =
      ∑ p ∈ P_hi, A.elemCount (x / A.norm p) :=
    Finset.sum_congr rfl hfiber_card
  rw [hsum_nat, ← A.elemCount_def, ← smoothCount_def] at hcard_eq
  have hcast : ((∑ p ∈ P_hi, A.elemCount (x / A.norm p)) + smoothCount A x y : ℝ) =
      (A.elemCount x : ℝ) := by exact_mod_cast hcard_eq
  push_cast at hcast
  linarith

private lemma smoothCount_rpow_inv_range_one_two
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x u : ℝ, 2 ≤ x → 1 < u → u ≤ 2 →
      2 ≤ x ^ ((1 : ℝ) / u) →
      |(smoothCount A x (x ^ ((1 : ℝ) / u)) : ℝ) - A₀ * x ^ δ * dickmanRho u| ≤
        C * (x ^ δ / Real.log x) := by
  classical
  have ⟨hA₀, hδ, _, hηδ, _⟩ := h
  obtain ⟨C_A, hCA0, hCA⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_elemCount_sub_le A h
  obtain ⟨C_w, hCw0, hCw⟩ := exists_weighted_primeSum_rpow_neg_le h
  obtain ⟨C_M, hCM0, hCM⟩ := h.exists_abs_primeSum_rpow_neg_sub_le
  let C : ℝ := C_A / (δ - η) + C_A * C_w + 3 * A₀ * C_M + 1
  refine ⟨C, by positivity, fun x u hx hu1 hu2 hy2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hu_pos : 0 < u := zero_lt_one.trans hu1
  let y : ℝ := x ^ ((1 : ℝ) / u)
  have hy_pos : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogy_eq : Real.log y = Real.log x / u := by
    dsimp [y]; rw [Real.log_rpow hx_pos]; ring
  have hxy2 : x ≤ y ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((1 : ℝ) / u) * 2 := by
      rw [one_div_mul_eq_div, one_le_div hu_pos]; exact hu2
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (((1 : ℝ) / u) * 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
      _ = y ^ 2 := by dsimp [y]; rw [Real.rpow_mul hx_pos.le, Real.rpow_two]
  have hy_lt_x : y < x := by
    have h1 : (1 : ℝ) / u < 1 := (div_lt_one hu_pos).mpr hu1
    calc y = x ^ ((1 : ℝ) / u) := rfl
      _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) h1
      _ = x := Real.rpow_one x
  have hdecomp := elemCount_eq_smoothCount_add_sum_primeFinset A (by linarith) hxy2
  let P_hi : Finset G := (A.primeFinset x).filter fun p ↦ y < A.norm p
  have hrpow_eta := rpow_eta_le_rpow_delta_div_log hx hηδ
  -- Evaluate ∑_{y < |p| ≤ x} |p|^{-δ} = log u + O(1 / log x)
  have hsub_fin : A.primeFinset y ⊆ A.primeFinset x := fun p hp ↦
    A.mem_primeFinset.mpr
      ⟨(A.mem_primeFinset.mp hp).1, (A.mem_primeFinset.mp hp).2.trans hy_lt_x.le⟩
  have hsdiff_eq : A.primeFinset x \ A.primeFinset y = P_hi := by
    ext p
    simp only [Finset.mem_sdiff, A.mem_primeFinset, P_hi, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_not_ge fun hle ↦ h2 ⟨h1.1, hle⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ not_lt_of_ge h.2 h2⟩⟩
  have hsum_delta_eq : (∑ p ∈ P_hi, (A.norm p) ^ (-δ)) =
      (∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) - (∑ p ∈ A.primeFinset y, (A.norm p) ^ (-δ)) := by
    rw [← hsdiff_eq, Finset.sum_sdiff_eq_sub hsub_fin]
  have hlog_diff : (Real.log (Real.log x) + A.mertensConstant δ) -
      (Real.log (Real.log y) + A.mertensConstant δ) = Real.log u := by
    have h1 : Real.log (Real.log y) = Real.log (Real.log x) - Real.log u := by
      rw [hlogy_eq, Real.log_div hlogx.ne' hu_pos.ne']
    linarith
  have hmert_err : |(∑ p ∈ P_hi, (A.norm p) ^ (-δ)) - Real.log u| ≤ 3 * C_M / Real.log x := by
    rw [hsum_delta_eq, ← hlog_diff]
    have hx_err := hCM x hx
    have hy_err := hCM y hy2
    have hy_err' : C_M / Real.log y ≤ 2 * C_M / Real.log x := by
      rw [hlogy_eq, div_div_eq_mul_div, mul_comm C_M u]
      gcongr
    have htri := abs_sub
      ((∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) - (Real.log (Real.log x) + A.mertensConstant δ))
      ((∑ p ∈ A.primeFinset y, (A.norm p) ^ (-δ)) - (Real.log (Real.log y) + A.mertensConstant δ))
    have hid : ((∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) -
        (∑ p ∈ A.primeFinset y, (A.norm p) ^ (-δ))) -
        ((Real.log (Real.log x) + A.mertensConstant δ) -
          (Real.log (Real.log y) + A.mertensConstant δ)) =
        ((∑ p ∈ A.primeFinset x, (A.norm p) ^ (-δ)) -
          (Real.log (Real.log x) + A.mertensConstant δ)) -
        ((∑ p ∈ A.primeFinset y, (A.norm p) ^ (-δ)) -
          (Real.log (Real.log y) + A.mertensConstant δ)) := by ring
    have h3 : C_M / Real.log x + 2 * C_M / Real.log x = 3 * C_M / Real.log x := by ring
    rw [hid]
    linarith
  -- Expand N_G(x / |p|) for each p ∈ P_hi
  have hsum_Np_err : |(∑ p ∈ P_hi, (A.elemCount (x / A.norm p) : ℝ)) -
      A₀ * x ^ δ * ∑ p ∈ P_hi, (A.norm p) ^ (-δ)| ≤
      C_A * C_w * (x ^ δ / Real.log x) := by
    have hrw : A₀ * x ^ δ * ∑ p ∈ P_hi, (A.norm p) ^ (-δ) =
        ∑ p ∈ P_hi, A₀ * (x / A.norm p) ^ δ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp_pos : 0 < A.norm p := A.norm_pos p
      rw [Real.div_rpow hx_pos.le hp_pos.le, Real.rpow_neg hp_pos.le]
      ring
    rw [hrw, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ P_hi, ((A.elemCount (x / A.norm p) : ℝ) - A₀ * (x / A.norm p) ^ δ)|
        ≤ ∑ p ∈ P_hi, |(A.elemCount (x / A.norm p) : ℝ) - A₀ * (x / A.norm p) ^ δ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P_hi, C_A * (x / A.norm p) ^ η := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pos : 0 < A.norm p := A.norm_pos p
          have hxp1 : 1 ≤ x / A.norm p :=
            (one_le_div hp_pos).mpr (A.mem_primeFinset.mp (Finset.mem_filter.mp hp).1).2
          exact hCA (x / A.norm p) hxp1
      _ = C_A * x ^ η * ∑ p ∈ P_hi, (A.norm p) ^ (-η) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hp_pos : 0 < A.norm p := A.norm_pos p
          rw [Real.div_rpow hx_pos.le hp_pos.le, Real.rpow_neg hp_pos.le]
          ring
      _ ≤ C_A * x ^ η * ∑ p ∈ A.primeFinset x, (A.norm p) ^ (-η) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Real.rpow_nonneg (A.norm_pos _).le _)
            (mul_nonneg hCA0 (Real.rpow_nonneg hx_pos.le _))
      _ ≤ C_A * x ^ η * (C_w * (x ^ (δ - η) / Real.log x)) :=
          mul_le_mul_of_nonneg_left (hCw x hx) (mul_nonneg hCA0 (Real.rpow_nonneg hx_pos.le _))
      _ = C_A * C_w * ((x ^ η * x ^ (δ - η)) / Real.log x) := by ring
      _ = C_A * C_w * (x ^ δ / Real.log x) := by
          rw [← Real.rpow_add hx_pos]; congr 3; ring
  have hrho : dickmanRho u = 1 - Real.log u := dickmanRho_eq_one_sub_log_of_Icc hu1.le hu2
  have hid : (smoothCount A x y : ℝ) - A₀ * x ^ δ * dickmanRho u =
      ((A.elemCount x : ℝ) - A₀ * x ^ δ) -
      ((∑ p ∈ P_hi, (A.elemCount (x / A.norm p) : ℝ)) -
        A₀ * x ^ δ * ∑ p ∈ P_hi, (A.norm p) ^ (-δ)) -
      A₀ * x ^ δ * ((∑ p ∈ P_hi, (A.norm p) ^ (-δ)) - Real.log u) := by
    rw [hrho]
    linarith [show (A.elemCount x : ℝ) = (smoothCount A x y : ℝ) +
      ∑ p ∈ P_hi, (A.elemCount (x / A.norm p) : ℝ) from hdecomp]
  have htri1 := abs_sub
    (((A.elemCount x : ℝ) - A₀ * x ^ δ) -
      ((∑ p ∈ P_hi, (A.elemCount (x / A.norm p) : ℝ)) -
        A₀ * x ^ δ * ∑ p ∈ P_hi, (A.norm p) ^ (-δ)))
    (A₀ * x ^ δ * ((∑ p ∈ P_hi, (A.norm p) ^ (-δ)) - Real.log u))
  have htri2 := abs_sub ((A.elemCount x : ℝ) - A₀ * x ^ δ)
    ((∑ p ∈ P_hi, (A.elemCount (x / A.norm p) : ℝ)) -
      A₀ * x ^ δ * ∑ p ∈ P_hi, (A.norm p) ^ (-δ))
  have hterm1 : |(A.elemCount x : ℝ) - A₀ * x ^ δ| ≤ (C_A / (δ - η)) * (x ^ δ / Real.log x) := by
    calc |(A.elemCount x : ℝ) - A₀ * x ^ δ| ≤ C_A * x ^ η := hCA x (by linarith)
      _ ≤ C_A * ((1 / (δ - η)) * (x ^ δ / Real.log x)) :=
          mul_le_mul_of_nonneg_left hrpow_eta hCA0
      _ = (C_A / (δ - η)) * (x ^ δ / Real.log x) := by ring
  have hterm3 : |A₀ * x ^ δ * ((∑ p ∈ P_hi, (A.norm p) ^ (-δ)) - Real.log u)| ≤
      (3 * A₀ * C_M) * (x ^ δ / Real.log x) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hA₀.le (Real.rpow_nonneg hx_pos.le _))]
    calc A₀ * x ^ δ * |(∑ p ∈ P_hi, (A.norm p) ^ (-δ)) - Real.log u|
        ≤ A₀ * x ^ δ * (3 * C_M / Real.log x) :=
          mul_le_mul_of_nonneg_left hmert_err (mul_nonneg hA₀.le (Real.rpow_nonneg hx_pos.le _))
      _ = (3 * A₀ * C_M) * (x ^ δ / Real.log x) := by ring
  have hnn : 0 ≤ x ^ δ / Real.log x := div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le
  dsimp only [y] at hid htri1 hterm3
  rw [hid]
  dsimp only [C]
  nlinarith

/-! ### Induction Step `N → N + 1` (`N ≥ 2`) -/

private lemma two_pow_pred_le_factorial : ∀ k : ℕ, 2 ≤ k → 2 ^ (k - 1) ≤ Nat.factorial k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by decide
  | k + 3, _ => by
      have ih := two_pow_pred_le_factorial (k + 2) (by omega)
      have hk3 : 2 ≤ k + 3 := by omega
      calc 2 ^ (k + 3 - 1) = 2 * 2 ^ (k + 2 - 1) := by
            have : k + 3 - 1 = (k + 2 - 1) + 1 := by omega
            rw [this, pow_succ']
        _ ≤ (k + 3) * Nat.factorial (k + 2) := Nat.mul_le_mul hk3 ih
        _ = Nat.factorial (k + 3) := (Nat.factorial_succ (k + 2)).symm

private lemma smoothCount_rpow_inv_inductive_step
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η)
    {N : ℕ} (hN : 2 ≤ N)
    (hIH : ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ x u : ℝ, X₀ ≤ x → 0 < u → u ≤ (N : ℝ) →
      2 ≤ x ^ ((1 : ℝ) / u) →
      |(smoothCount A x (x ^ ((1 : ℝ) / u)) : ℝ) - A₀ * x ^ δ * dickmanRho u| ≤
        C * (x ^ δ / Real.log x)) :
    ∃ C' X₀' : ℝ, 0 < C' ∧ 2 ≤ X₀' ∧ ∀ x u : ℝ, X₀' ≤ x → 0 < u → u ≤ ((N + 1 : ℕ) : ℝ) →
      2 ≤ x ^ ((1 : ℝ) / u) →
      |(smoothCount A x (x ^ ((1 : ℝ) / u)) : ℝ) - A₀ * x ^ δ * dickmanRho u| ≤
        C' * (x ^ δ / Real.log x) := by
  classical
  have ⟨hA₀, hδ, _, _, _⟩ := h
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨C_IH, X_IH, hCIH0, hXIH2, hIH_bound⟩ := hIH
  obtain ⟨C₀, hC₀0, hC₀⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_elemCount_le_mul_rpow A h
  obtain ⟨C_π, hCπ0, hCπ⟩ := h.exists_primeCount_le_mul_rpow_div_log
  obtain ⟨C_M, hCM0, hCM⟩ := h.exists_abs_primeSum_rpow_neg_sub_le
  obtain ⟨C_coll, hCcoll0, hCcoll⟩ := exists_tsum_primeMultiplicity_sq_mul_rpow_le h
  obtain ⟨C_st, hCst0, hCst⟩ := exists_abs_stieltjes_dickman_primeSum_sub_le h hN
  let C_mert : ℝ := Real.log (((N : ℝ) + 1) / (N : ℝ)) + 2 * C_M * ((N : ℝ) + 1)
  have hCmert0 : 0 ≤ C_mert := by
    have h1 : 1 ≤ ((N : ℝ) + 1) / (N : ℝ) := (one_le_div hN_pos).mpr (by linarith)
    have hlog := Real.log_nonneg h1
    dsimp [C_mert]; positivity
  let C_S1 : ℝ := 2 * C_IH * C_mert + A₀ * C_st
  let C_S2 : ℝ := 2 * C₀ * C_coll * ((N : ℝ) + 1)
  let C' : ℝ := C_IH + C_S1 + C_S2 + 1
  let X₀' : ℝ := max (X_IH ^ (2 * ((N : ℝ) + 1))) (Real.exp (C_π * ((N : ℝ) + 1) + 1))
  have hX₀'_ge_XIH : X_IH ≤ X₀' := by
    have hexp1 : (1 : ℝ) ≤ 2 * ((N : ℝ) + 1) := by linarith
    exact ((Real.rpow_one X_IH).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp1)).trans (le_max_left _ _)
  have hX₀'2 : 2 ≤ X₀' := hXIH2.trans hX₀'_ge_XIH
  refine ⟨C', X₀', by dsimp [C']; positivity, hX₀'2, fun x u hx hu0 hu_le hy2 ↦ ?_⟩
  push_cast at hu_le
  by_cases huN : u ≤ (N : ℝ)
  · exact (hIH_bound x u (hX₀'_ge_XIH.trans hx) hu0 huN hy2).trans (by
      have hx_pos : 0 < x := by linarith
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hnn : 0 ≤ x ^ δ / Real.log x := div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le
      have hS1_0 : 0 ≤ C_S1 := by dsimp [C_S1]; positivity
      have hS2_0 : 0 ≤ C_S2 := by dsimp [C_S2]; positivity
      have hle : C_IH ≤ C' := by dsimp [C']; linarith
      exact mul_le_mul_of_nonneg_right hle hnn)
  · push Not at huN
    -- Now N < u ≤ N + 1
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    let y₁ : ℝ := x ^ ((1 : ℝ) / (N : ℝ))
    let y₂ : ℝ := x ^ ((1 : ℝ) / u)
    have hy₂_ge_XIH2 : X_IH ^ 2 ≤ y₂ := by
      have hexp : 1 / ((N : ℝ) + 1) ≤ 1 / u := one_div_le_one_div_of_le hu0 hu_le
      have h1 : x ^ (1 / ((N : ℝ) + 1)) ≤ y₂ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      have h2 : (X_IH ^ (2 * ((N : ℝ) + 1))) ^ (1 / ((N : ℝ) + 1)) ≤ x ^ (1 / ((N : ℝ) + 1)) :=
        Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hx) (by positivity)
      rw [← Real.rpow_mul (by linarith)] at h2
      have hNp1_ne : (N : ℝ) + 1 ≠ 0 := by linarith
      have hmul : 2 * ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) = 2 := by field_simp [hNp1_ne]
      rw [hmul, Real.rpow_two] at h2
      exact h2.trans h1
    have hy₂_ge_4 : 4 ≤ y₂ := (by nlinarith : (4 : ℝ) ≤ X_IH ^ 2).trans hy₂_ge_XIH2
    have hy₂_ge_2 : 2 ≤ y₂ := by linarith
    have hy₂_lt_y₁ : y₂ < y₁ :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (one_div_lt_one_div_of_lt hN_pos huN)
    have hy₁_ge_2 : 2 ≤ y₁ := hy₂_ge_2.trans hy₂_lt_y₁.le
    have hx_ge_pow : (2 : ℝ) ^ ((N : ℝ) + 1) ≤ x := by
      have h1 : (2 : ℝ) ^ ((N : ℝ) + 1) ≤ X_IH ^ (2 * ((N : ℝ) + 1)) := by
        calc (2 : ℝ) ^ ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * ((N : ℝ) + 1)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ ≤ X_IH ^ (2 * ((N : ℝ) + 1)) :=
              Real.rpow_le_rpow zero_le_two hXIH2 (by positivity)
      exact h1.trans ((le_max_left _ _).trans hx)
    -- Subtract lem:ie at y₁ and y₂
    have hie1 :=
      smoothCount_eq_one_add_sum_primeNormFinset A (by linarith : 1 ≤ x) (by linarith : 1 ≤ y₁)
    have hie2 :=
      smoothCount_eq_one_add_sum_primeNormFinset A (by linarith : 1 ≤ x) (by linarith : 1 ≤ y₂)
    let T_mid : Finset ℝ := (A.primeNormFinset y₁).filter fun t ↦ y₂ < t
    have hsub_norms : A.primeNormFinset y₂ ⊆ A.primeNormFinset y₁ := by
      intro t ht
      obtain ⟨p, hp, hpy₂, rfl⟩ := A.mem_primeNormFinset.mp ht
      exact A.mem_primeNormFinset.mpr ⟨p, hp, hpy₂.trans hy₂_lt_y₁.le, rfl⟩
    have hsdiff_norms : A.primeNormFinset y₁ \ A.primeNormFinset y₂ = T_mid := by
      ext t
      simp only [Finset.mem_sdiff, A.mem_primeNormFinset, T_mid, Finset.mem_filter]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_not_ge fun hle ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      · obtain ⟨p, hp, _, rfl⟩ := h1
        exact h2 ⟨p, hp, hle, rfl⟩
      · rintro ⟨p, _, hle, rfl⟩
        exact not_lt_of_ge hle h2
    have hdiff_ie : (smoothCount A x y₁ : ℝ) - (smoothCount A x y₂ : ℝ) =
        ∑ t ∈ T_mid, ∑ k ∈ Finset.Icc 1 (A.primeMultiplicity t),
          (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
            (smoothCount A (x / t ^ k) t : ℝ) := by
      rw [hie1, hie2]
      have h1 :
          (1 + ∑ t ∈ A.primeNormFinset y₁, ∑ k ∈ Finset.Icc 1 (A.primeMultiplicity t),
            (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
              (smoothCount A (x / t ^ k) t : ℝ)) -
          (1 + ∑ t ∈ A.primeNormFinset y₂, ∑ k ∈ Finset.Icc 1 (A.primeMultiplicity t),
            (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
              (smoothCount A (x / t ^ k) t : ℝ)) =
          (∑ t ∈ A.primeNormFinset y₁, ∑ k ∈ Finset.Icc 1 (A.primeMultiplicity t),
            (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
              (smoothCount A (x / t ^ k) t : ℝ)) -
          (∑ t ∈ A.primeNormFinset y₂, ∑ k ∈ Finset.Icc 1 (A.primeMultiplicity t),
            (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
              (smoothCount A (x / t ^ k) t : ℝ)) := by
        simp only [add_sub_add_left_eq_sub]
      rw [h1, ← Finset.sum_sdiff_eq_sub hsub_norms, hsdiff_norms]
    let S₁ : ℝ := ∑ p ∈ A.primeFinset y₁ with y₂ < A.norm p,
      (smoothCount A (x / A.norm p) (A.norm p) : ℝ)
    let S₂ : ℝ := ∑ t ∈ T_mid, ∑ k ∈ Finset.Icc 2 (A.primeMultiplicity t),
      (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
        (smoothCount A (x / t ^ k) t : ℝ)
    have hS1_eq :
        (∑ t ∈ T_mid, (A.primeMultiplicity t : ℝ) * (smoothCount A (x / t) t : ℝ)) = S₁ := by
      have hbiU : (A.primeFinset y₁).filter (fun p ↦ y₂ < A.norm p) =
          T_mid.biUnion A.primeNormFiber := by
        ext p
        simp only [Finset.mem_filter, A.mem_primeFinset, Finset.mem_biUnion, T_mid,
          A.mem_primeNormFinset, A.mem_primeNormFiber]
        exact ⟨fun ⟨⟨hp, hpy₁⟩, hpy₂⟩ ↦ ⟨A.norm p, ⟨⟨p, hp, hpy₁, rfl⟩, hpy₂⟩, hp, rfl⟩,
          fun ⟨_, ⟨⟨_, _, hpy₁, hpeq'⟩, hpy₂⟩, hp, hpeq⟩ ↦
            ⟨⟨hp, hpeq ▸ hpeq'.symm ▸ hpy₁⟩, hpeq ▸ hpy₂⟩⟩
      have hdisj_T : (T_mid : Set ℝ).PairwiseDisjoint A.primeNormFiber := by
        intro t₁ _ t₂ _ hne
        change Disjoint (A.primeNormFiber t₁) (A.primeNormFiber t₂)
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((A.mem_primeNormFiber.mp hp1).2.symm.trans (A.mem_primeNormFiber.mp hp2).2)
      dsimp [S₁]
      rw [hbiU, Finset.sum_biUnion hdisj_T]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∀ p ∈ A.primeNormFiber t,
          (smoothCount A (x / A.norm p) (A.norm p) : ℝ) = (smoothCount A (x / t) t : ℝ) := by
        intro p hp; rw [(A.mem_primeNormFiber.mp hp).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rfl
    have hsplit_S : (smoothCount A x y₁ : ℝ) - (smoothCount A x y₂ : ℝ) = S₁ + S₂ := by
      rw [hdiff_ie, ← hS1_eq]
      dsimp [S₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hd_pos : 1 ≤ A.primeMultiplicity t :=
        A.one_le_primeMultiplicity_of_mem_primeNormFinset (Finset.mem_filter.mp ht).1
      have hIcc_ins : Finset.Icc 1 (A.primeMultiplicity t) =
          insert 1 (Finset.Icc 2 (A.primeMultiplicity t)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_ins, Finset.sum_insert (by simp)]
      simp [Nat.choose_one_right, pow_one]
    -- Step A: Bound |S₂| ≤ C_S2 * (x^δ / log x)
    have hlogx_ge : C_π * ((N : ℝ) + 1) + 1 ≤ Real.log x := by
      have h1 : Real.exp (C_π * ((N : ℝ) + 1) + 1) ≤ x := (le_max_right _ _).trans hx
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hS2_bound : |S₂| ≤ C_S2 * (x ^ δ / Real.log x) := by
      have hpsi_bound : ∀ t : ℝ, 1 ≤ t → ∀ k : ℕ,
          (smoothCount A (x / t ^ k) t : ℝ) ≤ C₀ * x ^ δ * t ^ (-((k : ℝ) * δ)) := by
        intro t ht1 k
        have ht_pos : 0 < t := zero_lt_one.trans_le ht1
        by_cases hxt : x / t ^ k < 1
        · rw [smoothCount_eq_zero_of_lt_one A hxt, Nat.cast_zero]
          positivity
        · push Not at hxt
          calc (smoothCount A (x / t ^ k) t : ℝ)
              ≤ (A.elemCount (x / t ^ k) : ℝ) := smoothCount_cast_le_elemCount A _ _
            _ ≤ C₀ * (x / t ^ k) ^ δ := hC₀ (x / t ^ k) hxt
            _ = C₀ * x ^ δ * t ^ (-((k : ℝ) * δ)) := by
                rw [Real.div_rpow hx_pos.le (pow_nonneg ht_pos.le _),
                  ← Real.rpow_natCast t k, ← Real.rpow_mul ht_pos.le,
                  Real.rpow_neg ht_pos.le]
                ring
      have hinner : ∀ t ∈ T_mid,
          |∑ k ∈ Finset.Icc 2 (A.primeMultiplicity t),
            (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
              (smoothCount A (x / t ^ k) t : ℝ)| ≤
          2 * C₀ * x ^ δ * ((A.primeMultiplicity t : ℝ) ^ 2 * t ^ (-(2 * δ))) := by
        intro t ht
        have ht_mem := Finset.mem_filter.mp ht
        have ht_gt_y₂ : y₂ < t := ht_mem.2
        have ht2 : 2 ≤ t := hy₂_ge_2.trans ht_gt_y₂.le
        have ht_pos : 0 < t := by linarith
        have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
        let r : ℝ := (A.primeMultiplicity t : ℝ) * t ^ (-δ)
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r ≤ 1 := by
          have hd_le : (A.primeMultiplicity t : ℝ) ≤ (A.primeCount t : ℝ) := by
            have hcard : (A.primeNormFiber t).card ≤ (A.primeFinset t).card :=
              Finset.card_le_card fun p hp ↦
                A.mem_primeFinset.mpr
                  ⟨(A.mem_primeNormFiber.mp hp).1, (A.mem_primeNormFiber.mp hp).2.le⟩
            exact_mod_cast hcard
          have hlogt_ge : Real.log x / ((N : ℝ) + 1) ≤ Real.log t := by
            have h1 : Real.log y₂ ≤ Real.log t := Real.log_le_log (by linarith) ht_gt_y₂.le
            have h2 : Real.log y₂ = Real.log x / u := by
              dsimp [y₂]; rw [Real.log_rpow hx_pos]; ring
            rw [h2] at h1
            exact (div_le_div_of_nonneg_left hlogx.le hu0 hu_le).trans h1
          calc r ≤ (A.primeCount t : ℝ) * t ^ (-δ) :=
                mul_le_mul_of_nonneg_right hd_le (Real.rpow_nonneg ht_pos.le _)
            _ ≤ (C_π * (t ^ δ / Real.log t)) * t ^ (-δ) :=
                mul_le_mul_of_nonneg_right (hCπ t ht2) (Real.rpow_nonneg ht_pos.le _)
            _ = (C_π / Real.log t) * (t ^ δ * t ^ (-δ)) := by ring
            _ = C_π / Real.log t := by
                rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one]
            _ ≤ C_π / (Real.log x / ((N : ℝ) + 1)) :=
                div_le_div_of_nonneg_left hCπ0.le (div_pos hlogx (by linarith)) hlogt_ge
            _ = C_π * ((N : ℝ) + 1) / Real.log x := by
                field_simp [hlogx.ne', (by linarith : (N : ℝ) + 1 ≠ 0)]
            _ ≤ 1 := (div_le_one hlogx).mpr (by linarith)
        calc |∑ k ∈ Finset.Icc 2 (A.primeMultiplicity t),
              (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
                (smoothCount A (x / t ^ k) t : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 2 (A.primeMultiplicity t),
                |(-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
                  (smoothCount A (x / t ^ k) t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 2 (A.primeMultiplicity t),
                C₀ * x ^ δ * (r ^ 2 * ((1 / 2 : ℝ) ^ (k - 1))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                Nat.abs_cast, abs_of_nonneg (Nat.cast_nonneg _)]
              have hch : (Nat.choose (A.primeMultiplicity t) k : ℝ) ≤
                  (A.primeMultiplicity t : ℝ) ^ k / (Nat.factorial k : ℝ) := by
                rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm]
                have h1 : Nat.factorial k * Nat.choose (A.primeMultiplicity t) k ≤
                    (A.primeMultiplicity t) ^ k := by
                  rw [← Nat.descFactorial_eq_factorial_mul_choose]
                  exact Nat.descFactorial_le_pow _ _
                exact_mod_cast h1
              have hfact : (2 : ℝ) ^ (k - 1) ≤ (Nat.factorial k : ℝ) := by
                exact_mod_cast two_pow_pred_le_factorial k hk2
              have hrk : r ^ k ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 hk2
              have hterm_le : (Nat.choose (A.primeMultiplicity t) k : ℝ) * t ^ (-((k : ℝ) * δ)) ≤
                  r ^ 2 * ((1 / 2 : ℝ) ^ (k - 1)) := by
                calc (Nat.choose (A.primeMultiplicity t) k : ℝ) * t ^ (-((k : ℝ) * δ))
                    ≤ ((A.primeMultiplicity t : ℝ) ^ k / (Nat.factorial k : ℝ)) *
                        t ^ (-((k : ℝ) * δ)) :=
                      mul_le_mul_of_nonneg_right hch (Real.rpow_nonneg ht_pos.le _)
                  _ = r ^ k * (1 / (Nat.factorial k : ℝ)) := by
                      dsimp [r]
                      rw [mul_pow, ← Real.rpow_natCast (t ^ (-δ)) k, ← Real.rpow_mul ht_pos.le]
                      ring
                  _ ≤ r ^ 2 * (1 / (2 : ℝ) ^ (k - 1)) :=
                      mul_le_mul hrk (one_div_le_one_div_of_le (by positivity) hfact)
                        (by positivity) (sq_nonneg r)
                  _ = r ^ 2 * ((1 / 2 : ℝ) ^ (k - 1)) := by rw [one_div_pow]
              calc (Nat.choose (A.primeMultiplicity t) k : ℝ) *
                    (smoothCount A (x / t ^ k) t : ℝ)
                  ≤ (Nat.choose (A.primeMultiplicity t) k : ℝ) *
                      (C₀ * x ^ δ * t ^ (-((k : ℝ) * δ))) :=
                    mul_le_mul_of_nonneg_left (hpsi_bound t (by linarith) k) (Nat.cast_nonneg _)
                _ = C₀ * x ^ δ * ((Nat.choose (A.primeMultiplicity t) k : ℝ) *
                      t ^ (-((k : ℝ) * δ))) := by ring
                _ ≤ C₀ * x ^ δ * (r ^ 2 * ((1 / 2 : ℝ) ^ (k - 1))) :=
                    mul_le_mul_of_nonneg_left hterm_le (by positivity)
          _ = C₀ * x ^ δ * r ^ 2 *
                ∑ k ∈ Finset.Icc 2 (A.primeMultiplicity t), (1 / 2 : ℝ) ^ (k - 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ C₀ * x ^ δ * r ^ 2 * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have himg : (∑ k ∈ Finset.Icc 2 (A.primeMultiplicity t), (1 / 2 : ℝ) ^ (k - 1)) =
                  ∑ j ∈ (Finset.Icc 2 (A.primeMultiplicity t)).image (· - 1), (1 / 2 : ℝ) ^ j := by
                refine (Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_).symm
                simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
                omega
              rw [himg]
              have hsub_geom :
                  (∑ j ∈ (Finset.Icc 2 (A.primeMultiplicity t)).image (· - 1), (1 / 2 : ℝ) ^ j) ≤
                  ∑ j ∈ Finset.range (A.primeMultiplicity t + 1), (1 / 2 : ℝ) ^ j := by
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
                simp only [Finset.mem_Icc] at hk
                exact Finset.mem_range.mpr (by omega)
              exact hsub_geom.trans ((sum_geometric_two_le _).trans (by norm_num))
          _ = 2 * C₀ * x ^ δ * ((A.primeMultiplicity t : ℝ) ^ 2 * t ^ (-(2 * δ))) := by
              dsimp [r]
              rw [mul_pow, ← Real.rpow_natCast (t ^ (-δ)) 2, ← Real.rpow_mul ht_pos.le]
              ring
      let SubT := {t : ℝ // ∃ p ∈ A.primes, A.norm p = t ∧ y₂ < t}
      obtain ⟨hsumm_coll, htsum_coll⟩ := hCcoll y₂ hy₂_ge_2
      have hsum_Tmid : (∑ t ∈ T_mid, (A.primeMultiplicity t : ℝ) ^ 2 * t ^ (-(2 * δ))) ≤
          ∑' t : SubT, (A.primeMultiplicity t.1 : ℝ) ^ 2 * t.1 ^ (-(2 * δ)) := by
        let f_inj : T_mid → SubT := fun t ↦
          ⟨t.1, by
            obtain ⟨p, hp, _, hpeq⟩ := A.mem_primeNormFinset.mp (Finset.mem_filter.mp t.2).1
            exact ⟨p, hp, hpeq, (Finset.mem_filter.mp t.2).2⟩⟩
        have hinj : Function.Injective f_inj := fun a b hab ↦
          Subtype.ext (show a.1 = b.1 from congrArg (Subtype.val : SubT → ℝ) hab)
        let s_sub : Finset SubT := T_mid.attach.map ⟨f_inj, hinj⟩
        have hsum_eq : (∑ t ∈ T_mid, (A.primeMultiplicity t : ℝ) ^ 2 * t ^ (-(2 * δ))) =
            ∑ t ∈ s_sub, (A.primeMultiplicity t.1 : ℝ) ^ 2 * t.1 ^ (-(2 * δ)) := by
          rw [Finset.sum_map, ← Finset.sum_attach]
          rfl
        rw [hsum_eq]
        exact hsumm_coll.sum_le_tsum s_sub fun t _ ↦
          mul_nonneg (sq_nonneg _)
            (Real.rpow_nonneg (x := t.1) (by linarith [t.2.choose_spec.2.2]) _)
      have hlogy₂_eq : Real.log y₂ = Real.log x / u := by
        dsimp [y₂]; rw [Real.log_rpow hx_pos]; ring
      calc |S₂| ≤ ∑ t ∈ T_mid, |∑ k ∈ Finset.Icc 2 (A.primeMultiplicity t),
              (-1 : ℝ) ^ (k - 1) * (Nat.choose (A.primeMultiplicity t) k : ℝ) *
                (smoothCount A (x / t ^ k) t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ T_mid, 2 * C₀ * x ^ δ * ((A.primeMultiplicity t : ℝ) ^ 2 * t ^ (-(2 * δ))) :=
            Finset.sum_le_sum hinner
        _ = 2 * C₀ * x ^ δ * ∑ t ∈ T_mid, (A.primeMultiplicity t : ℝ) ^ 2 * t ^ (-(2 * δ)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * C₀ * x ^ δ * (C_coll / Real.log y₂) :=
            mul_le_mul_of_nonneg_left (hsum_Tmid.trans htsum_coll) (by positivity)
        _ = 2 * C₀ * C_coll * u * (x ^ δ / Real.log x) := by
            rw [hlogy₂_eq]; field_simp [hlogx.ne', hu0.ne']
        _ ≤ C_S2 * (x ^ δ / Real.log x) := by
            dsimp [C_S2]; gcongr
    -- Step B: Bound ∑_{y₂ < |p| ≤ y₁} |p|^{-δ} ≤ C_mert
    let P_mid : Finset G := (A.primeFinset y₁).filter fun p ↦ y₂ < A.norm p
    have hPmid_sum_delta : (∑ p ∈ P_mid, (A.norm p) ^ (-δ)) ≤ C_mert := by
      have hsub : A.primeFinset y₂ ⊆ A.primeFinset y₁ := fun p hp ↦
        A.mem_primeFinset.mpr ⟨(A.mem_primeFinset.mp hp).1,
          (A.mem_primeFinset.mp hp).2.trans hy₂_lt_y₁.le⟩
      have hsdiff : A.primeFinset y₁ \ A.primeFinset y₂ = P_mid := by
        ext p
        simp only [Finset.mem_sdiff, A.mem_primeFinset, P_mid, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_not_ge fun hle ↦ h2 ⟨h1.1, hle⟩⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ not_lt_of_ge h.2 h2⟩⟩
      have heq : (∑ p ∈ P_mid, (A.norm p) ^ (-δ)) =
          (∑ p ∈ A.primeFinset y₁, (A.norm p) ^ (-δ)) -
            (∑ p ∈ A.primeFinset y₂, (A.norm p) ^ (-δ)) := by
        rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
      have hlogy₁ : Real.log y₁ = Real.log x / (N : ℝ) := by
        dsimp [y₁]; rw [Real.log_rpow hx_pos]; ring
      have hlogy₂ : Real.log y₂ = Real.log x / u := by
        dsimp [y₂]; rw [Real.log_rpow hx_pos]; ring
      have hlog_sub : Real.log (Real.log y₁) - Real.log (Real.log y₂) ≤
          Real.log (((N : ℝ) + 1) / (N : ℝ)) := by
        have h1 : Real.log y₁ / Real.log y₂ = u / (N : ℝ) := by
          rw [hlogy₁, hlogy₂]; field_simp [hlogx.ne', hN_pos.ne', hu0.ne']
        rw [← Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos (by linarith)).ne', h1]
        exact Real.log_le_log (div_pos hu0 hN_pos) (div_le_div_of_nonneg_right hu_le hN_pos.le)
      have herr1 := (abs_le.mp (hCM y₁ hy₁_ge_2)).2
      have herr2 := (abs_le.mp (hCM y₂ hy₂_ge_2)).1
      have hlogx_ge1 : 1 ≤ Real.log x := by
        have h0 : 0 ≤ C_π * ((N : ℝ) + 1) := by positivity
        linarith
      have hCM1 : C_M / Real.log y₁ ≤ C_M * ((N : ℝ) + 1) := by
        rw [hlogy₁]
        have : C_M / (Real.log x / (N : ℝ)) = C_M * (N : ℝ) / Real.log x := by
          field_simp [hlogx.ne', hN_pos.ne']
        rw [this]
        exact (div_le_self (by positivity) hlogx_ge1).trans (by gcongr; linarith)
      have hCM2 : C_M / Real.log y₂ ≤ C_M * ((N : ℝ) + 1) := by
        rw [hlogy₂]
        have : C_M / (Real.log x / u) = C_M * u / Real.log x := by
          field_simp [hlogx.ne', hu0.ne']
        rw [this]
        exact (div_le_self (by positivity) hlogx_ge1).trans (by gcongr)
      rw [heq]
      dsimp [C_mert]
      linarith
    -- Step C: Apply IH to each p ∈ P_mid and combine with lem:stieltjes
    have hS1_IH : |S₁ - A₀ * x ^ δ *
        ∑ p ∈ P_mid, (A.norm p) ^ (-δ) * dickmanRho (Real.log x / Real.log (A.norm p) - 1)| ≤
        (2 * C_IH * C_mert) * (x ^ δ / Real.log x) := by
      have hrw : A₀ * x ^ δ *
          ∑ p ∈ P_mid, (A.norm p) ^ (-δ) * dickmanRho (Real.log x / Real.log (A.norm p) - 1) =
          ∑ p ∈ P_mid,
            A₀ * (x / A.norm p) ^ δ * dickmanRho (Real.log x / Real.log (A.norm p) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp_pos : 0 < A.norm p := A.norm_pos p
        rw [Real.div_rpow hx_pos.le hp_pos.le, Real.rpow_neg hp_pos.le]
        ring
      dsimp [S₁]
      change |∑ p ∈ P_mid, (smoothCount A (x / A.norm p) (A.norm p) : ℝ) - _| ≤ _
      rw [hrw, ← Finset.sum_sub_distrib]
      calc |∑ p ∈ P_mid, ((smoothCount A (x / A.norm p) (A.norm p) : ℝ) -
              A₀ * (x / A.norm p) ^ δ * dickmanRho (Real.log x / Real.log (A.norm p) - 1))|
          ≤ ∑ p ∈ P_mid, |(smoothCount A (x / A.norm p) (A.norm p) : ℝ) -
              A₀ * (x / A.norm p) ^ δ * dickmanRho (Real.log x / Real.log (A.norm p) - 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P_mid, (2 * C_IH) * (x ^ δ / Real.log x) * (A.norm p) ^ (-δ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨hp_mem, hp_gt_y₂⟩ := Finset.mem_filter.mp hp
            obtain ⟨_, hp_le_y₁⟩ := A.mem_primeFinset.mp hp_mem
            have hp2 : 2 ≤ A.norm p := hy₂_ge_2.trans hp_gt_y₂.le
            have hp_pos : 0 < A.norm p := by linarith
            have hlogp : 0 < Real.log (A.norm p) := Real.log_pos (by linarith)
            let x_p : ℝ := x / A.norm p
            let u_p : ℝ := Real.log x / Real.log (A.norm p) - 1
            have hup_pos : 0 < u_p := by
              have h1 : Real.log (A.norm p) ≤ Real.log y₁ := Real.log_le_log hp_pos hp_le_y₁
              have h2 : Real.log y₁ = Real.log x / (N : ℝ) := by
                dsimp [y₁]; rw [Real.log_rpow hx_pos]; ring
              rw [h2, le_div_iff₀ hN_pos, mul_comm, ← le_div_iff₀ hlogp] at h1
              dsimp [u_p]; linarith
            have hup_le_N : u_p ≤ (N : ℝ) := by
              have h1 : Real.log y₂ < Real.log (A.norm p) := Real.log_lt_log (by linarith) hp_gt_y₂
              have h2 : Real.log y₂ = Real.log x / u := by
                dsimp [y₂]; rw [Real.log_rpow hx_pos]; ring
              rw [h2, div_lt_iff₀ hu0, mul_comm, ← div_lt_iff₀ hlogp] at h1
              dsimp [u_p]; linarith
            have hxp_rpow : x_p ^ ((1 : ℝ) / u_p) = A.norm p := by
              have hlog_xp : Real.log x_p = u_p * Real.log (A.norm p) := by
                dsimp [x_p, u_p]
                rw [Real.log_div hx_pos.ne' hp_pos.ne']
                field_simp [hlogp.ne']
              have hxp_pos : 0 < x_p := div_pos hx_pos hp_pos
              rw [Real.rpow_def_of_pos hxp_pos, hlog_xp]
              have hmul : u_p * Real.log (A.norm p) * ((1 : ℝ) / u_p) = Real.log (A.norm p) := by
                field_simp [hup_pos.ne']
              rw [hmul, Real.exp_log hp_pos]
            have hxp_ge_XIH : X_IH ≤ x_p := by
              have hy₁_le_half : y₁ ≤ x ^ ((1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith)
                  (one_div_le_one_div_of_le zero_lt_two hN2)
              have hxp_ge_half : x ^ ((1 / 2 : ℝ)) ≤ x_p := by
                dsimp [x_p]
                rw [le_div_iff₀ hp_pos]
                calc x ^ ((1 / 2 : ℝ)) * A.norm p
                    ≤ x ^ ((1 / 2 : ℝ)) * x ^ ((1 / 2 : ℝ)) :=
                      mul_le_mul_of_nonneg_left (hp_le_y₁.trans hy₁_le_half)
                        (Real.rpow_nonneg hx_pos.le _)
                  _ = x := by
                      rw [← Real.rpow_add hx_pos]
                      norm_num
              have hXIH2_le_half : X_IH ^ 2 ≤ x ^ ((1 / 2 : ℝ)) := by
                have h2 : (X_IH ^ (2 * ((N : ℝ) + 1))) ^ ((1 / 2 : ℝ)) ≤ x ^ ((1 / 2 : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hx) (by positivity)
                rw [← Real.rpow_mul (by linarith)] at h2
                have hexp2 : (2 : ℝ) ≤ 2 * ((N : ℝ) + 1) * (1 / 2) := by linarith
                exact ((Real.rpow_two X_IH).symm.trans_le
                  (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp2)).trans h2
              exact ((by nlinarith : X_IH ≤ X_IH ^ 2).trans hXIH2_le_half).trans hxp_ge_half
            have hlog_xp_ge : Real.log x / 2 ≤ Real.log x_p := by
              have hlogp_le : Real.log (A.norm p) ≤ Real.log x / 2 := by
                have h1 : Real.log (A.norm p) ≤ Real.log y₁ := Real.log_le_log hp_pos hp_le_y₁
                have h2 : Real.log y₁ = Real.log x / (N : ℝ) := by
                  dsimp [y₁]; rw [Real.log_rpow hx_pos]; ring
                rw [h2] at h1
                exact h1.trans (div_le_div_of_nonneg_left hlogx.le zero_lt_two hN2)
              dsimp [x_p]
              rw [Real.log_div hx_pos.ne' hp_pos.ne']
              linarith
            have hih_p := hIH_bound x_p u_p hxp_ge_XIH hup_pos hup_le_N (hxp_rpow.symm ▸ hp2)
            rw [hxp_rpow] at hih_p
            refine hih_p.trans ?_
            have hxp_pos : 0 < x_p := div_pos hx_pos hp_pos
            have hdiv_log : 1 / Real.log x_p ≤ 2 / Real.log x := by
              rw [div_le_div_iff₀ (by linarith) hlogx]
              linarith
            calc C_IH * (x_p ^ δ / Real.log x_p)
                = C_IH * x_p ^ δ * (1 / Real.log x_p) := by ring
              _ ≤ C_IH * x_p ^ δ * (2 / Real.log x) :=
                  mul_le_mul_of_nonneg_left hdiv_log (by positivity)
              _ = (2 * C_IH) * (x ^ δ / Real.log x) * (A.norm p) ^ (-δ) := by
                  dsimp [x_p]
                  rw [Real.div_rpow hx_pos.le hp_pos.le, Real.rpow_neg hp_pos.le]
                  ring
        _ = (2 * C_IH) * (x ^ δ / Real.log x) * ∑ p ∈ P_mid, (A.norm p) ^ (-δ) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * C_IH) * (x ^ δ / Real.log x) * C_mert :=
            mul_le_mul_of_nonneg_left hPmid_sum_delta (by positivity)
        _ = (2 * C_IH * C_mert) * (x ^ δ / Real.log x) := by ring
    have hst_bound := hCst x u huN hu_le hx_ge_pow
    have hS1_bound : |S₁ - A₀ * x ^ δ * ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v| ≤
        C_S1 * (x ^ δ / Real.log x) := by
      have hid : S₁ - A₀ * x ^ δ * ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v =
          (S₁ - A₀ * x ^ δ *
            ∑ p ∈ P_mid, (A.norm p) ^ (-δ) * dickmanRho (Real.log x / Real.log (A.norm p) - 1)) +
          A₀ * x ^ δ * ((∑ p ∈ P_mid, (A.norm p) ^ (-δ) *
            dickmanRho (Real.log x / Real.log (A.norm p) - 1)) -
            ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v) := by ring
      rw [hid]
      have htri := abs_add_le
        (S₁ - A₀ * x ^ δ *
          ∑ p ∈ P_mid, (A.norm p) ^ (-δ) * dickmanRho (Real.log x / Real.log (A.norm p) - 1))
        (A₀ * x ^ δ * ((∑ p ∈ P_mid, (A.norm p) ^ (-δ) *
          dickmanRho (Real.log x / Real.log (A.norm p) - 1)) -
          ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v))
      have hst_mul : |A₀ * x ^ δ * ((∑ p ∈ P_mid, (A.norm p) ^ (-δ) *
          dickmanRho (Real.log x / Real.log (A.norm p) - 1)) -
          ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v)| ≤
          (A₀ * C_st) * (x ^ δ / Real.log x) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hA₀.le (Real.rpow_nonneg hx_pos.le _))]
        calc A₀ * x ^ δ * |(∑ p ∈ P_mid, (A.norm p) ^ (-δ) *
              dickmanRho (Real.log x / Real.log (A.norm p) - 1)) -
              ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v|
            ≤ A₀ * x ^ δ * (C_st / Real.log x) :=
              mul_le_mul_of_nonneg_left hst_bound (mul_nonneg hA₀.le (Real.rpow_nonneg hx_pos.le _))
          _ = (A₀ * C_st) * (x ^ δ / Real.log x) := by
              rw [← mul_div_assoc, ← mul_div_assoc, mul_assoc A₀,
                mul_comm (x ^ δ) C_st, ← mul_assoc]
      dsimp [C_S1]
      linarith
    -- Step D: Combine IH at u = N, S₁, S₂, and Dickman recursion
    have hIH_N := hIH_bound x (N : ℝ) (hX₀'_ge_XIH.trans hx) hN_pos le_rfl hy₁_ge_2
    have hrho_rec := dickmanRho_sub_dickmanRho_natCast (by omega : 1 ≤ N) huN.le
    have hfinal_id : (smoothCount A x y₂ : ℝ) - A₀ * x ^ δ * dickmanRho u =
        ((smoothCount A x y₁ : ℝ) - A₀ * x ^ δ * dickmanRho (N : ℝ)) -
        (S₁ - A₀ * x ^ δ * ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v) - S₂ := by
      rw [hrho_rec]
      linarith [show (smoothCount A x y₁ : ℝ) - (smoothCount A x y₂ : ℝ) = S₁ + S₂ from hsplit_S]
    have htri_f1 := abs_sub
      (((smoothCount A x y₁ : ℝ) - A₀ * x ^ δ * dickmanRho (N : ℝ)) -
        (S₁ - A₀ * x ^ δ * ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v))
      S₂
    have htri_f2 := abs_sub
      ((smoothCount A x y₁ : ℝ) - A₀ * x ^ δ * dickmanRho (N : ℝ))
      (S₁ - A₀ * x ^ δ * ∫ v : ℝ in (N : ℝ)..u, dickmanRho (v - 1) / v)
    have hnn : 0 ≤ x ^ δ / Real.log x := div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le
    have hC'_eq : (C_IH + C_S1 + C_S2 + 1) * (x ^ δ / Real.log x) =
        C_IH * (x ^ δ / Real.log x) + C_S1 * (x ^ δ / Real.log x) +
          C_S2 * (x ^ δ / Real.log x) + (x ^ δ / Real.log x) := by
      simp only [add_mul, one_mul]
    dsimp only [y₁, y₂] at hfinal_id htri_f1 htri_f2 hIH_N
    rw [hfinal_id, hC'_eq]
    exact htri_f1.trans ((add_le_add_left htri_f2 |S₂|).trans
      ((add_le_add (add_le_add hIH_N hS1_bound) hS2_bound).trans
        (le_add_of_nonneg_right hnn)))

/-! ### Induction over `N ≥ 2` and General `U > 0` -/

private lemma exists_abs_smoothCount_rpow_inv_sub_le_nat
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∀ N : ℕ, 2 ≤ N →
      ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ x u : ℝ, X₀ ≤ x → 0 < u → u ≤ (N : ℝ) →
        2 ≤ x ^ ((1 : ℝ) / u) →
        |(smoothCount A x (x ^ ((1 : ℝ) / u)) : ℝ) - A₀ * x ^ δ * dickmanRho u| ≤
          C * (x ^ δ / Real.log x)
  | 0, hN => by omega
  | 1, hN => by omega
  | 2, _ => by
      obtain ⟨C₁, hC₁0, hC₁⟩ := smoothCount_rpow_inv_range_zero_one h
      obtain ⟨C₂, hC₂0, hC₂⟩ := smoothCount_rpow_inv_range_one_two h
      refine ⟨max C₁ C₂, 2, lt_max_of_lt_left hC₁0, le_rfl, fun x u hx hu0 hu2 hy2 ↦ ?_⟩
      have hx_pos : 0 < x := by linarith
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hnn : 0 ≤ x ^ δ / Real.log x := div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le
      by_cases hu1 : u ≤ 1
      · exact (hC₁ x u hx hu0 hu1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
      · push Not at hu1
        exact (hC₂ x u hx hu1 (by norm_num at hu2; exact hu2) hy2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
  | N + 3, _ =>
      smoothCount_rpow_inv_inductive_step h (by omega : 2 ≤ N + 2)
        (exists_abs_smoothCount_rpow_inv_sub_le_nat h (N + 2) (by omega))

/-- **Theorem 4.1 (`thm:main`, quantitative uniform form)**: for any arithmetic semigroup `G`
satisfying Axiom A with parameters `(A₀, δ, η)` and any fixed `U > 0`, there exist `C > 0` and
`X₀ ≥ 2` such that every `x ≥ X₀` admits a witness `y ≥ 2` with `log x / log y ≤ U`, and for all
`x ≥ X₀` and `y ≥ 2` with `u = log x / log y ≤ U`,
$$\left|\Psi_G(x, y) - A_0 x^\delta \rho\!\left(\frac{\log x}{\log y}\right)\right|
  \le C \frac{x^\delta}{\log x}.$$ -/
theorem exists_abs_smoothCount_sub_le
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η)
    {U : ℝ} (hU : 0 < U) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      (∀ x : ℝ, X₀ ≤ x → ∃ y : ℝ, 2 ≤ y ∧ Real.log x / Real.log y ≤ U) ∧
      ∀ x y : ℝ, X₀ ≤ x → 2 ≤ y → Real.log x / Real.log y ≤ U →
        |(smoothCount A x y : ℝ) - A₀ * x ^ δ * dickmanRho (Real.log x / Real.log y)| ≤
          C * (x ^ δ / Real.log x) := by
  let N : ℕ := max 2 (Nat.ceil U)
  obtain ⟨C, X₀, hC0, hX₀2, hbound⟩ :=
    exists_abs_smoothCount_rpow_inv_sub_le_nat h N (le_max_left 2 _)
  let X₁ : ℝ := max X₀ ((2 : ℝ) ^ U)
  have hX₁2 : 2 ≤ X₁ := hX₀2.trans (le_max_left _ _)
  refine ⟨C, X₁, hC0, hX₁2, ?_, fun x y hx hy huU ↦ ?_⟩
  · intro x hx
    have hx2 : 2 ≤ x := hX₁2.trans hx
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    refine ⟨x ^ ((1 : ℝ) / U), ?_, ?_⟩
    · have h2U : (2 : ℝ) ^ U ≤ x := (le_max_right _ _).trans hx
      have hrpow := Real.rpow_le_rpow (by positivity) h2U (one_div_nonneg.mpr hU.le)
      rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hU.ne', Real.rpow_one] at hrpow
      exact hrpow
    · rw [Real.log_rpow hx_pos, one_div_mul_eq_div, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ hlogx.ne']
  · have hx2 : 2 ≤ x := hX₁2.trans hx
    have hx_pos : 0 < x := by linarith
    have hy_pos : 0 < y := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
    let u : ℝ := Real.log x / Real.log y
    have hu0 : 0 < u := div_pos hlogx hlogy
    have huN : u ≤ (N : ℝ) :=
      huU.trans ((Nat.le_ceil U).trans (by exact_mod_cast le_max_right 2 _))
    have hy_eq : x ^ ((1 : ℝ) / u) = y := by
      rw [Real.rpow_def_of_pos hx_pos]
      have hmul : Real.log x * ((1 : ℝ) / u) = Real.log y := by
        dsimp [u]; field_simp [hlogx.ne', hlogy.ne']
      rw [hmul, Real.exp_log hy_pos]
    have h1 := hbound x u ((le_max_left _ _).trans hx) hu0 huN (hy_eq.symm ▸ hy)
    rwa [hy_eq] at h1

/-- **Theorem 4.1 (`thm:main`, asymptotic `IsBigO` form along `(x, y)` with `y ≥ 2`, `u ≤ U`)**. -/
theorem smoothCount_sub_isBigO
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η)
    {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount A p.1 p.2 : ℝ) -
        A₀ * p.1 ^ δ * dickmanRho (Real.log p.1 / Real.log p.2))
      =O[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ p.1 ^ δ / Real.log p.1 := by
  obtain ⟨C, X₀, _, hX₀2, _, hbound⟩ := exists_abs_smoothCount_sub_le h hU
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  have hev1 : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y}, X₀ ≤ p.1 ∧ 2 ≤ p.2 :=
    (eventually_ge_atTop X₀).prod_mk (eventually_principal.mpr fun _ hy ↦ hy)
  have hev2 : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓
      𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U},
      (X₀ ≤ p.1 ∧ 2 ≤ p.2) ∧ Real.log p.1 / Real.log p.2 ≤ U :=
    (hev1.filter_mono inf_le_left).and
      (eventually_principal.mpr (fun _ hp ↦ hp) |>.filter_mono inf_le_right)
  filter_upwards [hev2] with p ⟨⟨hx, hy⟩, huU⟩
  have hx2 : 2 ≤ p.1 := hX₀2.trans hx
  have hx_pos : 0 < p.1 := by linarith
  have hlogx : 0 < Real.log p.1 := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le)]
  exact hbound p.1 p.2 hx hy huU

/-- Non-vacuity of the joint filter `(x → ∞, y ≥ 2, log x / log y ≤ U)` for every `U > 0`. -/
theorem smoothCount_filter_neBot {U : ℝ} (hU : 0 < U) :
    (atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓
      𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨X₀, hX₀⟩ := Filter.mem_atTop_sets.mp hA
  let x : ℝ := max (max X₀ 2) ((2 : ℝ) ^ U)
  have hxX₀ : X₀ ≤ x := (le_max_left _ _).trans (le_max_left _ _)
  have hx2 : 2 ≤ x := (le_max_right _ _).trans (le_max_left _ _)
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  let y : ℝ := x ^ ((1 : ℝ) / U)
  have hy2 : 2 ≤ y := by
    have h2U : (2 : ℝ) ^ U ≤ x := le_max_right _ _
    have hrpow := Real.rpow_le_rpow (by positivity) h2U (one_div_nonneg.mpr hU.le)
    rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hU.ne', Real.rpow_one] at hrpow
    exact hrpow
  have hyB : y ∈ B := (Filter.mem_principal.mp hB) hy2
  have hxyS : (x, y) ∈ S := hAB ⟨hX₀ x hxX₀, hyB⟩
  have hxyU : Real.log x / Real.log y ≤ U := by
    dsimp [y]
    rw [Real.log_rpow hx_pos, one_div_mul_eq_div, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hlogx.ne']
  exact ⟨(x, y), hxyS, hxyU⟩

/-! ### Corollary 4.2 (`cor:smooth-proportion`): Asymptotic Proportion of Smooth Elements -/

/-- **Corollary 4.2 (`cor:smooth-proportion`, quantitative uniform form)**: for any arithmetic
semigroup `G` satisfying Axiom A with parameters `(A₀, δ, η)` and any fixed `U > 0`, there exist
`C > 0` and `X₀ ≥ 2` such that for all `x ≥ X₀` and `y ≥ 2` with `u = log x / log y ≤ U`,
$$\left|\frac{\Psi_G(x, y)}{N_G(x)} - \rho\!\left(\frac{\log x}{\log y}\right)\right|
  \le \frac{C}{\log x}.$$ -/
theorem exists_abs_smoothCount_div_elemCount_sub_dickmanRho_le
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η)
    {U : ℝ} (hU : 0 < U) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ x y : ℝ, X₀ ≤ x → 2 ≤ y →
      Real.log x / Real.log y ≤ U →
      |(smoothCount A x y : ℝ) / (A.elemCount x : ℝ) -
        dickmanRho (Real.log x / Real.log y)| ≤ C / Real.log x := by
  have ⟨hA₀, _, _, hηδ, _⟩ := h
  have hα : 0 < δ - η := sub_pos.mpr hηδ
  obtain ⟨C_main, X_main, hCm0, hXm2, _, hmain⟩ := exists_abs_smoothCount_sub_le h hU
  obtain ⟨C_A, hCA0, hCA⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_elemCount_sub_le A h
  let X₁ : ℝ := max X_main ((2 * C_A / A₀ + 1) ^ (1 / (δ - η)))
  have hX₁2 : 2 ≤ X₁ := hXm2.trans (le_max_left _ _)
  let C : ℝ := (2 / A₀) * (C_main + C_A / (δ - η)) + 1
  refine ⟨C, X₁, by dsimp [C]; positivity, hX₁2, fun x y hx hy huU ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₁2.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hAx_pos : 0 < A₀ * x ^ δ := mul_pos hA₀ (Real.rpow_pos_of_pos hx_pos _)
  have hNx_low : (A₀ / 2) * x ^ δ ≤ (A.elemCount x : ℝ) := by
    have hpow_ge : 2 * C_A / A₀ + 1 ≤ x ^ (δ - η) := by
      have h1 : ((2 * C_A / A₀ + 1) ^ (1 / (δ - η))) ^ (δ - η) ≤ x ^ (δ - η) :=
        Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hx) hα.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
      exact h1
    have hCA_le : C_A * x ^ η ≤ (A₀ / 2) * x ^ δ := by
      have hmul : C_A ≤ (A₀ / 2) * x ^ (δ - η) := by
        have h1 : 2 * C_A / A₀ ≤ x ^ (δ - η) := by linarith
        rw [div_le_iff₀ hA₀] at h1
        linarith
      calc C_A * x ^ η ≤ ((A₀ / 2) * x ^ (δ - η)) * x ^ η :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hx_pos.le _)
        _ = (A₀ / 2) * (x ^ (δ - η) * x ^ η) := by ring
        _ = (A₀ / 2) * x ^ δ := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    have hAx_err := (abs_le.mp (hCA x (by linarith))).1
    linarith
  have hNx_pos : 0 < (A.elemCount x : ℝ) := lt_of_lt_of_le (by positivity) hNx_low
  have hrpow_eta := rpow_eta_le_rpow_delta_div_log hx2 hηδ
  let u : ℝ := Real.log x / Real.log y
  have hrho0 : 0 ≤ dickmanRho u := dickmanRho_nonneg u
  have hrho1 : dickmanRho u ≤ 1 := dickmanRho_le_one u
  have hid : (smoothCount A x y : ℝ) / (A.elemCount x : ℝ) - dickmanRho u =
      (((smoothCount A x y : ℝ) - A₀ * x ^ δ * dickmanRho u) -
        dickmanRho u * ((A.elemCount x : ℝ) - A₀ * x ^ δ)) / (A.elemCount x : ℝ) := by
    field_simp [hNx_pos.ne']
    ring
  have hnum_le : |((smoothCount A x y : ℝ) - A₀ * x ^ δ * dickmanRho u) -
      dickmanRho u * ((A.elemCount x : ℝ) - A₀ * x ^ δ)| ≤
      (C_main + C_A / (δ - η)) * (x ^ δ / Real.log x) := by
    have htri := abs_sub ((smoothCount A x y : ℝ) - A₀ * x ^ δ * dickmanRho u)
      (dickmanRho u * ((A.elemCount x : ℝ) - A₀ * x ^ δ))
    have h1 := hmain x y ((le_max_left _ _).trans hx) hy huU
    have h2 : |dickmanRho u * ((A.elemCount x : ℝ) - A₀ * x ^ δ)| ≤
        (C_A / (δ - η)) * (x ^ δ / Real.log x) := by
      rw [abs_mul, abs_of_nonneg hrho0]
      calc dickmanRho u * |(A.elemCount x : ℝ) - A₀ * x ^ δ|
          ≤ 1 * (C_A * x ^ η) := mul_le_mul hrho1 (hCA x (by linarith)) (abs_nonneg _) zero_le_one
        _ ≤ C_A * ((1 / (δ - η)) * (x ^ δ / Real.log x)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hrpow_eta hCA0
        _ = (C_A / (δ - η)) * (x ^ δ / Real.log x) := by ring
    dsimp [u]
    linarith
  dsimp only [u] at hid hnum_le
  rw [hid, abs_div, abs_of_pos hNx_pos]
  calc |((smoothCount A x y : ℝ) - A₀ * x ^ δ * dickmanRho (Real.log x / Real.log y)) -
        dickmanRho (Real.log x / Real.log y) * ((A.elemCount x : ℝ) - A₀ * x ^ δ)| /
        (A.elemCount x : ℝ)
      ≤ ((C_main + C_A / (δ - η)) * (x ^ δ / Real.log x)) / ((A₀ / 2) * x ^ δ) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hNx_low
    _ = ((2 / A₀) * (C_main + C_A / (δ - η))) / Real.log x := by
        have hx_delta_ne : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        field_simp [hA₀.ne', hx_delta_ne, hlogx.ne']
    _ ≤ C / Real.log x := by
        dsimp [C]
        exact div_le_div_of_nonneg_right (by linarith) hlogx.le

/-- **Corollary 4.2 (`cor:smooth-proportion`, asymptotic `IsBigO` form)**. -/
theorem smoothCount_div_elemCount_sub_dickmanRho_isBigO
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η)
    {U : ℝ} (hU : 0 < U) :
    (fun p : ℝ × ℝ ↦ (smoothCount A p.1 p.2 : ℝ) / (A.elemCount p.1 : ℝ) -
        dickmanRho (Real.log p.1 / Real.log p.2))
      =O[atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓ 𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U}]
      fun p : ℝ × ℝ ↦ 1 / Real.log p.1 := by
  obtain ⟨C, X₀, _, hX₀2, hbound⟩ :=
    exists_abs_smoothCount_div_elemCount_sub_dickmanRho_le h hU
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  have hev1 : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y}, X₀ ≤ p.1 ∧ 2 ≤ p.2 :=
    (eventually_ge_atTop X₀).prod_mk (eventually_principal.mpr fun _ hy ↦ hy)
  have hev2 : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓟 {y : ℝ | 2 ≤ y} ⊓
      𝓟 {p : ℝ × ℝ | Real.log p.1 / Real.log p.2 ≤ U},
      (X₀ ≤ p.1 ∧ 2 ≤ p.2) ∧ Real.log p.1 / Real.log p.2 ≤ U :=
    (hev1.filter_mono inf_le_left).and
      (eventually_principal.mpr (fun _ hp ↦ hp) |>.filter_mono inf_le_right)
  filter_upwards [hev2] with p ⟨⟨hx, hy⟩, huU⟩
  have hx2 : 2 ≤ p.1 := hX₀2.trans hx
  have hlogx : 0 < Real.log p.1 := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (one_div_nonneg.mpr hlogx.le)]
  simpa only [mul_one_div] using hbound p.1 p.2 hx hy huU

end MainTheorem

end Papers.arxiv_2609_29748
