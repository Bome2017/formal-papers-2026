module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
import all Papers.arxiv_2606_12202.Defs
public import Papers.arxiv_2606_12202.AlphaConnected
public import Papers.arxiv_2606_12202.SparseEnds
public import Papers.arxiv_2606_12202.Section5Rays
public import Papers.arxiv_2606_12202.Section5Fans
import all Papers.arxiv_2606_12202.Section5Fans
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Section 5 Example 5.7: Surjectivity and Full Discrete Homeomorphism for the Sparse Fan

This module completes the formalization of **Example 5.7** (`\label{exsparsefan}`,
`sparse.tex:1105–1114`) of William Geller and Michał Misiurewicz, *Sparse metric spaces and sparse
ends* (`arXiv:2606.12202v1`), proved under standard Lean axioms. Building on `Section5Fans.lean`,
we prove that every $0$-end of the sparse fan space `sparseFanSet` is represented by one of the
rays `sparseFanRay d` (`d : Option ℕ`), and deduce the full discrete homeomorphism of
$\mathcal{E}^0_\infty(X)$:

* `example_5_7_sparseFanAlphaEnd_surjective`: `sparseFanAlphaEnd` is surjective.
* `example_5_7_sparseFanAlphaEnd_bijective`: `sparseFanAlphaEnd` is bijective.
* `example_5_7_isOpen_singleton_none`: `{sparseFanAlphaEnd none}` is open in
  $\mathcal{E}^0_\infty(X)$.
* `example_5_7_discreteTopology`: $\mathcal{E}^0_\infty(X)$ carries the discrete topology.
* `example_5_7_homeomorph_discrete_option` and `example_5_7_homeomorph_nat`:
  $\mathcal{E}^0_\infty(X)$ is homeomorphic to discrete `Option ℕ` and to `ℕ`.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Part 1: Euclidean Coordinate and Index Bounds on `sparseFanRay` -/

private theorem half_abs_sub_le_dist_fanDir_some (m₁ m₂ : ℕ) :
    (1 / 2 : ℝ) * |(1 : ℝ) / ((m₁ : ℝ) + 1) - 1 / ((m₂ : ℝ) + 1)| ≤
      dist (fanDir (some m₁)) (fanDir (some m₂)) := by
  have hsin_le :
      |Real.sin (1 / ((m₁ : ℝ) + 1)) - Real.sin (1 / ((m₂ : ℝ) + 1))| ≤
        dist (fanDir (some m₁)) (fanDir (some m₂)) := by
    have h := PiLp.norm_apply_le (fanDir (some m₁) - fanDir (some m₂)) (1 : Fin 2)
    rw [← dist_eq_norm] at h
    simpa [fanDir_some, Real.norm_eq_abs] using h
  have haux : ∀ a b : ℝ, 0 < b → b ≤ a → a ≤ 1 →
      (1 / 2 : ℝ) * (a - b) ≤ Real.sin a - Real.sin b := by
    intro a b hb hba ha1
    rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · obtain ⟨c, ⟨hbc, hca⟩, hslope⟩ :=
        exists_hasDerivAt_eq_slope Real.sin Real.cos hlt Real.continuous_sin.continuousOn
          (fun x _ ↦ Real.hasDerivAt_sin x)
      have hc_lt : c < Real.pi / 3 := by linarith [Real.pi_gt_three]
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos c := by
        have hanti := Real.strictAntiOn_cos
          ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hc_lt
        rw [Real.cos_pi_div_three] at hanti
        exact hanti.le
      have hpos : 0 < a - b := sub_pos.mpr hlt
      have hmul : (1 / 2 : ℝ) * (a - b) ≤ Real.cos c * (a - b) :=
        mul_le_mul_of_nonneg_right hcos_ge hpos.le
      rw [hslope, div_mul_cancel₀ _ hpos.ne'] at hmul
      exact hmul
  set α : ℝ := 1 / ((m₁ : ℝ) + 1)
  set β : ℝ := 1 / ((m₂ : ℝ) + 1)
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hα_le : α ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (m₁ : ℝ) + 1)]; linarith
  have hβ_le : β ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (m₂ : ℝ) + 1)]; linarith
  have hhalf : (1 / 2 : ℝ) * |α - β| ≤ |Real.sin α - Real.sin β| := by
    rcases le_total β α with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (haux α β hβ_pos hle hα_le).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact (haux β α hα_pos hle hβ_le).trans (le_abs_self _)
  exact hhalf.trans hsin_le

private theorem abs_sub_radius_le_of_dist_sparseFanRay_some {m₁ m₂ n₁ n₂ : ℕ} {K : ℝ}
    (hdist : dist (sparseFanRay (some m₁) n₁) (sparseFanRay (some m₂) n₂) ≤ 2 * K) :
    |((n₁ * (m₁ + 1) : ℕ) : ℝ) - ((n₂ * (m₂ + 1) : ℕ) : ℝ)| ≤ 2 * K := by
  have hd₁ : dist (sparseFanRay (some m₁) n₁) 0 = ((n₁ * (m₁ + 1) : ℕ) : ℝ) := by
    rw [sparseFanRay_some, dist_zero_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_fanDir, mul_one]
  have hd₂ : dist (sparseFanRay (some m₂) n₂) 0 = ((n₂ * (m₂ + 1) : ℕ) : ℝ) := by
    rw [sparseFanRay_some, dist_zero_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_fanDir, mul_one]
  rw [← hd₁, ← hd₂]
  exact (abs_dist_sub_le (sparseFanRay (some m₁) n₁) (sparseFanRay (some m₂) n₂) 0).trans hdist

private theorem abs_sub_index_le_six_mul_of_dist_le {m₁ m₂ n₁ n₂ : ℕ} {K : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hdist : dist (sparseFanRay (some m₁) n₁) (sparseFanRay (some m₂) n₂) ≤ 2 * K) :
    |(n₁ : ℝ) - (n₂ : ℝ)| ≤ 6 * K := by
  have haux : ∀ (a₁ a₂ b₁ b₂ : ℕ), 1 ≤ b₁ → 1 ≤ b₂ →
      ((b₁ * (a₁ + 1) : ℕ) : ℝ) ≤ ((b₂ * (a₂ + 1) : ℕ) : ℝ) →
      dist (sparseFanRay (some a₁) b₁) (sparseFanRay (some a₂) b₂) ≤ 2 * K →
      |(b₁ : ℝ) - (b₂ : ℝ)| ≤ 6 * K := by
    intro a₁ a₂ b₁ b₂ hb₁ hb₂ hrle hd
    set r₁ : ℝ := ((b₁ * (a₁ + 1) : ℕ) : ℝ)
    set r₂ : ℝ := ((b₂ * (a₂ + 1) : ℕ) : ℝ)
    have hr₁_eq : r₁ = (b₁ : ℝ) * ((a₁ : ℝ) + 1) := by simp [r₁]
    have hr₂_eq : r₂ = (b₂ : ℝ) * ((a₂ : ℝ) + 1) := by simp [r₂]
    have hr₁_pos : 0 < r₁ := by
      have : 0 < b₁ * (a₁ + 1) := Nat.mul_pos hb₁ (Nat.succ_pos a₁)
      exact Nat.cast_pos.mpr this
    have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hrle
    have hsep := min_mul_dist_le_dist_smul (norm_fanDir (some a₁)) (norm_fanDir (some a₂))
      hr₁_pos.le hr₂_pos.le
    rw [min_eq_left hrle] at hsep
    have hdir := half_abs_sub_le_dist_fanDir_some a₁ a₂
    have hmul : r₁ * ((1 / 2 : ℝ) * |(1 : ℝ) / ((a₁ : ℝ) + 1) - 1 / ((a₂ : ℝ) + 1)|) ≤ 2 * K := by
      have h1 : r₁ * ((1 / 2 : ℝ) * |(1 : ℝ) / ((a₁ : ℝ) + 1) - 1 / ((a₂ : ℝ) + 1)|) ≤
          r₁ * dist (fanDir (some a₁)) (fanDir (some a₂)) :=
        mul_le_mul_of_nonneg_left hdir hr₁_pos.le
      rw [sparseFanRay_some, sparseFanRay_some] at hd
      exact h1.trans (hsep.trans hd)
    have hterm1 : |(b₁ : ℝ) - (r₁ / r₂) * (b₂ : ℝ)| ≤ 4 * K := by
      have ha₁ : (a₁ : ℝ) + 1 ≠ 0 := by positivity
      have ha₂ : (a₂ : ℝ) + 1 ≠ 0 := by positivity
      have hid : (b₁ : ℝ) - (r₁ / r₂) * (b₂ : ℝ) =
          r₁ * ((1 : ℝ) / ((a₁ : ℝ) + 1) - 1 / ((a₂ : ℝ) + 1)) := by
        rw [hr₁_eq, hr₂_eq]
        field_simp [ha₁, ha₂, (Nat.cast_pos.mpr hb₂).ne']
      rw [hid, abs_mul, abs_of_pos hr₁_pos]
      linarith
    have hterm2 : |(r₁ / r₂) * (b₂ : ℝ) - (b₂ : ℝ)| ≤ 2 * K := by
      have hrad := abs_sub_radius_le_of_dist_sparseFanRay_some hd
      have ha₂_ge : (1 : ℝ) ≤ (a₂ : ℝ) + 1 := by linarith
      have hid : (r₁ / r₂) * (b₂ : ℝ) - (b₂ : ℝ) = (r₁ - r₂) / ((a₂ : ℝ) + 1) := by
        rw [hr₂_eq]
        field_simp [(Nat.cast_pos.mpr hb₂).ne', (by positivity : (0 : ℝ) < (a₂ : ℝ) + 1).ne']
      rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (a₂ : ℝ) + 1)]
      exact (div_le_self (abs_nonneg _) ha₂_ge).trans hrad
    calc |(b₁ : ℝ) - (b₂ : ℝ)|
        ≤ |(b₁ : ℝ) - (r₁ / r₂) * (b₂ : ℝ)| + |(r₁ / r₂) * (b₂ : ℝ) - (b₂ : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ 4 * K + 2 * K := add_le_add hterm1 hterm2
      _ = 6 * K := by ring
  rcases le_total ((n₁ * (m₁ + 1) : ℕ) : ℝ) ((n₂ * (m₂ + 1) : ℕ) : ℝ) with hle | hle
  · exact haux m₁ m₂ n₁ n₂ hn₁ hn₂ hle hdist
  · rw [abs_sub_comm]
    exact haux m₂ m₁ n₂ n₁ hn₂ hn₁ hle (by rwa [dist_comm])

/-! ### Part 2: Telescoping Divisor/LCM Edge-Counting Contradiction -/

private def pairFilter (R n n' b : ℕ) : Finset ℕ :=
  (Finset.Icc R (2 * R)).filter fun r ↦ n ∣ r ∧ n' ∣ (r + b)

private def badSet (M N₀ R : ℕ) : Finset ℕ :=
  (Finset.Icc N₀ (2 * R / N₀)).biUnion fun n ↦
    (Finset.Icc 1 M).biUnion fun a ↦
      (Finset.Icc 1 M).biUnion fun b ↦
        pairFilter R n (n + a) b ∪ pairFilter R n (n - a) b

private theorem card_pairFilter_le (R n n' b : ℕ) (hn : 0 < n) (hn' : 0 < n') :
    (pairFilter R n n' b).card ≤ R / Nat.lcm n n' + 1 := by
  set S := pairFilter R n n' b
  set L := Nat.lcm n n'
  have hL : 0 < L := Nat.lcm_pos hn hn'
  by_cases hne : S.Nonempty
  · set r₀ := S.min' hne
    have hr₀ : r₀ ∈ S := Finset.min'_mem S hne
    simp only [S, pairFilter, Finset.mem_filter, Finset.mem_Icc] at hr₀
    have hmaps : MapsTo (fun r ↦ (r - r₀) / L) (S : Set ℕ) (Finset.range (R / L + 1) : Set ℕ) := by
      intro r hr
      have hr_le : r₀ ≤ r := Finset.min'_le S r hr
      simp only [S, pairFilter, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hinj : InjOn (fun r ↦ (r - r₀) / L) (S : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hle₁ : r₀ ≤ r₁ := Finset.min'_le S r₁ hr₁
      have hle₂ : r₀ ≤ r₂ := Finset.min'_le S r₂ hr₂
      simp only [S, pairFilter, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      dsimp only at heq
      have hdvd₁ : L ∣ (r₁ - r₀) := by
        refine Nat.lcm_dvd (Nat.dvd_sub hr₁.2.1 hr₀.2.1) ?_
        have hsub : (r₁ + b) - (r₀ + b) = r₁ - r₀ := by omega
        rw [← hsub]
        exact Nat.dvd_sub hr₁.2.2 hr₀.2.2
      have hdvd₂ : L ∣ (r₂ - r₀) := by
        refine Nat.lcm_dvd (Nat.dvd_sub hr₂.2.1 hr₀.2.1) ?_
        have hsub : (r₂ + b) - (r₀ + b) = r₂ - r₀ := by omega
        rw [← hsub]
        exact Nat.dvd_sub hr₂.2.2 hr₀.2.2
      have hdiff : r₁ - r₀ = r₂ - r₀ := by
        rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, heq]
      omega
    have hcard := Finset.card_le_card_of_injOn (fun r ↦ (r - r₀) / L) hmaps hinj
    simpa using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem cast_card_pairFilter_le {M R n n' a b : ℕ}
    (hM : 1 ≤ M) (ha1 : 1 ≤ a) (haM : a ≤ M) (hn : 2 * M + 2 ≤ n)
    (hn' : n' = n + a ∨ n' = n - a) :
    ((pairFilter R n n' b).card : ℝ) ≤
      2 * (M : ℝ) * (R : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) + 1 := by
  have hn_pos : 0 < n := by omega
  have hn'_pos : 0 < n' := by rcases hn' with rfl | rfl <;> omega
  have hcard : ((pairFilter R n n' b).card : ℝ) ≤ (R : ℝ) / (Nat.lcm n n' : ℝ) + 1 := by
    have h1 : ((pairFilter R n n' b).card : ℝ) ≤ ((R / Nat.lcm n n' : ℕ) : ℝ) + 1 := by
      exact_mod_cast card_pairFilter_le R n n' b hn_pos hn'_pos
    have h2 : ((R / Nat.lcm n n' : ℕ) : ℝ) ≤ (R : ℝ) / (Nat.lcm n n' : ℝ) := Nat.cast_div_le
    linarith
  have hgcd_dvd : Nat.gcd n n' ∣ a := by
    rcases hn' with rfl | rfl
    · have h := Nat.dvd_sub (Nat.gcd_dvd_right n (n + a)) (Nat.gcd_dvd_left n (n + a))
      rwa [Nat.add_sub_cancel_left] at h
    · have h := Nat.dvd_sub (Nat.gcd_dvd_left n (n - a)) (Nat.gcd_dvd_right n (n - a))
      rwa [Nat.sub_sub_self (by omega)] at h
  have hgcd_le : Nat.gcd n n' ≤ M := (Nat.le_of_dvd (by omega) hgcd_dvd).trans haM
  have hgcd_pos : 0 < Nat.gcd n n' := Nat.gcd_pos_of_pos_left n' hn_pos
  have hlcm_pos : 0 < Nat.lcm n n' := Nat.lcm_pos hn_pos hn'_pos
  have hgl : (Nat.gcd n n' : ℝ) * (Nat.lcm n n' : ℝ) = (n : ℝ) * (n' : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm n n'
  have hdiv_le : (R : ℝ) / (Nat.lcm n n' : ℝ) ≤ (M : ℝ) * (R : ℝ) / ((n : ℝ) * (n' : ℝ)) := by
    have h1 : (R : ℝ) / (Nat.lcm n n' : ℝ) =
        (Nat.gcd n n' : ℝ) * (R : ℝ) / ((n : ℝ) * (n' : ℝ)) := by
      rw [← hgl]
      field_simp [(Nat.cast_pos.mpr hgcd_pos).ne', (Nat.cast_pos.mpr hlcm_pos).ne']
    rw [h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgcd_le) (Nat.cast_nonneg R)) (by positivity)
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have h2n' : (n : ℝ) - 1 ≤ 2 * (n' : ℝ) := by
    have : n - 1 ≤ 2 * n' := by rcases hn' with rfl | rfl <;> omega
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * n' : ℕ) : ℝ) := Nat.cast_le.mpr this
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hinv_le : (1 : ℝ) / ((n : ℝ) * (n' : ℝ)) ≤
      2 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
    have htele : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      field_simp [hn_sub_pos.ne', (Nat.cast_pos.mpr hn_pos).ne']
      ring
    rw [htele, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hMR : (0 : ℝ) ≤ (M : ℝ) * (R : ℝ) := by positivity
  have hstep : (M : ℝ) * (R : ℝ) / ((n : ℝ) * (n' : ℝ)) ≤
      2 * (M : ℝ) * (R : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le hMR
    have hlhs : (M : ℝ) * (R : ℝ) * (1 / ((n : ℝ) * (n' : ℝ))) =
        (M : ℝ) * (R : ℝ) / ((n : ℝ) * (n' : ℝ)) := by ring
    have hrhs : (M : ℝ) * (R : ℝ) * (2 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
        2 * (M : ℝ) * (R : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by ring
    linarith
  linarith

private theorem sum_inv_telescoping_le (N₀ K : ℕ) (hN₀ : 2 ≤ N₀) :
    ∑ n ∈ Finset.Icc N₀ K, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / ((N₀ : ℝ) - 1) := by
  have hN₀_sub_pos : (0 : ℝ) < (N₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
    linarith
  rcases lt_or_ge K N₀ with hlt | hle
  · have hempty : Finset.Icc N₀ K = ∅ := Finset.Icc_eq_empty (not_le.mpr hlt)
    rw [hempty, Finset.sum_empty]
    positivity
  · have hexact : ∀ k : ℕ, N₀ ≤ k →
        ∑ n ∈ Finset.Icc N₀ k, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / ((N₀ : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIcc : Finset.Icc N₀ (m + 1) = insert (m + 1) (Finset.Icc N₀ m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : m + 1 ∉ Finset.Icc N₀ m := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc, Finset.sum_insert hnot, ih]
        push_cast
        ring
    rw [hexact K hle]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith

private theorem cast_card_badSet_le (M R : ℕ) (hM : 1 ≤ M) :
    let N₀ : ℕ := 16 * M ^ 3 * (M + 1) + 2
    ((badSet M N₀ R).card : ℝ) ≤ (R : ℝ) / (4 * (M : ℝ)) := by
  intro N₀
  have hN₀_ge : 2 * M + 2 ≤ N₀ := by
    have hM3 : M ≤ M ^ 3 := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * (M * M) := Nat.mul_le_mul_left M (Nat.mul_pos hM hM)
        _ = M ^ 3 := by ring
    have : 2 * M ≤ 16 * M ^ 3 * (M + 1) := by nlinarith
    omega
  have hN₀_ge2 : 2 ≤ N₀ := by omega
  have hN₀_sub_pos : (0 : ℝ) < (N₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge2
    linarith
  have hcard_nat : (badSet M N₀ R).card ≤
      ∑ n ∈ Finset.Icc N₀ (2 * R / N₀),
        ∑ a ∈ Finset.Icc 1 M,
          ∑ b ∈ Finset.Icc 1 M,
            ((pairFilter R n (n + a) b).card + (pairFilter R n (n - a) b).card) := by
    unfold badSet
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun n _ ↦ ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦ ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦ ?_)
    exact Finset.card_union_le _ _
  have hcast_le : ((badSet M N₀ R).card : ℝ) ≤
      ∑ n ∈ Finset.Icc N₀ (2 * R / N₀),
        ∑ _a ∈ Finset.Icc 1 M,
          ∑ _b ∈ Finset.Icc 1 M,
            (2 * (2 * (M : ℝ) * (R : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) + 1)) := by
    have h1 : ((badSet M N₀ R).card : ℝ) ≤
        ∑ n ∈ Finset.Icc N₀ (2 * R / N₀),
          ∑ a ∈ Finset.Icc 1 M,
            ∑ b ∈ Finset.Icc 1 M,
              (((pairFilter R n (n + a) b).card : ℝ) + ((pairFilter R n (n - a) b).card : ℝ)) := by
      exact_mod_cast hcard_nat
    refine h1.trans (Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun a ha ↦
      Finset.sum_le_sum fun b _ ↦ ?_)
    rw [Finset.mem_Icc] at hn ha
    have hp := cast_card_pairFilter_le (R := R) (b := b) hM ha.1 ha.2 (hN₀_ge.trans hn.1)
      (Or.inl rfl)
    have hm := cast_card_pairFilter_le (R := R) (b := b) hM ha.1 ha.2 (hN₀_ge.trans hn.1)
      (Or.inr rfl)
    linarith
  have hcard_M : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Icc]
    have : M + 1 - 1 = M := by omega
    rw [this]
  have hsum_simp :
      ∑ n ∈ Finset.Icc N₀ (2 * R / N₀),
        ∑ _a ∈ Finset.Icc 1 M,
          ∑ _b ∈ Finset.Icc 1 M,
            (2 * (2 * (M : ℝ) * (R : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) + 1)) =
      2 * (M : ℝ) ^ 2 *
        (2 * (M : ℝ) * (R : ℝ) *
          (∑ n ∈ Finset.Icc N₀ (2 * R / N₀), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) +
          ((Finset.Icc N₀ (2 * R / N₀)).card : ℝ)) := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_M]
    have hfactor :
        ∑ n ∈ Finset.Icc N₀ (2 * R / N₀),
          ((M : ℝ) * ((M : ℝ) *
            (2 * (2 * (M : ℝ) * (R : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) + 1)))) =
        ∑ n ∈ Finset.Icc N₀ (2 * R / N₀),
          (4 * (M : ℝ) ^ 3 * (R : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) +
            2 * (M : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hfactor, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_simp] at hcast_le
  have htele := sum_inv_telescoping_le N₀ (2 * R / N₀) hN₀_ge2
  have hcard_n : ((Finset.Icc N₀ (2 * R / N₀)).card : ℝ) ≤ 2 * (R : ℝ) / ((N₀ : ℝ) - 1) := by
    have h1 : (Finset.Icc N₀ (2 * R / N₀)).card ≤ 2 * R / N₀ := by
      rw [Nat.card_Icc]
      generalize 2 * R / N₀ = q
      omega
    have h2 : ((Finset.Icc N₀ (2 * R / N₀)).card : ℝ) ≤ ((2 * R / N₀ : ℕ) : ℝ) :=
      Nat.cast_le.mpr h1
    have h3 : ((2 * R / N₀ : ℕ) : ℝ) ≤ (2 * (R : ℝ)) / (N₀ : ℝ) := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 * R) (n := N₀)
      simpa using this
    have h4 : (2 * (R : ℝ)) / (N₀ : ℝ) ≤ (2 * (R : ℝ)) / ((N₀ : ℝ) - 1) :=
      div_le_div_of_nonneg_left (by positivity) hN₀_sub_pos (by linarith)
    exact (h2.trans h3).trans h4
  have hmid :
      2 * (M : ℝ) ^ 2 *
        (2 * (M : ℝ) * (R : ℝ) *
          (∑ n ∈ Finset.Icc N₀ (2 * R / N₀), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) +
          ((Finset.Icc N₀ (2 * R / N₀)).card : ℝ)) ≤
      4 * (M : ℝ) ^ 2 * ((M : ℝ) + 1) * (R : ℝ) / ((N₀ : ℝ) - 1) := by
    have h1 : 2 * (M : ℝ) * (R : ℝ) *
        (∑ n ∈ Finset.Icc N₀ (2 * R / N₀), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) ≤
        2 * (M : ℝ) * (R : ℝ) * (1 / ((N₀ : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left htele (by positivity)
    have h2 : 2 * (M : ℝ) * (R : ℝ) * (1 / ((N₀ : ℝ) - 1)) +
        2 * (R : ℝ) / ((N₀ : ℝ) - 1) =
        2 * ((M : ℝ) + 1) * (R : ℝ) / ((N₀ : ℝ) - 1) := by ring
    have h3 : 2 * (M : ℝ) ^ 2 * (2 * ((M : ℝ) + 1) * (R : ℝ) / ((N₀ : ℝ) - 1)) =
        4 * (M : ℝ) ^ 2 * ((M : ℝ) + 1) * (R : ℝ) / ((N₀ : ℝ) - 1) := by ring
    nlinarith [sq_nonneg (M : ℝ)]
  have hfinal :
      4 * (M : ℝ) ^ 2 * ((M : ℝ) + 1) * (R : ℝ) / ((N₀ : ℝ) - 1) ≤ (R : ℝ) / (4 * (M : ℝ)) := by
    have hN₀_cast : 16 * (M : ℝ) ^ 3 * ((M : ℝ) + 1) ≤ (N₀ : ℝ) - 1 := by
      have : (N₀ : ℝ) = 16 * (M : ℝ) ^ 3 * ((M : ℝ) + 1) + 2 := by
        simp only [N₀]; push_cast; ring
      linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [div_le_div_iff₀ hN₀_sub_pos (by positivity)]
    have hnum : 4 * (M : ℝ) ^ 2 * ((M : ℝ) + 1) * (R : ℝ) * (4 * (M : ℝ)) =
        (R : ℝ) * (16 * (M : ℝ) ^ 3 * ((M : ℝ) + 1)) := by ring
    rw [hnum]
    exact mul_le_mul_of_nonneg_left hN₀_cast (Nat.cast_nonneg R)
  exact (hcast_le.trans hmid).trans hfinal

private theorem not_exists_high_chain_in_sparseFanSet {K : ℝ} (hK : 0 < K)
    {R L : ℕ} {v : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hR : 10 * (⌈6 * K⌉₊ + 1) ≤ R)
    (hv0 : dist (v 0) 0 < (R : ℝ))
    (hvL : (2 * R : ℝ) ≤ dist (v L) 0)
    (hmem : ∀ i ≤ L, ∃ m n : ℕ,
      16 * (⌈6 * K⌉₊ + 1) ^ 3 * ((⌈6 * K⌉₊ + 1) + 1) + 2 ≤ n ∧
      16 * (⌈6 * K⌉₊ + 1) ^ 3 * ((⌈6 * K⌉₊ + 1) + 1) + 2 ≤ m + 1 ∧
      v i = sparseFanRay (some m) n)
    (hstep : ∀ i < L, dist (v i) (v (i + 1)) ≤ 2 * K) : False := by
  classical
  set M : ℕ := ⌈6 * K⌉₊ + 1
  set N₀ : ℕ := 16 * M ^ 3 * (M + 1) + 2
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have h6K_lt : 6 * K < (M : ℝ) := by
    have : 6 * K ≤ (⌈6 * K⌉₊ : ℝ) := Nat.le_ceil _
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  have h2K_lt : 2 * K < (M : ℝ) := by linarith
  have hM_lt_N₀ : M < N₀ := by
    have hM3 : M ≤ M ^ 3 := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * (M * M) := Nat.mul_le_mul_left M (Nat.mul_pos hM1 hM1)
        _ = M ^ 3 := by ring
    have : 2 * M ≤ 16 * M ^ 3 * (M + 1) := by nlinarith
    omega
  have hex_r : ∀ t ∈ Finset.Icc 1 (R / M - 1),
      ∃ r ∈ badSet M N₀ R, R + (t - 1) * M < r ∧ r < R + t * M := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hq_ge : 10 ≤ R / M := (Nat.le_div_iff_mul_le (by omega)).mpr hR
    have htM_lt : t * M < R := by
      have h1 : t * M ≤ (R / M - 1) * M := Nat.mul_le_mul_right M ht.2
      have h2 : (R / M) * M ≤ R := Nat.div_mul_le_self R M
      have h3 : (R / M - 1) * M + M = (R / M) * M := by
        calc (R / M - 1) * M + M = (R / M - 1 + 1) * M := by ring
          _ = (R / M) * M := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hTt_lt_2R : R + t * M < 2 * R := by omega
    have hPex : ∃ i, i ≤ L ∧ ((R + t * M : ℕ) : ℝ) ≤ dist (v i) 0 := by
      refine ⟨L, le_rfl, ?_⟩
      have : ((R + t * M : ℕ) : ℝ) < (2 * R : ℝ) := by exact_mod_cast hTt_lt_2R
      linarith
    set i := Nat.find hPex
    have hi_spec : i ≤ L ∧ ((R + t * M : ℕ) : ℝ) ≤ dist (v i) 0 := Nat.find_spec hPex
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have hR_lt : (R : ℝ) < ((R + t * M : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : R < R + t * M)
      rw [hi0] at hi_spec
      linarith
    set k := i - 1
    have hk_lt : k < i := by omega
    have hk_lt_L : k < L := by omega
    have hk_succ : k + 1 = i := by omega
    have hk_lt_T : dist (v k) 0 < ((R + t * M : ℕ) : ℝ) := by
      have hnot := Nat.find_min hPex hk_lt
      push Not at hnot
      exact hnot (by omega)
    obtain ⟨m₁, n₁, hn₁_ge, hm₁_ge, hvk⟩ := hmem k (by omega)
    obtain ⟨m₂, n₂, hn₂_ge, hm₂_ge, hvi⟩ := hmem i hi_spec.1
    set r := n₁ * (m₁ + 1)
    set r' := n₂ * (m₂ + 1)
    have hdk : dist (v k) 0 = (r : ℝ) := by
      rw [hvk, sparseFanRay_some, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg _), norm_fanDir, mul_one]
    have hdi : dist (v i) 0 = (r' : ℝ) := by
      rw [hvi, sparseFanRay_some, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg _), norm_fanDir, mul_one]
    have hr_lt_T : r < R + t * M := by
      exact_mod_cast (show (r : ℝ) < ((R + t * M : ℕ) : ℝ) by linarith)
    have hT_le_r' : R + t * M ≤ r' := by
      exact_mod_cast (show ((R + t * M : ℕ) : ℝ) ≤ (r' : ℝ) by linarith)
    have hdist_ki : dist (sparseFanRay (some m₁) n₁) (sparseFanRay (some m₂) n₂) ≤ 2 * K := by
      rw [← hvk, ← hvi, ← hk_succ]
      exact hstep k hk_lt_L
    have hrad := abs_sub_radius_le_of_dist_sparseFanRay_some hdist_ki
    have hr'_sub_r_lt : r' - r < M := by
      have h1 : ((r' - r : ℕ) : ℝ) = |(r : ℝ) - (r' : ℝ)| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))),
          Nat.cast_sub (by omega)]
      have h2 : ((r' - r : ℕ) : ℝ) < (M : ℝ) := by linarith
      exact Nat.cast_lt.mp h2
    set b := r' - r
    have hb_mem : b ∈ Finset.Icc 1 M := by
      rw [Finset.mem_Icc]; omega
    have hrb : r + b = r' := by omega
    have hr_gt : R + (t - 1) * M < r := by
      have htm : (t - 1) * M + M = t * M := by
        calc (t - 1) * M + M = (t - 1 + 1) * M := by ring
          _ = t * M := by rw [Nat.sub_add_cancel ht.1]
      omega
    have hr_Icc : r ∈ Finset.Icc R (2 * R) := by
      rw [Finset.mem_Icc]; omega
    have hn₁_Icc : n₁ ∈ Finset.Icc N₀ (2 * R / N₀) := by
      rw [Finset.mem_Icc]
      refine ⟨hn₁_ge, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      have hmul : n₁ * N₀ ≤ n₁ * (m₁ + 1) := Nat.mul_le_mul_left n₁ hm₁_ge
      omega
    have hn₁_dvd : n₁ ∣ r := dvd_mul_right n₁ (m₁ + 1)
    have hn₂_dvd : n₂ ∣ (r + b) := by rw [hrb]; exact dvd_mul_right n₂ (m₂ + 1)
    have hn_ne : n₁ ≠ n₂ := by
      intro heq
      subst heq
      have hnb : n₁ ∣ b := (Nat.dvd_add_right hn₁_dvd).mp hn₂_dvd
      have hle : n₁ ≤ b := Nat.le_of_dvd (by omega) hnb
      omega
    have hidx := abs_sub_index_le_six_mul_of_dist_le (by omega) (by omega) hdist_ki
    refine ⟨r, ?_, hr_gt, hr_lt_T⟩
    unfold badSet
    rw [Finset.mem_biUnion]
    refine ⟨n₁, hn₁_Icc, ?_⟩
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hn_ne with hlt | hgt
    · set a := n₂ - n₁
      have ha_lt : a < M := by
        have h1 : (a : ℝ) = |(n₁ : ℝ) - (n₂ : ℝ)| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le)),
            Nat.cast_sub hlt.le]
        exact Nat.cast_lt.mp (show (a : ℝ) < (M : ℝ) by linarith)
      refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨b, hb_mem, Finset.mem_union_left _ ?_⟩
      simp only [pairFilter, Finset.mem_filter]
      refine ⟨hr_Icc, hn₁_dvd, ?_⟩
      have : n₁ + a = n₂ := by omega
      rwa [this]
    · set a := n₁ - n₂
      have ha_lt : a < M := by
        have h1 : (a : ℝ) = |(n₁ : ℝ) - (n₂ : ℝ)| := by
          rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le)), Nat.cast_sub hgt.le]
        exact Nat.cast_lt.mp (show (a : ℝ) < (M : ℝ) by linarith)
      refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨b, hb_mem, Finset.mem_union_right _ ?_⟩
      simp only [pairFilter, Finset.mem_filter]
      refine ⟨hr_Icc, hn₁_dvd, ?_⟩
      have : n₁ - a = n₂ := by omega
      rwa [this]
  let f : ℕ → ℕ := fun t ↦
    if ht : t ∈ Finset.Icc 1 (R / M - 1) then (hex_r t ht).choose else 0
  have hf_maps : MapsTo f (Finset.Icc 1 (R / M - 1) : Set ℕ) (badSet M N₀ R : Set ℕ) := by
    intro t ht
    have ht' : t ∈ Finset.Icc 1 (R / M - 1) := Finset.mem_coe.mp ht
    rw [Finset.mem_coe]
    dsimp only [f]
    split_ifs
    exact (hex_r t ht').choose_spec.1
  have hf_inj : InjOn f (Finset.Icc 1 (R / M - 1) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁' : t₁ ∈ Finset.Icc 1 (R / M - 1) := Finset.mem_coe.mp ht₁
    have ht₂' : t₂ ∈ Finset.Icc 1 (R / M - 1) := Finset.mem_coe.mp ht₂
    by_contra hne
    have hs₁ := (hex_r t₁ ht₁').choose_spec
    have hs₂ := (hex_r t₂ ht₂').choose_spec
    have heq' : (hex_r t₁ ht₁').choose = (hex_r t₂ ht₂').choose := by
      dsimp only [f] at heq
      split_ifs at heq
      exact heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t₁ ≤ t₂ - 1 := by omega
      have hmul : t₁ * M ≤ (t₂ - 1) * M := Nat.mul_le_mul_right M hle
      omega
    · have hle : t₂ ≤ t₁ - 1 := by omega
      have hmul : t₂ * M ≤ (t₁ - 1) * M := Nat.mul_le_mul_right M hle
      omega
  have hcard_lo : R / M - 1 ≤ (badSet M N₀ R).card := by
    have h1 := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [Nat.card_Icc] at h1
    have h2 : R / M - 1 + 1 - 1 = R / M - 1 := by omega
    rwa [h2] at h1
  have hcard_hi := cast_card_badSet_le M R hM1
  have hcard_lo_real : ((R / M - 1 : ℕ) : ℝ) ≤ ((badSet M N₀ R).card : ℝ) :=
    Nat.cast_le.mpr hcard_lo
  have hq_ge : 10 ≤ R / M := (Nat.le_div_iff_mul_le (by omega)).mpr hR
  have hdiv_mod : M * (R / M) + R % M = R := Nat.div_add_mod R M
  have hmod_lt : R % M < M := Nat.mod_lt R (by omega)
  have hR_lt_prod : (R : ℝ) < (M : ℝ) * ((R / M : ℕ) : ℝ) + (M : ℝ) := by
    exact_mod_cast (by omega : R < M * (R / M) + M)
  have h10M : 10 * (M : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hq_sub : ((R / M - 1 : ℕ) : ℝ) = ((R / M : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ R / M), Nat.cast_one]
  have hgt : (R : ℝ) / (4 * (M : ℝ)) < ((R / M - 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (M : ℝ)), hq_sub]
    linarith
  linarith

/-! ### Part 3: Surjectivity of `sparseFanAlphaEnd` and Full Example 5.7 -/

private theorem exists_chain_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ (L : ℕ) (v : ℕ → α), v 0 = a ∧ v L = b ∧ ∀ i < L, r (v i) (v (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | @tail c d _ hcd ih =>
    obtain ⟨L, v, hv0, hvL, hstep⟩ := ih
    refine ⟨L + 1, fun i ↦ if i ≤ L then v i else d, by simp [hv0], by simp, fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | hEq
    · dsimp only
      split_ifs <;> try omega
      exact hstep i hlt
    · subst hEq
      dsimp only
      split_ifs <;> try omega
      rw [hvL]
      exact hcd

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: every $0$-end of the sparse
fan space is represented by one of the rays `sparseFanRay d` (`d : Option ℕ`). -/
theorem example_5_7_sparseFanAlphaEnd_surjective : Function.Surjective sparseFanAlphaEnd := by
  intro e
  refine Quotient.inductionOn e fun ⟨K, eK⟩ ↦ ?_
  refine Quotient.inductionOn eK fun q ↦ ?_
  by_cases hhit : ∃ m : ℕ, ∀ R > (0 : ℝ), ∃ j : ℕ,
      q.1 j ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∧ q.1 j ∈ range (fanRay (some m))
  · rcases hhit with ⟨m, hm⟩
    refine ⟨some m, ?_⟩
    change
      alphaKEndToAlphaEnd 0 0 sparseFanSet ⟨(m : ℝ) + 1, by positivity⟩
        (Quotient.mk (alphaKQuasiRaySetoid 0 0 ((m : ℝ) + 1) sparseFanSet)
          ⟨sparseFanRay (some m), isAlphaKQuasiRay_sparseFanRay_some m (by linarith)⟩) =
      alphaKEndToAlphaEnd 0 0 sparseFanSet K (Quotient.mk (alphaKQuasiRaySetoid 0 0 K.1 _) q)
    apply Quotient.sound
    set L : ℝ := max K.1 ((m : ℝ) + 1)
    have hKL : K.1 ≤ L := le_max_left _ _
    have hmL : (m : ℝ) + 1 ≤ L := le_max_right _ _
    have h2L : (m : ℝ) + 1 ≤ 2 * L := by linarith
    refine ⟨L, hmL, hKL, fun R hR ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_fanDir_some m
    set R₁ : ℝ := max R (2 * K.1 / δ + 1)
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR (le_max_left _ _)
    have hR₁_sep : 2 * K.1 / δ < R₁ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    obtain ⟨N₁, hN₁⟩ := q.2.2.2.2.1 R₁ hR₁_pos
    obtain ⟨R₂, hR₂_ge, hR₂_lt⟩ := exists_bound_forall_lt N₁ (fun k ↦ dist (q.1 k) 0 + 1) R₁
    obtain ⟨n₀, hn₀_out, hn₀_mem⟩ := hm R₂ (lt_of_lt_of_le hR₁_pos hR₂_ge)
    have hn₀_ge : N₁ ≤ n₀ := by
      by_contra hlt
      push Not at hlt
      rw [Metric.mem_ball, not_lt] at hn₀_out
      linarith [hR₂_lt n₀ hlt]
    have hN₁_mem : q.1 N₁ ∈ range (fanRay (some m)) :=
      mem_range_fanRay_some_of_isAlphaKChained sparseFanSet_subset_fanSet hδ_pos hδ hR₁_sep
        ((hN₁ n₀ hn₀_ge).2.mono_set (sdiff_subset_sdiff_left q.2.2.1)).symm hn₀_mem
    refine ⟨max N₁ (⌈R⌉₊ + 1), fun n hn ↦ ?_⟩
    have hn_N₁ : N₁ ≤ n := le_of_max_le_left hn
    have hfan_n : q.1 n ∈ range (fanRay (some m)) :=
      mem_range_fanRay_some_of_isAlphaKChained sparseFanSet_subset_fanSet hδ_pos hδ hR₁_sep
        ((hN₁ n hn_N₁).2.mono_set (sdiff_subset_sdiff_left q.2.2.1)) hN₁_mem
    have hne_n : q.1 n ≠ 0 := fun hz ↦ by
      have hout := (hN₁ n hn_N₁).1
      rw [hz, Metric.mem_ball, dist_self] at hout
      exact hout hR₁_pos
    obtain ⟨k, hk⟩ := mem_range_sparseFanRay_some_of_mem_fanRay
      (q.2.2.1 (mem_range_self n)) hfan_n hne_n
    have hnR : R ≤ ((n * (m + 1) : ℕ) : ℝ) := by
      have h1 : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_right hn)
      push_cast at h1
      have h2 : R ≤ (n : ℝ) := by linarith [Nat.le_ceil R]
      exact h2.trans (by exact_mod_cast Nat.le_mul_of_pos_right n (Nat.succ_pos m))
    have hkR : R ≤ ((k * (m + 1) : ℕ) : ℝ) := by
      have hout := (hN₁ n hn_N₁).1
      rw [Metric.mem_ball, ← hk, dist_sparseFanRay_some_zero, not_lt] at hout
      exact (le_max_left R _).trans hout
    have hch := isAlphaKChained_sparseFanRay_some_outside h2L hnR hkR
    rw [hk] at hch
    exact hch.mono_set
      (sdiff_subset_sdiff_left (subset_iUnion (fun d ↦ range (sparseFanRay d)) (some m)))
  · push Not at hhit
    set M : ℕ := ⌈6 * K.1⌉₊ + 1
    set N₀ : ℕ := 16 * M ^ 3 * (M + 1) + 2
    have hlow : ∀ R > (0 : ℝ), ∃ j : ℕ,
        q.1 j ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∧
          (q.1 j ∈ range (sparseFanRay none) ∨
            ∃ m n : ℕ, q.1 j = sparseFanRay (some m) n ∧ n < N₀) := by
      by_contra hcontra
      push Not at hcontra
      obtain ⟨R₀, hR₀_pos, hR₀⟩ := hcontra
      choose R_avoid hR_avoid_pos hR_avoid using hhit
      obtain ⟨R₁, hR₁_ge, hR₁_lt⟩ := exists_bound_forall_lt N₀ R_avoid R₀
      have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR₀_pos hR₁_ge
      have hall : ∀ x ∈ range q.1 \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₁,
          ∃ m n : ℕ, N₀ ≤ n ∧ N₀ ≤ m + 1 ∧ x = sparseFanRay (some m) n := by
        rintro _ ⟨⟨j, rfl⟩, hj_out⟩
        have hj_out₀ : q.1 j ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ :=
          fun h ↦ hj_out (Metric.ball_subset_ball hR₁_ge h)
        obtain ⟨hnot_none, hge_n⟩ := hR₀ j hj_out₀
        obtain ⟨d, n, hdn⟩ := mem_sparseFanSet_iff.mp (q.2.2.1 (mem_range_self j))
        cases d with
        | none => exact (hnot_none ⟨n, hdn⟩).elim
        | some m =>
          have hn_ge : N₀ ≤ n := hge_n m n hdn.symm
          have hm_ge : N₀ ≤ m := by
            by_contra hlt
            push Not at hlt
            have hj_m : q.1 j ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R_avoid m) :=
              fun h ↦ hj_out (Metric.ball_subset_ball (hR₁_lt m hlt) h)
            exact hR_avoid m j hj_m ⟨n * (m + 1), by rw [← sparseFanRay_eq_fanRay_some, hdn]⟩
          exact ⟨m, n, hn_ge, by omega, hdn.symm⟩
      obtain ⟨N, hN⟩ := q.2.2.2.2.1 R₁ hR₁_pos
      set R : ℕ := max (⌈R₁⌉₊ + 1) (max (⌈dist (q.1 N) 0⌉₊ + 1) (10 * M))
      have h10M_R : 10 * M ≤ R := (le_max_right _ _).trans (le_max_right _ _)
      have hR_gt_N : dist (q.1 N) 0 < (R : ℝ) := by
        have h1 : dist (q.1 N) 0 ≤ (⌈dist (q.1 N) 0⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈dist (q.1 N) 0⌉₊ + 1 : ℕ) : ℝ) ≤ (R : ℝ) :=
          Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
        push_cast at h2
        linarith
      have h2R_pos : (0 : ℝ) < (2 * R : ℝ) := by
        have : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
        have : 1 ≤ R := by omega
        positivity
      obtain ⟨N₂, hN₂⟩ := q.2.2.2.2.1 (2 * R : ℝ) h2R_pos
      set j := max N N₂
      have hj_dist : (2 * R : ℝ) ≤ dist (q.1 j) 0 := by
        have hout := (hN₂ j (le_max_right _ _)).1
        rwa [Metric.mem_ball, not_lt] at hout
      have hch := (hN j (le_max_left _ _)).2
      rw [isAlphaKChained_iff] at hch
      obtain ⟨L, v, hv0, hvL, hstep⟩ := exists_chain_of_reflTransGen hch.2.2
      have hv_mem : ∀ i ≤ L, v i ∈ range q.1 \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₁ := by
        intro i hi
        rcases lt_or_eq_of_le hi with hlt | rfl
        · exact (hstep i hlt).1
        · rw [hvL]; exact hch.2.1
      exact not_exists_high_chain_in_sparseFanSet K.2 h10M_R (by rwa [hv0]) (by rwa [hvL])
        (fun i hi ↦ hall (v i) (hv_mem i hi))
        (fun i hi ↦ isAlphaKClose_zero_iff.mp (hstep i hi).2.2)
    refine ⟨none, ?_⟩
    change
      alphaKEndToAlphaEnd 0 0 sparseFanSet ⟨1, zero_lt_one⟩
        (Quotient.mk (alphaKQuasiRaySetoid 0 0 1 sparseFanSet)
          ⟨sparseFanRay none, isAlphaKQuasiRay_sparseFanRay_none le_rfl⟩) =
      alphaKEndToAlphaEnd 0 0 sparseFanSet K (Quotient.mk (alphaKQuasiRaySetoid 0 0 K.1 _) q)
    apply Quotient.sound
    set L : ℝ := max K.1 ((N₀ : ℝ) + 1)
    have hKL : K.1 ≤ L := le_max_left _ _
    have hN₀L : (N₀ : ℝ) + 1 ≤ L := le_max_right _ _
    have h1L : (1 : ℝ) ≤ L := by
      have : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      linarith
    have hLhalf : (1 / 2 : ℝ) ≤ L := by linarith
    refine ⟨L, h1L, hKL, fun R hR ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := q.2.2.2.2.1 R hR
    obtain ⟨R₂, hR₂_ge, hR₂_lt⟩ := exists_bound_forall_lt N₁ (fun k ↦ dist (q.1 k) 0 + 1) R
    obtain ⟨j, hj_out₂, hj_case⟩ := hlow R₂ (lt_of_lt_of_le hR hR₂_ge)
    have hj_ge : N₁ ≤ j := by
      by_contra hlt
      push Not at hlt
      rw [Metric.mem_ball, not_lt] at hj_out₂
      linarith [hR₂_lt j hlt]
    have hj_out : q.1 j ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R :=
      fun h ↦ hj_out₂ (Metric.ball_subset_ball hR₂_ge h)
    have hbridge : ∃ k₀ : ℕ, R ≤ (k₀ : ℝ) ∧
        IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 L
          (sparseFanSet \ Metric.ball 0 R) (sparseFanRay none k₀) (q.1 j) := by
      rcases hj_case with ⟨k₀, hk₀⟩ | ⟨m, n, hmn, hn_lt⟩
      · refine ⟨k₀, ?_, ?_⟩
        · have hout := hj_out
          rw [← hk₀, Metric.mem_ball, sparseFanRay_eq_fanRay_none, dist_fanRay_zero, not_lt] at hout
          exact hout
        · rw [← hk₀]
          exact IsAlphaKChained.refl ⟨mem_sparseFanSet_iff.mpr ⟨none, k₀, rfl⟩, by rwa [hk₀]⟩
      · set k₀ := n * (m + 1)
        have hk₀_R : R ≤ (k₀ : ℝ) := by
          have hout := hj_out
          rw [hmn, Metric.mem_ball, dist_sparseFanRay_some_zero, not_lt] at hout
          exact hout
        have hclose : IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 L
            (sparseFanRay none k₀) (q.1 j) := by
          rw [hmn, isAlphaKClose_zero_iff, sparseFanRay_none, sparseFanRay_some, dist_comm,
            dist_smul₀, Real.norm_of_nonneg (Nat.cast_nonneg k₀)]
          have h1 : (k₀ : ℝ) * dist (fanDir (some m)) (fanDir none) ≤
              (k₀ : ℝ) * (1 / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (dist_fanDir_some_none_le m) (Nat.cast_nonneg k₀)
          have h2 : (k₀ : ℝ) * (1 / ((m : ℝ) + 1)) = (n : ℝ) := by
            simp only [k₀, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']
          have h3 : (n : ℝ) < (N₀ : ℝ) := Nat.cast_lt.mpr hn_lt
          linarith
        refine ⟨k₀, hk₀_R, hclose.isAlphaKChained
          ⟨mem_sparseFanSet_iff.mpr ⟨none, k₀, rfl⟩, ?_⟩
          ⟨q.2.2.1 (mem_range_self j), hj_out⟩⟩
        rw [Metric.mem_ball, sparseFanRay_eq_fanRay_none, dist_fanRay_zero, not_lt]
        exact hk₀_R
    obtain ⟨k₀, hk₀_R, hch_bridge⟩ := hbridge
    refine ⟨max N₁ (⌈R⌉₊ + 1), fun n hn ↦ ?_⟩
    have hn_N₁ : N₁ ≤ n := le_of_max_le_left hn
    have hn_R : R ≤ (n : ℝ) := by
      have h1 : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_right hn)
      push_cast at h1
      linarith [Nat.le_ceil R]
    have hch₁ : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 L
        (sparseFanSet \ Metric.ball 0 R) (sparseFanRay none n) (sparseFanRay none k₀) := by
      have h := isAlphaKChained_fanRay_outside (d := none) hLhalf hn_R hk₀_R
      exact h.mono_set
        (sdiff_subset_sdiff_left (subset_iUnion (fun d ↦ range (sparseFanRay d)) none))
    have hch₂ : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 L
        (sparseFanSet \ Metric.ball 0 R) (q.1 j) (q.1 n) :=
      (((hN₁ j hj_ge).2.symm.trans (hN₁ n hn_N₁).2).mono_set
        (sdiff_subset_sdiff_left q.2.2.1)).mono_K hKL
    exact (hch₁.trans hch_bridge).trans hch₂

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: the ray-end map
`sparseFanAlphaEnd` is a bijection $\mathrm{Option}\,\mathbb{N} \xrightarrow{\sim}
\mathcal{E}^0_\infty(X)$. -/
theorem example_5_7_sparseFanAlphaEnd_bijective : Function.Bijective sparseFanAlphaEnd :=
  ⟨example_5_7_sparseFanAlphaEnd_injective, example_5_7_sparseFanAlphaEnd_surjective⟩

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: the space of $0$-ends of the
sparse fan space carries the discrete topology. -/
theorem example_5_7_discreteTopology :
    DiscreteTopology (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet) := by
  have : DiscreteTopology (range sparseFanAlphaEnd) := example_5_7_discreteTopology_range
  rw [discreteTopology_iff_forall_isOpen]
  intro U
  have hopen : IsOpen (Subtype.val ⁻¹' U : Set (range sparseFanAlphaEnd)) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨V, hV, hVU⟩ := hopen
  have heq : V = U := by
    ext e
    obtain ⟨d, rfl⟩ := example_5_7_sparseFanAlphaEnd_surjective e
    have hmem := Set.ext_iff.mp hVU ⟨sparseFanAlphaEnd d, mem_range_self d⟩
    simpa only [mem_preimage] using hmem
  rwa [← heq]

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: the limit-ray $0$-end
`sparseFanAlphaEnd none` forms an open singleton in $\mathcal{E}^0_\infty(X)$. -/
theorem example_5_7_isOpen_singleton_none :
    IsOpen ({sparseFanAlphaEnd none} :
      Set (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet)) := by
  have := example_5_7_discreteTopology
  exact isOpen_discrete _

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: $\mathcal{E}^0_\infty(X)$ is
homeomorphic to `Option ℕ` equipped with the discrete topology `⊥`. -/
theorem example_5_7_homeomorph_discrete_option :
    Nonempty
      (@Homeomorph (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet) (Option ℕ)
        inferInstance ⊥) := by
  have := example_5_7_discreteTopology
  let _ : TopologicalSpace (Option ℕ) := ⊥
  have : DiscreteTopology (Option ℕ) := ⟨rfl⟩
  let e : Option ℕ ≃ AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet :=
    Equiv.ofBijective sparseFanAlphaEnd example_5_7_sparseFanAlphaEnd_bijective
  exact ⟨@Homeomorph.mk (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet) (Option ℕ)
    inferInstance ⊥ e.symm continuous_of_discreteTopology continuous_of_discreteTopology⟩

/-- **Example 5.7 (`\label{exsparsefan}`, `sparse.tex:1111–1113`)**: $\mathcal{E}^0_\infty(X)$ is a
countable discrete space, homeomorphic to `ℕ`. -/
theorem example_5_7_homeomorph_nat :
    Nonempty (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet ≃ₜ ℕ) := by
  have := example_5_7_discreteTopology
  let e₁ : Option ℕ ≃ AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 sparseFanSet :=
    Equiv.ofBijective sparseFanAlphaEnd example_5_7_sparseFanAlphaEnd_bijective
  let e₂ : Option ℕ ≃ ℕ :=
    { toFun := fun d ↦ match d with | none => 0 | some n => n + 1
      invFun := fun n ↦ match n with | 0 => none | k + 1 => some k
      left_inv := fun d ↦ by cases d <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  exact ⟨{
    toEquiv := e₁.symm.trans e₂
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology
  }⟩

end Papers.arxiv_2606_12202
