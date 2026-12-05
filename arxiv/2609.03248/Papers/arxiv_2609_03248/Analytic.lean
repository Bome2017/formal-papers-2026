module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Larry Ericksen, "Connections
   between colored restricted $b$-ary and ordinary partitions", arXiv:2609.03248,
   https://arxiv.org/abs/2609.03248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2609_03248.Core
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Complex Open-Disc Convergence and Infinite Products for $b$-ary Series

Analytic unit- and $1/r$-disc convergence, evaluation, self-similarity functional equation, and
unconditional infinite products over $\mathbb{C}$ for the $b$-ary formal product series
`bAryProductSeries` of `Papers.arxiv_2609_03248.Core`, supporting Karl Dilcher and Larry Ericksen,
*"Connections between colored restricted $b$-ary and ordinary partitions"* (`arXiv:2609.03248`).

## Main declarations
- `hasGaussNorm_bAryFactorSeries`, `onOpenDisc_bAryFactorSeries`,
  `onOpenDisc_prod_bAryFactorSeries`, `evalAt_bAryFactorSeries_eq_one_add_tsum`,
  `evalAt_bAryFactorSeries_const_one`, `evalAt_bAryFactorSeries_ite_le`.
- `norm_coeff_bAryProductSeries_le`, `onOpenDisc_bAryProductSeries`,
  `summable_norm_coeff_bAryProductSeries_mul_pow`, `summable_coeff_bAryProductSeries_mul_pow`,
  `hasSum_bAryProductSeries_evalAt`, `onOpenDisc_expand_of_le_one`, `evalAt_expand`.
- `evalAt_bAryProductSeries_eq_mul_evalAt_pow`, `multipliable_bAryProduct_complex`,
  `multipliable_bAryProduct_prod_complex`, `hasProd_bAryProduct_complex`,
  `evalAt_bAryProductSeries_eq_tprod`, `hasProd_bAryProduct_prod_complex`,
  `evalAt_bAryProductSeries_eq_tprod_prod`.
-/

@[expose] public section

open Filter
open scoped BigOperators Finset PowerSeries Topology

namespace Papers.arxiv_2609_03248

private lemma exp_sub_one_le_two_mul_core {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have hb := Real.exp_bound_div_one_sub_of_interval ht0 (by linarith : t < 1)
  have h2 : 1 / (1 - t) - 1 ≤ 2 * t := by
    rw [sub_le_iff_le_add, one_div, inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 - t)]
    nlinarith
  linarith

private lemma lt_pow_of_two_le {b : ℕ} (hb : 2 ≤ b) (j : ℕ) : j < b ^ j :=
  (Nat.lt_pow_self (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hb j)

/-- If `1 ≤ r` and `‖z k‖ ≤ r ^ k` for all `k ≥ 1`, then `bAryFactorSeries z` has finite Gauss
norm at radius `1 / r` (bounded by `1`). -/
theorem hasGaussNorm_bAryFactorSeries {r : ℝ} (hr : 1 ≤ r) {z : ℕ → ℂ}
    (hz : ∀ {k : ℕ}, 1 ≤ k → ‖z k‖ ≤ r ^ k) :
    (bAryFactorSeries z).HasGaussNorm norm (1 / r) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  have hrpos : 0 < r := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [coeff_bAryFactorSeries_of_pos z hk, one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (hz hk) (pow_nonneg hrpos.le k)

/-- If `1 ≤ r` and `‖z k‖ ≤ r ^ k` for `k ≥ 1`, then `bAryFactorSeries z` lies on the complex open
disc of radius `1 / r`. -/
theorem onOpenDisc_bAryFactorSeries {r : ℝ} (hr : 1 ≤ r) {z : ℕ → ℂ}
    (hz : ∀ {k : ℕ}, 1 ≤ k → ‖z k‖ ≤ r ^ k) :
    (bAryFactorSeries z).OnOpenDisc (1 / r) :=
  (hasGaussNorm_bAryFactorSeries hr hz).onOpenDisc

/-- The inner product `∏ i : Fin ρ, bAryFactorSeries (z i)` lies on the complex open disc of
radius `1 / r`. -/
theorem onOpenDisc_prod_bAryFactorSeries {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r) {z : Fin ρ → ℕ → ℂ}
    (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k) :
    (∏ i : Fin ρ, bAryFactorSeries (z i)).OnOpenDisc (1 / r) := by
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    rw [Fin.prod_univ_succ]
    exact (onOpenDisc_bAryFactorSeries hr (fun hk ↦ hz 0 hk)).mul (ih (fun i _ hk ↦ hz i.succ hk))

/-- Complex evaluation of `bAryFactorSeries z` at `q` inside `‖q‖ < 1 / r` equals
`1 + ∑' k : ℕ, z (k + 1) * q ^ (k + 1)`. -/
theorem evalAt_bAryFactorSeries_eq_one_add_tsum {r : ℝ} (hr : 1 ≤ r) {z : ℕ → ℂ}
    (hz : ∀ {k : ℕ}, 1 ≤ k → ‖z k‖ ≤ r ^ k) {q : ℂ} (hq : ‖q‖ < 1 / r) :
    (bAryFactorSeries z).evalAt q = 1 + ∑' k : ℕ, z (k + 1) * q ^ (k + 1) := by
  have hdisc := onOpenDisc_bAryFactorSeries hr hz
  have hsum : Summable fun n : ℕ ↦ PowerSeries.coeff n (bAryFactorSeries z) * q ^ n :=
    hdisc.summable_coeff_mul_pow hq
  rw [PowerSeries.evalAt_def]
  have h0 := hsum.tsum_eq_zero_add
  simpa [smul_eq_mul] using h0

/-- Complex evaluation of the constant-`1` factor series at `‖q‖ < 1` equals `(1 - q)⁻¹`. -/
theorem evalAt_bAryFactorSeries_const_one {q : ℂ} (hq : ‖q‖ < 1) :
    (bAryFactorSeries (fun _ ↦ (1 : ℂ))).evalAt q = (1 - q)⁻¹ := by
  rw [bAryFactorSeries_const_one, PowerSeries.evalAt_def]
  simpa [smul_eq_mul, Ring.inverse_eq_inv'] using
    (hasSum_geometric_of_norm_lt_one hq).tsum_eq

/-- Complex evaluation of the finite factor series `1 + q + ... + q ^ m` for every `q : ℂ`. -/
theorem evalAt_bAryFactorSeries_ite_le (m : ℕ) (q : ℂ) :
    (bAryFactorSeries (fun k ↦ if k ≤ m then (1 : ℂ) else 0)).evalAt q =
      ∑ k ∈ Finset.range (m + 1), q ^ k := by
  rw [PowerSeries.evalAt_def, tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [coeff_bAryFactorSeries_of_pos _ hkpos, ite_eq_left (by omega), smul_eq_mul, one_mul]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [coeff_bAryFactorSeries_of_pos _ (by omega), ite_eq_right (by omega), zero_smul]

private lemma norm_bAryFactorSeries_coeff_le {r : ℝ} {z : ℕ → ℂ}
    (hz : ∀ {k : ℕ}, 1 ≤ k → ‖z k‖ ≤ r ^ k) (k : ℕ) :
    ‖PowerSeries.coeff k (bAryFactorSeries z)‖ ≤ r ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [coeff_bAryFactorSeries_of_pos z hk]
    exact hz hk

/-- Coefficient norm bound on `bAryProductSeries`: if `1 ≤ r` and `‖z i k‖ ≤ r ^ k` (`1 ≤ k`),
then `‖coeff n F‖ ≤ weightedPartitionCount (bAryColorWeight b ρ) n * r ^ n`. -/
theorem norm_coeff_bAryProductSeries_le {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k) (n : ℕ) :
    ‖PowerSeries.coeff n (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i))‖ ≤
      (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) * r ^ n := by
  have hf : ∀ i, PowerSeries.constantCoeff (bAryFactorSeries (z i)) = 1 :=
    fun i ↦ constantCoeff_bAryFactorSeries _
  rw [coeff_bAryProductSeries_eq_sum_coloredPartition hb hf n]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n,
        ‖∏ p ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ)),
          PowerSeries.coeff (Λ.parts.count (b ^ p.1, p.2.1)) (bAryFactorSeries (z p.2))‖
      ≤ ∑ _Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n, r ^ n := by
        refine Finset.sum_le_sum fun Λ _ ↦ ?_
        rw [norm_prod]
        let s := Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ))
        let c : ℕ × Fin ρ → ℕ := fun p ↦ Λ.parts.count (b ^ p.1, p.2.1)
        calc ∏ p ∈ s, ‖PowerSeries.coeff (c p) (bAryFactorSeries (z p.2))‖
            ≤ ∏ p ∈ s, r ^ c p :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun p _ ↦ norm_bAryFactorSeries_coeff_le (hz p.2) (c p)
          _ = r ^ (∑ p ∈ s, c p) := Finset.prod_pow_eq_pow_sum s c r
          _ ≤ r ^ n := by
              refine pow_le_pow_right₀ hr ?_
              have hle_sum : ∑ p ∈ s, c p ≤ ∑ p ∈ s, b ^ p.1 * c p :=
                Finset.sum_le_sum fun p _ ↦
                  Nat.le_mul_of_pos_left (c p) (pow_pos (by omega : 0 < b) p.1)
              have hweighted : ∑ p ∈ s, b ^ p.1 * c p = n := by
                have hl := Finset.mem_weightedFinsuppAntidiag.mp
                  ((bAryColoredPartitionEquivWeightedAntidiag b hb ρ n Λ).2)
                exact hl.2
              omega
    _ = (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) * r ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Combinatorics.card_coloredPartition (bAryColorWeight b ρ) n]

/-- The infinite-product formal series `bAryProductSeries` lies on the complex open disc
`‖q‖ < 1 / r` whenever `1 ≤ r` and `‖z i k‖ ≤ r ^ k` (`1 ≤ k`). -/
theorem onOpenDisc_bAryProductSeries {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k) :
    (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).OnOpenDisc (1 / r) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro s hs hsr
  have hrpos : 0 < r := by linarith
  have hrs : ‖r * s‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hrpos.le hs.le)]
    calc r * s < r * (1 / r) := mul_lt_mul_of_pos_left hsr hrpos
      _ = 1 := mul_one_div_cancel hrpos.ne'
  have hsumm : Summable fun n : ℕ ↦
      (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) * (r * s) ^ n := by
    have hs' := (Combinatorics.summable_norm_weightedPartitionCount_mul_pow (𝕜 := ℝ)
      (hasPolyWeightGrowth_bAryColorWeight b ρ) hrs)
    refine hs'.congr fun n ↦ ?_
    have hnn : 0 ≤ (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) *
        (r * s) ^ n :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hrpos.le hs.le) n)
    rw [Real.norm_of_nonneg hnn]
  rw [PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hsumm.tendsto_atTop_zero
  calc ‖PowerSeries.coeff n (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i))‖ * s ^ n
      ≤ ((Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) * r ^ n) * s ^ n :=
        mul_le_mul_of_nonneg_right (norm_coeff_bAryProductSeries_le hb hr hz n) (pow_nonneg hs.le n)
    _ = (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) * (r * s) ^ n := by
        rw [mul_pow]; ring

/-- Absolute summability of the evaluated series `bAryProductSeries` on `‖q‖ < 1 / r`. -/
theorem summable_norm_coeff_bAryProductSeries_mul_pow {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ}
    (hr : 1 ≤ r) {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    Summable fun n : ℕ ↦
      ‖PowerSeries.coeff n (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)) * q ^ n‖ :=
  (onOpenDisc_bAryProductSeries hb hr hz).summable_norm_smul_pow hq

/-- Complex summability of the evaluated series `bAryProductSeries` on `‖q‖ < 1 / r`. -/
theorem summable_coeff_bAryProductSeries_mul_pow {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ}
    (hr : 1 ≤ r) {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    Summable fun n : ℕ ↦
      PowerSeries.coeff n (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)) * q ^ n :=
  (summable_norm_coeff_bAryProductSeries_mul_pow hb hr hz hq).of_norm

/-- `HasSum` for `bAryProductSeries` evaluated at `q` inside `‖q‖ < 1 / r`. -/
theorem hasSum_bAryProductSeries_evalAt {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    HasSum
      (fun n : ℕ ↦
        PowerSeries.coeff n (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)) * q ^ n)
      ((bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q) :=
  (onOpenDisc_bAryProductSeries hb hr hz).hasSum_evalAt hq

/-- Expansion `f ↦ f(X ^ m)` (`m ≥ 1`) preserves `OnOpenDisc R₀` when `R₀ ≤ 1`. -/
theorem onOpenDisc_expand_of_le_one {R : Type*} [NormedCommRing R] {f : R⟦X⟧} {R₀ : ℝ}
    (hf : f.OnOpenDisc R₀) (hR₀ : R₀ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    (PowerSeries.expand m (by omega) f).OnOpenDisc R₀ := by
  rw [PowerSeries.onOpenDisc_iff] at hf ⊢
  intro s hs hsR
  have hs1 : s < 1 := hsR.trans_le hR₀
  have hsm_pos : 0 < s ^ m := pow_pos hs m
  have hsm_lt : s ^ m < R₀ :=
    (pow_le_of_le_one hs.le hs1.le (by omega : m ≠ 0)).trans_lt hsR
  have hf_res := (PowerSeries.isRestricted_iff' _ _).mp (hf (s ^ m) hsm_pos hsm_lt)
  rw [PowerSeries.isRestricted_iff']
  rw [Metric.tendsto_atTop] at hf_res ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf_res ε hε
  refine ⟨m * N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hs.le k))]
  by_cases hd : m ∣ k
  · obtain ⟨j, rfl⟩ := hd
    have hjN : N ≤ j := Nat.le_of_mul_le_mul_left hk hm
    have hj := hN j hjN
    have hnn : 0 ≤ ‖PowerSeries.coeff j f‖ * (s ^ m) ^ j :=
      mul_nonneg (norm_nonneg _) (pow_nonneg hsm_pos.le j)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hj
    rwa [PowerSeries.coeff_expand_mul, pow_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd m (by omega) f hd, norm_zero, zero_mul]
    exact hε

/-- Complex evaluation of `PowerSeries.expand m _ f` at `q` (`1 ≤ m`) equals `f.evalAt (q ^ m)`. -/
theorem evalAt_expand (f : ℂ⟦X⟧) {m : ℕ} (hm : 1 ≤ m) (q : ℂ) :
    (PowerSeries.expand m (by omega) f).evalAt q = f.evalAt (q ^ m) := by
  have hm0 : m ≠ 0 := by omega
  have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ hm0
  have hsupp : Function.support
      (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.expand m hm0 f) * q ^ k) ⊆
      Set.range (fun j : ℕ ↦ m * j) := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hnd : ¬ m ∣ k := fun ⟨j, hj⟩ ↦ hnot ⟨j, hj.symm⟩
    exact hk (by rw [PowerSeries.coeff_expand_of_not_dvd m hm0 f hnd, zero_mul])
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def]
  simp_rw [smul_eq_mul]
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun j ↦ ?_
  rw [PowerSeries.coeff_expand_mul, pow_mul]

private lemma evalAt_finset_prod_of_onOpenDisc {ι : Type*} (s : Finset ι) {f : ι → ℂ⟦X⟧}
    {R₀ : ℝ} (hf : ∀ i ∈ s, (f i).OnOpenDisc R₀) {q : ℂ} (hq : ‖q‖ < R₀) :
    (∏ i ∈ s, f i).evalAt q = ∏ i ∈ s, (f i).evalAt q := by
  classical
  let g : ι → PowerSeries.OnOpenDisc.subring ℂ R₀ := fun i ↦
    if hi : i ∈ s then ⟨f i, PowerSeries.OnOpenDisc.mem_subring.mpr (hf i hi)⟩ else 1
  have hprod :
      (∏ i ∈ s, f i) = ((∏ i ∈ s, g i : PowerSeries.OnOpenDisc.subring ℂ R₀) : ℂ⟦X⟧) := by
    push_cast
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [g, hi]
  rw [hprod, ← PowerSeries.OnOpenDisc.evalAtHom_apply hq, map_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp [g, hi]

/-- Analytic functional equation on `‖q‖ < 1 / r`:
`F(q) = (∏ i, f_i(q)) * F(q ^ b)`. -/
theorem evalAt_bAryProductSeries_eq_mul_evalAt_pow {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ}
    (hr : 1 ≤ r) {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q =
      (∏ i : Fin ρ, (bAryFactorSeries (z i)).evalAt q) *
        (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt (q ^ b) := by
  let f : Fin ρ → ℂ⟦X⟧ := fun i ↦ bAryFactorSeries (z i)
  have hf : ∀ i, PowerSeries.constantCoeff (f i) = 1 := fun i ↦ constantCoeff_bAryFactorSeries _
  have hR₀ : 1 / r ≤ 1 := div_le_one_of_le₀ hr (by linarith)
  have hF_disc := onOpenDisc_bAryProductSeries hb hr hz
  have hG_disc := onOpenDisc_prod_bAryFactorSeries hr hz
  have hE_disc := onOpenDisc_expand_of_le_one hF_disc hR₀ (by omega : 1 ≤ b)
  calc (bAryProductSeries b hb f).evalAt q
      = ((∏ i : Fin ρ, f i) *
          PowerSeries.expand b (by omega) (bAryProductSeries b hb f)).evalAt q := by
        rw [← bAryProductSeries_eq_mul_expand hb hf]
    _ = (∏ i : Fin ρ, f i).evalAt q *
          (PowerSeries.expand b (by omega) (bAryProductSeries b hb f)).evalAt q :=
        hG_disc.evalAt_mul hE_disc hq
    _ = (∏ i : Fin ρ, (f i).evalAt q) * (bAryProductSeries b hb f).evalAt (q ^ b) := by
        rw [evalAt_finset_prod_of_onOpenDisc Finset.univ
            (fun i _ ↦ onOpenDisc_bAryFactorSeries hr (hz i)) hq,
          evalAt_expand _ (by omega : 1 ≤ b) q]

private lemma norm_bAryFactorSeries_evalAt_sub_one_le {r : ℝ} (hr : 1 ≤ r) {z : ℕ → ℂ}
    (hz : ∀ {k : ℕ}, 1 ≤ k → ‖z k‖ ≤ r ^ k) {w : ℂ} (hw : r * ‖w‖ ≤ 1 / 2) :
    ‖(bAryFactorSeries z).evalAt w - 1‖ ≤ 2 * r * ‖w‖ := by
  have hrpos : 0 < r := by linarith
  have hw_disc : ‖w‖ < 1 / r := by
    rw [lt_div_iff₀ hrpos, mul_comm]
    linarith
  have hrw_lt : r * ‖w‖ < 1 := by linarith
  have hgeom : HasSum (fun k : ℕ ↦ (r * ‖w‖) ^ (k + 1)) ((r * ‖w‖) * (1 - r * ‖w‖)⁻¹) := by
    have hg := hasSum_geometric_of_lt_one (mul_nonneg hrpos.le (norm_nonneg w)) hrw_lt
    simpa only [pow_succ'] using hg.mul_left (r * ‖w‖)
  have hsumm : Summable fun k : ℕ ↦ ‖z (k + 1) * w ^ (k + 1)‖ := by
    refine hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (hz (Nat.succ_pos k)) (pow_nonneg (norm_nonneg w) _)
  rw [evalAt_bAryFactorSeries_eq_one_add_tsum hr hz hw_disc, add_sub_cancel_left]
  calc ‖∑' k : ℕ, z (k + 1) * w ^ (k + 1)‖
      ≤ ∑' k : ℕ, ‖z (k + 1) * w ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' k : ℕ, (r * ‖w‖) ^ (k + 1) := by
        refine hsumm.tsum_le_tsum (fun k ↦ ?_) hgeom.summable
        rw [norm_mul, norm_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (hz (Nat.succ_pos k)) (pow_nonneg (norm_nonneg w) _)
    _ = (r * ‖w‖) * (1 - r * ‖w‖)⁻¹ := hgeom.tsum_eq
    _ ≤ (r * ‖w‖) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hrpos.le (norm_nonneg w))
        rw [inv_le_comm₀ (by linarith : 0 < 1 - r * ‖w‖) zero_lt_two]
        linarith
    _ = 2 * r * ‖w‖ := by ring

private lemma norm_q_pow_lt_one_div {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr : 1 ≤ r) {q : ℂ}
    (hq : ‖q‖ < 1 / r) (j : ℕ) : ‖q ^ (b ^ j)‖ < 1 / r := by
  have hq1 : ‖q‖ < 1 := hq.trans_le (div_le_one_of_le₀ hr (by linarith))
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg q) hq1.le (pow_ne_zero j (by omega))).trans_lt hq

private lemma summable_norm_bAryFactorSeries_sub_one {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr : 1 ≤ r)
    {z : ℕ → ℂ} (hz : ∀ {k : ℕ}, 1 ≤ k → ‖z k‖ ≤ r ^ k) {q : ℂ} (hq : ‖q‖ < 1 / r) :
    Summable fun j : ℕ ↦ ‖(bAryFactorSeries z).evalAt (q ^ (b ^ j)) - 1‖ := by
  have hrpos : 0 < r := by linarith
  have hq1 : ‖q‖ < 1 := hq.trans_le (div_le_one_of_le₀ hr (by linarith))
  have htend : Tendsto (fun j : ℕ ↦ r * ‖q‖ ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul r
  have hev : ∀ᶠ j : ℕ in atTop, r * ‖q ^ (b ^ j)‖ ≤ 1 / 2 := by
    filter_upwards [(tendsto_order.mp htend).2 (1 / 2) (by norm_num)] with j hj
    have hpow : ‖q‖ ^ (b ^ j) ≤ ‖q‖ ^ j :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le (lt_pow_of_two_le hb j).le
    rw [norm_pow]
    exact (mul_le_mul_of_nonneg_left hpow hrpos.le).trans hj.le
  have hgeom : Summable fun j : ℕ ↦ 2 * r * ‖q‖ ^ j :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left (2 * r)
  refine hgeom.of_norm_bounded_eventually_nat ?_
  filter_upwards [hev] with j hj
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hpow : ‖q‖ ^ (b ^ j) ≤ ‖q‖ ^ j :=
    pow_le_pow_of_le_one (norm_nonneg q) hq1.le (lt_pow_of_two_le hb j).le
  calc ‖(bAryFactorSeries z).evalAt (q ^ (b ^ j)) - 1‖
      ≤ 2 * r * ‖q ^ (b ^ j)‖ := norm_bAryFactorSeries_evalAt_sub_one_le hr hz hj
    _ = 2 * r * ‖q‖ ^ (b ^ j) := by rw [norm_pow]
    _ ≤ 2 * r * ‖q‖ ^ j := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Unconditional convergence (`Multipliable`) of the `j`-indexed infinite product
`∏ j, ∏ i, (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j))` on `‖q‖ < 1 / r`. -/
theorem multipliable_bAryProduct_complex {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    Multipliable fun j : ℕ ↦
      ∏ i : Fin ρ, (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j)) := by
  let x : ℕ → Fin ρ → ℂ := fun j i ↦ (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j)) - 1
  have hsum_x : Summable fun j : ℕ ↦ ∑ i : Fin ρ, ‖x j i‖ :=
    summable_sum fun i _ ↦ summable_norm_bAryFactorSeries_sub_one hb hr (hz i) hq
  have hev : ∀ᶠ j : ℕ in atTop, ∑ i : Fin ρ, ‖x j i‖ ≤ 1 / 2 :=
    ((tendsto_order.mp hsum_x.tendsto_atTop_zero).2 (1 / 2) (by norm_num)).mono
      fun _ h ↦ h.le
  have hsum_prod : Summable fun j : ℕ ↦
      ‖(∏ i : Fin ρ, (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j))) - 1‖ := by
    refine (hsum_x.mul_left 2).of_norm_bounded_eventually_nat ?_
    filter_upwards [hev] with j hj
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hprod_eq : (∏ i : Fin ρ, (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j))) =
        ∏ i : Fin ρ, (1 + x j i) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [x]
    rw [hprod_eq]
    refine (Finset.norm_prod_one_add_sub_one_le Finset.univ (x j)).trans ?_
    exact exp_sub_one_le_two_mul_core (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hj
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum_prod

/-- Unconditional double-product convergence (`Multipliable`) over `ℕ × Fin ρ` on `‖q‖ < 1 / r`.
-/
theorem multipliable_bAryProduct_prod_complex {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    Multipliable fun p : ℕ × Fin ρ ↦
      (bAryFactorSeries (z p.2)).evalAt (q ^ (b ^ p.1)) := by
  let g : ℕ × Fin ρ → ℝ := fun p ↦ ‖(bAryFactorSeries (z p.2)).evalAt (q ^ (b ^ p.1)) - 1‖
  have hg_i : ∀ i : Fin ρ, Summable fun j : ℕ ↦ g (j, i) := fun i ↦
    summable_norm_bAryFactorSeries_sub_one hb hr (hz i) hq
  have hg_sum : Summable g := by
    refine summable_of_sum_le (c := ∑ i : Fin ρ, ∑' j : ℕ, g (j, i))
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    let N := s.sup Prod.fst + 1
    have hsub : s ⊆ Finset.range N ×ˢ (Finset.univ : Finset (Fin ρ)) := fun p hp ↦
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.le_sup (f := Prod.fst) hp; omega),
         Finset.mem_univ _⟩
    calc ∑ p ∈ s, g p
        ≤ ∑ p ∈ Finset.range N ×ˢ (Finset.univ : Finset (Fin ρ)), g p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ i : Fin ρ, ∑ j ∈ Finset.range N, g (j, i) := by
          rw [Finset.sum_product_right]
      _ ≤ ∑ i : Fin ρ, ∑' j : ℕ, g (j, i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (hg_i i).sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hg_sum

private lemma norm_coeff_partialProd_le {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k) (N n : ℕ) :
    ‖PowerSeries.coeff n
      (∏ j ∈ Finset.range N,
        PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega))
          (∏ i : Fin ρ, bAryFactorSeries (z i)))‖ ≤
      (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) * r ^ n := by
  let sN := Finset.range N ×ˢ (Finset.univ : Finset (Fin ρ))
  let sn := Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ))
  let m : ℕ × Fin ρ → ℕ+ := fun p ↦ ⟨b ^ p.1, pow_pos (by omega : 0 < b) p.1⟩
  have hprod_eq :
      (∏ j ∈ Finset.range N,
        PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega))
          (∏ i : Fin ρ, bAryFactorSeries (z i))) =
        ∏ p ∈ sN, PowerSeries.expand (m p) (m p).ne_zero (bAryFactorSeries (z p.2)) := by
    rw [Finset.prod_product]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_prod]; rfl
  rw [hprod_eq, PowerSeries.coeff_prod_expand]
  have hsub : sN.weightedFinsuppAntidiag m n ⊆ sn.weightedFinsuppAntidiag m n := by
    intro l hl
    rw [Finset.mem_weightedFinsuppAntidiag] at hl ⊢
    have hsupp : l.support ⊆ sn := fun p hp ↦ by
      have hpos : 0 < l p := (Finsupp.mem_support_iff.mp hp).bot_lt
      have hmul := Finset.mul_le_of_mem_weightedFinsuppAntidiag
        (Finset.mem_weightedFinsuppAntidiag.mpr hl) p
      change b ^ p.1 * l p ≤ n at hmul
      have hbp : b ^ p.1 ≤ n := (Nat.le_mul_of_pos_right (b ^ p.1) hpos).trans hmul
      have hlt := lt_pow_of_two_le hb p.1
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩
    refine ⟨hsupp, ?_⟩
    calc ∑ p ∈ sn, (m p : ℕ) * l p
        = ∑ p ∈ l.support, (m p : ℕ) * l p := by
          symm
          exact Finset.sum_subset hsupp fun p _ hp ↦ by
            simp [Finsupp.notMem_support_iff.mp hp]
      _ = ∑ p ∈ sN, (m p : ℕ) * l p := by
          exact Finset.sum_subset hl.1 fun p _ hp ↦ by
            simp [Finsupp.notMem_support_iff.mp hp]
      _ = n := hl.2
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ sN.weightedFinsuppAntidiag m n,
        ‖∏ p ∈ sN, PowerSeries.coeff (l p) (bAryFactorSeries (z p.2))‖
      ≤ ∑ _l ∈ sN.weightedFinsuppAntidiag m n, r ^ n := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [norm_prod]
        calc ∏ p ∈ sN, ‖PowerSeries.coeff (l p) (bAryFactorSeries (z p.2))‖
            ≤ ∏ p ∈ sN, r ^ l p :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun p _ ↦ norm_bAryFactorSeries_coeff_le (hz p.2) (l p)
          _ = r ^ (∑ p ∈ sN, l p) := Finset.prod_pow_eq_pow_sum sN l r
          _ ≤ r ^ n := by
              refine pow_le_pow_right₀ hr ?_
              have hle : ∑ p ∈ sN, l p ≤ ∑ p ∈ sN, b ^ p.1 * l p :=
                Finset.sum_le_sum fun p _ ↦ Nat.le_mul_of_pos_left (l p)
                  (pow_pos (by omega : 0 < b) p.1)
              have hweighted : ∑ p ∈ sN, b ^ p.1 * l p = n :=
                (Finset.mem_weightedFinsuppAntidiag.mp hl).2
              omega
    _ = (#(sN.weightedFinsuppAntidiag m n) : ℝ) * r ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (#(sn.weightedFinsuppAntidiag m n) : ℝ) * r ^ n := by
        gcongr
    _ = (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) * r ^ n := by
        rw [← Combinatorics.card_coloredPartition (bAryColorWeight b ρ) n,
          Fintype.card_congr (bAryColoredPartitionEquivWeightedAntidiag b hb ρ n), Fintype.card_coe]

/-- Unconditional `HasProd` infinite-product identity on `‖q‖ < 1 / r`:
`∏_{j ≥ 0} ∏_i f_i(q^{b^j}) = F(q)`. -/
theorem hasProd_bAryProduct_complex {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    HasProd
      (fun j : ℕ ↦ ∏ i : Fin ρ, (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j)))
      ((bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q) := by
  rw [(multipliable_bAryProduct_complex hb hr hz hq).hasProd_iff_tendsto_nat]
  have hrpos : 0 < r := by linarith
  have hR₀ : 1 / r ≤ 1 := div_le_one_of_le₀ hr (by linarith)
  have hrq : ‖r * ‖q‖‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hrpos.le (norm_nonneg q)), ← lt_div_iff₀' hrpos]
    exact hq
  have hbound : Summable fun n : ℕ ↦
      (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) * (r * ‖q‖) ^ n := by
    have hs' := Combinatorics.summable_norm_weightedPartitionCount_mul_pow (𝕜 := ℝ)
      (hasPolyWeightGrowth_bAryColorWeight b ρ) hrq
    refine hs'.congr fun n ↦ ?_
    have hnn : 0 ≤ (Combinatorics.weightedPartitionCount (bAryColorWeight b ρ) n : ℝ) *
        (r * ‖q‖) ^ n :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hrpos.le (norm_nonneg q)) n)
    rw [Real.norm_of_nonneg hnn]
  let G : ℂ⟦X⟧ := ∏ i : Fin ρ, bAryFactorSeries (z i)
  let P : ℕ → ℂ⟦X⟧ := fun N ↦
    ∏ j ∈ Finset.range N, PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) G
  have hG_disc := onOpenDisc_prod_bAryFactorSeries hr hz
  have hP_eval : ∀ N, (P N).evalAt q =
      ∏ j ∈ Finset.range N, ∏ i : Fin ρ, (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j)) := by
    intro N
    dsimp only [P]
    have hP_prod := evalAt_finset_prod_of_onOpenDisc (Finset.range N)
      (f := fun j ↦ PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) G)
      (fun j _ ↦ onOpenDisc_expand_of_le_one hG_disc hR₀ (Nat.one_le_pow j b (by omega))) hq
    rw [hP_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hexp := evalAt_expand G (Nat.one_le_pow j b (by omega)) q
    change (PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) G).evalAt q = _
    rw [hexp]
    exact evalAt_finset_prod_of_onOpenDisc Finset.univ
      (fun i _ ↦ onOpenDisc_bAryFactorSeries hr (hz i)) (norm_q_pow_lt_one_div hb hr hq j)
  have htend : Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, PowerSeries.coeff n (P N) * q ^ n)
      atTop
      (𝓝 (∑' n : ℕ,
        PowerSeries.coeff n (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_) (Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with N hN
      have hf : ∀ i, PowerSeries.constantCoeff (bAryFactorSeries (z i)) = 1 :=
        fun i ↦ constantCoeff_bAryFactorSeries _
      rw [coeff_bAryProductSeries_eq_coeff_prod hb hf hN]
    · intro N n
      rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_coeff_partialProd_le hb hr hz N n)
        (pow_nonneg (norm_nonneg q) n)
  rw [PowerSeries.evalAt_def]
  simp_rw [smul_eq_mul]
  refine htend.congr fun N ↦ ?_
  simpa [PowerSeries.evalAt_def, smul_eq_mul] using hP_eval N

/-- Complex infinite-product evaluation identity on `‖q‖ < 1 / r`:
`∑' n, (coeff n F) * q ^ n = ∏' j, ∏ i, (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j))`. -/
theorem evalAt_bAryProductSeries_eq_tprod {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q =
      ∏' j : ℕ, ∏ i : Fin ρ, (bAryFactorSeries (z i)).evalAt (q ^ (b ^ j)) :=
  (hasProd_bAryProduct_complex hb hr hz hq).tprod_eq.symm

/-- Unconditional double `HasProd` identity over `ℕ × Fin ρ` on `‖q‖ < 1 / r`. -/
theorem hasProd_bAryProduct_prod_complex {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    HasProd
      (fun p : ℕ × Fin ρ ↦ (bAryFactorSeries (z p.2)).evalAt (q ^ (b ^ p.1)))
      ((bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q) := by
  have hm := multipliable_bAryProduct_prod_complex hb hr hz hq
  have hlim1 : Tendsto
      (fun N : ℕ ↦ ∏ p ∈ Finset.range N ×ˢ (Finset.univ : Finset (Fin ρ)),
        (bAryFactorSeries (z p.2)).evalAt (q ^ (b ^ p.1)))
      atTop
      (𝓝 ((bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q)) := by
    have h1 := (hasProd_bAryProduct_complex hb hr hz hq).tendsto_prod_nat
    refine h1.congr fun N ↦ ?_
    rw [Finset.prod_product]
  have hcof : Tendsto (fun N : ℕ ↦ Finset.range N ×ˢ (Finset.univ : Finset (Fin ρ)))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Prod.fst + 1, fun N hN p hp ↦ ?_⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.le_sup (f := Prod.fst) hp; omega),
       Finset.mem_univ _⟩
  have hlim2 := hm.hasProd.comp hcof
  have heq : (∏' p : ℕ × Fin ρ, (bAryFactorSeries (z p.2)).evalAt (q ^ (b ^ p.1))) =
      (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q :=
    tendsto_nhds_unique hlim2 hlim1
  rw [← heq]
  exact hm.hasProd

/-- Complex double infinite-product evaluation identity on `‖q‖ < 1 / r`. -/
theorem evalAt_bAryProductSeries_eq_tprod_prod {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q =
      ∏' p : ℕ × Fin ρ, (bAryFactorSeries (z p.2)).evalAt (q ^ (b ^ p.1)) :=
  (hasProd_bAryProduct_prod_complex hb hr hz hq).tprod_eq.symm

end Papers.arxiv_2609_03248
