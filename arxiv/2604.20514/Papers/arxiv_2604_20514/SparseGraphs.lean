module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import PaperLib.Probability.Combinatorics.ConfigurationModel.SimpleProbBase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Small-Set Sparsity and Edge Density for Sparse Random Graph Models

Verification of the small-set sparsity condition `(A1)` and asymptotic edge density for the three
sparse random graph ensembles in Andreas Klippel (`arXiv:2604.20514`): sparse Erdős–Rényi graphs
`G(n, λ / n)`, the simple bounded-degree configuration model, and random `d`-regular graphs
(`d ≥ 3`). All proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), using `SimpleGraph.configPairingMeasure_real_isSimplePairing_exp_lower` for the
uniform lower bound on configuration-model simplicity probability.

## Main declarations

- `Papers.arxiv_2604_20514.eventSparsity`: small-set sparsity event `E_n(η, ε)` on
  `SimpleGraph (Fin n)`.
- `Papers.arxiv_2604_20514.erEdgeProb`: clamped Erdős–Rényi edge probability `λ / n` in `[0, 1]`.
- `Papers.arxiv_2604_20514.tendsto_binomialRandom_real_eventSparsity`: small-set sparsity whp for
  `G(n, λ / n)` (`lem:A1-ER`).
- `Papers.arxiv_2604_20514.tendstoInMeasure_binomialRandom_edgeDensity`: convergence in
  probability of `|E(G_n)| / n` to `λ / 2` for `G(n, λ / n)` (`lem:ER-edge-density`).
- `Papers.arxiv_2604_20514.pairingInducedEdgeCount`,
  `Papers.arxiv_2604_20514.pairingEventSparsity`,
  `Papers.arxiv_2604_20514.tendsto_configPairingMeasure_real_pairingEventSparsity_filter`,
  `Papers.arxiv_2604_20514.tendsto_configPairingMeasure_real_pairingEventSparsity`: small-set
  sparsity whp in the bounded-degree pairing model (`lem:A1-CM-pairing`).
- `Papers.arxiv_2604_20514.tendsto_uniformPrescribedDegreeMeasure_real_eventSparsity`,
  `Papers.arxiv_2604_20514.tendsto_uniformPrescribedDegreeMeasure_real_eventSparsity_of_even`:
  small-set sparsity whp for the simple bounded-degree configuration model (`cor:A1-CM`).
- `Papers.arxiv_2604_20514.tendsto_rrg_real_eventSparsity`,
  `Papers.arxiv_2604_20514.tendsto_uniformOn_regular_real_eventSparsity`: small-set sparsity whp
  for random `d`-regular graphs with `d ≥ 3` (`cor:A1-RRG`).

## Source correspondence

- `main.tex`: Section 2.1 (`1412–1420`), Section 4
  (`lem:A1-ER` at `1424–1510`, `lem:A1-CM-pairing` at `1516–1668`, `cor:A1-CM` at `1670–1701`,
  `cor:A1-RRG` at `1705–1715`), and Section 5 (`lem:ER-edge-density` at `1925–1955`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_20514

open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped Topology ENNReal Finset BigOperators

public section

/-! ### 1. Sparsity events and Erdős–Rényi edge probability -/

/-- The small-set sparsity event `E_n(η, ε)` on `SimpleGraph (Fin n)`: every vertex subset `S`
with `|S| ≤ η * n` spans at most `(1 + ε) * |S|` induced edges. -/
def eventSparsity (n : ℕ) (η ε : ℝ) : Set (SimpleGraph (Fin n)) := by
  classical exact {G | smallSetSparsity G η ε}

lemma eventSparsity_def (n : ℕ) (η ε : ℝ) :
    eventSparsity n η ε = by classical exact {G | smallSetSparsity G η ε} := (rfl)

lemma mem_eventSparsity_iff {n : ℕ} {η ε : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ eventSparsity n η ε ↔ smallSetSparsity G η ε := by
  rw [eventSparsity_def, Set.mem_ofPred_eq]
  congr!

/-- Erdős–Rényi edge probability `λ / n` clamped to `unitInterval = [0, 1]`. -/
noncomputable def erEdgeProb (lam : ℝ) (n : ℕ) : unitInterval :=
  ⟨min (max (lam / n) 0) 1, by simp [le_min_iff]⟩

lemma erEdgeProb_def (lam : ℝ) (n : ℕ) :
    erEdgeProb lam n = ⟨min (max (lam / n) 0) 1, by simp [le_min_iff]⟩ := (rfl)

@[simp]
lemma coe_erEdgeProb (lam : ℝ) (n : ℕ) :
    (erEdgeProb lam n : ℝ) = min (max (lam / n) 0) 1 := (rfl)

lemma coe_erEdgeProb_eq_div {lam : ℝ} {n : ℕ} (hlam : 0 ≤ lam) (hn : lam ≤ n) :
    (erEdgeProb lam n : ℝ) = lam / n := by
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdiv_nonneg : 0 ≤ lam / n := div_nonneg hlam hn_nonneg
  have hdiv_le : lam / n ≤ 1 := by
    by_cases hn0 : (n : ℝ) = 0
    · simp [hn0]
    · exact (div_le_one (lt_of_le_of_ne hn_nonneg (Ne.symm hn0))).mpr hn
  rw [coe_erEdgeProb, max_eq_left hdiv_nonneg, min_eq_left hdiv_le]

lemma coe_erEdgeProb_le_div {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    (erEdgeProb lam n : ℝ) ≤ lam / n := by
  have hdiv_nonneg : 0 ≤ lam / n := div_nonneg hlam (Nat.cast_nonneg n)
  rw [coe_erEdgeProb, max_eq_left hdiv_nonneg]
  exact min_le_left _ _

/-! ### 2. Shared tail-sum and union-bound sparsity helpers -/

private lemma nat_sq_le_four_mul_two_pow (k : ℕ) : k ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 3 with hm | hm
    · interval_cases m <;> norm_num
    · have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := h1
        _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (m + 1) := by rw [pow_succ']; ring

private lemma tendsto_log2_div_self_zero :
    Tendsto (fun n : ℕ ↦ (Nat.log 2 n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ ((Nat.log 2 n : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow : (Nat.log 2 n) ^ 2 ≤ 4 * n :=
      (nat_sq_le_four_mul_two_pow _).trans
        (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega)))
    have hpowR : ((Nat.log 2 n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hpow
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    nlinarith
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (((Nat.log 2 n : ℝ) / (n : ℝ)) ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private lemma choose_mul_rpow_le {A eps : ℝ} (hA : 0 < A) (_heps : 0 < eps)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n.choose k : ℝ) * (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) ≤
      (Real.exp 1 * A * A ^ eps * ((k : ℝ) / n) ^ eps) ^ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hchoose : (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
    have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := Nat.choose_le_pow_div k n
    have h2 : (n : ℝ) ^ k / (Nat.factorial k : ℝ) =
        ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
      rw [div_pow]; field_simp
    have h3 : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ (Real.exp 1) ^ k :=
      (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k).trans_eq
        (by rw [← Real.exp_nat_mul]; simp)
    calc (n.choose k : ℝ) ≤ ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) :=
          h1.trans_eq h2
      _ ≤ ((n : ℝ) / k) ^ k * (Real.exp 1) ^ k := by gcongr
      _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring
  have hrpow_eq : (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) =
      (A * ((k : ℝ) / n)) ^ k * (A ^ eps * ((k : ℝ) / n) ^ eps) ^ k := by
    have hsplit : (1 + eps) * (k : ℝ) = (k : ℝ) + eps * (k : ℝ) := by ring
    rw [hsplit, Real.rpow_add (by positivity), Real.rpow_natCast,
      Real.rpow_mul (by positivity), Real.rpow_natCast, Real.mul_rpow hA.le (by positivity)]
  rw [hrpow_eq]
  calc (n.choose k : ℝ) * ((A * ((k : ℝ) / n)) ^ k * (A ^ eps * ((k : ℝ) / n) ^ eps) ^ k)
      ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k *
          ((A * ((k : ℝ) / n)) ^ k * (A ^ eps * ((k : ℝ) / n) ^ eps) ^ k) := by gcongr
    _ = ((Real.exp 1 * (n : ℝ) / (k : ℝ)) * (A * ((k : ℝ) / n)) *
          (A ^ eps * ((k : ℝ) / n) ^ eps)) ^ k := by rw [← mul_assoc, ← mul_pow, ← mul_pow]
    _ = (Real.exp 1 * A * A ^ eps * ((k : ℝ) / n) ^ eps) ^ k := by congr 1; field_simp

private lemma sum_range_half_pow_le (m : ℕ) : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]

private lemma sum_Icc_half_pow_le {a b : ℕ} :
    ∑ k ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ (k - a) ≤ 2 := by
  have hinj : Set.InjOn (fun k : ℕ ↦ k - a) (Finset.Icc a b : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    dsimp only at hxy
    omega
  have hsub : (Finset.Icc a b).image (fun k : ℕ ↦ k - a) ⊆ Finset.range (b + 1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  calc ∑ k ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ (k - a)
      = ∑ j ∈ (Finset.Icc a b).image (fun k ↦ k - a), (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h)]
    _ ≤ ∑ j ∈ Finset.range (b + 1), (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 2 := sum_range_half_pow_le (b + 1)

private lemma tendsto_binomial_sparsity_sum_zero {A eps eta : ℝ}
    (hA : 0 < A) (heps : 0 < eps) (heta0 : 0 < eta)
    (heta_small : Real.exp 1 * A * A ^ eps * eta ^ eps ≤ 1 / 2) :
    Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.Icc 1 (Nat.floor (eta * n)),
        (n.choose k : ℝ) * (A * ((k : ℝ) / n)) ^ ((1 + eps) * k)) atTop (𝓝 0) := by
  set C : ℝ := Real.exp 1 * A * A ^ eps
  have hC : 0 < C := by positivity
  set r : ℕ → ℝ := fun n ↦ C * ((Nat.log 2 n : ℝ) / (n : ℝ)) ^ eps
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ eps = 0 := Real.zero_rpow heps.ne'
    have hpow := (Real.continuous_rpow_const heps.le).continuousAt.tendsto.comp
      tendsto_log2_div_self_zero
    rw [h0] at hpow
    simpa [r] using tendsto_const_nhds.mul hpow
  have hbound : ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Finset.Icc 1 (Nat.floor (eta * n)),
        (n.choose k : ℝ) * (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) ≤
      2 * r n + 2 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      hr_tend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hrn
    set M : ℕ := Nat.floor (eta * n)
    set K₀ : ℕ := Nat.log 2 n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdisj : Disjoint (Finset.Icc 1 (min M K₀)) (Finset.Icc (K₀ + 1) M) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have hsplit : Finset.Icc 1 M ⊆ Finset.Icc 1 (min M K₀) ∪ Finset.Icc (K₀ + 1) M := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_union] at hk ⊢; omega
    have hsum_le : ∑ k ∈ Finset.Icc 1 M,
        (n.choose k : ℝ) * (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) ≤
        ∑ k ∈ Finset.Icc 1 (min M K₀), (C * ((k : ℝ) / n) ^ eps) ^ k +
        ∑ k ∈ Finset.Icc (K₀ + 1) M, (C * ((k : ℝ) / n) ^ eps) ^ k := by
      calc ∑ k ∈ Finset.Icc 1 M, (n.choose k : ℝ) * (A * ((k : ℝ) / n)) ^ ((1 + eps) * k)
          ≤ ∑ k ∈ Finset.Icc 1 M, (C * ((k : ℝ) / n) ^ eps) ^ k :=
            Finset.sum_le_sum fun k hk ↦ choose_mul_rpow_le hA heps hn (Finset.mem_Icc.mp hk).1
        _ ≤ ∑ k ∈ Finset.Icc 1 (min M K₀) ∪ Finset.Icc (K₀ + 1) M,
              (C * ((k : ℝ) / n) ^ eps) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ by positivity
        _ = _ := Finset.sum_union hdisj
    have hlow_sum : ∑ k ∈ Finset.Icc 1 (min M K₀), (C * ((k : ℝ) / n) ^ eps) ^ k ≤ 2 * r n := by
      calc ∑ k ∈ Finset.Icc 1 (min M K₀), (C * ((k : ℝ) / n) ^ eps) ^ k
          ≤ ∑ k ∈ Finset.Icc 1 (min M K₀), r n * (1 / 2 : ℝ) ^ (k - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_mem := Finset.mem_Icc.mp hk
            have hkK0 : (k : ℝ) ≤ K₀ := by exact_mod_cast le_trans hk_mem.2 (min_le_right _ _)
            have hrk : C * ((k : ℝ) / n) ^ eps ≤ r n := by dsimp only [r]; gcongr
            calc (C * ((k : ℝ) / n) ^ eps) ^ k ≤ (r n) ^ k :=
                  pow_le_pow_left₀ (by positivity) hrk k
              _ = r n * (r n) ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_mem.1]
              _ ≤ r n * (1 / 2 : ℝ) ^ (k - 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrn (k - 1))
                    (by positivity)
        _ = r n * ∑ k ∈ Finset.Icc 1 (min M K₀), (1 / 2 : ℝ) ^ (k - 1) := by rw [← Finset.mul_sum]
        _ ≤ r n * 2 := mul_le_mul_of_nonneg_left sum_Icc_half_pow_le (by positivity)
        _ = 2 * r n := mul_comm _ _
    have hhigh_sum : ∑ k ∈ Finset.Icc (K₀ + 1) M, (C * ((k : ℝ) / n) ^ eps) ^ k ≤ 2 / (n : ℝ) := by
      calc ∑ k ∈ Finset.Icc (K₀ + 1) M, (C * ((k : ℝ) / n) ^ eps) ^ k
          ≤ ∑ k ∈ Finset.Icc (K₀ + 1) M, (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkM : (k : ℝ) ≤ eta * n :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
            have hkn : (k : ℝ) / n ≤ eta := (div_le_iff₀ hn_pos).mpr hkM
            have hbase : C * ((k : ℝ) / n) ^ eps ≤ 1 / 2 :=
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hkn heps.le)
                hC.le).trans heta_small
            exact pow_le_pow_left₀ (by positivity) hbase k
        _ = (1 / 2 : ℝ) ^ (K₀ + 1) *
              ∑ k ∈ Finset.Icc (K₀ + 1) M, (1 / 2 : ℝ) ^ (k - (K₀ + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hk).1]
        _ ≤ (1 / 2 : ℝ) ^ (K₀ + 1) * 2 :=
            mul_le_mul_of_nonneg_left sum_Icc_half_pow_le (by positivity)
        _ ≤ (1 / (n : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_right (half_pow_log2_succ_le hn) (by norm_num)
        _ = 2 / (n : ℝ) := by ring
    linarith
  have hrhs : Tendsto (fun n : ℕ ↦ 2 * r n + 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hr_tend).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hbound

private lemma tendsto_sparsity_one_of_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (l : Filter ℕ) (hl_top : l ≤ atTop)
    (hl_prob : ∀ᶠ n in l, IsProbabilityMeasure (μ n))
    (eta eps A : ℝ) (hA : 0 < A) (heps : 0 < eps) (heta0 : 0 < eta)
    (heta_small : Real.exp 1 * A * A ^ eps * eta ^ eps ≤ 1 / 2)
    (count : ∀ n, Ω n → Finset (Fin n) → ℕ) (h_empty : ∀ n ω, count n ω ∅ = 0)
    (h_meas : ∀ n, MeasurableSet {ω | ∀ S : Finset (Fin n),
      (S.card : ℝ) ≤ eta * n → (count n ω S : ℝ) ≤ (1 + eps) * S.card})
    (h_bound : ∀ᶠ (n : ℕ) in l, 1 ≤ n ∧
      ∀ k ∈ Finset.Icc 1 (Nat.floor (eta * n)),
        ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (μ n).real {ω | (1 + eps) * k < (count n ω S : ℝ)} ≤
            (A * ((k : ℝ) / n)) ^ ((1 + eps) * k)) :
    Tendsto (fun n ↦ (μ n).real {ω | ∀ S : Finset (Fin n),
      (S.card : ℝ) ≤ eta * n → (count n ω S : ℝ) ≤ (1 + eps) * S.card}) l (𝓝 1) := by
  let E : ∀ n, Set (Ω n) := fun n ↦ {ω | ∀ S : Finset (Fin n),
    (S.card : ℝ) ≤ eta * n → (count n ω S : ℝ) ≤ (1 + eps) * S.card}
  have hcompl_le : ∀ᶠ n in l, (μ n).real (E n)ᶜ ≤
      ∑ k ∈ Finset.Icc 1 (Nat.floor (eta * n)),
        (n.choose k : ℝ) * (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) := by
    filter_upwards [hl_prob, h_bound] with n hprob ⟨_, hb⟩
    set M : ℕ := Nat.floor (eta * n)
    have hsub : (E n)ᶜ ⊆ ⋃ k ∈ Finset.Icc 1 M, ⋃ S ∈ Finset.univ.powersetCard k,
        {ω : Ω n | (1 + eps) * k < (count n ω S : ℝ)} := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      rcases hω with ⟨S, hS_card, hS_edge⟩
      have hk1 : 1 ≤ S.card := by
        by_contra h0
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hS0; simp [h_empty n ω] at hS_edge
      exact Set.mem_iUnion₂.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hS_card⟩,
        Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hS_edge⟩⟩
    have huni : (μ n).real (E n)ᶜ ≤ ∑ k ∈ Finset.Icc 1 M,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (μ n).real {ω | (1 + eps) * k < (count n ω S : ℝ)} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _))
    refine huni.trans (Finset.sum_le_sum fun k hk ↦ ?_)
    calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (μ n).real {ω | (1 + eps) * k < (count n ω S : ℝ)}
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) := Finset.sum_le_sum fun S hS ↦ hb k hk S hS
      _ = (n.choose k : ℝ) * (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hcompl_tend : Tendsto (fun n ↦ (μ n).real (E n)ᶜ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_binomial_sparsity_sum_zero hA heps heta0 heta_small).mono_left hl_top)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hcompl_le
  have hev : ∀ᶠ n in l, (μ n).real (E n) = 1 - (μ n).real (E n)ᶜ := by
    filter_upwards [hl_prob] with n _
    rw [probReal_compl_eq_one_sub (h_meas n)]
    ring
  have h1 : Tendsto (fun n ↦ 1 - (μ n).real (E n)ᶜ) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_tend
  exact h1.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### 3. Sparse Erdős–Rényi graphs (`lem:A1-ER`, `lem:ER-edge-density`) -/

private noncomputable def subsetEdgePairs {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : Finset (Sym2 V) := by
  classical exact Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S

private lemma subsetEdgePairs_not_diag {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) {e : Sym2 V} (he : e ∈ subsetEdgePairs S) : ¬ e.IsDiag := by
  classical exact (Finset.mem_filter.mp he).2.1

private lemma card_subsetEdgePairs {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (subsetEdgePairs S).card = S.card.choose 2 := by
  classical
  have hinj : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
    Sym2.map.injective Subtype.val_injective
  have heq : (Finset.univ.filter fun e : Sym2 S ↦ ¬ e.IsDiag).map ⟨Sym2.map Subtype.val, hinj⟩ =
      subsetEdgePairs S := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, subsetEdgePairs]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Subtype.ext_iff] at he' ⊢
        refine ⟨he', fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact Subtype.coe_prop _
    · rintro ⟨hnd, hmem⟩
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨s(⟨u, hmem u (Sym2.mem_mk_left u v)⟩, ⟨v, hmem v (Sym2.mem_mk_right u v)⟩),
          ?_, rfl⟩
        simp only [Sym2.mk_isDiag_iff] at hnd ⊢
        exact fun h ↦ hnd (congrArg Subtype.val h)
  rw [← heq, Finset.card_map, ← Fintype.card_subtype (fun e : Sym2 S ↦ ¬ e.IsDiag),
    Sym2.card_subtype_not_diag, Fintype.card_coe]

private lemma inducedEdgeCount_eq_card_filter_subsetEdgePairs {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (S : Finset V) :
    inducedEdgeCount G S = #(G.edgeFinset.filter (· ∈ subsetEdgePairs S)) := by
  classical
  rw [inducedEdgeCount_def]
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_edgeFinset, subsetEdgePairs, Finset.mem_univ, true_and]
  exact ⟨fun ⟨he, h⟩ ↦ ⟨he, G.not_isDiag_of_mem_edgeSet he, h⟩, fun ⟨he, _, h⟩ ↦ ⟨he, h⟩⟩

/-- **Small-set sparsity for sparse Erdős–Rényi graphs** (`lem:A1-ER`, `main.tex:1424–1430`):
for fixed `λ > 0` and `ε > 0`, there exists `η > 0` such that `G(n, λ / n)` satisfies `(A1)`
at scale `(η, ε)` with probability tending to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_real_eventSparsity {lam eps : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps) :
    ∃ eta > 0,
      Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb lam n)).real (eventSparsity n eta eps))
        atTop (𝓝 1) := by
  classical
  set A : ℝ := Real.exp 1 * lam / (2 * (1 + eps))
  have hA : 0 < A := by positivity
  set C : ℝ := Real.exp 1 * A * A ^ eps
  have hC : 0 < C := by positivity
  set eta : ℝ := min (2 * (1 + eps) / lam) ((1 / (2 * C)) ^ (1 / eps))
  have heta0 : 0 < eta := by positivity
  refine ⟨eta, heta0, ?_⟩
  have heta_lam : lam * eta / 2 ≤ 1 + eps := by
    have h1 := (le_div_iff₀ hlam).mp (min_le_left (2 * (1 + eps) / lam) ((1 / (2 * C)) ^ (1 / eps)))
    linarith
  have heta_small : C * eta ^ eps ≤ 1 / 2 := by
    have h2 : eta ^ eps ≤ ((1 / (2 * C)) ^ (1 / eps)) ^ eps :=
      Real.rpow_le_rpow heta0.le (min_le_right _ _) heps.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel heps.ne', Real.rpow_one] at h2
    exact (mul_le_mul_of_nonneg_left h2 hC.le).trans_eq (by field_simp)
  have hev_eq : (fun n : ℕ ↦ (G(Fin n, erEdgeProb lam n)).real (eventSparsity n eta eps)) =
      fun n : ℕ ↦ (G(Fin n, erEdgeProb lam n)).real {G : SimpleGraph (Fin n) |
        ∀ S : Finset (Fin n), (S.card : ℝ) ≤ eta * n →
          (inducedEdgeCount G S : ℝ) ≤ (1 + eps) * S.card} := by
    ext n; congr 1; ext G; rw [mem_eventSparsity_iff, smallSetSparsity_iff, Fintype.card_fin]; rfl
  rw [hev_eq]
  refine tendsto_sparsity_one_of_bound (fun n ↦ G(Fin n, erEdgeProb lam n)) atTop le_rfl
    (Eventually.of_forall fun _ ↦ inferInstance) eta eps A hA heps heta0 heta_small
    (fun n G S ↦ inducedEdgeCount G S) (fun n G ↦ inducedEdgeCount_empty G)
    (fun _ ↦ MeasurableSet.of_discrete) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  refine ⟨hn, fun k hk S hS ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_mem := Finset.mem_Icc.mp hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_mem.1
  have hk_eta : (k : ℝ) ≤ eta * n :=
    (Nat.cast_le.mpr hk_mem.2).trans (Nat.floor_le (by positivity))
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hsub : {G : SimpleGraph (Fin n) | (1 + eps) * k < (inducedEdgeCount G S : ℝ)} ⊆
      {G : SimpleGraph (Fin n) |
        (1 + eps) * k ≤ (#(G.edgeFinset.filter (· ∈ subsetEdgePairs S)) : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [← inducedEdgeCount_eq_card_filter_subsetEdgePairs]
    exact hG.le
  have hchoose2 : ((subsetEdgePairs S).card : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    rw [card_subsetEdgePairs, hScard, Nat.choose_two_right]
    have hnat : 2 * (k * (k - 1) / 2) ≤ k * k :=
      (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
    have hreal : (2 : ℝ) * (k * (k - 1) / 2 : ℕ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast hnat.trans_eq (by ring)
    linarith
  have hlam_bound : (erEdgeProb lam n : ℝ) * ((subsetEdgePairs S).card : ℝ) ≤
      lam * (k : ℝ) ^ 2 / (2 * n) :=
    (mul_le_mul (coe_erEdgeProb_le_div hlam.le n) hchoose2 (Nat.cast_nonneg _)
      (div_nonneg hlam.le hn_pos.le)).trans_eq (by ring)
  have ht_ge : lam * (k : ℝ) ^ 2 / (2 * n) ≤ (1 + eps) * k := by
    have hkn : (k : ℝ) / n ≤ eta := (div_le_iff₀ hn_pos).mpr hk_eta
    calc lam * (k : ℝ) ^ 2 / (2 * n) = (lam * ((k : ℝ) / n) / 2) * k := by ring
      _ ≤ (lam * eta / 2) * k := by gcongr
      _ ≤ (1 + eps) * k := mul_le_mul_of_nonneg_right heta_lam hk_pos.le
  have hpen := binomialRandom_real_card_edgeFinset_filter_ge_le_rpow_mul_exp
    (erEdgeProb lam n) (subsetEdgePairs S) (fun e he ↦ subsetEdgePairs_not_diag S he)
    hlam_bound ht_ge (by positivity)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hpen.trans_eq (by congr 1; dsimp only [A]; field_simp))

/-- **Edge density for sparse Erdős–Rényi graphs** (`lem:ER-edge-density`, `main.tex:1925–1931`):
under `G(n, λ / n)` with `λ ≥ 0`, the edge density `|E(G_n)| / n` converges in probability to
`λ / 2` as `n → ∞`. -/
theorem tendstoInMeasure_binomialRandom_edgeDensity {lam : ℝ} (hlam : 0 ≤ lam)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      (G(Fin n, erEdgeProb lam n)).real
        {G : SimpleGraph (Fin n) |
          δ ≤ |((by classical exact G.edgeFinset.card : ℕ) : ℝ) / n - lam / 2|})
      atTop (𝓝 0) := by
  classical
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hzero : ∀ n : ℕ, (G(Fin n, erEdgeProb 0 n)).real
        {G : SimpleGraph (Fin n) |
          δ ≤ |((by classical exact G.edgeFinset.card : ℕ) : ℝ) / n - 0 / 2|} = 0 := by
      intro n
      have hbot : ∀ {inst : Fintype (⊥ : SimpleGraph (Fin n)).edgeSet},
          (@SimpleGraph.edgeFinset (Fin n) ⊥ inst).card = 0 := by
        intro inst
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          simp only [mem_edgeFinset, edgeSet_bot, Set.mem_empty_iff_false] at he)
      have hp0 : erEdgeProb 0 n = 0 := Subtype.ext (by simp [erEdgeProb_def])
      rw [hp0, binomialRandom_zero, measureReal_def,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem]
      · exact ENNReal.toReal_zero
      · rw [Set.mem_ofPred_eq]
        rw [hbot]
        simpa using hδ
    simp_rw [hzero]
    exact tendsto_const_nhds
  · set δ' : ℝ := min 1 (δ / (2 * lam))
    have hδ'0 : 0 < δ' := by positivity
    have hδ'1 : δ' ≤ 1 := min_le_left _ _
    have hδ'le : δ' ≤ δ / (2 * lam) := min_le_right _ _
    let μ : ℕ → ℝ := fun n ↦ (erEdgeProb lam n : ℝ) * ((Fintype.card (Fin n)).choose 2 : ℝ)
    have hμ_eq : ∀ᶠ n : ℕ in atTop, μ n = lam / 2 * ((n : ℝ) - 1) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil lam + 1)] with n hn
      have hn_ge : lam ≤ n :=
        (Nat.le_ceil lam).trans (by exact_mod_cast (by omega : Nat.ceil lam ≤ n))
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      dsimp only [μ]
      rw [coe_erEdgeProb_eq_div hlam hn_ge, Fintype.card_fin, Nat.cast_choose_two]
      field_simp
    have hμ_tend : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-μ n * δ' ^ 2 / 3)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 := Filter.tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop
        (show 0 < lam / 2 * δ' ^ 2 / 3 by positivity))
      have hlin : Tendsto (fun n : ℕ ↦ -(lam / 2 * ((n : ℝ) - 1)) * δ' ^ 2 / 3) atTop atBot :=
        h2.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
      have h3 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(lam / 2 * ((n : ℝ) - 1)) * δ' ^ 2 / 3))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
      exact h3.congr' (hμ_eq.mono fun n hn ↦ by dsimp only; rw [hn])
    have hbound : ∀ᶠ n : ℕ in atTop,
        (G(Fin n, erEdgeProb lam n)).real
          {G : SimpleGraph (Fin n) |
            δ ≤ |((by classical exact G.edgeFinset.card : ℕ) : ℝ) / n - lam / 2|} ≤
          2 * Real.exp (-μ n * δ' ^ 2 / 3) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (max lam (lam / δ)) + 2), hμ_eq] with n hn hμn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hlam_δ : lam / δ ≤ n :=
        ((le_max_right lam (lam / δ)).trans (Nat.le_ceil _)).trans
          (by exact_mod_cast (by omega : Nat.ceil (max lam (lam / δ)) ≤ n))
      have hlam_2n : lam / (2 * n) ≤ δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hδ).mp hlam_δ
        linarith
      have hsub : {G : SimpleGraph (Fin n) |
          δ ≤ |((by classical exact G.edgeFinset.card : ℕ) : ℝ) / n - lam / 2|} ⊆
          {G : SimpleGraph (Fin n) | δ' * μ n < |(#G.edgeFinset : ℝ) - μ n|} := by
        intro G hG
        simp only [Set.mem_ofPred_eq] at hG ⊢
        have hcard_eq : (by classical exact G.edgeFinset.card) = #G.edgeFinset := by convert rfl
        rw [hcard_eq] at hG
        have hid : (#G.edgeFinset : ℝ) / n - lam / 2 =
            ((#G.edgeFinset : ℝ) - μ n) / n - lam / (2 * n) := by
          rw [hμn]; field_simp; ring
        have htri : |(#G.edgeFinset : ℝ) / n - lam / 2| ≤
            |(#G.edgeFinset : ℝ) - μ n| / n + lam / (2 * n) := by
          rw [hid]
          calc |((#G.edgeFinset : ℝ) - μ n) / n - lam / (2 * n)|
              ≤ |((#G.edgeFinset : ℝ) - μ n) / n| + |lam / (2 * n)| := abs_sub _ _
            _ = |(#G.edgeFinset : ℝ) - μ n| / n + lam / (2 * n) := by
                rw [abs_div, abs_of_pos hn_pos, abs_of_nonneg (div_nonneg hlam (by positivity))]
        have hge_mul : (δ / 2) * n ≤ |(#G.edgeFinset : ℝ) - μ n| :=
          (le_div_iff₀ hn_pos).mp (by linarith)
        have hμ_le : μ n ≤ lam / 2 * n := by rw [hμn]; linarith
        have hδ'μ_le : δ' * μ n ≤ (δ / 4) * n := by
          calc δ' * μ n ≤ (δ / (2 * lam)) * (lam / 2 * n) :=
                mul_le_mul hδ'le hμ_le
                  (by rw [hμn]; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]) (by positivity)
            _ = (δ / 4) * n := by field_simp; ring
        nlinarith
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (binomialRandom_real_card_edgeFinset_sub_ge_le (erEdgeProb lam n) hδ'0.le hδ'1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hμ_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-! ### 4. Bounded-degree configuration model and random regular graphs -/

/-- Number of internal edges induced by `S` in a configuration-model pairing `σ` on `HalfEdge d`,
equal to half the number of half-edges in `S` whose partner also lies in `S`. -/
def pairingInducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (perm : Equiv.Perm (HalfEdge d)) (S : Finset V) : ℕ :=
  (#(Finset.univ.filter fun h : HalfEdge d ↦ h.1 ∈ S ∧ (perm h).1 ∈ S)) / 2

lemma pairingInducedEdgeCount_def {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (perm : Equiv.Perm (HalfEdge d)) (S : Finset V) :
    pairingInducedEdgeCount d perm S =
      (#(Finset.univ.filter fun h : HalfEdge d ↦ h.1 ∈ S ∧ (perm h).1 ∈ S)) / 2 := (rfl)

@[simp]
lemma pairingInducedEdgeCount_empty {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (perm : Equiv.Perm (HalfEdge d)) :
    pairingInducedEdgeCount d perm ∅ = 0 := by
  simp [pairingInducedEdgeCount_def]

/-- On a simple pairing `perm`, `pairingInducedEdgeCount d perm S` equals the induced edge count of
the induced simple graph `pairingToSimpleGraph perm`. -/
theorem pairingInducedEdgeCount_eq_inducedEdgeCount_of_isSimplePairing
    {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {perm : Equiv.Perm (HalfEdge d)}
    (hperm : IsSimplePairing perm) (S : Finset V) :
    pairingInducedEdgeCount d perm S = inducedEdgeCount (pairingToSimpleGraph perm) S := by
  classical
  let G := pairingToSimpleGraph perm
  let H_in : Finset (HalfEdge d) :=
    Finset.univ.filter fun h : HalfEdge d ↦ h.1 ∈ S ∧ (perm h).1 ∈ S
  let E_in : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S
  let f : HalfEdge d → Sym2 V := fun h ↦ s(h.1, (perm h).1)
  have hmaps : Set.MapsTo f (H_in : Set (HalfEdge d)) (E_in : Set (Sym2 V)) := fun h hh ↦ by
    simp only [H_in, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [E_in, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]
    exact ⟨hperm.pairingToSimpleGraph_adj.mpr ⟨h.2, rfl⟩,
      fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> tauto⟩
  have hfib : ∀ e ∈ E_in, #(H_in.filter fun h ↦ f h = e) = 2 := by
    intro e he
    simp only [E_in, Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨k, hk⟩ := hperm.pairingToSimpleGraph_adj.mp he.1
      let h₁ : HalfEdge d := ⟨u, k⟩
      let h₂ : HalfEdge d := perm h₁
      have hne : h₁ ≠ h₂ := fun heq ↦ hperm.fst_apply_ne h₁ (congrArg Sigma.fst heq).symm
      have h2fst : h₂.1 = v := hk
      have h2snd : (perm h₂).1 = u := by
        change (perm (perm h₁)).1 = u; rw [hperm.isPairing.apply_apply]
      have hpair : H_in.filter (fun h ↦ f h = s(u, v)) = {h₁, h₂} := by
        ext h
        simp only [Finset.mem_filter, H_in, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hf⟩
          rcases Sym2.eq_iff.mp hf with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
          · exact Or.inl (hperm.eq_of_fst_eq hfst (hsnd.trans hk.symm))
          · exact Or.inr (hperm.eq_of_fst_eq (hfst.trans h2fst.symm) (hsnd.trans h2snd.symm))
        · rintro (rfl | rfl)
          · exact ⟨⟨he.2 u (Sym2.mem_mk_left u v), hk ▸ he.2 v (Sym2.mem_mk_right u v)⟩,
              by simp [f, h₁, hk]⟩
          · exact ⟨⟨h2fst ▸ he.2 v (Sym2.mem_mk_right u v), h2snd ▸ he.2 u (Sym2.mem_mk_left u v)⟩,
              by simp [f, h2fst, h2snd, Sym2.eq_swap]⟩
      rw [hpair, Finset.card_pair hne]
  have hcard : #H_in = #E_in * 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul]
  rw [pairingInducedEdgeCount_def, inducedEdgeCount_def]
  change #H_in / 2 = #E_in
  rw [hcard, Nat.mul_div_cancel _ (by norm_num)]

/-- The small-set sparsity event `E_n(η, ε)` on configuration-model pairings
`Equiv.Perm (HalfEdge d)`. -/
def pairingEventSparsity (n : ℕ) (d : Fin n → ℕ) (η ε : ℝ) :
    Set (Equiv.Perm (HalfEdge d)) :=
  {perm | ∀ S : Finset (Fin n), (S.card : ℝ) ≤ η * n →
    (pairingInducedEdgeCount d perm S : ℝ) ≤ (1 + ε) * S.card}

lemma pairingEventSparsity_def (n : ℕ) (d : Fin n → ℕ) (η ε : ℝ) :
    pairingEventSparsity n d η ε =
      {perm | ∀ S : Finset (Fin n), (S.card : ℝ) ≤ η * n →
        (pairingInducedEdgeCount d perm S : ℝ) ≤ (1 + ε) * S.card} := (rfl)

lemma mem_pairingEventSparsity_iff {n : ℕ} {d : Fin n → ℕ} {η ε : ℝ}
    {perm : Equiv.Perm (HalfEdge d)} :
    perm ∈ pairingEventSparsity n d η ε ↔
      ∀ S : Finset (Fin n), (S.card : ℝ) ≤ η * n →
        (pairingInducedEdgeCount d perm S : ℝ) ≤ (1 + ε) * S.card := Iff.rfl

private lemma prod_odd_mul_two_pow_mul_factorial (m : ℕ) :
    (∏ j ∈ Finset.range m, (2 * j + 1)) * (2 ^ m * Nat.factorial m) = Nat.factorial (2 * m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    calc (∏ j ∈ Finset.range k, (2 * j + 1)) * (2 * k + 1) *
          (2 ^ k * 2 * ((k + 1) * Nat.factorial k))
        = (2 * k + 1 + 1) * ((2 * k + 1) *
            ((∏ j ∈ Finset.range k, (2 * j + 1)) * (2 ^ k * Nat.factorial k))) := by ring
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * Nat.factorial (2 * k)) := by rw [ih]

private lemma prod_odd_eq_mul_desc (N m : ℕ) (hmN : m ≤ N) :
    ∏ i ∈ Finset.range N, (2 * i + 1) =
      (∏ i ∈ Finset.range (N - m), (2 * i + 1)) *
        ∏ j ∈ Finset.range m, (2 * N - 1 - 2 * j) := by
  have hsplit : N = (N - m) + m := by omega
  conv_lhs => rw [hsplit, Finset.prod_range_add]
  congr 1
  rw [← Finset.prod_range_reflect (fun j ↦ 2 * (N - m + j) + 1) m]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have := Finset.mem_range.mp hj
  omega

private lemma exists_subset_paired_of_le_pairingInducedEdgeCount
    {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {perm : Equiv.Perm (HalfEdge d)}
    (hperm : IsPairing perm) {S : Finset V} {m : ℕ}
    (hm : m ≤ pairingInducedEdgeCount d perm S) :
    ∃ A ∈ (Finset.univ.filter fun h : HalfEdge d ↦ h.1 ∈ S).powersetCard (2 * m),
      ∃ rho ∈ pairingFinset {x : HalfEdge d // x ∈ A},
        ∀ x : {x : HalfEdge d // x ∈ A}, perm x.1 = (rho x).1 := by
  classical
  let H_S : Finset (HalfEdge d) := Finset.univ.filter fun h : HalfEdge d ↦ h.1 ∈ S
  let K : Finset (HalfEdge d) := H_S.filter fun h ↦ (perm h).1 ∈ S
  have hK_pres : ∀ h ∈ K, perm h ∈ K := fun h hh ↦ by
    simp only [K, H_S, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact ⟨hh.2, by rw [hperm.apply_apply]; exact hh.1⟩
  let e : HalfEdge d ≃ Fin (Fintype.card (HalfEdge d)) := Fintype.equivFin (HalfEdge d)
  let K₁ : Finset (HalfEdge d) := K.filter fun h ↦ e h < e (perm h)
  let K₂ : Finset (HalfEdge d) := K.filter fun h ↦ e (perm h) < e h
  have hdisj : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun h h1 h2 ↦ by
    simp only [K₁, K₂, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
  have hunion : K₁ ∪ K₂ = K := by
    ext h; simp only [K₁, K₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h' ↦ h'.elim And.left And.left, fun hK ↦ ?_⟩
    rcases lt_or_gt_of_ne (fun heq ↦ hperm.apply_ne h (e.injective heq).symm) with hlt | hgt
    · exact Or.inl ⟨hK, hlt⟩
    · exact Or.inr ⟨hK, hgt⟩
  have hcard12 : #K₁ = #K₂ :=
    Finset.card_bij (fun h _ ↦ perm h)
      (fun h hh ↦ by
        simp only [K₁, K₂, Finset.mem_filter] at hh ⊢
        exact ⟨hK_pres h hh.1, by rw [hperm.apply_apply]; exact hh.2⟩)
      (fun _ _ _ _ heq ↦ perm.injective heq)
      (fun h hh ↦ by
        simp only [K₁, K₂, Finset.mem_filter] at hh ⊢
        exact ⟨perm h, ⟨hK_pres h hh.1, by rw [hperm.apply_apply]; exact hh.2⟩,
          hperm.apply_apply h⟩)
  have hmK₁ : m ≤ #K₁ := by
    have hK_card : #K = 2 * #K₁ := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard12]; ring
    have hK_div : #K / 2 = pairingInducedEdgeCount d perm S := by
      rw [pairingInducedEdgeCount_def]; congr 2; ext h
      simp only [K, H_S, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  obtain ⟨B, hBK₁, hBcard⟩ := Finset.exists_subset_card_eq hmK₁
  let A : Finset (HalfEdge d) := B ∪ B.image perm
  have hdisjB : Disjoint B (B.image perm) := Finset.disjoint_left.mpr fun x hxB hxIm ↦ by
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hxIm
    have hy1 := hBK₁ hyB
    exact Finset.disjoint_left.mp hdisj (hBK₁ hxB)
      (by simp only [K₁, K₂, Finset.mem_filter] at hy1 ⊢
          exact ⟨hK_pres y hy1.1, by rw [hperm.apply_apply]; exact hy1.2⟩)
  have hA_sub : A ⊆ H_S := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxB | hxIm
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hBK₁ hxB)).1).1
    · obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hxIm
      exact (Finset.mem_filter.mp (hK_pres y (Finset.mem_filter.mp (hBK₁ hyB)).1)).1
  have hA_card : #A = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisjB, Finset.card_image_of_injective _ perm.injective,
      hBcard]; ring
  have hA_pres : ∀ x ∈ A, perm x ∈ A := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxB | hxIm
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem perm hxB)
    · obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hxIm
      rw [hperm.apply_apply]; exact Finset.mem_union_left _ hyB
  let rho : Equiv.Perm {x : HalfEdge d // x ∈ A} :=
    { toFun := fun x ↦ ⟨perm x.1, hA_pres x.1 x.2⟩
      invFun := fun x ↦ ⟨perm x.1, hA_pres x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (hperm.apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (hperm.apply_apply x.1) }
  exact ⟨A, Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩, rho,
    mem_pairingFinset.mpr ⟨fun x ↦ Subtype.ext (hperm.apply_apply x.1),
      fun x hx ↦ hperm.apply_ne x.1 (congrArg Subtype.val hx)⟩, fun _ ↦ rfl⟩

private lemma configPairingMeasure_real_pairingInducedEdgeCount_ge_le
    {n : ℕ} (d : Fin n → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    (heven : Even (∑ i, d i)) (S : Finset (Fin n)) {m : ℕ} (hm : 1 ≤ m)
    (hm_lt : 2 * m < ∑ i, d i) :
    (configPairingMeasure d).real {perm | m ≤ pairingInducedEdgeCount d perm S} ≤
      ((Real.exp 1 * ((∑ i ∈ S, d i : ℕ) : ℝ) ^ 2) /
        (2 * (m : ℝ) * (((∑ i, d i : ℕ) : ℝ) - 2 * (m : ℝ)))) ^ m := by
  classical
  set M_n : ℕ := ∑ i, d i
  set D_S : ℕ := ∑ i ∈ S, d i
  let H_S : Finset (HalfEdge d) := Finset.univ.filter fun h : HalfEdge d ↦ h.1 ∈ S
  have hH_S_card : #H_S = D_S := by
    have hbij : #H_S = #(S.sigma fun i ↦ (Finset.univ : Finset (Fin (d i)))) :=
      Finset.card_bij (fun h _ ↦ ⟨h.1, h.2⟩)
        (fun h hh ↦ Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hh).2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Sigma.ext (Sigma.mk.inj_iff.mp h).1 (Sigma.mk.inj_iff.mp h).2)
        (fun x hx ↦ ⟨⟨x.1, x.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hx).1⟩, rfl⟩)
    rw [hbij, Finset.card_sigma]; simp [D_S]
  have hcard_half : Fintype.card (HalfEdge d) = M_n := card_halfEdge d
  obtain ⟨N, hN⟩ := heven
  have hM_eq : M_n = 2 * N := by omega
  have hmN : m ≤ N := by omega
  let P := pairingFinset (HalfEdge d)
  let E : Finset (Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun perm ↦ m ≤ pairingInducedEdgeCount d perm S
  have hmeas_eq : (configPairingMeasure d).real {perm | m ≤ pairingInducedEdgeCount d perm S} =
      (#(P ∩ E) : ℝ) / (#P : ℝ) := by
    have hset : ({perm : Equiv.Perm (HalfEdge d) | m ≤ pairingInducedEdgeCount d perm S} :
        Set (Equiv.Perm (HalfEdge d))) = (E : Set (Equiv.Perm (HalfEdge d))) := by
      ext perm; simp [E]
    rw [configPairingMeasure_def, measureReal_def, hset,
      ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hP_card : #P = ∏ j ∈ Finset.range N, (2 * j + 1) :=
    card_pairingFinset_eq_prod (hcard_half.trans hM_eq)
  set Q : ℕ := ∏ j ∈ Finset.range (N - m), (2 * j + 1)
  set R : ℕ := ∏ j ∈ Finset.range m, (2 * j + 1)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ by omega)
  have hPE_le : #(P ∩ E) ≤ D_S.choose (2 * m) * R * Q := by
    let U := (H_S.powersetCard (2 * m)).biUnion fun A ↦
      (pairingFinset {x : HalfEdge d // x ∈ A}).biUnion fun rho ↦
        P.filter fun perm ↦ ∀ x : {x : HalfEdge d // x ∈ A}, perm x.1 = (rho x).1
    have hsub : P ∩ E ⊆ U := fun perm hperm ↦ by
      simp only [Finset.mem_inter, E, Finset.mem_filter, Finset.mem_univ, true_and] at hperm
      obtain ⟨A, hA, rho, hrho, hag⟩ :=
        exists_subset_paired_of_le_pairingInducedEdgeCount (mem_pairingFinset.mp hperm.1) hperm.2
      simp only [U, Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨A, hA, rho, hrho, hperm.1, hag⟩
    have hterm : ∀ A ∈ H_S.powersetCard (2 * m),
        ∑ rho ∈ pairingFinset {x : HalfEdge d // x ∈ A},
          #(P.filter fun perm ↦ ∀ x : {x : HalfEdge d // x ∈ A}, perm x.1 = (rho x).1) = R * Q := by
      intro A hA
      have hA_card : #A = 2 * m := (Finset.mem_powersetCard.mp hA).2
      have hA_ty : Fintype.card {x : HalfEdge d // x ∈ A} = 2 * m := by
        rw [Fintype.card_coe, hA_card]
      have hAc_ty : Fintype.card {x : HalfEdge d // x ∉ A} = 2 * (N - m) := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hA_card, hcard_half, hM_eq]; omega
      have h1 : ∀ rho ∈ pairingFinset {x : HalfEdge d // x ∈ A},
          #(P.filter fun perm ↦ ∀ x : {x : HalfEdge d // x ∈ A}, perm x.1 = (rho x).1) = Q :=
        fun rho hrho ↦ by
          rw [card_pairingFinset_filter_agreesOn (mem_pairingFinset.mp hrho),
            card_pairingFinset_eq_prod hAc_ty]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, card_pairingFinset_eq_prod hA_ty]
    calc #(P ∩ E) ≤ #U := Finset.card_le_card hsub
      _ ≤ ∑ A ∈ H_S.powersetCard (2 * m), ∑ rho ∈ pairingFinset {x : HalfEdge d // x ∈ A},
            #(P.filter fun perm ↦ ∀ x : {x : HalfEdge d // x ∈ A}, perm x.1 = (rho x).1) :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
      _ = ∑ _A ∈ H_S.powersetCard (2 * m), R * Q := Finset.sum_congr rfl hterm
      _ = D_S.choose (2 * m) * R * Q := by
          rw [Finset.sum_const, Finset.card_powersetCard, hH_S_card, smul_eq_mul]; ring
  have hP_ge : Q * (M_n - 2 * m) ^ m ≤ #P := by
    rw [hP_card, prod_odd_eq_mul_desc N m hmN]
    refine Nat.mul_le_mul_left Q ?_
    calc (M_n - 2 * m) ^ m = ∏ _j ∈ Finset.range m, (M_n - 2 * m) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range m, (2 * N - 1 - 2 * j) :=
          Finset.prod_le_prod fun j hj ↦ by have := Finset.mem_range.mp hj; omega
  have hnum_le : D_S.choose (2 * m) * R * (2 ^ m * Nat.factorial m) ≤ D_S ^ (2 * m) := by
    calc D_S.choose (2 * m) * R * (2 ^ m * Nat.factorial m)
        = D_S.choose (2 * m) * Nat.factorial (2 * m) := by
            rw [mul_assoc, prod_odd_mul_two_pow_mul_factorial]
      _ = D_S.descFactorial (2 * m) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      _ ≤ D_S ^ (2 * m) := Nat.descFactorial_le_pow D_S (2 * m)
  have hsub_pos : (0 : ℝ) < (M_n : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (M_n : ℝ) := by exact_mod_cast hm_lt
    linarith
  have hsub_cast : ((M_n - 2 * m : ℕ) : ℝ) = (M_n : ℝ) - 2 * (m : ℝ) := by
    rw [Nat.cast_sub hm_lt.le]; push_cast; rfl
  have hP_pos : (0 : ℝ) < #P := by
    rw [hP_card]; exact Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ by omega)
  have h1 : (#(P ∩ E) : ℝ) / (#P : ℝ) ≤
      (D_S.choose (2 * m) * R : ℝ) / ((M_n : ℝ) - 2 * (m : ℝ)) ^ m := by
    have hP_geR : (Q : ℝ) * ((M_n : ℝ) - 2 * (m : ℝ)) ^ m ≤ (#P : ℝ) := by
      rw [← hsub_cast]; exact_mod_cast hP_ge
    calc (#(P ∩ E) : ℝ) / (#P : ℝ) ≤ (D_S.choose (2 * m) * R * Q : ℝ) / (#P : ℝ) := by
          gcongr; exact_mod_cast hPE_le
      _ ≤ (D_S.choose (2 * m) * R * Q : ℝ) / ((Q : ℝ) * ((M_n : ℝ) - 2 * (m : ℝ)) ^ m) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP_geR
      _ = (D_S.choose (2 * m) * R : ℝ) / ((M_n : ℝ) - 2 * (m : ℝ)) ^ m := by field_simp
  have h2 : (D_S.choose (2 * m) * R : ℝ) / ((M_n : ℝ) - 2 * (m : ℝ)) ^ m ≤
      (D_S : ℝ) ^ (2 * m) /
        ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ((M_n : ℝ) - 2 * (m : ℝ)) ^ m) := by
    have hnum_leR : (D_S.choose (2 * m) * R : ℝ) * ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) ≤
        (D_S : ℝ) ^ (2 * m) := by exact_mod_cast hnum_le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hnum_leR
      (by positivity : 0 ≤ ((M_n : ℝ) - 2 * (m : ℝ)) ^ m)]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfac : (1 : ℝ) / (Nat.factorial m : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    have hle := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
    have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul]; simp
    rw [hexp, div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial m : ℝ))] at hle
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h3 : (D_S : ℝ) ^ (2 * m) /
      ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ((M_n : ℝ) - 2 * (m : ℝ)) ^ m) ≤
      ((Real.exp 1 * (D_S : ℝ) ^ 2) / (2 * (m : ℝ) * ((M_n : ℝ) - 2 * (m : ℝ)))) ^ m := by
    calc (D_S : ℝ) ^ (2 * m) /
          ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ((M_n : ℝ) - 2 * (m : ℝ)) ^ m)
        = (1 / (Nat.factorial m : ℝ)) *
            ((D_S : ℝ) ^ 2 / (2 * ((M_n : ℝ) - 2 * (m : ℝ)))) ^ m := by
          rw [div_pow, pow_mul, mul_pow]; field_simp
      _ ≤ (Real.exp 1 / (m : ℝ)) ^ m *
            ((D_S : ℝ) ^ 2 / (2 * ((M_n : ℝ) - 2 * (m : ℝ)))) ^ m :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = ((Real.exp 1 * (D_S : ℝ) ^ 2) / (2 * (m : ℝ) * ((M_n : ℝ) - 2 * (m : ℝ)))) ^ m := by
          rw [← mul_pow]; congr 1; field_simp
  exact hmeas_eq.trans_le (h1.trans (h2.trans h3))

/-- **Small-set sparsity for the bounded-degree configuration pairing model** (`lem:A1-CM-pairing`,
`main.tex:1516–1668`, filter form along even total degrees): if `1 ≤ d n i ≤ Δ` for all `n, i`,
then for every `ε > 0` there exists `η > 0` such that the pairing model satisfies `(A1)` at scale
`(η, ε)` with probability tending to `1` along `atTop ⊓ Filter.principal {n | Even (∑ i, d n i)}`.
-/
theorem tendsto_configPairingMeasure_real_pairingEventSparsity_filter
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    [∀ n, MeasurableSpace (Equiv.Perm (HalfEdge (d n)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (HalfEdge (d n)))]
    {eps : ℝ} (heps : 0 < eps) :
    ∃ eta > 0,
      Tendsto (fun n : ℕ ↦
          (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps))
        (atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}) (𝓝 1) := by
  classical
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  set A : ℝ := Real.exp 1 * (Δ : ℝ) ^ 2 / (1 + eps)
  have hA : 0 < A := by positivity
  set C : ℝ := Real.exp 1 * A * A ^ eps
  have hC : 0 < C := by positivity
  set eta : ℝ := min (1 / (4 * (2 + eps)))
    (min ((1 + eps) / (Real.exp 1 * (Δ : ℝ) ^ 2)) ((1 / (2 * C)) ^ (1 / eps)))
  have heta0 : 0 < eta := by positivity
  refine ⟨eta, heta0, ?_⟩
  have heta_half : 2 * (2 + eps) * eta ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * (2 + eps))).mp
      (min_le_left (1 / (4 * (2 + eps)))
        (min ((1 + eps) / (Real.exp 1 * (Δ : ℝ) ^ 2)) ((1 / (2 * C)) ^ (1 / eps))))
    linarith
  have heta_A : A * eta ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < Real.exp 1 * (Δ : ℝ) ^ 2)).mp
      ((min_le_right (1 / (4 * (2 + eps)))
        (min ((1 + eps) / (Real.exp 1 * (Δ : ℝ) ^ 2)) ((1 / (2 * C)) ^ (1 / eps)))).trans
        (min_le_left ((1 + eps) / (Real.exp 1 * (Δ : ℝ) ^ 2)) ((1 / (2 * C)) ^ (1 / eps))))
    dsimp only [A]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  have heta_small : C * eta ^ eps ≤ 1 / 2 := by
    have h2 : eta ^ eps ≤ ((1 / (2 * C)) ^ (1 / eps)) ^ eps :=
      Real.rpow_le_rpow heta0.le ((min_le_right _ _).trans (min_le_right _ _)) heps.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel heps.ne', Real.rpow_one] at h2
    exact (mul_le_mul_of_nonneg_left h2 hC.le).trans_eq (by field_simp)
  let l : Filter ℕ := atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}
  have hl_prob : ∀ᶠ n in l, IsProbabilityMeasure (configPairingMeasure (d n)) :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hev ↦
      isProbabilityMeasure_configPairingMeasure hev)
  have hev_eq : (fun n : ℕ ↦
      (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps)) =
      fun n : ℕ ↦ (configPairingMeasure (d n)).real {perm : Equiv.Perm (HalfEdge (d n)) |
        ∀ S : Finset (Fin n), (S.card : ℝ) ≤ eta * n →
          (pairingInducedEdgeCount (d n) perm S : ℝ) ≤ (1 + eps) * S.card} :=
    funext fun n ↦ congrArg _ (Set.ext fun perm ↦ mem_pairingEventSparsity_iff)
  rw [hev_eq]
  refine tendsto_sparsity_one_of_bound (fun n ↦ configPairingMeasure (d n)) l inf_le_left
    hl_prob eta eps A hA heps heta0 heta_small
    (fun n perm S ↦ pairingInducedEdgeCount (d n) perm S)
    (fun n perm ↦ pairingInducedEdgeCount_empty (d n) perm)
    (fun _ ↦ MeasurableSet.of_discrete) ?_
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn heven
  have _ : IsProbabilityMeasure (configPairingMeasure (d n)) :=
    isProbabilityMeasure_configPairingMeasure heven
  refine ⟨hn, fun k hk S hS ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_mem := Finset.mem_Icc.mp hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_mem.1
  have hk_eta : (k : ℝ) ≤ eta * n :=
    (Nat.cast_le.mpr hk_mem.2).trans (Nat.floor_le (by positivity))
  set m : ℕ := Nat.ceil ((1 + eps) * k)
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by nlinarith)
  have hm_ge : (1 + eps) * k ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ (2 + eps) * k := by
    have hceil_lt := Nat.ceil_lt_add_one (a := (1 + eps) * k) (by positivity)
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_mem.1
    linarith
  have hM_ge_n : (n : ℝ) ≤ ((∑ i : Fin n, d n i : ℕ) : ℝ) := by
    have hnat : n ≤ ∑ i : Fin n, d n i :=
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, d n i := Finset.sum_le_sum fun i _ ↦ hd_lo n i
    exact_mod_cast hnat
  have hm2_half : 2 * (m : ℝ) ≤ (n : ℝ) / 2 := by
    calc 2 * (m : ℝ) ≤ 2 * ((2 + eps) * k) := by linarith
      _ ≤ 2 * (2 + eps) * (eta * n) := by nlinarith
      _ = (2 * (2 + eps) * eta) * n := by ring
      _ ≤ (1 / 2) * n := mul_le_mul_of_nonneg_right heta_half hn_pos.le
      _ = (n : ℝ) / 2 := by ring
  have hm_lt : 2 * m < ∑ i : Fin n, d n i := by
    have hR : (2 * m : ℝ) < (∑ i : Fin n, d n i : ℕ) := by linarith
    exact_mod_cast hR
  have hM_sub_ge : (n : ℝ) / 2 ≤ ((∑ i : Fin n, d n i : ℕ) : ℝ) - 2 * (m : ℝ) := by linarith
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hD_le : ((∑ i ∈ S, d n i : ℕ) : ℝ) ≤ (Δ : ℝ) * k := by
    have hnat : ∑ i ∈ S, d n i ≤ Δ * k :=
      (Finset.sum_le_sum fun i _ ↦ hd_hi n i).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, hScard]; ring)
    exact_mod_cast hnat
  have hsub : {perm : Equiv.Perm (HalfEdge (d n)) |
      (1 + eps) * k < (pairingInducedEdgeCount (d n) perm S : ℝ)} ⊆
      {perm | m ≤ pairingInducedEdgeCount (d n) perm S} := fun perm hperm ↦
    Nat.ceil_le.mpr (Set.mem_ofPred_eq.mp hperm).le
  have hbase_le : (Real.exp 1 * ((∑ i ∈ S, d n i : ℕ) : ℝ) ^ 2) /
      (2 * (m : ℝ) * (((∑ i, d n i : ℕ) : ℝ) - 2 * (m : ℝ))) ≤ A * ((k : ℝ) / n) := by
    calc (Real.exp 1 * ((∑ i ∈ S, d n i : ℕ) : ℝ) ^ 2) /
          (2 * (m : ℝ) * (((∑ i, d n i : ℕ) : ℝ) - 2 * (m : ℝ)))
        ≤ (Real.exp 1 * ((Δ : ℝ) * k) ^ 2) / (2 * ((1 + eps) * k) * ((n : ℝ) / 2)) := by
          gcongr
      _ = A * ((k : ℝ) / n) := by dsimp only [A]; field_simp
  have hbase_le_one : A * ((k : ℝ) / n) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hn_pos).mpr hk_eta) hA.le).trans heta_A
  have hpow_le : ((Real.exp 1 * ((∑ i ∈ S, d n i : ℕ) : ℝ) ^ 2) /
      (2 * (m : ℝ) * (((∑ i, d n i : ℕ) : ℝ) - 2 * (m : ℝ)))) ^ m ≤
      (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) := by
    have hbase_nn : 0 ≤ (Real.exp 1 * ((∑ i ∈ S, d n i : ℕ) : ℝ) ^ 2) /
        (2 * (m : ℝ) * (((∑ i, d n i : ℕ) : ℝ) - 2 * (m : ℝ))) :=
      div_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    calc _ ≤ (A * ((k : ℝ) / n)) ^ m := pow_le_pow_left₀ hbase_nn hbase_le m
      _ = (A * ((k : ℝ) / n)) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (A * ((k : ℝ) / n)) ^ ((1 + eps) * k) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le_one hm_ge
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((configPairingMeasure_real_pairingInducedEdgeCount_ge_le (d n) heven S hm1 hm_lt).trans
      hpow_le)

/-- **Small-set sparsity for the bounded-degree configuration pairing model** (`lem:A1-CM-pairing`,
`main.tex:1516–1668`, `atTop` version when every degree sequence has even total degree). -/
theorem tendsto_configPairingMeasure_real_pairingEventSparsity
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    (hd_even : ∀ n, Even (∑ i, d n i))
    [∀ n, MeasurableSpace (Equiv.Perm (HalfEdge (d n)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (HalfEdge (d n)))]
    {eps : ℝ} (heps : 0 < eps) :
    ∃ eta > 0,
      Tendsto (fun n : ℕ ↦
          (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps))
        atTop (𝓝 1) := by
  have hset : {n : ℕ | Even (∑ i, d n i)} = Set.univ := Set.eq_univ_of_forall hd_even
  simpa [hset] using tendsto_configPairingMeasure_real_pairingEventSparsity_filter
    hΔ hd_lo hd_hi heps

/-- **Small-set sparsity for the simple bounded-degree configuration model** (`cor:A1-CM`,
`main.tex:1670–1701`, filter form along even total degrees): if `1 ≤ d n i ≤ Δ`, then for every
`ε > 0` there exists `η > 0` such that the conditioned simple graph `G_n` satisfies `(A1)` at scale
`(η, ε)` with probability tending to `1` along `atTop ⊓ Filter.principal {n | Even (∑ i, d n i)}`.
-/
theorem tendsto_uniformPrescribedDegreeMeasure_real_eventSparsity
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ eta > 0,
      Tendsto (fun n : ℕ ↦
          (uniformPrescribedDegreeMeasure (d n)).real (eventSparsity n eta eps))
        (atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}) (𝓝 1) := by
  let _ : ∀ n, MeasurableSpace (Equiv.Perm (HalfEdge (d n))) := fun _ ↦ ⊤
  have _ : ∀ n, MeasurableSingletonClass (Equiv.Perm (HalfEdge (d n))) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  obtain ⟨eta, heta0, hpair⟩ :=
    tendsto_configPairingMeasure_real_pairingEventSparsity_filter hΔ hd_lo hd_hi heps
  refine ⟨eta, heta0, ?_⟩
  let l : Filter ℕ := atTop ⊓ Filter.principal {n : ℕ | Even (∑ i, d n i)}
  let c : ℝ := Real.exp (-20 * (Δ : ℝ) ^ 2)
  have hc_pos : 0 < c := Real.exp_pos _
  have hcompl_pair : Tendsto (fun n : ℕ ↦
      (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps)ᶜ) l (𝓝 0) := by
    have hsub : ∀ᶠ n : ℕ in l,
        (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps)ᶜ =
          1 - (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps) :=
      eventually_inf_principal.mpr (Eventually.of_forall fun n hev ↦ by
        have _ : IsProbabilityMeasure (configPairingMeasure (d n)) :=
          isProbabilityMeasure_configPairingMeasure hev
        exact probReal_compl_eq_one_sub MeasurableSet.of_discrete)
    have h0 : Tendsto (fun n : ℕ ↦
        1 - (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpair
    exact h0.congr' (hsub.mono fun _ h ↦ h.symm)
  have hl_ev : ∀ᶠ n : ℕ in l, 1000 * Δ ^ 3 ≤ n ∧ Even (∑ i, d n i) :=
    eventually_inf_principal.mpr (eventually_atTop.mpr ⟨1000 * Δ ^ 3, fun n hn hev ↦ ⟨hn, hev⟩⟩)
  have hprob_simple : ∀ᶠ n : ℕ in l,
      IsProbabilityMeasure (uniformPrescribedDegreeMeasure (d n)) ∧
      (uniformPrescribedDegreeMeasure (d n)).real (eventSparsity n eta eps)ᶜ ≤
        (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps)ᶜ / c := by
    refine hl_ev.mono fun n ⟨hn, hev⟩ ↦ ?_
    have hsup_le : Finset.univ.sup (d n) ≤ Δ := Finset.sup_le fun i _ ↦ hd_hi n i
    have hsum_ge : n ≤ ∑ i, d n i :=
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i, d n i := Finset.sum_le_sum fun i _ ↦ hd_lo n i
    have hL : 1000 * (Finset.univ.sup (d n)) ^ 3 ≤ ∑ i, d n i := by
      have hpow : (Finset.univ.sup (d n)) ^ 3 ≤ Δ ^ 3 := Nat.pow_le_pow_left hsup_le 3
      omega
    have hexp_le : c ≤ Real.exp (-20 * ((Finset.univ.sup (d n) : ℕ) : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsupR : ((Finset.univ.sup (d n) : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hsup_le
      nlinarith
    have hc_le : c ≤ (configPairingMeasure (d n)).real {perm | IsSimplePairing perm} :=
      hexp_le.trans (configPairingMeasure_real_isSimplePairing_exp_lower (d n) hev hL)
    have hsimp_pos : 0 < (configPairingMeasure (d n)).real {perm | IsSimplePairing perm} :=
      hc_pos.trans_le hc_le
    have hsimp_ne0 : configPairingMeasure (d n) {perm | IsSimplePairing perm} ≠ 0 := by
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hsimp_pos
      exact lt_irrefl 0 hsimp_pos
    have _ : IsProbabilityMeasure (configPairingMeasure (d n)) :=
      isProbabilityMeasure_configPairingMeasure hev
    have hne_pres : (prescribedDegreeSet (d n)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hno : {perm : Equiv.Perm (HalfEdge (d n)) | IsSimplePairing perm} = ∅ := by
        ext perm
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hperm
        have hmem := hperm.pairingToSimpleGraph_mem_prescribedDegreeSet
        rw [hempty] at hmem
        exact hmem
      rw [hno, measure_empty] at hsimp_ne0
      exact hsimp_ne0 rfl
    refine ⟨isProbabilityMeasure_uniformPrescribedDegreeMeasure hne_pres, ?_⟩
    rw [← map_cond_isSimplePairing_configPairingMeasure (d n), measureReal_def,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    have hinter_sub : {perm : Equiv.Perm (HalfEdge (d n)) | IsSimplePairing perm} ∩
        pairingToSimpleGraph ⁻¹' (eventSparsity n eta eps)ᶜ ⊆
        (pairingEventSparsity n (d n) eta eps)ᶜ := by
      classical
      intro perm ⟨hperm, hnot⟩ hsp
      simp only [Set.mem_preimage, Set.mem_compl_iff, mem_eventSparsity_iff,
        smallSetSparsity_iff] at hnot
      apply hnot
      intro S hS
      rw [← pairingInducedEdgeCount_eq_inducedEdgeCount_of_isSimplePairing hperm S]
      exact (mem_pairingEventSparsity_iff.mp hsp) S (by simpa [Fintype.card_fin] using hS)
    calc (configPairingMeasure (d n)
          ({perm | IsSimplePairing perm} ∩
            pairingToSimpleGraph ⁻¹' (eventSparsity n eta eps)ᶜ)).toReal /
          (configPairingMeasure (d n) {perm | IsSimplePairing perm}).toReal
        ≤ (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps)ᶜ /
            (configPairingMeasure (d n)).real {perm | IsSimplePairing perm} := by
          rw [measureReal_def, measureReal_def]
          exact div_le_div_of_nonneg_right
            (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hinter_sub))
            ENNReal.toReal_nonneg
      _ ≤ (configPairingMeasure (d n)).real (pairingEventSparsity n (d n) eta eps)ᶜ / c :=
          div_le_div_of_nonneg_left measureReal_nonneg hc_pos hc_le
  have hcompl_u : Tendsto (fun n : ℕ ↦
      (uniformPrescribedDegreeMeasure (d n)).real (eventSparsity n eta eps)ᶜ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hcompl_pair.div_const c)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hprob_simple.mono fun _ h ↦ h.2)
  have hev_u : ∀ᶠ n : ℕ in l,
      (uniformPrescribedDegreeMeasure (d n)).real (eventSparsity n eta eps) =
        1 - (uniformPrescribedDegreeMeasure (d n)).real (eventSparsity n eta eps)ᶜ :=
    hprob_simple.mono fun n ⟨_, _⟩ ↦ by
      rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; ring
  have h1_u : Tendsto (fun n : ℕ ↦
      1 - (uniformPrescribedDegreeMeasure (d n)).real (eventSparsity n eta eps)ᶜ) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_u
  exact h1_u.congr' (hev_u.mono fun _ h ↦ h.symm)

/-- **Small-set sparsity for the simple bounded-degree configuration model** (`cor:A1-CM`,
`main.tex:1670–1701`, `atTop` version when every degree sequence has even total degree). -/
theorem tendsto_uniformPrescribedDegreeMeasure_real_eventSparsity_of_even
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ∀ n, Fin n → ℕ}
    (hd_lo : ∀ n i, 1 ≤ d n i) (hd_hi : ∀ n i, d n i ≤ Δ)
    (hd_even : ∀ n, Even (∑ i, d n i))
    {eps : ℝ} (heps : 0 < eps) :
    ∃ eta > 0,
      Tendsto (fun n : ℕ ↦
          (uniformPrescribedDegreeMeasure (d n)).real (eventSparsity n eta eps))
        atTop (𝓝 1) := by
  have hset : {n : ℕ | Even (∑ i, d n i)} = Set.univ := Set.eq_univ_of_forall hd_even
  simpa [hset] using tendsto_uniformPrescribedDegreeMeasure_real_eventSparsity hΔ hd_lo hd_hi heps

/-- **Small-set sparsity for random `d`-regular graphs** (`cor:A1-RRG`, `main.tex:1705–1715`):
for fixed `d ≥ 3` and `ε > 0`, there exists `η > 0` such that the uniform `d`-regular graph on
`n` vertices satisfies `(A1)` at scale `(η, ε)` with probability tending to `1` as `n → ∞` along
`Even (n * d)`. -/
theorem tendsto_rrg_real_eventSparsity (d : ℕ) (hd : 3 ≤ d) {eps : ℝ} (heps : 0 < eps) :
    ∃ eta > 0,
      Tendsto (fun n : ℕ ↦
          (uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ d)).real (eventSparsity n eta eps))
        (atTop ⊓ Filter.principal {n : ℕ | Even (n * d)}) (𝓝 1) := by
  have hset : {n : ℕ | Even (∑ _i : Fin n, d)} = {n : ℕ | Even (n * d)} := by
    ext n; simp [Finset.sum_const, smul_eq_mul]
  rw [← hset]
  exact tendsto_uniformPrescribedDegreeMeasure_real_eventSparsity
    (Δ := d) (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ le_rfl) heps

/-- Degree-set formulation of `tendsto_rrg_real_eventSparsity` using `ProbabilityTheory.uniformOn`
over `{G : SimpleGraph (Fin n) | ∀ v, (G.neighborSet v).ncard = d}`. -/
theorem tendsto_uniformOn_regular_real_eventSparsity
    (d : ℕ) (hd : 3 ≤ d) {eps : ℝ} (heps : 0 < eps) :
    ∃ eta > 0,
      Tendsto (fun n : ℕ ↦
          (ProbabilityTheory.uniformOn
            {G : SimpleGraph (Fin n) | ∀ v, (G.neighborSet v).ncard = d}).real
            (eventSparsity n eta eps))
        (atTop ⊓ Filter.principal {n : ℕ | Even (n * d)}) (𝓝 1) := by
  obtain ⟨eta, heta0, h⟩ := tendsto_rrg_real_eventSparsity d hd heps
  refine ⟨eta, heta0, h.congr fun n ↦ ?_⟩
  rw [uniformPrescribedDegreeMeasure_def, prescribedDegreeSet_def]

end

end Papers.arxiv_2604_20514
