module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.TwoHoles
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Furstenberg Symbolic Dimension Formula and Negative-Doubling Survivor Dimension

This module establishes, in Lean with standard axioms, the Hausdorff dimension formulas for
negative-base projections of compact shift-invariant symbolic spaces and for survivor sets of the
open negative doubling map $T_{-2}$:

1. **Furstenberg Hausdorff dimension formula (`dimH_image_piNegTwo`)**: for every nonempty closed
   shift-invariant subset $X \subseteq \{1, 2\}^{\mathbb{N}}$,
   $\dim_{\mathrm{H}}(\pi_{-2}(X)) = h_{\mathrm{top}}(\sigma, X) / \log 2$.
2. **Survivor-set Hausdorff dimension (`dimH_survivorSet_negDoublingMap`, `survivorDim`)**: for
   every hole $(a, b)$ with $a \in (0, 1 / 2]$ and $b \in [1 / 2, 1)$ (including the empty hole at
   $(1 / 2, 1 / 2)$ and one-sided critical endpoint holes),
   $\dim_{\mathrm{H}}(S_{-2}(a, b)) = h_{\mathrm{top}}(S_{-2}(a, b)) / \log 2$, together with
   bounds in $[0, 1]$ and monotonicity in both endpoints.
3. **Degenerate endpoint-hole dimension and countably infinite critical-endpoint survivor sets**:
   $\dim_{\mathrm{H}}(S_{-2}(0, b)) = 0$ for $b \ge 1 / 2$, $\dim_{\mathrm{H}}(S_{-2}(a, 1)) = 0$
   for $a \le 1 / 2$, and countably infinite survivor sets $S_{-2}(0, 1 / 2)$ and
   $S_{-2}(1 / 2, 1)$.

## Main declarations

* `Papers.arxiv_2610_03327.dimH_image_piNegTwo`: Furstenberg Hausdorff dimension formula
  $\dim_{\mathrm{H}}(\pi_{-2}(X)) = \mathrm{ENNReal.ofReal}(h_{\mathrm{top}}(X) / \log 2)$ for
  nonempty compact shift-invariant $X \subseteq \{1, 2\}^{\mathbb{N}}$.
* `Papers.arxiv_2610_03327.symmDiff_survivorSet_negDoubling_subset_precriticalSet`,
  `dimH_survivorSet_negDoublingMap`: countable precritical comparison between $S_{-2}(a, b)$ and
  $\pi_{-2}(\Omega(\tau_{-2}(a-), \tau_{-2}(b+)))$, and the exact Bowen–Furstenberg dimension
  identity on $a \in (0, 1 / 2]$, $b \in [1 / 2, 1)$.
* `Papers.arxiv_2610_03327.survivorDim`, `survivorDim_eq_survivorEntropy_div_log_two`,
  `survivorDim_eq_symEntropy_div_log_two`, `survivorDim_mem_Icc`, `survivorDim_half_half`,
  `survivorDim_anti_right`, `survivorDim_mono_left`: real-valued survivor Hausdorff dimension
  function $\eta(a, b) = \dim_{\mathrm{H}} S_{-2}(a, b)$ and its fundamental properties.
* `Papers.arxiv_2610_03327.dimH_survivorSet_negDoublingMap_zero_left`,
  `dimH_survivorSet_negDoublingMap_one_right`,
  `infinite_survivorSet_negDoublingMap_zero_half`,
  `infinite_survivorSet_negDoublingMap_half_one`: zero Hausdorff dimension at $a = 0$ or $b = 1$,
  and countably infinite survivor sets for $(0, 1 / 2)$ and $(1 / 2, 1)$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1.2 (endpoint-hole dimension zero and countably infinite holes $(0, 1 / 2)$ and
    $(1 / 2, 1)$): `dimH_survivorSet_negDoublingMap_zero_left`,
    `dimH_survivorSet_negDoublingMap_one_right`,
    `infinite_survivorSet_negDoublingMap_zero_half`,
    `infinite_survivorSet_negDoublingMap_half_one`.
  - Section 2.3 and Section 4.4 (`\label{theorem2}` dimension
    identity): `dimH_image_piNegTwo`, `dimH_survivorSet_negDoublingMap`, `survivorDim`,
    `survivorDim_eq_survivorEntropy_div_log_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology symmDiff

/-! ### 1. Dyadic cylinder geometry of $\pi_{-2}$ -/

private def wordDyadicIndex : ∀ (n : ℕ), (Fin n → Sym) → ℕ
  | 0, _ => 0
  | n + 1, w =>
    let j := wordDyadicIndex n (fun i : Fin n ↦ w i.succ)
    match w 0 with
    | .one => 2 ^ n - 1 - j
    | .two => 2 ^ (n + 1) - 1 - j

private theorem wordDyadicIndex_lt_two_pow :
    ∀ (n : ℕ) (w : Fin n → Sym), wordDyadicIndex n w < 2 ^ n
  | 0, _ => by simp [wordDyadicIndex]
  | n + 1, w => by
    have hj := wordDyadicIndex_lt_two_pow n (fun i : Fin n ↦ w i.succ)
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases h : w 0 <;> simp only [wordDyadicIndex, h, pow_succ'] <;> omega

private theorem wordDyadicIndex_injective : ∀ n : ℕ, Function.Injective (wordDyadicIndex n)
  | 0 => fun w₁ w₂ _ ↦ Subsingleton.elim w₁ w₂
  | n + 1 => fun w₁ w₂ heq ↦ by
    have hj₁ := wordDyadicIndex_lt_two_pow n (fun i : Fin n ↦ w₁ i.succ)
    have hj₂ := wordDyadicIndex_lt_two_pow n (fun i : Fin n ↦ w₂ i.succ)
    have hhead_tail : w₁ 0 = w₂ 0 ∧
        wordDyadicIndex n (fun i ↦ w₁ i.succ) = wordDyadicIndex n (fun i ↦ w₂ i.succ) := by
      cases h1 : w₁ 0 <;> cases h2 : w₂ 0 <;>
        simp only [wordDyadicIndex, h1, h2, pow_succ'] at heq
      · exact ⟨rfl, by omega⟩
      · omega
      · omega
      · exact ⟨rfl, by omega⟩
    have htail_eq := wordDyadicIndex_injective n hhead_tail.2
    exact funext fun i ↦ Fin.cases hhead_tail.1 (fun k ↦ congr_fun htail_eq k) i

private theorem piNegTwo_prependWord_mul_two_pow_bounds :
    ∀ (n : ℕ) (w : Fin n → Sym) (u : ℕ → Sym),
      (wordDyadicIndex n w : ℝ) ≤ piNegTwo (prependWord w u) * (2 : ℝ) ^ n ∧
        piNegTwo (prependWord w u) * (2 : ℝ) ^ n ≤ (wordDyadicIndex n w : ℝ) + 1
  | 0, _, u => by
    simp only [wordDyadicIndex, Nat.cast_zero, pow_zero, mul_one, zero_add, prependWord_zero]
    exact piNegTwo_mem_Icc u
  | n + 1, w, u => by
    let t : Fin n → Sym := fun i ↦ w i.succ
    have hj_lt := wordDyadicIndex_lt_two_pow n t
    obtain ⟨ihL, ihR⟩ := piNegTwo_prependWord_mul_two_pow_bounds n t u
    rw [prependWord_succ_consSym]
    change (wordDyadicIndex (n + 1) w : ℝ) ≤
        piNegTwo (consSym (w 0) (prependWord t u)) * (2 : ℝ) ^ (n + 1) ∧
      piNegTwo (consSym (w 0) (prependWord t u)) * (2 : ℝ) ^ (n + 1) ≤
        (wordDyadicIndex (n + 1) w : ℝ) + 1
    cases hw0 : w 0 <;> simp only [wordDyadicIndex, hw0]
    · have hk : ((2 ^ n - 1 - wordDyadicIndex n t : ℕ) : ℝ) =
          (2 : ℝ) ^ n - 1 - (wordDyadicIndex n t : ℝ) := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h2 : wordDyadicIndex n t ≤ 2 ^ n - 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hmul : piNegTwo (consSym .one (prependWord t u)) * (2 : ℝ) ^ (n + 1) =
          (2 : ℝ) ^ n - piNegTwo (prependWord t u) * (2 : ℝ) ^ n := by
        rw [piNegTwo_consSym_one, pow_succ']; ring
      rw [hk, hmul]; exact ⟨by linarith, by linarith⟩
    · have hk : ((2 ^ (n + 1) - 1 - wordDyadicIndex n t : ℕ) : ℝ) =
          2 * (2 : ℝ) ^ n - 1 - (wordDyadicIndex n t : ℝ) := by
        have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        have h2 : wordDyadicIndex n t ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ']; omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1, pow_succ', Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_one]
      have hmul : piNegTwo (consSym .two (prependWord t u)) * (2 : ℝ) ^ (n + 1) =
          2 * (2 : ℝ) ^ n - piNegTwo (prependWord t u) * (2 : ℝ) ^ n := by
        rw [piNegTwo_consSym_two, pow_succ']; ring
      rw [hk, hmul]; exact ⟨by linarith, by linarith⟩

private theorem piNegTwo_mul_two_pow_bounds (n : ℕ) (u : ℕ → Sym) :
    (wordDyadicIndex n (prefixWord u n) : ℝ) ≤ piNegTwo u * (2 : ℝ) ^ n ∧
      piNegTwo u * (2 : ℝ) ^ n ≤ (wordDyadicIndex n (prefixWord u n) : ℝ) + 1 := by
  have h := piNegTwo_prependWord_mul_two_pow_bounds n (prefixWord u n) (shift n u)
  rwa [prependWord_prefixWord_shift] at h

/-- Any subset $U \subseteq \mathbb{R}$ of extended diameter at most $(1 / 2)^n$ intersects the
$\pi_{-2}$-images of at most $4$ prefix cylinders of length $n$. -/
private theorem exists_finset_cylinders_card_le_four (n : ℕ) {U : Set ℝ}
    (hdiam : Metric.ediam U ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) :
    ∃ W : Finset (Fin n → Sym), W.card ≤ 4 ∧
      piNegTwo ⁻¹' U ⊆ ⋃ w ∈ W, {u : ℕ → Sym | prefixWord u n = w} := by
  classical
  rcases (piNegTwo ⁻¹' U).eq_empty_or_nonempty with hempty | ⟨u₀, hu₀⟩
  · exact ⟨∅, by norm_num, by rw [hempty]; exact empty_subset _⟩
  · let x₀ := piNegTwo u₀
    have hx₀U : x₀ ∈ U := hu₀
    let k₀ : ℤ := ⌊x₀ * (2 : ℝ) ^ n⌋
    have hk₀_le : (k₀ : ℝ) ≤ x₀ * (2 : ℝ) ^ n := Int.floor_le _
    have hk₀_gt : x₀ * (2 : ℝ) ^ n < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    let J : Finset ℤ := Finset.univ.image fun i : Fin 4 ↦ k₀ - 2 + (i.1 : ℤ)
    let W : Finset (Fin n → Sym) := Finset.univ.filter fun w ↦ (wordDyadicIndex n w : ℤ) ∈ J
    have hcard : W.card ≤ 4 := by
      have hinj : Set.InjOn (fun w : Fin n → Sym ↦ (wordDyadicIndex n w : ℤ)) (W : Set _) :=
        fun _ _ _ _ h ↦ wordDyadicIndex_injective n (Int.ofNat.inj h)
      have hmaps : Set.MapsTo (fun w : Fin n → Sym ↦ (wordDyadicIndex n w : ℤ)) (W : Set _) J :=
        fun _ hw ↦ (Finset.mem_filter.mp hw).2
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
        (Finset.card_image_le.trans_eq (by simp))
    refine ⟨W, hcard, fun u huU ↦ ?_⟩
    have hdist_le : |piNegTwo u - x₀| ≤ (1 / 2 : ℝ) ^ n := by
      have hed : edist (piNegTwo u) x₀ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
        (Metric.edist_le_ediam_of_mem (s := U) (x := piNegTwo u) (y := x₀) huU hx₀U).trans hdiam
      rw [edist_dist, Real.dist_eq] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by norm_num) n)).mp hed
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
    have hmul_diff : |piNegTwo u * (2 : ℝ) ^ n - x₀ * (2 : ℝ) ^ n| ≤ 1 := by
      calc |piNegTwo u * (2 : ℝ) ^ n - x₀ * (2 : ℝ) ^ n|
          = |piNegTwo u - x₀| * (2 : ℝ) ^ n := by rw [← sub_mul, abs_mul, abs_of_pos hpos]
        _ ≤ (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hdist_le hpos.le
        _ = 1 := by rw [← mul_pow]; norm_num
    obtain ⟨hdiff1, hdiff2⟩ := abs_sub_le_iff.mp hmul_diff
    obtain ⟨huL, huR⟩ := piNegTwo_mul_two_pow_bounds n u
    let k : ℤ := (wordDyadicIndex n (prefixWord u n) : ℤ)
    have hk_L_r : (k₀ : ℝ) - 2 < (wordDyadicIndex n (prefixWord u n) : ℝ) + 1 := by linarith
    have hk_R_r : (wordDyadicIndex n (prefixWord u n) : ℝ) < (k₀ : ℝ) + 2 := by linarith
    have hk_L : k₀ - 2 < k + 1 := by exact_mod_cast hk_L_r
    have hk_R : k < k₀ + 2 := by exact_mod_cast hk_R_r
    have hk_mem_J : k ∈ J := by
      refine Finset.mem_image.mpr ⟨⟨(k - (k₀ - 2)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only; omega
    exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_mem_J⟩) rfl

/-! ### 2. Furstenberg Hausdorff dimension formula for $\pi_{-2}(X)$ -/

private theorem dimH_image_piNegTwo_le {X : Set (ℕ → Sym)}
    (hX_ne : X.Nonempty) (hX_inv : MapsTo (shift 1) X X) :
    dimH (piNegTwo '' X) ≤ ENNReal.ofReal (symEntropy X / Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos _root_.one_lt_two
  have h0 : 0 ≤ symEntropy X / Real.log 2 := div_nonneg (symEntropy_nonneg hX_ne) hlog2.le
  suffices hforall : ∀ s : ℝ, symEntropy X / Real.log 2 < s →
      dimH (piNegTwo '' X) ≤ ENNReal.ofReal s by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    calc dimH (piNegTwo '' X)
        ≤ ENNReal.ofReal (symEntropy X / Real.log 2 + (ε : ℝ)) := hforall _ (by linarith)
      _ = ENNReal.ofReal (symEntropy X / Real.log 2) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add h0 hε_pos.le, ENNReal.ofReal_coe_nnreal]
  intro s hs
  have hs_pos : 0 < s := h0.trans_lt hs
  have hent_lt : symEntropy X < s * Real.log 2 := (div_lt_iff₀ hlog2).mp hs
  rw [symEntropy_eq_sInf hX_ne hX_inv] at hent_lt
  have hb_ne : ((fun n : ℕ ↦ Dynamics.oneSidedLogWordSeq X n / (n : ℝ)) '' Ici 1).Nonempty :=
    ⟨_, ⟨1, mem_Ici.mpr le_rfl, rfl⟩⟩
  obtain ⟨_, ⟨N₀, hN₀_mem, rfl⟩, hN₀_lt⟩ := exists_lt_of_csInf_lt hb_ne hent_lt
  have hN₀1 : 1 ≤ N₀ := mem_Ici.mp hN₀_mem
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀1
  have hlog_lt : Dynamics.oneSidedLogWordSeq X N₀ < (N₀ : ℝ) * (s * Real.log 2) := by
    linarith [(div_lt_iff₀ hN₀_pos).mp hN₀_lt]
  obtain ⟨_, hexp_log⟩ := Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hX_ne N₀
  have hcard_rpow_lt :
      ((Dynamics.oneSidedWordSet X N₀).ncard : ℝ) * (((1 / 2 : ℝ) ^ N₀) ^ s) < 1 := by
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [hexp_log] at hexp
    have hpow_pos : 0 < ((1 / 2 : ℝ) ^ N₀) ^ s :=
      Real.rpow_pos_of_pos (pow_pos (by norm_num) N₀) s
    have h1 : (((1 / 2 : ℝ) ^ N₀) ^ s) = Real.exp (-(N₀ : ℝ) * (s * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (pow_pos (by norm_num) N₀), Real.log_pow, one_div, Real.log_inv]
      congr 1; ring
    calc ((Dynamics.oneSidedWordSet X N₀).ncard : ℝ) * (((1 / 2 : ℝ) ^ N₀) ^ s)
        < Real.exp ((N₀ : ℝ) * (s * Real.log 2)) * (((1 / 2 : ℝ) ^ N₀) ^ s) :=
          mul_lt_mul_of_pos_right hexp hpow_pos
      _ = 1 := by rw [h1, ← Real.exp_add]; simp
  have hX_inv' : MapsTo Dynamics.oneSidedShift X X := by rwa [Dynamics.oneSidedShift_eq_fullShift]
  have hsubmult : ∀ k : ℕ, (Dynamics.oneSidedWordSet X (k * N₀)).ncard ≤
      (Dynamics.oneSidedWordSet X N₀).ncard ^ k := fun k ↦ by
    induction k with
    | zero => rw [Nat.zero_mul, pow_zero, Dynamics.ncard_oneSidedWordSet_zero hX_ne]
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (Dynamics.ncard_oneSidedWordSet_add_le hX_inv' (k * N₀) N₀).trans
        (Nat.mul_le_mul_right _ ih)
  let ι : ℕ → Type := fun k ↦ Dynamics.oneSidedWordSet X (k * N₀)
  let t : ∀ k : ℕ, ι k → Set ℝ := fun k w ↦ piNegTwo '' {u ∈ X | prefixWord u (k * N₀) = w.1}
  let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k * N₀))
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hq_lt : (1 / 2 : ℝ) ^ N₀ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hreal := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (by norm_num) N₀) hq_lt
    simpa [r, pow_mul, mul_comm] using ENNReal.tendsto_ofReal hreal
  have ht_diam : ∀ k (w : ι k), Metric.ediam (t k w) ≤ r k := fun k w ↦ by
    refine Metric.ediam_le_iff.mpr ?_
    rintro _ ⟨u, ⟨_, huw⟩, rfl⟩ _ ⟨v, ⟨_, hvw⟩, rfl⟩
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_piNegTwo_sub_le_of_prefixWord_eq (huw.trans hvw.symm))
  have hcov : ∀ k, piNegTwo '' X ⊆ ⋃ w : ι k, t k w := by
    rintro k _ ⟨u, huX, rfl⟩
    exact mem_iUnion.mpr ⟨⟨prefixWord u (k * N₀), ⟨u, huX, fun _ ↦ rfl⟩⟩, ⟨u, ⟨huX, rfl⟩, rfl⟩⟩
  have hsum : ∀ k, (∑' w : ι k, Metric.ediam (t k w) ^ s) ≤ 1 := fun k ↦ by
    classical
    rw [tsum_fintype]
    calc ∑ w : ι k, Metric.ediam (t k w) ^ s
        ≤ ∑ _w : ι k, (r k) ^ s :=
          Finset.sum_le_sum fun w _ ↦ ENNReal.rpow_le_rpow (ht_diam k w) hs_pos.le
      _ = (Fintype.card (ι k) : ℝ≥0∞) * (r k) ^ s := by simp
      _ = ENNReal.ofReal (((Dynamics.oneSidedWordSet X (k * N₀)).ncard : ℝ) *
            (((1 / 2 : ℝ) ^ (k * N₀)) ^ s)) := by
          have hcard_eq : Fintype.card (ι k) = (Dynamics.oneSidedWordSet X (k * N₀)).ncard := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          dsimp only [r]
          rw [hcard_eq, ENNReal.ofReal_rpow_of_pos (pow_pos (by norm_num) _),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal
            ((((Dynamics.oneSidedWordSet X N₀).ncard : ℝ) * (((1 / 2 : ℝ) ^ N₀) ^ s)) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub_r : ((Dynamics.oneSidedWordSet X (k * N₀)).ncard : ℝ) ≤
              ((Dynamics.oneSidedWordSet X N₀).ncard : ℝ) ^ k := by exact_mod_cast hsubmult k
          have hrpow_eq : (((1 / 2 : ℝ) ^ (k * N₀)) ^ s) = (((1 / 2 : ℝ) ^ N₀) ^ s) ^ k := by
            rw [mul_comm k N₀, pow_mul, ← Real.rpow_natCast (((1 / 2 : ℝ) ^ N₀) ^ s) k,
              ← Real.rpow_mul (pow_nonneg (by norm_num) N₀),
              ← Real.rpow_natCast ((1 / 2 : ℝ) ^ N₀) k,
              ← Real.rpow_mul (pow_nonneg (by norm_num) N₀), mul_comm (k : ℝ) s]
          rw [mul_pow, hrpow_eq]
          exact mul_le_mul_of_nonneg_right hsub_r (pow_nonneg (by positivity) k)
      _ ≤ 1 := by
          have hpow_le :
              (((Dynamics.oneSidedWordSet X N₀).ncard : ℝ) * (((1 / 2 : ℝ) ^ N₀) ^ s)) ^ k ≤ 1 :=
            pow_le_one₀ (by positivity) hcard_rpow_lt.le
          exact (ENNReal.ofReal_le_ofReal hpow_le).trans_eq ENNReal.ofReal_one
  exact Dynamics.dimH_le_of_forall_ediam_le_tsum hs_pos.le hr_tendsto t ENNReal.one_ne_top
    ht_diam hcov hsum

private theorem le_dimH_image_piNegTwo {X : Set (ℕ → Sym)}
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty) (hX_inv : MapsTo (shift 1) X X) :
    ENNReal.ofReal (symEntropy X / Real.log 2) ≤ dimH (piNegTwo '' X) := by
  by_contra hlt_n
  have hlt : dimH (piNegTwo '' X) < ENNReal.ofReal (symEntropy X / Real.log 2) := not_le.mp hlt_n
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos _root_.one_lt_two
  have hquot_pos : 0 < symEntropy X / Real.log 2 :=
    ENNReal.ofReal_pos.mp (_root_.zero_le.trans_lt hlt)
  have hdim_ne_top : dimH (piNegTwo '' X) ≠ ⊤ := hlt.ne_top
  let d₀ := (dimH (piNegTwo '' X)).toReal
  have hd₀_nonneg : 0 ≤ d₀ := ENNReal.toReal_nonneg
  have hd₀_lt : d₀ < symEntropy X / Real.log 2 := (ENNReal.ofReal_lt_ofReal_iff hquot_pos).mp
    (by rwa [ENNReal.ofReal_toReal hdim_ne_top])
  let s : ℝ := (d₀ + symEntropy X / Real.log 2) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_lt_quot : s < symEntropy X / Real.log 2 := by dsimp [s]; linarith
  have hs_ent_lt : s * Real.log 2 < symEntropy X := (lt_div_iff₀ hlog2).mp hs_lt_quot
  let s_nn : ℝ≥0 := Real.toNNReal s
  have hs_nn_coe : (s_nn : ℝ) = s := Real.coe_toNNReal s hs_pos.le
  have hdim_lt_s : dimH (piNegTwo '' X) < (s_nn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hdim_ne_top, ← ENNReal.ofReal_coe_nnreal, hs_nn_coe]
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp [s]; linarith)
  have hH_zero : μH[s_nn] (piNegTwo '' X) = 0 := hausdorffMeasure_of_dimH_lt hdim_lt_s
  rw [hs_nn_coe] at hH_zero
  let δ_real : ℝ := (1 / 4 : ℝ) / (4 * (2 : ℝ) ^ s)
  have hδ_pos : 0 < δ_real := by dsimp [δ_real]; positivity
  have hH_lt : μH[s] (piNegTwo '' X) < ENNReal.ofReal δ_real := by
    rw [hH_zero]; exact ENNReal.ofReal_pos.mpr hδ_pos
  rw [Measure.hausdorffMeasure_apply] at hH_lt
  have hcov_ex := (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦
    ⨅ (t : ℕ → Set ℝ) (_ : piNegTwo '' X ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s)
    (1 / 8 : ℝ≥0∞) (by norm_num)).trans_lt hH_lt
  simp only [iInf_lt_iff] at hcov_ex
  obtain ⟨U, hU_cov, hU_diam, hU_tsum⟩ := hcov_ex
  let CylIdx := Σ n : {n : ℕ // 1 ≤ n}, Fin n.1 → Sym
  let cylSet : CylIdx → Set (ℕ → Sym) := fun p ↦ {u : ℕ → Sym | prefixWord u p.1.1 = p.2}
  let cylWeight : CylIdx → ℝ := fun p ↦ ((1 / 2 : ℝ) ^ p.1.1) ^ s
  have hlift : ∀ i : ℕ, ∃ F_i : Finset CylIdx,
      piNegTwo ⁻¹' (U i) ⊆ ⋃ p ∈ F_i, cylSet p ∧
      ∑ p ∈ F_i, cylWeight p ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) +
        4 * (2 : ℝ) ^ s * ((⨆ _ : (U i).Nonempty, Metric.ediam (U i) ^ s).toReal) := fun i ↦ by
    have h_nonneg_B : 0 ≤ 4 * (2 : ℝ) ^ s *
        ((⨆ _ : (U i).Nonempty, Metric.ediam (U i) ^ s).toReal) := by positivity
    have h_nonneg_A : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by positivity
    rcases eq_or_ne (Metric.ediam (U i)) 0 with h0_diam | hpos_diam
    · have hhalf_s_lt : (1 / 2 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs_pos
      have htarget_pos : 0 < ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) / 4 := by positivity
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one htarget_pos hhalf_s_lt
      let N : ℕ := max 1 m
      have hpow_N_le : ((1 / 2 : ℝ) ^ N) ^ s ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) / 4 := by
        have h1 : ((1 / 2 : ℝ) ^ N) ^ s = ((1 / 2 : ℝ) ^ s) ^ N := by
          rw [← Real.rpow_natCast (1 / 2 : ℝ) N, ← Real.rpow_mul (by norm_num),
            mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [h1]
        exact (pow_le_pow_of_le_one (by positivity) hhalf_s_lt.le (le_max_right 1 m)).trans hm.le
      have hdiam_le : Metric.ediam (U i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
        rw [h0_diam]; exact _root_.zero_le
      obtain ⟨W, hW_card, hW_sub⟩ := exists_finset_cylinders_card_le_four N hdiam_le
      let F_i : Finset CylIdx := W.image fun w ↦ ⟨⟨N, le_max_left 1 m⟩, w⟩
      refine ⟨F_i, fun u hu ↦ ?_, ?_⟩
      · obtain ⟨w, hwW, huw⟩ := mem_iUnion₂.mp (hW_sub hu)
        exact mem_biUnion (Finset.mem_image_of_mem _ hwW) huw
      · have hcard4 : (W.card : ℝ) ≤ 4 := by exact_mod_cast hW_card
        calc ∑ p ∈ F_i, cylWeight p
            ≤ ∑ _w ∈ W, (((1 / 2 : ℝ) ^ N) ^ s) :=
              Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
          _ = (W.card : ℝ) * (((1 / 2 : ℝ) ^ N) ^ s) := by simp
          _ ≤ 4 * (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) / 4) :=
              mul_le_mul hcard4 hpow_N_le (by positivity) (by norm_num)
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by ring
          _ ≤ _ := le_add_of_nonneg_right h_nonneg_B
    · have hUi_ne : (U i).Nonempty := nonempty_iff_ne_empty.mpr fun hempty ↦
        hpos_diam (by simp [hempty])
      have hdiam_le8 : Metric.ediam (U i) ≤ 1 / 8 := hU_diam i
      have hdiam_ne_top : Metric.ediam (U i) ≠ ⊤ :=
        (hdiam_le8.trans_lt (by norm_num : (1 / 8 : ℝ≥0∞) < ⊤)).ne
      let r_i : ℝ := (Metric.ediam (U i)).toReal
      have hr_pos : 0 < r_i := ENNReal.toReal_pos hpos_diam hdiam_ne_top
      have hr_le8 : r_i ≤ 1 / 8 := by
        simpa using ENNReal.toReal_mono (by norm_num : (1 / 8 : ℝ≥0∞) ≠ ⊤) hdiam_le8
      obtain ⟨N, hN_low, hN_high⟩ := Dynamics.exists_pow_le_and_lt_pow
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hr_pos (by linarith)
      have hN1 : 1 ≤ N := by
        by_contra hlt0
        have hN0 : N = 0 := by omega
        subst hN0; norm_num at hN_low; linarith
      have hdiam_leN : Metric.ediam (U i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
        rw [← ENNReal.ofReal_toReal hdiam_ne_top]; exact ENNReal.ofReal_le_ofReal hN_high.le
      obtain ⟨W, hW_card, hW_sub⟩ := exists_finset_cylinders_card_le_four N hdiam_leN
      let F_i : Finset CylIdx := W.image fun w ↦ ⟨⟨N, hN1⟩, w⟩
      have hpow_le_2r : (1 / 2 : ℝ) ^ N ≤ 2 * r_i := by rw [pow_succ] at hN_low; linarith
      have hrpow_le : ((1 / 2 : ℝ) ^ N) ^ s ≤ (2 : ℝ) ^ s * r_i ^ s :=
        (Real.rpow_le_rpow (pow_nonneg (by norm_num) N) hpow_le_2r hs_pos.le).trans_eq
          (Real.mul_rpow two_pos.le hr_pos.le)
      have htoReal_eq : ((⨆ _ : (U i).Nonempty, Metric.ediam (U i) ^ s).toReal) = r_i ^ s := by
        rw [ciSup_pos hUi_ne, ← ENNReal.toReal_rpow]
      refine ⟨F_i, fun u hu ↦ ?_, ?_⟩
      · obtain ⟨w, hwW, huw⟩ := mem_iUnion₂.mp (hW_sub hu)
        exact mem_biUnion (Finset.mem_image_of_mem _ hwW) huw
      · have hcard4 : (W.card : ℝ) ≤ 4 := by exact_mod_cast hW_card
        calc ∑ p ∈ F_i, cylWeight p
            ≤ ∑ _w ∈ W, (((1 / 2 : ℝ) ^ N) ^ s) :=
              Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
          _ = (W.card : ℝ) * (((1 / 2 : ℝ) ^ N) ^ s) := by simp
          _ ≤ 4 * ((2 : ℝ) ^ s * r_i ^ s) :=
              mul_le_mul hcard4 hrpow_le (by positivity) (by norm_num)
          _ = 4 * (2 : ℝ) ^ s * ((⨆ _ : (U i).Nonempty, Metric.ediam (U i) ^ s).toReal) := by
              rw [htoReal_eq]; ring
          _ ≤ _ := le_add_of_nonneg_left h_nonneg_A
  choose F_seq hF_cov hF_sum using hlift
  have hopen_i : ∀ i : ℕ, IsOpen (⋃ p ∈ F_seq i, cylSet p) := fun i ↦
    isOpen_biUnion fun p _ ↦ (isOpen_discrete ({p.2})).preimage (continuous_prefixWord p.1.1)
  have hX_cov_all : X ⊆ ⋃ i : ℕ, ⋃ p ∈ F_seq i, cylSet p := fun u huX ↦ by
    obtain ⟨i, hiU⟩ := mem_iUnion.mp (hU_cov (mem_image_of_mem piNegTwo huX))
    exact mem_iUnion.mpr ⟨i, hF_cov i hiU⟩
  obtain ⟨I, hI_cov⟩ := hX_cl.isCompact.elim_finite_subcover _ hopen_i hX_cov_all
  let F : Finset CylIdx := I.biUnion F_seq
  have hX_cov_F : ∀ u ∈ X, ∃ p ∈ F, prefixWord u p.1.1 = p.2 := fun u huX ↦ by
    obtain ⟨i, hiI, hp⟩ := mem_iUnion₂.mp (hI_cov huX)
    obtain ⟨p, hpF, hup⟩ := mem_iUnion₂.mp hp
    exact ⟨p, Finset.mem_biUnion.mpr ⟨i, hiI, hpF⟩, hup⟩
  have hq_le_one : ∑ p ∈ F, cylWeight p ≤ 1 := by
    have hsum_geom : ∑ i ∈ I, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 4 := by
      have heq : (fun i : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) =
          fun i : ℕ ↦ ((1 / 4 : ℝ) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ i := by
        ext i; rw [pow_succ']; ring
      have hsummable : Summable (fun i : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) := by
        rw [heq]; exact summable_geometric_two.mul_left _
      calc ∑ i ∈ I, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)
          ≤ ∑' i : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) :=
            hsummable.sum_le_tsum I fun _ _ ↦ by positivity
        _ = ((1 / 4 : ℝ) * (1 / 2 : ℝ)) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
            rw [heq, tsum_mul_left]
        _ = 1 / 4 := by rw [tsum_geometric_two]; norm_num
    let termE : ℕ → ℝ≥0∞ := fun i ↦ ⨆ _ : (U i).Nonempty, Metric.ediam (U i) ^ s
    have htsum_ne_top : (∑' i : ℕ, termE i) ≠ ⊤ := hU_tsum.ne_top
    have hterm_ne_top : ∀ i ∈ I, termE i ≠ ⊤ := fun i _ ↦
      ((le_tsum termE i).trans_lt htsum_ne_top.lt_top).ne
    have hsum_U : ∑ i ∈ I, (termE i).toReal ≤ δ_real := by
      rw [← ENNReal.toReal_sum hterm_ne_top]
      exact ((ENNReal.toReal_mono htsum_ne_top (sum_le_tsum I)).trans
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_tsum.le)).trans_eq
        (ENNReal.toReal_ofReal hδ_pos.le)
    have hbiU : ∑ p ∈ F, cylWeight p ≤ ∑ i ∈ I, ∑ p ∈ F_seq i, cylWeight p := by
      classical
      dsimp only [F]
      refine Finset.induction_on I (by simp) fun a J haJ ih ↦ ?_
      rw [Finset.biUnion_insert, Finset.sum_insert haJ]
      have hunion : ∑ p ∈ F_seq a ∪ J.biUnion F_seq, cylWeight p ≤
          ∑ p ∈ F_seq a, cylWeight p + ∑ p ∈ J.biUnion F_seq, cylWeight p := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
      linarith
    calc ∑ p ∈ F, cylWeight p
        ≤ ∑ i ∈ I, ∑ p ∈ F_seq i, cylWeight p := hbiU
      _ ≤ ∑ i ∈ I, ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) + 4 * (2 : ℝ) ^ s * (termE i).toReal) :=
          Finset.sum_le_sum fun i _ ↦ hF_sum i
      _ = (∑ i ∈ I, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) +
            4 * (2 : ℝ) ^ s * (∑ i ∈ I, (termE i).toReal) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum I (fun i ↦ (termE i).toReal) (4 * (2 : ℝ) ^ s)]
      _ ≤ 1 / 4 + 4 * (2 : ℝ) ^ s * δ_real :=
          add_le_add hsum_geom (mul_le_mul_of_nonneg_left hsum_U (by positivity))
      _ = 1 / 2 := by
          dsimp [δ_real]; have hne : 4 * (2 : ℝ) ^ s ≠ 0 := by positivity
          field_simp [hne]; norm_num
      _ ≤ 1 := by norm_num
  let M : ℕ := F.sup fun p ↦ p.1.1
  have hshift_iter : ∀ L : ℕ, MapsTo (shift L) X X := fun L ↦ by
    have heq : (shift L : (ℕ → Sym) → (ℕ → Sym)) = (shift (1 : ℕ))^[L] := by
      induction L with
      | zero => ext; simp
      | succ L ih => ext; rw [Function.iterate_succ_apply', ← ih, ← shift_add]
    rw [heq]; exact hX_inv.iterate L
  have hbound : ∀ n : ℕ,
      ((Dynamics.oneSidedWordSet X n).ncard : ℝ) * (((1 / 2 : ℝ) ^ n) ^ s) ≤ (2 : ℝ) ^ M := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases le_or_gt n M with hnM | hMn
      · have hcard_le : (Dynamics.oneSidedWordSet X n).ncard ≤ 2 ^ M := by
          calc (Dynamics.oneSidedWordSet X n).ncard
              ≤ (Set.univ : Set (Fin n → Sym)).ncard := Set.ncard_le_ncard (subset_univ _)
            _ = 2 ^ n := by
                rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, card_sym,
                  Fintype.card_fin]
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hnM
        have hrpow_le_one : (((1 / 2 : ℝ) ^ n) ^ s) ≤ 1 :=
          Real.rpow_le_one (pow_nonneg (by norm_num) n)
            (pow_le_one₀ (by norm_num) (by norm_num)) hs_pos.le
        have hcard_r : ((Dynamics.oneSidedWordSet X n).ncard : ℝ) ≤ (2 : ℝ) ^ M := by
          exact_mod_cast hcard_le
        calc ((Dynamics.oneSidedWordSet X n).ncard : ℝ) * (((1 / 2 : ℝ) ^ n) ^ s)
            ≤ ((2 : ℝ) ^ M) * 1 := mul_le_mul hcard_r hrpow_le_one (by positivity) (by positivity)
          _ = (2 : ℝ) ^ M := mul_one _
      · classical
        have hp_lt_n : ∀ p ∈ F, p.1.1 < n := fun p hp ↦
          (Finset.le_sup (f := fun q : CylIdx ↦ q.1.1) hp).trans_lt hMn
        let glue : (Σ p : F, Dynamics.oneSidedWordSet X (n - p.1.1.1)) → (Fin n → Sym) :=
          fun q k ↦
            if hk : k.1 < q.1.1.1.1 then q.1.1.2 ⟨k.1, hk⟩
            else q.2.1 ⟨k.1 - q.1.1.1.1, by have := hp_lt_n q.1.1 q.1.2; omega⟩
        have hsub_range : Dynamics.oneSidedWordSet X n ⊆ Set.range glue := by
          intro w hw
          obtain ⟨x, hxX, hxw⟩ := Dynamics.mem_oneSidedWordSet_iff.mp hw
          obtain ⟨p, hpF, hxp⟩ := hX_cov_F x hxX
          have hLn : p.1.1 < n := hp_lt_n p hpF
          let w_tail : Fin (n - p.1.1) → Sym := fun j ↦ w ⟨p.1.1 + j.1, by omega⟩
          have htail_mem : w_tail ∈ Dynamics.oneSidedWordSet X (n - p.1.1) :=
            ⟨shift p.1.1 x, hshift_iter p.1.1 hxX, fun j ↦ by
              dsimp [w_tail]; exact hxw ⟨p.1.1 + j.1, by omega⟩⟩
          refine ⟨⟨⟨p, hpF⟩, ⟨w_tail, htail_mem⟩⟩, funext fun k ↦ ?_⟩
          dsimp [glue]; split_ifs with hk
          · rw [← hxp, prefixWord_apply, hxw k]
          · dsimp [w_tail]; congr 1; ext; dsimp; omega
        have hncard_le_sum : (Dynamics.oneSidedWordSet X n).ncard ≤
            ∑ p ∈ F, (Dynamics.oneSidedWordSet X (n - p.1.1)).ncard := by
          calc (Dynamics.oneSidedWordSet X n).ncard
              ≤ (Set.range glue).ncard := Set.ncard_le_ncard hsub_range
            _ = (glue '' Set.univ).ncard := by rw [Set.image_univ]
            _ ≤ (Set.univ : Set (Σ p : F, Dynamics.oneSidedWordSet X (n - p.1.1.1))).ncard :=
                Set.ncard_image_le Set.finite_univ
            _ = Fintype.card (Σ p : F, Dynamics.oneSidedWordSet X (n - p.1.1.1)) := by
                rw [Set.ncard_univ, Nat.card_eq_fintype_card]
            _ = ∑ p : F, Fintype.card (Dynamics.oneSidedWordSet X (n - p.1.1.1)) :=
                Fintype.card_sigma
            _ = ∑ p ∈ F.attach, (Dynamics.oneSidedWordSet X (n - p.1.1.1)).ncard := by
                rw [Finset.univ_eq_attach]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
            _ = ∑ p ∈ F, (Dynamics.oneSidedWordSet X (n - p.1.1)).ncard :=
                Finset.sum_attach F fun p ↦ (Dynamics.oneSidedWordSet X (n - p.1.1)).ncard
        have hcast : ((Dynamics.oneSidedWordSet X n).ncard : ℝ) ≤
            ∑ p ∈ F, ((Dynamics.oneSidedWordSet X (n - p.1.1)).ncard : ℝ) := by
          exact_mod_cast hncard_le_sum
        calc ((Dynamics.oneSidedWordSet X n).ncard : ℝ) * (((1 / 2 : ℝ) ^ n) ^ s)
            ≤ (∑ p ∈ F, ((Dynamics.oneSidedWordSet X (n - p.1.1)).ncard : ℝ)) *
                (((1 / 2 : ℝ) ^ n) ^ s) := mul_le_mul_of_nonneg_right hcast (by positivity)
          _ = ∑ p ∈ F, cylWeight p * (((Dynamics.oneSidedWordSet X (n - p.1.1)).ncard : ℝ) *
                (((1 / 2 : ℝ) ^ (n - p.1.1)) ^ s)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hpow_split : ((1 / 2 : ℝ) ^ n) ^ s =
                  cylWeight p * (((1 / 2 : ℝ) ^ (n - p.1.1)) ^ s) := by
                dsimp [cylWeight]
                rw [← Real.mul_rpow (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _),
                  ← pow_add, Nat.add_sub_of_le (hp_lt_n p hp).le]
              rw [hpow_split]; ring
          _ ≤ ∑ p ∈ F, cylWeight p * (2 : ℝ) ^ M := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hlt_sub : n - p.1.1 < n := by
                have := p.1.2; have := hp_lt_n p hp; omega
              exact mul_le_mul_of_nonneg_left (ih (n - p.1.1) hlt_sub) (by positivity)
          _ = (∑ p ∈ F, cylWeight p) * (2 : ℝ) ^ M := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (2 : ℝ) ^ M := mul_le_mul_of_nonneg_right hq_le_one (by positivity)
          _ = (2 : ℝ) ^ M := one_mul _
  have hgap : 0 < symEntropy X - s * Real.log 2 := sub_pos.mpr hs_ent_lt
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((M : ℝ) * Real.log 2) / (symEntropy X - s * Real.log 2))
  let N := max 1 N₁
  have hN1 : 1 ≤ N := le_max_left 1 N₁
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hdiv_lt : ((M : ℝ) * Real.log 2) / (N : ℝ) < symEntropy X - s * Real.log 2 := by
    refine (div_lt_iff₀ hN_pos).mpr ?_
    calc (M : ℝ) * Real.log 2
        < (N₁ : ℝ) * (symEntropy X - s * Real.log 2) := (div_lt_iff₀ hgap).mp hN₁
      _ ≤ (N : ℝ) * (symEntropy X - s * Real.log 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right 1 N₁)) hgap.le
      _ = (symEntropy X - s * Real.log 2) * (N : ℝ) := mul_comm _ _
  obtain ⟨hcardN_pos, hexpN⟩ := Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hX_ne N
  have hlogN_le : Dynamics.oneSidedLogWordSeq X N ≤
      (M : ℝ) * Real.log 2 + (N : ℝ) * (s * Real.log 2) := by
    have hpos_rpow : 0 < ((1 / 2 : ℝ) ^ N) ^ s :=
      Real.rpow_pos_of_pos (pow_pos (by norm_num) N) s
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hcardN_pos)
      ((le_div_iff₀ hpos_rpow).mpr (hbound N))
    rw [← hexpN, Real.log_exp, Real.log_div (pow_ne_zero M two_pos.ne') hpos_rpow.ne',
      Real.log_pow, Real.log_rpow (pow_pos (by norm_num) N), Real.log_pow, one_div,
      Real.log_inv] at hlog
    linarith
  have hent_le_N : symEntropy X ≤ Dynamics.oneSidedLogWordSeq X N / (N : ℝ) := by
    rw [symEntropy_eq_sInf hX_ne hX_inv]
    refine csInf_le ⟨0, ?_⟩ ⟨N, mem_Ici.mpr hN1, rfl⟩
    rintro _ ⟨k, _, rfl⟩
    obtain ⟨hk_pos, _⟩ := Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hX_ne k
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk_pos)) (Nat.cast_nonneg k)
  have hquotN_le : Dynamics.oneSidedLogWordSeq X N / (N : ℝ) ≤
      ((M : ℝ) * Real.log 2) / (N : ℝ) + s * Real.log 2 :=
    (div_le_div_of_nonneg_right hlogN_le hN_pos.le).trans_eq
      (by rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne'])
  linarith

/-- Furstenberg Hausdorff dimension formula for the negative-base address map $\pi_{-2}$: for
every nonempty closed shift-invariant subset $X \subseteq \{1, 2\}^{\mathbb{N}}$,
$\dim_{\mathrm{H}}(\pi_{-2}(X)) = \mathrm{ENNReal.ofReal}(h_{\mathrm{top}}(\sigma, X) / \log 2)$. -/
theorem dimH_image_piNegTwo {X : Set (ℕ → Sym)}
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty) (hX_inv : MapsTo (shift 1) X X) :
    dimH (piNegTwo '' X) = ENNReal.ofReal (symEntropy X / Real.log 2) :=
  le_antisymm (dimH_image_piNegTwo_le hX_ne hX_inv) (le_dimH_image_piNegTwo hX_cl hX_ne hX_inv)

/-! ### 3. Exact Hausdorff dimension of $S_{-2}(a, b)$ and `survivorDim` -/

/-- Countable symmetric difference preserves Hausdorff dimension in $\mathbb{R}$. -/
theorem dimH_eq_of_countable_symmDiff {A B : Set ℝ} (h : (symmDiff A B).Countable) :
    dimH A = dimH B := by
  have hle : ∀ {S T : Set ℝ}, (symmDiff S T).Countable → dimH S ≤ dimH T := fun {S T} hST ↦ by
    have hsub : S ⊆ T ∪ symmDiff S T := fun x hx ↦
      by_cases (fun hxT : x ∈ T ↦ Or.inl hxT) (fun hxT ↦ Or.inr (Or.inl ⟨hx, hxT⟩))
    calc dimH S ≤ dimH (T ∪ symmDiff S T) := dimH_mono hsub
      _ = max (dimH T) (dimH (symmDiff S T)) := dimH_union T (symmDiff S T)
      _ = dimH T := by rw [hST.dimH_zero, max_eq_left _root_.zero_le]
  exact le_antisymm (hle h) (hle (by rwa [symmDiff_comm]))

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ has Hausdorff dimension $1$. -/
@[simp] theorem dimH_Icc_zero_one : dimH (Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm (Dynamics.dimH_le_one _) ?_
  have hne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩
  rw [Real.dimH_of_nonempty_interior hne]; simp

/-- For any nonempty hole $(a, b)$ with $a \in (0, 1 / 2]$, $b \in [1 / 2, 1)$, and $a < b$, the
symmetric difference between $S_{-2}(a, b)$ and $\pi_{-2}(\Omega(\tau_{-2}(a-), \tau_{-2}(b+)))$
is contained in the countable precritical set $C(T_{-2})$. -/
theorem symmDiff_survivorSet_negDoubling_subset_precriticalSet {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) (hb : b ∈ Ico (1 / 2 : ℝ) 1) (hab : a < b) :
    symmDiff (survivorSet negDoublingMap (1 / 2) a b)
      (piNegTwo '' omegaSpace
        (lowerItinerary negDoublingMap (1 / 2) a)
        (upperItinerary negDoublingMap (1 / 2) b)) ⊆
      precriticalSet negDoublingMap (1 / 2) := by
  let ba := lowerItinerary negDoublingMap (1 / 2) a
  let bb := upperItinerary negDoublingMap (1 / 2) b
  have hpi_ba := piNegTwo_lowerItinerary_negDoublingMap ⟨ha.1.le, ha.2.trans (by norm_num)⟩
  have hpi_bb := piNegTwo_upperItinerary_negDoublingMap
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hb.1, hb.2.le⟩
  rintro x (⟨hxS, hx_notP⟩ | ⟨⟨ω, hω_om, rfl⟩, hx_notS⟩)
  · by_contra hx_notC
    have hxIcc : x ∈ Icc 0 1 := by rw [survivorSet_def, ite_eq_left hab] at hxS; exact hxS.1
    let u := itinerary negDoublingMap (1 / 2) x
    have hpi_u : piNegTwo u = x := piNegTwo_itinerary_negDoublingMap hxIcc hx_notC
    obtain ⟨hno_u, _, hiter_u⟩ :=
      forall_shift_ne_and_iterate_piNegTwo_of_notMem_precriticalSet (hpi_u.symm ▸ hx_notC)
    refine hx_notP ⟨u, mem_omegaSpace_iff_altLe_or_altLe.mpr fun n ↦ ?_, hpi_u⟩
    have hno_sn : ∀ m : ℕ, shift m (shift n u) ≠ ellZero ∧ shift m (shift n u) ≠ rZero :=
      fun m ↦ by rw [← shift_add]; exact hno_u (n + m)
    obtain ⟨heq_it, _, _⟩ :=
      isDecreasingLorenzMap_negDoublingMap.iterate_completedMap_eq_of_notMem_precriticalSet
        a b ⟨hxIcc, hx_notC⟩ n
    have hnot_Ioo : negDoublingMap^[n] x ∉ Ioo a b := by
      rw [survivorSet_def, ite_eq_left hab] at hxS; exact heq_it ▸ hxS.2 n
    rw [← hpi_u, hiter_u n, ← hpi_ba, ← hpi_bb, mem_Ioo, not_and_or, not_lt, not_lt] at hnot_Ioo
    exact hnot_Ioo.elim
      (fun hle ↦ Or.inl ((piNegTwo_le_iff_altLe_of_forall_shift_ne hno_sn).1.mp hle))
      (fun hge ↦ Or.inr ((piNegTwo_le_iff_altLe_of_forall_shift_ne hno_sn).2.mp hge))
  · by_contra hx_notC
    obtain ⟨_, _, hiter⟩ := forall_shift_ne_and_iterate_piNegTwo_of_notMem_precriticalSet hx_notC
    refine hx_notS ?_
    rw [survivorSet_def, ite_eq_left hab]
    refine ⟨piNegTwo_mem_Icc ω, fun n ↦ ?_⟩
    obtain ⟨heq_it, _, _⟩ :=
      isDecreasingLorenzMap_negDoublingMap.iterate_completedMap_eq_of_notMem_precriticalSet
        a b ⟨piNegTwo_mem_Icc ω, hx_notC⟩ n
    rw [heq_it, hiter n, ← hpi_ba, ← hpi_bb, mem_Ioo, not_and_or, not_lt, not_lt]
    exact (mem_omegaSpace_iff_altLe_or_altLe.mp hω_om n).elim
      (fun hle ↦ Or.inl (piNegTwo_mono hle)) (fun hge ↦ Or.inr (piNegTwo_mono hge))

/-- Exact Bowen–Furstenberg Hausdorff dimension formula for the negative-doubling survivor set:
for every $a \in (0, 1 / 2]$ and $b \in [1 / 2, 1)$,
$\dim_{\mathrm{H}}(S_{-2}(a, b))
= \mathrm{ENNReal.ofReal}(h_{\mathrm{top}}(S_{-2}(a, b)) / \log 2)$. -/
theorem dimH_survivorSet_negDoublingMap {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) (hb : b ∈ Ico (1 / 2 : ℝ) 1) :
    dimH (survivorSet negDoublingMap (1 / 2) a b) =
      ENNReal.ofReal (survivorEntropy negDoublingMap (1 / 2) a b / Real.log 2) := by
  rcases lt_or_eq_of_le (ha.2.trans hb.1) with hab | hab_eq
  · let ba := lowerItinerary negDoublingMap (1 / 2) a
    let bb := upperItinerary negDoublingMap (1 / 2) b
    have hcnt := isDecreasingLorenzMap_negDoublingMap.countable_precriticalSet.mono
      (symmDiff_survivorSet_negDoubling_subset_precriticalSet ha hb hab)
    rw [dimH_eq_of_countable_symmDiff hcnt,
      dimH_image_piNegTwo (isClosed_omegaSpace ba bb) (omegaSpace_nonempty ba bb)
        (mapsTo_shift_omegaSpace ba bb 1),
      (isExpansiveDecreasingLorenzMap_negDoublingMap.survivorEntropy_eq_symEntropy_and_negDoubling
        ha hb).1]
  · have ha_eq : a = 1 / 2 := le_antisymm ha.2 (hab_eq ▸ hb.1)
    have hb_eq : b = 1 / 2 := hab_eq.symm.trans ha_eq
    subst ha_eq; subst hb_eq
    rw [survivorSet_empty_hole, dimH_Icc_zero_one, survivorEntropy_negDoublingMap_half_half,
      div_self (Real.log_pos _root_.one_lt_two).ne', ENNReal.ofReal_one]

/-- Real-valued Hausdorff dimension function $\eta(a, b) = \dim_{\mathrm{H}}(S_{-2}(a, b))$ of the
negative-doubling survivor set. -/
noncomputable def survivorDim (a b : ℝ) : ℝ :=
  (dimH (survivorSet negDoublingMap (1 / 2) a b)).toReal

theorem survivorDim_def (a b : ℝ) :
    survivorDim a b = (dimH (survivorSet negDoublingMap (1 / 2) a b)).toReal := rfl

/-- On $a \in (0, 1 / 2]$ and $b \in [1 / 2, 1)$, `survivorDim a b` equals
`survivorEntropy negDoublingMap (1 / 2) a b / Real.log 2`. -/
theorem survivorDim_eq_survivorEntropy_div_log_two {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) (hb : b ∈ Ico (1 / 2 : ℝ) 1) :
    survivorDim a b = survivorEntropy negDoublingMap (1 / 2) a b / Real.log 2 := by
  rw [survivorDim_def, dimH_survivorSet_negDoublingMap ha hb]
  have hent :=
    (isExpansiveDecreasingLorenzMap_negDoublingMap.survivorEntropy_eq_symEntropy_and_negDoubling
      ha hb).1
  refine ENNReal.toReal_ofReal ?_
  rw [hent]
  exact div_nonneg (symEntropy_nonneg (omegaSpace_nonempty _ _))
    (Real.log_pos _root_.one_lt_two).le

/-- Symbolic entropy formula for `survivorDim a b` on $a \in (0, 1 / 2]$ and $b \in [1 / 2, 1)$. -/
theorem survivorDim_eq_symEntropy_div_log_two {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) (hb : b ∈ Ico (1 / 2 : ℝ) 1) :
    survivorDim a b =
      symEntropy (omegaSpace
        (lowerItinerary negDoublingMap (1 / 2) a)
        (upperItinerary negDoublingMap (1 / 2) b)) / Real.log 2 := by
  rw [survivorDim_eq_survivorEntropy_div_log_two ha hb,
    (isExpansiveDecreasingLorenzMap_negDoublingMap.survivorEntropy_eq_symEntropy_and_negDoubling
      ha hb).1]

/-- For all real parameters $a, b$, `survivorDim a b` lies in $[0, 1]$. -/
theorem survivorDim_mem_Icc (a b : ℝ) : survivorDim a b ∈ Icc 0 1 := by
  rw [survivorDim_def]
  exact ⟨ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (Dynamics.dimH_le_one _)⟩

/-- At the empty critical hole $(1 / 2, 1 / 2)$, `survivorDim (1 / 2) (1 / 2) = 1`. -/
theorem survivorDim_half_half : survivorDim (1 / 2) (1 / 2) = 1 := by
  rw [survivorDim_def, survivorSet_empty_hole, dimH_Icc_zero_one, ENNReal.toReal_one]

/-- For fixed $a \in (0, 1 / 2]$, $b \mapsto \eta(a, b)$ is antitone on $[1 / 2, 1)$. -/
theorem survivorDim_anti_right {a b₁ b₂ : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1 / 2))
    (hb₁ : b₁ ∈ Ico (1 / 2 : ℝ) 1) (hb₂ : b₂ ∈ Ico (1 / 2 : ℝ) 1) (h12 : b₁ ≤ b₂) :
    survivorDim a b₂ ≤ survivorDim a b₁ := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [survivorDim_eq_symEntropy_div_log_two ha hb₂,
      survivorDim_eq_symEntropy_div_log_two ha hb₁]
    exact div_le_div_of_nonneg_right
      (symEntropy_omegaSpace_anti_left_mono_right (altLe_refl _)
        (altLe_of_altLt (altLt_upperItinerary_negDoublingMap_of_lt hb₁ hb₂ hlt)))
      (Real.log_pos _root_.one_lt_two).le

/-- For fixed $b \in [1 / 2, 1)$, $a \mapsto \eta(a, b)$ is monotone on $(0, 1 / 2]$. -/
theorem survivorDim_mono_left {a₁ a₂ b : ℝ}
    (ha₁ : a₁ ∈ Ioc (0 : ℝ) (1 / 2)) (ha₂ : a₂ ∈ Ioc (0 : ℝ) (1 / 2))
    (hb : b ∈ Ico (1 / 2 : ℝ) 1) (h12 : a₁ ≤ a₂) :
    survivorDim a₁ b ≤ survivorDim a₂ b := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [survivorDim_eq_symEntropy_div_log_two ha₁ hb,
      survivorDim_eq_symEntropy_div_log_two ha₂ hb]
    have ha₁Icc : a₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁.1.le, ha₁.2.trans (by norm_num)⟩
    have ha₂Icc : a₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₂.1.le, ha₂.2.trans (by norm_num)⟩
    exact div_le_div_of_nonneg_right
      (symEntropy_omegaSpace_anti_left_mono_right
        (altLe_trans (isDecreasingLorenzMap_negDoublingMap.altLe_lower_upper ha₁Icc)
          (isDecreasingLorenzMap_negDoublingMap.altLe_upper_lower_of_lt ha₁Icc ha₂Icc hlt))
        (altLe_refl _))
      (Real.log_pos _root_.one_lt_two).le

/-! ### 4. Degenerate endpoint-hole dimension zero and countably infinite critical-endpoint sets -/

/-- For $1 / 2 \le b$, the degenerate left-endpoint survivor set $S_{-2}(0, b)$ has Hausdorff
dimension $0$. -/
theorem dimH_survivorSet_negDoublingMap_zero_left {b : ℝ} (hb : 1 / 2 ≤ b) :
    dimH (survivorSet negDoublingMap (1 / 2) 0 b) = 0 :=
  (countable_survivorSet_negDoublingMap_zero_left hb).dimH_zero

/-- Real-valued survivor dimension vanishes at $a = 0$ whenever $1 / 2 \le b$. -/
theorem survivorDim_zero_left {b : ℝ} (hb : 1 / 2 ≤ b) : survivorDim 0 b = 0 := by
  rw [survivorDim_def, dimH_survivorSet_negDoublingMap_zero_left hb, ENNReal.toReal_zero]

/-- For $a \le 1 / 2$, the degenerate right-endpoint survivor set $S_{-2}(a, 1)$ has Hausdorff
dimension $0$. -/
theorem dimH_survivorSet_negDoublingMap_one_right {a : ℝ} (ha : a ≤ 1 / 2) :
    dimH (survivorSet negDoublingMap (1 / 2) a 1) = 0 :=
  (countable_survivorSet_negDoublingMap_one_right ha).dimH_zero

/-- Real-valued survivor dimension vanishes at $b = 1$ whenever $a \le 1 / 2$. -/
theorem survivorDim_one_right {a : ℝ} (ha : a ≤ 1 / 2) : survivorDim a 1 = 0 := by
  rw [survivorDim_def, dimH_survivorSet_negDoublingMap_one_right ha, ENNReal.toReal_zero]

private theorem injective_affine_half_iter {g : ℝ → ℝ} {x₀ p c : ℝ}
    (hc : c ≠ 0) (hstep : ∀ k : ℕ, g^[k] x₀ - p = (-1 / 2 : ℝ) ^ k * c) :
    Function.Injective (fun k : ℕ ↦ g^[k] x₀) := by
  have habs : ∀ k : ℕ, |g^[k] x₀ - p| = |c| * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [hstep k, abs_mul, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, mul_comm]
  have hanti : StrictAnti (fun k : ℕ ↦ |g^[k] x₀ - p|) := fun i j hij ↦ by
    dsimp only; rw [habs i, habs j]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij)
      (abs_pos.mpr hc)
  exact fun _ _ hij ↦ hanti.injective (congrArg (fun x ↦ |x - p|) hij)

/-- For the critical-endpoint hole $(0, 1 / 2)$, the completed critical point $1 / 2$ and its
iterated right-branch preimages form a countably infinite survivor set $S_{-2}(0, 1 / 2)$. -/
theorem infinite_survivorSet_negDoublingMap_zero_half :
    (survivorSet negDoublingMap (1 / 2) 0 (1 / 2)).Infinite := by
  let T := completedMap negDoublingMap (1 / 2) 0 (1 / 2)
  have hT_half : T (1 / 2) = 1 := by
    change completedMap negDoublingMap (1 / 2) 0 (1 / 2) (1 / 2) = 1
    rw [completedMap_def, ite_eq_right (fun h ↦ by norm_num at h),
      ite_eq_left ⟨by norm_num, rfl⟩, rightCompletedMap_self, limRight_negDoublingMap]
  have hT_zero : T 0 = 1 :=
    (completedMap_of_ne _ (by norm_num : (0 : ℝ) ≠ 1 / 2)).trans negDoublingMap_zero
  have hT_one : T 1 = 0 :=
    (completedMap_of_ne _ (by norm_num : (1 : ℝ) ≠ 1 / 2)).trans negDoublingMap_one
  have h01_iter : ∀ n : ℕ, T^[n] 1 = 0 ∨ T^[n] 1 = 1 := fun n ↦ by
    induction n with
    | zero => exact Or.inr rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.elim (fun h ↦ Or.inr (by rw [h, hT_zero])) (fun h ↦ Or.inl (by rw [h, hT_one]))
  have hhalf_mem : (1 / 2 : ℝ) ∈ survivorSet negDoublingMap (1 / 2) 0 (1 / 2) := by
    rw [survivorSet_def, ite_eq_left (by norm_num)]
    refine ⟨⟨by norm_num, by norm_num⟩, fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ m =>
      change T^[m + 1] (1 / 2) ∉ Ioo 0 (1 / 2)
      rw [Function.iterate_succ_apply, hT_half]
      rcases h01_iter m with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
  let gR : ℝ → ℝ := fun y ↦ 1 - y / 2
  have hseq : ∀ k : ℕ, gR^[k] (1 / 2) ∈ survivorSet negDoublingMap (1 / 2) 0 (1 / 2) ∧
      gR^[k] (1 / 2) ∈ Ico (1 / 2 : ℝ) 1 ∧
      gR^[k] (1 / 2) - 2 / 3 = (-1 / 2 : ℝ) ^ k * (-1 / 6 : ℝ) := fun k ↦ by
    induction k with
    | zero => exact ⟨hhalf_mem, ⟨le_rfl, by norm_num⟩, by norm_num⟩
    | succ k ih =>
      obtain ⟨hmem_k, hIco_k, hdiff_k⟩ := ih
      let z := gR (gR^[k] (1 / 2))
      have hz_gt : 1 / 2 < z := by dsimp [z, gR]; linarith [hIco_k.2]
      have hz_lt : z < 1 := by dsimp [z, gR]; linarith [hIco_k.1]
      have hTz : T z = gR^[k] (1 / 2) := by
        change completedMap negDoublingMap (1 / 2) 0 (1 / 2) z = gR^[k] (1 / 2)
        rw [completedMap_of_ne _ hz_gt.ne', negDoublingMap_of_gt hz_gt]; dsimp [z, gR]; ring
      have hz_surv : z ∈ survivorSet negDoublingMap (1 / 2) 0 (1 / 2) := by
        rw [survivorSet_def, ite_eq_left (by norm_num)] at hmem_k ⊢
        refine ⟨⟨by linarith, hz_lt.le⟩, fun n ↦ ?_⟩
        cases n with
        | zero =>
          rw [Function.iterate_zero_apply, mem_Ioo]; exact fun h ↦ not_lt_of_ge hz_gt.le h.2
        | succ m =>
          change T^[m + 1] z ∉ Ioo 0 (1 / 2)
          rw [Function.iterate_succ_apply, hTz]; exact hmem_k.2 m
      have hz_diff : z - 2 / 3 = (-1 / 2 : ℝ) ^ (k + 1) * (-1 / 6 : ℝ) := by
        have hstep : z - 2 / 3 = (-1 / 2 : ℝ) * (gR^[k] (1 / 2) - 2 / 3) := by dsimp [z, gR]; ring
        rw [hstep, hdiff_k, pow_succ']; ring
      simpa only [Function.iterate_succ_apply'] using
        (⟨hz_surv, ⟨hz_gt.le, hz_lt⟩, hz_diff⟩ :
          z ∈ survivorSet negDoublingMap (1 / 2) 0 (1 / 2) ∧
            z ∈ Ico (1 / 2 : ℝ) 1 ∧ z - 2 / 3 = (-1 / 2 : ℝ) ^ (k + 1) * (-1 / 6 : ℝ))
  exact Set.infinite_of_injective_forall_mem
    (injective_affine_half_iter (by norm_num) fun k ↦ (hseq k).2.2) fun k ↦ (hseq k).1

/-- For the critical-endpoint hole $(1 / 2, 1)$, the completed critical point $1 / 2$ and its
iterated left-branch preimages form a countably infinite survivor set $S_{-2}(1 / 2, 1)$. -/
theorem infinite_survivorSet_negDoublingMap_half_one :
    (survivorSet negDoublingMap (1 / 2) (1 / 2) 1).Infinite := by
  let T := completedMap negDoublingMap (1 / 2) (1 / 2) 1
  have hT_half : T (1 / 2) = 0 := by
    change completedMap negDoublingMap (1 / 2) (1 / 2) 1 (1 / 2) = 0
    rw [completedMap_def, ite_eq_left ⟨rfl, by norm_num⟩, leftCompletedMap_self,
      limLeft_negDoublingMap]
  have hT_zero : T 0 = 1 :=
    (completedMap_of_ne _ (by norm_num : (0 : ℝ) ≠ 1 / 2)).trans negDoublingMap_zero
  have hT_one : T 1 = 0 :=
    (completedMap_of_ne _ (by norm_num : (1 : ℝ) ≠ 1 / 2)).trans negDoublingMap_one
  have h01_iter : ∀ n : ℕ, T^[n] 0 = 0 ∨ T^[n] 0 = 1 := fun n ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.elim (fun h ↦ Or.inr (by rw [h, hT_zero])) (fun h ↦ Or.inl (by rw [h, hT_one]))
  have hhalf_mem : (1 / 2 : ℝ) ∈ survivorSet negDoublingMap (1 / 2) (1 / 2) 1 := by
    rw [survivorSet_def, ite_eq_left (by norm_num)]
    refine ⟨⟨by norm_num, by norm_num⟩, fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ m =>
      change T^[m + 1] (1 / 2) ∉ Ioo (1 / 2) 1
      rw [Function.iterate_succ_apply, hT_half]
      rcases h01_iter m with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
  let gL : ℝ → ℝ := fun y ↦ (1 - y) / 2
  have hseq : ∀ k : ℕ, gL^[k] (1 / 2) ∈ survivorSet negDoublingMap (1 / 2) (1 / 2) 1 ∧
      gL^[k] (1 / 2) ∈ Ioc (0 : ℝ) (1 / 2) ∧
      gL^[k] (1 / 2) - 1 / 3 = (-1 / 2 : ℝ) ^ k * (1 / 6 : ℝ) := fun k ↦ by
    induction k with
    | zero => exact ⟨hhalf_mem, ⟨by norm_num, le_rfl⟩, by norm_num⟩
    | succ k ih =>
      obtain ⟨hmem_k, hIoc_k, hdiff_k⟩ := ih
      let z := gL (gL^[k] (1 / 2))
      have hz_pos : 0 < z := by dsimp [z, gL]; linarith [hIoc_k.2]
      have hz_lt : z < 1 / 2 := by dsimp [z, gL]; linarith [hIoc_k.1]
      have hTz : T z = gL^[k] (1 / 2) := by
        change completedMap negDoublingMap (1 / 2) (1 / 2) 1 z = gL^[k] (1 / 2)
        rw [completedMap_of_ne _ hz_lt.ne, negDoublingMap_of_lt hz_lt]; dsimp [z, gL]; ring
      have hz_surv : z ∈ survivorSet negDoublingMap (1 / 2) (1 / 2) 1 := by
        rw [survivorSet_def, ite_eq_left (by norm_num)] at hmem_k ⊢
        refine ⟨⟨hz_pos.le, by linarith⟩, fun n ↦ ?_⟩
        cases n with
        | zero => rw [Function.iterate_zero_apply, mem_Ioo]; exact fun h ↦ not_lt_of_ge hz_lt.le h.1
        | succ m =>
          change T^[m + 1] z ∉ Ioo (1 / 2) 1
          rw [Function.iterate_succ_apply, hTz]; exact hmem_k.2 m
      have hz_diff : z - 1 / 3 = (-1 / 2 : ℝ) ^ (k + 1) * (1 / 6 : ℝ) := by
        have hstep : z - 1 / 3 = (-1 / 2 : ℝ) * (gL^[k] (1 / 2) - 1 / 3) := by dsimp [z, gL]; ring
        rw [hstep, hdiff_k, pow_succ']; ring
      simpa only [Function.iterate_succ_apply'] using
        (⟨hz_surv, ⟨hz_pos, hz_lt.le⟩, hz_diff⟩ :
          z ∈ survivorSet negDoublingMap (1 / 2) (1 / 2) 1 ∧
            z ∈ Ioc (0 : ℝ) (1 / 2) ∧ z - 1 / 3 = (-1 / 2 : ℝ) ^ (k + 1) * (1 / 6 : ℝ))
  exact Set.infinite_of_injective_forall_mem
    (injective_affine_half_iter (by norm_num) fun k ↦ (hseq k).2.2) fun k ↦ (hseq k).1

end Papers.arxiv_2610_03327
