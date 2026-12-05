module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18286.D1Metric
public import Papers.arxiv_2608_18286.UniformBounds

/-!
# Joint Extremal $3$-Dimensional Copula and Dimensional Asymptotics

This module formalizes Example 3.8 (and Figure 2) and Remark 3.9 of Kokol Bukovšek, Stopar, and
Trutschnig (`arXiv:2608.18286`) on the canonical carrier `ProbabilityTheory.MultivariateCopula d`:

* The parity-odd dyadic map `dyadicParityFlip : (Fin 2 → ℝ) → ℝ` realizing the limit of the IFSP
  reflected-cube construction in Figure 2, its measurability (`measurable_dyadicParityFlip`),
  `[0, 1]`-range (`dyadicParityFlip_mem_Icc`), and uniform $1$- and $2$-dimensional pushforward
  laws (`map_dyadicParityFlip_unitCubeMeasure`, `map_fst_dyadicParityFlip_unitCubeMeasure`,
  `map_snd_dyadicParityFlip_unitCubeMeasure`).
* The $3$-dimensional copula `dyadicParityCopula3 : MultivariateCopula 3` induced by
  `(U₁, U₂, dyadicParityFlip (U₁, U₂))`, proving `HasUniformSubmarginals dyadicParityCopula3`,
  `IsCompletelyDependent dyadicParityCopula3`, `d1Dist_dyadicParityCopula3_indep` (`= 1 / 3`),
  `dyadicParityCopula3_half` (`= 0`), `uniformDist_dyadicParityCopula3_indep` (`= 1 / 8`), and
  joint extremality (`exists_joint_extremal_copula_three`, `Example 3.8`).
* Exponential decay `tendsto_supUniformDistIndep_atTop` (`Δ_{d_∞} = 2^{-(m+1)} → 0`, `Remark 3.9`).

## Source correspondence

* Section 3 (`Example 3.8`, `Figure 2` / `\label{fig2}`, and `Remark 3.9` in
  `manuscript.tex`, lines 497–534).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_18286

/-! ### 1. Bitwise Parity-Odd Dyadic Map and Binary Arithmetic -/

private def dyadicDigit (k : ℕ) (t : ℝ) : ℕ :=
  Nat.floor (max 0 (min t 1) * (2 : ℝ) ^ (k + 1)) % 2
private def parityOddDigit (k : ℕ) (x : Fin 2 → ℝ) : ℕ :=
  1 - (dyadicDigit k (x 0) + dyadicDigit k (x 1)) % 2

/-- Bitwise parity-odd dyadic map $g : \mathbb{R}^2 \to [0, 1]$ sending $(x_0, x_1)$ to the binary
expansion whose $k$-th bit is $1 - ((b_k(x_0) + b_k(x_1)) \bmod 2)$, ensuring that
$b_k(x_0) + b_k(x_1) + b_k(g(x_0, x_1))$ is odd for every $k \in \mathbb{N}$. -/
def dyadicParityFlip (x : Fin 2 → ℝ) : ℝ :=
  ∑' k : ℕ, (parityOddDigit k x : ℝ) * (1 / 2 : ℝ) ^ (k + 1)

/-- Definitional unfolding of `dyadicParityFlip`. -/
theorem dyadicParityFlip_def (x : Fin 2 → ℝ) :
    dyadicParityFlip x =
      ∑' k : ℕ,
        ((1 - (Nat.floor (max 0 (min (x 0) 1) * (2 : ℝ) ^ (k + 1)) % 2 +
          Nat.floor (max 0 (min (x 1) 1) * (2 : ℝ) ^ (k + 1)) % 2) % 2 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ (k + 1) :=
  (rfl)

private lemma parityOddDigit_le_one (k : ℕ) (x : Fin 2 → ℝ) : parityOddDigit k x ≤ 1 := by
  dsimp only [parityOddDigit]; omega
private lemma summable_half_pow : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
private lemma dyadicParityFlip_term_le (k : ℕ) (x : Fin 2 → ℝ) :
    (parityOddDigit k x : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hb : (parityOddDigit k x : ℝ) ≤ 1 := by exact_mod_cast parityOddDigit_le_one k x
  calc (parityOddDigit k x : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
      ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
private lemma summable_dyadicParityFlip_term (x : Fin 2 → ℝ) :
    Summable (fun k : ℕ ↦ (parityOddDigit k x : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ dyadicParityFlip_term_le k x)
    summable_half_pow

/-- `dyadicParityFlip` is Borel measurable on `Fin 2 → ℝ`. -/
theorem measurable_dyadicParityFlip : Measurable dyadicParityFlip := by
  refine Measurable.tsum fun k ↦ ?_
  have hdigit (i : Fin 2) : Measurable (fun x : Fin 2 → ℝ ↦ dyadicDigit k (x i)) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ n % 2)).comp
      ((Monotone.measurable (fun (_ : ℝ) (_ : ℝ) hab ↦ Nat.floor_mono
        (mul_le_mul_of_nonneg_right (max_le_max_left 0 (min_le_min_right 1 hab))
          (by positivity)))).comp
        (measurable_pi_apply i))
  exact (Measurable.of_discrete.comp
    ((Measurable.of_discrete (f := fun n : ℕ ↦ 1 - n % 2)).comp
      ((hdigit 0).add (hdigit 1)))).mul measurable_const

/-- `dyadicParityFlip` takes values in `[0, 1]`. -/
theorem dyadicParityFlip_mem_Icc (x : Fin 2 → ℝ) : dyadicParityFlip x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dyadicParityFlip]
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  have hle := (summable_dyadicParityFlip_term x).tsum_le_tsum
    (fun k ↦ dyadicParityFlip_term_le k x) summable_half_pow
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  linarith

private def dyadicIco (n r : ℕ) : Set ℝ :=
  Set.Ico ((r : ℝ) / (2 ^ n : ℝ)) (((r + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))

private lemma dyadicDigit_eq_of_mem_dyadicIco {n r k : ℕ} (hr : r < 2 ^ n) (hk : k < n)
    {t : ℝ} (ht : t ∈ dyadicIco n r) :
    dyadicDigit k t = (r / 2 ^ (n - (k + 1))) % 2 := by
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have ht1 : t ≤ 1 := ht.2.le.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hr))
  dsimp only [dyadicDigit]
  rw [min_eq_left ht1, max_eq_right ht0]
  congr 1
  let d : ℕ := 2 ^ (n - (k + 1))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h2n : (2 ^ n : ℝ) = (d : ℝ) * (2 : ℝ) ^ (k + 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_add]
    dsimp only [d]; push_cast; rfl
  have hlo : ((r / d : ℕ) : ℝ) ≤ t * (2 : ℝ) ^ (k + 1) := by
    have h1 : (r : ℝ) ≤ t * ((d : ℝ) * (2 : ℝ) ^ (k + 1)) := by
      rw [← h2n]; exact (div_le_iff₀ (by positivity)).mp ht.1
    have h2 : ((r / d : ℕ) : ℝ) * (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.div_mul_le_self r d
    nlinarith
  have hhi : t * (2 : ℝ) ^ (k + 1) < ((r / d + 1 : ℕ) : ℝ) := by
    have h1 : t * ((d : ℝ) * (2 : ℝ) ^ (k + 1)) < ((r + 1 : ℕ) : ℝ) := by
      rw [← h2n]; exact (lt_div_iff₀ (by positivity)).mp ht.2
    have h2r : ((r + 1 : ℕ) : ℝ) ≤ ((r / d + 1 : ℕ) : ℝ) * (d : ℝ) := by
      have h2 : r + 1 ≤ (r / d + 1) * d := by
        dsimp only [d]; linarith [Nat.lt_div_mul_add (Nat.two_pow_pos (n - (k + 1))) (a := r)]
      exact_mod_cast h2
    nlinarith
  push_cast at hhi
  exact (Nat.floor_eq_iff (mul_nonneg ht0 (by positivity))).mpr ⟨hlo, hhi⟩

private def parityFlipNat (n r₀ r₁ : ℕ) : ℕ := (2 ^ n - 1) ^^^ r₀ ^^^ r₁

private lemma parityFlipNat_lt_two_pow {n r₀ r₁ : ℕ} (hr₀ : r₀ < 2 ^ n) (hr₁ : r₁ < 2 ^ n) :
    parityFlipNat n r₀ r₁ < 2 ^ n :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos n) zero_lt_one) hr₀) hr₁

private lemma parityFlipNat_involutive (n r₀ r₁ : ℕ) :
    parityFlipNat n r₀ (parityFlipNat n r₀ r₁) = r₁ := by
  simp only [parityFlipNat, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma parityFlipNat_bit_eq {n r₀ r₁ j : ℕ} (hj : j < n) :
    (parityFlipNat n r₀ r₁ / 2 ^ j) % 2 = 1 - ((r₀ / 2 ^ j) % 2 + (r₁ / 2 ^ j) % 2) % 2 := by
  have hb (m : ℕ) : (m / 2 ^ j) % 2 = if m.testBit j then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with h
    · exact of_decide_eq_true h
    · simp only [decide_eq_true_eq] at h
      have hlt : (m / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide); omega
  rw [hb, hb r₀, hb r₁]
  simp only [parityFlipNat, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj]
  cases r₀.testBit j <;> cases r₁.testBit j <;> simp

private lemma nat_bit_sum_lt_two_pow :
    ∀ (n r : ℕ), r < 2 ^ n →
      ∑ k ∈ Finset.range n, ((r / 2 ^ (n - (k + 1))) % 2) * 2 ^ (n - (k + 1)) = r
  | 0, r, hr => by have hr0 : r = 0 := by simp at hr; omega
                   rw [hr0]; simp
  | n + 1, r, hr => by
      rw [Finset.sum_range_succ]
      have hpref :
          ∑ k ∈ Finset.range n,
            ((r / 2 ^ (n + 1 - (k + 1))) % 2) * 2 ^ (n + 1 - (k + 1)) =
            (∑ k ∈ Finset.range n,
              (((r / 2) / 2 ^ (n - (k + 1))) % 2) * 2 ^ (n - (k + 1))) * 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hexp : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]; ring
      rw [pow_succ'] at hr
      rw [hpref, nat_bit_sum_lt_two_pow n (r / 2) (Nat.div_lt_of_lt_mul hr)]
      simp; omega

private lemma dyadicParityFlip_mem_Icc_of_mem_dyadicIco {n r₀ r₁ : ℕ}
    (hr₀ : r₀ < 2 ^ n) (hr₁ : r₁ < 2 ^ n) {x : Fin 2 → ℝ}
    (hx₀ : x 0 ∈ dyadicIco n r₀) (hx₁ : x 1 ∈ dyadicIco n r₁) :
    dyadicParityFlip x ∈
      Set.Icc ((parityFlipNat n r₀ r₁ : ℝ) / (2 ^ n : ℝ))
        (((parityFlipNat n r₀ r₁ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) := by
  let r₂ := parityFlipNat n r₀ r₁
  have hr₂ : r₂ < 2 ^ n := parityFlipNat_lt_two_pow hr₀ hr₁
  rw [dyadicParityFlip, ← (summable_dyadicParityFlip_term x).sum_add_tsum_nat_add n]
  have hhead :
      (∑ k ∈ Finset.range n, (parityOddDigit k x : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
        (r₂ : ℝ) / (2 ^ n : ℝ) := by
    refine (eq_div_iff (by positivity)).mpr ?_
    rw [Finset.sum_mul, ← nat_bit_sum_lt_two_pow n r₂ hr₂]
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hdig : parityOddDigit k x = (r₂ / 2 ^ (n - (k + 1))) % 2 := by
      dsimp only [parityOddDigit, r₂]
      rw [dyadicDigit_eq_of_mem_dyadicIco hr₀ hkn hx₀,
        dyadicDigit_eq_of_mem_dyadicIco hr₁ hkn hx₁, parityFlipNat_bit_eq (by omega)]
    have hpow : (1 / 2 : ℝ) ^ (k + 1) * (2 ^ n : ℝ) = (2 ^ (n - (k + 1)) : ℝ) := by
      have h2eq : (2 ^ n : ℝ) = (2 : ℝ) ^ (n - (k + 1)) * (2 : ℝ) ^ (k + 1) := by
        conv_lhs => rw [(Nat.sub_add_cancel hkn).symm, pow_add]
      calc (1 / 2 : ℝ) ^ (k + 1) * (2 ^ n : ℝ)
          = (2 : ℝ) ^ (n - (k + 1)) * ((1 / 2 : ℝ) * 2) ^ (k + 1) := by rw [h2eq, mul_pow]; ring
        _ = (2 ^ (n - (k + 1)) : ℝ) := by norm_num
    rw [hdig, mul_assoc, hpow]
  have htail_nonneg :
      0 ≤ ∑' k : ℕ, (parityOddDigit (k + n) x : ℝ) * (1 / 2 : ℝ) ^ (k + n + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have htail_le :
      (∑' k : ℕ, (parityOddDigit (k + n) x : ℝ) * (1 / 2 : ℝ) ^ (k + n + 1)) ≤
        1 / (2 ^ n : ℝ) := by
    have hsum_le :=
      ((summable_dyadicParityFlip_term x).comp_injective (add_left_injective n)).tsum_le_tsum
        (fun k ↦ (dyadicParityFlip_term_le (k + n) x).trans_eq
          (by rw [pow_add, pow_succ]; ring))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          ((1 / 2 : ℝ) ^ (n + 1)))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_le
    exact hsum_le.trans_eq (by rw [pow_succ, one_div_pow]; ring)
  rw [hhead]; dsimp only [r₂]
  refine ⟨by linarith, ?_⟩
  push_cast; rw [add_div]; linarith

/-! ### 2. Dyadic-Box Measure Preservation and Uniform Pushforward Laws -/

private lemma tendsto_half_pow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma measureReal_mono_ae' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s t : Set α} (hst : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae hst)

private lemma pairwiseDisjoint_dyadicIco (n : ℕ) : Pairwise (Disjoint on dyadicIco n) := by
  intro r₁ r₂ hne
  wlog hlt : r₁ < r₂ with H
  · exact (H n hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  dsimp only [Function.onFun, dyadicIco]; rw [Set.disjoint_left]
  intro _ ht₁ ht₂
  have hle : ((r₁ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ (r₂ : ℝ) / (2 ^ n : ℝ) := by
    gcongr; exact_mod_cast hlt
  linarith [ht₁.2, ht₂.1]

private lemma biUnion_dyadicIco (n R : ℕ) :
    (⋃ r ∈ Finset.range R, dyadicIco n r) = Set.Ico (0 : ℝ) ((R : ℝ) / (2 ^ n : ℝ)) := by
  ext t; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, dyadicIco, Set.mem_Ico]
  refine ⟨fun ⟨r, hrR, ht0, ht1⟩ ↦ ⟨le_trans (by positivity) ht0,
    ht1.trans_le (by gcongr; exact_mod_cast hrR)⟩, fun ⟨ht0, htR⟩ ↦ ?_⟩
  have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  refine ⟨Nat.floor (t * (2 ^ n : ℝ)),
    (Nat.floor_lt (mul_nonneg ht0 (by positivity))).mpr ((lt_div_iff₀ h2n).mp htR),
    (div_le_iff₀ h2n).mpr (Nat.floor_le (mul_nonneg ht0 (by positivity))), ?_⟩
  rw [lt_div_iff₀ h2n]; push_cast; exact Nat.lt_floor_add_one _

private lemma measureReal_dyadicIco (n r : ℕ) (hr : r < 2 ^ n) :
    unitUniformMeasure.real (dyadicIco n r) = (1 / (2 : ℝ)) ^ n := by
  have hsub : dyadicIco n r ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht ↦
    ⟨le_trans (by positivity) ht.1, ht.2.le.trans ((div_le_one (by positivity)).mpr
      (by exact_mod_cast hr))⟩
  have hmeas : MeasurableSet (dyadicIco n r) := measurableSet_Ico
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply hmeas,
    Set.inter_eq_left.mpr hsub, dyadicIco, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (by gcongr; exact_mod_cast Nat.le_succ r))]
  push_cast; rw [← sub_div, add_sub_cancel_left, one_div_pow]

private def dyadicRect2 (n r₀ r₁ : ℕ) : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ ![dyadicIco n r₀, dyadicIco n r₁]

private lemma measurableSet_dyadicRect2 (n r₀ r₁ : ℕ) : MeasurableSet (dyadicRect2 n r₀ r₁) :=
  MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ico

private lemma measureReal_dyadicRect2 (n r₀ r₁ : ℕ) (hr₀ : r₀ < 2 ^ n) (hr₁ : r₁ < 2 ^ n) :
    (unitCubeMeasure 2).real (dyadicRect2 n r₀ r₁) = (1 / (2 : ℝ)) ^ (2 * n) := by
  rw [measureReal_def, unitCubeMeasure_def, dyadicRect2, Measure.pi_pi, Fin.prod_univ_two,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, measureReal_dyadicIco n r₀ hr₀,
    measureReal_dyadicIco n r₁ hr₁, ← pow_add, two_mul]

private lemma measure_coord_eq_singleton_zero (i : Fin 2) (c : ℝ) :
    (unitCubeMeasure 2) {x : Fin 2 → ℝ | x i = c} = 0 := by
  rw [show {x : Fin 2 → ℝ | x i = c} = (fun x : Fin 2 → ℝ ↦ x i) ⁻¹' {c} from rfl,
    ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton c),
    map_eval_unitCubeMeasure 2 i, unitUniformMeasure_def,
    Measure.restrict_apply (measurableSet_singleton c)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton c)

private lemma ae_coord_ne_unitCubeMeasure_two (i : Fin 2) (c : ℝ) :
    ∀ᵐ x ∂(unitCubeMeasure 2), x i ≠ c := by
  rw [ae_iff]; simpa only [ne_eq, not_not] using measure_coord_eq_singleton_zero i c

private lemma ae_mem_Ico_unitCubeMeasure_two :
    ∀ᵐ x ∂(unitCubeMeasure 2), x 0 ∈ Set.Ico (0 : ℝ) 1 ∧ x 1 ∈ Set.Ico (0 : ℝ) 1 := by
  filter_upwards [ae_mem_Icc_unitCubeMeasure 2, ae_coord_ne_unitCubeMeasure_two 0 1,
    ae_coord_ne_unitCubeMeasure_two 1 1] with x hIcc hne0 hne1
  exact ⟨⟨(hIcc 0).1, lt_of_le_of_ne (hIcc 0).2 hne0⟩,
    ⟨(hIcc 1).1, lt_of_le_of_ne (hIcc 1).2 hne1⟩⟩

private lemma exists_dyadicIco_of_mem_Ico (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ r < 2 ^ n, t ∈ dyadicIco n r := by
  have ht' : t ∈ ⋃ r ∈ Finset.range (2 ^ n), dyadicIco n r := by
    rw [biUnion_dyadicIco]; simpa [div_self (by positivity : (2 ^ n : ℝ) ≠ 0)] using ht
  simpa only [Set.mem_iUnion, Finset.mem_range, exists_prop] using ht'

private lemma measure_dyadicParityFlip_eq_singleton_zero (y : ℝ) :
    (unitCubeMeasure 2) {x : Fin 2 → ℝ | dyadicParityFlip x = y} = 0 := by
  let S := {x : Fin 2 → ℝ | dyadicParityFlip x = y}
  suffices hreal : (unitCubeMeasure 2).real S = 0 by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top _ _)
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_half_pow
  refine le_antisymm (ge_of_tendsto' hlim fun n : ℕ ↦ ?_) measureReal_nonneg
  let cand : Finset ℕ := (Finset.range (2 ^ n)).filter (fun c ↦
    y ∈ Set.Icc ((c : ℝ) / (2 ^ n : ℝ)) (((c + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)))
  have hcand_card : cand.card ≤ 2 := by
    rcases lt_or_ge y 0 with hy0 | hy0
    · have hemp : cand = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ hc ↦
        not_lt.mpr (le_trans (by positivity) hc.1) hy0
      simp [hemp]
    · let m := Nat.floor (y * (2 ^ n : ℝ))
      have hsub : cand ⊆ {m, m - 1} := by
        intro c hc; obtain ⟨hy_lo, hy_hi⟩ := (Finset.mem_filter.mp hc).2
        have h2 : y * (2 ^ n : ℝ) ≤ (c : ℝ) + 1 := by
          simpa using (le_div_iff₀ (by positivity)).mp hy_hi
        have : (m : ℝ) < (c : ℝ) + 1 + 1 :=
          lt_of_le_of_lt (Nat.floor_le (mul_nonneg hy0 (by positivity))) (by linarith)
        have hcm : c ≤ m := Nat.le_floor ((div_le_iff₀ (by positivity)).mp hy_lo)
        have hmc : m ≤ c + 1 := Nat.lt_succ_iff.mp (by exact_mod_cast this)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  let U := ⋃ r₀ ∈ Finset.range (2 ^ n), ⋃ c ∈ cand, dyadicRect2 n r₀ (parityFlipNat n r₀ c)
  have hS_ae : S ≤ᵐ[unitCubeMeasure 2] U := by
    filter_upwards [ae_mem_Ico_unitCubeMeasure_two] with x ⟨hx₀, hx₁⟩ hyx
    obtain ⟨r₀, hr₀, hx₀_ico⟩ := exists_dyadicIco_of_mem_Ico n hx₀
    obtain ⟨r₁, hr₁, hx₁_ico⟩ := exists_dyadicIco_of_mem_Ico n hx₁
    have hc_cand : parityFlipNat n r₀ r₁ ∈ cand := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (parityFlipNat_lt_two_pow hr₀ hr₁),
        by rw [← hyx]; exact dyadicParityFlip_mem_Icc_of_mem_dyadicIco hr₀ hr₁ hx₀_ico hx₁_ico⟩
    simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨r₀, hr₀, parityFlipNat n r₀ r₁, hc_cand, ?_⟩
    rw [parityFlipNat_involutive n r₀ r₁]; intro i; fin_cases i <;> simpa [dyadicRect2]
  have hU_le : (unitCubeMeasure 2).real U ≤
      ∑ r₀ ∈ Finset.range (2 ^ n), ∑ c ∈ cand,
        (unitCubeMeasure 2).real (dyadicRect2 n r₀ (parityFlipNat n r₀ c)) :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
  rw [Finset.sum_congr rfl fun r₀ hr₀ ↦ Finset.sum_congr rfl fun c hc ↦
    measureReal_dyadicRect2 n r₀ _ (Finset.mem_range.mp hr₀) (parityFlipNat_lt_two_pow
      (Finset.mem_range.mp hr₀) (Finset.mem_range.mp (Finset.mem_filter.mp hc).1))] at hU_le
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hU_le
  push_cast at hU_le
  have hcard_r : (cand.card : ℝ) ≤ 2 := by exact_mod_cast hcand_card
  have hmul : (2 ^ n : ℝ) * ((cand.card : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    calc (2 ^ n : ℝ) * ((cand.card : ℝ) * (1 / 2 : ℝ) ^ (2 * n))
        ≤ (2 ^ n : ℝ) * (2 * (1 / 2 : ℝ) ^ (2 * n)) := by gcongr
      _ = 2 * (((2 ^ n : ℝ) * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n) := by
          rw [two_mul n, pow_add]; ring
      _ = 2 * (1 / 2 : ℝ) ^ n := by
          rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow, one_mul]
  dsimp only [cand] at hmul; push_cast at hmul
  exact (measureReal_mono_ae' hS_ae).trans (hU_le.trans hmul)

private lemma dyadic_box_measureReal (n r₀ r₂ : ℕ) (hr₀ : r₀ < 2 ^ n) (hr₂ : r₂ < 2 ^ n) :
    (unitCubeMeasure 2).real
        {x : Fin 2 → ℝ |
          x 0 < ((r₀ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ∧
            dyadicParityFlip x ≤ ((r₂ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)} =
      (((r₀ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) * (((r₂ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) := by
  let R₀ := r₀ + 1; let R₂ := r₂ + 1
  let B (a : ℕ) : Finset ℕ := (Finset.range (2 ^ n)).filter (fun b ↦ parityFlipNat n a b < R₂)
  have hae_eq :
      {x : Fin 2 → ℝ | x 0 < (R₀ : ℝ) / (2 ^ n : ℝ) ∧ dyadicParityFlip x ≤ (R₂ : ℝ) / (2 ^ n : ℝ)}
        =ᵐ[unitCubeMeasure 2] ⋃ a ∈ Finset.range R₀, ⋃ b ∈ B a, dyadicRect2 n a b := by
    have hae_neq : ∀ᵐ x ∂(unitCubeMeasure 2), dyadicParityFlip x ≠ (R₂ : ℝ) / (2 ^ n : ℝ) := by
      rw [ae_iff]; simpa only [ne_eq, not_not] using
        measure_dyadicParityFlip_eq_singleton_zero ((R₂ : ℝ) / (2 ^ n : ℝ))
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_mem_Ico_unitCubeMeasure_two, hae_neq] with x ⟨hx₀, hx₁⟩ hneq
    obtain ⟨b, hb, hx₁_ico⟩ := exists_dyadicIco_of_mem_Ico n hx₁
    refine ⟨fun ⟨hx₀_lt, hflip_le⟩ ↦ ?_, fun hxU ↦ ?_⟩
    · have hx₀_ico_union : x 0 ∈ ⋃ a ∈ Finset.range R₀, dyadicIco n a := by
        rw [biUnion_dyadicIco]; exact ⟨hx₀.1, hx₀_lt⟩
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx₀_ico_union
      obtain ⟨a, haR₀, hx₀_ico⟩ := hx₀_ico_union
      have hfb := dyadicParityFlip_mem_Icc_of_mem_dyadicIco (by omega) hb hx₀_ico hx₁_ico
      have hc_lt : parityFlipNat n a b < R₂ := by
        by_contra hge; push Not at hge
        have hle1 : (R₂ : ℝ) / (2 ^ n : ℝ) ≤ (parityFlipNat n a b : ℝ) / (2 ^ n : ℝ) := by gcongr
        exact hneq (le_antisymm hflip_le (hle1.trans hfb.1))
      simp only [B, Set.mem_iUnion, Finset.mem_range, Finset.mem_filter, exists_prop]
      exact ⟨a, haR₀, b, ⟨hb, hc_lt⟩, fun i ↦ by fin_cases i <;> simpa [dyadicRect2]⟩
    · simp only [B, Set.mem_iUnion, Finset.mem_range, Finset.mem_filter, exists_prop] at hxU
      obtain ⟨a, haR₀, b', ⟨hb', hc_lt⟩, hx_rect⟩ := hxU
      have hx₀_ico : x 0 ∈ dyadicIco n a := by simpa [dyadicRect2] using hx_rect 0
      have hx₁_ico : x 1 ∈ dyadicIco n b' := by simpa [dyadicRect2] using hx_rect 1
      have hfb := dyadicParityFlip_mem_Icc_of_mem_dyadicIco (by omega) hb' hx₀_ico hx₁_ico
      exact ⟨hx₀_ico.2.trans_le (by gcongr; exact_mod_cast haR₀),
        hfb.2.trans (by gcongr; exact_mod_cast hc_lt)⟩
  have hdisj_outer :
      PairwiseDisjoint (Finset.range R₀ : Set ℕ) (fun a ↦ ⋃ b ∈ B a, dyadicRect2 n a b) := by
    intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro x hx₁ hx₂; simp only [Set.mem_iUnion, exists_prop] at hx₁ hx₂
    obtain ⟨_, _, hx₁'⟩ := hx₁; obtain ⟨_, _, hx₂'⟩ := hx₂
    exact Set.disjoint_left.mp (pairwiseDisjoint_dyadicIco n hne)
      (by simpa [dyadicRect2] using hx₁' 0) (by simpa [dyadicRect2] using hx₂' 0)
  have hdisj_inner (a : ℕ) : PairwiseDisjoint (B a : Set ℕ) (fun b ↦ dyadicRect2 n a b) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp
      (pairwiseDisjoint_dyadicIco n hne) (by simpa [dyadicRect2] using hx₁ 1)
      (by simpa [dyadicRect2] using hx₂ 1)
  rw [measureReal_congr hae_eq, measureReal_biUnion_finset hdisj_outer
    (fun a _ ↦ MeasurableSet.biUnion (B a).countable_toSet
      fun b _ ↦ measurableSet_dyadicRect2 n a b) (fun _ _ ↦ measure_ne_top _ _)]
  have hinner_eq (a : ℕ) (haR₀ : a ∈ Finset.range R₀) :
      (unitCubeMeasure 2).real (⋃ b ∈ B a, dyadicRect2 n a b) =
        (R₂ : ℝ) * (1 / 2 : ℝ) ^ (2 * n) := by
    rw [measureReal_biUnion_finset (hdisj_inner a) (fun b _ ↦ measurableSet_dyadicRect2 n a b)
      (fun _ _ ↦ measure_ne_top _ _)]
    have ha : a < 2 ^ n := by have := Finset.mem_range.mp haR₀; omega
    rw [Finset.sum_congr rfl fun b hb ↦ measureReal_dyadicRect2 n a b ha
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1), Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (B a).card = R₂ := by
      have hR₂_le : R₂ ≤ 2 ^ n := by omega
      rw [← Finset.card_range R₂]
      refine Finset.card_bij (fun b _ ↦ parityFlipNat n a b)
        (fun b hb ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hb).2)
        (fun b₁ _ b₂ _ heq ↦ by
          have := congrArg (parityFlipNat n a) heq; simpa [parityFlipNat_involutive] using this)
        (fun c hc ↦ ⟨parityFlipNat n a c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (parityFlipNat_lt_two_pow ha ((Finset.mem_range.mp hc).trans_le hR₂_le)),
          by simpa [parityFlipNat_involutive] using Finset.mem_range.mp hc⟩,
          parityFlipNat_involutive n a c⟩)
    exact_mod_cast hcard
  rw [Finset.sum_congr rfl hinner_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    two_mul n, pow_add, one_div_pow]
  dsimp only [R₀, R₂]; field_simp

private lemma measureReal_Iic_unitUniformMeasure_of_le_zero {y : ℝ} (hy : y ≤ 0) :
    unitUniformMeasure.real (Set.Iic y) = 0 := by
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iic]
  have hsub : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 ⊆ {0} := fun t ⟨ht1, ht2, _⟩ ↦
    Set.mem_singleton_iff.mpr (le_antisymm (ht1.trans hy) ht2)
  rw [measure_mono_null hsub (measure_singleton 0), ENNReal.toReal_zero]

private lemma measureReal_Iic_unitUniformMeasure_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    unitUniformMeasure.real (Set.Iic y) = 1 := by
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iic,
    Set.inter_eq_right.mpr (Set.Icc_subset_Iic_iff zero_le_one |>.mpr hy)]
  simp

private lemma dyadic_upper_approx_tendsto {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (∀ n : ℕ, Nat.floor (y * (2 ^ n : ℝ)) < 2 ^ n) ∧
    (∀ n : ℕ, y < ((Nat.floor (y * (2 ^ n : ℝ)) + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ ((Nat.floor (y * (2 ^ n : ℝ)) + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))
      atTop (𝓝 y) := by
  have hlt (n : ℕ) : Nat.floor (y * (2 ^ n : ℝ)) < 2 ^ n :=
    (Nat.floor_lt (mul_nonneg hy0 (by positivity))).mpr
      (by simpa using mul_lt_mul_of_pos_right hy1 (by positivity : (0 : ℝ) < 2 ^ n))
  have hgt (n : ℕ) : y < ((Nat.floor (y * (2 ^ n : ℝ)) + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
    rw [lt_div_iff₀ (by positivity)]; push_cast; exact Nat.lt_floor_add_one _
  have hle (n : ℕ) :
      ((Nat.floor (y * (2 ^ n : ℝ)) + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ y + (1 / 2 : ℝ) ^ n := by
    push_cast
    calc ((Nat.floor (y * (2 ^ n : ℝ)) : ℝ) + 1) / (2 ^ n : ℝ)
        ≤ (y * (2 ^ n : ℝ) + 1) / (2 ^ n : ℝ) := by
          gcongr; exact Nat.floor_le (mul_nonneg hy0 (by positivity))
      _ = y + (1 / 2 : ℝ) ^ n := by
          rw [add_div, mul_div_cancel_right₀ _ (by positivity), one_div_pow]
  exact ⟨hlt, hgt, tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := y))
    (by simpa using (tendsto_const_nhds (x := y)).add tendsto_half_pow)
    (fun n ↦ (hgt n).le) hle⟩

private lemma dyadic_lower_approx_tendsto {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ᶠ n in atTop, Nat.floor (y * (2 ^ n : ℝ)) - 1 < 2 ^ n) ∧
    (∀ᶠ n in atTop,
      ((Nat.floor (y * (2 ^ n : ℝ)) - 1 + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ y) ∧
    Tendsto (fun n : ℕ ↦ ((Nat.floor (y * (2 ^ n : ℝ)) - 1 + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))
      atTop (𝓝 y) := by
  have hev_pos : ∀ᶠ n in atTop, 1 ≤ Nat.floor (y * (2 ^ n : ℝ)) := by
    have hlim := Tendsto.const_mul_atTop hy0 (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [hlim.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    exact Nat.le_floor (by simpa using hn)
  have hbounds : ∀ᶠ n in atTop,
      Nat.floor (y * (2 ^ n : ℝ)) - 1 < 2 ^ n ∧
      ((Nat.floor (y * (2 ^ n : ℝ)) - 1 + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ y ∧
      y - (1 / 2 : ℝ) ^ n ≤
        ((Nat.floor (y * (2 ^ n : ℝ)) - 1 + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
    filter_upwards [hev_pos] with n hn
    have hle_n : Nat.floor (y * (2 ^ n : ℝ)) ≤ 2 ^ n := Nat.floor_le_of_le
      (by simpa using mul_le_mul_of_nonneg_right hy1 (by positivity : (0 : ℝ) ≤ 2 ^ n))
    rw [Nat.sub_add_cancel hn]
    have hgt1 : y * (2 ^ n : ℝ) - 1 ≤ (Nat.floor (y * (2 ^ n : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (y * (2 ^ n : ℝ))]
    refine ⟨by omega, (div_le_iff₀ (by positivity)).mpr
      (Nat.floor_le (mul_nonneg hy0.le (by positivity))), ?_⟩
    calc y - (1 / 2 : ℝ) ^ n
        = (y * (2 ^ n : ℝ) - 1) / (2 ^ n : ℝ) := by
          rw [sub_div, mul_div_cancel_right₀ _ (by positivity), one_div_pow]
      _ ≤ (Nat.floor (y * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ) := by gcongr
  exact ⟨hbounds.mono fun _ h ↦ h.1, hbounds.mono fun _ h ↦ h.2.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := y)).sub tendsto_half_pow)
      (tendsto_const_nhds (x := y)) (hbounds.mono fun _ h ↦ h.2.2) (hbounds.mono fun _ h ↦ h.2.1)⟩

private lemma measureReal_fst_and_flip_Iic (a b : ℝ) :
    (unitCubeMeasure 2).real {x : Fin 2 → ℝ | x 0 ≤ a ∧ dyadicParityFlip x ≤ b} =
      unitUniformMeasure.real (Set.Iic a) * unitUniformMeasure.real (Set.Iic b) := by
  rcases le_or_gt a 0 with ha0 | ha0
  · rw [measureReal_Iic_unitUniformMeasure_of_le_zero ha0, zero_mul]
    have hnull : ∀ᵐ x ∂(unitCubeMeasure 2), ¬ (x 0 ≤ a ∧ dyadicParityFlip x ≤ b) := by
      filter_upwards [ae_mem_Icc_unitCubeMeasure 2, ae_coord_ne_unitCubeMeasure_two 0 0] with
        x hIcc hne0 ⟨hxa, _⟩
      exact hne0 (le_antisymm (hxa.trans ha0) (hIcc 0).1)
    rw [measureReal_def, show {x : Fin 2 → ℝ | x 0 ≤ a ∧ dyadicParityFlip x ≤ b} =
      {x : Fin 2 → ℝ | ¬¬ (x 0 ≤ a ∧ dyadicParityFlip x ≤ b)} from by ext; simp,
      ae_iff.mp hnull, ENNReal.toReal_zero]
  · rcases le_or_gt b 0 with hb0 | hb0
    · rw [measureReal_Iic_unitUniformMeasure_of_le_zero hb0, mul_zero]
      have hsub : {x : Fin 2 → ℝ | x 0 ≤ a ∧ dyadicParityFlip x ≤ b} ⊆
          {x : Fin 2 → ℝ | dyadicParityFlip x = 0} := fun x ⟨_, hxb⟩ ↦
        le_antisymm (hxb.trans hb0) (dyadicParityFlip_mem_Icc x).1
      exact le_antisymm ((measureReal_mono hsub).trans_eq (by
        rw [measureReal_def, measure_dyadicParityFlip_eq_singleton_zero 0, ENNReal.toReal_zero]))
        measureReal_nonneg
    · rcases le_or_gt 1 b with hb1 | hb1
      · rw [measureReal_Iic_unitUniformMeasure_of_one_le hb1, mul_one]
        have hae : {x : Fin 2 → ℝ | x 0 ≤ a ∧ dyadicParityFlip x ≤ b} =ᵐ[unitCubeMeasure 2]
            (fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' Set.Iic a :=
          Filter.eventuallyEqSet_iff.mpr (Filter.Eventually.of_forall fun x ↦
            ⟨fun h ↦ h.1, fun h ↦ ⟨h, (dyadicParityFlip_mem_Icc x).2.trans hb1⟩⟩)
        rw [measureReal_congr hae, measureReal_def,
          ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
          map_eval_unitCubeMeasure 2 0, ← measureReal_def]
      · obtain ⟨hlt_b, hgt_b, htend_up_b⟩ := dyadic_upper_approx_tendsto hb0.le hb1
        obtain ⟨hlt_b', hle_b', htend_lo_b⟩ := dyadic_lower_approx_tendsto hb0 hb1.le
        rcases lt_or_ge a 1 with ha1 | ha1
        · rw [measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨ha0.le, ha1.le⟩,
            measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hb0.le, hb1.le⟩]
          obtain ⟨hlt_a, hgt_a, htend_up_a⟩ := dyadic_upper_approx_tendsto ha0.le ha1
          obtain ⟨hlt_a', hle_a', htend_lo_a⟩ := dyadic_lower_approx_tendsto ha0 ha1.le
          refine le_antisymm (ge_of_tendsto' (htend_up_a.mul htend_up_b) fun n ↦ ?_)
            (le_of_tendsto (htend_lo_a.mul htend_lo_b) ?_)
          · have hsub :
                {x : Fin 2 → ℝ | x 0 ≤ a ∧ dyadicParityFlip x ≤ b} ⊆
                  {x : Fin 2 → ℝ |
                    x 0 < ((Nat.floor (a * (2 ^ n : ℝ)) + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ∧
                    dyadicParityFlip x ≤
                      ((Nat.floor (b * (2 ^ n : ℝ)) + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)} :=
              fun _ hx ↦ ⟨hx.1.trans_lt (hgt_a n), hx.2.trans (hgt_b n).le⟩
            exact (measureReal_mono hsub).trans_eq
              (dyadic_box_measureReal n _ _ (hlt_a n) (hlt_b n))
          · filter_upwards [hlt_a', hle_a', hlt_b', hle_b'] with n hlta hlea hltb hleb
            exact (dyadic_box_measureReal n _ _ hlta hltb).symm.trans_le
              (measureReal_mono fun (_ : Fin 2 → ℝ) hx ↦ ⟨hx.1.le.trans hlea, hx.2.trans hleb⟩)
        · rw [measureReal_Iic_unitUniformMeasure_of_one_le ha1,
            measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hb0.le, hb1.le⟩, one_mul]
          have hr₀ (n : ℕ) : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) zero_lt_one
          have hr₀_eq (n : ℕ) : (((2 ^ n - 1) + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) = 1 := by
            rw [Nat.sub_add_cancel Nat.one_le_two_pow]; push_cast; exact div_self (by positivity)
          refine le_antisymm (ge_of_tendsto' htend_up_b fun n ↦ ?_) (le_of_tendsto htend_lo_b ?_)
          · refine (measureReal_mono_ae' ?_).trans_eq
              (by rw [dyadic_box_measureReal n _ _ (hr₀ n) (hlt_b n), hr₀_eq, one_mul])
            filter_upwards [ae_mem_Ico_unitCubeMeasure_two] with x ⟨hx₀, _⟩ ⟨_, hxb⟩
            exact ⟨by rw [hr₀_eq]; exact hx₀.2, hxb.trans (hgt_b n).le⟩
          · filter_upwards [hlt_b', hle_b'] with n hlt_n hle_n
            have hbox := dyadic_box_measureReal n _ _ (hr₀ n) hlt_n
            rw [hr₀_eq, one_mul] at hbox
            exact hbox.symm.trans_le (measureReal_mono fun (_ : Fin 2 → ℝ) ⟨hx₀, hxb⟩ ↦
              ⟨hx₀.le.trans ha1, hxb.trans hle_n⟩)

private lemma measurable_fst_and_flip :
    Measurable (fun x : Fin 2 → ℝ ↦ ![x 0, dyadicParityFlip x]) :=
  Measurable.of_eval fun i ↦ by fin_cases i <;> [exact measurable_pi_apply 0;
    exact measurable_dyadicParityFlip]

/-- Pushing `unitCubeMeasure 2` forward along `(x₀, dyadicParityFlip x)` yields
`unitCubeMeasure 2`. -/
theorem map_fst_dyadicParityFlip_unitCubeMeasure :
    (unitCubeMeasure 2).map (fun x : Fin 2 → ℝ ↦ ![x 0, dyadicParityFlip x]) =
      unitCubeMeasure 2 := by
  let T₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, dyadicParityFlip x]
  let C : Set (Set (Fin 2 → ℝ)) :=
    Set.range fun p : ℝ × ℝ ↦ Set.pi Set.univ ![Set.Iic p.1, Set.Iic p.2]
  have hpi_sys : IsPiSystem C := by
    rintro _ ⟨⟨a₁, b₁⟩, rfl⟩ _ ⟨⟨a₂, b₂⟩, rfl⟩ _
    refine ⟨⟨min a₁ a₂, min b₁ b₂⟩, ?_⟩
    ext y; simp only [Set.mem_inter_iff, Set.mem_univ_pi]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    · have hi := h i; fin_cases i <;> exact (le_min_iff.mp hi).1
    · have hi := h i; fin_cases i <;> exact (le_min_iff.mp hi).2
    · fin_cases i <;> [exact le_min (h1 0) (h2 0); exact le_min (h1 1) (h2 1)]
  have hgen : (inferInstance : MeasurableSpace (Fin 2 → ℝ)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun i ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · change MeasurableSpace.comap (fun b : Fin 2 → ℝ ↦ b i) (borel ℝ) ≤
        MeasurableSpace.generateFrom C
      rw [borel_eq_generateFrom_Iic ℝ, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, ⟨c, rfl⟩, rfl⟩
      fin_cases i
      · change MeasurableSet[MeasurableSpace.generateFrom C]
          ((fun y : Fin 2 → ℝ ↦ y 0) ⁻¹' Set.Iic c)
        rw [show (fun y : Fin 2 → ℝ ↦ y 0) ⁻¹' Set.Iic c =
            ⋃ n : ℕ, Set.pi Set.univ ![Set.Iic c, Set.Iic (n : ℝ)] by
          ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_univ_pi]
          exact ⟨fun hy0 ↦ let ⟨n, hn⟩ := exists_nat_ge (y 1); ⟨n, fun j ↦ by
            fin_cases j <;> simpa using ‹_›⟩, fun ⟨_, hn⟩ ↦ by simpa using hn 0⟩]
        exact MeasurableSet.iUnion fun n ↦
          MeasurableSpace.measurableSet_generateFrom ⟨(c, (n : ℝ)), rfl⟩
      · change MeasurableSet[MeasurableSpace.generateFrom C]
          ((fun y : Fin 2 → ℝ ↦ y 1) ⁻¹' Set.Iic c)
        rw [show (fun y : Fin 2 → ℝ ↦ y 1) ⁻¹' Set.Iic c =
            ⋃ n : ℕ, Set.pi Set.univ ![Set.Iic (n : ℝ), Set.Iic c] by
          ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_univ_pi]
          exact ⟨fun hy1 ↦ let ⟨n, hn⟩ := exists_nat_ge (y 0); ⟨n, fun j ↦ by
            fin_cases j <;> simpa using ‹_›⟩, fun ⟨_, hn⟩ ↦ by simpa using hn 1⟩]
        exact MeasurableSet.iUnion fun n ↦
          MeasurableSpace.measurableSet_generateFrom ⟨((n : ℝ), c), rfl⟩
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      exact MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Iic
  refine measure_eq_of_isPiSystem hpi_sys hgen (by simp) ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have hmeas_box : MeasurableSet (Set.pi Set.univ ![Set.Iic a, Set.Iic b]) :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Iic
  have hpre : T₀ ⁻¹' Set.pi Set.univ ![Set.Iic a, Set.Iic b] =
      {x : Fin 2 → ℝ | x 0 ≤ a ∧ dyadicParityFlip x ≤ b} := by
    ext x; simp only [T₀, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
      fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simpa using ‹_›⟩
  have hreal_eq :
      ((unitCubeMeasure 2).map T₀).real (Set.pi Set.univ ![Set.Iic a, Set.Iic b]) =
        (unitCubeMeasure 2).real (Set.pi Set.univ ![Set.Iic a, Set.Iic b]) := by
    rw [measureReal_def, Measure.map_apply measurable_fst_and_flip hmeas_box, hpre,
      ← measureReal_def, measureReal_fst_and_flip_Iic a b, measureReal_def, measureReal_def,
      ← ENNReal.toReal_mul, measureReal_def, unitCubeMeasure_def, Measure.pi_pi, Fin.prod_univ_two]
    simp
  rw [measureReal_def, measureReal_def] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq

/-- Pushing `unitCubeMeasure 2` forward along `(x₁, dyadicParityFlip x)` yields
`unitCubeMeasure 2`. -/
theorem map_snd_dyadicParityFlip_unitCubeMeasure :
    (unitCubeMeasure 2).map (fun x : Fin 2 → ℝ ↦ ![x 1, dyadicParityFlip x]) =
      unitCubeMeasure 2 := by
  let swap2 : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 1, x 0]
  have hswap_meas : Measurable swap2 :=
    Measurable.of_eval fun i ↦ by fin_cases i <;> exact measurable_pi_apply _
  have hswap_map : (unitCubeMeasure 2).map swap2 = unitCubeMeasure 2 := by
    rw [unitCubeMeasure_def]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hswap_meas (MeasurableSet.univ_pi hs),
      show swap2 ⁻¹' Set.pi Set.univ s = Set.pi Set.univ ![s 1, s 0] by
        ext x; simp only [swap2, Set.mem_preimage, Set.mem_univ_pi]
        exact ⟨fun h i ↦ by fin_cases i <;> [simpa using h 1; simpa using h 0],
          fun h i ↦ by fin_cases i <;> [simpa using h 1; simpa using h 0]⟩,
      ← unitCubeMeasure_def, unitCubeMeasure_def, Measure.pi_pi, Fin.prod_univ_two,
      Fin.prod_univ_two]
    simp [mul_comm]
  have hflip_swap (x : Fin 2 → ℝ) : dyadicParityFlip (swap2 x) = dyadicParityFlip x := by
    simp only [dyadicParityFlip, parityOddDigit, swap2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.add_comm]
  rw [show (fun x : Fin 2 → ℝ ↦ ![x 1, dyadicParityFlip x]) =
      (fun x : Fin 2 → ℝ ↦ ![x 0, dyadicParityFlip x]) ∘ swap2 by
        ext x i; fin_cases i <;> simp [swap2, hflip_swap],
    ← Measure.map_map measurable_fst_and_flip hswap_meas, hswap_map,
    map_fst_dyadicParityFlip_unitCubeMeasure]

/-- Pushing `unitCubeMeasure 2` forward along `dyadicParityFlip` yields `unitUniformMeasure`. -/
theorem map_dyadicParityFlip_unitCubeMeasure :
    (unitCubeMeasure 2).map dyadicParityFlip = unitUniformMeasure := by
  rw [show dyadicParityFlip =
      (fun y : Fin 2 → ℝ ↦ y 1) ∘ (fun x : Fin 2 → ℝ ↦ ![x 0, dyadicParityFlip x]) from
      funext fun _ ↦ rfl,
    ← Measure.map_map (measurable_pi_apply 1) measurable_fst_and_flip,
    map_fst_dyadicParityFlip_unitCubeMeasure, map_eval_unitCubeMeasure 2 1]

/-! ### 3. Joint Extremal Copula in `d = 3` (`Example 3.8`) and Asymptotics (`Remark 3.9`) -/

private def parityCopulaVec : Fin 3 → (Fin 2 → ℝ) → ℝ :=
  Fin.snoc (fun i x ↦ x i) dyadicParityFlip

private lemma measurable_parityCopulaVec (k : Fin 3) : Measurable (parityCopulaVec k) :=
  Fin.lastCases (by rw [parityCopulaVec, Fin.snoc_last]; exact measurable_dyadicParityFlip)
    (fun i ↦ by rw [parityCopulaVec, Fin.snoc_castSucc]; exact measurable_pi_apply i) k

private lemma map_parityCopulaVec_unitCubeMeasure (k : Fin 3) :
    (unitCubeMeasure 2).map (parityCopulaVec k) = unitUniformMeasure :=
  Fin.lastCases (by rw [parityCopulaVec, Fin.snoc_last]; exact map_dyadicParityFlip_unitCubeMeasure)
    (fun i ↦ by rw [parityCopulaVec, Fin.snoc_castSucc]; exact map_eval_unitCubeMeasure 2 i) k

/-- Explicit $3$-dimensional copula $A \in \mathcal{C}_3^{\Pi_2}$ from Example 3.8 (limit of the
IFSP reflected-cube construction in Figure 2), defined as the distribution function of
`(U₁, U₂, dyadicParityFlip (U₁, U₂))` for `(U₁, U₂) ~ unitCubeMeasure 2`. -/
def dyadicParityCopula3 : MultivariateCopula 3 :=
  copulaOfLaw (unitCubeMeasure 2) parityCopulaVec measurable_parityCopulaVec
    map_parityCopulaVec_unitCubeMeasure

/-- All `2`-dimensional marginals of `dyadicParityCopula3` coincide with
`MultivariateCopula.indep 2`, i.e., `dyadicParityCopula3 ∈ 𝒞₃^{Π₂}`. -/
theorem hasUniformSubmarginals_dyadicParityCopula3 :
    HasUniformSubmarginals dyadicParityCopula3 := by
  rw [hasUniformSubmarginals_def]; intro j
  dsimp only [dyadicParityCopula3]; rw [marginalErase_copulaOfLaw]
  refine copulaOfLaw_eq_indep_of_map_eq_pi (unitCubeMeasure 2)
    (fun i ↦ parityCopulaVec (j.succAbove i)) _ _ ?_
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ω i ↦ parityCopulaVec (j.succAbove i) ω
  change (unitCubeMeasure 2).map f = Measure.pi (fun _ : Fin 2 ↦ unitUniformMeasure)
  fin_cases j
  · rw [show f = fun x : Fin 2 → ℝ ↦ ![x 1, dyadicParityFlip x] from
      funext fun x ↦ by ext i; fin_cases i <;> rfl,
      map_snd_dyadicParityFlip_unitCubeMeasure, unitCubeMeasure_def]
  · rw [show f = fun x : Fin 2 → ℝ ↦ ![x 0, dyadicParityFlip x] from
      funext fun x ↦ by ext i; fin_cases i <;> rfl,
      map_fst_dyadicParityFlip_unitCubeMeasure, unitCubeMeasure_def]
  · rw [show f = id from funext fun x ↦ by ext i; fin_cases i <;> rfl,
      Measure.map_id, unitCubeMeasure_def]

/-- `dyadicParityCopula3` is completely dependent (realized by `dyadicParityFlip`). -/
theorem isCompletelyDependent_dyadicParityCopula3 :
    IsCompletelyDependent dyadicParityCopula3 :=
  isCompletelyDependent_def.mpr ⟨dyadicParityFlip, measurable_dyadicParityFlip,
    map_dyadicParityFlip_unitCubeMeasure,
    isCopulaMarkovKernel_of_ae_eq_fun (unitCubeMeasure 2) (fun i x ↦ x i) dyadicParityFlip
      Measure.map_id measurable_dyadicParityFlip (Filter.Eventually.of_forall fun _ ↦ rfl)
      measurable_parityCopulaVec map_parityCopulaVec_unitCubeMeasure rfl⟩

/-- `dyadicParityCopula3` attains the maximal $D_1$-distance `1 / 3` from `Π₃`. -/
theorem d1Dist_dyadicParityCopula3_indep :
    d1Dist (hasUniformSubmarginals_dyadicParityCopula3.isLinkageCopula) (isLinkageCopula_indep 2) =
      1 / 3 :=
  (d1Dist_indep_eq_one_third_iff hasUniformSubmarginals_dyadicParityCopula3.isLinkageCopula).mpr
    isCompletelyDependent_dyadicParityCopula3

/-- `dyadicParityCopula3` vanishes at `(1/2, 1/2, 1/2)`. -/
theorem dyadicParityCopula3_half :
    dyadicParityCopula3 (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) = 0 := by
  dsimp only [dyadicParityCopula3]; rw [copulaOfLaw_apply]
  have hf_ae : ∀ᵐ x ∂(unitCubeMeasure 2), dyadicParityFlip x ≠ 1 / 2 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using measure_dyadicParityFlip_eq_singleton_zero (1 / 2)
  have hnull : ∀ᵐ x ∂(unitCubeMeasure 2),
      ¬ ∀ k : Fin 3, parityCopulaVec k x ≤ (1 / 2 : ℝ) := by
    filter_upwards [ae_mem_Icc_unitCubeMeasure 2, ae_coord_ne_unitCubeMeasure_two 0 (1 / 2),
      ae_coord_ne_unitCubeMeasure_two 1 (1 / 2), hf_ae] with x hIcc hne0 hne1 hnef hall
    have hico (i : Fin 2) (hi : x i ≠ 1 / 2) (hle : x i ≤ 1 / 2) : x i ∈ dyadicIco 1 0 := by
      simp only [dyadicIco, Set.mem_Ico, Nat.cast_zero, zero_div, Nat.zero_add, Nat.cast_one,
        pow_one]; exact ⟨(hIcc i).1, lt_of_le_of_ne hle hi⟩
    have hfb := dyadicParityFlip_mem_Icc_of_mem_dyadicIco (n := 1) (r₀ := 0) (r₁ := 0)
      (by norm_num) (by norm_num) (hico 0 hne0 (hall 0)) (hico 1 hne1 (hall 1))
    have hge : 1 / 2 ≤ dyadicParityFlip x := by
      have hflip1 : parityFlipNat 1 0 0 = 1 := by decide
      simpa [hflip1] using hfb.1
    exact hnef (le_antisymm (hall 2) hge)
  rw [measureReal_def, show {x : Fin 2 → ℝ | ∀ k : Fin 3,
      parityCopulaVec k x ≤ ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)} =
    {x : Fin 2 → ℝ | ¬¬ ∀ k : Fin 3, parityCopulaVec k x ≤ (1 / 2 : ℝ)} from by ext; simp,
    ae_iff.mp hnull, ENNReal.toReal_zero]

/-- `dyadicParityCopula3` attains the maximal uniform distance `1 / 8` from `Π₃`. -/
theorem uniformDist_dyadicParityCopula3_indep :
    uniformDist dyadicParityCopula3 (MultivariateCopula.indep 3) = 1 / 8 := by
  refine le_antisymm ?_ ?_
  · have hle := uniformDist_indep_le_supUniformDistIndep hasUniformSubmarginals_dyadicParityCopula3
    rw [supUniformDistIndep_eq 2 (by omega)] at hle; norm_num at hle ⊢; exact hle
  · let uHalf : Fin 3 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    have hsub := abs_sub_le_uniformDist dyadicParityCopula3 (MultivariateCopula.indep 3) uHalf
    have hind : (MultivariateCopula.indep 3) uHalf = 1 / 8 := by
      simp only [MultivariateCopula.indep_apply, uHalf, Fin.prod_univ_three]; norm_num
    rw [dyadicParityCopula3_half, hind] at hsub
    linarith [show |(0 : ℝ) - 1 / 8| = 1 / 8 by norm_num]

/-- **Example 3.8**: in dimension `d = 3`, `dyadicParityCopula3 ∈ 𝒞₃^{Π₂}` simultaneously
attains both extremal distances `Δ_{d_∞}` and `Δ_{D_1}` from the independence copula `Π₃`. -/
theorem exists_joint_extremal_copula_three :
    ∃ (A : MultivariateCopula 3) (hA : HasUniformSubmarginals A),
      uniformDist A (MultivariateCopula.indep 3) = supUniformDistIndep 2 ∧
        d1Dist hA.isLinkageCopula (isLinkageCopula_indep 2) = supD1DistIndep 2 :=
  ⟨dyadicParityCopula3, hasUniformSubmarginals_dyadicParityCopula3,
    by rw [uniformDist_dyadicParityCopula3_indep, supUniformDistIndep_eq 2 (by omega)]; norm_num,
    by rw [d1Dist_dyadicParityCopula3_indep, supD1DistIndep_eq_one_third_of_exists
      ⟨dyadicParityCopula3, hasUniformSubmarginals_dyadicParityCopula3,
        isCompletelyDependent_dyadicParityCopula3⟩]⟩

/-- **Remark 3.9**: the extremal uniform distance `Δ_{d_∞} = 2^{-(m+1)}` decays exponentially to `0`
as the dimension `d = m + 1 → ∞` (contrasting with `Δ_{D_1} = 1/3` for all `d ≥ 3`). -/
theorem tendsto_supUniformDistIndep_atTop :
    Tendsto supUniformDistIndep atTop (𝓝 0) := by
  refine (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_half_pow :
    Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [supUniformDistIndep_eq m hm, one_div_pow]; ring

end Papers.arxiv_2608_18286
