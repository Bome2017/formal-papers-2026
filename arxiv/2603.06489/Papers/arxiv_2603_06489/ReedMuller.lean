module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.ReedMuller
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2603_06489.WeightDistribution

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Coverage Depth of First-Order Reed–Muller Codes

This module formalizes Section 7 of Bertuzzo–Ravagnani–Yaakobi (`arXiv:2603.06489`), applying
`expectedCoverageDepth_eq_sum_extensionWeightDistribution` to derive a closed-form formula for the
expected coverage depth $\mathbb{E}[\mathcal{R}_q(1, m)]$ of any first-order generalized $q$-ary
Reed–Muller code (`TauCeti.reedMullerCode F 1 m`, of dimension $s = m + 1 \ge 2$, length
$n = q^m = q^{s - 1}$, and minimum distance $d = (q - 1) q^{m - 1} = (q - 1) q^{s - 2}$):

* `extendedWeightEnumerator_firstOrderRM` (**Lemma `ext_enum_RM`**): Jurrius's three-variable
  extended weight enumerator $W_{\mathcal{C}}(X, Y, U)$ of `reedMullerCode F 1 m`.
* `aeval_pow_card_extendedWeightEnumerator_firstOrderRM`
  (**Equation `ext_weight_enum_relation`**) and `extensionWeightDistribution_firstOrderRM_sub`
  (**Equation `extension_RM_coeff`**): specialization $U \mapsto q^i$ and closed-form extension
  weight distributions $W_{q^m - q^{m - t}}(\mathcal{C} \otimes_{\mathbb{F}_q} \mathbb{F}_{q^i})$.
* `rmWeight_le_iff_le_sub_clog` and `sub_clog_eq_toNat_floor_log`: exact arithmetic equivalence
  between the sub-maximal support condition $q^m - q^{m - t} \le q^m - r$ ($0 \le t \le m$) and
  $t \le m - \lceil \log_q r \rceil = \lfloor m - \log_q r \rfloor$.
* `expectedCoverageDepth_reedMullerCode_one` and `expectedCoverageDepth_reedMullerCode_one_clog`
  (**Theorem `exp_RM`**): closed formula for $\mathbb{E}[\mathcal{R}_q(1, m)]$, plus the concrete
  $m = 1$ and $\mathcal{R}_2(1, 1)$ evaluations.
-/

public section

noncomputable section

open scoped BigOperators
open Finset MvPolynomial TauCeti

namespace Papers.arxiv_2603_06489

/-! ### Extended weight enumerator and extension weights of `reedMullerCode F 1 m` -/

section ExtendedEnumeratorRM

/-- **Lemma (`ext_enum_RM`)**: Jurrius's three-variable extended weight enumerator
$W_{\mathcal{C}}(X, Y, U) \in \mathbb{Z}[X, Y, U]$ (`X 0` $= X$, `X 1` $= Y$, `X 2` $= U$) for
the first-order Reed–Muller code `reedMullerCode F 1 m` ($s = m + 1$, $n = q^m$). -/
theorem extendedWeightEnumerator_firstOrderRM {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    (reedMullerCode F 1 m).extendedWeightEnumerator =
      ∑ t ∈ Finset.Icc 1 (m + 1),
          (∏ j ∈ Finset.range t,
              (MvPolynomial.X 2 - MvPolynomial.C ((Fintype.card F : ℤ) ^ j))) *
            MvPolynomial.C (qBinom (Fintype.card F : ℤ) m (t - 1)) *
            MvPolynomial.X 1 ^ (Fintype.card F ^ m) +
        ∑ t ∈ Finset.range (m + 1),
          (∏ j ∈ Finset.range t,
              (MvPolynomial.X 2 - MvPolynomial.C ((Fintype.card F : ℤ) ^ j))) *
            MvPolynomial.C ((Fintype.card F : ℤ) ^ t * qBinom (Fintype.card F : ℤ) m t) *
            MvPolynomial.X 0 ^ (Fintype.card F ^ (m - t)) *
            MvPolynomial.X 1 ^ (Fintype.card F ^ m - Fintype.card F ^ (m - t)) :=
  InformationTheory.ReedMuller.extendedWeightEnumerator_reedMullerCode_one m

/-- **Equation (`ext_weight_enum_relation`)** for `reedMullerCode F 1 m`: specializing
`X 2` ($U$) to `(|F| : ℤ) ^ i` in `(reedMullerCode F 1 m).extendedWeightEnumerator` gives the
homogeneous generating polynomial of its degree-`i` extension weight distribution. -/
theorem aeval_pow_card_extendedWeightEnumerator_firstOrderRM {F : Type*} [Field F] [Fintype F]
    (m i : ℕ) :
    (MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
          MvPolynomial.C ((Fintype.card F : ℤ) ^ i)]
        (reedMullerCode F 1 m).extendedWeightEnumerator : MvPolynomial (Fin 2) ℤ) =
      ∑ w ∈ Finset.range (Fintype.card F ^ m + 1),
        MvPolynomial.C ((reedMullerCode F 1 m).extensionWeightDistribution i w : ℤ) *
          MvPolynomial.X 0 ^ (Fintype.card F ^ m - w) * MvPolynomial.X 1 ^ w := by
  simpa only [Fintype.card_pi_const] using
    TauCeti.LinearCode.aeval_pow_card_extendedWeightEnumerator (reedMullerCode F 1 m) i

/-- **Equation (`extension_RM_coeff`)**: real-valued extension weight distribution of
`reedMullerCode F 1 m` at sub-maximal weights $w = q^m - q^{m - t}$ ($0 \le t \le m$):
$$W_{q^m - q^{m - t}}(\mathcal{R}_q(1, m) \otimes_{\mathbb{F}_q} \mathbb{F}_{q^i}) =
  \left(\prod_{j=0}^{t-1} (q^i - q^j)\right) q^t \binom{m}{t}_q.$$ -/
theorem extensionWeightDistribution_firstOrderRM_sub {F : Type*} [Field F] [Fintype F] {m t : ℕ}
    (ht : t ≤ m) (i : ℕ) :
    ((reedMullerCode F 1 m).extensionWeightDistribution i
        (Fintype.card F ^ m - Fintype.card F ^ (m - t)) : ℝ) =
      (∏ j ∈ Finset.range t, ((Fintype.card F : ℝ) ^ i - (Fintype.card F : ℝ) ^ j)) *
        (Fintype.card F : ℝ) ^ t * qBinom (Fintype.card F : ℝ) m t := by
  have hz :=
    InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_one_sub
      (F := F) ht i
  have hr :
      (((reedMullerCode F 1 m).extensionWeightDistribution i
          (Fintype.card F ^ m - Fintype.card F ^ (m - t)) : ℤ) : ℝ) =
        (((∏ j ∈ Finset.range t, ((Fintype.card F : ℤ) ^ i - (Fintype.card F : ℤ) ^ j)) *
          (Fintype.card F : ℤ) ^ t * qBinom (Fintype.card F : ℤ) m t : ℤ) : ℝ) :=
    congrArg (Int.cast : ℤ → ℝ) hz
  have hcast_q : ((Fintype.card F : ℤ) : ℝ) = (Fintype.card F : ℝ) := Int.cast_natCast _
  have hqb :
      ((qBinom (Fintype.card F : ℤ) m t : ℤ) : ℝ) = qBinom (Fintype.card F : ℝ) m t := by
    simpa [hcast_q] using (Int.castRingHom ℝ).map_qBinom (Fintype.card F : ℤ) m t
  simpa [Int.cast_mul, Int.cast_prod, Int.cast_sub, Int.cast_pow, hcast_q, hqb] using hr

end ExtendedEnumeratorRM

/-! ### Arithmetic index equivalences (`clog` and `⌊m - log_q r⌋`) -/

section IndexArithmetic

/-- For `2 ≤ q`, `1 ≤ r ≤ q ^ m`, and `t : ℕ`, the sub-maximal Reed–Muller weight condition
`t ≤ m ∧ q ^ m - q ^ (m - t) ≤ q ^ m - r` is equivalent to `t ≤ m - Nat.clog q r`. -/
theorem rmWeight_le_iff_le_sub_clog {q m r t : ℕ} (hq : 2 ≤ q) (hr₂ : r ≤ q ^ m) :
    (t ≤ m ∧ q ^ m - q ^ (m - t) ≤ q ^ m - r) ↔ t ≤ m - Nat.clog q r := by
  have hq1 : 1 < q := by omega
  have hclog_le : Nat.clog q r ≤ m := (Nat.clog_le_iff_le_pow hq1).mpr hr₂
  constructor
  · rintro ⟨htm, hle⟩
    have hpow_le : q ^ (m - t) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m t)
    have hr_le : r ≤ q ^ (m - t) := by omega
    have hclog : Nat.clog q r ≤ m - t := (Nat.clog_le_iff_le_pow hq1).mpr hr_le
    omega
  · intro ht
    have htm : t ≤ m := by omega
    have hclog : Nat.clog q r ≤ m - t := by omega
    have hr_le : r ≤ q ^ (m - t) := (Nat.clog_le_iff_le_pow hq1).mp hclog
    have hpow_le : q ^ (m - t) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m t)
    exact ⟨htm, by omega⟩

/-- Exact identity between `m - Nat.clog q r` and `Int.toNat ⌊(m : ℝ) - log_q(r)⌋` for `2 ≤ q`
and `1 ≤ r ≤ q ^ m`. -/
theorem sub_clog_eq_toNat_floor_log {q m r : ℕ} (hq : 2 ≤ q) (hr₁ : 1 ≤ r) (hr₂ : r ≤ q ^ m) :
    m - Nat.clog q r = Int.toNat ⌊(m : ℝ) - Real.log (r : ℝ) / Real.log (q : ℝ)⌋ := by
  have hq1 : 1 < q := by omega
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr₁
  let c : ℕ := Nat.clog q r
  have hc_le : c ≤ m := (Nat.clog_le_iff_le_pow hq1).mpr hr₂
  have hfloor :
      ⌊(m : ℝ) - Real.log (r : ℝ) / Real.log (q : ℝ)⌋ = ((m - c : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, Nat.cast_sub hc_le]
    have hle_pow : r ≤ q ^ c := Nat.le_pow_clog hq1 r
    have hle_powR : (r : ℝ) ≤ (q : ℝ) ^ c := by exact_mod_cast hle_pow
    have hlog_le : Real.log (r : ℝ) ≤ (c : ℝ) * Real.log (q : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log hrR hle_powR
    have hdiv_le : Real.log (r : ℝ) / Real.log (q : ℝ) ≤ (c : ℝ) :=
      (div_le_iff₀ hlogq).mpr hlog_le
    have hlt_div : (c : ℝ) - 1 < Real.log (r : ℝ) / Real.log (q : ℝ) := by
      rcases eq_or_lt_of_le hr₁ with rfl | h1r
      · have hc0 : c = 0 := by simp [c]
        simp [hc0]
      · have hc_pos : 0 < c := Nat.clog_pos hq1 h1r
        have hlt_pow : q ^ (c - 1) < r := by
          by_contra hle
          have hle' : r ≤ q ^ (c - 1) := not_lt.mp hle
          have hclog_le : c ≤ c - 1 := (Nat.clog_le_iff_le_pow hq1).mpr hle'
          omega
        have hlt_powR : (q : ℝ) ^ (c - 1) < (r : ℝ) := by exact_mod_cast hlt_pow
        have hpos_powR : (0 : ℝ) < (q : ℝ) ^ (c - 1) := by positivity
        have hlog_lt : ((c - 1 : ℕ) : ℝ) * Real.log (q : ℝ) < Real.log (r : ℝ) := by
          simpa [Real.log_pow] using Real.log_lt_log hpos_powR hlt_powR
        have hcast_sub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
          rw [Nat.cast_sub hc_pos, Nat.cast_one]
        rw [hcast_sub] at hlog_lt
        exact (lt_div_iff₀ hlogq).mpr hlog_lt
    constructor <;> linarith
  rw [hfloor, Int.toNat_natCast]

end IndexArithmetic

/-! ### Main theorem (`Theorem exp_RM`) -/

section MainReedMullerTheorem

private lemma rmWeight_injOn {q m : ℕ} (hq : 2 ≤ q) :
    Set.InjOn (fun t : ℕ ↦ q ^ m - q ^ (m - t)) (Set.Iic m) := by
  have hmono : StrictMonoOn (fun t : ℕ ↦ q ^ m - q ^ (m - t)) (Set.Iic m) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    rw [Set.mem_Iic] at ht₁ ht₂
    have hpow_lt : q ^ (m - t₂) < q ^ (m - t₁) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow_le : q ^ (m - t₁) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m t₁)
    dsimp only
    omega
  exact hmono.injOn

/-- **Theorem (`exp_RM`, `Nat.clog` form)**: for any finite field `F` (`q = Fintype.card F`) and
`1 ≤ m` (`s = m + 1 ≥ 2`), the expected coverage depth of the first-order generalized Reed–Muller
code `reedMullerCode F 1 m` (length $q^m$, dimension $m + 1$, distance $d = (q - 1) q^{m - 1}$)
is
$$\mathbb{E}[\mathcal{R}_q(1, m)] = q^m(H_{q^m} - H_{d-1}) - \sum_{r=m+1}^{q^{m-1}}
  \frac{1}{\binom{q^m - 1}{r}} \sum_{t=0}^{m - \lceil \log_q r \rceil}
  \binom{q^{m-t}}{r} \sum_{i=0}^{q^m} (-1)^i \left(\prod_{j=0}^{t-1} (q^i - q^j)\right) q^t
  \binom{m}{t}_q \gamma(q, i, q^m).$$ -/
theorem expectedCoverageDepth_reedMullerCode_one_clog {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    expectedCoverageDepth (reedMullerCode F 1 m) =
      (Fintype.card F : ℝ) ^ m *
          ((harmonic (Fintype.card F ^ m) : ℝ) -
            (harmonic ((Fintype.card F - 1) * Fintype.card F ^ (m - 1) - 1) : ℝ)) -
        ∑ r ∈ Finset.Icc (m + 1) (Fintype.card F ^ (m - 1)),
          (((Fintype.card F ^ m - 1).choose r : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.Icc 0 (m - Nat.clog (Fintype.card F) r),
              (((Fintype.card F ^ (m - t)).choose r : ℕ) : ℝ) *
                ∑ i ∈ Finset.Icc 0 (Fintype.card F ^ m),
                  (-1 : ℝ) ^ i *
                    (∏ j ∈ Finset.range t,
                      ((Fintype.card F : ℝ) ^ i - (Fintype.card F : ℝ) ^ j)) *
                    (Fintype.card F : ℝ) ^ t * qBinom (Fintype.card F : ℝ) m t *
                    gamma (Fintype.card F) i (Fintype.card F ^ m) := by
  classical
  let C : LinearCode F (Fin m → F) := reedMullerCode F 1 m
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcard : Fintype.card (Fin m → F) = q ^ m := Fintype.card_pi_const F m
  have hdim : Module.finrank F C = m + 1 :=
    InformationTheory.ReedMuller.finrank_reedMullerCode_one m
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hd : (C : Set ((Fin m → F) → F)).hammingMinDist = (q - 1) * q ^ (m - 1) :=
    InformationTheory.ReedMuller.hammingMinDist_reedMullerCode_one hm
  have hnd : q ^ m - (q - 1) * q ^ (m - 1) = q ^ (m - 1) := by
    have hm1 : m = m - 1 + 1 := by omega
    have hpow : q ^ m = q * q ^ (m - 1) := by conv_lhs => rw [hm1, pow_succ']
    have hmul : (q - 1) * q ^ (m - 1) = q * q ^ (m - 1) - q ^ (m - 1) := by
      rw [Nat.sub_mul, one_mul]
    have hle : q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [expectedCoverageDepth_eq_sum_extensionWeightDistribution hC, hcard, hdim, hd, hnd,
    Nat.cast_pow]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  congr 1
  rcases Finset.mem_Icc.mp hr with ⟨hr_low, hr_high⟩
  have hr₁ : 1 ≤ r := by omega
  have hr_lt : r < q ^ m :=
    hr_high.trans_lt (Nat.pow_lt_pow_right hq (by omega))
  have hr₂ : r ≤ q ^ m := hr_lt.le
  let f : ℕ → ℕ := fun t ↦ q ^ m - q ^ (m - t)
  let upper : ℕ := m - Nat.clog q r
  let g : ℕ → ℝ := fun ℓ ↦
    (((q ^ m - ℓ).choose r : ℕ) : ℝ) *
      ∑ i ∈ Finset.Icc 0 (q ^ m),
        (-1 : ℝ) ^ i * (C.extensionWeightDistribution i ℓ : ℝ) * gamma q i (q ^ m)
  have hf_sub : (Finset.Icc 0 upper).image f ⊆ Finset.Icc 0 (q ^ m - r) := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨t, ht, rfl⟩
    have ht_le : t ≤ upper := (Finset.mem_Icc.mp ht).2
    have hle : q ^ m - q ^ (m - t) ≤ q ^ m - r :=
      ((rmWeight_le_iff_le_sub_clog hq hr₂).mpr ht_le).2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩
  have hf_inj : Set.InjOn f (Finset.Icc 0 upper) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ ≤ m := by have := (Finset.mem_Icc.mp ht₁).2; omega
    have h2 : t₂ ≤ m := by have := (Finset.mem_Icc.mp ht₂).2; omega
    exact rmWeight_injOn hq h1 h2 heq
  have hkill : ∀ ℓ ∈ Finset.Icc 0 (q ^ m - r), ℓ ∉ (Finset.Icc 0 upper).image f → g ℓ = 0 := by
    intro ℓ hℓ hnot
    have hℓ_le : ℓ ≤ q ^ m - r := (Finset.mem_Icc.mp hℓ).2
    have hℓ_ne_full : ℓ ≠ q ^ m := by omega
    have hℓ_ne_sub : ∀ t ≤ m, ℓ ≠ q ^ m - q ^ (m - t) := by
      intro t htm heq
      have hcond : t ≤ m ∧ q ^ m - q ^ (m - t) ≤ q ^ m - r := ⟨htm, heq ▸ hℓ_le⟩
      have ht_le : t ≤ upper := (rmWeight_le_iff_le_sub_clog hq hr₂).mp hcond
      exact hnot (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht_le⟩, heq.symm⟩)
    have hzero_sum :
        ∑ i ∈ Finset.Icc 0 (q ^ m),
          (-1 : ℝ) ^ i * (C.extensionWeightDistribution i ℓ : ℝ) * gamma q i (q ^ m) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [InformationTheory.ReedMuller.extensionWeightDistribution_reedMullerCode_one_eq_zero
        hℓ_ne_full hℓ_ne_sub, Nat.cast_zero, mul_zero, zero_mul]
    simp only [g, hzero_sum, mul_zero]
  change ∑ ℓ ∈ Finset.Icc 0 (q ^ m - r), g ℓ = _
  rw [← Finset.sum_subset hf_sub hkill, Finset.sum_image hf_inj]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_le : t ≤ m := by have := (Finset.mem_Icc.mp ht).2; omega
  have hpow_le : q ^ (m - t) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m t)
  have hsub_eq : q ^ m - f t = q ^ (m - t) := by dsimp only [f]; omega
  dsimp only [g]
  rw [hsub_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [C, f]
  rw [extensionWeightDistribution_firstOrderRM_sub ht_le i]
  dsimp only [q]
  ring

/-- **Theorem (`exp_RM`)**: for any finite field `F` (`q = Fintype.card F`) and `1 ≤ m`
($s = m + 1 \ge 2$), the expected coverage depth of the first-order generalized Reed–Muller code
`reedMullerCode F 1 m` is
$$\mathbb{E}[\mathcal{R}_q(1, m)] = q^{s-1}(H_{q^{s-1}} - H_{d-1}) - \sum_{r=s}^{q^{s-2}}
  \frac{1}{\binom{q^{s-1}-1}{r}} \sum_{t=0}^{\lfloor s - 1 - \log_q(r) \rfloor}
  \binom{q^{s-1-t}}{r} \sum_{i=0}^{q^{s-1}} (-1)^i \left(\prod_{j=0}^{t-1} (q^i - q^j)\right)
  q^t \binom{s-1}{t}_q \gamma(q, i, q^{s-1}).$$ -/
theorem expectedCoverageDepth_reedMullerCode_one {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    expectedCoverageDepth (reedMullerCode F 1 m) =
      (Fintype.card F : ℝ) ^ m *
          ((harmonic (Fintype.card F ^ m) : ℝ) -
            (harmonic ((Fintype.card F - 1) * Fintype.card F ^ (m - 1) - 1) : ℝ)) -
        ∑ r ∈ Finset.Icc (m + 1) (Fintype.card F ^ (m - 1)),
          (((Fintype.card F ^ m - 1).choose r : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.Icc 0
                (Int.toNat ⌊(m : ℝ) - Real.log (r : ℝ) / Real.log (Fintype.card F : ℝ)⌋),
              (((Fintype.card F ^ (m - t)).choose r : ℕ) : ℝ) *
                ∑ i ∈ Finset.Icc 0 (Fintype.card F ^ m),
                  (-1 : ℝ) ^ i *
                    (∏ j ∈ Finset.range t,
                      ((Fintype.card F : ℝ) ^ i - (Fintype.card F : ℝ) ^ j)) *
                    (Fintype.card F : ℝ) ^ t * qBinom (Fintype.card F : ℝ) m t *
                    gamma (Fintype.card F) i (Fintype.card F ^ m) := by
  rw [expectedCoverageDepth_reedMullerCode_one_clog hm]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr_low, hr_high⟩
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hr₁ : 1 ≤ r := by omega
  have hr₂ : r ≤ Fintype.card F ^ m :=
    hr_high.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1))
  rw [sub_clog_eq_toNat_floor_log hq hr₁ hr₂]

/-- Degenerate `m = 1` specialization of **Theorem (`exp_RM`)**: `reedMullerCode F 1 1` has length
`q = Fintype.card F`, dimension `2`, distance `q - 1`, and expected coverage depth
`q * (H_q - H_{q - 2})` (with empty correction sum since `2 > q^0 = 1`). -/
theorem expectedCoverageDepth_reedMullerCode_one_one {F : Type*} [Field F] [Fintype F] :
    expectedCoverageDepth (reedMullerCode F 1 1) =
      (Fintype.card F : ℝ) *
        ((harmonic (Fintype.card F) : ℝ) - (harmonic (Fintype.card F - 2) : ℝ)) := by
  have h := expectedCoverageDepth_reedMullerCode_one (F := F) (m := 1) le_rfl
  have hIcc : Finset.Icc (1 + 1) (Fintype.card F ^ (1 - 1)) = ∅ := by
    rw [Finset.Icc_eq_empty_iff]
    simp
  rw [hIcc, Finset.sum_empty, sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one] at h
  have hsub : Fintype.card F - 1 - 1 = Fintype.card F - 2 := by omega
  have hpow1 : Fintype.card F ^ 1 = Fintype.card F := pow_one _
  rw [hsub, hpow1] at h
  exact h

/-- Concrete evaluation on the binary first-order Reed–Muller code $\mathcal{R}_2(1, 1)$:
`expectedCoverageDepth (reedMullerCode (ZMod 2) 1 1) = 3`. -/
theorem expectedCoverageDepth_reedMullerCode_zmod_two_one_one :
    expectedCoverageDepth (reedMullerCode (ZMod 2) 1 1) = 3 := by
  rw [expectedCoverageDepth_reedMullerCode_one_one, ZMod.card 2]
  have h2 : (harmonic 2 : ℝ) = 3 / 2 := by
    rw [harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num
  have h0 : (harmonic (2 - 2) : ℝ) = 0 := by simp
  rw [h2, h0]
  norm_num

end MainReedMullerTheorem

end Papers.arxiv_2603_06489
