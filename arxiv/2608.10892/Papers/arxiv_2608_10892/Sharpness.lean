module

public import Papers.arxiv_2608_10892.RisingSunProof

/-!
# Sharpness of Constants in the One-Sided John--Nirenberg Inequality for $\mathrm{BLO}$

This module formalizes the sharpness analysis and main theorem for the one-dimensional one-sided
John--Nirenberg distribution inequality for functions of bounded lower oscillation ($\mathrm{BLO}$)
from Sections 1 and 3 of Chao Zhang, *Sharp constants in the One-sided John--Nirenberg inequality
for functions of bounded lower oscillation* (`arXiv:2608.10892`):

1. **Admissible constant pairs and sharp constant conventions**: the admissible pair predicate
   `IsAdmissibleBLOJNPair`, strict positivity of every admissible prefactor, monotonicity in
   `(c₁, c₂)`, admissibility of `(e, 1)`, and the extremal constants `sharpBLORate` ($c_2^*$) and
   `sharpBLOPrefactor` ($c_1^*$).
2. **Logarithmic extremizer on $(0, 1)$**: exact upper-level set and Lebesgue tail formula
   $|\{x \in (0, 1) : -\log x > t\}| = e^{-t}$ for $t > 0$, bundled $\mathrm{BLO}$ and tail
   certificate for $-\log x$ on $(0, 1)$, and impossibility of any finite-prefactor exponential
   tail bound at rate $c_2 > 1$.
3. **Sharp exponential rate $c_2^* = 1$**: upper bound $c_2 \le 1$ for every admissible pair
   `(c₁, c₂)`, identification of the admissible rate set with `Iic 1`, `IsGreatest` attainment at
   `1`, and `sharpBLORate = 1`.
4. **Indicator extremizer family on $(0, 1)$**: the step-function family `bloIndicatorExtremizer`
   ($h_p = \mathbf{1}_{(0, p)}$ for $0 < p < 1$), its exact localized seminorm
   $\|h_p\|_{\mathrm{BLO}(0, 1)} = 1$, essential infimum `0`, and constant tail measure
   $|\{x \in (0, 1) : h_p(x) > t\}| = p$ for $0 < t < 1$.
5. **Sharp prefactor $c_1^* = e$ and main theorem**: lower bound $e \le c_1$ at the sharp rate
   $c_2^* = 1$, identification of the admissible prefactor set with `Ici (Real.exp 1)`, `IsLeast`
   attainment at `Real.exp 1`, `sharpBLOPrefactor = Real.exp 1`, and the combined sharp one-sided
   John--Nirenberg theorem `sharp_one_sided_john_nirenberg_blo`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2608_10892`:

* `IsAdmissibleBLOJNPair`, `IsAdmissibleBLOJNPair.pos_left`,
  `IsAdmissibleBLOJNPair.mono`, `isAdmissibleBLOJNPair_exp_one_one`,
  `sharpBLORate`, `sharpBLOPrefactor`.
* `sep_gt_neg_log_Ioo_zero_one`, `volumeReal_gt_neg_log_Ioo_zero_one`,
  `neg_log_Ioo_zero_one_blo_and_tail`,
  `not_exists_c1_neg_log_tail_bound_of_one_lt`.
* `IsAdmissibleBLOJNPair.rate_le_one`, `admissibleBLORateSet_eq_Iic_one`,
  `isGreatest_admissibleBLORate`, `sharpBLORate_eq_one`.
* `bloIndicatorExtremizer`, `bloSeminormOn_bloIndicatorExtremizer`,
  `memBLOOn_bloIndicatorExtremizer`, `bloSeminormOnReal_bloIndicatorExtremizer`,
  `essInf_bloIndicatorExtremizer`, `volumeReal_gt_bloIndicatorExtremizer`,
  `bloIndicatorExtremizer_blo_and_tail`.
* `exp_one_le_of_isAdmissibleBLOJNPair_one`,
  `admissibleBLOPrefactorSet_eq_Ici_exp_one`,
  `isLeast_admissibleBLOPrefactor`, `sharpBLOPrefactor_eq_exp_one`,
  `sharp_one_sided_john_nirenberg_blo`.

## Source correspondence

Corresponds to Sections 1 and 3 of `arXiv:2608.10892`:

* Eq. (3): `IsAdmissibleBLOJNPair`, `isAdmissibleBLOJNPair_def`, `isAdmissibleBLOJNPair_iff`,
  `IsAdmissibleBLOJNPair.pos_left`, `IsAdmissibleBLOJNPair.mono`,
  `isAdmissibleBLOJNPair_exp_one_one`, `sharpBLORate`,
  `sharpBLORate_def`, `sharpBLOPrefactor`, `sharpBLOPrefactor_def`.
* Lemma 3.1 & Eq. (20): `sep_gt_neg_log_Ioo_zero_one`,
  `volumeReal_gt_neg_log_Ioo_zero_one`, `neg_log_Ioo_zero_one_blo_and_tail`.
* Remark 3.5: `not_exists_c1_neg_log_tail_bound_of_one_lt`.
* Corollary 3.2: `IsAdmissibleBLOJNPair.rate_le_one`,
  `admissibleBLORateSet_eq_Iic_one`, `isGreatest_admissibleBLORate`, `sharpBLORate_eq_one`.
* Lemma 3.3: `bloIndicatorExtremizer`, `bloIndicatorExtremizer_def`,
  `bloIndicatorExtremizer_of_mem`, `bloIndicatorExtremizer_of_notMem`,
  `bloSeminormOn_bloIndicatorExtremizer`, `memBLOOn_bloIndicatorExtremizer`,
  `bloSeminormOnReal_bloIndicatorExtremizer`, `essInf_bloIndicatorExtremizer`,
  `volumeReal_gt_bloIndicatorExtremizer`, `bloIndicatorExtremizer_blo_and_tail`.
* Corollary 3.4: `exp_one_le_of_isAdmissibleBLOJNPair_one`,
  `admissibleBLOPrefactorSet_eq_Ici_exp_one`, `isLeast_admissibleBLOPrefactor`,
  `sharpBLOPrefactor_eq_exp_one`.
* Theorem 1.1 & Eq. (4): `sharp_one_sided_john_nirenberg_blo`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2608_10892

/-! ### 1. Admissible Constant Pairs and Sharp Constants -/

section AdmissiblePairs

/-- Admissibility of a constant pair `(c₁, c₂)` in the one-dimensional one-sided John--Nirenberg
distribution inequality for $\mathrm{BLO}$: for every nondegenerate bounded interval `I₀`, every
`f ∈ BLO(I₀)` with `0 < bloSeminormOnReal f I₀`, every nondegenerate bounded subinterval `I ⊆ I₀`,
and every threshold `t > 0`,
`volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
c₁ * Real.exp (-c₂ * t / bloSeminormOnReal f I₀)`. -/
def IsAdmissibleBLOJNPair (c₁ c₂ : ℝ) : Prop :=
  ∀ ⦃I₀ : Set ℝ⦄, IsBoundedInterval I₀ →
    ∀ ⦃f : ℝ → ℝ⦄, MemBLOOn f I₀ → 0 < bloSeminormOnReal f I₀ →
      ∀ ⦃I : Set ℝ⦄, I ⊆ I₀ → IsBoundedInterval I →
        ∀ ⦃t : ℝ⦄, 0 < t →
          volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
            c₁ * Real.exp (-c₂ * t / bloSeminormOnReal f I₀)

/-- Definitional unfolding of `IsAdmissibleBLOJNPair`. -/
theorem isAdmissibleBLOJNPair_def (c₁ c₂ : ℝ) :
    IsAdmissibleBLOJNPair c₁ c₂ =
      (∀ ⦃I₀ : Set ℝ⦄, IsBoundedInterval I₀ →
        ∀ ⦃f : ℝ → ℝ⦄, MemBLOOn f I₀ → 0 < bloSeminormOnReal f I₀ →
          ∀ ⦃I : Set ℝ⦄, I ⊆ I₀ → IsBoundedInterval I →
            ∀ ⦃t : ℝ⦄, 0 < t →
              volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
                c₁ * Real.exp (-c₂ * t / bloSeminormOnReal f I₀)) := rfl

@[simp, grind =]
theorem isAdmissibleBLOJNPair_iff {c₁ c₂ : ℝ} :
    IsAdmissibleBLOJNPair c₁ c₂ ↔
      ∀ ⦃I₀ : Set ℝ⦄, IsBoundedInterval I₀ →
        ∀ ⦃f : ℝ → ℝ⦄, MemBLOOn f I₀ → 0 < bloSeminormOnReal f I₀ →
          ∀ ⦃I : Set ℝ⦄, I ⊆ I₀ → IsBoundedInterval I →
            ∀ ⦃t : ℝ⦄, 0 < t →
              volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
                c₁ * Real.exp (-c₂ * t / bloSeminormOnReal f I₀) := Iff.rfl

/-- Every admissible pair `(c₁, c₂)` for the one-sided $\mathrm{BLO}$ John--Nirenberg inequality
has strictly positive prefactor `0 < c₁`. -/
theorem IsAdmissibleBLOJNPair.pos_left {c₁ c₂ : ℝ} (h : IsAdmissibleBLOJNPair c₁ c₂) :
    0 < c₁ := by
  have hI₀ : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
  have hB : 0 < bloSeminormOnReal (fun x ↦ -Real.log x) (Ioo 0 1) := by
    rw [bloSeminormOnReal_neg_log_Ioo_zero_one]
    exact zero_lt_one
  have hb := isAdmissibleBLOJNPair_iff.mp h hI₀ memBLOOn_neg_log_Ioo_zero_one hB
    Subset.rfl hI₀ zero_lt_one
  rw [essInf_neg_log_Ioo_zero_one, bloSeminormOnReal_neg_log_Ioo_zero_one] at hb
  have hJ : IsBoundedInterval (Ioo 0 (Real.exp (-1))) :=
    isBoundedInterval_Ioo (Real.exp_pos (-1))
  have hsub : Ioo 0 (Real.exp (-1)) ⊆
      {x ∈ Ioo (0 : ℝ) 1 | 1 < -Real.log x - 0} := fun x hx ↦ by
    refine ⟨⟨hx.1, hx.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩, ?_⟩
    have hlog : Real.log x < -1 := (Real.log_lt_iff_lt_exp hx.1).mpr hx.2
    linarith
  have hvol_pos : 0 < volume.real {x ∈ Ioo (0 : ℝ) 1 | 1 < -Real.log x - 0} := by
    refine hJ.volumeReal_pos.trans_le ?_
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono
      ((measure_mono (sep_subset _ _)).trans_lt hI₀.volume_lt_top).ne (measure_mono hsub)
  have hdiv_pos : 0 < volume.real {x ∈ Ioo (0 : ℝ) 1 | 1 < -Real.log x - 0} /
      volume.real (Ioo (0 : ℝ) 1) := div_pos hvol_pos hI₀.volumeReal_pos
  have hprod_pos : 0 < c₁ * Real.exp (-c₂ * 1 / 1) := hdiv_pos.trans_le hb
  by_contra hc₁
  push Not at hc₁
  linarith [mul_nonpos_of_nonpos_of_nonneg hc₁ (Real.exp_pos (-c₂ * 1 / 1)).le]

/-- Monotonicity of `IsAdmissibleBLOJNPair`: enlarging the prefactor `c₁ ≤ c₁'` and
decreasing the exponential rate `c₂' ≤ c₂` preserves admissibility. -/
theorem IsAdmissibleBLOJNPair.mono {c₁ c₂ c₁' c₂' : ℝ} (h : IsAdmissibleBLOJNPair c₁ c₂)
    (hc₁ : c₁ ≤ c₁') (hc₂ : c₂' ≤ c₂) : IsAdmissibleBLOJNPair c₁' c₂' := by
  have hc₁_pos : 0 < c₁ := h.pos_left
  rw [isAdmissibleBLOJNPair_iff] at h ⊢
  intro I₀ hI₀ f hf hB I hsub hI t ht
  refine (h hI₀ hf hB hsub hI ht).trans ?_
  have hexp : Real.exp (-c₂ * t / bloSeminormOnReal f I₀) ≤
      Real.exp (-c₂' * t / bloSeminormOnReal f I₀) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hB.le)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc₂) ht.le
  exact mul_le_mul hc₁ hexp (Real.exp_pos _).le (hc₁_pos.le.trans hc₁)

/-- The pair `(Real.exp 1, 1)` is admissible in the one-dimensional one-sided John--Nirenberg
inequality for $\mathrm{BLO}$. -/
theorem isAdmissibleBLOJNPair_exp_one_one : IsAdmissibleBLOJNPair (Real.exp 1) 1 := by
  rw [isAdmissibleBLOJNPair_iff]
  intro I₀ hI₀ f hf hpos I hsub hI t ht
  simpa only [neg_one_mul] using one_sided_john_nirenberg_blo_exp hI₀ hf hpos hsub hI ht

/-- Sharp exponential rate $c_2^*$ in the one-dimensional one-sided $\mathrm{BLO}$ John--Nirenberg
inequality, defined as the supremum of all rates `c₂` admitting some prefactor `c₁`. -/
noncomputable def sharpBLORate : ℝ :=
  sSup {c₂ : ℝ | ∃ c₁ : ℝ, IsAdmissibleBLOJNPair c₁ c₂}

/-- Definitional unfolding of `sharpBLORate`. -/
theorem sharpBLORate_def :
    sharpBLORate = sSup {c₂ : ℝ | ∃ c₁ : ℝ, IsAdmissibleBLOJNPair c₁ c₂} := rfl

/-- Sharp prefactor $c_1^*$ in the one-dimensional one-sided $\mathrm{BLO}$ John--Nirenberg
inequality at the sharp rate `sharpBLORate`, defined as the infimum of all admissible
prefactors at rate `sharpBLORate`. -/
noncomputable def sharpBLOPrefactor : ℝ :=
  sInf {c₁ : ℝ | IsAdmissibleBLOJNPair c₁ sharpBLORate}

/-- Definitional unfolding of `sharpBLOPrefactor`. -/
theorem sharpBLOPrefactor_def :
    sharpBLOPrefactor = sInf {c₁ : ℝ | IsAdmissibleBLOJNPair c₁ sharpBLORate} := rfl

end AdmissiblePairs

/-! ### 2. Logarithmic Extremizer on `(0, 1)` -/

section LogarithmicExtremizer

/-- For every `t > 0`, the strict upper-level set `{x ∈ Ioo 0 1 | t < -Real.log x}` equals the open
interval `Ioo 0 (Real.exp (-t))`. -/
theorem sep_gt_neg_log_Ioo_zero_one {t : ℝ} (ht : 0 < t) :
    {x ∈ Ioo (0 : ℝ) 1 | t < -Real.log x} = Ioo 0 (Real.exp (-t)) := by
  have hexp_lt_one : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  ext x
  simp only [mem_ofPred_eq, mem_Ioo]
  refine ⟨fun ⟨⟨hx0, _⟩, htx⟩ ↦ ⟨hx0, ?_⟩,
    fun ⟨hx0, hx_exp⟩ ↦ ⟨⟨hx0, hx_exp.trans hexp_lt_one⟩, ?_⟩⟩
  · have hlog : Real.log x < -t := by linarith
    exact (Real.log_lt_iff_lt_exp hx0).mp hlog
  · have hlog : Real.log x < -t := (Real.log_lt_iff_lt_exp hx0).mpr hx_exp
    linarith

/-- Exact Lebesgue tail measure of `x ↦ -Real.log x` on `Ioo 0 1`: for every `t > 0`,
`volume.real {x ∈ Ioo 0 1 | t < -Real.log x} = Real.exp (-t)`. -/
theorem volumeReal_gt_neg_log_Ioo_zero_one {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ Ioo (0 : ℝ) 1 | t < -Real.log x} = Real.exp (-t) := by
  rw [sep_gt_neg_log_Ioo_zero_one ht, Real.volume_real_Ioo, sub_zero,
    max_eq_left (Real.exp_pos (-t)).le]

/-- Logarithmic extremizer certificate on `Ioo 0 1`: `x ↦ -Real.log x` belongs to `BLO(Ioo 0 1)`
with localized real seminorm `1`, essential infimum `0`, and exact tail measure `Real.exp (-t)`
for every `t > 0`. -/
theorem neg_log_Ioo_zero_one_blo_and_tail :
    MemBLOOn (fun x ↦ -Real.log x) (Ioo 0 1) ∧
      bloSeminormOnReal (fun x ↦ -Real.log x) (Ioo 0 1) = 1 ∧
      essInf (fun x ↦ -Real.log x) (volume.restrict (Ioo 0 1)) = 0 ∧
      ∀ ⦃t : ℝ⦄, 0 < t →
        volume.real {x ∈ Ioo (0 : ℝ) 1 | t < -Real.log x} = Real.exp (-t) :=
  ⟨memBLOOn_neg_log_Ioo_zero_one, bloSeminormOnReal_neg_log_Ioo_zero_one,
    essInf_neg_log_Ioo_zero_one, fun _ ht ↦ volumeReal_gt_neg_log_Ioo_zero_one ht⟩

/-- No finite prefactor `c₁` can bound the tail measure of `x ↦ -Real.log x` on `Ioo 0 1` by
`c₁ * Real.exp (-c₂ * t)` for all `t > 0` when `1 < c₂`. -/
theorem not_exists_c1_neg_log_tail_bound_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) :
    ¬ ∃ c₁ : ℝ, ∀ ⦃t : ℝ⦄, 0 < t →
      volume.real {x ∈ Ioo (0 : ℝ) 1 | t < -Real.log x} ≤ c₁ * Real.exp (-c₂ * t) := by
  rintro ⟨c₁, hc₁⟩
  have hdiff_pos : 0 < c₂ - 1 := sub_pos.mpr hc₂
  let u : ℝ := max 1 (c₁ + 1)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left 1 (c₁ + 1))
  let t : ℝ := u / (c₂ - 1)
  have ht_pos : 0 < t := div_pos hu_pos hdiff_pos
  have hbound : Real.exp (-t) ≤ c₁ * Real.exp (-c₂ * t) := by
    simpa only [volumeReal_gt_neg_log_Ioo_zero_one ht_pos] using hc₁ ht_pos
  have hmul : (c₂ - 1) * t = u := mul_div_cancel₀ u hdiff_pos.ne'
  have hc₁_lt_exp : c₁ < Real.exp ((c₂ - 1) * t) := by
    have hc₁_lt_u : c₁ < u := (lt_add_one c₁).trans_le (le_max_right 1 (c₁ + 1))
    have hu_lt_exp : u < Real.exp u := (lt_add_one u).trans_le (Real.add_one_le_exp u)
    rw [hmul]
    exact hc₁_lt_u.trans hu_lt_exp
  have hstrict : c₁ * Real.exp (-c₂ * t) < Real.exp (-t) := by
    calc c₁ * Real.exp (-c₂ * t)
        < Real.exp ((c₂ - 1) * t) * Real.exp (-c₂ * t) :=
          mul_lt_mul_of_pos_right hc₁_lt_exp (Real.exp_pos (-c₂ * t))
      _ = Real.exp (((c₂ - 1) * t) + (-c₂ * t)) := (Real.exp_add _ _).symm
      _ = Real.exp (-t) := by congr 1; ring
  linarith

end LogarithmicExtremizer

/-! ### 3. Sharp Exponential Rate `sharpBLORate = 1` -/

section SharpRate

/-- Every admissible pair `(c₁, c₂)` for the one-sided $\mathrm{BLO}$ John--Nirenberg inequality
satisfies `c₂ ≤ 1`. -/
theorem IsAdmissibleBLOJNPair.rate_le_one {c₁ c₂ : ℝ} (h : IsAdmissibleBLOJNPair c₁ c₂) :
    c₂ ≤ 1 := by
  by_contra hc₂
  push Not at hc₂
  refine not_exists_c1_neg_log_tail_bound_of_one_lt hc₂ ⟨c₁, fun t ht ↦ ?_⟩
  have hI₀ : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
  have hB : 0 < bloSeminormOnReal (fun x ↦ -Real.log x) (Ioo 0 1) := by
    rw [bloSeminormOnReal_neg_log_Ioo_zero_one]
    exact zero_lt_one
  have hb := isAdmissibleBLOJNPair_iff.mp h hI₀ memBLOOn_neg_log_Ioo_zero_one hB
    Subset.rfl hI₀ ht
  have hvol : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one]
  simpa only [essInf_neg_log_Ioo_zero_one, sub_zero, hvol, div_one,
    bloSeminormOnReal_neg_log_Ioo_zero_one] using hb

/-- The set of exponential rates `c₂` admitting a finite prefactor `c₁` in the one-sided
$\mathrm{BLO}$ John--Nirenberg inequality equals `Iic 1`. -/
theorem admissibleBLORateSet_eq_Iic_one :
    {c₂ : ℝ | ∃ c₁ : ℝ, IsAdmissibleBLOJNPair c₁ c₂} = Iic 1 := by
  ext c₂
  simp only [mem_ofPred_eq, mem_Iic]
  exact ⟨fun ⟨_, h⟩ ↦ h.rate_le_one,
    fun hc₂ ↦ ⟨Real.exp 1, isAdmissibleBLOJNPair_exp_one_one.mono le_rfl hc₂⟩⟩

/-- `1` is the greatest admissible exponential rate in the one-dimensional one-sided
$\mathrm{BLO}$ John--Nirenberg inequality. -/
theorem isGreatest_admissibleBLORate :
    IsGreatest {c₂ : ℝ | ∃ c₁ : ℝ, IsAdmissibleBLOJNPair c₁ c₂} 1 := by
  rw [admissibleBLORateSet_eq_Iic_one]
  exact isGreatest_Iic

/-- The sharp exponential rate `sharpBLORate` equals `1`. -/
theorem sharpBLORate_eq_one : sharpBLORate = 1 := by
  rw [sharpBLORate_def]
  exact isGreatest_admissibleBLORate.csSup_eq

end SharpRate

/-! ### 4. Indicator Extremizer Family on `(0, 1)` -/

section IndicatorExtremizer

/-- Indicator extremizer family `h_p = (Ioo 0 p).indicator 1` on `ℝ`, used on `I₀ = Ioo 0 1` for
`0 < p < 1` to establish sharpness of the prefactor `e` at the sharp exponential rate `1`. -/
noncomputable def bloIndicatorExtremizer (p : ℝ) : ℝ → ℝ :=
  (Ioo 0 p).indicator 1

/-- Definitional unfolding of `bloIndicatorExtremizer`. -/
theorem bloIndicatorExtremizer_def (p : ℝ) :
    bloIndicatorExtremizer p = (Ioo 0 p).indicator 1 := rfl

@[simp]
theorem bloIndicatorExtremizer_of_mem {p x : ℝ} (hx : x ∈ Ioo 0 p) :
    bloIndicatorExtremizer p x = 1 := by
  simp [bloIndicatorExtremizer_def, hx]

@[simp]
theorem bloIndicatorExtremizer_of_notMem {p x : ℝ} (hx : x ∉ Ioo 0 p) :
    bloIndicatorExtremizer p x = 0 := by
  simp [bloIndicatorExtremizer_def, hx]

private lemma bloIndicatorExtremizer_nonneg (p x : ℝ) : 0 ≤ bloIndicatorExtremizer p x := by
  by_cases hx : x ∈ Ioo 0 p
  · simp [hx]
  · simp [hx]

private lemma bloIndicatorExtremizer_le_one (p x : ℝ) : bloIndicatorExtremizer p x ≤ 1 := by
  by_cases hx : x ∈ Ioo 0 p
  · simp [hx]
  · simp [hx]

private lemma integrableOn_bloIndicatorExtremizer_of_isBoundedInterval (p : ℝ) {I : Set ℝ}
    (hI : IsBoundedInterval I) : IntegrableOn (bloIndicatorExtremizer p) I volume := by
  rw [bloIndicatorExtremizer_def]
  exact (integrableOn_const hI.volume_lt_top.ne).indicator measurableSet_Ioo

private lemma restrict_ne_zero_of_isBoundedInterval {J : Set ℝ} (hJ : IsBoundedInterval J) :
    volume.restrict J ≠ 0 := fun h0 ↦
  hJ.volume_pos.ne' (by simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)

private lemma essInf_bloIndicatorExtremizer_Ioo_of_lt {a p b : ℝ} (hap : a < p) (hpb : p < b) :
    essInf (bloIndicatorExtremizer p) (volume.restrict (Ioo a b)) = 0 := by
  have hJ : IsBoundedInterval (Ioo a b) := isBoundedInterval_Ioo (hap.trans hpb)
  have hK : IsBoundedInterval (Ioo p b) := isBoundedInterval_Ioo hpb
  have hsub : Ioo p b ⊆ Ioo a b := Ioo_subset_Ioo hap.le le_rfl
  have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b), m ≤ bloIndicatorExtremizer p x :=
    ⟨0, ae_of_all _ (bloIndicatorExtremizer_nonneg p)⟩
  refine le_antisymm ?_
    ((le_essInf_iff_ae_le (restrict_ne_zero_of_isBoundedInterval hJ) hbdd).mpr
      (ae_of_all _ (bloIndicatorExtremizer_nonneg p)))
  have hae_zero : bloIndicatorExtremizer p =ᵐ[volume.restrict (Ioo p b)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact bloIndicatorExtremizer_of_notMem fun hxp ↦ (lt_irrefl x (hxp.2.trans hx.1)).elim
  calc essInf (bloIndicatorExtremizer p) (volume.restrict (Ioo a b))
      ≤ essInf (bloIndicatorExtremizer p) (volume.restrict (Ioo p b)) :=
        essInf_mono_subset hsub hK.volume_pos.ne' hbdd
    _ = essInf (fun _ : ℝ ↦ (0 : ℝ)) (volume.restrict (Ioo p b)) := essInf_congr_ae hae_zero
    _ = 0 := essInf_const 0 (restrict_ne_zero_of_isBoundedInterval hK)

private lemma bloIndicatorExtremizer_upper_spec (p : ℝ) :
    MemBLOOn (bloIndicatorExtremizer p) (Ioo 0 1) ∧
      bloSeminormOn (bloIndicatorExtremizer p) (Ioo 0 1) ≤ 1 := by
  have hI₀ : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
  have hpair := memBLOOn_of_forall_setAverage_sub_essInf_le
    (integrableOn_bloIndicatorExtremizer_of_isBoundedInterval p hI₀) zero_le_one
    fun I _ hI ↦ by
      have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict I, m ≤ bloIndicatorExtremizer p x :=
        ⟨0, ae_of_all _ (bloIndicatorExtremizer_nonneg p)⟩
      refine ⟨hbdd, ?_⟩
      have hess_nonneg : 0 ≤ essInf (bloIndicatorExtremizer p) (volume.restrict I) :=
        (le_essInf_iff_ae_le (restrict_ne_zero_of_isBoundedInterval hI) hbdd).mpr
          (ae_of_all _ (bloIndicatorExtremizer_nonneg p))
      have hint_le : ∫ x in I, bloIndicatorExtremizer p x ≤ ∫ _ in I, (1 : ℝ) :=
        integral_mono_ae (integrableOn_bloIndicatorExtremizer_of_isBoundedInterval p hI)
          (integrableOn_const hI.volume_lt_top.ne) (ae_of_all _ (bloIndicatorExtremizer_le_one p))
      have havg_le : (⨍ x in I, bloIndicatorExtremizer p x) ≤ 1 := by
        calc (⨍ x in I, bloIndicatorExtremizer p x)
            = (volume.real I)⁻¹ * ∫ x in I, bloIndicatorExtremizer p x := by
              rw [setAverage_eq, smul_eq_mul]
          _ ≤ (volume.real I)⁻¹ * ∫ _ in I, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hI.volumeReal_pos.le)
          _ = ⨍ _ in I, (1 : ℝ) := by rw [setAverage_eq, smul_eq_mul]
          _ = 1 := setAverage_const hI.volume_pos.ne' hI.volume_lt_top.ne 1
      linarith
  exact ⟨hpair.1, by simpa using hpair.2⟩

/-- For `0 < p < 1`, the indicator extremizer `bloIndicatorExtremizer p` has exact localized
$\mathrm{BLO}$ seminorm `1` on `Ioo 0 1`. -/
theorem bloSeminormOn_bloIndicatorExtremizer {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    bloSeminormOn (bloIndicatorExtremizer p) (Ioo 0 1) = 1 := by
  refine le_antisymm (bloIndicatorExtremizer_upper_spec p).2 ?_
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_top : c ≠ ∞ := (hc.trans_le le_top).ne_top
  let r : ℝ := c.toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_lt_one : r < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hc_top ENNReal.one_ne_top).mpr hc
  let a : ℝ := (1 - r) * p / 3
  let ε : ℝ := min ((1 - p) / 2) ((1 - r) * p / 3)
  have ha_pos : 0 < a := by
    dsimp [a]
    nlinarith
  have hap : a < p := by
    dsimp [a]
    nlinarith
  have hε_pos : 0 < ε := lt_min (by linarith) (by nlinarith)
  have hpε_lt_one : p + ε < 1 := by
    have hle : ε ≤ (1 - p) / 2 := min_le_left _ _
    linarith
  have hab : a < p + ε := by linarith
  have hJ : IsBoundedInterval (Ioo a (p + ε)) := isBoundedInterval_Ioo hab
  have hsub : Ioo a (p + ε) ⊆ Ioo 0 1 := Ioo_subset_Ioo ha_pos.le hpε_lt_one.le
  have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a (p + ε)), m ≤ bloIndicatorExtremizer p x :=
    ⟨0, ae_of_all _ (bloIndicatorExtremizer_nonneg p)⟩
  have hinter : Ioo a (p + ε) ∩ Ioo 0 p = Ioo a p := by
    rw [Ioo_inter_Ioo, max_eq_left ha_pos.le, min_eq_right (by linarith)]
  have hint_eq : ∫ x in Ioo a (p + ε), bloIndicatorExtremizer p x = p - a := by
    rw [bloIndicatorExtremizer_def, setIntegral_indicator measurableSet_Ioo, hinter]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr hap.le)]
  have havg_eq : (⨍ x in Ioo a (p + ε), bloIndicatorExtremizer p x) =
      (p - a) / (p + ε - a) := by
    rw [setAverage_eq, smul_eq_mul, hint_eq, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr hab.le), inv_mul_eq_div]
  have hr_lt_avg : r < (p - a) / (p + ε - a) := by
    rw [lt_div_iff₀ (sub_pos.mpr hab)]
    have hε_le : ε ≤ (1 - r) * p / 3 := min_le_right _ _
    have hrε : r * ε ≤ (1 - r) * p / 3 := by nlinarith
    dsimp [a]
    nlinarith
  have havg_pos : 0 < (p - a) / (p + ε - a) :=
    div_pos (sub_pos.mpr hap) (sub_pos.mpr hab)
  calc c = ENNReal.ofReal r := (ENNReal.ofReal_toReal hc_top).symm
    _ < ENNReal.ofReal ((⨍ x in Ioo a (p + ε), bloIndicatorExtremizer p x) -
          essInf (bloIndicatorExtremizer p) (volume.restrict (Ioo a (p + ε)))) := by
        rw [essInf_bloIndicatorExtremizer_Ioo_of_lt hap (by linarith), sub_zero, havg_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff havg_pos).mpr hr_lt_avg
    _ = bloOscillation (bloIndicatorExtremizer p) (Ioo a (p + ε)) volume :=
        (bloOscillation_eq_ofReal_setAverage_sub_essInf hJ.volume_pos.ne' hJ.volume_lt_top.ne
          (integrableOn_bloIndicatorExtremizer_of_isBoundedInterval p hJ) hbdd).symm
    _ ≤ bloSeminormOn (bloIndicatorExtremizer p) (Ioo 0 1) :=
        bloOscillation_le_bloSeminormOn hsub hJ

/-- For `0 < p < 1`, the indicator extremizer `bloIndicatorExtremizer p` belongs to
`BLO(Ioo 0 1)`. -/
theorem memBLOOn_bloIndicatorExtremizer {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    MemBLOOn (bloIndicatorExtremizer p) (Ioo 0 1) :=
  memBLOOn_iff.mpr
    ⟨integrableOn_bloIndicatorExtremizer_of_isBoundedInterval p (isBoundedInterval_Ioo zero_lt_one),
      (bloSeminormOn_bloIndicatorExtremizer hp₀ hp₁).trans_lt ENNReal.one_lt_top⟩

/-- For `0 < p < 1`, the real localized $\mathrm{BLO}$ seminorm of `bloIndicatorExtremizer p` on
`Ioo 0 1` equals `1`. -/
theorem bloSeminormOnReal_bloIndicatorExtremizer {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    bloSeminormOnReal (bloIndicatorExtremizer p) (Ioo 0 1) = 1 := by
  rw [bloSeminormOnReal_def, bloSeminormOn_bloIndicatorExtremizer hp₀ hp₁, ENNReal.toReal_one]

/-- For `0 < p < 1`, the essential infimum of `bloIndicatorExtremizer p` on `Ioo 0 1` equals
`0`. -/
theorem essInf_bloIndicatorExtremizer {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    essInf (bloIndicatorExtremizer p) (volume.restrict (Ioo 0 1)) = 0 :=
  essInf_bloIndicatorExtremizer_Ioo_of_lt hp₀ hp₁

/-- For `0 < p < 1` and `0 < t < 1`, the upper-level measure
`volume.real {x ∈ Ioo 0 1 | t < bloIndicatorExtremizer p x}` equals `p`. -/
theorem volumeReal_gt_bloIndicatorExtremizer {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    volume.real {x ∈ Ioo (0 : ℝ) 1 | t < bloIndicatorExtremizer p x} = p := by
  have hset : {x ∈ Ioo (0 : ℝ) 1 | t < bloIndicatorExtremizer p x} = Ioo 0 p := by
    ext x
    simp only [mem_ofPred_eq]
    refine ⟨fun ⟨_, htx⟩ ↦ ?_, fun hx ↦ ⟨⟨hx.1, hx.2.trans hp₁⟩, ?_⟩⟩
    · by_contra hnot
      rw [bloIndicatorExtremizer_of_notMem hnot] at htx
      exact (ht₀.trans htx).false
    · rwa [bloIndicatorExtremizer_of_mem hx]
  rw [hset, Real.volume_real_Ioo, sub_zero, max_eq_left hp₀.le]

/-- Indicator extremizer certificate on `Ioo 0 1`: for `0 < p < 1`, `bloIndicatorExtremizer p`
belongs to `BLO(Ioo 0 1)` with localized real seminorm `1`, essential infimum `0`, and tail
measure `p` for every threshold `0 < t < 1`. -/
theorem bloIndicatorExtremizer_blo_and_tail {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    MemBLOOn (bloIndicatorExtremizer p) (Ioo 0 1) ∧
      bloSeminormOnReal (bloIndicatorExtremizer p) (Ioo 0 1) = 1 ∧
      essInf (bloIndicatorExtremizer p) (volume.restrict (Ioo 0 1)) = 0 ∧
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        volume.real {x ∈ Ioo (0 : ℝ) 1 | t < bloIndicatorExtremizer p x} = p :=
  ⟨memBLOOn_bloIndicatorExtremizer hp₀ hp₁,
    bloSeminormOnReal_bloIndicatorExtremizer hp₀ hp₁,
    essInf_bloIndicatorExtremizer hp₀ hp₁,
    fun _ ht₀ ht₁ ↦ volumeReal_gt_bloIndicatorExtremizer hp₀ hp₁ ht₀ ht₁⟩

end IndicatorExtremizer

/-! ### 5. Sharp Prefactor `sharpBLOPrefactor = Real.exp 1` -/

section SharpPrefactor

/-- Every admissible prefactor `c₁` at the sharp exponential rate `1` satisfies
`Real.exp 1 ≤ c₁`. -/
theorem exp_one_le_of_isAdmissibleBLOJNPair_one {c₁ : ℝ} (h : IsAdmissibleBLOJNPair c₁ 1) :
    Real.exp 1 ≤ c₁ := by
  by_contra hc₁
  push Not at hc₁
  have hc₁_pos : 0 < c₁ := h.pos_left
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  let r : ℝ := c₁ / Real.exp 1
  have hr_pos : 0 < r := div_pos hc₁_pos hexp1_pos
  have hr_lt_one : r < 1 := (div_lt_one hexp1_pos).mpr hc₁
  let t : ℝ := (1 + r) / 2
  have ht₀ : 0 < t := by dsimp [t]; linarith
  have ht₁ : t < 1 := by dsimp [t]; linarith
  have hI₀ : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
  have hB : 0 < bloSeminormOnReal (bloIndicatorExtremizer t) (Ioo 0 1) := by
    rw [bloSeminormOnReal_bloIndicatorExtremizer ht₀ ht₁]
    exact zero_lt_one
  have hvol : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one]
  have hb : t ≤ c₁ * Real.exp (-t) := by
    simpa only [essInf_bloIndicatorExtremizer ht₀ ht₁, sub_zero,
      volumeReal_gt_bloIndicatorExtremizer ht₀ ht₁ ht₀ ht₁, hvol, div_one,
      bloSeminormOnReal_bloIndicatorExtremizer ht₀ ht₁, neg_one_mul] using
      isAdmissibleBLOJNPair_iff.mp h hI₀ (memBLOOn_bloIndicatorExtremizer ht₀ ht₁) hB
        Subset.rfl hI₀ ht₀
  have ht_mul_exp : t * Real.exp t ≤ c₁ := by
    calc t * Real.exp t
        ≤ (c₁ * Real.exp (-t)) * Real.exp t :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos t).le
      _ = c₁ * (Real.exp (-t) * Real.exp t) := by ring
      _ = c₁ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlin_exp : t * Real.exp 1 ≤ Real.exp t := by
    have h1 : t ≤ Real.exp (t - 1) := by
      linarith [Real.add_one_le_exp (t - 1)]
    calc t * Real.exp 1
        ≤ Real.exp (t - 1) * Real.exp 1 := mul_le_mul_of_nonneg_right h1 hexp1_pos.le
      _ = Real.exp ((t - 1) + 1) := (Real.exp_add _ _).symm
      _ = Real.exp t := by ring_nf
  have hsq_exp : t ^ 2 * Real.exp 1 ≤ r * Real.exp 1 := by
    calc t ^ 2 * Real.exp 1
        = t * (t * Real.exp 1) := by ring
      _ ≤ t * Real.exp t := mul_le_mul_of_nonneg_left hlin_exp ht₀.le
      _ ≤ c₁ := ht_mul_exp
      _ = r * Real.exp 1 := (div_mul_cancel₀ c₁ hexp1_pos.ne').symm
  have hsq_le : t ^ 2 ≤ r := le_of_mul_le_mul_right hsq_exp hexp1_pos
  have hr_lt_sq : r < t ^ 2 := by
    dsimp [t]
    nlinarith
  linarith

/-- The set of admissible prefactors `c₁` at the sharp exponential rate `1` equals
`Ici (Real.exp 1)`. -/
theorem admissibleBLOPrefactorSet_eq_Ici_exp_one :
    {c₁ : ℝ | IsAdmissibleBLOJNPair c₁ 1} = Ici (Real.exp 1) := by
  ext c₁
  simp only [mem_ofPred_eq, mem_Ici]
  exact ⟨exp_one_le_of_isAdmissibleBLOJNPair_one,
    fun hc₁ ↦ isAdmissibleBLOJNPair_exp_one_one.mono hc₁ le_rfl⟩

/-- `Real.exp 1` is the least admissible prefactor at the sharp exponential rate
`sharpBLORate`. -/
theorem isLeast_admissibleBLOPrefactor :
    IsLeast {c₁ : ℝ | IsAdmissibleBLOJNPair c₁ sharpBLORate} (Real.exp 1) := by
  rw [sharpBLORate_eq_one, admissibleBLOPrefactorSet_eq_Ici_exp_one]
  exact isLeast_Ici

/-- The sharp prefactor `sharpBLOPrefactor` equals `Real.exp 1`. -/
theorem sharpBLOPrefactor_eq_exp_one : sharpBLOPrefactor = Real.exp 1 := by
  rw [sharpBLOPrefactor_def]
  exact isLeast_admissibleBLOPrefactor.csInf_eq

end SharpPrefactor

/-! ### 6. Sharp One-Sided John--Nirenberg Inequality for $\mathrm{BLO}$ -/

section MainTheorem

/-- **Sharp One-Sided John--Nirenberg Theorem for $\mathrm{BLO}$**: in the one-dimensional
one-sided John--Nirenberg distribution inequality for functions of bounded lower oscillation, the
sharp constants are `sharpBLOPrefactor = Real.exp 1` and `sharpBLORate = 1` (attained as `IsLeast`
and `IsGreatest` of their respective admissible sets), and for every nondegenerate bounded interval
`I₀`, every `f ∈ BLO(I₀)`, every nondegenerate bounded subinterval `I ⊆ I₀`, and every `t > 0`,
`volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
bloOneSidedBound (bloSeminormOnReal f I₀) t`. -/
theorem sharp_one_sided_john_nirenberg_blo :
    sharpBLOPrefactor = Real.exp 1 ∧
      sharpBLORate = 1 ∧
      IsGreatest {c₂ : ℝ | ∃ c₁ : ℝ, IsAdmissibleBLOJNPair c₁ c₂} 1 ∧
      IsLeast {c₁ : ℝ | IsAdmissibleBLOJNPair c₁ sharpBLORate} (Real.exp 1) ∧
      ∀ ⦃I₀ : Set ℝ⦄, IsBoundedInterval I₀ →
        ∀ ⦃f : ℝ → ℝ⦄, MemBLOOn f I₀ →
          ∀ ⦃I : Set ℝ⦄, I ⊆ I₀ → IsBoundedInterval I →
            ∀ ⦃t : ℝ⦄, 0 < t →
              volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
                bloOneSidedBound (bloSeminormOnReal f I₀) t :=
  ⟨sharpBLOPrefactor_eq_exp_one, sharpBLORate_eq_one, isGreatest_admissibleBLORate,
    isLeast_admissibleBLOPrefactor,
    fun _ hI₀ _ hf _ hsub hI _ ht ↦ one_sided_john_nirenberg_blo hI₀ hf hsub hI ht⟩

end MainTheorem

end Papers.arxiv_2608_10892
