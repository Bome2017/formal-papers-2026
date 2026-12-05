module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "Critical phase
   transitions in minimum-energy configurations for the exponential kernel family $e^{-|x-y|^q}$
   on the unit interval", arXiv:2603.28179, https://arxiv.org/abs/2603.28179. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2603_28179.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Exponents for $q > 1$, Gaussian Collapse, and Global Transitions

Exact branch formulas, crossing analysis, comonotone gap-rounding endpoint collapse, and global
critical exponents for $E_{k,q}(x) = \sum_{i < j} e^{-|x_j - x_i|^q}$ on $[0, 1]$ in the regime
$q > 1$, proved under standard Lean axioms:

- Endpoint-supported configurations `IsEndpointSupported`, ordered splits `endpointSplitConfig`,
  classification of ordered $\{0, 1\}$-supported configurations, $q$-independent energy formula
  `pointEnergy_endpointSplitConfig`, and optimality of balanced splits.
- Odd $k = 2m + 1$ branches `oddInteriorConfig` and `oddEndpointConfig`, closed-form energies,
  universal critical exponent `oddCriticalExponent` ($1 < q_{\mathrm{odd}} < e - 1 < 2$), and
  universal $m$-independent crossing.
- Even $k = 2m$ symmetric branch `evenInteriorConfig`, `evenEndpointConfig`, closed-form energies,
  and `evenBranchDiff` ($\Phi_m(q) \le 0$, $\Phi_m(1) < 0$ for $m \ge 2$, monotonicity in $q$, and
  vanishing for $q \ge e - 1$).
- Sharp chord inequality $1 - (1 - e^{-1}) d < e^{-d^q}$ on $(0, 1)$ for $q \ge e - 1$, finite
  gap-convex-combination identity, and comonotone gap-rounding collapse characterizing all global
  minimizers for $k \ge 2$ and $q \ge e - 1$ (including Gaussian $q = 2$).
- Global critical exponent `globalCriticalExponent`, upper-ray stability of
  `endpointOptimalExponents`, bounds $1 \le q_k \le e - 1$, $q_{\mathrm{odd}} \le q_{2m+1}$, exact
  identity $q_3 = q_{\mathrm{odd}}$, and `OddGlobalCriticalConjecture`.

## Main declarations

- `Papers.arxiv_2603_28179.IsEndpointSupported`, `Papers.arxiv_2603_28179.endpointSplitConfig`,
  `Papers.arxiv_2603_28179.eq_endpointSplitConfig_of_ordered_isEndpointSupported`,
  `Papers.arxiv_2603_28179.pointEnergy_endpointSplitConfig`.
- `Papers.arxiv_2603_28179.oddInteriorConfig`, `Papers.arxiv_2603_28179.oddEndpointConfig`,
  `Papers.arxiv_2603_28179.oddCriticalExponent`,
  `Papers.arxiv_2603_28179.pointEnergy_oddInteriorConfig_sub_oddEndpointConfig`,
  `Papers.arxiv_2603_28179.pointEnergy_oddInteriorConfig_eq_iff`,
  `Papers.arxiv_2603_28179.pointEnergy_oddInteriorConfig_lt_iff`,
  `Papers.arxiv_2603_28179.pointEnergy_oddEndpointConfig_lt_iff`,
  `Papers.arxiv_2603_28179.sgn_oddBranchDiff_indep_of_m`.
- `Papers.arxiv_2603_28179.evenInteriorConfig`, `Papers.arxiv_2603_28179.evenEndpointConfig`,
  `Papers.arxiv_2603_28179.pointEnergy_evenInteriorConfig`,
  `Papers.arxiv_2603_28179.pointEnergy_evenEndpointConfig`,
  `Papers.arxiv_2603_28179.evenBranchDiff`.
- `Papers.arxiv_2603_28179.one_sub_mul_lt_expKernel`,
  `Papers.arxiv_2603_28179.sum_gapsOf_mul_pointEnergy_endpointSplitConfig`,
  `Papers.arxiv_2603_28179.isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le`,
  `Papers.arxiv_2603_28179.gaussian_minimizer_eq_balanced_endpointSplit`.
- `Papers.arxiv_2603_28179.endpointOptimalExponents`,
  `Papers.arxiv_2603_28179.globalCriticalExponent`,
  `Papers.arxiv_2603_28179.oddCriticalExponent_le_globalCriticalExponent`,
  `Papers.arxiv_2603_28179.globalCriticalExponent_three`,
  `Papers.arxiv_2603_28179.OddGlobalCriticalConjecture`.

## Source correspondence

Read against `main_emmerich_critical_transitions_arxiv.tex`
(`arXiv:2603.28179v2`):
- Section 5, opening (lines 246–252): `IsEndpointSupported`, `endpointSplitConfig`,
  `eq_endpointSplitConfig_of_ordered_isEndpointSupported`, `pointEnergy_endpointSplitConfig`.
- Section 5.1, Proposition 5.1, and Eq. (3) (lines 254–331): `oddInteriorConfig`,
  `oddEndpointConfig`, `pointEnergy_oddInteriorConfig`, `pointEnergy_oddEndpointConfig`,
  `oddCriticalExponent`, `pointEnergy_oddInteriorConfig_sub_oddEndpointConfig`,
  `pointEnergy_oddInteriorConfig_eq_iff`, `pointEnergy_oddInteriorConfig_lt_iff`,
  `pointEnergy_oddEndpointConfig_lt_iff`, `sgn_oddBranchDiff_indep_of_m`.
- Section 5.2, Eqs. (4)–(5) (lines 333–420) and Appendix A.2 (lines 753–786):
  `evenInteriorConfig`, `evenEndpointConfig`, `pointEnergy_evenInteriorConfig`,
  `pointEnergy_evenEndpointConfig`, `evenBranchDiff`, `evenBranchDiff_nonpos`,
  `evenBranchDiff_one_lt_zero`, `evenBranchDiff_eq_zero_of_exp_one_sub_one_le`.
- Section 7.3, Gaussian kernel $q = 2$ (lines 588–595): `one_sub_mul_lt_expKernel`,
  `sum_gapsOf_mul_pointEnergy_endpointSplitConfig`,
  `isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le`,
  `gaussian_minimizer_eq_balanced_endpointSplit`.
- Section 5 (line 250) and Appendix A.1, Conjecture A.1 (lines 737–751):
  `endpointOptimalExponents`, `globalCriticalExponent`, `one_le_globalCriticalExponent`,
  `globalCriticalExponent_le_exp_one_sub_one`, `oddCriticalExponent_le_globalCriticalExponent`,
  `globalCriticalExponent_three`, `OddGlobalCriticalConjecture`.
-/

public section

namespace Papers.arxiv_2603_28179

open Set Finset Filter

/-! ### 1. Endpoint-supported configurations and balanced splits -/

/-- Predicate asserting that every point of $x : \mathrm{Fin}\,k \to \mathbb{R}$ lies in
$\{0, 1\}$. -/
def IsEndpointSupported {k : ℕ} (x : Fin k → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- Unapplied definitional equality for `IsEndpointSupported`. -/
theorem isEndpointSupported_def {k : ℕ} :
    IsEndpointSupported (k := k) = fun x ↦ ∀ i, x i = 0 ∨ x i = 1 := (rfl)

@[simp]
theorem isEndpointSupported_iff {k : ℕ} {x : Fin k → ℝ} :
    IsEndpointSupported x ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

/-- Ordered $k$-point endpoint split placing the first $a$ coordinates at $0$ and the rest at
$1$. -/
def endpointSplitConfig (k a : ℕ) : Fin k → ℝ := fun i ↦ if i.1 < a then 0 else 1

/-- Unapplied definitional equality for `endpointSplitConfig`. -/
theorem endpointSplitConfig_def (k a : ℕ) :
    endpointSplitConfig k a = fun i ↦ if i.1 < a then 0 else 1 := (rfl)

@[simp]
theorem endpointSplitConfig_apply (k a : ℕ) (i : Fin k) :
    endpointSplitConfig k a i = if i.1 < a then 0 else 1 := (rfl)

/-- Every `endpointSplitConfig k a` belongs to `orderedUnitConfigs k`. -/
theorem endpointSplitConfig_mem_orderedUnitConfigs (k a : ℕ) :
    endpointSplitConfig k a ∈ orderedUnitConfigs k := by
  rw [mem_orderedUnitConfigs_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i.1 ≤ j.1 := hij
    simp only [endpointSplitConfig_apply]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [endpointSplitConfig_apply]; split_ifs <;> simp

/-- Every `endpointSplitConfig k a` is supported on `{0, 1}`. -/
theorem isEndpointSupported_endpointSplitConfig (k a : ℕ) :
    IsEndpointSupported (endpointSplitConfig k a) := by
  rw [isEndpointSupported_iff]; intro i; rw [endpointSplitConfig_apply]; split_ifs <;> simp

private lemma card_filter_val_lt {k a : ℕ} (ha : a ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ i.1 < a)).card = a := by
  refine (Finset.card_nbij (fun i : Fin k ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun n hn ↦ ?_).trans (Finset.card_range a)
  have hn' : n < a := Finset.mem_range.mp hn
  exact ⟨⟨n, lt_of_lt_of_le hn' ha⟩,
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩), rfl⟩

private lemma card_filter_val_ge {k a : ℕ} (ha : a ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ a ≤ i.1)).card = k - a := by
  refine (Finset.card_nbij (fun i : Fin k ↦ i.1 - a) ?_ ?_ ?_).trans (Finset.card_range (k - a))
  · intro i hi; have := (Finset.mem_filter.mp hi).2; have := i.isLt
    simp only [Finset.mem_coe, Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ h
    have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
    exact Fin.ext (by dsimp only at h; omega)
  · intro n hn; have hn' : n < k - a := Finset.mem_range.mp hn
    exact ⟨⟨a + n, by omega⟩,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩),
      by simp only; omega⟩

private lemma card_zero_filter_le {k : ℕ} (x : Fin k → ℝ) :
    (Finset.univ.filter (fun i : Fin k ↦ x i = 0)).card ≤ k :=
  (Finset.card_filter_le (Finset.univ : Finset (Fin k)) _).trans_eq (by simp)

/-- Every ordered configuration in $[0, 1]^k$ supported on $\{0, 1\}$ coincides with
`endpointSplitConfig k a`, where $a \le k$ is the multiplicity of $0$. -/
theorem eq_endpointSplitConfig_of_ordered_isEndpointSupported {k : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ orderedUnitConfigs k) (hend : IsEndpointSupported x) :
    x = endpointSplitConfig k (Finset.univ.filter (fun i : Fin k ↦ x i = 0)).card := by
  obtain ⟨hmono, hIcc⟩ := mem_orderedUnitConfigs_iff.mp hx
  rw [isEndpointSupported_iff] at hend
  set S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ x i = 0)
  set T : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.1 < S.card)
  have hsub : T ⊆ S := fun i hi ↦ by
    by_contra hiS
    have hS_sub : S ⊆ Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1) := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hji
      have hxi_le : x i ≤ 0 :=
        (hmono (Fin.mk_le_mk.mpr (not_lt.mp hji))).trans_eq (Finset.mem_filter.mp hj).2
      exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hxi_le (hIcc i).1⟩)
    exact (not_lt_of_ge ((Finset.card_le_card hS_sub).trans_eq (card_filter_val_lt i.isLt.le)))
      (Finset.mem_filter.mp hi).2
  have hTS : T = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_filter_val_lt (card_zero_filter_le x)])
  ext i; rw [endpointSplitConfig_apply]; split_ifs with hlt
  · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rw [hTS] at hiT; exact (Finset.mem_filter.mp hiT).2
  · have hiS : i ∉ S := by rw [← hTS]; exact fun h ↦ hlt (Finset.mem_filter.mp h).2
    exact (hend i).resolve_left fun h0 ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)

private lemma choose_two_cast_real (k : ℕ) :
    ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma double_sum_expKernel_eq {k : ℕ} {q : ℝ} (hq : 0 < q) (x : Fin k → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, expKernel q |x j - x i|) = 2 * pointEnergy k q x + (k : ℝ) := by
  have hsplit : ∀ i : Fin k, (∑ j : Fin k, expKernel q |x j - x i|) =
      (∑ j ∈ Finset.Iio i, expKernel q |x j - x i|) + 1 +
        ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i| := fun i ↦ by
    have huniv : (Finset.univ : Finset (Fin k)) = insert i (Finset.Iio i ∪ Finset.Ioi i) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (lt_trans (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)).false
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_union hdisj, sub_self, abs_zero,
      expKernel_zero hq]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin k, ∑ j ∈ Finset.Iio i, expKernel q |x j - x i|) = pointEnergy k q x := by
    rw [pointEnergy_apply]
    have h1 : (∑ i : Fin k, ∑ j ∈ Finset.Iio i, expKernel q |x j - x i|) =
        ∑ i : Fin k, ∑ j : Fin k, if j < i then expKernel q |x j - x i| else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    have h2 : (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i|) =
        ∑ j : Fin k, ∑ i : Fin k, if j < i then expKernel q |x i - x j| else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [h1, h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]
  rw [hswap, ← pointEnergy_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

private lemma expKernel_endpointSplitConfig_sub {k : ℕ} (a : ℕ) {q : ℝ} (hq : 0 < q)
    {i j : Fin k} (hij : i < j) :
    expKernel q (endpointSplitConfig k a j - endpointSplitConfig k a i) =
      1 - (1 - Real.exp (-1)) * if i.1 < a ∧ a ≤ j.1 then 1 else 0 := by
  have hij' : i.1 < j.1 := hij
  rw [endpointSplitConfig_apply, endpointSplitConfig_apply]
  by_cases hi : i.1 < a
  · by_cases hj : j.1 < a
    · simp [hi, hj, not_le.mpr hj, Real.zero_rpow hq.ne']
    · simp [hi, hj, not_lt.mp hj]
  · simp [hi, show ¬ j.1 < a by omega, Real.zero_rpow hq.ne']

private lemma sum_Ioi_one (k : ℕ) :
    (∑ i : Fin k, ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) = (k.choose 2 : ℝ) := by
  have h := double_sum_expKernel_eq zero_lt_one (fun _ : Fin k ↦ (0 : ℝ))
  have hlhs : (∑ i : Fin k, ∑ j : Fin k, expKernel 1 |(0 : ℝ) - 0|) = (k : ℝ) * (k : ℝ) := by
    simp [Real.zero_rpow one_ne_zero]
  have hrhs : pointEnergy k 1 (fun _ : Fin k ↦ (0 : ℝ)) =
      ∑ i : Fin k, ∑ _j ∈ Finset.Ioi i, (1 : ℝ) := by
    rw [pointEnergy_apply]; simp [Real.zero_rpow one_ne_zero]
  rw [hlhs, hrhs] at h; rw [choose_two_cast_real]; linarith

/-- Exact energy of an ordered $\{0, 1\}$-split with $a \le k$ points at $0$ and $k - a$ points
at $1$: independent of $q > 0$, it equals $\binom{k}{2} - a(k - a)(1 - e^{-1})$. -/
theorem pointEnergy_endpointSplitConfig {k a : ℕ} (ha : a ≤ k) {q : ℝ} (hq : 0 < q) :
    pointEnergy k q (endpointSplitConfig k a) =
      (k.choose 2 : ℝ) - (a : ℝ) * ((k - a : ℕ) : ℝ) * (1 - Real.exp (-1)) := by
  have hmono := (mem_orderedUnitConfigs_iff.mp (endpointSplitConfig_mem_orderedUnitConfigs k a)).1
  rw [pointEnergy_of_monotone hmono]
  have hcongr : (∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        expKernel q (endpointSplitConfig k a j - endpointSplitConfig k a i)) =
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        (1 - (1 - Real.exp (-1)) * if i.1 < a ∧ a ≤ j.1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      expKernel_endpointSplitConfig_sub a hq (Finset.mem_Ioi.mp hj)
  rw [hcongr]; simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [sum_Ioi_one]
  have hinner : ∀ i : Fin k, (∑ j ∈ Finset.Ioi i, if i.1 < a ∧ a ≤ j.1 then (1 : ℝ) else 0) =
      if i.1 < a then ((k - a : ℕ) : ℝ) else 0 := fun i ↦ by
    by_cases hi : i.1 < a
    · simp only [hi, ↓reduceIte, true_and]; rw [← Finset.sum_filter]
      have hfilt : (Finset.Ioi i).filter (fun j : Fin k ↦ a ≤ j.1) =
          Finset.univ.filter (fun j : Fin k ↦ a ≤ j.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      rw [hfilt, Finset.sum_const, card_filter_val_ge ha, nsmul_eq_mul, mul_one]
    · simp [hi]
  simp_rw [hinner]; rw [← Finset.sum_filter, Finset.sum_const, card_filter_val_lt ha, nsmul_eq_mul]
  ring

private lemma one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) := by
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

private lemma pointEnergy_endpointSplitConfig_indep_q {k : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ orderedUnitConfigs k) (hend : IsEndpointSupported x) {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) : pointEnergy k q₁ x = pointEnergy k q₂ x := by
  have ha := card_zero_filter_le x
  rw [eq_endpointSplitConfig_of_ordered_isEndpointSupported hx hend,
    pointEnergy_endpointSplitConfig ha hq₁, pointEnergy_endpointSplitConfig ha hq₂]

private lemma expKernel_mono_q {q₁ q₂ d : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hle : q₁ ≤ q₂)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) : expKernel q₁ d ≤ expKernel q₂ d := by
  rcases eq_or_lt_of_le hd.1 with rfl | hd0
  · rw [expKernel_zero hq₁, expKernel_zero hq₂]
  · rcases eq_or_lt_of_le hd.2 with rfl | hd1
    · rw [expKernel_one, expKernel_one]
    · exact (strictMonoOn_expKernel_q hd0 hd1).monotoneOn hq₁ hq₂ hle

/-! ### 2. Odd $k = 2m + 1$: universal branch crossing -/

/-- Symmetric odd configuration $(0^{(m)}, \tfrac{1}{2}, 1^{(m)})$ with $m$ points at $0$, one
interior point at $\tfrac{1}{2}$, and $m$ points at $1$. -/
noncomputable def oddInteriorConfig (m : ℕ) : Fin (2 * m + 1) → ℝ :=
  fun i ↦ if i.1 < m then 0 else if i.1 = m then 1 / 2 else 1

/-- Unapplied definitional equality for `oddInteriorConfig`. -/
theorem oddInteriorConfig_def (m : ℕ) :
    oddInteriorConfig m = fun i ↦ if i.1 < m then 0 else if i.1 = m then 1 / 2 else 1 := (rfl)

@[simp]
theorem oddInteriorConfig_apply (m : ℕ) (i : Fin (2 * m + 1)) :
    oddInteriorConfig m i = if i.1 < m then 0 else if i.1 = m then 1 / 2 else 1 := (rfl)

/-- Balanced endpoint-supported odd configuration $(0^{(m)}, 1^{(m+1)})$. -/
def oddEndpointConfig (m : ℕ) : Fin (2 * m + 1) → ℝ := endpointSplitConfig (2 * m + 1) m

/-- Unapplied definitional equality for `oddEndpointConfig`. -/
theorem oddEndpointConfig_def (m : ℕ) :
    oddEndpointConfig m = endpointSplitConfig (2 * m + 1) m := (rfl)

@[simp]
theorem oddEndpointConfig_apply (m : ℕ) (i : Fin (2 * m + 1)) :
    oddEndpointConfig m i = if i.1 < m then 0 else 1 := (rfl)

/-- Every `oddInteriorConfig m` belongs to `orderedUnitConfigs (2 * m + 1)`. -/
theorem oddInteriorConfig_mem_orderedUnitConfigs (m : ℕ) :
    oddInteriorConfig m ∈ orderedUnitConfigs (2 * m + 1) := by
  rw [mem_orderedUnitConfigs_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i.1 ≤ j.1 := hij
    simp only [oddInteriorConfig_apply]; split_ifs <;> first | omega | norm_num
  · simp only [oddInteriorConfig_apply]; split_ifs <;> constructor <;> norm_num

/-- Every `oddEndpointConfig m` belongs to `orderedUnitConfigs (2 * m + 1)`. -/
theorem oddEndpointConfig_mem_orderedUnitConfigs (m : ℕ) :
    oddEndpointConfig m ∈ orderedUnitConfigs (2 * m + 1) := by
  rw [oddEndpointConfig_def]; exact endpointSplitConfig_mem_orderedUnitConfigs (2 * m + 1) m

/-- Every `oddEndpointConfig m` is supported on `{0, 1}`. -/
theorem isEndpointSupported_oddEndpointConfig (m : ℕ) :
    IsEndpointSupported (oddEndpointConfig m) := by
  rw [oddEndpointConfig_def]; exact isEndpointSupported_endpointSplitConfig (2 * m + 1) m

/-- Midpoint reflection sends `oddEndpointConfig m` to the reflected balanced split
`endpointSplitConfig (2 * m + 1) (m + 1)`. -/
theorem reversePointConfig_oddEndpointConfig (m : ℕ) :
    reversePointConfig (oddEndpointConfig m) = endpointSplitConfig (2 * m + 1) (m + 1) := by
  ext i
  rw [reversePointConfig_apply, oddEndpointConfig_apply, endpointSplitConfig_apply, Fin.val_rev]
  have hi : i.1 < 2 * m + 1 := i.isLt
  split_ifs <;> first | omega | norm_num

private lemma double_sum_block {α : Type*} (A B : Finset α) (x : α → ℝ) (c₁ c₂ : ℝ)
    (hA : ∀ i ∈ A, x i = c₁) (hB : ∀ j ∈ B, x j = c₂) (q : ℝ) :
    (∑ i ∈ A, ∑ j ∈ B, expKernel q |x j - x i|) =
      (A.card : ℝ) * (B.card : ℝ) * expKernel q |c₂ - c₁| := by
  have hcongr : (∑ i ∈ A, ∑ j ∈ B, expKernel q |x j - x i|) =
      ∑ _i ∈ A, ∑ _j ∈ B, expKernel q |c₂ - c₁| :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by rw [hA i hi, hB j hj]
  rw [hcongr]; simp only [Finset.sum_const, nsmul_eq_mul]; ring

private lemma expKernel_abs_self {q : ℝ} (hq : 0 < q) (c : ℝ) :
    expKernel q |c - c| = 1 := by rw [sub_self, abs_zero, expKernel_zero hq]

private lemma expKernel_abs_pair (q : ℝ) {a b : ℝ} (h : b ≤ a) :
    expKernel q |a - b| = Real.exp (-((a - b) ^ q)) ∧
      expKernel q |b - a| = Real.exp (-((a - b) ^ q)) := by
  have h1 : expKernel q |a - b| = Real.exp (-((a - b) ^ q)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr h), expKernel_apply]
  exact ⟨h1, by rw [abs_sub_comm, h1]⟩

private lemma half_rpow_eq_two_rpow_neg (q : ℝ) : (1 / 2 : ℝ) ^ q = (2 : ℝ) ^ (-q) := by
  rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]

/-- Closed-form energy of `oddInteriorConfig m`:
$E_{\mathrm{odd,int}}(q) = m(m - 1) + m^2 e^{-1} + 2m e^{-2^{-q}}$ for $q > 0$. -/
theorem pointEnergy_oddInteriorConfig (m : ℕ) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m + 1) q (oddInteriorConfig m) =
      (m : ℝ) * ((m : ℝ) - 1) + (m : ℝ) ^ 2 * Real.exp (-1) +
        2 * (m : ℝ) * Real.exp (-((2 : ℝ) ^ (-q))) := by
  set x := oddInteriorConfig m
  let i₀ : Fin (2 * m + 1) := ⟨m, by omega⟩
  let L : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i ↦ i.1 < m)
  let M : Finset (Fin (2 * m + 1)) := {i₀}
  let R : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i ↦ m + 1 ≤ i.1)
  have hLM : Disjoint L M := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [L, M, i₀, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at h1 h2; omega
  have hMR : Disjoint M R := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [M, R, i₀, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at h1 h2; omega
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [L, R, Finset.mem_filter] at h1 h2; omega
  have hL_MR : Disjoint L (M ∪ R) := Finset.disjoint_union_right.mpr ⟨hLM, hLR⟩
  have huniv : (Finset.univ : Finset (Fin (2 * m + 1))) = L ∪ (M ∪ R) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      Fin.ext_iff, true_and, true_iff, L, M, R, i₀]; omega
  have hcardL : L.card = m := card_filter_val_lt (by omega)
  have hcardM : M.card = 1 := Finset.card_singleton i₀
  have hcardR : R.card = m := by
    rw [show R.card = 2 * m + 1 - (m + 1) from card_filter_val_ge (by omega)]; omega
  have hxL : ∀ i ∈ L, x i = 0 := fun i hi ↦ by simp [x, (Finset.mem_filter.mp hi).2]
  have hxM : ∀ i ∈ M, x i = 1 / 2 := fun i hi ↦ by simp [x, i₀, Finset.mem_singleton.mp hi]
  have hxR : ∀ i ∈ R, x i = 1 := fun i hi ↦ by
    have hge := (Finset.mem_filter.mp hi).2
    simp [x, show ¬ i.1 < m by omega, show i.1 ≠ m by omega]
  have hdouble := double_sum_expKernel_eq hq x
  rw [huniv] at hdouble
  simp only [Finset.sum_union hL_MR, Finset.sum_union hMR, Finset.sum_add_distrib] at hdouble
  rw [double_sum_block L L x 0 0 hxL hxL q, double_sum_block L M x 0 (1 / 2) hxL hxM q,
    double_sum_block L R x 0 1 hxL hxR q, double_sum_block M L x (1 / 2) 0 hxM hxL q,
    double_sum_block M M x (1 / 2) (1 / 2) hxM hxM q,
    double_sum_block M R x (1 / 2) 1 hxM hxR q, double_sum_block R L x 1 0 hxR hxL q,
    double_sum_block R M x 1 (1 / 2) hxR hxM q, double_sum_block R R x 1 1 hxR hxR q,
    hcardL, hcardM, hcardR] at hdouble
  obtain ⟨h12a, h12b⟩ := expKernel_abs_pair q (a := (1 / 2 : ℝ)) (b := 0) (by norm_num)
  obtain ⟨h12c, h12d⟩ := expKernel_abs_pair q (a := (1 : ℝ)) (b := 1 / 2) (by norm_num)
  obtain ⟨h1a, h1b⟩ := expKernel_abs_pair q (a := (1 : ℝ)) (b := 0) zero_le_one
  rw [expKernel_abs_self hq 0, expKernel_abs_self hq (1 / 2), expKernel_abs_self hq 1,
    h12a, h12b, h12c, h12d, h1a, h1b] at hdouble
  simp only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, half_rpow_eq_two_rpow_neg,
    Real.one_rpow] at hdouble
  push_cast at hdouble; linarith

/-- Closed-form energy of `oddEndpointConfig m`:
$E_{\mathrm{odd,end}}(q) = m^2 + m(m + 1) e^{-1}$ for $q > 0$. -/
theorem pointEnergy_oddEndpointConfig (m : ℕ) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m + 1) q (oddEndpointConfig m) =
      (m : ℝ) ^ 2 + (m : ℝ) * ((m : ℝ) + 1) * Real.exp (-1) := by
  rw [oddEndpointConfig_def, pointEnergy_endpointSplitConfig (by omega) hq, choose_two_cast_real,
    show 2 * m + 1 - m = m + 1 by omega]
  push_cast; ring

/-- Universal odd critical exponent
$q_{\mathrm{odd}} = \log(1 / [-\log((1 + e^{-1}) / 2)]) / \log 2$. -/
noncomputable def oddCriticalExponent : ℝ :=
  Real.log (1 / (-Real.log ((1 + Real.exp (-1)) / 2))) / Real.log 2

/-- Unapplied definitional equality for `oddCriticalExponent`. -/
theorem oddCriticalExponent_def :
    oddCriticalExponent = Real.log (1 / (-Real.log ((1 + Real.exp (-1)) / 2))) / Real.log 2 :=
  (rfl)

private lemma neg_log_half_one_add_exp_neg_one_pos :
    0 < -Real.log ((1 + Real.exp (-1)) / 2) := by
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

/-- Defining crossing equation $2 e^{-2^{-q_{\mathrm{odd}}}} = 1 + e^{-1}$ satisfied by
`oddCriticalExponent`. -/
theorem two_mul_exp_neg_two_rpow_eq_at_oddCriticalExponent :
    2 * Real.exp (-((2 : ℝ) ^ (-oddCriticalExponent))) = 1 + Real.exp (-1) := by
  set u : ℝ := (1 + Real.exp (-1)) / 2
  have hu_pos : 0 < u := by dsimp [u]; linarith [Real.exp_pos (-1)]
  have hL_pos : 0 < -Real.log u := neg_log_half_one_add_exp_neg_one_pos
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hrpow : (2 : ℝ) ^ (-oddCriticalExponent) = -Real.log u := by
    rw [oddCriticalExponent_def, one_div, Real.log_inv, Real.rpow_def_of_pos zero_lt_two,
      show Real.log 2 * -(-Real.log (-Real.log u) / Real.log 2) = Real.log (-Real.log u) by
        field_simp, Real.exp_log hL_pos]
  rw [hrpow, neg_neg, Real.exp_log hu_pos]; dsimp [u]; ring

private lemma strictMono_two_mul_exp_neg_two_rpow :
    StrictMono (fun q : ℝ ↦ 2 * Real.exp (-((2 : ℝ) ^ (-q)))) := fun _ _ hlt ↦ by
  dsimp only
  have hrpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hlt)
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hrpow)]

/-- The universal odd critical exponent strictly exceeds $1$. -/
theorem one_lt_oddCriticalExponent : 1 < oddCriticalExponent := by
  rw [← strictMono_two_mul_exp_neg_two_rpow.lt_iff_lt,
    two_mul_exp_neg_two_rpow_eq_at_oddCriticalExponent,
    show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]
  have hexp_sq : (Real.exp (-1 / 2)) ^ 2 = Real.exp (-1) := by rw [sq, ← Real.exp_add]; norm_num
  have hlt1 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith [sq_pos_of_pos (show 0 < 1 - Real.exp (-1 / 2) by linarith)]

/-! ### 3. Calculus helpers for the kernel derivative and chord inequality -/

private noncomputable def kernelSlopeAux (q u : ℝ) : ℝ := u ^ (q - 1) * Real.exp (-(u ^ q))

private lemma continuousOn_kernelSlopeAux {q : ℝ} (hq : 1 < q) :
    ContinuousOn (kernelSlopeAux q) (Set.Ici 0) :=
  ((Real.continuous_rpow_const (by linarith)).mul
    (Real.continuous_exp.comp (Real.continuous_rpow_const (by linarith)).neg)).continuousOn

private lemma hasDerivAt_exp_neg_rpow {q u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x ↦ Real.exp (-(x ^ q))) (-q * kernelSlopeAux q u) u :=
  ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).neg).exp.congr_deriv
    (by simp [kernelSlopeAux]; ring)

private lemma hasDerivAt_kernelSlopeAux {q u : ℝ} (hu : 0 < u) :
    HasDerivAt (kernelSlopeAux q)
      (u ^ (q - 2) * Real.exp (-(u ^ q)) * ((q - 1) - q * u ^ q)) u := by
  have hprod : HasDerivAt (kernelSlopeAux q)
      ((q - 1) * u ^ (q - 1 - 1) * Real.exp (-(u ^ q)) +
        u ^ (q - 1) * (Real.exp (-(u ^ q)) * -(q * u ^ (q - 1)))) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).mul
      (((Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).neg).exp)
  refine hprod.congr_deriv ?_
  have hpow1 : u ^ (q - 1 - 1) = u ^ (q - 2) := by congr 1; ring
  have hpow2 : u ^ (q - 1) * u ^ (q - 1) = u ^ (q - 2) * u ^ q := by
    rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
  rw [hpow1]
  calc
    (q - 1) * u ^ (q - 2) * Real.exp (-(u ^ q)) +
        u ^ (q - 1) * (Real.exp (-(u ^ q)) * -(q * u ^ (q - 1))) =
      (q - 1) * u ^ (q - 2) * Real.exp (-(u ^ q)) -
        q * (u ^ (q - 1) * u ^ (q - 1)) * Real.exp (-(u ^ q)) := by ring
    _ = u ^ (q - 2) * Real.exp (-(u ^ q)) * ((q - 1) - q * u ^ q) := by rw [hpow2]; ring

private lemma strictMonoOn_kernelSlopeAux {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (kernelSlopeAux q) (Set.Icc 0 (((q - 1) / q) ^ (1 / q))) := by
  set dStar : ℝ := ((q - 1) / q) ^ (1 / q)
  have hq0 : 0 < q := by linarith
  have hdiv_pos : 0 < (q - 1) / q := div_pos (by linarith) hq0
  have hdStar_pow : dStar ^ q = (q - 1) / q := by
    dsimp [dStar]; rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 dStar)
    ((continuousOn_kernelSlopeAux hq).mono fun _ hx ↦ hx.1) fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_kernelSlopeAux hu.1).deriv]
  have hu_pow : u ^ q < (q - 1) / q := by
    rw [← hdStar_pow]; exact Real.rpow_lt_rpow hu.1.le hu.2 hq0
  have hqu : q * u ^ q < q - 1 := (lt_div_iff₀' hq0).mp hu_pow
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hu.1 _) (Real.exp_pos _)) (by linarith)

private lemma strictAntiOn_kernelSlopeAux {q : ℝ} (hq : 1 < q) :
    StrictAntiOn (kernelSlopeAux q) (Set.Icc (((q - 1) / q) ^ (1 / q)) 1) := by
  set dStar : ℝ := ((q - 1) / q) ^ (1 / q)
  have hq0 : 0 < q := by linarith
  have hdiv_pos : 0 < (q - 1) / q := div_pos (by linarith) hq0
  have hdStar_pos : 0 < dStar := Real.rpow_pos_of_pos hdiv_pos _
  have hdStar_pow : dStar ^ q = (q - 1) / q := by
    dsimp [dStar]; rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
  refine strictAntiOn_of_deriv_neg (convex_Icc dStar 1)
    ((continuousOn_kernelSlopeAux hq).mono fun _ hx ↦ hdStar_pos.le.trans hx.1) fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have hu_pos : 0 < u := hdStar_pos.trans hu.1
  rw [(hasDerivAt_kernelSlopeAux hu_pos).deriv]
  have hu_pow : (q - 1) / q < u ^ q := by
    rw [← hdStar_pow]; exact Real.rpow_lt_rpow hdStar_pos.le hu.1 hq0
  have hqu : q - 1 < q * u ^ q := (div_lt_iff₀' hq0).mp hu_pow
  exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.exp_pos _))
    (by linarith)

/-- Sharp strict chord inequality: for every $q \ge e - 1$ and $d \in (0, 1)$,
$1 - (1 - e^{-1}) d < \exp(-d^q)$. -/
theorem one_sub_mul_lt_expKernel {q d : ℝ} (hq : Real.exp 1 - 1 ≤ q)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) : 1 - (1 - Real.exp (-1)) * d < expKernel q d := by
  set q₀ : ℝ := Real.exp 1 - 1
  have hq₀_gt_one : 1 < q₀ := by dsimp [q₀]; linarith [Real.exp_one_gt_two]
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀_gt_one
  suffices h0 : 1 - (1 - Real.exp (-1)) * d < expKernel q₀ d by
    rcases eq_or_lt_of_le hq with rfl | hlt
    · exact h0
    · exact h0.trans (strictMonoOn_expKernel_q hd.1 hd.2 hq₀_pos (hq₀_pos.trans hlt) hlt)
  rw [expKernel_apply]
  set c : ℝ := 1 - Real.exp (-1)
  have hc_eq : q₀ * kernelSlopeAux q₀ 1 = c := by
    dsimp [q₀, c, kernelSlopeAux]
    rw [Real.one_rpow, Real.one_rpow, one_mul, sub_mul, one_mul, ← Real.exp_add]; norm_num
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ q₀)) - (1 - c * x)
  suffices hφ_pos : 0 < φ d by dsimp [φ, c] at hφ_pos; linarith
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (Real.continuous_rpow_const hq₀_pos.le).neg).sub
      (continuous_const.sub (continuous_const.mul continuous_id))
  have hφ_deriv : ∀ u > 0, HasDerivAt φ (q₀ * (kernelSlopeAux q₀ 1 - kernelSlopeAux q₀ u)) u := by
    intro u hu
    have h2 : HasDerivAt (fun x ↦ 1 - c * x) (-c) u := by
      simpa using ((hasDerivAt_id u).const_mul c).const_sub 1
    exact ((hasDerivAt_exp_neg_rpow (q := q₀) hu).sub h2 : HasDerivAt φ _ u).congr_deriv
      (by rw [← hc_eq]; ring)
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [Real.zero_rpow hq₀_pos.ne']; simp
  have hφ1 : φ 1 = 0 := by dsimp [φ, c]; simp
  set dStar : ℝ := ((q₀ - 1) / q₀) ^ (1 / q₀)
  have hdiv_pos : 0 < (q₀ - 1) / q₀ := div_pos (by linarith) hq₀_pos
  have hdStar_pos : 0 < dStar := Real.rpow_pos_of_pos hdiv_pos _
  have hdStar_lt : dStar < 1 :=
    Real.rpow_lt_one hdiv_pos.le ((div_lt_one hq₀_pos).mpr (by linarith)) (one_div_pos.mpr hq₀_pos)
  have hφ_anti_right : StrictAntiOn φ (Set.Icc dStar 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc dStar 1) hφ_cont.continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu; rw [(hφ_deriv u (hdStar_pos.trans hu.1)).deriv]
    exact mul_neg_of_pos_of_neg hq₀_pos (sub_neg.mpr
      (strictAntiOn_kernelSlopeAux hq₀_gt_one ⟨hu.1.le, hu.2.le⟩ ⟨hdStar_lt.le, le_rfl⟩ hu.2))
  have hφ_dStar_pos : 0 < φ dStar := by
    rw [← hφ1]; exact hφ_anti_right ⟨le_rfl, hdStar_lt.le⟩ ⟨hdStar_lt.le, le_rfl⟩ hdStar_lt
  by_cases hd_ge : dStar ≤ d
  · rw [← hφ1]; exact hφ_anti_right ⟨hd_ge, hd.2.le⟩ ⟨hdStar_lt.le, le_rfl⟩ hd.2
  · push Not at hd_ge
    have hψ0 : kernelSlopeAux q₀ 0 = 0 := by
      dsimp [kernelSlopeAux]; rw [Real.zero_rpow (by linarith : q₀ - 1 ≠ 0), zero_mul]
    have hψ1_pos : 0 < kernelSlopeAux q₀ 1 := by dsimp [kernelSlopeAux]; simp [Real.exp_pos]
    have hψ1_lt_dStar :=
      strictAntiOn_kernelSlopeAux hq₀_gt_one ⟨le_rfl, hdStar_lt.le⟩ ⟨hdStar_lt.le, le_rfl⟩ hdStar_lt
    obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ :=
      intermediate_value_Icc hdStar_pos.le
        ((continuousOn_kernelSlopeAux hq₀_gt_one).mono fun _ hx ↦ hx.1)
        ⟨hψ0.trans_le hψ1_pos.le, hψ1_lt_dStar.le⟩
    have hd₀_pos : 0 < d₀ :=
      lt_of_le_of_ne hd₀_mem.1 fun h0 ↦ by rw [← h0, hψ0] at hd₀_eq; linarith
    have hd₀_lt : d₀ < dStar :=
      lt_of_le_of_ne hd₀_mem.2 fun hd_eq ↦ by rw [hd_eq] at hd₀_eq; linarith
    have hφ_mono_left : StrictMonoOn φ (Set.Icc 0 d₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 d₀) hφ_cont.continuousOn fun u hu ↦ ?_
      rw [interior_Icc] at hu; rw [(hφ_deriv u hu.1).deriv]
      have hψ_lt :=
        strictMonoOn_kernelSlopeAux hq₀_gt_one ⟨hu.1.le, hu.2.le.trans hd₀_lt.le⟩ hd₀_mem hu.2
      rw [hd₀_eq] at hψ_lt; exact mul_pos hq₀_pos (sub_pos.mpr hψ_lt)
    have hφ_anti_mid : StrictAntiOn φ (Set.Icc d₀ dStar) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc d₀ dStar) hφ_cont.continuousOn fun u hu ↦ ?_
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := hd₀_pos.trans hu.1
      rw [(hφ_deriv u hu_pos).deriv]
      have hψ_gt := strictMonoOn_kernelSlopeAux hq₀_gt_one hd₀_mem ⟨hu_pos.le, hu.2.le⟩ hu.1
      rw [hd₀_eq] at hψ_gt; exact mul_neg_of_pos_of_neg hq₀_pos (sub_neg.mpr hψ_gt)
    by_cases hd_le₀ : d ≤ d₀
    · rw [← hφ0]; exact hφ_mono_left ⟨le_rfl, hd₀_pos.le⟩ ⟨hd.1.le, hd_le₀⟩ hd.1
    · push Not at hd_le₀
      exact hφ_dStar_pos.trans (hφ_anti_mid ⟨hd_le₀.le, hd_ge.le⟩ ⟨hd₀_lt.le, le_rfl⟩ hd_ge)

private lemma one_sub_mul_le_expKernel {q d : ℝ} (hq : Real.exp 1 - 1 ≤ q)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) : 1 - (1 - Real.exp (-1)) * d ≤ expKernel q d := by
  have hq_pos : 0 < q := by linarith [Real.exp_one_gt_two]
  rcases eq_or_lt_of_le hd.1 with rfl | hd0
  · rw [expKernel_zero hq_pos]; ring_nf; exact le_rfl
  · rcases eq_or_lt_of_le hd.2 with rfl | hd1
    · rw [expKernel_one]; ring_nf; exact le_rfl
    · exact (one_sub_mul_lt_expKernel hq ⟨hd0, hd1⟩).le

/-- The universal odd critical exponent is strictly bounded above by $e - 1$. -/
theorem oddCriticalExponent_lt_exp_one_sub_one : oddCriticalExponent < Real.exp 1 - 1 := by
  rw [← strictMono_two_mul_exp_neg_two_rpow.lt_iff_lt,
    two_mul_exp_neg_two_rpow_eq_at_oddCriticalExponent]
  have hchord :=
    one_sub_mul_lt_expKernel (q := Real.exp 1 - 1) (d := 1 / 2) le_rfl ⟨by norm_num, by norm_num⟩
  rw [expKernel_apply, half_rpow_eq_two_rpow_neg] at hchord; linarith

/-- The universal odd critical exponent satisfies $q_{\mathrm{odd}} < 2$. -/
theorem oddCriticalExponent_lt_two : oddCriticalExponent < 2 := by
  linarith [oddCriticalExponent_lt_exp_one_sub_one, Real.exp_one_lt_three]

/-! ### 4. Odd branch difference and universal crossing theorems -/

/-- Exact odd branch-energy difference
$E_{\mathrm{odd,int}}(q) - E_{\mathrm{odd,end}}(q) = m (2 e^{-2^{-q}} - (1 + e^{-1}))$ for
$q > 0$. -/
theorem pointEnergy_oddInteriorConfig_sub_oddEndpointConfig (m : ℕ) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m + 1) q (oddInteriorConfig m) -
        pointEnergy (2 * m + 1) q (oddEndpointConfig m) =
      (m : ℝ) * (2 * Real.exp (-((2 : ℝ) ^ (-q))) - (1 + Real.exp (-1))) := by
  rw [pointEnergy_oddInteriorConfig m hq, pointEnergy_oddEndpointConfig m hq]; ring

/-- For every $m \ge 1$ and $q > 0$, the one-midpoint odd branch and the balanced endpoint-only
branch have equal energy if and only if $q = q_{\mathrm{odd}}$. -/
theorem pointEnergy_oddInteriorConfig_eq_iff {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m + 1) q (oddInteriorConfig m) =
        pointEnergy (2 * m + 1) q (oddEndpointConfig m) ↔ q = oddCriticalExponent := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [← sub_eq_zero, pointEnergy_oddInteriorConfig_sub_oddEndpointConfig m hq, mul_eq_zero,
    or_iff_right hm_pos.ne', sub_eq_zero, ← two_mul_exp_neg_two_rpow_eq_at_oddCriticalExponent]
  exact strictMono_two_mul_exp_neg_two_rpow.injective.eq_iff

/-- For every $m \ge 1$ and $q > 0$, the one-midpoint odd branch has strictly lower energy than
the balanced endpoint-only branch if and only if $q < q_{\mathrm{odd}}$. -/
theorem pointEnergy_oddInteriorConfig_lt_iff {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m + 1) q (oddInteriorConfig m) <
        pointEnergy (2 * m + 1) q (oddEndpointConfig m) ↔ q < oddCriticalExponent := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_neg : ∀ z : ℝ, (m : ℝ) * z < 0 ↔ z < 0 :=
    fun z ↦ ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hm_pos h⟩
  rw [← sub_neg, pointEnergy_oddInteriorConfig_sub_oddEndpointConfig m hq, hm_neg, sub_neg,
    ← two_mul_exp_neg_two_rpow_eq_at_oddCriticalExponent,
    strictMono_two_mul_exp_neg_two_rpow.lt_iff_lt]

/-- For every $m \ge 1$ and $q > 0$, the balanced endpoint-only branch has strictly lower energy
than the one-midpoint odd branch if and only if $q_{\mathrm{odd}} < q$. -/
theorem pointEnergy_oddEndpointConfig_lt_iff {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m + 1) q (oddEndpointConfig m) <
        pointEnergy (2 * m + 1) q (oddInteriorConfig m) ↔ oddCriticalExponent < q := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_pos_iff : ∀ z : ℝ, 0 < (m : ℝ) * z ↔ 0 < z :=
    fun z ↦ ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hm_pos h⟩
  rw [← sub_pos, pointEnergy_oddInteriorConfig_sub_oddEndpointConfig m hq, hm_pos_iff, sub_pos,
    ← two_mul_exp_neg_two_rpow_eq_at_oddCriticalExponent,
    strictMono_two_mul_exp_neg_two_rpow.lt_iff_lt]

/-- For every $m \ge 1$ and $q > 0$, the sign of the odd branch difference
$E_{\mathrm{odd,int}}(q) - E_{\mathrm{odd,end}}(q)$ is independent of $m$. -/
theorem sgn_oddBranchDiff_indep_of_m {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q) :
    Real.sign (pointEnergy (2 * m + 1) q (oddInteriorConfig m) -
        pointEnergy (2 * m + 1) q (oddEndpointConfig m)) =
      Real.sign (2 * Real.exp (-((2 : ℝ) ^ (-q))) - (1 + Real.exp (-1))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [pointEnergy_oddInteriorConfig_sub_oddEndpointConfig m hq]
  set d := 2 * Real.exp (-((2 : ℝ) ^ (-q))) - (1 + Real.exp (-1))
  rcases lt_trichotomy d 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hm_pos hneg), Real.sign_of_neg hneg]
  · rw [hzero, mul_zero]
  · rw [Real.sign_of_pos (mul_pos hm_pos hpos), Real.sign_of_pos hpos]

/-! ### 5. Even $k = 2m$: symmetric two-interior-point branch -/

/-- Symmetric even configuration $(0^{(m-1)}, a, 1 - a, 1^{(m-1)})$ with two interior points at
$a$ and $1 - a$. -/
def evenInteriorConfig (m : ℕ) (a : ℝ) : Fin (2 * m) → ℝ :=
  fun i ↦ if i.1 + 1 < m then 0 else if i.1 + 1 = m then a else if i.1 = m then 1 - a else 1

/-- Unapplied definitional equality for `evenInteriorConfig`. -/
theorem evenInteriorConfig_def (m : ℕ) (a : ℝ) :
    evenInteriorConfig m a =
      fun i ↦ if i.1 + 1 < m then 0 else if i.1 + 1 = m then a else if i.1 = m then 1 - a else 1 :=
  (rfl)

@[simp]
theorem evenInteriorConfig_apply (m : ℕ) (a : ℝ) (i : Fin (2 * m)) :
    evenInteriorConfig m a i =
      if i.1 + 1 < m then 0 else if i.1 + 1 = m then a else if i.1 = m then 1 - a else 1 := (rfl)

/-- Balanced endpoint-supported even configuration $(0^{(m)}, 1^{(m)})$. -/
def evenEndpointConfig (m : ℕ) : Fin (2 * m) → ℝ := endpointSplitConfig (2 * m) m

/-- Unapplied definitional equality for `evenEndpointConfig`. -/
theorem evenEndpointConfig_def (m : ℕ) :
    evenEndpointConfig m = endpointSplitConfig (2 * m) m := (rfl)

@[simp]
theorem evenEndpointConfig_apply (m : ℕ) (i : Fin (2 * m)) :
    evenEndpointConfig m i = if i.1 < m then 0 else 1 := (rfl)

/-- For $a \in [0, \tfrac{1}{2}]$, `evenInteriorConfig m a` belongs to
`orderedUnitConfigs (2 * m)`. -/
theorem evenInteriorConfig_mem_orderedUnitConfigs {m : ℕ} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    evenInteriorConfig m a ∈ orderedUnitConfigs (2 * m) := by
  rw [mem_orderedUnitConfigs_iff]; obtain ⟨ha0, ha12⟩ := ha
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i.1 ≤ j.1 := hij
    simp only [evenInteriorConfig_apply]; split_ifs <;> first | omega | linarith
  · simp only [evenInteriorConfig_apply]; split_ifs <;> constructor <;> linarith

/-- Every `evenEndpointConfig m` belongs to `orderedUnitConfigs (2 * m)`. -/
theorem evenEndpointConfig_mem_orderedUnitConfigs (m : ℕ) :
    evenEndpointConfig m ∈ orderedUnitConfigs (2 * m) := by
  rw [evenEndpointConfig_def]; exact endpointSplitConfig_mem_orderedUnitConfigs (2 * m) m

/-- Every `evenEndpointConfig m` is supported on `{0, 1}`. -/
theorem isEndpointSupported_evenEndpointConfig (m : ℕ) :
    IsEndpointSupported (evenEndpointConfig m) := by
  rw [evenEndpointConfig_def]; exact isEndpointSupported_endpointSplitConfig (2 * m) m

/-- At $a = 0$, the symmetric interior even branch degenerates to `evenEndpointConfig m`. -/
theorem evenInteriorConfig_zero_eq_evenEndpointConfig (m : ℕ) :
    evenInteriorConfig m 0 = evenEndpointConfig m := by
  ext i; rw [evenInteriorConfig_apply, evenEndpointConfig_apply]; split_ifs <;> first | omega | ring

/-- Closed-form energy of `evenInteriorConfig m a` for $m \ge 1$, $a \in [0, \tfrac{1}{2}]$, and
$q > 0$. -/
theorem pointEnergy_evenInteriorConfig {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m) q (evenInteriorConfig m a) =
      ((m : ℝ) - 1) * ((m : ℝ) - 2) + ((m : ℝ) - 1) ^ 2 * Real.exp (-1) +
        2 * ((m : ℝ) - 1) * (Real.exp (-(a ^ q)) + Real.exp (-((1 - a) ^ q))) +
        Real.exp (-((1 - 2 * a) ^ q)) := by
  obtain ⟨ha0, ha12⟩ := ha
  set x := evenInteriorConfig m a
  let i₁ : Fin (2 * m) := ⟨m - 1, by omega⟩
  let i₂ : Fin (2 * m) := ⟨m, by omega⟩
  let L : Finset (Fin (2 * m)) := Finset.univ.filter (fun i ↦ i.1 < m - 1)
  let M₁ : Finset (Fin (2 * m)) := {i₁}
  let M₂ : Finset (Fin (2 * m)) := {i₂}
  let R : Finset (Fin (2 * m)) := Finset.univ.filter (fun i ↦ m + 1 ≤ i.1)
  have hM₂R : Disjoint M₂ R := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [M₂, R, i₂, Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff] at h1 h2; omega
  have hM₁_2R : Disjoint M₁ (M₂ ∪ R) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [M₁, M₂, R, i₁, i₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Fin.ext_iff] at h1 h2; omega
  have hL_all : Disjoint L (M₁ ∪ (M₂ ∪ R)) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [L, M₁, M₂, R, i₁, i₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Fin.ext_iff] at h1 h2; omega
  have huniv : (Finset.univ : Finset (Fin (2 * m))) = L ∪ (M₁ ∪ (M₂ ∪ R)) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      Fin.ext_iff, true_and, true_iff, L, M₁, M₂, R, i₁, i₂]; omega
  have hcardL : (L.card : ℝ) = (m : ℝ) - 1 := by
    rw [show L.card = m - 1 from card_filter_val_lt (by omega), Nat.cast_sub hm, Nat.cast_one]
  have hcardM₁ : (M₁.card : ℝ) = 1 := by simp [M₁]
  have hcardM₂ : (M₂.card : ℝ) = 1 := by simp [M₂]
  have hcardR : (R.card : ℝ) = (m : ℝ) - 1 := by
    have hc : R.card = m - 1 := by
      rw [show R.card = 2 * m - (m + 1) from card_filter_val_ge (by omega)]; omega
    rw [hc, Nat.cast_sub hm, Nat.cast_one]
  have hxL : ∀ i ∈ L, x i = 0 := fun i hi ↦ by
    have := (Finset.mem_filter.mp hi).2; simp [x, show i.1 + 1 < m by omega]
  have hxM₁ : ∀ i ∈ M₁, x i = a := fun i hi ↦ by
    have : i.1 = m - 1 := congrArg Fin.val (Finset.mem_singleton.mp hi)
    simp [x, show i.1 + 1 = m by omega]
  have hxM₂ : ∀ i ∈ M₂, x i = 1 - a := fun i hi ↦ by
    have heq : i.1 = m := congrArg Fin.val (Finset.mem_singleton.mp hi)
    simp [x, heq, show ¬ m + 1 < m by omega]
  have hxR : ∀ i ∈ R, x i = 1 := fun i hi ↦ by
    have := (Finset.mem_filter.mp hi).2
    simp [x, show ¬ i.1 + 1 < m by omega, show i.1 + 1 ≠ m by omega, show i.1 ≠ m by omega]
  have hdouble := double_sum_expKernel_eq hq x
  rw [huniv] at hdouble
  simp only [Finset.sum_union hL_all, Finset.sum_union hM₁_2R, Finset.sum_union hM₂R,
    Finset.sum_add_distrib] at hdouble
  rw [double_sum_block L L x 0 0 hxL hxL q, double_sum_block L M₁ x 0 a hxL hxM₁ q,
    double_sum_block L M₂ x 0 (1 - a) hxL hxM₂ q, double_sum_block L R x 0 1 hxL hxR q,
    double_sum_block M₁ L x a 0 hxM₁ hxL q, double_sum_block M₁ M₁ x a a hxM₁ hxM₁ q,
    double_sum_block M₁ M₂ x a (1 - a) hxM₁ hxM₂ q, double_sum_block M₁ R x a 1 hxM₁ hxR q,
    double_sum_block M₂ L x (1 - a) 0 hxM₂ hxL q, double_sum_block M₂ M₁ x (1 - a) a hxM₂ hxM₁ q,
    double_sum_block M₂ M₂ x (1 - a) (1 - a) hxM₂ hxM₂ q,
    double_sum_block M₂ R x (1 - a) 1 hxM₂ hxR q, double_sum_block R L x 1 0 hxR hxL q,
    double_sum_block R M₁ x 1 a hxR hxM₁ q, double_sum_block R M₂ x 1 (1 - a) hxR hxM₂ q,
    double_sum_block R R x 1 1 hxR hxR q, hcardL, hcardM₁, hcardM₂, hcardR] at hdouble
  obtain ⟨ha_0, h0_a⟩ := expKernel_abs_pair q ha0
  obtain ⟨ha_1, h1_a⟩ := expKernel_abs_pair q (a := 1) (b := 1 - a) (by linarith)
  obtain ⟨h1a_0, h0_1a⟩ := expKernel_abs_pair q (a := 1 - a) (b := 0) (by linarith)
  obtain ⟨h1a_1, h1_1a⟩ := expKernel_abs_pair q (a := 1) (b := a) (by linarith)
  obtain ⟨hmid1, hmid2⟩ := expKernel_abs_pair q (a := 1 - a) (b := a) (by linarith)
  obtain ⟨hk10, hk01⟩ := expKernel_abs_pair q (a := (1 : ℝ)) (b := 0) zero_le_one
  rw [expKernel_abs_self hq 0, expKernel_abs_self hq a, expKernel_abs_self hq (1 - a),
    expKernel_abs_self hq 1, ha_0, h0_a, ha_1, h1_a, h1a_0, h0_1a, h1a_1, h1_1a, hmid1, hmid2,
    hk10, hk01] at hdouble
  simp only [sub_zero, show 1 - (1 - a) = a by ring, show 1 - a - a = 1 - 2 * a by ring,
    Real.one_rpow] at hdouble
  push_cast at hdouble; linarith

/-- Closed-form energy of `evenEndpointConfig m`:
$E_{\mathrm{even,end}}(q) = m(m - 1) + m^2 e^{-1}$ for $q > 0$. -/
theorem pointEnergy_evenEndpointConfig (m : ℕ) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m) q (evenEndpointConfig m) =
      (m : ℝ) * ((m : ℝ) - 1) + (m : ℝ) ^ 2 * Real.exp (-1) := by
  rw [evenEndpointConfig_def, pointEnergy_endpointSplitConfig (by omega) hq, choose_two_cast_real,
    show 2 * m - m = m by omega]; push_cast; ring

/-- Even symmetric branch-energy difference
$\Phi_m(q) = \inf_{a \in [0, 1/2]} E_{2m,q}(X_{\mathrm{even,int}}(a)) -
E_{2m,q}(X_{\mathrm{even,end}})$. -/
noncomputable def evenBranchDiff (m : ℕ) (q : ℝ) : ℝ :=
  sInf ((fun a ↦ pointEnergy (2 * m) q (evenInteriorConfig m a)) '' Set.Icc (0 : ℝ) (1 / 2)) -
    pointEnergy (2 * m) q (evenEndpointConfig m)

/-- Unapplied definitional equality for `evenBranchDiff`. -/
theorem evenBranchDiff_def (m : ℕ) (q : ℝ) :
    evenBranchDiff m q =
      sInf ((fun a ↦ pointEnergy (2 * m) q (evenInteriorConfig m a)) '' Set.Icc (0 : ℝ) (1 / 2)) -
        pointEnergy (2 * m) q (evenEndpointConfig m) := (rfl)

private lemma bddBelow_image_pointEnergy {α : Type*} (k : ℕ) (q : ℝ) (f : α → Fin k → ℝ)
    (s : Set α) : BddBelow ((fun a ↦ pointEnergy k q (f a)) '' s) := by
  refine ⟨0, ?_⟩; rintro _ ⟨a, _, rfl⟩; dsimp only; rw [pointEnergy_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (expKernel_pos q _).le

/-- For every $m$ and $q : \mathbb{R}$, `evenBranchDiff m q` is nonpositive. -/
theorem evenBranchDiff_nonpos (m : ℕ) (q : ℝ) : evenBranchDiff m q ≤ 0 := by
  rw [evenBranchDiff_def, sub_nonpos]
  refine csInf_le (bddBelow_image_pointEnergy (2 * m) q (evenInteriorConfig m) _)
    ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
  dsimp only; rw [evenInteriorConfig_zero_eq_evenEndpointConfig m]

/-- At $q = 1$ and for every $m \ge 2$, the even symmetric interior branch strictly improves upon
the balanced endpoint split: `evenBranchDiff m 1 < 0`. -/
theorem evenBranchDiff_one_lt_zero {m : ℕ} (hm : 2 ≤ m) : evenBranchDiff m 1 < 0 := by
  let g : ℝ → ℝ := fun a ↦
    ((m : ℝ) - 1) * ((m : ℝ) - 2) + ((m : ℝ) - 1) ^ 2 * Real.exp (-1) +
      2 * ((m : ℝ) - 1) * (Real.exp (-a) + Real.exp (-(1 - a))) + Real.exp (-(1 - 2 * a)) -
      ((m : ℝ) * ((m : ℝ) - 1) + (m : ℝ) ^ 2 * Real.exp (-1))
  have hg0 : g 0 = 0 := by dsimp [g]; simp; ring
  set d₀ : ℝ := -2 * ((m : ℝ) - 1) + 2 * (m : ℝ) * Real.exp (-1)
  have hd₀_neg : d₀ < 0 := by
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hm_real : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    dsimp [d₀]; nlinarith [Real.exp_one_gt_two, Real.exp_pos (-1)]
  have hg_deriv : HasDerivAt g d₀ 0 := by
    have h_ea : HasDerivAt (fun a : ℝ ↦ Real.exp (-a)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    have h_e1a : HasDerivAt (fun a : ℝ ↦ Real.exp (-(1 - a))) (Real.exp (-1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).neg : HasDerivAt (fun a : ℝ ↦ -(1 - a)) _ 0).exp
        |>.congr_deriv (by simp)
    have h_e12a : HasDerivAt (fun a : ℝ ↦ Real.exp (-(1 - 2 * a))) (2 * Real.exp (-1)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub 1).neg :
        HasDerivAt (fun a : ℝ ↦ -(1 - 2 * a)) _ 0).exp.congr_deriv (by simp; ring)
    exact (((((h_ea.add h_e1a).const_mul (2 * ((m : ℝ) - 1))).const_add
      (((m : ℝ) - 1) * ((m : ℝ) - 2) + ((m : ℝ) - 1) ^ 2 * Real.exp (-1))).add h_e12a).sub_const
      ((m : ℝ) * ((m : ℝ) - 1) + (m : ℝ) ^ 2 * Real.exp (-1))).congr_deriv (by dsimp [d₀]; ring)
  have hev1 := ((hasDerivAt_iff_tendsto_slope_left_right.mp hg_deriv).2).eventually
    (Iio_mem_nhds hd₀_neg)
  obtain ⟨a₀, ⟨hslope, ha₀_mem⟩⟩ :=
    (hev1.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [slope_def_field, hg0, sub_zero, sub_zero] at hslope
  have hga₀_neg : g a₀ < 0 := by
    by_contra hge; exact (not_le_of_gt hslope) (div_nonneg (not_lt.mp hge) ha₀_mem.1.le)
  have ha₀_Icc : a₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha₀_mem.1.le, ha₀_mem.2.le⟩
  have hE_eq : pointEnergy (2 * m) 1 (evenInteriorConfig m a₀) -
      pointEnergy (2 * m) 1 (evenEndpointConfig m) = g a₀ := by
    rw [pointEnergy_evenInteriorConfig (by omega) ha₀_Icc zero_lt_one,
      pointEnergy_evenEndpointConfig m zero_lt_one]; dsimp [g]; simp [Real.rpow_one]
  rw [evenBranchDiff_def, sub_neg]
  have hle := csInf_le (bddBelow_image_pointEnergy (2 * m) 1 (evenInteriorConfig m) _)
    (Set.mem_image_of_mem (fun a ↦ pointEnergy (2 * m) 1 (evenInteriorConfig m a)) ha₀_Icc)
  linarith

/-- For every $m$, `evenBranchDiff m` is nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_evenBranchDiff (m : ℕ) : MonotoneOn (evenBranchDiff m) (Set.Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hle; rw [Set.mem_Ioi] at hq₁ hq₂
  rw [evenBranchDiff_def, evenBranchDiff_def, pointEnergy_evenEndpointConfig m hq₁,
    pointEnergy_evenEndpointConfig m hq₂]
  refine sub_le_sub_right ?_ _; refine le_csInf ⟨_, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨hmono, hIcc⟩ :=
    mem_orderedUnitConfigs_iff.mp (evenInteriorConfig_mem_orderedUnitConfigs ha)
  have hpoint : pointEnergy (2 * m) q₁ (evenInteriorConfig m a) ≤
      pointEnergy (2 * m) q₂ (evenInteriorConfig m a) := by
    rw [pointEnergy_of_monotone hmono, pointEnergy_of_monotone hmono]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ expKernel_mono_q hq₁ hq₂ hle
      ⟨sub_nonneg.mpr (hmono (Finset.mem_Ioi.mp hj).le), by linarith [(hIcc j).2, (hIcc i).1]⟩
  exact (csInf_le (bddBelow_image_pointEnergy (2 * m) q₁ (evenInteriorConfig m) _)
    ⟨a, ha, rfl⟩).trans hpoint

/-! ### 6. Optimality among endpoint splits and comonotone gap-rounding collapse -/

/-- Among all endpoint splits of $2m$ points, $a = m$ minimizes `pointEnergy (2 * m) q` for
$q > 0$. -/
theorem pointEnergy_evenEndpointConfig_le_endpointSplitConfig {m a : ℕ} (ha : a ≤ 2 * m)
    {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m) q (evenEndpointConfig m) ≤
      pointEnergy (2 * m) q (endpointSplitConfig (2 * m) a) := by
  rw [evenEndpointConfig_def, pointEnergy_endpointSplitConfig (by omega) hq,
    pointEnergy_endpointSplitConfig ha hq, show 2 * m - m = m by omega, Nat.cast_sub ha]
  push_cast; nlinarith [one_sub_exp_neg_one_pos, sq_nonneg ((a : ℝ) - (m : ℝ))]

/-- Strict optimality of `evenEndpointConfig m` among uneven endpoint splits ($a \ne m$). -/
theorem pointEnergy_evenEndpointConfig_lt_endpointSplitConfig {m a : ℕ} (ha : a ≤ 2 * m)
    (hne : a ≠ m) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m) q (evenEndpointConfig m) <
      pointEnergy (2 * m) q (endpointSplitConfig (2 * m) a) := by
  rw [evenEndpointConfig_def, pointEnergy_endpointSplitConfig (by omega) hq,
    pointEnergy_endpointSplitConfig ha hq, show 2 * m - m = m by omega, Nat.cast_sub ha]
  push_cast
  have hne_real : (a : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  nlinarith [one_sub_exp_neg_one_pos, sq_pos_of_ne_zero hne_real]

/-- Among all endpoint splits of $2m + 1$ points, $a \in \{m, m + 1\}$ minimize
`pointEnergy (2 * m + 1) q` for $q > 0$. -/
theorem pointEnergy_oddEndpointConfig_le_endpointSplitConfig {m a : ℕ} (ha : a ≤ 2 * m + 1)
    {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m + 1) q (oddEndpointConfig m) ≤
      pointEnergy (2 * m + 1) q (endpointSplitConfig (2 * m + 1) a) := by
  rw [oddEndpointConfig_def, pointEnergy_endpointSplitConfig (by omega) hq,
    pointEnergy_endpointSplitConfig ha hq, show 2 * m + 1 - m = m + 1 by omega, Nat.cast_sub ha]
  push_cast
  have hprod : 0 ≤ ((a : ℝ) - (m : ℝ)) * ((a : ℝ) - ((m : ℝ) + 1)) := by
    by_cases hle : a ≤ m
    · have h1 : (a : ℝ) ≤ m := Nat.cast_le.mpr hle; nlinarith
    · have h1 : (m : ℝ) + 1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt (not_le.mp hle))
      nlinarith
  nlinarith [one_sub_exp_neg_one_pos]

/-- Strict optimality of `oddEndpointConfig m` over unbalanced endpoint splits
($a \notin \{m, m + 1\}$). -/
theorem pointEnergy_oddEndpointConfig_lt_endpointSplitConfig {m a : ℕ} (ha : a ≤ 2 * m + 1)
    (hne₁ : a ≠ m) (hne₂ : a ≠ m + 1) {q : ℝ} (hq : 0 < q) :
    pointEnergy (2 * m + 1) q (oddEndpointConfig m) <
      pointEnergy (2 * m + 1) q (endpointSplitConfig (2 * m + 1) a) := by
  rw [oddEndpointConfig_def, pointEnergy_endpointSplitConfig (by omega) hq,
    pointEnergy_endpointSplitConfig ha hq, show 2 * m + 1 - m = m + 1 by omega, Nat.cast_sub ha]
  push_cast
  have hprod : 0 < ((a : ℝ) - (m : ℝ)) * ((a : ℝ) - ((m : ℝ) + 1)) := by
    by_cases hlt : a < m
    · have h1 : (a : ℝ) < m := Nat.cast_lt.mpr hlt
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h1 : (m : ℝ) + 1 < a := by exact_mod_cast (show m + 1 < a by omega)
      exact mul_pos (by linarith) (by linarith)
  nlinarith [one_sub_exp_neg_one_pos]

private lemma pointEnergy_evenEndpointConfig_le_of_end {m : ℕ} {q : ℝ} (hq : 0 < q)
    {x : Fin (2 * m) → ℝ} (hx : x ∈ orderedUnitConfigs (2 * m)) (hend : IsEndpointSupported x) :
    pointEnergy (2 * m) q (evenEndpointConfig m) ≤ pointEnergy (2 * m) q x := by
  rw [eq_endpointSplitConfig_of_ordered_isEndpointSupported hx hend]
  exact pointEnergy_evenEndpointConfig_le_endpointSplitConfig (card_zero_filter_le x) hq

private lemma pointEnergy_oddEndpointConfig_le_of_end {m : ℕ} {q : ℝ} (hq : 0 < q)
    {x : Fin (2 * m + 1) → ℝ} (hx : x ∈ orderedUnitConfigs (2 * m + 1))
    (hend : IsEndpointSupported x) :
    pointEnergy (2 * m + 1) q (oddEndpointConfig m) ≤ pointEnergy (2 * m + 1) q x := by
  rw [eq_endpointSplitConfig_of_ordered_isEndpointSupported hx hend]
  exact pointEnergy_oddEndpointConfig_le_endpointSplitConfig (card_zero_filter_le x) hq

/-- Finite comonotone gap-convex-combination identity for $k \ge 2$, $q > 0$, and
$x_0 = 0, x_{k-1} = 1$:
$\sum_{r=0}^{k-2} g_r E_{k,q}(X_{\mathrm{split}}(r + 1)) =
\sum_{i < j} (1 - (1 - e^{-1})(x_j - x_i))$. -/
theorem sum_gapsOf_mul_pointEnergy_endpointSplitConfig {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    {x : Fin k → ℝ} (hx0 : x ⟨0, by omega⟩ = 0) (hxk : x ⟨k - 1, by omega⟩ = 1) :
    (∑ r : Fin (k - 1), gapsOf x r * pointEnergy k q (endpointSplitConfig k (r.1 + 1))) =
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (1 - (1 - Real.exp (-1)) * (x j - x i)) := by
  have hsplit_E : ∀ r : Fin (k - 1), pointEnergy k q (endpointSplitConfig k (r.1 + 1)) =
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        (1 - (1 - Real.exp (-1)) * if i.1 ≤ r.1 ∧ r.1 < j.1 then (1 : ℝ) else 0) := fun r ↦ by
    have hmono :=
      (mem_orderedUnitConfigs_iff.mp (endpointSplitConfig_mem_orderedUnitConfigs k (r.1 + 1))).1
    rw [pointEnergy_of_monotone hmono]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [expKernel_endpointSplitConfig_sub (r.1 + 1) hq (Finset.mem_Ioi.mp hj)]
    exact congrArg _ (congrArg _ (if_congr (by omega) rfl rfl))
  simp_rw [hsplit_E, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hsum_g : ∑ r : Fin (k - 1), gapsOf x r = 1 := by
    rw [sum_gapsOf (by omega) x, hxk, hx0, sub_zero]
  have hsub_g :
      (∑ r : Fin (k - 1), if i.1 ≤ r.1 ∧ r.1 < j.1 then gapsOf x r else 0) = x j - x i := by
    rw [← Finset.sum_filter, ← sub_eq_sum_gapsOf x hij.le]
  calc
    (∑ r : Fin (k - 1),
        gapsOf x r * (1 - (1 - Real.exp (-1)) * if i.1 ≤ r.1 ∧ r.1 < j.1 then (1 : ℝ) else 0)) =
      (∑ r : Fin (k - 1), gapsOf x r) - (1 - Real.exp (-1)) *
        ∑ r : Fin (k - 1), if i.1 ≤ r.1 ∧ r.1 < j.1 then gapsOf x r else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = 1 - (1 - Real.exp (-1)) * (x j - x i) := by rw [hsum_g, hsub_g]

/-- Comonotone gap-rounding collapse theorem: for every $k \ge 2$ and $q \ge e - 1$, every global
minimizer of `pointEnergy k q` on `orderedUnitConfigs k` is supported on $\{0, 1\}$. -/
theorem isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq : Real.exp 1 - 1 ≤ q) {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) : IsEndpointSupported x := by
  have hq_pos : 0 < q := by linarith [Real.exp_one_gt_two]
  obtain ⟨hmono, hIcc⟩ := mem_orderedUnitConfigs_iff.mp hx
  obtain ⟨hx0, hxk⟩ := full_span_of_isMinOn_pointEnergy hk hq_pos hx hmin
  by_contra hnot; rw [isEndpointSupported_iff] at hnot; push Not at hnot
  obtain ⟨i₁, hi₁_ne0, hi₁_ne1⟩ := hnot
  let i₀ : Fin k := ⟨0, by omega⟩
  have hi₁_pos : 0 < x i₁ := lt_of_le_of_ne (hIcc i₁).1 (Ne.symm hi₁_ne0)
  have hi₁_lt1 : x i₁ < 1 := lt_of_le_of_ne (hIcc i₁).2 hi₁_ne1
  have hi₀_lt : i₀ < i₁ :=
    lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) fun heq ↦ by
      rw [← heq, hx0] at hi₁_pos; exact lt_irrefl 0 hi₁_pos
  have hconv_le : pointEnergy k q x ≤
      ∑ r : Fin (k - 1), gapsOf x r * pointEnergy k q (endpointSplitConfig k (r.1 + 1)) := by
    calc
      pointEnergy k q x = (∑ r : Fin (k - 1), gapsOf x r) * pointEnergy k q x := by
        rw [sum_gapsOf_eq_one_of_isMinOn_pointEnergy hk hq_pos hx hmin, one_mul]
      _ = ∑ r : Fin (k - 1), gapsOf x r * pointEnergy k q x := Finset.sum_mul _ _ _
      _ ≤ ∑ r : Fin (k - 1), gapsOf x r * pointEnergy k q (endpointSplitConfig k (r.1 + 1)) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (hmin (endpointSplitConfig_mem_orderedUnitConfigs k (r.1 + 1))) (gapsOf_nonneg hmono r)
  rw [sum_gapsOf_mul_pointEnergy_endpointSplitConfig hk hq_pos hx0 hxk] at hconv_le
  have hstrict :
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (1 - (1 - Real.exp (-1)) * (x j - x i))) <
        pointEnergy k q x := by
    rw [pointEnergy_of_monotone hmono]
    refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact fun i _ ↦ Finset.sum_le_sum fun j hj ↦ one_sub_mul_le_expKernel hq
        ⟨sub_nonneg.mpr (hmono (Finset.mem_Ioi.mp hj).le), by linarith [(hIcc j).2, (hIcc i).1]⟩
    · refine Finset.sum_lt_sum (fun j hj ↦ one_sub_mul_le_expKernel hq
        ⟨sub_nonneg.mpr (hmono (Finset.mem_Ioi.mp hj).le),
          by linarith [(hIcc j).2, (hIcc i₀).1]⟩)
        ⟨i₁, Finset.mem_Ioi.mpr hi₀_lt, ?_⟩
      refine one_sub_mul_lt_expKernel hq ?_; rw [hx0, sub_zero]; exact ⟨hi₁_pos, hi₁_lt1⟩
  exact (not_lt_of_ge hconv_le) hstrict

/-- Characterization of global minimizers for $k \ge 2$ and $q \ge e - 1$: an ordered unit
configuration minimizes `pointEnergy k q` if and only if it is a balanced endpoint split. -/
theorem isMinOn_pointEnergy_iff_eq_balanced_endpointSplit {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq : Real.exp 1 - 1 ≤ q) {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k) :
    IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x ↔
      x = endpointSplitConfig k (k / 2) ∨ x = endpointSplitConfig k ((k + 1) / 2) := by
  have hq_pos : 0 < q := by linarith [Real.exp_one_gt_two]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, or_self,
      ← evenEndpointConfig_def]
    refine ⟨fun hmin ↦ ?_, fun h_eq ↦ ?_⟩
    · have hend := isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le hk hq hx hmin
      have ha := card_zero_filter_le x
      have hx_eq := eq_endpointSplitConfig_of_ordered_isEndpointSupported hx hend
      by_cases ham : (Finset.univ.filter (fun i : Fin (2 * m) ↦ x i = 0)).card = m
      · rw [hx_eq, ham, evenEndpointConfig_def]
      · exfalso
        have hlt := pointEnergy_evenEndpointConfig_lt_endpointSplitConfig ha ham hq_pos
        rw [← hx_eq] at hlt
        exact (not_lt_of_ge (hmin (evenEndpointConfig_mem_orderedUnitConfigs m))) hlt
    · obtain ⟨y, hy, hy_min⟩ := exists_isMinOn_pointEnergy (2 * m) hq_pos
      have hle := pointEnergy_evenEndpointConfig_le_of_end hq_pos hy
        (isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le hk hq hy hy_min)
      rw [h_eq]; exact fun _ hz ↦ hle.trans (hy_min hz)
  · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      ← oddEndpointConfig_def]
    have hE_eq : pointEnergy (2 * m + 1) q (endpointSplitConfig (2 * m + 1) (m + 1)) =
        pointEnergy (2 * m + 1) q (oddEndpointConfig m) := by
      rw [← reversePointConfig_oddEndpointConfig, pointEnergy_reversePointConfig]
    refine ⟨fun hmin ↦ ?_, fun h_or ↦ ?_⟩
    · have hend := isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le hk hq hx hmin
      have ha := card_zero_filter_le x
      have hx_eq := eq_endpointSplitConfig_of_ordered_isEndpointSupported hx hend
      by_cases ham :
          (Finset.univ.filter (fun i : Fin (2 * m + 1) ↦ x i = 0)).card = m ∨
            (Finset.univ.filter (fun i : Fin (2 * m + 1) ↦ x i = 0)).card = m + 1
      · rcases ham with hm1 | hm2
        · rw [hx_eq, hm1, ← oddEndpointConfig_def]; exact Or.inl rfl
        · rw [hx_eq, hm2]; exact Or.inr rfl
      · push Not at ham; exfalso
        have hlt := pointEnergy_oddEndpointConfig_lt_endpointSplitConfig ha ham.1 ham.2 hq_pos
        rw [← hx_eq] at hlt
        exact (not_lt_of_ge (hmin (oddEndpointConfig_mem_orderedUnitConfigs m))) hlt
    · obtain ⟨y, hy, hy_min⟩ := exists_isMinOn_pointEnergy (2 * m + 1) hq_pos
      have hle := pointEnergy_oddEndpointConfig_le_of_end hq_pos hy
        (isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le hk hq hy hy_min)
      rcases h_or with rfl | rfl
      · exact fun _ hz ↦ hle.trans (hy_min hz)
      · exact fun _ hz ↦ (hE_eq.trans_le hle).trans (hy_min hz)

/-- Gaussian kernel ($q = 2$) global minimization theorem: for every $k \ge 2$, an ordered
configuration minimizes $E_{k,2}$ if and only if it is a balanced endpoint split. -/
theorem gaussian_minimizer_eq_balanced_endpointSplit {k : ℕ} (hk : 2 ≤ k) {x : Fin k → ℝ}
    (hx : x ∈ orderedUnitConfigs k) :
    IsMinOn (pointEnergy k 2) (orderedUnitConfigs k) x ↔
      x = endpointSplitConfig k (k / 2) ∨ x = endpointSplitConfig k ((k + 1) / 2) :=
  isMinOn_pointEnergy_iff_eq_balanced_endpointSplit hk (by linarith [Real.exp_one_lt_three]) hx

/-- For every $m \ge 1$ and $q \ge e - 1$, `evenBranchDiff m q = 0`. -/
theorem evenBranchDiff_eq_zero_of_exp_one_sub_one_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    (hq : Real.exp 1 - 1 ≤ q) : evenBranchDiff m q = 0 := by
  refine le_antisymm (evenBranchDiff_nonpos m q) ?_
  rw [evenBranchDiff_def, sub_nonneg]
  have hmin :
      IsMinOn (pointEnergy (2 * m) q) (orderedUnitConfigs (2 * m)) (evenEndpointConfig m) := by
    rw [isMinOn_pointEnergy_iff_eq_balanced_endpointSplit (by omega) hq
      (evenEndpointConfig_mem_orderedUnitConfigs m)]
    left; rw [evenEndpointConfig_def, show 2 * m / 2 = m by omega]
  refine le_csInf ⟨pointEnergy (2 * m) q (evenInteriorConfig m 0),
    ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hmin (evenInteriorConfig_mem_orderedUnitConfigs ha)

/-! ### 7. Global critical exponents and the odd critical exponent conjecture -/

/-- Set of exponents $q > 1$ for which every global minimizer of `pointEnergy k q` on
`orderedUnitConfigs k` is supported exclusively on $\{0, 1\}$. -/
def endpointOptimalExponents (k : ℕ) : Set ℝ :=
  {q : ℝ | 1 < q ∧ ∀ x ∈ orderedUnitConfigs k,
    IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x → IsEndpointSupported x}

/-- Unapplied definitional equality for `endpointOptimalExponents`. -/
theorem endpointOptimalExponents_def (k : ℕ) :
    endpointOptimalExponents k =
      {q : ℝ | 1 < q ∧ ∀ x ∈ orderedUnitConfigs k,
        IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x → IsEndpointSupported x} := (rfl)

@[simp]
theorem mem_endpointOptimalExponents_iff {k : ℕ} {q : ℝ} :
    q ∈ endpointOptimalExponents k ↔
      1 < q ∧ ∀ x ∈ orderedUnitConfigs k,
        IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x → IsEndpointSupported x := Iff.rfl

/-- For $k \ge 2$, every exponent $q \ge e - 1$ belongs to `endpointOptimalExponents k`. -/
theorem mem_endpointOptimalExponents_of_exp_one_sub_one_le {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq : Real.exp 1 - 1 ≤ q) : q ∈ endpointOptimalExponents k :=
  ⟨by linarith [Real.exp_one_gt_two], fun _ hx hmin ↦
    isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le hk hq hx hmin⟩

/-- For $k \ge 2$, `endpointOptimalExponents k` is nonempty. -/
theorem endpointOptimalExponents_nonempty {k : ℕ} (hk : 2 ≤ k) :
    (endpointOptimalExponents k).Nonempty :=
  ⟨Real.exp 1 - 1, mem_endpointOptimalExponents_of_exp_one_sub_one_le hk le_rfl⟩

/-- For every $k$, `endpointOptimalExponents k` is bounded below by $1$. -/
theorem bddBelow_endpointOptimalExponents (k : ℕ) : BddBelow (endpointOptimalExponents k) :=
  ⟨1, fun _ hq ↦ hq.1.le⟩

/-- Upper-ray stability of `endpointOptimalExponents k`: if all minimizers at $q_1$ are
endpoint-supported and $q_1 < q_2$, then all minimizers at $q_2$ are endpoint-supported. -/
theorem endpointOptimalExponents_mem_of_lt {k : ℕ} {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ endpointOptimalExponents k) (hlt : q₁ < q₂) :
    q₂ ∈ endpointOptimalExponents k := by
  obtain ⟨hq₁_gt, hq₁_opt⟩ := mem_endpointOptimalExponents_iff.mp hq₁
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁_gt
  have hq₂_gt : 1 < q₂ := hq₁_gt.trans hlt
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans hq₂_gt
  rcases lt_or_ge k 2 with hk_lt | hk
  · rcases k with _ | _ | _
    · exact ⟨hq₂_gt, fun _ _ _ ↦ isEndpointSupported_iff.mpr fun i ↦ Fin.elim0 i⟩
    · exfalso
      let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
      have hc_mem : c ∈ orderedUnitConfigs 1 :=
        mem_orderedUnitConfigs_iff.mpr ⟨monotone_const, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
      have hemp : ∀ w : Fin 1 → ℝ, pointEnergy 1 q₁ w = 0 := fun w ↦ by
        rw [pointEnergy_apply, Fin.sum_univ_one]
        have hI : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
        rw [hI, Finset.sum_empty]
      have hc_min : IsMinOn (pointEnergy 1 q₁) (orderedUnitConfigs 1) c := fun z _ ↦ by
        change pointEnergy 1 q₁ c ≤ pointEnergy 1 q₁ z; rw [hemp c, hemp z]
      have hc_end := isEndpointSupported_iff.mp (hq₁_opt c hc_mem hc_min) 0
      dsimp [c] at hc_end; rcases hc_end with h0 | h1 <;> linarith
    · omega
  · refine ⟨hq₂_gt, fun x hx hmin₂ ↦ ?_⟩
    obtain ⟨hmono, hIcc⟩ := mem_orderedUnitConfigs_iff.mp hx
    obtain ⟨hx0, _⟩ := full_span_of_isMinOn_pointEnergy hk hq₂_pos hx hmin₂
    by_contra hnot; rw [isEndpointSupported_iff] at hnot; push Not at hnot
    obtain ⟨i₁, hi₁_ne0, hi₁_ne1⟩ := hnot
    let i₀ : Fin k := ⟨0, by omega⟩
    have hi₁_pos : 0 < x i₁ := lt_of_le_of_ne (hIcc i₁).1 (Ne.symm hi₁_ne0)
    have hi₁_lt1 : x i₁ < 1 := lt_of_le_of_ne (hIcc i₁).2 hi₁_ne1
    have hi₀_lt : i₀ < i₁ :=
      lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) fun heq ↦ by
        rw [← heq, hx0] at hi₁_pos; exact lt_irrefl 0 hi₁_pos
    have hE_lt : pointEnergy k q₁ x < pointEnergy k q₂ x := by
      rw [pointEnergy_of_monotone hmono, pointEnergy_of_monotone hmono]
      refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j hj ↦
        expKernel_mono_q hq₁_pos hq₂_pos hlt.le
          ⟨sub_nonneg.mpr (hmono (Finset.mem_Ioi.mp hj).le),
            by linarith [(hIcc j).2, (hIcc i).1]⟩)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j hj ↦
          expKernel_mono_q hq₁_pos hq₂_pos hlt.le
            ⟨sub_nonneg.mpr (hmono (Finset.mem_Ioi.mp hj).le),
              by linarith [(hIcc j).2, (hIcc i₀).1]⟩)
          ⟨i₁, Finset.mem_Ioi.mpr hi₀_lt, ?_⟩⟩
      refine strictMonoOn_expKernel_q ?_ ?_ hq₁_pos hq₂_pos hlt
      · rw [hx0, sub_zero]; exact hi₁_pos
      · rw [hx0, sub_zero]; exact hi₁_lt1
    obtain ⟨y, hy, hy_min₁⟩ := exists_isMinOn_pointEnergy k hq₁_pos
    have hy_indep := pointEnergy_endpointSplitConfig_indep_q hy (hq₁_opt y hy hy_min₁)
      hq₁_pos hq₂_pos
    have h1 : pointEnergy k q₁ y ≤ pointEnergy k q₁ x := hy_min₁ hx
    have h2 : pointEnergy k q₂ x ≤ pointEnergy k q₂ y := hmin₂ hy
    linarith

/-- Global critical exponent $q_k = \inf \{q > 1 : \text{all global minimizers of } E_{k,q}
\text{ are supported on } \{0, 1\}\}$. -/
noncomputable def globalCriticalExponent (k : ℕ) : ℝ := sInf (endpointOptimalExponents k)

/-- Unapplied definitional equality for `globalCriticalExponent`. -/
theorem globalCriticalExponent_def (k : ℕ) :
    globalCriticalExponent k = sInf (endpointOptimalExponents k) := (rfl)

/-- For every $k \ge 2$, the global critical exponent satisfies $1 \le q_k$. -/
theorem one_le_globalCriticalExponent {k : ℕ} (hk : 2 ≤ k) : 1 ≤ globalCriticalExponent k :=
  le_csInf (endpointOptimalExponents_nonempty hk) fun _ hq ↦ hq.1.le

/-- For every $k \ge 2$, the global critical exponent satisfies $q_k \le e - 1$. -/
theorem globalCriticalExponent_le_exp_one_sub_one {k : ℕ} (hk : 2 ≤ k) :
    globalCriticalExponent k ≤ Real.exp 1 - 1 :=
  csInf_le (bddBelow_endpointOptimalExponents k)
    (mem_endpointOptimalExponents_of_exp_one_sub_one_le hk le_rfl)

/-- For every odd $k = 2m + 1$ with $m \ge 1$, $q_{\mathrm{odd}} \le q_{2m+1}$. -/
theorem oddCriticalExponent_le_globalCriticalExponent {m : ℕ} (hm : 1 ≤ m) :
    oddCriticalExponent ≤ globalCriticalExponent (2 * m + 1) := by
  refine le_csInf (endpointOptimalExponents_nonempty (by omega)) fun q hq ↦ ?_
  by_contra hlt; push Not at hlt
  obtain ⟨hq_gt, hq_opt⟩ := mem_endpointOptimalExponents_iff.mp hq
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  have hint_lt := (pointEnergy_oddInteriorConfig_lt_iff hm hq_pos).mpr hlt
  obtain ⟨x, hx, hxmin⟩ := exists_isMinOn_pointEnergy (2 * m + 1) hq_pos
  have hle_x := pointEnergy_oddEndpointConfig_le_of_end hq_pos hx (hq_opt x hx hxmin)
  have hmin_int :
      pointEnergy (2 * m + 1) q x ≤ pointEnergy (2 * m + 1) q (oddInteriorConfig m) :=
    hxmin (oddInteriorConfig_mem_orderedUnitConfigs m)
  linarith

private lemma neg_logSlopeDiff_of_zero {q₁ t₀ : ℝ} (hq₁_gt1 : 1 < q₁) (hq₁_lt2 : q₁ < 2)
    (ht₀_pos : 0 < t₀) (ht₀_lt_half : t₀ < 1 / 2)
    (hht₀ : (q₁ - 1) * (Real.log (1 - t₀) - Real.log t₀) - ((1 - t₀) ^ q₁ - t₀ ^ q₁) = 0) :
    ∀ s ∈ Set.Ioo t₀ (1 / 2),
      (q₁ - 1) * (Real.log (1 - s) - Real.log s) - ((1 - s) ^ q₁ - s ^ q₁) < 0 := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁_gt1
  let h : ℝ → ℝ := fun s ↦ (q₁ - 1) * (Real.log (1 - s) - Real.log s) - ((1 - s) ^ q₁ - s ^ q₁)
  let hp : ℝ → ℝ := fun s ↦
    -(q₁ - 1) * ((1 - s)⁻¹ + s⁻¹) + q₁ * ((1 - s) ^ (q₁ - 1) + s ^ (q₁ - 1))
  have hh_half : h (1 / 2) = 0 := by dsimp [h]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]; ring
  have hh_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (hp s) s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hcomb : HasDerivAt h
        ((q₁ - 1) * ((-1) / (1 - s) - 1 / s) -
          (q₁ * (1 - s) ^ (q₁ - 1) * (-1) - q₁ * s ^ (q₁ - 1))) s :=
      (((hd_sub.log hs1.ne').sub ((hasDerivAt_id s).log hs.1.ne')).const_mul (q₁ - 1)).sub
        (((Real.hasDerivAt_rpow_const (Or.inl hs1.ne')).comp s hd_sub).sub
          (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')))
    exact hcomb.congr_deriv (by dsimp [hp]; ring)
  have hhp_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < deriv hp s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hcomb : HasDerivAt hp
        (-(q₁ - 1) * (- (-1) / (1 - s) ^ 2 + -1 / s ^ 2) +
          q₁ * ((q₁ - 1) * (1 - s) ^ (q₁ - 1 - 1) * (-1) + (q₁ - 1) * s ^ (q₁ - 1 - 1))) s :=
      (((hd_sub.inv hs1.ne').add ((hasDerivAt_id s).inv hs.1.ne')).const_mul (-(q₁ - 1))).add
        ((((Real.hasDerivAt_rpow_const (Or.inl hs1.ne')).comp s hd_sub).add
          (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne'))).const_mul q₁)
    rw [hcomb.deriv]
    have hlt_s : s < 1 - s := by linarith [hs.2]
    have hinv_gt : 1 / (1 - s) ^ 2 < 1 / s ^ 2 :=
      one_div_lt_one_div_of_lt (sq_pos_of_pos hs.1)
        (sq_lt_sq.mpr (by rw [abs_of_pos hs.1, abs_of_pos hs1]; exact hlt_s))
    have hrpow_gt : (1 - s) ^ (q₁ - 1 - 1) < s ^ (q₁ - 1 - 1) := by
      have heq1 : (1 - s) ^ (q₁ - 1 - 1) = ((1 - s) ^ (2 - q₁))⁻¹ := by
        rw [← Real.rpow_neg hs1.le]; congr 1; ring
      have heq2 : s ^ (q₁ - 1 - 1) = (s ^ (2 - q₁))⁻¹ := by
        rw [← Real.rpow_neg hs.1.le]; congr 1; ring
      rw [heq1, heq2, inv_lt_inv₀ (Real.rpow_pos_of_pos hs1 _) (Real.rpow_pos_of_pos hs.1 _)]
      exact Real.rpow_lt_rpow hs.1.le hlt_s (by linarith)
    have hterm1 : 0 < -(q₁ - 1) * (- -1 / (1 - s) ^ 2 + -1 / s ^ 2) := by
      rw [show - -1 / (1 - s) ^ 2 + -1 / s ^ 2 = -(1 / s ^ 2 - 1 / (1 - s) ^ 2) by ring]; nlinarith
    have hterm2 :
        0 < q₁ * ((q₁ - 1) * (1 - s) ^ (q₁ - 1 - 1) * -1 + (q₁ - 1) * s ^ (q₁ - 1 - 1)) := by
      rw [show (q₁ - 1) * (1 - s) ^ (q₁ - 1 - 1) * -1 + (q₁ - 1) * s ^ (q₁ - 1 - 1) =
        (q₁ - 1) * (s ^ (q₁ - 1 - 1) - (1 - s) ^ (q₁ - 1 - 1)) by ring]
      exact mul_pos hq₁_pos (mul_pos (by linarith) (sub_pos.mpr hrpow_gt))
    linarith
  have hh_cont : ContinuousOn h (Set.Icc t₀ (1 / 2)) := fun s hs ↦
    (hh_deriv s ⟨ht₀_pos.trans_le hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt
  have hhp_cont : ContinuousOn hp (Set.Icc t₀ (1 / 2)) := fun s hs ↦ by
    have hs_pos : 0 < s := ht₀_pos.trans_le hs.1
    have hs1_pos : 0 < 1 - s := by linarith [hs.2]
    exact (((continuousAt_const.mul
      (((continuousAt_const.sub continuousAt_id).inv₀ hs1_pos.ne').add
        (continuousAt_id.inv₀ hs_pos.ne'))).add
      (continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hs1_pos.ne')).add
          (continuousAt_id.rpow_const (Or.inl hs_pos.ne')))))).continuousWithinAt
  have hhp_mono : StrictMonoOn hp (Set.Icc t₀ (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc t₀ (1 / 2)) hhp_cont fun s hs ↦ by
      rw [interior_Icc] at hs; exact hhp_deriv s ⟨ht₀_pos.trans hs.1, hs.2⟩
  obtain ⟨c, hc_mem, hc_zero⟩ :=
    exists_deriv_eq_zero ht₀_lt_half hh_cont (hht₀.trans hh_half.symm)
  rw [(hh_deriv c ⟨ht₀_pos.trans hc_mem.1, by linarith [hc_mem.2]⟩).deriv] at hc_zero
  have hh_neg_left : StrictAntiOn h (Set.Icc t₀ c) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₀ c)
      (hh_cont.mono (Set.Icc_subset_Icc_right hc_mem.2.le)) fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hh_deriv s ⟨ht₀_pos.trans hs.1, by linarith [hs.2, hc_mem.2]⟩).deriv, ← hc_zero]
      exact hhp_mono ⟨hs.1.le, hs.2.le.trans hc_mem.2.le⟩ ⟨hc_mem.1.le, hc_mem.2.le⟩ hs.2
  have hh_mono_right : StrictMonoOn h (Set.Icc c (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc c (1 / 2))
      (hh_cont.mono (Set.Icc_subset_Icc_left hc_mem.1.le)) fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hh_deriv s ⟨ht₀_pos.trans (hc_mem.1.trans hs.1), by linarith [hs.2]⟩).deriv, ← hc_zero]
      exact hhp_mono ⟨hc_mem.1.le, hc_mem.2.le⟩ ⟨hc_mem.1.le.trans hs.1.le, hs.2.le⟩ hs.1
  intro s hs; by_cases hsc : s ≤ c
  · rw [← hht₀]; exact hh_neg_left ⟨le_rfl, hc_mem.1.le⟩ ⟨hs.1.le, hsc⟩ hs.1
  · push Not at hsc; rw [← hh_half]
    exact hh_mono_right ⟨hsc.le, hs.2.le⟩ ⟨hc_mem.2.le, le_rfl⟩ hs.2

private lemma three_point_critical_ineq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    1 + Real.exp (-1) ≤
      expKernel oddCriticalExponent t + expKernel oddCriticalExponent (1 - t) := by
  set q₁ := oddCriticalExponent
  have hq₁_gt1 : 1 < q₁ := one_lt_oddCriticalExponent
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁_gt1
  let f : ℝ → ℝ := fun s ↦ Real.exp (-(s ^ q₁)) + Real.exp (-((1 - s) ^ q₁)) - (1 + Real.exp (-1))
  suffices hf_nonneg : 0 ≤ f t by
    dsimp [f] at hf_nonneg; rw [expKernel_apply, expKernel_apply]; linarith
  by_contra hneg; push Not at hneg
  have hf_cont : Continuous f :=
    ((Real.continuous_exp.comp (Real.continuous_rpow_const hq₁_pos.le).neg).add
      (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hq₁_pos.le).neg))).sub
      continuous_const
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_isMinOn
    ⟨0, le_rfl, by norm_num⟩ hf_cont.continuousOn
  have hft₀_le : f t₀ ≤ f t := ht₀_min ht
  have hft₀_neg : f t₀ < 0 := hft₀_le.trans_lt hneg
  have hf0 : f 0 = 0 := by dsimp [f]; rw [Real.zero_rpow hq₁_pos.ne']; simp
  have hf_half : f (1 / 2) = 0 := by
    dsimp [f]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, half_rpow_eq_two_rpow_neg]
    linarith [two_mul_exp_neg_two_rpow_eq_at_oddCriticalExponent]
  have ht₀_pos : 0 < t₀ :=
    lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by rw [← h0, hf0] at hft₀_neg; exact lt_irrefl 0 hft₀_neg
  have ht₀_lt_half : t₀ < 1 / 2 :=
    lt_of_le_of_ne ht₀_mem.2 fun hh ↦ by rw [hh, hf_half] at hft₀_neg; exact lt_irrefl 0 hft₀_neg
  have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (q₁ * (kernelSlopeAux q₁ (1 - s) - kernelSlopeAux q₁ s)) s := fun s hs ↦ by
    have h1 := hasDerivAt_exp_neg_rpow (q := q₁) hs.1
    have h2 : HasDerivAt (fun x ↦ Real.exp (-((1 - x) ^ q₁)))
        (-q₁ * kernelSlopeAux q₁ (1 - s) * -1) s :=
      (hasDerivAt_exp_neg_rpow (q := q₁) (sub_pos.mpr hs.2)).comp s
        (by simpa using (hasDerivAt_id s).const_sub (1 : ℝ))
    exact ((h1.add h2).sub_const (1 + Real.exp (-1)) : HasDerivAt f _ s).congr_deriv (by ring)
  have hderiv0 : deriv f t₀ = 0 :=
    (ht₀_min.isLocalMin (Icc_mem_nhds ht₀_pos (by linarith))).deriv_eq_zero
  rw [(hf_deriv t₀ ⟨ht₀_pos, by linarith⟩).deriv, mul_eq_zero, or_iff_right hq₁_pos.ne',
    sub_eq_zero] at hderiv0
  have hpsi_exp : ∀ u > 0, kernelSlopeAux q₁ u = Real.exp ((q₁ - 1) * Real.log u - u ^ q₁) := by
    intro u hu; dsimp [kernelSlopeAux]
    rw [Real.exp_sub, Real.exp_neg, ← div_eq_mul_inv,
      show (q₁ - 1) * Real.log u = Real.log u * (q₁ - 1) by ring, ← Real.rpow_def_of_pos hu]
  have hht₀ : (q₁ - 1) * (Real.log (1 - t₀) - Real.log t₀) - ((1 - t₀) ^ q₁ - t₀ ^ q₁) = 0 := by
    rw [hpsi_exp (1 - t₀) (by linarith), hpsi_exp t₀ ht₀_pos, Real.exp_injective.eq_iff] at hderiv0
    linarith
  have hh_neg :=
    neg_logSlopeDiff_of_zero hq₁_gt1 oddCriticalExponent_lt_two ht₀_pos ht₀_lt_half hht₀
  have hf_anti : StrictAntiOn f (Set.Icc t₀ (1 / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₀ (1 / 2)) hf_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₀_pos.trans hs.1, by linarith [hs.2]⟩
      rw [(hf_deriv s hs_Ioo).deriv]
      have hlt_psi : kernelSlopeAux q₁ (1 - s) < kernelSlopeAux q₁ s := by
        rw [hpsi_exp (1 - s) (sub_pos.mpr hs_Ioo.2), hpsi_exp s hs_Ioo.1, Real.exp_lt_exp]
        linarith [hh_neg s hs]
      exact mul_neg_of_pos_of_neg hq₁_pos (sub_neg.mpr hlt_psi)
  have hft₀_pos : 0 < f t₀ := by
    rw [← hf_half]; exact hf_anti ⟨le_rfl, ht₀_lt_half.le⟩ ⟨ht₀_lt_half.le, le_rfl⟩ ht₀_lt_half
  linarith

/-- Unconditional exact global critical exponent at $k = 3$: $q_3 = q_{\mathrm{odd}}$. -/
theorem globalCriticalExponent_three : globalCriticalExponent 3 = oddCriticalExponent := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (oddCriticalExponent_le_globalCriticalExponent (m := 1) le_rfl)
  set q := oddCriticalExponent + ε / 2
  have hq_gt_odd : oddCriticalExponent < q := by dsimp [q]; linarith
  have hq_gt1 : 1 < q := one_lt_oddCriticalExponent.trans hq_gt_odd
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  have hodd_pos : 0 < oddCriticalExponent := zero_lt_one.trans one_lt_oddCriticalExponent
  have hmem : q ∈ endpointOptimalExponents 3 := by
    rw [mem_endpointOptimalExponents_iff]; refine ⟨hq_gt1, fun x hx hmin ↦ ?_⟩
    obtain ⟨hmono, hIcc⟩ := mem_orderedUnitConfigs_iff.mp hx
    obtain ⟨hx0, hx2⟩ := full_span_of_isMinOn_pointEnergy (by decide : 2 ≤ 3) hq_pos hx hmin
    have hx0' : x 0 = 0 := hx0; have hx2' : x 2 = 1 := hx2
    by_contra hnot; rw [isEndpointSupported_iff] at hnot; push Not at hnot
    obtain ⟨i, hi0, hi1⟩ := hnot
    have hi_eq1 : i = 1 := by
      fin_cases i
      · exact False.elim (hi0 hx0')
      · rfl
      · exact False.elim (hi1 hx2')
    rw [hi_eq1] at hi0 hi1; set t := x 1
    have ht_pos : 0 < t := lt_of_le_of_ne (hIcc 1).1 (Ne.symm hi0)
    have ht_lt1 : t < 1 := lt_of_le_of_ne (hIcc 1).2 hi1
    have hEx : pointEnergy 3 q x = expKernel q t + expKernel q (1 - t) + Real.exp (-1) := by
      rw [pointEnergy_of_monotone hmono, Fin.sum_univ_three]
      have hI0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext j; fin_cases j <;> simp
      have hI1 : Finset.Ioi (1 : Fin 3) = {2} := by ext j; fin_cases j <;> simp
      have hI2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext j; fin_cases j <;> simp
      rw [hI0, hI1, hI2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty,
        hx0', hx2', sub_zero, sub_zero, expKernel_one]; ring
    have hEend : pointEnergy 3 q (oddEndpointConfig 1) = 1 + 2 * Real.exp (-1) := by
      have h := pointEnergy_oddEndpointConfig 1 hq_pos; norm_num at h ⊢; linarith
    have hsum_ge : 1 + Real.exp (-1) ≤
        expKernel oddCriticalExponent t + expKernel oddCriticalExponent (1 - t) := by
      by_cases ht_le : t ≤ 1 / 2
      · exact three_point_critical_ineq ⟨ht_pos.le, ht_le⟩
      · push Not at ht_le
        have h := three_point_critical_ineq (t := 1 - t) ⟨by linarith, by linarith⟩
        rw [show 1 - (1 - t) = t by ring, add_comm (expKernel oddCriticalExponent (1 - t))] at h
        exact h
    have hlt1 := strictMonoOn_expKernel_q ht_pos ht_lt1 hodd_pos hq_pos hq_gt_odd
    have hlt2 :=
      strictMonoOn_expKernel_q (by linarith : 0 < 1 - t) (by linarith) hodd_pos hq_pos hq_gt_odd
    have hmin_le : pointEnergy 3 q x ≤ pointEnergy 3 q (oddEndpointConfig 1) :=
      hmin (oddEndpointConfig_mem_orderedUnitConfigs 1)
    linarith
  have hle : globalCriticalExponent 3 ≤ q :=
    csInf_le (bddBelow_endpointOptimalExponents 3) hmem
  dsimp [q] at hle; linarith

/-- Open conjecture from Appendix A.1 (`arXiv:2603.28179v2`): for every odd $k = 2m + 1$ with
$m \ge 1$, the global critical exponent $q_{2m+1}$ equals `oddCriticalExponent`. -/
def OddGlobalCriticalConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → globalCriticalExponent (2 * m + 1) = oddCriticalExponent

/-- Unapplied definitional equality for `OddGlobalCriticalConjecture`. -/
theorem oddGlobalCriticalConjecture_def :
    OddGlobalCriticalConjecture =
      (∀ m : ℕ, 1 ≤ m → globalCriticalExponent (2 * m + 1) = oddCriticalExponent) := (rfl)

@[simp]
theorem oddGlobalCriticalConjecture_iff :
    OddGlobalCriticalConjecture ↔
      ∀ m : ℕ, 1 ≤ m → globalCriticalExponent (2 * m + 1) = oddCriticalExponent := Iff.rfl

end Papers.arxiv_2603_28179

end
