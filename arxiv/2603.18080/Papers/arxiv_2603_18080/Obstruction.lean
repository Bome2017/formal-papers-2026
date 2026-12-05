module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.Model
public import Papers.arxiv_2603_18080.Compression
public import Papers.arxiv_2603_18080.ChiSquareBound
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Explicit Obstruction Family and Two Asymptotic Poles

Formalizes Sections 5 & 7 of Alex Shvets, *"Growing Alphabets in Canonical Shuffle Experiments:
Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"*
(`arXiv:2603.18080v2`): `halfBlockChannel`, `grrChannel`, and `interpHalfBlockChannel`.
-/
public section
open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_18080

private lemma lrPushforwardMeasure_eq_sum_dirac {X Y : Type*} [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) : lrPushforwardMeasure W hW a b =
      ∑ y : Y, ENNReal.ofReal (W a y) • Measure.dirac (pairwiseLR W a b y) := by
  let _ : MeasurableSpace (Finset.univ : Finset Y) := ⊤
  refine Measure.ext fun s hs ↦ ?_
  rw [lrPushforwardMeasure_def, Measure.map_apply (measurable_of_finite _) hs,
    finsetWeightMeasure_def, PMF.toMeasure_apply_fintype, FunLike.coe_sum, Finset.sum_apply]
  refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun y ↦ ?_
  dsimp [Equiv.subtypeUnivEquiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hy : pairwiseLR W a b y.1 ∈ s
  · have hy' : y ∈ (fun z : (Finset.univ : Finset Y) ↦ pairwiseLR W a b z.1) ⁻¹' s := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy, finsetWeightPMF_apply, Pi.one_apply,
      mul_one]
  · have hy' : y ∉ (fun z : (Finset.univ : Finset Y) ↦ pairwiseLR W a b z.1) ⁻¹' s := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy, mul_zero]
private lemma toMeasure_map_pairwiseLR_eq {X Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : X → Y → ℝ) (hW : IsDiscreteMarkovKernel W) (a b : X) :
    (hW.toMeasure a).map (pairwiseLR W a b) = lrPushforwardMeasure W hW a b := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) hs, lrPushforwardMeasure_eq_sum_dirac,
    FunLike.coe_sum, Finset.sum_apply, hW.toMeasure_apply, PMF.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hy : pairwiseLR W a b y ∈ s
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hy), Set.indicator_of_mem hy,
      IsProbDist.toPMF_apply, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (Set.mem_preimage.not.mpr hy), Set.indicator_of_notMem hy,
      mul_zero]
/-- Generalized randomized response (GRR) channel on `Fin d`. -/
noncomputable def grrChannel (d : ℕ) (ε₀ : ℝ) (x y : Fin d) : ℝ :=
  if y = x then Real.exp ε₀ / (Real.exp ε₀ + (d : ℝ) - 1) else 1 / (Real.exp ε₀ + (d : ℝ) - 1)
/-- Unfolding formula for `grrChannel`. -/
lemma grrChannel_def (d : ℕ) (ε₀ : ℝ) (x y : Fin d) : grrChannel d ε₀ x y =
    if y = x then Real.exp ε₀ / (Real.exp ε₀ + (d : ℝ) - 1)
    else 1 / (Real.exp ε₀ + (d : ℝ) - 1) := by rfl
/-- Pointwise evaluation of `grrChannel`. -/
@[simp, grind =] lemma grrChannel_apply (d : ℕ) (ε₀ : ℝ) (x y : Fin d) : grrChannel d ε₀ x y =
    if y = x then Real.exp ε₀ / (Real.exp ε₀ + (d : ℝ) - 1)
    else 1 / (Real.exp ε₀ + (d : ℝ) - 1) := by rfl
/-- Diagonal evaluation of `grrChannel`. -/
lemma grrChannel_self (d : ℕ) (ε₀ : ℝ) (x : Fin d) : grrChannel d ε₀ x x =
    Real.exp ε₀ / (Real.exp ε₀ + (d : ℝ) - 1) := by simp only [grrChannel_apply, ↓reduceIte]
/-- Off-diagonal evaluation of `grrChannel`. -/
lemma grrChannel_of_ne (d : ℕ) (ε₀ : ℝ) {x y : Fin d} (hy : y ≠ x) : grrChannel d ε₀ x y =
    1 / (Real.exp ε₀ + (d : ℝ) - 1) := by simp only [grrChannel_apply, hy, ↓reduceIte]
private lemma grrDenom_pos {d : ℕ} (hd : 1 ≤ d) (ε₀ : ℝ) : 0 < Real.exp ε₀ + (d : ℝ) - 1 := by
  have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith [Real.exp_pos ε₀]
/-- `grrChannel d ε₀` is a discrete Markov kernel for $d \ge 1$. -/
theorem grrChannel_isDiscreteMarkovKernel (d : ℕ) (ε₀ : ℝ) (hd : 1 ≤ d) :
    IsDiscreteMarkovKernel (grrChannel d ε₀) := by
  have hden := grrDenom_pos hd ε₀; rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ by rw [grrChannel_apply]; split_ifs <;> positivity, fun x ↦ ?_⟩
  rw [← Finset.add_sum_erase Finset.univ (grrChannel d ε₀ x) (Finset.mem_univ x), grrChannel_self,
    Finset.sum_congr rfl fun y hy ↦ grrChannel_of_ne d ε₀ (Finset.mem_erase.mp hy).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]; field_simp; ring
/-- `grrChannel d ε₀` has full support for $d \ge 1$. -/
theorem grrChannel_hasFullSupport (d : ℕ) (ε₀ : ℝ) (hd : 1 ≤ d) :
    HasFullSupport (grrChannel d ε₀) := hasFullSupport_iff.mpr fun x y ↦ by
  have hden := grrDenom_pos hd ε₀; rw [grrChannel_apply]
  split_ifs; exacts [div_pos (Real.exp_pos ε₀) hden, div_pos zero_lt_one hden]
/-- `grrChannel d ε₀` is $\varepsilon_0$-LDP for $d \ge 1$ and $\varepsilon_0 \ge 0$. -/
theorem grrChannel_isLDP (d : ℕ) {ε₀ : ℝ} (hd : 1 ≤ d) (hε₀ : 0 ≤ ε₀) :
    IsLDP (grrChannel d ε₀) ε₀ := ⟨grrChannel_isDiscreteMarkovKernel d ε₀ hd, fun x x' y ↦ by
  have hden := grrDenom_pos hd ε₀; have hlam := Real.one_le_exp hε₀
  simp only [grrChannel_apply]; split_ifs
  · exact le_mul_of_one_le_left (by positivity) hlam
  · rw [mul_div_assoc', mul_one]
  · rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos ε₀]) hden.le
  · exact le_mul_of_one_le_left (by positivity) hlam⟩
/-- The cyclic half-block $A_x = \{x, x + 1, \dots, x + k - 1\} \pmod{2k}$. -/
def halfBlockSet (k : ℕ) (x : ZMod (2 * k)) : Finset (ZMod (2 * k)) :=
  Finset.image (fun j : Fin k ↦ x + (j : ZMod (2 * k))) Finset.univ
/-- Unfolding formula for `halfBlockSet`. -/
lemma halfBlockSet_def (k : ℕ) (x : ZMod (2 * k)) :
    halfBlockSet k x = Finset.image (fun j : Fin k ↦ x + (j : ZMod (2 * k))) Finset.univ := by rfl
/-- Membership characterization for `halfBlockSet`. -/
@[simp, grind =] lemma mem_halfBlockSet_iff (k : ℕ) (x y : ZMod (2 * k)) :
    y ∈ halfBlockSet k x ↔ ∃ j : Fin k, x + (j : ZMod (2 * k)) = y := by simp [halfBlockSet_def]
private lemma mem_halfBlockSet_iff_val_sub_lt {k : ℕ} [NeZero k] (x y : ZMod (2 * k)) :
    y ∈ halfBlockSet k x ↔ (y - x).val < k := by
  rw [mem_halfBlockSet_iff]; have hk_pos := Nat.pos_of_neZero k
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hlt ↦
    ⟨⟨(y - x).val, hlt⟩, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩⟩
  rw [← hj, add_sub_cancel_left, ZMod.val_natCast_of_lt (lt_trans j.2 (by omega))]; exact j.2
/-- Cardinality of `halfBlockSet k x` is $k$. -/
lemma halfBlockSet_card (k : ℕ) (x : ZMod (2 * k)) : (halfBlockSet k x).card = k := by
  by_cases hk : k = 0; · subst hk; simp [halfBlockSet_def]
  have : NeZero k := ⟨hk⟩; have hk_pos := Nat.pos_of_neZero k
  rw [halfBlockSet_def, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ ?_),
    Finset.card_univ, Fintype.card_fin]
  have hv := congr_arg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt (lt_trans j₁.2 (by omega)),
    ZMod.val_natCast_of_lt (lt_trans j₂.2 (by omega))] at hv; exact Fin.ext hv
private lemma halfBlockSet_compl_card (k : ℕ) [NeZero k] (x : ZMod (2 * k)) :
    (halfBlockSet k x)ᶜ.card = k := by
  have h := Finset.card_add_card_compl (halfBlockSet k x); rw [halfBlockSet_card, ZMod.card] at h
  omega
/-- Opposite input $a + k \ne a$ in $\mathbb{Z}_{2k}$ for $k \ne 0$. -/
lemma halfBlock_opposite_ne {k : ℕ} [NeZero k] (a : ZMod (2 * k)) :
    a ≠ a + (k : ZMod (2 * k)) := fun h ↦ by
  have hk_pos := Nat.pos_of_neZero k
  have hv := congr_arg ZMod.val (show (k : ZMod (2 * k)) = 0 by
    simpa using (congr_arg (fun z ↦ z - a) h).symm)
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
/-- Half-block of $a + k$ equals the complement of the half-block of $a$. -/
lemma halfBlockSet_opposite_compl {k : ℕ} [NeZero k] (a : ZMod (2 * k)) :
    halfBlockSet k (a + (k : ZMod (2 * k))) = (halfBlockSet k a)ᶜ := by
  have hk_pos := Nat.pos_of_neZero k
  have hkk : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = 0 := by
    norm_cast; rw [show k + k = 2 * k by omega, ZMod.natCast_self]
  ext y; rw [Finset.mem_compl, mem_halfBlockSet_iff_val_sub_lt, mem_halfBlockSet_iff_val_sub_lt,
    show y - (a + (k : ZMod (2 * k))) = (y - a) + (k : ZMod (2 * k)) by
      rw [← sub_sub, sub_eq_add_neg, neg_eq_of_add_eq_zero_right hkk]]
  set z := y - a; have hz := ZMod.val_lt z; rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
  by_cases hzk : z.val < k; · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [show z.val + k = (z.val - k) + 1 * (2 * k) by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega)]; omega
/-- Membership equivalence in the opposite half-block. -/
lemma mem_halfBlockSet_opposite_iff_notMem {k : ℕ} [NeZero k] (a y : ZMod (2 * k)) :
    y ∈ halfBlockSet k (a + (k : ZMod (2 * k))) ↔ y ∉ halfBlockSet k a := by
  rw [halfBlockSet_opposite_compl, Finset.mem_compl]
/-- Half-block cyclic channel $W_{2k}(y \mid x)$ on `ZMod (2 * k)`. -/
noncomputable def halfBlockChannel (k : ℕ) (ε₀ : ℝ) (x y : ZMod (2 * k)) : ℝ :=
  if y ∈ halfBlockSet k x then 2 * Real.exp ε₀ / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))
  else 2 / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))
/-- Unfolding formula for `halfBlockChannel`. -/
lemma halfBlockChannel_def (k : ℕ) (ε₀ : ℝ) (x y : ZMod (2 * k)) : halfBlockChannel k ε₀ x y =
    if y ∈ halfBlockSet k x then 2 * Real.exp ε₀ / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))
    else 2 / ((2 * (k : ℝ)) * (1 + Real.exp ε₀)) := by rfl
/-- Pointwise evaluation of `halfBlockChannel`. -/
@[simp, grind =] lemma halfBlockChannel_apply (k : ℕ) (ε₀ : ℝ) (x y : ZMod (2 * k)) :
    halfBlockChannel k ε₀ x y =
      if y ∈ halfBlockSet k x then 2 * Real.exp ε₀ / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))
      else 2 / ((2 * (k : ℝ)) * (1 + Real.exp ε₀)) := by rfl
/-- Value of `halfBlockChannel` inside `halfBlockSet k x`. -/
lemma halfBlockChannel_mem (k : ℕ) (ε₀ : ℝ) {x y : ZMod (2 * k)} (hy : y ∈ halfBlockSet k x) :
    halfBlockChannel k ε₀ x y = 2 * Real.exp ε₀ / ((2 * (k : ℝ)) * (1 + Real.exp ε₀)) := by
  simp only [halfBlockChannel_apply, hy, ↓reduceIte]
/-- Value of `halfBlockChannel` outside `halfBlockSet k x`. -/
lemma halfBlockChannel_notMem (k : ℕ) (ε₀ : ℝ) {x y : ZMod (2 * k)} (hy : y ∉ halfBlockSet k x) :
    halfBlockChannel k ε₀ x y = 2 / ((2 * (k : ℝ)) * (1 + Real.exp ε₀)) := by
  simp only [halfBlockChannel_apply, hy, ↓reduceIte]
private lemma halfBlockDenom_pos (k : ℕ) [NeZero k] (ε₀ : ℝ) :
    0 < (2 * (k : ℝ)) * (1 + Real.exp ε₀) :=
  mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.pos_of_neZero k)))
    (by linarith [Real.exp_pos ε₀])
/-- `halfBlockChannel k ε₀` is a discrete Markov kernel for $k \ge 1$. -/
theorem halfBlockChannel_isDiscreteMarkovKernel (k : ℕ) (ε₀ : ℝ) [NeZero k] :
    IsDiscreteMarkovKernel (halfBlockChannel k ε₀) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_neZero k)
  have h1lam : 0 < 1 + Real.exp ε₀ := by linarith [Real.exp_pos ε₀]
  have hden := halfBlockDenom_pos k ε₀; rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ by rw [halfBlockChannel_apply]; split_ifs <;> positivity, fun x ↦ ?_⟩
  rw [← Finset.sum_add_sum_compl (halfBlockSet k x),
    Finset.sum_congr rfl fun y hy ↦ halfBlockChannel_mem k ε₀ hy,
    Finset.sum_congr rfl fun y hy ↦ halfBlockChannel_notMem k ε₀ (Finset.mem_compl.mp hy),
    Finset.sum_const, Finset.sum_const, halfBlockSet_card, halfBlockSet_compl_card,
    nsmul_eq_mul, nsmul_eq_mul]; field_simp; ring
/-- `halfBlockChannel k ε₀` has full support for $k \ge 1$. -/
theorem halfBlockChannel_hasFullSupport (k : ℕ) (ε₀ : ℝ) [NeZero k] :
    HasFullSupport (halfBlockChannel k ε₀) := hasFullSupport_iff.mpr fun x y ↦ by
  have hden := halfBlockDenom_pos k ε₀; rw [halfBlockChannel_apply]
  split_ifs <;> exact div_pos (by positivity) hden
/-- `halfBlockChannel k ε₀` is $\varepsilon_0$-LDP for $k \ge 1$ and $\varepsilon_0 \ge 0$. -/
theorem halfBlockChannel_isLDP (k : ℕ) [NeZero k] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    IsLDP (halfBlockChannel k ε₀) ε₀ := ⟨halfBlockChannel_isDiscreteMarkovKernel k ε₀,
  fun x x' y ↦ by
    have hden := halfBlockDenom_pos k ε₀; have hlam := Real.one_le_exp hε₀
    simp only [halfBlockChannel_apply]; split_ifs
    · exact le_mul_of_one_le_left (by positivity) hlam
    · rw [mul_div_assoc', show Real.exp ε₀ * 2 = 2 * Real.exp ε₀ by ring]
    · rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos ε₀]) hden.le
    · exact le_mul_of_one_le_left (by positivity) hlam⟩
/-- Pairwise likelihood ratio of `halfBlockChannel k ε₀` along $(a, a + k)$. -/
theorem pairwiseLR_halfBlockChannel (k : ℕ) [NeZero k] (ε₀ : ℝ) (a y : ZMod (2 * k)) :
    pairwiseLR (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) y =
      if y ∈ halfBlockSet k a then (Real.exp ε₀)⁻¹ else Real.exp ε₀ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have h1lam : 1 + Real.exp ε₀ ≠ 0 := by linarith [Real.exp_pos ε₀]
  have hexp := (Real.exp_pos ε₀).ne'; rw [pairwiseLR_apply]; by_cases hy : y ∈ halfBlockSet k a
  · have hyb : y ∉ halfBlockSet k (a + (k : ZMod (2 * k))) := by
      rwa [mem_halfBlockSet_opposite_iff_notMem, not_not]
    simp only [hy, ↓reduceIte, halfBlockChannel_notMem k ε₀ hyb, halfBlockChannel_mem k ε₀ hy]
    field_simp
  · have hyb := (mem_halfBlockSet_opposite_iff_notMem a y).mpr hy
    simp only [hy, ↓reduceIte, halfBlockChannel_mem k ε₀ hyb, halfBlockChannel_notMem k ε₀ hy]
    field_simp
/-- Exact pushforward likelihood-ratio law $\nu_{ab,2k}$ of `halfBlockChannel k ε₀`. -/
theorem lrPushforwardMeasure_halfBlockChannel (k : ℕ) [NeZero k] (ε₀ : ℝ)
    (a : ZMod (2 * k)) : lrPushforwardMeasure (halfBlockChannel k ε₀)
        (halfBlockChannel_isDiscreteMarkovKernel k ε₀) a (a + (k : ZMod (2 * k))) =
      ENNReal.ofReal (Real.exp ε₀ / (1 + Real.exp ε₀)) • Measure.dirac (Real.exp ε₀)⁻¹ +
        ENNReal.ofReal (1 / (1 + Real.exp ε₀)) • Measure.dirac (Real.exp ε₀) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have h1lam : 1 + Real.exp ε₀ ≠ 0 := by linarith [Real.exp_pos ε₀]
  have h1 : ∑ y ∈ halfBlockSet k a, ENNReal.ofReal (halfBlockChannel k ε₀ a y) •
        Measure.dirac (pairwiseLR (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) y) =
      ENNReal.ofReal (Real.exp ε₀ / (1 + Real.exp ε₀)) • Measure.dirac (Real.exp ε₀)⁻¹ := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ ENNReal.ofReal
          (2 * Real.exp ε₀ / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))) • Measure.dirac (Real.exp ε₀)⁻¹)
        (fun y hy ↦ by simp only [halfBlockChannel_mem k ε₀ hy, pairwiseLR_halfBlockChannel, hy,
          ↓reduceIte]), Finset.sum_const, halfBlockSet_card, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
      smul_smul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    congr 2; field_simp
  have h2 : ∑ y ∈ (halfBlockSet k a)ᶜ, ENNReal.ofReal (halfBlockChannel k ε₀ a y) •
        Measure.dirac (pairwiseLR (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) y) =
      ENNReal.ofReal (1 / (1 + Real.exp ε₀)) • Measure.dirac (Real.exp ε₀) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ ENNReal.ofReal
          (2 / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))) • Measure.dirac (Real.exp ε₀))
        (fun y hy ↦ by have hy' := Finset.mem_compl.mp hy; simp only [
          halfBlockChannel_notMem k ε₀ hy', pairwiseLR_halfBlockChannel, hy', ↓reduceIte]),
      Finset.sum_const, halfBlockSet_compl_card, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    congr 2; field_simp
  rw [lrPushforwardMeasure_eq_sum_dirac, ← Finset.sum_add_sum_compl (halfBlockSet k a), h1, h2]
/-- Pairwise $\chi^2$ divergence of `halfBlockChannel k ε₀` along $(a, a + k)$. -/
theorem pairwiseChiSq_halfBlockChannel (k : ℕ) [NeZero k] (ε₀ : ℝ) (a : ZMod (2 * k)) :
    pairwiseChiSq (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) =
      (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have h1lam : 1 + Real.exp ε₀ ≠ 0 := by linarith [Real.exp_pos ε₀]
  have hexp := (Real.exp_pos ε₀).ne'
  have h1 : ∑ y ∈ halfBlockSet k a, halfBlockChannel k ε₀ a y *
      (pairwiseLR (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) y - 1) ^ 2 =
      (k : ℝ) * ((2 * Real.exp ε₀ / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))) *
        ((Real.exp ε₀)⁻¹ - 1) ^ 2) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (2 * Real.exp ε₀ / ((2 * (k : ℝ)) *
        (1 + Real.exp ε₀))) * ((Real.exp ε₀)⁻¹ - 1) ^ 2) (fun y hy ↦ by
      simp only [halfBlockChannel_mem k ε₀ hy, pairwiseLR_halfBlockChannel, hy, ↓reduceIte]),
      Finset.sum_const, halfBlockSet_card, nsmul_eq_mul]
  have h2 : ∑ y ∈ (halfBlockSet k a)ᶜ, halfBlockChannel k ε₀ a y *
      (pairwiseLR (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) y - 1) ^ 2 =
      (k : ℝ) * ((2 / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))) * (Real.exp ε₀ - 1) ^ 2) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (2 / ((2 * (k : ℝ)) * (1 + Real.exp ε₀))) *
        (Real.exp ε₀ - 1) ^ 2) (fun y hy ↦ by
      have hy' := Finset.mem_compl.mp hy
      simp only [halfBlockChannel_notMem k ε₀ hy', pairwiseLR_halfBlockChannel, hy',
        ↓reduceIte]), Finset.sum_const, halfBlockSet_compl_card, nsmul_eq_mul]
  rw [pairwiseChiSq_eq_sum_mul_sq_sub_one (halfBlockChannel_hasFullSupport k ε₀),
    ← Finset.sum_add_sum_compl (halfBlockSet k a), h1, h2]; field_simp; ring
/-- Worst-case pairwise $\chi^2$ of `halfBlockChannel k ε₀` equals $(\lambda - 1)^2 / \lambda$. -/
theorem maxPairwiseChiSq_halfBlockChannel (k : ℕ) [NeZero k] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    maxPairwiseChiSq (halfBlockChannel k ε₀) = (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
  have : Nontrivial (ZMod (2 * k)) := ⟨⟨0, 0 + (k : ZMod (2 * k)), halfBlock_opposite_ne 0⟩⟩
  refine le_antisymm (maxPairwiseChiSq_le_of_isLDP (halfBlockChannel_isLDP k hε₀)
    (halfBlockChannel_hasFullSupport k ε₀)) (pairwiseChiSq_halfBlockChannel k ε₀ 0 ▸
      pairwiseChiSq_le_maxPairwiseChiSq (halfBlockChannel k ε₀) (halfBlock_opposite_ne 0))
/-- The LR range of `halfBlockChannel k ε₀` along $(a, a + k)$ is $\{\lambda^{-1}, \lambda\}$. -/
theorem lrRange_halfBlockChannel (k : ℕ) [NeZero k] (ε₀ : ℝ) (a : ZMod (2 * k)) :
    let _ := Classical.decEq ℝ
    lrRange (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) =
      {(Real.exp ε₀)⁻¹, Real.exp ε₀} := by
  classical
  have h1 := (mem_halfBlockSet_iff k a a).mpr ⟨⟨0, Nat.pos_of_neZero k⟩, by simp⟩
  have h2 : a + (k : ZMod (2 * k)) ∉ halfBlockSet k a :=
    (mem_halfBlockSet_opposite_iff_notMem a _).mp
      ((mem_halfBlockSet_iff k _ _).mpr ⟨⟨0, Nat.pos_of_neZero k⟩, by simp⟩)
  ext r; simp only [mem_lrRange_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, pairwiseLR_halfBlockChannel]; split_ifs <;> simp, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  exacts [⟨a, by simp only [pairwiseLR_halfBlockChannel, h1, ↓reduceIte]⟩,
    ⟨a + (k : ZMod (2 * k)), by simp only [pairwiseLR_halfBlockChannel, h2, ↓reduceIte]⟩]
/-- When $\varepsilon_0 > 0$, `lrRange (halfBlockChannel k ε₀) a (a + k)` has cardinality $2$. -/
theorem lrRange_card_halfBlockChannel (k : ℕ) [NeZero k] {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (a : ZMod (2 * k)) :
    (lrRange (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k)))).card = 2 := by
  classical
  have hlam := Real.one_lt_exp_iff.mpr hε₀
  have heq := lrRange_halfBlockChannel k ε₀ a; dsimp only at heq
  rw [heq, Finset.card_pair ((inv_lt_iff_one_lt_mul₀ (Real.exp_pos ε₀)).mpr (by nlinarith)).ne]

/-- The sufficient quotient statistic $K(N) := \sum_{y \notin A_a} N_y$. -/
def halfBlockComplCount (k : ℕ) [NeZero k] {n : ℕ} (a : ZMod (2 * k))
    (N : ValidHist (Y := ZMod (2 * k)) n) : ℕ := ∑ y ∈ (halfBlockSet k a)ᶜ, N.1 y
/-- Unfolding formula for `halfBlockComplCount`. -/
lemma halfBlockComplCount_def (k : ℕ) [NeZero k] {n : ℕ} (a : ZMod (2 * k))
    (N : ValidHist (Y := ZMod (2 * k)) n) :
    halfBlockComplCount k a N = ∑ y ∈ (halfBlockSet k a)ᶜ, N.1 y := by rfl
/-- Partition identity `∑ y ∈ halfBlockSet k a, N.1 y + halfBlockComplCount k a N = n`. -/
lemma sum_halfBlockSet_add_halfBlockComplCount (k : ℕ) [NeZero k] {n : ℕ} (a : ZMod (2 * k))
    (N : ValidHist (Y := ZMod (2 * k)) n) :
    (∑ y ∈ halfBlockSet k a, N.1 y) + halfBlockComplCount k a N = n := by
  rw [halfBlockComplCount_def, Finset.sum_add_sum_compl, N.2]
/-- `halfBlockComplCount k a N ≤ n` for every $n$-user histogram `N`. -/
lemma halfBlockComplCount_le (k : ℕ) [NeZero k] {n : ℕ} (a : ZMod (2 * k))
    (N : ValidHist (Y := ZMod (2 * k)) n) : halfBlockComplCount k a N ≤ n := by
  have h := sum_halfBlockSet_add_halfBlockComplCount k a N; omega
/-- Evaluating `halfBlockComplCount k a` on `tupleToHist y`. -/
lemma halfBlockComplCount_tupleToHist (k : ℕ) [NeZero k] {n : ℕ} (a : ZMod (2 * k))
    (y : Fin n → ZMod (2 * k)) : halfBlockComplCount k a (tupleToHist y) =
      (Finset.univ.filter fun i : Fin n ↦ y i ∉ halfBlockSet k a).card := by
  rw [halfBlockComplCount_def, show ∑ z ∈ (halfBlockSet k a)ᶜ, (tupleToHist y).1 z =
    ∑ z ∈ (halfBlockSet k a)ᶜ, (Finset.univ.filter fun i : Fin n ↦ y i = z).card from rfl,
    ← Finset.card_biUnion (fun _ _ _ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]; congr 1; ext i
  simp only [Finset.mem_biUnion, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hz, hyz⟩ ↦ hyz ▸ hz, fun hi ↦ ⟨y i, hi, rfl⟩⟩
/-- Exact binomial distribution of `halfBlockComplCount k a` under `nullHistDist`. -/
theorem sum_nullHistDist_halfBlockComplCount_eq_binomial (k : ℕ) [NeZero k] (ε₀ : ℝ)
    (a : ZMod (2 * k)) (n j : ℕ) :
    ∑ N ∈ Finset.univ.filter (fun N : ValidHist (Y := ZMod (2 * k)) n ↦
        halfBlockComplCount k a N = j), nullHistDist (halfBlockChannel k ε₀) a n N =
      (n.choose j : ℝ) * (1 / (1 + Real.exp ε₀)) ^ j *
        (1 - 1 / (1 + Real.exp ε₀)) ^ (n - j) := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_neZero k)
  have h1lam : 0 < 1 + Real.exp ε₀ := by linarith [Real.exp_pos ε₀]
  have hq_in : ∑ z ∈ halfBlockSet k a, halfBlockChannel k ε₀ a z = 1 - 1 / (1 + Real.exp ε₀) := by
    rw [Finset.sum_congr rfl fun z hz ↦ halfBlockChannel_mem k ε₀ hz, Finset.sum_const,
      halfBlockSet_card, nsmul_eq_mul]; field_simp; ring
  have hq_out : ∑ z ∈ (halfBlockSet k a)ᶜ, halfBlockChannel k ε₀ a z = 1 / (1 + Real.exp ε₀) := by
    have htot := (halfBlockChannel_isDiscreteMarkovKernel k ε₀).sum_eq_one a
    rw [← Finset.sum_add_sum_compl (halfBlockSet k a), hq_in] at htot; linarith
  let badSet : (Fin n → ZMod (2 * k)) → Finset (Fin n) :=
    fun y ↦ Finset.univ.filter fun i : Fin n ↦ y i ∉ halfBlockSet k a
  have hset : (Finset.univ.filter fun N : ValidHist (Y := ZMod (2 * k)) n ↦
        halfBlockComplCount k a N = j).biUnion
          (fun N ↦ Finset.univ.filter fun y : Fin n → ZMod (2 * k) ↦ tupleToHist y = N) =
      Finset.univ.filter fun y : Fin n → ZMod (2 * k) ↦ (badSet y).card = j := by
    ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, badSet]
    exact ⟨fun ⟨_, hNj, hy⟩ ↦ by rw [← hy] at hNj; rwa [← halfBlockComplCount_tupleToHist],
      fun hj ↦ ⟨tupleToHist y, by rwa [halfBlockComplCount_tupleToHist], rfl⟩⟩
  simp only [nullHistDist_def]
  rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)), hset,
    ← Finset.sum_fiberwise_of_maps_to (g := badSet)
      (t := (Finset.univ : Finset (Fin n)).powersetCard j) (fun y hy ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩),
    Finset.sum_congr rfl (g := fun _ ↦ (1 / (1 + Real.exp ε₀)) ^ j *
      (1 - 1 / (1 + Real.exp ε₀)) ^ (n - j)) fun S hS ↦ ?_,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]
  have hScard := (Finset.mem_powersetCard.mp hS).2
  have hpi : ((Finset.univ.filter fun y : Fin n → ZMod (2 * k) ↦ (badSet y).card = j).filter
      fun y ↦ badSet y = S) = Fintype.piFinset fun i : Fin n ↦
      if i ∈ S then (halfBlockSet k a)ᶜ else halfBlockSet k a := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun ⟨_, rfl⟩ i ↦ ?_, fun hy ↦ ?_⟩
    · by_cases hi : i ∈ badSet y
      · simp only [hi, ↓reduceIte, Finset.mem_compl]; exact (Finset.mem_filter.mp hi).2
      · simp only [hi, ↓reduceIte]; by_contra hnot
        exact hi (Finset.mem_filter.mpr ⟨mem_univ _, hnot⟩)
    · have hbad : badSet y = S := by
        ext i; have hyi := hy i; simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs at hyi with hi
        · simp only [Finset.mem_compl] at hyi; exact ⟨fun _ ↦ hi, fun _ ↦ hyi⟩
        · exact ⟨fun hnot ↦ absurd hyi hnot, fun hmem ↦ absurd hmem hi⟩
      exact ⟨hbad.symm ▸ hScard, hbad⟩
  have hc_card : (Finset.univ.filter fun i : Fin n ↦ i ∉ S).card = n - j := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ i ∈ S)
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
      Fintype.card_fin, hScard] at h; omega
  rw [hpi]; simp only [nullTupleDist_def]; rw [← Finset.prod_univ_sum,
    Finset.prod_congr rfl (g := fun i : Fin n ↦ if i ∈ S then 1 / (1 + Real.exp ε₀)
      else 1 - 1 / (1 + Real.exp ε₀)) (fun i _ ↦ by split_ifs; exacts [hq_out, hq_in]),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hScard, hc_card]
/-- Pushforward law: `halfBlockComplCount k a` has law `binomial n ((1 + exp ε₀)⁻¹)`. -/
theorem map_halfBlockComplCount_nullHistDist_eq_binomial (k : ℕ) [NeZero k] (ε₀ : ℝ)
    (a : ZMod (2 * k)) (n : ℕ) :
    let _ : MeasurableSpace (ValidHist (Y := ZMod (2 * k)) n) := ⊤
    let μNull := (@IsProbDist.toPMF _ _ _
      (isProbDist_nullHistDist (halfBlockChannel_isDiscreteMarkovKernel k ε₀) a n)).toMeasure
    Measure.map (halfBlockComplCount k a) μNull = ProbabilityTheory.binomial n
      ⟨1 / (1 + Real.exp ε₀), by positivity,
        div_le_one_of_le₀ (by linarith [Real.exp_pos ε₀]) (by positivity)⟩ := by
  let _ : MeasurableSpace (ValidHist (Y := ZMod (2 * k)) n) := ⊤
  let _ : MeasurableSingletonClass (ValidHist (Y := ZMod (2 * k)) n) := ⟨fun _ ↦ trivial⟩
  let hProb := isProbDist_nullHistDist (halfBlockChannel_isDiscreteMarkovKernel k ε₀) a n
  refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton j),
    ProbabilityTheory.binomial_real_singleton, show halfBlockComplCount k a ⁻¹' {j} =
      ((Finset.univ.filter fun N : ValidHist (Y := ZMod (2 * k)) n ↦
        halfBlockComplCount k a N = j) : Set (ValidHist (Y := ZMod (2 * k)) n)) by ext N; simp,
    hProb.measureReal_toMeasure_toPMF_finset]
  exact sum_nullHistDist_halfBlockComplCount_eq_binomial k ε₀ a n j
/-- Exact canonical likelihood ratio of `halfBlockChannel k ε₀` along $(a, a + k)$. -/
theorem canonicalLR_halfBlockChannel (k : ℕ) [NeZero k] (ε₀ : ℝ) {n : ℕ} (hn : n ≠ 0)
    (a : ZMod (2 * k)) (N : ValidHist (Y := ZMod (2 * k)) n) :
    canonicalLR (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) N = (Real.exp ε₀)⁻¹ +
      (halfBlockComplCount k a N : ℝ) / (n : ℝ) * (Real.exp ε₀ - (Real.exp ε₀)⁻¹) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ y ∈ halfBlockSet k a, (N.1 y : ℝ) *
      pairwiseLR (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) y =
      ((∑ y ∈ halfBlockSet k a, N.1 y : ℕ) : ℝ) * (Real.exp ε₀)⁻¹ := by
    rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun y hy ↦ by
      simp only [pairwiseLR_halfBlockChannel, hy, ↓reduceIte]
  have h2 : ∑ y ∈ (halfBlockSet k a)ᶜ, (N.1 y : ℝ) *
      pairwiseLR (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) y =
      (halfBlockComplCount k a N : ℝ) * Real.exp ε₀ := by
    rw [halfBlockComplCount_def, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy ↦ by
      have hy' := Finset.mem_compl.mp hy; simp only [pairwiseLR_halfBlockChannel, hy', ↓reduceIte]
  have hcast : ((∑ y ∈ halfBlockSet k a, N.1 y : ℕ) : ℝ) +
      (halfBlockComplCount k a N : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_halfBlockSet_add_halfBlockComplCount k a N
  rw [canonicalLR_def, ← Finset.sum_add_sum_compl (halfBlockSet k a), h1, h2,
    show ((∑ y ∈ halfBlockSet k a, N.1 y : ℕ) : ℝ) = (n : ℝ) - (halfBlockComplCount k a N : ℝ)
      by linarith]; field_simp; ring
/-- Exact one-sided privacy curve of `halfBlockChannel k ε₀` along $(a, a + k)$. -/
theorem oneSidedPrivacyCurve_halfBlockChannel (k : ℕ) [NeZero k] (ε₀ : ℝ)
    (a : ZMod (2 * k)) {n : ℕ} (i₀ : Fin n) (ε : ℝ) :
    oneSidedPrivacyCurve (nullHistDist (halfBlockChannel k ε₀) a n)
        (altHistDist (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) i₀) ε =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (1 / (1 + Real.exp ε₀)) ^ j *
        (1 - 1 / (1 + Real.exp ε₀)) ^ (n - j) * max ((Real.exp ε₀)⁻¹ +
          (j : ℝ) / (n : ℝ) * (Real.exp ε₀ - (Real.exp ε₀)⁻¹) - Real.exp ε) 0 := by
  have hn_ne := (Fin.pos i₀).ne'
  have hNull := isProbDist_nullHistDist (halfBlockChannel_isDiscreteMarkovKernel k ε₀) a n
  rw [oneSidedPrivacyCurve_eq_sum_mul_posPart hNull.nonneg _
    (altHistDist_eq_canonicalLR_mul_nullHistDist (halfBlockChannel_hasFullSupport k ε₀)
      a (a + (k : ZMod (2 * k))) i₀) ε,
    ← Finset.sum_fiberwise_of_maps_to (g := halfBlockComplCount k a) (t := Finset.range (n + 1))
      (fun N _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (halfBlockComplCount_le k a N)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun N ↦ nullHistDist (halfBlockChannel k ε₀) a n N *
        max ((Real.exp ε₀)⁻¹ + (j : ℝ) / (n : ℝ) *
          (Real.exp ε₀ - (Real.exp ε₀)⁻¹) - Real.exp ε) 0)
      (fun N hN ↦ by
        rw [canonicalLR_halfBlockChannel k ε₀ hn_ne a N, (Finset.mem_filter.mp hN).2]),
    ← Finset.sum_mul, sum_nullHistDist_halfBlockComplCount_eq_binomial k ε₀ a n j]
/-- Pushforward LR law equality between `halfBlockChannel k ε₀` and `grrChannel 2 ε₀`. -/
theorem lrPushforwardMeasure_halfBlockChannel_eq_grr_two (k : ℕ) [NeZero k] (ε₀ : ℝ)
    (a : ZMod (2 * k)) : lrPushforwardMeasure (halfBlockChannel k ε₀)
        (halfBlockChannel_isDiscreteMarkovKernel k ε₀) a (a + (k : ZMod (2 * k))) =
      lrPushforwardMeasure (grrChannel 2 ε₀)
        (grrChannel_isDiscreteMarkovKernel 2 ε₀ (by decide)) (0 : Fin 2) (1 : Fin 2) := by
  have hden : Real.exp ε₀ + ((2 : ℕ) : ℝ) - 1 = 1 + Real.exp ε₀ := by norm_num; ring
  have h1lam : 1 + Real.exp ε₀ ≠ 0 := by linarith [Real.exp_pos ε₀]
  have hexp := (Real.exp_pos ε₀).ne'
  rw [lrPushforwardMeasure_halfBlockChannel, lrPushforwardMeasure_eq_sum_dirac, Fin.sum_univ_two,
    pairwiseLR_apply, pairwiseLR_apply]
  simp only [grrChannel_self, grrChannel_of_ne 2 ε₀ (by decide : (1 : Fin 2) ≠ 0),
    grrChannel_of_ne 2 ε₀ (by decide : (0 : Fin 2) ≠ 1), hden]; congr 2 <;> · field_simp
/-- The one-sided privacy curve of `halfBlockChannel k ε₀` equals that of `grrChannel 2 ε₀`. -/
theorem oneSidedPrivacyCurve_halfBlockChannel_eq_grr_two (k : ℕ) [NeZero k] (ε₀ : ℝ)
    (a : ZMod (2 * k)) {n : ℕ} (i₀ : Fin n) (ε : ℝ) :
    oneSidedPrivacyCurve (nullHistDist (halfBlockChannel k ε₀) a n)
        (altHistDist (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) i₀) ε =
      oneSidedPrivacyCurve (nullHistDist (grrChannel 2 ε₀) (0 : Fin 2) n)
        (altHistDist (grrChannel 2 ε₀) (0 : Fin 2) (1 : Fin 2) i₀) ε :=
  oneSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq
    (halfBlockChannel_isDiscreteMarkovKernel k ε₀) (halfBlockChannel_hasFullSupport k ε₀)
    (grrChannel_isDiscreteMarkovKernel 2 ε₀ (by decide))
    (grrChannel_hasFullSupport 2 ε₀ (by decide)) a (a + (k : ZMod (2 * k))) 0 1
    (lrPushforwardMeasure_halfBlockChannel_eq_grr_two k ε₀ a) i₀ ε
/-- The two-sided privacy curve of `halfBlockChannel k ε₀` equals that of `grrChannel 2 ε₀`. -/
theorem twoSidedPrivacyCurve_halfBlockChannel_eq_grr_two (k : ℕ) [NeZero k] (ε₀ : ℝ)
    (a : ZMod (2 * k)) {n : ℕ} (i₀ : Fin n) (ε : ℝ) :
    twoSidedPrivacyCurve (nullHistDist (halfBlockChannel k ε₀) a n)
        (altHistDist (halfBlockChannel k ε₀) a (a + (k : ZMod (2 * k))) i₀) ε =
      twoSidedPrivacyCurve (nullHistDist (grrChannel 2 ε₀) (0 : Fin 2) n)
        (altHistDist (grrChannel 2 ε₀) (0 : Fin 2) (1 : Fin 2) i₀) ε :=
  twoSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq
    (halfBlockChannel_isDiscreteMarkovKernel k ε₀) (halfBlockChannel_hasFullSupport k ε₀)
    (grrChannel_isDiscreteMarkovKernel 2 ε₀ (by decide))
    (grrChannel_hasFullSupport 2 ε₀ (by decide)) a (a + (k : ZMod (2 * k))) 0 1
    (lrPushforwardMeasure_halfBlockChannel_eq_grr_two k ε₀ a) i₀ ε
/-- Canonical Gaussian/GDP scale of `halfBlockChannel k ε₀` along $(a, a + k)$. -/
theorem canonicalGaussianScale_halfBlockChannel (k : ℕ) [NeZero k] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (n : ℕ) (a : ZMod (2 * k)) : canonicalGaussianScale (halfBlockChannel k ε₀) n a
      (a + (k : ZMod (2 * k))) = (Real.exp ε₀ - 1) / √(Real.exp ε₀ * (n : ℝ)) := by
  have := Real.one_le_exp hε₀; rw [canonicalGaussianScale_def, pairwiseChiSq_halfBlockChannel,
    div_div, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]
/-- Worst-case canonical Gaussian/GDP scale of `halfBlockChannel k ε₀`. -/
theorem maxCanonicalGaussianScale_halfBlockChannel (k : ℕ) [NeZero k] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (n : ℕ) : maxCanonicalGaussianScale (halfBlockChannel k ε₀) n =
      (Real.exp ε₀ - 1) / √(Real.exp ε₀ * (n : ℝ)) := by
  have := Real.one_le_exp hε₀; rw [maxCanonicalGaussianScale_def,
    maxPairwiseChiSq_halfBlockChannel k hε₀, div_div, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by linarith)]

/-- Pairwise likelihood ratio of `grrChannel d ε₀` for $a \ne b$. -/
theorem pairwiseLR_grrChannel (d : ℕ) (ε₀ : ℝ) {a b : Fin d} (hab : a ≠ b) (y : Fin d) :
    pairwiseLR (grrChannel d ε₀) a b y =
      if y = a then (Real.exp ε₀)⁻¹ else if y = b then Real.exp ε₀ else 1 := by
  have hd : 2 ≤ d := by
    simpa [Fintype.card_fin] using Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩)
  have hden := (grrDenom_pos (d := d) (by omega) ε₀).ne'; have hexp := (Real.exp_pos ε₀).ne'
  rw [pairwiseLR_apply]; by_cases hya : y = a
  · rw [hya, grrChannel_of_ne d ε₀ hab, grrChannel_self]; simp only [↓reduceIte]; field_simp
  · by_cases hyb : y = b
    · rw [hyb, grrChannel_self, grrChannel_of_ne d ε₀ hab.symm]
      simp only [hab.symm, ↓reduceIte]; field_simp
    · rw [grrChannel_of_ne d ε₀ hyb, grrChannel_of_ne d ε₀ hya]
      simp only [hya, hyb, ↓reduceIte]; field_simp
/-- Every LR value of `grrChannel d ε₀` for $a \ne b$ lies in $\{\lambda^{-1}, 1, \lambda\}$. -/
theorem pairwiseLR_grrChannel_mem (d : ℕ) (ε₀ : ℝ) {a b : Fin d} (hab : a ≠ b) (y : Fin d) :
    pairwiseLR (grrChannel d ε₀) a b y ∈ ({(Real.exp ε₀)⁻¹, 1, Real.exp ε₀} : Set ℝ) := by
  rw [pairwiseLR_grrChannel d ε₀ hab y]; split_ifs <;> simp
/-- Exact pushforward likelihood-ratio law $\nu_{ab,d}$ of `grrChannel d ε₀` for $d \ge 2$. -/
theorem lrPushforwardMeasure_grrChannel {d : ℕ} (hd : 2 ≤ d) (ε₀ : ℝ) {a b : Fin d}
    (hab : a ≠ b) : lrPushforwardMeasure (grrChannel d ε₀)
        (grrChannel_isDiscreteMarkovKernel d ε₀ (by omega)) a b =
      ENNReal.ofReal (Real.exp ε₀ / (Real.exp ε₀ + (d : ℝ) - 1)) • Measure.dirac (Real.exp ε₀)⁻¹ +
        ENNReal.ofReal (((d : ℝ) - 2) / (Real.exp ε₀ + (d : ℝ) - 1)) • Measure.dirac 1 +
        ENNReal.ofReal (1 / (Real.exp ε₀ + (d : ℝ) - 1)) • Measure.dirac (Real.exp ε₀) := by
  have hb := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hcard : ((Finset.univ.erase a).erase b).card = d - 2 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]; omega
  rw [lrPushforwardMeasure_eq_sum_dirac, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hb,
    Finset.sum_congr rfl (g := fun _ ↦ ENNReal.ofReal (1 / (Real.exp ε₀ + (d : ℝ) - 1)) •
      Measure.dirac 1) (fun y hy ↦ by
        have hyb := (Finset.mem_erase.mp hy).1
        have hya := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        simp only [grrChannel_of_ne d ε₀ hya, pairwiseLR_grrChannel d ε₀ hab y, hya, hyb,
          ↓reduceIte]),
    Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub hd, Nat.cast_ofNat, grrChannel_self,
    grrChannel_of_ne d ε₀ hab.symm, pairwiseLR_grrChannel d ε₀ hab a,
    pairwiseLR_grrChannel d ε₀ hab b]
  simp only [↓reduceIte, hab.symm, show ((d : ℝ) - 2) * (1 / (Real.exp ε₀ + (d : ℝ) - 1)) =
    ((d : ℝ) - 2) / (Real.exp ε₀ + (d : ℝ) - 1) by ring]; abel
/-- Weak convergence $\nu_{ab,d} \Rightarrow \delta_1$ of `grrChannel` as $d \to \infty$. -/
theorem tendsto_lrPushforwardMeasure_grrChannel (ε₀ : ℝ)
    (a b : ∀ d : ℕ, Fin (d + 2)) (hab : ∀ d : ℕ, a d ≠ b d) :
    Tendsto (fun d : ℕ ↦ (lrPushforwardMeasure (grrChannel (d + 2) ε₀)
      (grrChannel_isDiscreteMarkovKernel (d + 2) ε₀ (by omega)) (a d) (b d)).toProbabilityMeasure)
      atTop (𝓝 (Measure.dirac (1 : ℝ)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f; simp only [Measure.coe_toProbabilityMeasure]
  have hint_eq (d : ℕ) : ∫ r, f r ∂(lrPushforwardMeasure (grrChannel (d + 2) ε₀)
        (grrChannel_isDiscreteMarkovKernel (d + 2) ε₀ (by omega)) (a d) (b d)) =
      (Real.exp ε₀ / (1 + Real.exp ε₀ + (d : ℝ))) * f (Real.exp ε₀)⁻¹ +
        (1 / (1 + Real.exp ε₀ + (d : ℝ))) * f (Real.exp ε₀) +
        ((d : ℝ) / (1 + Real.exp ε₀ + (d : ℝ))) * f 1 := by
    have hb := Finset.mem_erase.mpr ⟨(hab d).symm, Finset.mem_univ (b d)⟩
    have hc : ((Finset.univ.erase (a d)).erase (b d)).card = d := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ (a d)),
        Finset.card_univ, Fintype.card_fin]; omega
    rw [integral_lrPushforwardMeasure _ _ _ _ f.continuous.measurable,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (a d)),
      ← Finset.add_sum_erase (Finset.univ.erase (a d)) _ hb,
      Finset.sum_congr rfl (g := fun _ ↦ (1 / (Real.exp ε₀ + ((d + 2 : ℕ) : ℝ) - 1)) * f 1)
        (fun y hy ↦ by
          have hyb := (Finset.mem_erase.mp hy).1
          have hya := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          simp only [grrChannel_of_ne _ ε₀ hya, pairwiseLR_grrChannel _ ε₀ (hab d) y, hya, hyb,
            ↓reduceIte]),
      Finset.sum_const, hc, nsmul_eq_mul, grrChannel_self, grrChannel_of_ne _ ε₀ (hab d).symm,
      pairwiseLR_grrChannel _ ε₀ (hab d) (a d), pairwiseLR_grrChannel _ ε₀ (hab d) (b d)]
    simp only [↓reduceIte, (hab d).symm, show Real.exp ε₀ + ((d + 2 : ℕ) : ℝ) - 1 =
      1 + Real.exp ε₀ + (d : ℝ) by push_cast; ring]; ring
  simp_rw [hint_eq]; rw [integral_dirac]
  have hden_lim : Tendsto (fun d : ℕ ↦ 1 + Real.exp ε₀ + (d : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have h2_lim : Tendsto (fun d : ℕ ↦ (d : ℝ) / (1 + Real.exp ε₀ + (d : ℝ))) atTop (𝓝 1) := by
    have hlim' := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 1 + Real.exp ε₀)).div_atTop hden_lim)
    rw [sub_zero] at hlim'; refine hlim'.congr' (Filter.Eventually.of_forall fun d ↦ ?_)
    have : 1 + Real.exp ε₀ + (d : ℝ) ≠ 0 := by linarith [Real.exp_pos ε₀]
    field_simp; ring
  simpa using ((((tendsto_const_nhds (x := Real.exp ε₀)).div_atTop hden_lim).mul
    tendsto_const_nhds).add (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_lim).mul
      tendsto_const_nhds)).add (h2_lim.mul tendsto_const_nhds)
/-- Weak convergence $\nu_{ab,d} \Rightarrow \delta_1$ via `TendstoInDistribution`. -/
theorem tendstoInDistribution_pairwiseLR_grrChannel (ε₀ : ℝ)
    (a b : ∀ d : ℕ, Fin (d + 2)) (hab : ∀ d : ℕ, a d ≠ b d) :
    TendstoInDistribution (fun d : ℕ ↦ pairwiseLR (grrChannel (d + 2) ε₀) (a d) (b d)) atTop
      (fun _ : Unit ↦ (1 : ℝ))
      (fun d : ℕ ↦ (grrChannel_isDiscreteMarkovKernel (d + 2) ε₀ (by omega)).toMeasure (a d))
      (Measure.dirac ()) := by
  refine ⟨fun _ ↦ AEMeasurable.of_discrete, measurable_const.aemeasurable, ?_⟩
  rw [show (fun d : ℕ ↦ (⟨((grrChannel_isDiscreteMarkovKernel (d + 2) ε₀ (by omega)).toMeasure
      (a d)).map (pairwiseLR (grrChannel (d + 2) ε₀) (a d) (b d)), inferInstance⟩ :
    ProbabilityMeasure ℝ)) = fun d ↦ (lrPushforwardMeasure (grrChannel (d + 2) ε₀)
      (grrChannel_isDiscreteMarkovKernel (d + 2) ε₀ (by omega)) (a d) (b d)).toProbabilityMeasure
    from funext fun d ↦ by ext : 1; exact toMeasure_map_pairwiseLR_eq _ _ (a d) (b d),
    show (⟨(Measure.dirac ()).map (fun _ : Unit ↦ (1 : ℝ)), inferInstance⟩ :
      ProbabilityMeasure ℝ) = (Measure.dirac (1 : ℝ)).toProbabilityMeasure
    from by ext : 1; exact Measure.map_dirac' measurable_const _]
  exact tendsto_lrPushforwardMeasure_grrChannel ε₀ a b hab
/-- Exact pairwise $\chi^2$ divergence of `grrChannel d ε₀` for $a \ne b$. -/
theorem pairwiseChiSq_grrChannel (d : ℕ) (ε₀ : ℝ) {a b : Fin d} (hab : a ≠ b) :
    pairwiseChiSq (grrChannel d ε₀) a b = (Real.exp ε₀ - 1) ^ 2 * (Real.exp ε₀ + 1) /
      (Real.exp ε₀ * (Real.exp ε₀ + (d : ℝ) - 1)) := by
  have hd : 2 ≤ d := by
    simpa [Fintype.card_fin] using Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩)
  have hden := (grrDenom_pos (d := d) (by omega) ε₀).ne'; have hexp := (Real.exp_pos ε₀).ne'
  have hb := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [pairwiseChiSq_eq_sum_mul_sq_sub_one (grrChannel_hasFullSupport d ε₀ (by omega)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hb, Finset.sum_eq_zero (fun y hy ↦ by
      have hyb := (Finset.mem_erase.mp hy).1
      have hya := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      simp only [pairwiseLR_grrChannel d ε₀ hab y, hya, hyb, ↓reduceIte, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]),
    add_zero, grrChannel_self, grrChannel_of_ne d ε₀ hab.symm,
    pairwiseLR_grrChannel d ε₀ hab a, pairwiseLR_grrChannel d ε₀ hab b]
  simp only [↓reduceIte, hab.symm]; field_simp; ring
/-- Worst-case pairwise $\chi^2$ divergence of `grrChannel d ε₀` for $d \ge 2$. -/
theorem maxPairwiseChiSq_grrChannel {d : ℕ} (hd : 2 ≤ d) (ε₀ : ℝ) :
    maxPairwiseChiSq (grrChannel d ε₀) = (Real.exp ε₀ - 1) ^ 2 * (Real.exp ε₀ + 1) /
      (Real.exp ε₀ * (Real.exp ε₀ + (d : ℝ) - 1)) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨a, b, hab, hmax⟩ := exists_eq_maxPairwiseChiSq (grrChannel d ε₀)
  rw [← hmax, pairwiseChiSq_grrChannel d ε₀ hab]
/-- Asymptotic $\Theta(d^{-1})$ bounds for `maxPairwiseChiSq (grrChannel d ε₀)`. -/
theorem maxPairwiseChiSq_grrChannel_theta_bounds {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {d : ℕ}, 2 ≤ d →
      c₁ / (d : ℝ) ≤ maxPairwiseChiSq (grrChannel d ε₀) ∧
        maxPairwiseChiSq (grrChannel d ε₀) ≤ c₂ / (d : ℝ) := by
  have hlam := Real.one_lt_exp_iff.mpr hε₀; have hlam_pos := Real.exp_pos ε₀
  have hnum : 0 < (Real.exp ε₀ - 1) ^ 2 * (Real.exp ε₀ + 1) := by positivity
  refine ⟨((Real.exp ε₀ - 1) ^ 2 * (Real.exp ε₀ + 1)) / (Real.exp ε₀ * (Real.exp ε₀ + 1)),
    ((Real.exp ε₀ - 1) ^ 2 * (Real.exp ε₀ + 1)) / (Real.exp ε₀ * (1 / 2)),
    by positivity, by positivity, fun {d} hd ↦ ?_⟩
  rw [maxPairwiseChiSq_grrChannel hd ε₀]; have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < Real.exp ε₀ + (d : ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩ <;> · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
                        exact mul_le_mul_of_nonneg_left (by nlinarith) hnum.le
/-- GRR is diluting: `maxPairwiseChiSq (grrChannel d ε₀) → 0` as $d \to \infty$. -/
theorem tendsto_maxPairwiseChiSq_grrChannel (ε₀ : ℝ) :
    Tendsto (fun d : ℕ ↦ maxPairwiseChiSq (grrChannel d ε₀)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun d : ℕ ↦ Real.exp ε₀ + (d : ℝ) - 1) atTop atTop :=
    ((tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add
      (tendsto_const_nhds (x := -1))).congr fun d ↦ by ring
  refine ((tendsto_const_nhds (x := (Real.exp ε₀ - 1) ^ 2 * (Real.exp ε₀ + 1))).div_atTop
    (tendsto_const_nhds.pos_mul_atTop (Real.exp_pos ε₀) hlin)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd; exact (maxPairwiseChiSq_grrChannel hd ε₀).symm
/-- When $\varepsilon_0 > 0$, $(\lambda - 1)^2 / \lambda > 0$. -/
lemma chiSq_bound_pos {ε₀ : ℝ} (hε₀ : 0 < ε₀) : 0 < (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
  have := Real.one_lt_exp_iff.mpr hε₀; positivity
/-- The half-block family has constant `limsup` equal to $(\lambda - 1)^2 / \lambda$. -/
theorem limsup_maxPairwiseChiSq_halfBlockChannel {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    Filter.atTop.limsup (fun k : ℕ ↦ maxPairwiseChiSq (halfBlockChannel (k + 1) ε₀)) =
      (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
  rw [show (fun k : ℕ ↦ maxPairwiseChiSq (halfBlockChannel (k + 1) ε₀)) = fun _ ↦
    (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ from funext fun k ↦
      maxPairwiseChiSq_halfBlockChannel (k + 1) hε₀, Filter.limsup_const]
/-- For $\varepsilon_0 > 0$, `maxPairwiseChiSq (halfBlockChannel (k + 1) ε₀)` does not tend
to $0$. -/
theorem not_tendsto_maxPairwiseChiSq_halfBlockChannel {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ¬ Tendsto (fun k : ℕ ↦ maxPairwiseChiSq (halfBlockChannel (k + 1) ε₀)) atTop (𝓝 0) := fun h ↦
  by linarith [tendsto_nhds_unique tendsto_const_nhds
       (h.congr fun k ↦ maxPairwiseChiSq_halfBlockChannel (k + 1) hε₀.le), chiSq_bound_pos hε₀]

/-- Interpolating channel on `ZMod (2 * k) ⊕ Fin m`. -/
noncomputable def interpHalfBlockChannel (k m : ℕ) (θ ε₀ : ℝ)
    (x y : ZMod (2 * k) ⊕ Fin m) : ℝ := match x, y with
  | Sum.inl a, Sum.inl z => θ * halfBlockChannel k ε₀ a z | Sum.inl _, Sum.inr _ => (1 - θ) / m
  | Sum.inr _, Sum.inl _ => θ / ((2 * k : ℕ) : ℝ) | Sum.inr _, Sum.inr _ => (1 - θ) / (m : ℝ)
/-- Unfolding formula for `interpHalfBlockChannel`. -/
lemma interpHalfBlockChannel_def (k m : ℕ) (θ ε₀ : ℝ) (x y : ZMod (2 * k) ⊕ Fin m) :
    interpHalfBlockChannel k m θ ε₀ x y = match x, y with
      | Sum.inl a, Sum.inl z => θ * halfBlockChannel k ε₀ a z
      | Sum.inl _, Sum.inr _ => (1 - θ) / m | Sum.inr _, Sum.inl _ => θ / ((2 * k : ℕ) : ℝ)
      | Sum.inr _, Sum.inr _ => (1 - θ) / m := by rfl
/-- Evaluation of `interpHalfBlockChannel` on `(Sum.inl a, Sum.inl z)`. -/
@[simp, grind =] lemma interpHalfBlockChannel_inl_inl (k m : ℕ) (θ ε₀ : ℝ) (a z : ZMod (2 * k)) :
    interpHalfBlockChannel k m θ ε₀ (Sum.inl a) (Sum.inl z) =
      θ * halfBlockChannel k ε₀ a z := by rfl
/-- Evaluation of `interpHalfBlockChannel` on `(Sum.inl a, Sum.inr j)`. -/
@[simp, grind =] lemma interpHalfBlockChannel_inl_inr (k m : ℕ) (θ ε₀ : ℝ) (a : ZMod (2 * k))
    (j : Fin m) : interpHalfBlockChannel k m θ ε₀ (Sum.inl a) (Sum.inr j) =
      (1 - θ) / (m : ℝ) := by rfl
/-- Evaluation of `interpHalfBlockChannel` on `(Sum.inr i, Sum.inl z)`. -/
@[simp, grind =] lemma interpHalfBlockChannel_inr_inl (k m : ℕ) (θ ε₀ : ℝ) (i : Fin m)
    (z : ZMod (2 * k)) : interpHalfBlockChannel k m θ ε₀ (Sum.inr i) (Sum.inl z) =
      θ / ((2 * k : ℕ) : ℝ) := by rfl
/-- Evaluation of `interpHalfBlockChannel` on `(Sum.inr i, Sum.inr j)`. -/
@[simp, grind =] lemma interpHalfBlockChannel_inr_inr (k m : ℕ) (θ ε₀ : ℝ) (i j : Fin m) :
    interpHalfBlockChannel k m θ ε₀ (Sum.inr i) (Sum.inr j) = (1 - θ) / (m : ℝ) := by rfl
private lemma halfBlockChannel_le_exp_uniform (k : ℕ) [NeZero k] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (a z : ZMod (2 * k)) : halfBlockChannel k ε₀ a z ≤ Real.exp ε₀ * (1 / ((2 * k : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_neZero k)
  have hden := halfBlockDenom_pos k ε₀; have hlam := Real.one_le_exp hε₀
  have h2k : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  have : 2 * Real.exp ε₀ ≤ Real.exp ε₀ * (1 + Real.exp ε₀) := by nlinarith
  rw [halfBlockChannel_apply, mul_one_div]
  split_ifs <;> · rw [div_le_div_iff₀ hden h2k]; push_cast; nlinarith [Real.exp_pos ε₀]
private lemma uniform_le_exp_halfBlockChannel (k : ℕ) [NeZero k] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (a z : ZMod (2 * k)) : 1 / ((2 * k : ℕ) : ℝ) ≤ Real.exp ε₀ * halfBlockChannel k ε₀ a z := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_neZero k)
  have hden := halfBlockDenom_pos k ε₀; have hlam := Real.one_le_exp hε₀
  have h2k : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  have : 1 + Real.exp ε₀ ≤ 2 * (Real.exp ε₀) ^ 2 := by nlinarith
  rw [halfBlockChannel_apply]
  split_ifs <;> · rw [mul_div_assoc', div_le_div_iff₀ h2k hden]; push_cast; nlinarith
/-- `interpHalfBlockChannel k m θ ε₀` is a discrete Markov kernel. -/
theorem interpHalfBlockChannel_isDiscreteMarkovKernel (k m : ℕ) [NeZero k] {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm : 1 ≤ m ∨ θ = 1) (ε₀ : ℝ) :
    IsDiscreteMarkovKernel (interpHalfBlockChannel k m θ ε₀) := by
  have hhb := halfBlockChannel_isDiscreteMarkovKernel k ε₀
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ by
    cases x <;> cases y
    exacts [mul_nonneg hθ0 (hhb.nonneg _ _), div_nonneg (sub_nonneg.mpr hθ1) (Nat.cast_nonneg m),
      div_nonneg hθ0 (Nat.cast_nonneg _), div_nonneg (sub_nonneg.mpr hθ1) (Nat.cast_nonneg m)],
    fun x ↦ ?_⟩
  rw [Fintype.sum_sum_type]; cases x with
  | inl a =>
    simp only [interpHalfBlockChannel_inl_inl, interpHalfBlockChannel_inl_inr, ← Finset.mul_sum,
      hhb.sum_eq_one a, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases hm with hm1 | rfl
    · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring
    · simp
  | inr i =>
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
    have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := NeZero.ne k; omega)
    simp only [interpHalfBlockChannel_inr_inl, interpHalfBlockChannel_inr_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ZMod.card (2 * k), nsmul_eq_mul]; field_simp; ring
/-- `interpHalfBlockChannel k m θ ε₀` is $\varepsilon_0$-LDP. -/
theorem interpHalfBlockChannel_isLDP (k m : ℕ) [NeZero k] {θ ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm : 1 ≤ m ∨ θ = 1) :
    IsLDP (interpHalfBlockChannel k m θ ε₀) ε₀ := by
  have hhb_ldp := halfBlockChannel_isLDP k hε₀; have hlam := Real.one_le_exp hε₀
  refine ⟨interpHalfBlockChannel_isDiscreteMarkovKernel k m hθ0 hθ1 hm ε₀, fun x x' y ↦ ?_⟩
  cases y with
  | inr j =>
    have hc (u) : interpHalfBlockChannel k m θ ε₀ u (Sum.inr j) = (1 - θ) / (m : ℝ) := by
      cases u <;> rfl
    rw [hc x, hc x']
    exact le_mul_of_one_le_left (div_nonneg (sub_nonneg.mpr hθ1) (Nat.cast_nonneg m)) hlam
  | inl z =>
    cases x <;> cases x'
    · simp only [interpHalfBlockChannel_inl_inl]
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hhb_ldp.le_exp_mul _ _ z) hθ0
    · simp only [interpHalfBlockChannel_inl_inl, interpHalfBlockChannel_inr_inl]
      exact (mul_le_mul_of_nonneg_left (halfBlockChannel_le_exp_uniform k hε₀ _ z) hθ0).trans_eq
        (by ring)
    · simp only [interpHalfBlockChannel_inr_inl, interpHalfBlockChannel_inl_inl]
      exact (show θ / ((2 * k : ℕ) : ℝ) = θ * (1 / ((2 * k : ℕ) : ℝ)) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (uniform_le_exp_halfBlockChannel k hε₀ _ z) hθ0).trans_eq
          (by ring))
    · simp only [interpHalfBlockChannel_inr_inl]
      exact le_mul_of_one_le_left (div_nonneg hθ0 (Nat.cast_nonneg _)) hlam
/-- `interpHalfBlockChannel k m θ ε₀` has full support when $0 < \theta < 1$ and $m \ge 1$. -/
theorem interpHalfBlockChannel_hasFullSupport (k m : ℕ) [NeZero k] {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hm : 1 ≤ m) (ε₀ : ℝ) :
    HasFullSupport (interpHalfBlockChannel k m θ ε₀) := hasFullSupport_iff.mpr fun x y ↦ by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := NeZero.ne k; omega)
  cases x <;> cases y
  exacts [mul_pos hθ0 ((halfBlockChannel_hasFullSupport k ε₀).apply _ _),
    div_pos (sub_pos.mpr hθ1) hm_pos, div_pos hθ0 h2k_pos, div_pos (sub_pos.mpr hθ1) hm_pos]
/-- At $\theta = 1$ and $m = 0$, `interpHalfBlockChannel k 0 1 ε₀` has full support. -/
theorem interpHalfBlockChannel_hasFullSupport_one (k : ℕ) [NeZero k] (ε₀ : ℝ) :
    HasFullSupport (interpHalfBlockChannel k 0 1 ε₀) := hasFullSupport_iff.mpr fun x y ↦ by
  rcases x with a | i
  · rcases y with z | j
    · rw [interpHalfBlockChannel_inl_inl, one_mul]
      exact (halfBlockChannel_hasFullSupport k ε₀).apply a z
    · exact Fin.elim0 j
  · exact Fin.elim0 i
/-- Exact pushforward likelihood-ratio law $\nu_{ab,d}$ of `interpHalfBlockChannel k m θ ε₀`. -/
theorem lrPushforwardMeasure_interpHalfBlockChannel (k m : ℕ) [NeZero k] {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm : 1 ≤ m ∨ θ = 1) (ε₀ : ℝ) (a : ZMod (2 * k)) :
    lrPushforwardMeasure (interpHalfBlockChannel k m θ ε₀)
        (interpHalfBlockChannel_isDiscreteMarkovKernel k m hθ0 hθ1 hm ε₀)
        (Sum.inl a) (Sum.inl (a + (k : ZMod (2 * k)))) =
      ENNReal.ofReal (1 - θ) • Measure.dirac 1 + ENNReal.ofReal θ •
        (ENNReal.ofReal (Real.exp ε₀ / (1 + Real.exp ε₀)) • Measure.dirac (Real.exp ε₀)⁻¹ +
          ENNReal.ofReal (1 / (1 + Real.exp ε₀)) • Measure.dirac (Real.exp ε₀)) := by
  rw [lrPushforwardMeasure_eq_sum_dirac, Fintype.sum_sum_type]
  have h1 : (∑ z : ZMod (2 * k),
      ENNReal.ofReal (interpHalfBlockChannel k m θ ε₀ (Sum.inl a) (Sum.inl z)) •
        Measure.dirac (pairwiseLR (interpHalfBlockChannel k m θ ε₀)
          (Sum.inl a) (Sum.inl (a + (k : ZMod (2 * k)))) (Sum.inl z))) = ENNReal.ofReal θ •
      (ENNReal.ofReal (Real.exp ε₀ / (1 + Real.exp ε₀)) • Measure.dirac (Real.exp ε₀)⁻¹ +
        ENNReal.ofReal (1 / (1 + Real.exp ε₀)) • Measure.dirac (Real.exp ε₀)) := by
    by_cases hθz : θ = 0; · subst hθz; simp
    rw [Finset.sum_congr rfl (g := fun z ↦ ENNReal.ofReal θ • (ENNReal.ofReal
        (halfBlockChannel k ε₀ a z) • Measure.dirac (pairwiseLR (halfBlockChannel k ε₀) a
          (a + (k : ZMod (2 * k))) z))) fun z _ ↦ by
        rw [pairwiseLR_apply, pairwiseLR_apply, interpHalfBlockChannel_inl_inl,
          interpHalfBlockChannel_inl_inl, mul_div_mul_left _ _ hθz, ENNReal.ofReal_mul hθ0,
          mul_smul], ← Finset.smul_sum, ← lrPushforwardMeasure_eq_sum_dirac (halfBlockChannel k
        ε₀) (halfBlockChannel_isDiscreteMarkovKernel k ε₀),
      lrPushforwardMeasure_halfBlockChannel k ε₀ a]
  have h2 : (∑ j : Fin m,
      ENNReal.ofReal (interpHalfBlockChannel k m θ ε₀ (Sum.inl a) (Sum.inr j)) •
        Measure.dirac (pairwiseLR (interpHalfBlockChannel k m θ ε₀)
          (Sum.inl a) (Sum.inl (a + (k : ZMod (2 * k)))) (Sum.inr j))) =
      ENNReal.ofReal (1 - θ) • Measure.dirac 1 := by
    rcases hm with hm1 | rfl; swap; · simp
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hθone : 1 - θ = 0; · simp [hθone]
    rw [Finset.sum_congr rfl (g := fun _ ↦ ENNReal.ofReal ((1 - θ) / (m : ℝ)) • Measure.dirac 1)
        fun j _ ↦ by rw [pairwiseLR_apply, interpHalfBlockChannel_inl_inr,
          interpHalfBlockChannel_inl_inr, div_self (div_ne_zero hθone hm_ne)],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
      smul_smul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
      mul_div_cancel₀ _ hm_ne]
  rw [h1, h2, add_comm]
/-- Exact pairwise $\chi^2$ of `interpHalfBlockChannel k m θ ε₀` on `(inl a, inl (a + k))`. -/
theorem pairwiseChiSq_interpHalfBlockChannel (k m : ℕ) [NeZero k] (θ ε₀ : ℝ)
    (a : ZMod (2 * k)) : pairwiseChiSq (interpHalfBlockChannel k m θ ε₀)
      (Sum.inl a) (Sum.inl (a + (k : ZMod (2 * k)))) =
        θ * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) := by
  have h2 : ∑ j : Fin m, (interpHalfBlockChannel k m θ ε₀ (Sum.inl (a + (k : ZMod (2 * k))))
      (Sum.inr j) - interpHalfBlockChannel k m θ ε₀ (Sum.inl a) (Sum.inr j)) ^ 2 /
      interpHalfBlockChannel k m θ ε₀ (Sum.inl a) (Sum.inr j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [pairwiseChiSq_def, Fintype.sum_sum_type, h2, add_zero]
  by_cases hθz : θ = 0; · subst hθz; simp
  rw [← pairwiseChiSq_halfBlockChannel k ε₀ a, pairwiseChiSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by simp only [interpHalfBlockChannel_inl_inl]; field_simp
/-- Worst-case pairwise $\chi^2$ divergence of `interpHalfBlockChannel k m θ ε₀`. -/
theorem maxPairwiseChiSq_interpHalfBlockChannel (k m : ℕ) [NeZero k] {θ ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm : 1 ≤ m ∨ θ = 1) :
    maxPairwiseChiSq (interpHalfBlockChannel k m θ ε₀) =
      θ * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_neZero k)
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  have hlam := Real.one_le_exp hε₀
  have hne : (Sum.inl (0 : ZMod (2 * k)) : ZMod (2 * k) ⊕ Fin m) ≠
      Sum.inl (0 + (k : ZMod (2 * k))) := fun h ↦ halfBlock_opposite_ne 0 (Sum.inl.inj h)
  have : Nontrivial (ZMod (2 * k) ⊕ Fin m) := ⟨⟨_, _, hne⟩⟩
  refine le_antisymm (maxPairwiseChiSq_le_iff.mpr fun x x' _ ↦ ?_)
    (pairwiseChiSq_interpHalfBlockChannel k m θ ε₀ 0 ▸
      pairwiseChiSq_le_maxPairwiseChiSq (interpHalfBlockChannel k m θ ε₀) hne)
  by_cases hθz : θ = 0
  · subst hθz; cases x <;> cases x' <;> simp [pairwiseChiSq_def, Fintype.sum_sum_type]
  · let row : (ZMod (2 * k) ⊕ Fin m) → ZMod (2 * k) → ℝ := fun u z ↦
      match u with | Sum.inl a => halfBlockChannel k ε₀ a z | Sum.inr _ => 1 / ((2 * k : ℕ) : ℝ)
    have hrow_ldp : IsLDP row ε₀ := ⟨fun u ↦ by
        cases u with
        | inl a => exact halfBlockChannel_isDiscreteMarkovKernel k ε₀ a
        | inr _ => exact isProbDist_iff.mpr ⟨fun _ ↦ by positivity,
            by simp [row, ZMod.card (2 * k)]; field_simp⟩,
      fun u u' z ↦ by
        cases u <;> cases u'
        exacts [(halfBlockChannel_isLDP k hε₀).le_exp_mul _ _ z,
          halfBlockChannel_le_exp_uniform k hε₀ _ z, uniform_le_exp_halfBlockChannel k hε₀ _ z,
          le_mul_of_one_le_left (by positivity) hlam]⟩
    have hrow_pos : HasFullSupport row := hasFullSupport_iff.mpr fun u z ↦ by
      cases u with
      | inl a => exact halfBlockChannel_hasFullSupport k ε₀ a z
      | inr _ => exact div_pos zero_lt_one h2k_pos
    have hrow_chi := (pairwiseChiSq_le_of_isLDP hrow_ldp hrow_pos x x').2
    rw [pairwiseChiSq_def] at hrow_chi
    have hs2 : ∑ j : Fin m, (interpHalfBlockChannel k m θ ε₀ x' (Sum.inr j) -
          interpHalfBlockChannel k m θ ε₀ x (Sum.inr j)) ^ 2 /
          interpHalfBlockChannel k m θ ε₀ x (Sum.inr j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by cases x <;> cases x' <;> simp
    have hchi_eq : pairwiseChiSq (interpHalfBlockChannel k m θ ε₀) x x' =
        θ * ∑ z : ZMod (2 * k), (row x' z - row x z) ^ 2 / row x z := by
      rw [pairwiseChiSq_def, Fintype.sum_sum_type, Finset.mul_sum, hs2, add_zero]
      refine Finset.sum_congr rfl fun z _ ↦ ?_; cases x <;> cases x'
      · rw [interpHalfBlockChannel_inl_inl, interpHalfBlockChannel_inl_inl]; dsimp [row]
        field_simp
      · rw [interpHalfBlockChannel_inr_inl, interpHalfBlockChannel_inl_inl]; dsimp [row]
        field_simp
      · rw [interpHalfBlockChannel_inl_inl, interpHalfBlockChannel_inr_inl]; dsimp [row]
        field_simp
      · rw [interpHalfBlockChannel_inr_inl, interpHalfBlockChannel_inr_inl]; dsimp [row]; simp
    rw [hchi_eq]; exact mul_le_mul_of_nonneg_left hrow_chi hθ0
/-- Dilution regime for `interpHalfBlockChannel`: $\theta_d \to 0$ implies dilution. -/
theorem tendsto_maxPairwiseChiSq_interpHalfBlockChannel
    (k m : ℕ → ℕ) [∀ d, NeZero (k d)] (θ : ℕ → ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hθ0 : ∀ d, 0 ≤ θ d) (hθ1 : ∀ d, θ d ≤ 1) (hm : ∀ d, 1 ≤ m d ∨ θ d = 1)
    (hθ_lim : Tendsto θ atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦ maxPairwiseChiSq (interpHalfBlockChannel (k d) (m d) (θ d) ε₀))
      atTop (𝓝 0) := by
  rw [show (fun d : ℕ ↦ maxPairwiseChiSq (interpHalfBlockChannel (k d) (m d) (θ d) ε₀)) =
    fun d : ℕ ↦ θ d * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) from funext fun d ↦
      maxPairwiseChiSq_interpHalfBlockChannel (k d) (m d) hε₀ (hθ0 d) (hθ1 d) (hm d)]
  simpa using hθ_lim.mul_const ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀)
/-- Persistence regime: `limsup` equals $(\limsup \theta_d)(\lambda - 1)^2 / \lambda$. -/
theorem limsup_maxPairwiseChiSq_interpHalfBlockChannel
    (k m : ℕ → ℕ) [∀ d, NeZero (k d)] (θ : ℕ → ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hθ0 : ∀ d, 0 ≤ θ d) (hθ1 : ∀ d, θ d ≤ 1) (hm : ∀ d, 1 ≤ m d ∨ θ d = 1) :
    Filter.atTop.limsup (fun d : ℕ ↦
        maxPairwiseChiSq (interpHalfBlockChannel (k d) (m d) (θ d) ε₀)) =
      Filter.atTop.limsup θ * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) := by
  set c := (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀
  have hmono : Monotone (fun t : ℝ ↦ t * c) := fun _ _ h ↦
    mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg _) (Real.exp_pos ε₀).le)
  rw [show (fun d : ℕ ↦ maxPairwiseChiSq (interpHalfBlockChannel (k d) (m d) (θ d) ε₀)) =
    fun d : ℕ ↦ θ d * c from funext fun d ↦
      maxPairwiseChiSq_interpHalfBlockChannel (k d) (m d) hε₀ (hθ0 d) (hθ1 d) (hm d)]
  exact (hmono.map_limsup_of_continuousAt θ (continuous_mul_const c).continuousAt
    (Filter.isBoundedUnder_of ⟨1, hθ1⟩) (Filter.isCoboundedUnder_le_of_le Filter.atTop hθ0)).symm
/-- Subsequence lower bound along $\varphi$ when $c \le \theta_{\varphi(j)}$ and
$\varepsilon_0 > 0$. -/
theorem subseq_le_pairwiseChiSq_interpHalfBlockChannel
    (k m : ℕ → ℕ) [∀ d, NeZero (k d)] (θ : ℕ → ℝ) {ε₀ c : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c)
    (a : ∀ d, ZMod (2 * k d)) (φ : ℕ → ℕ) (hφ : ∀ j, c ≤ θ (φ j)) :
    0 < c * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) ∧
      ∀ j, c * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) ≤
        pairwiseChiSq (interpHalfBlockChannel (k (φ j)) (m (φ j)) (θ (φ j)) ε₀)
          (Sum.inl (a (φ j))) (Sum.inl (a (φ j) + (k (φ j) : ZMod (2 * k (φ j))))) := by
  have hc_pos := chiSq_bound_pos hε₀; refine ⟨mul_pos hc hc_pos, fun j ↦ ?_⟩
  rw [pairwiseChiSq_interpHalfBlockChannel]; exact mul_le_mul_of_nonneg_right (hφ j) hc_pos.le

end Papers.arxiv_2603_18080
