module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import PaperLib.Probability.Renewal.DiscreteKernel
public import Papers.arxiv_2608_07910.ReturnMeasure
public import TauCeti.Probability.Renewal.Lattice.Blackwell

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Arithmetic Renewal Limit and Positive Lower Density for Hofstadter's $ab - 1$ Set

This module finishes the proof of `\label{thm:main}` in Samuel Korsky's *"Positive Lower Density
for Hofstadter's $ab-1$ Problem"* (`arXiv:2608.07910`): it packages $p_m = b_m q^{-m}$ as a proper
discrete renewal kernel, equates $c_n q^{-n} = \sum_{k \ge 0} p^{*k}(n)$ for ordered concatenations
of first-return paths having total slope $q^n$, applies TauCeti's lattice Blackwell renewal theorem
at maximal span $d = \gcd \{m \ge 1 \mid b_m > 0\}$ to deduce $c_{r d} \ge \kappa q^{r d}$ for
all sufficiently large $r$, evaluates those distinct affine maps at $17 \in A$ to populate
$A \cap [1, 17 q^{r d}]$, and deduces $\lvert A \cap [1, x] \rvert \ge c x$ for all sufficiently
large $x$ (in both `ℕ` and `ℝ`, as well as via `natInitialCount` / `natInitialDensity`).

## Main declarations

* `Papers.«arxiv-2608.07910».returnExpDist`,
  `Papers.«arxiv-2608.07910».isProperDiscreteRenewalKernel_returnExpDist`: the discrete renewal
  kernel $p_m = b_m q^{-m}$.
* `Papers.«arxiv-2608.07910».concatSet`, `Papers.«arxiv-2608.07910».concatSet_finite`,
  `Papers.«arxiv-2608.07910».concatCount`,
  `Papers.«arxiv-2608.07910».concatCount_div_qSlope_pow_eq_sum_discreteRenewalConv`: finite
  concatenation counts $c_n$ and the renewal convolution identity
  $c_n q^{-n} = \sum_{k = 0}^n p^{*k}(n)$.
* `Papers.«arxiv-2608.07910».returnExpLaw`, `Papers.«arxiv-2608.07910».returnExpPeriod`,
  `Papers.«arxiv-2608.07910».tendsto_concatCount_mul_period_div_qSlope_pow`,
  `Papers.«arxiv-2608.07910».exists_concatCount_ge_const_mul_qSlope_pow`: arithmetic renewal limit
  $c_{r d} / q^{r d} \to d / \mu > 0$ and the lower bound $c_{r d} \ge \kappa q^{r d}$.
* `Papers.«arxiv-2608.07910».positive_lower_density_hofstadterSet`,
  `Papers.«arxiv-2608.07910».positive_lower_density_hofstadterSet_real`,
  `Papers.«arxiv-2608.07910».positive_lower_density_natInitialDensity`: main theorem
  `\label{thm:main}` establishing positive lower density for Hofstadter's $ab - 1$ set $A$.

## Source correspondence

* Section 4 (Proof of `\label{thm:main}`): $p_m = b_m q^{-m}$,
  $c_n / q^n = \sum_{k \ge 0} p^{*k}(n)$, arithmetic renewal limit
  $c_{r d} / q^{r d} \to d / \mu > 0$, lower bound $c_{r d} \ge \kappa q^{r d}$, evaluation at $17$
  with $16 Q < G(17) < 17 Q$, and Section 1/4 `\label{thm:main}` ($\lvert A \cap [1, x] \rvert \ge
  c x$ for all sufficiently large $x$).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_07910

/-! ### 1. Proper discrete renewal kernel and finite concatenation enumeration -/

/-- Return-exponent probability distribution $p_m = b_m q^{-m}$ on $\mathbb{N}$. -/
noncomputable def returnExpDist (m : ℕ) : ℝ :=
  (returnPathCount m : ℝ) / (qSlope ^ m : ℝ)

/-- Definitional equality for `returnExpDist`. -/
theorem returnExpDist_def (m : ℕ) :
    returnExpDist m = (returnPathCount m : ℝ) / (qSlope ^ m : ℝ) :=
  rfl

/-- At `m = 0`, `returnExpDist 0 = 0`. -/
@[simp, grind =]
theorem returnExpDist_zero : returnExpDist 0 = 0 := by
  simp [returnExpDist_def, returnPathCount_zero]

/-- `returnExpDist` is everywhere nonnegative. -/
theorem returnExpDist_nonneg (m : ℕ) : 0 ≤ returnExpDist m := by
  rw [returnExpDist_def]
  positivity

/-- `returnExpDist` is a proper discrete renewal kernel (`\label{eq:return-law}`). -/
theorem isProperDiscreteRenewalKernel_returnExpDist :
    IsProperDiscreteRenewalKernel returnExpDist := by
  rw [isProperDiscreteRenewalKernel_iff, isDiscreteRenewalKernel_iff]
  exact ⟨⟨returnExpDist_zero, returnExpDist_nonneg, summable_returnPathCount_div_qSlope_pow,
      tsum_returnPathCount_div_qSlope_pow_eq_one.le⟩,
    tsum_returnPathCount_div_qSlope_pow_eq_one⟩

/-- Set of ordered finite concatenations of `ReturnPath`s having total exponent `n`. -/
def concatSet (n : ℕ) : Set (List ReturnPath) :=
  {xs : List ReturnPath | (xs.map ReturnPath.exp).sum = n}

/-- Definitional equality for `concatSet`. -/
theorem concatSet_def (n : ℕ) :
    concatSet n = {xs : List ReturnPath | (xs.map ReturnPath.exp).sum = n} :=
  rfl

/-- Membership characterization for `concatSet`. -/
@[simp, grind =]
theorem mem_concatSet_iff {n : ℕ} {xs : List ReturnPath} :
    xs ∈ concatSet n ↔ (xs.map ReturnPath.exp).sum = n :=
  Iff.rfl

/-- Set of ordered `k`-tuples (`List ReturnPath` of length `k`) of `ReturnPath`s having total
exponent `n`. -/
def concatSetOfLength (k n : ℕ) : Set (List ReturnPath) :=
  {xs : List ReturnPath | xs.length = k ∧ (xs.map ReturnPath.exp).sum = n}

/-- Membership characterization for `concatSetOfLength`. -/
@[simp, grind =]
theorem mem_concatSetOfLength_iff {k n : ℕ} {xs : List ReturnPath} :
    xs ∈ concatSetOfLength k n ↔ xs.length = k ∧ (xs.map ReturnPath.exp).sum = n :=
  Iff.rfl

private lemma length_le_of_mem_concatSet {n : ℕ} {xs : List ReturnPath} (hx : xs ∈ concatSet n) :
    xs.length ≤ n := by
  rw [mem_concatSet_iff] at hx
  subst hx
  induction xs with
  | nil => simp
  | cons γ xs ih =>
    have h1 := γ.one_le_exp
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma concatSetOfLength_eq_empty_of_lt {k n : ℕ} (h : n < k) :
    concatSetOfLength k n = ∅ := by
  ext xs
  simp only [mem_concatSetOfLength_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hk, hsum⟩
  have hle := length_le_of_mem_concatSet (mem_concatSet_iff.mpr hsum)
  omega

private lemma concatSetOfLength_zero (n : ℕ) :
    concatSetOfLength 0 n = if n = 0 then {[]} else ∅ := by
  split_ifs with hn
  · subst hn
    ext xs
    simp only [mem_concatSetOfLength_iff, List.length_eq_zero_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
    subst h
    simp
  · ext xs
    simp only [mem_concatSetOfLength_iff, List.length_eq_zero_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨rfl, hsum⟩
    simp at hsum
    exact hn hsum.symm

private lemma sigma_pair_heq {k n : ℕ} (m₁ m₂ : Finset.Icc 1 n) (hm : m₁ = m₂)
    (a₁ : returnPathSet m₁.1) (a₂ : returnPathSet m₂.1) (ha : a₁.1 = a₂.1)
    (b₁ : concatSetOfLength k (n - m₁.1)) (b₂ : concatSetOfLength k (n - m₂.1))
    (hb : b₁.1 = b₂.1) :
    ((a₁, b₁) : returnPathSet m₁.1 × concatSetOfLength k (n - m₁.1)) ≍
      ((a₂, b₂) : returnPathSet m₂.1 × concatSetOfLength k (n - m₂.1)) := by
  subst hm
  rcases a₁ with ⟨a₁, ha₁⟩
  rcases a₂ with ⟨a₂, ha₂⟩
  rcases b₁ with ⟨b₁, hb₁⟩
  rcases b₂ with ⟨b₂, hb₂⟩
  dsimp only at ha hb
  subst ha
  subst hb
  rfl

private noncomputable def concatSetOfLengthEquiv (k n : ℕ) :
    concatSetOfLength (k + 1) n ≃
      Σ m : Finset.Icc 1 n, (returnPathSet m.1) × concatSetOfLength k (n - m.1) where
  toFun := fun ⟨xs, hx⟩ ↦
    match xs, hx with
    | γ :: rest, ⟨hlen, hsum⟩ =>
      have hm_ge : 1 ≤ γ.exp := γ.one_le_exp
      have hm_le : γ.exp ≤ n := by
        rw [List.map_cons, List.sum_cons] at hsum
        omega
      have hrest : rest ∈ concatSetOfLength k (n - γ.exp) := by
        simp only [mem_concatSetOfLength_iff, List.length_cons] at hlen ⊢
        rw [List.map_cons, List.sum_cons] at hsum
        exact ⟨Nat.succ.inj hlen, by omega⟩
      ⟨⟨γ.exp, Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩⟩, ⟨γ, rfl⟩, ⟨rest, hrest⟩⟩
  invFun := fun ⟨m, ⟨γ, hγ⟩, ⟨rest, hrest⟩⟩ ↦
    ⟨γ :: rest, by
      have hm := Finset.mem_Icc.mp m.2
      have hγ' : γ.exp = m.1 := mem_returnPathSet_iff.mp hγ
      rw [mem_concatSetOfLength_iff] at hrest ⊢
      rw [List.length_cons, List.map_cons, List.sum_cons, hγ', hrest.1, hrest.2]
      exact ⟨rfl, Nat.add_sub_cancel' hm.2⟩⟩
  left_inv := fun ⟨xs, hx⟩ ↦ by
    cases xs with
    | nil =>
      rw [mem_concatSetOfLength_iff] at hx
      simp at hx
    | cons γ rest =>
      rfl
  right_inv := fun ⟨m, ⟨γ, hγ⟩, ⟨rest, hrest⟩⟩ ↦ by
    have hm_ge : 1 ≤ γ.exp := γ.one_le_exp
    have hm_le : γ.exp ≤ n := by
      have hγ' : γ.exp = m.1 := mem_returnPathSet_iff.mp hγ
      exact hγ' ▸ (Finset.mem_Icc.mp m.2).2
    have hγ' : γ.exp = m.1 := mem_returnPathSet_iff.mp hγ
    let m' : Finset.Icc 1 n := ⟨γ.exp, Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩⟩
    have hm_eq : m' = m := Subtype.ext hγ'
    refine Sigma.ext hm_eq ?_
    exact sigma_pair_heq m' m hm_eq ⟨γ, rfl⟩ ⟨γ, hγ⟩ rfl _ ⟨rest, hrest⟩ rfl

private lemma concatSetOfLength_finite (k n : ℕ) : (concatSetOfLength k n).Finite := by
  induction k generalizing n with
  | zero =>
    rw [concatSetOfLength_zero]
    split_ifs
    · exact Set.finite_singleton []
    · exact Set.finite_empty
  | succ k ih =>
    have : ∀ m : Finset.Icc 1 n, Finite (returnPathSet m.1) :=
      fun m ↦ (returnPathSet_finite m.1).to_subtype
    have : ∀ m : Finset.Icc 1 n, Finite (concatSetOfLength k (n - m.1)) :=
      fun m ↦ (ih (n - m.1)).to_subtype
    have : Finite (concatSetOfLength (k + 1) n) :=
      Finite.of_equiv _ (concatSetOfLengthEquiv k n).symm
    exact Set.toFinite (concatSetOfLength (k + 1) n)

private def concatSetEquivSigma (n : ℕ) :
    (Σ k : Finset.range (n + 1), concatSetOfLength k.1 n) ≃ concatSet n where
  toFun := fun ⟨_, xs, hx⟩ ↦ ⟨xs, hx.2⟩
  invFun := fun ⟨xs, hx⟩ ↦
    ⟨⟨xs.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (length_le_of_mem_concatSet hx))⟩,
      xs, rfl, hx⟩
  left_inv := fun ⟨⟨k, hk⟩, xs, hlen, hx⟩ ↦ by
    dsimp only at hlen
    subst hlen
    rfl
  right_inv := fun ⟨xs, hx⟩ ↦ rfl

/-- Every `concatSet n` is finite since every list has length at most `n` and each `returnPathSet m`
is finite. -/
theorem concatSet_finite (n : ℕ) : (concatSet n).Finite := by
  have : ∀ k : Finset.range (n + 1), Finite (concatSetOfLength k.1 n) :=
    fun k ↦ (concatSetOfLength_finite k.1 n).to_subtype
  have : Finite (concatSet n) := Finite.of_equiv _ (concatSetEquivSigma n)
  exact Set.toFinite (concatSet n)

/-- Count $c_n$ of ordered finite concatenations of `ReturnPath`s having total slope $q^n$
(with $c_0 = 1$). -/
noncomputable def concatCount (n : ℕ) : ℕ :=
  (concatSet n).ncard

/-- Definitional equality for `concatCount`. -/
theorem concatCount_def (n : ℕ) : concatCount n = (concatSet n).ncard :=
  rfl

/-- At `n = 0`, `concatCount 0 = 1` (the empty concatenation). -/
@[simp, grind =]
theorem concatCount_zero : concatCount 0 = 1 := by
  have h0 : concatSet 0 = {[]} := by
    ext xs
    simp only [mem_concatSet_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hlen : xs.length ≤ 0 := length_le_of_mem_concatSet (mem_concatSet_iff.mpr h)
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    · rintro rfl
      simp
  rw [concatCount_def, h0, Set.ncard_singleton]

private lemma concatSetOfLength_ncard_div_qSlope_pow_eq (k n : ℕ) :
    ((concatSetOfLength k n).ncard : ℝ) / (qSlope ^ n : ℝ) =
      discreteRenewalConv returnExpDist k n := by
  induction k generalizing n with
  | zero =>
    rw [concatSetOfLength_zero, discreteRenewalConv_zero]
    split_ifs with hn
    · subst hn
      simp [Set.ncard_singleton]
    · simp [Set.ncard_empty]
  | succ k ih =>
    rw [discreteRenewalConv_succ]
    have : ∀ m : Finset.Icc 1 n, Finite (returnPathSet m.1) :=
      fun m ↦ (returnPathSet_finite m.1).to_subtype
    have : ∀ m : Finset.Icc 1 n, Finite (concatSetOfLength k (n - m.1)) :=
      fun m ↦ (concatSetOfLength_finite k (n - m.1)).to_subtype
    have hcard_eq : (concatSetOfLength (k + 1) n).ncard =
        ∑ m ∈ Finset.Icc 1 n,
          returnPathCount m * (concatSetOfLength k (n - m)).ncard := by
      rw [← _root_.Nat.card_coe_set_eq, Nat.card_congr (concatSetOfLengthEquiv k n), Nat.card_sigma,
        Finset.sum_coe_sort (Finset.Icc 1 n)
          fun m ↦ Nat.card (returnPathSet m × concatSetOfLength k (n - m))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.card_prod, _root_.Nat.card_coe_set_eq, _root_.Nat.card_coe_set_eq,
        ← returnPathCount_def]
    rw [hcard_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hsplit : n = m + (n - m) := (Nat.add_sub_cancel' hm_le).symm
    have hpow : (qSlope ^ n : ℝ) = (qSlope ^ m : ℝ) * (qSlope ^ (n - m) : ℝ) := by
      conv_lhs => rw [hsplit, pow_add]
    rw [Nat.cast_mul, hpow, mul_div_mul_comm, ← returnExpDist_def, ih (n - m)]

private lemma discreteRenewalConv_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    discreteRenewalConv returnExpDist k n = 0 := by
  rw [← concatSetOfLength_ncard_div_qSlope_pow_eq k n, concatSetOfLength_eq_empty_of_lt h,
    Set.ncard_empty, Nat.cast_zero, zero_div]

/-- **Renewal convolution identity (`c_n q^{-n} = ∑_{k ≥ 0} p^{*k}(n)`).** -/
theorem concatCount_div_qSlope_pow_eq_sum_discreteRenewalConv (n : ℕ) :
    (concatCount n : ℝ) / (qSlope ^ n : ℝ) =
      ∑ k ∈ Finset.range (n + 1), discreteRenewalConv returnExpDist k n := by
  have : ∀ k : Finset.range (n + 1), Finite (concatSetOfLength k.1 n) :=
    fun k ↦ (concatSetOfLength_finite k.1 n).to_subtype
  have hncard : (concatSet n).ncard =
      ∑ k ∈ Finset.range (n + 1), (concatSetOfLength k n).ncard := by
    rw [← _root_.Nat.card_coe_set_eq, ← Nat.card_congr (concatSetEquivSigma n), Nat.card_sigma,
      Finset.sum_coe_sort (Finset.range (n + 1)) fun k ↦ Nat.card (concatSetOfLength k n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.Nat.card_coe_set_eq]
  rw [concatCount_def, hncard, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ concatSetOfLength_ncard_div_qSlope_pow_eq k n

/-! ### 2. Arithmetic renewal limit via `TauCeti`'s lattice Blackwell theorem -/

/-- The interarrival probability measure `F = μ_p.map Nat.cast` on `ℝ≥0` associated to
`returnExpDist`. -/
noncomputable def returnExpLaw : Measure ℝ≥0 :=
  (discreteRenewalMeasure returnExpDist).map (Nat.cast : ℕ → ℝ≥0)

/-- Definitional equality for `returnExpLaw`. -/
theorem returnExpLaw_def :
    returnExpLaw = (discreteRenewalMeasure returnExpDist).map (Nat.cast : ℕ → ℝ≥0) :=
  rfl

private lemma measurable_natCast_nnreal : Measurable (Nat.cast : ℕ → ℝ≥0) :=
  measurable_from_top

private lemma preimage_natCast_singleton_nat (n : ℕ) :
    (Nat.cast : ℕ → ℝ≥0) ⁻¹' {(n : ℝ≥0)} = {n} := by
  ext m
  simp

private lemma returnExpLaw_apply_nat_singleton (n : ℕ) :
    returnExpLaw {(n : ℝ≥0)} = ENNReal.ofReal (returnExpDist n) := by
  rw [returnExpLaw_def, Measure.map_apply measurable_natCast_nnreal (measurableSet_singleton _),
    preimage_natCast_singleton_nat, discreteRenewalMeasure_singleton]

/-- `returnExpLaw` is a probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureReturnExpLaw : IsProbabilityMeasure returnExpLaw := by
  have hp := isProperDiscreteRenewalKernel_returnExpDist
  refine ⟨?_⟩
  rw [returnExpLaw_def, Measure.map_apply measurable_natCast_nnreal MeasurableSet.univ,
    Set.preimage_univ, discreteRenewalMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp.nonneg hp.summable, hp.tsum_eq_one, ENNReal.ofReal_one]

/-- `returnExpLaw` has lattice span $1$ (`IsLatticeSpan returnExpLaw 1`). -/
theorem isLatticeSpan_one_returnExpLaw : returnExpLaw.IsLatticeSpan 1 := by
  rw [Measure.isLatticeSpan_iff]
  refine ⟨one_pos, ?_⟩
  have hmeas : MeasurableSet (Set.range (fun n : ℕ ↦ (n : ℝ≥0) * 1)) :=
    (Set.countable_range _).measurableSet
  rw [returnExpLaw_def]
  refine (ae_map_iff measurable_natCast_nnreal.aemeasurable hmeas).mpr ?_
  exact Filter.Eventually.of_forall fun n ↦ ⟨n, by simp⟩

/-- `returnExpLaw` assigns mass $0$ to $\{0\}$. -/
theorem returnExpLaw_singleton_zero : returnExpLaw {0} = 0 := by
  have h := returnExpLaw_apply_nat_singleton 0
  rw [Nat.cast_zero, returnExpDist_zero, ENNReal.ofReal_zero] at h
  exact h

/-- Maximal integer period $d = \gcd \{m \ge 1 \mid p_m > 0\}$ of `returnExpDist`. -/
noncomputable def returnExpPeriod : ℕ :=
  Nat.setGcd {m : ℕ | 0 < m ∧ 0 < returnExpLaw {((m : ℝ≥0) * 1)}}

/-- Definitional equality for `returnExpPeriod`. -/
theorem returnExpPeriod_def :
    returnExpPeriod = Nat.setGcd {m : ℕ | 0 < m ∧ 0 < returnExpLaw {((m : ℝ≥0) * 1)}} :=
  rfl

/-- `returnExpPeriod` equals $\gcd \{m \ge 1 \mid b_m > 0\}$. -/
theorem returnExpPeriod_eq_setGcd_returnPathCount :
    returnExpPeriod = Nat.setGcd {m : ℕ | 0 < m ∧ 0 < returnPathCount m} := by
  rw [returnExpPeriod_def]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, mul_one, returnExpLaw_apply_nat_singleton, ENNReal.ofReal_pos,
    returnExpDist_def]
  have hpow : (0 : ℝ) < (qSlope ^ m : ℝ) := pow_pos (Nat.cast_pos.mpr qSlope_pos) m
  constructor
  · rintro ⟨hm, hpos⟩
    refine ⟨hm, ?_⟩
    have hc : (0 : ℝ) < (returnPathCount m : ℝ) := (div_pos_iff_of_pos_right hpow).mp hpos
    exact Nat.cast_pos.mp hc
  · rintro ⟨hm, hpos⟩
    exact ⟨hm, div_pos (Nat.cast_pos.mpr hpos) hpow⟩

/-- `(returnExpPeriod : ℝ≥0)` is the greatest lattice span of `returnExpLaw`. -/
theorem isGreatest_isLatticeSpan_returnExpLaw :
    IsGreatest {b | returnExpLaw.IsLatticeSpan b} (returnExpPeriod : ℝ≥0) := by
  have hcompl : returnExpLaw {0}ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), returnExpLaw_singleton_zero, tsub_zero]
    exact one_ne_zero
  simpa [returnExpPeriod_def] using isLatticeSpan_one_returnExpLaw.isGreatest_setGcd_mul hcompl

/-- Positivity $0 < d$ of `returnExpPeriod`. -/
theorem returnExpPeriod_pos : 0 < returnExpPeriod := by
  exact_mod_cast isGreatest_isLatticeSpan_returnExpLaw.1.pos

/-- Expected value `∫⁻ t, (t : ℝ≥0∞) ∂returnExpLaw` equals `ENNReal.ofReal meanReturnExp`. -/
theorem lintegral_returnExpLaw_eq_ofReal_meanReturnExp :
    (∫⁻ t, (t : ℝ≥0∞) ∂returnExpLaw) = ENNReal.ofReal meanReturnExp := by
  rw [returnExpLaw_def, lintegral_map (by fun_prop) measurable_natCast_nnreal,
    discreteRenewalMeasure_def, lintegral_sum_measure]
  have hterm (m : ℕ) :
      (∫⁻ x : ℕ, ((x : ℝ≥0) : ℝ≥0∞) ∂(ENNReal.ofReal (returnExpDist m) • Measure.dirac m)) =
        ENNReal.ofReal ((m : ℝ) * returnExpDist m) := by
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm,
      ENNReal.coe_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (returnExpDist_nonneg m))
    summable_mul_returnPathCount_div_qSlope_pow.1, meanReturnExp_def]
  rfl

private lemma returnExpLaw_renewalMeasure_real_nat (n : ℕ) :
    returnExpLaw.renewalMeasure.real {(n : ℝ≥0)} =
      ∑ k ∈ Finset.range (n + 1), discreteRenewalConv returnExpDist k n := by
  let f : ℕ →+ ℝ≥0 :=
    { toFun := Nat.cast
      map_zero' := Nat.cast_zero
      map_add' := Nat.cast_add }
  have hf_meas : Measurable f := measurable_natCast_nnreal
  have hlaw : returnExpLaw = (discreteRenewalMeasure returnExpDist).map f := rfl
  have hf_map : (discreteRenewalMeasure returnExpDist).renewalMeasure.map f =
      returnExpLaw.renewalMeasure := by
    rw [Measure.map_renewalMeasure (discreteRenewalMeasure returnExpDist) f hf_meas, ← hlaw]
  have hf_pre : f ⁻¹' {(n : ℝ≥0)} = {n} := preimage_natCast_singleton_nat n
  have hmeas_lt : returnExpLaw.renewalMeasure (Iic (n : ℝ≥0)) < ∞ :=
    returnExpLaw.renewalMeasure_Iic_lt_top (by rw [returnExpLaw_singleton_zero]; exact zero_lt_one)
      (n : ℝ≥0)
  have hsing_lt : returnExpLaw.renewalMeasure {(n : ℝ≥0)} ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (Set.singleton_subset_iff.mpr le_rfl)) hmeas_lt).ne
  have hU : (discreteRenewalMeasure returnExpDist).renewalMeasure {n} ≠ ∞ := by
    have h1 : (discreteRenewalMeasure returnExpDist).renewalMeasure {n} =
        returnExpLaw.renewalMeasure {(n : ℝ≥0)} := by
      rw [← hf_map, Measure.map_apply hf_meas (measurableSet_singleton _), hf_pre]
    exact h1 ▸ hsing_lt
  have hsum_real : Summable fun k : ℕ ↦
      ((discreteRenewalMeasure returnExpDist).convolutionPower k).real {n} :=
    Measure.summable_convolutionPower_real hU
  have hfin_eq :
      (∑' k : ℕ, ((discreteRenewalMeasure returnExpDist).convolutionPower k).real {n}) =
        ∑ k ∈ Finset.range (n + 1), discreteRenewalConv returnExpDist k n := by
    have hterm (k : ℕ) :
        ((discreteRenewalMeasure returnExpDist).convolutionPower k).real {n} =
          discreteRenewalConv returnExpDist k n :=
      convolutionPower_discreteRenewalMeasure_real_singleton returnExpDist_zero
        returnExpDist_nonneg k n
    simp_rw [hterm]
    exact tsum_eq_sum fun k hk ↦
      discreteRenewalConv_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (by simpa using hk)))
  have htsum_enn :
      (discreteRenewalMeasure returnExpDist).renewalMeasure {n} =
        ∑' k : ℕ, ENNReal.ofReal
          (((discreteRenewalMeasure returnExpDist).convolutionPower k).real {n}) := by
    rw [Measure.renewalMeasure_apply]
    refine tsum_congr fun k ↦ ?_
    have hkt : ((discreteRenewalMeasure returnExpDist).convolutionPower k) {n} ≠ ∞ := by
      have hle :=
        Measure.convolutionPower_le_renewalMeasure (discreteRenewalMeasure returnExpDist) k
      exact ne_top_of_le_ne_top hU (hle {n})
    rw [Measure.real_def, ENNReal.ofReal_toReal hkt]
  rw [Measure.real_def, ← hf_map, Measure.map_apply hf_meas (measurableSet_singleton _),
    hf_pre, htsum_enn,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg), hfin_eq]

/-- **Arithmetic renewal limit (`c_{rd} / q^{rd} → d / μ > 0`).** -/
theorem tendsto_concatCount_mul_period_div_qSlope_pow :
    Tendsto
      (fun r : ℕ ↦ (concatCount (r * returnExpPeriod) : ℝ) /
        (qSlope ^ (r * returnExpPeriod) : ℝ))
      atTop (𝓝 ((returnExpPeriod : ℝ) / meanReturnExp)) := by
  have hrew (r : ℕ) :
      (concatCount (r * returnExpPeriod) : ℝ) / (qSlope ^ (r * returnExpPeriod) : ℝ) =
        returnExpLaw.renewalMeasure.real {((r : ℝ≥0) * (returnExpPeriod : ℝ≥0))} := by
    rw [concatCount_div_qSlope_pow_eq_sum_discreteRenewalConv,
      ← returnExpLaw_renewalMeasure_real_nat]
    norm_cast
  simp_rw [hrew]
  have hblack := isGreatest_isLatticeSpan_returnExpLaw.1.tendsto_renewalMeasure_real_mul
    isGreatest_isLatticeSpan_returnExpLaw
  have hlim :
      ((returnExpPeriod : ℝ≥0) : ℝ) * ((∫⁻ t, (t : ℝ≥0∞) ∂returnExpLaw)⁻¹).toReal =
        (returnExpPeriod : ℝ) / meanReturnExp := by
    rw [lintegral_returnExpLaw_eq_ofReal_meanReturnExp,
      ← ENNReal.ofReal_inv_of_pos meanReturnExp_pos,
      ENNReal.toReal_ofReal (inv_nonneg.mpr meanReturnExp_pos.le), div_eq_mul_inv]
    rfl
  exact hlim ▸ hblack

/-- For some $\kappa > 0$ and all sufficiently large $r$, $c_{r d} \ge \kappa q^{r d}$. -/
theorem exists_concatCount_ge_const_mul_qSlope_pow :
    ∃ κ : ℝ, 0 < κ ∧ ∃ R₀ : ℕ, ∀ r ≥ R₀,
      κ * (qSlope ^ (r * returnExpPeriod) : ℝ) ≤ (concatCount (r * returnExpPeriod) : ℝ) := by
  have hd_pos : (0 : ℝ) < (returnExpPeriod : ℝ) := Nat.cast_pos.mpr returnExpPeriod_pos
  have hμ_pos : 0 < meanReturnExp := meanReturnExp_pos
  let κ : ℝ := (returnExpPeriod : ℝ) / (2 * meanReturnExp)
  have hκ_pos : 0 < κ := div_pos hd_pos (by positivity)
  have hκ_lt : κ < (returnExpPeriod : ℝ) / meanReturnExp := by
    change (returnExpPeriod : ℝ) / (2 * meanReturnExp) < (returnExpPeriod : ℝ) / meanReturnExp
    nlinarith [div_mul_cancel₀ (returnExpPeriod : ℝ) (by positivity : (2 * meanReturnExp) ≠ 0),
      div_mul_cancel₀ (returnExpPeriod : ℝ) hμ_pos.ne']
  have hev := tendsto_concatCount_mul_period_div_qSlope_pow.eventually
    (Ici_mem_nhds hκ_lt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  refine ⟨κ, hκ_pos, R₀, fun r hr ↦ ?_⟩
  have hq : (0 : ℝ) < (qSlope ^ (r * returnExpPeriod) : ℝ) :=
    pow_pos (Nat.cast_pos.mpr qSlope_pos) _
  exact (le_div_iff₀ hq).mp (hR₀ r hr)

/-! ### 3. Evaluation at $17$ and Main Positive Lower Density Theorem (`\label{thm:main}`) -/

private lemma concatSet_eval_card_ge {n : ℕ} (hn : 1 ≤ n) :
    concatCount n ≤ (hofstadterSet ∩ Set.Icc 1 (17 * qSlope ^ n)).ncard := by
  rw [concatCount_def]
  refine Set.ncard_le_ncard_of_injOn (fun xs ↦ natAffineComp (concatMults xs) 17)
    (fun xs hmem ↦ ?_) (fun xs₁ hm₁ xs₂ hm₂ heval ↦ ?_)
    ((Set.finite_Icc 1 (17 * qSlope ^ n)).inter_of_right hofstadterSet)
  · have hall := forall_isAllowedMultiplier_concatMults xs
    have htwo := two_le_of_mem_concatMults xs
    have hprod : (concatMults xs).prod = qSlope ^ n := by
      rw [concatMults_prod_eq_qSlope_pow, mem_concatSet_iff.mp hmem]
    have hne : concatMults xs ≠ [] := by
      intro hnil
      have hp : (concatMults xs).prod = 1 := by simp [hnil]
      rw [hprod] at hp
      have hlt : 1 < qSlope ^ n := one_lt_pow₀ one_lt_qSlope (by omega)
      omega
    have hbounds := natAffineComp_seventeen_bounds hne htwo
    rw [hprod] at hbounds
    have hpos : 1 ≤ natAffineComp (concatMults xs) 17 := by
      have hq : 0 < qSlope ^ n := pow_pos qSlope_pos n
      omega
    exact ⟨natAffineComp_seventeen_mem_hofstadterSet hall, hpos, hbounds.2.le⟩
  · have hprod₁ : (concatMults xs₁).prod = qSlope ^ n := by
      rw [concatMults_prod_eq_qSlope_pow, mem_concatSet_iff.mp hm₁]
    have hprod₂ : (concatMults xs₂).prod = qSlope ^ n := by
      rw [concatMults_prod_eq_qSlope_pow, mem_concatSet_iff.mp hm₂]
    have htwo₁ := two_le_of_mem_concatMults xs₁
    have htwo₂ := two_le_of_mem_concatMults xs₂
    have haff := affineComp_eq_of_prod_eq_of_natAffineComp_seventeen_eq htwo₁ htwo₂
      (hprod₁.trans hprod₂.symm) heval
    exact affineComp_concatMults_injective haff

/-- **Main Theorem (`\label{thm:main}`):** Hofstadter's $ab - 1$ set `hofstadterSet` has positive
lower density: there exists $c > 0$ and $N_0 \in \mathbb{N}$ such that
$c \cdot x \le \lvert A \cap [1, x] \rvert$ for all $x \ge N_0$. -/
theorem positive_lower_density_hofstadterSet :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ x : ℕ, N₀ ≤ x →
      c * (x : ℝ) ≤ ((hofstadterSet ∩ Set.Icc 1 x).ncard : ℝ) := by
  classical
  obtain ⟨κ, hκ_pos, R₀, hR₀⟩ := exists_concatCount_ge_const_mul_qSlope_pow
  let R₁ : ℕ := max 1 R₀
  let d : ℕ := returnExpPeriod
  have hd_pos : 0 < d := returnExpPeriod_pos
  have hqd_pos : (0 : ℝ) < (qSlope ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr qSlope_pos) d
  let c : ℝ := κ / (17 * (qSlope ^ d : ℝ))
  have hc_pos : 0 < c := div_pos hκ_pos (by positivity)
  let N₀ : ℕ := 17 * qSlope ^ (R₁ * d)
  refine ⟨c, hc_pos, N₀, fun x hx ↦ ?_⟩
  let S : Set ℕ := {r : ℕ | R₁ ≤ r ∧ 17 * qSlope ^ (r * d) ≤ x}
  have hR₁_mem : R₁ ∈ S := ⟨le_rfl, hx⟩
  have hbdd : BddAbove S := by
    refine ⟨x, fun r hr ↦ ?_⟩
    have h1 : 17 * qSlope ^ (r * d) ≤ x := hr.2
    have hr_le : r ≤ r * d := Nat.le_mul_of_pos_right r hd_pos
    have hpow : r < 2 ^ r := Nat.lt_two_pow_self
    have h2 : 2 ^ r ≤ qSlope ^ r := Nat.pow_le_pow_left (by rw [qSlope_def]; norm_num) r
    have h3 : qSlope ^ r ≤ qSlope ^ (r * d) := Nat.pow_le_pow_right qSlope_pos hr_le
    omega
  let r : ℕ := sSup S
  have hr_mem : r ∈ S := Nat.sSup_mem ⟨R₁, hR₁_mem⟩ hbdd
  have hr_ge_R₁ : R₁ ≤ r := hr_mem.1
  have hr_ge_R₀ : R₀ ≤ r := (le_max_right 1 R₀).trans hr_ge_R₁
  have hr_ge_one : 1 ≤ r := (le_max_left 1 R₀).trans hr_ge_R₁
  have hleft : 17 * qSlope ^ (r * d) ≤ x := hr_mem.2
  have hright : x < 17 * qSlope ^ ((r + 1) * d) := by
    by_contra hnot
    push Not at hnot
    have hsucc_mem : r + 1 ∈ S := ⟨by omega, hnot⟩
    have hle : r + 1 ≤ r := le_csSup hbdd hsucc_mem
    omega
  have hcard_le :
      (hofstadterSet ∩ Set.Icc 1 (17 * qSlope ^ (r * d))).ncard ≤
        (hofstadterSet ∩ Set.Icc 1 x).ncard :=
    Set.ncard_le_ncard
      (fun z ⟨hzA, hz1, hzr⟩ ↦ ⟨hzA, hz1, hzr.trans hleft⟩)
      ((Set.finite_Icc 1 x).inter_of_right hofstadterSet)
  have hconcat_le : concatCount (r * d) ≤
      (hofstadterSet ∩ Set.Icc 1 (17 * qSlope ^ (r * d))).ncard :=
    concatSet_eval_card_ge (Nat.mul_pos hr_ge_one hd_pos)
  have hcount_lb : κ * (qSlope ^ (r * d) : ℝ) ≤ (concatCount (r * d) : ℝ) :=
    hR₀ r hr_ge_R₀
  have hcard_real : κ * (qSlope ^ (r * d) : ℝ) ≤
      ((hofstadterSet ∩ Set.Icc 1 x).ncard : ℝ) :=
    hcount_lb.trans (Nat.cast_le.mpr (hconcat_le.trans hcard_le))
  have hx_lt_real : (x : ℝ) < 17 * ((qSlope ^ (r * d) : ℝ) * (qSlope ^ d : ℝ)) := by
    have h1 : (x : ℝ) < (17 * qSlope ^ ((r + 1) * d) : ℕ) := Nat.cast_lt.mpr hright
    have h2 : (r + 1) * d = r * d + d := by ring
    push_cast at h1
    rw [h2, pow_add] at h1
    linarith
  have hcx_le : c * (x : ℝ) ≤ κ * (qSlope ^ (r * d) : ℝ) := by
    have h1 : c * (x : ℝ) ≤ c * (17 * ((qSlope ^ (r * d) : ℝ) * (qSlope ^ d : ℝ))) :=
      mul_le_mul_of_nonneg_left hx_lt_real.le hc_pos.le
    have hqd_ne : (qSlope ^ d : ℝ) ≠ 0 := hqd_pos.ne'
    have hceq : c * (17 * ((qSlope ^ (r * d) : ℝ) * (qSlope ^ d : ℝ))) =
        κ * (qSlope ^ (r * d) : ℝ) := by
      dsimp only [c]
      field_simp [hqd_ne]
    exact h1.trans_eq hceq
  exact hcx_le.trans hcard_real

/-- Real-variable version of `\label{thm:main}`: there exists $c > 0$ such that for all
sufficiently large $x \in \mathbb{R}$, $c x \le \lvert A \cap [1, x] \rvert$. -/
theorem positive_lower_density_hofstadterSet_real :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * x ≤ ((((Nat.cast : ℕ → ℝ) '' hofstadterSet) ∩ Set.Icc (1 : ℝ) x).ncard : ℝ) := by
  classical
  obtain ⟨c₀, hc₀_pos, N₀, hN₀⟩ := positive_lower_density_hofstadterSet
  refine ⟨c₀ / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((max N₀ 1 : ℕ) : ℝ)] with x hx
  have hx_nonneg : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hx_ge_N₀ : N₀ ≤ ⌊x⌋₊ :=
    (le_max_left N₀ 1).trans (Nat.le_floor (by exact_mod_cast hx))
  have hx_ge_one : 1 ≤ ⌊x⌋₊ :=
    (le_max_right N₀ 1).trans (Nat.le_floor (by exact_mod_cast hx))
  have hfloor_x : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_le_two_floor : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.one_le_cast.mpr hx_ge_one
    linarith
  have hmul : (c₀ / 2) * x ≤ c₀ * (⌊x⌋₊ : ℝ) := by
    have h1 : (c₀ / 2) * x ≤ (c₀ / 2) * (2 * (⌊x⌋₊ : ℝ)) :=
      mul_le_mul_of_nonneg_left hx_le_two_floor (by positivity)
    linarith
  have hfin_real :
      ((((Nat.cast : ℕ → ℝ) '' hofstadterSet) ∩ Set.Icc (1 : ℝ) x)).Finite := by
    refine ((Set.finite_Icc 1 ⌊x⌋₊).image (Nat.cast : ℕ → ℝ)).subset ?_
    rintro y ⟨⟨k, _, rfl⟩, hk1, hkx⟩
    refine ⟨k, ⟨?_, Nat.le_floor hkx⟩, rfl⟩
    exact_mod_cast hk1
  have hcard_nat_le :
      (hofstadterSet ∩ Set.Icc 1 ⌊x⌋₊).ncard ≤
        (((Nat.cast : ℕ → ℝ) '' hofstadterSet) ∩ Set.Icc (1 : ℝ) x).ncard := by
    refine Set.ncard_le_ncard_of_injOn (Nat.cast : ℕ → ℝ)
      (fun k ⟨hkA, hk1, hkfl⟩ ↦ ⟨⟨k, hkA, rfl⟩, by exact_mod_cast hk1,
        (Nat.cast_le.mpr hkfl).trans (Nat.floor_le hx_nonneg)⟩)
      (fun k₁ _ k₂ _ heq ↦ Nat.cast_injective heq) hfin_real
  exact hmul.trans ((hN₀ ⌊x⌋₊ hx_ge_N₀).trans (Nat.cast_le.mpr hcard_nat_le))

/-- Reformulation of `\label{thm:main}` via `ProbabilityTheory.natInitialCount` and
`ProbabilityTheory.natInitialDensity`. -/
theorem positive_lower_density_natInitialDensity :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → c ≤ natInitialDensity hofstadterSet n := by
  classical
  obtain ⟨c₀, hc₀_pos, N₀, hN₀⟩ := positive_lower_density_hofstadterSet
  refine ⟨c₀ / 2, by positivity, max (N₀ + 1) 2, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hnm1 : N₀ ≤ n - 1 := by omega
  have hcount : (hofstadterSet ∩ Set.Icc 1 (n - 1)).ncard ≤
      natInitialCount hofstadterSet n := by
    rw [natInitialCount_eq_card_filter, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun k ⟨hkA, _, hkle⟩ ↦ ?_) (Finset.finite_toSet _)
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨by omega, hkA⟩
  have hmain := hN₀ (n - 1) hnm1
  have hn_le_two : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    have h2 : n ≤ 2 * (n - 1) := by omega
    exact_mod_cast h2
  have hdens : (c₀ / 2) * (n : ℝ) ≤ (natInitialCount hofstadterSet n : ℝ) := by
    calc (c₀ / 2) * (n : ℝ)
        ≤ (c₀ / 2) * (2 * ((n - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_le_two (by positivity)
      _ = c₀ * ((n - 1 : ℕ) : ℝ) := by ring
      _ ≤ ((hofstadterSet ∩ Set.Icc 1 (n - 1)).ncard : ℝ) := hmain
      _ ≤ (natInitialCount hofstadterSet n : ℝ) := Nat.cast_le.mpr hcount
  rw [natInitialDensity_def]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr hdens

end Papers.arxiv_2608_07910
