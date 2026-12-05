module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_32658.PhiCalculus
public import Papers.arxiv_2610_32658.SectionIdentities

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Symmetric Threshold Combinatorics and Sharpness Examples

Formalizes the threshold characterizations and sharpness examples from Section 1 and Section 6
(`sec:examples`) of `abkt.tex` (`arXiv:2610.32658`) under standard
Lean axioms: general support-cardinality characterizations of `disjointTestimony`,
`symmDisjointPivot`, and `sensitiveSet` for `thresholdEvent n k`; exact formulas, asymptotics,
and exponent-$1/2$ optimality for the OR threshold $H_{n, 1}$; and exact formulas, central
binomial bounds, and asymptotics for the Majority threshold $H_{2m+1, m+1}$ at $p = 1 / 2$.

## Main declarations

- `Papers.«arxiv-2610.32658».piL2Norm`, `Papers.«arxiv-2610.32658».sdpLowerBound`,
  `Papers.«arxiv-2610.32658».sdpLowerBoundPow`, `Papers.«arxiv-2610.32658».infLowerBoundTerm`.
- `Papers.«arxiv-2610.32658».mem_disjointTestimony_thresholdEvent`,
  `Papers.«arxiv-2610.32658».mem_symmDisjointPivot_thresholdEvent`,
  `Papers.«arxiv-2610.32658».mem_sensitiveSet_thresholdEvent`.
- `Papers.«arxiv-2610.32658».bernoulliHomMeasure_real_thresholdEvent_one`,
  `Papers.«arxiv-2610.32658».productGap_thresholdEvent_one`,
  `Papers.«arxiv-2610.32658».coordInf_thresholdEvent_one`,
  `Papers.«arxiv-2610.32658».symmDisjointPivotProb_thresholdEvent_one_fin_one`,
  `Papers.«arxiv-2610.32658».symmDisjointPivotProb_thresholdEvent_one`,
  `Papers.«arxiv-2610.32658».symmDisjointPivotProb_thresholdEvent_one_succ`,
  `Papers.«arxiv-2610.32658».or_piL2Norm_asymp`, `Papers.«arxiv-2610.32658».or_rhoL2Norm_asymp`,
  `Papers.«arxiv-2610.32658».or_sdp_bound_asymp`,
  `Papers.«arxiv-2610.32658».or_influence_bound_asymp`,
  `Papers.«arxiv-2610.32658».or_sdp_exponent_half_optimal`.
- `Papers.«arxiv-2610.32658».bernoulliHomMeasure_real_majority_half`,
  `Papers.«arxiv-2610.32658».disjointTestimony_majority_eq_empty`,
  `Papers.«arxiv-2610.32658».productGap_majority_half`,
  `Papers.«arxiv-2610.32658».coordInf_majority_half`,
  `Papers.«arxiv-2610.32658».symmDisjointPivotProb_majority_eq_zero`,
  `Papers.«arxiv-2610.32658».majority_centralBinom_bounds`,
  `Papers.«arxiv-2610.32658».majority_influence_bound_asymp`,
  `Papers.«arxiv-2610.32658».majority_sdp_bound_asymp`.

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`): `abkt.tex:373-430`,
  `abkt.tex:2701-2779` (`eq:symmetric-product-occurrence`, `eq:symmetric-SDP`,
  `eq:symmetric-influence`), `abkt.tex:2785-2850` (OR), `abkt.tex:2851-2912` (Majority).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Lower-bound functionals and $\ell^2$-norm of symmetric disjoint pivots -/

section BoundDefinitions

/-- The $\ell^2$-norm $\|\pi(A, B)\|_2 = (\sum_i \pi_i(A, B)^2)^{1/2}$. -/
noncomputable def piL2Norm {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : ℝ :=
  Real.sqrt (∑ i : ι, symmDisjointPivotProb p A B i ^ 2)

/-- Definitional expansion of `piL2Norm`. -/
theorem piL2Norm_def {ι : Type*} [Fintype ι] (p : unitInterval) (A B : Set (ι → Bool)) :
    piL2Norm p A B = Real.sqrt (∑ i : ι, symmDisjointPivotProb p A B i ^ 2) := by rfl

/-- Nonnegativity of `piL2Norm`. -/
theorem piL2Norm_nonneg {ι : Type*} [Fintype ι] (p : unitInterval) (A B : Set (ι → Bool)) :
    0 ≤ piL2Norm p A B := Real.sqrt_nonneg _

/-- The SDP lower bound from Theorem `thm:SDP-bound`, understood as $0$ when $\|\rho\|_2 = 0$. -/
noncomputable def sdpLowerBound {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : ℝ :=
  let q := min (p : ℝ) (1 - p)
  if rhoL2Norm p A B = 0 then 0
  else q ^ 2 * rhoL2Norm p A B /
    (12 * Real.sqrt (Real.log (6 * Real.sqrt ((bernoulliHomMeasure ι p).real A *
      (bernoulliHomMeasure ι p).real B) / (q ^ 2 * rhoL2Norm p A B))))

/-- Definitional expansion of `sdpLowerBound`. -/
theorem sdpLowerBound_def {ι : Type*} [Fintype ι] (p : unitInterval) (A B : Set (ι → Bool)) :
    sdpLowerBound p A B =
      let q := min (p : ℝ) (1 - p)
      if rhoL2Norm p A B = 0 then 0
      else q ^ 2 * rhoL2Norm p A B /
        (12 * Real.sqrt (Real.log (6 * Real.sqrt ((bernoulliHomMeasure ι p).real A *
          (bernoulliHomMeasure ι p).real B) / (q ^ 2 * rhoL2Norm p A B)))) := by rfl

/-- Generalized SDP lower bound with logarithmic exponent $\gamma$ (matching `sdpLowerBound`
at $\gamma = 1 / 2$ whenever the logarithm is nonnegative). -/
noncomputable def sdpLowerBoundPow {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) (γ : ℝ) : ℝ :=
  let q := min (p : ℝ) (1 - p)
  if rhoL2Norm p A B = 0 then 0
  else q ^ 2 * rhoL2Norm p A B /
    (12 * Real.log (6 * Real.sqrt ((bernoulliHomMeasure ι p).real A *
      (bernoulliHomMeasure ι p).real B) / (q ^ 2 * rhoL2Norm p A B)) ^ γ)

/-- Definitional expansion of `sdpLowerBoundPow`. -/
theorem sdpLowerBoundPow_def {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) (γ : ℝ) :
    sdpLowerBoundPow p A B γ =
      let q := min (p : ℝ) (1 - p)
      if rhoL2Norm p A B = 0 then 0
      else q ^ 2 * rhoL2Norm p A B /
        (12 * Real.log (6 * Real.sqrt ((bernoulliHomMeasure ι p).real A *
          (bernoulliHomMeasure ι p).real B) / (q ^ 2 * rhoL2Norm p A B)) ^ γ) := by rfl

/-- The influence lower bound term from Theorem `thm:influence-bound` (up to the universal
constant $c$), understood as $0$ when $\sqrt{\mu_p(A)\mu_p(B)} = 0$. -/
noncomputable def infLowerBoundTerm {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) : ℝ :=
  let R := Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B)
  if R = 0 then 0
  else (min (p : ℝ) (1 - p) ^ 2 / ((p : ℝ) * (1 - p) * kkHyperconst p)) *
    talagrandPersp R ((p : ℝ) * (1 - p) * totalInfProduct p A B)

/-- Definitional expansion of `infLowerBoundTerm`. -/
theorem infLowerBoundTerm_def {ι : Type*} [Fintype ι] (p : unitInterval)
    (A B : Set (ι → Bool)) :
    infLowerBoundTerm p A B =
      let R := Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B)
      if R = 0 then 0
      else (min (p : ℝ) (1 - p) ^ 2 / ((p : ℝ) * (1 - p) * kkHyperconst p)) *
        talagrandPersp R ((p : ℝ) * (1 - p) * totalInfProduct p A B) := by rfl

end BoundDefinitions

/-! ### Private combinatorial and analytic helpers -/

section PrivateHelpers

private lemma measurableSet_boolFun {ι : Type*} [Finite ι] (A : Set (ι → Bool)) :
    MeasurableSet A := by rw [measurableSpace_pi_bool_eq_top]; trivial

private lemma measurableSet_prod_boolFun {ι : Type*} [Finite ι]
    (E : Set ((ι → Bool) × (ι → Bool))) : MeasurableSet E :=
  Set.Countable.measurableSet (Set.to_countable E)

private lemma filter_setCoord_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ setCoord x i false j = true) =
      (Finset.univ.erase i).filter (fun j : Fin n ↦ x j = true) := by
  ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, setCoord_of_ne]

private lemma card_filter_setCoord_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ setCoord x i true j = true)).card =
      ((Finset.univ.erase i).filter (fun j : Fin n ↦ x j = true)).card + 1 := by
  rw [show Finset.univ.filter (fun j : Fin n ↦ setCoord x i true j = true) =
      insert i ((Finset.univ.erase i).filter (fun j : Fin n ↦ x j = true)) by
    ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, setCoord_of_ne],
    Finset.card_insert_of_notMem (by simp)]

private lemma filter_or_setCoord_ff {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦
        setCoord x i false j = true ∨ setCoord y i false j = true) =
      (Finset.univ.erase i).filter (fun j : Fin n ↦ x j = true ∨ y j = true) := by
  ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, setCoord_of_ne]

private lemma card_filter_or_setCoord_tf {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦
        setCoord x i true j = true ∨ setCoord y i false j = true)).card =
      ((Finset.univ.erase i).filter (fun j : Fin n ↦ x j = true ∨ y j = true)).card + 1 := by
  rw [show Finset.univ.filter (fun j : Fin n ↦
        setCoord x i true j = true ∨ setCoord y i false j = true) =
      insert i ((Finset.univ.erase i).filter (fun j : Fin n ↦ x j = true ∨ y j = true)) by
    ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, setCoord_of_ne],
    Finset.card_insert_of_notMem (by simp)]

private lemma card_filter_or_setCoord_ft {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦
        setCoord x i false j = true ∨ setCoord y i true j = true)).card =
      ((Finset.univ.erase i).filter (fun j : Fin n ↦ x j = true ∨ y j = true)).card + 1 := by
  rw [show Finset.univ.filter (fun j : Fin n ↦
        setCoord x i false j = true ∨ setCoord y i true j = true) =
      insert i ((Finset.univ.erase i).filter (fun j : Fin n ↦ x j = true ∨ y j = true)) by
    ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, setCoord_of_ne],
    Finset.card_insert_of_notMem (by simp)]

private lemma indicatorConfig_mem_thresholdEvent_iff {n k : ℕ} (K : Finset (Fin n)) :
    indicatorConfig (K : Set (Fin n)) ∈ thresholdEvent n k ↔ k ≤ K.card := by
  rw [mem_thresholdEvent_iff_card,
    show Finset.univ.filter (fun i : Fin n ↦ indicatorConfig (K : Set (Fin n)) i = true) = K by
      ext i; simp [indicatorConfig_apply_eq_true]]

private def singleTrue {n : ℕ} (i : Fin n) : Fin n → Bool := fun j ↦ decide (j = i)

private lemma singleTrue_injective {n : ℕ} : Function.Injective (singleTrue (n := n)) :=
  fun i _ hij ↦ by simpa [singleTrue] using congr_fun hij i

private lemma eq_singleTrue_of_filter_eq_singleton {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : Finset.univ.filter (fun j : Fin n ↦ x j = true) = {i}) : x = singleTrue i := by
  ext j; have hj := Finset.ext_iff.mp hx j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
  cases hxj : x j <;> simp_all [singleTrue]

private lemma bernoulliHomMeasure_real_singleton_false {n : ℕ} (p : unitInterval) :
    (bernoulliHomMeasure (Fin n) p).real {fun _ : Fin n ↦ false} = (1 - (p : ℝ)) ^ n := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]; simp

private lemma bernoulliHomMeasure_real_singleton_singleTrue {m : ℕ} (p : unitInterval)
    (i : Fin (m + 1)) :
    (bernoulliHomMeasure (Fin (m + 1)) p).real {singleTrue i} =
      (p : ℝ) * (1 - (p : ℝ)) ^ m := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hcongr : ∏ j ∈ Finset.univ.erase i,
      (if singleTrue i j = true then (p : ℝ) else 1 - (p : ℝ)) =
      ∏ _j ∈ Finset.univ.erase i, (1 - (p : ℝ)) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [singleTrue, (Finset.mem_erase.mp hj).1]
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]; simp [singleTrue]

private lemma measureReal_compl_eq_one_sub {ι : Type*} [Finite ι] (p : unitInterval)
    (A : Set (ι → Bool)) :
    (bernoulliHomMeasure ι p).real Aᶜ = 1 - (bernoulliHomMeasure ι p).real A := by
  have h := measureReal_add_measureReal_compl (μ := bernoulliHomMeasure ι p)
    (measurableSet_boolFun A)
  have huniv : (bernoulliHomMeasure ι p).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  linarith

private lemma sqrt_mul_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x * x = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]; conv_lhs => rhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add' hx (by norm_num)]; norm_num

private lemma log_div_rpow_pow {c α q : ℝ} {n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 0 < (n : ℝ)) :
    Real.log (c / ((n : ℝ) ^ α * q ^ (2 * n))) =
      Real.log c - α * Real.log (n : ℝ) + 2 * (-Real.log q) * (n : ℝ) := by
  rw [Real.log_div hc.ne' (by positivity),
    Real.log_mul (Real.rpow_pos_of_pos hn α).ne' (pow_pos hq _).ne',
    Real.log_rpow hn, Real.log_pow]; push_cast; ring

private lemma log_linear_sandwich {a b L : ℝ} (hL : 0 < L) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀,
      L * (n : ℝ) ≤ a - b * Real.log (n : ℝ) + 2 * L * (n : ℝ) ∧
        a - b * Real.log (n : ℝ) + 2 * L * (n : ℝ) ≤ 3 * L * (n : ℝ) := by
  let B : ℝ := max (|b|) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let α : ℝ := L / (2 * B)
  have hα : 0 < α := div_pos hL (mul_pos two_pos hB)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((|a| + B * (1 + |Real.log α|)) / (L / 2))
  refine ⟨max N₁ 2, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ 2).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ α * (n : ℝ) - 1 - Real.log α := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hα hn_pos)
    rw [Real.log_mul hα.ne' hn_pos.ne'] at h1; linarith
  have hBα : B * α = L / 2 := by dsimp only [α]; field_simp [hB.ne']
  have hblog : |b * Real.log (n : ℝ)| ≤ L / 2 * (n : ℝ) + B * (1 + |Real.log α|) := by
    rw [abs_mul, abs_of_nonneg hlog_nn]
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left (|b|) 1) hlog_nn,
      mul_le_mul_of_nonneg_left hlog_le hB.le, neg_le_abs (Real.log α)]
  have hconst : |a| + B * (1 + |Real.log α|) ≤ L / 2 * (n : ℝ) := by
    have hN₁n : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ 2).trans hn
    linarith [((div_lt_iff₀ (half_pos hL)).mp (lt_of_lt_of_le hN₁ hN₁n)).le]
  constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le (b * Real.log (n : ℝ)),
    le_abs_self (b * Real.log (n : ℝ))]

end PrivateHelpers

/-! ### General threshold characterizations -/

section ThresholdCharacterizations

/-- Support-cardinality characterization of disjoint testimony for symmetric threshold events
(`eq:symmetric-product-occurrence`): $(x, y) \in H_{n, k} \boxtimes H_{n, k}$ iff
$|X| \ge k$, $|Y| \ge k$, and $|X \cup Y| \ge 2k$. -/
theorem mem_disjointTestimony_thresholdEvent {n k : ℕ} {x y : Fin n → Bool} :
    (x, y) ∈ disjointTestimony (thresholdEvent n k) (thresholdEvent n k) ↔
      k ≤ (Finset.univ.filter fun i : Fin n ↦ x i = true).card ∧
      k ≤ (Finset.univ.filter fun i : Fin n ↦ y i = true).card ∧
      2 * k ≤ (Finset.univ.filter fun i : Fin n ↦ x i = true ∨ y i = true).card := by
  classical
  set X := Finset.univ.filter fun i : Fin n ↦ x i = true
  set Y := Finset.univ.filter fun i : Fin n ↦ y i = true
  rw [show Finset.univ.filter (fun i : Fin n ↦ x i = true ∨ y i = true) = X ∪ Y by
        ext i; simp [X, Y],
    mem_disjointTestimony_iff_of_isUpperSet
      (isUpperSet_thresholdEvent n k) (isUpperSet_thresholdEvent n k)]
  constructor
  · rintro ⟨K, L, hKx, hLy, hKL, hKA, hLB⟩
    let Kf := K.toFinset; let Lf := L.toFinset
    have hKf_sub : Kf ⊆ X := fun i hi ↦ by
      simpa [X, mem_openCoords] using hKx (Set.mem_toFinset.mp hi)
    have hLf_sub : Lf ⊆ Y := fun i hi ↦ by
      simpa [Y, mem_openCoords] using hLy (Set.mem_toFinset.mp hi)
    have hdisj : Disjoint Kf Lf := Finset.disjoint_left.mpr fun i hiK hiL ↦
      Set.disjoint_left.mp hKL (Set.mem_toFinset.mp hiK) (Set.mem_toFinset.mp hiL)
    have hKcard : k ≤ Kf.card :=
      (indicatorConfig_mem_thresholdEvent_iff Kf).mp (by simpa [Kf] using hKA)
    have hLcard : k ≤ Lf.card :=
      (indicatorConfig_mem_thresholdEvent_iff Lf).mp (by simpa [Lf] using hLB)
    refine ⟨hKcard.trans (Finset.card_le_card hKf_sub),
      hLcard.trans (Finset.card_le_card hLf_sub), ?_⟩
    have hle := Finset.card_le_card (Finset.union_subset_union hKf_sub hLf_sub)
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  · rintro ⟨hX, hY, hXY⟩
    set A₀ := X \ Y; set B₀ := Y \ X; set C₀ := X ∩ Y
    have hA₀C₀ : Disjoint A₀ C₀ := Finset.disjoint_sdiff_inter X Y
    have hB₀C₀ : Disjoint B₀ C₀ := by
      simpa only [Finset.inter_comm] using Finset.disjoint_sdiff_inter Y X
    have hXC : X.card = A₀.card + C₀.card := by
      rw [← Finset.card_union_of_disjoint hA₀C₀, Finset.sdiff_union_inter]
    have hYC : Y.card = B₀.card + C₀.card := by
      rw [← Finset.card_union_of_disjoint hB₀C₀,
        show B₀ ∪ C₀ = Y \ X ∪ Y ∩ X by simp [B₀, C₀, Finset.inter_comm],
        Finset.sdiff_union_inter]
    have hUcard : (X ∪ Y).card = A₀.card + B₀.card + C₀.card := by
      have h1 : (X ∪ Y).card + C₀.card = X.card + Y.card := Finset.card_union_add_card_inter X Y
      omega
    obtain ⟨C₁, hC₁_sub, hC₁_card⟩ :=
      Finset.exists_subset_card_eq (show k - A₀.card ≤ C₀.card by omega)
    obtain ⟨C₂, hC₂_sub, hC₂_card⟩ := Finset.exists_subset_card_eq
      (show k - B₀.card ≤ (C₀ \ C₁).card by
        rw [Finset.card_sdiff_of_subset hC₁_sub, hC₁_card]; omega)
    have hA₀B₀ : Disjoint A₀ B₀ := Finset.disjoint_left.mpr fun i hA hB ↦
      (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1
    have hKL : Disjoint (A₀ ∪ C₁) (B₀ ∪ C₂) := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
          ⟨hA₀B₀, hA₀C₀.mono_right (hC₂_sub.trans Finset.sdiff_subset)⟩,
        Finset.disjoint_union_right.mpr ⟨hB₀C₀.symm.mono_left hC₁_sub,
          (Finset.disjoint_sdiff (s := C₁) (t := C₀)).mono_right hC₂_sub⟩⟩
    refine ⟨((A₀ ∪ C₁ : Finset (Fin n)) : Set (Fin n)),
      ((B₀ ∪ C₂ : Finset (Fin n)) : Set (Fin n)),
      fun i hi ↦ ?_, fun i hi ↦ ?_, Finset.disjoint_coe.mpr hKL, ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hi) with hA | hC
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hA).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hC₁_sub hC)).1).2
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hi) with hB | hC
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.sdiff_subset (hC₂_sub hC))).2).2
    · rw [indicatorConfig_mem_thresholdEvent_iff,
        Finset.card_union_of_disjoint (hA₀C₀.mono_right hC₁_sub), hC₁_card]; omega
    · rw [indicatorConfig_mem_thresholdEvent_iff,
        Finset.card_union_of_disjoint (hB₀C₀.mono_right (hC₂_sub.trans Finset.sdiff_subset)),
        hC₂_card]; omega

/-- Support-cardinality characterization of symmetric disjoint pivots for symmetric threshold
events (`eq:symmetric-SDP`). -/
theorem mem_symmDisjointPivot_thresholdEvent {n k : ℕ} (hk : 1 ≤ k) {x y : Fin n → Bool}
    {i : Fin n} :
    (x, y) ∈ symmDisjointPivot (thresholdEvent n k) (thresholdEvent n k) i ↔
      k ≤ ((Finset.univ.erase i).filter fun j : Fin n ↦ x j = true).card ∧
      k ≤ ((Finset.univ.erase i).filter fun j : Fin n ↦ y j = true).card ∧
      ((Finset.univ.erase i).filter fun j : Fin n ↦ x j = true ∨ y j = true).card =
        2 * k - 1 := by
  rw [mem_symmDisjointPivot]; dsimp only
  rw [mem_disjointTestimony_thresholdEvent, mem_disjointTestimony_thresholdEvent,
    mem_disjointTestimony_thresholdEvent, filter_setCoord_false, filter_setCoord_false,
    filter_or_setCoord_ff, card_filter_setCoord_true, card_filter_or_setCoord_tf,
    card_filter_setCoord_true, card_filter_or_setCoord_ft]
  omega

/-- Support-cardinality characterization of coordinate sensitivity (pivotality) for symmetric
threshold events (`eq:symmetric-influence`). -/
theorem mem_sensitiveSet_thresholdEvent {n k : ℕ} (hk : 1 ≤ k) {x : Fin n → Bool} {i : Fin n} :
    x ∈ sensitiveSet (thresholdEvent n k) i ↔
      ((Finset.univ.erase i).filter fun j : Fin n ↦ x j = true).card = k - 1 := by
  rw [sensitiveSet_eq_coordSection_sdiff_of_isUpperSet (isUpperSet_thresholdEvent n k) i,
    Set.mem_sdiff, mem_coordSection, mem_coordSection, mem_thresholdEvent_iff_card,
    mem_thresholdEvent_iff_card, card_filter_setCoord_true, filter_setCoord_false]
  omega

end ThresholdCharacterizations

/-! ### The OR threshold $H_{n, 1}$ and optimality of the exponent $1 / 2$ -/

section ORThreshold

/-- Probability of the OR threshold event: $\mu_p(H_{n, 1}) = 1 - (1 - p)^n$. -/
theorem bernoulliHomMeasure_real_thresholdEvent_one (n : ℕ) (p : unitInterval) :
    (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) = 1 - (1 - (p : ℝ)) ^ n := by
  have hcompl : (thresholdEvent n 1)ᶜ = {fun _ : Fin n ↦ false} := by
    ext x; simp only [Set.mem_compl_iff, mem_thresholdEvent_iff_card, Set.mem_singleton_iff,
      not_le, Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      forall_true_left, Bool.not_eq_true, funext_iff]
  have h := measureReal_compl_eq_one_sub p (thresholdEvent n 1)
  rw [hcompl, bernoulliHomMeasure_real_singleton_false] at h; linarith

/-- Exact product-space BK gap for the OR threshold $H_{m+1, 1}$:
$D(H_{m+1, 1}, H_{m+1, 1}) = (m + 1) p^2 (1 - p)^{2m}$. -/
theorem productGap_thresholdEvent_one (m : ℕ) (p : unitInterval) :
    productGap p (thresholdEvent (m + 1) 1) (thresholdEvent (m + 1) 1) =
      (m + 1 : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * m) := by
  rw [productGap_eq_defectEvent_measureReal]
  have hdef : defectEvent (thresholdEvent (m + 1) 1) (thresholdEvent (m + 1) 1) =
      ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        ({(singleTrue i, singleTrue i)} : Set ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool))) := by
    ext ⟨x, y⟩; simp only [mem_defectEvent, mem_thresholdEvent_iff_card,
      mem_disjointTestimony_thresholdEvent, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hX, hY, hnot⟩
      have hX_sub : Finset.univ.filter (fun i : Fin (m + 1) ↦ x i = true) ⊆
          Finset.univ.filter (fun i : Fin (m + 1) ↦ x i = true ∨ y i = true) := fun _ h ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, Or.inl (Finset.mem_filter.mp h).2⟩
      have hY_sub : Finset.univ.filter (fun i : Fin (m + 1) ↦ y i = true) ⊆
          Finset.univ.filter (fun i : Fin (m + 1) ↦ x i = true ∨ y i = true) := fun _ h ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, Or.inr (Finset.mem_filter.mp h).2⟩
      obtain ⟨i, hiU⟩ := Finset.card_eq_one.mp
        (le_antisymm (by omega) (hX.trans (Finset.card_le_card hX_sub)))
      exact ⟨i, eq_singleTrue_of_filter_eq_singleton
          (Finset.eq_of_subset_of_card_le (hiU ▸ hX_sub) (by simpa using hX)),
        eq_singleTrue_of_filter_eq_singleton
          (Finset.eq_of_subset_of_card_le (hiU ▸ hY_sub) (by simpa using hY))⟩
    · rintro ⟨i, rfl, rfl⟩
      simp [show Finset.univ.filter (fun j : Fin (m + 1) ↦ singleTrue i j = true) = {i} by
        ext j; simp [singleTrue]]
  rw [hdef, measureReal_biUnion_finset
    (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr fun h ↦
      hij (singleTrue_injective (Prod.mk.inj h).1))
    (fun _ _ ↦ measurableSet_prod_boolFun _)]
  have hterm : ∀ i : Fin (m + 1),
      ((bernoulliHomMeasure (Fin (m + 1)) p).prod (bernoulliHomMeasure (Fin (m + 1)) p)).real
        {(singleTrue i, singleTrue i)} = (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * m) := fun i ↦ by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod,
      bernoulliHomMeasure_real_singleton_singleTrue]; ring
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Exact coordinate influence for the OR threshold $H_{m+1, 1}$:
$\mathrm{Inf}_i(H_{m+1, 1}) = (1 - p)^m$. -/
theorem coordInf_thresholdEvent_one (m : ℕ) (p : unitInterval) (i : Fin (m + 1)) :
    coordInf p (thresholdEvent (m + 1) 1) i = (1 - (p : ℝ)) ^ m := by
  rw [coordInf_def]
  have hsens : sensitiveSet (thresholdEvent (m + 1) 1) i =
      ({fun _ : Fin (m + 1) ↦ false} : Set (Fin (m + 1) → Bool)) ∪ {singleTrue i} := by
    ext x; rw [mem_sensitiveSet_thresholdEvent le_rfl, Nat.sub_self, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_singleton_iff, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Bool.not_eq_true]
    constructor
    · intro h; cases hxi : x i
      · left; ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp_all
      · right; ext j; by_cases hji : j = i
        · subst hji; simp [singleTrue, hxi]
        · simp [singleTrue, hji, h hji]
    · rintro (rfl | rfl) j hji <;> simp [singleTrue, hji]
  have hdisj : Disjoint ({fun _ : Fin (m + 1) ↦ false} : Set (Fin (m + 1) → Bool))
      {singleTrue i} :=
    Set.disjoint_singleton.mpr fun h ↦ by simpa [singleTrue] using congr_fun h i
  rw [hsens, measureReal_union hdisj (measurableSet_boolFun _) (measure_ne_top _ _)
    (measure_ne_top _ _), bernoulliHomMeasure_real_singleton_false,
    bernoulliHomMeasure_real_singleton_singleTrue]; ring

/-- On `Fin 1`, the OR threshold has no symmetric disjoint pivots:
$\pi_i(H_{1, 1}, H_{1, 1}) = 0$. -/
theorem symmDisjointPivotProb_thresholdEvent_one_fin_one (p : unitInterval) (i : Fin 1) :
    symmDisjointPivotProb p (thresholdEvent 1 1) (thresholdEvent 1 1) i = 0 := by
  have hemp : symmDisjointPivot (thresholdEvent 1 1) (thresholdEvent 1 1) i = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨x, y⟩ hxy
    rw [mem_symmDisjointPivot_thresholdEvent le_rfl] at hxy
    have hcard := Finset.card_filter_le (Finset.univ.erase i)
      (fun j : Fin 1 ↦ x j = true ∨ y j = true)
    have herase : (Finset.univ.erase i).card = 0 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [symmDisjointPivotProb_def, hemp, measureReal_empty]

/-- Exact symmetric disjoint pivot probability for the OR threshold $H_{m+2, 1}$:
$\pi_i(H_{m+2, 1}, H_{m+2, 1}) = (m + 1) p^2 (1 - p)^{2m}$. -/
theorem symmDisjointPivotProb_thresholdEvent_one (m : ℕ) (p : unitInterval) (i : Fin (m + 2)) :
    symmDisjointPivotProb p (thresholdEvent (m + 2) 1) (thresholdEvent (m + 2) 1) i =
      (m + 1 : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * m) := by
  let S : Fin (m + 2) → Set (Fin (m + 2) → Bool) :=
    fun j ↦ {x | (Finset.univ.erase i).filter (fun k ↦ x k = true) = {j}}
  have hsdp : symmDisjointPivot (thresholdEvent (m + 2) 1) (thresholdEvent (m + 2) 1) i =
      ⋃ j ∈ Finset.univ.erase i, (S j ×ˢ S j) := by
    ext ⟨x, y⟩; rw [mem_symmDisjointPivot_thresholdEvent le_rfl, Set.mem_iUnion₂]
    simp only [Set.mem_prod, S, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hX, hY, hU⟩
      obtain ⟨j, hjU⟩ := Finset.card_eq_one.mp hU
      have hj_ne : j ≠ i :=
        (Finset.mem_erase.mp (Finset.mem_filter.mp (hjU ▸ Finset.mem_singleton_self j)).1).1
      have hXsub : (Finset.univ.erase i).filter (fun k ↦ x k = true) ⊆ {j} := fun _ h ↦
        hjU ▸ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h).1, Or.inl (Finset.mem_filter.mp h).2⟩
      have hYsub : (Finset.univ.erase i).filter (fun k ↦ y k = true) ⊆ {j} := fun _ h ↦
        hjU ▸ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h).1, Or.inr (Finset.mem_filter.mp h).2⟩
      exact ⟨j, hj_ne, Finset.eq_of_subset_of_card_le hXsub (by simpa using hX),
        Finset.eq_of_subset_of_card_le hYsub (by simpa using hY)⟩
    · rintro ⟨j, _, hX, hY⟩
      have hU : (Finset.univ.erase i).filter (fun k ↦ x k = true ∨ y k = true) = {j} := by
        rw [show (Finset.univ.erase i).filter (fun k ↦ x k = true ∨ y k = true) =
          (Finset.univ.erase i).filter (fun k ↦ x k = true) ∪
            (Finset.univ.erase i).filter (fun k ↦ y k = true) by
          ext k; simp only [Finset.mem_filter, Finset.mem_union]; tauto,
          hX, hY, Finset.union_idempotent]
      simp [hX, hY, hU]
  have hS_meas : ∀ j ∈ Finset.univ.erase i,
      (bernoulliHomMeasure (Fin (m + 2)) p).real (S j) = (p : ℝ) * (1 - (p : ℝ)) ^ m := by
    intro j hj; have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    let x0 : Fin (m + 2) → Bool := singleTrue j
    let x1 : Fin (m + 2) → Bool := setCoord (singleTrue j) i true
    have hSeq : S j = {x0} ∪ {x1} := by
      ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro hx
        have hmem : ∀ k ≠ i, x k = true ↔ k = j := fun k hki ↦ by
          simpa [hki] using Finset.ext_iff.mp hx k
        cases hxi : x i
        · left; ext k; by_cases hki : k = i
          · subst hki; simp [x0, singleTrue, hxi, hji.symm]
          · have hk := hmem k hki; cases hxk : x k <;> simp_all [x0, singleTrue]
        · right; ext k; by_cases hki : k = i
          · subst hki; simp [x1, hxi]
          · have hk := hmem k hki
            rw [show x1 k = singleTrue j k from setCoord_of_ne _ _ hki]
            cases hxk : x k <;> simp_all [singleTrue]
      · rintro (rfl | rfl) <;> ext k <;>
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_singleton, x0, x1]
        · exact ⟨fun h ↦ by simpa [singleTrue] using h.2,
            fun h ↦ by subst h; simp [hji, singleTrue]⟩
        · exact ⟨fun h ↦ by rw [setCoord_of_ne _ _ h.1] at h; simpa [singleTrue] using h.2,
            fun h ↦ by subst h; rw [setCoord_of_ne _ _ hji]; simp [hji, singleTrue]⟩
    have hdisj01 : Disjoint ({x0} : Set (Fin (m + 2) → Bool)) {x1} :=
      Set.disjoint_singleton.mpr fun h ↦ by
        simpa [x0, x1, singleTrue, hji.symm] using congr_fun h i
    have hx1 : (bernoulliHomMeasure (Fin (m + 2)) p).real {x1} =
        (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ m := by
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
      have hcongr : ∏ k ∈ (Finset.univ.erase i).erase j,
          (if x1 k = true then (p : ℝ) else 1 - (p : ℝ)) =
          ∏ _k ∈ (Finset.univ.erase i).erase j, (1 - (p : ℝ)) :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [x1, setCoord_of_ne _ _ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            singleTrue, (Finset.mem_erase.mp hk).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hj,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp [x1, setCoord_of_ne _ _ hji, singleTrue]; ring
    rw [hSeq, measureReal_union hdisj01 (measurableSet_boolFun _) (measure_ne_top _ _)
      (measure_ne_top _ _), bernoulliHomMeasure_real_singleton_singleTrue p j, hx1]; ring
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase i) : Set (Fin (m + 2)))
      (fun j ↦ S j ×ˢ S j) := fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦
    hne (Finset.singleton_injective ((Set.mem_prod.mp h1).1.symm.trans (Set.mem_prod.mp h2).1))
  rw [symmDisjointPivotProb_def, hsdp,
    measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_prod_boolFun _)]
  have hsum : ∀ j ∈ Finset.univ.erase i,
      ((bernoulliHomMeasure (Fin (m + 2)) p).prod (bernoulliHomMeasure (Fin (m + 2)) p)).real
        (S j ×ˢ S j) = (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * m) := fun j hj ↦ by
    rw [measureReal_prod_prod, hS_meas j hj]; ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, show m + 2 - 1 = m + 1 by omega, nsmul_eq_mul]
  push_cast; ring

/-- Unified formula for `symmDisjointPivotProb` on `Fin (n + 1)` for $H_{n+1, 1}$. -/
theorem symmDisjointPivotProb_thresholdEvent_one_succ (n : ℕ) (p : unitInterval)
    (i : Fin (n + 1)) :
    symmDisjointPivotProb p (thresholdEvent (n + 1) 1) (thresholdEvent (n + 1) 1) i =
      (n : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * (n - 1)) := by
  cases n with
  | zero => simpa using symmDisjointPivotProb_thresholdEvent_one_fin_one p i
  | succ m =>
    simpa [Nat.cast_add, Nat.cast_one] using symmDisjointPivotProb_thresholdEvent_one m p i

private lemma or_mu_bounds {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (p : ℝ) ≤ (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) ∧
    (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) ≤ 1 := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  rw [bernoulliHomMeasure_real_thresholdEvent_one]
  have hqn : (1 - (p : ℝ)) ^ n ≤ (1 - (p : ℝ)) ^ 1 := pow_le_pow_of_le_one hq.le (by linarith) hn
  simp only [pow_one] at hqn
  exact ⟨by linarith, by linarith [pow_nonneg hq.le n]⟩

private lemma or_l2_asymp_helper {p : unitInterval} (hp1 : (p : ℝ) < 1)
    {c C : ℝ} {f : ℕ → ℝ}
    (hf : ∀ m : ℕ, c * ((m : ℝ) + 2) * (1 - (p : ℝ)) ^ (2 * m) ≤ f m ∧
      f m ≤ C * ((m : ℝ) + 2) * (1 - (p : ℝ)) ^ (2 * m))
    (hc : 0 < c) (hC : 0 < C) :
    ∃ c' C' : ℝ, ∃ N₀ : ℕ, 0 < c' ∧ 0 < C' ∧ ∀ n ≥ N₀,
      c' * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n) ≤ Real.sqrt (n : ℝ) * f (n - 2) ∧
      Real.sqrt (n : ℝ) * f (n - 2) ≤ C' * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  refine ⟨c / (1 - (p : ℝ)) ^ 4, C / (1 - (p : ℝ)) ^ 4, 2, by positivity, by positivity,
    fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  have hpow : (1 - (p : ℝ)) ^ (2 * (m + 2)) =
      (1 - (p : ℝ)) ^ 4 * (1 - (p : ℝ)) ^ (2 * m) := by ring
  have hrpow : Real.sqrt ((m + 2 : ℕ) : ℝ) * ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) by push_cast; ring]
    exact sqrt_mul_eq_rpow_three_halves (by positivity)
  rw [hpow, ← hrpow]; have hq4 : (1 - (p : ℝ)) ^ 4 ≠ 0 := (pow_pos hq 4).ne'
  obtain ⟨hlo, hhi⟩ := hf m
  exact ⟨(show _ = Real.sqrt ((m + 2 : ℕ) : ℝ) * (c * ((m : ℝ) + 2) * (1 - (p : ℝ)) ^ (2 * m)) by
      field_simp [hq4]).le.trans (mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg _)),
    (mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg _)).trans_eq (by field_simp [hq4])⟩

/-- Asymptotic order of $\|\pi(H_{n, 1}, H_{n, 1})\|_2 \asymp_p n^{3/2} (1 - p)^{2n}$. -/
theorem or_piL2Norm_asymp {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c C : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 0 < C ∧ ∀ n ≥ N₀,
      c * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n) ≤
        piL2Norm p (thresholdEvent n 1) (thresholdEvent n 1) ∧
      piL2Norm p (thresholdEvent n 1) (thresholdEvent n 1) ≤
        C * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * m)
  obtain ⟨c, C, N₀, hc, hC, h⟩ := or_l2_asymp_helper hp1 (f := f) (c := (p : ℝ) ^ 2 / 2)
    (C := (p : ℝ) ^ 2) (fun m ↦ ⟨mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (p : ℝ)]) (pow_nonneg hq.le _),
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p : ℝ)]) (pow_nonneg hq.le _)⟩)
    (by positivity) (by positivity)
  refine ⟨c, C, max N₀ 2, hc, hC, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (le_max_right N₀ 2) hn)
  have heq : piL2Norm p (thresholdEvent (m + 2) 1) (thresholdEvent (m + 2) 1) =
      Real.sqrt ((m + 2 : ℕ) : ℝ) * f (m + 2 - 2) := by
    rw [piL2Norm_def, Nat.add_sub_cancel]; simp_rw [symmDisjointPivotProb_thresholdEvent_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  rw [heq]; exact h (m + 2) (le_trans (le_max_left N₀ 2) hn)

/-- Asymptotic order of $\|\rho(H_{n, 1}, H_{n, 1})\|_2 \asymp_p n^{3/2} (1 - p)^{2n}$. -/
theorem or_rhoL2Norm_asymp {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c C : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 0 < C ∧ ∀ n ≥ N₀,
      c * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n) ≤
        rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1) ∧
      rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1) ≤
        C * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let f : ℕ → ℝ := fun m ↦
    ((1 - (p : ℝ)) ^ 2 + ((m : ℝ) + 1) * (p : ℝ) ^ 2) * (1 - (p : ℝ)) ^ (2 * m)
  obtain ⟨c, C, N₀, hc, hC, h⟩ := or_l2_asymp_helper hp1 (f := f) (c := (p : ℝ) ^ 2 / 2)
    (C := (1 - (p : ℝ)) ^ 2 + (p : ℝ) ^ 2)
    (fun m ↦ ⟨mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (1 - (p : ℝ)), sq_nonneg (p : ℝ)]) (pow_nonneg hq.le _),
      mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (1 - (p : ℝ)), sq_nonneg (p : ℝ)]) (pow_nonneg hq.le _)⟩)
    (by positivity) (by positivity)
  refine ⟨c, C, max N₀ 2, hc, hC, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (le_max_right N₀ 2) hn)
  have heq : rhoL2Norm p (thresholdEvent (m + 2) 1) (thresholdEvent (m + 2) 1) =
      Real.sqrt ((m + 2 : ℕ) : ℝ) * f (m + 2 - 2) := by
    rw [rhoL2Norm_def, Nat.add_sub_cancel]
    have hcoord : ∀ i : Fin (m + 2),
        rhoCoord p (thresholdEvent (m + 2) 1) (thresholdEvent (m + 2) 1) i = f m := fun i ↦ by
      rw [rhoCoord_def, coordInf_thresholdEvent_one (m + 1) p i,
        symmDisjointPivotProb_thresholdEvent_one m p i]; dsimp only [f]; ring
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  rw [heq]; exact h (m + 2) (le_trans (le_max_left N₀ 2) hn)

private lemma or_sdp_log_sandwich {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ cρ Cρ : ℝ, ∃ N₀ : ℕ, 0 < cρ ∧ 0 < Cρ ∧ 2 ≤ N₀ ∧ ∀ n ≥ N₀,
      cρ * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n) ≤
        rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1) ∧
      rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1) ≤
        Cρ * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n) ∧
      (-Real.log (1 - (p : ℝ))) * (n : ℝ) ≤
        Real.log (6 * Real.sqrt ((bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) *
            (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1)) /
          (min (p : ℝ) (1 - p) ^ 2 * rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1))) ∧
      Real.log (6 * Real.sqrt ((bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) *
            (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1)) /
          (min (p : ℝ) (1 - p) ^ 2 * rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1))) ≤
        3 * (-Real.log (1 - (p : ℝ))) * (n : ℝ) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hr : 0 < min (p : ℝ) (1 - p) := lt_min hp0 hq
  have hL : 0 < -Real.log (1 - (p : ℝ)) := neg_pos.mpr (Real.log_neg hq (by linarith))
  obtain ⟨cρ, Cρ, Nρ, hcρ, hCρ, hρ⟩ := or_rhoL2Norm_asymp hp0 hp1
  obtain ⟨N₁, _, hsand₁⟩ := log_linear_sandwich
    (a := Real.log (6 * (p : ℝ) / (min (p : ℝ) (1 - p) ^ 2 * Cρ))) (b := 3 / 2) hL
  obtain ⟨N₂, hN₂_ge, hsand₂⟩ := log_linear_sandwich
    (a := Real.log (6 / (min (p : ℝ) (1 - p) ^ 2 * cρ))) (b := 3 / 2) hL
  refine ⟨cρ, Cρ, max (max Nρ N₁) N₂, hcρ, hCρ, le_trans hN₂_ge (le_max_right _ _), fun n hn ↦ ?_⟩
  have hnρ : Nρ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := hN₂_ge.trans hn₂; exact_mod_cast (by omega : 0 < n)
  obtain ⟨hρ_lo, hρ_hi⟩ := hρ n hnρ
  have hρ_pos : 0 < rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1) :=
    lt_of_lt_of_le (by positivity) hρ_lo
  obtain ⟨hμ_lo, hμ_hi⟩ := or_mu_bounds hp0 hp1 (by have := hN₂_ge.trans hn₂; omega : 1 ≤ n)
  have hμ_pos : 0 < (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) :=
    hp0.trans_le hμ_lo
  refine ⟨hρ_lo, hρ_hi, ?_, ?_⟩
  · rw [Real.sqrt_mul_self hμ_pos.le]
    have harg : (6 * (p : ℝ) / (min (p : ℝ) (1 - p) ^ 2 * Cρ)) /
        ((n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n)) ≤
        6 * (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) /
          (min (p : ℝ) (1 - p) ^ 2 * rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1)) := by
      rw [show (6 * (p : ℝ) / (min (p : ℝ) (1 - p) ^ 2 * Cρ)) /
            ((n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n)) =
          6 * (p : ℝ) / (min (p : ℝ) (1 - p) ^ 2 *
            (Cρ * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n))) by
        field_simp [hr.ne', hCρ.ne', (Real.rpow_pos_of_pos hn_pos _).ne', (pow_pos hq _).ne']]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_left hρ_hi (sq_nonneg _))
    have hlog := Real.log_le_log (by positivity) harg
    rw [log_div_rpow_pow (by positivity) hq hn_pos] at hlog; linarith [(hsand₁ n hn₁).1]
  · rw [Real.sqrt_mul_self hμ_pos.le]
    have harg : 6 * (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) /
        (min (p : ℝ) (1 - p) ^ 2 * rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1)) ≤
        (6 / (min (p : ℝ) (1 - p) ^ 2 * cρ)) /
          ((n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n)) := by
      rw [show (6 / (min (p : ℝ) (1 - p) ^ 2 * cρ)) /
            ((n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n)) =
          6 / (min (p : ℝ) (1 - p) ^ 2 *
            (cρ * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n))) by
        field_simp [hr.ne', hcρ.ne', (Real.rpow_pos_of_pos hn_pos _).ne', (pow_pos hq _).ne']]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_left hρ_lo (sq_nonneg _))
    have hlog := Real.log_le_log (by positivity) harg
    rw [log_div_rpow_pow (by positivity) hq hn_pos] at hlog; linarith [(hsand₂ n hn₂).2]

/-- Asymptotic order of the SDP lower bound for the OR threshold $H_{n, 1}$:
$\mathrm{sdpLowerBound}(H_{n, 1}, H_{n, 1}) \asymp_p n (1 - p)^{2n}
\asymp_p D(H_{n, 1}, H_{n, 1})$. -/
theorem or_sdp_bound_asymp {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c C : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 0 < C ∧ ∀ n ≥ N₀,
      c * (n : ℝ) * (1 - (p : ℝ)) ^ (2 * n) ≤
        sdpLowerBound p (thresholdEvent n 1) (thresholdEvent n 1) ∧
      sdpLowerBound p (thresholdEvent n 1) (thresholdEvent n 1) ≤
        C * (n : ℝ) * (1 - (p : ℝ)) ^ (2 * n) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hr : 0 < min (p : ℝ) (1 - p) := lt_min hp0 hq
  have hL : 0 < -Real.log (1 - (p : ℝ)) := neg_pos.mpr (Real.log_neg hq (by linarith))
  obtain ⟨cρ, Cρ, N₀, hcρ, hCρ, hN₀, hs⟩ := or_sdp_log_sandwich hp0 hp1
  refine ⟨min (p : ℝ) (1 - p) ^ 2 * cρ / (12 * Real.sqrt (3 * (-Real.log (1 - (p : ℝ))))),
    min (p : ℝ) (1 - p) ^ 2 * Cρ / (12 * Real.sqrt (-Real.log (1 - (p : ℝ)))), N₀,
    by positivity, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨hρ_lo, hρ_hi, hlog_lo, hlog_hi⟩ := hs n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have := hN₀.trans hn; exact_mod_cast (by omega : 0 < n)
  set ρ := rhoL2Norm p (thresholdEvent n 1) (thresholdEvent n 1)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  set Lval := Real.log (6 * Real.sqrt ((bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1) *
      (bernoulliHomMeasure (Fin n) p).real (thresholdEvent n 1)) / (min (p : ℝ) (1 - p) ^ 2 * ρ))
  rw [sdpLowerBound_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_pos.ne']
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (n : ℝ) * (n : ℝ) :=
    (sqrt_mul_eq_rpow_three_halves hn_pos.le).symm
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hden_hi :
      Real.sqrt Lval ≤ Real.sqrt (3 * (-Real.log (1 - (p : ℝ)))) * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hlog_hi
  have hden_lo : Real.sqrt (-Real.log (1 - (p : ℝ))) * Real.sqrt (n : ℝ) ≤ Real.sqrt Lval := by
    rw [← Real.sqrt_mul hL.le]; exact Real.sqrt_le_sqrt hlog_lo
  exact ⟨(show _ = min (p : ℝ) (1 - p) ^ 2 *
        (cρ * (n : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * n)) /
        (12 * (Real.sqrt (3 * (-Real.log (1 - (p : ℝ)))) * Real.sqrt (n : ℝ))) by
      rw [hrpow]
      field_simp [hsq_pos.ne', (Real.sqrt_pos.mpr (mul_pos three_pos hL)).ne']).le.trans
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hρ_lo (sq_nonneg _))
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hL hn_pos) hlog_lo)))
      (mul_le_mul_of_nonneg_left hden_hi (by norm_num))),
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hρ_hi (sq_nonneg _))
      (mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr hL) hsq_pos))
      (mul_le_mul_of_nonneg_left hden_lo (by norm_num))).trans_eq
    (by rw [hrpow]; field_simp [hsq_pos.ne', (Real.sqrt_pos.mpr hL).ne'])⟩

/-- Asymptotic order of the influence lower bound for the OR threshold $H_{n, 1}$:
$\mathrm{infLowerBoundTerm}(H_{n, 1}, H_{n, 1}) \asymp_p (1 - p)^{2n}$. -/
theorem or_influence_bound_asymp {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c C : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 0 < C ∧ ∀ n ≥ N₀,
      c * (1 - (p : ℝ)) ^ (2 * n) ≤
        infLowerBoundTerm p (thresholdEvent n 1) (thresholdEvent n 1) ∧
      infLowerBoundTerm p (thresholdEvent n 1) (thresholdEvent n 1) ≤
        C * (1 - (p : ℝ)) ^ (2 * n) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hr : 0 < min (p : ℝ) (1 - p) := lt_min hp0 hq
  have hB : 0 < kkHyperconst p := kkHyperconst_pos ⟨hp0, hp1⟩
  have hL : 0 < -Real.log (1 - (p : ℝ)) := neg_pos.mpr (Real.log_neg hq (by linarith))
  let K := min (p : ℝ) (1 - p) ^ 2 / ((p : ℝ) * (1 - p) * kkHyperconst p)
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨N₁, hN₁_ge, hsand₁⟩ :=
    log_linear_sandwich (a := Real.log (Real.exp 1 * (1 - (p : ℝ)))) (b := 1) hL
  obtain ⟨N₂, _, hsand₂⟩ :=
    log_linear_sandwich (a := Real.log (Real.exp 1 * (1 - (p : ℝ)) / (p : ℝ))) (b := 1) hL
  refine ⟨K * ((p : ℝ) / (1 - (p : ℝ)) / (3 * (-Real.log (1 - (p : ℝ))))),
    K * ((p : ℝ) / (1 - (p : ℝ)) / (-Real.log (1 - (p : ℝ)))),
    max N₁ N₂, by positivity, by positivity, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by have := hN₁_ge.trans hn₁; omega : 1 ≤ n)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hμ_lo, hμ_hi⟩ := or_mu_bounds hp0 hp1 (Nat.succ_le_succ (Nat.zero_le m))
  set μ := (bernoulliHomMeasure (Fin (m + 1)) p).real (thresholdEvent (m + 1) 1)
  have hμ_pos : 0 < μ := hp0.trans_le hμ_lo
  set s := (p : ℝ) / (1 - (p : ℝ)) * ((m + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (2 * (m + 1))
  have hs_eq : (p : ℝ) * (1 - p) *
      totalInfProduct p (thresholdEvent (m + 1) 1) (thresholdEvent (m + 1) 1) = s := by
    rw [totalInfProduct_def]; simp_rw [coordInf_thresholdEvent_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [s]; field_simp [hq.ne']; ring
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  rw [infLowerBoundTerm_def]; dsimp only
  rw [Real.sqrt_mul_self hμ_pos.le, ite_eq_right_iff.mpr fun h ↦ absurd h hμ_pos.ne',
    hs_eq, talagrandPersp_pos_eq hμ_pos hs_pos]
  have hlog_lo : (-Real.log (1 - (p : ℝ))) * ((m + 1 : ℕ) : ℝ) ≤
      Real.log (Real.exp 1 * μ / s) := by
    have harg : (Real.exp 1 * (1 - (p : ℝ))) /
        (((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) * (1 - (p : ℝ)) ^ (2 * (m + 1))) ≤
        Real.exp 1 * μ / s := by
      rw [show (Real.exp 1 * (1 - (p : ℝ))) /
            (((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) * (1 - (p : ℝ)) ^ (2 * (m + 1))) =
          Real.exp 1 * (p : ℝ) / s by
        rw [Real.rpow_one]; dsimp only [s]
        field_simp [hp0.ne', hq.ne', hm_pos.ne', (pow_pos hq _).ne']]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hμ_lo (Real.exp_pos 1).le) hs_pos.le
    have hlog := Real.log_le_log (by positivity) harg
    rw [log_div_rpow_pow (by positivity) hq hm_pos] at hlog; linarith [(hsand₁ (m + 1) hn₁).1]
  have hlog_hi : Real.log (Real.exp 1 * μ / s) ≤
      3 * (-Real.log (1 - (p : ℝ))) * ((m + 1 : ℕ) : ℝ) := by
    have harg : Real.exp 1 * μ / s ≤ (Real.exp 1 * (1 - (p : ℝ)) / (p : ℝ)) /
        (((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) * (1 - (p : ℝ)) ^ (2 * (m + 1))) := by
      rw [show (Real.exp 1 * (1 - (p : ℝ)) / (p : ℝ)) /
            (((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) * (1 - (p : ℝ)) ^ (2 * (m + 1))) =
          Real.exp 1 * 1 / s by
        rw [Real.rpow_one]; dsimp only [s]
        field_simp [hp0.ne', hq.ne', hm_pos.ne', (pow_pos hq _).ne']]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hμ_hi (Real.exp_pos 1).le) hs_pos.le
    have hlog := Real.log_le_log (by positivity) harg
    rw [log_div_rpow_pow (by positivity) hq hm_pos] at hlog; linarith [(hsand₂ (m + 1) hn₂).2]
  have hlog_pos : 0 < (-Real.log (1 - (p : ℝ))) * ((m + 1 : ℕ) : ℝ) := mul_pos hL hm_pos
  constructor
  · change K * _ * _ ≤ K * _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((show _ = s / (3 * (-Real.log (1 - (p : ℝ))) * ((m + 1 : ℕ) : ℝ)) by
          dsimp only [s]; field_simp [hm_pos.ne', hL.ne', hq.ne']).le.trans
        (div_le_div_of_nonneg_left hs_pos.le (lt_of_lt_of_le hlog_pos hlog_lo) hlog_hi)) hK.le
  · change K * _ ≤ K * _ * _
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left hs_pos.le hlog_pos hlog_lo).trans_eq
        (by dsimp only [s]; field_simp [hm_pos.ne', hL.ne', hq.ne'])) hK.le

/-- Optimality of the exponent $1 / 2$ in the logarithmic denominator of Theorem `thm:SDP-bound`:
for any $p \in (0, 1)$ and $\gamma < 1 / 2$, replacing the square root by power $\gamma$ gives a
ratio over $D(H_{n, 1}, H_{n, 1})$ bounded below by $c \, n^{1/2 - \gamma}$ for large $n$ and
diverging to $+\infty$ as $n \to \infty$. -/
theorem or_sdp_exponent_half_optimal {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {γ : ℝ} (hγ : γ < 1 / 2) :
    ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧
      (∀ n ≥ N₀, c * (n : ℝ) ^ ((1 / 2 : ℝ) - γ) ≤
        sdpLowerBoundPow p (thresholdEvent n 1) (thresholdEvent n 1) γ /
          productGap p (thresholdEvent n 1) (thresholdEvent n 1)) ∧
      Filter.Tendsto (fun n : ℕ ↦
        sdpLowerBoundPow p (thresholdEvent n 1) (thresholdEvent n 1) γ /
          productGap p (thresholdEvent n 1) (thresholdEvent n 1))
        Filter.atTop Filter.atTop := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hr : 0 < min (p : ℝ) (1 - p) := lt_min hp0 hq
  have hL : 0 < -Real.log (1 - (p : ℝ)) := neg_pos.mpr (Real.log_neg hq (by linarith))
  obtain ⟨cρ, _, N₀, hcρ, _, hN₀, hs⟩ := or_sdp_log_sandwich hp0 hp1
  let Kγ : ℝ := max ((3 * (-Real.log (1 - (p : ℝ)))) ^ γ) ((-Real.log (1 - (p : ℝ))) ^ γ)
  have hKγ : 0 < Kγ := lt_of_lt_of_le (Real.rpow_pos_of_pos hL γ) (le_max_right _ _)
  let c : ℝ := min (p : ℝ) (1 - p) ^ 2 * cρ * (1 - (p : ℝ)) ^ 2 / (12 * Kγ * (p : ℝ) ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hbound : ∀ n ≥ N₀, c * (n : ℝ) ^ ((1 / 2 : ℝ) - γ) ≤
      sdpLowerBoundPow p (thresholdEvent n 1) (thresholdEvent n 1) γ /
        productGap p (thresholdEvent n 1) (thresholdEvent n 1) := by
    intro n hn
    obtain ⟨hρ_lo, _, hlog_lo, hlog_hi⟩ := hs n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by have := hN₀.trans hn; omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    set ρ := rhoL2Norm p (thresholdEvent (m + 1) 1) (thresholdEvent (m + 1) 1)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
    have hlog_pos : 0 < (-Real.log (1 - (p : ℝ))) * ((m + 1 : ℕ) : ℝ) := mul_pos hL hn_pos
    set Lval := Real.log (6 * Real.sqrt
        ((bernoulliHomMeasure (Fin (m + 1)) p).real (thresholdEvent (m + 1) 1) *
          (bernoulliHomMeasure (Fin (m + 1)) p).real (thresholdEvent (m + 1) 1)) /
        (min (p : ℝ) (1 - p) ^ 2 * ρ))
    have hLval_pos : 0 < Lval := lt_of_lt_of_le hlog_pos hlog_lo
    have hLpow_le : Lval ^ γ ≤ Kγ * ((m + 1 : ℕ) : ℝ) ^ γ := by
      rcases le_or_gt 0 γ with hγ0 | hγ0
      · exact (Real.rpow_le_rpow hLval_pos.le hlog_hi hγ0).trans
          ((Real.mul_rpow (by positivity) hn_pos.le).le.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)))
      · exact (Real.rpow_le_rpow_of_nonpos hlog_pos hlog_lo hγ0.le).trans
          ((Real.mul_rpow hL.le hn_pos.le).le.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)))
    have hgap : productGap p (thresholdEvent (m + 1) 1) (thresholdEvent (m + 1) 1) =
        (p : ℝ) ^ 2 / (1 - (p : ℝ)) ^ 2 * ((m + 1 : ℕ) : ℝ) *
          (1 - (p : ℝ)) ^ (2 * (m + 1)) := by
      rw [productGap_thresholdEvent_one]; push_cast; field_simp [hq.ne']; ring
    have hgap_pos : 0 < productGap p (thresholdEvent (m + 1) 1) (thresholdEvent (m + 1) 1) := by
      rw [hgap]; positivity
    rw [sdpLowerBoundPow_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_pos.ne']
    have hnum : min (p : ℝ) (1 - p) ^ 2 *
        (cρ * ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * (m + 1))) /
        (12 * (Kγ * ((m + 1 : ℕ) : ℝ) ^ γ)) ≤
        min (p : ℝ) (1 - p) ^ 2 * ρ / (12 * Lval ^ γ) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hρ_lo (sq_nonneg _))
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLval_pos _))
        (mul_le_mul_of_nonneg_left hLpow_le (by norm_num))
    have hrpow_id : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
        ((m + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - γ) * ((m + 1 : ℕ) : ℝ) ^ γ * ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add_one hn_pos.ne']; congr 1; ring
    have heq : min (p : ℝ) (1 - p) ^ 2 *
          (cρ * ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (1 - (p : ℝ)) ^ (2 * (m + 1))) /
          (12 * (Kγ * ((m + 1 : ℕ) : ℝ) ^ γ)) /
          productGap p (thresholdEvent (m + 1) 1) (thresholdEvent (m + 1) 1) =
        c * ((m + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - γ) := by
      rw [hgap, hrpow_id]; dsimp only [c]
      field_simp [hKγ.ne', hp0.ne', hq.ne', hn_pos.ne',
        (Real.rpow_pos_of_pos hn_pos γ).ne', (pow_pos hq _).ne']
    exact heq.symm.le.trans (div_le_div_of_nonneg_right hnum hgap_pos.le)
  exact ⟨c, N₀, hc, hbound, Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨N₀, hbound⟩) (Filter.Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop))⟩

end ORThreshold

/-! ### The majority threshold $H_{2m+1, m+1}$ at $p = 1 / 2$ -/

section MajorityThreshold

/-- Symmetry of the majority event under the uniform measure $p = 1 / 2$:
$\mu_{1/2}(H_{2m+1, m+1}) = 1 / 2$. -/
theorem bernoulliHomMeasure_real_majority_half (m : ℕ) :
    (bernoulliHomMeasure (Fin (2 * m + 1)) ⟨1 / 2, by norm_num⟩).real
      (thresholdEvent (2 * m + 1) (m + 1)) = 1 / 2 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let μ := bernoulliHomMeasure (Fin (2 * m + 1)) p
  have hsymm : unitInterval.symm p = p := by
    apply Subtype.ext; simp [p, unitInterval.coe_symm_eq]; norm_num
  have hmap : μ.map flipConfig = μ := by
    simpa [μ, hsymm] using map_flipConfig_bernoulliHomMeasure (Fin (2 * m + 1)) p
  have hpre : flipConfig ⁻¹' thresholdEvent (2 * m + 1) (m + 1) =
      (thresholdEvent (2 * m + 1) (m + 1))ᶜ := by
    ext x; simp only [Set.mem_preimage, mem_thresholdEvent, Set.mem_compl_iff, not_le]
    have hsum : ∑ i : Fin (2 * m + 1), (x i).toNat +
        ∑ i : Fin (2 * m + 1), (flipConfig x i).toNat = 2 * m + 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin (2 * m + 1), (x i).toNat + (!x i).toNat = 1 := fun i ↦ by
        cases x i <;> rfl
      simp [flipConfig_apply, h1]
    omega
  have heq : μ.real (thresholdEvent (2 * m + 1) (m + 1))ᶜ =
      μ.real (thresholdEvent (2 * m + 1) (m + 1)) := by
    rw [← hpre, measureReal_def,
      ← Measure.map_apply measurable_flipConfig (measurableSet_boolFun _),
      hmap, ← measureReal_def]
  linarith [measureReal_compl_eq_one_sub p (thresholdEvent (2 * m + 1) (m + 1))]

/-- Disjoint testimony of the majority event with itself is empty:
$H_{2m+1, m+1} \boxtimes H_{2m+1, m+1} = \emptyset$. -/
theorem disjointTestimony_majority_eq_empty (m : ℕ) :
    disjointTestimony (thresholdEvent (2 * m + 1) (m + 1))
      (thresholdEvent (2 * m + 1) (m + 1)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨x, y⟩ hxy
  rw [mem_disjointTestimony_thresholdEvent] at hxy
  have hle : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ x i = true ∨ y i = true).card ≤
      2 * m + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (2 * m + 1))) _
  omega

/-- Exact product-space BK gap for the majority event at $p = 1 / 2$:
$D(H_{2m+1, m+1}, H_{2m+1, m+1}) = 1 / 4$. -/
theorem productGap_majority_half (m : ℕ) :
    productGap ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1))
      (thresholdEvent (2 * m + 1) (m + 1)) = 1 / 4 := by
  rw [productGap_def, bernoulliHomMeasure_real_majority_half,
    disjointTestimony_majority_eq_empty, measureReal_empty]; norm_num

/-- Exact coordinate influence for the majority event at $p = 1 / 2$:
$\mathrm{Inf}_i(H_{2m+1, m+1}) = \binom{2m}{m} 2^{-2m}$. -/
theorem coordInf_majority_half (m : ℕ) (i : Fin (2 * m + 1)) :
    coordInf ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1)) i =
      ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
  classical
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let A : Finset (Fin (2 * m + 1) → Bool) :=
    Finset.univ.filter (fun x ↦ x ∈ sensitiveSet (thresholdEvent (2 * m + 1) (m + 1)) i)
  have hmeas : (bernoulliHomMeasure (Fin (2 * m + 1)) p).real
      (sensitiveSet (thresholdEvent (2 * m + 1) (m + 1)) i) =
      (A.card : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) := by
    rw [show sensitiveSet (thresholdEvent (2 * m + 1) (m + 1)) i = (A : Set _) by ext x; simp [A],
      bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply_finset]
    have hterm : ∀ x ∈ A, ∏ j : Fin (2 * m + 1),
        (p : ℝ) ^ (x j).toNat * (1 - (p : ℝ)) ^ (1 - (x j).toNat) = (1 / 2 : ℝ) ^ (2 * m + 1) :=
      fun x _ ↦ by simp [show ∀ j, (p : ℝ) ^ (x j).toNat * (1 - (p : ℝ)) ^ (1 - (x j).toNat) =
        1 / 2 by intro j; cases x j <;> norm_num [p]]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : A.card = 2 * (2 * m).choose m := by
    have hbij :
        A.card = ((Finset.univ : Finset Bool) ×ˢ (Finset.univ.erase i).powersetCard m).card := by
      refine Finset.card_bij
        (fun x _ ↦ (x i, (Finset.univ.erase i).filter (fun j ↦ x j = true))) ?_ ?_ ?_
      · intro x hx
        have hsens := (Finset.mem_filter.mp hx).2
        rw [mem_sensitiveSet_thresholdEvent (Nat.succ_le_succ (Nat.zero_le m))] at hsens
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hsens⟩⟩
      · intro x₁ _ x₂ _ heq; obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        ext j; by_cases hji : j = i
        · subst hji; exact h1
        · have hj := Finset.ext_iff.mp h2 j
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
          cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> simp_all
      · rintro ⟨b, S⟩ hT
        obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hT).2
        let x : Fin (2 * m + 1) → Bool := fun j ↦ if j = i then b else decide (j ∈ S)
        have hfilt : (Finset.univ.erase i).filter (fun j ↦ x j = true) = S := by
          ext j; by_cases hji : j = i
          · subst hji
            have hni : j ∉ S := fun hjS ↦ (Finset.mem_erase.mp (hS_sub hjS)).1 rfl
            simp [hni]
          · simp [x, hji]
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext (by simp [x]) hfilt⟩
        rw [mem_sensitiveSet_thresholdEvent (Nat.succ_le_succ (Nat.zero_le m)), hfilt]
        exact hS_card
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; simp
  rw [coordInf_def, hmeas, hcard]; push_cast; ring

/-- Every symmetric disjoint pivot probability vanishes for the majority event:
$\pi_i(H_{2m+1, m+1}, H_{2m+1, m+1}) = 0$. -/
theorem symmDisjointPivotProb_majority_eq_zero (m : ℕ) (p : unitInterval)
    (i : Fin (2 * m + 1)) :
    symmDisjointPivotProb p (thresholdEvent (2 * m + 1) (m + 1))
      (thresholdEvent (2 * m + 1) (m + 1)) i = 0 := by
  have hemp : symmDisjointPivot (thresholdEvent (2 * m + 1) (m + 1))
      (thresholdEvent (2 * m + 1) (m + 1)) i = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨x, y⟩ hxy
    rw [mem_symmDisjointPivot_thresholdEvent (Nat.succ_le_succ (Nat.zero_le m))] at hxy
    have hle := Finset.card_filter_le (Finset.univ.erase i)
      (fun j : Fin (2 * m + 1) ↦ x j = true ∨ y j = true)
    have herase : (Finset.univ.erase i).card = 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    omega
  rw [symmDisjointPivotProb_def, hemp, measureReal_empty]

private lemma centralBinom_succ_recurrence (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
  have h2 := Nat.add_one_mul_choose_eq (2 * m) m
  have h3 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]; nlinarith

/-- Elementary induction bounds on $b_m = \binom{2m}{m} 2^{-2m}$:
$(4m + 1)^{-1} \le b_m^2 \le (2m + 1)^{-1}$. -/
theorem majority_centralBinom_bounds (m : ℕ) :
    1 ≤ (4 * (m : ℝ) + 1) * (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) ^ 2 ∧
    (2 * (m : ℝ) + 1) * (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let b : ℝ := ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)
    have hb_rec : ((2 * (m + 1)).choose (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * (m + 1)) =
        (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * b := by
      have hnat : ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast centralBinom_succ_recurrence m
      push_cast at hnat
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      have hch : ((2 * (m + 1)).choose (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) / ((m : ℝ) + 1) :=
        eq_div_of_mul_eq hm1 (by linarith)
      dsimp only [b]
      rw [show (1 / 2 : ℝ) ^ (2 * (m + 1)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * m) by ring, hch]
      field_simp [hm1, hm2]; ring
    rw [hb_rec]; push_cast
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hden : 0 < (2 * (m : ℝ) + 2) ^ 2 := by positivity
    have hden_ne : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    constructor
    · have h1 : (4 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) ^ 2 ≤
          (4 * ((m : ℝ) + 1) + 1) * (2 * (m : ℝ) + 1) ^ 2 * ((4 * (m : ℝ) + 1) * b ^ 2) :=
        (by nlinarith : (4 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) ^ 2 ≤
          (4 * ((m : ℝ) + 1) + 1) * (2 * (m : ℝ) + 1) ^ 2).trans
            (le_mul_of_one_le_right (by positivity) ih.1)
      have h3 : (2 * (m : ℝ) + 2) ^ 2 ≤
          (4 * ((m : ℝ) + 1) + 1) * ((2 * (m : ℝ) + 1) ^ 2 * b ^ 2) :=
        le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 4 * (m : ℝ) + 1)
      exact ((one_le_div hden).mpr h3).trans_eq (by field_simp [hden_ne])
    · have h1 : (2 * ((m : ℝ) + 1) + 1) * (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 1) * b ^ 2) ≤
          (2 * (m : ℝ) + 2) ^ 2 :=
        (mul_le_of_le_one_right (by positivity) ih.2).trans (by nlinarith)
      rw [show (2 * ((m : ℝ) + 1) + 1) * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * b) ^ 2 =
        (2 * ((m : ℝ) + 1) + 1) * (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 1) * b ^ 2) /
          (2 * (m : ℝ) + 2) ^ 2 by field_simp [hden_ne]]
      exact (div_le_one hden).mpr h1

/-- Asymptotic order of the influence lower bound for the majority event at $p = 1 / 2$:
$\mathrm{infLowerBoundTerm}(H_{2m+1, m+1}, H_{2m+1, m+1}) \asymp 1$. -/
theorem majority_influence_bound_asymp :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ,
      c ≤ infLowerBoundTerm ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1))
            (thresholdEvent (2 * m + 1) (m + 1)) ∧
      infLowerBoundTerm ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1))
            (thresholdEvent (2 * m + 1) (m + 1)) ≤ C := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨talagrandPersp (1 / 2) (1 / 8), talagrandPersp (1 / 2) (1 / 4),
    by rw [talagrandPersp_pos_eq (by norm_num) (by norm_num)]
       exact div_pos (by norm_num) (Real.log_pos (by linarith)),
    by rw [talagrandPersp_pos_eq (by norm_num) (by norm_num)]
       exact div_pos (by norm_num) (Real.log_pos (by linarith)), fun m ↦ ?_⟩
  rw [infLowerBoundTerm_def]; dsimp only
  rw [bernoulliHomMeasure_real_majority_half, Real.sqrt_mul_self (by norm_num),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
    show min (1 / 2 : ℝ) (1 - 1 / 2) ^ 2 /
        ((1 / 2 : ℝ) * (1 - 1 / 2) * kkHyperconst (1 / 2)) = 1 by
      rw [kkHyperconst_half]; norm_num, one_mul]
  have hinf : totalInfProduct ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1))
      (thresholdEvent (2 * m + 1) (m + 1)) =
      (2 * (m : ℝ) + 1) * (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) ^ 2 := by
    rw [totalInfProduct_def]; simp_rw [coordInf_majority_half]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [hinf]; obtain ⟨hlo, hhi⟩ := majority_centralBinom_bounds m
  have hmid_lo : (1 / 2 : ℝ) ≤
      (2 * (m : ℝ) + 1) * (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m,
      sq_nonneg (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m))]
  exact ⟨talagrandPersp_monotone_snd (by norm_num) (by linarith) (by linarith),
    talagrandPersp_monotone_snd (by linarith) (by linarith) (by norm_num)⟩

/-- Asymptotic order of the SDP lower bound for the majority event at $p = 1 / 2$:
$\mathrm{sdpLowerBound}(H_{2m+1, m+1}, H_{2m+1, m+1}) \asymp 1 / \sqrt{(2m + 1) \log(2m + 1)}$. -/
theorem majority_sdp_bound_asymp :
    ∃ c C : ℝ, ∃ M₀ : ℕ, 0 < c ∧ 0 < C ∧ ∀ m ≥ M₀,
      c / Real.sqrt ((2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 1)) ≤
        sdpLowerBound ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1))
          (thresholdEvent (2 * m + 1) (m + 1)) ∧
      sdpLowerBound ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1))
          (thresholdEvent (2 * m + 1) (m + 1)) ≤
        C / Real.sqrt ((2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 1)) := by
  refine ⟨1 / 192, Real.sqrt 2 / 48, 1, by positivity, by positivity, fun m hm ↦ ?_⟩
  let b : ℝ := ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)
  have hn_ge3 : (3 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hn_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  have hlog_ge3 : Real.log 3 ≤ Real.log (2 * (m : ℝ) + 1) := Real.log_le_log (by norm_num) hn_ge3
  have hlog_pos : 0 < Real.log (2 * (m : ℝ) + 1) := (Real.log_pos (by norm_num)).trans_le hlog_ge3
  set ρ := rhoL2Norm ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1))
      (thresholdEvent (2 * m + 1) (m + 1))
  have hρ_eq : ρ = Real.sqrt (2 * (m : ℝ) + 1) * b ^ 2 := by
    dsimp only [ρ]; rw [rhoL2Norm_def]
    have hcoord : ∀ i : Fin (2 * m + 1),
        rhoCoord ⟨1 / 2, by norm_num⟩ (thresholdEvent (2 * m + 1) (m + 1))
          (thresholdEvent (2 * m + 1) (m + 1)) i = b ^ 2 := fun i ↦ by
      rw [rhoCoord_def, coordInf_majority_half, symmDisjointPivotProb_majority_eq_zero,
        add_zero, sq]
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (sq_nonneg _)]; push_cast; rfl
  obtain ⟨hlo, hhi⟩ := majority_centralBinom_bounds m
  have hb_lo : (1 / 2 : ℝ) ≤ (2 * (m : ℝ) + 1) * b ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg b]
  have hsq_pos : 0 < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr hn_pos
  have hmul : Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) = 2 * (m : ℝ) + 1 :=
    Real.mul_self_sqrt hn_pos.le
  have hρ_lo : 1 / (2 * Real.sqrt (2 * (m : ℝ) + 1)) ≤ ρ := by
    rw [hρ_eq, div_le_iff₀ (mul_pos two_pos hsq_pos)]; nlinarith
  have hρ_hi : ρ ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := by
    rw [hρ_eq, le_div_iff₀ hsq_pos]; nlinarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  rw [sdpLowerBound_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_pos.ne', bernoulliHomMeasure_real_majority_half,
    show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num, Real.sqrt_mul_self (by norm_num),
    show 6 * (1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 * ρ) = 12 / ρ by field_simp [hρ_pos.ne']; ring]
  have hlog_lo : (1 / 2 : ℝ) * Real.log (2 * (m : ℝ) + 1) ≤ Real.log (12 / ρ) := by
    have harg : 12 * Real.sqrt (2 * (m : ℝ) + 1) ≤ 12 / ρ := by
      rw [le_div_iff₀ hρ_pos]
      have h1 := mul_le_mul_of_nonneg_left hρ_hi
        (by positivity : (0 : ℝ) ≤ 12 * Real.sqrt (2 * (m : ℝ) + 1))
      linarith [show 12 * Real.sqrt (2 * (m : ℝ) + 1) * (1 / Real.sqrt (2 * (m : ℝ) + 1)) = 12 by
        field_simp [hsq_pos.ne']]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by norm_num) hsq_pos.ne', Real.log_sqrt hn_pos.le] at hlog
    linarith [Real.log_pos (show (1 : ℝ) < 12 by norm_num)]
  have hlog_hi : Real.log (12 / ρ) ≤ 4 * Real.log (2 * (m : ℝ) + 1) := by
    have harg : 12 / ρ ≤ 24 * Real.sqrt (2 * (m : ℝ) + 1) := by
      rw [div_le_iff₀ hρ_pos]
      have h1 := mul_le_mul_of_nonneg_left hρ_lo
        (by positivity : (0 : ℝ) ≤ 24 * Real.sqrt (2 * (m : ℝ) + 1))
      linarith [show 24 * Real.sqrt (2 * (m : ℝ) + 1) *
        (1 / (2 * Real.sqrt (2 * (m : ℝ) + 1))) = 12 by field_simp [hsq_pos.ne']; ring]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by norm_num) hsq_pos.ne', Real.log_sqrt hn_pos.le] at hlog
    have h24 : Real.log 24 ≤ 3 * Real.log 3 := by
      have hp : Real.log 24 ≤ Real.log ((3 : ℝ) ^ 3) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rwa [Real.log_pow, Nat.cast_ofNat] at hp
    linarith
  have hsq_prod : Real.sqrt ((2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 1)) =
      Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (Real.log (2 * (m : ℝ) + 1)) :=
    Real.sqrt_mul hn_pos.le _
  have hsq_log_pos : 0 < Real.sqrt (Real.log (2 * (m : ℝ) + 1)) := Real.sqrt_pos.mpr hlog_pos
  have hsq_l_lo : Real.sqrt (1 / 2) * Real.sqrt (Real.log (2 * (m : ℝ) + 1)) ≤
      Real.sqrt (Real.log (12 / ρ)) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hlog_lo
  have hsq_l_hi :
      Real.sqrt (Real.log (12 / ρ)) ≤ 2 * Real.sqrt (Real.log (2 * (m : ℝ) + 1)) := by
    rw [show 2 * Real.sqrt (Real.log (2 * (m : ℝ) + 1)) =
        Real.sqrt (4 * Real.log (2 * (m : ℝ) + 1)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt hlog_hi
  exact ⟨(show _ = (1 / 2 : ℝ) ^ 2 * (1 / (2 * Real.sqrt (2 * (m : ℝ) + 1))) /
        (12 * (2 * Real.sqrt (Real.log (2 * (m : ℝ) + 1)))) by
      rw [hsq_prod]; field_simp [hsq_pos.ne', hsq_log_pos.ne']; ring).le.trans
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hρ_lo (by norm_num))
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hlog_lo)))
      (mul_le_mul_of_nonneg_left hsq_l_hi (by norm_num))),
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hρ_hi (by norm_num))
      (mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hsq_log_pos))
      (mul_le_mul_of_nonneg_left hsq_l_lo (by norm_num))).trans_eq
    (by rw [hsq_prod, Real.sqrt_div (by norm_num), Real.sqrt_one]
        field_simp [hsq_pos.ne', hsq_log_pos.ne',
          (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne']; ring)⟩

end MajorityThreshold

end Papers.arxiv_2610_32658
