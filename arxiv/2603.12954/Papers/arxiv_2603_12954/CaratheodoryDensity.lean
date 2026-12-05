module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paz Hashash, Arkady Poliakovsky, "Fine
   properties of Besov functions $B^r_{q,\infty}$ in metric spaces", arXiv:2603.12954 (v1),
   https://arxiv.org/abs/2603.12954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2603_12954.Defs

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Separation.Regular

/-!
# Carathéodory Density Lemmas and Borel Measurability of Double Ball Averages

This module formalizes the Vitali covering wrapper, the countability criterion for positively
weighted set families, the Carathéodory approximating and limiting upper-density estimates for
sequences of Borel measures, and the upper semicontinuity and Borel measurability of double ball
averages in `arXiv:2603.12954v1` under standard Lean axioms.

## Main declarations

* `exists_disjoint_closedBall_subfamily_five_cover`: Vitali $5$-covering lemma for uniformly
  bounded families of positive-radius closed balls.
* `countable_of_finset_sum_le`, `countable_of_positive_finset_sum_ennreal_le`: countability of
  families with positive weights whose finite-subfamily sums are uniformly bounded.
* `caratheodoryApprox_ten_mul_le`, `caratheodoryApprox_ten_mul_le_ofReal`: $\phi_{10\delta}$
  covering bound on sets where closed-ball measure-to-gauge ratios exceed a threshold $t$.
* `mul_caratheodoryMeasure_le_liminf`: upper-density bound $t\,\psi(A) \le \lambda \liminf_n
  \mu_n(\Omega)$ for a sequence of Borel measures and open $\Omega \supseteq A$.
* `setLIntegral_caratheodoryMeasure_le_liminf`: integral generalization $\int_\Omega g\,d\psi \le
  \lambda \liminf_n \mu_n(\Omega)$ via simple-function approximation, closed inner regularity,
  and normal separation.
* `tendsto_limsup_sup_nhdsGT_zero`, `caratheodoryMeasure_eq_zero_of_tsum_lt_top`: $\psi(A) = 0$
  criterion under $\sum_n \mu_n(\Omega) < \infty$ when the $\limsup$ upper ball ratio is positive.
* `upperSemicontinuousAt_closedBall`, `upperSemicontinuous_closedBall`, `measurable_closedBall`,
  `upperSemicontinuous_closedBall_real`, `measurable_closedBall_real`: upper semicontinuity and
  Borel measurability of $x \mapsto F(\overline{B}(x, r_0))$ for monotone right-continuous ball
  functionals.
* `double_setLAverage_eq_div_sq`, `measurable_double_laverage_closedBall`,
  `measurable_double_average_closedBall_real`: product-measure representation and Borel
  measurability of double closed-ball averages.

## Source correspondence

* `lem:Vitali Covering Lemma` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:443-450`)
* `lem:countability of families of sets`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:457-478`)
* `lem:estimate Hausdorff measure of sup of measures of balls`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:480-530`)
* `lem:the upper density lemma for a sequence of Radon measures`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:534-618`)
* `lem:the upper density lemma for a sequence of Radon measures1`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:631-680`)
* `lem:the upper density lemma for a sequence of Radon measures:limsupversion`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:687-767`)
* `lem:uper semicontinuity of h` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:770-806`)
* `cor:double average is Borel` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:808-845`)
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_12954

/-! ### 1. Vitali $5$-Covering and Countability of Positively Weighted Families -/

/-- Vitali $5$-covering lemma for families of positive-radius closed balls of uniformly bounded
radius: there exists a pairwise disjoint subfamily whose $5$-dilations cover every ball in the
original family and hence cover their union. -/
theorem exists_disjoint_closedBall_subfamily_five_cover {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} (t : Set ι) (x : ι → X) (r : ι → ℝ) (R : ℝ)
    (hr_pos : ∀ i ∈ t, 0 < r i) (hr_le : ∀ i ∈ t, r i ≤ R) :
    ∃ u ⊆ t, u.PairwiseDisjoint (fun i ↦ closedBall (x i) (r i)) ∧
      (∀ i ∈ t, ∃ j ∈ u, closedBall (x i) (r i) ⊆ closedBall (x j) (5 * r j)) ∧
      (⋃ i ∈ t, closedBall (x i) (r i)) ⊆ ⋃ j ∈ u, closedBall (x j) (5 * r j) := by
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun i ↦ closedBall (x i) (r i)) t r 2 (by norm_num) (fun i hi ↦ (hr_pos i hi).le) R hr_le
    (fun i hi ↦ ⟨x i, mem_closedBall_self (hr_pos i hi).le⟩)
  have hsub : ∀ i ∈ t, ∃ j ∈ u, closedBall (x i) (r i) ⊆ closedBall (x j) (5 * r j) := by
    intro i hi
    obtain ⟨j, hju, hij, hrj⟩ := hcov i hi
    refine ⟨j, hju, closedBall_subset_closedBall' ?_⟩
    have hdist : dist (x i) (x j) ≤ r i + r j :=
      dist_le_add_of_nonempty_closedBall_inter_closedBall hij
    have hrj_pos : 0 < r j := hr_pos j (hut hju)
    linarith
  refine ⟨u, hut, hdisj, hsub, iUnion₂_subset fun i hi ↦ ?_⟩
  obtain ⟨j, hju, hinc⟩ := hsub i hi
  exact hinc.trans (subset_iUnion₂ (s := fun j _ ↦ closedBall (x j) (5 * r j)) j hju)

/-- Any indexed family `G` carrying strictly positive `ℝ≥0∞` weights whose finite-subset sums are
uniformly bounded by `D < ⊤` is countable. -/
theorem countable_of_positive_finset_sum_ennreal_le {ι : Type*} {G : Set ι} {F : ι → ℝ≥0∞}
    (hpos : ∀ i ∈ G, 0 < F i) {D : ℝ≥0∞} (hD : D < ⊤)
    (hsum : ∀ s : Finset ι, (↑s : Set ι) ⊆ G → ∑ i ∈ s, F i ≤ D) :
    G.Countable := by
  let Gn : ℕ → Set ι := fun n ↦ {i ∈ G | ((n : ℝ≥0∞) + 1)⁻¹ ≤ F i}
  have hG_eq : G = ⋃ n : ℕ, Gn n := by
    ext i
    simp only [Gn, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hi ↦ ?_, fun ⟨_, hi, _⟩ ↦ hi⟩
    have hinv_lt : (F i)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (hpos i hi)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hinv_lt.ne
    refine ⟨n, hi, ?_⟩
    have hle : (F i)⁻¹ ≤ (n : ℝ≥0∞) + 1 := hn.le.trans (le_add_of_nonneg_right zero_le_one)
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hle
  rw [hG_eq]
  refine countable_iUnion fun n ↦ ?_
  by_contra hnot_cnt
  have hinf : (Gn n).Infinite := fun hfin ↦ hnot_cnt hfin.countable
  have hDn : D * ((n : ℝ≥0∞) + 1) < ⊤ :=
    ENNReal.mul_lt_top hD (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩)
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hDn.ne
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq M
  have hsG : (↑s : Set ι) ⊆ G := fun i hi ↦ (hs_sub hi).1
  have hle_D : (M : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ D := by
    calc
      (M : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ = ∑ _i ∈ s, ((n : ℝ≥0∞) + 1)⁻¹ := by
        simp [hs_card]
      _ ≤ ∑ i ∈ s, F i := Finset.sum_le_sum fun i hi ↦ (hs_sub hi).2
      _ ≤ D := hsum s hsG
  have hn_ne_zero : ((n : ℝ≥0∞) + 1) ≠ 0 := by simp
  have hn_ne_top : ((n : ℝ≥0∞) + 1) ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩).ne
  have hM_le : (M : ℝ≥0∞) ≤ D * ((n : ℝ≥0∞) + 1) := by
    calc
      (M : ℝ≥0∞) = (M : ℝ≥0∞) * (((n : ℝ≥0∞) + 1)⁻¹ * ((n : ℝ≥0∞) + 1)) := by
        rw [ENNReal.inv_mul_cancel hn_ne_zero hn_ne_top, mul_one]
      _ = ((M : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹) * ((n : ℝ≥0∞) + 1) := (mul_assoc _ _ _).symm
      _ ≤ D * ((n : ℝ≥0∞) + 1) := by gcongr
  exact hM_le.not_gt hM

/-- Countability of a family of subsets `G ⊆ 𝒫(X)` carrying strictly positive real weights whose
sums over finite subfamilies are uniformly bounded above. -/
theorem countable_of_finset_sum_le {X : Type*} {G : Set (Set X)} {F : Set X → ℝ}
    (hpos : ∀ S ∈ G, 0 < F S) {D : ℝ}
    (hsum : ∀ s : Finset (Set X), (↑s : Set (Set X)) ⊆ G → ∑ S ∈ s, F S ≤ D) :
    G.Countable := by
  refine countable_of_positive_finset_sum_ennreal_le (F := fun S ↦ ENNReal.ofReal (F S))
    (fun S hS ↦ ENNReal.ofReal_pos.mpr (hpos S hS)) (D := ENNReal.ofReal D) ENNReal.ofReal_lt_top
    fun s hs ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun S hS ↦ (hpos S (hs hS)).le]
  exact ENNReal.ofReal_le_ofReal (hsum s hs)

/-! ### 2. Approximating Carathéodory Measure Estimate -/

private lemma ediam_closedBall_five_mul_le {X : Type*} [PseudoMetricSpace X] (x : X)
    {ρ δ : ℝ} (hρ_lt : ρ < δ) :
    ediam (closedBall x (5 * ρ)) ≤ ENNReal.ofReal (10 * δ) := by
  refine ediam_le fun y hy z hz ↦ ?_
  have hy' : dist y x ≤ 5 * ρ := mem_closedBall.mp hy
  have hz' : dist z x ≤ 5 * ρ := mem_closedBall.mp hz
  have hdist : dist y z ≤ 10 * δ := by
    have htri : dist y z ≤ dist y x + dist x z := dist_triangle y x z
    rw [dist_comm x z] at htri
    linarith
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hdist

/-- Upper bound on the `10δ`-approximating Carathéodory outer measure `φ_{10δ}(A)` when every
`x ∈ A` admits a closed ball `B_ρ(x) ⊆ Ω` of radius `0 < ρ < δ` with `μ(B_ρ(x)) / ζ(B_ρ(x)) > t`.
This holds for any `Ω : Set X` without requiring openness of `Ω`. -/
theorem caratheodoryApprox_ten_mul_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {ζ : Set X → ℝ≥0∞} {I : ℝ≥0∞} {lam : ℝ≥0} {γ : ℝ≥0∞}
    (hζ : IsCaratheodoryAdmissible ζ I lam γ) {t : ℝ≥0∞} (ht_pos : 0 < t) (ht_top : t < ⊤)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : ENNReal.ofReal δ < min I γ) {A Ω : Set X}
    (hA : A ⊆ {x ∈ Ω | t < ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ ∧ closedBall x ρ ⊆ Ω),
      μ (closedBall x ρ) / ζ (closedBall x ρ)}) :
    caratheodoryApprox ζ (ENNReal.ofReal (10 * δ)) A ≤ (lam : ℝ≥0∞) / t * μ Ω := by
  classical
  obtain ⟨_, hlam_pos, _, hζ_fin, hζ_dbl⟩ := isCaratheodoryAdmissible_iff.mp hζ
  rcases eq_empty_or_nonempty A with rfl | _
  · simp
  by_cases hμΩ_top : μ Ω = ⊤
  · rw [hμΩ_top]
    have hcoeff_pos : 0 < (lam : ℝ≥0∞) / t :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hlam_pos).ne' ht_top.ne
    rw [ENNReal.mul_top hcoeff_pos.ne']
    exact le_top
  have hμΩ_lt : μ Ω < ⊤ := lt_top_iff_ne_top.mpr hμΩ_top
  have hex : ∀ x : A, ∃ ρ : ℝ, (0 < ρ ∧ ρ < δ ∧ closedBall (x : X) ρ ⊆ Ω) ∧
      t < μ (closedBall (x : X) ρ) / ζ (closedBall (x : X) ρ) := by
    intro x
    obtain ⟨ρ, hρ⟩ := lt_iSup_iff.mp (hA x.2).2
    obtain ⟨hρ_cond, hρ_gt⟩ := lt_iSup_iff.mp hρ
    exact ⟨ρ, hρ_cond, hρ_gt⟩
  choose ρ hρ_cond hρ_gt using hex
  obtain ⟨u, -, hu_disj, -, hu_cov⟩ :=
    exists_disjoint_closedBall_subfamily_five_cover (univ : Set A) (fun x : A ↦ (x : X)) ρ δ
      (fun x _ ↦ (hρ_cond x).1) (fun x _ ↦ (hρ_cond x).2.1.le)
  have hA_cov : A ⊆ ⋃ j ∈ u, closedBall (j : X) (5 * ρ j) :=
    Subset.trans (fun y hy ↦ mem_iUnion₂.mpr
      ⟨⟨y, hy⟩, mem_univ _, mem_closedBall_self (hρ_cond ⟨y, hy⟩).1.le⟩) hu_cov
  have hρ_lt_I : ∀ j : A, ENNReal.ofReal (ρ j) < I := fun j ↦
    (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (hρ_cond j).2.1 |>.trans (lt_min_iff.mp hδ_lt).1
  have hρ_lt_γ : ∀ j : A, ENNReal.ofReal (ρ j) < γ := fun j ↦
    (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (hρ_cond j).2.1 |>.trans (lt_min_iff.mp hδ_lt).2
  have hζ_le_div : ∀ j : A, ζ (closedBall (j : X) (ρ j)) ≤ μ (closedBall (j : X) (ρ j)) / t := by
    intro j
    obtain ⟨hζ0, hζtop⟩ := hζ_fin (j : X) (hρ_cond j).1 (hρ_lt_I j)
    have hmul : t * ζ (closedBall (j : X) (ρ j)) ≤ μ (closedBall (j : X) (ρ j)) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hζ0.ne') (Or.inl hζtop.ne)).mp (hρ_gt j) |>.le
    exact ENNReal.le_div_iff_mul_le (Or.inl ht_pos.ne') (Or.inl ht_top.ne) |>.mpr
      (by simpa [mul_comm] using hmul)
  have hu_cnt : u.Countable := by
    refine countable_of_positive_finset_sum_ennreal_le
      (F := fun j : A ↦ ζ (closedBall (j : X) (ρ j)))
      (fun j _ ↦ (hζ_fin (j : X) (hρ_cond j).1 (hρ_lt_I j)).1)
      (D := μ Ω / t) (ENNReal.div_lt_top hμΩ_lt.ne ht_pos.ne') fun s hs ↦ ?_
    calc
      ∑ j ∈ s, ζ (closedBall (j : X) (ρ j))
          ≤ ∑ j ∈ s, μ (closedBall (j : X) (ρ j)) / t :=
            Finset.sum_le_sum fun j _ ↦ hζ_le_div j
      _ = (∑ j ∈ s, μ (closedBall (j : X) (ρ j))) / t := by
            simp only [ENNReal.div_eq_inv_mul, Finset.mul_sum]
      _ = μ (⋃ j ∈ s, closedBall (j : X) (ρ j)) / t := by
            rw [measure_biUnion_finset (hu_disj.subset hs)
              fun _ _ ↦ isClosed_closedBall.measurableSet]
      _ ≤ μ Ω / t := by
            gcongr
            exact iUnion₂_subset fun j _ ↦ (hρ_cond j).2.2
  have : Countable u := hu_cnt.to_subtype
  let e : Encodable u := Encodable.ofCountable u
  let tBig : ℕ → Set X := fun n ↦
    if h : ∃ j : u, @Encodable.encode u e j = n then
      closedBall ((Classical.choose h).1 : X) (5 * ρ (Classical.choose h).1)
    else ∅
  let tSmall : ℕ → Set X := fun n ↦
    if h : ∃ j : u, @Encodable.encode u e j = n then
      closedBall ((Classical.choose h).1 : X) (ρ (Classical.choose h).1)
    else ∅
  have hcov_nat : A ⊆ ⋃ n : ℕ, tBig n := by
    refine hA_cov.trans (iUnion₂_subset fun j hju y hy ↦ mem_iUnion.mpr ?_)
    let ju : u := ⟨j, hju⟩
    have hex_n : ∃ k : u, @Encodable.encode u e k = @Encodable.encode u e ju := ⟨ju, rfl⟩
    have hch : Classical.choose hex_n = ju :=
      (@Encodable.encode_injective u e) (Classical.choose_spec hex_n)
    refine ⟨@Encodable.encode u e ju, ?_⟩
    simpa only [tBig, hex_n, ↓reduceDIte, hch] using hy
  have hmeas_big : ∀ n, (tBig n).Nonempty → MeasurableSet (tBig n) := by
    intro n _
    dsimp only [tBig]
    split_ifs
    · exact isClosed_closedBall.measurableSet
    · exact MeasurableSet.empty
  have hdiam_big : ∀ n, (tBig n).Nonempty → ediam (tBig n) ≤ ENNReal.ofReal (10 * δ) := by
    intro n hne
    dsimp only [tBig] at hne ⊢
    split_ifs at hne ⊢ with h
    · exact ediam_closedBall_five_mul_le ((Classical.choose h).1 : X)
        (hρ_cond (Classical.choose h).1).2.1
    · exact (not_nonempty_empty hne).elim
  have hterm_le : ∀ n, (⨆ _ : (tBig n).Nonempty, ζ (tBig n)) ≤
      ((lam : ℝ≥0∞) / t) * μ (tSmall n) := by
    intro n
    dsimp only [tBig, tSmall]
    split_ifs with h
    · refine iSup_le fun _ ↦ ?_
      let j := Classical.choose h
      calc
        ζ (closedBall (j.1 : X) (5 * ρ j.1))
            ≤ (lam : ℝ≥0∞) * ζ (closedBall (j.1 : X) (ρ j.1)) :=
              hζ_dbl (j.1 : X) (hρ_cond j.1).1 (hρ_lt_γ j.1)
        _ ≤ (lam : ℝ≥0∞) * (μ (closedBall (j.1 : X) (ρ j.1)) / t) := by
              gcongr
              exact hζ_le_div j.1
        _ = ((lam : ℝ≥0∞) / t) * μ (closedBall (j.1 : X) (ρ j.1)) := by
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
              ring
    · simp
  have hSmall_meas : ∀ n, MeasurableSet (tSmall n) := by
    intro n
    dsimp only [tSmall]
    split_ifs
    · exact isClosed_closedBall.measurableSet
    · exact MeasurableSet.empty
  have hSmall_disj : Pairwise (Function.onFun Disjoint tSmall) := by
    intro n m hnm
    dsimp only [Function.onFun, tSmall]
    split_ifs with hn hm hm
    · let j₁ := Classical.choose hn
      let j₂ := Classical.choose hm
      have hj_ne : j₁.1 ≠ j₂.1 := by
        intro heq
        have hj_eq : j₁ = j₂ := Subtype.ext heq
        have h1 : @Encodable.encode u e j₁ = n := Classical.choose_spec hn
        have h2 : @Encodable.encode u e j₂ = m := Classical.choose_spec hm
        exact hnm (h1.symm.trans (hj_eq ▸ h2))
      exact hu_disj j₁.2 j₂.2 hj_ne
    · simp
    · simp
    · simp
  calc
    caratheodoryApprox ζ (ENNReal.ofReal (10 * δ)) A
        ≤ ∑' n : ℕ, ⨆ _ : (tBig n).Nonempty, ζ (tBig n) :=
          caratheodoryApprox_le_tsum hcov_nat hmeas_big hdiam_big
    _ ≤ ∑' n : ℕ, ((lam : ℝ≥0∞) / t) * μ (tSmall n) :=
          tsum_le_tsum hterm_le
    _ = ((lam : ℝ≥0∞) / t) * ∑' n : ℕ, μ (tSmall n) := ENNReal.tsum_mul_left
    _ = ((lam : ℝ≥0∞) / t) * μ (⋃ n : ℕ, tSmall n) := by
          rw [measure_iUnion hSmall_disj hSmall_meas]
    _ ≤ ((lam : ℝ≥0∞) / t) * μ Ω := by
          gcongr
          refine iUnion_subset fun n ↦ ?_
          dsimp only [tSmall]
          split_ifs with h
          · exact (hρ_cond (Classical.choose h).1).2.2
          · exact empty_subset _

/-- Real-threshold specialization of `caratheodoryApprox_ten_mul_le` for `t : ℝ` with `0 < t`. -/
theorem caratheodoryApprox_ten_mul_le_ofReal {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {ζ : Set X → ℝ≥0∞} {I : ℝ≥0∞} {lam : ℝ≥0} {γ : ℝ≥0∞}
    (hζ : IsCaratheodoryAdmissible ζ I lam γ) {t : ℝ} (ht : 0 < t)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : ENNReal.ofReal δ < min I γ) {A Ω : Set X}
    (hA : A ⊆ {x ∈ Ω | ENNReal.ofReal t < ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ ∧ closedBall x ρ ⊆ Ω),
      μ (closedBall x ρ) / ζ (closedBall x ρ)}) :
    caratheodoryApprox ζ (ENNReal.ofReal (10 * δ)) A ≤
      (lam : ℝ≥0∞) / ENNReal.ofReal t * μ Ω :=
  caratheodoryApprox_ten_mul_le μ hζ (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_lt_top
    hδ_pos hδ_lt hA

/-! ### 3. Limiting Upper-Density Lemmas for Sequences of Borel Measures -/

private lemma ennreal_liminf_const_mul_le {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℕ → ℝ≥0∞) :
    liminf (fun n ↦ c * f n) atTop ≤ c * liminf f atTop := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  refine iSup_mono fun N ↦ ?_
  by_cases ha : (⨅ n ≥ N, f n) = ⊤
  · rw [ha, ENNReal.mul_top hc0]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (ε : ℝ≥0∞) / c ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr hε.ne', hc⟩
  have hlt : (⨅ n ≥ N, f n) < (⨅ n ≥ N, f n) + (ε : ℝ≥0∞) / c :=
    ENNReal.lt_add_right ha hε'
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hnN, hfn⟩ := iInf_lt_iff.mp hn
  calc
    (⨅ m ≥ N, c * f m) ≤ c * f n := iInf₂_le (f := fun m (_ : m ≥ N) ↦ c * f m) n hnN
    _ ≤ c * ((⨅ m ≥ N, f m) + (ε : ℝ≥0∞) / c) := by gcongr
    _ = c * (⨅ m ≥ N, f m) + c * ((ε : ℝ≥0∞) / c) := mul_add _ _ _
    _ = c * (⨅ m ≥ N, f m) + (ε : ℝ≥0∞) := by
      rw [ENNReal.mul_div_cancel hc0 hc]

private lemma mul_caratheodoryMeasure_le_liminf_univ {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → Measure X) {ζ : Set X → ℝ≥0∞}
    {I : ℝ≥0∞} {lam : ℝ≥0} {γ : ℝ≥0∞} (hζ : IsCaratheodoryAdmissible ζ I lam γ)
    {t : ℝ≥0∞} (ht_top : t < ⊤) {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_tend : Tendsto r atTop (𝓝 0)) {A : Set X}
    (hA : ∀ x ∈ A, t ≤ liminf (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop) :
    t * caratheodoryMeasure ζ A ≤ (lam : ℝ≥0∞) * liminf (fun n ↦ μ n univ) atTop := by
  rcases eq_zero_or_pos t with rfl | ht_pos
  · simp
  obtain ⟨hI_pos, _, hγ_pos, _, _⟩ := isCaratheodoryAdmissible_iff.mp hζ
  let q : X → ℕ → ℝ≥0∞ := fun x n ↦
    ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ n (closedBall x ρ) / ζ (closedBall x ρ)
  have hβ_bound : ∀ (β : ℝ≥0), 0 < β → β < 1 →
      (β : ℝ≥0∞) * t * caratheodoryMeasure ζ A ≤
        (lam : ℝ≥0∞) * liminf (fun n ↦ μ n univ) atTop := by
    intro β hβ0 hβ1
    have hβt_pos : 0 < (β : ℝ≥0∞) * t :=
      ENNReal.mul_pos (ENNReal.coe_pos.mpr hβ0).ne' ht_pos.ne'
    have hβt_top : (β : ℝ≥0∞) * t < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ht_top
    let An : ℕ → Set X := fun n ↦ {x ∈ A | (β : ℝ≥0∞) * t < q x n}
    let sk : ℕ → Set X := fun k ↦ ⋂ j ≥ k, An j
    have hsk_mono : Monotone sk := fun k₁ k₂ hk x hx ↦ by
      simp only [sk, mem_iInter] at hx ⊢
      exact fun j hj ↦ hx j (hk.trans hj)
    have hA_eq : A = ⋃ k : ℕ, sk k := by
      ext x
      simp only [sk, An, mem_iUnion, mem_iInter, mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ (hk k le_rfl).1⟩
      have hlt : (β : ℝ≥0∞) * t < liminf (q x) atTop := by
        have hlt_mul : t * (β : ℝ≥0∞) < t * 1 :=
          ENNReal.mul_lt_mul_right ht_pos.ne' ht_top.ne (by exact_mod_cast hβ1)
        calc
          (β : ℝ≥0∞) * t = t * (β : ℝ≥0∞) := mul_comm _ _
          _ < t * 1 := hlt_mul
          _ = t := mul_one t
          _ ≤ liminf (q x) atTop := hA x hx
      have hev : ∀ᶠ j in atTop, (β : ℝ≥0∞) * t < q x j :=
        eventually_lt_of_lt_liminf hlt
      obtain ⟨k, hk⟩ := eventually_atTop.mp hev
      exact ⟨k, fun j hj ↦ ⟨hx, hk j hj⟩⟩
    have hsk_bound : ∀ k : ℕ,
        (β : ℝ≥0∞) * t * caratheodoryMeasure ζ (sk k) ≤
          (lam : ℝ≥0∞) * liminf (fun m ↦ μ m univ) atTop := by
      intro k
      have hr10_tend : Tendsto (fun m ↦ ENNReal.ofReal (10 * r m)) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ENNReal.tendsto_ofReal (hr_tend.const_mul 10)
        · exact Eventually.of_forall fun m ↦ by
            simp only [mem_Ioi, ENNReal.ofReal_pos]
            linarith [hr_pos m]
      have hconv : Tendsto (fun m ↦
          (β : ℝ≥0∞) * t * caratheodoryApprox ζ (ENNReal.ofReal (10 * r m)) (sk k))
          atTop (𝓝 ((β : ℝ≥0∞) * t * caratheodoryMeasure ζ (sk k))) :=
        ENNReal.Tendsto.const_mul
          ((tendsto_caratheodoryApprox_caratheodoryMeasure ζ (sk k)).comp hr10_tend)
          (Or.inr hβt_top.ne)
      have hrm_lt : ∀ᶠ m in atTop, ENNReal.ofReal (r m) < min I γ := by
        have ht0 : Tendsto (fun m ↦ ENNReal.ofReal (r m)) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal hr_tend
        exact ht0.eventually (Iio_mem_nhds (lt_min hI_pos hγ_pos))
      have hev_le : ∀ᶠ m in atTop,
          (β : ℝ≥0∞) * t * caratheodoryApprox ζ (ENNReal.ofReal (10 * r m)) (sk k) ≤
            (lam : ℝ≥0∞) * μ m univ := by
        filter_upwards [eventually_ge_atTop k, hrm_lt] with m hmk hrm
        have hsub : sk k ⊆ An m := fun x hx ↦ mem_iInter₂.mp hx m hmk
        have hAn_sub : An m ⊆ {x ∈ (univ : Set X) | (β : ℝ≥0∞) * t <
            ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r m ∧ closedBall x ρ ⊆ univ),
              μ m (closedBall x ρ) / ζ (closedBall x ρ)} := by
          intro x hx
          refine ⟨mem_univ x, ?_⟩
          simpa only [subset_univ, and_true] using hx.2
        have happr : caratheodoryApprox ζ (ENNReal.ofReal (10 * r m)) (sk k) ≤
            (lam : ℝ≥0∞) / ((β : ℝ≥0∞) * t) * μ m univ :=
          ((caratheodoryApprox ζ _).mono hsub).trans
            (caratheodoryApprox_ten_mul_le (μ m) hζ hβt_pos hβt_top (hr_pos m) hrm hAn_sub)
        calc
          (β : ℝ≥0∞) * t * caratheodoryApprox ζ (ENNReal.ofReal (10 * r m)) (sk k)
              ≤ (β : ℝ≥0∞) * t * ((lam : ℝ≥0∞) / ((β : ℝ≥0∞) * t) * μ m univ) := by gcongr
          _ = ((β : ℝ≥0∞) * t * ((lam : ℝ≥0∞) / ((β : ℝ≥0∞) * t))) * μ m univ :=
              (mul_assoc _ _ _).symm
          _ = (lam : ℝ≥0∞) * μ m univ := by
              rw [ENNReal.mul_div_cancel hβt_pos.ne' hβt_top.ne]
      calc
        (β : ℝ≥0∞) * t * caratheodoryMeasure ζ (sk k)
            = liminf (fun m ↦
                (β : ℝ≥0∞) * t * caratheodoryApprox ζ (ENNReal.ofReal (10 * r m)) (sk k))
                atTop := hconv.liminf_eq.symm
        _ ≤ liminf (fun m ↦ (lam : ℝ≥0∞) * μ m univ) atTop := liminf_le_liminf hev_le
        _ ≤ (lam : ℝ≥0∞) * liminf (fun m ↦ μ m univ) atTop :=
            ennreal_liminf_const_mul_le ENNReal.coe_ne_top _
    have hψ_eq : caratheodoryMeasure ζ A = ⨆ k : ℕ, caratheodoryMeasure ζ (sk k) := by
      rw [hA_eq, hsk_mono.measure_iUnion]
    rw [hψ_eq, ENNReal.mul_iSup]
    exact iSup_le hsk_bound
  let βSeq : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2)
  have hβSeq_pos : ∀ n, 0 < βSeq n := fun n ↦ div_pos (by positivity) (by positivity)
  have hβSeq_lt : ∀ n, βSeq n < 1 := fun n ↦ by
    dsimp only [βSeq]
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_succ_self (n + 1)
  have hsup_one : (⨆ n : ℕ, (βSeq n : ℝ≥0∞)) = 1 := by
    refine le_antisymm (iSup_le fun n ↦ mod_cast (hβSeq_lt n).le) ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 : ℝ) / ε)
    have hε_pos : (0 : ℝ) < ε := mod_cast hε
    have hn_gt : (1 : ℝ) < ε * ((n : ℝ) + 2) := by
      have : (1 : ℝ) < ε * (n : ℝ) := (div_lt_iff₀' hε_pos).mp hn
      linarith
    have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) + ε := by
      rw [div_add', le_div_iff₀ (by positivity)]
      · linarith
      · positivity
    have hnn : (1 : ℝ≥0) ≤ βSeq n + ε := by
      rw [← NNReal.coe_le_coe]
      simpa [βSeq] using h1_le
    have henn : (1 : ℝ≥0∞) ≤ (βSeq n : ℝ≥0∞) + (ε : ℝ≥0∞) := by exact_mod_cast hnn
    refine henn.trans ?_
    gcongr
    exact le_iSup (fun m ↦ (βSeq m : ℝ≥0∞)) n
  calc
    t * caratheodoryMeasure ζ A
        = 1 * (t * caratheodoryMeasure ζ A) := (one_mul _).symm
    _ = (⨆ n : ℕ, (βSeq n : ℝ≥0∞)) * (t * caratheodoryMeasure ζ A) := by rw [← hsup_one]
    _ = ⨆ n : ℕ, (βSeq n : ℝ≥0∞) * t * caratheodoryMeasure ζ A := by
          rw [ENNReal.iSup_mul]
          congr 1 with n
          rw [mul_assoc]
    _ ≤ (lam : ℝ≥0∞) * liminf (fun n ↦ μ n univ) atTop :=
          iSup_le fun n ↦ hβ_bound (βSeq n) (hβSeq_pos n) (hβSeq_lt n)

/-- Upper-density lemma for a sequence of Borel measures: if at every `x ∈ A` the lower limit of
`sup_{0 < ρ < r_n} μ_n(B_ρ(x)) / ζ(B_ρ(x))` is at least `t < ⊤`, then for every open `Ω ⊇ A`,
`t * ψ(A) ≤ λ * liminf_{n → ∞} μ_n(Ω)`. -/
theorem mul_caratheodoryMeasure_le_liminf {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ℕ → Measure X) {ζ : Set X → ℝ≥0∞} {I : ℝ≥0∞} {lam : ℝ≥0} {γ : ℝ≥0∞}
    (hζ : IsCaratheodoryAdmissible ζ I lam γ) {t : ℝ≥0∞} (ht_top : t < ⊤)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_tend : Tendsto r atTop (𝓝 0))
    {A Ω : Set X} (hΩ : IsOpen Ω) (hAΩ : A ⊆ Ω)
    (hA : ∀ x ∈ A, t ≤ liminf (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop) :
    t * caratheodoryMeasure ζ A ≤ (lam : ℝ≥0∞) * liminf (fun n ↦ μ n Ω) atTop := by
  let μ' : ℕ → Measure X := fun n ↦ (μ n).restrict Ω
  have hA' : ∀ x ∈ A, t ≤ liminf (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ' n (closedBall x ρ) / ζ (closedBall x ρ)) atTop := by
    intro x hx
    obtain ⟨δx, hδx_pos, hδx_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds (hAΩ hx))
    have hev : ∀ᶠ n in atTop,
        (⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ n (closedBall x ρ) / ζ (closedBall x ρ)) =
        (⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ' n (closedBall x ρ) / ζ (closedBall x ρ)) := by
      filter_upwards [hr_tend.eventually (Iio_mem_nhds hδx_pos)] with n hrn
      refine iSup_congr fun ρ ↦ iSup_congr fun hρ ↦ ?_
      have hsub : closedBall x ρ ⊆ Ω :=
        (closedBall_subset_closedBall (hρ.2.trans hrn).le).trans hδx_sub
      rw [Measure.restrict_apply isClosed_closedBall.measurableSet,
        inter_eq_self_of_subset_left hsub]
    rw [← liminf_congr hev]
    exact hA x hx
  simpa only [μ', Measure.restrict_apply_univ] using
    mul_caratheodoryMeasure_le_liminf_univ μ' hζ ht_top hr_pos hr_tend hA'

/-! ### 4. Integral Upper-Density Lemma for Non-Negative Measurable Functions -/

private lemma exists_isClosed_subset_measure_le_add {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ψ : Measure X) {B : Set X} (hB_meas : MeasurableSet B)
    (hB_fin : ψ B < ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ C : Set X, C ⊆ B ∧ IsClosed C ∧ ψ B ≤ ψ C + δ := by
  let ν : Measure X := ψ.restrict B
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hB_fin⟩
  obtain ⟨C, hCB, hC_closed, hlt⟩ := hB_meas.exists_isClosed_lt_add (measure_ne_top ν B) hδ
  refine ⟨C, hCB, hC_closed, ?_⟩
  have hνB : ν B = ψ B := by
    rw [Measure.restrict_apply hB_meas, inter_self]
  have hνC : ν C = ψ C := by
    rw [Measure.restrict_apply hC_closed.measurableSet, inter_eq_self_of_subset_left hCB]
  rw [← hνB, ← hνC]
  exact hlt.le

private lemma exists_pairwiseDisjoint_isOpen_supersets {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {ι : Type*} (s : Finset ι) (C : ι → Set X)
    (hC_closed : ∀ i ∈ s, IsClosed (C i)) (hC_disj : (↑s : Set ι).PairwiseDisjoint C)
    {Ω : Set X} (hΩ : IsOpen Ω) (hC_sub : ∀ i ∈ s, C i ⊆ Ω) :
    ∃ U : ι → Set X, (∀ i ∈ s, IsOpen (U i)) ∧ (∀ i ∈ s, C i ⊆ U i) ∧
      (∀ i ∈ s, U i ⊆ Ω) ∧ (↑s : Set ι).PairwiseDisjoint U := by
  classical
  induction s using Finset.induction generalizing Ω with
  | empty =>
    exact ⟨fun _ ↦ ∅, by simp, by simp, by simp, Finset.coe_empty.symm ▸ pairwiseDisjoint_empty⟩
  | insert a s ha ih =>
    have ha_closed : IsClosed (C a) := hC_closed a (Finset.mem_insert_self a s)
    have hs_closed : ∀ i ∈ s, IsClosed (C i) :=
      fun i hi ↦ hC_closed i (Finset.mem_insert_of_mem hi)
    have hF_closed : IsClosed (⋃ i ∈ s, C i) := isClosed_biUnion_finset hs_closed
    have hdisj_a : Disjoint (C a) (⋃ i ∈ s, C i) := by
      refine disjoint_iUnion₂_right.mpr fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      exact hC_disj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) hne
    obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hCa_V₁, hF_V₂, hV_disj⟩ :=
      normal_separation ha_closed hF_closed hdisj_a
    let W₁ : Set X := V₁ ∩ Ω
    let W₂ : Set X := V₂ ∩ Ω
    have hW₁_open : IsOpen W₁ := hV₁_open.inter hΩ
    have hW₂_open : IsOpen W₂ := hV₂_open.inter hΩ
    have hCa_W₁ : C a ⊆ W₁ := subset_inter hCa_V₁ (hC_sub a (Finset.mem_insert_self a s))
    have hs_W₂ : ∀ i ∈ s, C i ⊆ W₂ := fun i hi ↦
      subset_inter ((subset_biUnion_of_mem hi).trans hF_V₂)
        (hC_sub i (Finset.mem_insert_of_mem hi))
    have hs_disj : (↑s : Set ι).PairwiseDisjoint C :=
      hC_disj.subset (Finset.subset_insert a s)
    obtain ⟨U, hU_open, hCU, hU_W₂, hU_disj⟩ := ih hs_closed hs_disj hW₂_open hs_W₂
    let U' : ι → Set X := fun i ↦ if i = a then W₁ else U i
    have hW_disj : Disjoint W₁ W₂ := hV_disj.mono inter_subset_left inter_subset_left
    refine ⟨U', ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [U', hW₁_open]
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simp [U', hne, hU_open i his]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [U', hCa_W₁]
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simp [U', hne, hCU i his]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp only [U', ↓reduceIte]; exact inter_subset_right
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simp only [U', hne, ↓reduceIte]
        exact (hU_W₂ i his).trans inter_subset_right
    · intro i hi j hj hij
      dsimp only [Function.onFun, U']
      rcases Finset.mem_coe.mp hi |> Finset.mem_insert.mp with rfl | his
      · rcases Finset.mem_coe.mp hj |> Finset.mem_insert.mp with rfl | hjs
        · exact (hij rfl).elim
        · have hne : j ≠ i := fun h ↦ ha (h ▸ hjs)
          simp only [↓reduceIte, hne]
          exact hW_disj.mono_right (hU_W₂ j hjs)
      · have hne_i : i ≠ a := fun h ↦ ha (h ▸ his)
        rcases Finset.mem_coe.mp hj |> Finset.mem_insert.mp with rfl | hjs
        · simp only [hne_i, ↓reduceIte]
          exact (hW_disj.mono_right (hU_W₂ i his)).symm
        · have hne_j : j ≠ a := fun h ↦ ha (h ▸ hjs)
          simp only [hne_i, hne_j, ↓reduceIte]
          exact hU_disj his hjs hij

private lemma ennreal_liminf_add_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n ↦ u n + v n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.liminf_eq_iSup_iInf_of_nat]
  let a : ℕ → ℝ≥0∞ := fun N ↦ ⨅ n ≥ N, u n
  let b : ℕ → ℝ≥0∞ := fun N ↦ ⨅ n ≥ N, v n
  have ha_mono : Monotone a := fun N₁ N₂ hN ↦ biInf_mono fun n hn ↦ hN.trans hn
  have hb_mono : Monotone b := fun N₁ N₂ hN ↦ biInf_mono fun n hn ↦ hN.trans hn
  have htend_a : Tendsto a atTop (𝓝 (⨆ N, a N)) := tendsto_atTop_iSup ha_mono
  have htend_b : Tendsto b atTop (𝓝 (⨆ N, b N)) := tendsto_atTop_iSup hb_mono
  have htend_ab : Tendsto (fun N ↦ a N + b N) atTop (𝓝 (⨆ N, (a N + b N))) :=
    tendsto_atTop_iSup (ha_mono.add hb_mono)
  have hsum_eq : (⨆ N, a N) + (⨆ N, b N) = ⨆ N, (a N + b N) :=
    tendsto_nhds_unique (htend_a.add htend_b) htend_ab
  change (⨆ N, a N) + (⨆ N, b N) ≤ _
  rw [hsum_eq]
  refine iSup_mono fun N ↦ le_iInf₂ fun n hn ↦ ?_
  exact add_le_add (iInf₂_le (f := fun m (_ : m ≥ N) ↦ u m) n hn)
    (iInf₂_le (f := fun m (_ : m ≥ N) ↦ v m) n hn)

private lemma finset_sum_liminf_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, liminf (f i) atTop ≤ liminf (fun n ↦ ∑ i ∈ s, f i n) atTop := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    calc
      liminf (f a) atTop + ∑ i ∈ s, liminf (f i) atTop
          ≤ liminf (f a) atTop + liminf (fun n ↦ ∑ i ∈ s, f i n) atTop := by gcongr
      _ ≤ liminf (fun n ↦ f a n + ∑ i ∈ s, f i n) atTop :=
          ennreal_liminf_add_le (f a) (fun n ↦ ∑ i ∈ s, f i n)

/-- Integral upper-density lemma for a sequence of Borel measures: if `g` is `ψ`-almost everywhere
measurable on an open set `Ω`, `ψ(Θ) = 0`, and `g(x) ≤ liminf_n sup_{0 < ρ < r_n}
μ_n(B_ρ(x)) / ζ(B_ρ(x))` on `Ω \ Θ`, then `∫⁻ x in Ω, g x ∂ψ ≤ λ * liminf_n μ_n(Ω)`. -/
theorem setLIntegral_caratheodoryMeasure_le_liminf {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → Measure X) {ζ : Set X → ℝ≥0∞}
    {I : ℝ≥0∞} {lam : ℝ≥0} {γ : ℝ≥0∞} (hζ : IsCaratheodoryAdmissible ζ I lam γ)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_tend : Tendsto r atTop (𝓝 0))
    {Ω Θ : Set X} (hΩ : IsOpen Ω) (hΘ : caratheodoryMeasure ζ Θ = 0)
    {g : X → ℝ≥0∞} (hg : AEMeasurable g ((caratheodoryMeasure ζ).restrict Ω))
    (hbound : ∀ x ∈ Ω \ Θ, g x ≤ liminf (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop) :
    ∫⁻ x in Ω, g x ∂(caratheodoryMeasure ζ) ≤
      (lam : ℝ≥0∞) * liminf (fun n ↦ μ n Ω) atTop := by
  classical
  obtain ⟨_, hlam_pos, _, _, _⟩ := isCaratheodoryAdmissible_iff.mp hζ
  let ψ : Measure X := caratheodoryMeasure ζ
  let L : ℝ≥0∞ := liminf (fun n ↦ μ n Ω) atTop
  by_cases hL_top : L = ⊤
  · change ∫⁻ x in Ω, g x ∂ψ ≤ (lam : ℝ≥0∞) * L
    rw [hL_top, ENNReal.mul_top (ENNReal.coe_pos.mpr hlam_pos).ne']
    exact le_top
  have hL_lt : L < ⊤ := lt_top_iff_ne_top.mpr hL_top
  let g₀ : X → ℝ≥0∞ := hg.mk g
  have hg_ae : g =ᵐ[ψ.restrict Ω] g₀ := hg.ae_eq_mk
  let E : Set X := {x | g x ≠ g₀ x} ∩ Ω
  have hE_zero : ψ E = 0 := by
    have : (ψ.restrict Ω) {x | g x ≠ g₀ x} = 0 := ae_iff.mp hg_ae
    rwa [Measure.restrict_apply' hΩ.measurableSet] at this
  let Θ₁ : Set X := toMeasurable ψ (Θ ∪ E)
  have hΘ₁_meas : MeasurableSet Θ₁ := measurableSet_toMeasurable ψ (Θ ∪ E)
  have hΘ₁_sub : Θ ∪ E ⊆ Θ₁ := subset_toMeasurable ψ (Θ ∪ E)
  have hΘ₁_zero : ψ Θ₁ = 0 := by
    rw [measure_toMeasurable]
    exact measure_union_null hΘ hE_zero
  have hae_not_mem : ∀ᵐ x ∂ψ, x ∉ Θ₁ :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hΘ₁_zero)
  have hΩ_eq_sdiff : ∫⁻ x in Ω, g x ∂ψ = ∫⁻ x in Ω \ Θ₁, g₀ x ∂ψ := by
    rw [lintegral_congr_ae hg_ae]
    refine setLIntegral_congr ?_
    filter_upwards [hae_not_mem] with x hx
    exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  have hg₀_bound : ∀ x ∈ Ω \ Θ₁, g₀ x ≤ liminf (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop := by
    intro x ⟨hxΩ, hxΘ₁⟩
    have hx_not_Θ : x ∉ Θ := fun h ↦ hxΘ₁ (hΘ₁_sub (Or.inl h))
    have hx_not_E : x ∉ E := fun h ↦ hxΘ₁ (hΘ₁_sub (Or.inr h))
    have hgx_eq : g x = g₀ x := by
      by_contra hne
      exact hx_not_E ⟨hne, hxΩ⟩
    rw [← hgx_eq]
    exact hbound x ⟨hxΩ, hx_not_Θ⟩
  change ∫⁻ x in Ω, g x ∂ψ ≤ (lam : ℝ≥0∞) * L
  rw [hΩ_eq_sdiff, lintegral_eq_nnreal]
  refine iSup₂_le fun f hf_le ↦ ?_
  rw [SimpleFunc.map_lintegral]
  let Spos : Finset ℝ≥0 := f.range.filter (fun c ↦ 0 < c)
  let B : ℝ≥0 → Set X := fun c ↦ (Ω \ Θ₁) ∩ (f ⁻¹' {c})
  have hsum_eq : (∑ c ∈ f.range, (c : ℝ≥0∞) * (ψ.restrict (Ω \ Θ₁)) (f ⁻¹' {c})) =
      ∑ c ∈ Spos, (c : ℝ≥0∞) * ψ (B c) := by
    have hsub_range : Spos ⊆ f.range := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub_range]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Measure.restrict_apply (f.measurableSet_fiber c), inter_comm]
    · intro c hc hnot
      have hc0 : c = 0 := le_antisymm
        (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hc, hpos⟩)) zero_le
      simp [hc0]
  rw [hsum_eq]
  rcases Spos.eq_empty_or_nonempty with hS_emp | hS_ne
  · simp [hS_emp]
  have hB_meas : ∀ c ∈ Spos, MeasurableSet (B c) := fun c _ ↦
    (hΩ.measurableSet.diff hΘ₁_meas).inter (f.measurableSet_fiber c)
  have hB_disj : (↑Spos : Set ℝ≥0).PairwiseDisjoint B := by
    intro c₁ _ c₂ _ hne
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩
    exact hne h
  have hB_dens : ∀ c ∈ Spos, ∀ x ∈ B c, (c : ℝ≥0∞) ≤ liminf (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < r n), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop := by
    intro c _ x ⟨hxΩΘ, hfx⟩
    have hfc : (c : ℝ≥0∞) ≤ g₀ x := by
      have : f x = c := mem_preimage.mp hfx
      rw [← this]
      exact hf_le x
    exact hfc.trans (hg₀_bound x hxΩΘ)
  have hB_fin : ∀ c ∈ Spos, ψ (B c) < ⊤ := by
    intro c hc
    have hc_pos : 0 < c := (Finset.mem_filter.mp hc).2
    have hmul_le : (c : ℝ≥0∞) * ψ (B c) ≤ (lam : ℝ≥0∞) * L :=
      mul_caratheodoryMeasure_le_liminf μ hζ ENNReal.coe_lt_top hr_pos hr_tend hΩ
        (inter_subset_left.trans sdiff_subset) (hB_dens c hc)
    have hmul_lt : (c : ℝ≥0∞) * ψ (B c) < ⊤ :=
      hmul_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hL_lt)
    by_contra htop
    rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.mul_top (ENNReal.coe_pos.mpr hc_pos).ne']
      at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let k : ℕ := Spos.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hS_ne
  have hk_ne_zero : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hk_ne_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hex_C : ∀ c : Spos, ∃ C : Set X, C ⊆ B c.1 ∧ IsClosed C ∧
      ψ (B c.1) ≤ ψ C + (ε : ℝ≥0∞) / ((c.1 : ℝ≥0∞) * (k : ℝ≥0∞)) := by
    intro c
    have hδ_ne : (ε : ℝ≥0∞) / ((c.1 : ℝ≥0∞) * (k : ℝ≥0∞)) ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr hε.ne',
        ENNReal.mul_ne_top ENNReal.coe_ne_top hk_ne_top⟩
    exact exists_isClosed_subset_measure_le_add ψ (hB_meas c.1 c.2) (hB_fin c.1 c.2) hδ_ne
  choose C_sub hC_sub_B hC_closed_sub hC_meas_le using hex_C
  let C : ℝ≥0 → Set X := fun c ↦ if hc : c ∈ Spos then C_sub ⟨c, hc⟩ else ∅
  have hC_sub : ∀ c ∈ Spos, C c ⊆ B c := fun c hc ↦ by simp [C, hc, hC_sub_B ⟨c, hc⟩]
  have hC_closed : ∀ c ∈ Spos, IsClosed (C c) := fun c hc ↦ by
    simp [C, hc, hC_closed_sub ⟨c, hc⟩]
  have hC_disj : (↑Spos : Set ℝ≥0).PairwiseDisjoint C :=
    fun c₁ hc₁ c₂ hc₂ hne ↦ (hB_disj hc₁ hc₂ hne).mono (hC_sub c₁ hc₁) (hC_sub c₂ hc₂)
  have hC_Ω : ∀ c ∈ Spos, C c ⊆ Ω := fun c hc ↦
    (hC_sub c hc).trans (inter_subset_left.trans sdiff_subset)
  obtain ⟨U, hU_open, hCU, hU_Ω, hU_disj⟩ :=
    exists_pairwiseDisjoint_isOpen_supersets Spos C hC_closed hC_disj hΩ hC_Ω
  have hC_liminf : ∀ c ∈ Spos, (c : ℝ≥0∞) * ψ (C c) ≤
      (lam : ℝ≥0∞) * liminf (fun n ↦ μ n (U c)) atTop := fun c hc ↦
    mul_caratheodoryMeasure_le_liminf μ hζ ENNReal.coe_lt_top hr_pos hr_tend (hU_open c hc)
      (hCU c hc) fun x hx ↦ hB_dens c hc x (hC_sub c hc hx)
  have hB_le_C : ∀ c ∈ Spos,
      (c : ℝ≥0∞) * ψ (B c) ≤ (c : ℝ≥0∞) * ψ (C c) + (ε : ℝ≥0∞) / (k : ℝ≥0∞) := by
    intro c hc
    have hc_pos : 0 < c := (Finset.mem_filter.mp hc).2
    have hc0 : (c : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hc_pos).ne'
    have hle := hC_meas_le ⟨c, hc⟩
    have hCe : C_sub ⟨c, hc⟩ = C c := by simp [C, hc]
    rw [hCe] at hle
    calc
      (c : ℝ≥0∞) * ψ (B c)
          ≤ (c : ℝ≥0∞) * (ψ (C c) + (ε : ℝ≥0∞) / ((c : ℝ≥0∞) * (k : ℝ≥0∞))) := by gcongr
      _ = (c : ℝ≥0∞) * ψ (C c) + (c : ℝ≥0∞) * ((ε : ℝ≥0∞) / ((c : ℝ≥0∞) * (k : ℝ≥0∞))) :=
          mul_add _ _ _
      _ = (c : ℝ≥0∞) * ψ (C c) + (ε : ℝ≥0∞) / (k : ℝ≥0∞) := by
          congr 1
          rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top),
            ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top, one_mul,
            ENNReal.div_eq_inv_mul]
  calc
    ∑ c ∈ Spos, (c : ℝ≥0∞) * ψ (B c)
        ≤ ∑ c ∈ Spos, ((c : ℝ≥0∞) * ψ (C c) + (ε : ℝ≥0∞) / (k : ℝ≥0∞)) :=
          Finset.sum_le_sum hB_le_C
    _ = (∑ c ∈ Spos, (c : ℝ≥0∞) * ψ (C c)) + ∑ _c ∈ Spos, (ε : ℝ≥0∞) / (k : ℝ≥0∞) :=
          Finset.sum_add_distrib
    _ = (∑ c ∈ Spos, (c : ℝ≥0∞) * ψ (C c)) + (ε : ℝ≥0∞) := by
          congr 1
          simp only [Finset.sum_const, nsmul_eq_mul]
          change (k : ℝ≥0∞) * ((ε : ℝ≥0∞) / (k : ℝ≥0∞)) = (ε : ℝ≥0∞)
          exact ENNReal.mul_div_cancel hk_ne_zero hk_ne_top
    _ ≤ (∑ c ∈ Spos, (lam : ℝ≥0∞) * liminf (fun n ↦ μ n (U c)) atTop) + (ε : ℝ≥0∞) :=
          add_le_add (Finset.sum_le_sum hC_liminf) le_rfl
    _ = (lam : ℝ≥0∞) * (∑ c ∈ Spos, liminf (fun n ↦ μ n (U c)) atTop) + (ε : ℝ≥0∞) := by
          rw [Finset.mul_sum]
    _ ≤ (lam : ℝ≥0∞) * liminf (fun n ↦ ∑ c ∈ Spos, μ n (U c)) atTop + (ε : ℝ≥0∞) := by
          gcongr
          exact finset_sum_liminf_le Spos fun c n ↦ μ n (U c)
    _ ≤ (lam : ℝ≥0∞) * L + (ε : ℝ≥0∞) := by
          gcongr
          refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          rw [← measure_biUnion_finset hU_disj fun c hc ↦ (hU_open c hc).measurableSet]
          exact measure_mono (iUnion₂_subset hU_Ω)

/-! ### 5. Negligibility Under Convergent Measure Series (`limsup` Version) -/

/-- Right-hand limit as `δ → 0⁺` of `limsup_{n → ∞} sup_{0 < ρ < δ} μ_n(B_ρ(x)) / ζ(B_ρ(x))`
equals the infimum over `δ > 0`. -/
theorem tendsto_limsup_sup_nhdsGT_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (ζ : Set X → ℝ≥0∞) (x : X) :
    Tendsto (fun δ : ℝ ↦ limsup (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop)
      (𝓝[>] 0)
      (𝓝 (⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun n ↦
        ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop)) := by
  let H : ℝ → ℝ≥0∞ := fun δ ↦ limsup (fun n ↦
    ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop
  have hmono : Monotone H := by
    intro δ₁ δ₂ hδ
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    exact iSup_mono fun ρ ↦ iSup_mono' fun hρ ↦ ⟨⟨hρ.1, hρ.2.trans_le hδ⟩, le_rfl⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ha.trans_le (iInf₂_le δ hδ)
  · obtain ⟨δ₀, hδ₀⟩ := iInf_lt_iff.mp hb
    obtain ⟨hδ₀_pos, hHδ₀⟩ := iInf_lt_iff.mp hδ₀
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ
    exact (hmono hδ.2.le).trans_lt hHδ₀

/-- `limsup` density negligibility lemma: if `A ⊆ Ω` with `Ω` open, `∑' n, μ_n(Ω) < ⊤`, and
`lim_{δ → 0⁺} limsup_{n → ∞} sup_{0 < ρ < δ} μ_n(B_ρ(x)) / ζ(B_ρ(x)) > 0` for all `x ∈ A`, then
`ψ(A) = 0`. -/
theorem caratheodoryMeasure_eq_zero_of_tsum_lt_top {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℕ → Measure X) {ζ : Set X → ℝ≥0∞}
    {I : ℝ≥0∞} {lam : ℝ≥0} {γ : ℝ≥0∞} (hζ : IsCaratheodoryAdmissible ζ I lam γ)
    {A Ω : Set X} (hΩ : IsOpen Ω) (hAΩ : A ⊆ Ω) (hsum : (∑' n : ℕ, μ n Ω) < ⊤)
    (hA : ∀ x ∈ A, 0 < ⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun n ↦
      ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop) :
    caratheodoryMeasure ζ A = 0 := by
  obtain ⟨hI_pos, _, hγ_pos, _, _⟩ := isCaratheodoryAdmissible_iff.mp hζ
  let Asub : ℕ → ℝ≥0∞ → ℝ → Set X := fun n β δ ↦
    {x ∈ A | β < ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ ∧ closedBall x ρ ⊆ Ω),
      μ n (closedBall x ρ) / ζ (closedBall x ρ)}
  let βm : ℕ → ℝ≥0∞ := fun m ↦ ((m : ℝ≥0∞) + 1)⁻¹
  let Om : ℕ → Set X := fun m ↦ ⋂ (ξ : ℝ) (_ : 0 < ξ), ⋂ k : ℕ, ⋃ j ≥ k, Asub j (βm m) ξ
  have htail_tend : Tendsto (fun k : ℕ ↦ ∑' i : ℕ, μ (k + i) Ω) atTop (𝓝 0) := by
    have hfin : ∀ n, μ n Ω ≠ ⊤ :=
      fun n ↦ ((le_tsum (fun m ↦ μ m Ω) n).trans_lt hsum).ne
    have hsum_real : Summable (fun n ↦ (μ n Ω).toReal) :=
      ENNReal.summable_toReal hsum.ne
    have htend_real : Tendsto (fun k : ℕ ↦ ∑' i : ℕ, (μ (k + i) Ω).toReal) atTop (𝓝 0) := by
      have hpart : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, (μ i Ω).toReal)
          atTop (𝓝 (∑' i : ℕ, (μ i Ω).toReal)) := hsum_real.tendsto_sum_tsum_nat
      have heq : ∀ k : ℕ, ∑' i : ℕ, (μ (k + i) Ω).toReal =
          (∑' i : ℕ, (μ i Ω).toReal) - ∑ i ∈ Finset.range k, (μ i Ω).toReal := by
        intro k
        let fReal : ℕ → ℝ := fun n ↦ (μ n Ω).toReal
        have hhas_shift : HasSum (fun i : ℕ ↦ fReal (i + k))
            ((∑' i : ℕ, fReal i) - ∑ i ∈ Finset.range k, fReal i) := by
          rw [hasSum_nat_add_iff k, sub_add_cancel]
          exact hsum_real.hasSum
        have hcomm : (fun i : ℕ ↦ (μ (k + i) Ω).toReal) = fun i : ℕ ↦ fReal (i + k) := by
          ext i; dsimp [fReal]; rw [add_comm]
        rw [hcomm, hhas_shift.tsum_eq]
      simp_rw [heq]
      have hsub := tendsto_const_nhds (x := ∑' i : ℕ, (μ i Ω).toReal) |>.sub hpart
      rwa [sub_self] at hsub
    have hconv := ENNReal.tendsto_ofReal htend_real
    rw [ENNReal.ofReal_zero] at hconv
    refine hconv.congr fun k ↦ ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (hsum_real.comp_injective (add_right_injective k))]
    congr 1 with i
    exact ENNReal.ofReal_toReal (hfin (k + i))
  have hOm_zero : ∀ m : ℕ, caratheodoryMeasure ζ (Om m) = 0 := by
    intro m
    have hβ_pos : 0 < βm m := ENNReal.inv_pos.mpr
      (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top m, ENNReal.one_lt_top⟩).ne
    have hβ_top : βm m < ⊤ := ENNReal.inv_lt_top.mpr (by positivity)
    have happr_zero : ∀ (δ : ℝ), 0 < δ → ENNReal.ofReal δ < min I γ →
        caratheodoryApprox ζ (ENNReal.ofReal (10 * δ)) (Om m) = 0 := by
      intro δ hδ_pos hδ_lt
      refine le_antisymm ?_ zero_le
      have hle_k : ∀ k : ℕ, caratheodoryApprox ζ (ENNReal.ofReal (10 * δ)) (Om m) ≤
          ((lam : ℝ≥0∞) / βm m) * ∑' i : ℕ, μ (k + i) Ω := by
        intro k
        have hsub_k : Om m ⊆ ⋃ i : ℕ, Asub (k + i) (βm m) δ := by
          intro x hx
          have hxδ := mem_iInter₂.mp hx δ hδ_pos
          have hxk := mem_iInter.mp hxδ k
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxk
          exact mem_iUnion.mpr ⟨j - k, by rwa [Nat.add_sub_of_le hj]⟩
        calc
          caratheodoryApprox ζ (ENNReal.ofReal (10 * δ)) (Om m)
              ≤ caratheodoryApprox ζ (ENNReal.ofReal (10 * δ))
                  (⋃ i : ℕ, Asub (k + i) (βm m) δ) := (caratheodoryApprox ζ _).mono hsub_k
          _ ≤ ∑' i : ℕ, caratheodoryApprox ζ (ENNReal.ofReal (10 * δ))
                (Asub (k + i) (βm m) δ) := measure_iUnion_le _
          _ ≤ ∑' i : ℕ, ((lam : ℝ≥0∞) / βm m) * μ (k + i) Ω := by
                refine tsum_le_tsum fun i ↦ ?_
                exact caratheodoryApprox_ten_mul_le (μ (k + i)) hζ hβ_pos hβ_top hδ_pos hδ_lt
                  fun x hx ↦ ⟨hAΩ hx.1, hx.2⟩
          _ = ((lam : ℝ≥0∞) / βm m) * ∑' i : ℕ, μ (k + i) Ω := ENNReal.tsum_mul_left
      have hcoeff_ne_top : (lam : ℝ≥0∞) / βm m ≠ ⊤ :=
        (ENNReal.div_lt_top ENNReal.coe_ne_top hβ_pos.ne').ne
      have htend0 : Tendsto (fun k : ℕ ↦ ((lam : ℝ≥0∞) / βm m) * ∑' i : ℕ, μ (k + i) Ω)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail_tend (Or.inr hcoeff_ne_top)
      exact ge_of_tendsto htend0 (Eventually.of_forall hle_k)
    rw [caratheodoryMeasure_apply]
    refine le_antisymm (iSup₂_le fun r hr ↦ ?_) zero_le
    have hmin_pos : 0 < min r (min I γ) := lt_min hr (lt_min hI_pos hγ_pos)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_lt_top.mpr hmin_pos).ne
    let δ : ℝ := 1 / (10 * ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have h10δ_le : ENNReal.ofReal (10 * δ) ≤ min r (min I γ) := by
      have h10 : 10 * δ = 1 / ((n : ℝ) + 1) := by
        dsimp only [δ]
        field
      rw [h10, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]
      have hcast : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [hcast, one_div]
      have hle : (min r (min I γ))⁻¹ ≤ (n : ℝ≥0∞) + 1 :=
        hn.le.trans (le_add_of_nonneg_right zero_le_one)
      simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hle
    have hδ_lt : ENNReal.ofReal δ < min I γ := by
      have hlt10 : ENNReal.ofReal δ < ENNReal.ofReal (10 * δ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      exact hlt10.trans_le (h10δ_le.trans (min_le_right _ _))
    have h10_le_r : ENNReal.ofReal (10 * δ) ≤ r := h10δ_le.trans (min_le_left _ _)
    exact ((caratheodoryApprox_antitone ζ h10_le_r) (Om m)).trans (happr_zero δ hδ_pos hδ_lt).le
  have hA_sub : A ⊆ ⋃ m : ℕ, Om m := by
    intro x hx
    have hpos_x := hA x hx
    have hinv_lt : (⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun n ↦
        ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop)⁻¹ < ⊤ :=
      ENNReal.inv_lt_top.mpr hpos_x
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hinv_lt.ne
    have hβ_lt : βm m < ⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun n ↦
        ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop := by
      have hlt' : (⨅ (δ : ℝ) (_ : 0 < δ), limsup (fun n ↦
          ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ), μ n (closedBall x ρ) / ζ (closedBall x ρ)) atTop)⁻¹ <
          (m : ℝ≥0∞) + 1 := hm.trans_le (le_add_of_nonneg_right zero_le_one)
      simpa only [βm, inv_inv] using ENNReal.inv_lt_inv.mpr hlt'
    refine mem_iUnion.mpr ⟨m, mem_iInter₂.mpr fun ξ hξ_pos ↦ mem_iInter.mpr fun k ↦ ?_⟩
    obtain ⟨δx, hδx_pos, hδx_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds (hAΩ hx))
    let δ₀ : ℝ := min ξ δx
    have hδ₀_pos : 0 < δ₀ := lt_min hξ_pos hδx_pos
    have hlt_ls : βm m < limsup (fun j ↦
        ⨆ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < δ₀), μ j (closedBall x ρ) / ζ (closedBall x ρ)) atTop :=
      hβ_lt.trans_le (iInf₂_le δ₀ hδ₀_pos)
    have hfreq := Filter.frequently_lt_of_lt_limsup (h := hlt_ls)
    obtain ⟨j, hjk, hj_gt⟩ := frequently_atTop.mp hfreq k
    refine mem_iUnion₂.mpr ⟨j, hjk, hx, hj_gt.trans_le ?_⟩
    refine iSup_mono fun ρ ↦ iSup_mono' fun hρ ↦
      ⟨⟨hρ.1, hρ.2.trans_le (min_le_left _ _), ?_⟩, le_rfl⟩
    exact (closedBall_subset_closedBall (hρ.2.le.trans (min_le_right _ _))).trans hδx_sub
  exact measure_mono_null hA_sub (measure_iUnion_null hOm_zero)

/-! ### 6. Upper Semicontinuity and Borel Measurability on Closed Balls -/

/-- Pointwise upper semicontinuity at `x₀` of `x ↦ F (closedBall x r₀)` (`r₀ > 0`) for any set
function `F` into an order-topological linear order that is monotone under inclusions of
positive-radius closed balls and right-continuous in the radius at `(x₀, r₀)`. -/
theorem upperSemicontinuousAt_closedBall {X α : Type*} [PseudoMetricSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {F : Set X → α}
    (hmono : ∀ (x₁ : X) {r₁ : ℝ} (x₂ : X) {r₂ : ℝ},
      0 < r₁ → 0 < r₂ → closedBall x₁ r₁ ⊆ closedBall x₂ r₂ →
      F (closedBall x₁ r₁) ≤ F (closedBall x₂ r₂))
    {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hright : Tendsto (fun r ↦ F (closedBall x₀ r)) (𝓝[>] r₀) (𝓝 (F (closedBall x₀ r₀)))) :
    UpperSemicontinuousAt (fun x ↦ F (closedBall x r₀)) x₀ := by
  intro y hy
  have hev : ∀ᶠ r in 𝓝[>] r₀, F (closedBall x₀ r) < y := hright.eventually (Iio_mem_nhds hy)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let r : ℝ := r₀ + δ
  have hr_mem : r ∈ ball r₀ ε ∩ Ioi r₀ := by
    refine ⟨?_, mem_Ioi.mpr (by dsimp [r]; linarith)⟩
    rw [mem_ball, Real.dist_eq]
    have hsub_eq : r - r₀ = δ := by dsimp [r]; ring
    rw [hsub_eq, abs_of_pos hδ]
    dsimp [δ]
    linarith
  have hFr : F (closedBall x₀ r) < y := hsub hr_mem
  filter_upwards [ball_mem_nhds x₀ hδ] with x hx
  have hball_sub : closedBall x r₀ ⊆ closedBall x₀ r := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    have hxz : dist x x₀ < δ := mem_ball.mp hx
    have htri : dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
    dsimp [r]
    linarith
  exact (hmono x x₀ hr₀ (by dsimp [r]; linarith) hball_sub).trans_lt hFr

/-- Global upper semicontinuity of `x ↦ F (closedBall x r₀)` (`r₀ > 0`) for `ℝ≥0∞`-valued
monotone right-continuous closed-ball functionals. -/
theorem upperSemicontinuous_closedBall {X : Type*} [PseudoMetricSpace X] {F : Set X → ℝ≥0∞}
    (hmono : ∀ (x₁ : X) {r₁ : ℝ} (x₂ : X) {r₂ : ℝ},
      0 < r₁ → 0 < r₂ → closedBall x₁ r₁ ⊆ closedBall x₂ r₂ →
      F (closedBall x₁ r₁) ≤ F (closedBall x₂ r₂))
    (hright : ∀ (x : X) {r : ℝ}, 0 < r →
      Tendsto (fun ρ ↦ F (closedBall x ρ)) (𝓝[>] r) (𝓝 (F (closedBall x r))))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    UpperSemicontinuous (fun x ↦ F (closedBall x r₀)) :=
  fun x ↦ upperSemicontinuousAt_closedBall hmono hr₀ (hright x hr₀)

/-- Borel measurability of `x ↦ F (closedBall x r₀)` (`r₀ > 0`) for `ℝ≥0∞`-valued monotone
right-continuous closed-ball functionals. -/
theorem measurable_closedBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {F : Set X → ℝ≥0∞}
    (hmono : ∀ (x₁ : X) {r₁ : ℝ} (x₂ : X) {r₂ : ℝ},
      0 < r₁ → 0 < r₂ → closedBall x₁ r₁ ⊆ closedBall x₂ r₂ →
      F (closedBall x₁ r₁) ≤ F (closedBall x₂ r₂))
    (hright : ∀ (x : X) {r : ℝ}, 0 < r →
      Tendsto (fun ρ ↦ F (closedBall x ρ)) (𝓝[>] r) (𝓝 (F (closedBall x r))))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Measurable (fun x ↦ F (closedBall x r₀)) :=
  (upperSemicontinuous_closedBall hmono hright hr₀).measurable

/-- Global upper semicontinuity of `x ↦ F (closedBall x r₀)` (`r₀ > 0`) for `ℝ`-valued monotone
right-continuous closed-ball functionals. -/
theorem upperSemicontinuous_closedBall_real {X : Type*} [PseudoMetricSpace X] {F : Set X → ℝ}
    (hmono : ∀ (x₁ : X) {r₁ : ℝ} (x₂ : X) {r₂ : ℝ},
      0 < r₁ → 0 < r₂ → closedBall x₁ r₁ ⊆ closedBall x₂ r₂ →
      F (closedBall x₁ r₁) ≤ F (closedBall x₂ r₂))
    (hright : ∀ (x : X) {r : ℝ}, 0 < r →
      Tendsto (fun ρ ↦ F (closedBall x ρ)) (𝓝[>] r) (𝓝 (F (closedBall x r))))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    UpperSemicontinuous (fun x ↦ F (closedBall x r₀)) :=
  fun x ↦ upperSemicontinuousAt_closedBall hmono hr₀ (hright x hr₀)

/-- Borel measurability of `x ↦ F (closedBall x r₀)` (`r₀ > 0`) for `ℝ`-valued monotone
right-continuous closed-ball functionals. -/
theorem measurable_closedBall_real {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {F : Set X → ℝ}
    (hmono : ∀ (x₁ : X) {r₁ : ℝ} (x₂ : X) {r₂ : ℝ},
      0 < r₁ → 0 < r₂ → closedBall x₁ r₁ ⊆ closedBall x₂ r₂ →
      F (closedBall x₁ r₁) ≤ F (closedBall x₂ r₂))
    (hright : ∀ (x : X) {r : ℝ}, 0 < r →
      Tendsto (fun ρ ↦ F (closedBall x ρ)) (𝓝[>] r) (𝓝 (F (closedBall x r))))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Measurable (fun x ↦ F (closedBall x r₀)) :=
  (upperSemicontinuous_closedBall_real hmono hright hr₀).measurable

/-! ### 7. Product Representation and Borel Measurability of Double Ball Averages -/

/-- Product-measure formula for the iterated lower Lebesgue average over a set `B`:
`⨍⁻ z in B, ⨍⁻ y in B, W (z, y) ∂μ ∂μ = (∫⁻ p in B ×ˢ B, W p ∂(μ.prod μ)) / μ B ^ 2`. -/
theorem double_setLAverage_eq_div_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {W : X × X → ℝ≥0∞} {B : Set X}
    (hW : AEMeasurable W ((μ.prod μ).restrict (B ×ˢ B))) :
    (⨍⁻ z in B, ⨍⁻ y in B, W (z, y) ∂μ ∂μ) =
      (∫⁻ p in B ×ˢ B, W p ∂(μ.prod μ)) / (μ B ^ 2) := by
  rcases eq_or_ne (μ B) 0 with hB0 | hB0
  · have hrest : μ.restrict B = 0 := Measure.restrict_eq_zero.mpr hB0
    have hprod_zero : ∫⁻ p in B ×ˢ B, W p ∂(μ.prod μ) = 0 := by
      rw [← Measure.prod_restrict, hrest, Measure.zero_prod, lintegral_zero_measure]
    simp [hrest, hprod_zero]
  have hW_prod : AEMeasurable W ((μ.restrict B).prod (μ.restrict B)) := by
    rwa [Measure.prod_restrict]
  rw [setLAverage_eq]
  simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul'' _ hW_prod.lintegral_prod_right', ← setLIntegral_prod W hW, sq,
    ENNReal.mul_inv (Or.inl hB0) (Or.inr hB0), ← mul_assoc]

private lemma iInter_closedBall_add_inv_nat {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    (⋂ n : ℕ, closedBall x (r + 1 / ((n : ℝ) + 1))) = closedBall x r := by
  ext z
  simp only [mem_iInter, mem_closedBall]
  refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [h n]
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

private lemma tendsto_monotone_nhdsGT_of_iInf_nat {f : ℝ → ℝ≥0∞} (hmono : Monotone f)
    (r : ℝ) (hinf : (⨅ n : ℕ, f (r + 1 / ((n : ℝ) + 1))) ≤ f r) :
    Tendsto f (𝓝[>] r) (𝓝 (f r)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact ha.trans_le (hmono (mem_Ioi.mp hρ).le)
  · obtain ⟨n, hn⟩ := iInf_lt_iff.mp (hinf.trans_lt hb)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT (show r < r + 1 / ((n : ℝ) + 1) by linarith)] with ρ hρ
    exact (hmono hρ.2.le).trans_lt hn

/-- Borel measurability of the double `ℝ≥0∞` closed-ball average
`x ↦ ⨍⁻ z in closedBall x σ, ⨍⁻ y in closedBall x σ, W (z, y) ∂μ ∂μ` for locally integrable
`W : X × X → ℝ≥0∞` and a measure `μ` with positive finite closed-ball measures. -/
theorem measurable_double_laverage_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} (hμ : HasPosFiniteBalls μ)
    {W : X × X → ℝ≥0∞} (hW_meas : AEMeasurable W (μ.prod μ))
    (hW_fin : ∀ (x : X) {r : ℝ}, 0 < r →
      ∫⁻ p in closedBall x r ×ˢ closedBall x r, W p ∂(μ.prod μ) < ⊤)
    {σ : ℝ} (hσ : 0 < σ) :
    Measurable (fun x : X ↦
      ⨍⁻ z in closedBall x σ, ⨍⁻ y in closedBall x σ, W (z, y) ∂μ ∂μ) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  let F₁ : Set X → ℝ≥0∞ := fun B ↦ ∫⁻ p in B ×ˢ B, W p ∂(μ.prod μ)
  let F₂ : Set X → ℝ≥0∞ := fun B ↦ μ B
  have hF₁_meas : Measurable (fun x ↦ F₁ (closedBall x σ)) := by
    refine measurable_closedBall
      (fun _ _ _ _ _ _ hsub ↦ lintegral_mono_set (Set.prod_mono hsub hsub))
      (fun x {r} hr ↦ ?_) hσ
    let ν : Measure (X × X) := (μ.prod μ).withDensity W
    let t : ℕ → Set (X × X) := fun n ↦
      closedBall x (r + 1 / ((n : ℝ) + 1)) ×ˢ closedBall x (r + 1 / ((n : ℝ) + 1))
    have ht_anti : Antitone t := fun m n hmn ↦ by
      have hle : r + 1 / ((n : ℝ) + 1) ≤ r + 1 / ((m : ℝ) + 1) := by
        gcongr
      exact Set.prod_mono (closedBall_subset_closedBall hle) (closedBall_subset_closedBall hle)
    have ht_meas : ∀ n, NullMeasurableSet (t n) ν := fun _ ↦
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet).nullMeasurableSet
    have ht_fin : ∃ n, ν (t n) ≠ ⊤ := by
      refine ⟨0, ?_⟩
      dsimp only [ν, t]
      rw [withDensity_apply _ (isClosed_closedBall.measurableSet.prod
        isClosed_closedBall.measurableSet)]
      exact (hW_fin x (by positivity)).ne
    have ht_inter : (⋂ n : ℕ, t n) = closedBall x r ×ˢ closedBall x r := by
      ext ⟨z, y⟩
      simp only [t, mem_iInter, mem_prod, forall_and]
      rw [← mem_iInter, ← mem_iInter, iInter_closedBall_add_inv_nat]
    refine tendsto_monotone_nhdsGT_of_iInf_nat
      (fun r₁ r₂ hr₁₂ ↦ lintegral_mono_set (Set.prod_mono (closedBall_subset_closedBall hr₁₂)
        (closedBall_subset_closedBall hr₁₂))) r ?_
    have hν_eq : ν (closedBall x r ×ˢ closedBall x r) = ⨅ n : ℕ, ν (t n) := by
      rw [← ht_inter]
      exact ht_anti.measure_iInter ht_meas ht_fin
    dsimp only [F₁]
    rw [← withDensity_apply _ (isClosed_closedBall.measurableSet.prod
      isClosed_closedBall.measurableSet)]
    change (⨅ n : ℕ, ∫⁻ p in t n, W p ∂(μ.prod μ)) ≤ ν (closedBall x r ×ˢ closedBall x r)
    rw [hν_eq]
    refine iInf_mono fun n ↦ ?_
    rw [withDensity_apply _ (isClosed_closedBall.measurableSet.prod
      isClosed_closedBall.measurableSet)]
  have hF₂_meas : Measurable (fun x ↦ F₂ (closedBall x σ)) := by
    refine measurable_closedBall (fun _ _ _ _ _ _ hsub ↦ measure_mono hsub)
      (fun x {r} hr ↦ ?_) hσ
    let s : ℕ → Set X := fun n ↦ closedBall x (r + 1 / ((n : ℝ) + 1))
    have hs_anti : Antitone s := fun m n hmn ↦ by
      refine closedBall_subset_closedBall ?_
      gcongr
    have hs_meas : ∀ n, NullMeasurableSet (s n) μ := fun _ ↦
      isClosed_closedBall.measurableSet.nullMeasurableSet
    have hs_fin : ∃ n, μ (s n) ≠ ⊤ :=
      ⟨0, hμ.measure_closedBall_ne_top x (by positivity)⟩
    refine tendsto_monotone_nhdsGT_of_iInf_nat
      (fun r₁ r₂ hr₁₂ ↦ measure_mono (closedBall_subset_closedBall hr₁₂)) r ?_
    change (⨅ n : ℕ, μ (s n)) ≤ μ (closedBall x r)
    rw [← iInter_closedBall_add_inv_nat x r, hs_anti.measure_iInter hs_meas hs_fin]
  have heq : (fun x : X ↦ ⨍⁻ z in closedBall x σ, ⨍⁻ y in closedBall x σ, W (z, y) ∂μ ∂μ) =
      fun x ↦ F₁ (closedBall x σ) / (F₂ (closedBall x σ) ^ 2) := by
    ext x
    exact double_setLAverage_eq_div_sq hW_meas.restrict
  rw [heq]
  exact hF₁_meas.div (hF₂_meas.pow_const 2)

/-- Borel measurability of the double real Bochner closed-ball average
`x ↦ ⨍ z in closedBall x σ, ⨍ y in closedBall x σ, W (z, y) ∂μ ∂μ` for non-negative locally
integrable `W : X × X → ℝ` and a measure `μ` with positive finite closed-ball measures. -/
theorem measurable_double_average_closedBall_real {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} (hμ : HasPosFiniteBalls μ)
    {W : X × X → ℝ} (hW_nonneg : ∀ p, 0 ≤ W p)
    (hW_int : ∀ (x : X) {r : ℝ}, 0 < r →
      IntegrableOn W (closedBall x r ×ˢ closedBall x r) (μ.prod μ))
    {σ : ℝ} (hσ : 0 < σ) :
    Measurable (fun x : X ↦
      ⨍ z in closedBall x σ, ⨍ y in closedBall x σ, W (z, y) ∂μ ∂μ) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hW_aemeas : AEMeasurable W (μ.prod μ) := by
    rcases isEmpty_or_nonempty X with hempty | hne
    · have : IsEmpty (X × X) := ⟨fun p ↦ hempty.false p.1⟩
      exact (measurable_of_empty W).aemeasurable
    · obtain ⟨x₀⟩ := hne
      have huniv : (univ : Set (X × X)) =
          ⋃ n : ℕ, closedBall x₀ ((n : ℝ) + 1) ×ˢ closedBall x₀ ((n : ℝ) + 1) := by
        ext ⟨a, b⟩
        simp only [mem_univ, mem_iUnion, mem_prod, mem_closedBall, true_iff]
        obtain ⟨n, hn⟩ := exists_nat_gt (max (dist a x₀) (dist b x₀))
        exact ⟨n, by linarith [le_max_left (dist a x₀) (dist b x₀)],
          by linarith [le_max_right (dist a x₀) (dist b x₀)]⟩
      rw [← Measure.restrict_univ (μ := μ.prod μ), huniv, aemeasurable_iUnion_iff]
      intro n
      exact (hW_int x₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).aestronglyMeasurable.aemeasurable
  let Wₑ : X × X → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (W p)
  have hWₑ_fin : ∀ (x : X) {r : ℝ}, 0 < r →
      ∫⁻ p in closedBall x r ×ˢ closedBall x r, Wₑ p ∂(μ.prod μ) < ⊤ := by
    intro x r hr
    have hfin := (hW_int x hr).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    refine (lintegral_mono fun p ↦ ?_).trans_lt hfin
    rw [Real.eNorm_eq_ofReal (hW_nonneg p)]
  have hmeas_enn : Measurable (fun x : X ↦
      ⨍⁻ z in closedBall x σ, ⨍⁻ y in closedBall x σ, Wₑ (z, y) ∂μ ∂μ) :=
    measurable_double_laverage_closedBall hμ hW_aemeas.ennreal_ofReal hWₑ_fin hσ
  have heq : (fun x : X ↦ ⨍ z in closedBall x σ, ⨍ y in closedBall x σ, W (z, y) ∂μ ∂μ) =
      fun x ↦ (⨍⁻ z in closedBall x σ, ⨍⁻ y in closedBall x σ, Wₑ (z, y) ∂μ ∂μ).toReal := by
    ext x
    let B : Set X := closedBall x σ
    let μB : Measure X := μ.restrict B
    have hB_lt : μ B < ⊤ := hμ.measure_closedBall_lt_top x hσ
    have : IsFiniteMeasure μB := ⟨by simpa [μB] using hB_lt⟩
    have hint_prod : Integrable W (μB.prod μB) := by
      rw [Measure.prod_restrict]
      exact hW_int x hσ
    have hLHS : (⨍ z in B, ⨍ y in B, W (z, y) ∂μ ∂μ) =
        ((μ B).toReal)⁻¹ * (((μ B).toReal)⁻¹ * ∫ p in B ×ˢ B, W p ∂(μ.prod μ)) := by
      change average μB (fun z ↦ average μB (fun y ↦ W (z, y))) = _
      simp_rw [average_eq, smul_eq_mul, integral_const_mul]
      rw [← integral_prod W hint_prod, Measure.prod_restrict]
      simp [μB, measureReal_def]
    have hRHS : (⨍⁻ z in B, ⨍⁻ y in B, Wₑ (z, y) ∂μ ∂μ).toReal =
        ((μ B).toReal)⁻¹ * (((μ B).toReal)⁻¹ * ∫ p in B ×ˢ B, W p ∂(μ.prod μ)) := by
      rw [double_setLAverage_eq_div_sq hW_aemeas.ennreal_ofReal.restrict, ENNReal.toReal_div,
        ENNReal.toReal_pow, ← integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall hW_nonneg) (hW_int x hσ).aestronglyMeasurable,
        sq, div_eq_mul_inv, mul_inv]
      ring
    exact hLHS.trans hRHS.symm
  rw [heq]
  exact hmeas_enn.ennreal_toReal

end Papers.arxiv_2603_12954
