module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "The Moran--Hutchinson
   formula in semimetric spaces", arXiv:2608.16817, https://arxiv.org/abs/2608.16817v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16817.SimilitudesAndCutSets

/-!
# Open Hausdorff Measure, Cylinder Separation, and Closed-Subset Hyperspaces

This module formalizes the first half of Section 5 (lines 657–816) of Kazuki Okamura,
*The Moran--Hutchinson formula in semimetric spaces* (`arXiv:2608.16817v1`), under standard Lean
axioms:
- Open-cover Hausdorff outer measure $\mathcal{H}^\alpha_o$ and unbounded-scale premeasure
  $\mathcal{H}^\alpha_{o;\infty}$ on the attractor $K$.
- Set-to-set semimetric distance `semimetricSetDist`, similitude scaling of `semimetricSetDist`
  and `hausdorffSemimetric`, and Hausdorff cylinder separation.
- Compactness of ball closures under geometric doubling.
- Regularity and total boundedness of the hyperspace `NonemptyClosedSubsets` equipped with $d_H$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_16817

/-! ### Open Hausdorff outer measure on the attractor -/

section OpenHausdorffHelpers

variable {X : Type*}

private theorem attractor_subset_iUnion_ofFn {ℓ : ℕ} {f : Fin ℓ → X → X} {K : Set X}
    (hK : K = ⋃ j : Fin ℓ, f j '' K) (n : ℕ) :
    K ⊆ ⋃ w : Fin n → Fin ℓ, wordMap f (List.ofFn w) '' K := by
  induction n with
  | zero => exact fun x hx ↦ mem_iUnion.mpr ⟨Fin.elim0, by simpa using hx⟩
  | succ n ih =>
    intro x hx; obtain ⟨j, y, hyK, rfl⟩ := mem_iUnion.mp (hK ▸ hx)
    obtain ⟨w, z, hzK, rfl⟩ := mem_iUnion.mp (ih hyK)
    exact mem_iUnion.mpr ⟨Fin.cons j w, z, hzK, by simp [List.ofFn_succ]⟩

private theorem sum_wordProd_ofFn_eq_one {ℓ : ℕ} {p : Fin ℓ → ℝ} (hp_sum : ∑ j : Fin ℓ, p j = 1)
    (n : ℕ) : ∑ w : Fin n → Fin ℓ, wordProd p (List.ofFn w) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin ℓ).sum_comp (fun w ↦ wordProd p (List.ofFn w)),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply]
    have hstep : ∀ j, (∑ w : Fin n → Fin ℓ, wordProd p (List.ofFn (Fin.cons j w))) = p j := by
      intro j; simp_rw [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordProd_cons,
        ← Finset.mul_sum, ih, mul_one]
    simp_rw [hstep, hp_sum]

private theorem openPremeasure_single_le {c : X → X → ℝ} (α : ℝ) {δ : ℝ≥0∞} {U : Set X}
    (hUo : @IsOpen X (semimetricTopology c) U) (hUd : semimetricDiam c U ≤ δ) :
    semimetricOpenHausdorffPremeasure c α δ U ≤ ⨆ _ : U.Nonempty, semimetricDiam c U ^ α := by
  let t : ℕ → Set X := fun n ↦ if n = 0 then U else ∅
  have ht_cov : U ⊆ ⋃ n, t n := fun x hx ↦ mem_iUnion.mpr ⟨0, by simpa [t] using hx⟩
  have ht_prop : ∀ n, @IsOpen X (semimetricTopology c) (t n) ∧ semimetricDiam c (t n) ≤ δ := by
    intro n; dsimp [t]; split_ifs
    · exact ⟨hUo, hUd⟩
    · exact ⟨@isOpen_empty X (semimetricTopology c), by simp⟩
  rw [semimetricOpenHausdorffPremeasure_apply]
  refine (iInf₂_le_of_le t ht_cov (iInf_le_of_le ht_prop le_rfl)).trans ?_
  rw [tsum_eq_single 0 fun n hn ↦ by simp [t, hn]]; simp [t]

private theorem openPremeasure_wordMap_le {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) {α : ℝ}
    (hα : 0 ≤ α) {δ : ℝ≥0∞} (σ : List (Fin ℓ)) {U : Set X}
    (hUo : @IsOpen X (semimetricTopology c) U) (hUd : semimetricDiam c (wordMap f σ '' U) ≤ δ) :
    semimetricOpenHausdorffPremeasure c α δ (wordMap f σ '' U) ≤
      ENNReal.ofReal (wordProd r σ ^ α) * ⨆ _ : U.Nonempty, semimetricDiam c U ^ α := by
  refine (openPremeasure_single_le α (wordMap_isOpenMap hc hsim σ _ hUo) hUd).trans ?_
  by_cases hne : U.Nonempty
  · simp only [hne, hne.image _, ciSup_unique, semimetricDiam_wordMap_of_similitude hsim,
      ENNReal.mul_rpow_of_nonneg _ _ hα,
      ENNReal.ofReal_rpow_of_pos (wordProd_pos hsim.ratio_pos σ)]
    exact le_rfl
  · simp [hne]

private theorem openPremeasure_top_le_measure (c : X → X → ℝ) (α : ℝ) (S : Set X) :
    semimetricOpenHausdorffPremeasure c α ⊤ S ≤ semimetricOpenHausdorffMeasure c α S := by
  refine (semimetricOpenHausdorffPremeasure_mono_scale c α (le_top : (1 : ℝ≥0∞) ≤ ⊤) S).trans ?_
  change semimetricOpenHausdorffPremeasure c α 1 S ≤
    (⨆ (δ : ℝ≥0∞) (_ : 0 < δ), semimetricOpenHausdorffPremeasure c α δ) S
  simp only [OuterMeasure.iSup_apply]
  exact le_iSup₂ (f := fun δ _ ↦ semimetricOpenHausdorffPremeasure c α δ S) 1 zero_lt_one

private theorem measurableSet_wordMap_compact {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    (K : @NonemptyCompacts X (semimetricTopology c)) (σ : List (Fin ℓ)) :
    @MeasurableSet X (@borel X (semimetricTopology c)) (wordMap f σ '' (K : Set X)) := by
  let _ : TopologicalSpace X := semimetricTopology c
  have _ : T2Space X := t2Space_semimetricTopology hc
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  exact (K.isCompact.image
    (wordMap_continuous hc (fun j ↦ hsim.isSemimetricPhiContraction j) σ)).isClosed.measurableSet

/-- Scaling of `semimetricOpenHausdorffMeasure` under `wordMap f σ`. -/
theorem semimetricOpenHausdorffMeasure_wordMap_eq {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    {ℓ : ℕ} {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {α : ℝ} (hα : 0 ≤ α) (σ : List (Fin ℓ)) (A : Set X) :
    semimetricOpenHausdorffMeasure c α (wordMap f σ '' A) =
      ENNReal.ofReal (wordProd r σ ^ α) * semimetricOpenHausdorffMeasure c α A := by
  have hrσ : 0 < wordProd r σ := wordProd_pos hsim.ratio_pos σ
  rw [semimetricOpenHausdorffMeasure_image_of_similitude hrσ hα
      (wordMap_surjective hsim.surjective σ)
      (wordMap_continuous hc (fun j ↦ hsim.isSemimetricPhiContraction j) σ)
      (wordMap_isOpenMap hc hsim σ) (wordMap_similitude hsim σ) A,
    ENNReal.ofReal_rpow_of_pos hrσ]

/-- Finiteness $\mathcal{H}^\alpha_{o;\infty}(K) < \infty$ on any nonempty compact set in a
regular normal semimetric space for $\alpha > 0$ (first part of Lemma 5.2(i)). -/
theorem semimetricOpenHausdorffPremeasure_top_attractor_lt_top {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    {K : @NonemptyCompacts X (semimetricTopology c)} {α : ℝ} (hα_pos : 0 < α) :
    semimetricOpenHausdorffPremeasure c α ⊤ (K : Set X) < ⊤ := by
  let _ : TopologicalSpace X := semimetricTopology c
  obtain ⟨δ₀, hδ₀, hball_sub⟩ := exists_semimetricBall_subset_semimetricInterior hc zero_lt_one
  let V : X → Set X := fun x ↦ semimetricInterior c (semimetricBall c x 1)
  obtain ⟨s, _, hs_fin, hs_cov⟩ := K.isCompact.elim_finite_subcover_image
    (fun x _ ↦ isOpen_semimetricInterior hc (semimetricBall c x 1)) fun x hx ↦
      mem_iUnion₂.mpr ⟨x, hx, hball_sub x (mem_semimetricBall_self hc.isSemimetric x hδ₀)⟩
  have hS_cov : (K : Set X) ⊆ ⋃ x ∈ hs_fin.toFinset, V x := by simpa using hs_cov
  refine lt_of_le_of_lt ((measure_mono hS_cov).trans (measure_biUnion_finset_le _ V))
    (ENNReal.sum_lt_top.mpr fun x _ ↦ lt_of_le_of_lt
      (openPremeasure_single_le α (isOpen_semimetricInterior hc _) le_top) ?_)
  have hdiam_lt : semimetricDiam c (V x) < ⊤ :=
    (semimetricDiam_le_triangleModulus_of_subset_ball hc.isSemimetric.comm
      (semimetricInterior_subset c (semimetricBall c x 1))).trans_lt (hnorm 1 1)
  by_cases hne : (V x).Nonempty
  · simpa [hne] using ENNReal.rpow_lt_top_of_nonneg hα_pos.le hdiam_lt.ne
  · simp [hne]

/-- Positivity $\mathrm{diam}_c(A) > 0$ whenever $\alpha > 0$ and $\mathcal{H}^\alpha(A) > 0$
(line 762). -/
theorem semimetricDiam_pos_of_semimetricHausdorffMeasure_pos {c : X → X → ℝ} {α : ℝ}
    (hα_pos : 0 < α) {A : Set X} (hH_pos : 0 < semimetricHausdorffMeasure c α A) :
    0 < semimetricDiam c A := by
  by_contra hnot; have hd0 : semimetricDiam c A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hle : semimetricHausdorffMeasure c α A ≤ 0 := by
    change (⨆ (δ : ℝ≥0∞) (_ : 0 < δ), semimetricHausdorffPremeasure c α δ) A ≤ 0
    simp only [OuterMeasure.iSup_apply]; refine iSup₂_le fun δ _ ↦ ?_
    rw [semimetricHausdorffPremeasure_apply]
    let t : ℕ → Set X := fun n ↦ if n = 0 then A else ∅
    refine (iInf₂_le_of_le t (fun x hx ↦ mem_iUnion.mpr ⟨0, by simpa [t] using hx⟩)
      (iInf_le_of_le (fun n ↦ by dsimp [t]; split_ifs <;> simp [hd0]) le_rfl)).trans ?_
    rw [tsum_eq_single 0 fun n hn ↦ by simp [t, hn]]
    by_cases hne : A.Nonempty <;> simp [t, hne, hd0, ENNReal.zero_rpow_of_pos hα_pos]
  exact (hH_pos.trans_le hle).false

end OpenHausdorffHelpers

section OpenHausdorffAttractor

variable {X : Type*} {c : X → X → ℝ} (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c)
  {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
  (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
  (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
  (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1)
include hc hnorm hsim hK hα_pos hα_sum

/-- Equality $\mathcal{H}^\alpha_{o;\infty}(K) = \mathcal{H}^\alpha_o(K)$ on the attractor $K$
when $\alpha > 0$ and $\sum_{j=1}^\ell r_j^\alpha = 1$ (Lemma 5.2(i)). -/
theorem semimetricOpenHausdorffMeasure_attractor_eq_premeasure_top :
    semimetricOpenHausdorffPremeasure c α ⊤ (K : Set X) =
      semimetricOpenHausdorffMeasure c α (K : Set X) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let L := semimetricOpenHausdorffPremeasure c α ⊤ (K : Set X)
  have hL_lt : L < ⊤ := semimetricOpenHausdorffPremeasure_top_attractor_lt_top hc hnorm hα_pos
  refine le_antisymm (openPremeasure_top_le_measure c α (K : Set X)) ?_
  change (⨆ (δ : ℝ≥0∞) (_ : 0 < δ), semimetricOpenHausdorffPremeasure c α δ) (K : Set X) ≤ L
  simp only [OuterMeasure.iSup_apply]; refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ENNReal.ofReal δ₀ ≤ δ := by
    by_cases htop : δ = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' htop, by simp [ENNReal.ofReal_toReal htop]⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let M : ℝ≥0∞ := L + ε
  have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr ⟨hL_lt, ENNReal.coe_lt_top⟩
  have hpre_lt : semimetricOpenHausdorffPremeasure c α ⊤ (K : Set X) < M :=
    ENNReal.lt_add_right hL_lt.ne (ENNReal.coe_pos.mpr hε).ne'
  rw [semimetricOpenHausdorffPremeasure_apply] at hpre_lt
  obtain ⟨U, hU_open, hU_cov, hU_sum⟩ := by simpa [iInf_lt_iff] using hpre_lt
  have hM_pow_lt : M ^ α⁻¹ < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hα_pos.le) hM_lt.ne
  let D : ℝ := (M ^ α⁻¹).toReal
  have hU_diam : ∀ i : ℕ, semimetricDiam c (U i) ≤ ENNReal.ofReal D := fun i ↦ by
    rw [ENNReal.ofReal_toReal hM_pow_lt.ne]; by_cases hne : (U i).Nonempty
    · have h1 := le_tsum (fun j ↦ ⨆ _ : (U j).Nonempty, semimetricDiam c (U j) ^ α) i
      have hpow_le : semimetricDiam c (U i) ^ α ≤ M := by simpa [hne] using h1.trans hU_sum.le
      exact (ENNReal.rpow_rpow_inv hα_pos.ne' _).symm.le.trans
        (ENNReal.rpow_le_rpow hpow_le (inv_nonneg.mpr hα_pos.le))
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have htend : Tendsto (fun n : ℕ ↦ maxRatio r ^ n * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (maxRatio_pos hsim.ratio_pos).le
      (maxRatio_lt_one hsim.ratio_lt_one)).mul_const D
  obtain ⟨n, hn_lt⟩ := (htend.eventually (Iio_mem_nhds hδ₀_pos)).exists
  have hcov : (K : Set X) ⊆ ⋃ i : ℕ, ⋃ w ∈ (Finset.univ : Finset (Fin n → Fin ℓ)),
      wordMap f (List.ofFn w) '' U i := fun x hx ↦ by
    obtain ⟨w, y, hyK, rfl⟩ := mem_iUnion.mp (attractor_subset_iUnion_ofFn hK n hx)
    obtain ⟨i, hyU⟩ := mem_iUnion.mp (hU_cov hyK)
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨w, Finset.mem_univ w, mem_image_of_mem _ hyU⟩⟩
  refine ((measure_mono hcov).trans (measure_iUnion_le _)).trans ((tsum_le_tsum fun i ↦ ?_).trans
    hU_sum.le)
  refine ((measure_biUnion_finset_le Finset.univ _).trans (Finset.sum_le_sum fun w _ ↦
    openPremeasure_wordMap_le hc hsim hα_pos.le (List.ofFn w) (hU_open i) ?_)).trans ?_
  · rw [semimetricDiam_wordMap_of_similitude hsim]
    have hw_le : wordProd r (List.ofFn w) ≤ maxRatio r ^ n := by
      simpa using wordProd_le_pow_maxRatio (fun j ↦ (hsim.ratio_pos j).le) (List.ofFn w)
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hw_le) (hU_diam i)).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (maxRatio_pos hsim.ratio_pos).le n)]
    exact (ENNReal.ofReal_le_ofReal hn_lt.le).trans hδ₀_le
  · rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
      (Real.rpow_pos_of_pos (wordProd_pos hsim.ratio_pos _) α).le]
    simp_rw [← wordProd_rpow hsim.ratio_pos α, sum_wordProd_ofFn_eq_one hα_sum n]; simp

/-- Finiteness $\mathcal{H}^\alpha_o(K) < \infty$ on the attractor $K$ (Lemma 5.2(i)). -/
theorem semimetricOpenHausdorffMeasure_attractor_lt_top :
    semimetricOpenHausdorffMeasure c α (K : Set X) < ⊤ :=
  (semimetricOpenHausdorffMeasure_attractor_eq_premeasure_top hc hnorm hsim hK hα_pos hα_sum) ▸
    semimetricOpenHausdorffPremeasure_top_attractor_lt_top hc hnorm hα_pos

/-- For every $\mathcal{H}^\alpha_o$-Carathéodory-measurable subset $B \subseteq K$,
$\mathcal{H}^\alpha_{o;\infty}(B) = \mathcal{H}^\alpha_o(B)$ (Lemma 5.2(ii)). -/
theorem semimetricOpenHausdorffPremeasure_top_eq_of_isCaratheodory {B : Set X}
    (hBK : B ⊆ (K : Set X)) (hB : (semimetricOpenHausdorffMeasure c α).IsCaratheodory B) :
    semimetricOpenHausdorffPremeasure c α ⊤ B = semimetricOpenHausdorffMeasure c α B := by
  let pre := semimetricOpenHausdorffPremeasure c α ⊤; let μ := semimetricOpenHausdorffMeasure c α
  refine le_antisymm (openPremeasure_top_le_measure c α B) ?_; by_contra! hlt
  have hK_eq : μ (K : Set X) = μ B + μ ((K : Set X) \ B) := by
    simpa [inter_eq_self_of_subset_right hBK] using hB (K : Set X)
  have hK_lt := semimetricOpenHausdorffMeasure_attractor_lt_top hc hnorm hsim hK hα_pos hα_sum
  have hpre_ne : pre ((K : Set X) \ B) ≠ ⊤ :=
    ((openPremeasure_top_le_measure c α _).trans_lt ((le_add_self.trans_eq hK_eq.symm).trans_lt
      hK_lt)).ne
  have hsum_lt := ENNReal.add_lt_add_of_lt_of_le hpre_ne hlt (openPremeasure_top_le_measure c α _)
  have hK_le : μ (K : Set X) ≤ pre B + pre ((K : Set X) \ B) := by
    change semimetricOpenHausdorffMeasure c α (K : Set X) ≤ _
    rw [← semimetricOpenHausdorffMeasure_attractor_eq_premeasure_top hc hnorm hsim hK hα_pos
      hα_sum]
    exact (measure_mono (union_sdiff_cancel hBK).symm.subset).trans (measure_union_le B _)
  exact (hK_le.trans_lt hsum_lt).ne hK_eq

/-- Borel-measurable specialization of
`semimetricOpenHausdorffPremeasure_top_eq_of_isCaratheodory` (Lemma 5.2(ii)). -/
theorem semimetricOpenHausdorffPremeasure_top_eq_of_measurableSet {B : Set X}
    (hBK : B ⊆ (K : Set X)) (hB : @MeasurableSet X (@borel X (semimetricTopology c)) B) :
    semimetricOpenHausdorffPremeasure c α ⊤ B = semimetricOpenHausdorffMeasure c α B :=
  semimetricOpenHausdorffPremeasure_top_eq_of_isCaratheodory hc hnorm hsim hK hα_pos hα_sum hBK
    (borel_le_caratheodory_semimetricOpenHausdorff hc α B hB)

/-- For incomparable finite words $\sigma, \tau$, $\mathcal{H}^\alpha_o(f_\sigma(K) \cap
f_\tau(K)) = 0$ (Lemma 5.2(iii)). -/
theorem semimetricOpenHausdorffMeasure_wordMap_inter_eq_zero {σ τ : List (Fin ℓ)}
    (hinc : WordsIncomparable σ τ) :
    semimetricOpenHausdorffMeasure c α
      (wordMap f σ '' (K : Set X) ∩ wordMap f τ '' (K : Set X)) = 0 := by
  let μ := semimetricOpenHausdorffMeasure c α
  have hA_cara : ∀ k : Fin ℓ, μ.IsCaratheodory (f k '' (K : Set X)) := fun k ↦ by
    have hm := measurableSet_wordMap_compact hc hsim K [k]; rw [wordMap_singleton] at hm
    exact borel_le_caratheodory_semimetricOpenHausdorff hc α _ hm
  have hsum_A : (∑ k : Fin ℓ, μ (f k '' (K : Set X))) = μ (K : Set X) := by
    have hμ_A :
        ∀ k, μ (f k '' (K : Set X)) = ENNReal.ofReal (r k ^ α) * μ (K : Set X) := fun k ↦ by
      rw [← wordMap_singleton f k,
        semimetricOpenHausdorffMeasure_wordMap_eq hc hsim hα_pos.le [k], wordProd_singleton]
    simp_rw [hμ_A, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (Real.rpow_pos_of_pos (hsim.ratio_pos k) α).le,
      hα_sum, ENNReal.ofReal_one, one_mul]
  have hμK_lt := semimetricOpenHausdorffMeasure_attractor_lt_top hc hnorm hsim hK hα_pos hα_sum
  have hgen : ∀ {i j : Fin ℓ}, i ≠ j → μ (f i '' (K : Set X) ∩ f j '' (K : Set X)) = 0 := by
    intro i j hij; classical
    let A : Fin ℓ → Set X := fun k ↦ f k '' (K : Set X)
    let R : Finset (Fin ℓ) := (Finset.univ.erase j).erase i
    have hcov : (K : Set X) ⊆ (A i ∪ (A j \ A i)) ∪ ⋃ k ∈ R, A k := fun x hx ↦ by
      by_cases hxi : x ∈ A i
      · exact Or.inl (Or.inl hxi)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp (hK ▸ hx); by_cases hkj : k = j
        · exact Or.inl (Or.inr ⟨hkj ▸ hk, hxi⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨fun h ↦ hxi (h ▸ hk),
            Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩⟩, hk⟩)
    have hle_K : μ (K : Set X) ≤ μ (A i) + μ (A j \ A i) + ∑ k ∈ R, μ (A k) :=
      (measure_mono hcov).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) (measure_biUnion_finset_le R A)))
    have hcar : μ (A j) = μ (A j ∩ A i) + μ (A j \ A i) := by
      dsimp only [A]; exact hA_cara i (f j '' (K : Set X))
    have hadd_eq :
        (μ (A i) + μ (A j \ A i) + ∑ k ∈ R, μ (A k)) + μ (A j ∩ A i) = μ (K : Set X) := by
      calc (μ (A i) + μ (A j \ A i) + ∑ k ∈ R, μ (A k)) + μ (A j ∩ A i)
          = μ (A j) + (μ (A i) + ∑ k ∈ R, μ (A k)) := by rw [hcar]; ac_rfl
        _ = μ (K : Set X) := by
          rw [Finset.add_sum_erase (f := fun k ↦ μ (A k)) _
              (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
            Finset.add_sum_erase (f := fun k ↦ μ (A k)) _ (Finset.mem_univ j), hsum_A]
    rw [inter_comm]; by_contra hne0
    exact ((ENNReal.add_lt_add_left hμK_lt.ne (pos_iff_ne_zero.mpr hne0)).trans_le
      ((add_le_add_left hle_K (μ (A j ∩ A i))).trans_eq hadd_eq)).ne (add_zero _)
  obtain ⟨w, i, j, hij, ⟨σ', rfl⟩, ⟨τ', rfl⟩⟩ := exists_common_prefix_of_wordsIncomparable hinc
  have hsub : ∀ a u, wordMap f (w ++ [a] ++ u) '' (K : Set X) ⊆
      wordMap f w '' (f a '' (K : Set X)) := fun a u ↦ by
    rw [List.append_assoc, wordMap_append, image_comp, wordMap_append, image_comp,
      wordMap_singleton]
    exact image_mono (image_mono (wordMap_image_subset_attractor hK u))
  refine nonpos_iff_eq_zero.mp
    ((measure_mono (inter_subset_inter (hsub i σ') (hsub j τ'))).trans ?_)
  rw [← image_inter (wordMap_bijective hc.isSemimetric hsim w).1,
    semimetricOpenHausdorffMeasure_wordMap_eq hc hsim hα_pos.le w, hgen hij, mul_zero]

end OpenHausdorffAttractor

/-! ### Set-to-set distance and Hausdorff cylinder separation -/

section SetDistAndScaling

variable {X : Type*}

/-- Extended-real set-to-set semimetric distance $\mathrm{dist}_c(A, B)$. -/
noncomputable def semimetricSetDist (c : X → X → ℝ) (A B : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, ENNReal.ofReal (c x y)

/-- Equational unfolding of `semimetricSetDist`. -/
theorem semimetricSetDist_def (c : X → X → ℝ) (A B : Set X) :
    semimetricSetDist c A B = ⨅ x ∈ A, ⨅ y ∈ B, ENNReal.ofReal (c x y) := by rfl

/-- Set distance from the empty set on the left is $\infty$. -/
@[simp] theorem semimetricSetDist_empty_left (c : X → X → ℝ) (B : Set X) :
    semimetricSetDist c ∅ B = ⊤ := by simp [semimetricSetDist_def]

/-- Set distance to the empty set on the right is $\infty$. -/
@[simp] theorem semimetricSetDist_empty_right (c : X → X → ℝ) (A : Set X) :
    semimetricSetDist c A ∅ = ⊤ := by simp [semimetricSetDist_def]

/-- Lower-bound characterization of `semimetricSetDist`. -/
theorem le_semimetricSetDist_iff {c : X → X → ℝ} {A B : Set X} {d : ℝ≥0∞} :
    d ≤ semimetricSetDist c A B ↔ ∀ x ∈ A, ∀ y ∈ B, d ≤ ENNReal.ofReal (c x y) := by
  simp [semimetricSetDist_def]

/-- Pointwise upper bound $\mathrm{dist}_c(A, B) \le \mathrm{ofReal}(c(x, y))$. -/
theorem semimetricSetDist_le_of_mem {c : X → X → ℝ} {A B : Set X} {x y : X} (hx : x ∈ A)
    (hy : y ∈ B) : semimetricSetDist c A B ≤ ENNReal.ofReal (c x y) :=
  (le_semimetricSetDist_iff.mp le_rfl) x hx y hy

/-- Symmetry of `semimetricSetDist` when $c$ is symmetric. -/
theorem semimetricSetDist_comm {c : X → X → ℝ} (hcomm : ∀ x y, c x y = c y x) (A B : Set X) :
    semimetricSetDist c A B = semimetricSetDist c B A :=
  le_antisymm
    (le_semimetricSetDist_iff.mpr fun y hy x hx ↦ hcomm y x ▸ semimetricSetDist_le_of_mem hx hy)
    (le_semimetricSetDist_iff.mpr fun x hx y hy ↦ hcomm x y ▸ semimetricSetDist_le_of_mem hy hx)

/-- Antitonicity of `semimetricSetDist` under set inclusion. -/
theorem semimetricSetDist_anti {c : X → X → ℝ} {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ ⊆ A₂)
    (hB : B₁ ⊆ B₂) : semimetricSetDist c A₂ B₂ ≤ semimetricSetDist c A₁ B₁ :=
  le_semimetricSetDist_iff.mpr fun _ hx _ hy ↦ semimetricSetDist_le_of_mem (hA hx) (hB hy)

/-- Finiteness of `semimetricSetDist c A B` when both $A$ and $B$ are nonempty. -/
theorem semimetricSetDist_lt_top_of_nonempty {c : X → X → ℝ} {A B : Set X} (hA : A.Nonempty)
    (hB : B.Nonempty) : semimetricSetDist c A B < ⊤ := by
  obtain ⟨x, hx⟩ := hA; obtain ⟨y, hy⟩ := hB
  exact (semimetricSetDist_le_of_mem hx hy).trans_lt ENNReal.ofReal_lt_top

/-- Scaling of `semimetricSetDist` under any similitude $g : X \to X$ with factor $r_0 > 0$. -/
theorem semimetricSetDist_image_of_similitude {c : X → X → ℝ} {g : X → X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hg : ∀ x y : X, c (g x) (g y) = r₀ * c x y) (A B : Set X) :
    semimetricSetDist c (g '' A) (g '' B) = ENNReal.ofReal r₀ * semimetricSetDist c A B := by
  have hr₀_ne0 : ENNReal.ofReal r₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀).ne'
  refine le_antisymm ?_ (le_semimetricSetDist_iff.mpr ?_)
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hr₀_ne0) (Or.inl ENNReal.ofReal_ne_top),
      le_semimetricSetDist_iff]
    intro x hx y hy
    rw [ENNReal.div_le_iff_le_mul (Or.inl hr₀_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      ← ENNReal.ofReal_mul hr₀.le, ← hg x y]
    exact semimetricSetDist_le_of_mem (mem_image_of_mem g hx) (mem_image_of_mem g hy)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [hg x y, ENNReal.ofReal_mul hr₀.le]
    exact mul_le_mul_of_nonneg_left (semimetricSetDist_le_of_mem hx hy) zero_le

/-- Scaling of `semimetricSetDist` under `wordMap f σ`. -/
theorem semimetricSetDist_wordMap_of_similitude {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (σ : List (Fin ℓ))
    (A B : Set X) :
    semimetricSetDist c (wordMap f σ '' A) (wordMap f σ '' B) =
      ENNReal.ofReal (wordProd r σ) * semimetricSetDist c A B :=
  semimetricSetDist_image_of_similitude (wordProd_pos hsim.ratio_pos σ)
    (wordMap_similitude hsim σ) A B

/-- Scaling of `hausdorffSemimetric` under any similitude $g : X \to X$ with factor $r_0 > 0$. -/
theorem hausdorffSemimetric_image_of_similitude {c : X → X → ℝ} {g : X → X} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hg : ∀ x y : X, c (g x) (g y) = r₀ * c x y) (A B : Set X) :
    hausdorffSemimetric c (g '' A) (g '' B) = r₀ * hausdorffSemimetric c A B := by
  let S : Set X → Set X → Set ℝ := fun U V ↦
    {ε : ℝ | 0 < ε ∧ (∀ x ∈ U, ∃ y ∈ V, c x y < ε) ∧ (∀ y ∈ V, ∃ x ∈ U, c y x < ε)}
  have hdir : ∀ U V ε, (∀ x' ∈ g '' U, ∃ y' ∈ g '' V, c x' y' < r₀ * ε) ↔
      ∀ x ∈ U, ∃ y ∈ V, c x y < ε := fun U V ε ↦ ⟨fun h x hx ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := h (g x) (mem_image_of_mem g hx)
    exact ⟨y, hy, lt_of_mul_lt_mul_left ((hg x y).symm.trans_lt hlt) hr₀.le⟩, by
    rintro h _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hxy⟩ := h x hx
    exact ⟨g y, mem_image_of_mem g hy, (hg x y).trans_lt (mul_lt_mul_of_pos_left hxy hr₀)⟩⟩
  have himg : S (g '' A) (g '' B) = (fun ε ↦ r₀ * ε) '' S A B := by
    ext η; refine ⟨fun ⟨hη0, hAB, hBA⟩ ↦ ⟨r₀⁻¹ * η, ⟨mul_pos (inv_pos.mpr hr₀) hη0,
      (hdir A B _).mp (by rwa [mul_inv_cancel_left₀ hr₀.ne' η]),
      (hdir B A _).mp (by rwa [mul_inv_cancel_left₀ hr₀.ne' η])⟩,
      mul_inv_cancel_left₀ hr₀.ne' η⟩, ?_⟩
    rintro ⟨ε, ⟨hε0, hAB, hBA⟩, rfl⟩
    exact ⟨mul_pos hr₀ hε0, (hdir A B ε).mpr hAB, (hdir B A ε).mpr hBA⟩
  rw [hausdorffSemimetric_def, hausdorffSemimetric_def]
  change sInf (S (g '' A) (g '' B)) = r₀ * sInf (S A B); rw [himg]
  rcases (S A B).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hbdd1 : BddBelow (S A B) := ⟨0, fun _ h ↦ h.1.le⟩
    have hbdd2 : BddBelow ((fun ε ↦ r₀ * ε) '' S A B) :=
      ⟨0, by rintro _ ⟨ε, hε, rfl⟩; exact mul_nonneg hr₀.le hε.1.le⟩
    refine le_antisymm ((inv_mul_le_iff₀ hr₀).mp (le_csInf hne fun ε hε ↦ ?_))
      (le_csInf (hne.image _) ?_)
    · exact (mul_le_mul_of_nonneg_left (csInf_le hbdd2 (mem_image_of_mem _ hε))
        (inv_pos.mpr hr₀).le).trans_eq (inv_mul_cancel_left₀ hr₀.ne' ε)
    · rintro _ ⟨ε, hε, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hbdd1 hε) hr₀.le

/-- Scaling of `hausdorffSemimetric` under `wordMap f σ`. -/
theorem hausdorffSemimetric_wordMap_eq {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (σ : List (Fin ℓ))
    (A B : Set X) :
    hausdorffSemimetric c (wordMap f σ '' A) (wordMap f σ '' B) =
      wordProd r σ * hausdorffSemimetric c A B :=
  hausdorffSemimetric_image_of_similitude (wordProd_pos hsim.ratio_pos σ)
    (wordMap_similitude hsim σ) A B

/-- Inverse scaling $d_H(f_v^{-1}(A), f_v^{-1}(B)) = r_v^{-1} d_H(A, B)$ under preimages of
`wordMap f v` for a contracting surjective similitude system. -/
theorem hausdorffSemimetric_preimage_wordMap_eq {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (v : List (Fin ℓ))
    (A B : Set X) :
    hausdorffSemimetric c (wordMap f v ⁻¹' A) (wordMap f v ⁻¹' B) =
      (wordProd r v)⁻¹ * hausdorffSemimetric c A B := by
  have hsurj := wordMap_surjective hsim.surjective v
  have h1 := hausdorffSemimetric_wordMap_eq hsim v (wordMap f v ⁻¹' A) (wordMap f v ⁻¹' B)
  rw [image_preimage_eq A hsurj, image_preimage_eq B hsurj] at h1
  rw [h1, inv_mul_cancel_left₀ (wordProd_pos hsim.ratio_pos v).ne']

/-- Disjoint compact and closed subsets of a regular semimetric space have strictly positive
set-to-set semimetric distance $\mathrm{dist}_c(K, F) > 0$ (lines 721–726). -/
theorem semimetricSetDist_pos_of_isCompact_isClosed {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    {K F : Set X} (hK_cpt : @IsCompact X (semimetricTopology c) K)
    (hF_cl : @IsClosed X (semimetricTopology c) F) (hdisj : Disjoint K F) :
    0 < semimetricSetDist c K F := by
  let _ : TopologicalSpace X := semimetricTopology c; by_contra hnot_pos
  have hzero : semimetricSetDist c K F = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot_pos)
  have hseq : ∀ n : ℕ, ∃ x ∈ K, ∃ y ∈ F, c x y < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hlt : semimetricSetDist c K F < ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
      simpa [hzero] using ENNReal.ofReal_pos.mpr hpos
    rw [semimetricSetDist_def] at hlt
    obtain ⟨x, hxK, y, hyF, hxy⟩ := by simpa [iInf_lt_iff] using hlt
    exact ⟨x, hxK, y, hyF, (ENNReal.ofReal_lt_ofReal_iff hpos).mp hxy⟩
  choose x hxK y hyF hxy using hseq
  obtain ⟨z, hzK, φ, hφ_mono, hφ_tend⟩ :=
    ((isCompact_semimetricTopology_iff_isSeqCompact hc).mp hK_cpt) hxK
  rw [tendsto_semimetricTopology_iff hc] at hφ_tend
  have hyz_tend : Tendsto (fun n ↦ c (y (φ n)) z) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨η, hη, htri⟩ := hc.exists_lt hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hφ_tend.eventually (Iio_mem_nhds hη))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / η); refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.isSemimetric.nonneg _ _), hc.isSemimetric.comm]
    have hcast : (N₂ : ℝ) ≤ (φ n : ℝ) :=
      Nat.cast_le.mpr (((le_max_right N₁ N₂).trans hn).trans (hφ_mono.id_le n))
    have hgt : 1 < η * ((φ n : ℝ) + 1) := by rw [div_lt_iff₀ hη] at hN₂; nlinarith
    exact htri z (x (φ n)) (y (φ n)) (hN₁ n ((le_max_left _ _).trans hn))
      ((hxy (φ n)).trans ((inv_lt_iff_one_lt_mul₀ (by positivity)).mpr hgt))
  exact Set.disjoint_left.mp hdisj hzK
    ((isClosed_semimetricTopology_iff_seq hc).mp hF_cl (y ∘ φ) (fun n ↦ hyF (φ n)) z hyz_tend)

/-- Positivity $0 < (\mathrm{dist}_c(K, F)).\mathrm{toReal}$ for disjoint nonempty compact $K$ and
nonempty closed $F$. -/
theorem semimetricSetDist_toReal_pos_of_isCompact_isClosed {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) {K F : Set X} (hK_ne : K.Nonempty)
    (hK_cpt : @IsCompact X (semimetricTopology c) K) (hF_ne : F.Nonempty)
    (hF_cl : @IsClosed X (semimetricTopology c) F) (hdisj : Disjoint K F) :
    0 < (semimetricSetDist c K F).toReal :=
  ENNReal.toReal_pos (semimetricSetDist_pos_of_isCompact_isClosed hc hK_cpt hF_cl hdisj).ne'
    (semimetricSetDist_lt_top_of_nonempty hK_ne hF_ne).ne

end SetDistAndScaling

section CylinderSeparation

variable {X : Type*} {c : X → X → ℝ} (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c)
  {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
  (hsim : IsContractingSimilitudeSystem c f r) {K : @NonemptyCompacts X (semimetricTopology c)}
  (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
  (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1)
include hc hnorm hsim hK hα_pos hα_sum

/-- Existence of a finite open cover $U_1, \dots, U_n$ of $K$ satisfying
$\sum_{i=1}^n \mathrm{diam}(U_i)^\alpha \le (1 + r_{\min}^\alpha) \mathcal{H}^\alpha_o(K)$ when
$\mathcal{H}^\alpha_o(K) > 0$ (line 719). -/
theorem exists_finite_open_cover_attractor_openHausdorff
    (hHo_pos : 0 < semimetricOpenHausdorffMeasure c α (K : Set X)) :
    ∃ (n : ℕ) (U : Fin n → Set X), (K : Set X) ⊆ (⋃ i : Fin n, U i) ∧
      (∀ i : Fin n, @IsOpen X (semimetricTopology c) (U i)) ∧
      ∑ i : Fin n, (⨆ _ : (U i).Nonempty, semimetricDiam c (U i) ^ α) ≤
        ENNReal.ofReal (1 + minRatio r ^ α) * semimetricOpenHausdorffMeasure c α (K : Set X) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let H := semimetricOpenHausdorffMeasure c α (K : Set X)
  have hH_lt := semimetricOpenHausdorffMeasure_attractor_lt_top hc hnorm hsim hK hα_pos hα_sum
  have hmin_pow : 0 < minRatio r ^ α := Real.rpow_pos_of_pos (minRatio_pos hsim.ratio_pos) α
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + minRatio r ^ α) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hpre_lt : semimetricOpenHausdorffPremeasure c α ⊤ (K : Set X) <
      ENNReal.ofReal (1 + minRatio r ^ α) * H := by
    rw [semimetricOpenHausdorffMeasure_attractor_eq_premeasure_top hc hnorm hsim hK hα_pos hα_sum,
      mul_comm]
    simpa using ENNReal.mul_lt_mul_right hHo_pos.ne' hH_lt.ne h1_lt
  rw [semimetricOpenHausdorffPremeasure_apply] at hpre_lt
  obtain ⟨V, hV_open, hV_cov, hV_sum⟩ := by simpa [iInf_lt_iff] using hpre_lt
  obtain ⟨s, hs_cov⟩ := K.isCompact.elim_finite_subcover V hV_open hV_cov; classical
  let e := s.equivFin.symm
  refine ⟨s.card, fun i ↦ V (e i).1, fun x hx ↦ ?_, fun i ↦ hV_open (e i).1, ?_⟩
  · obtain ⟨k, hks, hxk⟩ := mem_iUnion₂.mp (hs_cov hx)
    have he : (e (s.equivFin ⟨k, hks⟩)).1 = k :=
      congrArg Subtype.val (s.equivFin.symm_apply_apply _)
    exact mem_iUnion.mpr ⟨s.equivFin ⟨k, hks⟩, by simpa [he] using hxk⟩
  · rw [show (∑ i : Fin s.card, ⨆ _ : (V (e i).1).Nonempty, semimetricDiam c (V (e i).1) ^ α) =
        ∑ k ∈ s, ⨆ _ : (V k).Nonempty, semimetricDiam c (V k) ^ α from by
      rw [← s.sum_attach]; exact e.sum_comp fun k ↦ ⨆ _ : (V k.1).Nonempty,
        semimetricDiam c (V k.1) ^ α]
    exact (sum_le_tsum s).trans hV_sum.le

/-- Explicit open-cover form of Lemma 5.3: setting
$\delta = \mathrm{dist}_c(K, (\bigcup_i U_i)^c)$ gives $\delta > 0$ and
$d_H(f_\sigma(K), f_\tau(K)) \ge \delta r_\sigma$ whenever $\sigma, \tau$ are incomparable and
$r_\tau > r_{\min} r_\sigma$. -/
theorem hausdorffSemimetric_wordMap_ge_of_open_cover
    (hHo_pos : 0 < semimetricOpenHausdorffMeasure c α (K : Set X)) {n : ℕ} {U : Fin n → Set X}
    (hU_cov : (K : Set X) ⊆ ⋃ i : Fin n, U i)
    (hU_open : ∀ i : Fin n, @IsOpen X (semimetricTopology c) (U i))
    (hU_sum : ∑ i : Fin n, (⨆ _ : (U i).Nonempty, semimetricDiam c (U i) ^ α) ≤
      ENNReal.ofReal (1 + minRatio r ^ α) * semimetricOpenHausdorffMeasure c α (K : Set X)) :
    let δ := (semimetricSetDist c (K : Set X) (⋃ i : Fin n, U i)ᶜ).toReal
    0 < δ ∧ ∀ {σ τ : List (Fin ℓ)}, WordsIncomparable σ τ →
      minRatio r * wordProd r σ < wordProd r τ →
      δ * wordProd r σ ≤
        hausdorffSemimetric c (wordMap f σ '' (K : Set X)) (wordMap f τ '' (K : Set X)) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let U_tot := ⋃ i : Fin n, U i; let H := semimetricOpenHausdorffMeasure c α (K : Set X)
  have hH_lt := semimetricOpenHausdorffMeasure_attractor_lt_top hc hnorm hsim hK hα_pos hα_sum
  have hno_sub : ∀ {σ τ : List (Fin ℓ)}, WordsIncomparable σ τ →
      minRatio r * wordProd r σ < wordProd r τ →
      ¬ (wordMap f τ '' (K : Set X) ⊆ wordMap f σ '' U_tot) := by
    intro σ τ hinc hr_gt hτ_sub
    let Aσ := wordMap f σ '' (K : Set X); let Aτ := wordMap f τ '' (K : Set X); let E := Aσ ∪ Aτ
    have hAσ_m := measurableSet_wordMap_compact hc hsim K σ
    have hAτ_m := measurableSet_wordMap_compact hc hsim K τ
    have hEK : E ⊆ (K : Set X) :=
      union_subset (wordMap_image_subset_attractor hK σ) (wordMap_image_subset_attractor hK τ)
    have hE_cov : E ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), wordMap f σ '' U i := fun x hx ↦ by
      obtain ⟨_, hy, rfl⟩ := union_subset (image_mono hU_cov) hτ_sub hx
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, mem_image_of_mem _ hyi⟩
    have hupper : semimetricOpenHausdorffMeasure c α E ≤
        ENNReal.ofReal (wordProd r σ ^ α * (1 + minRatio r ^ α)) * H := by
      rw [← semimetricOpenHausdorffPremeasure_top_eq_of_measurableSet hc hnorm hsim hK hα_pos
        hα_sum hEK (hAσ_m.union hAτ_m)]
      refine (((measure_mono hE_cov).trans (measure_biUnion_finset_le Finset.univ _)).trans
        (Finset.sum_le_sum fun i _ ↦ openPremeasure_wordMap_le hc hsim hα_pos.le σ (hU_open i)
          le_top)).trans ?_
      rw [← Finset.mul_sum]; refine (mul_le_mul_of_nonneg_left hU_sum zero_le).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (wordProd_pos hsim.ratio_pos σ)
        α).le]
    have hcara_σ := borel_le_caratheodory_semimetricOpenHausdorff hc α Aσ hAσ_m
    have h1 := hcara_σ E; rw [union_inter_cancel_left, union_sdiff_left] at h1
    have h2 := hcara_σ Aτ
    rw [inter_comm, semimetricOpenHausdorffMeasure_wordMap_inter_eq_zero hc hnorm hsim hK hα_pos
      hα_sum hinc, zero_add] at h2
    rw [h1, ← h2, semimetricOpenHausdorffMeasure_wordMap_eq hc hsim hα_pos.le σ,
      semimetricOpenHausdorffMeasure_wordMap_eq hc hsim hα_pos.le τ, ← add_mul,
      ← ENNReal.ofReal_add (Real.rpow_pos_of_pos (wordProd_pos hsim.ratio_pos σ) α).le
        (Real.rpow_pos_of_pos (wordProd_pos hsim.ratio_pos τ) α).le] at hupper
    have hrhs_pos : 0 < wordProd r σ ^ α * (1 + minRatio r ^ α) :=
      mul_pos (Real.rpow_pos_of_pos (wordProd_pos hsim.ratio_pos σ) α)
        (by linarith [Real.rpow_pos_of_pos (minRatio_pos hsim.ratio_pos) α])
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff hrhs_pos.le).mp
      ((ENNReal.mul_le_mul_iff_left hHo_pos.ne' hH_lt.ne).mp hupper)
    have hr_pow_lt : (minRatio r * wordProd r σ) ^ α < wordProd r τ ^ α :=
      Real.rpow_lt_rpow (mul_nonneg (minRatio_pos hsim.ratio_pos).le
        (wordProd_pos hsim.ratio_pos σ).le) hr_gt hα_pos
    rw [Real.mul_rpow (minRatio_pos hsim.ratio_pos).le (wordProd_pos hsim.ratio_pos σ).le]
      at hr_pow_lt
    linarith
  have hcompl_ne : U_totᶜ.Nonempty := by
    have hℓ2 : 2 ≤ ℓ := by
      by_contra! hlt2; have hℓ1 : ℓ = 1 := by have := NeZero.ne ℓ; omega
      subst hℓ1; linarith [Fin.sum_univ_one fun j : Fin 1 ↦ r j ^ α,
        Real.rpow_lt_one (hsim.ratio_pos 0).le (hsim.ratio_lt_one 0) hα_pos]
    let j₀ : Fin ℓ := ⟨0, by omega⟩; let j₁ : Fin ℓ := ⟨1, by omega⟩
    have hj_ne : j₀ ≠ j₁ := ne_of_apply_ne Fin.val (by simp [j₀, j₁])
    have hinc : WordsIncomparable [j₀] [j₁] := by simp [wordsIncomparable_iff, hj_ne, hj_ne.symm]
    have hr_gt : minRatio r * wordProd r [j₀] < wordProd r [j₁] := by
      rw [wordProd_singleton, wordProd_singleton]
      exact (mul_lt_mul_of_pos_left (hsim.ratio_lt_one j₀)
        (minRatio_pos hsim.ratio_pos)).trans_le ((mul_one _).le.trans (minRatio_le r j₁))
    by_contra hemp; rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    exact hno_sub hinc hr_gt
      (((congrArg (wordMap f [j₀] '' ·) hemp).trans
        (image_univ_of_surjective (wordMap_surjective hsim.surjective [j₀]))).symm ▸
        subset_univ _)
  let δ := (semimetricSetDist c (K : Set X) U_totᶜ).toReal
  have hδ_pos : 0 < δ :=
    semimetricSetDist_toReal_pos_of_isCompact_isClosed hc K.nonempty K.isCompact hcompl_ne
      (isOpen_iUnion hU_open).isClosed_compl (disjoint_compl_right_iff_subset.mpr hU_cov)
  have hdist_eq : semimetricSetDist c (K : Set X) U_totᶜ = ENNReal.ofReal δ :=
    (ENNReal.ofReal_toReal (semimetricSetDist_lt_top_of_nonempty K.nonempty hcompl_ne).ne).symm
  refine ⟨hδ_pos, fun {σ τ} hinc hr_gt ↦ ?_⟩; by_contra hnot
  let Kσ : NonemptyCompacts X :=
    K.map (wordMap f σ) (wordMap_continuous hc (fun j ↦ hsim.isSemimetricPhiContraction j) σ)
  let Kτ : NonemptyCompacts X :=
    K.map (wordMap f τ) (wordMap_continuous hc (fun j ↦ hsim.isSemimetricPhiContraction j) τ)
  have hrσ_pos : 0 < wordProd r σ := wordProd_pos hsim.ratio_pos σ
  have hlt' : hausdorffSemimetric c (Kσ : Set X) (Kτ : Set X) < δ * wordProd r σ :=
    lt_of_not_ge hnot
  obtain ⟨η, _, hη_lt, _, hτ_cov⟩ :=
    (hausdorffSemimetric_lt_iff hc hnorm (mul_pos hδ_pos hrσ_pos)).mp hlt'
  refine hno_sub hinc hr_gt fun y hy ↦ ?_
  obtain ⟨x, hx', hyx⟩ := hτ_cov y hy; by_contra hy_not
  obtain ⟨y₀, rfl⟩ := wordMap_surjective hsim.surjective σ y
  have hy₀_compl : y₀ ∈ U_totᶜ := fun hy₀ ↦ hy_not (mem_image_of_mem _ hy₀)
  have hdist_le : ENNReal.ofReal (wordProd r σ * δ) ≤ ENNReal.ofReal (c x (wordMap f σ y₀)) := by
    rw [ENNReal.ofReal_mul hrσ_pos.le, ← hdist_eq,
      ← semimetricSetDist_wordMap_of_similitude hsim σ]
    exact semimetricSetDist_le_of_mem hx' (mem_image_of_mem _ hy₀_compl)
  have hc_ge := (ENNReal.ofReal_le_ofReal_iff (hc.isSemimetric.nonneg _ _)).mp hdist_le
  rw [hc.isSemimetric.comm] at hyx; linarith

/-- Existential separation theorem from $\mathcal{H}^\alpha_o(K) > 0$ (Lemma 5.3). -/
theorem exists_pos_hausdorffSemimetric_wordMap_sep_of_openHausdorff_pos
    (hHo_pos : 0 < semimetricOpenHausdorffMeasure c α (K : Set X)) :
    ∃ δ > 0, ∀ {σ τ : List (Fin ℓ)}, WordsIncomparable σ τ →
      minRatio r * wordProd r σ < wordProd r τ →
      δ * wordProd r σ ≤
        hausdorffSemimetric c (wordMap f σ '' (K : Set X)) (wordMap f τ '' (K : Set X)) := by
  obtain ⟨n, U, hU_cov, hU_open, hU_sum⟩ :=
    exists_finite_open_cover_attractor_openHausdorff hc hnorm hsim hK hα_pos hα_sum hHo_pos
  obtain ⟨hδ_pos, hsep⟩ := hausdorffSemimetric_wordMap_ge_of_open_cover hc hnorm hsim hK hα_pos
    hα_sum hHo_pos hU_cov hU_open hU_sum
  exact ⟨_, hδ_pos, hsep⟩

/-- Existential Hausdorff separation theorem from $\mathcal{H}^\alpha(K) > 0$ (Lemma 5.3). -/
theorem exists_pos_hausdorffSemimetric_wordMap_sep
    (hH_pos : 0 < semimetricHausdorffMeasure c α (K : Set X)) :
    ∃ δ > 0, ∀ {σ τ : List (Fin ℓ)}, WordsIncomparable σ τ →
      minRatio r * wordProd r σ < wordProd r τ →
      δ * wordProd r σ ≤
        hausdorffSemimetric c (wordMap f σ '' (K : Set X)) (wordMap f τ '' (K : Set X)) :=
  exists_pos_hausdorffSemimetric_wordMap_sep_of_openHausdorff_pos hc hnorm hsim hK hα_pos hα_sum
    (hH_pos.trans_le
      (semimetricHausdorffMeasure_le_semimetricOpenHausdorffMeasure c α (K : Set X)))

end CylinderSeparation

/-! ### Compactness of ball closures under doubling -/

section DoublingClosureCompact

variable {X : Type*}

/-- In a complete, regular, normal, geometrically doubling semimetric space, the closure
$\overline{B_c(x, r)}$ of every semimetric ball is compact (Lemma 5.4). -/
theorem isCompact_closure_semimetricBall_of_doubling {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c) (hcomp : IsSemimetricComplete c)
    (hdoub : IsSemimetricDoubling c) (x : X) (r : ℝ) :
    @IsCompact X (semimetricTopology c)
      (@closure X (semimetricTopology c) (semimetricBall c x r)) := by
  let _ : TopologicalSpace X := semimetricTopology c; by_cases hr : 0 < r
  · let F := closure (semimetricBall c x r)
    refine (isCompact_iff_isClosed_and_isSemimetricTotallyBounded hc hcomp).mpr
      ⟨isClosed_closure, isSemimetricTotallyBounded_iff.mpr fun ε hε ↦ ?_⟩
    have hmod_lt : semimetricTriangleModulus c r 1 < ⊤ := hnorm r 1
    let R' : ℝ := (semimetricTriangleModulus c r 1).toReal + 1
    have hF_sub : F ⊆ semimetricBall c x R' := fun y hy ↦ by
      obtain ⟨u, hu_ball, hu_tend⟩ := (mem_closure_semimetricTopology_iff_seq hc).mp hy
      obtain ⟨n, hn⟩ := (hu_tend.eventually (Iio_mem_nhds zero_lt_one)).exists
      have hle := ofReal_le_semimetricTriangleModulus (hu_ball n).le hn.le
      exact lt_add_of_le_of_pos ((ENNReal.ofReal_le_iff_le_toReal hmod_lt.ne).mp hle) zero_lt_one
    obtain ⟨δ, hδ, htri⟩ := hc.exists_lt hε
    obtain ⟨N₀, hN₀⟩ := isSemimetricDoubling_iff.mp hdoub
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R' / δ) one_lt_two
    have hrad_lt : R' / (2 : ℝ) ^ k < δ := by
      rw [div_lt_iff₀ hδ] at hk; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨t, _, ht_cov⟩ := exists_ball_cover_pow_of_doubling hN₀ k x (by positivity : 0 < R')
    classical
    let t' := t.filter fun w ↦ (F ∩ semimetricBall c w δ).Nonempty
    let pick : X → X := fun w ↦ if h : (F ∩ semimetricBall c w δ).Nonempty then h.some else x
    refine ⟨t'.image pick, fun z hz ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨w, hw_mem, rfl⟩ := Finset.mem_image.mp hz
      have hne : (F ∩ semimetricBall c w δ).Nonempty := (Finset.mem_filter.mp hw_mem).2
      simpa [pick, hne] using hne.some_mem.1
    · obtain ⟨w, hwt, hwy_pow⟩ := mem_iUnion₂.mp (ht_cov (hF_sub hy))
      have hwy : y ∈ semimetricBall c w δ := semimetricBall_mono' w hrad_lt.le hwy_pow
      have hne : (F ∩ semimetricBall c w δ).Nonempty := ⟨y, hy, hwy⟩
      have hpick_mem : pick w ∈ F ∩ semimetricBall c w δ := by
        simpa [pick, hne] using hne.some_mem
      have hpick_w : c (pick w) w < δ := by rw [hc.isSemimetric.comm]; exact hpick_mem.2
      exact mem_iUnion₂.mpr ⟨pick w, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hwt,
        hne⟩), htri (pick w) w y hpick_w hwy⟩
  · have hemp : semimetricBall c x r = ∅ := by
      ext y; simp only [mem_semimetricBall_iff, mem_empty_iff_false, iff_false]
      linarith [hc.isSemimetric.nonneg x y, not_lt.mp hr]
    rw [hemp, closure_empty]; exact isCompact_empty

end DoublingClosureCompact

/-!
### Hyperspace of nonempty closed subsets
-/

section NonemptyClosedSubsets

variable {X : Type*}

/-- The hyperspace $\mathbf{C}(E)$ of nonempty $\sigma_c$-closed subsets of $E \subseteq X$. -/
structure NonemptyClosedSubsets (c : X → X → ℝ) (E : Set X) where
  /-- Underlying subset of $X$. -/
  carrier : Set X
  /-- Nonemptiness of `carrier`. -/
  nonempty : carrier.Nonempty
  /-- Inclusion of `carrier` in $E$. -/
  subset : carrier ⊆ E
  /-- Closedness of `carrier` in `Metric.semimetricTopology c`. -/
  isClosed : @IsClosed X (semimetricTopology c) carrier

/-- `SetLike` instance for `NonemptyClosedSubsets c E`. -/
instance instSetLikeNonemptyClosedSubsets (c : X → X → ℝ) (E : Set X) :
    SetLike (NonemptyClosedSubsets c E) X where
  coe := NonemptyClosedSubsets.carrier
  coe_injective := fun A B h ↦ by cases A; cases B; congr

/-- Coercion of `NonemptyClosedSubsets.mk` to `Set X`. -/
@[simp] theorem NonemptyClosedSubsets.coe_mk {c : X → X → ℝ} {E C : Set X} (hne : C.Nonempty)
    (hsub : C ⊆ E) (hcl : @IsClosed X (semimetricTopology c) C) :
    ((NonemptyClosedSubsets.mk C hne hsub hcl : NonemptyClosedSubsets c E) : Set X) = C := by rfl

/-- Extensionality for `NonemptyClosedSubsets c E`. -/
@[ext] theorem NonemptyClosedSubsets.ext {c : X → X → ℝ} {E : Set X}
    {A B : NonemptyClosedSubsets c E} (h : (A : Set X) = (B : Set X)) : A = B := SetLike.ext' h

/-- Conversion into `@NonemptyCompacts X (semimetricTopology c)` when $E$ is compact. -/
def NonemptyClosedSubsets.toNonemptyCompacts {c : X → X → ℝ} {E : Set X}
    (hE : @IsCompact X (semimetricTopology c) E) (C : NonemptyClosedSubsets c E) :
    @NonemptyCompacts X (semimetricTopology c) :=
  let _ : TopologicalSpace X := semimetricTopology c
  ⟨⟨(C : Set X), hE.of_isClosed_subset C.isClosed C.subset⟩, C.nonempty⟩

/-- Coercion of `C.toNonemptyCompacts hE` to `Set X` agrees with `(C : Set X)`. -/
@[simp] theorem NonemptyClosedSubsets.coe_toNonemptyCompacts {c : X → X → ℝ} {E : Set X}
    (hE : @IsCompact X (semimetricTopology c) E) (C : NonemptyClosedSubsets c E) :
    ((C.toNonemptyCompacts hE : @NonemptyCompacts X (semimetricTopology c)) : Set X) =
      (C : Set X) := by rfl

/-- The Hausdorff semimetric $d_H$ restricted to `NonemptyClosedSubsets c E`. -/
noncomputable def hausdorffSemimetricOnClosed (c : X → X → ℝ) (E : Set X)
    (A B : NonemptyClosedSubsets c E) : ℝ := hausdorffSemimetric c (A : Set X) (B : Set X)

/-- Unapplied equational unfolding of `hausdorffSemimetricOnClosed`. -/
theorem hausdorffSemimetricOnClosed_def (c : X → X → ℝ) (E : Set X) :
    hausdorffSemimetricOnClosed c E =
      fun A B : NonemptyClosedSubsets c E ↦ hausdorffSemimetric c (A : Set X) (B : Set X) := by
  rfl

/-- Pointwise evaluation of `hausdorffSemimetricOnClosed`. -/
@[simp] theorem hausdorffSemimetricOnClosed_apply (c : X → X → ℝ) (E : Set X)
    (A B : NonemptyClosedSubsets c E) :
    hausdorffSemimetricOnClosed c E A B = hausdorffSemimetric c (A : Set X) (B : Set X) := by rfl

/-- `hausdorffSemimetricOnClosed c E` is a regular semimetric when $c$ is regular and normal and
$E$ is compact (first part of Lemma 5.5). -/
theorem isRegularSemimetric_hausdorffSemimetricOnClosed {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c) {E : Set X}
    (hE_cpt : @IsCompact X (semimetricTopology c) E) :
    IsRegularSemimetric (hausdorffSemimetricOnClosed c E) := by
  obtain ⟨hsem, hreg⟩ := isRegularSemimetric_iff.mp (isRegularSemimetric_hausdorffSemimetric hc
    hnorm)
  refine isRegularSemimetric_iff.mpr ⟨isSemimetric_iff.mpr
    ⟨fun A B ↦ hsem.nonneg (A.toNonemptyCompacts hE_cpt) (B.toNonemptyCompacts hE_cpt),
      fun A B ↦ ?_,
      fun A B ↦ hsem.comm (A.toNonemptyCompacts hE_cpt) (B.toNonemptyCompacts hE_cpt)⟩,
    fun ε hε ↦ ?_⟩
  · change hausdorffSemimetric c (A.toNonemptyCompacts hE_cpt : Set X)
        (B.toNonemptyCompacts hE_cpt : Set X) = 0 ↔ A = B
    rw [hsem.eq_zero_iff]
    exact ⟨fun h ↦ NonemptyClosedSubsets.ext
      (congrArg (fun K : @NonemptyCompacts X (semimetricTopology c) ↦ (K : Set X)) h),
      fun h ↦ h ▸ rfl⟩
  · obtain ⟨δ, hδ, htri⟩ := hreg ε hε
    exact ⟨δ, hδ, fun A B C hAB hBC ↦ htri (A.toNonemptyCompacts hE_cpt)
      (B.toNonemptyCompacts hE_cpt) (C.toNonemptyCompacts hE_cpt) hAB hBC⟩

/-- Total boundedness of $(\mathbf{C}(E), d_H)$ when $c$ is regular and $E$ is compact
(second part of Lemma 5.5). -/
theorem isSemimetricTotallyBounded_hausdorffSemimetricOnClosed {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) {E : Set X} (hE_cpt : @IsCompact X (semimetricTopology c) E) :
    IsSemimetricTotallyBounded (hausdorffSemimetricOnClosed c E) Set.univ := by
  let _ : TopologicalSpace X := semimetricTopology c
  have _ : T2Space X := t2Space_semimetricTopology hc
  refine isSemimetricTotallyBounded_iff.mpr fun ε' hε' ↦ ?_
  let ε : ℝ := ε' / 2; have hε : 0 < ε := half_pos hε'
  obtain ⟨δ₀, hδ₀, hball_sub⟩ := exists_semimetricBall_subset_semimetricInterior hc hε
  obtain ⟨s, hsE, hs_fin, hs_int⟩ := hE_cpt.elim_finite_subcover_image
    (fun x _ ↦ isOpen_semimetricInterior hc (semimetricBall c x ε)) fun x hx ↦
      mem_iUnion₂.mpr ⟨x, hx, hball_sub x (mem_semimetricBall_self hc.isSemimetric x hδ₀)⟩
  let S : Finset X := hs_fin.toFinset
  have hS_cov : E ⊆ ⋃ x ∈ S, semimetricBall c x ε := fun y hy ↦ by
    obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.mp (hs_int hy)
    exact mem_iUnion₂.mpr ⟨x, hs_fin.mem_toFinset.mpr hxs, semimetricInterior_subset c _ hxy⟩
  classical
  let P : Finset (Finset X) := S.powerset.filter fun T ↦ T.Nonempty
  let toClosed : {T : Finset X // T ∈ P} → NonemptyClosedSubsets c E := fun T ↦
    have hmem := Finset.mem_filter.mp T.2
    ⟨(T.1 : Set X), Finset.coe_nonempty.mpr hmem.2,
      fun z hz ↦ hsE (hs_fin.mem_toFinset.mp (Finset.mem_powerset.mp hmem.1
        (Finset.mem_coe.mp hz))), T.1.finite_toSet.isClosed⟩
  refine ⟨P.attach.image toClosed, fun _ _ ↦ mem_univ _, fun C _ ↦ ?_⟩
  let A_fin : Finset X := S.filter fun x ↦ ∃ y ∈ (C : Set X), c x y < ε
  have hA_ne : A_fin.Nonempty := by
    obtain ⟨y₀, hy₀C⟩ := C.nonempty
    obtain ⟨x₀, hx₀S, hx₀y₀⟩ := mem_iUnion₂.mp (hS_cov (C.subset hy₀C))
    exact ⟨x₀, Finset.mem_filter.mpr ⟨hx₀S, y₀, hy₀C, hx₀y₀⟩⟩
  let A_p : {T : Finset X // T ∈ P} :=
    ⟨A_fin, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ S), hA_ne⟩⟩
  refine mem_iUnion₂.mpr ⟨toClosed A_p, Finset.mem_image_of_mem _ (Finset.mem_attach P A_p), ?_⟩
  rw [mem_semimetricBall_iff, hausdorffSemimetricOnClosed_apply]
  have hle : hausdorffSemimetric c (toClosed A_p : Set X) (C : Set X) ≤ ε :=
    hausdorffSemimetric_le_of_witness hε
      (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) fun y hyC ↦ by
        obtain ⟨x, hxS, hxy⟩ := mem_iUnion₂.mp (hS_cov (C.subset hyC))
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxS, y, hyC, hxy⟩),
          by rw [hc.isSemimetric.comm]; exact hxy⟩
  linarith [show ε < ε' by dsimp [ε]; linarith]

/-- For every nonempty compact subset $E \subseteq X$ of a regular normal semimetric space
$(X, c)$, the hyperspace $(\mathbf{C}(E), d_H)$ of nonempty closed subsets of $E$ is nonempty,
regular, and totally bounded (Lemma 5.5). -/
theorem nonemptyClosedSubsets_regular_and_totallyBounded {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c) {E : Set X}
    (hE_ne : E.Nonempty) (hE_cpt : @IsCompact X (semimetricTopology c) E) :
    (Set.univ : Set (NonemptyClosedSubsets c E)).Nonempty ∧
      IsRegularSemimetric (hausdorffSemimetricOnClosed c E) ∧
      IsSemimetricTotallyBounded (hausdorffSemimetricOnClosed c E) Set.univ := by
  let _ : TopologicalSpace X := semimetricTopology c
  have _ : T2Space X := t2Space_semimetricTopology hc
  obtain ⟨x₀, hx₀⟩ := hE_ne
  exact ⟨⟨⟨{x₀}, singleton_nonempty x₀, singleton_subset_iff.mpr hx₀, isClosed_singleton⟩,
      mem_univ _⟩,
    isRegularSemimetric_hausdorffSemimetricOnClosed hc hnorm hE_cpt,
    isSemimetricTotallyBounded_hausdorffSemimetricOnClosed hc hE_cpt⟩

end NonemptyClosedSubsets

end Papers.arxiv_2608_16817
