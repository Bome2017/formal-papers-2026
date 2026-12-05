module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2607_20135.PeriodicTowers

/-!
# Clopen Tower Decompositions on the Full Shift

Escape bounds for shifted marker sets relative to periodic tower coverings, Kakutani–Rokhlin
return-time tower constructions, and the main clopen tower decomposition for $(M_0, \eta)$-
invariant probability measures on the full shift $X = \{0, 1\}^{\mathbb{Z}}$ (`ℤ → Bool`),
following Alon Dogon and Thomas Vidick, *Polynomial Hilbert-Schmidt stability of the lamplighter
group*, `arXiv:2607.20135v1`.

## Main declarations

* `measure_shift_marker_diff_le`: escape bound $O(t^4 \eta + t^3 \delta + \upsilon)$ on
  $\mu(L^{k_1} Z \setminus L^{k_2} \Xi_{\mathrm{aper}})$ for $k_1, k_2 \in F_{2t}$.
* `krReturnBase`, `isClopenTower_krReturnBase`, `disjoint_towerSet_krReturnBase`,
  `biUnion_towerSet_krReturnBase`: Kakutani–Rokhlin return-time bases $W_j$ partitioning
  $\bigcup_{k = 0}^{2t} L^k W$ into clopen towers of heights $t + 1 \le j \le 2t + 1$.
* `exists_tower_decomposition`: partition of $2^{\mathbb{Z}} \setminus e$ into pairwise disjoint
  $M_0$-defined clopen towers satisfying the height-versus-closedness dichotomy and singleton
  projection lower bound, with $\mu(e) = O(t^6 (\upsilon + \delta + \eta))$.

## Source correspondence

* `arXiv:2607.20135v1`, Section 6.2.2 (`\label{lem:complement-bound}`):
  `measure_shift_marker_diff_le`.
* `arXiv:2607.20135v1`, Section 6.2.3 (`\label{sec:mtot}`):
  `krReturnBase`, `isClopenTower_krReturnBase`, `biUnion_towerSet_krReturnBase`.
* `arXiv:2607.20135v1`, Section 4.2 & Section 6.3 (`\label{prop:decomp}`):
  `exists_tower_decomposition`.
-/

@[expose] public section

namespace Papers.arxiv_2607_20135

open Function MeasureTheory Set TopologicalSpace

/-! ### 1. Escape bound for shifted marker sets -/

private lemma zpow_add_image' (a b : ℤ) (s : Set (ℤ → Bool)) :
    (cantorShift ^ (a + b)) '' s = (cantorShift ^ a) '' ((cantorShift ^ b) '' s) := by
  rw [zpow_add]; ext x; simp [Homeomorph.mul_apply]

private lemma abs_measureReal_inter_sub_le_symmDiff {μ : Measure (ℤ → Bool)} [IsFiniteMeasure μ]
    {C A B : Set (ℤ → Bool)} (hC : MeasurableSet C) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    |μ.real (C ∩ A) - μ.real (C ∩ B)| ≤ μ.real (symmDiff A B) := by
  have hCA : μ.real (C ∩ A) = μ.real (C ∩ (A ∩ B)) + μ.real (C ∩ (A \ B)) := by
    conv_lhs => rw [show C ∩ A = (C ∩ (A ∩ B)) ∪ (C ∩ (A \ B)) by ext x; simp; tauto]
    exact measureReal_union (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right
        (disjoint_of_subset_left inter_subset_right disjoint_sdiff_self_right)))
      (hC.inter (hA.diff hB))
  have hCB : μ.real (C ∩ B) = μ.real (C ∩ (A ∩ B)) + μ.real (C ∩ (B \ A)) := by
    conv_lhs => rw [show C ∩ B = (C ∩ (A ∩ B)) ∪ (C ∩ (B \ A)) by ext x; simp; tauto]
    exact measureReal_union (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right
        (disjoint_of_subset_left inter_subset_left disjoint_sdiff_self_right)))
      (hC.inter (hB.diff hA))
  have hsd := measureReal_symmDiff_eq (μ := μ) hA hB
  have h1 : μ.real (C ∩ (A \ B)) ≤ μ.real (A \ B) := measureReal_mono inter_subset_right
  have h2 : μ.real (C ∩ (B \ A)) ≤ μ.real (B \ A) := measureReal_mono inter_subset_right
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := C ∩ (A \ B)),
    measureReal_nonneg (μ := μ) (s := C ∩ (B \ A))]

private lemma sum_measureReal_symmDiff_image_zpow_le
    {M k₁ k₂ : ℕ} {η : ℝ} {μ : Measure (ℤ → Bool)}
    (hμ : IsApproxInvariantMeasure cantorShift M η μ) {s : ℤ}
    (hs : s.natAbs + max k₁ k₂ ≤ M) {ι : Type*} [Fintype ι]
    {u v : ι → Set (ℤ → Bool)} (hu_def : ∀ i, IsWindowDefined k₁ (u i))
    (hv_def : ∀ i, IsWindowDefined k₂ (v i))
    (hu_disj : Pairwise fun i₁ i₂ ↦ Disjoint (u i₁) (u i₂))
    (hv_disj : Pairwise fun i₁ i₂ ↦ Disjoint (v i₁) (v i₂)) :
    ∑ i : ι, μ.real (symmDiff ((cantorShift ^ s) '' u i) ((cantorShift ^ s) '' v i)) ≤
      (∑ i : ι, μ.real (symmDiff (u i) (v i))) + 2 * (s.natAbs : ℝ) * η := by
  have : IsProbabilityMeasure μ := hμ.1
  let D₁ : ι → Set (ℤ → Bool) := fun i ↦ u i \ v i
  let D₂ : ι → Set (ℤ → Bool) := fun i ↦ v i \ u i
  have hD₁_def : ∀ i, IsWindowDefined (max k₁ k₂) (D₁ i) := fun i ↦
    ((hu_def i).mono (le_max_left k₁ k₂)).sdiff ((hv_def i).mono (le_max_right k₁ k₂))
  have hD₂_def : ∀ i, IsWindowDefined (max k₁ k₂) (D₂ i) := fun i ↦
    ((hv_def i).mono (le_max_right k₁ k₂)).sdiff ((hu_def i).mono (le_max_left k₁ k₂))
  have htv₁ := hμ.sum_abs_measureReal_zpow_sub_le hs hD₁_def
    fun _ _ hne ↦ (hu_disj hne).mono sdiff_subset sdiff_subset
  have htv₂ := hμ.sum_abs_measureReal_zpow_sub_le hs hD₂_def
    fun _ _ hne ↦ (hv_disj hne).mono sdiff_subset sdiff_subset
  have hpt : ∀ i : ι,
      μ.real (symmDiff ((cantorShift ^ s) '' u i) ((cantorShift ^ s) '' v i)) ≤
        μ.real (symmDiff (u i) (v i)) + |μ.real ((cantorShift ^ s) '' D₁ i) - μ.real (D₁ i)| +
          |μ.real ((cantorShift ^ s) '' D₂ i) - μ.real (D₂ i)| := fun i ↦ by
    have hsd_img : symmDiff ((cantorShift ^ s) '' u i) ((cantorShift ^ s) '' v i) =
        ((cantorShift ^ s) '' D₁ i) ∪ ((cantorShift ^ s) '' D₂ i) := by
      rw [symmDiff_def, ← image_sdiff (cantorShift ^ s).injective,
        ← image_sdiff (cantorShift ^ s).injective]
    have hm1 : μ.real (symmDiff ((cantorShift ^ s) '' u i) ((cantorShift ^ s) '' v i)) =
        μ.real ((cantorShift ^ s) '' D₁ i) + μ.real ((cantorShift ^ s) '' D₂ i) := by
      rw [hsd_img]
      exact measureReal_union
        ((Set.disjoint_image_iff (cantorShift ^ s).injective).mpr disjoint_sdiff_sdiff)
        (((hD₂_def i).image_cantorShift_zpow s).measurableSet)
    have hm2 := measureReal_symmDiff_eq (μ := μ) (hu_def i).measurableSet (hv_def i).measurableSet
    linarith [le_abs_self (μ.real ((cantorShift ^ s) '' D₁ i) - μ.real (D₁ i)),
      le_abs_self (μ.real ((cantorShift ^ s) '' D₂ i) - μ.real (D₂ i))]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum; linarith

private lemma sum_measureReal_inter_shift_level_of_height_le
    {M R_per t K j : ℕ} {η δ : ℝ} {μ : Measure (ℤ → Bool)} (ht : 1 ≤ t) (hδ : 0 ≤ δ)
    (hμ : IsApproxInvariantMeasure cantorShift M η μ)
    (hM : R_per + 16 * t ≤ M) (hj1 : 1 ≤ j) (hjt : j ≤ 6 * t + 1)
    {b : Fin K → Set (ℤ → Bool)} {h : Fin K → ℕ}
    (htow_disj : Pairwise fun r₁ r₂ : Fin K ↦
      Disjoint (towerSet cantorShift (b r₁) (h r₁)) (towerSet cantorShift (b r₂) (h r₂)))
    (hb_closed : ∀ r : Fin K, IsDeltaClosedTower cantorShift μ δ (b r) (h r))
    (hb_def : ∀ r : Fin K, IsWindowDefined R_per (b r))
    {Z : Set (ℤ → Bool)} (hZ_meas : MeasurableSet Z)
    (hZ_disj : ∀ r : Fin K, Disjoint Z (towerSet cantorShift (b r) (h r)))
    {k : ℤ} (hk : k ∈ symmWindow (4 * t)) :
    ∑ r : {r : Fin K // h r = j}, ∑ i : Fin j,
      μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' b r.1)) ≤
        140 * (t : ℝ) ^ 2 * δ * μ.real (⋃ r : {r : Fin K // h r = j}, b r.1) +
          1484 * (t : ℝ) ^ 3 * η := by
  have : IsProbabilityMeasure μ := hμ.1
  have hη : 0 ≤ η := hμ.nonneg
  let Ij := {r : Fin K // h r = j}
  let bj : Ij → Set (ℤ → Bool) := fun r ↦ b r.1
  let Bj : Set (ℤ → Bool) := ⋃ r : Ij, bj r
  have hbj_disj : Pairwise fun r₁ r₂ : Ij ↦ Disjoint (bj r₁) (bj r₂) := by
    intro r₁ r₂ hne
    have hsub : ∀ r : Ij, bj r ⊆ towerSet cantorShift (b r.1) (h r.1) := fun r x hx ↦
      mem_towerSet_iff.mpr ⟨⟨0, by rw [r.2]; exact hj1⟩, ⟨x, hx, by simp⟩⟩
    exact (htow_disj fun heq ↦ hne (Subtype.ext heq)).mono (hsub r₁) (hsub r₂)
  have hclosed_sum : (1 - δ) * μ.real Bj ≤
      ∑ r : Ij, μ.real (((cantorShift ^ (j : ℤ)) '' bj r) ∩ bj r) := by
    rw [measureReal_iUnion_fintype hbj_disj fun r ↦ (hb_def r.1).measurableSet, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ by
      have hc := isDeltaClosedTower_iff.mp (hb_closed r.1); rwa [r.2] at hc
  have hi_bound : ∀ i : Fin j,
      ∑ r : Ij, μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' bj r)) ≤
        20 * (t : ℝ) * δ * μ.real Bj + 212 * (t : ℝ) ^ 2 * η := fun i ↦ by
    let si : ℤ := ((i.1 : ℤ) - k) % (j : ℤ)
    let qi : ℤ := ((i.1 : ℤ) - k) / (j : ℤ)
    have hsi_nn : 0 ≤ si := Int.emod_nonneg _ (by omega)
    have hsi_lt : si < (j : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hdiv_eq : (i.1 : ℤ) - k = si + (j : ℤ) * qi :=
      (Int.emod_add_mul_ediv ((i.1 : ℤ) - k) (j : ℤ)).symm
    have hjqi_abs : ((j : ℤ) * qi).natAbs ≤ 10 * t := by
      have := mem_symmWindow_iff.mp hk; have := i.2
      rw [← mem_symmWindow_iff_natAbs_le, mem_symmWindow_iff]; omega
    have hqi_abs : qi.natAbs ≤ 10 * t := by
      have hmul : j * qi.natAbs = ((j : ℤ) * qi).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have := Nat.le_mul_of_pos_left qi.natAbs hj1; omega
    have hsd1 := hμ.sum_measureReal_symmDiff_zpow_mul_le (fun r : Ij ↦ hb_def r.1) hbj_disj
      hclosed_sum (m := qi) (by omega)
    have hquad_qi : 2 * ((qi.natAbs : ℝ) * δ * μ.real Bj +
        ((j : ℤ).natAbs : ℝ) * (qi.natAbs : ℝ) ^ 2 * η) ≤
        20 * (t : ℝ) * δ * μ.real Bj + 200 * (t : ℝ) ^ 2 * η := by
      rw [Int.natAbs_natCast]
      have hqR : (qi.natAbs : ℝ) ≤ 10 * (t : ℝ) := by exact_mod_cast hqi_abs
      have hjqR : (j : ℝ) * (qi.natAbs : ℝ) ≤ 10 * (t : ℝ) := by
        have hmul : j * qi.natAbs ≤ 10 * t := by
          rwa [Int.natAbs_mul, Int.natAbs_natCast] at hjqi_abs
        exact_mod_cast hmul
      have h1 : (qi.natAbs : ℝ) * δ * μ.real Bj ≤ 10 * (t : ℝ) * δ * μ.real Bj :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqR hδ) measureReal_nonneg
      have h2 : (j : ℝ) * (qi.natAbs : ℝ) ^ 2 ≤ 100 * (t : ℝ) ^ 2 := by
        calc (j : ℝ) * (qi.natAbs : ℝ) ^ 2
            = ((j : ℝ) * (qi.natAbs : ℝ)) * (qi.natAbs : ℝ) := by ring
          _ ≤ (10 * (t : ℝ)) * (10 * (t : ℝ)) :=
              mul_le_mul hjqR hqR (Nat.cast_nonneg _) (by positivity)
          _ = 100 * (t : ℝ) ^ 2 := by ring
      nlinarith
    have hsd2 := sum_measureReal_symmDiff_image_zpow_le hμ (s := si)
      (k₁ := R_per + ((j : ℤ) * qi).natAbs) (k₂ := R_per)
      (by have : si.natAbs ≤ 6 * t := by omega
          have := max_eq_left (Nat.le_add_right R_per ((j : ℤ) * qi).natAbs); omega)
      (fun r : Ij ↦ (hb_def r.1).image_cantorShift_zpow ((j : ℤ) * qi)) (fun r : Ij ↦ hb_def r.1)
      (fun _ _ hne ↦ (Set.disjoint_image_iff (cantorShift ^ ((j : ℤ) * qi)).injective).mpr
        (hbj_disj hne)) hbj_disj
    have hpt : ∀ r : Ij, μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' bj r)) ≤
        μ.real (symmDiff ((cantorShift ^ si) '' ((cantorShift ^ ((j : ℤ) * qi)) '' bj r))
          ((cantorShift ^ si) '' bj r)) := fun r ↦ by
      have hshift_eq : (cantorShift ^ ((i.1 : ℤ) - k)) '' bj r =
          (cantorShift ^ si) '' ((cantorShift ^ ((j : ℤ) * qi)) '' bj r) := by
        rw [hdiv_eq, zpow_add_image']
      have hdisj_si : Z ∩ ((cantorShift ^ si) '' bj r) = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]
        exact (hZ_disj r.1).mono_right fun _ hx ↦
          mem_towerSet_iff.mpr ⟨⟨si.toNat, by rw [r.2]; omega⟩, by rwa [Int.toNat_of_nonneg hsi_nn]⟩
      have hdiff := abs_measureReal_inter_sub_le_symmDiff (μ := μ) hZ_meas
        (((hb_def r.1).image_cantorShift_zpow ((i.1 : ℤ) - k)).measurableSet)
        (((hb_def r.1).image_cantorShift_zpow si).measurableSet)
      change |μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' bj r)) -
        μ.real (Z ∩ ((cantorShift ^ si) '' bj r))| ≤
        μ.real (symmDiff ((cantorShift ^ ((i.1 : ℤ) - k)) '' bj r)
          ((cantorShift ^ si) '' bj r)) at hdiff
      rw [hdisj_si, measureReal_empty, sub_zero, abs_of_nonneg measureReal_nonneg] at hdiff
      exact hdiff.trans_eq (by rw [hshift_eq])
    have hsum_pt := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hpt r
    have hsi_R : (si.natAbs : ℝ) ≤ 6 * (t : ℝ) :=
      by exact_mod_cast (show si.natAbs ≤ 6 * t by omega)
    have ht_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith
    nlinarith [hsd1.trans hquad_qi]
  rw [Finset.sum_comm]
  calc ∑ i : Fin j, ∑ r : Ij, μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' bj r))
      ≤ ∑ _i : Fin j, (20 * (t : ℝ) * δ * μ.real Bj + 212 * (t : ℝ) ^ 2 * η) :=
        Finset.sum_le_sum fun i _ ↦ hi_bound i
    _ = (j : ℝ) * (20 * (t : ℝ) * δ * μ.real Bj + 212 * (t : ℝ) ^ 2 * η) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ (7 * (t : ℝ)) * (20 * (t : ℝ) * δ * μ.real Bj + 212 * (t : ℝ) ^ 2 * η) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ 7 * t by omega))
          (by have : 0 ≤ μ.real Bj := measureReal_nonneg; positivity)
    _ = 140 * (t : ℝ) ^ 2 * δ * μ.real Bj + 1484 * (t : ℝ) ^ 3 * η := by ring

/-- Escape bound for shifted marker sets: there exists a universal constant
$C_{\mathrm{comp}} > 0$ such that for any $(M, \eta)$-invariant probability measure $\mu$,
any pairwise disjoint family of $\delta$-closed periodic clopen towers $(b_r, h_r)$ of height
$1 \le h_r \le 6t + 1$ with $R_{\mathrm{per}}$-defined bases, error set $E$ with
$\mu(E) \le \upsilon$, complement
$\Xi_{\mathrm{aper}} = (E \cup \bigcup_r \mathrm{Tow}(b_r, h_r))^c$,
and marker $Z \subseteq \Xi_{\mathrm{aper}}$ satisfying the locality conditions
$R_Z + 6t \le M$, $R_{\mathrm{aper}} + 2t \le M$, and $R_{\mathrm{per}} + 16t + 1 \le M$, one has
$\mu(L^{k_1} Z \setminus L^{k_2} \Xi_{\mathrm{aper}}) \le
C_{\mathrm{comp}} (t^4 \eta + t^3 \delta + \upsilon)$ for all $k_1, k_2 \in F_{2t}$. -/
theorem measure_shift_marker_diff_le :
    ∃ C_comp : ℝ, 0 < C_comp ∧
      ∀ {M R_per R_aper R_Z t K : ℕ} {υ δ η : ℝ},
        1 ≤ t → 0 ≤ υ → 0 ≤ δ →
        ∀ {μ : Measure (ℤ → Bool)}, IsApproxInvariantMeasure cantorShift M η μ →
        ∀ {E : Set (ℤ → Bool)}, μ.real E ≤ υ →
        ∀ {b : Fin K → Set (ℤ → Bool)} {h : Fin K → ℕ},
          Pairwise (fun r₁ r₂ : Fin K ↦
            Disjoint (towerSet cantorShift (b r₁) (h r₁))
              (towerSet cantorShift (b r₂) (h r₂))) →
          (∀ r : Fin K, 1 ≤ h r ∧ h r ≤ 6 * t + 1) →
          (∀ r : Fin K, IsClopenTower cantorShift (b r) (h r)) →
          (∀ r : Fin K, IsDeltaClosedTower cantorShift μ δ (b r) (h r)) →
          (∀ r : Fin K, IsWindowDefined R_per (b r)) →
          let Ξ_aper := (E ∪ ⋃ r : Fin K, towerSet cantorShift (b r) (h r))ᶜ
          IsWindowDefined R_aper Ξ_aper →
          ∀ {Z : Set (ℤ → Bool)}, Z ⊆ Ξ_aper → IsWindowDefined R_Z Z →
            R_Z + 6 * t ≤ M → R_aper + 2 * t ≤ M → R_per + 16 * t + 1 ≤ M →
            ∀ {k₁ k₂ : ℤ}, k₁ ∈ symmWindow (2 * t) → k₂ ∈ symmWindow (2 * t) →
              μ.real (((cantorShift ^ k₁) '' Z) \ ((cantorShift ^ k₂) '' Ξ_aper)) ≤
                C_comp * ((t : ℝ) ^ 4 * η + (t : ℝ) ^ 3 * δ + υ) := by
  refine ⟨10400, by positivity, ?_⟩
  intro M R_per R_aper R_Z t K υ δ η ht hυ hδ μ hμ E hE b h htow_disj hh_bounds hb_tow
    hb_closed hb_def Ξ_aper hΞ_def Z hZ_sub hZ_def hMZ hMaper hMper k₁ k₂ hk₁ hk₂
  classical
  have : IsProbabilityMeasure μ := hμ.1
  have hη : 0 ≤ η := hμ.nonneg
  let k : ℤ := k₁ - k₂
  have hk_mem : k ∈ symmWindow (4 * t) := by
    have := mem_symmWindow_iff.mp hk₁; have := mem_symmWindow_iff.mp hk₂
    rw [mem_symmWindow_iff]; omega
  have hk_abs : k.natAbs ≤ 4 * t := mem_symmWindow_iff_natAbs_le.mp hk_mem
  have hk₂_abs : k₂.natAbs ≤ 2 * t := mem_symmWindow_iff_natAbs_le.mp hk₂
  have hstep1 : μ.real (((cantorShift ^ k₁) '' Z) \ ((cantorShift ^ k₂) '' Ξ_aper)) ≤
      μ.real (((cantorShift ^ k) '' Z) \ Ξ_aper) + 2 * (t : ℝ) * η := by
    have himg : ((cantorShift ^ k₁) '' Z) \ ((cantorShift ^ k₂) '' Ξ_aper) =
        (cantorShift ^ k₂) '' (((cantorShift ^ k) '' Z) \ Ξ_aper) := by
      rw [image_sdiff (cantorShift ^ k₂).injective, ← zpow_add_image']
      exact congrArg (fun r : ℤ ↦ ((cantorShift ^ r) '' Z) \ _) (by dsimp [k]; ring : k₁ = k₂ + k)
    have hs_def : IsWindowDefined (max (R_Z + 4 * t) R_aper) (((cantorShift ^ k) '' Z) \ Ξ_aper) :=
      (((hZ_def.image_cantorShift_zpow k).mono (by omega)).mono (le_max_left _ _)).sdiff
        (hΞ_def.mono (le_max_right _ _))
    have htv := hμ.abs_measureReal_zpow_sub_le (q := k₂) (by omega) hs_def
    have hk₂R : (k₂.natAbs : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hk₂_abs
    rw [himg]
    nlinarith [le_abs_self (μ.real ((cantorShift ^ k₂) '' (((cantorShift ^ k) '' Z) \ Ξ_aper)) -
      μ.real (((cantorShift ^ k) '' Z) \ Ξ_aper))]
  have hcov_diff : μ.real (((cantorShift ^ k) '' Z) \ Ξ_aper) ≤
      μ.real E + ∑ r : Fin K, ∑ i : Fin (h r),
        μ.real (((cantorShift ^ k) '' Z) ∩ ((cantorShift ^ (i.1 : ℤ)) '' b r)) := by
    have hsub : ((cantorShift ^ k) '' Z) \ Ξ_aper ⊆
        E ∪ ⋃ p : (r : Fin K) × Fin (h r),
          ((cantorShift ^ k) '' Z) ∩ ((cantorShift ^ (p.2.1 : ℤ)) '' b p.1) := by
      intro x ⟨hxZ, hxnot⟩
      rcases not_notMem.mp hxnot with hxE | hxT
      · exact Or.inl hxE
      · obtain ⟨r, hr⟩ := mem_iUnion.mp hxT
        obtain ⟨i, hi⟩ := mem_towerSet_iff.mp hr
        exact Or.inr (mem_iUnion.mpr ⟨⟨r, i⟩, hxZ, hi⟩)
    calc μ.real (((cantorShift ^ k) '' Z) \ Ξ_aper)
        ≤ μ.real E + ∑ p : (r : Fin K) × Fin (h r),
            μ.real (((cantorShift ^ k) '' Z) ∩ ((cantorShift ^ (p.2.1 : ℤ)) '' b p.1)) :=
          (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
            (add_le_add_right (measureReal_iUnion_fintype_le _) _))
      _ = μ.real E + ∑ r : Fin K, ∑ i : Fin (h r),
            μ.real (((cantorShift ^ k) '' Z) ∩ ((cantorShift ^ (i.1 : ℤ)) '' b r)) := by
          rw [Fintype.sum_sigma]
  have hstep2 : ∑ r : Fin K, ∑ i : Fin (h r),
      μ.real (((cantorShift ^ k) '' Z) ∩ ((cantorShift ^ (i.1 : ℤ)) '' b r)) ≤
      (∑ r : Fin K, ∑ i : Fin (h r),
        μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' b r))) + 4 * (t : ℝ) * η := by
    let C : (r : Fin K) × Fin (h r) → Set (ℤ → Bool) := fun p ↦
      Z ∩ ((cantorShift ^ ((p.2.1 : ℤ) - k)) '' b p.1)
    have hC_img : ∀ p : (r : Fin K) × Fin (h r), (cantorShift ^ k) '' C p =
        ((cantorShift ^ k) '' Z) ∩ ((cantorShift ^ (p.2.1 : ℤ)) '' b p.1) := fun p ↦ by
      dsimp only [C]
      rw [image_inter (cantorShift ^ k).injective, ← zpow_add_image', add_sub_cancel]
    have hC_disj : Pairwise fun p₁ p₂ : (r : Fin K) × Fin (h r) ↦ Disjoint (C p₁) (C p₂) := by
      intro p₁ p₂ hne
      rw [← Set.disjoint_image_iff (cantorShift ^ k).injective, hC_img, hC_img]
      by_cases hr : p₁.1 = p₂.1
      · cases p₁ with | mk r₁ i₁ => cases p₂ with | mk r₂ i₂ =>
        dsimp only at hr; subst hr
        exact ((hb_tow r₁).2 fun hi ↦ hne (congrArg (Sigma.mk r₁) hi)).mono
          inter_subset_right inter_subset_right
      · exact (htow_disj hr).mono
          (inter_subset_right.trans fun _ hx ↦ mem_towerSet_iff.mpr ⟨p₁.2, hx⟩)
          (inter_subset_right.trans fun _ hx ↦ mem_towerSet_iff.mpr ⟨p₂.2, hx⟩)
    have hC_def : ∀ p : (r : Fin K) × Fin (h r),
        IsWindowDefined (max R_Z (R_per + 10 * t + 1)) (C p) := fun p ↦ by
      have habs : ((p.2.1 : ℤ) - k).natAbs ≤ 10 * t + 1 := by
        have := p.2.2; have := (hh_bounds p.1).2; have := mem_symmWindow_iff.mp hk_mem
        rw [← mem_symmWindow_iff_natAbs_le, mem_symmWindow_iff]; omega
      exact (hZ_def.mono (le_max_left _ _)).inter (((hb_def p.1).image_cantorShift_zpow _).mono
        (by have := le_max_right R_Z (R_per + 10 * t + 1); omega))
    have htv := hμ.sum_abs_measureReal_zpow_sub_le (q := k) (by omega) hC_def hC_disj
    have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
      (by linarith [le_abs_self (μ.real ((cantorShift ^ k) '' C p) - μ.real (C p))] :
        μ.real ((cantorShift ^ k) '' C p) ≤
          μ.real (C p) + |μ.real ((cantorShift ^ k) '' C p) - μ.real (C p)|)
    rw [Finset.sum_add_distrib] at hs
    have hsum_le : ∑ p : (r : Fin K) × Fin (h r), μ.real ((cantorShift ^ k) '' C p) ≤
        (∑ p : (r : Fin K) × Fin (h r), μ.real (C p)) + (k.natAbs : ℝ) * η := by linarith
    simp only [hC_img, C] at hsum_le; rw [Fintype.sum_sigma, Fintype.sum_sigma] at hsum_le
    have hkR : (k.natAbs : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast hk_abs
    nlinarith
  have hZ_disj_tow : ∀ r : Fin K, Disjoint Z (towerSet cantorShift (b r) (h r)) := fun r ↦
    disjoint_left.mpr fun _ hxZ hxt ↦ (hZ_sub hxZ) (Or.inr (mem_iUnion.mpr ⟨r, hxt⟩))
  have hstep3 : ∑ r : Fin K, ∑ i : Fin (h r),
      μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' b r)) ≤
      140 * (t : ℝ) ^ 3 * δ + 10388 * (t : ℝ) ^ 4 * η := by
    let J := Finset.Icc 1 (6 * t + 1)
    let term : Fin K → ℝ := fun r ↦
      ∑ i : Fin (h r), μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' b r))
    have hpart : ∑ r : Fin K, term r = ∑ j ∈ J, ∑ r : {r : Fin K // h r = j}, term r.1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := h) (fun r _ ↦ Finset.mem_Icc.mpr (hh_bounds r))]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_subtype (Finset.univ.filter fun r ↦ h r = j)
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) term
    have hj_bound : ∀ j ∈ J, ∑ r : {r : Fin K // h r = j}, term r.1 ≤
        140 * (t : ℝ) ^ 2 * δ * μ.real (⋃ r : {r : Fin K // h r = j}, b r.1) +
          1484 * (t : ℝ) ^ 3 * η := fun j hj ↦ by
      obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
      have heq : ∑ r : {r : Fin K // h r = j}, term r.1 = ∑ r : {r : Fin K // h r = j},
          ∑ i : Fin j, μ.real (Z ∩ ((cantorShift ^ ((i.1 : ℤ) - k)) '' b r.1)) :=
        Finset.sum_congr rfl fun ⟨_, hr⟩ _ ↦ by subst hr; rfl
      rw [heq]
      exact sum_measureReal_inter_shift_level_of_height_le ht hδ hμ (by omega) hj1 hjt
        htow_disj hb_closed hb_def hZ_def.measurableSet hZ_disj_tow hk_mem
    have hBj_sum : ∑ j ∈ J, μ.real (⋃ r : {r : Fin K // h r = j}, b r.1) ≤ 1 := by
      have hdisj_J : (↑J : Set ℕ).PairwiseDisjoint
          (fun j ↦ ⋃ r : {r : Fin K // h r = j}, b r.1) := by
        intro j₁ _ j₂ _ hne
        change Disjoint (⋃ r : {r : Fin K // h r = j₁}, b r.1)
          (⋃ r : {r : Fin K // h r = j₂}, b r.1)
        rw [disjoint_iUnion_left]; intro r₁; rw [disjoint_iUnion_right]; intro r₂
        have hr_ne : r₁.1 ≠ r₂.1 := fun heq ↦ hne (r₁.2.symm.trans (congrArg h heq |>.trans r₂.2))
        have hsub : ∀ r : Fin K, b r ⊆ towerSet cantorShift (b r) (h r) := fun r x hx ↦
          mem_towerSet_iff.mpr ⟨⟨0, (hh_bounds r).1⟩, ⟨x, hx, by simp⟩⟩
        exact (htow_disj hr_ne).mono (hsub r₁.1) (hsub r₂.1)
      exact (sum_measureReal_le_measureReal_univ
        (fun _ _ ↦ MeasurableSet.iUnion fun r ↦ (hb_def r.1).measurableSet) hdisj_J).trans_eq
        probReal_univ
    calc ∑ r : Fin K, term r
        ≤ ∑ j ∈ J, (140 * (t : ℝ) ^ 2 * δ * μ.real (⋃ r : {r : Fin K // h r = j}, b r.1) +
            1484 * (t : ℝ) ^ 3 * η) := hpart ▸ Finset.sum_le_sum hj_bound
      _ = 140 * (t : ℝ) ^ 2 * δ * (∑ j ∈ J, μ.real (⋃ r : {r : Fin K // h r = j}, b r.1)) +
            (J.card : ℝ) * (1484 * (t : ℝ) ^ 3 * η) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 140 * (t : ℝ) ^ 2 * δ * 1 + (7 * (t : ℝ)) * (1484 * (t : ℝ) ^ 3 * η) :=
          add_le_add (mul_le_mul_of_nonneg_left hBj_sum (by positivity))
            (mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show J.card ≤ 7 * t by rw [Nat.card_Icc]; omega))
              (by positivity))
      _ ≤ 140 * (t : ℝ) ^ 3 * δ + 10388 * (t : ℝ) ^ 4 * η := by
          have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          nlinarith [show (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 by nlinarith]
  have ht14 : (t : ℝ) ≤ (t : ℝ) ^ 4 := by
    have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith [(one_le_pow₀ htR : (1 : ℝ) ≤ (t : ℝ) ^ 3)]
  have htη : (t : ℝ) * η ≤ (t : ℝ) ^ 4 * η := mul_le_mul_of_nonneg_right ht14 hη
  have ht3_nn : 0 ≤ (t : ℝ) ^ 3 * δ := by positivity
  have ht4_nn : 0 ≤ (t : ℝ) ^ 4 * η := by positivity
  linarith

/-! ### 2. Kakutani–Rokhlin return-time towers, base splitting, and main decomposition -/

/-- Kakutani–Rokhlin return-time base $W_j \subseteq W$ at horizon $2t$: for $1 \le j \le 2t$,
$W_j$ consists of points $x \in W$ whose first visit to $W$ among $\{L x, \dots, L^{2t} x\}$
occurs at step $j$; for $j = 2t + 1$, $W_{2t + 1}$ consists of points $x \in W$ avoiding $W$ for
all steps $1 \le m \le 2t$. -/
def krReturnBase (W : Set (ℤ → Bool)) (t j : ℕ) : Set (ℤ → Bool) :=
  if 1 ≤ j ∧ j ≤ 2 * t then
    (W ∩ ((cantorShift ^ (j : ℤ)) ⁻¹' W)) \ ⋃ m ∈ Finset.Ico 1 j, (cantorShift ^ (m : ℤ)) ⁻¹' W
  else if j = 2 * t + 1 then
    W \ ⋃ m ∈ Finset.Icc 1 (2 * t), (cantorShift ^ (m : ℤ)) ⁻¹' W
  else ∅

lemma krReturnBase_def (W : Set (ℤ → Bool)) (t j : ℕ) :
    krReturnBase W t j =
      if 1 ≤ j ∧ j ≤ 2 * t then
        (W ∩ ((cantorShift ^ (j : ℤ)) ⁻¹' W)) \
          ⋃ m ∈ Finset.Ico 1 j, (cantorShift ^ (m : ℤ)) ⁻¹' W
      else if j = 2 * t + 1 then
        W \ ⋃ m ∈ Finset.Icc 1 (2 * t), (cantorShift ^ (m : ℤ)) ⁻¹' W
      else ∅ := rfl

lemma krReturnBase_subset (W : Set (ℤ → Bool)) (t j : ℕ) : krReturnBase W t j ⊆ W := by
  rw [krReturnBase_def]; split_ifs
  · exact sdiff_subset.trans inter_subset_left
  · exact sdiff_subset
  · exact empty_subset W

private lemma not_mem_shift_of_mem_krReturnBase {W : Set (ℤ → Bool)} {t j m : ℕ}
    {x : ℤ → Bool} (hx : x ∈ krReturnBase W t j) (hm1 : 1 ≤ m) (hmj : m < j) :
    (cantorShift ^ (m : ℤ)) x ∉ W := by
  rw [krReturnBase_def] at hx; split_ifs at hx with h1 h2
  · exact fun hmem ↦ hx.2 (mem_iUnion₂.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm1, hmj⟩, hmem⟩)
  · subst h2; exact fun hmem ↦ hx.2 (mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, hmem⟩)
  · exact hx.elim

/-- Every Kakutani–Rokhlin base `krReturnBase W t j` of an $R_W$-defined set $W$ is
$(R_W + 2t)$-defined. -/
theorem isWindowDefined_krReturnBase {R_W t : ℕ} {W : Set (ℤ → Bool)}
    (hW : IsWindowDefined R_W W) (j : ℕ) :
    IsWindowDefined (R_W + 2 * t) (krReturnBase W t j) := by
  rw [krReturnBase_def]; split_ifs with h1 h2
  · refine ((hW.mono (Nat.le_add_right _ _)).inter
      ((hW.preimage_cantorShift_zpow (j : ℤ)).mono (by rw [Int.natAbs_natCast]; omega))).sdiff
      (IsWindowDefined.biUnion fun m hm ↦ (hW.preimage_cantorShift_zpow (m : ℤ)).mono
        (by have := Finset.mem_Ico.mp hm; rw [Int.natAbs_natCast]; omega))
  · exact (hW.mono (Nat.le_add_right _ _)).sdiff (IsWindowDefined.biUnion fun m hm ↦
      (hW.preimage_cantorShift_zpow (m : ℤ)).mono
        (by have := Finset.mem_Icc.mp hm; rw [Int.natAbs_natCast]; omega))
  · exact IsWindowDefined.empty _

/-- If $W$ is $F_t$-independent, then `krReturnBase W t j = ∅` for all $j \le t$. -/
theorem krReturnBase_eq_empty_of_le {t j : ℕ} {W : Set (ℤ → Bool)}
    (hW_indep : IsWindowIndep cantorShift t W) (hj : j ≤ t) :
    krReturnBase W t j = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx; rw [krReturnBase_def] at hx
  split_ifs at hx with h1 h2
  · exact disjoint_left.mp (isWindowIndep_iff_nat.mp hW_indep j h1.1 hj) hx.1.2 ⟨x, hx.1.1, rfl⟩
  · omega
  · exact hx

/-- Each `(krReturnBase W t j, j)` ($1 \le j$) is a clopen tower whenever $W$ is clopen. -/
theorem isClopenTower_krReturnBase {t j : ℕ} {W : Set (ℤ → Bool)} (hW : IsClopen W) (hj : 1 ≤ j) :
    IsClopenTower cantorShift (krReturnBase W t j) j := by
  obtain ⟨R_W, hRW⟩ := isClopen_iff_exists_isWindowDefined.mp hW
  refine (isWindowIndep_sub_one_iff_isClopenTower hj
    (isWindowDefined_krReturnBase hRW j).isClopen).mp (isWindowIndep_iff_nat.mpr fun m hm1 hmj ↦ ?_)
  rw [disjoint_left]; rintro _ hx₂ ⟨x₁, hx₁, rfl⟩
  exact not_mem_shift_of_mem_krReturnBase hx₁ hm1 (by omega) (krReturnBase_subset W t j hx₂)

private lemma not_both_mem_krReturnBase_of_lt {W : Set (ℤ → Bool)} {t j₁ j₂ : ℕ}
    (hlt : j₁ < j₂) {x : ℤ → Bool} (hx₁ : x ∈ krReturnBase W t j₁)
    (hx₂ : x ∈ krReturnBase W t j₂) : False := by
  rw [krReturnBase_def] at hx₁; split_ifs at hx₁ with h1 h2
  · exact not_mem_shift_of_mem_krReturnBase hx₂ h1.1 hlt hx₁.1.2
  · subst h2; rw [krReturnBase_def] at hx₂; split_ifs at hx₂ <;> [omega; omega; exact hx₂]
  · exact hx₁

/-- Distinct return heights produce disjoint Kakutani–Rokhlin towers. -/
theorem disjoint_towerSet_krReturnBase (W : Set (ℤ → Bool)) (t : ℕ) {j₁ j₂ : ℕ}
    (hne : j₁ ≠ j₂) :
    Disjoint (towerSet cantorShift (krReturnBase W t j₁) j₁)
      (towerSet cantorShift (krReturnBase W t j₂) j₂) := by
  rw [towerSet_def, towerSet_def, disjoint_iUnion_left]
  intro i₁; rw [disjoint_iUnion_right]; intro i₂; rw [disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | hi_eq | hgt
  · have hx₁_eq : x₁ = (cantorShift ^ ((i₂.1 - i₁.1 : ℕ) : ℤ)) x₂ := by
      have hsub := congr_arg (cantorShift ^ (-(i₁.1 : ℤ))) heq
      rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add,
        neg_add_cancel, zpow_zero, Homeomorph.one_apply] at hsub
      exact hsub.symm.trans (congr_arg (fun m : ℤ ↦ (cantorShift ^ m) x₂) (by omega))
    exact not_mem_shift_of_mem_krReturnBase hx₂ (by omega) (by omega)
      (hx₁_eq ▸ krReturnBase_subset W t j₁ hx₁)
  · have hx_eq : x₁ = x₂ := (cantorShift ^ (i₁.1 : ℤ)).injective (hi_eq ▸ heq.symm)
    subst hx_eq
    rcases lt_or_gt_of_ne hne with hj_lt | hj_gt
    · exact not_both_mem_krReturnBase_of_lt hj_lt hx₁ hx₂
    · exact not_both_mem_krReturnBase_of_lt hj_gt hx₂ hx₁
  · have hx₂_eq : x₂ = (cantorShift ^ ((i₁.1 - i₂.1 : ℕ) : ℤ)) x₁ := by
      have hsub := congr_arg (cantorShift ^ (-(i₂.1 : ℤ))) heq
      rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add,
        neg_add_cancel, zpow_zero, Homeomorph.one_apply] at hsub
      exact hsub.trans (congr_arg (fun m : ℤ ↦ (cantorShift ^ m) x₁) (by omega))
    exact not_mem_shift_of_mem_krReturnBase hx₁ (by omega) (by omega)
      (hx₂_eq ▸ krReturnBase_subset W t j₂ hx₂)

/-- When $W$ is $F_t$-independent, the Kakutani–Rokhlin towers for $t + 1 \le j \le 2t + 1$
cover $\bigcup_{k = 0}^{2t} L^k W$ exactly. -/
theorem biUnion_towerSet_krReturnBase {t : ℕ} {W : Set (ℤ → Bool)}
    (hW_indep : IsWindowIndep cantorShift t W) :
    (⋃ j ∈ Finset.Icc (t + 1) (2 * t + 1), towerSet cantorShift (krReturnBase W t j) j) =
      ⋃ k ∈ Finset.range (2 * t + 1), (cantorShift ^ (k : ℤ)) '' W := by
  classical
  refine Subset.antisymm (iUnion₂_subset fun j hj _ hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨_, hj_le⟩ := Finset.mem_Icc.mp hj
    obtain ⟨i, hzi⟩ := mem_towerSet_iff.mp hz
    exact mem_iUnion₂.mpr ⟨i.1, Finset.mem_range.mpr (by omega),
      image_mono (krReturnBase_subset W t j) hzi⟩
  · let Kset := (Finset.range (2 * t + 1)).filter fun (k : ℕ) ↦ (cantorShift ^ (-(k : ℤ))) z ∈ W
    have hK_ne : Kset.Nonempty := by
      obtain ⟨k, hk_mem, x, hxW, rfl⟩ := mem_iUnion₂.mp hz
      refine ⟨k, Finset.mem_filter.mpr ⟨hk_mem, ?_⟩⟩
      rwa [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
    let k₀ := Kset.min' hK_ne
    have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem Kset hK_ne)
    have hk₀_le : k₀ ≤ 2 * t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem.1)
    let x := (cantorShift ^ (-(k₀ : ℤ))) z
    have hzx : (cantorShift ^ (k₀ : ℤ)) x = z := by
      dsimp only [x]
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    have hno_early : ∀ m, 1 ≤ m → m ≤ k₀ → (cantorShift ^ (m : ℤ)) x ∉ W := by
      intro m hm1 hmk hmW
      have hmem : k₀ - m ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        have heq : (cantorShift ^ (-((k₀ - m : ℕ) : ℤ))) z = (cantorShift ^ (m : ℤ)) x := by
          dsimp only [x]; rw [← Homeomorph.mul_apply, ← zpow_add]
          exact congr_arg (fun r : ℤ ↦ (cantorShift ^ r) z) (by omega)
        rwa [heq]⟩
      have := Finset.min'_le Kset (k₀ - m) hmem; omega
    let Rset := (Finset.Icc 1 (2 * t)).filter fun (m : ℕ) ↦ (cantorShift ^ (m : ℤ)) x ∈ W
    by_cases hR : Rset.Nonempty
    · let j := Rset.min' hR
      have hj_filt := Finset.mem_filter.mp (Finset.min'_mem Rset hR)
      have hj_cc := Finset.mem_Icc.mp hj_filt.1
      have hk₀_lt_j : k₀ < j := by by_contra hle; exact hno_early j hj_cc.1 (by omega) hj_filt.2
      have hx_kr : x ∈ krReturnBase W t j := by
        rw [krReturnBase_def]; split_ifs with hcond
        · refine ⟨⟨hk₀_mem.2, hj_filt.2⟩, fun hbad ↦ ?_⟩
          obtain ⟨m, hm_ico, hmW⟩ := mem_iUnion₂.mp hbad
          have hm_in : m ∈ Rset := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm_ico).1,
              by have := (Finset.mem_Ico.mp hm_ico).2; omega⟩, hmW⟩
          have := Finset.min'_le Rset m hm_in; have := (Finset.mem_Ico.mp hm_ico).2; omega
        · exact (hcond hj_cc).elim
      have hjt : t + 1 ≤ j := by
        by_contra hlt; rw [krReturnBase_eq_empty_of_le hW_indep (by omega)] at hx_kr; exact hx_kr
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjt, by omega⟩,
        mem_towerSet_iff.mpr ⟨⟨k₀, hk₀_lt_j⟩, ⟨x, hx_kr, hzx⟩⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      have hx_kr : x ∈ krReturnBase W t (2 * t + 1) := by
        rw [krReturnBase_def]; split_ifs with hcond1 hcond2
        · omega
        · refine ⟨hk₀_mem.2, fun hbad ↦ ?_⟩
          obtain ⟨m, hm_cc, hmW⟩ := mem_iUnion₂.mp hbad
          have hm_in : m ∈ Rset := Finset.mem_filter.mpr ⟨hm_cc, hmW⟩
          rw [hR] at hm_in; exact Finset.notMem_empty m hm_in
        · exact (hcond2 rfl).elim
      exact mem_iUnion₂.mpr ⟨2 * t + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        mem_towerSet_iff.mpr ⟨⟨k₀, by omega⟩, ⟨x, hx_kr, hzx⟩⟩⟩

private lemma isWindowIndep_image_zpow {t : ℕ} {Z : Set (ℤ → Bool)}
    (hZ : IsWindowIndep cantorShift t Z) (q : ℤ) :
    IsWindowIndep cantorShift t ((cantorShift ^ q) '' Z) := by
  rw [isWindowIndep_def] at hZ ⊢; intro i hi
  rw [← zpow_add_image', add_comm, zpow_add_image']
  exact (Set.disjoint_image_iff (cantorShift ^ q).injective).mpr (hZ i hi)

private lemma split_high_towers {t R_pre : ℕ} {δ : ℝ} {μ : Measure (ℤ → Bool)}
    {e : Set (ℤ → Bool)} {ι₀ : Type*} [Finite ι₀]
    {b₀ : ι₀ → Set (ℤ → Bool)} {h₀ : ι₀ → ℕ}
    (hne₀ : ∀ idx, (b₀ idx).Nonempty)
    (hh₀ : ∀ idx, 1 ≤ h₀ idx ∧ h₀ idx < 6 * t + 1)
    (htow₀ : ∀ idx, IsClopenTower cantorShift (b₀ idx) (h₀ idx))
    (hdisj₀ : Pairwise fun i₁ i₂ : ι₀ ↦
      Disjoint (towerSet cantorShift (b₀ i₁) (h₀ i₁)) (towerSet cantorShift (b₀ i₂) (h₀ i₂)))
    (he_disj₀ : ∀ idx, Disjoint e (towerSet cantorShift (b₀ idx) (h₀ idx)))
    (hcov₀ : Set.univ \ e = ⋃ idx : ι₀, towerSet cantorShift (b₀ idx) (h₀ idx))
    (hdef₀ : ∀ idx, IsWindowDefined R_pre (b₀ idx))
    (hshort₀ : ∀ idx, h₀ idx < t →
      IsDeltaClosedTower cantorShift μ δ (b₀ idx) (h₀ idx) ∧
        ∃ x₀ : symmWindow t → Bool, windowProj t '' (b₀ idx) = {x₀}) :
    ∃ (K : ℕ) (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ),
      (∀ k : Fin K, (b k).Nonempty) ∧
      (∀ k : Fin K, 1 ≤ h k ∧ h k < 6 * t + 1) ∧
      (∀ k : Fin K, IsClopenTower cantorShift (b k) (h k)) ∧
      Pairwise (fun k₁ k₂ : Fin K ↦
        Disjoint (towerSet cantorShift (b k₁) (h k₁)) (towerSet cantorShift (b k₂) (h k₂))) ∧
      (∀ k : Fin K, Disjoint e (towerSet cantorShift (b k) (h k))) ∧
      Set.univ \ e = (⋃ k : Fin K, towerSet cantorShift (b k) (h k)) ∧
      (∀ k : Fin K, IsWindowDefined (max R_pre (6 * t)) (b k)) ∧
      (∀ k : Fin K,
        (h k < t ∧ IsDeltaClosedTower cantorShift μ δ (b k) (h k)) ∨
          (t ≤ h k ∧ h k < 6 * t + 1)) ∧
      (∀ k : Fin K,
        ∃ x : symmWindow (max (h k) t) → Bool, windowProj (max (h k) t) '' (b k) = {x}) := by
  classical
  let _ : Fintype ι₀ := Fintype.ofFinite ι₀
  let Piece (idx : ι₀) : Type :=
    {u : Unit // h₀ idx < t} ⊕
      {x : symmWindow (h₀ idx) → Bool // t ≤ h₀ idx ∧ (b₀ idx ∩ windowCyl x).Nonempty}
  let baseP (idx : ι₀) : Piece idx → Set (ℤ → Bool)
    | .inl _ => b₀ idx
    | .inr x => b₀ idx ∩ windowCyl x.1
  have hbaseP_sub : ∀ idx p, baseP idx p ⊆ b₀ idx := by
    rintro idx (_ | _) <;> [exact Subset.rfl; exact inter_subset_left]
  have htow_sub : ∀ idx p,
      towerSet cantorShift (baseP idx p) (h₀ idx) ⊆ towerSet cantorShift (b₀ idx) (h₀ idx) := by
    intro idx p; rw [towerSet_def, towerSet_def]
    exact iUnion_mono fun _ ↦ image_mono (hbaseP_sub idx p)
  have hbaseP_union : ∀ idx,
      (⋃ p : Piece idx, towerSet cantorShift (baseP idx p) (h₀ idx)) =
        towerSet cantorShift (b₀ idx) (h₀ idx) := fun idx ↦ by
    refine Subset.antisymm (iUnion_subset (htow_sub idx)) fun z hz ↦ ?_
    by_cases hlt : h₀ idx < t
    · exact mem_iUnion.mpr ⟨.inl ⟨(), hlt⟩, hz⟩
    · obtain ⟨i, x, hxb, rfl⟩ := mem_towerSet_iff.mp hz
      exact mem_iUnion.mpr ⟨.inr ⟨windowProj (h₀ idx) x, not_lt.mp hlt, ⟨x, hxb, rfl⟩⟩,
        mem_towerSet_iff.mpr ⟨i, ⟨x, ⟨hxb, rfl⟩, rfl⟩⟩⟩
  let Idx := (idx : ι₀) × Piece idx
  have hdisj_Idx : Pairwise fun q₁ q₂ : Idx ↦
      Disjoint (towerSet cantorShift (baseP q₁.1 q₁.2) (h₀ q₁.1))
        (towerSet cantorShift (baseP q₂.1 q₂.2) (h₀ q₂.1)) := by
    rintro ⟨idx₁, p₁⟩ ⟨idx₂, p₂⟩ hne
    by_cases hidx : idx₁ = idx₂
    · subst hidx
      have hp12 : p₁ ≠ p₂ := fun hp ↦ hne (congrArg (Sigma.mk idx₁) hp)
      rcases p₁ with ⟨⟨⟩, hlt₁⟩ | x₁ <;> rcases p₂ with ⟨⟨⟩, _⟩ | x₂
      · exact (hp12 rfl).elim
      · exact absurd x₂.2.1 (not_le.mpr hlt₁)
      · exact absurd x₁.2.1 (not_le.mpr ‹_›)
      · rw [towerSet_def, towerSet_def, disjoint_iUnion_left]
        intro i₁; rw [disjoint_iUnion_right]; intro i₂
        by_cases hi : i₁ = i₂
        · subst hi
          refine (Set.disjoint_image_iff (cantorShift ^ (i₁.1 : ℤ)).injective).mpr ?_
          have hx_ne : x₁.1 ≠ x₂.1 := fun hx ↦ hp12 (congrArg Sum.inr (Subtype.ext hx))
          exact (disjoint_windowCyl_of_ne hx_ne).mono inter_subset_right inter_subset_right
        · exact ((htow₀ idx₁).2 hi).mono (image_mono inter_subset_left)
            (image_mono inter_subset_left)
    · exact (hdisj₀ hidx).mono (htow_sub idx₁ p₁) (htow_sub idx₂ p₂)
  let K := Fintype.card Idx
  let eqv : Fin K ≃ Idx := (Fintype.equivFin Idx).symm
  let b : Fin K → Set (ℤ → Bool) := fun k ↦ baseP (eqv k).1 (eqv k).2
  let h : Fin K → ℕ := fun k ↦ h₀ (eqv k).1
  refine ⟨K, b, h,
    fun k ↦ by dsimp only [b]; rcases (eqv k).2 with _ | x; exacts [hne₀ _, x.2.2],
    fun k ↦ hh₀ _,
    fun k ↦ ⟨by dsimp only [b]; rcases (eqv k).2 with _ | _; exacts [(htow₀ _).1,
        (htow₀ _).1.inter (isClopen_windowCyl _)],
      fun i₁ i₂ hne ↦ ((htow₀ _).2 hne).mono (image_mono (hbaseP_sub _ _))
        (image_mono (hbaseP_sub _ _))⟩,
    fun k₁ k₂ hne ↦ hdisj_Idx (eqv.injective.ne hne),
    fun k ↦ (he_disj₀ _).mono_right (htow_sub _ _),
    ?_, ?_, ?_, ?_⟩
  · rw [hcov₀]; ext z; simp only [mem_iUnion, b, h]
    refine ⟨fun ⟨idx, hz⟩ ↦ ?_, fun ⟨k, hzk⟩ ↦ ⟨(eqv k).1, htow_sub _ _ hzk⟩⟩
    obtain ⟨p, hzp⟩ := mem_iUnion.mp ((hbaseP_union idx).symm ▸ hz)
    refine ⟨eqv.symm ⟨idx, p⟩, ?_⟩
    rw [eqv.apply_symm_apply]; exact hzp
  · intro k; dsimp only [b]; rcases (eqv k).2 with _ | x
    · exact (hdef₀ _).mono (le_max_left _ _)
    · have hj_le : h₀ (eqv k).1 ≤ 6 * t := by have := (hh₀ (eqv k).1).2; omega
      exact ((hdef₀ _).mono (le_max_left _ _)).inter
        ((isWindowDefined_windowCyl _).mono (hj_le.trans (le_max_right _ _)))
  · intro k; dsimp only [b, h]; rcases (eqv k).2 with ⟨_, hlt⟩ | x
    · exact Or.inl ⟨hlt, (hshort₀ _ hlt).1⟩
    · exact Or.inr ⟨x.2.1, (hh₀ _).2⟩
  · intro k; dsimp only [b, h]; rcases (eqv k).2 with ⟨_, hlt⟩ | x
    · rw [max_eq_right_of_lt hlt]; exact (hshort₀ _ hlt).2
    · rw [max_eq_left x.2.1]
      refine ⟨x.1, Subset.antisymm
        ((image_mono inter_subset_right).trans (by rw [image_windowProj_windowCyl])) ?_⟩
      obtain ⟨z, hz⟩ := x.2.2
      rw [singleton_subset_iff]; exact ⟨z, hz, mem_windowCyl_iff.mp hz.2⟩

private lemma measureReal_krError_le {t : ℕ} (ht : 1 ≤ t) {υ δ η C_comp : ℝ}
    (hC_comp : 0 < C_comp) (hυ : 0 ≤ υ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    {μ : Measure (ℤ → Bool)} [IsProbabilityMeasure μ]
    {E Ξ_aper Z : Set (ℤ → Bool)} (hE : μ.real E ≤ υ)
    (hZ_cov : Ξ_aper ⊆ ⋃ j ∈ symmWindow t, (cantorShift ^ j) '' Z)
    (hpair : ∀ p ∈ (symmWindow t) ×ˢ (symmWindow t),
      μ.real (((cantorShift ^ p.1) '' Z) \ ((cantorShift ^ (p.1 - p.2)) '' Ξ_aper)) ≤
        C_comp * ((t : ℝ) ^ 4 * η + (t : ℝ) ^ 3 * δ + υ)) :
    let Z₀ := Z ∩ ⋂ i ∈ symmWindow t, (cantorShift ^ (-i)) '' Ξ_aper
    let W := (cantorShift ^ (-(t : ℤ))) '' Z₀
    let T_kr := ⋃ k ∈ Finset.range (2 * t + 1), (cantorShift ^ (k : ℤ)) '' W
    μ.real (E ∪ (Ξ_aper \ T_kr)) ≤ (9 * C_comp + 1) * (t : ℝ) ^ 6 * (υ + δ + η) := by
  intro Z₀ W T_kr
  let P := (symmWindow t) ×ˢ (symmWindow t)
  let esc : ℤ × ℤ → Set (ℤ → Bool) := fun p ↦
    ((cantorShift ^ p.1) '' Z) \ ((cantorShift ^ (p.1 - p.2)) '' Ξ_aper)
  have hdiff_sub : Ξ_aper \ T_kr ⊆ ⋃ p ∈ P, esc p := by
    intro x ⟨hx_aper, hx_not⟩
    obtain ⟨j, hj, z, hzZ, rfl⟩ := mem_iUnion₂.mp (hZ_cov hx_aper)
    have hz_not : z ∉ Z₀ := fun hz₀ ↦ hx_not (mem_iUnion₂.mpr
      ⟨(j + (t : ℤ)).toNat, Finset.mem_range.mpr (by have := mem_symmWindow_iff.mp hj; omega), by
        rw [← zpow_add_image']
        exact (congr_arg (fun r : ℤ ↦ _ ∈ (cantorShift ^ r) '' Z₀)
          (by have := mem_symmWindow_iff.mp hj; omega)).mp ⟨z, hz₀, rfl⟩⟩)
    have hnot_all : ¬ ∀ i ∈ symmWindow t, z ∈ (cantorShift ^ (-i)) '' Ξ_aper :=
      fun hall ↦ hz_not ⟨hzZ, mem_iInter₂.mpr hall⟩
    push Not at hnot_all; obtain ⟨i, hi, hzi⟩ := hnot_all
    refine mem_iUnion₂.mpr ⟨(j, i), Finset.mem_product.mpr ⟨hj, hi⟩, ⟨⟨z, hzZ, rfl⟩, ?_⟩⟩
    rintro ⟨y, hy, heq⟩; refine hzi ⟨y, hy, ?_⟩
    have hsub := congr_arg (cantorShift ^ (-j)) heq
    rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add,
      neg_add_cancel, zpow_zero, Homeomorph.one_apply] at hsub
    exact (congr_arg (fun r : ℤ ↦ (cantorShift ^ r) y) (by ring : -i = -j + (j - i))).trans
      hsub
  have h1 : μ.real (Ξ_aper \ T_kr) ≤
      (P.card : ℝ) * (C_comp * ((t : ℝ) ^ 4 * η + (t : ℝ) ^ 3 * δ + υ)) := by
    calc μ.real (Ξ_aper \ T_kr) ≤ μ.real (⋃ p ∈ P, esc p) :=
          measureReal_mono hdiff_sub (measure_ne_top μ _)
      _ ≤ ∑ p ∈ P, μ.real (esc p) := measureReal_biUnion_finset_le P esc
      _ ≤ ∑ _p ∈ P, C_comp * ((t : ℝ) ^ 4 * η + (t : ℝ) ^ 3 * δ + υ) := Finset.sum_le_sum hpair
      _ = (P.card : ℝ) * (C_comp * ((t : ℝ) ^ 4 * η + (t : ℝ) ^ 3 * δ + υ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (P.card : ℝ) ≤ 9 * (t : ℝ) ^ 2 := by
    have hc : P.card ≤ 9 * t ^ 2 := by
      dsimp [P]; rw [Finset.card_product, card_symmWindow]
      have h23 : 2 * t + 1 ≤ 3 * t := by omega
      exact (Nat.mul_le_mul h23 h23).trans_eq (by ring)
    exact_mod_cast hc
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht34 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 4 := pow_le_pow_right₀ htR (by omega)
  have ht4 : (1 : ℝ) ≤ (t : ℝ) ^ 4 := one_le_pow₀ htR
  have ht6 : (1 : ℝ) ≤ (t : ℝ) ^ 6 := one_le_pow₀ htR
  have hinner : (t : ℝ) ^ 4 * η + (t : ℝ) ^ 3 * δ + υ ≤ (t : ℝ) ^ 4 * (υ + δ + η) := by
    have : (t : ℝ) ^ 3 * δ ≤ (t : ℝ) ^ 4 * δ := mul_le_mul_of_nonneg_right ht34 hδ
    have : υ ≤ (t : ℝ) ^ 4 * υ := le_mul_of_one_le_left hυ ht4
    linarith
  have hdiff_meas : μ.real (Ξ_aper \ T_kr) ≤ 9 * C_comp * (t : ℝ) ^ 6 * (υ + δ + η) := by
    calc μ.real (Ξ_aper \ T_kr)
        ≤ (9 * (t : ℝ) ^ 2) * (C_comp * ((t : ℝ) ^ 4 * (υ + δ + η))) :=
          h1.trans (mul_le_mul hcard (mul_le_mul_of_nonneg_left hinner hC_comp.le)
            (by positivity) (by positivity))
      _ = 9 * C_comp * (t : ℝ) ^ 6 * (υ + δ + η) := by ring
  have hu_le : υ ≤ (t : ℝ) ^ 6 * (υ + δ + η) := by
    calc υ ≤ (t : ℝ) ^ 6 * υ := le_mul_of_one_le_left hυ ht6
      _ ≤ (t : ℝ) ^ 6 * (υ + δ + η) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc μ.real (E ∪ (Ξ_aper \ T_kr))
      ≤ υ + 9 * C_comp * (t : ℝ) ^ 6 * (υ + δ + η) :=
        (measureReal_union_le _ _).trans (add_le_add hE hdiff_meas)
    _ ≤ (9 * C_comp + 1) * (t : ℝ) ^ 6 * (υ + δ + η) := by linarith

/-- Main clopen tower decomposition for $(M_0, \eta)$-invariant probability measures on the full
shift `ℤ → Bool`: there exist universal constants $C_0 \in \mathbb{N}$ ($C_0 > 0$) and
$C_1, C_{\mathrm{err}} > 0$ such that for all $t \ge 1$ and $0 < \upsilon, \delta \le 1/2$, setting
$\ell_0 = \lceil C_1 t \log(1/\upsilon)/\delta \rceil_+$ and
$M_0 = C_0 t (t \ell_0 + t^3 + t \log^*(\ell_0 + 2))$, every $(M_0, \eta)$-invariant probability
measure $\mu$ under `cantorShift` admits an $M_0$-defined error set $e$ with
$\mu(e) \le C_{\mathrm{err}} t^6 (\upsilon + \delta + \eta)$ and a finite partition of
$2^{\mathbb{Z}} \setminus e$ into pairwise disjoint nonempty clopen towers $(b_k, h_k)$
($h_k \ge 1$) that are $M_0$-defined, satisfy the height-versus-closedness dichotomy ($h_k < t$ and
$\delta$-closed, or $t \le h_k < 6t + 1$), and have singleton $\pi_{\max(h_k, t)}$-projections. -/
theorem exists_tower_decomposition :
    ∃ (C₀ : ℕ) (C₁ C_err : ℝ), 0 < C₀ ∧ 0 < C₁ ∧ 0 < C_err ∧
      ∀ {t : ℕ}, 1 ≤ t →
        ∀ {υ δ η : ℝ}, 0 < υ → υ ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
          let ℓ₀ : ℕ := ⌈C₁ * (t : ℝ) * Real.log (1 / υ) / δ⌉₊
          let M₀ : ℕ := C₀ * t * (t * ℓ₀ + t ^ 3 + t * Nat.iteratedLog (ℓ₀ + 2))
          ∀ (μ : Measure (ℤ → Bool)),
            IsApproxInvariantMeasure cantorShift M₀ η μ →
            ∃ (e : Set (ℤ → Bool)) (K : ℕ) (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ),
              IsWindowDefined M₀ e ∧
              μ.real e ≤ C_err * (t : ℝ) ^ 6 * (υ + δ + η) ∧
              (∀ k : Fin K, (b k).Nonempty) ∧
              (∀ k : Fin K, 1 ≤ h k) ∧
              (∀ k : Fin K, IsClopenTower cantorShift (b k) (h k)) ∧
              Pairwise (fun k₁ k₂ : Fin K ↦
                Disjoint (towerSet cantorShift (b k₁) (h k₁))
                  (towerSet cantorShift (b k₂) (h k₂))) ∧
              (∀ k : Fin K, Disjoint e (towerSet cantorShift (b k) (h k))) ∧
              Set.univ \ e = (⋃ k : Fin K, towerSet cantorShift (b k) (h k)) ∧
              (∀ k : Fin K, IsTowerDefined cantorShift M₀ (b k) (h k)) ∧
              (∀ k : Fin K, IsWindowDefined M₀ (b k)) ∧
              (∀ k : Fin K, IsWindowDefined M₀ ((cantorShift ^ (h k : ℤ)) '' b k)) ∧
              (∃ R_b : ℕ, R_b + (6 * t + 2) ≤ M₀ ∧ ∀ k : Fin K, IsWindowDefined R_b (b k)) ∧
              (∀ k : Fin K,
                (h k < t ∧ IsDeltaClosedTower cantorShift μ δ (b k) (h k)) ∨
                  (t ≤ h k ∧ h k < 6 * t + 1)) ∧
              (∀ k : Fin K,
                ∃ x : symmWindow (max (h k) t) → Bool,
                  windowProj (max (h k) t) '' (b k) = {x}) := by
  obtain ⟨C₁_per, C_def, hC₁_per_pos, hC_def_pos, hPer⟩ := exists_periodic_tower_covering
  obtain ⟨C_mk, hC_mk_pos, hMarker⟩ := exists_polynomial_marker
  obtain ⟨C_comp, hC_comp_pos, hComp⟩ := measure_shift_marker_diff_le
  let C₁ : ℝ := max C₁_per 1
  let C₀ : ℕ := C_mk * (C_def + 2) + C_def + 30
  let C_err : ℝ := 9 * C_comp + 1
  refine ⟨C₀, C₁, C_err, by omega, by positivity, by positivity, ?_⟩
  intro t ht υ δ η hυ₀ hυ₁ hδ₀ hδ₁ ℓ₀ M₀ μ hμ
  classical
  have : IsProbabilityMeasure μ := hμ.1
  have hlog_pos : 0 < Real.log (1 / υ) :=
    Real.log_pos (by rw [lt_div_iff₀ hυ₀]; linarith)
  have hℓ₀_pos : 1 ≤ ℓ₀ := Nat.ceil_pos.mpr (by positivity)
  have hℓ₀_ge : C₁_per * (t : ℝ) * Real.log (1 / υ) / δ ≤ (ℓ₀ : ℝ) := by
    have hle : C₁_per ≤ C₁ := le_max_left _ _
    exact (by gcongr : C₁_per * (t : ℝ) * Real.log (1 / υ) / δ ≤
      C₁ * (t : ℝ) * Real.log (1 / υ) / δ).trans (Nat.le_ceil _)
  obtain ⟨E, K_per, b_per, h_per, hE_def, hE_lt, hper_disj, hE_per_disj, hper_cov,
    hb_per_ne, hh_per_bounds, hb_per_tow, hb_per_closed, hb_per_def, hb_per_tdef,
    hb_per_proj⟩ := hPer hυ₀ hυ₁ hδ₀ hδ₁ ht μ hℓ₀_ge
  let S : ℕ := t * ℓ₀ + t ^ 3 + t * Nat.iteratedLog (ℓ₀ + 2)
  have hS_tℓ : t * ℓ₀ ≤ S := by dsimp [S]; omega
  have hS_ge_t : t ≤ S := le_trans (Nat.le_mul_of_pos_right t hℓ₀_pos) hS_tℓ
  have hS_ge_ℓ : ℓ₀ ≤ S := le_trans (Nat.le_mul_of_pos_left ℓ₀ ht) hS_tℓ
  have hM₀_ge : ∀ a ≤ C₀, a * S ≤ M₀ := fun a ha ↦ by
    dsimp only [M₀, S]; rw [mul_comm C₀ t, mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ ha) (Nat.le_mul_of_pos_left _ ht)
  let T_per : Set (ℤ → Bool) := ⋃ r : Fin K_per, towerSet cantorShift (b_per r) (h_per r)
  let Ξ_aper : Set (ℤ → Bool) := (E ∪ T_per)ᶜ
  let R_aper : ℕ := (C_def + 1) * (t * ℓ₀)
  have hℓ_Raper : ℓ₀ ≤ R_aper := le_trans (Nat.le_mul_of_pos_left ℓ₀ ht)
    (Nat.le_mul_of_pos_left (t * ℓ₀) (by omega))
  have hRaper_S : R_aper ≤ (C_def + 1) * S := Nat.mul_le_mul_left (C_def + 1) hS_tℓ
  have hΞ_aper_def : IsWindowDefined R_aper Ξ_aper :=
    ((hE_def.mono hℓ_Raper).union (IsWindowDefined.iUnion fun r ↦
      (hb_per_tdef r).isWindowDefined_towerSet.mono
        (by rw [mul_assoc]; exact Nat.mul_le_mul_right (t * ℓ₀) (by omega)))).compl
  obtain ⟨Z, R_Z, hZ_sub, _, hZ_indep, hZ_cov, hRZ_le, hZ_def⟩ :=
    hMarker ℓ₀ t R_aper (compl_approxPeriodicSet ℓ₀ t ▸ compl_subset_compl.mpr hper_cov)
      hΞ_aper_def
  have hRZ_bound : R_Z ≤ (C_mk * (C_def + 2)) * S := by
    have hsum_le : max R_aper ℓ₀ + t ^ 3 + t * Nat.iteratedLog ℓ₀ ≤ (C_def + 2) * S := by
      rw [max_eq_left hℓ_Raper]
      have hlog_m := Nat.mul_le_mul_left t (Nat.monotone_iteratedLog (Nat.le_add_right ℓ₀ 2))
      calc R_aper + t ^ 3 + t * Nat.iteratedLog ℓ₀
          ≤ (C_def + 1) * (t * ℓ₀) + 1 * (t ^ 3 + t * Nat.iteratedLog (ℓ₀ + 2)) := by
            dsimp [R_aper]; omega
        _ ≤ (C_def + 2) * (t * ℓ₀) + (C_def + 2) * (t ^ 3 + t * Nat.iteratedLog (ℓ₀ + 2)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
        _ = (C_def + 2) * S := by dsimp [S]; ring
    exact hRZ_le.trans ((Nat.mul_le_mul_left C_mk hsum_le).trans_eq (mul_assoc _ _ _).symm)
  let Z₀ : Set (ℤ → Bool) := Z ∩ ⋂ i ∈ symmWindow t, (cantorShift ^ (-i)) '' Ξ_aper
  let W : Set (ℤ → Bool) := (cantorShift ^ (-(t : ℤ))) '' Z₀
  let T_kr : Set (ℤ → Bool) := ⋃ k ∈ Finset.range (2 * t + 1), (cantorShift ^ (k : ℤ)) '' W
  let e : Set (ℤ → Bool) := E ∪ (Ξ_aper \ T_kr)
  have hT_kr_sub : T_kr ⊆ Ξ_aper := by
    intro x hx
    obtain ⟨k, hk, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion₂.mp hx
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨y, hy, rfl⟩ := mem_iInter₂.mp hz.2 ((k : ℤ) - (t : ℤ))
      (mem_symmWindow_iff.mpr ⟨by omega, by omega⟩)
    have heq : (cantorShift ^ (k : ℤ))
        ((cantorShift ^ (-(t : ℤ))) ((cantorShift ^ (-((k : ℤ) - (t : ℤ)))) y)) = y := by
      rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add]
      have : (k : ℤ) + -(t : ℤ) + -((k : ℤ) - (t : ℤ)) = 0 := by omega
      rw [this, zpow_zero, Homeomorph.one_apply]
    rwa [heq]
  have he_meas : μ.real e ≤ C_err * (t : ℝ) ^ 6 * (υ + δ + η) :=
    measureReal_krError_le ht hC_comp_pos hυ₀.le hδ₀.le hμ.nonneg hE_lt.le hZ_cov fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact hComp ht hυ₀.le hδ₀.le hμ hE_lt.le hper_disj
        (fun r ↦ ⟨(hh_per_bounds r).1, (hh_per_bounds r).2.trans (by omega)⟩)
        hb_per_tow hb_per_closed hb_per_def hΞ_aper_def hZ_sub hZ_def
        (le_trans (by omega : R_Z + 6 * t ≤ (C_mk * (C_def + 2)) * S + 6 * S)
          (by rw [← Nat.add_mul]; exact hM₀_ge _ (by dsimp [C₀]; omega)))
        (le_trans (by omega : R_aper + 2 * t ≤ (C_def + 1) * S + 2 * S)
          (by rw [← Nat.add_mul]; exact hM₀_ge _ (by dsimp [C₀]; omega)))
        (le_trans (by omega : ℓ₀ + 16 * t + 1 ≤ 18 * S) (hM₀_ge 18 (by dsimp [C₀]; omega)))
        (symmWindow_mono (by omega) hp1)
        (by have := mem_symmWindow_iff.mp hp1; have := mem_symmWindow_iff.mp hp2
            rw [mem_symmWindow_iff]; omega)
  let R_W : ℕ := (C_mk * (C_def + 2) + C_def + 4) * S
  have hW_def : IsWindowDefined R_W W := by
    have hZ₀_def : IsWindowDefined (max R_Z (R_aper + t)) Z₀ :=
      (hZ_def.mono (le_max_left _ _)).inter (IsWindowDefined.biInter fun i hi ↦
        ((hΞ_aper_def.image_cantorShift_zpow (-i)).mono
          (by rw [Int.natAbs_neg]; have := mem_symmWindow_iff_natAbs_le.mp hi; omega)).mono
          (le_max_right _ _))
    refine (hZ₀_def.image_cantorShift_zpow (-(t : ℤ))).mono ?_
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hm1 : R_Z ≤ (C_mk * (C_def + 2) + C_def + 3) * S :=
      hRZ_bound.trans (Nat.mul_le_mul_right S (by omega))
    have hm2 : R_aper + t ≤ (C_mk * (C_def + 2) + C_def + 3) * S :=
      (by omega : R_aper + t ≤ (C_def + 1) * S + 1 * S).trans
        (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right S (by omega))
    have hm := max_le hm1 hm2
    have hadd : (C_mk * (C_def + 2) + C_def + 3) * S + 1 * S = R_W := by
      dsimp [R_W]; rw [← Nat.add_mul]
    omega
  have hT_kr_def : IsWindowDefined (R_W + 2 * t) T_kr :=
    IsWindowDefined.biUnion fun k hk ↦ (hW_def.image_cantorShift_zpow (k : ℤ)).mono
      (by rw [Int.natAbs_natCast]; have := Finset.mem_range.mp hk; omega)
  have hRW_le_M : R_W + 2 * t ≤ M₀ :=
    (by omega : R_W + 2 * t ≤ R_W + 2 * S).trans
      (by dsimp [R_W]; rw [← Nat.add_mul]; exact hM₀_ge _ (by dsimp [C₀]; omega))
  have he_def : IsWindowDefined M₀ e :=
    (hE_def.mono (hS_ge_ℓ.trans (by simpa using hM₀_ge 1 (by dsimp [C₀]; omega)))).union
      ((hΞ_aper_def.mono (hRaper_S.trans (hM₀_ge _ (by dsimp [C₀]; omega)))).sdiff
        (hT_kr_def.mono hRW_le_M))
  have hW_indep : IsWindowIndep cantorShift t W :=
    isWindowIndep_image_zpow (hZ_indep.subset inter_subset_left) (-(t : ℤ))
  let J_kr := (Finset.Icc (t + 1) (2 * t + 1)).filter fun j ↦ (krReturnBase W t j).Nonempty
  let ι₀ := Fin K_per ⊕ {j : ℕ // j ∈ J_kr}
  let b₀ : ι₀ → Set (ℤ → Bool) := Sum.elim b_per fun j ↦ krReturnBase W t j.1
  let h₀ : ι₀ → ℕ := Sum.elim h_per fun j ↦ j.1
  have hT_kr_eq : (⋃ j : {j : ℕ // j ∈ J_kr},
      towerSet cantorShift (krReturnBase W t j.1) j.1) = T_kr := by
    dsimp only [T_kr]
    rw [← biUnion_towerSet_krReturnBase hW_indep]
    ext x; simp only [mem_iUnion, Subtype.exists, J_kr, Finset.mem_filter]
    exact ⟨fun ⟨j, ⟨hj, _⟩, hx⟩ ↦ ⟨j, hj, hx⟩, fun ⟨j, hj, hx⟩ ↦
      let ⟨_, y, hy, _⟩ := mem_towerSet_iff.mp hx; ⟨j, ⟨hj, ⟨y, hy⟩⟩, hx⟩⟩
  have hcov₀ : Set.univ \ e = ⋃ idx : ι₀, towerSet cantorShift (b₀ idx) (h₀ idx) := by
    have hunion : (⋃ idx : ι₀, towerSet cantorShift (b₀ idx) (h₀ idx)) = T_per ∪ T_kr := by
      rw [iUnion_sum]; exact congrArg₂ (· ∪ ·) rfl hT_kr_eq
    rw [hunion]
    have hE_disj_Tper : Disjoint E T_per := disjoint_iUnion_right.mpr hE_per_disj
    ext x
    have h1 : x ∈ E → x ∉ T_per := fun hE ↦ disjoint_left.mp hE_disj_Tper hE
    have h2 : x ∈ T_kr → x ∉ E ∧ x ∉ T_per := fun hkr ↦ by
      have hc : x ∉ E ∪ T_per := hT_kr_sub hkr
      exact ⟨fun hE ↦ hc (Or.inl hE), fun hT ↦ hc (Or.inr hT)⟩
    simp only [mem_sdiff, mem_univ, true_and, e, Ξ_aper, mem_union, mem_compl_iff]
    tauto
  have he_disj₀ : ∀ idx : ι₀, Disjoint e (towerSet cantorShift (b₀ idx) (h₀ idx)) := fun idx ↦
    disjoint_left.mpr fun _ hxe hxt ↦
      (by rw [hcov₀]; exact mem_iUnion.mpr ⟨idx, hxt⟩ : _ ∈ Set.univ \ e).2 hxe
  let R_pre : ℕ := R_W + 2 * t
  obtain ⟨K, b, h, hne, hh_bounds, htow, hdisj, he_disj, hcov, hb_Rdef, hdich, hproj⟩ :=
    split_high_towers (t := t) (R_pre := R_pre) (δ := δ) (μ := μ) (e := e) (b₀ := b₀) (h₀ := h₀)
      (by rintro (r | j); exacts [hb_per_ne r, (Finset.mem_filter.mp j.2).2])
      (by rintro (r | j)
          · exact ⟨(hh_per_bounds r).1, (hh_per_bounds r).2.trans_lt (by omega)⟩
          · dsimp only [h₀, Sum.elim_inr]
            have := Finset.mem_Icc.mp (Finset.mem_filter.mp j.2).1; exact ⟨by omega, by omega⟩)
      (by rintro (r | j)
          · exact hb_per_tow r
          · have := Finset.mem_Icc.mp (Finset.mem_filter.mp j.2).1
            exact isClopenTower_krReturnBase hW_def.isClopen (by omega))
      (by rintro (r₁ | j₁) (r₂ | j₂) hne
          · exact hper_disj fun hr ↦ hne (congrArg Sum.inl hr)
          · exact Disjoint.mono (fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨r₁, hx⟩))
              (fun _ hx ↦ hT_kr_sub (hT_kr_eq ▸ mem_iUnion.mpr ⟨j₂, hx⟩)) disjoint_compl_right
          · exact Disjoint.mono (fun _ hx ↦ hT_kr_sub (hT_kr_eq ▸ mem_iUnion.mpr ⟨j₁, hx⟩))
              (fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨r₂, hx⟩)) disjoint_compl_left
          · exact disjoint_towerSet_krReturnBase W t
              fun hj ↦ hne (congrArg Sum.inr (Subtype.ext hj)))
      he_disj₀ hcov₀
      (by rintro (r | j)
          · refine (hb_per_def r).mono (hS_ge_ℓ.trans ?_)
            have : 1 * S ≤ R_W := Nat.mul_le_mul_right S (by omega)
            dsimp [R_pre]; omega
          · exact isWindowDefined_krReturnBase hW_def j.1)
      (by rintro (r | j) hlt
          · exact ⟨hb_per_closed r, hb_per_proj r⟩
          · have := Finset.mem_Icc.mp (Finset.mem_filter.mp j.2).1; dsimp [h₀] at hlt; omega)
  let R_b := max R_pre (6 * t)
  have hRb_le : R_b + (6 * t + 2) ≤ M₀ := by
    have h1 : R_pre ≤ (C_mk * (C_def + 2) + C_def + 6) * S :=
      (by dsimp [R_pre]; omega : R_pre ≤ R_W + 2 * S).trans
        (by dsimp [R_W]; rw [← Nat.add_mul])
    have h2 : R_b ≤ (C_mk * (C_def + 2) + C_def + 6) * S :=
      max_le h1 ((by omega : 6 * t ≤ 6 * S).trans (Nat.mul_le_mul_right S (by omega)))
    exact (by omega : R_b + (6 * t + 2) ≤ (C_mk * (C_def + 2) + C_def + 6) * S + 8 * S).trans
      (by rw [← Nat.add_mul]; exact hM₀_ge _ (by dsimp [C₀]; omega))
  refine ⟨e, K, b, h, he_def, he_meas, hne, fun k ↦ (hh_bounds k).1, htow, hdisj, he_disj, hcov,
    fun k i hi ↦ ((hb_Rdef k).image_cantorShift_zpow (i : ℤ)).mono
      (by rw [Int.natAbs_natCast]; have := (hh_bounds k).2; omega),
    fun k ↦ (hb_Rdef k).mono (by omega),
    fun k ↦ ((hb_Rdef k).image_cantorShift_zpow (h k : ℤ)).mono
      (by rw [Int.natAbs_natCast]; have := (hh_bounds k).2; omega),
    ⟨R_b, hRb_le, hb_Rdef⟩, hdich, hproj⟩

/-- Unconditional non-degenerate joint-hypothesis witness instantiating `exists_tower_decomposition`
at `t = 2`, `υ = 1 / 4`, `δ = 1 / 4`, `η = 0` on the uniform two-point orbit measure
`μ = (1 / 2) • Measure.dirac x₀ + (1 / 2) • Measure.dirac (cantorShift x₀)` for the alternating
sequence `x₀ i = decide (i % 2 = 0)`. -/
theorem witness_tower_decomposition :
    let x₀ : ℤ → Bool := fun i ↦ decide (i % 2 = 0)
    let μ : Measure (ℤ → Bool) :=
      (1 / 2 : ENNReal) • Measure.dirac x₀ + (1 / 2 : ENNReal) • Measure.dirac (cantorShift x₀)
    cantorShift x₀ ≠ x₀ ∧ cantorShift (cantorShift x₀) = x₀ ∧
      ∃ (C₀ : ℕ) (C₁ C_err : ℝ), 0 < C₀ ∧ 0 < C₁ ∧ 0 < C_err ∧
        let ℓ₀ : ℕ := ⌈C₁ * (2 : ℝ) * Real.log (1 / (1 / 4 : ℝ)) / (1 / 4 : ℝ)⌉₊
        let M₀ : ℕ := C₀ * 2 * (2 * ℓ₀ + 2 ^ 3 + 2 * Nat.iteratedLog (ℓ₀ + 2))
        IsApproxInvariantMeasure cantorShift M₀ 0 μ ∧
        ∃ (e : Set (ℤ → Bool)) (K : ℕ) (b : Fin K → Set (ℤ → Bool)) (h : Fin K → ℕ),
          IsWindowDefined M₀ e ∧
          μ.real e ≤ C_err * (2 : ℝ) ^ 6 * ((1 / 4 : ℝ) + (1 / 4 : ℝ) + 0) ∧
          (∀ k : Fin K, (b k).Nonempty) ∧
          (∀ k : Fin K, 1 ≤ h k) ∧
          (∀ k : Fin K, IsClopenTower cantorShift (b k) (h k)) ∧
          Pairwise (fun k₁ k₂ : Fin K ↦
            Disjoint (towerSet cantorShift (b k₁) (h k₁))
              (towerSet cantorShift (b k₂) (h k₂))) ∧
          (∀ k : Fin K, Disjoint e (towerSet cantorShift (b k) (h k))) ∧
          Set.univ \ e = (⋃ k : Fin K, towerSet cantorShift (b k) (h k)) ∧
          (∀ k : Fin K, IsTowerDefined cantorShift M₀ (b k) (h k)) ∧
          (∀ k : Fin K, IsWindowDefined M₀ (b k)) ∧
          (∀ k : Fin K, IsWindowDefined M₀ ((cantorShift ^ (h k : ℤ)) '' b k)) ∧
          (∃ R_b : ℕ, R_b + (6 * 2 + 2) ≤ M₀ ∧ ∀ k : Fin K, IsWindowDefined R_b (b k)) ∧
          (∀ k : Fin K,
            (h k < 2 ∧ IsDeltaClosedTower cantorShift μ (1 / 4) (b k) (h k)) ∨
              (2 ≤ h k ∧ h k < 6 * 2 + 1)) ∧
          (∀ k : Fin K,
            ∃ x : symmWindow (max (h k) 2) → Bool,
              windowProj (max (h k) 2) '' (b k) = {x}) := by
  intro x₀ μ
  have hx₀_ne : cantorShift x₀ ≠ x₀ := by
    intro h
    have h0 := congr_fun h 0
    revert h0; decide
  have hx₀_inv : cantorShift (cantorShift x₀) = x₀ := by
    ext i
    simp only [x₀, cantorShift_apply, decide_eq_decide]
    omega
  have hx₀_symm : cantorShift.symm x₀ = cantorShift x₀ :=
    cantorShift.symm_apply_eq.mpr hx₀_inv.symm
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two
  have hμ_inv : ∀ M : ℕ, IsApproxInvariantMeasure cantorShift M 0 μ := fun M ↦ by
    refine ⟨hμ_prob, ?_⟩
    have hterm : ∀ y : symmWindow M → Bool,
        μ.real (cantorShift '' windowCyl y) = μ.real (windowCyl y) := fun y ↦ by
      have himg : cantorShift '' windowCyl y = cantorShift.symm ⁻¹' windowCyl y :=
        cantorShift.image_eq_preimage_symm (windowCyl y)
      rw [himg]
      have hmeas : MeasurableSet (windowCyl y) := measurableSet_windowCyl y
      have hpre_meas : MeasurableSet (cantorShift.symm ⁻¹' windowCyl y) :=
        hmeas.preimage cantorShift.symm.continuous.measurable
      simp only [μ, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hpre_meas]
      have h1 : (cantorShift.symm ⁻¹' windowCyl y).indicator (1 : (ℤ → Bool) → ENNReal) x₀ =
          (windowCyl y).indicator (1 : (ℤ → Bool) → ENNReal) (cantorShift x₀) := by
        by_cases hx : cantorShift x₀ ∈ windowCyl y
        · rw [Set.indicator_of_mem (show x₀ ∈ cantorShift.symm ⁻¹' windowCyl y by
            simpa [Set.mem_preimage, hx₀_symm] using hx), Set.indicator_of_mem hx]; rfl
        · rw [Set.indicator_of_notMem (show x₀ ∉ cantorShift.symm ⁻¹' windowCyl y by
            simpa [Set.mem_preimage, hx₀_symm] using hx), Set.indicator_of_notMem hx]
      have h2 : (cantorShift.symm ⁻¹' windowCyl y).indicator
          (1 : (ℤ → Bool) → ENNReal) (cantorShift x₀) =
          (windowCyl y).indicator (1 : (ℤ → Bool) → ENNReal) x₀ := by
        by_cases hx : x₀ ∈ windowCyl y
        · rw [Set.indicator_of_mem (show cantorShift x₀ ∈ cantorShift.symm ⁻¹' windowCyl y by
            simpa [Set.mem_preimage] using hx), Set.indicator_of_mem hx]; rfl
        · rw [Set.indicator_of_notMem (show cantorShift x₀ ∉ cantorShift.symm ⁻¹' windowCyl y by
            simpa [Set.mem_preimage] using hx), Set.indicator_of_notMem hx]
      rw [h1, h2, add_comm]
    simp [hterm]
  obtain ⟨C₀, C₁, C_err, hC₀, hC₁, hCerr, hDecomp⟩ := exists_tower_decomposition
  refine ⟨hx₀_ne, hx₀_inv, C₀, C₁, C_err, hC₀, hC₁, hCerr, ?_⟩
  intro ℓ₀ M₀
  exact ⟨hμ_inv M₀,
    hDecomp (t := 2) (by omega) (υ := 1 / 4) (δ := 1 / 4) (η := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) μ (hμ_inv M₀)⟩

end Papers.arxiv_2607_20135
