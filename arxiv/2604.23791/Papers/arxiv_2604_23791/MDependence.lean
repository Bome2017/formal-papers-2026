module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chatchawan Panraksa, "Finite-sample
   Borel--Cantelli inequalities under mixing conditions", arXiv:2604.23791,
   https://arxiv.org/abs/2604.23791, DOI: https://doi.org/10.1016/j.spl.2026.110902. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23791.MixingPreliminaries

/-!
# Equivalence of Separated-Subcollection and Past--Future $m$-Dependence

This module formalizes Remark 2.2 (`rem:mdep`, Section 2, `sec:prelim`) of Chatchawan Panraksa,
*Finite-sample Borel--Cantelli inequalities under mixing conditions* (`arXiv:2604.23791v3`,
`manuscript.tex`):

- Separated-subcollection $m$-dependence (`IsMDependentEvents`): whenever $I, J \subseteq
  \mathbb{N}_{\ge 1}$ satisfy $\mathrm{dist}(I, J) > m$, the generated $\sigma$-algebras
  $\sigma(A_i : i \in I)$ and $\sigma(A_j : j \in J)$ are independent.
- Past--future $m$-dependence (`IsPastFutureMDependent`): for every $k \ge 1$ and $n > m$,
  $\mathcal{F}_1^k$ and $\mathcal{F}_{k+n}^\infty$ are independent.
- Full equivalence `isMDependentEvents_iff_isPastFutureMDependent` via maximal consecutive-block
  decomposition on finite subcollections followed by $\pi$--$\lambda$ extension, together with
  vanishing of the $\varphi$- and $\alpha$-mixing coefficients at lags $n > m$.

## Main declarations

- `Papers.«arxiv-2604.23791».IsMDependentEvents`,
  `Papers.«arxiv-2604.23791».IsPastFutureMDependent`,
  `Papers.«arxiv-2604.23791».isMDependentEvents_iff_isPastFutureMDependent`,
  `Papers.«arxiv-2604.23791».seqPhiMixing_eq_zero_of_isMDependent`,
  `Papers.«arxiv-2604.23791».seqAlphaMixing_eq_zero_of_isMDependent`,
  `Papers.«arxiv-2604.23791».finPhiMixing_eq_zero_of_isMDependent`,
  `Papers.«arxiv-2604.23791».finAlphaMixing_eq_zero_of_isMDependent`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2604.23791v3`), Section 2 (`sec:prelim`),
Remark 2.2 (`rem:mdep`).
-/

@[expose] public section

namespace Papers.arxiv_2604_23791

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section MDependence

variable {Ω : Type*}

private lemma indep_mono_apply {m₁ m₁' m₂ m₂' mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    (h1 : m₁ ≤ m₁') (h2 : m₂ ≤ m₂') (h : @Indep Ω m₁' m₂' mΩ P) :
    @Indep Ω m₁ m₂ mΩ P :=
  fun s t hs ht ↦ h s t (h1 s hs) (h2 t ht)

variable [mΩ : MeasurableSpace Ω]

/-- Separated-subcollection $m$-dependence (Remark 2.2, `rem:mdep`): whenever two
subsets $I, J \subseteq \mathbb{N}_{\ge 1}$ satisfy $\mathrm{dist}(I, J) > m$, the generated
$\sigma$-algebras $\sigma(A_i : i \in I)$ and $\sigma(A_j : j \in J)$ are independent. -/
def IsMDependentEvents (m : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) : Prop :=
  ∀ I J : Set ℕ, (∀ i ∈ I, 1 ≤ i) → (∀ j ∈ J, 1 ≤ j) →
    (m : ℕ∞) < indexSetDist I J → Indep (eventSigma A I) (eventSigma A J) P

/-- Past--future $m$-dependence (Remark 2.2, `rem:mdep`): for every $k \ge 1$ and
$n > m$, $\mathcal{F}_1^k$ and $\mathcal{F}_{k+n}^\infty$ are independent. -/
def IsPastFutureMDependent (m : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → m < n → Indep (pastEventSigma A 1 k) (futureEventSigma A (k + n)) P

/-- Forward direction of Remark 2.2 (`rem:mdep`): separated-subcollection $m$-dependence implies
past--future independence for all $k \ge 1$ and $n > m$. -/
theorem IsMDependentEvents.to_pastFuture {m : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    (hm : IsMDependentEvents m A P) :
    IsPastFutureMDependent m A P := by
  intro k n hk hn
  refine hm (Set.Icc 1 k) (Set.Ici (k + n))
    (fun _ hi ↦ (Set.mem_Icc.mp hi).1) (fun _ hj ↦ by simp only [Set.mem_Ici] at hj; omega) ?_
  rw [natCast_lt_indexSetDist_iff ⟨1, Set.left_mem_Icc.mpr hk⟩ ⟨k + n, Set.mem_Ici.mpr le_rfl⟩ m]
  intro i hi j hj
  have hik : i ≤ k := (Set.mem_Icc.mp hi).2
  have hknj : k + n ≤ j := Set.mem_Ici.mp hj
  rw [natAbsDiff_eq_sub_of_le (by omega)]
  omega

private lemma indep_sup_right_of_sup_left {mA mB mC : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    [@IsProbabilityMeasure Ω mΩ P] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ)
    (hAB : @Indep Ω mA mB mΩ P) (hABC : @Indep Ω (mA ⊔ mB) mC mΩ P) :
    @Indep Ω mA (mB ⊔ mC) mΩ P := by
  let R : Set (Set Ω) :=
    {E | ∃ B C : Set Ω, MeasurableSet[mB] B ∧ MeasurableSet[mC] C ∧ E = B ∩ C}
  have hpiA : IsPiSystem {E | MeasurableSet[mA] E} := fun _ h1 _ h2 _ ↦ h1.inter h2
  have hpiR : IsPiSystem R := by
    rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    refine ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hgenA : @MeasurableSpace.generateFrom Ω {E | MeasurableSet[mA] E} = mA :=
    @MeasurableSpace.generateFrom_measurableSet Ω mA
  have hgenR : @MeasurableSpace.generateFrom Ω R = mB ⊔ mC := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le fun _ ⟨B, C, hB, hC, hEq⟩ ↦ hEq ▸ ?_
      exact (le_sup_left (a := mB) (b := mC) _ hB).inter (le_sup_right (a := mB) (b := mC) _ hC)
    · refine sup_le (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
          ⟨B, Set.univ, hB, MeasurableSet.univ, by simp⟩)
        (fun C hC ↦ MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, C, MeasurableSet.univ, hC, by simp⟩)
  rw [← hgenA, ← hgenR]
  refine @IndepSets.indep Ω
    (@MeasurableSpace.generateFrom Ω {E | MeasurableSet[mA] E})
    (@MeasurableSpace.generateFrom Ω R) mΩ P _
    {E | MeasurableSet[mA] E} R
    (hgenA.symm ▸ hmA) (hgenR ▸ sup_le hmB hmC) hpiA hpiR rfl rfl ?_
  rintro A E hA ⟨B, C, hB, hC, rfl⟩
  have hAB_meas : MeasurableSet[mA ⊔ mB] (A ∩ B) :=
    (le_sup_left (a := mA) (b := mB) _ hA).inter (le_sup_right (a := mA) (b := mB) _ hB)
  have hB_meas : MeasurableSet[mA ⊔ mB] B := le_sup_right (a := mA) (b := mB) _ hB
  have h1 : P ((A ∩ B) ∩ C) = P (A ∩ B) * P C := by
    simpa using hABC (A ∩ B) C hAB_meas hC
  have h2 : P (A ∩ B) = P A * P B := by
    simpa using hAB A B hA hB
  have h3 : P (B ∩ C) = P B * P C := by
    simpa using hABC B C hB_meas hC
  simp only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure]
  rw [← Set.inter_assoc, h1, h2, mul_assoc, ← h3]

private lemma finset_indep_of_isPastFutureMDependent {m : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : ∀ k, MeasurableSet (A k))
    (hpf : IsPastFutureMDependent m A P) :
    ∀ (n : ℕ) (I J : Finset ℕ), (I ∪ J).card = n →
      (∀ i ∈ I, 1 ≤ i) → (∀ j ∈ J, 1 ≤ j) →
      (∀ i ∈ I, ∀ j ∈ J, m < natAbsDiff i j) →
      Indep (eventSigma A ↑I) (eventSigma A ↑J) P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I J hcard hI1 hJ1 hdist
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · simp [indep_bot_left]
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · simp [indep_bot_right]
    let S : Finset ℕ := I ∪ J
    have hSne : S.Nonempty := hIne.mono Finset.subset_union_left
    let M : ℕ := S.max' hSne
    have hM_mem : M ∈ S := S.max'_mem hSne
    have hM_le : ∀ x ∈ S, x ≤ M := fun x hx ↦ S.le_max' x hx
    have hsame_side (T : Finset ℕ) (hTS : T ⊆ S) (hTM : M ∈ T)
        (hnogap : ∀ u ∈ T, u < M → ∃ y ∈ T, u < y ∧ y ≤ u + m) :
        (∀ u ∈ T, u ∈ I) ∨ (∀ u ∈ T, u ∈ J) := by
      have haux : ∀ (d : ℕ) (u : ℕ), u ∈ T → M - u = d →
          (M ∈ I → u ∈ I) ∧ (M ∈ J → u ∈ J) := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro u hu hd
          rcases eq_or_lt_of_le (hM_le u (hTS hu)) with rfl | hlt
          · exact ⟨id, id⟩
          · obtain ⟨y, hyT, huy, hyum⟩ := hnogap u hu hlt
            have hyM : y ≤ M := hM_le y (hTS hyT)
            have hd_lt : M - y < d := by omega
            obtain ⟨hyI, hyJ⟩ := ihd (M - y) hd_lt y hyT rfl
            have hdist_uy : natAbsDiff u y ≤ m := by
              rw [natAbsDiff_eq_sub_of_le huy.le]; omega
            refine ⟨fun hMI ↦ ?_, fun hMJ ↦ ?_⟩
            · rcases Finset.mem_union.mp (hTS hu) with huI | huJ
              · exact huI
              · exact absurd (hdist y (hyI hMI) u huJ) (by rw [natAbsDiff_comm]; omega)
            · rcases Finset.mem_union.mp (hTS hu) with huI | huJ
              · exact absurd (hdist u huI y (hyJ hMJ)) (by omega)
              · exact huJ
      rcases Finset.mem_union.mp hM_mem with hMI | hMJ
      · exact Or.inl fun u hu ↦ (haux (M - u) u hu rfl).1 hMI
      · exact Or.inr fun u hu ↦ (haux (M - u) u hu rfl).2 hMJ
    let G : Finset ℕ := S.filter fun s ↦ s < M ∧ ∀ y ∈ S, s < y → s + m < y
    by_cases hG : G.Nonempty
    · let s : ℕ := G.max' hG
      have hs_mem : s ∈ G := G.max'_mem hG
      have hs_S : s ∈ S := (Finset.mem_filter.mp hs_mem).1
      have hs_lt_M : s < M := (Finset.mem_filter.mp hs_mem).2.1
      have hs_gap : ∀ y ∈ S, s < y → s + m < y := (Finset.mem_filter.mp hs_mem).2.2
      have hs_ge1 : 1 ≤ s := by
        rcases Finset.mem_union.mp hs_S with hsI | hsJ
        · exact hI1 s hsI
        · exact hJ1 s hsJ
      let Spast : Finset ℕ := S.filter (· ≤ s)
      let Blast : Finset ℕ := S.filter (s < ·)
      have hBlast_sub : Blast ⊆ S := Finset.filter_subset _ _
      have hBlast_M : M ∈ Blast := Finset.mem_filter.mpr ⟨hM_mem, hs_lt_M⟩
      have hBlast_nogap : ∀ u ∈ Blast, u < M → ∃ y ∈ Blast, u < y ∧ y ≤ u + m := by
        intro u hu huM
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hsu : s < u := (Finset.mem_filter.mp hu).2
        have hu_notG : u ∉ G := fun huG ↦ not_le.mpr hsu (G.le_max' u huG)
        simp only [G, Finset.mem_filter, huS, huM, true_and, not_forall, not_lt] at hu_notG
        obtain ⟨y, hyS, huy, hyum⟩ := hu_notG
        exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hsu.trans huy⟩, huy, hyum⟩
      have hsplit_indep {I' J' : Finset ℕ} (hI'_sub : I' ⊆ Spast)
          (hJ'_eq : J' = (J' ∩ Spast) ∪ Blast) (hBlast_J' : Blast ⊆ J')
          (hI'1 : ∀ i ∈ I', 1 ≤ i) (hJ'1 : ∀ j ∈ J', 1 ≤ j)
          (hdist' : ∀ i ∈ I', ∀ j ∈ J', m < natAbsDiff i j) :
          Indep (eventSigma A ↑I') (eventSigma A ↑J') P := by
        let J₁ : Finset ℕ := J' ∩ Spast
        have hsub_Spast : I' ∪ J₁ ⊆ Spast :=
          Finset.union_subset hI'_sub Finset.inter_subset_right
        have hSpast_card_lt : Spast.card < S.card := by
          refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
          have hM_Spast : M ∈ Spast := hsub hM_mem
          have hMs : M ≤ s := (Finset.mem_filter.mp hM_Spast).2
          omega
        have hcard_lt : (I' ∪ J₁).card < n :=
          (Finset.card_le_card hsub_Spast).trans_lt (hcard ▸ hSpast_card_lt)
        have hIJ₁ : Indep (eventSigma A ↑I') (eventSigma A ↑J₁) P :=
          ih (I' ∪ J₁).card hcard_lt I' J₁ rfl hI'1
            (fun j hj ↦ hJ'1 j (Finset.inter_subset_left hj))
            (fun i hi j hj ↦ hdist' i hi j (Finset.inter_subset_left hj))
        have hpf_s : Indep (pastEventSigma A 1 s) (futureEventSigma A (s + (m + 1))) P :=
          hpf s (m + 1) hs_ge1 (Nat.lt_succ_self m)
        have hle_past : eventSigma A ↑I' ⊔ eventSigma A ↑J₁ ≤ pastEventSigma A 1 s := by
          rw [← eventSigma_union]
          refine eventSigma_mono A fun x hx ↦ ?_
          simp only [Set.mem_union, Finset.mem_coe, ← Finset.mem_union] at hx
          have hx_Spast : x ∈ Spast := hsub_Spast hx
          have hxs : x ≤ s := (Finset.mem_filter.mp hx_Spast).2
          have hx1 : 1 ≤ x := by
            rcases Finset.mem_union.mp hx with hxI' | hxJ₁
            · exact hI'1 x hxI'
            · exact hJ'1 x (Finset.inter_subset_left hxJ₁)
          exact ⟨hx1, hxs⟩
        have hle_fut : eventSigma A ↑Blast ≤ futureEventSigma A (s + (m + 1)) := by
          refine eventSigma_mono A fun x hx ↦ ?_
          rw [Finset.mem_coe] at hx
          dsimp only [Blast] at hx
          rw [Finset.mem_filter] at hx
          have hsmx : s + m < x := hs_gap x hx.1 hx.2
          exact Set.mem_Ici.mpr (by omega)
        have h123 : Indep (eventSigma A ↑I' ⊔ eventSigma A ↑J₁) (eventSigma A ↑Blast) P :=
          indep_mono_apply hle_past hle_fut hpf_s
        have hsup := indep_sup_right_of_sup_left (eventSigma_le fun k _ ↦ hA k)
          (eventSigma_le fun k _ ↦ hA k) (eventSigma_le fun k _ ↦ hA k) hIJ₁ h123
        have hJ'_sigma : eventSigma A ↑J' = eventSigma A ↑J₁ ⊔ eventSigma A ↑Blast := by
          rw [← eventSigma_union, ← Finset.coe_union, ← hJ'_eq]
        rwa [hJ'_sigma]
      rcases hsame_side Blast hBlast_sub hBlast_M hBlast_nogap with hBlast_I | hBlast_J
      · have hJ_sub : J ⊆ Spast := by
          intro j hj
          have hjS : j ∈ S := Finset.mem_union_right _ hj
          refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
          by_contra hnotle
          have hjBlast : j ∈ Blast := Finset.mem_filter.mpr ⟨hjS, not_le.mp hnotle⟩
          have hjI : j ∈ I := hBlast_I j hjBlast
          have hd0 := hdist j hjI j hj
          rw [natAbsDiff_self] at hd0
          omega
        have hI_eq : I = (I ∩ Spast) ∪ Blast := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Spast, Blast, Finset.mem_filter, S]
          constructor
          · intro hxI
            rcases le_or_gt x s with hxs | hsx
            · exact Or.inl ⟨hxI, Or.inl hxI, hxs⟩
            · exact Or.inr ⟨Or.inl hxI, hsx⟩
          · rintro (⟨hxI, _⟩ | ⟨hxS, hsx⟩)
            · exact hxI
            · exact hBlast_I x (Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hxS, hsx⟩)
        exact (hsplit_indep hJ_sub hI_eq hBlast_I hJ1 hI1
          (fun j hj i hi ↦ by rw [natAbsDiff_comm]; exact hdist i hi j hj)).symm
      · have hI_sub : I ⊆ Spast := by
          intro i hi
          have hiS : i ∈ S := Finset.mem_union_left _ hi
          refine Finset.mem_filter.mpr ⟨hiS, ?_⟩
          by_contra hnotle
          have hiBlast : i ∈ Blast := Finset.mem_filter.mpr ⟨hiS, not_le.mp hnotle⟩
          have hiJ : i ∈ J := hBlast_J i hiBlast
          have hd0 := hdist i hi i hiJ
          rw [natAbsDiff_self] at hd0
          omega
        have hJ_eq : J = (J ∩ Spast) ∪ Blast := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Spast, Blast, Finset.mem_filter, S]
          constructor
          · intro hxJ
            rcases le_or_gt x s with hxs | hsx
            · exact Or.inl ⟨hxJ, Or.inr hxJ, hxs⟩
            · exact Or.inr ⟨Or.inr hxJ, hsx⟩
          · rintro (⟨hxJ, _⟩ | ⟨hxS, hsx⟩)
            · exact hxJ
            · exact hBlast_J x (Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hxS, hsx⟩)
        exact hsplit_indep hI_sub hJ_eq hBlast_J hI1 hJ1 hdist
    · have hS_nogap : ∀ u ∈ S, u < M → ∃ y ∈ S, u < y ∧ y ≤ u + m := by
        intro u hu huM
        have hu_notG : u ∉ G := fun huG ↦ hG ⟨u, huG⟩
        simp only [G, Finset.mem_filter, hu, huM, true_and, not_forall, not_lt] at hu_notG
        obtain ⟨y, hyS, huy, hyum⟩ := hu_notG
        exact ⟨y, hyS, huy, hyum⟩
      rcases hsame_side S Finset.Subset.rfl hM_mem hS_nogap with hSI | hSJ
      · obtain ⟨j, hj⟩ := hJne
        have hjI : j ∈ I := hSI j (Finset.mem_union_right _ hj)
        have hd0 := hdist j hjI j hj
        rw [natAbsDiff_self] at hd0
        omega
      · obtain ⟨i, hi⟩ := hIne
        have hiJ : i ∈ J := hSJ i (Finset.mem_union_left _ hi)
        have hd0 := hdist i hi i hiJ
        rw [natAbsDiff_self] at hd0
        omega

private def finGeneratedPi (A : ℕ → Set Ω) (I : Set ℕ) : Set (Set Ω) :=
  {E | ∃ I₀ : Finset ℕ, (↑I₀ : Set ℕ) ⊆ I ∧ MeasurableSet[eventSigma A ↑I₀] E}

omit mΩ in
private lemma isPiSystem_finGeneratedPi (A : ℕ → Set Ω) (I : Set ℕ) :
    IsPiSystem (finGeneratedPi A I) := by
  rintro _ ⟨I₁, hI₁, hE₁⟩ _ ⟨I₂, hI₂, hE₂⟩ _
  refine ⟨I₁ ∪ I₂, by rw [Finset.coe_union]; exact Set.union_subset hI₁ hI₂, ?_⟩
  rw [Finset.coe_union, eventSigma_union]
  exact (le_sup_left (a := eventSigma A ↑I₁) (b := eventSigma A ↑I₂) _ hE₁).inter
    (le_sup_right (a := eventSigma A ↑I₁) (b := eventSigma A ↑I₂) _ hE₂)

omit mΩ in
private lemma generateFrom_finGeneratedPi_eq (A : ℕ → Set Ω) (I : Set ℕ) :
    MeasurableSpace.generateFrom (finGeneratedPi A I) = eventSigma A I := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun _ ⟨I₀, hI₀, hE⟩ ↦ ?_
    exact eventSigma_mono A hI₀ _ hE
  · refine MeasurableSpace.generateFrom_le fun _ ⟨k, hk, hEq⟩ ↦ ?_
    subst hEq
    refine MeasurableSpace.measurableSet_generateFrom ⟨{k}, by simpa using hk, ?_⟩
    rw [Finset.coe_singleton]
    exact measurableSet_eventSigma (Set.mem_singleton k)

/-- Backward direction of Remark 2.2 (`rem:mdep`): past--future independence for all $k \ge 1$
and $n > m$
implies separated-subcollection $m$-dependence for all subsets $I, J \subseteq \mathbb{N}_{\ge 1}$
(finite or infinite) via maximal block decomposition and $\pi$--$\lambda$ extension. -/
theorem IsPastFutureMDependent.to_mDependent {m : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : ∀ k, MeasurableSet (A k))
    (hpf : IsPastFutureMDependent m A P) :
    IsMDependentEvents m A P := by
  intro I J hI1 hJ1 hdist
  rw [← generateFrom_finGeneratedPi_eq A I, ← generateFrom_finGeneratedPi_eq A J]
  refine @IndepSets.indep Ω
    (@MeasurableSpace.generateFrom Ω (finGeneratedPi A I))
    (@MeasurableSpace.generateFrom Ω (finGeneratedPi A J)) mΩ P _
    (finGeneratedPi A I) (finGeneratedPi A J)
    (generateFrom_finGeneratedPi_eq A I ▸ eventSigma_le fun k _ ↦ hA k)
    (generateFrom_finGeneratedPi_eq A J ▸ eventSigma_le fun k _ ↦ hA k)
    (isPiSystem_finGeneratedPi A I) (isPiSystem_finGeneratedPi A J) rfl rfl ?_
  rintro E F ⟨I₀, hI₀, hE⟩ ⟨J₀, hJ₀, hF⟩
  rcases I₀.eq_empty_or_nonempty with rfl | hI₀ne
  · rw [Finset.coe_empty, eventSigma_empty] at hE
    rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl <;> simp
  rcases J₀.eq_empty_or_nonempty with rfl | hJ₀ne
  · rw [Finset.coe_empty, eventSigma_empty] at hF
    rcases MeasurableSpace.measurableSet_bot_iff.mp hF with rfl | rfl <;> simp
  have hdist₀ : (m : ℕ∞) < indexSetDist ↑I₀ ↑J₀ :=
    hdist.trans_le (indexSetDist_le_indexSetDist hI₀ hJ₀)
  rw [natCast_lt_indexSetDist_iff (Finset.coe_nonempty.mpr hI₀ne)
    (Finset.coe_nonempty.mpr hJ₀ne) m] at hdist₀
  have hind := finset_indep_of_isPastFutureMDependent hA hpf (I₀ ∪ J₀).card I₀ J₀ rfl
    (fun i hi ↦ hI1 i (hI₀ hi)) (fun j hj ↦ hJ1 j (hJ₀ hj))
    (fun i hi j hj ↦ hdist₀ i hi j hj)
  simpa using hind E F hE hF

/-- Remark 2.2 (`rem:mdep`): separated-subcollection $m$-dependence and
past--future independence are equivalent for measurable event sequences. -/
theorem isMDependentEvents_iff_isPastFutureMDependent {m : ℕ} {A : ℕ → Set Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hA : ∀ k, MeasurableSet (A k)) :
    IsMDependentEvents m A P ↔ IsPastFutureMDependent m A P :=
  ⟨IsMDependentEvents.to_pastFuture, IsPastFutureMDependent.to_mDependent hA⟩

/-- Under $m$-dependence, $\varphi(n) = 0$ for every $n > m$ (Remark 2.2, `rem:mdep`). -/
theorem seqPhiMixing_eq_zero_of_isMDependent {m n : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : IsPastFutureMDependent m A P) (hmn : m < n) :
    seqPhiMixing A P n = 0 := by
  refine le_antisymm ?_ (seqPhiMixing_nonneg A P n)
  refine csSup_le ⟨phiMixing (pastEventSigma A 1 1) (futureEventSigma A (1 + n)) P,
    1, le_rfl, rfl⟩ fun _ ⟨k, hk, hEq⟩ ↦ ?_
  subst hEq
  exact (phiMixing_eq_zero_iff_indep.mpr (hm k n hk hmn)).le

/-- Under $m$-dependence, $\alpha(n) = 0$ for every $n > m$ (Remark 2.2, `rem:mdep`). -/
theorem seqAlphaMixing_eq_zero_of_isMDependent {m n : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : IsPastFutureMDependent m A P) (hmn : m < n) :
    seqAlphaMixing A P n = 0 := by
  refine le_antisymm ?_ (seqAlphaMixing_nonneg A P n)
  refine csSup_le ⟨alphaMixing (pastEventSigma A 1 1) (futureEventSigma A (1 + n)) P,
    1, le_rfl, rfl⟩ fun _ ⟨k, hk, hEq⟩ ↦ ?_
  subst hEq
  exact (alphaMixing_eq_zero_iff_indep.mpr (hm k n hk hmn)).le

/-- Under $m$-dependence, finite restricted $\varphi^{(N)}(n) = 0$ for every $n > m$. -/
theorem finPhiMixing_eq_zero_of_isMDependent {m n : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : IsPastFutureMDependent m A P) (hmn : m < n) (N : ℕ) :
    finPhiMixing A P N n = 0 :=
  le_antisymm ((finPhiMixing_le_seqPhiMixing A P N n).trans_eq
    (seqPhiMixing_eq_zero_of_isMDependent hm hmn)) (finPhiMixing_nonneg A P N n)

/-- Under $m$-dependence, finite restricted $\alpha^{(N)}(n) = 0$ for every $n > m$. -/
theorem finAlphaMixing_eq_zero_of_isMDependent {m n : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : IsPastFutureMDependent m A P) (hmn : m < n) (N : ℕ) :
    finAlphaMixing A P N n = 0 :=
  le_antisymm ((finAlphaMixing_le_seqAlphaMixing A P N n).trans_eq
    (seqAlphaMixing_eq_zero_of_isMDependent hm hmn)) (finAlphaMixing_nonneg A P N n)

end MDependence

end Papers.arxiv_2604_23791
