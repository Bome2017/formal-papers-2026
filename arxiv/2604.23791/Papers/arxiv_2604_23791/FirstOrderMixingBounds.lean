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

public import Papers.arxiv_2604_23791.ElementaryInequalities
public import Papers.arxiv_2604_23791.MDependence

/-!
# First-Order Finite-Sample Borel--Cantelli Mixing Bounds and Windowed Corollaries

This module formalizes Sections 3.1, 3.2, and 4 of Chatchawan Panraksa,
*Finite-sample Borel--Cantelli inequalities under mixing conditions* (`arXiv:2604.23791v3`,
`manuscript.tex`), together with supplemental lower-mass and finite-window corollaries:

- **$\varphi$-mixing union lower bounds** (Theorem 3.1 `thm:phi`, Corollary 3.2 `cor:opt`):
  finite-sample lower bounds on $\mathbb{P}(\bigcup_{k=1}^N A_k)$ via residue-class blocking,
  the simplified bound under $\varphi(L + 1) \le \min_{1 \le k \le N} \mathbb{P}(A_k)$, the
  optimised exponent $\Psi$ and its finite-range reduction $0 \le L \le N - 1$ for
  restricted coefficients, and exact recovery of the $m$-dependent bound at $L = m$.
- **$\alpha$-mixing union lower bounds** (Theorem 3.3 `thm:alpha`):
  additive-error finite-sample union lower bounds under strong mixing, clipped nonnegative form,
  and a supplemental sharpened geometric-tail bound under a uniform lower mass $p_{\min} > 0$.
- **Supplemental finite-window rate bounds**:
  windowed lower bounds on $\mathbb{P}(\bigcup_{k=i+1}^{\Phi(i+n)} A_k)$ under $\varphi$-mixing,
  $\alpha$-mixing, and $m$-dependence, together with the minimal mass-threshold hitting time
  `massWindow`.

## Main declarations

- `Papers.«arxiv-2604.23791».measureReal_biUnion_Icc_ge_of_phiMixing_le`,
  `Papers.«arxiv-2604.23791».finPhiMixing_union_ge`,
  `Papers.«arxiv-2604.23791».seqPhiMixing_union_ge`,
  `Papers.«arxiv-2604.23791».finPhiMixing_union_ge_of_le_min`,
  `Papers.«arxiv-2604.23791».seqPhiMixing_union_ge_of_le_min`.
- `Papers.«arxiv-2604.23791».mDependent_union_ge`,
  `Papers.«arxiv-2604.23791».finPhiMixing_union_ge_of_le_add_one`.
- `Papers.«arxiv-2604.23791».phiOptExponent`,
  `Papers.«arxiv-2604.23791».phiOptExponent_bddAbove`,
  `Papers.«arxiv-2604.23791».phiOptExponent_nonneg`,
  `Papers.«arxiv-2604.23791».finPhiMixing_opt_union_ge`,
  `Papers.«arxiv-2604.23791».seqPhiMixing_opt_union_ge`,
  `Papers.«arxiv-2604.23791».finPhiMixing_optExponent_eq_sSup_Iic`.
- `Papers.«arxiv-2604.23791».measureReal_biUnion_Icc_ge_of_alphaMixing_le`,
  `Papers.«arxiv-2604.23791».finAlphaMixing_union_ge`,
  `Papers.«arxiv-2604.23791».seqAlphaMixing_union_ge`,
  `Papers.«arxiv-2604.23791».finAlphaMixing_union_ge_posPart`,
  `Papers.«arxiv-2604.23791».seqAlphaMixing_union_ge_posPart`,
  `Papers.«arxiv-2604.23791».finAlphaMixing_union_ge_of_lowerMass`,
  `Papers.«arxiv-2604.23791».seqAlphaMixing_union_ge_of_lowerMass`.
- `Papers.«arxiv-2604.23791».massWindow`,
  `Papers.«arxiv-2604.23791».exists_massWindow_of_not_summable`,
  `Papers.«arxiv-2604.23791».massWindow_mono`,
  `Papers.«arxiv-2604.23791».eventMassSum_massWindow_ge`,
  `Papers.«arxiv-2604.23791».finPhiMixing_window_union_ge`,
  `Papers.«arxiv-2604.23791».seqPhiMixing_window_union_ge`,
  `Papers.«arxiv-2604.23791».finAlphaMixing_window_union_ge`,
  `Papers.«arxiv-2604.23791».seqAlphaMixing_window_union_ge`,
  `Papers.«arxiv-2604.23791».mDependent_window_union_ge`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2604.23791v3`, Sections 3.1, 3.2, and 4):

- Section 3.1:
  - Theorem 3.1 (`thm:phi`, eqs. `eq:phi-main`, `eq:phi-clean`):
    `measureReal_biUnion_Icc_ge_of_phiMixing_le`, `finPhiMixing_union_ge`,
    `seqPhiMixing_union_ge`, `finPhiMixing_union_ge_of_le_min`, `seqPhiMixing_union_ge_of_le_min`.
  - $m$-dependent recovery (Section 3.1 and Section 4 `sec:ex`): `mDependent_union_ge`,
    `finPhiMixing_union_ge_of_le_add_one`.
  - Corollary 3.2 (`cor:opt`): `phiOptExponent`, `phiOptExponent_bddAbove`,
    `phiOptExponent_nonneg`, `finPhiMixing_opt_union_ge`, `seqPhiMixing_opt_union_ge`,
    `finPhiMixing_optExponent_eq_sSup_Iic`.
- Section 3.2:
  - Theorem 3.3 (`thm:alpha`, eq. `eq:alpha-main`):
    `measureReal_biUnion_Icc_ge_of_alphaMixing_le`, `finAlphaMixing_union_ge`,
    `seqAlphaMixing_union_ge`, `finAlphaMixing_union_ge_posPart`,
    `seqAlphaMixing_union_ge_posPart`.
- Supplemental extensions:
  `finAlphaMixing_union_ge_of_lowerMass`, `seqAlphaMixing_union_ge_of_lowerMass`,
  `massWindow`, `exists_massWindow_of_not_summable`, `massWindow_mono`,
  `eventMassSum_massWindow_ge`, `finPhiMixing_window_union_ge`, `seqPhiMixing_window_union_ge`,
  `finAlphaMixing_window_union_ge`, `seqAlphaMixing_window_union_ge`, `mDependent_window_union_ge`.
-/

public section

namespace Papers.arxiv_2604_23791

open MeasureTheory ProbabilityTheory Filter

/-! ### Shared blocking and geometric-sum helpers -/

section Helpers

private lemma sSup_eventSingleSigma_filter_lt_le_pastEventSigma {Ω : Type*}
    (A : ℕ → Set Ω) {N L r k : ℕ}
    (hne : ((spacedClass N L r).filter (· < k)).Nonempty) :
    sSup (eventSingleSigma A '' ↑((spacedClass N L r).filter (· < k))) ≤
      pastEventSigma A 1 (((spacedClass N L r).filter (· < k)).max' hne) := by
  refine sSup_le fun _ ⟨j, hj, hEq⟩ ↦ ?_
  subst hEq
  rw [Finset.mem_coe, Finset.mem_filter] at hj
  have hj1 : 1 ≤ j := (mem_spacedClass.mp hj.1).1
  have hjm : j ≤ ((spacedClass N L r).filter (· < k)).max' hne :=
    Finset.le_max' _ j (Finset.mem_filter.mpr hj)
  exact eventSingleSigma_le (measurableSet_eventSigma ⟨hj1, hjm⟩)

private lemma eventSingleSigma_le_pastEventSigma_of_spacedClass {Ω : Type*}
    (A : ℕ → Set Ω) {N L r k : ℕ} (hk : k ∈ spacedClass N L r)
    (hne : ((spacedClass N L r).filter (· < k)).Nonempty) :
    eventSingleSigma A k ≤
      pastEventSigma A (((spacedClass N L r).filter (· < k)).max' hne + (L + 1)) N := by
  set m := ((spacedClass N L r).filter (· < k)).max' hne
  have hm_flt : m ∈ (spacedClass N L r).filter (· < k) := Finset.max'_mem _ hne
  have hm_mem : m ∈ spacedClass N L r := (Finset.mem_filter.mp hm_flt).1
  have hmk : m < k := (Finset.mem_filter.mp hm_flt).2
  have hgap : m + (L + 1) ≤ k := gap_of_mem_spacedClass hm_mem hk hmk
  have hkN : k ≤ N := (mem_spacedClass.mp hk).2.1
  exact eventSingleSigma_le (measurableSet_eventSigma ⟨hgap, hkN⟩)

private lemma spacedClass_phiMixing_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω} {N L r : ℕ} {φ_star : ℝ}
    (hφ : finPhiMixing A P N (L + 1) ≤ φ_star)
    {k : ℕ} (hk : k ∈ spacedClass N L r)
    (hne : ((spacedClass N L r).filter (· < k)).Nonempty) :
    phiMixing (sSup (eventSingleSigma A '' ↑((spacedClass N L r).filter (· < k))))
      (eventSingleSigma A k) P ≤ φ_star := by
  set m := ((spacedClass N L r).filter (· < k)).max' hne
  have hm_flt : m ∈ (spacedClass N L r).filter (· < k) := Finset.max'_mem _ hne
  have hm_mem : m ∈ spacedClass N L r := (Finset.mem_filter.mp hm_flt).1
  have hm1 : 1 ≤ m := (mem_spacedClass.mp hm_mem).1
  have hmk : m < k := (Finset.mem_filter.mp hm_flt).2
  have hgap : m + (L + 1) ≤ k := gap_of_mem_spacedClass hm_mem hk hmk
  have hkN : k ≤ N := (mem_spacedClass.mp hk).2.1
  have hmono : phiMixing (sSup (eventSingleSigma A '' ↑((spacedClass N L r).filter (· < k))))
      (eventSingleSigma A k) P ≤
      phiMixing (pastEventSigma A 1 m) (pastEventSigma A (m + (L + 1)) N) P :=
    phiMixing_mono
      (sSup_eventSingleSigma_filter_lt_le_pastEventSigma A hne)
      (eventSingleSigma_le_pastEventSigma_of_spacedClass A hk hne)
  exact hmono.trans ((phiMixing_pastEventSigma_pastEventSigma_le A P hm1 (hgap.trans hkN)).trans hφ)

private lemma spacedClass_alphaMixing_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω} {N L r : ℕ} {α_star : ℝ}
    (hα : finAlphaMixing A P N (L + 1) ≤ α_star)
    {k : ℕ} (hk : k ∈ spacedClass N L r)
    (hne : ((spacedClass N L r).filter (· < k)).Nonempty) :
    alphaMixing (sSup (eventSingleSigma A '' ↑((spacedClass N L r).filter (· < k))))
      (eventSingleSigma A k) P ≤ α_star := by
  set m := ((spacedClass N L r).filter (· < k)).max' hne
  have hm_flt : m ∈ (spacedClass N L r).filter (· < k) := Finset.max'_mem _ hne
  have hm_mem : m ∈ spacedClass N L r := (Finset.mem_filter.mp hm_flt).1
  have hm1 : 1 ≤ m := (mem_spacedClass.mp hm_mem).1
  have hmk : m < k := (Finset.mem_filter.mp hm_flt).2
  have hgap : m + (L + 1) ≤ k := gap_of_mem_spacedClass hm_mem hk hmk
  have hkN : k ≤ N := (mem_spacedClass.mp hk).2.1
  have hmono : alphaMixing (sSup (eventSingleSigma A '' ↑((spacedClass N L r).filter (· < k))))
      (eventSingleSigma A k) P ≤
      alphaMixing (pastEventSigma A 1 m) (pastEventSigma A (m + (L + 1)) N) P :=
    alphaMixing_mono
      (sSup_eventSingleSigma_filter_lt_le_pastEventSigma A hne)
      (eventSingleSigma_le_pastEventSigma_of_spacedClass A hk hne)
  exact hmono.trans
    ((alphaMixing_pastEventSigma_pastEventSigma_le A P hm1 (hgap.trans hkN)).trans hα)

private lemma measureReal_biUnion_Icc_ge_of_biInter_compl_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N : ℕ} {b : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hb : P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤ b) :
    1 - b ≤ P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hU : MeasurableSet (⋃ k ∈ Finset.Icc 1 N, A k) :=
    Finset.measurableSet_biUnion (Finset.Icc 1 N) hA
  have hcompl : P.real ((⋃ k ∈ Finset.Icc 1 N, A k)ᶜ) = 1 - P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
    probReal_compl_eq_one_sub hU
  rw [Set.compl_iUnion₂] at hcompl
  linarith

private lemma sum_pow_card_filter_lt_eq_sum_range (S : Finset ℕ) (q : ℝ) :
    ∑ k ∈ S, q ^ (S.filter (k < ·)).card = ∑ j ∈ Finset.range S.card, q ^ j := by
  generalize hn : S.card = n
  induction n generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    simp
  | succ n ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hSne
    have hm : m ∈ S := S.max'_mem hSne
    set S' := S.erase m
    have hS'_sub : S' ⊆ S := Finset.erase_subset m S
    have hS'_card : S'.card = n := by
      rw [Finset.card_erase_of_mem hm, hn]
      rfl
    have hinsert : insert m S' = S := Finset.insert_erase hm
    have hm_notMem : m ∉ S' := Finset.notMem_erase m S
    have hflt_m : S.filter (m < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      exact not_lt.mpr (S.le_max' x hx)
    nth_rw 1 [← hinsert]
    rw [Finset.sum_insert hm_notMem, hflt_m, Finset.card_empty, pow_zero]
    have hcongr : ∑ k ∈ S', q ^ (S.filter (k < ·)).card =
        q * ∑ k ∈ S', q ^ (S'.filter (k < ·)).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m :=
        lt_of_le_of_ne (S.le_max' k (hS'_sub hk)) (Finset.ne_of_mem_erase hk)
      have hflt_k : S.filter (k < ·) = insert m (S'.filter (k < ·)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, S']
        constructor
        · rintro ⟨hx, hkx⟩
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr ⟨⟨hxm, hx⟩, hkx⟩
        · rintro (rfl | ⟨⟨_, hx⟩, hkx⟩)
          · exact ⟨hm, hk_lt⟩
          · exact ⟨hx, hkx⟩
      have hm_notMem_flt : m ∉ S'.filter (k < ·) := fun hmem ↦
        hm_notMem (Finset.mem_filter.mp hmem).1
      rw [hflt_k, Finset.card_insert_of_notMem hm_notMem_flt, pow_succ']
    rw [hcongr, ih S' hS'_card, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    ring_nf

private lemma sum_range_geom_le_one_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ h1q]
  have hgeom : (∑ j ∈ Finset.range n, q ^ j) * (1 - q) = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hgeom]
  linarith [pow_nonneg hq0 n]

end Helpers

/-! ### 1. Finite-sample $\varphi$-mixing inequalities (Theorem 3.1, Corollary 3.2) -/

section PhiMixingBounds

/-- Theorem 3.1 (`thm:phi`, eq. `eq:phi-main`, parameterized form): if
$\varphi^{(N)}(L + 1) \le \varphi_{\star}$, then
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge 1 - \exp(-\frac{1}{L+1} \sum_{k=1}^N
(\mathbb{P}(A_k) - \varphi_{\star})_+)$. -/
theorem measureReal_biUnion_Icc_ge_of_phiMixing_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L : ℕ} {φ_star : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hφ : finPhiMixing A P N (L + 1) ≤ φ_star) :
    1 - Real.exp (-((∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - φ_star) 0) / ((L : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hφ_nonneg : 0 ≤ φ_star := (finPhiMixing_nonneg A P N (L + 1)).trans hφ
  obtain ⟨r₀, hr₀, hsum_r₀⟩ :=
    exists_spacedClass_sum_ge_div N L (fun k ↦ max (P.real (A k) - φ_star) 0)
  have hclass := measureReal_biInter_compl_le_exp_of_finset_phiMixing
    (S := spacedClass N L r₀) (mA := eventSingleSigma A) (C := A) hφ_nonneg
    (fun k hk ↦ eventSingleSigma_le (hA k (spacedClass_subset_Icc N L r₀ hk)))
    (fun k _ ↦ measurableSet_eventSingleSigma A k)
    (fun k hk hne ↦ spacedClass_phiMixing_le hφ hk hne)
  have hmono : P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
      P.real (⋂ k ∈ spacedClass N L r₀, (A k)ᶜ) :=
    measureReal_mono
      (Set.biInter_mono (spacedClass_subset_Icc N L r₀) fun _ _ ↦ Set.Subset.rfl)
      (measure_ne_top P _)
  have hexp : Real.exp (-∑ k ∈ spacedClass N L r₀, max (P.real (A k) - φ_star) 0) ≤
      Real.exp (-((∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - φ_star) 0) / ((L : ℝ) + 1))) :=
    Real.exp_le_exp.mpr (neg_le_neg hsum_r₀)
  exact measureReal_biUnion_Icc_ge_of_biInter_compl_le hA ((hmono.trans hclass).trans hexp)

/-- Theorem 3.1 (`thm:phi`, eq. `eq:phi-main`) for the finite restricted coefficient
$\varphi^{(N)}(L + 1)$. -/
theorem finPhiMixing_union_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N L : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-((∑ k ∈ Finset.Icc 1 N,
      max (P.real (A k) - finPhiMixing A P N (L + 1)) 0) / ((L : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  measureReal_biUnion_Icc_ge_of_phiMixing_le hA le_rfl

/-- Theorem 3.1 (`thm:phi`, eq. `eq:phi-main`) for the ambient sequence coefficient
$\varphi(L + 1)$. -/
theorem seqPhiMixing_union_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N L : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-((∑ k ∈ Finset.Icc 1 N,
      max (P.real (A k) - seqPhiMixing A P (L + 1)) 0) / ((L : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  measureReal_biUnion_Icc_ge_of_phiMixing_le hA (finPhiMixing_le_seqPhiMixing A P N (L + 1))

private lemma sum_posPart_eq_eventMassSum_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) (N : ℕ) {c : ℝ}
    (hmin : ∀ k ∈ Finset.Icc 1 N, c ≤ P.real (A k)) :
    ∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - c) 0 = eventMassSum P A N - (N : ℝ) * c := by
  have hcongr : ∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - c) 0 =
      ∑ k ∈ Finset.Icc 1 N, (P.real (A k) - c) :=
    Finset.sum_congr rfl fun k hk ↦ max_eq_left (sub_nonneg.mpr (hmin k hk))
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, eventMassSum_def]

/-- Theorem 3.1 (`thm:phi`, eq. `eq:phi-clean`) for the finite restricted coefficient when
$\varphi^{(N)}(L + 1) \le \min_{1 \le k \le N} \mathbb{P}(A_k)$. -/
theorem finPhiMixing_union_ge_of_le_min
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L : ℕ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hmin : ∀ k ∈ Finset.Icc 1 N, finPhiMixing A P N (L + 1) ≤ P.real (A k)) :
    1 - Real.exp (-((eventMassSum P A N - (N : ℝ) * finPhiMixing A P N (L + 1)) /
      ((L : ℝ) + 1))) ≤ P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have h := finPhiMixing_union_ge P A N L hA
  rwa [sum_posPart_eq_eventMassSum_sub P A N hmin] at h

/-- Theorem 3.1 (`thm:phi`, eq. `eq:phi-clean`) for the ambient sequence coefficient when
$\varphi(L + 1) \le \min_{1 \le k \le N} \mathbb{P}(A_k)$. -/
theorem seqPhiMixing_union_ge_of_le_min
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L : ℕ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hmin : ∀ k ∈ Finset.Icc 1 N, seqPhiMixing A P (L + 1) ≤ P.real (A k)) :
    1 - Real.exp (-((eventMassSum P A N - (N : ℝ) * seqPhiMixing A P (L + 1)) /
      ((L : ℝ) + 1))) ≤ P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have h := seqPhiMixing_union_ge P A N L hA
  rwa [sum_posPart_eq_eventMassSum_sub P A N hmin] at h

/-- Sections 3.1 and 4 (`sec:ex`):
under $m$-dependence, choosing $L = m$ in Theorem 3.1 gives $\varphi(m + 1) = 0$ and recovers
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge 1 - \exp(-S_N / (m + 1))$. -/
theorem mDependent_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {A : ℕ → Set Ω} (N : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hm : IsPastFutureMDependent m A P) :
    1 - Real.exp (-(eventMassSum P A N / ((m : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have h := finPhiMixing_union_ge P A N m hA
  rw [finPhiMixing_eq_zero_of_isMDependent hm (Nat.lt_succ_self m)] at h
  have hsum : ∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - 0) 0 = eventMassSum P A N := by
    simp only [sub_zero, eventMassSum_def]
    exact Finset.sum_congr rfl fun _ _ ↦ max_eq_left measureReal_nonneg
  rwa [hsum] at h

/-- When $N \le L + 1$, the restricted
coefficient $\varphi^{(N)}(L + 1)$ vanishes and Theorem 3.1 reduces to
$1 - \exp(-S_N / (L + 1)) \le \mathbb{P}(\bigcup_{k=1}^N A_k)$. -/
theorem finPhiMixing_union_ge_of_le_add_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L : ℕ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hNL : N ≤ L + 1) :
    1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have h := finPhiMixing_union_ge P A N L hA
  rw [finPhiMixing_eq_zero_of_le A P hNL] at h
  have hsum : ∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - 0) 0 = eventMassSum P A N := by
    simp only [sub_zero, eventMassSum_def]
    exact Finset.sum_congr rfl fun _ _ ↦ max_eq_left measureReal_nonneg
  rwa [hsum] at h

/-- The optimised $\varphi$-mixing exponent
$\Psi := \sup_{L \ge 0} \frac{1}{L + 1} \sum_{k=1}^N
(\mathbb{P}(A_k) - \varphi(L + 1))_+$ from Corollary 3.2 (`cor:opt`). -/
@[expose] noncomputable def phiOptExponent {Ω : Type*} [MeasurableSpace Ω]
    (φ : ℕ → ℝ) (P : Measure Ω) (A : ℕ → Set Ω) (N : ℕ) : ℝ :=
  sSup (Set.range fun L : ℕ ↦
    (∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - φ (L + 1)) 0) / ((L : ℝ) + 1))

/-- Definitional expansion of `phiOptExponent`. -/
theorem phiOptExponent_def {Ω : Type*} [MeasurableSpace Ω] (φ : ℕ → ℝ) (P : Measure Ω)
    (A : ℕ → Set Ω) (N : ℕ) :
    phiOptExponent φ P A N =
      sSup (Set.range fun L : ℕ ↦
        (∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - φ (L + 1)) 0) / ((L : ℝ) + 1)) := rfl

/-- The objective family defining `phiOptExponent` is bounded above by `N` on a probability
space whenever $\varphi(L + 1) \ge 0$. -/
theorem phiOptExponent_bddAbove {Ω : Type*} [MeasurableSpace Ω] {φ : ℕ → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hφ : ∀ L : ℕ, 0 ≤ φ (L + 1))
    (A : ℕ → Set Ω) (N : ℕ) :
    BddAbove (Set.range fun L : ℕ ↦
      (∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - φ (L + 1)) 0) / ((L : ℝ) + 1)) := by
  refine ⟨(N : ℝ), ?_⟩
  rintro _ ⟨L, rfl⟩
  have hsum_le : ∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - φ (L + 1)) 0 ≤ (N : ℝ) := by
    calc
      ∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - φ (L + 1)) 0
          ≤ ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hPk : P.real (A k) ≤ 1 :=
              (measureReal_mono (Set.subset_univ (A k))).trans probReal_univ.le
            exact max_le (by linarith [hφ L]) zero_le_one
      _ = (N : ℝ) := by simp
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  exact (div_le_self (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hL1).trans hsum_le

/-- Nonnegativity of `phiOptExponent` on a probability space when $\varphi(L + 1) \ge 0$. -/
theorem phiOptExponent_nonneg {Ω : Type*} [MeasurableSpace Ω] {φ : ℕ → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hφ : ∀ L : ℕ, 0 ≤ φ (L + 1))
    (A : ℕ → Set Ω) (N : ℕ) :
    0 ≤ phiOptExponent φ P A N := by
  have h0 : 0 ≤ (∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - φ (0 + 1)) 0) / ((0 : ℕ) + 1) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (by norm_num)
  exact h0.trans (le_csSup (phiOptExponent_bddAbove hφ A N) ⟨0, rfl⟩)

private lemma union_ge_one_sub_exp_neg_phiOptExponent {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω} {N : ℕ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hbound : ∀ L : ℕ, 1 - Real.exp (-((∑ k ∈ Finset.Icc 1 N,
      max (P.real (A k) - φ (L + 1)) 0) / ((L : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k)) :
    1 - Real.exp (-phiOptExponent φ P A N) ≤ P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  set U := ⋃ k ∈ Finset.Icc 1 N, A k
  have hU : MeasurableSet U := Finset.measurableSet_biUnion (Finset.Icc 1 N) hA
  have hcompl : P.real Uᶜ = 1 - P.real U := probReal_compl_eq_one_sub hU
  suffices htarget : P.real Uᶜ ≤ Real.exp (-phiOptExponent φ P A N) by linarith
  by_cases h0 : P.real Uᶜ = 0
  · rw [h0]
    exact Real.exp_nonneg _
  · have hpos : 0 < P.real Uᶜ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hsup_le : phiOptExponent φ P A N ≤ -Real.log (P.real Uᶜ) := by
      refine csSup_le ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨L, rfl⟩
      have hL : P.real Uᶜ ≤ Real.exp (-((∑ k ∈ Finset.Icc 1 N,
          max (P.real (A k) - φ (L + 1)) 0) / ((L : ℝ) + 1))) := by
        linarith [hbound L]
      have hlog := Real.log_le_log hpos hL
      rw [Real.log_exp] at hlog
      linarith
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hsup_le)
    rw [neg_neg, Real.exp_log hpos] at hexp
    exact hexp

/-- Corollary 3.2 (`cor:opt`) for the finite restricted coefficient
$\varphi^{(N)}$. -/
theorem finPhiMixing_opt_union_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-phiOptExponent (finPhiMixing A P N) P A N) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  union_ge_one_sub_exp_neg_phiOptExponent hA fun L ↦ finPhiMixing_union_ge P A N L hA

/-- Corollary 3.2 (`cor:opt`) for the ambient sequence coefficient
$\varphi$. -/
theorem seqPhiMixing_opt_union_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-phiOptExponent (seqPhiMixing A P) P A N) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  union_ge_one_sub_exp_neg_phiOptExponent hA fun L ↦ seqPhiMixing_union_ge P A N L hA

/-- Corollary 3.2 (`cor:opt`): for the finite restricted coefficient $\varphi^{(N)}$ and
$N \ge 1$, the supremum in `phiOptExponent` reduces to the finite range $0 \le L \le N - 1$. -/
theorem finPhiMixing_optExponent_eq_sSup_Iic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) {N : ℕ} (hN : 1 ≤ N) :
    phiOptExponent (finPhiMixing A P N) P A N =
      sSup ((fun L : ℕ ↦ (∑ k ∈ Finset.Icc 1 N,
        max (P.real (A k) - finPhiMixing A P N (L + 1)) 0) / ((L : ℝ) + 1)) ''
        Set.Iic (N - 1)) := by
  let f : ℕ → ℝ := fun L ↦
    (∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - finPhiMixing A P N (L + 1)) 0) / ((L : ℝ) + 1)
  have hbdd_Iic : BddAbove (f '' Set.Iic (N - 1)) :=
    ((Set.finite_Iic (N - 1)).image f).bddAbove
  have hbdd_range : BddAbove (Set.range f) :=
    phiOptExponent_bddAbove (fun L ↦ finPhiMixing_nonneg A P N (L + 1)) A N
  have hzero_sum : ∀ {M : ℕ}, N ≤ M + 1 →
      ∑ k ∈ Finset.Icc 1 N, max (P.real (A k) - finPhiMixing A P N (M + 1)) 0 =
        eventMassSum P A N := by
    intro M hNM
    rw [finPhiMixing_eq_zero_of_le A P hNM]
    simp only [sub_zero, eventMassSum_def]
    exact Finset.sum_congr rfl fun _ _ ↦ max_eq_left measureReal_nonneg
  change sSup (Set.range f) = sSup (f '' Set.Iic (N - 1))
  refine le_antisymm ?_
    (csSup_le_csSup hbdd_range ⟨f 0, 0, Set.mem_Iic.mpr (Nat.zero_le _), rfl⟩
      (Set.image_subset_range f _))
  refine csSup_le ⟨f 0, 0, rfl⟩ ?_
  rintro _ ⟨L, rfl⟩
  by_cases hL : L ≤ N - 1
  · exact le_csSup hbdd_Iic ⟨L, Set.mem_Iic.mpr hL, rfl⟩
  · have hNL : N ≤ L + 1 := by omega
    have hN_end : N ≤ (N - 1) + 1 := by omega
    have hfL : f L = eventMassSum P A N / ((L : ℝ) + 1) := by
      dsimp only [f]
      rw [hzero_sum hNL]
    have hf_end : f (N - 1) = eventMassSum P A N / (((N - 1 : ℕ) : ℝ) + 1) := by
      dsimp only [f]
      rw [hzero_sum hN_end]
    have hden_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) + 1 := by positivity
    have hden_le : ((N - 1 : ℕ) : ℝ) + 1 ≤ (L : ℝ) + 1 := by
      have : N - 1 ≤ L := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    have hle_end : f L ≤ f (N - 1) := by
      rw [hfL, hf_end]
      exact div_le_div_of_nonneg_left (eventMassSum_nonneg P A N) hden_pos hden_le
    exact hle_end.trans (le_csSup hbdd_Iic ⟨N - 1, Set.mem_Iic.mpr le_rfl, rfl⟩)

end PhiMixingBounds

/-! ### 2. Finite-sample $\alpha$-mixing inequalities (Theorem 3.3 and supplemental bounds) -/

section AlphaMixingBounds

/-- Theorem 3.3 (`thm:alpha`, eq. `eq:alpha-main`, parameterized form): if
$\alpha^{(N)}(L + 1) \le \alpha_{\star}$, then
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge 1 - \exp(-S_N / (L + 1)) -
\lceil N / (L + 1) \rceil \alpha_{\star}$. -/
theorem measureReal_biUnion_Icc_ge_of_alphaMixing_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L : ℕ} {α_star : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hα : finAlphaMixing A P N (L + 1) ≤ α_star) :
    1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) -
      (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * α_star ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hα_nonneg : 0 ≤ α_star := (finAlphaMixing_nonneg A P N (L + 1)).trans hα
  obtain ⟨r₀, hr₀, hsum_r₀⟩ := exists_spacedClass_sum_ge_div N L (fun k ↦ P.real (A k))
  have hclass := measureReal_biInter_compl_le_exp_add_card_of_finset_alphaMixing
    (S := spacedClass N L r₀) (mA := eventSingleSigma A) (C := A) hα_nonneg
    (fun k hk ↦ eventSingleSigma_le (hA k (spacedClass_subset_Icc N L r₀ hk)))
    (fun k _ ↦ measurableSet_eventSingleSigma A k)
    (fun k hk hne ↦ spacedClass_alphaMixing_le hα hk hne)
  have hmono : P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
      P.real (⋂ k ∈ spacedClass N L r₀, (A k)ᶜ) :=
    measureReal_mono
      (Set.biInter_mono (spacedClass_subset_Icc N L r₀) fun _ _ ↦ Set.Subset.rfl)
      (measure_ne_top P _)
  have hexp : Real.exp (-∑ k ∈ spacedClass N L r₀, P.real (A k)) ≤
      Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) :=
    Real.exp_le_exp.mpr (neg_le_neg hsum_r₀)
  have hcard : ((spacedClass N L r₀).card : ℝ) * α_star ≤
      (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * α_star :=
    mul_le_mul_of_nonneg_right (card_spacedClass_le_ceil N L r₀) hα_nonneg
  have htot : P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
      Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) +
        (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * α_star := by
    linarith [hmono.trans hclass]
  have hres := measureReal_biUnion_Icc_ge_of_biInter_compl_le hA htot
  linarith

/-- Theorem 3.3 (`thm:alpha`, eq. `eq:alpha-main`) for the finite restricted coefficient
$\alpha^{(N)}(L + 1)$. -/
theorem finAlphaMixing_union_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N L : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) -
      (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * finAlphaMixing A P N (L + 1) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  measureReal_biUnion_Icc_ge_of_alphaMixing_le hA le_rfl

/-- Theorem 3.3 (`thm:alpha`, eq. `eq:alpha-main`) for the ambient sequence coefficient
$\alpha(L + 1)$. -/
theorem seqAlphaMixing_union_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N L : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) -
      (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * seqAlphaMixing A P (L + 1) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  measureReal_biUnion_Icc_ge_of_alphaMixing_le hA (finAlphaMixing_le_seqAlphaMixing A P N (L + 1))

/-- Theorem 3.3 (`thm:alpha`, eq. `eq:alpha-main`): clipped nonnegative form for
$\alpha^{(N)}(L + 1)$. -/
theorem finAlphaMixing_union_ge_posPart
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N L : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    max (1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) -
      (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * finAlphaMixing A P N (L + 1)) 0 ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  max_le (finAlphaMixing_union_ge P A N L hA) measureReal_nonneg

/-- Theorem 3.3 (`thm:alpha`, eq. `eq:alpha-main`): clipped nonnegative form for
$\alpha(L + 1)$. -/
theorem seqAlphaMixing_union_ge_posPart
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N L : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    max (1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) -
      (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * seqAlphaMixing A P (L + 1)) 0 ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  max_le (seqAlphaMixing_union_ge P A N L hA) measureReal_nonneg

private lemma measureReal_biUnion_Icc_ge_of_alphaMixing_le_of_lowerMass {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L : ℕ} {α_star p_min : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hα : finAlphaMixing A P N (L + 1) ≤ α_star)
    (hp_pos : 0 < p_min)
    (hp_le : ∀ k ∈ Finset.Icc 1 N, p_min ≤ P.real (A k)) :
    1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) -
      α_star / (1 - Real.exp (-p_min)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hα_nonneg : 0 ≤ α_star := (finAlphaMixing_nonneg A P N (L + 1)).trans hα
  obtain ⟨r₀, _, hsum_r₀⟩ := exists_spacedClass_sum_ge_div N L (fun k ↦ P.real (A k))
  set J := spacedClass N L r₀
  have hclass := measureReal_biInter_compl_le_prod_add_of_finset_alphaMixing
    (S := J) (mA := eventSingleSigma A) (C := A) hα_nonneg
    (fun k hk ↦ eventSingleSigma_le (hA k (spacedClass_subset_Icc N L r₀ hk)))
    (fun k _ ↦ measurableSet_eventSingleSigma A k)
    (fun k hk hne ↦ spacedClass_alphaMixing_le hα hk hne)
  have hprod : ∏ k ∈ J, (1 - P.real (A k)) ≤
      Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) := by
    refine (prod_one_sub_le_exp_neg_sum fun k _ ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ (A k))).trans probReal_univ.le⟩).trans ?_
    exact Real.exp_le_exp.mpr (neg_le_neg hsum_r₀)
  have hgeom_sum : ∑ k ∈ J, ∏ i ∈ J.filter (k < ·), (1 - P.real (A i)) ≤
      1 / (1 - Real.exp (-p_min)) := by
    have hq_lt : Real.exp (-p_min) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have hprod_le : ∑ k ∈ J, ∏ i ∈ J.filter (k < ·), (1 - P.real (A i)) ≤
        ∑ k ∈ J, (Real.exp (-p_min)) ^ (J.filter (k < ·)).card := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc
        ∏ i ∈ J.filter (k < ·), (1 - P.real (A i))
            ≤ ∏ _i ∈ J.filter (k < ·), Real.exp (-p_min) := by
              refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i hi ↦ ?_)
              · have hPi1 : P.real (A i) ≤ 1 :=
                  (measureReal_mono (Set.subset_univ (A i))).trans probReal_univ.le
                linarith
              · have hi_Icc : i ∈ Finset.Icc 1 N :=
                  spacedClass_subset_Icc N L r₀ (Finset.mem_filter.mp hi).1
                linarith [hp_le i hi_Icc, Real.add_one_le_exp (-p_min)]
        _ = (Real.exp (-p_min)) ^ (J.filter (k < ·)).card := by simp
    rw [sum_pow_card_filter_lt_eq_sum_range] at hprod_le
    exact hprod_le.trans (sum_range_geom_le_one_div (Real.exp_nonneg _) hq_lt J.card)
  have hmono : P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤ P.real (⋂ k ∈ J, (A k)ᶜ) :=
    measureReal_mono
      (Set.biInter_mono (spacedClass_subset_Icc N L r₀) fun _ _ ↦ Set.Subset.rfl)
      (measure_ne_top P _)
  have htot : P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
      Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) +
        α_star / (1 - Real.exp (-p_min)) := by
    have hmul := mul_le_mul_of_nonneg_left hgeom_sum hα_nonneg
    rw [mul_one_div] at hmul
    linarith [hmono.trans hclass]
  have hres := measureReal_biUnion_Icc_ge_of_biInter_compl_le hA htot
  linarith

/-- Corollary 3.7 (`\label{cor:alpha-lower-mass}`, eq. (12)) for the finite restricted coefficient
$\alpha^{(N)}(L + 1)$ under a uniform positive lower mass $p_{\min} > 0$. -/
theorem finAlphaMixing_union_ge_of_lowerMass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L : ℕ} {p_min : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hp_pos : 0 < p_min)
    (hp_le : ∀ k ∈ Finset.Icc 1 N, p_min ≤ P.real (A k)) :
    1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) -
      finAlphaMixing A P N (L + 1) / (1 - Real.exp (-p_min)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  measureReal_biUnion_Icc_ge_of_alphaMixing_le_of_lowerMass hA le_rfl hp_pos hp_le

/-- Corollary 3.7 (`\label{cor:alpha-lower-mass}`, eq. (12)) for the ambient sequence coefficient
$\alpha(L + 1)$ under a uniform positive lower mass $p_{\min} > 0$. -/
theorem seqAlphaMixing_union_ge_of_lowerMass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L : ℕ} {p_min : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hp_pos : 0 < p_min)
    (hp_le : ∀ k ∈ Finset.Icc 1 N, p_min ≤ P.real (A k)) :
    1 - Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) -
      seqAlphaMixing A P (L + 1) / (1 - Real.exp (-p_min)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  measureReal_biUnion_Icc_ge_of_alphaMixing_le_of_lowerMass hA
    (finAlphaMixing_le_seqAlphaMixing A P N (L + 1)) hp_pos hp_le

end AlphaMixingBounds

/-! ### 3. Finite-window rate corollaries (Corollary 3.9 and Section 4.1) -/

section WindowBounds

/-- Canonical cumulative-mass hitting time
$\Phi(n) := \min \{ M \ge 1 : \sum_{k=1}^M \mathbb{P}(A_k) \ge n \}$ from Section 3.3
(line 884). -/
@[expose] noncomputable def massWindow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) (n : ℕ) : ℕ :=
  sInf {M : ℕ | 1 ≤ M ∧ (n : ℝ) ≤ eventMassSum P A M}

/-- Definitional expansion of `massWindow`. -/
theorem massWindow_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω) (n : ℕ) :
    massWindow P A n = sInf {M : ℕ | 1 ≤ M ∧ (n : ℝ) ≤ eventMassSum P A M} := rfl

/-- When $\sum_{k=1}^\infty \mathbb{P}(A_k) = \infty$ (expressed as non-summability of
$k \mapsto \mathbb{P}(A_k)$), the cumulative mass reaches every integer threshold `n`. -/
theorem exists_massWindow_of_not_summable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) (hns : ¬ Summable (fun k : ℕ ↦ P.real (A k))) (n : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ (n : ℝ) ≤ eventMassSum P A M := by
  have hns1 : ¬ Summable (fun k : ℕ ↦ P.real (A (k + 1))) :=
    (summable_nat_add_iff 1).not.mpr hns
  have ht : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, P.real (A (k + 1))) atTop atTop := by
    by_contra hnt
    exact hns1 ((summable_iff_not_tendsto_nat_atTop_of_nonneg (fun _ ↦ measureReal_nonneg)).mpr hnt)
  obtain ⟨M₀, hM₀⟩ := (Filter.tendsto_atTop.mp ht (n : ℝ)).exists
  have hsum_eq : ∑ k ∈ Finset.range M₀, P.real (A (k + 1)) = eventMassSum P A M₀ := by
    rw [eventMassSum_def]
    have hmap : Finset.Icc 1 M₀ = (Finset.range M₀).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hk1, hkM⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hmap, Finset.sum_map]
    rfl
  rw [hsum_eq] at hM₀
  exact ⟨max M₀ 1, le_max_right M₀ 1, hM₀.trans (eventMassSum_mono P A (le_max_left M₀ 1))⟩

/-- Monotonicity of `massWindow P A` when the upper threshold is attained. -/
theorem massWindow_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    {m n : ℕ} (hmn : m ≤ n)
    (hne : {M : ℕ | 1 ≤ M ∧ (n : ℝ) ≤ eventMassSum P A M}.Nonempty) :
    massWindow P A m ≤ massWindow P A n := by
  refine csInf_le_csInf (OrderBot.bddBelow _) hne fun M ⟨hM1, hMn⟩ ↦ ⟨hM1, ?_⟩
  exact (Nat.cast_le.mpr hmn).trans hMn

/-- Whenever the threshold set for `n` is nonempty, `massWindow P A n` achieves cumulative mass
at least `n`. -/
theorem eventMassSum_massWindow_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    {n : ℕ} (hne : {M : ℕ | 1 ≤ M ∧ (n : ℝ) ≤ eventMassSum P A M}.Nonempty) :
    (n : ℝ) ≤ eventMassSum P A (massWindow P A n) :=
  (Nat.sInf_mem hne).2

private lemma index_le_window_of_mass_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω} {Φ : ℕ → ℕ} {i n : ℕ}
    (hn : 1 ≤ n) (hΦ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ eventMassSum P A (Φ m)) :
    i + n ≤ Φ (i + n) := by
  have h1 : ((i + n : ℕ) : ℝ) ≤ eventMassSum P A (Φ (i + n)) := hΦ (i + n) (by omega)
  have h2 : eventMassSum P A (Φ (i + n)) ≤ (Φ (i + n) : ℝ) := eventMassSum_le_nat P A (Φ (i + n))
  exact Nat.cast_le.mp (h1.trans h2)

private lemma eventMassSum_shift_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω} {Φ : ℕ → ℕ} {i n : ℕ}
    (hn : 1 ≤ n) (hΦ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ eventMassSum P A (Φ m)) :
    (n : ℝ) ≤ eventMassSum P (fun ℓ ↦ A (i + ℓ)) (Φ (i + n) - i) := by
  have hle : i + n ≤ Φ (i + n) := index_le_window_of_mass_ge hn hΦ
  have hsplit : eventMassSum P A i + eventMassSum P (fun ℓ ↦ A (i + ℓ)) (Φ (i + n) - i) =
      eventMassSum P A (Φ (i + n)) := by
    simp only [eventMassSum_def]
    have hmap : Finset.Icc (i + 1) (Φ (i + n)) =
        (Finset.Icc 1 (Φ (i + n) - i)).map ⟨(i + ·), add_right_injective i⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hk1, hk2⟩
        exact ⟨k - i, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨ℓ, ⟨hℓ1, hℓ2⟩, rfl⟩
        omega
    have hsum_shift : ∑ ℓ ∈ Finset.Icc 1 (Φ (i + n) - i), P.real (A (i + ℓ)) =
        ∑ k ∈ Finset.Icc (i + 1) (Φ (i + n)), P.real (A k) := by
      rw [hmap, Finset.sum_map]
      rfl
    rw [hsum_shift]
    have hunion : Finset.Icc 1 i ∪ Finset.Icc (i + 1) (Φ (i + n)) = Finset.Icc 1 (Φ (i + n)) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) (Φ (i + n))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    rw [← Finset.sum_union hdisj, hunion]
  have hi_le : eventMassSum P A i ≤ (i : ℝ) := eventMassSum_le_nat P A i
  have htot_ge : ((i + n : ℕ) : ℝ) ≤ eventMassSum P A (Φ (i + n)) := hΦ (i + n) (by omega)
  push_cast at htot_ge
  linarith

private lemma biUnion_Icc_shift_eq {Ω : Type*} (A : ℕ → Set Ω) {i M : ℕ} :
    (⋃ ℓ ∈ Finset.Icc 1 M, A (i + ℓ)) = ⋃ k ∈ Finset.Icc (i + 1) (i + M), A k := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨ℓ, ⟨hℓ1, hℓM⟩, hω⟩
    exact ⟨i + ℓ, ⟨by omega, by omega⟩, hω⟩
  · rintro ⟨k, ⟨hk1, hk2⟩, hω⟩
    refine ⟨k - i, ⟨by omega, by omega⟩, ?_⟩
    have hki : i + (k - i) = k := by omega
    rwa [hki]

private lemma finPhiMixing_shift_le {Ω : Type*} [MeasurableSpace Ω]
    (A : ℕ → Set Ω) (P : Measure Ω) [IsProbabilityMeasure P] (i M L : ℕ) :
    finPhiMixing (fun ℓ ↦ A (i + ℓ)) P M (L + 1) ≤ finPhiMixing A P (i + M) (L + 1) := by
  by_cases hne : {r : ℝ | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ + (L + 1) ≤ M ∧
      r = phiMixing (pastEventSigma (fun m ↦ A (i + m)) 1 ℓ)
        (pastEventSigma (fun m ↦ A (i + m)) (ℓ + (L + 1)) M) P}.Nonempty
  · refine csSup_le hne fun _ ⟨ℓ, hℓ1, hℓM, hEq⟩ ↦ ?_
    subst hEq
    have hpast : pastEventSigma (fun m ↦ A (i + m)) 1 ℓ ≤ pastEventSigma A 1 (i + ℓ) := by
      refine eventSigma_le fun j hj ↦ ?_
      rw [Set.mem_Icc] at hj
      exact measurableSet_eventSigma ⟨by omega, by omega⟩
    have hfut : pastEventSigma (fun m ↦ A (i + m)) (ℓ + (L + 1)) M ≤
        pastEventSigma A ((i + ℓ) + (L + 1)) (i + M) := by
      refine eventSigma_le fun j hj ↦ ?_
      rw [Set.mem_Icc] at hj
      exact measurableSet_eventSigma ⟨by omega, by omega⟩
    have hmono : phiMixing (pastEventSigma (fun m ↦ A (i + m)) 1 ℓ)
        (pastEventSigma (fun m ↦ A (i + m)) (ℓ + (L + 1)) M) P ≤
        phiMixing (pastEventSigma A 1 (i + ℓ))
          (pastEventSigma A ((i + ℓ) + (L + 1)) (i + M)) P :=
      phiMixing_mono hpast hfut
    exact hmono.trans
      (phiMixing_pastEventSigma_pastEventSigma_le A P (k := i + ℓ) (n := L + 1) (N := i + M)
        (by omega) (by omega))
  · have hML : M ≤ L + 1 := by
      by_contra hgt
      exact hne ⟨_, 1, le_rfl, by omega, rfl⟩
    rw [finPhiMixing_eq_zero_of_le (fun ℓ ↦ A (i + ℓ)) P hML]
    exact finPhiMixing_nonneg A P (i + M) (L + 1)

private lemma finAlphaMixing_shift_le {Ω : Type*} [MeasurableSpace Ω]
    (A : ℕ → Set Ω) (P : Measure Ω) [IsProbabilityMeasure P] (i M L : ℕ) :
    finAlphaMixing (fun ℓ ↦ A (i + ℓ)) P M (L + 1) ≤ finAlphaMixing A P (i + M) (L + 1) := by
  by_cases hne : {r : ℝ | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ + (L + 1) ≤ M ∧
      r = alphaMixing (pastEventSigma (fun m ↦ A (i + m)) 1 ℓ)
        (pastEventSigma (fun m ↦ A (i + m)) (ℓ + (L + 1)) M) P}.Nonempty
  · refine csSup_le hne fun _ ⟨ℓ, hℓ1, hℓM, hEq⟩ ↦ ?_
    subst hEq
    have hpast : pastEventSigma (fun m ↦ A (i + m)) 1 ℓ ≤ pastEventSigma A 1 (i + ℓ) := by
      refine eventSigma_le fun j hj ↦ ?_
      rw [Set.mem_Icc] at hj
      exact measurableSet_eventSigma ⟨by omega, by omega⟩
    have hfut : pastEventSigma (fun m ↦ A (i + m)) (ℓ + (L + 1)) M ≤
        pastEventSigma A ((i + ℓ) + (L + 1)) (i + M) := by
      refine eventSigma_le fun j hj ↦ ?_
      rw [Set.mem_Icc] at hj
      exact measurableSet_eventSigma ⟨by omega, by omega⟩
    have hmono : alphaMixing (pastEventSigma (fun m ↦ A (i + m)) 1 ℓ)
        (pastEventSigma (fun m ↦ A (i + m)) (ℓ + (L + 1)) M) P ≤
        alphaMixing (pastEventSigma A 1 (i + ℓ))
          (pastEventSigma A ((i + ℓ) + (L + 1)) (i + M)) P :=
      alphaMixing_mono hpast hfut
    exact hmono.trans
      (alphaMixing_pastEventSigma_pastEventSigma_le A P (k := i + ℓ) (n := L + 1) (N := i + M)
        (by omega) (by omega))
  · have hML : M ≤ L + 1 := by
      by_contra hgt
      exact hne ⟨_, 1, le_rfl, by omega, rfl⟩
    rw [finAlphaMixing_eq_zero_of_le (fun ℓ ↦ A (i + ℓ)) P hML]
    exact finAlphaMixing_nonneg A P (i + M) (L + 1)

/-- Corollary 3.9 (`\label{cor:window-mixing}`, part (i), eq. (13)) for the finite restricted
coefficient $\varphi^{(\Phi(i+n))}(L + 1)$. -/
theorem finPhiMixing_window_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {Φ : ℕ → ℕ} {i n L : ℕ}
    (hn : 1 ≤ n)
    (hA : ∀ k ∈ Finset.Icc (i + 1) (Φ (i + n)), MeasurableSet (A k))
    (hΦ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ eventMassSum P A (Φ m)) :
    1 - Real.exp (-(max ((n : ℝ) - ((Φ (i + n) - i : ℕ) : ℝ) *
      finPhiMixing A P (Φ (i + n)) (L + 1)) 0 / ((L : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc (i + 1) (Φ (i + n)), A k) := by
  have hle : i + n ≤ Φ (i + n) := index_le_window_of_mass_ge hn hΦ
  set M := Φ (i + n) - i
  have hiM : i + M = Φ (i + n) := by omega
  set B : ℕ → Set Ω := fun ℓ ↦ A (i + ℓ)
  have hB : ∀ ℓ ∈ Finset.Icc 1 M, MeasurableSet (B ℓ) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    exact hA (i + ℓ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hφ_shift : finPhiMixing B P M (L + 1) ≤ finPhiMixing A P (Φ (i + n)) (L + 1) := by
    simpa only [hiM] using finPhiMixing_shift_le A P i M L
  have hthm := measureReal_biUnion_Icc_ge_of_phiMixing_le hB hφ_shift
  set c := finPhiMixing A P (Φ (i + n)) (L + 1)
  have hsum_ge : max ((n : ℝ) - (M : ℝ) * c) 0 ≤
      ∑ ℓ ∈ Finset.Icc 1 M, max (P.real (B ℓ) - c) 0 := by
    refine max_le ?_ (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    have hmass : (n : ℝ) ≤ eventMassSum P B M := eventMassSum_shift_ge (i := i) hn hΦ
    calc
      (n : ℝ) - (M : ℝ) * c ≤ eventMassSum P B M - (M : ℝ) * c := by linarith
      _ = ∑ ℓ ∈ Finset.Icc 1 M, (P.real (B ℓ) - c) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, eventMassSum_def]
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 M, max (P.real (B ℓ) - c) 0 :=
          Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hexp : 1 - Real.exp (-(max ((n : ℝ) - (M : ℝ) * c) 0 / ((L : ℝ) + 1))) ≤
      1 - Real.exp (-((∑ ℓ ∈ Finset.Icc 1 M, max (P.real (B ℓ) - c) 0) / ((L : ℝ) + 1))) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsum_ge hLpos.le))]
  have hunion : (⋃ ℓ ∈ Finset.Icc 1 M, B ℓ) = ⋃ k ∈ Finset.Icc (i + 1) (Φ (i + n)), A k := by
    simpa only [hiM] using biUnion_Icc_shift_eq A (i := i) (M := M)
  rw [← hunion]
  exact hexp.trans hthm

/-- Corollary 3.9 (`\label{cor:window-mixing}`, part (i), eq. (13)) for the ambient sequence
coefficient $\varphi(L + 1)$. -/
theorem seqPhiMixing_window_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {Φ : ℕ → ℕ} {i n L : ℕ}
    (hn : 1 ≤ n)
    (hA : ∀ k ∈ Finset.Icc (i + 1) (Φ (i + n)), MeasurableSet (A k))
    (hΦ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ eventMassSum P A (Φ m)) :
    1 - Real.exp (-(max ((n : ℝ) - ((Φ (i + n) - i : ℕ) : ℝ) *
      seqPhiMixing A P (L + 1)) 0 / ((L : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc (i + 1) (Φ (i + n)), A k) := by
  have hfin := finPhiMixing_window_union_ge (L := L) hn hA hΦ
  have hle : finPhiMixing A P (Φ (i + n)) (L + 1) ≤ seqPhiMixing A P (L + 1) :=
    finPhiMixing_le_seqPhiMixing A P (Φ (i + n)) (L + 1)
  have hM_nonneg : (0 : ℝ) ≤ ((Φ (i + n) - i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmax : max ((n : ℝ) - ((Φ (i + n) - i : ℕ) : ℝ) * seqPhiMixing A P (L + 1)) 0 ≤
      max ((n : ℝ) - ((Φ (i + n) - i : ℕ) : ℝ) * finPhiMixing A P (Φ (i + n)) (L + 1)) 0 :=
    max_le_max_right 0 (by nlinarith)
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hexp := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hmax hLpos.le))
  linarith

/-- Corollary 3.9 (`\label{cor:window-mixing}`, part (ii), eq. (13)) for the finite restricted
coefficient $\alpha^{(\Phi(i+n))}(L + 1)$. -/
theorem finAlphaMixing_window_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {Φ : ℕ → ℕ} {i n L : ℕ}
    (hn : 1 ≤ n)
    (hA : ∀ k ∈ Finset.Icc (i + 1) (Φ (i + n)), MeasurableSet (A k))
    (hΦ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ eventMassSum P A (Φ m)) :
    1 - Real.exp (-((n : ℝ) / ((L : ℝ) + 1))) -
      (⌈((Φ (i + n) - i : ℕ) : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) *
        finAlphaMixing A P (Φ (i + n)) (L + 1) ≤
      P.real (⋃ k ∈ Finset.Icc (i + 1) (Φ (i + n)), A k) := by
  have hle : i + n ≤ Φ (i + n) := index_le_window_of_mass_ge hn hΦ
  set M := Φ (i + n) - i
  have hiM : i + M = Φ (i + n) := by omega
  set B : ℕ → Set Ω := fun ℓ ↦ A (i + ℓ)
  have hB : ∀ ℓ ∈ Finset.Icc 1 M, MeasurableSet (B ℓ) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    exact hA (i + ℓ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hα_shift : finAlphaMixing B P M (L + 1) ≤ finAlphaMixing A P (Φ (i + n)) (L + 1) := by
    simpa only [hiM] using finAlphaMixing_shift_le A P i M L
  have hthm := measureReal_biUnion_Icc_ge_of_alphaMixing_le hB hα_shift
  have hmass : (n : ℝ) ≤ eventMassSum P B M := eventMassSum_shift_ge (i := i) hn hΦ
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hexp : Real.exp (-(eventMassSum P B M / ((L : ℝ) + 1))) ≤
      Real.exp (-((n : ℝ) / ((L : ℝ) + 1))) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hmass hLpos.le))
  have hunion : (⋃ ℓ ∈ Finset.Icc 1 M, B ℓ) = ⋃ k ∈ Finset.Icc (i + 1) (Φ (i + n)), A k := by
    simpa only [hiM] using biUnion_Icc_shift_eq A (i := i) (M := M)
  rw [← hunion]
  linarith

/-- Corollary 3.9 (`\label{cor:window-mixing}`, part (ii), eq. (13)) for the ambient sequence
coefficient $\alpha(L + 1)$. -/
theorem seqAlphaMixing_window_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {Φ : ℕ → ℕ} {i n L : ℕ}
    (hn : 1 ≤ n)
    (hA : ∀ k ∈ Finset.Icc (i + 1) (Φ (i + n)), MeasurableSet (A k))
    (hΦ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ eventMassSum P A (Φ m)) :
    1 - Real.exp (-((n : ℝ) / ((L : ℝ) + 1))) -
      (⌈((Φ (i + n) - i : ℕ) : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) *
        seqAlphaMixing A P (L + 1) ≤
      P.real (⋃ k ∈ Finset.Icc (i + 1) (Φ (i + n)), A k) := by
  have hfin := finAlphaMixing_window_union_ge (L := L) hn hA hΦ
  have hle : finAlphaMixing A P (Φ (i + n)) (L + 1) ≤ seqAlphaMixing A P (L + 1) :=
    finAlphaMixing_le_seqAlphaMixing A P (Φ (i + n)) (L + 1)
  have hceil_nonneg : (0 : ℝ) ≤ (⌈((Φ (i + n) - i : ℕ) : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) := by
    have hdiv : (0 : ℝ) ≤ ((Φ (i + n) - i : ℕ) : ℝ) / ((L : ℝ) + 1) := by positivity
    exact hdiv.trans (Int.le_ceil _)
  nlinarith

/-- Section 4.1 (`\label{subsec:ex-mdep}`, lines 1340--1342): under $m$-dependence, setting
$L = m$ in Corollary 3.9 yields
$\mathbb{P}(\bigcup_{k=i+1}^{\Phi(i+n)} A_k) \ge 1 - \exp(-n / (m + 1))$. -/
theorem mDependent_window_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {A : ℕ → Set Ω} {Φ : ℕ → ℕ} {i n : ℕ}
    (hn : 1 ≤ n)
    (hA : ∀ k ∈ Finset.Icc (i + 1) (Φ (i + n)), MeasurableSet (A k))
    (hΦ : ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ eventMassSum P A (Φ r))
    (hm : IsPastFutureMDependent m A P) :
    1 - Real.exp (-((n : ℝ) / ((m : ℝ) + 1))) ≤
      P.real (⋃ k ∈ Finset.Icc (i + 1) (Φ (i + n)), A k) := by
  have h := finPhiMixing_window_union_ge (L := m) hn hA hΦ
  rw [finPhiMixing_eq_zero_of_isMDependent hm (Nat.lt_succ_self m), mul_zero, sub_zero,
    max_eq_left (Nat.cast_nonneg n)] at h
  exact h

end WindowBounds

end Papers.arxiv_2604_23791
