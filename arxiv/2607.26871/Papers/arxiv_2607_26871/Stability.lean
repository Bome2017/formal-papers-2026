module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26871.NearExtremalLemmas
public import Papers.arxiv_2607_26871.ProductBound

/-!
# Quantitative Stability for Biased Cross-Intersecting Families

Quantitative monotone upset reduction, star-center alignment, main linear stability theorem,
symmetric linear stability, resolution of the Suda–Tanaka–Tokushige $\sqrt{\varepsilon}$-stability
conjecture, and concrete non-degenerate joint non-vacuity checks on `Fin 3` for `arXiv:2607.26871`
(`arXiv:2607.26871v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.biasedMeasure_upset_diff_le`: quantitative monotone reduction
  bounding $\mu_{\mathbf{p}}(\mathcal{A}^\uparrow \setminus \mathcal{A}) \le \varepsilon$ and
  $\mu_{\mathbf{q}}(\mathcal{B}^\uparrow \setminus \mathcal{B}) \le \varepsilon$.
- `Papers.arxiv_2607_26871.star_alignment`: two approximate stars for cross-intersecting
  near-extremal families must share the same center $a = b$.
- `Papers.arxiv_2607_26871.exists_star_symmDiff_le_stabilityConst_mul`,
  `Papers.arxiv_2607_26871.main_stability_theorem`: main dimension-free linear stability theorem
  with explicit constant $c(p_1, q_1)$ for $0 < q_1 \le p_1 < 1 / 2$.
- `Papers.arxiv_2607_26871.symmStabilityConst`,
  `Papers.arxiv_2607_26871.exists_star_symmDiff_le_symmStabilityConst_mul`: symmetric linear
  stability removing the ordering hypothesis $q_1 \le p_1$.
- `Papers.arxiv_2607_26871.sttStabilityConst`,
  `Papers.arxiv_2607_26871.exists_star_symmDiff_lt_sttStabilityConst_mul_sqrt`,
  `Papers.arxiv_2607_26871.suda_tanaka_tokushige_stability`: strict $c \sqrt{\varepsilon}$
  stability confirming the Suda–Tanaka–Tokushige stability conjecture.
- `Papers.arxiv_2607_26871.fin3_nonStar_perturbed_stability_witness`,
  `Papers.arxiv_2607_26871.fin3_boundary_product_witness`: concrete inhomogeneous `Fin 3`
  non-vacuity witnesses for the product and stability theorems.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 1:  (lines 245–259),
    (lines 265–278), and Remark 1.6 (lines 285–339).
  - Section 3.2:  (lines 5441–5517) and
    (lines 5522–5743).
  - Section 3.3: Proof of Theorem `\ref{thm:main-stability}` (lines 5747–6085).
  - Section 4: Symmetric linear stability remark (lines 6160–6187).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open scoped symmDiff

/-! ### Quantitative monotone upset reduction -/

/-- Replacing near-extremal cross-intersecting families $\mathcal{A}, \mathcal{B}$ by their upward
closures $\mathcal{A}^\uparrow, \mathcal{B}^\uparrow$ increases each biased measure by at most
$\varepsilon$. -/
theorem biasedMeasure_upset_diff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p_vec q_vec : ι → ℝ}
    (hp : ∀ ℓ, p_vec ℓ ∈ Set.Ioo 0 (1 / 2))
    (hq : ∀ ℓ, q_vec ℓ ∈ Set.Ioo 0 (1 / 2))
    (hp_max : ∀ ℓ, p_vec ℓ ≤ p_vec i₁)
    (hq_max : ∀ ℓ, q_vec ℓ ≤ q_vec i₁)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    {𝒜 ℬ : Set (Finset ι)} (hcross : Set.CrossIntersecting 𝒜 ℬ)
    (hmeas : (1 - ε) * (p_vec i₁ * q_vec i₁) ≤
      biasedMeasure p_vec 𝒜 * biasedMeasure q_vec ℬ) :
    biasedMeasure p_vec (upset 𝒜 \ 𝒜) ≤ ε ∧
      biasedMeasure q_vec (upset ℬ \ ℬ) ≤ ε := by
  have hp_Icc : ∀ ℓ, p_vec ℓ ∈ Set.Icc 0 1 :=
    fun ℓ ↦ ⟨(hp ℓ).1.le, by linarith [(hp ℓ).2]⟩
  have hq_Icc : ∀ ℓ, q_vec ℓ ∈ Set.Icc 0 1 :=
    fun ℓ ↦ ⟨(hq ℓ).1.le, by linarith [(hq ℓ).2]⟩
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact ⟨(biasedMeasure_le_one hp_Icc _).trans hε1,
      (biasedMeasure_le_one hq_Icc _).trans hε1⟩
  · have hp_Ioc : ∀ ℓ, p_vec ℓ ∈ Set.Ioc 0 (1 / 2) :=
      fun ℓ ↦ ⟨(hp ℓ).1, (hp ℓ).2.le⟩
    have hq_Ioc : ∀ ℓ, q_vec ℓ ∈ Set.Ioc 0 (1 / 2) :=
      fun ℓ ↦ ⟨(hq ℓ).1, (hq ℓ).2.le⟩
    have hd₁ : ∀ ℓ, p_vec ℓ * q_vec ℓ ≤ p_vec i₁ * q_vec i₁ := fun ℓ ↦
      mul_le_mul (hp_max ℓ) (hq_max ℓ) (hq ℓ).1.le (hp i₁).1.le
    have hup_prod : biasedMeasure p_vec (upset 𝒜) * biasedMeasure q_vec (upset ℬ) ≤
        p_vec i₁ * q_vec i₁ :=
      biasedMeasure_mul_le_of_crossIntersecting hp_Ioc hq_Ioc hd₁ (crossIntersecting_upset hcross)
    set a := biasedMeasure p_vec 𝒜
    set A := biasedMeasure p_vec (upset 𝒜)
    set b := biasedMeasure q_vec ℬ
    set B := biasedMeasure q_vec (upset ℬ)
    have ha0 : 0 ≤ a := biasedMeasure_nonneg hp_Icc 𝒜
    have hb0 : 0 ≤ b := biasedMeasure_nonneg hq_Icc ℬ
    have haA : a ≤ A := biasedMeasure_le_upset hp_Icc 𝒜
    have hbB : b ≤ B := biasedMeasure_le_upset hq_Icc ℬ
    have hA1 : A ≤ 1 := biasedMeasure_le_one hp_Icc (upset 𝒜)
    have hB1 : B ≤ 1 := biasedMeasure_le_one hq_Icc (upset ℬ)
    have hpq_pos : 0 < p_vec i₁ * q_vec i₁ := mul_pos (hp i₁).1 (hq i₁).1
    have hab_pos : 0 < a * b :=
      (mul_pos (sub_pos.mpr hε1) hpq_pos).trans_le hmeas
    have hA_pos : 0 < A := by nlinarith [hab_pos, hb0, haA]
    have hB_pos : 0 < B := by nlinarith [hab_pos, ha0, hbB]
    have hprod_AB : (1 - ε) * (A * B) ≤ a * b := by
      have h1 : (1 - ε) * (A * B) ≤ (1 - ε) * (p_vec i₁ * q_vec i₁) :=
        mul_le_mul_of_nonneg_left hup_prod (sub_nonneg.mpr hε1.le)
      exact h1.trans hmeas
    have hdiffA : A - a ≤ ε := by
      have hab_le_aB : a * b ≤ a * B := mul_le_mul_of_nonneg_left hbB ha0
      have hAB_le_aB : (1 - ε) * A * B ≤ a * B := by linarith [hprod_AB, hab_le_aB]
      have hA_le : (1 - ε) * A ≤ a := le_of_mul_le_mul_right hAB_le_aB hB_pos
      have hεA_le : ε * A ≤ ε := mul_le_of_le_one_right hε0 hA1
      linarith
    have hdiffB : B - b ≤ ε := by
      have hab_le_Ab : a * b ≤ A * b := mul_le_mul_of_nonneg_right haA hb0
      have hAB_le_Ab : A * ((1 - ε) * B) ≤ A * b := by linarith [hprod_AB, hab_le_Ab]
      have hB_le : (1 - ε) * B ≤ b := le_of_mul_le_mul_left hAB_le_Ab hA_pos
      have hεB_le : ε * B ≤ ε := mul_le_of_le_one_right hε0 hB1
      linarith
    rw [biasedMeasure_diff_of_subset p_vec (subset_upset 𝒜),
      biasedMeasure_diff_of_subset q_vec (subset_upset ℬ)]
    exact ⟨hdiffA, hdiffB⟩

/-! ### Star-center alignment -/

/-- If $\mathcal{A}, \mathcal{B}$ are cross-intersecting, close within $\delta \in (0, \delta_0)$
to stars $\mathcal{S}_a, \mathcal{S}_b$, and satisfy
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \ge (1 - \delta) p q$, then the two
stars have the same center $a = b$. -/
theorem star_alignment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2)
    {p_vec q_vec : ι → ℝ}
    (hp_vec : ∀ ℓ, 0 < p_vec ℓ ∧ p_vec ℓ ≤ p)
    (hq_vec : ∀ ℓ, 0 < q_vec ℓ ∧ q_vec ℓ ≤ q)
    {𝒜 ℬ : Set (Finset ι)} (hcross : Set.CrossIntersecting 𝒜 ℬ)
    {a b : ι} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < starAlignDelta0 p q)
    (h𝒜_star : biasedMeasure p_vec (𝒜 ∆ starFamily a) ≤ δ)
    (hℬ_star : biasedMeasure q_vec (ℬ ∆ starFamily b) ≤ δ)
    (hmeas : (1 - δ) * (p * q) ≤ biasedMeasure p_vec 𝒜 * biasedMeasure q_vec ℬ) :
    a = b := by
  by_contra hab
  obtain ⟨hC_gt, hD_gt⟩ :=
    sqrt_lt_pairSlice_biasedMeasure hq hqp hp hp_vec hq_vec hab hδ0 hδ h𝒜_star hℬ_star hmeas
  have hp0 : 0 < p := hq.trans_le hqp
  have hpq : 0 < p * q := mul_pos hp0 hq
  have hsqrt_pos : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr hpq
  have hne : Nonempty ↥(puncturedPair a b) :=
    nonempty_puncturedPair_of_pos_pairSlice hab hcross (hsqrt_pos.trans hC_gt)
      (hsqrt_pos.trans hD_gt)
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ↥(puncturedPair a b))
      (fun x ↦ p_vec x.1 * q_vec x.1) Finset.univ_nonempty
  have hp_N : ∀ x : ↥(puncturedPair a b), p_vec x.1 ∈ Set.Ioc 0 (1 / 2) :=
    fun x ↦ ⟨(hp_vec x.1).1, (hp_vec x.1).2.trans hp.le⟩
  have hq_N : ∀ x : ↥(puncturedPair a b), q_vec x.1 ∈ Set.Ioc 0 (1 / 2) :=
    fun x ↦ ⟨(hq_vec x.1).1, ((hq_vec x.1).2.trans hqp).trans hp.le⟩
  have hslice_prod :
      biasedMeasure (fun x : ↥(puncturedPair a b) ↦ p_vec x.1)
        (pairSlice (puncturedPair a b) a 𝒜) *
      biasedMeasure (fun x : ↥(puncturedPair a b) ↦ q_vec x.1)
        (pairSlice (puncturedPair a b) b ℬ) ≤ p_vec i_max.1 * q_vec i_max.1 :=
    biasedMeasure_mul_le_of_crossIntersecting hp_N hq_N
      (fun x ↦ hi_max x (Finset.mem_univ x)) (crossIntersecting_pairSlice hab hcross)
  have himax_le : p_vec i_max.1 * q_vec i_max.1 ≤ p * q :=
    mul_le_mul (hp_vec i_max.1).2 (hq_vec i_max.1).2 (hq_vec i_max.1).1.le hp0.le
  have hprod_gt : p * q <
      biasedMeasure (fun x : ↥(puncturedPair a b) ↦ p_vec x.1)
        (pairSlice (puncturedPair a b) a 𝒜) *
      biasedMeasure (fun x : ↥(puncturedPair a b) ↦ q_vec x.1)
        (pairSlice (puncturedPair a b) b ℬ) := by
    calc p * q = Real.sqrt (p * q) * Real.sqrt (p * q) := (Real.mul_self_sqrt hpq.le).symm
      _ < _ := mul_lt_mul'' hC_gt hD_gt hsqrt_pos.le hsqrt_pos.le
  linarith

/-! ### Main linear stability theorem -/

/-- Exclusion of $\emptyset$, $2^\iota$, and $\overline{\mathcal{S}}_a$ among one-coordinate
approximants to an increasing family $\mathcal{F}$ pinched in $[\rho_0, 1 - \rho_0]$ when
$2 \delta < \rho_0$. -/
private theorem exists_starFamily_of_isOneCoordFamily {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Ioo 0 (1 / 2))
    {ℱ ℋ : Set (Finset ι)} (hℱ : IsUpperSet ℱ)
    {ρ₀ δ : ℝ} (hδ0 : 0 < δ) (h2δ : 2 * δ < ρ₀)
    (hℱ_lo : ρ₀ ≤ biasedMeasure r ℱ) (hℱ_hi : biasedMeasure r ℱ ≤ 1 - ρ₀)
    (hℋ : IsOneCoordFamily ℋ) (hdist : biasedMeasure r (ℱ ∆ ℋ) ≤ δ) :
    ∃ a : ι, ℋ = starFamily a := by
  have huniv_symm : ℱ ∆ (Set.univ : Set (Finset ι)) = ℱᶜ := by
    ext A
    by_cases hA : A ∈ ℱ <;> simp [symmDiff, hA]
  rcases isOneCoordFamily_iff.mp hℋ with rfl | rfl | ⟨a, rfl | rfl⟩
  · have hbot : ℱ ∆ (∅ : Set (Finset ι)) = ℱ := symmDiff_bot ℱ
    rw [hbot] at hdist
    linarith
  · rw [huniv_symm, biasedMeasure_compl] at hdist
    linarith
  · exact ⟨a, rfl⟩
  · have hanti := biasedMeasure_symmDiff_univ_le_two_mul_of_antiStar hr hℱ a hdist
    rw [huniv_symm, biasedMeasure_compl] at hanti
    linarith

/-- Symmetric difference triangle bound for passing from an upward closure $\mathcal{F}^\uparrow$
back to $\mathcal{F} \subseteq \mathcal{F}^\uparrow$:
$\mathcal{F} \triangle \mathcal{S}_j \subseteq
(\mathcal{F}^\uparrow \triangle \mathcal{S}_j) \cup (\mathcal{F}^\uparrow \setminus \mathcal{F})$.
-/
private theorem symmDiff_subset_upset_symmDiff_union_diff {ι : Type*}
    (ℱ : Set (Finset ι)) (j : ι) :
    ℱ ∆ starFamily j ⊆ (upset ℱ ∆ starFamily j) ∪ (upset ℱ \ ℱ) := by
  intro X hX
  rcases hX with ⟨hXℱ, hXS⟩ | ⟨hXS, hXℱ⟩
  · exact Or.inl (Or.inl ⟨subset_upset ℱ hXℱ, hXS⟩)
  · by_cases hXup : X ∈ upset ℱ
    · exact Or.inr ⟨hXup, hXℱ⟩
    · exact Or.inl (Or.inr ⟨hXS, hXup⟩)

/-- Main linear stability theorem with explicit dimension-free constant
`stabilityConst (p i₁) (q i₁)`: if $\mathbf{p}, \mathbf{q} \in (0, 1/2)^\iota$ attain their
maxima at $i_1$ with $q_{i_1} \le p_{i_1}$ and cross-intersecting $\mathcal{A}, \mathcal{B}$
satisfy $\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \ge
(1 - \varepsilon) p_{i_1} q_{i_1}$, then some star $\mathcal{S}_j$ satisfies
$\max\{\mu_{\mathbf{p}}(\mathcal{A} \triangle \mathcal{S}_j),
\mu_{\mathbf{q}}(\mathcal{B} \triangle \mathcal{S}_j)\} \le c(p_{i_1}, q_{i_1}) \varepsilon$. -/
theorem exists_star_symmDiff_le_stabilityConst_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ j, p j ∈ Set.Ioo 0 (1 / 2))
    (hq : ∀ j, q j ∈ Set.Ioo 0 (1 / 2))
    (hp_max : ∀ j, p j ≤ p i₁)
    (hq_max : ∀ j, q j ≤ q i₁)
    (hqp : q i₁ ≤ p i₁)
    {ε : ℝ} {𝒜 ℬ : Set (Finset ι)}
    (hcross : Set.CrossIntersecting 𝒜 ℬ)
    (hmeas : (1 - ε) * (p i₁ * q i₁) ≤ biasedMeasure p 𝒜 * biasedMeasure q ℬ) :
    ∃ j : ι, max (biasedMeasure p (𝒜 ∆ starFamily j))
      (biasedMeasure q (ℬ ∆ starFamily j)) ≤ stabilityConst (p i₁) (q i₁) * ε := by
  set p₁ := p i₁
  set q₁ := q i₁
  have hp₁0 : 0 < p₁ := (hp i₁).1
  have hp₁_half : p₁ < 1 / 2 := (hp i₁).2
  have hq₁0 : 0 < q₁ := (hq i₁).1
  have hq₁_half : q₁ < 1 / 2 := (hq i₁).2
  have hpq_pos : 0 < p₁ * q₁ := mul_pos hp₁0 hq₁0
  have hp_Ioc : ∀ j, p j ∈ Set.Ioc 0 (1 / 2) := fun j ↦ ⟨(hp j).1, (hp j).2.le⟩
  have hq_Ioc : ∀ j, q j ∈ Set.Ioc 0 (1 / 2) := fun j ↦ ⟨(hq j).1, (hq j).2.le⟩
  have hp_Icc : ∀ j, p j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hp j).1.le, by linarith [(hp j).2]⟩
  have hq_Icc : ∀ j, q j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hq j).1.le, by linarith [(hq j).2]⟩
  have hd₁ : ∀ j, p j * q j ≤ p₁ * q₁ :=
    fun j ↦ mul_le_mul (hp_max j) (hq_max j) (hq j).1.le hp₁0.le
  have hprod_upper : biasedMeasure p 𝒜 * biasedMeasure q ℬ ≤ p₁ * q₁ :=
    biasedMeasure_mul_le_of_crossIntersecting hp_Ioc hq_Ioc hd₁ hcross
  rcases lt_trichotomy ε 0 with hε_neg | rfl | hε_pos
  · exfalso
    nlinarith [hmeas, hprod_upper, hpq_pos, hε_neg]
  · have hlt4 : p₁ * q₁ < 1 / 4 := by nlinarith
    have heq : biasedMeasure p 𝒜 * biasedMeasure q ℬ = p₁ * q₁ := by linarith
    obtain ⟨j, _, rfl, rfl⟩ :=
      (biasedMeasure_mul_eq_iff_of_lt_quarter hp_Ioc hq_Ioc hd₁ hlt4 hcross).mp heq
    refine ⟨j, ?_⟩
    simp
  · rcases lt_or_ge ε (stabilityEps0 p₁ q₁) with hε_lt | hε_ge
    · -- Small-deficit regime 0 < ε < ε₀(p₁, q₁)
      set 𝒜' := upset 𝒜
      set ℬ' := upset ℬ
      have h𝒜'_up : IsUpperSet 𝒜' := isUpperSet_upset 𝒜
      have hℬ'_up : IsUpperSet ℬ' := isUpperSet_upset ℬ
      have hcross' : Set.CrossIntersecting 𝒜' ℬ' := crossIntersecting_upset hcross
      have hmeas' : (1 - ε) * (p₁ * q₁) ≤ biasedMeasure p 𝒜' * biasedMeasure q ℬ' :=
        hmeas.trans (mul_le_mul (biasedMeasure_le_upset hp_Icc 𝒜)
          (biasedMeasure_le_upset hq_Icc ℬ) (biasedMeasure_nonneg hq_Icc ℬ)
          (biasedMeasure_nonneg hp_Icc 𝒜'))
      obtain ⟨hupsetA, hupsetB⟩ :=
        biasedMeasure_upset_diff_le hp hq hp_max hq_max hε_pos.le hcross hmeas
      have hε_half : ε ≤ 1 / 2 := (hε_lt.trans_le (stabilityEps0_le_half p₁ q₁)).le
      have hε_lt1 : ε < 1 := by linarith
      have hp_vec : ∀ j, 0 < p j ∧ p j ≤ p₁ := fun j ↦ ⟨(hp j).1, hp_max j⟩
      have hq_vec : ∀ j, 0 < q j ∧ q j ≤ q₁ := fun j ↦ ⟨(hq j).1, hq_max j⟩
      have hw_sum : fourierWeightGtOne p (𝒜'.indicator 1) +
          fourierWeightGtOne q (ℬ'.indicator 1) ≤ sdpHighDegConst p₁ q₁ * ε :=
        fourierWeightGtOne_add_le_of_crossIntersecting hq₁0 hqp hp₁_half hp_vec hq_vec
          hε_pos.le hε_lt1 hcross' hmeas'
      obtain ⟨hA'_lo, hA'_hi, hB'_lo, hB'_hi, hvarA', hvarB'⟩ :=
        nearExtremal_measure_and_variance_bounds hq₁0 hqp hp₁_half hp_vec hq_vec
          h𝒜'_up hℬ'_up hcross' hε_half hmeas'
      set ρ₀ := p₁ * q₁ / 2
      set σ := ρ₀ * (1 - ρ₀)
      have hρ₀_pos : 0 < ρ₀ := by positivity
      have hρ₀_lt_one : ρ₀ < 1 := by nlinarith
      have hσ_pos : 0 < σ := mul_pos hρ₀_pos (sub_pos.mpr hρ₀_lt_one)
      have hp_Ioo1 : ∀ j, p j ∈ Set.Ioo 0 1 := fun j ↦ ⟨(hp j).1, by linarith [(hp j).2]⟩
      have hq_Ioo1 : ∀ j, q j ∈ Set.Ioo 0 1 := fun j ↦ ⟨(hq j).1, by linarith [(hq j).2]⟩
      obtain ⟨ℋ₁, hℋ₁_one, hℋ₁_dist⟩ := exists_one_coord_approx hp_Ioo1
        (hρ₀_pos.trans_le hA'_lo) (hA'_hi.trans_lt (by linarith))
      obtain ⟨ℋ₂, hℋ₂_one, hℋ₂_dist⟩ := exists_one_coord_approx hq_Ioo1
        (hρ₀_pos.trans_le hB'_lo) (hB'_hi.trans_lt (by linarith))
      set Cstar := stabilityCStar p₁ q₁
      set δ := Cstar * ε
      have hCstar_pos : 0 < Cstar := stabilityCStar_pos p₁ q₁
      have hδ0 : 0 < δ := mul_pos hCstar_pos hε_pos
      have hsum_δ : biasedMeasure p (𝒜' ∆ ℋ₁) + biasedMeasure q (ℬ' ∆ ℋ₂) ≤ δ := by
        have hW₁_nn : 0 ≤ fourierWeightGtOne p (𝒜'.indicator 1) :=
          fourierWeightGtOne_nonneg p _
        have hW₂_nn : 0 ≤ fourierWeightGtOne q (ℬ'.indicator 1) :=
          fourierWeightGtOne_nonneg q _
        have hd₁_le : 3201 / biasedVariance p (𝒜'.indicator 1) *
            fourierWeightGtOne p (𝒜'.indicator 1) ≤
            3201 / σ * fourierWeightGtOne p (𝒜'.indicator 1) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) hσ_pos hvarA') hW₁_nn
        have hd₂_le : 3201 / biasedVariance q (ℬ'.indicator 1) *
            fourierWeightGtOne q (ℬ'.indicator 1) ≤
            3201 / σ * fourierWeightGtOne q (ℬ'.indicator 1) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) hσ_pos hvarB') hW₂_nn
        calc biasedMeasure p (𝒜' ∆ ℋ₁) + biasedMeasure q (ℬ' ∆ ℋ₂)
            ≤ 3201 / σ * (fourierWeightGtOne p (𝒜'.indicator 1) +
                fourierWeightGtOne q (ℬ'.indicator 1)) := by
              linarith [hℋ₁_dist, hℋ₂_dist, hd₁_le, hd₂_le]
          _ ≤ 3201 / σ * (sdpHighDegConst p₁ q₁ * ε) :=
              mul_le_mul_of_nonneg_left hw_sum (by positivity)
          _ = (3201 * sdpHighDegConst p₁ q₁ / σ) * ε := by ring
          _ ≤ Cstar * ε :=
              mul_le_mul_of_nonneg_right (le_stabilityCStar p₁ q₁) hε_pos.le
      have hℋ₁_le_δ : biasedMeasure p (𝒜' ∆ ℋ₁) ≤ δ := by
        linarith [hsum_δ, biasedMeasure_nonneg hq_Icc (ℬ' ∆ ℋ₂)]
      have hℋ₂_le_δ : biasedMeasure q (ℬ' ∆ ℋ₂) ≤ δ := by
        linarith [hsum_δ, biasedMeasure_nonneg hp_Icc (𝒜' ∆ ℋ₁)]
      have hε_min : ε < min (ρ₀ / (2 * Cstar)) (starAlignDelta0 p₁ q₁ / Cstar) :=
        hε_lt.trans_le (by rw [stabilityEps0_def]; exact min_le_right _ _)
      have h2δ_lt : 2 * δ < ρ₀ := by
        have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * Cstar)).mp
          (hε_min.trans_le (min_le_left _ _))
        linarith
      have hδ_lt_δ0 : δ < starAlignDelta0 p₁ q₁ := by
        have hlt := (lt_div_iff₀ hCstar_pos).mp (hε_min.trans_le (min_le_right _ _))
        linarith
      obtain ⟨a, rfl⟩ := exists_starFamily_of_isOneCoordFamily hp h𝒜'_up hδ0 h2δ_lt
        hA'_lo hA'_hi hℋ₁_one hℋ₁_le_δ
      obtain ⟨b, rfl⟩ := exists_starFamily_of_isOneCoordFamily hq hℬ'_up hδ0 h2δ_lt
        hB'_lo hB'_hi hℋ₂_one hℋ₂_le_δ
      have hε_le_δ : ε ≤ δ := by
        have h1C : 1 ≤ Cstar := one_le_stabilityCStar p₁ q₁
        nlinarith
      have hmeas'_δ : (1 - δ) * (p₁ * q₁) ≤ biasedMeasure p 𝒜' * biasedMeasure q ℬ' := by
        have h1 : (1 - δ) * (p₁ * q₁) ≤ (1 - ε) * (p₁ * q₁) :=
          mul_le_mul_of_nonneg_right (by linarith) hpq_pos.le
        exact h1.trans hmeas'
      have hab_eq : a = b :=
        star_alignment hq₁0 hqp hp₁_half hp_vec hq_vec hcross' hδ0 hδ_lt_δ0
          hℋ₁_le_δ hℋ₂_le_δ hmeas'_δ
      subst hab_eq
      refine ⟨a, max_le ?_ ?_⟩
      · calc biasedMeasure p (𝒜 ∆ starFamily a)
            ≤ biasedMeasure p ((𝒜' ∆ starFamily a) ∪ (𝒜' \ 𝒜)) :=
              biasedMeasure_mono hp_Icc (symmDiff_subset_upset_symmDiff_union_diff 𝒜 a)
          _ ≤ biasedMeasure p (𝒜' ∆ starFamily a) + biasedMeasure p (𝒜' \ 𝒜) :=
              biasedMeasure_union_le hp_Icc _ _
          _ ≤ δ + ε := add_le_add hℋ₁_le_δ hupsetA
          _ = (Cstar + 1) * ε := by ring
          _ ≤ stabilityConst p₁ q₁ * ε :=
              mul_le_mul_of_nonneg_right (add_one_le_stabilityConst p₁ q₁) hε_pos.le
      · calc biasedMeasure q (ℬ ∆ starFamily a)
            ≤ biasedMeasure q ((ℬ' ∆ starFamily a) ∪ (ℬ' \ ℬ)) :=
              biasedMeasure_mono hq_Icc (symmDiff_subset_upset_symmDiff_union_diff ℬ a)
          _ ≤ biasedMeasure q (ℬ' ∆ starFamily a) + biasedMeasure q (ℬ' \ ℬ) :=
              biasedMeasure_union_le hq_Icc _ _
          _ ≤ δ + ε := add_le_add hℋ₂_le_δ hupsetB
          _ = (Cstar + 1) * ε := by ring
          _ ≤ stabilityConst p₁ q₁ * ε :=
              mul_le_mul_of_nonneg_right (add_one_le_stabilityConst p₁ q₁) hε_pos.le
    · -- Large-deficit regime ε ≥ ε₀(p₁, q₁)
      refine ⟨i₁, ?_⟩
      have hmax_le1 : max (biasedMeasure p (𝒜 ∆ starFamily i₁))
          (biasedMeasure q (ℬ ∆ starFamily i₁)) ≤ 1 :=
        max_le (biasedMeasure_le_one hp_Icc _) (biasedMeasure_le_one hq_Icc _)
      have hε0_pos : 0 < stabilityEps0 p₁ q₁ := stabilityEps0_pos hq₁0 hqp hp₁_half
      have h1_le_cε0 : 1 ≤ stabilityConst p₁ q₁ * stabilityEps0 p₁ q₁ := by
        have hdiv := one_div_stabilityEps0_le_stabilityConst p₁ q₁
        have hm := mul_le_mul_of_nonneg_right hdiv hε0_pos.le
        have hcancel : 1 / stabilityEps0 p₁ q₁ * stabilityEps0 p₁ q₁ = 1 :=
          one_div_mul_cancel hε0_pos.ne'
        linarith
      have hc_pos : 0 < stabilityConst p₁ q₁ := stabilityConst_pos hq₁0 hqp hp₁_half
      exact hmax_le1.trans (h1_le_cε0.trans (mul_le_mul_of_nonneg_left hε_ge hc_pos.le))

/-- Dimension-free existential formulation of the main linear stability theorem: for fixed
$0 < q_1 \le p_1 < 1 / 2$, there exists a constant $c = c(p_1, q_1) > 0$ depending only on
$p_1$ and $q_1$ that governs all finite coordinate sets $\iota$, all probability vectors
$\mathbf{p}, \mathbf{q} \in (0, 1/2)^\iota$ with maxima $p_{i_1} = p_1$ and $q_{i_1} = q_1$,
all $\varepsilon \in \mathbb{R}$, and all cross-intersecting families
$\mathcal{A}, \mathcal{B} \subseteq 2^\iota$. -/
theorem main_stability_theorem.{u} {p₁ q₁ : ℝ}
    (hq₁ : 0 < q₁) (hqp : q₁ ≤ p₁) (hp₁ : p₁ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (i₁ : ι) (p q : ι → ℝ),
        (∀ j, p j ∈ Set.Ioo 0 (1 / 2)) →
        (∀ j, q j ∈ Set.Ioo 0 (1 / 2)) →
        p i₁ = p₁ → q i₁ = q₁ →
        (∀ j, p j ≤ p i₁) → (∀ j, q j ≤ q i₁) →
        ∀ (ε : ℝ) (𝒜 ℬ : Set (Finset ι)),
          Set.CrossIntersecting 𝒜 ℬ →
          (1 - ε) * (p i₁ * q i₁) ≤ biasedMeasure p 𝒜 * biasedMeasure q ℬ →
          ∃ j : ι, max (biasedMeasure p (𝒜 ∆ starFamily j))
            (biasedMeasure q (ℬ ∆ starFamily j)) ≤ c * ε := by
  refine ⟨stabilityConst p₁ q₁, stabilityConst_pos hq₁ hqp hp₁, ?_⟩
  intro ι _ _ i₁ p q hp hq hp_eq hq_eq hp_max hq_max ε 𝒜 ℬ hcross hmeas
  subst hp_eq
  subst hq_eq
  exact exists_star_symmDiff_le_stabilityConst_mul hp hq hp_max hq_max hqp hcross hmeas

/-! ### Symmetric linear stability and Suda–Tanaka–Tokushige $\sqrt{\varepsilon}$-stability -/

/-- Symmetrized linear stability constant
$c_{\mathrm{sym}}(p_1, q_1) = c(\max\{p_1, q_1\}, \min\{p_1, q_1\})$. -/
def symmStabilityConst (p₁ q₁ : ℝ) : ℝ :=
  stabilityConst (max p₁ q₁) (min p₁ q₁)

/-- Unfolding equation for `symmStabilityConst`. -/
theorem symmStabilityConst_def (p₁ q₁ : ℝ) :
    symmStabilityConst p₁ q₁ = stabilityConst (max p₁ q₁) (min p₁ q₁) := by
  rfl

/-- Symmetry `symmStabilityConst p₁ q₁ = symmStabilityConst q₁ p₁`. -/
theorem symmStabilityConst_comm (p₁ q₁ : ℝ) :
    symmStabilityConst p₁ q₁ = symmStabilityConst q₁ p₁ := by
  simp [symmStabilityConst, max_comm, min_comm]

/-- Positivity of `symmStabilityConst p₁ q₁` for $p_1, q_1 \in (0, 1/2)$. -/
theorem symmStabilityConst_pos {p₁ q₁ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioo 0 (1 / 2)) (hq₁ : q₁ ∈ Set.Ioo 0 (1 / 2)) :
    0 < symmStabilityConst p₁ q₁ :=
  stabilityConst_pos (lt_min hp₁.1 hq₁.1) min_le_max (max_lt hp₁.2 hq₁.2)

/-- Symmetric linear stability without assuming $q_{i_1} \le p_{i_1}$. -/
theorem exists_star_symmDiff_le_symmStabilityConst_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ j, p j ∈ Set.Ioo 0 (1 / 2))
    (hq : ∀ j, q j ∈ Set.Ioo 0 (1 / 2))
    (hp_max : ∀ j, p j ≤ p i₁)
    (hq_max : ∀ j, q j ≤ q i₁)
    {ε : ℝ} {𝒜 ℬ : Set (Finset ι)}
    (hcross : Set.CrossIntersecting 𝒜 ℬ)
    (hmeas : (1 - ε) * (p i₁ * q i₁) ≤ biasedMeasure p 𝒜 * biasedMeasure q ℬ) :
    ∃ j : ι, max (biasedMeasure p (𝒜 ∆ starFamily j))
      (biasedMeasure q (ℬ ∆ starFamily j)) ≤ symmStabilityConst (p i₁) (q i₁) * ε := by
  rcases le_total (q i₁) (p i₁) with hqp | hpq
  · obtain ⟨j, hj⟩ :=
      exists_star_symmDiff_le_stabilityConst_mul hp hq hp_max hq_max hqp hcross hmeas
    refine ⟨j, ?_⟩
    simpa [symmStabilityConst, max_eq_left hqp, min_eq_right hqp] using hj
  · have hmeas_symm : (1 - ε) * (q i₁ * p i₁) ≤ biasedMeasure q ℬ * biasedMeasure p 𝒜 := by
      linarith
    obtain ⟨j, hj⟩ := exists_star_symmDiff_le_stabilityConst_mul
      hq hp hq_max hp_max hpq hcross.symm hmeas_symm
    refine ⟨j, ?_⟩
    rw [max_comm] at hj
    simpa [symmStabilityConst, max_eq_right hpq, min_eq_left hpq] using hj

/-- Explicit constant $c_{\mathrm{STT}}(p_1, q_1) = \max\{c_{\mathrm{sym}}(p_1, q_1), 1\} + 1$
for the strict $\sqrt{\varepsilon}$-stability theorem. -/
def sttStabilityConst (p₁ q₁ : ℝ) : ℝ :=
  max (symmStabilityConst p₁ q₁) 1 + 1

/-- Unfolding equation for `sttStabilityConst`. -/
theorem sttStabilityConst_def (p₁ q₁ : ℝ) :
    sttStabilityConst p₁ q₁ = max (symmStabilityConst p₁ q₁) 1 + 1 := by
  rfl

/-- Positivity of `sttStabilityConst`. -/
theorem sttStabilityConst_pos (p₁ q₁ : ℝ) : 0 < sttStabilityConst p₁ q₁ := by
  rw [sttStabilityConst_def]
  have h1 : (1 : ℝ) ≤ max (symmStabilityConst p₁ q₁) 1 := le_max_right _ _
  linarith

/-- Explicit-constant form of the Suda–Tanaka–Tokushige stability conjecture: under strict
product lower bound $\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) >
(1 - \varepsilon) p_{i_1} q_{i_1}$, automatically $\varepsilon > 0$ and some star $\mathcal{S}_j$
satisfies $\max\{\mu_{\mathbf{p}}(\mathcal{A} \triangle \mathcal{S}_j),
\mu_{\mathbf{q}}(\mathcal{B} \triangle \mathcal{S}_j)\} <
c_{\mathrm{STT}}(p_{i_1}, q_{i_1}) \sqrt{\varepsilon}$. -/
theorem exists_star_symmDiff_lt_sttStabilityConst_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ j, p j ∈ Set.Ioo 0 (1 / 2))
    (hq : ∀ j, q j ∈ Set.Ioo 0 (1 / 2))
    (hp_max : ∀ j, p j ≤ p i₁)
    (hq_max : ∀ j, q j ≤ q i₁)
    {ε : ℝ} {𝒜 ℬ : Set (Finset ι)}
    (hcross : Set.CrossIntersecting 𝒜 ℬ)
    (hmeas : (1 - ε) * (p i₁ * q i₁) < biasedMeasure p 𝒜 * biasedMeasure q ℬ) :
    0 < ε ∧ ∃ j : ι, max (biasedMeasure p (𝒜 ∆ starFamily j))
      (biasedMeasure q (ℬ ∆ starFamily j)) < sttStabilityConst (p i₁) (q i₁) * Real.sqrt ε := by
  have hp_Ioc : ∀ j, p j ∈ Set.Ioc 0 (1 / 2) := fun j ↦ ⟨(hp j).1, (hp j).2.le⟩
  have hq_Ioc : ∀ j, q j ∈ Set.Ioc 0 (1 / 2) := fun j ↦ ⟨(hq j).1, (hq j).2.le⟩
  have hp_Icc : ∀ j, p j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hp j).1.le, by linarith [(hp j).2]⟩
  have hq_Icc : ∀ j, q j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hq j).1.le, by linarith [(hq j).2]⟩
  have hd₁ : ∀ j, p j * q j ≤ p i₁ * q i₁ :=
    fun j ↦ mul_le_mul (hp_max j) (hq_max j) (hq j).1.le (hp i₁).1.le
  have hprod_upper : biasedMeasure p 𝒜 * biasedMeasure q ℬ ≤ p i₁ * q i₁ :=
    biasedMeasure_mul_le_of_crossIntersecting hp_Ioc hq_Ioc hd₁ hcross
  have hpq_pos : 0 < p i₁ * q i₁ := mul_pos (hp i₁).1 (hq i₁).1
  have hε_pos : 0 < ε := by nlinarith [hmeas, hprod_upper, hpq_pos]
  refine ⟨hε_pos, ?_⟩
  obtain ⟨j, hj⟩ :=
    exists_star_symmDiff_le_symmStabilityConst_mul hp hq hp_max hq_max hcross hmeas.le
  refine ⟨j, ?_⟩
  set c₁ := symmStabilityConst (p i₁) (q i₁)
  set c := sttStabilityConst (p i₁) (q i₁)
  have hc₁_pos : 0 < c₁ := symmStabilityConst_pos (hp i₁) (hq i₁)
  have hc₁_lt_c : c₁ < c := by
    dsimp only [c]
    rw [sttStabilityConst_def]
    linarith [le_max_left c₁ 1]
  have h1_lt_c : 1 < c := by
    dsimp only [c]
    rw [sttStabilityConst_def]
    linarith [le_max_right c₁ 1]
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  rcases lt_or_ge ε 1 with hε_lt1 | hε_ge1
  · have hsqrt_lt1 : Real.sqrt ε < 1 := by
      calc Real.sqrt ε < Real.sqrt 1 := Real.sqrt_lt_sqrt hε_pos.le hε_lt1
        _ = 1 := Real.sqrt_one
    have hε_le_sqrt : ε ≤ Real.sqrt ε := by
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
        _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right hsqrt_lt1.le hsqrt_pos.le
        _ = Real.sqrt ε := one_mul _
    calc max (biasedMeasure p (𝒜 ∆ starFamily j)) (biasedMeasure q (ℬ ∆ starFamily j))
        ≤ c₁ * ε := hj
      _ ≤ c₁ * Real.sqrt ε := mul_le_mul_of_nonneg_left hε_le_sqrt hc₁_pos.le
      _ < c * Real.sqrt ε := mul_lt_mul_of_pos_right hc₁_lt_c hsqrt_pos
  · have h1_le_sqrt : 1 ≤ Real.sqrt ε := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hε_ge1
    have hD_le1 : max (biasedMeasure p (𝒜 ∆ starFamily j))
        (biasedMeasure q (ℬ ∆ starFamily j)) ≤ 1 :=
      max_le (biasedMeasure_le_one hp_Icc _) (biasedMeasure_le_one hq_Icc _)
    calc max (biasedMeasure p (𝒜 ∆ starFamily j)) (biasedMeasure q (ℬ ∆ starFamily j))
        ≤ 1 := hD_le1
      _ ≤ 1 * Real.sqrt ε := by linarith
      _ < c * Real.sqrt ε := mul_lt_mul_of_pos_right h1_lt_c hsqrt_pos

/-- Confirmation of the Suda–Tanaka–Tokushige stability conjecture:
for fixed $p_1, q_1 \in (0, 1/2)$, there exists a constant $c = c(p_1, q_1) > 0$ depending only
on $p_1$ and $q_1$ such that across all finite coordinate sets $\iota$, all probability vectors
$\mathbf{p}, \mathbf{q} \in (0, 1/2)^\iota$ with maxima $p_{i_1} = p_1$ and $q_{i_1} = q_1$,
all $\varepsilon \in \mathbb{R}$, and all cross-intersecting families
$\mathcal{A}, \mathcal{B} \subseteq 2^\iota$ satisfying
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) > (1 - \varepsilon) p_{i_1} q_{i_1}$,
one has $\varepsilon > 0$ and $\max\{\mu_{\mathbf{p}}(\mathcal{A} \triangle \mathcal{S}_j),
\mu_{\mathbf{q}}(\mathcal{B} \triangle \mathcal{S}_j)\} < c \sqrt{\varepsilon}$ for some
$j \in \iota$. -/
theorem suda_tanaka_tokushige_stability.{u} {p₁ q₁ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioo 0 (1 / 2)) (hq₁ : q₁ ∈ Set.Ioo 0 (1 / 2)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (i₁ : ι) (p q : ι → ℝ),
        (∀ j, p j ∈ Set.Ioo 0 (1 / 2)) →
        (∀ j, q j ∈ Set.Ioo 0 (1 / 2)) →
        p i₁ = p₁ → q i₁ = q₁ →
        (∀ j, p j ≤ p i₁) → (∀ j, q j ≤ q i₁) →
        ∀ (ε : ℝ) (𝒜 ℬ : Set (Finset ι)),
          Set.CrossIntersecting 𝒜 ℬ →
          (1 - ε) * (p i₁ * q i₁) < biasedMeasure p 𝒜 * biasedMeasure q ℬ →
          0 < ε ∧ ∃ j : ι, max (biasedMeasure p (𝒜 ∆ starFamily j))
            (biasedMeasure q (ℬ ∆ starFamily j)) < c * Real.sqrt ε := by
  refine ⟨sttStabilityConst p₁ q₁, sttStabilityConst_pos p₁ q₁, ?_⟩
  intro ι _ _ i₁ p q hp hq hp_eq hq_eq hp_max hq_max ε 𝒜 ℬ hcross hmeas
  subst hp_eq
  subst hq_eq
  exact exists_star_symmDiff_lt_sttStabilityConst_mul_sqrt hp hq hp_max hq_max hcross hmeas

/-! ### Intended-domain joint non-vacuity checks on `Fin 3` -/

/-- Concrete inhomogeneous non-star perturbation on `Fin 3` (`p = ![2/5, 1/4, 1/5]`,
`q = ![1/3, 3/10, 1/6]`, `𝒜 = starFamily 0 \ {{0}}`, `ℬ = starFamily 0 ∪ {{1, 2}}`) jointly
instantiating the hypotheses and conclusions of `main_product_theorem`,
`exists_star_symmDiff_le_stabilityConst_mul`, and
`exists_star_symmDiff_lt_sttStabilityConst_mul_sqrt` with genuinely non-star families. -/
theorem fin3_nonStar_perturbed_stability_witness :
    let p : Fin 3 → ℝ := ![2 / 5, 1 / 4, 1 / 5]
    let q : Fin 3 → ℝ := ![1 / 3, 3 / 10, 1 / 6]
    let 𝒜 : Set (Finset (Fin 3)) := starFamily 0 \ {({0} : Finset (Fin 3))}
    let ℬ : Set (Finset (Fin 3)) := starFamily 0 ∪ {({1, 2} : Finset (Fin 3))}
    let ε : ℝ := 3 / 5
    (∀ j, p j ∈ Set.Ioo 0 (1 / 2)) ∧
      (∀ j, q j ∈ Set.Ioo 0 (1 / 2)) ∧
      (∀ j, p j ≤ p 0) ∧ (∀ j, q j ≤ q 0) ∧ q 0 ≤ p 0 ∧
      Set.CrossIntersecting 𝒜 ℬ ∧
      (∀ j, 𝒜 ≠ starFamily j) ∧ (∀ j, ℬ ≠ starFamily j) ∧
      (1 - ε) * (p 0 * q 0) < biasedMeasure p 𝒜 * biasedMeasure q ℬ ∧
      biasedMeasure p 𝒜 * biasedMeasure q ℬ < p 0 * q 0 ∧
      (∃ j : Fin 3, max (biasedMeasure p (𝒜 ∆ starFamily j))
        (biasedMeasure q (ℬ ∆ starFamily j)) ≤ stabilityConst (p 0) (q 0) * ε) ∧
      (∃ j : Fin 3, max (biasedMeasure p (𝒜 ∆ starFamily j))
        (biasedMeasure q (ℬ ∆ starFamily j)) <
          sttStabilityConst (p 0) (q 0) * Real.sqrt ε) := by
  intro p q 𝒜 ℬ ε
  have hp : ∀ j, p j ∈ Set.Ioo 0 (1 / 2) := fun j ↦ by
    fin_cases j <;> simp [p] <;> norm_num
  have hq : ∀ j, q j ∈ Set.Ioo 0 (1 / 2) := fun j ↦ by
    fin_cases j <;> simp [q] <;> norm_num
  have hp_max : ∀ j, p j ≤ p 0 := fun j ↦ by
    fin_cases j <;> simp [p] <;> norm_num
  have hq_max : ∀ j, q j ≤ q 0 := fun j ↦ by
    fin_cases j <;> simp [q] <;> norm_num
  have hqp : q 0 ≤ p 0 := by simp [p, q]; norm_num
  have hcross : Set.CrossIntersecting 𝒜 ℬ := by
    intro A hA B hB hdisj
    rcases hA with ⟨hA0, hAne⟩
    rcases hB with hB0 | hB12
    · exact Finset.disjoint_left.mp hdisj (mem_starFamily.mp hA0) (mem_starFamily.mp hB0)
    · rw [Set.mem_singleton_iff] at hB12
      subst hB12
      have h0 : (0 : Fin 3) ∈ A := mem_starFamily.mp hA0
      have h1 : (1 : Fin 3) ∉ A := fun hx ↦ Finset.disjoint_left.mp hdisj hx (by decide)
      have h2 : (2 : Fin 3) ∉ A := fun hx ↦ Finset.disjoint_left.mp hdisj hx (by decide)
      apply hAne
      rw [Set.mem_singleton_iff]
      ext x
      fin_cases x <;> simp [h0, h1, h2]
  have h𝒜_nonStar : ∀ j : Fin 3, 𝒜 ≠ starFamily j := fun j hj ↦ by
    have hm := Set.ext_iff.mp hj
    fin_cases j <;> dsimp at hm
    · exact ((hm {0}).mpr (by simp)).2 rfl
    · have h1 := mem_starFamily.mp ((hm {0, 2}).mp ⟨by simp, by decide⟩)
      revert h1; decide
    · have h2 := mem_starFamily.mp ((hm {0, 1}).mp ⟨by simp, by decide⟩)
      revert h2; decide
  have hℬ_nonStar : ∀ j : Fin 3, ℬ ≠ starFamily j := fun j hj ↦ by
    have hm := Set.ext_iff.mp hj
    fin_cases j <;> dsimp at hm
    · have h0 := mem_starFamily.mp ((hm {1, 2}).mp (Or.inr rfl))
      revert h0; decide
    · have h1 := mem_starFamily.mp ((hm {0}).mp (Or.inl (by simp)))
      revert h1; decide
    · have h2 := mem_starFamily.mp ((hm {0}).mp (Or.inl (by simp)))
      revert h2; decide
  have hμA : biasedMeasure p 𝒜 = 4 / 25 := by
    have hsub : ({({0} : Finset (Fin 3))} : Set (Finset (Fin 3))) ⊆ starFamily 0 := by
      intro A hA; rw [Set.mem_singleton_iff] at hA; subst hA; simp
    rw [biasedMeasure_diff_of_subset p hsub, biasedMeasure_starFamily, biasedMeasure_singleton,
      biasedWeight_eq_prod_ite, Fin.prod_univ_three]
    norm_num [p]
  have hμB : biasedMeasure q ℬ = 11 / 30 := by
    have hu := biasedMeasure_union_add_inter q (starFamily 0) {({1, 2} : Finset (Fin 3))}
    have hinter : starFamily (0 : Fin 3) ∩ {({1, 2} : Finset (Fin 3))} = ∅ := by
      ext A
      simp only [Set.mem_inter_iff, mem_starFamily, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro h0 rfl; revert h0; decide
    rw [hinter, biasedMeasure_empty, add_zero, biasedMeasure_starFamily,
      biasedMeasure_singleton, biasedWeight_eq_prod_ite, Fin.prod_univ_three] at hu
    change biasedMeasure q ℬ = _ at hu
    rw [hu]; norm_num [q]
  have hmeas_lt : (1 - ε) * (p 0 * q 0) < biasedMeasure p 𝒜 * biasedMeasure q ℬ := by
    rw [hμA, hμB]; norm_num [p, q, ε]
  have hmeas_ub : biasedMeasure p 𝒜 * biasedMeasure q ℬ < p 0 * q 0 := by
    rw [hμA, hμB]; norm_num [p, q]
  exact ⟨hp, hq, hp_max, hq_max, hqp, hcross, h𝒜_nonStar, hℬ_nonStar, hmeas_lt, hmeas_ub,
    exists_star_symmDiff_le_stabilityConst_mul hp hq hp_max hq_max hqp hcross hmeas_lt.le,
    (exists_star_symmDiff_lt_sttStabilityConst_mul_sqrt hp hq hp_max hq_max hcross hmeas_lt).2⟩

/-- Concrete inhomogeneous boundary witness on `Fin 3` (`p = ![1/2, 1/2, 1/3]`,
`q = ![1/2, 1/2, 1/4]`) instantiating the boundary equality regime $p_0 q_0 = 1 / 4$ of
`main_product_theorem` with $I = \{0, 1\}$. -/
theorem fin3_boundary_product_witness :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 3]
    let q : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 4]
    (∀ i, p i ∈ Set.Ioc 0 (1 / 2)) ∧
      (∀ i, q i ∈ Set.Ioc 0 (1 / 2)) ∧
      (∀ i, p i * q i ≤ p 0 * q 0) ∧
      p 0 * q 0 = 1 / 4 ∧
      (maxProdCoords p q (p 0 * q 0)).Nonempty ∧
      biasedMeasure p (starFamily 0) * biasedMeasure q (starFamily 0) = p 0 * q 0 := by
  intro p q
  have hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2) := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2) := fun i ↦ by fin_cases i <;> norm_num [q]
  have hd : ∀ i, p i * q i ≤ p 0 * q 0 := fun i ↦ by fin_cases i <;> norm_num [p, q]
  have heq4 : p 0 * q 0 = 1 / 4 := by norm_num [p, q]
  have hmain := main_product_theorem hp hq hd (crossIntersecting_starFamily (0 : Fin 3))
  exact ⟨hp, hq, hd, heq4, (hmain.2.2 heq4).2.1, by simp [biasedMeasure_starFamily]⟩

end Papers.arxiv_2607_26871
