module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Prescribed realisation of
   longest runs in continued fractions", arXiv:2606.00505, https://arxiv.org/abs/2606.00505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00505.Projection

/-!
# Dimension Lower Bounds and Main Prescribed Longest-Run Theorems

Formalizes Section 6 and the proof of Theorem 1 and Corollaries 1–3 of Ying Wai Lee,
*Prescribed realisation of longest runs in continued fractions* (`arXiv:2606.00505`), together
with explicit admissible-function and joint non-vacuity witnesses:

1. **Proposition 4** (`dimension_lower_final`):
   $\dim_H \mathcal{K}_{\lambda,f,M,B} \ge \alpha \dim_H \mathcal{F}_B$ for `0 < α < M / (M + 1)`.
2. **Proposition 5** (`eventual_full_dimension`):
   $\dim_H \mathfrak{F}_{\lambda,f} = 1$.
3. **Main set and Theorem 1** (`prescribedDomSet`, `main_sn_final`):
   $\dim_H \mathfrak{E}_{\lambda,f} = 1$.
4. **Corollaries 1–3** (`coro1`, `coro2`, `coro3`, `\label{label:coro1}`–`\label{label:coro3}`):
   fixed-symbol exact growth, overall exact growth, and prescribed-symbol everywhere dominance.
5. **Non-vacuity and negative checks**: `isAdmissible_sqrt_succ`, `not_isAdmissible_succ`,
   `prescribedDomSet_nonempty`, and `local_holder_nonvacuity`.

## Main declarations

- `Papers.arxiv_2606_00505.dimension_lower_final`
- `Papers.arxiv_2606_00505.eventual_full_dimension`
- `Papers.arxiv_2606_00505.prescribedDomSet`
- `Papers.arxiv_2606_00505.main_sn_final`
- `Papers.arxiv_2606_00505.coro1`
- `Papers.arxiv_2606_00505.coro2`
- `Papers.arxiv_2606_00505.coro3`
- `Papers.arxiv_2606_00505.isAdmissible_sqrt_succ`
- `Papers.arxiv_2606_00505.not_isAdmissible_succ`
- `Papers.arxiv_2606_00505.prescribedDomSet_nonempty`
- `Papers.arxiv_2606_00505.local_holder_nonvacuity`

## Source correspondence

`main.tex` (`arXiv:2606.00505`): Section 2 (lines 141–188,
Theorem 1 and Corollaries 1–3) and Section 6 (lines 733–824, Propositions 4–5 and proof of
Theorem 1).

## Formalization Notes

None in Section 6; see `README.md#formalization-notes` for earlier cylinder-closure and
interval-bound notes in Sections 3 and 5.
-/

public section

open Filter GenContFract Set Topology
open scoped ENNReal

namespace Papers.arxiv_2606_00505

/-! ### Dimension Estimates (Propositions 4 and 5) -/

section DimensionEstimates

/-- **Proposition 4**: for `1 ≤ lam`, admissible `f`,
`1 ≤ M`, `lam + 2 ≤ B`, and `0 < α < M / (M + 1)`,
$\alpha \dim_H \mathcal{F}_B \le \dim_H \mathcal{K}_{\lambda,f,M,B}$. -/
theorem dimension_lower_final {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M B : ℕ} (hM : 1 ≤ M) (hB : lam + 2 ≤ B) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < (M : ℝ) / ((M : ℝ) + 1)) :
    ENNReal.ofReal α * dimH (boundedSet B) ≤ dimH (cantorSet lam f M B) := by
  obtain ⟨k₀, _, C, hC_pos, hprop⟩ := local_holder_final hlam hf hM hB hα0 hα1
  have hfin : (stageCylinders lam f M B k₀).Finite := stageCylinders_finite lam f M B k₀
  have hpart : cantorSet lam f M B = ⋃₀ stageCylinders lam f M B k₀ :=
    cantorSet_eq_sUnion_stageCylinders hlam f M hB k₀
  have hdim_sup : dimH (cantorSet lam f M B) = ⨆ J ∈ stageCylinders lam f M B k₀, dimH J := by
    rw [hpart, dimH_sUnion hfin.countable]
  obtain ⟨J, hJ⟩ := stageCylinders_nonempty lam f M (B := B) (by omega) k₀
  obtain ⟨U, hU, hJ_eq⟩ := mem_stageCylinders_iff.mp hJ
  obtain ⟨hsurj, hholder⟩ := (hprop J hJ).2 U hU hJ_eq
  have hfp_bounds : ∀ d ∈ freePrefix lam f M U k₀, 1 ≤ d ∧ d ≤ B :=
    mem_freePrefix_bounds fun i hi1 hik ↦ (hU i hi1 hik).2
  have hdim_word : dimH (boundedSet B) = dimH (wordCyl (freePrefix lam f M U k₀) ∩ boundedSet B) :=
    dimH_wordCyl_inter_boundedSet hfp_bounds
  have hdim_div : dimH (wordCyl (freePrefix lam f M U k₀) ∩ boundedSet B) ≤
      dimH J / ENNReal.ofReal α := by
    refine dimH_le_div_of_holderOn_surjective hα0 hC_pos hsurj.symm.subset fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (piMap lam f M x₁) (piMap lam f M x₂))
        ≤ ENNReal.ofReal (C * dist x₁ x₂ ^ α) :=
          ENNReal.ofReal_le_ofReal (hholder x₁ hx₁ x₂ hx₂)
      _ = ENNReal.ofReal C * ENNReal.ofReal (dist x₁ x₂ ^ α) := ENNReal.ofReal_mul hC_pos.le
      _ = ENNReal.ofReal C * ENNReal.ofReal (dist x₁ x₂) ^ α := by
          rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le]
  have hJ_lower : ENNReal.ofReal α * dimH (boundedSet B) ≤ dimH J :=
    ENNReal.mul_le_of_le_div' (hdim_word.symm ▸ hdim_div)
  have hJ_le_sup : dimH J ≤ ⨆ J' ∈ stageCylinders lam f M B k₀, dimH J' :=
    le_biSup dimH hJ
  exact hJ_lower.trans (hJ_le_sup.trans_eq hdim_sup.symm)

private lemma ennreal_mul_le_of_forall_lt {c : ℝ} (hc : 0 < c) {d y : ℝ≥0∞} (hd : d ≠ ⊤)
    (h : ∀ α : ℝ, 0 < α → α < c → ENNReal.ofReal α * d ≤ y) :
    ENNReal.ofReal c * d ≤ y := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne d 0 with rfl | hd0
  · simp at hlt
  · have hyd_lt : y / d < ENNReal.ofReal c := by
      rw [ENNReal.div_lt_iff (Or.inl hd0) (Or.inl hd)]
      exact hlt
    have hyd_ne_top : y / d ≠ ⊤ := (hyd_lt.trans_le le_top).ne_top
    have htoReal_lt : (y / d).toReal < c := by
      have h1 := (ENNReal.toReal_lt_toReal hyd_ne_top ENNReal.ofReal_ne_top).mpr hyd_lt
      rwa [ENNReal.toReal_ofReal hc.le] at h1
    let α : ℝ := max (c / 2) (((y / d).toReal + c) / 2)
    have hα0 : 0 < α := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hαc : α < c := max_lt (by linarith) (by linarith)
    have hyd_lt_α : y / d < ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_toReal hyd_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hα0).mpr
        (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have hy_lt : y < ENNReal.ofReal α * d :=
      (ENNReal.div_lt_iff (Or.inl hd0) (Or.inl hd)).mp hyd_lt_α
    exact (not_le_of_gt hy_lt) (h α hα0 hαc)

/-- **Proposition 5**: for `1 ≤ lam` and admissible `f`,
$\dim_H \mathfrak{F}_{\lambda,f} = 1$. -/
theorem eventual_full_dimension {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f) :
    dimH (eventualDomSet lam f) = 1 := by
  have hle1 : dimH (eventualDomSet lam f) ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  have hge_M : ∀ M : ℕ, 1 ≤ M →
      ENNReal.ofReal ((M : ℝ) / ((M : ℝ) + 1)) ≤ dimH (eventualDomSet lam f) := by
    intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) / ((M : ℝ) + 1) := by positivity
    have hstep : ∀ B : ℕ, lam + 2 ≤ B →
        ENNReal.ofReal ((M : ℝ) / ((M : ℝ) + 1)) * dimH (boundedSet B) ≤
          dimH (eventualDomSet lam f) := by
      intro B hB
      have hdim_le : dimH (cantorSet lam f M B) ≤ dimH (eventualDomSet lam f) :=
        dimH_mono (cantorSet_subset_eventualDomSet hlam hf hM hB)
      have hB_ne_top : dimH (boundedSet B) ≠ ⊤ :=
        ((dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ |>.trans_lt ENNReal.one_lt_top).ne
      exact ennreal_mul_le_of_forall_lt hM_pos hB_ne_top fun α hα0 hα1 ↦
        (dimension_lower_final hlam hf hM hB hα0 hα1).trans hdim_le
    have htend : Tendsto
        (fun B : ℕ ↦ ENNReal.ofReal ((M : ℝ) / ((M : ℝ) + 1)) * dimH (boundedSet B))
        atTop (𝓝 (ENNReal.ofReal ((M : ℝ) / ((M : ℝ) + 1)) * 1)) :=
      ENNReal.Tendsto.const_mul tendsto_dimH_boundedSet_one (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_one] at htend
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨lam + 2, hstep⟩)
  have hge1 : 1 ≤ dimH (eventualDomSet lam f) := by
    refine le_of_forall_lt fun a ha ↦ ?_
    have ha_ne_top : a ≠ ⊤ := (ha.trans ENNReal.one_lt_top).ne
    have ha_real : a.toReal < 1 := by
      have h := (ENNReal.toReal_lt_toReal ha_ne_top ENNReal.one_ne_top).mpr ha
      simpa using h
    obtain ⟨M, hM_lt⟩ := exists_nat_one_div_lt (sub_pos.mpr ha_real)
    have hM1 : 1 ≤ M + 1 := by omega
    have hlt_frac : a.toReal < ((M + 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ) + 1) := by
      have h1 : (1 : ℝ) / ((M : ℝ) + 1) < 1 - a.toReal := hM_lt
      have h2 : ((M + 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ) + 1) = 1 - 1 / (((M : ℝ) + 1) + 1) := by
        push_cast; field_simp; ring
      have h3 : 1 / (((M : ℝ) + 1) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have ha_lt : a < ENNReal.ofReal (((M + 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ) + 1)) := by
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_frac
    exact ha_lt.trans_le (hge_M (M + 1) hM1)
  exact le_antisymm hle1 hge1

end DimensionEstimates

/-! ### Main Theorem and Corollaries (Theorem 1 and Corollaries 1–3) -/

section MainResults

/-- Prescribed-symbol exact-growth and everywhere-strict-dominance exceptional set
$\mathfrak{E}_{\lambda,f}$ (`main.tex:150–156`). -/
def prescribedDomSet (lam : ℕ) (f : ℕ → ℕ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 |
    Irrational x ∧
      Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
      ∀ n, 1 ≤ n → ∀ mu, 1 ≤ mu → mu ≠ lam →
        (1 : ℝ≥0∞) < (longestRun x n lam : ℝ≥0∞) / (longestRun x n mu : ℝ≥0∞)}

/-- Definitional equation for `prescribedDomSet`. -/
theorem prescribedDomSet_def (lam : ℕ) (f : ℕ → ℕ) :
    prescribedDomSet lam f =
      {x ∈ Set.Ico (0 : ℝ) 1 |
        Irrational x ∧
          Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
          ∀ n, 1 ≤ n → ∀ mu, 1 ≤ mu → mu ≠ lam →
            (1 : ℝ≥0∞) < (longestRun x n lam : ℝ≥0∞) / (longestRun x n mu : ℝ≥0∞)} := by rfl

/-- Membership characterization for `prescribedDomSet`. -/
@[simp, grind =]
theorem mem_prescribedDomSet_iff {lam : ℕ} {f : ℕ → ℕ} {x : ℝ} :
    x ∈ prescribedDomSet lam f ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational x ∧
        Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) ∧
        ∀ n, 1 ≤ n → ∀ mu, 1 ≤ mu → mu ≠ lam →
          (1 : ℝ≥0∞) < (longestRun x n lam : ℝ≥0∞) / (longestRun x n mu : ℝ≥0∞) := by
  exact Iff.rfl

private lemma prefixMap_replicate_longestRun_bounds {lam M : ℕ} (hlam : 1 ≤ lam) (hM : 1 ≤ M)
    {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) (hy_irr : Irrational y) :
    let x := prefixMap (List.replicate M lam) y
    x ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational x ∧
      (∀ n, 1 ≤ n → n < M → ∀ mu ≠ lam, longestRun x n mu < longestRun x n lam) ∧
      (∀ n, M ≤ n → n - M < M → ∀ mu ≠ lam, longestRun x n mu < longestRun x n lam) ∧
      (∀ m mu, mu ≠ lam → longestRun x (M + m) mu ≤ longestRun y m mu) ∧
      (∀ m, longestRun y m lam ≤ longestRun x (M + m) lam ∧
        longestRun x (M + m) lam ≤ M + longestRun y m lam) := by
  dsimp only
  have hν : ∀ d ∈ List.replicate M lam, 1 ≤ d := fun d hd ↦ by
    rcases List.mem_replicate.mp hd with ⟨_, rfl⟩
    exact hlam
  obtain ⟨hx01, hx_irr, hx_pre, hx_shift⟩ := prefixMap_irrational_and_digits hν hy hy_irr
  have hpre : ∀ i < M, cfDigit (prefixMap (List.replicate M lam) y) (i + 1) = lam :=
    fun i hi ↦ by
      have h := hx_pre i (by simp [hi])
      simpa using h
  have hsh : ∀ k, 1 ≤ k →
      cfDigit (prefixMap (List.replicate M lam) y) (M + k) = cfDigit y k := fun k hk ↦ by
    simpa using hx_shift k hk
  refine ⟨hx01, hx_irr, ?_, ?_, ?_, ?_⟩
  · intro n hn1 hnM mu hmu
    have hlam_eq : longestRun (prefixMap (List.replicate M lam) y) n lam = n := by
      apply le_antisymm (longestRun_le _ n lam)
      rw [le_longestRun_iff]
      refine Or.inr ⟨0, by omega, fun i hi1 hin ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      rw [zero_add]
      exact hpre r (by omega)
    have hmu_zero : longestRun (prefixMap (List.replicate M lam) y) n mu = 0 := by
      rw [longestRun_def]
      refine seqLongestRun_eq_zero_of_forall_ne fun i hi1 hin heq ↦ ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      rw [hpre r (by omega)] at heq
      exact hmu heq.symm
    omega
  · intro n hnM hnm mu hmu
    have hlam_ge : M ≤ longestRun (prefixMap (List.replicate M lam) y) n lam := by
      rw [le_longestRun_iff]
      refine Or.inr ⟨0, by omega, fun i hi1 hiM ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      rw [zero_add]
      exact hpre r (by omega)
    have hmu_le : longestRun (prefixMap (List.replicate M lam) y) n mu ≤ n - M := by
      rcases Nat.eq_zero_or_pos (longestRun (prefixMap (List.replicate M lam) y) n mu) with
        h0 | hpos
      · omega
      · rcases le_longestRun_iff.mp
            (le_rfl (a := longestRun (prefixMap (List.replicate M lam) y) n mu)) with
          h0' | ⟨j, hjn, hrun⟩
        · omega
        · have hjM : M ≤ j := by
            by_contra hlt
            have h1 := hrun 1 le_rfl hpos
            rw [hpre j (by omega)] at h1
            exact hmu h1.symm
          omega
    omega
  · intro m mu hmu
    rcases Nat.eq_zero_or_pos (longestRun (prefixMap (List.replicate M lam) y) (M + m) mu) with
      h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · rcases le_longestRun_iff.mp
          (le_rfl (a := longestRun (prefixMap (List.replicate M lam) y) (M + m) mu)) with
        h0' | ⟨j, hjm, hrun⟩
      · omega
      · have hjM : M ≤ j := by
          by_contra hlt
          have h1 := hrun 1 le_rfl hpos
          rw [hpre j (by omega)] at h1
          exact hmu h1.symm
        rw [le_longestRun_iff]
        refine Or.inr ⟨j - M, by omega, fun i hi1 hil ↦ ?_⟩
        rw [← hsh (j - M + i) (by omega), show M + (j - M + i) = j + i by omega]
        exact hrun i hi1 hil
  · intro m
    constructor
    · rcases Nat.eq_zero_or_pos (longestRun y m lam) with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · rcases le_longestRun_iff.mp (le_rfl (a := longestRun y m lam)) with h0' | ⟨j, hjm, hrun⟩
        · omega
        · rw [le_longestRun_iff]
          refine Or.inr ⟨M + j, by omega, fun i hi1 hil ↦ ?_⟩
          rw [add_assoc, hsh (j + i) (by omega)]
          exact hrun i hi1 hil
    · rcases Nat.eq_zero_or_pos
          (longestRun (prefixMap (List.replicate M lam) y) (M + m) lam) with h0 | hpos
      · omega
      · rcases le_longestRun_iff.mp
            (le_rfl (a := longestRun (prefixMap (List.replicate M lam) y) (M + m) lam)) with
          h0' | ⟨j, hjm, hrun⟩
        · omega
        · by_cases hjM : M ≤ j
          · have hle :
                longestRun (prefixMap (List.replicate M lam) y) (M + m) lam ≤
                  longestRun y m lam := by
              rw [le_longestRun_iff]
              refine Or.inr ⟨j - M, by omega, fun i hi1 hil ↦ ?_⟩
              rw [← hsh (j - M + i) (by omega), show M + (j - M + i) = j + i by omega]
              exact hrun i hi1 hil
            omega
          · by_cases htail :
                j + longestRun (prefixMap (List.replicate M lam) y) (M + m) lam ≤ M
            · omega
            · set L' := j + longestRun (prefixMap (List.replicate M lam) y) (M + m) lam - M
              have hL'_le : L' ≤ longestRun y m lam := by
                rw [le_longestRun_iff]
                refine Or.inr ⟨0, by omega, fun i hi1 hiL' ↦ ?_⟩
                rw [zero_add, ← hsh i hi1]
                have h := hrun (M - j + i) (by omega) (by omega)
                rwa [show j + (M - j + i) = M + i by omega] at h
              omega

private lemma prefixMap_replicate_mem_prescribedDomSet {lam : ℕ} (hlam : 1 ≤ lam)
    {f : ℕ → ℕ} (hf : IsAdmissible f) (N : ℕ) :
    prefixMap (List.replicate (N + 1) lam) '' eventualDomSetFrom lam f (N + 1) ⊆
      prescribedDomSet lam f := by
  let M : ℕ := N + 1
  have hM : 1 ≤ M := by omega
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_eventualDomSetFrom_iff] at hy
  rcases hy with ⟨hy01, hy_irr, hy_lim, hy_dom⟩
  obtain ⟨hx01, hx_irr, hcase1, hcase2, hmu_le, hlam_bounds⟩ :=
    prefixMap_replicate_longestRun_bounds hlam hM hy01 hy_irr
  set x := prefixMap (List.replicate M lam) y
  have hlim_x : Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat M]
    have hM_div_f : Tendsto (fun m ↦ (M : ℝ) / (f m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hf.tendsto_atTop)
    have hf_shift : Tendsto (fun m ↦ (f (m + M) : ℝ) / (f m : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf.selfNeglecting ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hfm_pos : (0 : ℝ) < f m := Nat.cast_pos.mpr (hf.one_le hm)
        rw [one_le_div hfm_pos]
        exact_mod_cast hf.mono hm (Nat.le_add_right m M)
      · filter_upwards [eventually_ge_atTop 1,
          (tendsto_atTop.mp hf.tendsto_atTop) M] with m hm hMf
        have hfm_pos : (0 : ℝ) ≤ f m := Nat.cast_nonneg _
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast hf.mono (by omega : 1 ≤ m + M) (Nat.add_le_add_left hMf m)) hfm_pos
    have hlow_lim : Tendsto (fun m ↦
        ((longestRun y m lam : ℝ) / (f m : ℝ)) / ((f (m + M) : ℝ) / (f m : ℝ)))
        atTop (𝓝 (1 / 1)) := hy_lim.div hf_shift one_ne_zero
    have hup_lim : Tendsto (fun m ↦
        ((M : ℝ) / (f m : ℝ) + (longestRun y m lam : ℝ) / (f m : ℝ)) /
          ((f (m + M) : ℝ) / (f m : ℝ)))
        atTop (𝓝 ((0 + 1) / 1)) := (hM_div_f.add hy_lim).div hf_shift one_ne_zero
    rw [div_one] at hlow_lim
    rw [zero_add, div_one] at hup_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hfm_pos : (0 : ℝ) < f m := Nat.cast_pos.mpr (hf.one_le hm)
      have hfM_pos : (0 : ℝ) < f (m + M) := Nat.cast_pos.mpr (hf.one_le (by omega))
      rw [div_div_div_cancel_right₀ hfm_pos.ne']
      refine div_le_div_of_nonneg_right ?_ hfM_pos.le
      rw [add_comm m M]
      exact_mod_cast (hlam_bounds m).1
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hfm_pos : (0 : ℝ) < f m := Nat.cast_pos.mpr (hf.one_le hm)
      have hfM_pos : (0 : ℝ) < f (m + M) := Nat.cast_pos.mpr (hf.one_le (by omega))
      rw [← add_div, div_div_div_cancel_right₀ hfm_pos.ne']
      refine div_le_div_of_nonneg_right ?_ hfM_pos.le
      rw [add_comm m M]
      exact_mod_cast (hlam_bounds m).2
  rw [mem_prescribedDomSet_iff]
  refine ⟨hx01, hx_irr, hlim_x, fun n hn mu hmu hne ↦ ?_⟩
  rw [one_lt_ennreal_div_iff_lt]
  by_cases hnM : n < M
  · exact hcase1 n hn hnM mu hne
  · set m := n - M
    by_cases hmM : m < M
    · exact hcase2 n (by omega) hmM mu hne
    · have hdom_y := (one_lt_ennreal_div_iff_lt _ _).mp
        (hy_dom m (by omega) (by omega) mu hmu hne)
      have h1 : longestRun x n mu ≤ longestRun y m mu := by
        simpa [show M + m = n by omega] using hmu_le m mu hne
      have h2 : longestRun y m lam ≤ longestRun x n lam := by
        simpa [show M + m = n by omega] using (hlam_bounds m).1
      exact h1.trans_lt (hdom_y.trans_le h2)

/-- **Theorem 1**: for every `1 ≤ lam` and admissible `f`,
$\dim_H \mathfrak{E}_{\lambda,f} = 1$. -/
theorem main_sn_final {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f) :
    dimH (prescribedDomSet lam f) = 1 := by
  have hle1 : dimH (prescribedDomSet lam f) ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  have hunion : eventualDomSet lam f = ⋃ N : ℕ, eventualDomSetFrom lam f (N + 1) :=
    eventualDomSet_eq_iUnion_eventualDomSetFrom lam f
  have hdim_sup : ⨆ N : ℕ, dimH (eventualDomSetFrom lam f (N + 1)) = 1 := by
    rw [← dimH_iUnion, ← hunion]
    exact eventual_full_dimension hlam hf
  have hN_le : ∀ N : ℕ,
      dimH (eventualDomSetFrom lam f (N + 1)) ≤ dimH (prescribedDomSet lam f) := by
    intro N
    have hν : ∀ d ∈ List.replicate (N + 1) lam, 1 ≤ d := fun d hd ↦ by
      rcases List.mem_replicate.mp hd with ⟨_, rfl⟩
      exact hlam
    have hsub_Icc : eventualDomSetFrom lam f (N + 1) ⊆ Set.Icc (0 : ℝ) 1 := fun _ hy ↦
      Set.Ico_subset_Icc_self (mem_eventualDomSetFrom_iff.mp hy).1
    calc dimH (eventualDomSetFrom lam f (N + 1))
        = dimH (prefixMap (List.replicate (N + 1) lam) '' eventualDomSetFrom lam f (N + 1)) :=
          (dimH_image_prefixMap hν hsub_Icc).symm
      _ ≤ dimH (prescribedDomSet lam f) :=
          dimH_mono (prefixMap_replicate_mem_prescribedDomSet hlam hf N)
  have hge1 : 1 ≤ dimH (prescribedDomSet lam f) := by
    calc (1 : ℝ≥0∞) = ⨆ N : ℕ, dimH (eventualDomSetFrom lam f (N + 1)) := hdim_sup.symm
      _ ≤ dimH (prescribedDomSet lam f) := iSup_le hN_le
  exact le_antisymm hle1 hge1

/-- **Corollary 1**: fixed-symbol exact-growth exceptional set has
Hausdorff dimension `1` for every `1 ≤ lam` and admissible `f`. -/
theorem coro1 {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f) :
    dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1)} = 1 := by
  have hle1 : dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1)} ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  have hsub : prescribedDomSet lam f ⊆ {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1)} := by
    intro x hx
    rw [mem_prescribedDomSet_iff] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  have hge1 : 1 ≤ dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        Tendsto (fun n ↦ (longestRun x n lam : ℝ) / (f n : ℝ)) atTop (𝓝 1)} :=
    (main_sn_final hlam hf).symm.le.trans (dimH_mono hsub)
  exact le_antisymm hle1 hge1

/-- Constructive admissible growth witness `f n = Nat.sqrt n + 1`. -/
theorem isAdmissible_sqrt_succ : IsAdmissible (fun n ↦ Nat.sqrt n + 1) := by
  rw [isAdmissible_iff]
  refine ⟨fun n _ ↦ by omega, fun m n _ hmn ↦ Nat.add_le_add_right (Nat.sqrt_le_sqrt hmn) 1, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2, fun n hn ↦ ?_⟩
    have hle := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    omega
  · have hbound : ∀ n : ℕ, Nat.sqrt (n + (Nat.sqrt n + 1)) ≤ Nat.sqrt n + 1 := by
      intro n
      by_contra hlt
      have hge : Nat.sqrt n + 2 ≤ Nat.sqrt (n + (Nat.sqrt n + 1)) := by omega
      have hsq : (Nat.sqrt n + 2) * (Nat.sqrt n + 2) ≤ n + (Nat.sqrt n + 1) :=
        Nat.le_sqrt.mp hge
      have hlt_n : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      nlinarith
    have hup : Tendsto (fun n ↦ 1 + 1 / ((Nat.sqrt n : ℝ) + 1)) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨N, hN⟩ := exists_nat_ge B
      refine ⟨N ^ 2, fun n hn ↦ ?_⟩
      have hle : N ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
      have h1 : B ≤ (N : ℝ) := hN
      have h2 : (N : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hle
      linarith
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with n
      have hden_pos : (0 : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by positivity
      rw [one_le_div hden_pos]
      exact_mod_cast Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.le_add_right n _)) 1
    · filter_upwards with n
      have hden_pos : (0 : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by positivity
      have hnum : ((Nat.sqrt (n + (Nat.sqrt n + 1)) + 1 : ℕ) : ℝ) ≤
          ((Nat.sqrt n + 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hbound n) 1
      calc ((Nat.sqrt (n + (Nat.sqrt n + 1)) + 1 : ℕ) : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ)
          ≤ (((Nat.sqrt n + 1 : ℕ) : ℝ) + 1) / ((Nat.sqrt n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = 1 + 1 / ((Nat.sqrt n : ℝ) + 1) := by
            push_cast
            field_simp [hden_pos.ne']

/-- Negative benchmark: linear growth `n ↦ n + 1` fails admissibility (`f(n + f n) / f n → 2`). -/
theorem not_isAdmissible_succ : ¬ IsAdmissible (fun n ↦ n + 1) := by
  intro hf
  have hlim := hf.selfNeglecting
  have hratio : Tendsto (fun n ↦ ((n + (n + 1) + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 2) := by
    refine Tendsto.congr' (Eventually.of_forall fun n ↦ ?_) tendsto_const_nhds
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hden]
    ring
  have h12 : (1 : ℝ) = 2 := tendsto_nhds_unique hlim hratio
  norm_num at h12

/-- **Corollary 2**: overall longest-run exact-growth exceptional set has
Hausdorff dimension `1` for every admissible `f`. -/
theorem coro2 {f : ℕ → ℕ} (hf : IsAdmissible f) :
    dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        Tendsto (fun n ↦ (overallLongestRun x n : ℝ) / (f n : ℝ)) atTop (𝓝 1)} = 1 := by
  have hle1 : dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        Tendsto (fun n ↦ (overallLongestRun x n : ℝ) / (f n : ℝ)) atTop (𝓝 1)} ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  have hsub : prescribedDomSet 1 f ⊆ {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        Tendsto (fun n ↦ (overallLongestRun x n : ℝ) / (f n : ℝ)) atTop (𝓝 1)} := by
    intro x hx
    rw [mem_prescribedDomSet_iff] at hx
    rcases hx with ⟨hx01, hx_irr, hx_lim, hx_dom⟩
    refine ⟨hx01, hx_irr, hx_lim.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have heq : longestRun x n 1 = overallLongestRun x n := by
      obtain ⟨⟨mu, hmu, hmax⟩, hall⟩ := isGreatest_overallLongestRun hx01 hx_irr hn
      by_cases h1 : mu = 1
      · rw [← h1, hmax]
      · have hlt := (one_lt_ennreal_div_iff_lt _ _).mp (hx_dom n hn mu hmu h1)
        have hle := hall 1
        omega
    rw [heq]
  have hge1 : 1 ≤ dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        Tendsto (fun n ↦ (overallLongestRun x n : ℝ) / (f n : ℝ)) atTop (𝓝 1)} :=
    (main_sn_final le_rfl hf).symm.le.trans (dimH_mono hsub)
  exact le_antisymm hle1 hge1

/-- **Corollary 3**: prescribed-symbol strict-dominance set has
Hausdorff dimension `1` for every `1 ≤ lam`. -/
theorem coro3 {lam : ℕ} (hlam : 1 ≤ lam) :
    dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        ∀ n, 1 ≤ n → ∀ mu, 1 ≤ mu → mu ≠ lam →
          (1 : ℝ≥0∞) < (longestRun x n lam : ℝ≥0∞) / (longestRun x n mu : ℝ≥0∞)} = 1 := by
  have hle1 : dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        ∀ n, 1 ≤ n → ∀ mu, 1 ≤ mu → mu ≠ lam →
          (1 : ℝ≥0∞) < (longestRun x n lam : ℝ≥0∞) / (longestRun x n mu : ℝ≥0∞)} ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  have hsub : prescribedDomSet lam (fun n ↦ Nat.sqrt n + 1) ⊆ {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        ∀ n, 1 ≤ n → ∀ mu, 1 ≤ mu → mu ≠ lam →
          (1 : ℝ≥0∞) < (longestRun x n lam : ℝ≥0∞) / (longestRun x n mu : ℝ≥0∞)} := by
    intro x hx
    rw [mem_prescribedDomSet_iff] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
  have hge1 : 1 ≤ dimH {x ∈ Set.Ico (0 : ℝ) 1 |
      Irrational x ∧
        ∀ n, 1 ≤ n → ∀ mu, 1 ≤ mu → mu ≠ lam →
          (1 : ℝ≥0∞) < (longestRun x n lam : ℝ≥0∞) / (longestRun x n mu : ℝ≥0∞)} :=
    (main_sn_final hlam isAdmissible_sqrt_succ).symm.le.trans (dimH_mono hsub)
  exact le_antisymm hle1 hge1

/-- Joint intended-domain non-vacuity for `main_sn_final`: `prescribedDomSet` is nonempty for
every `1 ≤ lam` and admissible `f`. -/
theorem prescribedDomSet_nonempty {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f) :
    (prescribedDomSet lam f).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdim := main_sn_final hlam hf
  rw [hempty, dimH_empty] at hdim
  exact zero_ne_one hdim

/-- Joint intended-domain non-vacuity for `local_holder_final`, `dimension_lower_final`, and
`cantorSet_subset_eventualDomSet` on `(lam := 1, f := fun n ↦ Nat.sqrt n + 1, M := 1, B := 3,
α := 1 / 4)`. -/
theorem local_holder_nonvacuity :
    let f : ℕ → ℕ := fun n ↦ Nat.sqrt n + 1
    (∃ k₀ ≥ 1, ∃ C > 0, ∀ J ∈ stageCylinders 1 f 1 3 k₀,
      ∀ U : ℕ → List ℕ,
        (∀ i, 1 ≤ i → i ≤ k₀ → (U i).length = stageG 1 f 1 i ∧ ∀ d ∈ U i, 1 ≤ d ∧ d ≤ 3) →
        J = wordCyl (stagePrefix 1 f 1 U k₀) ∩ cantorSet 1 f 1 3 →
        piMap 1 f 1 '' J = wordCyl (freePrefix 1 f 1 U k₀) ∩ boundedSet 3 ∧
          ∀ x ∈ J, ∀ y ∈ J, |piMap 1 f 1 x - piMap 1 f 1 y| ≤ C * |x - y| ^ (1 / 4 : ℝ)) ∧
      cantorSet 1 f 1 3 ⊆ eventualDomSet 1 f ∧
      ENNReal.ofReal (1 / 4 : ℝ) * dimH (boundedSet 3) ≤ dimH (cantorSet 1 f 1 3) := by
  obtain ⟨k₀, hk₀, C, hC, hprop⟩ :=
    local_holder_final (lam := 1) le_rfl isAdmissible_sqrt_succ (M := 1) (B := 3) le_rfl
      (by omega) (α := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨⟨k₀, hk₀, C, hC, fun J hJ U hU hJ_eq ↦ (hprop J hJ).2 U hU hJ_eq⟩,
    cantorSet_subset_eventualDomSet (lam := 1) le_rfl isAdmissible_sqrt_succ (M := 1) (B := 3)
      le_rfl (by omega),
    dimension_lower_final (lam := 1) le_rfl isAdmissible_sqrt_succ (M := 1) (B := 3) le_rfl
      (by omega) (α := 1 / 4) (by norm_num) (by norm_num)⟩

end MainResults

end Papers.arxiv_2606_00505
