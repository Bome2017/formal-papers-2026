module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.GeneralLocal
public import Papers.arxiv_2610_39317.Qualitative
public import Papers.arxiv_2610_39317.WeightedConversion
public import Papers.arxiv_2610_39317.WeightedCounting
public import Papers.arxiv_2610_39317.RademacherDiscrepancy
public import Papers.arxiv_2610_39317.CycleExpansions
public import Papers.arxiv_2610_39317.FixedDensitySharpness

/-!
# Main Linear Hereditary Quasirandomness Theorems

Global linear hereditary quasirandomness (`thm:main`), resolution of the Conlon–Fox–Sudakov
linear hereditary counting conjecture (`linearconjecture`), the triangle-free hereditary
edge-count specialization (`cor:linear`), prescribed-set subgraph counting (`cor:prescribed`),
global `C_4` / `C_5` bounds from the Appendix A cycle expansions (`sec:fourcycle`), and the
sharpness constant lower bound `(m p^{m-1})^{-1}` from Section 6 of Jun Yue's
*"Linear hereditary quasirandomness"* (`arXiv:2610.39317`), proved strictly under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2610.39317».theorem_main`: Global linear hereditary quasirandomness
  (`\mathrm{disc}_p(G) \le C(H,p) \delta` for all finite graphs `G` of order `n \ge 1` and
  all `\delta \ge 0`, simultaneously for injective and homomorphism counts).
* `Papers.«arxiv-2610.39317».ConlonFoxSudakovLinearConjecture`,
  `Papers.«arxiv-2610.39317».conlon_fox_sudakov_linear_conjecture`: Formulation and proof of
  the Conlon–Fox–Sudakov linear hereditary counting conjecture.
* `Papers.«arxiv-2610.39317».corollary_linear`: Triangle-free specialization yielding
  `\mathcal{P}^*_{K_2,p}(C \delta)` directly from `prop:local`.
* `Papers.«arxiv-2610.39317».corollary_prescribed`: Prescribed-set counting bound
  `|N_F(G; S_1, \dots, S_s) - p^\ell \prod |S_i|| \le C \delta n^s` across arbitrary (possibly
  overlapping) vertex subsets and both counting conventions.
* `Papers.«arxiv-2610.39317».cycleFour_main`, `Papers.«arxiv-2610.39317».cycleFive_main`:
  Global linear discrepancy bounds for `C_4` and `C_5` via Appendix A local estimates and the
  fixed-threshold reduction.
* `Papers.«arxiv-2610.39317».constant_lower_bound_of_sharpness`,
  `Papers.«arxiv-2610.39317».constant_lower_bound_cycleFour`: Sharpness lower bound
  `C \ge (m p^{m-1})^{-1}` (and `C \ge (4 p^3)^{-1}` for `C_4`).

## Source correspondence

Section 1 (`linearconjecture`, `thm:main`, `cor:linear`, `cor:prescribed`), Section 4 (proofs of
`thm:main`, `cor:linear`, and `cor:prescribed`), Section 6 (`C(H,p) \ge 1/(m p^{m-1})` remark),
and Appendix A (`sec:fourcycle`) of
`linear_quasirandomness_clean.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

universe u u' v

section FixedThresholdHelpers

private lemma edgeDiscrepancy_nonneg_and_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ edgeDiscrepancy G p ∧ edgeDiscrepancy G p ≤ 1 := by
  classical
  rw [edgeDiscrepancy_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
  · simp [Finset.card_univ, hn0]
  · have hn_rpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    have hzpow : ((Finset.univ : Finset V).card : ℝ) ^ (-2 : ℤ) =
        ((Fintype.card V : ℝ) ^ 2)⁻¹ := by
      simp [zpow_neg]
    rw [hzpow]
    have hrect_bdd : ∀ A B : Finset V,
        |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)| ≤
          (Fintype.card V : ℝ) ^ 2 := by
      intro A B
      have he0 : 0 ≤ (edgePairCount G A B : ℝ) := Nat.cast_nonneg _
      have he1 : (edgePairCount G A B : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        rw [edgePairCount_def]
        have hle : Nat.card {q : V × V // q.1 ∈ A ∧ q.2 ∈ B ∧ G.Adj q.1 q.2} ≤
            Fintype.card (V × V) := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        rw [Fintype.card_prod, ← sq] at hle
        exact_mod_cast hle
      have hA : (A.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (Finset.card_le_univ A)
      have hB : (B.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (Finset.card_le_univ B)
      have hp0 : 0 ≤ p * (A.card : ℝ) * (B.card : ℝ) :=
        mul_nonneg (mul_nonneg hp.1.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hp1 : p * (A.card : ℝ) * (B.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        calc p * (A.card : ℝ) * (B.card : ℝ)
            ≤ 1 * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
              gcongr
              exact hp.2.le
          _ = (Fintype.card V : ℝ) ^ 2 := by ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsup0 : 0 ≤ ⨆ (A : Finset V) (B : Finset V),
        |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)| := by
      have hbdd : ∀ A : Finset V, BddAbove (Set.range fun B : Finset V ↦
          |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|) :=
        fun A ↦ ⟨(Fintype.card V : ℝ) ^ 2, Set.forall_mem_range.2 (hrect_bdd A)⟩
      refine le_trans ?_ (le_ciSup (f := fun A : Finset V ↦ ⨆ (B : Finset V),
        |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|)
        ⟨(Fintype.card V : ℝ) ^ 2, Set.forall_mem_range.2 fun A ↦ ciSup_le (hrect_bdd A)⟩
        ∅)
      exact (abs_nonneg _).trans (le_ciSup (hbdd ∅) ∅)
    have hsup_le : (⨆ (A : Finset V) (B : Finset V),
        |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|) ≤
        (Fintype.card V : ℝ) ^ 2 :=
      ciSup_le fun A ↦ ciSup_le fun B ↦ hrect_bdd A B
    refine ⟨mul_nonneg (by positivity) hsup0, ?_⟩
    calc ((Fintype.card V : ℝ) ^ 2)⁻¹ *
          ⨆ (A : Finset V) (B : Finset V),
            |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|
        ≤ ((Fintype.card V : ℝ) ^ 2)⁻¹ * (Fintype.card V : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsup_le (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hn_rpos.ne')

private lemma inv_card_le_beta_mul_edgeDiscrepancy_sq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((Fintype.card V : ℝ))⁻¹ ≤
      (48 / (min p (1 - p)) ^ 2) * (edgeDiscrepancy G p) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set αp : ℝ := min p (1 - p)
  have hα : 0 < αp := lt_min hp.1 (sub_pos.mpr hp.2)
  have hfc := lemma_finitecut G hp
  have hsq : (αp / (4 * Real.sqrt (3 * n))) ^ 2 ≤ (edgeDiscrepancy G p) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfc 2
  have hsqrt : (4 * Real.sqrt (3 * n)) ^ 2 = 48 * n := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [div_pow, hsqrt] at hsq
  have h48 : (0 : ℝ) < 48 := by norm_num
  have hα2 : 0 < αp ^ 2 := sq_pos_of_pos hα
  have hmul := mul_le_mul_of_nonneg_left hsq (div_pos h48 hα2).le
  have hsimp : (48 / αp ^ 2) * (αp ^ 2 / (48 * n)) = n⁻¹ := by
    field_simp [hα.ne', hn.ne']
  linarith

private lemma hereditaryDefect_nonneg {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (W : Ω → Ω → ℝ) (p : ℝ) : 0 ≤ hereditaryDefect μ H W p := by
  classical
  have hcor := corollary_rooted μ H hH W p (hereditaryDefect μ H W p) le_rfl
  exact nonneg_of_mul_nonneg_right ((integral_nonneg fun _ ↦ abs_nonneg _).trans hcor.1)
    (mul_pos two_pos (polarizationB_pos (by have := two_le_card_of_edgeFinset_nonempty hH; omega)))

private lemma singleton_hereditaryCountWith_zero {U V : Type*} [Fintype U]
    (mode : CountingMode) (H : SimpleGraph U) [DecidableRel H.Adj]
    (hH : H.edgeFinset.Nonempty) (G : SimpleGraph V) (v₀ : V) :
    hereditaryCountWith mode G H {v₀} = 0 := by
  classical
  rw [hereditaryCountWith_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun φ ↦ ?_⟩)
  obtain ⟨e, he⟩ := hH
  rcases e with ⟨u₁, u₂⟩
  rw [SimpleGraph.mem_edgeFinset] at he
  have h1 : φ.1 u₁ = v₀ := Finset.mem_singleton.mp (φ.2.2 u₁)
  have h2 : φ.1 u₂ = v₀ := Finset.mem_singleton.mp (φ.2.2 u₂)
  have hadj := φ.1.map_adj he
  rw [h1, h2] at hadj
  exact G.loopless.irrefl v₀ hadj

private lemma pow_edgeCard_le_delta_mul_card_pow {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty V] (mode : CountingMode) (H : SimpleGraph U) [DecidableRel H.Adj]
    (hH : H.edgeFinset.Nonempty) (G : SimpleGraph V) {p δ : ℝ}
    (hP : HereditaryCountPropWith mode H p δ G) :
    p ^ H.edgeFinset.card ≤ δ * (Fintype.card V : ℝ) ^ Fintype.card U := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hS := hP {v₀}
  rw [singleton_hereditaryCountWith_zero mode H hH G v₀, Nat.cast_zero, Finset.card_singleton,
    Nat.cast_one, one_pow, mul_one, zero_sub, abs_neg] at hS
  exact (le_abs_self _).trans hS

private lemma fixed_threshold_meas_step {U : Type u} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {γ L : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hL1 : 1 ≤ L)
    (hloc : ∀ {Ω : Type v} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ),
      (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
      kernelCutNorm μ (fun x y ↦ W x y - p) ≤
        L * (hereditaryDefect μ H W p +
          (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ γ))
    (mode : CountingMode) {V : Type v} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) {δ : ℝ} (hP : HereditaryCountPropWith mode H p δ G)
    (hd0 : 0 ≤ edgeDiscrepancy G p) (hd1 : edgeDiscrepancy G p ≤ 1)
    (hdisc_le : edgeDiscrepancy G p ≤
      (2 * (L * (1 + ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ) *
        (48 / (min p (1 - p)) ^ 2)))) ^ (-((γ - 1)⁻¹))) :
    edgeDiscrepancy G p ≤ (2 * L) * δ := by
  classical
  let r : ℕ := Fintype.card U
  let αp : ℝ := min p (1 - p)
  have hα : 0 < αp := lt_min hp.1 (sub_pos.mpr hp.2)
  let βp : ℝ := 48 / αp ^ 2
  have hβ0 : 0 < βp := div_pos (by norm_num) (sq_pos_of_pos hα)
  let Q : ℝ := L * (1 + ((r * (r - 1) : ℕ) : ℝ) * βp)
  have hQ0 : 0 < Q := by
    have hrβ : 0 ≤ ((r * (r - 1) : ℕ) : ℝ) * βp := mul_nonneg (Nat.cast_nonneg _) hβ0.le
    nlinarith
  let εstar : ℝ := (2 * Q) ^ (-((γ - 1)⁻¹))
  have hγm1 : 0 < γ - 1 := sub_pos.mpr hγ1
  let μ : Measure V := uniformOn Set.univ
  have _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hcut_eq : kernelCutNorm μ (fun x y ↦ adjGraphon G x y - p) = edgeDiscrepancy G p :=
    (edgeDiscrepancy_eq_kernelCutNorm G p).symm
  have hlocG := hloc μ (adjGraphon G) (fun x y ↦ (adjGraphon G).symm x y)
    (fun x y ↦ ⟨(adjGraphon G).nonneg x y, (adjGraphon G).le_one x y⟩)
  rw [hcut_eq] at hlocG
  have hwt := lemma_weighted mode H G p δ hp hP
  have hinv := inv_card_le_beta_mul_edgeDiscrepancy_sq G hp
  have hd2_le : (edgeDiscrepancy G p) ^ 2 ≤ (edgeDiscrepancy G p) ^ γ := by
    rw [← Real.rpow_natCast (edgeDiscrepancy G p) 2]
    exact Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 (by positivity) (by exact_mod_cast hγ2)
  have herr_le : ((r * (r - 1) : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤
      ((r * (r - 1) : ℕ) : ℝ) * βp * (edgeDiscrepancy G p) ^ γ := by
    calc ((r * (r - 1) : ℕ) : ℝ) / (Fintype.card V : ℝ)
        = ((r * (r - 1) : ℕ) : ℝ) * ((Fintype.card V : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((r * (r - 1) : ℕ) : ℝ) * (βp * (edgeDiscrepancy G p) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
      _ ≤ ((r * (r - 1) : ℕ) : ℝ) * (βp * (edgeDiscrepancy G p) ^ γ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2_le hβ0.le)
            (Nat.cast_nonneg _)
      _ = ((r * (r - 1) : ℕ) : ℝ) * βp * (edgeDiscrepancy G p) ^ γ := by ring
  have hd_abs : edgeDiscrepancy G p ≤ L * δ + Q * (edgeDiscrepancy G p) ^ γ := by
    have h1 : hereditaryDefect μ H (adjGraphon G) p + (edgeDiscrepancy G p) ^ γ ≤
        δ + (1 + ((r * (r - 1) : ℕ) : ℝ) * βp) * (edgeDiscrepancy G p) ^ γ := by
      linarith [hwt, herr_le]
    calc edgeDiscrepancy G p
        ≤ L * (hereditaryDefect μ H (adjGraphon G) p + (edgeDiscrepancy G p) ^ γ) := hlocG
      _ ≤ L * (δ + (1 + ((r * (r - 1) : ℕ) : ℝ) * βp) * (edgeDiscrepancy G p) ^ γ) :=
          mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hL1)
      _ = L * δ + Q * (edgeDiscrepancy G p) ^ γ := by dsimp only [Q]; ring
  have hrem_half : Q * (edgeDiscrepancy G p) ^ γ ≤ edgeDiscrepancy G p / 2 := by
    rcases eq_or_lt_of_le hd0 with hd_zero | hd_pos
    · rw [← hd_zero, Real.zero_rpow (by linarith)]; norm_num
    · have hsplit : (edgeDiscrepancy G p) ^ γ =
          (edgeDiscrepancy G p) ^ (γ - 1) * edgeDiscrepancy G p := by
        conv_lhs => rw [show γ = (γ - 1) + 1 by ring]
        rw [Real.rpow_add hd_pos, Real.rpow_one]
      have hpow_le : (edgeDiscrepancy G p) ^ (γ - 1) ≤ εstar ^ (γ - 1) :=
        Real.rpow_le_rpow hd0 hdisc_le hγm1.le
      have hε_eq : εstar ^ (γ - 1) = (2 * Q)⁻¹ := by
        dsimp only [εstar]
        rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hγm1.ne',
          Real.rpow_neg_one]
      rw [hsplit, ← mul_assoc]
      calc Q * (edgeDiscrepancy G p) ^ (γ - 1) * edgeDiscrepancy G p
          ≤ Q * (2 * Q)⁻¹ * edgeDiscrepancy G p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow_le.trans_eq hε_eq) hQ0.le) hd0
        _ = edgeDiscrepancy G p / 2 := by field_simp [hQ0.ne']
  linarith

private lemma fixed_threshold_linear_bound {U : Type u} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {γ L : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hL1 : 1 ≤ L)
    (hloc : ∀ {Ω : Type v} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ),
      (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
      kernelCutNorm μ (fun x y ↦ W x y - p) ≤
        L * (hereditaryDefect μ H W p +
          (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ γ)) :
    ∃ C > (0 : ℝ), ∀ (mode : CountingMode) {V : Type v} [Fintype V] (G : SimpleGraph V)
      {δ : ℝ}, 1 ≤ Fintype.card V → 0 ≤ δ →
      HereditaryCountPropWith mode H p δ G →
      edgeDiscrepancy G p ≤ C * δ := by
  classical
  let r : ℕ := Fintype.card U
  let m : ℕ := H.edgeFinset.card
  let αp : ℝ := min p (1 - p)
  have hα : 0 < αp := lt_min hp.1 (sub_pos.mpr hp.2)
  let βp : ℝ := 48 / αp ^ 2
  have hβ0 : 0 < βp := div_pos (by norm_num) (sq_pos_of_pos hα)
  let Q : ℝ := L * (1 + ((r * (r - 1) : ℕ) : ℝ) * βp)
  have hQ1 : 1 ≤ Q := by
    have hrβ : 0 ≤ ((r * (r - 1) : ℕ) : ℝ) * βp := mul_nonneg (Nat.cast_nonneg _) hβ0.le
    nlinarith
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  let εstar : ℝ := (2 * Q) ^ (-((γ - 1)⁻¹))
  have hεstar_pos : 0 < εstar := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨δ₀, hδ₀_pos, n₀, hn₀1, hqual⟩ := lemma_qualitative.{u, v} H hH hp hεstar_pos
  let δstar : ℝ := min δ₀ (min (p ^ m / (n₀ : ℝ) ^ r) 1)
  have hpm_pos : 0 < p ^ m := pow_pos hp.1 m
  have hn₀r_pos : 0 < (n₀ : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hn₀1) r
  have hδstar_pos : 0 < δstar := lt_min hδ₀_pos (lt_min (div_pos hpm_pos hn₀r_pos) one_pos)
  refine ⟨max (2 * L) δstar⁻¹, by positivity, fun mode {V} _ G {δ} hn1 hδ0 hP ↦ ?_⟩
  let _instNE : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have ⟨hd0, hd1⟩ := edgeDiscrepancy_nonneg_and_le_one G hp
  rcases lt_or_ge δ δstar with hlt | hge
  · have hpm_le : p ^ m ≤ δ * (Fintype.card V : ℝ) ^ r :=
      pow_edgeCard_le_delta_mul_card_pow mode H hH G hP
    have hδ_lt_p : δ < p ^ m / (n₀ : ℝ) ^ r :=
      hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpow_lt : (n₀ : ℝ) ^ r < (Fintype.card V : ℝ) ^ r := by
      have hmul := (lt_div_iff₀ hn₀r_pos).mp hδ_lt_p
      rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
      · linarith
      · have h1 : δ * (n₀ : ℝ) ^ r < δ * (Fintype.card V : ℝ) ^ r := hmul.trans_le hpm_le
        exact lt_of_mul_lt_mul_left h1 hδ0
    have hn_gt : n₀ < Fintype.card V := by
      have hcast : (n₀ : ℝ) < (Fintype.card V : ℝ) := by
        by_contra hle
        push Not at hle
        exact hpow_lt.not_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hle r)
      exact Nat.cast_lt (α := ℝ).mp hcast
    have hδ_lt_δ₀ : δ < δ₀ := hlt.trans_le (min_le_left _ _)
    have hP₀ : HereditaryCountPropWith mode H p δ₀ G := fun S ↦
      (hP S).trans (mul_le_mul_of_nonneg_right hδ_lt_δ₀.le (pow_nonneg (Nat.cast_nonneg _) _))
    have hd_le_ε : edgeDiscrepancy G p ≤ εstar := hqual mode G hn_gt.le hP₀
    have hd_2L : edgeDiscrepancy G p ≤ (2 * L) * δ :=
      @fixed_threshold_meas_step U _ H _ p hp γ L hγ1 hγ2 hL1 hloc mode V _ _instNE
        ⊤ (@MeasurableSingletonClass.mk V ⊤ (fun _ ↦ trivial)) G δ hP hd0 hd1 hd_le_ε
    exact hd_2L.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0)
  · have hd_inv : edgeDiscrepancy G p ≤ δstar⁻¹ * δ := by
      have h1 : 1 ≤ δstar⁻¹ * δ := by
        rw [inv_mul_eq_div, one_le_div hδstar_pos]
        exact hge
      exact hd1.trans h1
    exact hd_inv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0)

end FixedThresholdHelpers

section MainResults

/-- Linear hereditary quasirandomness: for every finite graph `H` with at least one edge and
every `p ∈ (0, 1)`, there exists a constant `C > 0` depending only on `H` and `p` such that, for
every `n ≥ 1`, every `δ ≥ 0`, and every `n`-vertex graph `G` satisfying
`HereditaryCountPropWith mode H p δ G` (for either injective or homomorphism subgraph counts),
`edgeDiscrepancy G p ≤ C * δ`. -/
theorem theorem_main {U : Type u} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ (mode : CountingMode) {V : Type v} [Fintype V] (G : SimpleGraph V)
      {δ : ℝ}, 1 ≤ Fintype.card V → 0 ≤ δ →
      HereditaryCountPropWith mode H p δ G →
      edgeDiscrepancy G p ≤ C * δ := by
  obtain ⟨_, _, hgen⟩ := proposition_general_local.{u, v} H hH
  obtain ⟨L, hL1, _, hloc⟩ := hgen hp
  exact fixed_threshold_linear_bound H hH hp (by norm_num : (1 : ℝ) < 5 / 4)
    (by norm_num : (5 / 4 : ℝ) ≤ 2) hL1 hloc

/-- The Conlon–Fox–Sudakov linear hereditary quasirandomness conjecture: for every finite graph
`H` with at least one edge and every `p ∈ (0, 1)`, there exists `C > 0` such that for each `δ > 0`,
every sufficiently large graph `G` satisfying `HereditaryCountProp H p δ G` has
`edgeDiscrepancy G p ≤ C * δ`. -/
def ConlonFoxSudakovLinearConjecture : Prop :=
  ∀ {U : Type u} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj],
    H.edgeFinset.Nonempty → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → ∃ n₀ : ℕ,
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        n₀ ≤ Fintype.card V → HereditaryCountProp H p δ G → edgeDiscrepancy G p ≤ C * δ

/-- Affirmative resolution of the Conlon–Fox–Sudakov linear hereditary quasirandomness
conjecture. -/
theorem conlon_fox_sudakov_linear_conjecture :
    ConlonFoxSudakovLinearConjecture.{u, v} := by
  intro U _ H _ hH p hp
  obtain ⟨C, hC0, hC⟩ := theorem_main.{u, v} H hH hp
  exact ⟨C, hC0, fun {δ} hδ ↦ ⟨1, fun G hn hP ↦ hC .injective G hn hδ.le hP⟩⟩

private lemma hereditaryCount_K2_eq_edgePairCount {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    hereditaryCount G (⊤ : SimpleGraph (Fin 2)) S = edgePairCount G S S := by
  rw [hereditaryCount_def, hereditaryCountWith_def, edgePairCount_def]
  refine Nat.card_congr
    { toFun := fun φ ↦ ⟨(φ.1 0, φ.1 1), φ.2.2 0, φ.2.2 1,
        φ.1.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)⟩
      invFun := fun q ↦
        ⟨⟨![q.1.1, q.1.2], fun {i j} hij ↦ by
            fin_cases i <;> fin_cases j
            · exact absurd hij (by decide)
            · exact q.2.2.2
            · exact q.2.2.2.symm
            · exact absurd hij (by decide)⟩,
          fun _ i j hij ↦ by
            fin_cases i <;> fin_cases j
            · rfl
            · exact absurd hij (G.ne_of_adj q.2.2.2)
            · exact absurd hij (G.ne_of_adj q.2.2.2).symm
            · rfl,
          fun i ↦ by fin_cases i <;> [exact q.2.1; exact q.2.2.1]⟩
      left_inv := fun φ ↦ by
        apply Subtype.ext; ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by ext <;> rfl }

private lemma edgeFinset_card_K2 : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by
  have h1 : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
    ext e; rcases e with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  rw [h1, Finset.card_singleton]

/-- Triangle-free linear hereditary edge-count corollary: for every triangle-free graph `H` with
at least one edge and every `p ∈ (0, 1)`, there exists `C > 0` such that every graph `G` of order
`n ≥ 1` satisfying `HereditaryCountPropWith mode H p δ G` (for `0 ≤ δ`) satisfies
`HereditaryCountProp (⊤ : SimpleGraph (Fin 2)) p (C * δ) G`. -/
theorem corollary_linear {U : Type u} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (hHtri : H.CliqueFree 3) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ (mode : CountingMode) {V : Type v} [Fintype V] (G : SimpleGraph V)
      {δ : ℝ}, 1 ≤ Fintype.card V → 0 ≤ δ →
      HereditaryCountPropWith mode H p δ G →
      HereditaryCountProp (⊤ : SimpleGraph (Fin 2)) p (C * δ) G := by
  obtain ⟨_, _, hloc⟩ := proposition_local.{v, u} H hH hHtri
  obtain ⟨L, hL1, _, hbd⟩ := hloc hp
  obtain ⟨C, hC0, hmain⟩ := fixed_threshold_linear_bound H hH hp (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) ≤ 2) hL1 hbd
  refine ⟨C, hC0, fun mode {V} _ G {δ} hn1 hδ0 hP S ↦ ?_⟩
  rw [← hereditaryCount_def]
  have hdisc := hmain mode G hn1 hδ0 hP
  rw [edgeDiscrepancy_def] at hdisc
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hrect : |(edgePairCount G S S : ℝ) - p * (S.card : ℝ) * (S.card : ℝ)| ≤
      edgeDiscrepancy G p * (Fintype.card V : ℝ) ^ 2 := by
    rw [edgeDiscrepancy_def]
    have hzpow : ((Finset.univ : Finset V).card : ℝ) ^ (-2 : ℤ) =
        ((Fintype.card V : ℝ) ^ 2)⁻¹ := by
      simp [zpow_neg]
    rw [hzpow]
    have hbdd_A : ∀ A : Finset V, BddAbove (Set.range fun B : Finset V ↦
        |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|) := fun A ↦ by
      refine Set.Finite.bddAbove (Set.finite_range _)
    have hbdd_outer : BddAbove (Set.range fun A : Finset V ↦ ⨆ (B : Finset V),
        |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have hle_sup : |(edgePairCount G S S : ℝ) - p * (S.card : ℝ) * (S.card : ℝ)| ≤
        ⨆ (A : Finset V) (B : Finset V),
          |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)| :=
      (le_ciSup (hbdd_A S) S).trans (le_ciSup hbdd_outer S)
    have hmul := mul_le_mul_of_nonneg_right hle_sup (sq_nonneg (Fintype.card V : ℝ))
    have hdiv : ((Fintype.card V : ℝ) ^ 2)⁻¹ *
          (⨆ (A : Finset V) (B : Finset V),
            |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|) *
          (Fintype.card V : ℝ) ^ 2 =
        ⨆ (A : Finset V) (B : Finset V),
          |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)| := by
      field_simp [hn_pos.ne']
    linarith
  rw [hereditaryCount_K2_eq_edgePairCount, edgeFinset_card_K2, pow_one, Fintype.card_fin]
  have hsq : (S.card : ℝ) ^ 2 = (S.card : ℝ) * (S.card : ℝ) := sq _
  calc |(edgePairCount G S S : ℝ) - p * (S.card : ℝ) ^ 2|
      = |(edgePairCount G S S : ℝ) - p * (S.card : ℝ) * (S.card : ℝ)| := by
        rw [hsq]; ring_nf
    _ ≤ edgeDiscrepancy G p * (Fintype.card V : ℝ) ^ 2 := by
        rw [edgeDiscrepancy_def] at hrect; exact hrect
    _ ≤ (C * δ) * (Fintype.card V : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hdisc (sq_nonneg _)

private lemma prescribedCopyCount_hom_eq_card_mul_weightedHomDensity {U' V : Type*}
    [Fintype U'] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nonempty V] (F : SimpleGraph U') [DecidableRel F.Adj] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : U' → Finset V) :
    (prescribedCopyCountWith .homomorphism F G S : ℝ) =
      (Fintype.card V : ℝ) ^ Fintype.card U' *
        weightedHomDensity (uniformOn Set.univ) F (adjGraphon G)
          (fun u x ↦ (S u : Set V).indicator (1 : V → ℝ) x) := by
  classical
  let μ : Measure V := uniformOn Set.univ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let f : U' → V → ℝ := fun u x ↦ (S u : Set V).indicator (1 : V → ℝ) x
  have hμ_sing : ∀ x : V, μ.real {x} = (n : ℝ)⁻¹ := fun x ↦ by
    simp [μ, Measure.real, uniformOn_univ, n]
  have hint_pi : weightedHomDensity μ F (adjGraphon G) f =
      ((n : ℝ) ^ Fintype.card U')⁻¹ *
        ∑ x : U' → V,
          (∏ e ∈ F.edgeFinset, kernelEdgeFactor (adjGraphon G) x e) * (∏ u : U', f u (x u)) := by
    rw [weightedHomDensity_def, integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
    have hprod_μ : (∏ u : U', (μ {x u}).toReal) = ((n : ℝ) ^ Fintype.card U')⁻¹ := by
      have h1 : ∀ u : U', (μ {x u}).toReal = (n : ℝ)⁻¹ := fun u ↦ by
        rw [← measureReal_def]; exact hμ_sing (x u)
      simp_rw [h1, Finset.prod_const, Finset.card_univ, inv_pow]
    rw [hprod_μ]
  have hterm : ∀ x : U' → V,
      (∏ e ∈ F.edgeFinset, kernelEdgeFactor (adjGraphon G) x e) * (∏ u : U', f u (x u)) =
        if (∀ a b, F.Adj a b → G.Adj (x a) (x b)) ∧ (∀ u, x u ∈ S u) then (1 : ℝ) else 0 := by
    intro x
    by_cases hhom : (∀ a b, F.Adj a b → G.Adj (x a) (x b)) ∧ (∀ u, x u ∈ S u)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hhom)]
      have hp1 : ∏ e ∈ F.edgeFinset, kernelEdgeFactor (adjGraphon G) x e = 1 :=
        Finset.prod_eq_one fun e he ↦ by
          rcases e with ⟨a, b⟩
          rw [SimpleGraph.mem_edgeFinset] at he
          rw [kernelEdgeFactor_mk_of_symm (adjGraphon G).symm, adjGraphon_apply,
            ite_eq_left_of_eq_true _ _ (eq_true (hhom.1 a b he))]
      have hp2 : ∏ u : U', f u (x u) = 1 :=
        Finset.prod_eq_one fun u _ ↦ Set.indicator_of_mem (hhom.2 u) _
      rw [hp1, hp2, mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hhom)]
      rw [not_and_or] at hhom
      rcases hhom with hnot_adj | hnot_mem
      · push Not at hnot_adj
        rcases hnot_adj with ⟨a, b, hab, hnadj⟩
        have hzero : ∏ e ∈ F.edgeFinset, kernelEdgeFactor (adjGraphon G) x e = 0 :=
          Finset.prod_eq_zero (SimpleGraph.mem_edgeFinset.mpr (F.mem_edgeSet.mpr hab)) (by
            rw [kernelEdgeFactor_mk_of_symm (adjGraphon G).symm, adjGraphon_apply,
              ite_eq_right_of_eq_false _ _ (eq_false hnadj)])
        rw [hzero, zero_mul]
      · push Not at hnot_mem
        rcases hnot_mem with ⟨u, hnu⟩
        have hzero : ∏ v : U', f v (x v) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ u) (Set.indicator_of_notMem hnu _)
        rw [hzero, mul_zero]
  have hcard : prescribedCopyCountWith .homomorphism F G S =
      ((Finset.univ : Finset (U' → V)).filter
        fun x ↦ (∀ a b, F.Adj a b → G.Adj (x a) (x b)) ∧ (∀ u, x u ∈ S u)).card := by
    rw [prescribedCopyCountWith_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun φ ↦ ⟨φ.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun a b h ↦ φ.1.map_adj h, φ.2.2⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, fun {a b} h ↦ (Finset.mem_filter.mp x.2).2.1 a b h⟩,
          fun h ↦ CountingMode.noConfusion h, (Finset.mem_filter.mp x.2).2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hint_pi]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← hcard]
  have hpow_ne : (n : ℝ) ^ Fintype.card U' ≠ 0 := (pow_pos hn_pos _).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]

private lemma weightedHomDensity_const_eq_prod {U' V : Type*}
    [Fintype U'] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nonempty V] (F : SimpleGraph U') [DecidableRel F.Adj] (S : U' → Finset V)
    {p : ℝ} (hp01 : p ∈ Set.Icc (0 : ℝ) 1) :
    weightedHomDensity (uniformOn Set.univ) F
        (Graphon.const (uniformOn Set.univ) ⟨p, hp01⟩)
        (fun u x ↦ (S u : Set V).indicator (1 : V → ℝ) x) =
      p ^ F.edgeFinset.card * ∏ u : U', ((S u).card : ℝ) / (Fintype.card V : ℝ) := by
  classical
  let μ : Measure V := uniformOn Set.univ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let f : U' → V → ℝ := fun u x ↦ (S u : Set V).indicator (1 : V → ℝ) x
  have hμ_sing : ∀ x : V, μ.real {x} = (n : ℝ)⁻¹ := fun x ↦ by
    simp [μ, Measure.real, uniformOn_univ, n]
  rw [weightedHomDensity_def, integral_fintype Integrable.of_finite]
  have hterm : ∀ x : U' → V,
      (Measure.pi fun _ : U' ↦ μ).real {x} * ((∏ e ∈ F.edgeFinset,
          kernelEdgeFactor (Graphon.const μ ⟨p, hp01⟩) x e) * (∏ u : U', f u (x u))) =
        p ^ F.edgeFinset.card * ∏ u : U', (if x u ∈ S u then (n : ℝ)⁻¹ else 0) := by
    intro x
    have hedge : ∏ e ∈ F.edgeFinset, kernelEdgeFactor (Graphon.const μ ⟨p, hp01⟩) x e =
        p ^ F.edgeFinset.card := by
      have hconst : ∀ e ∈ F.edgeFinset,
          kernelEdgeFactor (Graphon.const μ ⟨p, hp01⟩) x e = p := fun e _ ↦ by
        rcases e with ⟨a, b⟩
        rw [kernelEdgeFactor_mk_of_symm (Graphon.const μ ⟨p, hp01⟩).symm, Graphon.const_apply]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hμ_pi : (Measure.pi (fun _ : U' ↦ μ)).real {x} = ∏ u : U', (n : ℝ)⁻¹ := by
      rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [← measureReal_def]; exact hμ_sing (x u)
    rw [hμ_pi, hedge]
    have hprod_mul : (∏ u : U', (n : ℝ)⁻¹) * (∏ u : U', f u (x u)) =
        ∏ u : U', (if x u ∈ S u then (n : ℝ)⁻¹ else 0) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      by_cases hx : x u ∈ S u <;> simp [f, hx]
    rw [← mul_assoc, mul_comm (∏ u : U', (n : ℝ)⁻¹) (p ^ F.edgeFinset.card), mul_assoc, hprod_mul]
  have hpi_sum : (∑ x : U' → V, ∏ u : U', (if x u ∈ S u then (n : ℝ)⁻¹ else (0 : ℝ))) =
      ∏ u : U', ∑ y : V, (if y ∈ S u then (n : ℝ)⁻¹ else (0 : ℝ)) := by
    rw [← Fintype.prod_sum (fun u y ↦ if y ∈ S u then (n : ℝ)⁻¹ else 0)]
  have hsum_y : ∀ u : U', (∑ y : V, (if y ∈ S u then (n : ℝ)⁻¹ else (0 : ℝ))) =
      ((S u).card : ℝ) / (n : ℝ) := fun u ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf_eq : Finset.univ.filter (fun y : V ↦ y ∈ S u) = S u := by ext y; simp
    rw [hf_eq, div_eq_mul_inv]
  simp only [smul_eq_mul] at *
  have hcong : ∑ x : U' → V,
      (Measure.pi fun _ : U' ↦ μ).real {x} *
        ((∏ e ∈ F.edgeFinset, kernelEdgeFactor (Graphon.const μ ⟨p, hp01⟩) x e) *
          ∏ u : U', f u (x u)) =
      p ^ F.edgeFinset.card * ∑ x : U' → V, ∏ u : U', (if x u ∈ S u then (n : ℝ)⁻¹ else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hterm x
  rw [hcong, hpi_sum]
  congr 1
  exact Finset.prod_congr rfl fun u _ ↦ hsum_y u

private lemma prescribedCopyCount_inj_diff_le {U' V : Type*} [Fintype U'] [Fintype V]
    (F : SimpleGraph U') (G : SimpleGraph V) (S : U' → Finset V) :
    prescribedCopyCountWith .injective F G S ≤ prescribedCopyCountWith .homomorphism F G S ∧
      (prescribedCopyCountWith .homomorphism F G S : ℝ) -
        (prescribedCopyCountWith .injective F G S : ℝ) ≤
        ((Nat.choose (Fintype.card U') 2 : ℕ) : ℝ) *
          (Fintype.card V : ℝ) ^ (Fintype.card U' - 1) := by
  classical
  have hinj_le : prescribedCopyCountWith .injective F G S ≤
      prescribedCopyCountWith .homomorphism F G S := by
    rw [prescribedCopyCountWith_def, prescribedCopyCountWith_def,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective
      (fun φ ↦ ⟨φ.1, fun h ↦ CountingMode.noConfusion h, φ.2.2⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  refine ⟨hinj_le, ?_⟩
  let All := (Finset.univ : Finset (U' → V)).filter
    fun x ↦ (∀ a b, F.Adj a b → G.Adj (x a) (x b)) ∧ (∀ u, x u ∈ S u)
  let InjAll := All.filter Function.Injective
  let NonInj := All.filter fun x ↦ ¬ Function.Injective x
  have hhom_card : prescribedCopyCountWith .homomorphism F G S = All.card := by
    rw [prescribedCopyCountWith_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun φ ↦ ⟨φ.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun a b h ↦ φ.1.map_adj h, φ.2.2⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, fun {a b} h ↦ (Finset.mem_filter.mp x.2).2.1 a b h⟩,
          fun h ↦ CountingMode.noConfusion h, (Finset.mem_filter.mp x.2).2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hinj_card : prescribedCopyCountWith .injective F G S = InjAll.card := by
    rw [prescribedCopyCountWith_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun φ ↦ ⟨φ.1, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b h ↦ φ.1.map_adj h, φ.2.2⟩,
            φ.2.1 rfl⟩⟩
        invFun := fun x ↦
          ⟨⟨x.1, fun {a b} h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.1 a b h⟩,
            fun _ ↦ (Finset.mem_filter.mp x.2).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hsplit : All.card = InjAll.card + NonInj.card :=
    (Finset.card_filter_add_card_filter_not (s := All) (p := Function.Injective)).symm
  have hnoninj_sub : NonInj ⊆ (Finset.univ : Finset (U' → V)).filter
      (fun x ↦ ¬ Function.Injective x) := Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have hnoninj_le : (NonInj.card : ℝ) ≤
      ((Nat.choose (Fintype.card U') 2 : ℕ) : ℝ) *
        (Fintype.card V : ℝ) ^ (Fintype.card U' - 1) := by
    have hcov : (Finset.univ : Finset (U' → V)).filter (fun x ↦ ¬ Function.Injective x) ⊆
        ((Finset.univ : Finset U').powersetCard 2).biUnion fun P ↦
          (Finset.univ : Finset (U' → V)).filter fun x ↦ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ x a = x b := by
      intro x hx
      have hni := (Finset.mem_filter.mp hx).2
      rw [Function.Injective] at hni; push Not at hni
      rcases hni with ⟨a, b, hab_eq, hab_ne⟩
      refine Finset.mem_biUnion.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair hab_ne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, Finset.mem_insert_self a {b},
          b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab_ne, hab_eq⟩⟩
    have hpair_card : ∀ P ∈ (Finset.univ : Finset U').powersetCard 2,
        ((Finset.univ : Finset (U' → V)).filter
          fun x ↦ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ x a = x b).card ≤
          (Fintype.card V) ^ (Fintype.card U' - 1) := by
      intro P hP
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
      let T₁ := {x : U' → V // x a = x b}
      let T₂ := {u : U' // u ≠ a} → V
      have hinj_T : Function.Injective (fun x : T₁ ↦ fun u : {u : U' // u ≠ a} ↦ x.1 u.1) := by
        intro x₁ x₂ hx
        apply Subtype.ext; ext u
        by_cases hu : u = a
        · subst hu
          have hb := congr_fun hx ⟨b, hab.symm⟩
          exact x₁.2.trans (hb.trans x₂.2.symm)
        · exact congr_fun hx ⟨u, hu⟩
      have hT1 : Fintype.card T₁ ≤ (Fintype.card V) ^ (Fintype.card U' - 1) := by
        have hc := Fintype.card_le_of_injective _ hinj_T
        have hsub : Fintype.card {u : U' // u ≠ a} = Fintype.card U' - 1 := by
          rw [Fintype.card_of_subtype ((Finset.univ : Finset U').erase a) (by simp),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        simpa [T₂, Fintype.card_fun, hsub] using hc
      have hsub_pair : (Finset.univ : Finset (U' → V)).filter
          (fun x ↦ ∃ u ∈ ({a, b} : Finset U'), ∃ v ∈ ({a, b} : Finset U'), u ≠ v ∧ x u = x v) ⊆
          (Finset.univ : Finset (U' → V)).filter (fun x ↦ x a = x b) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with ⟨u, rfl | rfl, v, rfl | rfl, huv, heq⟩
        · exact absurd rfl huv
        · exact heq
        · exact heq.symm
        · exact absurd rfl huv
      refine (Finset.card_le_card hsub_pair).trans ?_
      rw [← Fintype.card_coe]
      exact (Fintype.card_le_of_injective
        (fun x : ↥((Finset.univ : Finset (U' → V)).filter fun x ↦ x a = x b) ↦
          (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : T₁))
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))).trans hT1
    have hnat : NonInj.card ≤
        (Nat.choose (Fintype.card U') 2) * (Fintype.card V) ^ (Fintype.card U' - 1) := by
      calc NonInj.card
          ≤ ((Finset.univ : Finset (U' → V)).filter (fun x ↦ ¬ Function.Injective x)).card :=
              Finset.card_le_card hnoninj_sub
        _ ≤ (((Finset.univ : Finset U').powersetCard 2).biUnion fun P ↦
              (Finset.univ : Finset (U' → V)).filter
                fun x ↦ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ x a = x b).card := Finset.card_le_card hcov
        _ ≤ ∑ P ∈ (Finset.univ : Finset U').powersetCard 2,
              ((Finset.univ : Finset (U' → V)).filter
                fun x ↦ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ x a = x b).card := Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ (Finset.univ : Finset U').powersetCard 2,
              (Fintype.card V) ^ (Fintype.card U' - 1) := Finset.sum_le_sum hpair_card
        _ = (Nat.choose (Fintype.card U') 2) * (Fintype.card V) ^ (Fintype.card U' - 1) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    exact_mod_cast hnat
  have hcast : (prescribedCopyCountWith .homomorphism F G S : ℝ) -
      (prescribedCopyCountWith .injective F G S : ℝ) = (NonInj.card : ℝ) := by
    rw [hhom_card, hinj_card, hsplit, Nat.cast_add]; ring
  linarith

private lemma corollary_prescribed_meas {U' V : Type*} [Fintype U'] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V]
    (F : SimpleGraph U') [DecidableRel F.Adj] (G : SimpleGraph V)
    {p δ Cmain : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hdisc_le : edgeDiscrepancy G p ≤ Cmain * δ)
    (S : U' → Finset V) :
    |(prescribedCopyCountWith .homomorphism F G S : ℝ) -
        p ^ F.edgeFinset.card * ∏ i : U', ((S i).card : ℝ)| ≤
      4 * (F.edgeFinset.card : ℝ) * edgeDiscrepancy G p * (Fintype.card V : ℝ) ^ Fintype.card U' ∧
    ∀ modeF : CountingMode,
      |(prescribedCopyCountWith modeF F G S : ℝ) -
          p ^ F.edgeFinset.card * ∏ i : U', ((S i).card : ℝ)| ≤
        (4 * (F.edgeFinset.card : ℝ) + ((Nat.choose (Fintype.card U') 2 : ℕ) : ℝ) *
          (48 / (min p (1 - p)) ^ 2) + 1) * Cmain * δ *
          (Fintype.card V : ℝ) ^ Fintype.card U' := by
  classical
  let s : ℕ := Fintype.card U'
  let ℓ : ℕ := F.edgeFinset.card
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos hn_pos s
  let αp : ℝ := min p (1 - p)
  have hα : 0 < αp := lt_min hp.1 (sub_pos.mpr hp.2)
  let βp : ℝ := 48 / αp ^ 2
  have hβ0 : 0 < βp := div_pos (by norm_num) (sq_pos_of_pos hα)
  let μ : Measure V := uniformOn Set.univ
  have _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let f : U' → V → ℝ := fun u x ↦ (S u : Set V).indicator (1 : V → ℝ) x
  have hfm : ∀ u, Measurable (f u) := fun _ ↦ Measurable.of_discrete
  have hfb : ∀ u x, |f u x| ≤ 1 := fun u x ↦ by
    dsimp only [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  let W' : Graphon V μ := Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩
  have hcnt := lemma_counting F (adjGraphon G) W' f hfm hfb
  have hker_eq : (⇑((adjGraphon G).toSymmKernel - W'.toSymmKernel) : V → V → ℝ) =
      fun x y ↦ adjGraphon G x y - p := by
    funext x y
    simp [W', Graphon.const_apply]
  have hcut_eq : cutNorm μ ((adjGraphon G).toSymmKernel - W'.toSymmKernel) =
      edgeDiscrepancy G p := by
    rw [← kernelCutNorm_toSymmKernel μ, hker_eq, ← edgeDiscrepancy_eq_kernelCutNorm G p]
  rw [hcut_eq] at hcnt
  have hhom_eq := prescribedCopyCount_hom_eq_card_mul_weightedHomDensity F G S
  have hconst_eq := weightedHomDensity_const_eq_prod F S ⟨hp.1.le, hp.2.le⟩
  have hprod_S : ((n : ℝ) ^ s) * (p ^ ℓ * ∏ i : U', ((S i).card : ℝ) / (n : ℝ)) =
      p ^ ℓ * ∏ i : U', ((S i).card : ℝ) := by
    have hprod_div : (∏ i : U', ((S i).card : ℝ) / (n : ℝ)) =
        (∏ i : U', ((S i).card : ℝ)) / (n : ℝ) ^ s := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    rw [hprod_div, mul_left_comm, mul_div_cancel₀ _ hns_pos.ne']
  have hhom_bd : |(prescribedCopyCountWith .homomorphism F G S : ℝ) -
      p ^ ℓ * ∏ i : U', ((S i).card : ℝ)| ≤ 4 * (ℓ : ℝ) * edgeDiscrepancy G p * (n : ℝ) ^ s := by
    have h1 : (prescribedCopyCountWith .homomorphism F G S : ℝ) -
        p ^ ℓ * ∏ i : U', ((S i).card : ℝ) =
        (n : ℝ) ^ s * (weightedHomDensity μ F (adjGraphon G) f -
          weightedHomDensity μ F W' f) := by
      rw [hhom_eq, hconst_eq, mul_sub, hprod_S]
    rw [h1, abs_mul, abs_of_pos hns_pos]
    calc (n : ℝ) ^ s * |weightedHomDensity μ F (adjGraphon G) f - weightedHomDensity μ F W' f|
        ≤ (n : ℝ) ^ s * (4 * (ℓ : ℝ) * edgeDiscrepancy G p) :=
          mul_le_mul_of_nonneg_left hcnt hns_pos.le
      _ = 4 * (ℓ : ℝ) * edgeDiscrepancy G p * (n : ℝ) ^ s := by ring
  refine ⟨hhom_bd, fun modeF ↦ ?_⟩
  have ⟨hd0, hd1⟩ := edgeDiscrepancy_nonneg_and_le_one G hp
  have hdiff_mode : |(prescribedCopyCountWith modeF F G S : ℝ) -
      (prescribedCopyCountWith .homomorphism F G S : ℝ)| ≤
      ((Nat.choose s 2 : ℕ) : ℝ) * βp * edgeDiscrepancy G p * (n : ℝ) ^ s := by
    cases modeF with
    | homomorphism =>
      rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ0.le) hd0) hns_pos.le
    | injective =>
      obtain ⟨hle, hdiff⟩ := prescribedCopyCount_inj_diff_le F G S
      have hnonpos : (prescribedCopyCountWith .injective F G S : ℝ) -
          (prescribedCopyCountWith .homomorphism F G S : ℝ) ≤ 0 := by
        have : (prescribedCopyCountWith .injective F G S : ℝ) ≤
            (prescribedCopyCountWith .homomorphism F G S : ℝ) := Nat.cast_le.mpr hle
        linarith
      rw [abs_of_nonpos hnonpos, neg_sub]
      rcases Nat.lt_or_ge s 2 with hs2 | hs2
      · have hch0 : Nat.choose s 2 = 0 := Nat.choose_eq_zero_of_lt hs2
        rw [hch0, Nat.cast_zero, zero_mul] at hdiff ⊢
        simpa [zero_mul] using hdiff
      · have hs1 : 1 ≤ s := by omega
        have hinv := inv_card_le_beta_mul_edgeDiscrepancy_sq G hp
        have hinv_le : ((n : ℝ))⁻¹ ≤ βp * edgeDiscrepancy G p :=
          hinv.trans (mul_le_mul_of_nonneg_left (by nlinarith [hd0, hd1]) hβ0.le)
        have hpow_eq : (n : ℝ) ^ (s - 1) = (n : ℝ)⁻¹ * (n : ℝ) ^ s := by
          conv_rhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
        calc (prescribedCopyCountWith .homomorphism F G S : ℝ) -
              (prescribedCopyCountWith .injective F G S : ℝ)
            ≤ ((Nat.choose s 2 : ℕ) : ℝ) * (n : ℝ) ^ (s - 1) := hdiff
          _ = ((Nat.choose s 2 : ℕ) : ℝ) * (n : ℝ)⁻¹ * (n : ℝ) ^ s := by rw [hpow_eq]; ring
          _ ≤ ((Nat.choose s 2 : ℕ) : ℝ) * (βp * edgeDiscrepancy G p) * (n : ℝ) ^ s := by
              gcongr
          _ = ((Nat.choose s 2 : ℕ) : ℝ) * βp * edgeDiscrepancy G p * (n : ℝ) ^ s := by ring
  have htri : |(prescribedCopyCountWith modeF F G S : ℝ) -
      p ^ ℓ * ∏ i : U', ((S i).card : ℝ)| ≤
      (4 * (ℓ : ℝ) + ((Nat.choose s 2 : ℕ) : ℝ) * βp + 1) * edgeDiscrepancy G p * (n : ℝ) ^ s := by
    have h1 := abs_add_le
      ((prescribedCopyCountWith modeF F G S : ℝ) -
        (prescribedCopyCountWith .homomorphism F G S : ℝ))
      ((prescribedCopyCountWith .homomorphism F G S : ℝ) -
        p ^ ℓ * ∏ i : U', ((S i).card : ℝ))
    have h2 : (prescribedCopyCountWith modeF F G S : ℝ) -
        p ^ ℓ * ∏ i : U', ((S i).card : ℝ) =
        ((prescribedCopyCountWith modeF F G S : ℝ) -
          (prescribedCopyCountWith .homomorphism F G S : ℝ)) +
        ((prescribedCopyCountWith .homomorphism F G S : ℝ) -
          p ^ ℓ * ∏ i : U', ((S i).card : ℝ)) := by ring
    rw [h2]
    have hextra : 0 ≤ edgeDiscrepancy G p * (n : ℝ) ^ s := mul_nonneg hd0 hns_pos.le
    linarith [h1, hdiff_mode, hhom_bd, hextra]
  calc |(prescribedCopyCountWith modeF F G S : ℝ) - p ^ ℓ * ∏ i : U', ((S i).card : ℝ)|
      ≤ (4 * (ℓ : ℝ) + ((Nat.choose s 2 : ℕ) : ℝ) * βp + 1) * edgeDiscrepancy G p * (n : ℝ) ^ s :=
        htri
    _ ≤ (4 * (ℓ : ℝ) + ((Nat.choose s 2 : ℕ) : ℝ) * βp + 1) * (Cmain * δ) * (n : ℝ) ^ s := by
        gcongr
    _ = (4 * (ℓ : ℝ) + ((Nat.choose s 2 : ℕ) : ℝ) * βp + 1) * Cmain * δ * (n : ℝ) ^ s := by
        ring

/-- Prescribed-set subgraph counting corollary: for every fixed graph `H` with at least one edge,
every finite graph `F` on vertex type `U'` with `ℓ` edges, and every `p ∈ (0, 1)`, there exists
`C > 0` depending only on `H`, `F`, and `p` such that for every graph `G` of order `n ≥ 1`
satisfying `HereditaryCountPropWith modeH H p δ G` (with `0 ≤ δ`) and every tuple of subsets
`S : U' → Finset V` (with no disjointness assumption), the prescribed copy count under either
injective or homomorphism counting deviates from `p^ℓ ∏ u, |S u|` by at most `C δ n^{|U'|}`. -/
theorem corollary_prescribed {U : Type u} {U' : Type u'} [Fintype U] [Fintype U']
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (F : SimpleGraph U') [DecidableRel F.Adj]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ (modeH modeF : CountingMode) {V : Type v} [Fintype V]
      (G : SimpleGraph V) {δ : ℝ}, 1 ≤ Fintype.card V → 0 ≤ δ →
      HereditaryCountPropWith modeH H p δ G →
      ∀ S : U' → Finset V,
        |(prescribedCopyCountWith modeF F G S : ℝ) -
            p ^ F.edgeFinset.card * ∏ i : U', ((S i).card : ℝ)| ≤
          C * δ * (Fintype.card V : ℝ) ^ Fintype.card U' := by
  classical
  obtain ⟨Cmain, hCmain_pos, hmain⟩ := theorem_main.{u, v} H hH hp
  let αp : ℝ := min p (1 - p)
  have hα : 0 < αp := lt_min hp.1 (sub_pos.mpr hp.2)
  let βp : ℝ := 48 / αp ^ 2
  have hβ0 : 0 < βp := div_pos (by norm_num) (sq_pos_of_pos hα)
  let C : ℝ := (4 * (F.edgeFinset.card : ℝ) +
    ((Nat.choose (Fintype.card U') 2 : ℕ) : ℝ) * βp + 1) * Cmain
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun modeH modeF {V} _ G {δ} hn1 hδ0 hP S ↦ ?_⟩
  let _instNE : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hdisc_le := hmain modeH G hn1 hδ0 hP
  have hres := (@corollary_prescribed_meas U' V _ _ ⊤
    (@MeasurableSingletonClass.mk V ⊤ (fun _ ↦ trivial))
    _instNE F _ G p δ Cmain hp hdisc_le S).2 modeF
  simpa only [C, mul_assoc] using hres

/-- Global linear hereditary quasirandomness for `C_4` derived from the explicit `C_4` local
expansion and the fixed-threshold reduction. -/
theorem cycleFour_main {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ (mode : CountingMode) {V : Type v} [Fintype V] (G : SimpleGraph V)
      {δ : ℝ}, 1 ≤ Fintype.card V → 0 ≤ δ →
      HereditaryCountPropWith mode (SimpleGraph.cycleGraph 4) p δ G →
      edgeDiscrepancy G p ≤ C * δ := by
  obtain ⟨Cp, hCp, hloc⟩ := cycleFour_local.{v} hp
  refine fixed_threshold_linear_bound (SimpleGraph.cycleGraph 4) (by decide) hp
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2) (le_max_left 1 Cp)
    fun {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_
  refine (hloc μ W hWs hW01).trans (mul_le_mul_of_nonneg_right (le_max_right 1 Cp) ?_)
  exact add_nonneg (hereditaryDefect_nonneg μ (SimpleGraph.cycleGraph 4) (by decide) W p)
    (Real.rpow_nonneg (kernelCutNorm_nonneg _ _) _)

/-- Global linear hereditary quasirandomness for `C_5` derived from the explicit `C_5` quadratic
local expansion and the fixed-threshold reduction. -/
theorem cycleFive_main {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ (mode : CountingMode) {V : Type v} [Fintype V] (G : SimpleGraph V)
      {δ : ℝ}, 1 ≤ Fintype.card V → 0 ≤ δ →
      HereditaryCountPropWith mode (SimpleGraph.cycleGraph 5) p δ G →
      edgeDiscrepancy G p ≤ C * δ := by
  obtain ⟨Cp, hCp, hloc⟩ := cycleFive_local.{v} hp
  refine fixed_threshold_linear_bound (SimpleGraph.cycleGraph 5) (by decide) hp
    (by norm_num : (1 : ℝ) < 2) (le_refl 2) (le_max_left 1 Cp)
    fun {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_
  have h := (hloc μ W hWs hW01).trans (mul_le_mul_of_nonneg_right (le_max_right 1 Cp)
    (add_nonneg (hereditaryDefect_nonneg μ (SimpleGraph.cycleGraph 5) (by decide) W p)
      (sq_nonneg _)))
  simpa only [Real.rpow_two] using h

/-- Any constant `C` for which `disc_p(G) ≤ C δ` holds whenever `G` satisfies
`HereditaryCountPropWith mode H p δ G` must satisfy `(m p^{m-1})^{-1} ≤ C`. -/
theorem constant_lower_bound_of_sharpness {U : Type*} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ (mode : CountingMode) {V : Type} [Fintype V] (G : SimpleGraph V) {δ : ℝ},
      1 ≤ Fintype.card V → 0 ≤ δ → HereditaryCountPropWith mode H p δ G →
      edgeDiscrepancy G p ≤ C * δ) :
    ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1))⁻¹ ≤ C := by
  obtain ⟨n, G, δ, _, hn_pos, hδ_pos, _, hP, _, hlim⟩ := proposition_sharpness H hH hp
  have hle : ∀ j, edgeDiscrepancy (G j) p / δ j ≤ C := fun j ↦ by
    rw [div_le_iff₀ (hδ_pos j)]
    exact hC .injective (G j) (by simpa [Fintype.card_fin] using Nat.succ_le_of_lt (hn_pos j))
      (hδ_pos j).le (hP .injective j)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hle)

/-- Particularization of `constant_lower_bound_of_sharpness` to `H = C_4`: `(4 p^3)^{-1} ≤ C`. -/
theorem constant_lower_bound_cycleFour {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ (mode : CountingMode) {V : Type} [Fintype V] (G : SimpleGraph V) {δ : ℝ},
      1 ≤ Fintype.card V → 0 ≤ δ →
      HereditaryCountPropWith mode (SimpleGraph.cycleGraph 4) p δ G →
      edgeDiscrepancy G p ≤ C * δ) :
    (4 * p ^ 3)⁻¹ ≤ C := by
  have h := constant_lower_bound_of_sharpness (SimpleGraph.cycleGraph 4) (by decide) hp hC
  simpa [cycleFour_edgeFinset_card] using h

end MainResults

end Papers.arxiv_2610_39317

end
