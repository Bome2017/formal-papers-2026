module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.WindowPartition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat

/-!
# Exterior Window Contribution

This module formalizes Proposition 3.1 (`\label{prop:exterior}`) of `arXiv:2606.24972v4` under
standard Lean axioms, proving that the total span of exterior windows in an admissible window
$I = (N, N + W]$ with $N^\theta \le W \le N$ is $o(m W)$ uniformly when the combined prefix-locking
and exterior-continuation word-complexity exponent stays strictly below $\theta$:

1. Denominator-clearing lower bounds at the first strictly exterior state along a locked carry
   graph (`strictlyExterior_initial_gap_ge`), together with exact degree-$d$ preservation and
   geometric growth of the leading monomial coefficient along any positive exterior continuation
   (`strictlyExterior_graphWalk_leadingCoeff_ge`).
2. Injective encoding of exterior window indices $k \in \mathrm{exteriorWindowSet}$ by the tuple
   $(p, \nu, g_1, u, g_2, \mathrm{extWord}, z_k)$ combining the repeated prefix, canonical interior
   step count, boundary transition record, selected exterior continuation word of span exceeding
   $\Lambda_{\mathrm{ext}} L$, and bounded-sublevel terminal coordinate
   (`card_exteriorWindowSet_le`).
3. Uniform $o(m W)$ upper bound on the total span of exterior windows across all admissible windows
   $N^\theta \le W \le N$ (`sum_exteriorWindowSet_le`).

## Main declarations

- `Papers.arxiv_2606_24972.strictlyExterior_initial_gap_ge`: initial strictly exterior gap lower
  bound $\max(-\mu, (b - 1)\mu - 1) \ge (A T)^{-1}$ for an integer-cleared graph of degree $\le d$.
- `Papers.arxiv_2606_24972.strictlyExterior_graphWalk_leadingCoeff_ge`: exact degree $d$ and
  leading-coefficient lower bound $|a_d| \ge b^F / ((b - 1) d! T)$ after a positive gap walk from a
  strictly exterior state.
- `Papers.arxiv_2606_24972.card_exteriorWindowSet_le`: subpower cardinality estimate
  $\#\mathrm{exteriorWindowSet} \le C_{\mathrm{cnt}} L^4 N^{\varepsilon_p + \varepsilon_e}$.
- `Papers.arxiv_2606_24972.sum_exteriorWindowSet_le`: Proposition 3.1 (`\label{prop:exterior}`).

## Source correspondence

- `EP260_v5.tex`, Section 3, lines 540–611 (`arXiv:2606.24972v4`),
  covering Proposition 3.1 (`\label{prop:exterior}`) and `\label{eq:sublevel}`.
-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Initial strictly-exterior gap and continuation leading-coefficient bounds -/

/-- Initial strictly-exterior displacement lower bound: if `P ∈ ℚ[X]` has degree at most `d` and
`(T : ℚ) • P ∈ Polynomial.intValuedInt` with `1 ≤ A` and `1 ≤ T`, then whenever `topState A d P`
is strictly exterior, either `-topState A d P ≥ (A T)⁻¹` or
`(b - 1) * topState A d P - 1 ≥ (A T)⁻¹`. -/
theorem strictlyExterior_initial_gap_ge {b d : ℕ} {A T : ℤ} {P : ℚ[X]}
    (hA : 1 ≤ A) (hT : 1 ≤ T) (hP_deg : P.natDegree ≤ d)
    (hP_int : (T : ℚ) • P ∈ Polynomial.intValuedInt)
    (h_ext : IsStrictlyExteriorState b (topState A d P)) :
    1 / ((A * T : ℤ) : ℚ) ≤ -topState A d P ∨
      1 / ((A * T : ℤ) : ℚ) ≤ ((b - 1 : ℕ) : ℚ) * topState A d P - 1 := by
  have hTP_deg : ((T : ℚ) • P).natDegree ≤ d := (Polynomial.natDegree_smul_le _ _).trans hP_deg
  rcases (mem_intValuedInt_iff_newtonCoeff hTP_deg).mp hP_int d le_rfl with ⟨M, hM⟩
  rw [newtonCoeff_smul] at hM
  have hAQ_pos : (0 : ℚ) < (A : ℚ) := by exact_mod_cast (by omega : 0 < A)
  have hAT_pos : (0 : ℚ) < ((A * T : ℤ) : ℚ) := by
    exact_mod_cast (show 0 < A * T by nlinarith)
  have hAT_mul : ((A * T : ℤ) : ℚ) * topState A d P = (M : ℚ) := by
    rw [topState_def, Int.cast_mul]
    calc
      (A : ℚ) * (T : ℚ) * (newtonCoeff P d / (A : ℚ))
        = (T : ℚ) * newtonCoeff P d := by field_simp [hAQ_pos.ne']
      _ = (M : ℚ) := hM.symm
  rcases (isStrictlyExteriorState_iff b (topState A d P)).mp h_ext with hneg | hup
  · left
    have hMQ_neg : (M : ℚ) < 0 := hAT_mul ▸ mul_neg_of_pos_of_neg hAT_pos hneg
    have hMZ_neg : M < 0 := by exact_mod_cast hMQ_neg
    have hMZ_le : (1 : ℚ) ≤ -(M : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ -M by omega)
    rw [div_le_iff₀ hAT_pos]; linarith
  · right
    let K : ℤ := ((b - 1 : ℕ) : ℤ) * M - A * T
    have hKQ : (K : ℚ) = ((A * T : ℤ) : ℚ) * (((b - 1 : ℕ) : ℚ) * topState A d P - 1) := by
      calc
        (K : ℚ) = ((b - 1 : ℕ) : ℚ) * (M : ℚ) - ((A * T : ℤ) : ℚ) := by
          dsimp [K]; push_cast; ring
        _ = ((b - 1 : ℕ) : ℚ) * (((A * T : ℤ) : ℚ) * topState A d P) - ((A * T : ℤ) : ℚ) := by
          rw [← hAT_mul]
        _ = ((A * T : ℤ) : ℚ) * (((b - 1 : ℕ) : ℚ) * topState A d P - 1) := by ring
    have hKQ_pos : (0 : ℚ) < (K : ℚ) := hKQ ▸ mul_pos hAT_pos (sub_pos.mpr hup)
    have hKZ_pos : 0 < K := by exact_mod_cast hKQ_pos
    have hKZ_ge1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast (by omega : 1 ≤ K)
    rw [div_le_iff₀ hAT_pos]; linarith

/-- Strictly-exterior continuation degree and leading-coefficient lower bound: starting from a
degree-`≤ d` graph `P ∈ ℚ[X]` cleared by `1 ≤ T` whose normalized top state `topState A d P` is
strictly exterior, any positive gap word `gs` transforms `P` to `P_fin = graphWalk b Q w P gs` of
exact `natDegree = d` with `|P_fin.leadingCoeff| ≥ b^{wordSpan gs} / ((b - 1) d! T)`. -/
theorem strictlyExterior_graphWalk_leadingCoeff_ge {b Q d : ℕ} (hb : 2 ≤ b) {A T : ℤ}
    (hA : 1 ≤ A) (hT : 1 ≤ T) {w P : ℚ[X]} (hA_eq : (A : ℚ) = (Q : ℚ) * newtonCoeff w d)
    (hw_deg : w.natDegree ≤ d) (hP_deg : P.natDegree ≤ d)
    (hP_int : (T : ℚ) • P ∈ Polynomial.intValuedInt)
    (h_ext : IsStrictlyExteriorState b (topState A d P)) {gs : List ℕ}
    (hgs : ∀ g ∈ gs, 1 ≤ g) :
    (graphWalk b Q w P gs).natDegree = d ∧
      (b : ℚ) ^ wordSpan gs / (((b - 1 : ℕ) : ℚ) * (d.factorial : ℚ) * (T : ℚ)) ≤
        |(graphWalk b Q w P gs).leadingCoeff| := by
  set P_fin := graphWalk b Q w P gs
  set F := wordSpan gs
  set μ₀ := topState A d P
  set μ_fin := topState A d P_fin
  have hAQ_pos : (0 : ℚ) < (A : ℚ) := by exact_mod_cast (by omega : 0 < A)
  have hTQ_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast (by omega : 0 < T)
  have hAT_pos : (0 : ℚ) < ((A * T : ℤ) : ℚ) := by
    exact_mod_cast (show 0 < A * T by nlinarith)
  have hbm1_ge1 : (1 : ℚ) ≤ ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ b - 1)
  have hbm1_pos : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by linarith
  have hbF_pos : (0 : ℚ) < (b : ℚ) ^ F := pow_pos (by exact_mod_cast (by omega : 0 < b)) F
  have hfac_pos : (0 : ℚ) < (d.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos d
  have hμ_walk : μ_fin = stateWalk b μ₀ gs :=
    topState_graphWalk (by omega : A ≠ 0) hA_eq hw_deg hP_deg gs
  have hwalk_bds := strictlyExterior_stateWalk_bounds hb (μ := μ₀) gs hgs
  have hμ_abs : (b : ℚ) ^ F / (((b - 1 : ℕ) : ℚ) * ((A * T : ℤ) : ℚ)) ≤ |μ_fin| := by
    rcases strictlyExterior_initial_gap_ge hA hT hP_deg hP_int h_ext with hlo | hhi
    · have hμ₀_neg : μ₀ < 0 := by have := div_pos zero_lt_one hAT_pos; linarith
      have hneg_fin : (b : ℚ) ^ F * (-μ₀) ≤ -μ_fin := by
        rw [hμ_walk]; linarith [(hwalk_bds.1 hμ₀_neg).1]
      have h1 : (b : ℚ) ^ F / ((A * T : ℤ) : ℚ) ≤ -μ_fin := by
        rw [div_eq_mul_one_div]; exact (mul_le_mul_of_nonneg_left hlo hbF_pos.le).trans hneg_fin
      have h2 : (b : ℚ) ^ F / (((b - 1 : ℕ) : ℚ) * ((A * T : ℤ) : ℚ)) ≤
          (b : ℚ) ^ F / ((A * T : ℤ) : ℚ) :=
        div_le_div_of_nonneg_left hbF_pos.le hAT_pos (by nlinarith)
      exact (h2.trans h1).trans (neg_le_abs μ_fin)
    · have hE_pos : 0 < ((b - 1 : ℕ) : ℚ) * μ₀ - 1 :=
        lt_of_lt_of_le (div_pos zero_lt_one hAT_pos) hhi
      have h1 : (b : ℚ) ^ F / ((A * T : ℤ) : ℚ) ≤ ((b - 1 : ℕ) : ℚ) * μ_fin := by
        have ha : (b : ℚ) ^ F / ((A * T : ℤ) : ℚ) ≤
            (b : ℚ) ^ F * (((b - 1 : ℕ) : ℚ) * μ₀ - 1) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hhi hbF_pos.le
        rw [hμ_walk]; linarith [hwalk_bds.2 hE_pos]
      have h2 : (b : ℚ) ^ F / (((b - 1 : ℕ) : ℚ) * ((A * T : ℤ) : ℚ)) ≤ μ_fin := by
        rw [mul_comm ((b - 1 : ℕ) : ℚ), ← div_div, div_le_iff₀' hbm1_pos]; exact h1
      exact h2.trans (le_abs_self μ_fin)
  have hP_fin_deg : P_fin.natDegree ≤ d := natDegree_graphWalk_le b Q hw_deg hP_deg gs
  have hcoeff_eq : P_fin.coeff d = ((A : ℚ) / (d.factorial : ℚ)) * μ_fin := by
    dsimp [μ_fin]; rw [topState_def, newtonCoeff_top_eq_factorial_mul_coeff hP_fin_deg]
    field_simp [hAQ_pos.ne', hfac_pos.ne']
  have habs_coeff : |P_fin.coeff d| = ((A : ℚ) / (d.factorial : ℚ)) * |μ_fin| := by
    rw [hcoeff_eq, abs_mul, abs_of_pos (div_pos hAQ_pos hfac_pos)]
  have hcoeff_ge :
      (b : ℚ) ^ F / (((b - 1 : ℕ) : ℚ) * (d.factorial : ℚ) * (T : ℚ)) ≤ |P_fin.coeff d| := by
    rw [habs_coeff]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hμ_abs (div_pos hAQ_pos hfac_pos).le)
    push_cast; field_simp [hAQ_pos.ne', hfac_pos.ne', hbm1_pos.ne', hTQ_pos.ne']
  have hcoeff_pos : 0 < |P_fin.coeff d| := lt_of_lt_of_le (by positivity) hcoeff_ge
  have hdeg_eq : P_fin.natDegree = d :=
    le_antisymm hP_fin_deg (Polynomial.le_natDegree_of_ne_zero (abs_pos.mp hcoeff_pos))
  exact ⟨hdeg_eq, by rwa [Polynomial.leadingCoeff, hdeg_eq]⟩

/-! ### Injective continuation-sublevel encoding and exterior cardinality bound -/

private noncomputable def midTransitionRecord (b : ℕ) (μ : ℚ) (gs : List ℕ) :
    Option ℕ × ℕ × Option ℕ := by
  classical
  exact
    if h : ∃ rcd : Option ℕ × ℕ × Option ℕ,
        rcd.2.1 ≤ gs.length ∧ (∀ g, rcd.1 = some g → g ∈ gs) ∧
          (∀ g, rcd.2.2 = some g → g ∈ gs) ∧
          transitionMidWord b μ gs =
            rcd.1.toList ++ List.replicate rcd.2.1 1 ++ rcd.2.2.toList then
      h.choose
    else (none, 0, none)

private theorem midTransitionRecord_spec {b : ℕ} (hb : 2 ≤ b) (μ : ℚ) (gs : List ℕ)
    (hpos : ∀ g ∈ gs, 1 ≤ g) :
    let rcd := midTransitionRecord b μ gs
    rcd.2.1 ≤ gs.length ∧ (∀ g, rcd.1 = some g → g ∈ gs) ∧
      (∀ g, rcd.2.2 = some g → g ∈ gs) ∧
      transitionMidWord b μ gs =
        rcd.1.toList ++ List.replicate rcd.2.1 1 ++ rcd.2.2.toList := by
  obtain ⟨_, g₁, g₂, u, hu, hg₁, hg₂, hmid⟩ := trajectory_decomposition_and_span b hb μ gs hpos
  have hex : ∃ rcd : Option ℕ × ℕ × Option ℕ,
      rcd.2.1 ≤ gs.length ∧ (∀ g, rcd.1 = some g → g ∈ gs) ∧
        (∀ g, rcd.2.2 = some g → g ∈ gs) ∧
        transitionMidWord b μ gs =
          rcd.1.toList ++ List.replicate rcd.2.1 1 ++ rcd.2.2.toList :=
    ⟨(g₁, u, g₂), hu, hg₁, hg₂, hmid⟩
  change (midTransitionRecord b μ gs).2.1 ≤ gs.length ∧ _
  have hdef : midTransitionRecord b μ gs = hex.choose := by
    classical rw [midTransitionRecord]; split_ifs; rfl
  rw [hdef]; exact hex.choose_spec

private noncomputable def boundedSublevelFinset (H : ℝ[X]) (d : ℕ) (Y c_low : ℝ) : Finset ℤ := by
  classical
  exact
    if h : H.natDegree = d ∧ 1 ≤ d ∧ 0 ≤ Y ∧ 0 < c_low ∧ c_low ≤ |H.leadingCoeff| then
      (card_int_sublevel_le h.1 h.2.1 h.2.2.1 Set.univ).1.toFinset
    else ∅

private theorem mem_boundedSublevelFinset_of_bounds {H : ℝ[X]} {d : ℕ} {Y c_low : ℝ}
    (hdeg : H.natDegree = d) (hd : 1 ≤ d) (hY : 0 ≤ Y) (hc_pos : 0 < c_low)
    (hlc : c_low ≤ |H.leadingCoeff|) {z : ℤ} (hz : |H.eval (z : ℝ)| ≤ Y) :
    z ∈ boundedSublevelFinset H d Y c_low := by
  classical
  rw [boundedSublevelFinset]
  split_ifs with h
  · rw [Set.Finite.mem_toFinset]; exact ⟨trivial, hz⟩
  · exact (h ⟨hdeg, hd, hY, hc_pos, hlc⟩).elim

private theorem card_boundedSublevelFinset_le (H : ℝ[X]) (d : ℕ) {Y c_low : ℝ}
    (hY : 0 ≤ Y) (hc_pos : 0 < c_low) :
    ((boundedSublevelFinset H d Y c_low).card : ℝ) ≤
      (d : ℝ) + 2 * (d : ℝ) * (Y / c_low) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have hrhs_nn : 0 ≤ (d : ℝ) + 2 * (d : ℝ) * (Y / c_low) ^ ((1 : ℝ) / (d : ℝ)) := by
    have := Real.rpow_nonneg (div_nonneg hY hc_pos.le) ((1 : ℝ) / (d : ℝ)); positivity
  rw [boundedSublevelFinset]
  split_ifs with h
  · obtain ⟨hdeg, hd, _, _, hlc⟩ := h
    have hsub := card_int_sublevel_le hdeg hd hY Set.univ
    have hcard_eq : (hsub.1.toFinset.card : ℝ) =
        ({n ∈ (Set.univ : Set ℤ) | |H.eval (n : ℝ)| ≤ Y}.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_eq_toFinset_card _ hsub.1).symm
    rw [hcard_eq]
    refine hsub.2.trans ?_
    have hrpow_le : (Y / |H.leadingCoeff|) ^ ((1 : ℝ) / (d : ℝ)) ≤
        (Y / c_low) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow (div_nonneg hY (lt_of_lt_of_le hc_pos hlc).le)
        (div_le_div_of_nonneg_left hY hc_pos hlc) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hrpow_le (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
  · rw [Finset.card_empty, Nat.cast_zero]; exact hrhs_nn

private structure ExtRecordCode where
  p : List ℕ
  ν : ℕ
  g₁ : Option ℕ
  u : ℕ
  g₂ : Option ℕ
  extWord : List ℕ
  deriving DecidableEq

private def mkExtRecordCode :
    (List ℕ × ℕ × Option ℕ) × (ℕ × Option ℕ × List ℕ) ↪ ExtRecordCode where
  toFun x := ⟨x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2.1, x.2.2.2⟩
  inj' := by rintro ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ h; cases h; rfl

private def gapOptionFinset (G_gap : ℕ) : Finset (Option ℕ) :=
  insert none ((Finset.Icc 1 G_gap).image some)

private theorem card_gapOptionFinset (G_gap : ℕ) :
    (gapOptionFinset G_gap).card = G_gap + 1 := by
  rw [gapOptionFinset, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective ℕ), Nat.card_Icc]; omega

private noncomputable def extCodeBox (m G_gap : ℕ) (S_lock S_ext : ℝ) : Finset ExtRecordCode :=
  (((positiveWords m S_lock ×ˢ Finset.range (m + 1) ×ˢ gapOptionFinset G_gap) ×ˢ
      (Finset.range (m + 1) ×ˢ gapOptionFinset G_gap ×ˢ positiveWords m S_ext))).map
    mkExtRecordCode

private theorem card_extCodeBox (m G_gap : ℕ) (S_lock S_ext : ℝ) :
    ((extCodeBox m G_gap S_lock S_ext).card : ℝ) =
      ((positiveWords m S_lock).card : ℝ) * ((positiveWords m S_ext).card : ℝ) *
        (((m + 1 : ℕ) : ℝ) ^ 2 * ((G_gap + 1 : ℕ) : ℝ) ^ 2) := by
  rw [extCodeBox, Finset.card_map]
  simp only [Finset.card_product, Finset.card_range, card_gapOptionFinset]; push_cast; ring

private theorem mem_extCodeBox_of_parts {m G_gap : ℕ} {S_lock S_ext : ℝ} {c : ExtRecordCode}
    (hp : c.p ∈ positiveWords m S_lock) (hν : c.ν ≤ m) (hg₁ : c.g₁ ∈ gapOptionFinset G_gap)
    (hu : c.u ≤ m) (hg₂ : c.g₂ ∈ gapOptionFinset G_gap)
    (hext : c.extWord ∈ positiveWords m S_ext) :
    c ∈ extCodeBox m G_gap S_lock S_ext := by
  rw [extCodeBox, Finset.mem_map]
  refine ⟨((c.p, c.ν, c.g₁), (c.u, c.g₂, c.extWord)), ?_, by cases c; rfl⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hν), hg₁⟩⟩,
     Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hu),
      Finset.mem_product.mpr ⟨hg₂, hext⟩⟩⟩

private noncomputable def extRecordPreExt (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ)
    (c : ExtRecordCode) : List ℕ :=
  canonicalInteriorWalk b (lockedPrefixMu b Q d w C₀ S N W c.p) c.ν ++
    (c.g₁.toList ++ List.replicate c.u 1 ++ c.g₂.toList)

private noncomputable def extRecordPoly (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ)
    (c : ExtRecordCode) : ℝ[X] :=
  (graphWalk b Q w (lockedPrefixGraph b Q d w C₀ S N W c.p)
    (extRecordPreExt b Q d w C₀ S N W c ++ c.extWord)).map (algebraMap ℚ ℝ)

private noncomputable def extTotalBox (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W m G_gap : ℕ) (S_lock S_ext Y c_low : ℝ) : Finset (ExtRecordCode × ℤ) :=
  (extCodeBox m G_gap S_lock S_ext).biUnion fun c ↦
    (boundedSublevelFinset (extRecordPoly b Q d w C₀ S N W c) d Y c_low).image (fun z ↦ (c, z))

private theorem card_extTotalBox_le (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W m G_gap : ℕ) (S_lock S_ext : ℝ) {Y c_low K_sub : ℝ} (hY : 0 ≤ Y) (hc_pos : 0 < c_low)
    (hK_eq : (d : ℝ) + 2 * (d : ℝ) * (Y / c_low) ^ ((1 : ℝ) / (d : ℝ)) = K_sub) :
    (extTotalBox b Q d w C₀ S N W m G_gap S_lock S_ext Y c_low).card ≤
      (extCodeBox m G_gap S_lock S_ext).card * Nat.floor K_sub := by
  rw [extTotalBox]
  refine Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ Nat.floor K_sub) fun c _ ↦ ?_).trans_eq ?_)
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    exact Nat.le_floor (hK_eq ▸ card_boundedSublevelFinset_le _ d hY hc_pos)
  · rw [Finset.sum_const, smul_eq_mul]

private noncomputable def extWindowCode (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W k : ℕ) :
    ExtRecordCode × ℤ :=
  let p := windowPrefix d b S N W k
  let rem := windowPostPrefix d b S N W k
  let μ_p := lockedPrefixMu b Q d w C₀ S N W p
  let intPref := interiorPrefix b μ_p rem
  let midWord := transitionMidWord b μ_p rem
  let extSuff := exteriorSuffix b μ_p rem
  let extWord := (spanSplit (extTarget d (logScale b N)) extSuff).1
  let rcd := midTransitionRecord b μ_p rem
  let z_nat := supportEnum S k + wordSpan p + wordSpan (intPref ++ midWord ++ extWord)
  (⟨p, intPref.length, rcd.1, rcd.2.1, rcd.2.2, extWord⟩, (z_nat : ℤ))

private theorem extRecordPreExt_windowCode {b Q d : ℕ} (hb : 2 ≤ b) (w : ℚ[X]) (C₀ : ℝ)
    (S : Set ℕ) (N W k : ℕ) (hrem_pos : ∀ g ∈ windowPostPrefix d b S N W k, 1 ≤ g) :
    extRecordPreExt b Q d w C₀ S N W (extWindowCode b Q d w C₀ S N W k).1 =
      interiorPrefix b (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
        (windowPostPrefix d b S N W k) ++
      transitionMidWord b (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
        (windowPostPrefix d b S N W k) := by
  have hrcd := midTransitionRecord_spec hb
    (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
    (windowPostPrefix d b S N W k) hrem_pos
  dsimp only [extWindowCode, extRecordPreExt]
  rw [← interiorPrefix_eq_canonicalInteriorWalk hb, ← hrcd.2.2.2]

/-- Subpower cardinality upper bound on `exteriorWindowSet`: uniformly for sufficiently large `N`
and all `W ≤ N` with `windowDensity S N W ≤ δ₀ ≤ 1 / 4`, the number of exterior windows is at most
`C_cnt * L^4 * N^{ε_p + ε_e}` for an explicit positive constant `C_cnt` independent of `N` and
`W`. -/
theorem card_exteriorWindowSet_le {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hd : 1 ≤ d) (hw_deg : w.natDegree ≤ d)
    (hw_top : 1 ≤ newtonCoeff w d) (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ))
    {S : Set ℕ} (hS_inf : S.Infinite) {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {C₀ : ℝ}
    (hC₀ : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4) :
    let Q := Nat.radicalCoprimePart b Q_full
    let C_lock : ℝ := lockConst d + (d : ℝ) + 1
    let C_ext : ℝ := extConst d + (d : ℝ) + 1
    let ρ₀ : ℝ := Real.sqrt δ₀
    ∃ C_cnt : ℝ, 0 < C_cnt ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ W ≤ N,
        windowDensity S N W ≤ δ₀ →
        ((exteriorWindowSet b Q d w C₀ S N W).card : ℝ) ≤
          C_cnt * (logScale b N : ℝ) ^ 4 *
            (N : ℝ) ^ (wordEntropyExp b C_lock ρ₀ + wordEntropyExp b C_ext ρ₀) := by
  intro Q C_lock C_ext ρ₀
  obtain ⟨hA_pos, hA_eq⟩ := topNormFactor_pos_and_cast
    (Nat.succ_le_of_lt (Nat.radicalCoprimePart_pos b Q_full)) hw_int hw_deg hw_top
  set A := topNormFactor Q d w
  set s := triangularDim d
  set ε_p : ℝ := wordEntropyExp b C_lock ρ₀
  set ε_e : ℝ := wordEntropyExp b C_ext ρ₀
  have hClock_ge3 : 3 ≤ C_lock := by
    dsimp [C_lock]; rw [lockConst_def]
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) s]
  have hCext_ge3 : 3 ≤ C_ext := by
    dsimp [C_ext]; rw [extConst_def]
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) s]
  have hClock_pos : 0 < C_lock := by linarith
  have hCext_pos : 0 < C_ext := by linarith
  have hρ_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hδ₀_pos
  have hρ_half : ρ₀ ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hδ₀_le
    rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hρ_lock : ρ₀ ≤ min (1 / 2 : ℝ) (C_lock / 2) := le_min hρ_half (by linarith)
  have hρ_ext : ρ₀ ≤ min (1 / 2 : ℝ) (C_ext / 2) := le_min hρ_half (by linarith)
  let K_sub : ℝ :=
    (d : ℝ) + 2 * (d : ℝ) *
      (carryBoundConst b Q w * (4 : ℝ) ^ d * ((b - 1 : ℕ) : ℝ) * (d.factorial : ℝ)) ^
        ((1 : ℝ) / (d : ℝ))
  have hK_sub_pos : 0 < K_sub := by
    dsimp [K_sub]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hbase_nn : 0 ≤ carryBoundConst b Q w * (4 : ℝ) ^ d *
        ((b - 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
      have := one_le_carryBoundConst b Q w; positivity
    have := Real.rpow_nonneg hbase_nn ((1 : ℝ) / (d : ℝ)); positivity
  let C_cnt : ℝ :=
    4 * ((d : ℝ) + localGapConst b Q w d + 1) ^ 2 * K_sub *
      wordCountConst b C_lock ρ₀ * wordCountConst b C_ext ρ₀
  have hC_cnt_pos : 0 < C_cnt := by
    dsimp [C_cnt]
    have := localGapConst_pos b Q w d
    have := one_le_wordCountConst hb hClock_pos hρ_pos hρ_lock
    have := one_le_wordCountConst hb hCext_pos hρ_pos hρ_ext
    positivity
  rcases supportEnum_le_three_mul_and_window_disp hb hw_int hw_deg hw_pos hS_inf hQ_full hser
    with ⟨N_disp, hN_disp⟩
  rcases windowPrefix_bounds hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀ with ⟨N_pref, hN_pref⟩
  rcases lockedPrefixGraph_spec hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀
    with ⟨N_lock, hN_lock⟩
  rcases exteriorWindow_span_ge hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀
    with ⟨N_dich, hN_dich⟩
  let L_min : ℕ := Nat.ceil (1 + localGapConst b Q w d) + 1
  refine ⟨C_cnt, hC_cnt_pos, max (b ^ L_min) (max N_disp (max N_pref (max N_lock N_dich))),
    fun N hN W hWN hδ ↦ ?_⟩
  have hL_ge : L_min ≤ logScale b N := logScale_ge_of_pow_le hb ((le_max_left _ _).trans hN)
  have hL1 : 1 ≤ logScale b N := le_trans (by omega : 1 ≤ L_min) hL_ge
  have hL1R : (1 : ℝ) ≤ (logScale b N : ℝ) := by exact_mod_cast hL1
  have hN2 : 2 ≤ N := by
    have hb_pow : b ≤ b ^ L_min := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ L_min)
    exact hb.trans (hb_pow.trans ((le_max_left _ _).trans hN))
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  by_cases hW0 : W = 0
  · subst hW0
    have hemp : exteriorWindowSet b Q d w C₀ S N 0 = ∅ := by
      ext k
      simp [mem_exteriorWindowSet_iff, mem_nonrareLongWindowSet_iff, mem_longWindowSet_iff,
        mem_windowIndexSet_iff hS_inf]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have := Real.rpow_nonneg hN_posR.le (ε_p + ε_e); positivity
  have hW1 : 1 ≤ W := Nat.pos_of_ne_zero hW0
  have hN_d : N_disp ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_p : N_pref ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_l : N_lock ≤ N :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_di : N_dich ≤ N :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  set L := logScale b N
  set m := windowWordLen b S N W
  have hL_gap : 1 + localGapConst b Q w d ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hL_ge))
  set B_gap : ℝ := (d : ℝ) * (L : ℝ) + localGapConst b Q w d
  have hB_gap_nn : 0 ≤ B_gap := by dsimp [B_gap]; have := localGapConst_pos b Q w d; positivity
  set G_gap : ℕ := Nat.floor B_gap
  let Y : ℝ := carryBoundConst b Q w * (4 * (N : ℝ)) ^ d
  let c_low : ℝ := (N : ℝ) ^ d / (((b - 1 : ℕ) : ℝ) * (d.factorial : ℝ))
  have hbm1_posR : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  have hfac_posR : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hY_nn : 0 ≤ Y := by dsimp [Y]; have := one_le_carryBoundConst b Q w; positivity
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have hmaps_to : ∀ k ∈ exteriorWindowSet b Q d w C₀ S N W,
      extWindowCode b Q d w C₀ S N W k ∈
        extTotalBox b Q d w C₀ S N W m G_gap (C_lock * (L : ℝ)) (C_ext * (L : ℝ)) Y c_low := by
    intro k hk
    obtain ⟨hk_nonrare, _⟩ := mem_exteriorWindowSet_iff.mp hk
    obtain ⟨hk_long, hk_occ_card⟩ := mem_nonrareLongWindowSet_iff.mp hk_nonrare
    obtain ⟨hk_win, hVk_gt⟩ := mem_longWindowSet_iff.mp hk_long
    have hk_Ioc := (mem_windowIndexSet_iff hS_inf).mp hk_win
    obtain ⟨hcat_prem, hp_word, hrem_word, _, _, hp_mem, _, hrem_gaps⟩ :=
      hN_pref N hN_p W hWN k hk_long
    have hrem_pos : ∀ g ∈ windowPostPrefix d b S N W k, 1 ≤ g := fun g hg ↦ (hrem_gaps g hg).1
    have hrem_floor : ∀ g ∈ windowPostPrefix d b S N W k, g ≤ G_gap :=
      fun g hg ↦ Nat.le_floor (hrem_gaps g hg).2
    obtain ⟨hcat_rem, _⟩ := trajectory_decomposition_and_span b hb
      (lockedPrefixMu b Q d w C₀ S N W (windowPrefix d b S N W k))
      (windowPostPrefix d b S N W k) hrem_pos
    set p := windowPrefix d b S N W k
    set rem := windowPostPrefix d b S N W k
    set P_p := lockedPrefixGraph b Q d w C₀ S N W p
    set μ_p := lockedPrefixMu b Q d w C₀ S N W p
    set intPref := interiorPrefix b μ_p rem
    set midWord := transitionMidWord b μ_p rem
    set extSuff := exteriorSuffix b μ_p rem
    set preExt := intPref ++ midWord
    set extWord := (spanSplit (extTarget d L) extSuff).1
    set restWord := (spanSplit (extTarget d L) extSuff).2
    have hrem_len : rem.length ≤ m := by
      have h := congrArg List.length hcat_prem
      rw [List.length_append, length_windowWord] at h; omega
    have hrcd := midTransitionRecord_spec hb μ_p rem hrem_pos
    have hint_len : intPref.length ≤ m := by
      have h := congrArg List.length hcat_rem
      rw [List.length_append, List.length_append] at h; omega
    have hu_len : (midTransitionRecord b μ_p rem).2.1 ≤ m := hrcd.1.trans hrem_len
    have hg1_mem : (midTransitionRecord b μ_p rem).1 ∈ gapOptionFinset G_gap := by
      cases hg : (midTransitionRecord b μ_p rem).1 with
      | none => simp [gapOptionFinset]
      | some g =>
        have hgm := hrcd.2.1 g hg
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_Icc.mpr ⟨hrem_pos g hgm, hrem_floor g hgm⟩))
    have hg2_mem : (midTransitionRecord b μ_p rem).2.2 ∈ gapOptionFinset G_gap := by
      cases hg : (midTransitionRecord b μ_p rem).2.2 with
      | none => simp [gapOptionFinset]
      | some g =>
        have hgm := hrcd.2.2.1 g hg
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_Icc.mpr ⟨hrem_pos g hgm, hrem_floor g hgm⟩))
    have hext_span_ge := hN_dich N hN_di W hWN (hδ.trans hδ₀_le) k hk
    have hC₀_ext : 4 * (extConst d + 2) ≤ C₀ := (minLongSpanConst_bounds hC₀).2.2.2.1
    have htarget_cast : (extTarget d L : ℝ) = extConst d * (L : ℝ) + 1 := by
      rw [extTarget_def, extConst_def]; push_cast; ring
    have htarget_lt : (extTarget d L : ℝ) < (wordSpan extSuff : ℝ) := by
      have h1 : (extTarget d L : ℝ) ≤ (extConst d + 2) * (L : ℝ) := by
        rw [htarget_cast]
        have : (extConst d + 2) * (L : ℝ) = extConst d * (L : ℝ) + 2 * (L : ℝ) := by ring
        linarith
      have h2 : (extConst d + 2) * (L : ℝ) ≤ (1 / 4 : ℝ) * (C₀ * (L : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hC₀_ext (Nat.cast_nonneg (α := ℝ) L); linarith
      exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le (by linarith) hext_span_ge)
    have htarget_le : extTarget d L ≤ wordSpan extSuff := (Nat.cast_lt.mp htarget_lt).le
    have hextSuff_ne : extSuff ≠ [] := fun hemp ↦ by
      rw [hemp, wordSpan_nil, extTarget_def] at htarget_le; omega
    have hF_ge : extTarget d L ≤ wordSpan extWord := le_wordSpan_spanSplit_fst htarget_le
    have hextSuff_gaps : ∀ g ∈ extSuff, 1 ≤ g ∧ g ≤ G_gap := fun g hg ↦ by
      have hg_rem : g ∈ rem := hcat_rem ▸ List.mem_append_right _ hg
      exact ⟨hrem_pos g hg_rem, hrem_floor g hg_rem⟩
    have hsplit_ext : extWord ++ restWord = extSuff := spanSplit_append (extTarget d L) extSuff
    have hextWord_pos : ∀ g ∈ extWord, 1 ≤ g := fun g hg ↦
      (hextSuff_gaps g (hsplit_ext ▸ List.mem_append_left _ hg)).1
    have hcont_split : (preExt ++ extWord) ++ restWord = rem := by
      rw [List.append_assoc, hsplit_ext]; exact hcat_rem
    have hextWord_len : extWord.length ≤ m := by
      have h := congrArg List.length hcont_split
      rw [List.length_append, List.length_append] at h; omega
    have hF_le_real : (wordSpan extWord : ℝ) ≤ C_ext * (L : ℝ) := by
      have h1 : (wordSpan extWord : ℝ) ≤ (extTarget d L : ℝ) + (G_gap : ℝ) :=
        by exact_mod_cast wordSpan_spanSplit_fst_le fun g hg ↦ (hextSuff_gaps g hg).2
      have hG_le : (G_gap : ℝ) ≤ (d : ℝ) * (L : ℝ) + localGapConst b Q w d :=
        Nat.floor_le hB_gap_nn
      have : C_ext * (L : ℝ) = extConst d * (L : ℝ) + (d : ℝ) * (L : ℝ) + (L : ℝ) := by
        dsimp [C_ext]; ring
      linarith [htarget_cast, hL_gap]
    have hcode_mem :
        (extWindowCode b Q d w C₀ S N W k).1 ∈
          extCodeBox m G_gap (C_lock * (L : ℝ)) (C_ext * (L : ℝ)) :=
      mem_extCodeBox_of_parts hp_mem hint_len hg1_mem hu_len hg2_mem
        ((mem_positiveWords_iff (by positivity)).mpr ⟨hextWord_pos, hextWord_len, hF_le_real⟩)
    obtain ⟨hPp_deg, hPp_eval, T_p, hTp_pos, hTp_le, hTp_int⟩ :=
      hN_lock N hN_l W hWN p hk_occ_card
    have hk_occ : k ∈ prefixOccSet d b C₀ S N W p := mem_prefixOccSet_iff.mpr ⟨hk_long, rfl⟩
    have h_ext_state : IsStrictlyExteriorState b (stateWalk b μ_p preExt) :=
      isStrictlyExteriorState_before_exteriorSuffix hextSuff_ne hcat_rem
    set P_ext := graphWalk b Q w P_p preExt
    have hPext_deg : P_ext.natDegree ≤ d := natDegree_graphWalk_le b Q hw_deg hPp_deg preExt
    have hPext_int : (T_p : ℚ) • P_ext ∈ Polynomial.intValuedInt :=
      intValuedInt_smul_graphWalk b Q hw_int hTp_int preExt
    have htop_ext : topState A d P_ext = stateWalk b μ_p preExt := by
      rw [topState_graphWalk (by omega : A ≠ 0) hA_eq hw_deg hPp_deg preExt, ← lockedPrefixMu_def]
    obtain ⟨hPfin_deg, hPfin_lc⟩ := strictlyExterior_graphWalk_leadingCoeff_ge hb hA_pos hTp_pos
      hA_eq hw_deg hPext_deg hPext_int (htop_ext.symm ▸ h_ext_state) hextWord_pos
    set H_k := extRecordPoly b Q d w C₀ S N W (extWindowCode b Q d w C₀ S N W k).1
    have hpoly_eq : H_k = (graphWalk b Q w P_ext extWord).map (algebraMap ℚ ℝ) := by
      dsimp [H_k]
      rw [extRecordPoly, extRecordPreExt_windowCode hb w C₀ S N W k hrem_pos]
      dsimp only [extWindowCode]; rw [graphWalk_append]
    have hinj_QR : Function.Injective (algebraMap ℚ ℝ) := RingHom.injective (algebraMap ℚ ℝ)
    have hH_deg : H_k.natDegree = d :=
      (hpoly_eq ▸ Polynomial.natDegree_map_eq_of_injective hinj_QR _).trans hPfin_deg
    have hH_lc_eq : |H_k.leadingCoeff| =
        ((|(graphWalk b Q w P_ext extWord).leadingCoeff| : ℚ) : ℝ) := by
      rw [hpoly_eq, Polynomial.leadingCoeff_map_of_injective hinj_QR, eq_ratCast, ← Rat.cast_abs]
    have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    have hN_le_bL : (N : ℝ) ≤ (b : ℝ) ^ L := by
      have hceil : Real.logb (b : ℝ) (N : ℝ) ≤ (L : ℝ) := by
        dsimp [L]; rw [logScale_def]; exact Nat.le_ceil _
      calc
        (N : ℝ) = (b : ℝ) ^ Real.logb (b : ℝ) (N : ℝ) :=
          (Real.rpow_logb (by linarith) hb_gt1.ne' hN_posR).symm
        _ ≤ (b : ℝ) ^ (L : ℝ) := (Real.rpow_le_rpow_left_iff hb_gt1).mpr hceil
        _ = (b : ℝ) ^ L := Real.rpow_natCast _ _
    have hds_le_F : (d + s) * L ≤ wordSpan extWord := by
      rw [extTarget_def] at hF_ge
      have h1 : (d + triangularDim d) * L ≤ (d + triangularDim d + 2) * L :=
        Nat.mul_le_mul_right L (by omega)
      dsimp [s]; omega
    have hNW_le_bF : (N : ℝ) ^ d * (W : ℝ) ^ s ≤ (b : ℝ) ^ wordSpan extWord := by
      have hWs_le : (W : ℝ) ^ s ≤ (N : ℝ) ^ s :=
        pow_le_pow_left₀ (Nat.cast_nonneg W) (by exact_mod_cast hWN) s
      calc
        (N : ℝ) ^ d * (W : ℝ) ^ s
          ≤ (N : ℝ) ^ d * (N : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left hWs_le (pow_nonneg (Nat.cast_nonneg N) d)
        _ = (N : ℝ) ^ (d + s) := (pow_add (N : ℝ) d s).symm
        _ ≤ ((b : ℝ) ^ L) ^ (d + s) := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_bL (d + s)
        _ = (b : ℝ) ^ ((d + s) * L) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ (b : ℝ) ^ wordSpan extWord := pow_le_pow_right₀ hb_gt1.le hds_le_F
    have hWs_posR : (0 : ℝ) < (W : ℝ) ^ s := pow_pos (by exact_mod_cast hW1) s
    have hTp_posR : (0 : ℝ) < (T_p : ℝ) := by exact_mod_cast (by omega : 0 < T_p)
    have hTp_le_WsR : (T_p : ℝ) ≤ (W : ℝ) ^ s := by exact_mod_cast hTp_le
    have hH_lc_ge : c_low ≤ |H_k.leadingCoeff| := by
      have hPfin_lcR :
          (b : ℝ) ^ wordSpan extWord / (((b - 1 : ℕ) : ℝ) * (d.factorial : ℝ) * (T_p : ℝ)) ≤
            |H_k.leadingCoeff| := by rw [hH_lc_eq]; exact_mod_cast hPfin_lc
      refine le_trans ?_ hPfin_lcR
      calc
        c_low
          = ((N : ℝ) ^ d * (W : ℝ) ^ s) /
              (((b - 1 : ℕ) : ℝ) * (d.factorial : ℝ) * (W : ℝ) ^ s) := by
            dsimp [c_low]; field_simp [hbm1_posR.ne', hfac_posR.ne', hWs_posR.ne']
        _ ≤ (b : ℝ) ^ wordSpan extWord /
              (((b - 1 : ℕ) : ℝ) * (d.factorial : ℝ) * (W : ℝ) ^ s) :=
            div_le_div_of_nonneg_right hNW_le_bF (by positivity)
        _ ≤ (b : ℝ) ^ wordSpan extWord /
              (((b - 1 : ℕ) : ℝ) * (d.factorial : ℝ) * (T_p : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hTp_le_WsR (by positivity))
    set contWord := preExt ++ extWord
    have hcont_len : contWord.length ≤ rem.length := by
      have h := congrArg List.length hcont_split; rw [List.length_append] at h; omega
    have hcont_word : windowWord S (k + p.length) contWord.length = contWord := by
      rw [← take_windowWord S (k + p.length) hcont_len, ← hrem_word, ← hcont_split, List.take_left]
    have hakp : supportEnum S k + wordSpan p = supportEnum S (k + p.length) := by
      calc
        supportEnum S k + wordSpan p
          = supportEnum S k + wordSpan (windowWord S k p.length) := by rw [hp_word]
        _ = supportEnum S (k + p.length) := supportEnum_add_wordSpan_windowWord hS_inf k p.length
    have heval_carry :
        carrySeq b Q w S (supportEnum S k + wordSpan p + wordSpan contWord) =
          Rat.cast
            ((graphWalk b Q w P_ext extWord).eval
              ((supportEnum S k + wordSpan p + wordSpan contWord : ℕ) : ℚ)) := by
      have hbase : carrySeq b Q w S (supportEnum S (k + p.length)) =
          Rat.cast (P_p.eval ((supportEnum S (k + p.length) : ℕ) : ℚ)) := by
        rw [← hakp]; exact hPp_eval k hk_occ
      have hwalk := carrySeq_eq_eval_graphWalk hb Q w P_p hS_inf (k + p.length) contWord.length
        hbase
      rw [hcont_word, ← hakp] at hwalk
      dsimp only [contWord, P_ext] at hwalk ⊢
      rwa [graphWalk_append] at hwalk
    set z_nat := supportEnum S k + wordSpan p + wordSpan contWord
    have hz_eq_enum : z_nat = supportEnum S (k + (p.length + contWord.length)) := by
      dsimp [z_nat]
      rw [hakp, ← hcont_word, supportEnum_add_wordSpan_windowWord hS_inf, Nat.add_assoc]
      simp only [length_windowWord]
    have htot_len : p.length + contWord.length ≤ m := by
      have h := congrArg List.length hcat_prem
      rw [List.length_append, length_windowWord] at h; omega
    have hz_le_3N : z_nat ≤ 3 * N := by
      rw [hz_eq_enum]
      exact ((hN_disp N hN_d W hWN k hk_Ioc).1 (p.length + contWord.length) htot_len).1
    have hH_eval_eq : H_k.eval ((z_nat : ℤ) : ℝ) = carrySeq b Q w S z_nat := by
      rw [hpoly_eq, Polynomial.eval_intCast_map, Int.cast_natCast, eq_ratCast, heval_carry]
    have hH_eval_le : |H_k.eval ((z_nat : ℤ) : ℝ)| ≤ Y := by
      rw [hH_eval_eq]
      refine (abs_carrySeq_le hb Q hw_deg S z_nat).trans ?_
      have h4N : ((z_nat + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast (by omega : z_nat + 1 ≤ 4 * N)
      have hpow4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4N d
      have := one_le_carryBoundConst b Q w
      exact mul_le_mul_of_nonneg_left hpow4 (by linarith)
    have hz_mem := mem_boundedSublevelFinset_of_bounds hH_deg hd hY_nn hc_low_pos hH_lc_ge
      hH_eval_le
    rw [extTotalBox, Finset.mem_biUnion]
    exact ⟨(extWindowCode b Q d w C₀ S N W k).1, hcode_mem,
      Finset.mem_image.mpr ⟨(z_nat : ℤ), hz_mem, Prod.eta (extWindowCode b Q d w C₀ S N W k)⟩⟩
  have hinj_code :
      Set.InjOn (extWindowCode b Q d w C₀ S N W) (exteriorWindowSet b Q d w C₀ S N W : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe] at hk₁ hk₂
    have hk₁_long := (mem_nonrareLongWindowSet_iff.mp (mem_exteriorWindowSet_iff.mp hk₁).1).1
    have hk₂_long := (mem_nonrareLongWindowSet_iff.mp (mem_exteriorWindowSet_iff.mp hk₂).1).1
    have hrem₁_pos : ∀ g ∈ windowPostPrefix d b S N W k₁, 1 ≤ g :=
      fun g hg ↦ ((hN_pref N hN_p W hWN k₁ hk₁_long).2.2.2.2.2.2.2 g hg).1
    have hrem₂_pos : ∀ g ∈ windowPostPrefix d b S N W k₂, 1 ≤ g :=
      fun g hg ↦ ((hN_pref N hN_p W hWN k₂ hk₂_long).2.2.2.2.2.2.2 g hg).1
    have hc_eq := congrArg Prod.fst heq
    have hz_eq := congrArg Prod.snd heq
    have hp_eq : windowPrefix d b S N W k₁ = windowPrefix d b S N W k₂ :=
      congrArg ExtRecordCode.p hc_eq
    have hext_eq := congrArg ExtRecordCode.extWord hc_eq
    dsimp only [extWindowCode] at hext_eq hz_eq
    have hpre_eq := extRecordPreExt_windowCode hb w C₀ S N W k₁ hrem₁_pos |>.symm.trans
      ((congrArg (extRecordPreExt b Q d w C₀ S N W) hc_eq).trans
        (extRecordPreExt_windowCode hb w C₀ S N W k₂ hrem₂_pos))
    have hnat_eq := Int.ofNat.inj hz_eq
    rw [hpre_eq, hext_eq, hp_eq] at hnat_eq
    exact (supportEnum_strictMono hS_inf).injective (by omega)
  have hY_div_clow :
      Y / c_low =
        carryBoundConst b Q w * (4 : ℝ) ^ d * ((b - 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
    dsimp [Y, c_low]; rw [mul_pow 4 (N : ℝ) d]
    have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN_posR d
    field_simp [hNd_pos.ne', hbm1_posR.ne', hfac_posR.ne']
  have hK_eq : (d : ℝ) + 2 * (d : ℝ) * (Y / c_low) ^ ((1 : ℝ) / (d : ℝ)) = K_sub := by
    dsimp [K_sub]; rw [hY_div_clow]
  have hcard_nat :
      (exteriorWindowSet b Q d w C₀ S N W).card ≤
        (extCodeBox m G_gap (C_lock * (L : ℝ)) (C_ext * (L : ℝ))).card * Nat.floor K_sub :=
    (Finset.card_le_card_of_injOn _ hmaps_to hinj_code).trans
      (card_extTotalBox_le b Q d w C₀ S N W m G_gap _ _ hY_nn hc_low_pos hK_eq)
  have hm_le : (m : ℝ) ≤ ρ₀ * (L : ℝ) := by
    have hfl : (m : ℝ) ≤ (L : ℝ) * Real.sqrt (windowDensity S N W) := by
      dsimp only [m, L]; rw [windowWordLen_def]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    exact hfl.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ)
      (Nat.cast_nonneg L)).trans_eq (mul_comm _ _))
  have hP_card := card_positiveWords_le hb hClock_pos hρ_pos hρ_lock hN2 hm_le
  have hE_card := card_positiveWords_le hb hCext_pos hρ_pos hρ_ext hN2 hm_le
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
    push_cast
    have := hm_le.trans (mul_le_mul_of_nonneg_right hρ_half (Nat.cast_nonneg L))
    linarith
  have hG1_le : ((G_gap + 1 : ℕ) : ℝ) ≤ ((d : ℝ) + localGapConst b Q w d + 1) * (L : ℝ) := by
    have hG_le : (G_gap : ℝ) ≤ (d : ℝ) * (L : ℝ) + localGapConst b Q w d :=
      Nat.floor_le hB_gap_nn
    have : ((d : ℝ) + localGapConst b Q w d + 1) * (L : ℝ) =
        (d : ℝ) * (L : ℝ) + localGapConst b Q w d * (L : ℝ) + (L : ℝ) := by ring
    have := le_mul_of_one_le_right (localGapConst_pos b Q w d).le hL1R
    push_cast; linarith
  have hfloor_K : (Nat.floor K_sub : ℝ) ≤ K_sub := Nat.floor_le hK_sub_pos.le
  have hPE_le :
      ((positiveWords m (C_lock * (L : ℝ))).card : ℝ) *
          ((positiveWords m (C_ext * (L : ℝ))).card : ℝ) ≤
        wordCountConst b C_lock ρ₀ * wordCountConst b C_ext ρ₀ * (N : ℝ) ^ (ε_p + ε_e) := by
    calc
      ((positiveWords m (C_lock * (L : ℝ))).card : ℝ) *
          ((positiveWords m (C_ext * (L : ℝ))).card : ℝ)
        ≤ (wordCountConst b C_lock ρ₀ * (N : ℝ) ^ ε_p) *
            (wordCountConst b C_ext ρ₀ * (N : ℝ) ^ ε_e) :=
          mul_le_mul hP_card hE_card (Nat.cast_nonneg _) (by
            have := one_le_wordCountConst hb hClock_pos hρ_pos hρ_lock
            have := Real.rpow_nonneg hN_posR.le ε_p; positivity)
      _ = wordCountConst b C_lock ρ₀ * wordCountConst b C_ext ρ₀ *
            ((N : ℝ) ^ ε_p * (N : ℝ) ^ ε_e) := by ring
      _ = wordCountConst b C_lock ρ₀ * wordCountConst b C_ext ρ₀ *
            (N : ℝ) ^ (ε_p + ε_e) := by rw [← Real.rpow_add hN_posR]
  have hpoly_L :
      ((m + 1 : ℕ) : ℝ) ^ 2 * ((G_gap + 1 : ℕ) : ℝ) ^ 2 ≤
        4 * ((d : ℝ) + localGapConst b Q w d + 1) ^ 2 * (L : ℝ) ^ 4 := by
    have hm_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hm1_le 2
    have hG_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hG1_le 2
    exact (mul_le_mul hm_sq hG_sq (by positivity) (by positivity)).trans_eq (by ring)
  have hcard_R : ((exteriorWindowSet b Q d w C₀ S N W).card : ℝ) ≤
      ((extCodeBox m G_gap (C_lock * (L : ℝ)) (C_ext * (L : ℝ))).card : ℝ) *
        (Nat.floor K_sub : ℝ) := by exact_mod_cast hcard_nat
  refine hcard_R.trans ?_
  rw [card_extCodeBox]
  have hprod1 := mul_le_mul hPE_le hpoly_L (by positivity) (by
    have := one_le_wordCountConst hb hClock_pos hρ_pos hρ_lock
    have := one_le_wordCountConst hb hCext_pos hρ_pos hρ_ext
    have := Real.rpow_nonneg hN_posR.le (ε_p + ε_e); positivity)
  refine (mul_le_mul hprod1 hfloor_K (Nat.cast_nonneg _) (by
    have := one_le_wordCountConst hb hClock_pos hρ_pos hρ_lock
    have := one_le_wordCountConst hb hCext_pos hρ_pos hρ_ext
    have := Real.rpow_nonneg hN_posR.le (ε_p + ε_e)
    have := localGapConst_pos b Q w d; positivity)).trans_eq ?_
  dsimp [C_cnt]; ring

/-! ### Proposition 3.1: Uniform $o(m W)$ total exterior span bound -/

/-- Proposition 3.1 (`\label{prop:exterior}`): Uniform $o(m W)$ bound on the total span of exterior
windows across all admissible windows $N^\theta \le W \le N$. -/
theorem sum_exteriorWindowSet_le {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hd : 1 ≤ d) (hw_deg : w.natDegree ≤ d)
    (hw_top : 1 ≤ newtonCoeff w d) (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ))
    {S : Set ℕ} (hS_inf : S.Infinite) {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {C₀ : ℝ}
    (hC₀ : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀)
    {θ δ₀ ε : ℝ} (hθ_pos : 0 < θ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4)
    (hent : wordEntropyExp b (lockConst d + (d : ℝ) + 1) (Real.sqrt δ₀) +
      wordEntropyExp b (extConst d + (d : ℝ) + 1) (Real.sqrt δ₀) < θ)
    (hε_pos : 0 < ε) :
    ∃ N_ε : ℕ, ∀ N ≥ N_ε, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      windowDensity S N W ≤ δ₀ →
      ∑ k ∈ exteriorWindowSet b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W,
          (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
        ε * (windowWordLen b S N W : ℝ) * (W : ℝ) := by
  set Q := Nat.radicalCoprimePart b Q_full
  set C_lock : ℝ := lockConst d + (d : ℝ) + 1
  set C_ext : ℝ := extConst d + (d : ℝ) + 1
  set ρ₀ : ℝ := Real.sqrt δ₀
  set ε_tot : ℝ := wordEntropyExp b C_lock ρ₀ + wordEntropyExp b C_ext ρ₀
  rcases card_exteriorWindowSet_le hb hw_int hd hw_deg hw_top hw_pos hS_inf hQ_full hser hC₀
    hδ₀_pos hδ₀_le with ⟨C_cnt, _, N_card, hN_card⟩
  rcases windowSpan_le hb hw_int hw_deg hw_pos hS_inf hQ_full hser with ⟨N_span, hN_span⟩
  rcases windowWordLen_tendsto_unif hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos 1
    with ⟨N_m, hN_m⟩
  let C_tot : ℝ := C_cnt * ((d : ℝ) + localGapConst b Q w d)
  rcases exists_mul_logScale_pow_le_rpow hb 5 (C := C_tot / ε) (sub_pos.mpr hent)
    with ⟨N_asymp, hN_asymp⟩
  refine ⟨max b (max N_card (max N_span (max N_m N_asymp))), fun N hN W hW_lo hWN hδ ↦ ?_⟩
  have hNb : b ≤ N := (le_max_left _ _).trans hN
  have hN_c : N_card ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_s : N_span ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_m' : N_m ≤ N :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_a : N_asymp ≤ N :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  set L := logScale b N
  set m := windowWordLen b S N W
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hN_m N hN_m' W hW_lo hWN
  have hL1 : 1 ≤ L := logScale_ge_of_pow_le hb (by simpa using hNb)
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  set B_span : ℝ := (m : ℝ) * (((d : ℝ) + localGapConst b Q w d) * (L : ℝ))
  have hB_span_nn : 0 ≤ B_span := by
    dsimp [B_span]; have := localGapConst_pos b Q w d; positivity
  have hterm_le : ∀ k ∈ exteriorWindowSet b Q d w C₀ S N W,
      (windowSpan S k m : ℝ) ≤ B_span := fun k hk ↦ by
    have hk_win : k ∈ windowIndexSet S N W :=
      (mem_longWindowSet_iff.mp
        (mem_nonrareLongWindowSet_iff.mp (mem_exteriorWindowSet_iff.mp hk).1).1).1
    refine (hN_span N hN_s W hWN k hk_win m le_rfl).trans ?_
    dsimp [B_span]
    exact (mul_le_mul_iff_right₀ hm_pos).mpr (by nlinarith [localGapConst_pos b Q w d])
  have hcard_le := hN_card N hN_c W hWN hδ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum_le1 :
      ∑ k ∈ exteriorWindowSet b Q d w C₀ S N W, (windowSpan S k m : ℝ) ≤
        (C_tot * (L : ℝ) ^ 5 * (N : ℝ) ^ ε_tot) * (m : ℝ) := by
    calc
      ∑ k ∈ exteriorWindowSet b Q d w C₀ S N W, (windowSpan S k m : ℝ)
        ≤ ∑ _k ∈ exteriorWindowSet b Q d w C₀ S N W, B_span := Finset.sum_le_sum hterm_le
      _ = ((exteriorWindowSet b Q d w C₀ S N W).card : ℝ) * B_span := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_cnt * (L : ℝ) ^ 4 * (N : ℝ) ^ ε_tot) * B_span :=
          mul_le_mul_of_nonneg_right hcard_le hB_span_nn
      _ = (C_tot * (L : ℝ) ^ 5 * (N : ℝ) ^ ε_tot) * (m : ℝ) := by dsimp [C_tot, B_span]; ring
  have hCL_le : C_tot * (L : ℝ) ^ 5 ≤ ε * (N : ℝ) ^ (θ - ε_tot) := by
    have hm_asymp := mul_le_mul_of_nonneg_left (hN_asymp N hN_a) hε_pos.le
    have hsimp : ε * ((C_tot / ε) * (L : ℝ) ^ 5) = C_tot * (L : ℝ) ^ 5 := by
      field_simp [hε_pos.ne']
    linarith
  have hCL_N : C_tot * (L : ℝ) ^ 5 * (N : ℝ) ^ ε_tot ≤ ε * (W : ℝ) := by
    calc
      C_tot * (L : ℝ) ^ 5 * (N : ℝ) ^ ε_tot
        ≤ (ε * (N : ℝ) ^ (θ - ε_tot)) * (N : ℝ) ^ ε_tot :=
          mul_le_mul_of_nonneg_right hCL_le (Real.rpow_nonneg hN_pos.le _)
      _ = ε * ((N : ℝ) ^ (θ - ε_tot) * (N : ℝ) ^ ε_tot) := by ring
      _ = ε * (N : ℝ) ^ θ := by rw [← Real.rpow_add hN_pos, sub_add_cancel]
      _ ≤ ε * (W : ℝ) := mul_le_mul_of_nonneg_left hW_lo hε_pos.le
  exact hsum_le1.trans (((mul_le_mul_iff_left₀ hm_pos).mpr hCL_N).trans_eq (by ring))

end Papers.arxiv_2606_24972
