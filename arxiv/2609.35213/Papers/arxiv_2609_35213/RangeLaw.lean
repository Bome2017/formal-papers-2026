module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Papers.arxiv_2609_35213.HeightTransition
public import Papers.arxiv_2609_35213.LoopDeletion

import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Bridge Return Ratios, Approximate Range Moments, and the Two-Point Range Law

This module formalizes the proof of Theorem `thm:main`(2) and packages the full consolidated
statement of Theorem `thm:main` (`\label{thm:main}`, `\label{eq:twoterm}`, `\label{eq:ratios}`,
`\label{eq:Ymoments}`, `\label{eq:moments}`, and `\label{eq:mixture}`) from Itai Benjamini,
*Very sharp distance and range transitions for random walk bridges on Ramanujan graphs*
(`arXiv:2609.35213`), proved under standard Lean axioms.

## Main declarations

- **Return probability ratio asymptotic (`\label{eq:ratios}`)**:
  `tendsto_treeReturnProb_sub_div_treeReturnProb`,
  `returnProb_sub_div_returnProb_sub_tendsto`.
- **Loop-deletion algebraic identity and moments of $Y_{m,L}$ (`\label{eq:Ymoments}`)**:
  `sum_loopDeletion_approx_eq`,
  `tendsto_bridgeExpect_prod_localNoReturnInd_disjoint`,
  `card_overlapping_cyclicWindow_tuples_le`,
  `tendsto_bridgeExpect_approxRange_pow`.
- **Theorem `thm:main`(2) (`\label{eq:moments}`, `\label{eq:mixture}`) and consolidated
  `theorem_main`**:
  `theorem_main_part2_moments`, `theorem_main_part2_mixture`, `theorem_main`.

## Source correspondence

Corresponds to Theorem `thm:main` (`\label{thm:main}`, `\label{eq:twoterm}`, `\label{eq:moments}`,
`\label{eq:mixture}`, lines 211--233) and the completion of Section 6 (`\label{eq:ratios}`,
`\label{eq:Ymoments}`, lines 840--878) of `R-bridges.tex`
(`arXiv:2609.35213`).

-/

public section

open Filter Finset SimpleGraph MeasureTheory
open scoped Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Bridge Expectation Utilities and Return-Ratio Asymptotic (`\label{eq:ratios}`) -/

section ReturnRatios

private lemma bridgeExpect_const {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] (c : ℝ) :
    bridgeExpect G o m (fun _ ↦ c) = c := by
  have hbc : (bridgeCount G o m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (bridgeCount_pos G o m)).ne'
  rw [bridgeExpect_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← walkCount_def, ← bridgeCount_def, mul_div_cancel_left₀ _ hbc]

private lemma bridgeExpect_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    {f : WalkOfLength G o o m → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ bridgeExpect G o m f := by
  rw [bridgeExpect_def]
  exact div_nonneg (Finset.sum_nonneg fun w _ ↦ hf w) (Nat.cast_nonneg _)

private lemma bridgeExpect_mono {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    {f g : WalkOfLength G o o m → ℝ} (hfg : ∀ w, f w ≤ g w) :
    bridgeExpect G o m f ≤ bridgeExpect G o m g := by
  rw [bridgeExpect_def, bridgeExpect_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hfg w) (Nat.cast_nonneg _)

private lemma bridgeExpect_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] {f : WalkOfLength G o o m → ℝ} (hf : ∀ w, f w ≤ 1) :
    bridgeExpect G o m f ≤ 1 :=
  (bridgeExpect_mono G o m hf).trans_eq (bridgeExpect_const G o m 1)

private lemma bridgeExpect_const_mul {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (c : ℝ) (f : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ c * f w) = c * bridgeExpect G o m f := by
  rw [bridgeExpect_def, bridgeExpect_def, ← Finset.mul_sum, mul_div_assoc]

private lemma bridgeExpect_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ ∑ x ∈ s, f x w) = ∑ x ∈ s, bridgeExpect G o m (f x) := by
  rw [bridgeExpect_def, Finset.sum_comm, Finset.sum_div]; simp only [bridgeExpect_def]

private lemma bridgeExpect_div_const {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f : WalkOfLength G o o m → ℝ) (c : ℝ) :
    bridgeExpect G o m (fun w ↦ f w / c) = bridgeExpect G o m f / c := by
  simp only [div_eq_mul_inv, mul_comm _ c⁻¹]; exact bridgeExpect_const_mul G o m c⁻¹ f

private lemma abs_bridgeExpect_sub_le {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (m : ℕ) (f g : WalkOfLength G o o m → ℝ) :
    |bridgeExpect G o m f - bridgeExpect G o m g| ≤
      bridgeExpect G o m (fun w ↦ |f w - g w|) := by
  rw [bridgeExpect_def, bridgeExpect_def, bridgeExpect_def, ← sub_div, abs_div,
    abs_of_nonneg (a := (bridgeCount G o m : ℝ)) (Nat.cast_nonneg _), ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private lemma tendsto_div_sub_rpow_three_halves (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - k : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (k : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using hsub.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub (by omega : k ≤ n)] at hnk_pos ⊢
    field_simp [hn_pos.ne', hnk_pos.ne']
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) 1 :=
    Real.continuousAt_rpow_const 1 ((3 : ℝ) / 2) (Or.inl one_ne_zero)
  simpa [Function.comp_def] using hcont.tendsto.comp hdiv

/-- Fixed-shift return ratio asymptotic on the regular tree $\mathbb{T}_D$: for fixed even
$r \in \mathbb{N}$ and $3 \le D$, $t_{2n - r} / t_{2n} \to \rho^{-r}$ as $n \to \infty$. -/
theorem tendsto_treeReturnProb_sub_div_treeReturnProb {D r : ℕ} (hD : 3 ≤ D) (hr : Even r) :
    Tendsto (fun n : ℕ ↦ treeReturnProb D (2 * n - r) / treeReturnProb D (2 * n))
      atTop (𝓝 ((rho D)⁻¹ ^ r)) := by
  obtain ⟨k, rfl⟩ := hr
  have hk_eq : k + k = 2 * k := by omega
  rw [hk_eq]
  have hρ_pos : 0 < rho D := rho_pos hD
  have hb_pos : 0 < treeReturnConst D := treeReturnConst_pos hD
  have hΦ := treeReturnProb_even_asymptotic hD
  have hΦ_shift : Tendsto
      (fun n : ℕ ↦ treeReturnProb D (2 * (n - k)) /
        (treeReturnConst D * ((2 * ((n - k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) *
          rho D ^ (2 * (n - k)))))
      atTop (𝓝 1) :=
    hΦ.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun n hn ↦ by omega⟩)
  have hratio : Tendsto
      (fun n : ℕ ↦
        (treeReturnProb D (2 * (n - k)) /
            (treeReturnConst D * ((2 * ((n - k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) *
              rho D ^ (2 * (n - k))))) /
          (treeReturnProb D (2 * n) /
            (treeReturnConst D * ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)))) *
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) * ((rho D)⁻¹ ^ (2 * k)))
      atTop (𝓝 ((1 / 1) * 1 * ((rho D)⁻¹ ^ (2 * k)))) :=
    (((hΦ_shift.div hΦ one_ne_zero).mul (tendsto_div_sub_rpow_three_halves k)).mul_const _)
  rw [div_one, one_mul, one_mul] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h2nk_pos : (0 : ℝ) < 2 * ((n - k : ℕ) : ℝ) := by positivity
  have hsub_eq : 2 * n - 2 * k = 2 * (n - k) := by omega
  have hpow_eq : rho D ^ (2 * n) = rho D ^ (2 * (n - k)) * rho D ^ (2 * k) := by
    rw [← pow_add, show 2 * (n - k) + 2 * k = 2 * n by omega]
  have hrp :
      (2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) / (2 * ((n - k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) *
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) = 1 := by
    rw [show (-(3 / 2 : ℝ)) = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg h2n_pos.le, Real.rpow_neg h2nk_pos.le,
      Real.div_rpow hn_pos.le hnk_pos.le, Real.mul_rpow two_pos.le hn_pos.le,
      Real.mul_rpow two_pos.le hnk_pos.le]
    have h2r : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
    have hnr : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hnkr : (0 : ℝ) < ((n - k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hnk_pos _
    field_simp [h2r.ne', hnr.ne', hnkr.ne']
  rw [hsub_eq]
  have hρnk : rho D ^ (2 * (n - k)) ≠ 0 := by positivity
  have hρk : rho D ^ (2 * k) ≠ 0 := by positivity
  have h_alg :
      (treeReturnProb D (2 * (n - k)) /
          (treeReturnConst D * ((2 * ((n - k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) *
            rho D ^ (2 * (n - k))))) /
        (treeReturnProb D (2 * n) /
          (treeReturnConst D * ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) * rho D ^ (2 * n)))) *
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) * (rho D)⁻¹ ^ (2 * k) =
      (treeReturnProb D (2 * (n - k)) / treeReturnProb D (2 * n)) *
        ((2 * (n : ℝ)) ^ (-(3 / 2 : ℝ)) / (2 * ((n - k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) *
          ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) *
        ((rho D ^ (2 * n) / rho D ^ (2 * (n - k))) * (rho D)⁻¹ ^ (2 * k)) := by
    rw [inv_pow]
    field_simp [hb_pos.ne', (Real.rpow_pos_of_pos h2n_pos _).ne',
      (Real.rpow_pos_of_pos h2nk_pos _).ne', hρnk, (pow_pos hρ_pos (2 * n)).ne', hρk]
  rw [h_alg, hrp, mul_one, hpow_eq,
    mul_div_cancel_left₀ _ hρnk, inv_pow, mul_inv_cancel₀ hρk, mul_one]

/-- Return ratio asymptotic (`\label{eq:ratios}`, `R-bridges.tex` lines 840--846):
for any fixed even $r \in \mathbb{N}$ along $m_i \to \infty$ (with $m_i$ even and
$m_i \le B \log |V_i|$),
$u_N(m - r) / u_N(m) - ((1 - \theta_N) + \theta_N \rho^{-r}) \to 0$. -/
theorem returnProb_sub_div_returnProb_sub_tendsto {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_atTop : Tendsto m l atTop)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    {r : ℕ} (hr : Even r) :
    Tendsto
      (fun i ↦
        returnProb (G i) (o i) (m i - r) / returnProb (G i) (o i) (m i) -
          ((1 - criticalWeight (G i) D (m i)) +
            criticalWeight (G i) D (m i) * (rho D)⁻¹ ^ r))
      l (𝓝 0) := by
  classical
  have htwoterm := returnProb_two_term_uniform hD hc hB o hR hvt hgirth hcard
  have hm_half : Tendsto (fun i ↦ m i / 2) l atTop := by
    rw [tendsto_atTop] at hm_atTop ⊢
    intro b
    filter_upwards [hm_atTop (2 * b)] with i hi; omega
  have htree_rat : Tendsto (fun i ↦ treeReturnProb D (m i - r) / treeReturnProb D (m i))
      l (𝓝 ((rho D)⁻¹ ^ r)) := by
    refine ((tendsto_treeReturnProb_sub_div_treeReturnProb hD hr).comp hm_half).congr' ?_
    filter_upwards [hm_even] with i hev
    obtain ⟨k, hk⟩ := hev
    have hmeq : 2 * (m i / 2) = m i := by omega
    simp only [Function.comp_def, hmeq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hρr_pos : 0 < (rho D)⁻¹ ^ r := pow_pos (inv_pos.mpr (rho_pos hD)) r
  let η : ℝ := min 1 (ε / (4 * ((rho D)⁻¹ ^ r + 2)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [htwoterm η hη_pos, (Metric.tendsto_nhds.mp htree_rat) (min 1 (ε / 4))
      (lt_min zero_lt_one (div_pos hε (by norm_num))),
    hm_even, hm_atTop.eventually_ge_atTop (r + 2), hm_ub]
    with i hi htr hev hmge hmub
  have hev_sub : Even (m i - r) := by
    obtain ⟨a, ha⟩ := hev; obtain ⟨b, hb⟩ := hr; exact ⟨a - b, by omega⟩
  have hmr_ub : ((m i - r : ℕ) : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) :=
    le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) hmub
  let u := returnProb (G i) (o i) (m i)
  let u' := returnProb (G i) (o i) (m i - r)
  let s := stationaryWeight (G i)
  let t := treeReturnProb D (m i)
  let t' := treeReturnProb D (m i - r)
  let θ := criticalWeight (G i) D (m i)
  have hm_bd : |u - s - t| ≤ η * t := hi (m i) hev (by omega) hmub
  have hmr_bd : |u' - s - t'| ≤ η * t' := hi (m i - r) hev_sub (by omega) hmr_ub
  have hs_nn : 0 ≤ s := stationaryWeight_nonneg (G i)
  have ht_pos : 0 < t := treeReturnProb_even_pos hD hev
  have htr_pos : 0 < t' := treeReturnProb_even_pos hD hev_sub
  have hu_ge : t ≤ u :=
    treeReturnProb_le_returnProb (hR i).isRegularOfDegree (by omega) (o i) (m i)
  have hu_pos : 0 < u := lt_of_lt_of_le ht_pos hu_ge
  have hst_pos : 0 < s + t := by linarith
  rw [Real.dist_eq, sub_zero]
  rw [Real.dist_eq] at htr
  have htr_abs : |t' / t - (rho D)⁻¹ ^ r| < ε / 4 := lt_of_lt_of_le htr (min_le_right _ _)
  have htr_le : t' / t ≤ (rho D)⁻¹ ^ r + 1 := by
    linarith [(abs_lt.mp (lt_of_lt_of_le htr (min_le_left _ _))).2]
  have hθ_eq : θ = t / (s + t) := by dsimp only [θ, t, s]; rw [criticalWeight_def, add_comm]
  have hdecomp :
      u' / u - ((1 - θ) + θ * (rho D)⁻¹ ^ r) =
        (u' - s - t') / u + ((s + t') / (s + t)) * ((s + t - u) / u) +
          θ * (t' / t - (rho D)⁻¹ ^ r) := by
    rw [hθ_eq]; field_simp [hu_pos.ne', hst_pos.ne', ht_pos.ne']; ring
  have ht1 : |(u' - s - t') / u| ≤ η * ((rho D)⁻¹ ^ r + 1) := by
    rw [abs_div, abs_of_pos hu_pos]
    calc
      |u' - s - t'| / u ≤ (η * t') / u := div_le_div_of_nonneg_right hmr_bd hu_pos.le
      _ = η * (t' / t) * (t / u) := by field_simp [ht_pos.ne', hu_pos.ne']
      _ ≤ η * ((rho D)⁻¹ ^ r + 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left htr_le hη_pos.le) ((div_le_one hu_pos).mpr hu_ge)
            (div_nonneg ht_pos.le hu_pos.le) (by positivity)
      _ = η * ((rho D)⁻¹ ^ r + 1) := mul_one _
  have ht2_fac : (s + t') / (s + t) ≤ (rho D)⁻¹ ^ r + 2 := by
    have hsplit : (s + t') / (s + t) = s / (s + t) + (t / (s + t)) * (t' / t) := by
      field_simp [hst_pos.ne', ht_pos.ne']
    have h1 : s / (s + t) ≤ 1 := (div_le_one hst_pos).mpr (by linarith)
    have h2 : t / (s + t) ≤ 1 := (div_le_one hst_pos).mpr (by linarith)
    have h3 : (t / (s + t)) * (t' / t) ≤ 1 * ((rho D)⁻¹ ^ r + 1) :=
      mul_le_mul h2 htr_le (div_nonneg htr_pos.le ht_pos.le) zero_le_one
    linarith
  have ht2 : |((s + t') / (s + t)) * ((s + t - u) / u)| ≤ ((rho D)⁻¹ ^ r + 2) * η := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (add_nonneg hs_nn htr_pos.le) hst_pos.le), abs_div,
      abs_of_pos hu_pos]
    have hm_abs : |s + t - u| / u ≤ η := by
      rw [show s + t - u = -(u - s - t) by ring, abs_neg]
      calc
        |u - s - t| / u ≤ (η * t) / u := div_le_div_of_nonneg_right hm_bd hu_pos.le
        _ = η * (t / u) := mul_div_assoc _ _ _
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one hu_pos).mpr hu_ge) hη_pos.le
        _ = η := mul_one _
    exact mul_le_mul ht2_fac hm_abs (div_nonneg (abs_nonneg _) hu_pos.le) (by positivity)
  have ht3 : |θ * (t' / t - (rho D)⁻¹ ^ r)| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg (criticalWeight_nonneg _ _ _)]
    calc θ * |t' / t - (rho D)⁻¹ ^ r|
        ≤ 1 * |t' / t - (rho D)⁻¹ ^ r| :=
          mul_le_mul_of_nonneg_right (criticalWeight_le_one _ _ _) (abs_nonneg _)
      _ < ε / 4 := by simpa using htr_abs
  have hη_bound : η * ((rho D)⁻¹ ^ r + 2) ≤ ε / 4 := by
    calc η * ((rho D)⁻¹ ^ r + 2)
        ≤ (ε / (4 * ((rho D)⁻¹ ^ r + 2))) * ((rho D)⁻¹ ^ r + 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 4 := by
          rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
  have h1_bound : η * ((rho D)⁻¹ ^ r + 1) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) hη_pos.le).trans hη_bound
  have h2_bound : ((rho D)⁻¹ ^ r + 2) * η ≤ ε / 4 := by rw [mul_comm]; exact hη_bound
  change |u' / u - ((1 - θ) + θ * (rho D)⁻¹ ^ r)| < ε
  rw [hdecomp]
  linarith [abs_add_le ((u' - s - t') / u + ((s + t') / (s + t)) * ((s + t - u) / u))
      (θ * (t' / t - (rho D)⁻¹ ^ r)),
    abs_add_le ((u' - s - t') / u) (((s + t') / (s + t)) * ((s + t - u) / u))]

end ReturnRatios

/-! ### 2. Loop-Deletion Algebraic Identity, Overlapping Tuples, and `\label{eq:Ymoments}` -/

section RangeApproxMoments

private lemma sum_neg_one_mul_pow {k : ℕ} (c S : ℝ) :
    ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card * (c * S ^ A.card) = c * (1 - S) ^ k := by
  have hfactor :
      (∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card * (c * S ^ A.card)) =
        c * ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card * S ^ A.card := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ by ring
  have h1 : (1 - S) ^ k = ∏ _j : Fin k, ((1 : ℝ) - S) := by simp
  rw [hfactor, h1, Finset.prod_sub (fun _ ↦ (1 : ℝ)) (fun _ ↦ S) Finset.univ,
    Finset.powerset_univ]
  congr 1; refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma sum_pi_prod_eq_pow {k : ℕ} (A : Finset (Fin k)) {I : Finset ℕ} (g : ℕ → ℝ) :
    (∑ r : A → I, ∏ j : A, g (r j).1) = (∑ x ∈ I, g x) ^ A.card := by
  rw [← Fintype.prod_sum (fun (_j : A) (x : I) ↦ g x.1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.sum_coe_sort I g]

/-- Exact inclusion-exclusion algebraic identity connecting loop deletion to the truncated escape
constants $\alpha_L$ and $\beta_L$. -/
theorem sum_loopDeletion_approx_eq (D k L : ℕ) (θ : ℝ) :
    (∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card *
      ∑ r : A → Finset.Icc 1 L,
        (∏ j : A, treeFirstReturnProb D (r j).1) *
          ((1 - θ) + θ * (rho D)⁻¹ ^ (∑ j : A, (r j).1))) =
      θ * truncatedAlpha D L ^ k + (1 - θ) * truncatedBeta D L ^ k := by
  have hsplit : ∀ A : Finset (Fin k),
      (∑ r : A → Finset.Icc 1 L,
        (∏ j : A, treeFirstReturnProb D (r j).1) *
          ((1 - θ) + θ * (rho D)⁻¹ ^ (∑ j : A, (r j).1))) =
        (1 - θ) * (∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r) ^ A.card +
          θ * (∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r * (rho D)⁻¹ ^ r) ^ A.card := by
    intro A
    have hterm : ∀ r : A → Finset.Icc 1 L,
        (∏ j : A, treeFirstReturnProb D (r j).1) *
            ((1 - θ) + θ * (rho D)⁻¹ ^ (∑ j : A, (r j).1)) =
          (1 - θ) * (∏ j : A, treeFirstReturnProb D (r j).1) +
            θ * (∏ j : A, (treeFirstReturnProb D (r j).1 * (rho D)⁻¹ ^ (r j).1)) := by
      intro r
      rw [← Finset.prod_pow_eq_pow_sum, mul_add, ← mul_assoc, mul_comm (∏ j : A, _) θ, mul_assoc,
        ← Finset.prod_mul_distrib]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_pi_prod_eq_pow A (fun x ↦ treeFirstReturnProb D x),
      sum_pi_prod_eq_pow A (fun x ↦ treeFirstReturnProb D x * (rho D)⁻¹ ^ x)]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib, sum_neg_one_mul_pow]
  rw [← truncatedBeta_def, ← truncatedAlpha_def, add_comm]

/-- Uniform joint moment asymptotic for `k` local non-return indicators `Q_{i_j}` with pairwise
disjoint cyclic windows (`R-bridges.tex` lines 852--857). -/
theorem tendsto_bridgeExpect_prod_localNoReturnInd_disjoint {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*}
    [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_atTop : Tendsto m l atTop)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    (L k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ idx : Fin k → ℕ,
      (Pairwise fun j₁ j₂ ↦
        Disjoint (cyclicWindow (m i) L (idx j₁)) (cyclicWindow (m i) L (idx j₂))) →
      |bridgeExpect (G i) (o i) (m i) (fun w ↦ ∏ j : Fin k, localNoReturnInd L w (idx j)) -
        (criticalWeight (G i) D (m i) * truncatedAlpha D L ^ k +
          (1 - criticalWeight (G i) D (m i)) * truncatedBeta D L ^ k)| ≤ ε := by
  classical
  let errTerm : (A : Finset (Fin k)) → (A → Finset.Icc 1 L) → ι → ℝ := fun A r i ↦
    |(∏ j : A, treeFirstReturnProb D (r j).1) *
      (returnProb (G i) (o i) (m i - ∑ j : A, (r j).1) / returnProb (G i) (o i) (m i) -
        ((1 - criticalWeight (G i) D (m i)) +
          criticalWeight (G i) D (m i) * (rho D)⁻¹ ^ (∑ j : A, (r j).1)))|
  let errFun : ι → ℝ := fun i ↦
    ∑ A : Finset (Fin k), ∑ r : A → Finset.Icc 1 L, errTerm A r i
  have herr_lim : Tendsto errFun l (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _A : Finset (Fin k), ∑ _r : _A → Finset.Icc 1 L, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun A _ ↦ tendsto_finsetSum _ fun r _ ↦ ?_
    have hterm : Tendsto (fun i ↦
        (∏ j : A, treeFirstReturnProb D (r j).1) *
          (returnProb (G i) (o i) (m i - ∑ j : A, (r j).1) / returnProb (G i) (o i) (m i) -
            ((1 - criticalWeight (G i) D (m i)) +
              criticalWeight (G i) D (m i) * (rho D)⁻¹ ^ (∑ j : A, (r j).1)))) l (𝓝 0) := by
      by_cases hall : ∀ j : A, Even (r j).1
      · have hevR : Even (∑ j : A, (r j).1) :=
          Finset.sum_induction (fun j ↦ (r j).1) Even (fun _ _ ha hb ↦ ha.add hb) Even.zero
            fun j _ ↦ hall j
        simpa only [mul_zero] using
          (returnProb_sub_div_returnProb_sub_tendsto hD hc hB o hR hvt hgirth hcard
            hm_even hm_atTop hm_ub hevR).const_mul (∏ j : A, treeFirstReturnProb D (r j).1)
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hft0 : treeFirstReturnProb D (r j₀).1 = 0 :=
          treeFirstReturnProb_odd hj₀
        have hprod0 : ∏ j : A, treeFirstReturnProb D (r j).1 = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) hft0
        simp_rw [hprod0, zero_mul]
        exact tendsto_const_nhds
    simpa only [abs_zero] using hterm.abs
  have hgirth_gt : ∀ᶠ i in l, L < (G i).girth := by
    have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
    filter_upwards [(hL_atTop.const_mul_atTop hc).eventually_gt_atTop (L : ℝ)] with i hi
    exact Nat.cast_lt.mp (hi.trans_le (hgirth i))
  intro ε hε
  filter_upwards [(tendsto_order.mp herr_lim).2 ε hε, hm_even, hgirth_gt,
    hm_atTop.eventually_gt_atTop (k * (L + 1))] with i herr hev hLg hkm idx hdisj
  have hloop := lemma_looperasure (hR i).isRegularOfDegree (by omega) (hvt i) (o i)
    ((hR i).not_isAcyclic hD) hev hLg hkm idx hdisj
  have halg := sum_loopDeletion_approx_eq D k L (criticalWeight (G i) D (m i))
  rw [hloop, ← halg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun A _ ↦ ?_).trans herr.le)
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [← mul_sub]

private lemma mem_badCyclicWindowSet_of_not_disjoint {m L a b : ℕ} (hm : 0 < m) (hb : b < m)
    (hnd : ¬ Disjoint (cyclicWindow m L a) (cyclicWindow m L b)) :
    b ∈ ((Finset.range (L + 1)).image fun d ↦ (a + d) % m) ∪
      ((Finset.Icc 1 L).image fun d ↦ (a + (m - d % m)) % m) := by
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨x, hx1, hx2⟩ := hnd
  rw [mem_cyclicWindow_iff] at hx1 hx2
  obtain ⟨s, hsL, hsa⟩ := hx1
  obtain ⟨t, htL, htb⟩ := hx2
  have heq : a + s ≡ b + t [MOD m] := hsa.trans htb.symm
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  by_cases hts : t ≤ s
  · refine Or.inl ⟨s - t, Finset.mem_range.mpr (by omega), ?_⟩
    have hmod : a + (s - t) ≡ b [MOD m] := by
      refine Nat.ModEq.add_right_cancel' t ?_
      rwa [add_assoc, Nat.sub_add_cancel hts]
    exact Eq.trans hmod (Nat.mod_eq_of_lt hb)
  · refine Or.inr ⟨t - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hbd : b + (t - s) ≡ a [MOD m] := by
      refine Nat.ModEq.add_right_cancel' s ?_
      rw [add_assoc, Nat.sub_add_cancel (by omega : s ≤ t)]
      exact heq.symm
    have hdm : (t - s) % m < m := Nat.mod_lt _ hm
    have hmod : a + (m - (t - s) % m) ≡ b [MOD m] := by
      calc a + (m - (t - s) % m)
          ≡ b + (t - s) + (m - (t - s) % m) [MOD m] := hbd.symm.add_right _
        _ ≡ b + (t - s) % m + (m - (t - s) % m) [MOD m] :=
            ((Nat.mod_modEq (t - s) m).symm.add_left b).add_right _
        _ = b + m := by rw [add_assoc, Nat.add_sub_cancel' hdm.le]
        _ ≡ b [MOD m] := Nat.add_mod_right b m
    exact Eq.trans hmod (Nat.mod_eq_of_lt hb)

/-- Upper bound on the number of `k`-tuples `idx : Fin k → Fin m` whose cyclic windows of length
`L + 1` fail to be pairwise disjoint (`R-bridges.tex` line 858). -/
theorem card_overlapping_cyclicWindow_tuples_le (m L k : ℕ) :
    (Finset.univ.filter fun idx : Fin k → Fin m ↦
      ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
        ¬ Disjoint (cyclicWindow m L (idx j₁).1) (cyclicWindow m L (idx j₂).1)).card ≤
      k * (k - 1) * (2 * L + 1) * m ^ (k - 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hemp :
        (Finset.univ.filter fun idx : Fin k → Fin 0 ↦
          ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
            ¬ Disjoint (cyclicWindow 0 L (idx j₁).1) (cyclicWindow 0 L (idx j₂).1)) = ∅ := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      intro j₁; exact Fin.elim0 (idx j₁)
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let badPair : Fin k → Fin k → Finset (Fin k → Fin m) := fun j₁ j₂ ↦
    Finset.univ.filter fun idx ↦
      ¬ Disjoint (cyclicWindow m L (idx j₁).1) (cyclicWindow m L (idx j₂).1)
  have hsub_union :
      (Finset.univ.filter fun idx : Fin k → Fin m ↦
        ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
          ¬ Disjoint (cyclicWindow m L (idx j₁).1) (cyclicWindow m L (idx j₂).1)) ⊆
        (Finset.univ : Finset (Fin k)).biUnion fun j₁ ↦
          ((Finset.univ : Finset (Fin k)).erase j₁).biUnion fun j₂ ↦ badPair j₁ j₂ := by
    intro idx hidx
    obtain ⟨j₁, j₂, hne, hnd⟩ := (Finset.mem_filter.mp hidx).2
    refine Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁,
      Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩
  have hbad_pair_le : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      (badPair j₁ j₂).card ≤ (2 * L + 1) * m ^ (k - 1) := fun j₁ j₂ hne ↦ by
    let badNat : ℕ → Finset ℕ := fun a ↦
      ((Finset.range (L + 1)).image fun d ↦ (a + d) % m) ∪
        ((Finset.Icc 1 L).image fun d ↦ (a + (m - d % m)) % m)
    have hbadNat_card : ∀ a, (badNat a).card ≤ 2 * L + 1 := fun a ↦ by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : ((Finset.range (L + 1)).image fun d ↦ (a + d) % m).card ≤ L + 1 :=
        Finset.card_image_le.trans_eq (Finset.card_range (L + 1))
      have h2 : ((Finset.Icc 1 L).image fun d ↦ (a + (m - d % m)) % m).card ≤ L := by
        refine Finset.card_image_le.trans ?_
        rw [Nat.card_Icc]; omega
      omega
    let badFin : Fin m → Finset (Fin m) := fun a ↦
      Finset.univ.filter fun b : Fin m ↦ b.1 ∈ badNat a.1
    have hbadFin_card : ∀ a : Fin m, (badFin a).card ≤ 2 * L + 1 := fun a ↦
      (Finset.card_le_card_of_injOn Fin.val (fun b hb ↦ (Finset.mem_filter.mp hb).2)
        fun _ _ _ _ h ↦ Fin.ext h).trans (hbadNat_card a.1)
    let toPair : (Fin k → Fin m) → ({j : Fin k // j ≠ j₂} → Fin m) × Fin m :=
      fun idx ↦ (fun j ↦ idx j.1, idx j₂)
    let target : Finset (({j : Fin k // j ≠ j₂} → Fin m) × Fin m) :=
      (Finset.univ : Finset ({j : Fin k // j ≠ j₂} → Fin m)).biUnion fun g ↦
        (badFin (g ⟨j₁, hne⟩)).image fun b ↦ (g, b)
    have hcard_inj : (badPair j₁ j₂).card ≤ target.card := by
      refine Finset.card_le_card_of_injOn toPair (fun idx hidx ↦ ?_) (fun x _ y _ heq ↦ ?_)
      · rw [Finset.mem_coe] at hidx
        dsimp only [badPair] at hidx
        rw [Finset.mem_filter] at hidx
        refine Finset.mem_biUnion.mpr ⟨fun j ↦ idx j.1, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨idx j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
        exact mem_badCyclicWindowSet_of_not_disjoint hm_pos (idx j₂).2 hidx.2
      · funext j
        by_cases hj : j = j₂
        · subst hj; exact congrArg Prod.snd heq
        · exact congrFun (congrArg Prod.fst heq) ⟨j, hj⟩
    have htarget_le : target.card ≤ (2 * L + 1) * m ^ (k - 1) := by
      have hsub_card : Fintype.card {j : Fin k // j ≠ j₂} = k - 1 := by
        have heq : {j : Fin k // j ≠ j₂} ≃ {j : Fin k // j ∈ Finset.univ.erase j₂} :=
          Equiv.subtypeEquivRight fun j ↦ by simp
        rw [Fintype.card_congr heq, Fintype.card_coe,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      dsimp only [target]
      calc ((Finset.univ : Finset ({j : Fin k // j ≠ j₂} → Fin m)).biUnion fun g ↦
              (badFin (g ⟨j₁, hne⟩)).image fun b ↦ (g, b)).card
          ≤ ∑ g : {j : Fin k // j ≠ j₂} → Fin m,
              ((badFin (g ⟨j₁, hne⟩)).image fun b ↦ (g, b)).card := Finset.card_biUnion_le
        _ ≤ ∑ _g : {j : Fin k // j ≠ j₂} → Fin m, (2 * L + 1) :=
            Finset.sum_le_sum fun g _ ↦ Finset.card_image_le.trans (hbadFin_card _)
        _ = (2 * L + 1) * m ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
              Fintype.card_fin, hsub_card, mul_comm]
    exact hcard_inj.trans htarget_le
  calc (Finset.univ.filter fun idx : Fin k → Fin m ↦ ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
          ¬ Disjoint (cyclicWindow m L (idx j₁).1) (cyclicWindow m L (idx j₂).1)).card
      ≤ ∑ j₁ : Fin k, (((Finset.univ : Finset (Fin k)).erase j₁).biUnion
          fun j₂ ↦ badPair j₁ j₂).card :=
        (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
    _ ≤ ∑ j₁ : Fin k, ∑ j₂ ∈ (Finset.univ : Finset (Fin k)).erase j₁, (badPair j₁ j₂).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ j₁ : Fin k, ∑ _j₂ ∈ (Finset.univ : Finset (Fin k)).erase j₁,
          (2 * L + 1) * m ^ (k - 1) :=
        Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ hj₂ ↦
          hbad_pair_le j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm
    _ = k * (k - 1) * (2 * L + 1) * m ^ (k - 1) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, smul_eq_mul]; ring

/-- Moments of the approximating normalized range (`\label{eq:Ymoments}`, `R-bridges.tex` lines
857--863): for every fixed $L, k \in \mathbb{N}$,
$\mathbb{E}^{\mathrm{br}}_{N,m}[Y_{m,L}^k] =
\theta_N \alpha_L^k + (1 - \theta_N) \beta_L^k + o(1)$. -/
theorem tendsto_bridgeExpect_approxRange_pow {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_atTop : Tendsto m l atTop)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    (L k : ℕ) :
    Tendsto
      (fun i ↦
        bridgeExpect (G i) (o i) (m i) (fun w ↦ approxRange L w ^ k) -
          (criticalWeight (G i) D (m i) * truncatedAlpha D L ^ k +
            (1 - criticalWeight (G i) D (m i)) * truncatedBeta D L ^ k))
      l (𝓝 0) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm_even] with i hev
    have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) := by
      classical
      exact nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
    simp only [pow_zero, mul_one, bridgeExpect_const, add_sub_cancel, sub_self]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hunif := tendsto_bridgeExpect_prod_localNoReturnInd_disjoint hD hc hB o hR hvt hgirth
    hcard hm_even hm_atTop hm_ub L k
  have hbad_zero :
      Tendsto (fun i ↦ ((k * (k - 1) * (2 * L + 1) : ℕ) : ℝ) / (m i : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε),
    (tendsto_order.mp hbad_zero).2 (ε / 2) (half_pos hε),
    hm_even, hm_atTop.eventually_ge_atTop 1] with i hdisj hbad_lt hev hm1
  have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) := by
    classical
    exact nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
  have hm_pos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr hm1
  have hmk_pos : (0 : ℝ) < (m i : ℝ) ^ k := pow_pos hm_pos k
  have hpow_expand : ∀ w : WalkOfLength (G i) (o i) (o i) (m i),
      approxRange L w ^ k =
        (∑ idx : Fin k → Fin (m i), ∏ j : Fin k, localNoReturnInd L w (idx j).1) /
          (m i : ℝ) ^ k := fun w ↦ by
    rw [approxRange_def, div_pow, ← Fin.sum_univ_eq_sum_range, Fintype.sum_pow]
  let E : (Fin k → Fin (m i)) → ℝ := fun idx ↦
    bridgeExpect (G i) (o i) (m i) (fun w ↦ ∏ j : Fin k, localNoReturnInd L w (idx j).1)
  have hexp_eq :
      bridgeExpect (G i) (o i) (m i) (fun w ↦ approxRange L w ^ k) =
        (∑ idx : Fin k → Fin (m i), E idx) / (m i : ℝ) ^ k := by
    simp_rw [hpow_expand]
    rw [bridgeExpect_div_const, bridgeExpect_sum]
  let T : ℝ :=
    criticalWeight (G i) D (m i) * truncatedAlpha D L ^ k +
      (1 - criticalWeight (G i) D (m i)) * truncatedBeta D L ^ k
  have hα_nn : 0 ≤ truncatedAlpha D L := (alpha_pos hD).le.trans (alpha_le_truncatedAlpha hD L)
  have hβ_nn : 0 ≤ truncatedBeta D L := (beta_pos hD).le.trans (beta_le_truncatedBeta hD L)
  have hθ_nn : 0 ≤ criticalWeight (G i) D (m i) := criticalWeight_nonneg _ _ _
  have hθ_le : criticalWeight (G i) D (m i) ≤ 1 := criticalWeight_le_one _ _ _
  have hT_nn : 0 ≤ T :=
    add_nonneg (mul_nonneg hθ_nn (pow_nonneg hα_nn k))
      (mul_nonneg (sub_nonneg.mpr hθ_le) (pow_nonneg hβ_nn k))
  have hT_le : T ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) hα_nn (truncatedAlpha_le_one hD L))
      hθ_nn
    have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) hβ_nn (truncatedBeta_le_one D L))
      (sub_nonneg.mpr hθ_le)
    linarith
  have hT_avg : T = (∑ _idx : Fin k → Fin (m i), T) / (m i : ℝ) ^ k := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hmk_pos.ne']
  let overlap : (Fin k → Fin (m i)) → Prop := fun idx ↦
    ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
      ¬ Disjoint (cyclicWindow (m i) L (idx j₁).1) (cyclicWindow (m i) L (idx j₂).1)
  let bad : Finset (Fin k → Fin (m i)) := Finset.univ.filter overlap
  let good : Finset (Fin k → Fin (m i)) := Finset.univ.filter fun idx ↦ ¬ overlap idx
  have hpart :
      (∑ idx : Fin k → Fin (m i), |E idx - T|) =
        (∑ idx ∈ good, |E idx - T|) + (∑ idx ∈ bad, |E idx - T|) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ overlap fun idx ↦ |E idx - T|).symm.trans
      (add_comm _ _)
  have hgood_sum : (∑ idx ∈ good, |E idx - T|) ≤ (good.card : ℝ) * (ε / 2) := by
    calc
      _ ≤ ∑ _idx ∈ good, (ε / 2) := Finset.sum_le_sum fun idx hidx ↦ by
          have hno := (Finset.mem_filter.mp hidx).2
          exact hdisj (fun j ↦ (idx j).1) fun j₁ j₂ hne ↦ by
            by_contra hnd; exact hno ⟨j₁, j₂, hne, hnd⟩
      _ = (good.card : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbad_sum : (∑ idx ∈ bad, |E idx - T|) ≤ (bad.card : ℝ) := by
    calc
      _ ≤ ∑ _idx ∈ bad, (1 : ℝ) := Finset.sum_le_sum fun idx _ ↦ by
          have he_nn : 0 ≤ E idx := bridgeExpect_nonneg _ _ _ fun w ↦
            Finset.prod_nonneg fun j _ ↦ localNoReturnInd_nonneg L w (idx j).1
          have he_le : E idx ≤ 1 := bridgeExpect_le_one _ _ _ fun w ↦
            Finset.prod_le_one₀ (fun j _ ↦ localNoReturnInd_nonneg L w (idx j).1)
              fun j _ ↦ localNoReturnInd_le_one L w (idx j).1
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
      _ = (bad.card : ℝ) := by simp
  have hgood_div : (good.card : ℝ) * (ε / 2) / (m i : ℝ) ^ k ≤ ε / 2 := by
    have hcard_le : (good.card : ℝ) ≤ (m i : ℝ) ^ k := by
      exact_mod_cast (Finset.card_le_univ good).trans_eq
        (by simp only [Fintype.card_fun, Fintype.card_fin])
    rw [div_le_iff₀ hmk_pos, mul_comm (ε / 2)]
    exact mul_le_mul_of_nonneg_right hcard_le (half_pos hε).le
  have hbad_div : (bad.card : ℝ) / (m i : ℝ) ^ k < ε / 2 := by
    have hcard_le : (bad.card : ℝ) ≤
        ((k * (k - 1) * (2 * L + 1) : ℕ) : ℝ) * (m i : ℝ) ^ (k - 1) := by
      exact_mod_cast card_overlapping_cyclicWindow_tuples_le (m i) L k
    have hpow_split : (m i : ℝ) ^ k = (m i : ℝ) * (m i : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    have hmkm1 : (m i : ℝ) ^ (k - 1) ≠ 0 := (pow_pos hm_pos _).ne'
    have hdiv_le : (bad.card : ℝ) / (m i : ℝ) ^ k ≤
        ((k * (k - 1) * (2 * L + 1) : ℕ) : ℝ) / (m i : ℝ) := by
      calc
        (bad.card : ℝ) / (m i : ℝ) ^ k ≤
            (((k * (k - 1) * (2 * L + 1) : ℕ) : ℝ) * (m i : ℝ) ^ (k - 1)) / (m i : ℝ) ^ k :=
          div_le_div_of_nonneg_right hcard_le hmk_pos.le
        _ = ((k * (k - 1) * (2 * L + 1) : ℕ) : ℝ) / (m i : ℝ) := by
          rw [hpow_split]; field_simp [hm_pos.ne', hmkm1]
    exact hdiv_le.trans_lt hbad_lt
  rw [Real.dist_eq, sub_zero, hexp_eq]
  change |(∑ idx : Fin k → Fin (m i), E idx) / (m i : ℝ) ^ k - T| < ε
  rw [hT_avg, ← sub_div, abs_div, abs_of_pos hmk_pos, ← Finset.sum_sub_distrib]
  have htri : |∑ idx : Fin k → Fin (m i), (E idx - T)| / (m i : ℝ) ^ k ≤
      (good.card : ℝ) * (ε / 2) / (m i : ℝ) ^ k + (bad.card : ℝ) / (m i : ℝ) ^ k := by
    calc
      _ ≤ (∑ idx : Fin k → Fin (m i), |E idx - T|) / (m i : ℝ) ^ k :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hmk_pos.le
      _ ≤ ((good.card : ℝ) * (ε / 2) + (bad.card : ℝ)) / (m i : ℝ) ^ k := by
          rw [hpart]
          exact div_le_div_of_nonneg_right (add_le_add hgood_sum hbad_sum) hmk_pos.le
      _ = _ := add_div _ _ _
  linarith

end RangeApproxMoments

/-! ### 3. Theorem `thm:main`(2) (`\label{eq:moments}`, `\label{eq:mixture}`) & `theorem_main` -/

section MainTheoremRangeLaw

private lemma abs_pow_sub_pow_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (k : ℕ) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hsplit]
    have h1 : |(x - y) * x ^ k| ≤ |x - y| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0 hx1)
    have h2 : |y * (x ^ k - y ^ k)| ≤ (k : ℝ) * |x - y| := by
      rw [abs_mul, abs_of_nonneg hy0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hy1).trans ih
    push_cast
    linarith [abs_add_le ((x - y) * x ^ k) (y * (x ^ k - y ^ k))]

private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_log_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_def, pow_one, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

private lemma abs_convex_combo_lt {θ a b δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha : |a| < δ) (hb : |b| < δ) : |θ * a + (1 - θ) * b| < δ := by
  have htri := (abs_add_le (θ * a) ((1 - θ) * b)).trans_eq
    (by rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg (sub_nonneg.mpr hθ1)])
  have h2 := mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr hθ1)
  rcases eq_or_lt_of_le hθ0 with rfl | h0
  · linarith
  · linarith [mul_lt_mul_of_pos_left ha h0]

private lemma abs_sub_three_le (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  rw [show a - d = (a - b) + (b - c) + (c - d) by ring]
  linarith [abs_add_le (a - b + (b - c)) (c - d), abs_add_le (a - b) (b - c)]

/-- Theorem `thm:main`(2), moments (`\label{eq:moments}`, `R-bridges.tex` lines 224--227,
864--874): for every $k \in \mathbb{N}$ (in particular $k \ge 1$), along even $m_i \to \infty$
with $m_i \le B \log |V_i|$,
$\mathbb{E}^{\mathrm{br}}_{N,m}[W_m^k] - (\theta_N \alpha^k + (1 - \theta_N) \beta^k) \to 0$. -/
theorem theorem_main_part2_moments {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_atTop : Tendsto m l atTop)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    (k : ℕ) :
    Tendsto
      (fun i ↦
        bridgeExpect (G i) (o i) (m i) (fun w ↦ bridgeNormalizedRange w ^ k) -
          (criticalWeight (G i) D (m i) * alpha D ^ k +
            (1 - criticalWeight (G i) D (m i)) * beta D ^ k))
      l (𝓝 0) := by
  obtain ⟨C, hC_pos, happrox⟩ := lemma_rangeapprox hD hc hB o hR hvt hgirth hcard
  have hL_pow_α : Tendsto (fun L : ℕ ↦ truncatedAlpha D L ^ k) atTop (𝓝 (alpha D ^ k)) :=
    (tendsto_truncatedAlpha hD).pow k
  have hL_pow_β : Tendsto (fun L : ℕ ↦ truncatedBeta D L ^ k) atTop (𝓝 (beta D ^ k)) :=
    (tendsto_truncatedBeta hD).pow k
  have hL_rpow : Tendsto (fun L : ℕ ↦ ((k : ℝ) * C) * (L : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hsqrt_inv : Tendsto (fun L : ℕ ↦ (Real.sqrt (L : ℝ))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hmul := hsqrt_inv.const_mul ((k : ℝ) * C)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    rw [show (-(1 / 2 : ℝ)) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hL_pos.le,
      ← Real.sqrt_eq_rpow]
  have hmN_zero : Tendsto (fun i ↦ (m i : ℝ) / (Fintype.card (V i) : ℝ)) l (𝓝 0) := by
    have hlogN_div : Tendsto (fun i ↦ B * (Real.log (Fintype.card (V i) : ℝ) /
        (Fintype.card (V i) : ℝ))) l (𝓝 0) := by
      simpa [Function.comp_def, mul_zero] using
        (tendsto_log_div_self.comp (tendsto_natCast_atTop_atTop.comp hcard)).const_mul B
    refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ by positivity) ?_ hlogN_div
    filter_upwards [hcard.eventually_ge_atTop 1, hm_ub] with i hN1 hmub
    have hN_pos : (0 : ℝ) < Fintype.card (V i) := Nat.cast_pos.mpr hN1
    calc
      (m i : ℝ) / (Fintype.card (V i) : ℝ)
          ≤ (B * Real.log (Fintype.card (V i) : ℝ)) / (Fintype.card (V i) : ℝ) :=
            div_le_div_of_nonneg_right hmub hN_pos.le
      _ = B * (Real.log (Fintype.card (V i) : ℝ) / (Fintype.card (V i) : ℝ)) :=
            mul_div_assoc _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL_all : ∀ᶠ L : ℕ in atTop,
      1 ≤ L ∧
        ((k : ℝ) * C) * (L : ℝ) ^ (-(1 / 2 : ℝ)) < ε / 5 ∧
        |truncatedAlpha D L ^ k - alpha D ^ k| < ε / 5 ∧
        |truncatedBeta D L ^ k - beta D ^ k| < ε / 5 := by
    refine (eventually_ge_atTop 1).and (((tendsto_order.mp hL_rpow).2 (ε / 5) (by positivity)).and
      (((Metric.tendsto_nhds.mp hL_pow_α) (ε / 5) (by positivity)).and
        ((Metric.tendsto_nhds.mp hL_pow_β) (ε / 5) (by positivity))))
  obtain ⟨L, hL1, hL_err, hL_α, hL_β⟩ := hL_all.exists
  have hY := tendsto_bridgeExpect_approxRange_pow hD hc hB o hR hvt hgirth hcard hm_even
    hm_atTop hm_ub L k
  have hLm_zero : Tendsto (fun i ↦ (k : ℝ) * ((L : ℝ) / (m i : ℝ))) l (𝓝 0) := by
    simpa [Function.comp_def, mul_zero] using
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_atTop)).const_mul (k : ℝ)
  have hkCmN_zero : Tendsto
      (fun i ↦ ((k : ℝ) * C) * ((m i : ℝ) / (Fintype.card (V i) : ℝ))) l (𝓝 0) := by
    simpa only [mul_zero] using hmN_zero.const_mul ((k : ℝ) * C)
  filter_upwards [happrox, (Metric.tendsto_nhds.mp hY) (ε / 5) (by positivity),
    (tendsto_order.mp hLm_zero).2 (ε / 5) (by positivity),
    (tendsto_order.mp hkCmN_zero).2 (ε / 5) (by positivity),
    hm_even, hm_atTop.eventually_gt_atTop (2 * L), hm_ub]
    with i hapi hYi hLmi hCmNi hev h2Lm hmub
  have hrange_i := hapi (m i) L hev hmub hL1 h2Lm
  let eW := bridgeExpect (G i) (o i) (m i) (fun w ↦ bridgeNormalizedRange w ^ k)
  let eY := bridgeExpect (G i) (o i) (m i) (fun w ↦ approxRange L w ^ k)
  let θ := criticalWeight (G i) D (m i)
  let TL := θ * truncatedAlpha D L ^ k + (1 - θ) * truncatedBeta D L ^ k
  let T := θ * alpha D ^ k + (1 - θ) * beta D ^ k
  have hdiff_pow : |eW - eY| ≤
      (k : ℝ) * bridgeExpect (G i) (o i) (m i)
        (fun w ↦ |approxRange L w - bridgeNormalizedRange w|) := by
    have h1 := abs_bridgeExpect_sub_le (G i) (o i) (m i)
      (fun w ↦ bridgeNormalizedRange w ^ k) (fun w ↦ approxRange L w ^ k)
    have h2 : bridgeExpect (G i) (o i) (m i)
          (fun w ↦ |bridgeNormalizedRange w ^ k - approxRange L w ^ k|) ≤
        bridgeExpect (G i) (o i) (m i)
          (fun w ↦ (k : ℝ) * |approxRange L w - bridgeNormalizedRange w|) := by
      refine bridgeExpect_mono _ _ _ fun w ↦ ?_
      rw [abs_sub_comm (approxRange L w) (bridgeNormalizedRange w)]
      exact abs_pow_sub_pow_le (bridgeNormalizedRange_nonneg w) (bridgeNormalizedRange_le_one w)
        (approxRange_nonneg L w) (approxRange_le_one L w) k
    rw [bridgeExpect_const_mul] at h2
    exact h1.trans h2
  have hdiff_pow_lt : |eW - eY| < 3 * (ε / 5) := by
    have h3 : (k : ℝ) * bridgeExpect (G i) (o i) (m i)
        (fun w ↦ |approxRange L w - bridgeNormalizedRange w|) ≤
        (k : ℝ) * ((L : ℝ) / (m i : ℝ)) + ((k : ℝ) * C) * (L : ℝ) ^ (-(1 / 2 : ℝ)) +
          ((k : ℝ) * C) * ((m i : ℝ) / (Fintype.card (V i) : ℝ)) := by
      calc
        _ ≤ (k : ℝ) * ((L : ℝ) / (m i : ℝ) +
              C * ((L : ℝ) ^ (-(1 / 2 : ℝ)) + (m i : ℝ) / (Fintype.card (V i) : ℝ))) :=
            mul_le_mul_of_nonneg_left hrange_i (Nat.cast_nonneg k)
        _ = _ := by ring
    linarith
  have hlim_diff : |TL - T| < ε / 5 := by
    rw [show TL - T = θ * (truncatedAlpha D L ^ k - alpha D ^ k) +
      (1 - θ) * (truncatedBeta D L ^ k - beta D ^ k) by dsimp only [TL, T]; ring]
    exact abs_convex_combo_lt (criticalWeight_nonneg _ _ _) (criticalWeight_le_one _ _ _)
      hL_α hL_β
  rw [Real.dist_eq, sub_zero] at hYi ⊢
  change |eW - T| < ε
  linarith [abs_sub_three_le eW eY TL T]

/-- Theorem `thm:main`(2), weak convergence (`\label{eq:mixture}`, `R-bridges.tex` lines 228--231,
874--878): if $\theta_N \to \theta$, then the normalized bridge range law converges weakly in
`ProbabilityMeasure ℝ` to $\theta \delta_\alpha + (1 - \theta) \delta_\beta$. -/
theorem theorem_main_part2_mixture {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_atTop : Tendsto m l atTop)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    {θ : ℝ} (hθ : Tendsto (fun i ↦ criticalWeight (G i) D (m i)) l (𝓝 θ)) :
    Tendsto (fun i ↦ rangeLaw (G i) (o i) (m i)) l
      (𝓝 (mixtureMeasure (alpha D) (beta D) θ)) := by
  classical
  rcases l.eq_or_neBot with rfl | hne
  · exact tendsto_bot
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hθ
      (Filter.Eventually.of_forall fun i ↦
        ⟨criticalWeight_nonneg _ _ _, criticalWeight_le_one _ _ _⟩)
  have hθ0 : 0 ≤ θ := hθ_mem.1
  have hθ1 : θ ≤ 1 := hθ_mem.2
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε / 3) (by positivity)
  have hP_moments :
      Tendsto
        (fun i ↦ ∫ x, P.eval x ∂(rangeLaw (G i) (o i) (m i) : Measure ℝ))
        l (𝓝 (∫ x, P.eval x ∂(mixtureMeasure (alpha D) (beta D) θ : Measure ℝ))) := by
    have hP_lim :
        Tendsto
          (fun i ↦ ∑ d ∈ Finset.range (P.natDegree + 1),
            P.coeff d * bridgeExpect (G i) (o i) (m i) (fun w ↦ bridgeNormalizedRange w ^ d))
          l (𝓝 (∑ d ∈ Finset.range (P.natDegree + 1),
            P.coeff d * (θ * alpha D ^ d + (1 - θ) * beta D ^ d))) := by
      refine tendsto_finsetSum _ fun d _ ↦ Tendsto.const_mul (P.coeff d) ?_
      have hmom := theorem_main_part2_moments hD hc hB o hR hvt hgirth hcard hm_even
        hm_atTop hm_ub d
      have hlim_θ :
          Tendsto (fun i ↦ criticalWeight (G i) D (m i) * alpha D ^ d +
              (1 - criticalWeight (G i) D (m i)) * beta D ^ d)
            l (𝓝 (θ * alpha D ^ d + (1 - θ) * beta D ^ d)) :=
        (hθ.mul_const _).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ).mul_const _)
      simpa only [zero_add, sub_add_cancel] using hmom.add hlim_θ
    have h_mix_eq :
        ∫ x, P.eval x ∂(mixtureMeasure (alpha D) (beta D) θ : Measure ℝ) =
          ∑ d ∈ Finset.range (P.natDegree + 1),
            P.coeff d * (θ * alpha D ^ d + (1 - θ) * beta D ^ d) := by
      rw [integral_mixtureMeasure (alpha D) (beta D) hθ0 hθ1 (fun x ↦ P.eval x),
        P.eval_eq_sum_range, P.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [h_mix_eq]
    refine hP_lim.congr' ?_
    filter_upwards [hm_even] with i hev
    have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) :=
      nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
    rw [integral_rangeLaw (G i) (o i) (m i) P.continuous]
    simp_rw [P.eval_eq_sum_range]
    rw [bridgeExpect_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact (bridgeExpect_const_mul _ _ _ (P.coeff d) _).symm
  filter_upwards [(Metric.tendsto_nhds.mp hP_moments) (ε / 3) (by positivity), hm_even]
    with i hP_i hev
  have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) :=
    nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
  let μ : Measure ℝ := (rangeLaw (G i) (o i) (m i) : Measure ℝ)
  let ν : Measure ℝ := (mixtureMeasure (alpha D) (beta D) θ : Measure ℝ)
  have h_err1 : |∫ x, f x ∂μ - ∫ x, P.eval x ∂μ| ≤ ε / 3 := by
    rw [integral_rangeLaw (G i) (o i) (m i) f.continuous,
      integral_rangeLaw (G i) (o i) (m i) P.continuous]
    refine (abs_bridgeExpect_sub_le _ _ _ _ _).trans ?_
    calc
      bridgeExpect (G i) (o i) (m i) (fun w ↦ |f (bridgeNormalizedRange w) -
          P.eval (bridgeNormalizedRange w)|)
          ≤ bridgeExpect (G i) (o i) (m i) (fun _ ↦ ε / 3) := by
            refine bridgeExpect_mono _ _ _ fun w ↦ ?_
            rw [abs_sub_comm]
            exact (hP (bridgeNormalizedRange w)
              ⟨bridgeNormalizedRange_nonneg w, bridgeNormalizedRange_le_one w⟩).le
      _ = ε / 3 := bridgeExpect_const _ _ _ _
  have h_err2 : |∫ x, P.eval x ∂ν - ∫ x, f x ∂ν| < ε / 3 := by
    rw [integral_mixtureMeasure (alpha D) (beta D) hθ0 hθ1 (fun x ↦ P.eval x),
      integral_mixtureMeasure (alpha D) (beta D) hθ0 hθ1 (fun x ↦ f x),
      show (θ * P.eval (alpha D) + (1 - θ) * P.eval (beta D)) -
        (θ * f (alpha D) + (1 - θ) * f (beta D)) =
        θ * (P.eval (alpha D) - f (alpha D)) + (1 - θ) * (P.eval (beta D) - f (beta D)) by ring]
    exact abs_convex_combo_lt hθ0 hθ1
      (hP (alpha D) ⟨(alpha_pos hD).le, (alpha_lt_one hD).le⟩)
      (hP (beta D) ⟨(beta_pos hD).le, (beta_lt_one hD).le⟩)
  rw [Real.dist_eq] at hP_i ⊢
  linarith [abs_sub_three_le (∫ x, f x ∂μ) (∫ x, P.eval x ∂μ) (∫ x, P.eval x ∂ν) (∫ x, f x ∂ν)]

/-- Consolidated statement of Theorem `thm:main` (`\label{thm:main}`, `R-bridges.tex` lines
211--233):
1. (`\label{eq:twoterm}`) Exact zero-step identity $u_N(0) = t_0 = 1$ and uniform two-term return
   asymptotic $u_N(r) = s_N + (1 + o(1)) t_r$ over even $2 \le r \le B \log |V_i|$.
2. (`\label{eq:moments}`, `\label{eq:mixture}`) For any even bridge length sequence
   $m_i \to \infty$ with $m_i \le B \log |V_i|$, all moments of $W_{m_i}$ satisfy
   $\mathbb{E}^{\mathrm{br}}_{N,m}[W_m^k] = \theta_N \alpha^k + (1 - \theta_N) \beta^k + o(1)$,
   and whenever $\theta_N \to \theta$, the bridge range law converges weakly to
   $\theta \delta_\alpha + (1 - \theta) \delta_\beta$. -/
theorem theorem_main {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ((∀ i, returnProb (G i) (o i) 0 = 1 ∧ treeReturnProb D 0 = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ r : ℕ, Even r → 2 ≤ r →
        (r : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) →
        |returnProb (G i) (o i) r - stationaryWeight (G i) - treeReturnProb D r| ≤
          ε * treeReturnProb D r)) ∧
    (∀ (m : ι → ℕ), (∀ᶠ i in l, Even (m i)) → Tendsto m l atTop →
      (∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ)) →
      (∀ k : ℕ,
        Tendsto
          (fun i ↦
            bridgeExpect (G i) (o i) (m i) (fun w ↦ bridgeNormalizedRange w ^ k) -
              (criticalWeight (G i) D (m i) * alpha D ^ k +
                (1 - criticalWeight (G i) D (m i)) * beta D ^ k))
          l (𝓝 0)) ∧
      (∀ θ : ℝ,
        Tendsto (fun i ↦ criticalWeight (G i) D (m i)) l (𝓝 θ) →
        Tendsto (fun i ↦ rangeLaw (G i) (o i) (m i)) l
          (𝓝 (mixtureMeasure (alpha D) (beta D) θ)))) :=
  ⟨theorem_main_part1 hD hc hB o hR hvt hgirth hcard,
    fun _ hm_even hm_atTop hm_ub ↦
      ⟨fun k ↦ theorem_main_part2_moments hD hc hB o hR hvt hgirth hcard hm_even hm_atTop hm_ub k,
       fun _ hθ ↦
        theorem_main_part2_mixture hD hc hB o hR hvt hgirth hcard hm_even hm_atTop hm_ub hθ⟩⟩

end MainTheoremRangeLaw

end Papers.arxiv_2609_35213
