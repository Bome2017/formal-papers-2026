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

public import Papers.arxiv_2609_35213.SpectralApprox
public import Papers.arxiv_2609_35213.TreeReturnAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-Term Return Asymptotic, Intermediate-Return Estimates, and Bridge Pair Probabilities

This module formalizes part 1 of `\label{thm:main}` (`\label{eq:twoterm}`), the intermediate-return
bounds of Section 5 (`\label{eq:globalupper}`, `\label{eq:denominator}`, Lemma `lem:middle`,
`\label{eq:middleraw}`, and `\label{eq:middleconditional}`), and cyclic shift invariance and the
equal-vertex pair expectation (`\label{eq:pair}`) for simple random walk bridges on finite
vertex-transitive $D$-regular Ramanujan graphs, from Itai Benjamini, *Very sharp distance and range
transitions for random walk bridges on Ramanujan graphs* (`arXiv:2609.35213`), proved under
standard Lean axioms.

## Main declarations

- **Main theorem part 1 (`\label{thm:main}`, `\label{eq:twoterm}`)**:
  `returnProb_two_term_uniform`, `returnProb_sub_stationaryWeight_div_treeReturnProb_tendsto`,
  `theorem_main_part1`.
- **Tree scale and Section 5 return bounds (`\label{eq:globalupper}`, `\label{eq:denominator}`,
  Lemma `lem:middle`)**:
  `treeScale`, `treeScale_def`, `treeScale_zero`, `treeScale_pos`, `treeScale_nonneg`,
  `treeReturnProb_le_mul_treeScale`, `sum_treeScale_ge_le`, `sum_treeScale_mul_le`,
  `returnProb_le_stationaryWeight_add_mul_treeScale`, `const_mul_stationaryWeight_add_treeScale_le`,
  `lemma_middle`.
- **Rooted closed walks, cyclic shift invariance, and equal-vertex pair probabilities
  (`\label{eq:pair}`)**:
  `RootedClosedWalk`, `RootedClosedWalk_def`, `card_rootedClosedWalk`, `cyclicShiftWalk`,
  `cyclicShiftWalkEquiv`, `getVert_cyclicShiftWalk_of_lt`, `getVert_cyclicShiftWalk_mod`,
  `getVert_cyclicShiftWalk_length`, `root_cyclicShiftWalk`, `bridgeProb_eq_rootedClosedWalk`,
  `bridgeExpect_eq_rootedClosedWalk`, `bridgeProb_getVert_mod_eq_pair`,
  `bridgeProb_getVert_eq_pair`.

## Source correspondence

Corresponds to `\label{thm:main}` part 1 (`\label{eq:twoterm}`) and Section 5
(`Intermediate returns`, lines 672--746: `\label{eq:globalupper}`, `\label{eq:denominator}`,
`\label{lem:middle}`, `\label{eq:middleraw}`, `\label{eq:middleconditional}`, and
`\label{eq:pair}`) of `R-bridges.tex` (`arXiv:2609.35213`).

-/

public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Uniform Two-Term Return Asymptotic (`\label{thm:main}`, `\label{eq:twoterm}`) -/

section TwoTermAsymptotic

private lemma rpow_three_halves_le_rpow_three_halves {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ ((3 : ℝ) / 2) ≤ y ^ ((3 : ℝ) / 2) :=
  Real.rpow_le_rpow hx hxy (by positivity)

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [show (-(1 / 2 : ℝ)) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

private lemma tendsto_mul_rpow_three_halves_of_tendsto {ι : Type*} {l : Filter ι} {B : ℝ}
    (hB : 0 < B) {N : ι → ℕ} {ε₀ : ι → ℝ}
    (hL_atTop : Tendsto (fun i ↦ Real.log (N i : ℝ)) l atTop)
    (hε₀_lim : Tendsto (fun i ↦ ε₀ i * Real.log (N i : ℝ) ^ ((3 : ℝ) / 2)) l (𝓝 0)) :
    Tendsto (fun i ↦ ε₀ i * (2 * B * Real.log (N i : ℝ)) ^ ((3 : ℝ) / 2)) l (𝓝 0) := by
  have hconst : Tendsto (fun _ : ι ↦ (2 * B) ^ ((3 : ℝ) / 2)) l (𝓝 ((2 * B) ^ ((3 : ℝ) / 2))) :=
    tendsto_const_nhds
  have hmul := hconst.mul hε₀_lim
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [hL_atTop.eventually_ge_atTop 0] with i hLi
  calc
    (2 * B) ^ ((3 : ℝ) / 2) * (ε₀ i * Real.log (N i : ℝ) ^ ((3 : ℝ) / 2))
        = ε₀ i * ((2 * B) ^ ((3 : ℝ) / 2) * Real.log (N i : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ = ε₀ i * (2 * B * Real.log (N i : ℝ)) ^ ((3 : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) hLi]

/-- Uniform additive-multiplicative form of `\label{thm:main}` part 1 (`\label{eq:twoterm}`): for
any $\varepsilon > 0$, eventually along `l`, every even $r \in [2, B \log |V_i|]$ satisfies
$|u_N(r) - s_N - t_r| \le \varepsilon t_r$. -/
theorem returnProb_two_term_uniform {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ r : ℕ, Even r → 2 ≤ r →
      (r : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) →
      |returnProb (G i) (o i) r - stationaryWeight (G i) - treeReturnProb D r| ≤
        ε * treeReturnProb D r := by
  obtain ⟨ε₀, hε₀_nonneg, hε₀_lim, hε₀_bd⟩ := lemma_approx hD hc hB o hR hvt hgirth hcard
  obtain ⟨cD, _, hcD_pos, _, hcD_bd⟩ := exists_treeReturnProb_even_bounds hD
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hmul_lim := tendsto_mul_rpow_three_halves_of_tendsto hB hL_atTop hε₀_lim
  intro ε hε
  have hbound : ∀ᶠ i in l,
      ε₀ i * (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2) ≤ ε * cD ∧
        1 ≤ B * Real.log (Fintype.card (V i) : ℝ) := by
    refine ((tendsto_order.mp hmul_lim).2 (ε * cD) (mul_pos hε hcD_pos)).mp ?_
    filter_upwards [hL_atTop.eventually_ge_atTop (1 / B)] with i hLi hlt
    exact ⟨hlt.le, (div_le_iff₀' hB).mp hLi⟩
  filter_upwards [hbound] with i ⟨hi_err, _⟩ r hr_even hr2 hr_le
  have h1 : 1 ≤ r := by omega
  have htriv : trivialSpectralTerm (G i) r = stationaryWeight (G i) :=
    trivialSpectralTerm_eq_stationaryWeight_of_even (G i) hr_even
  have happ := hε₀_bd i r h1 hr_le
  rw [htriv] at happ
  have hr1_le : (r : ℝ) + 1 ≤ 2 * B * Real.log (Fintype.card (V i) : ℝ) := by linarith
  have hrpow_le : ((r : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
      (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2) :=
    rpow_three_halves_le_rpow_three_halves (by positivity) hr1_le
  have hden_pos : 0 < ((r : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hρ_nonneg : 0 ≤ rho D ^ r := pow_nonneg (rho_pos hD).le r
  have htr_lb := (hcD_bd r hr_even).1
  calc
    |returnProb (G i) (o i) r - stationaryWeight (G i) - treeReturnProb D r|
        ≤ ε₀ i * rho D ^ r := happ
    _ = (ε₀ i * ((r : ℝ) + 1) ^ ((3 : ℝ) / 2)) * (rho D ^ r / ((r : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
        field_simp [hden_pos.ne']
    _ ≤ (ε₀ i * (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2)) *
          (rho D ^ r / ((r : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
        gcongr
        exact hε₀_nonneg i
    _ ≤ (ε * cD) * (rho D ^ r / ((r : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
        gcongr
    _ = ε * (cD * (rho D ^ r / ((r : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by ring
    _ ≤ ε * treeReturnProb D r := mul_le_mul_of_nonneg_left htr_lb hε.le

/-- Multiplicative ratio form of `\label{thm:main}` part 1 (`\label{eq:twoterm}`): for any
admissible sequence of even bridge lengths $2 \le m_i \le B \log |V_i|$,
$(u_N(m_i) - s_N) / t_{m_i} \to 1$. -/
theorem returnProb_sub_stationaryWeight_div_treeReturnProb_tendsto {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*}
    [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_ge : ∀ᶠ i in l, 2 ≤ m i)
    (hm_le : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ)) :
    Tendsto
      (fun i ↦ (returnProb (G i) (o i) (m i) - stationaryWeight (G i)) / treeReturnProb D (m i))
      l (𝓝 1) := by
  have hunif := returnProb_two_term_uniform hD hc hB o hR hvt hgirth hcard
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε), hm_even, hm_ge, hm_le] with i hi hev h2 hle
  have htr_pos : 0 < treeReturnProb D (m i) := treeReturnProb_even_pos hD hev
  have hbd := hi (m i) hev h2 hle
  rw [Real.dist_eq, show (returnProb (G i) (o i) (m i) - stationaryWeight (G i)) /
      treeReturnProb D (m i) - 1 =
      (returnProb (G i) (o i) (m i) - stationaryWeight (G i) - treeReturnProb D (m i)) /
        treeReturnProb D (m i) by field_simp [htr_pos.ne'], abs_div, abs_of_pos htr_pos,
    div_lt_iff₀ htr_pos]
  exact hbd.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) htr_pos)

/-- Part 1 of `\label{thm:main}` (`\label{eq:twoterm}`), including both the exact $m = 0$ identity
($u_N(0) = t_0 = 1$) and the uniform two-term asymptotic over even $2 \le r \le B \log |V_i|$. -/
theorem theorem_main_part1 {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    (∀ i, returnProb (G i) (o i) 0 = 1 ∧ treeReturnProb D 0 = 1) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ r : ℕ, Even r → 2 ≤ r →
      (r : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) →
      |returnProb (G i) (o i) r - stationaryWeight (G i) - treeReturnProb D r| ≤
        ε * treeReturnProb D r) :=
  ⟨fun i ↦ ⟨returnProb_zero (G i) (o i), treeReturnProb_zero D⟩,
    returnProb_two_term_uniform hD hc hB o hR hvt hgirth hcard⟩

end TwoTermAsymptotic

/-! ### 2. Tree Scale, Global Upper/Lower Bounds, and Lemma `lem:middle` -/

section IntermediateBounds

/-- Tree return scale $h_r = \rho^r / (r + 1)^{3/2}$ from Section 5 of `R-bridges.tex`. -/
noncomputable def treeScale (D r : ℕ) : ℝ :=
  rho D ^ r / ((r : ℝ) + 1) ^ ((3 : ℝ) / 2)

/-- Definitional expansion of `treeScale`. -/
theorem treeScale_def (D r : ℕ) :
    treeScale D r = rho D ^ r / ((r : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  unfold treeScale; rfl

/-- Value of `treeScale D 0`. -/
@[simp, grind =]
theorem treeScale_zero (D : ℕ) : treeScale D 0 = 1 := by
  simp [treeScale_def]

/-- Positivity of `treeScale D r` for `3 ≤ D`. -/
theorem treeScale_pos {D : ℕ} (hD : 3 ≤ D) (r : ℕ) : 0 < treeScale D r :=
  div_pos (pow_pos (rho_pos hD) r) (Real.rpow_pos_of_pos (by positivity) _)

/-- Nonnegativity of `treeScale D r` for `3 ≤ D`. -/
theorem treeScale_nonneg {D : ℕ} (hD : 3 ≤ D) (r : ℕ) : 0 ≤ treeScale D r :=
  (treeScale_pos hD r).le

/-- Uniform upper bound `treeReturnProb D r ≤ C_D * treeScale D r` valid for all $r \in \mathbb{N}$
(both even and odd). -/
theorem treeReturnProb_le_mul_treeScale {D : ℕ} (hD : 3 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, treeReturnProb D r ≤ C * treeScale D r := by
  obtain ⟨_, C, hc_pos, hle, hbd⟩ := exists_treeReturnProb_even_bounds hD
  refine ⟨C, lt_of_lt_of_le hc_pos hle, fun r ↦ ?_⟩
  rcases Nat.even_or_odd r with hr | hr
  · simpa [treeScale_def] using (hbd r hr).2
  · rw [treeReturnProb_odd hr]
    exact mul_nonneg (lt_of_lt_of_le hc_pos hle).le (treeScale_nonneg hD r)

private lemma inv_rpow_three_halves_le_two_mul_diff {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      2 * ((r : ℝ) ^ (-(1 / 2 : ℝ)) - ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  let a : ℝ := Real.sqrt (r : ℝ)
  let b : ℝ := Real.sqrt ((r : ℝ) + 1)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hr_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hr1_pos
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hb2 : b ^ 2 = (r : ℝ) + 1 := Real.sq_sqrt hr1_pos.le
  have h1 : (r : ℝ) ^ (-(1 / 2 : ℝ)) = a⁻¹ := rpow_neg_half_eq_inv_sqrt hr_pos
  have h2 : ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = b⁻¹ := rpow_neg_half_eq_inv_sqrt hr1_pos
  have h3 : ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = (b ^ 3)⁻¹ := by
    have hb_rpow : ((r : ℝ) + 1) ^ ((1 : ℝ) / 2) = b := (Real.sqrt_eq_rpow _).symm
    have hpow : ((r : ℝ) + 1) ^ ((3 : ℝ) / 2) = b ^ 3 := by
      calc
        ((r : ℝ) + 1) ^ ((3 : ℝ) / 2)
            = ((r : ℝ) + 1) ^ (((1 : ℝ) / 2) * (3 : ℕ)) := by norm_num
        _ = (((r : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) := Real.rpow_mul_natCast hr1_pos.le _ 3
        _ = b ^ 3 := by rw [hb_rpow]
    rw [show (-(3 / 2 : ℝ)) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hr1_pos.le, hpow]
  rw [h1, h2, h3]
  have hprod : a * b * (a + b) ≤ 2 * b ^ 3 := by
    have h1' : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb_pos.le
    have h2' : a + b ≤ 2 * b := by linarith
    calc
      a * b * (a + b) ≤ (b * b) * (2 * b) := mul_le_mul h1' h2' (by positivity) (by positivity)
      _ = 2 * b ^ 3 := by ring
  have hiden : 2 * (a⁻¹ - b⁻¹) = 2 / (a * b * (a + b)) := by
    have hab_ne : a + b ≠ 0 := by positivity
    field_simp [ha_pos.ne', hb_pos.ne', hab_ne]
    nlinarith
  rw [hiden, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma sum_Icc_sub (f : ℕ → ℝ) (L M : ℕ) (hLM : L ≤ M) :
    ∑ r ∈ Finset.Icc L M, (f r - f (r + 1)) = f L - f (M + 1) := by
  induction M with
  | zero =>
    obtain rfl : L = 0 := by omega
    simp
  | succ M ih =>
    rcases eq_or_lt_of_le hLM with rfl | hlt
    · simp
    · have hIcc : Finset.Icc L (M + 1) = insert (M + 1) (Finset.Icc L M) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : M + 1 ∉ Finset.Icc L M := by simp
      rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
      ring

private lemma sum_inv_rpow_three_halves_le (L M : ℕ) (hL : 1 ≤ L) :
    ∑ r ∈ Finset.Icc L M, ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤ 2 * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  by_cases hLM : M < L
  · rw [Finset.Icc_eq_empty_of_lt hLM, Finset.sum_empty]
    positivity
  · push Not at hLM
    calc
      ∑ r ∈ Finset.Icc L M, ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ))
          ≤ ∑ r ∈ Finset.Icc L M,
              2 * ((r : ℝ) ^ (-(1 / 2 : ℝ)) - ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
            refine Finset.sum_le_sum fun r hr ↦ inv_rpow_three_halves_le_two_mul_diff ?_
            exact hL.trans (Finset.mem_Icc.mp hr).1
      _ = 2 * ∑ r ∈ Finset.Icc L M,
            ((r : ℝ) ^ (-(1 / 2 : ℝ)) - ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
            rw [← Finset.mul_sum]
      _ = 2 * ((L : ℝ) ^ (-(1 / 2 : ℝ)) - ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
            have h := sum_Icc_sub (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))) L M hLM
            push_cast at h
            rw [h]
      _ ≤ 2 * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
            gcongr
            have : (0 : ℝ) ≤ ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by positivity
            linarith

/-- Geometric-tail upper bound on `treeScale`: for $3 \le D$ and any $L, M \in \mathbb{N}$,
$\sum_{r = L}^M h_r \le (1 - \rho)^{-1} \rho^L$. -/
theorem sum_treeScale_ge_le {D : ℕ} (hD : 3 ≤ D) (L M : ℕ) :
    ∑ r ∈ Finset.Icc L M, treeScale D r ≤ (1 - rho D)⁻¹ * rho D ^ L := by
  have hρ_pos : 0 < rho D := rho_pos hD
  have hρ_lt : rho D < 1 := rho_lt_one hD
  have h1mρ_pos : 0 < 1 - rho D := sub_pos.mpr hρ_lt
  by_cases hLM : M < L
  · rw [Finset.Icc_eq_empty_of_lt hLM, Finset.sum_empty]
    positivity
  · push Not at hLM
    have h1 : ∀ r : ℕ, treeScale D r ≤ rho D ^ r := fun r ↦ by
      rw [treeScale_def]
      refine div_le_self (pow_nonneg hρ_pos.le r) ?_
      exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
    calc
      ∑ r ∈ Finset.Icc L M, treeScale D r
          ≤ ∑ r ∈ Finset.Icc L M, rho D ^ r := Finset.sum_le_sum fun r _ ↦ h1 r
      _ = ∑ k ∈ Finset.range (M + 1 - L), rho D ^ (L + k) := by
            change ∑ r ∈ Finset.Ico L (M + 1), rho D ^ r = _
            rw [Finset.sum_Ico_eq_sum_range]
      _ = rho D ^ L * ∑ k ∈ Finset.range (M + 1 - L), rho D ^ k := by
            simp_rw [pow_add, ← Finset.mul_sum]
      _ = rho D ^ L * ((1 - rho D ^ (M + 1 - L)) / (1 - rho D)) := by
            rw [geom_sum_eq hρ_lt.ne]
            have hne : rho D - 1 ≠ 0 := by linarith
            have hne' : 1 - rho D ≠ 0 := h1mρ_pos.ne'
            congr 1; field_simp [hne, hne']; ring
      _ ≤ rho D ^ L * (1 / (1 - rho D)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_pos.le L)
            refine div_le_div_of_nonneg_right ?_ h1mρ_pos.le
            have : 0 ≤ rho D ^ (M + 1 - L) := pow_nonneg hρ_pos.le _
            linarith
      _ = (1 - rho D)⁻¹ * rho D ^ L := by rw [one_div, mul_comm]

private lemma treeScale_mul_le_of_le_half {D : ℕ} (hD : 3 ≤ D) {m r : ℕ} (hr : r ≤ m / 2) :
    treeScale D r * treeScale D (m - r) ≤
      2 ^ ((3 : ℝ) / 2) * treeScale D m * ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hrm : r ≤ m := hr.trans (Nat.div_le_self m 2)
  have hρ_pos : 0 < rho D := rho_pos hD
  have hr1_pos : 0 < (r : ℝ) + 1 := by positivity
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hmr1_pos : 0 < ((m - r : ℕ) : ℝ) + 1 := by positivity
  have hhalf : (m : ℝ) + 1 ≤ 2 * (((m - r : ℕ) : ℝ) + 1) := by
    have h1 : (m : ℝ) ≤ 2 * ((m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - r))
    linarith
  have hrpow_le : ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
      2 ^ ((3 : ℝ) / 2) * (((m - r : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    rw [← Real.mul_rpow two_pos.le hmr1_pos.le]
    exact rpow_three_halves_le_rpow_three_halves hm1_pos.le hhalf
  have hpow : rho D ^ r * rho D ^ (m - r) = rho D ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hrm]
  have hden_mr_pos : 0 < (((m - r : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hmr1_pos _
  have hden_m_pos : 0 < ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hm1_pos _
  have hinv_le : ((((m - r : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ ≤
      2 ^ ((3 : ℝ) / 2) / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hden_mr_pos hden_m_pos, one_mul]
    exact hrpow_le
  rw [treeScale_def, treeScale_def, treeScale_def, Real.rpow_neg hr1_pos.le]
  calc
    (rho D ^ r / ((r : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
        (rho D ^ (m - r) / (((m - r : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2))
        = (rho D ^ r * rho D ^ (m - r)) /
            (((r : ℝ) + 1) ^ ((3 : ℝ) / 2) * (((m - r : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by ring
    _ = rho D ^ m * ((((r : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ *
          ((((m - r : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
          rw [hpow, div_eq_mul_inv, mul_inv]
    _ ≤ rho D ^ m * ((((r : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ *
          (2 ^ ((3 : ℝ) / 2) / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr (Real.rpow_nonneg hr1_pos.le _)))
            (pow_nonneg hρ_pos.le m)
    _ = 2 ^ ((3 : ℝ) / 2) * (rho D ^ m / ((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
          (((r : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ := by ring

/-- Deterministic analytic convolution bound for `treeScale`:
$\sum_{r = L}^{m - L} h_r h_{m - r} \le C h_m L^{-1/2}$ with $C = 2^{7/2}$ for $1 \le L \le m / 2$.
-/
theorem sum_treeScale_mul_le {D : ℕ} (hD : 3 ≤ D) (m L : ℕ) (hL : 1 ≤ L) (hLm : L ≤ m / 2) :
    ∑ r ∈ Finset.Icc L (m - L), treeScale D r * treeScale D (m - r) ≤
      (4 * 2 ^ ((3 : ℝ) / 2)) * treeScale D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hpart :
      ∑ r ∈ Finset.Icc L (m - L), treeScale D r * treeScale D (m - r) ≤
        2 * ∑ r ∈ Finset.Icc L (m / 2), treeScale D r * treeScale D (m - r) := by
    have hsplit : Finset.Icc L (m - L) ⊆
        Finset.Icc L (m / 2) ∪
          (Finset.Icc L (m / 2)).image (fun r ↦ m - r) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_union, Finset.mem_image]
      by_cases hr_le : r ≤ m / 2
      · exact Or.inl (Finset.mem_Icc.mpr ⟨hr.1, hr_le⟩)
      · refine Or.inr ⟨m - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hle1 :
        ∑ r ∈ Finset.Icc L (m - L), treeScale D r * treeScale D (m - r) ≤
          ∑ r ∈ Finset.Icc L (m / 2) ∪ (Finset.Icc L (m / 2)).image (fun r ↦ m - r),
            treeScale D r * treeScale D (m - r) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsplit fun r _ _ ↦
        mul_nonneg (treeScale_nonneg hD r) (treeScale_nonneg hD (m - r))
    have hle2 :
        ∑ r ∈ Finset.Icc L (m / 2) ∪ (Finset.Icc L (m / 2)).image (fun r ↦ m - r),
            treeScale D r * treeScale D (m - r) ≤
          (∑ r ∈ Finset.Icc L (m / 2), treeScale D r * treeScale D (m - r)) +
            ∑ r ∈ (Finset.Icc L (m / 2)).image (fun r ↦ m - r),
              treeScale D r * treeScale D (m - r) := by
      classical
      have := Finset.sum_union_inter (s₁ := Finset.Icc L (m / 2))
        (s₂ := (Finset.Icc L (m / 2)).image (fun r ↦ m - r))
        (f := fun r ↦ treeScale D r * treeScale D (m - r))
      have hinter : 0 ≤ ∑ r ∈ Finset.Icc L (m / 2) ∩
          (Finset.Icc L (m / 2)).image (fun r ↦ m - r),
            treeScale D r * treeScale D (m - r) :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (treeScale_nonneg hD r) (treeScale_nonneg hD (m - r))
      linarith
    have hle3 :
        ∑ r ∈ (Finset.Icc L (m / 2)).image (fun r ↦ m - r),
            treeScale D r * treeScale D (m - r) ≤
          ∑ r ∈ Finset.Icc L (m / 2), treeScale D r * treeScale D (m - r) := by
      refine (Finset.sum_image_le_of_nonneg fun r _ ↦
        mul_nonneg (treeScale_nonneg hD r) (treeScale_nonneg hD (m - r))).trans_eq ?_
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hrm : r ≤ m := hr.2.trans (Nat.div_le_self m 2)
      rw [Nat.sub_sub_self hrm, mul_comm]
    linarith
  have hhalf :
      ∑ r ∈ Finset.Icc L (m / 2), treeScale D r * treeScale D (m - r) ≤
        (2 * 2 ^ ((3 : ℝ) / 2)) * treeScale D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      ∑ r ∈ Finset.Icc L (m / 2), treeScale D r * treeScale D (m - r)
          ≤ ∑ r ∈ Finset.Icc L (m / 2),
              (2 ^ ((3 : ℝ) / 2) * treeScale D m) * ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            exact treeScale_mul_le_of_le_half hD (Finset.mem_Icc.mp hr).2
      _ = (2 ^ ((3 : ℝ) / 2) * treeScale D m) *
            ∑ r ∈ Finset.Icc L (m / 2), ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ (2 ^ ((3 : ℝ) / 2) * treeScale D m) * (2 * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_le L (m / 2) hL) ?_
            exact mul_nonneg (by positivity) (treeScale_nonneg hD m)
      _ = (2 * 2 ^ ((3 : ℝ) / 2)) * treeScale D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  linarith

/-- Global upper bound (`\label{eq:globalupper}`): there exists a constant $C > 0$ (depending only
on $D, c, B$) such that eventually along `l`, $u_N(r) \le s_N + C h_r$ for all
$0 \le r \le B \log |V_i|$. -/
theorem returnProb_le_stationaryWeight_add_mul_treeScale {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ r : ℕ,
      (r : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) →
      returnProb (G i) (o i) r ≤ stationaryWeight (G i) + C * treeScale D r := by
  obtain ⟨ε₀, hε₀_nonneg, hε₀_lim, hε₀_bd⟩ := lemma_approx hD hc hB o hR hvt hgirth hcard
  obtain ⟨CD, hCD_pos, hCD_bd⟩ := treeReturnProb_le_mul_treeScale hD
  let C : ℝ := max 1 (CD + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hmul_lim := tendsto_mul_rpow_three_halves_of_tendsto hB hL_atTop hε₀_lim
  have hbound : ∀ᶠ i in l,
      ε₀ i * (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2) ≤ 1 ∧
        1 ≤ B * Real.log (Fintype.card (V i) : ℝ) := by
    refine ((tendsto_order.mp hmul_lim).2 1 zero_lt_one).mp ?_
    filter_upwards [hL_atTop.eventually_ge_atTop (1 / B)] with i hLi hlt
    exact ⟨hlt.le, (div_le_iff₀' hB).mp hLi⟩
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hbound] with i ⟨hi_err, _⟩ r hr_le
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [returnProb_zero, treeScale_zero, mul_one]
    have hs := stationaryWeight_nonneg (G i)
    have h1C : 1 ≤ C := le_max_left _ _
    linarith
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have happ := hε₀_bd i r hr1 hr_le
    have hdiff : returnProb (G i) (o i) r - trivialSpectralTerm (G i) r - treeReturnProb D r ≤
        ε₀ i * rho D ^ r := (le_abs_self _).trans happ
    have htriv : trivialSpectralTerm (G i) r ≤ stationaryWeight (G i) :=
      trivialSpectralTerm_le_stationaryWeight (G i) r
    have hr1_le : (r : ℝ) + 1 ≤ 2 * B * Real.log (Fintype.card (V i) : ℝ) := by linarith
    have hrpow_le : ((r : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
        (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2) :=
      rpow_three_halves_le_rpow_three_halves (by positivity) hr1_le
    have hden_pos : 0 < ((r : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hε_tree : ε₀ i * rho D ^ r ≤ 1 * treeScale D r := by
      calc
        ε₀ i * rho D ^ r
            = (ε₀ i * ((r : ℝ) + 1) ^ ((3 : ℝ) / 2)) * treeScale D r := by
                rw [treeScale_def]; field_simp [hden_pos.ne']
        _ ≤ (ε₀ i * (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2)) *
              treeScale D r := by
                refine mul_le_mul_of_nonneg_right ?_ (treeScale_nonneg hD r)
                exact mul_le_mul_of_nonneg_left hrpow_le (hε₀_nonneg i)
        _ ≤ 1 * treeScale D r := mul_le_mul_of_nonneg_right hi_err (treeScale_nonneg hD r)
    have htr := hCD_bd r
    have hCD1 : CD + 1 ≤ C := le_max_right _ _
    have hC_nn : 0 ≤ treeScale D r := treeScale_nonneg hD r
    have hleC : (CD + 1) * treeScale D r ≤ C * treeScale D r :=
      mul_le_mul_of_nonneg_right hCD1 hC_nn
    linarith

/-- Global even-time lower bound (`\label{eq:denominator}`): there exists $c_0 > 0$ depending only
on $D$ such that $c_0 (s_N + h_m) \le u_N(m)$ for every vertex-transitive $D$-regular Ramanujan
graph and every even $m$. -/
theorem const_mul_stationaryWeight_add_treeScale_le {D : ℕ} (hD : 3 ≤ D) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} (o : V),
      IsRamanujan G D → G.IsVertexTransitive → ∀ {m : ℕ}, Even m →
      c₀ * (stationaryWeight G + treeScale D m) ≤ returnProb G o m := by
  obtain ⟨cD, _, hcD_pos, _, hcD_bd⟩ := exists_treeReturnProb_even_bounds hD
  refine ⟨min 1 cD / 2, by positivity, fun {V} _ {G} o hR hvt {m} hm ↦ ?_⟩
  classical
  have hs : stationaryWeight G ≤ returnProb G o m :=
    stationaryWeight_le_returnProb_of_even hR hvt hD o hm
  have ht : treeReturnProb D m ≤ returnProb G o m :=
    treeReturnProb_le_returnProb hR.isRegularOfDegree (by omega) o m
  have hsc₀ : cD * treeScale D m ≤ treeReturnProb D m := by
    simpa [treeScale_def] using (hcD_bd m hm).1
  have hsc : cD * treeScale D m ≤ returnProb G o m := hsc₀.trans ht
  have h1 : min 1 cD * stationaryWeight G ≤ returnProb G o m :=
    (mul_le_of_le_one_left (stationaryWeight_nonneg G) (min_le_left 1 cD)).trans hs
  have h2 : min 1 cD * treeScale D m ≤ returnProb G o m :=
    (mul_le_mul_of_nonneg_right (min_le_right 1 cD) (treeScale_nonneg hD m)).trans hsc
  linarith

private lemma rho_pow_le_const_mul_rpow_neg_half {D : ℕ} (hD : 3 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 1 ≤ L → rho D ^ L ≤ K * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hρ_pos : 0 < rho D := rho_pos hD
  have hρ_lt : rho D < 1 := rho_lt_one hD
  let δ : ℝ := (rho D)⁻¹ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hρ_pos).mpr hρ_lt)
  refine ⟨δ⁻¹, inv_pos.mpr hδ_pos, fun L hL ↦ ?_⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hinv_pow : (rho D ^ L)⁻¹ = (1 + δ) ^ L := by
    rw [← inv_pow]
    congr 1
    ring
  have hbern : 1 + (L : ℝ) * δ ≤ (1 + δ) ^ L :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) L
  have hLδ_le : (L : ℝ) * δ ≤ (rho D ^ L)⁻¹ := by
    rw [hinv_pow]
    linarith
  have hρ_le : rho D ^ L ≤ ((L : ℝ) * δ)⁻¹ := by
    rw [← inv_inv (rho D ^ L)]
    exact inv_anti₀ (mul_pos hL_pos hδ_pos) hLδ_le
  have hL_le : (L : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) := by
    have h1L : (1 : ℝ) ≤ L := by exact_mod_cast hL
    calc
      (L : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1L (by norm_num)
      _ = (L : ℝ) := Real.rpow_one _
  have hL_inv : (L : ℝ)⁻¹ ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℝ)) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hL_pos.le, ← one_div,
      ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL_pos _) hL_le
  calc
    rho D ^ L ≤ ((L : ℝ) * δ)⁻¹ := hρ_le
    _ = δ⁻¹ * (L : ℝ)⁻¹ := by rw [mul_inv, mul_comm]
    _ ≤ δ⁻¹ * (L : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hL_inv (inv_pos.mpr hδ_pos).le

/-- Lemma `lem:middle` (`\label{lem:middle}`, `\label{eq:middleraw}`,
`\label{eq:middleconditional}`): there exists $C > 0$ depending only on $D, c, B$ such that
eventually along `l`, for every even $m \le B \log |V_i|$ and every integer $1 \le L < m / 2$,
both the raw intermediate-return sum bound (`\label{eq:middleraw}`) and its ratio to $u_N(m)$
(`\label{eq:middleconditional}`) hold. -/
theorem lemma_middle {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ m L : ℕ, Even m →
      (m : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) → 1 ≤ L → 2 * L < m →
      (∑ r ∈ Finset.Icc L (m - L), returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r) ≤
        C * ((m : ℝ) * stationaryWeight (G i) ^ 2 + stationaryWeight (G i) * rho D ^ L +
          treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
      ((∑ r ∈ Finset.Icc L (m - L),
          returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r)) /
            returnProb (G i) (o i) m ≤
        C * ((L : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) / (Fintype.card (V i) : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hglob⟩ :=
    returnProb_le_stationaryWeight_add_mul_treeScale hD hc hB o hR hvt hgirth hcard
  obtain ⟨cD, _, hcD_pos, _, hcD_bd⟩ := exists_treeReturnProb_even_bounds hD
  obtain ⟨K, hK_pos, hK_bd⟩ := rho_pow_le_const_mul_rpow_neg_half hD
  let C₁ : ℝ := max 1 (max (2 * C₀ * (1 - rho D)⁻¹) (C₀ ^ 2 * (4 * 2 ^ ((3 : ℝ) / 2)) / cD))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M : ℝ := max 2 (K + 1)
  let C : ℝ := max C₁ (C₁ * M)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  have h1mρ_pos : 0 < 1 - rho D := sub_pos.mpr (rho_lt_one hD)
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hglob] with i hi m L hm_even hm_le hL1 hLm
  classical
  have hL_half : L ≤ m / 2 := by omega
  have hcard_Icc : (Finset.Icc L (m - L)).card ≤ m := by
    rw [Nat.card_Icc]
    omega
  have hterm : ∀ r ∈ Finset.Icc L (m - L),
      returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r) ≤
        stationaryWeight (G i) ^ 2 +
          C₀ * stationaryWeight (G i) * treeScale D (m - r) +
          C₀ * stationaryWeight (G i) * treeScale D r +
          C₀ ^ 2 * (treeScale D r * treeScale D (m - r)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr_le : (r : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) :=
      le_trans (by exact_mod_cast (by omega : r ≤ m)) hm_le
    have hmr_le : ((m - r : ℕ) : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) :=
      le_trans (by exact_mod_cast (by omega : m - r ≤ m)) hm_le
    have hu1 := hi r hr_le
    have hu2 := hi (m - r) hmr_le
    have hu2_nn : 0 ≤ returnProb (G i) (o i) (m - r) := returnProb_nonneg _ _ _
    have hb1_nn : 0 ≤ stationaryWeight (G i) + C₀ * treeScale D r :=
      add_nonneg (stationaryWeight_nonneg _) (mul_nonneg hC₀_pos.le (treeScale_nonneg hD r))
    have hmul := mul_le_mul hu1 hu2 hu2_nn hb1_nn
    linarith
  have hsum1 :
      ∑ _r ∈ Finset.Icc L (m - L), stationaryWeight (G i) ^ 2 ≤
        (m : ℝ) * stationaryWeight (G i) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Icc) (sq_nonneg _)
  have hsum2 :
      ∑ r ∈ Finset.Icc L (m - L), C₀ * stationaryWeight (G i) * treeScale D (m - r) ≤
        C₀ * (1 - rho D)⁻¹ * (stationaryWeight (G i) * rho D ^ L) := by
    have hrev :
        ∑ r ∈ Finset.Icc L (m - L), treeScale D (m - r) =
          ∑ r ∈ Finset.Icc L (m - L), treeScale D r := by
      refine Finset.sum_bij (fun r _ ↦ m - r)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
        (fun r hr ↦ ⟨m - r, by rw [Finset.mem_Icc] at hr ⊢; omega, by
          rw [Finset.mem_Icc] at hr; omega⟩)
        (fun _ _ ↦ rfl)
    rw [← Finset.mul_sum, hrev]
    calc
      C₀ * stationaryWeight (G i) * ∑ r ∈ Finset.Icc L (m - L), treeScale D r
          ≤ C₀ * stationaryWeight (G i) * ((1 - rho D)⁻¹ * rho D ^ L) :=
            mul_le_mul_of_nonneg_left (sum_treeScale_ge_le hD L (m - L))
              (mul_nonneg hC₀_pos.le (stationaryWeight_nonneg _))
      _ = C₀ * (1 - rho D)⁻¹ * (stationaryWeight (G i) * rho D ^ L) := by ring
  have hsum3 :
      ∑ r ∈ Finset.Icc L (m - L), C₀ * stationaryWeight (G i) * treeScale D r ≤
        C₀ * (1 - rho D)⁻¹ * (stationaryWeight (G i) * rho D ^ L) := by
    rw [← Finset.mul_sum]
    calc
      C₀ * stationaryWeight (G i) * ∑ r ∈ Finset.Icc L (m - L), treeScale D r
          ≤ C₀ * stationaryWeight (G i) * ((1 - rho D)⁻¹ * rho D ^ L) :=
            mul_le_mul_of_nonneg_left (sum_treeScale_ge_le hD L (m - L))
              (mul_nonneg hC₀_pos.le (stationaryWeight_nonneg _))
      _ = C₀ * (1 - rho D)⁻¹ * (stationaryWeight (G i) * rho D ^ L) := by ring
  have hsum4 :
      ∑ r ∈ Finset.Icc L (m - L), C₀ ^ 2 * (treeScale D r * treeScale D (m - r)) ≤
        (C₀ ^ 2 * (4 * 2 ^ ((3 : ℝ) / 2)) / cD) *
          (treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [← Finset.mul_sum]
    have hm_lb : treeScale D m ≤ treeReturnProb D m / cD :=
      (le_div_iff₀ hcD_pos).mpr
        (by rw [mul_comm]; simpa [treeScale_def] using (hcD_bd m hm_even).1)
    calc
      C₀ ^ 2 * ∑ r ∈ Finset.Icc L (m - L), treeScale D r * treeScale D (m - r)
          ≤ C₀ ^ 2 * ((4 * 2 ^ ((3 : ℝ) / 2)) * treeScale D m * (L : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_treeScale_mul_le hD m L hL1 hL_half) (sq_nonneg _)
      _ ≤ C₀ ^ 2 * ((4 * 2 ^ ((3 : ℝ) / 2)) * (treeReturnProb D m / cD) *
            (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
            gcongr
      _ = (C₀ ^ 2 * (4 * 2 ^ ((3 : ℝ) / 2)) / cD) *
            (treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  have hraw₁ :
      ∑ r ∈ Finset.Icc L (m - L), returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r) ≤
        C₁ * ((m : ℝ) * stationaryWeight (G i) ^ 2 + stationaryWeight (G i) * rho D ^ L +
          treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hsum_all :
        ∑ r ∈ Finset.Icc L (m - L), returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r) ≤
          (m : ℝ) * stationaryWeight (G i) ^ 2 +
            (2 * C₀ * (1 - rho D)⁻¹) * (stationaryWeight (G i) * rho D ^ L) +
            (C₀ ^ 2 * (4 * 2 ^ ((3 : ℝ) / 2)) / cD) *
              (treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have hsub := Finset.sum_le_sum hterm
      simp only [Finset.sum_add_distrib] at hsub
      linarith
    have hC₁_1 : 1 ≤ C₁ := le_max_left _ _
    have hC₁_2 : 2 * C₀ * (1 - rho D)⁻¹ ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
    have hC₁_3 : C₀ ^ 2 * (4 * 2 ^ ((3 : ℝ) / 2)) / cD ≤ C₁ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have ha_nn : 0 ≤ (m : ℝ) * stationaryWeight (G i) ^ 2 := by positivity
    have hb_nn : 0 ≤ stationaryWeight (G i) * rho D ^ L :=
      mul_nonneg (stationaryWeight_nonneg _) (pow_nonneg (rho_pos hD).le L)
    have hc_nn : 0 ≤ treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (treeReturnProb_nonneg D m) (by positivity)
    calc
      ∑ r ∈ Finset.Icc L (m - L), returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r)
          ≤ C₁ * ((m : ℝ) * stationaryWeight (G i) ^ 2) +
              C₁ * (stationaryWeight (G i) * rho D ^ L) +
              C₁ * (treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
            have := mul_le_mul_of_nonneg_right hC₁_1 ha_nn
            have := mul_le_mul_of_nonneg_right hC₁_2 hb_nn
            have := mul_le_mul_of_nonneg_right hC₁_3 hc_nn
            linarith
      _ = C₁ * ((m : ℝ) * stationaryWeight (G i) ^ 2 + stationaryWeight (G i) * rho D ^ L +
            treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
  have hraw :
      ∑ r ∈ Finset.Icc L (m - L), returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r) ≤
        C * ((m : ℝ) * stationaryWeight (G i) ^ 2 + stationaryWeight (G i) * rho D ^ L +
          treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine hraw₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    have h1 : 0 ≤ (m : ℝ) * stationaryWeight (G i) ^ 2 := by positivity
    have h2 : 0 ≤ stationaryWeight (G i) * rho D ^ L :=
      mul_nonneg (stationaryWeight_nonneg _) (pow_nonneg (rho_pos hD).le L)
    have h3 : 0 ≤ treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (treeReturnProb_nonneg D m) (by positivity)
    linarith
  refine ⟨hraw, ?_⟩
  have hum_pos : 0 < returnProb (G i) (o i) m :=
    returnProb_pos_of_even (hR i).isRegularOfDegree (by omega) (o i) hm_even
  have hs_le : stationaryWeight (G i) ≤ returnProb (G i) (o i) m :=
    stationaryWeight_le_returnProb_of_even (hR i) (hvt i) hD (o i) hm_even
  have ht_le : treeReturnProb D m ≤ returnProb (G i) (o i) m :=
    treeReturnProb_le_returnProb (hR i).isRegularOfDegree (by omega) (o i) m
  have hs_pos : 0 < stationaryWeight (G i) := by
    have : Nonempty (V i) := ⟨o i⟩
    exact stationaryWeight_pos (G i)
  have hN_pos : (0 : ℝ) < Fintype.card (V i) := by
    have : Nonempty (V i) := ⟨o i⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hterm1 : (m : ℝ) * stationaryWeight (G i) ^ 2 / returnProb (G i) (o i) m ≤
      2 * ((m : ℝ) / (Fintype.card (V i) : ℝ)) := by
    have h1 : (m : ℝ) * stationaryWeight (G i) ^ 2 / returnProb (G i) (o i) m ≤
        (m : ℝ) * stationaryWeight (G i) ^ 2 / stationaryWeight (G i) :=
      div_le_div_of_nonneg_left (by positivity) hs_pos hs_le
    have h2 : (m : ℝ) * stationaryWeight (G i) ^ 2 / stationaryWeight (G i) =
        (m : ℝ) * stationaryWeight (G i) := by field_simp [hs_pos.ne']
    have h3 : stationaryWeight (G i) ≤ 2 / (Fintype.card (V i) : ℝ) := by
      rw [stationaryWeight_def]
      exact div_le_div_of_nonneg_right (bipartiteFactor_le_two (G i)) hN_pos.le
    calc
      (m : ℝ) * stationaryWeight (G i) ^ 2 / returnProb (G i) (o i) m
          ≤ (m : ℝ) * stationaryWeight (G i) := h1.trans_eq h2
      _ ≤ (m : ℝ) * (2 / (Fintype.card (V i) : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)
      _ = 2 * ((m : ℝ) / (Fintype.card (V i) : ℝ)) := by ring
  have hterm2 : stationaryWeight (G i) * rho D ^ L / returnProb (G i) (o i) m ≤
      K * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : stationaryWeight (G i) * rho D ^ L / returnProb (G i) (o i) m ≤
        stationaryWeight (G i) * rho D ^ L / stationaryWeight (G i) :=
      div_le_div_of_nonneg_left (mul_nonneg hs_pos.le (pow_nonneg (rho_pos hD).le L)) hs_pos hs_le
    have h2 : stationaryWeight (G i) * rho D ^ L / stationaryWeight (G i) = rho D ^ L := by
      field_simp [hs_pos.ne']
    exact (h1.trans_eq h2).trans (hK_bd L hL1)
  have hterm3 : treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) / returnProb (G i) (o i) m ≤
      (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [div_le_iff₀ hum_pos]
    exact (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans_eq (mul_comm _ _)
  have hdiv := div_le_div_of_nonneg_right hraw₁ hum_pos.le
  rw [mul_div_assoc, add_div, add_div] at hdiv
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMK : K + 1 ≤ M := le_max_right _ _
  have hL_nn : 0 ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hmN_nn : 0 ≤ (m : ℝ) / (Fintype.card (V i) : ℝ) := by positivity
  have hsum_terms :
      (m : ℝ) * stationaryWeight (G i) ^ 2 / returnProb (G i) (o i) m +
        stationaryWeight (G i) * rho D ^ L / returnProb (G i) (o i) m +
        treeReturnProb D m * (L : ℝ) ^ (-(1 / 2 : ℝ)) / returnProb (G i) (o i) m ≤
          M * ((L : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) / (Fintype.card (V i) : ℝ)) := by
    have ha : (K + 1) * (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M * (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hMK hL_nn
    have hb : 2 * ((m : ℝ) / (Fintype.card (V i) : ℝ)) ≤
        M * ((m : ℝ) / (Fintype.card (V i) : ℝ)) :=
      mul_le_mul_of_nonneg_right hM2 hmN_nn
    linarith
  have hC1M : C₁ * M ≤ C := le_max_right _ _
  calc
    (∑ r ∈ Finset.Icc L (m - L), returnProb (G i) (o i) r * returnProb (G i) (o i) (m - r)) /
        returnProb (G i) (o i) m
        ≤ C₁ * (M * ((L : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) / (Fintype.card (V i) : ℝ))) :=
            hdiv.trans (mul_le_mul_of_nonneg_left hsum_terms hC₁_pos.le)
    _ = (C₁ * M) * ((L : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) / (Fintype.card (V i) : ℝ)) := by ring
    _ ≤ C * ((L : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) / (Fintype.card (V i) : ℝ)) :=
            mul_le_mul_of_nonneg_right hC1M (add_nonneg hL_nn hmN_nn)

end IntermediateBounds

/-! ### 3. Rooted Closed Walks, Cyclic Shift Invariance, and Pair Probabilities -/

section CyclicShiftAndPair

/-- A vertex-rooted closed walk of length `m` on `G`: a choice of root `v : V` paired with a
closed walk `WalkOfLength G v v m`. -/
abbrev RootedClosedWalk {V : Type*} (G : SimpleGraph V) (m : ℕ) : Type _ :=
  Σ v : V, WalkOfLength G v v m

/-- Definitional expansion of `RootedClosedWalk`. -/
theorem RootedClosedWalk_def {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    RootedClosedWalk G m = (Σ v : V, WalkOfLength G v v m) := rfl

/-- Construct a `RootedClosedWalk G m` from a root `v` and `w : WalkOfLength G v v m`. -/
def RootedClosedWalk.mk {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : V)
    (w : WalkOfLength G v v m) : RootedClosedWalk G m := ⟨v, w⟩

/-- On a vertex-transitive finite graph, every root `v` has the same number of closed walks of
length `m`, equal to `bridgeCount G o m`. -/
theorem walkCount_self_eq_bridgeCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (hvt : G.IsVertexTransitive) (o v : V) (m : ℕ) :
    walkCount G v v m = bridgeCount G o m := by
  have hret := returnProb_eq_of_isVertexTransitive hvt v o m
  rw [returnProb_eq_walkCount_div hreg hD v m, returnProb_eq_walkCount_div hreg hD o m,
    ← bridgeCount_def] at hret
  have hDm : (D : ℝ) ^ m ≠ 0 := by positivity
  have hcast : (walkCount G v v m : ℝ) = (bridgeCount G o m : ℝ) := by
    field_simp [hDm] at hret
    exact hret
  exact Nat.cast_injective hcast

/-- Total cardinality of `RootedClosedWalk G m` on a vertex-transitive finite $D$-regular graph:
`|RootedClosedWalk G m| = |V| * bridgeCount G o m`. -/
theorem card_rootedClosedWalk {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (hvt : G.IsVertexTransitive)
    (o : V) (m : ℕ) :
    Fintype.card (RootedClosedWalk G m) = Fintype.card V * bridgeCount G o m := by
  rw [Fintype.card_sigma]
  calc
    ∑ v : V, Fintype.card (WalkOfLength G v v m) = ∑ _v : V, bridgeCount G o m :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [← walkCount_def]
        exact walkCount_self_eq_bridgeCount hreg hD hvt o v m
    _ = Fintype.card V * bridgeCount G o m := by simp

private lemma walk_getVert_eq_root_of_closed {V : Type*} {G : SimpleGraph V} {v : V} {m : ℕ}
    (w : WalkOfLength G v v m) : w.val.getVert m = v :=
  (congrArg w.val.getVert w.length_val.symm).trans w.val.getVert_length

private lemma walk_drop_append_take_length {V : Type*} {G : SimpleGraph V} {v : V} {m : ℕ}
    (w : WalkOfLength G v v m) (k : ℕ) (hk : k < m) :
    ((w.val.drop k).append (w.val.take k)).length = m := by
  have hk' : k ≤ w.val.length := by rw [w.length_val]; exact hk.le
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.drop_length,
    SimpleGraph.Walk.take_length, Nat.min_eq_left hk', w.length_val]
  omega

/-- Cyclic shift of a rooted closed walk `w` of length `m` by `s` steps: if `m = 0`, returns `w`;
otherwise rotates `w.2` by `k = s % m` so the new walk starts and ends at `w.2.val.getVert k`. -/
def cyclicShiftWalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (w : RootedClosedWalk G m)
    (s : ℕ) : RootedClosedWalk G m :=
  if hm : m = 0 then w
  else
    let k := s % m
    ⟨w.2.val.getVert k,
      WalkOfLength.mk ((w.2.val.drop k).append (w.2.val.take k))
        (walk_drop_append_take_length w.2 k (Nat.mod_lt s (Nat.pos_of_ne_zero hm)))⟩

private lemma cyclicShiftWalk_of_pos {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (s : ℕ) (hm : 0 < m) :
    cyclicShiftWalk w s = ⟨w.2.val.getVert (s % m),
      WalkOfLength.mk ((w.2.val.drop (s % m)).append (w.2.val.take (s % m)))
        (walk_drop_append_take_length w.2 (s % m) (Nat.mod_lt s hm))⟩ := by
  dsimp only [cyclicShiftWalk]
  split_ifs with h0
  · exact False.elim (hm.ne' h0)
  · rfl

/-- At any index `j < m` (with `0 < m`), the `j`-th vertex of `cyclicShiftWalk w s` is
`w.2.val.getVert ((s + j) % m)`. -/
theorem getVert_cyclicShiftWalk_of_lt {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (s : ℕ) {j : ℕ} (hj : j < m) :
    (cyclicShiftWalk w s).2.val.getVert j = w.2.val.getVert ((s + j) % m) := by
  have hm_pos : 0 < m := by omega
  rw [cyclicShiftWalk_of_pos w s hm_pos]
  set k := s % m
  have hk_lt : k < m := Nat.mod_lt s hm_pos
  have hdrop_len : (w.2.val.drop k).length = m - k := by
    rw [SimpleGraph.Walk.drop_length, w.2.length_val]
  rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_append, hdrop_len]
  by_cases hj_lt : j < m - k
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj_lt)), SimpleGraph.Walk.drop_getVert]
    congr 1
    have hsum : k + j < m := by omega
    rw [← Nat.mod_eq_of_lt hsum, Nat.mod_add_mod]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj_lt h)), SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right (show j - (m - k) ≤ k by omega)]
    congr 1
    have hmod : (s + j) % m = k + j - m := by
      have hlt : k + j - m < m := by omega
      have hcong : (s + j) % m = (k + j) % m := (Nat.mod_add_mod s m j).symm
      rw [hcong, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
    rw [hmod]
    omega

/-- For any `j : ℕ` (with `0 < m`), `(cyclicShiftWalk w s).2.val.getVert (j % m)` equals
`w.2.val.getVert ((s + j) % m)`. -/
theorem getVert_cyclicShiftWalk_mod {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (s j : ℕ) (hm : 0 < m) :
    (cyclicShiftWalk w s).2.val.getVert (j % m) = w.2.val.getVert ((s + j) % m) := by
  rw [getVert_cyclicShiftWalk_of_lt w s (Nat.mod_lt j hm), Nat.add_mod_mod]

/-- For `0 < m`, the root vertex of `cyclicShiftWalk w s` is `w.2.val.getVert (s % m)`. -/
theorem root_cyclicShiftWalk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (s : ℕ) (hm : 0 < m) :
    (cyclicShiftWalk w s).1 = w.2.val.getVert (s % m) := by
  dsimp only [cyclicShiftWalk]
  split_ifs with h0
  · exact False.elim (hm.ne' h0)
  · rfl

/-- At `j = m` (when `0 < m`), `(cyclicShiftWalk w s).2.val.getVert m = w.2.val.getVert (s % m)`. -/
theorem getVert_cyclicShiftWalk_length {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (s : ℕ) (hm : 0 < m) :
    (cyclicShiftWalk w s).2.val.getVert m = w.2.val.getVert (s % m) := by
  rw [walk_getVert_eq_root_of_closed, root_cyclicShiftWalk w s hm]

/-- Extensionality for `RootedClosedWalk G m` via the root and vertices at times `j < m`. -/
theorem rootedClosedWalk_ext_getVert {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {w₁ w₂ : RootedClosedWalk G m} (hroot : w₁.1 = w₂.1)
    (hvert : ∀ j < m, w₁.2.val.getVert j = w₂.2.val.getVert j) : w₁ = w₂ := by
  obtain ⟨v₁, p₁⟩ := w₁
  obtain ⟨v₂, p₂⟩ := w₂
  dsimp only at hroot hvert
  subst hroot
  refine Sigma.ext rfl (heq_of_eq (WalkOfLength.ext ?_))
  refine SimpleGraph.Walk.ext_getVert_le_length (p₁.length_val.trans p₂.length_val.symm)
    fun k hk ↦ ?_
  rw [p₁.length_val] at hk
  rcases lt_or_eq_of_le hk with hk_lt | rfl
  · exact hvert k hk_lt
  · exact (walk_getVert_eq_root_of_closed p₁).trans (walk_getVert_eq_root_of_closed p₂).symm

/-- Cyclic shift by `0` steps is the identity on `RootedClosedWalk G m`. -/
@[simp, grind =]
theorem cyclicShiftWalk_zero {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) : cyclicShiftWalk w 0 = w := by
  by_cases hm : m = 0
  · simp [cyclicShiftWalk, hm]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    refine rootedClosedWalk_ext_getVert ?_ ?_
    · rw [root_cyclicShiftWalk _ _ hm_pos, Nat.zero_mod, w.2.val.getVert_zero]
    · intro j hj
      rw [getVert_cyclicShiftWalk_of_lt _ 0 hj, zero_add, Nat.mod_eq_of_lt hj]

/-- Cyclic shift is additive in the shift amount:
`cyclicShiftWalk (cyclicShiftWalk w s) t = cyclicShiftWalk w (s + t)`. -/
theorem cyclicShiftWalk_add {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (s t : ℕ) :
    cyclicShiftWalk (cyclicShiftWalk w s) t = cyclicShiftWalk w (s + t) := by
  by_cases hm : m = 0
  · simp [cyclicShiftWalk, hm]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    refine rootedClosedWalk_ext_getVert ?_ ?_
    · rw [root_cyclicShiftWalk (cyclicShiftWalk w s) t hm_pos,
        root_cyclicShiftWalk w (s + t) hm_pos,
        getVert_cyclicShiftWalk_of_lt w s (Nat.mod_lt t hm_pos), Nat.add_mod_mod]
    · intro j hj
      rw [getVert_cyclicShiftWalk_of_lt (cyclicShiftWalk w s) t hj,
        getVert_cyclicShiftWalk_mod w s (t + j) hm_pos,
        getVert_cyclicShiftWalk_of_lt w (s + t) hj, Nat.add_assoc]

/-- Reducing the cyclic shift index modulo `m` leaves `cyclicShiftWalk` unchanged for `0 < m`. -/
theorem cyclicShiftWalk_mod {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (w : RootedClosedWalk G m) (s : ℕ) (hm : 0 < m) :
    cyclicShiftWalk w (s % m) = cyclicShiftWalk w s := by
  refine rootedClosedWalk_ext_getVert ?_ ?_
  · rw [root_cyclicShiftWalk _ _ hm, root_cyclicShiftWalk _ _ hm, Nat.mod_mod]
  · intro j hj
    rw [getVert_cyclicShiftWalk_of_lt _ _ hj, getVert_cyclicShiftWalk_of_lt _ _ hj,
      Nat.mod_add_mod]

/-- Bijection `cyclicShiftWalkEquiv G m s` on `RootedClosedWalk G m` induced by cyclic shift by
`s` steps. -/
def cyclicShiftWalkEquiv {V : Type*} (G : SimpleGraph V) (m s : ℕ) :
    RootedClosedWalk G m ≃ RootedClosedWalk G m where
  toFun w := cyclicShiftWalk w s
  invFun w := if m = 0 then w else cyclicShiftWalk w (m - s % m)
  left_inv w := by
    dsimp only
    by_cases hm : m = 0
    · simp [hm, cyclicShiftWalk]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hite : (if m = 0 then cyclicShiftWalk w s else
          cyclicShiftWalk (cyclicShiftWalk w s) (m - s % m)) =
          cyclicShiftWalk (cyclicShiftWalk w s) (m - s % m) :=
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h))
      rw [hite, cyclicShiftWalk_add, ← cyclicShiftWalk_mod w (s + (m - s % m)) hm_pos]
      have hdiv : (s + (m - s % m)) % m = 0 := by
        have hmod_lt : s % m < m := Nat.mod_lt s hm_pos
        rcases eq_or_ne (s % m) 0 with h0 | hpos
        · simp [h0]
        · have hlt : m - s % m < m := Nat.sub_lt hm_pos (Nat.pos_of_ne_zero hpos)
          rw [Nat.add_mod, Nat.mod_eq_of_lt hlt,
            show s % m + (m - s % m) = m by omega, Nat.mod_self]
      rw [hdiv, cyclicShiftWalk_zero]
  right_inv w := by
    dsimp only
    by_cases hm : m = 0
    · simp [hm, cyclicShiftWalk]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hite : (if m = 0 then w else cyclicShiftWalk w (m - s % m)) =
          cyclicShiftWalk w (m - s % m) :=
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h))
      rw [hite, cyclicShiftWalk_add, ← cyclicShiftWalk_mod w ((m - s % m) + s) hm_pos]
      have hdiv : (m - s % m + s) % m = 0 := by
        rw [add_comm]
        have hmod_lt : s % m < m := Nat.mod_lt s hm_pos
        rcases eq_or_ne (s % m) 0 with h0 | hpos
        · simp [h0]
        · have hlt : m - s % m < m := Nat.sub_lt hm_pos (Nat.pos_of_ne_zero hpos)
          rw [Nat.add_mod, Nat.mod_eq_of_lt hlt,
            show s % m + (m - s % m) = m by omega, Nat.mod_self]
      rw [hdiv, cyclicShiftWalk_zero]

/-- Application of `cyclicShiftWalkEquiv G m s`. -/
@[simp, grind =]
theorem cyclicShiftWalkEquiv_apply {V : Type*} (G : SimpleGraph V) (m s : ℕ)
    (w : RootedClosedWalk G m) :
    cyclicShiftWalkEquiv G m s w = cyclicShiftWalk w s := by
  unfold cyclicShiftWalkEquiv; rfl

/-- Vertex-transitive graph-automorphism invariance of bridge expectations: if
`F : RootedClosedWalk G m → ℝ` is invariant under automorphisms of `G`, then its bridge expectation
based at `o` equals its uniform average over `RootedClosedWalk G m`. -/
theorem bridgeExpect_eq_rootedClosedWalk {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (hvt : G.IsVertexTransitive) (o : V) (m : ℕ) (F : RootedClosedWalk G m → ℝ)
    (hF : ∀ (φ : G ≃g G) (w : RootedClosedWalk G m),
      F ⟨φ w.1, WalkOfLength.mk (w.2.val.map φ.toHom) (by simp)⟩ = F w) :
    bridgeExpect G o m (fun w ↦ F ⟨o, w⟩) =
      (∑ w : RootedClosedWalk G m, F w) / (Fintype.card (RootedClosedWalk G m) : ℝ) := by
  have hv_eq : ∀ v : V, ∑ w : WalkOfLength G v v m, F ⟨v, w⟩ =
      ∑ w : WalkOfLength G o o m, F ⟨o, w⟩ := by
    intro v
    obtain ⟨φ, hφ⟩ := hvt o v
    let e : WalkOfLength G o o m ≃ WalkOfLength G v v m :=
      { toFun := fun w ↦ WalkOfLength.mk ((w.val.map φ.toHom).copy hφ hφ) (by simp)
        invFun := fun w ↦ WalkOfLength.mk
          ((w.val.map φ.symm.toHom).copy
            (by rw [← hφ]; exact φ.symm_apply_apply o)
            (by rw [← hφ]; exact φ.symm_apply_apply o)) (by simp)
        left_inv := fun w ↦ by
          ext1
          refine SimpleGraph.Walk.ext_getVert_le_length
            ((WalkOfLength.length_val _).trans w.length_val.symm) fun k _ ↦ ?_
          rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map,
            WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
          exact φ.symm_apply_apply _
        right_inv := fun w ↦ by
          ext1
          refine SimpleGraph.Walk.ext_getVert_le_length
            ((WalkOfLength.length_val _).trans w.length_val.symm) fun k _ ↦ ?_
          rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map,
            WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
          exact φ.apply_symm_apply _ }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have h1 : (⟨v, e w⟩ : RootedClosedWalk G m) =
        ⟨φ o, WalkOfLength.mk (w.val.map φ.toHom) (by simp)⟩ := by
      refine rootedClosedWalk_ext_getVert hφ.symm fun j _ ↦ ?_
      simp [e]
    rw [h1]
    exact hF φ ⟨o, w⟩
  have hsum : ∑ w : RootedClosedWalk G m, F w =
      (Fintype.card V : ℝ) * ∑ w : WalkOfLength G o o m, F ⟨o, w⟩ := by
    rw [Fintype.sum_sigma]
    simp_rw [hv_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, card_rootedClosedWalk hreg hD hvt o m, Nat.cast_mul, bridgeExpect_def]
  by_cases hV : (Fintype.card V : ℝ) = 0
  · have hVc : Fintype.card V = 0 := Nat.cast_eq_zero.mp hV
    have hbc : Fintype.card (WalkOfLength G o o m) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun _ ↦ by
        have := Fintype.card_pos_iff.mpr ⟨o⟩; omega⟩
    simp [hVc, hbc, bridgeCount_def, walkCount_def]
  · rw [mul_div_mul_left _ _ hV, bridgeCount_def, walkCount_def]

/-- Automorphism-invariant bridge probability equals the uniform probability over
`RootedClosedWalk G m`. -/
theorem bridgeProb_eq_rootedClosedWalk {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (hvt : G.IsVertexTransitive) (o : V) (m : ℕ) (P : RootedClosedWalk G m → Prop)
    [DecidablePred P]
    (hP : ∀ (φ : G ≃g G) (w : RootedClosedWalk G m),
      P ⟨φ w.1, WalkOfLength.mk (w.2.val.map φ.toHom) (by simp)⟩ ↔ P w) :
    bridgeProb G o m {w | P ⟨o, w⟩} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (RootedClosedWalk G m) : ℝ) := by
  classical
  have h1 : bridgeProb G o m {w | P ⟨o, w⟩} =
      bridgeExpect G o m (fun w ↦ if P ⟨o, w⟩ then (1 : ℝ) else 0) := by
    rw [bridgeProb_def, bridgeExpect_def]
    congr 1
    rw [Finset.sum_boole]
    rfl
  have h2 := bridgeExpect_eq_rootedClosedWalk hreg hD hvt o m
    (fun w ↦ if P w then (1 : ℝ) else 0) fun φ w ↦ by
      simp [hP φ w]
  rw [h1, h2]
  congr 1
  rw [Finset.sum_boole]

private lemma walk_take_append_getVert {V : Type*} {G : SimpleGraph V} {u x v : V}
    {r s : ℕ} (p₁ : WalkOfLength G u x r) (p₂ : WalkOfLength G x v s) {k : ℕ} (hk : k ≤ r) :
    (p₁.val.append p₂.val).getVert k = p₁.val.getVert k := by
  rw [SimpleGraph.Walk.getVert_append', ite_eq_left_iff.mpr]
  intro hgt
  exfalso
  rw [p₁.length_val] at hgt
  exact hgt hk

private lemma walk_drop_append_getVert {V : Type*} {G : SimpleGraph V} {u x v : V}
    {r s : ℕ} (p₁ : WalkOfLength G u x r) (p₂ : WalkOfLength G x v s) (k : ℕ) :
    (p₁.val.append p₂.val).getVert (r + k) = p₂.val.getVert k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [add_zero, SimpleGraph.Walk.getVert_append', ite_eq_left_iff.mpr (by
      intro hlt; rw [p₁.length_val] at hlt; exact False.elim (hlt le_rfl))]
    have hlen : p₁.val.length = r := p₁.length_val
    calc
      p₁.val.getVert r = p₁.val.getVert p₁.val.length := congrArg p₁.val.getVert hlen.symm
      _ = x := p₁.val.getVert_length
      _ = p₂.val.getVert 0 := p₂.val.getVert_zero.symm
  · rw [SimpleGraph.Walk.getVert_append', ite_eq_right_iff.mpr (by
      intro hle; rw [p₁.length_val] at hle; omega), p₁.length_val, Nat.add_sub_cancel_left]

/-- Splitting walks of length `m` at step `r ≤ m` into an initial `r`-walk to `x` and a
terminal `(m - r)`-walk from `x`:
`walkCount G u v m = ∑ x : V, walkCount G u x r * walkCount G x v (m - r)`. -/
theorem walkCount_eq_sum_mul {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) {m r : ℕ}
    (hr : r ≤ m) :
    walkCount G u v m = ∑ x : V, walkCount G u x r * walkCount G x v (m - r) := by
  classical
  rw [walkCount_def]
  simp_rw [walkCount_def, ← Fintype.card_prod]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun w ↦
        ⟨w.val.getVert r,
          ⟨WalkOfLength.mk (w.val.take r)
              (by rw [SimpleGraph.Walk.take_length, w.length_val, Nat.min_eq_left hr]),
           WalkOfLength.mk (w.val.drop r)
              (by rw [SimpleGraph.Walk.drop_length, w.length_val])⟩⟩
      invFun := fun ⟨_, p₁, p₂⟩ ↦
        WalkOfLength.mk (p₁.val.append p₂.val)
          (by rw [SimpleGraph.Walk.length_append, p₁.length_val, p₂.length_val]; omega)
      left_inv := fun w ↦ by
        ext1
        exact SimpleGraph.Walk.append_take_drop_eq w.val r
      right_inv := fun ⟨x, p₁, p₂⟩ ↦ by
        have hx : (p₁.val.append p₂.val).getVert r = x := by
          simpa using walk_drop_append_getVert p₁ p₂ 0
        have hlen₁ : ((p₁.val.append p₂.val).take r).length = r := by
          rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.length_append, p₁.length_val,
            p₂.length_val]
          omega
        have hlen₂ : ((p₁.val.append p₂.val).drop r).length = m - r := by
          rw [SimpleGraph.Walk.drop_length, SimpleGraph.Walk.length_append, p₁.length_val,
            p₂.length_val]
          omega
        let q₁ : WalkOfLength G u ((p₁.val.append p₂.val).getVert r) r :=
          WalkOfLength.mk ((p₁.val.append p₂.val).take r) hlen₁
        let q₂ : WalkOfLength G ((p₁.val.append p₂.val).getVert r) v (m - r) :=
          WalkOfLength.mk ((p₁.val.append p₂.val).drop r) hlen₂
        have heq_rec : ∀ (y : V) (hy : y = x) (a₁ : WalkOfLength G u y r)
            (a₂ : WalkOfLength G y v (m - r)),
            a₁.val = p₁.val.copy rfl hy.symm →
            a₂.val = p₂.val.copy hy.symm rfl →
            (⟨y, (a₁, a₂)⟩ : Σ z : V, WalkOfLength G u z r × WalkOfLength G z v (m - r)) =
              ⟨x, (p₁, p₂)⟩ := by
          intro y hy a₁ a₂ ha₁ ha₂
          subst hy
          refine Sigma.ext rfl (heq_of_eq (Prod.ext (WalkOfLength.ext ha₁) (WalkOfLength.ext ha₂)))
        refine heq_rec ((p₁.val.append p₂.val).getVert r) hx q₁ q₂ ?_ ?_
        · refine SimpleGraph.Walk.ext_getVert_le_length
            ((WalkOfLength.length_val _).trans (by simp [p₁.length_val])) fun k hk ↦ ?_
          rw [q₁.length_val] at hk
          rw [SimpleGraph.Walk.getVert_copy]
          change ((p₁.val.append p₂.val).take r).getVert k = p₁.val.getVert k
          rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hk]
          exact walk_take_append_getVert p₁ p₂ hk
        · refine SimpleGraph.Walk.ext_getVert_le_length
            ((WalkOfLength.length_val _).trans (by simp [p₂.length_val])) fun k _ ↦ ?_
          rw [SimpleGraph.Walk.getVert_copy]
          change ((p₁.val.append p₂.val).drop r).getVert k = p₂.val.getVert k
          rw [SimpleGraph.Walk.drop_getVert]
          exact walk_drop_append_getVert p₁ p₂ k }

/-- Pair return equality in cyclic coordinates (`\label{eq:pair}`, cyclic form): for any finite
$D$-regular vertex-transitive graph with $1 \le D$ and even $m > 0$, and any $i \in \mathbb{N}$
and $1 \le r < m$,
$\mathbb{P}^{\mathrm{br}}_{N,m}(X_{i \bmod m} = X_{(i + r) \bmod m}) = u_N(r) u_N(m - r) / u_N(m)$.
-/
theorem bridgeProb_getVert_mod_eq_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (hvt : G.IsVertexTransitive) (o : V) {m : ℕ} (hm_even : Even m) (hm_pos : 0 < m)
    (i : ℕ) {r : ℕ} (_hr1 : 1 ≤ r) (hrm : r < m) :
    bridgeProb G o m {w | w.val.getVert (i % m) = w.val.getVert ((i + r) % m)} =
      returnProb G o r * returnProb G o (m - r) / returnProb G o m := by
  classical
  let P : RootedClosedWalk G m → Prop := fun w ↦
    w.2.val.getVert (i % m) = w.2.val.getVert ((i + r) % m)
  let Q : RootedClosedWalk G m → Prop := fun w ↦ w.2.val.getVert r = w.1
  have hP_inv : ∀ (φ : G ≃g G) (w : RootedClosedWalk G m),
      P ⟨φ w.1, WalkOfLength.mk (w.2.val.map φ.toHom) (by simp)⟩ ↔ P w := by
    intro φ w
    dsimp only [P]
    simp [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_map, φ.injective.eq_iff]
  have hQ_inv : ∀ (φ : G ≃g G) (w : RootedClosedWalk G m),
      Q ⟨φ w.1, WalkOfLength.mk (w.2.val.map φ.toHom) (by simp)⟩ ↔ Q w := by
    intro φ w
    dsimp only [Q]
    simp [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_map, φ.injective.eq_iff]
  have hPQ : ∀ w : RootedClosedWalk G m, P w ↔ Q (cyclicShiftWalkEquiv G m i w) := by
    intro w
    dsimp only [P, Q]
    rw [cyclicShiftWalkEquiv_apply, getVert_cyclicShiftWalk_of_lt w i hrm,
      root_cyclicShiftWalk w i hm_pos]
    exact eq_comm
  have hcard_eq : (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    refine Finset.card_bij (fun w _ ↦ cyclicShiftWalkEquiv G m i w)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ w).mp (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ (cyclicShiftWalkEquiv G m i).injective h)
      (fun w hw ↦ ⟨(cyclicShiftWalkEquiv G m i).symm w, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hPQ _).mpr (by
          rw [(cyclicShiftWalkEquiv G m i).apply_symm_apply]
          exact (Finset.mem_filter.mp hw).2)⟩,
        (cyclicShiftWalkEquiv G m i).apply_symm_apply w⟩)
  have hbP := bridgeProb_eq_rootedClosedWalk hreg hD hvt o m P hP_inv
  have hbQ := bridgeProb_eq_rootedClosedWalk hreg hD hvt o m Q hQ_inv
  have hprob_eq : bridgeProb G o m {w | w.val.getVert (i % m) = w.val.getVert ((i + r) % m)} =
      bridgeProb G o m {w | w.val.getVert r = o} := by
    change bridgeProb G o m {w | P ⟨o, w⟩} = bridgeProb G o m {w | Q ⟨o, w⟩}
    rw [hbP, hbQ, hcard_eq]
  rw [hprob_eq]
  have hret_pos : 0 < returnProb G o m := returnProb_pos_of_even hreg hD o hm_even
  rw [bridgeProb_eq_div_returnProb hreg hD o m hret_pos.ne']
  congr 1
  let toProd : {w : WalkOfLength G o o m // w.val.getVert r = o} →
      WalkOfLength G o o r × WalkOfLength G o o (m - r) := fun ⟨w, hwr⟩ ↦
    (WalkOfLength.mk ((w.val.take r).copy rfl hwr)
        (by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, w.length_val,
          Nat.min_eq_left hrm.le]),
     WalkOfLength.mk ((w.val.drop r).copy hwr rfl)
        (by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, w.length_val]))
  let ofProd : WalkOfLength G o o r × WalkOfLength G o o (m - r) →
      {w : WalkOfLength G o o m // w.val.getVert r = o} := fun ⟨p₁, p₂⟩ ↦
    ⟨WalkOfLength.mk (p₁.val.append p₂.val)
        (by rw [SimpleGraph.Walk.length_append, p₁.length_val, p₂.length_val]; omega),
      by simpa using walk_drop_append_getVert p₁ p₂ 0⟩
  have hsplit_card :
      (Finset.univ.filter (· ∈ ({w : WalkOfLength G o o m | w.val.getVert r = o}))).card =
        walkCount G o o r * walkCount G o o (m - r) := by
    rw [← Fintype.card_coe, walkCount_def, walkCount_def, ← Fintype.card_prod]
    refine Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ toProd ⟨w, (Finset.mem_filter.mp hw).2⟩
        invFun := fun p ↦ ⟨(ofProd p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ofProd p).2⟩⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          apply Subtype.ext; ext1
          refine SimpleGraph.Walk.ext_getVert_le_length
            ((WalkOfLength.length_val _).trans w.length_val.symm) fun k hk ↦ ?_
          rw [WalkOfLength.length_val] at hk
          dsimp only [toProd, ofProd]
          rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_append', WalkOfLength.val_mk,
            WalkOfLength.val_mk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
            w.length_val, Nat.min_eq_left hrm.le]
          by_cases hkr : k ≤ r
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkr)), SimpleGraph.Walk.getVert_copy,
              SimpleGraph.Walk.take_getVert, Nat.min_eq_right hkr]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkr h)), SimpleGraph.Walk.getVert_copy,
              SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' (by omega)]
        right_inv := fun ⟨p₁, p₂⟩ ↦ by
          ext1
          · ext1
            refine SimpleGraph.Walk.ext_getVert_le_length
              ((WalkOfLength.length_val _).trans p₁.length_val.symm) fun k hk ↦ ?_
            rw [WalkOfLength.length_val] at hk
            dsimp only [toProd, ofProd]
            rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
              Nat.min_eq_right hk, WalkOfLength.val_mk]
            exact walk_take_append_getVert p₁ p₂ hk
          · ext1
            refine SimpleGraph.Walk.ext_getVert_le_length
              ((WalkOfLength.length_val _).trans p₂.length_val.symm) fun k _ ↦ ?_
            dsimp only [toProd, ofProd]
            rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert,
              WalkOfLength.val_mk]
            exact walk_drop_append_getVert p₁ p₂ k }
  rw [hsplit_card, Nat.cast_mul, returnProb_eq_walkCount_div hreg hD o r,
    returnProb_eq_walkCount_div hreg hD o (m - r)]
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hpow : (D : ℝ) ^ r * (D : ℝ) ^ (m - r) = (D : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hrm.le]
  rw [div_mul_div_comm, hpow]

/-- Equal-vertex pair probability (`\label{eq:pair}`, linear form): for $0 \le i < j < m$ with
$r = j - i$,
$\mathbb{P}^{\mathrm{br}}_{N,m}(X_i = X_j) = u_N(r) u_N(m - r) / u_N(m)$. -/
theorem bridgeProb_getVert_eq_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (hvt : G.IsVertexTransitive) (o : V) {m : ℕ} (hm_even : Even m) {i j : ℕ}
    (hij : i < j) (hjm : j < m) :
    bridgeProb G o m {w | w.val.getVert i = w.val.getVert j} =
      returnProb G o (j - i) * returnProb G o (m - (j - i)) / returnProb G o m := by
  have hm_pos : 0 < m := by omega
  have hr1 : 1 ≤ j - i := by omega
  have hrm : j - i < m := by omega
  have heq :
      {w : WalkOfLength G o o m | w.val.getVert i = w.val.getVert j} =
        {w : WalkOfLength G o o m |
          w.val.getVert (i % m) = w.val.getVert ((i + (j - i)) % m)} := by
    ext w
    rw [Nat.mod_eq_of_lt (hij.trans hjm), show i + (j - i) = j by omega, Nat.mod_eq_of_lt hjm]
  rw [heq]
  exact bridgeProb_getVert_mod_eq_pair hreg hD hvt o hm_even hm_pos i hr1 hrm

end CyclicShiftAndPair

end Papers.arxiv_2609_35213
