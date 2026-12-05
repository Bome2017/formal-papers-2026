module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14792.DegreesMaxPoisson
public import Papers.arxiv_2607_14792.DegreesLp
public import Mathlib.Probability.Distributions.Geometric

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Intermediate Outdegree Laws and Geometric/Poisson Specializations

Formalizes the immediate corollaries stated after Theorem 1.2 in Section 1 of
`arXiv:2607.14792v1` (`main.tex` lines 73–95):

1. **Intermediate outdegrees $i \in [\![3, d]\!]$ in the critical regime**
   $k_n / n^{(d-1)/d} \to c > 0$:
   - `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_treeDegMax_le_succ`:
     $\mathbb{P}(\Delta^+(T_n^{k_n}) \le d + 1) \to 1$.
   - `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_intermediate_treePhi_eLpNorm` and
     `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_intermediate_treePhi_Lp`:
     for every $i \in [\![3, d]\!]$ and every $p \ge 1$,
     $\phi_i(T_n^{k_n}) / n^{1 - (i-1)/d} \to_{L^p} c^{i-1} \mu(1)^{i-2} \mu(i) / \mu(2)^{i-1}$.
2. **Geometric offspring distribution** $\mu = \mathrm{Geom}(p_0)$ ($p_0 \in (0, 1)$, uniform plane
   trees): Poisson limit $\mathrm{Poi}(c^d)$ and $L^p$ limit $1$.
3. **Poisson offspring distribution** $\mu = \mathrm{Poi}(\lambda)$ ($\lambda > 0$, uniform Cayley
   trees): Poisson limit $\mathrm{Poi}(2^d c^d / (d+1)!)$ and $L^p$ limit $2^d / (d+1)!$.

## Main declarations

- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_treeDegMax_le_succ`
- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_intermediate_treePhi_eLpNorm`
- `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_intermediate_treePhi_Lp`
- `Papers.arxiv_2607_14792.sublinearLeafRegime_geometricMeasure`,
  `Papers.arxiv_2607_14792.hasPosBinaryOffspring_geometricMeasure`,
  `Papers.arxiv_2607_14792.geometricMeasure_ratio_eq_one`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_geometric_poisson_pmf`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_geometric_poisson`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_geometric_eLpNorm`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_geometric_Lp`
- `Papers.arxiv_2607_14792.sublinearLeafRegime_poissonMeasure`,
  `Papers.arxiv_2607_14792.hasPosBinaryOffspring_poissonMeasure`,
  `Papers.arxiv_2607_14792.poissonMeasure_ratio_eq`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_poisson_poisson_pmf`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_poisson_poisson`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_poisson_eLpNorm`,
  `Papers.arxiv_2607_14792.tendsto_condBGWMeasure_poisson_Lp`

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Section 1, lines 73–95.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Nat

/-! ### 1. Intermediate outdegrees `i ∈ [3, d]` in the critical regime -/

section IntermediateCriticalDegrees

private lemma ae_mem_bgwSizeLeavesEvent (μ : Measure ℕ) (n k : ℕ) :
    ∀ᵐ ω ∂(condBGWMeasure μ n k), ω ∈ bgwSizeLeavesEvent n k := by
  rw [ae_iff, condBGWMeasure_def,
    ProbabilityTheory.cond_apply (measurableSet_bgwSizeLeavesEvent n k)]
  have hinter : bgwSizeLeavesEvent n k ∩ {a | a ∉ bgwSizeLeavesEvent n k} = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, and_not_self]
  rw [hinter, measure_empty, mul_zero]

private lemma integrable_pow_abs_treePhi_sub (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k i : ℕ) (a b p : ℝ) :
    Integrable (fun ω ↦ |a * (treePhi i ω : ℝ) - b| ^ p) (condBGWMeasure μ n k) := by
  have hfin : IsFiniteMeasure (condBGWMeasure μ n k) := by
    refine ⟨?_⟩
    rw [condBGWMeasure_def, ProbabilityTheory.cond_apply (measurableSet_bgwSizeLeavesEvent n k),
      Set.inter_univ]
    by_cases h0 : (bgwMeasure μ) (bgwSizeLeavesEvent n k) = 0
    · rw [h0, mul_zero]; exact ENNReal.zero_lt_top
    · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]; exact ENNReal.one_lt_top
  let B : ℝ := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    (fun m ↦ |a * (m : ℝ) - b| ^ p)
  refine (integrable_const B).mono'
    ((measurable_from_top (f := fun m : ℕ ↦ |a * (m : ℝ) - b| ^ p)).comp
      (measurable_treePhi i)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_bgwSizeLeavesEvent μ n k] with ω hω
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  obtain ⟨hV, hnV, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
  have hle : treePhi i ω ≤ n := by
    rw [treePhi_eq_of_aliveSet i hV htree, ← hnV]; exact Finset.card_filter_le _ _
  have hleB : |a * (treePhi i ω : ℝ) - b| ^ p ≤ B := by
    dsimp only [B]
    exact Finset.le_sup' (fun m : ℕ ↦ |a * (m : ℝ) - b| ^ p)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  have hnn : 0 ≤ |a * (treePhi i ω : ℝ) - b| ^ p := Real.rpow_nonneg (abs_nonneg _) p
  rw [Real.norm_of_nonneg hnn]
  exact hleB

private lemma tendsto_supercritical_intermediate_of_critical {k : ℕ → ℕ} {d i : ℕ}
    (hi3 : 3 ≤ i) (hid : i ≤ d) {c : ℝ} (hc : 0 < c)
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ (i - 1) / (n : ℝ) ^ ((i - 1) - 1)) atTop atTop := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < ((d : ℝ) - ((i : ℝ) - 1)) / (d : ℝ) := by
    have hlt : (i : ℝ) - 1 < (d : ℝ) := by
      have : i - 1 < d := by omega
      have hsub : ((i - 1 : ℕ) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr this
      rwa [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at hsub
    exact div_pos (sub_pos.mpr hlt) hd_pos
  have hc_pow : Tendsto
      (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) ^ (i - 1))
      atTop (𝓝 (c ^ (i - 1))) := hk_crit.pow (i - 1)
  have hn_pow : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (((d : ℝ) - ((i : ℝ) - 1)) / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hprod := hc_pow.pos_mul_atTop (pow_pos hc (i - 1)) hn_pow
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow1 : ((n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) ^ (i - 1) =
      (n : ℝ) ^ ((((i : ℝ) - 1) * ((d : ℝ) - 1)) / (d : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnpos.le,
      Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    congr 1; ring
  have hcast_exp : ((i - 1) - 1 : ℕ) = (i - 2 : ℕ) := rfl
  have hrpow2 : (n : ℝ) ^ ((i - 1) - 1) = (n : ℝ) ^ ((i : ℝ) - 2) := by
    rw [hcast_exp, ← Real.rpow_natCast (n : ℝ) (i - 2), Nat.cast_sub (by omega : 2 ≤ i)]
    norm_num
  have hadd : (n : ℝ) ^ (((d : ℝ) - ((i : ℝ) - 1)) / (d : ℝ)) *
      (n : ℝ) ^ ((i : ℝ) - 2) =
      (n : ℝ) ^ ((((i : ℝ) - 1) * ((d : ℝ) - 1)) / (d : ℝ)) := by
    rw [← Real.rpow_add hnpos]
    congr 1
    field_simp [hd_pos.ne']
    ring
  rw [div_pow, hrpow1, hrpow2, ← hadd]
  have hpos1 : (n : ℝ) ^ (((d : ℝ) - ((i : ℝ) - 1)) / (d : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hnpos _).ne'
  have hpos2 : (n : ℝ) ^ ((i : ℝ) - 2) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
  field_simp [hpos1, hpos2]

/-- **Critical-regime maximum outdegree bound at $d + 1$ (`main.tex` line 73–74)**: when
$k_n / n^{(d-1)/d} \to c$, vertices with outdegree strictly greater than $d + 1$ are absent
with high probability, i.e. $\mathbb{P}(\Delta^+(T_n^{k_n}) \le d + 1) \to 1$. -/
theorem tendsto_condBGWMeasure_treeDegMax_le_succ {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real {ω | treeDegMax ω ≤ d + 1}) atTop (𝓝 1) :=
  tendsto_condBGWMeasure_treeDegMax_le hreg h2 (by omega)
    (tendsto_o_succ_of_critical (by omega) hk_crit)

/-- **Intermediate outdegree $L^p$ convergence, `eLpNorm` form (`main.tex` lines 74–76)**:
when $k_n / n^{(d-1)/d} \to c > 0$ with $d \ge 2$, for every $i \in [\![3, d]\!]$ and every real
$p \ge 1$, the conditioned $L^p$ seminorm of
$\phi_i(T_n^{k_n}) / n^{1 - (i-1)/d} - c^{i-1} \mu(1)^{i-2}\mu(i) / \mu(2)^{i-1}$ converges to
$0$. -/
theorem tendsto_condBGWMeasure_intermediate_treePhi_eLpNorm {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d) {c : ℝ} (hc : 0 < c)
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c))
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ eLpNorm
        (fun ω ↦ (treePhi i ω : ℝ) / (n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)) -
          c ^ (i - 1) * (μ.real {1} ^ (i - 2) * μ.real {i} / μ.real {2} ^ (i - 1)))
        (ENNReal.ofReal p) (condBGWMeasure μ n (k n)))
      atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sup := tendsto_supercritical_intermediate_of_critical hi3 hid hc hk_crit
  have hbase := tendsto_condBGWMeasure_treePhi_eLpNorm hreg h2 (d := i - 1) (by omega) hk_sup hp
  let L' : ℝ := μ.real {1} ^ (i - 2) * μ.real {i} / μ.real {2} ^ (i - 1)
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let s : ℕ → ℝ := fun n ↦ ((k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) ^ (i - 1)
  have hs_tend : Tendsto s atTop (𝓝 (c ^ (i - 1))) := hk_crit.pow (i - 1)
  have hbase' : Tendsto (fun n : ℕ ↦ eLpNorm
      (fun ω ↦ ((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1)) * (treePhi i ω : ℝ) - L')
      q (condBGWMeasure μ n (k n))) atTop (𝓝 0) := by
    simpa only [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] using hbase
  have hterm1 : Tendsto (fun n : ℕ ↦ ‖s n‖ₑ * eLpNorm
      (fun ω ↦ ((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1)) * (treePhi i ω : ℝ) - L')
      q (condBGWMeasure μ n (k n))) atTop (𝓝 0) := by
    have hsn_enorm : Tendsto (fun n ↦ ‖s n‖ₑ) atTop (𝓝 ‖c ^ (i - 1)‖ₑ) :=
      continuous_eNorm.continuousAt.tendsto.comp hs_tend
    simpa only [mul_zero] using
      ENNReal.Tendsto.mul hsn_enorm (Or.inr ENNReal.zero_ne_top) hbase' (Or.inr eNorm_ne_top)
  have hterm2 : Tendsto (fun n : ℕ ↦
      eLpNorm (fun _ : BGWSpace ↦ (s n - c ^ (i - 1)) * L') q (condBGWMeasure μ n (k n)))
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun n ↦ ‖(s n - c ^ (i - 1)) * L'‖ₑ) atTop (𝓝 0) := by
      have hdiff : Tendsto (fun n ↦ (s n - c ^ (i - 1)) * L') atTop (𝓝 0) := by
        simpa only [sub_self, zero_mul] using (hs_tend.sub_const (c ^ (i - 1))).mul_const L'
      simpa only [Function.comp_def, eNorm_zero] using
        continuous_eNorm.continuousAt.tendsto.comp hdiff
    refine hzero.congr' ?_
    filter_upwards [eventually_condBGWMeasure_isProbabilityMeasure hreg h2] with n hprob
    have _ : IsProbabilityMeasure (condBGWMeasure μ n (k n)) := hprob
    have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [eLpNorm_const' _ hq0 ENNReal.ofReal_ne_top, measure_univ, ENNReal.one_rpow, mul_one]
  have hsum_tend : Tendsto (fun n ↦
      ‖s n‖ₑ * eLpNorm
        (fun ω ↦ ((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1)) * (treePhi i ω : ℝ) - L')
        q (condBGWMeasure μ n (k n)) +
      eLpNorm (fun _ : BGWSpace ↦ (s n - c ^ (i - 1)) * L') q (condBGWMeasure μ n (k n)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hreg.eventually_one_le_k] with n hn1 hk1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hkpos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
  have hq1 : 1 ≤ q := by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let f₁ : BGWSpace → ℝ := fun ω ↦
    s n * (((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1)) * (treePhi i ω : ℝ) - L')
  let f₂ : BGWSpace → ℝ := fun _ ↦ (s n - c ^ (i - 1)) * L'
  have hsplit : (fun ω ↦ (treePhi i ω : ℝ) / (n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)) -
      c ^ (i - 1) * L') = f₁ + f₂ := by
    ext ω
    simp only [Pi.add_apply, f₁, f₂]
    have hcoeff : s n * ((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1)) =
        ((n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)))⁻¹ := by
      have hcast2 : ((n : ℝ) ^ (i - 2)) = (n : ℝ) ^ ((i : ℝ) - 2) := by
        rw [← Real.rpow_natCast (n : ℝ) (i - 2), Nat.cast_sub (by omega : 2 ≤ i)]; norm_num
      have hcast1 : ((n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) ^ (i - 1) =
          (n : ℝ) ^ ((((d : ℝ) - 1) / (d : ℝ)) * ((i : ℝ) - 1)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnpos.le,
          Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
      have hexp_eq : ((i : ℝ) - 2) - (((d : ℝ) - 1) / (d : ℝ)) * ((i : ℝ) - 1) =
          -(1 - ((i : ℝ) - 1) / (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      calc s n * ((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1))
          = ((k n : ℝ) ^ (i - 1) / (n : ℝ) ^ ((((d : ℝ) - 1) / (d : ℝ)) * ((i : ℝ) - 1))) *
              ((n : ℝ) ^ ((i : ℝ) - 2) / (k n : ℝ) ^ (i - 1)) := by
              dsimp only [s]; rw [div_pow, hcast1, hcast2]
        _ = (n : ℝ) ^ ((i : ℝ) - 2) /
              (n : ℝ) ^ ((((d : ℝ) - 1) / (d : ℝ)) * ((i : ℝ) - 1)) := by
              field_simp [hkpos.ne']
        _ = (n : ℝ) ^ (-(1 - ((i : ℝ) - 1) / (d : ℝ))) := by
              rw [← Real.rpow_sub hnpos, hexp_eq]
        _ = ((n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)))⁻¹ := Real.rpow_neg hnpos.le _
    calc (treePhi i ω : ℝ) / (n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)) - c ^ (i - 1) * L'
        = (s n * ((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1))) * (treePhi i ω : ℝ) -
            c ^ (i - 1) * L' := by rw [hcoeff, inv_mul_eq_div]
      _ = s n * (((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1)) * (treePhi i ω : ℝ) - L') +
            (s n - c ^ (i - 1)) * L' := by ring
  rw [hsplit]
  refine (eLpNorm_add_le hq1).trans ?_
  have hf1 : f₁ = s n • (fun ω ↦
      ((n : ℝ) ^ (i - 2) / (k n : ℝ) ^ (i - 1)) * (treePhi i ω : ℝ) - L') := rfl
  rw [hf1, eLpNorm_const_smul]

/-- **Intermediate outdegree $L^p$ convergence, integral form (`main.tex` lines 74–76)**:
for every $i \in [\![3, d]\!]$ and every real $p \ge 1$ under $k_n / n^{(d-1)/d} \to c > 0$,
$\mathbb{E}[|\phi_i(T_n^{k_n}) / n^{1 - (i-1)/d} - c^{i-1} \mu(1)^{i-2}\mu(i) / \mu(2)^{i-1}|^p]
\to 0$. -/
theorem tendsto_condBGWMeasure_intermediate_treePhi_Lp {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ)
    {d i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d) {c : ℝ} (hc : 0 < c)
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c))
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
        |(treePhi i ω : ℝ) / (n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)) -
          c ^ (i - 1) * (μ.real {1} ^ (i - 2) * μ.real {i} / μ.real {2} ^ (i - 1))| ^ p
        ∂(condBGWMeasure μ n (k n)))
      atTop (𝓝 0) := by
  have := hreg.isProb
  have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp
  have heLp := tendsto_condBGWMeasure_intermediate_treePhi_eLpNorm hreg h2 hi3 hid hc hk_crit hp
  have htoReal : Tendsto (fun n : ℕ ↦ (eLpNorm
      (fun ω ↦ (treePhi i ω : ℝ) / (n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)) -
        c ^ (i - 1) * (μ.real {1} ^ (i - 2) * μ.real {i} / μ.real {2} ^ (i - 1)))
      (ENNReal.ofReal p) (condBGWMeasure μ n (k n))).toReal ^ p) atTop (𝓝 0) := by
    have hr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp
    have hpow := (Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp hr
    simpa [Function.comp_def, Real.zero_rpow hp_pos.ne'] using hpow
  refine htoReal.congr' (Eventually.of_forall fun n ↦ ?_); dsimp only
  let a : ℝ := ((n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)))⁻¹
  let b : ℝ := c ^ (i - 1) * (μ.real {1} ^ (i - 2) * μ.real {i} / μ.real {2} ^ (i - 1))
  let ν := condBGWMeasure μ n (k n)
  have hmeas : AEStronglyMeasurable (fun ω ↦ a * (treePhi i ω : ℝ) - b) ν :=
    ((measurable_from_top (f := fun m : ℕ ↦ a * (m : ℝ) - b)).comp
      (measurable_treePhi i)).aestronglyMeasurable
  have hint := integrable_pow_abs_treePhi_sub μ n (k n) i a b p
  have hlint : ∫⁻ ω, ‖a * (treePhi i ω : ℝ) - b‖ₑ ^ p ∂ν =
      ENNReal.ofReal (∫ ω, |a * (treePhi i ω : ℝ) - b| ^ p ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hint_nn : 0 ≤ ∫ ω, |a * (treePhi i ω : ℝ) - b| ^ p ∂ν :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hrew : (fun ω ↦ (treePhi i ω : ℝ) / (n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)) - b) =
      fun ω ↦ a * (treePhi i ω : ℝ) - b := by
    ext ω; simp only [a, div_eq_inv_mul]
  have hrew_int : (fun ω ↦ |(treePhi i ω : ℝ) / (n : ℝ) ^ (1 - ((i : ℝ) - 1) / (d : ℝ)) - b| ^ p) =
      fun ω ↦ |a * (treePhi i ω : ℝ) - b| ^ p := by
    ext ω; rw [← congr_fun hrew ω]
  rw [hrew, hrew_int, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp_pos.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _), ← Real.rpow_mul hint_nn,
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

end IntermediateCriticalDegrees

/-! ### 2. Geometric offspring specialization (`main.tex` lines 79–87) -/

section GeometricSpecialization

/-- A non-degenerate geometric offspring distribution `geometricMeasure p₀` ($p_0 \neq 0, 1$) with
$k_n = o(n)$ and $k_n \to \infty$ satisfies `SublinearLeafRegime`. -/
theorem sublinearLeafRegime_geometricMeasure {p₀ : unitInterval} (hp0 : p₀ ≠ 0) (hp1 : p₀ ≠ 1)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) :
    SublinearLeafRegime (geometricMeasure p₀) k where
  isProb := inferInstance
  zero_pos := geometricMeasure_real_singleton_pos hp0 hp1 0
  one_pos := geometricMeasure_real_singleton_pos hp0 hp1 1
  sublinear := hk_sub
  tendsto_atTop := hk_top

/-- A non-degenerate geometric offspring distribution `geometricMeasure p₀` ($p_0 \neq 0, 1$) has
positive binary offspring probability. -/
theorem hasPosBinaryOffspring_geometricMeasure {p₀ : unitInterval} (hp0 : p₀ ≠ 0) (hp1 : p₀ ≠ 1) :
    HasPosBinaryOffspring (geometricMeasure p₀) :=
  (hasPosBinaryOffspring_iff _).mpr (geometricMeasure_real_singleton_pos hp0 hp1 2)

/-- Ratio identity $\mu(1)^{d-1}\mu(d+1)/\mu(2)^d = 1$ for `geometricMeasure p₀` ($p_0 \neq 0, 1$,
$d \ge 1$). -/
theorem geometricMeasure_ratio_eq_one {p₀ : unitInterval} (hp0 : p₀ ≠ 0) (hp1 : p₀ ≠ 1)
    {d : ℕ} (hd : 1 ≤ d) :
    (geometricMeasure p₀).real {1} ^ (d - 1) * (geometricMeasure p₀).real {d + 1} /
      (geometricMeasure p₀).real {2} ^ d = 1 := by
  have hp_pos : (0 : ℝ) < (p₀ : ℝ) := lt_of_le_of_ne p₀.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr hp0))
  have h1p_pos : (0 : ℝ) < 1 - (p₀ : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne p₀.2.2 (Subtype.coe_ne_coe.mpr hp1))
  simp only [geometricMeasure_real_singleton hp0, pow_one, mul_pow, ← pow_mul]
  have h1 : (1 - (p₀ : ℝ)) ^ (d - 1) * (p₀ : ℝ) ^ (d - 1) *
      ((1 - (p₀ : ℝ)) ^ (d + 1) * (p₀ : ℝ)) =
      (1 - (p₀ : ℝ)) ^ (2 * d) * (p₀ : ℝ) ^ d := by
    calc (1 - (p₀ : ℝ)) ^ (d - 1) * (p₀ : ℝ) ^ (d - 1) *
          ((1 - (p₀ : ℝ)) ^ (d + 1) * (p₀ : ℝ))
        = ((1 - (p₀ : ℝ)) ^ (d - 1) * (1 - (p₀ : ℝ)) ^ (d + 1)) *
            ((p₀ : ℝ) ^ (d - 1) * (p₀ : ℝ)) := by ring
      _ = (1 - (p₀ : ℝ)) ^ (d - 1 + (d + 1)) * (p₀ : ℝ) ^ (d - 1 + 1) := by
          rw [← pow_add, ← pow_succ]
      _ = (1 - (p₀ : ℝ)) ^ (2 * d) * (p₀ : ℝ) ^ d := by
          rw [show d - 1 + (d + 1) = 2 * d by omega, Nat.sub_add_cancel hd]
  rw [h1]
  exact div_self (mul_pos (pow_pos h1p_pos _) (pow_pos hp_pos _)).ne'

/-- **Geometric offspring, Poisson limit PMF (`main.tex` lines 79–83)**:
when $\mu = \mathrm{Geom}(p_0)$ with $p_0 \neq 0, 1$ and $k_n / n^{(d-1)/d} \to c$,
$\mathbb{P}(\phi_{d+1}(T_n^{k_n}) = m) \to \mathrm{Poi}(c^d)(\{m\})$. -/
theorem tendsto_condBGWMeasure_geometric_poisson_pmf {p₀ : unitInterval} (hp0 : p₀ ≠ 0)
    (hp1 : p₀ ≠ 1) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (condBGWMeasure (geometricMeasure p₀) n (k n)).real
        {ω | treePhi (d + 1) ω = m}) atTop
      (𝓝 ((poissonMeasure (Real.toNNReal (c ^ d))).real {m})) := by
  have hratio : (geometricMeasure p₀).real {d + 1} * (geometricMeasure p₀).real {1} ^ (d - 1) /
      (geometricMeasure p₀).real {2} ^ d = 1 := by
    rw [mul_comm]; exact geometricMeasure_ratio_eq_one hp0 hp1 (by omega)
  simpa only [hratio, mul_one] using tendsto_condBGWMeasure_treePhi_eq
    (sublinearLeafRegime_geometricMeasure hp0 hp1 hk_sub hk_top)
    (hasPosBinaryOffspring_geometricMeasure hp0 hp1) hd m hk_crit

/-- **Geometric offspring, weak Poisson convergence (`main.tex` lines 79–83)**:
when $\mu = \mathrm{Geom}(p_0)$ with $p_0 \neq 0, 1$ and $k_n / n^{(d-1)/d} \to c$,
the conditioned law of $\phi_{d+1}(T_n^{k_n})$ converges weakly in `ProbabilityMeasure ℕ` to
$\mathrm{Poi}(c^d)$. -/
theorem tendsto_condBGWMeasure_geometric_poisson {p₀ : unitInterval} (hp0 : p₀ ≠ 0)
    (hp1 : p₀ ≠ 1) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (condBGWProbMeasure (geometricMeasure p₀) n (k n)).map (treePhi (d + 1)))
      atTop (𝓝 ((poissonMeasure (Real.toNNReal (c ^ d))).toProbabilityMeasure)) := by
  have hratio : (geometricMeasure p₀).real {d + 1} * (geometricMeasure p₀).real {1} ^ (d - 1) /
      (geometricMeasure p₀).real {2} ^ d = 1 := by
    rw [mul_comm]; exact geometricMeasure_ratio_eq_one hp0 hp1 (by omega)
  simpa only [hratio, mul_one] using tendsto_condBGWMeasure_map_treePhi_poissonMeasure
    (sublinearLeafRegime_geometricMeasure hp0 hp1 hk_sub hk_top)
    (hasPosBinaryOffspring_geometricMeasure hp0 hp1) hd hk_crit

/-- **Geometric offspring, $L^p$ convergence (`main.tex` lines 84–87)**:
for $\mu = \mathrm{Geom}(p_0)$ with $p_0 \neq 0, 1$, $d \ge 2$, $p \ge 1$, and
$k_n^d / n^{d-1} \to \infty$, $(n^{d-1}/k_n^d) \phi_{d+1}(T_n^{k_n}) \to_{L^p} 1$
(`eLpNorm` form). -/
theorem tendsto_condBGWMeasure_geometric_eLpNorm {p₀ : unitInterval} (hp0 : p₀ ≠ 0)
    (hp1 : p₀ ≠ 1) {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ eLpNorm
        (fun ω ↦ ((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ) - 1)
        (ENNReal.ofReal p) (condBGWMeasure (geometricMeasure p₀) n (k n)))
      atTop (𝓝 0) := by
  simpa only [geometricMeasure_ratio_eq_one hp0 hp1 (by omega : 1 ≤ d)] using
    tendsto_condBGWMeasure_treePhi_eLpNorm
      (sublinearLeafRegime_geometricMeasure hp0 hp1 hk_sub hk_top)
      (hasPosBinaryOffspring_geometricMeasure hp0 hp1) hd hk_sup hp

/-- **Geometric offspring, $L^p$ integral convergence (`main.tex` lines 84–87)**:
$\mathbb{E}[|(n^{d-1}/k_n^d)\phi_{d+1}(T_n^{k_n}) - 1|^p] \to 0$. -/
theorem tendsto_condBGWMeasure_geometric_Lp {p₀ : unitInterval} (hp0 : p₀ ≠ 0) (hp1 : p₀ ≠ 1)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
        |((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ) - 1| ^ p
        ∂(condBGWMeasure (geometricMeasure p₀) n (k n)))
      atTop (𝓝 0) := by
  simpa only [geometricMeasure_ratio_eq_one hp0 hp1 (by omega : 1 ≤ d)] using
    tendsto_condBGWMeasure_treePhi_Lp_integral
      (sublinearLeafRegime_geometricMeasure hp0 hp1 hk_sub hk_top)
      (hasPosBinaryOffspring_geometricMeasure hp0 hp1) hd hk_sup hp

end GeometricSpecialization

/-! ### 3. Poisson offspring specialization (`main.tex` lines 88–95) -/

section PoissonSpecialization

/-- A non-degenerate Poisson offspring distribution `poissonMeasure lam` ($\lambda > 0$) with
$k_n = o(n)$ and $k_n \to \infty$ satisfies `SublinearLeafRegime`. -/
theorem sublinearLeafRegime_poissonMeasure {lam : ℝ≥0} (hlam : 0 < lam) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) :
    SublinearLeafRegime (poissonMeasure lam) k where
  isProb := inferInstance
  zero_pos := poissonMeasure_real_singleton_pos 0 hlam
  one_pos := poissonMeasure_real_singleton_pos 1 hlam
  sublinear := hk_sub
  tendsto_atTop := hk_top

/-- A non-degenerate Poisson offspring distribution `poissonMeasure lam` ($\lambda > 0$) has
positive binary offspring probability. -/
theorem hasPosBinaryOffspring_poissonMeasure {lam : ℝ≥0} (hlam : 0 < lam) :
    HasPosBinaryOffspring (poissonMeasure lam) :=
  (hasPosBinaryOffspring_iff _).mpr (poissonMeasure_real_singleton_pos 2 hlam)

/-- Ratio identity $\mu(1)^{d-1}\mu(d+1)/\mu(2)^d = 2^d / (d+1)!$ for `poissonMeasure lam`
($\lambda > 0$, $d \ge 1$). -/
theorem poissonMeasure_ratio_eq {lam : ℝ≥0} (hlam : 0 < lam) {d : ℕ} (hd : 1 ≤ d) :
    (poissonMeasure lam).real {1} ^ (d - 1) * (poissonMeasure lam).real {d + 1} /
      (poissonMeasure lam).real {2} ^ d = (2 : ℝ) ^ d / ((d + 1)! : ℝ) := by
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := hlam
  have hexp_pos : (0 : ℝ) < Real.exp (-(lam : ℝ)) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < ((d + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  simp only [poissonMeasure_real_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    Nat.factorial_two, Nat.cast_ofNat]
  rw [mul_pow, div_pow, mul_pow, ← pow_mul]
  have hnum : (Real.exp (-(lam : ℝ)) ^ (d - 1) * (lam : ℝ) ^ (d - 1)) *
      (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (d + 1) / ((d + 1)! : ℝ)) =
      (Real.exp (-(lam : ℝ)) ^ d * (lam : ℝ) ^ (2 * d)) / ((d + 1)! : ℝ) := by
    have he : Real.exp (-(lam : ℝ)) ^ (d - 1) * Real.exp (-(lam : ℝ)) =
        Real.exp (-(lam : ℝ)) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hl : (lam : ℝ) ^ (d - 1) * (lam : ℝ) ^ (d + 1) = (lam : ℝ) ^ (2 * d) := by
      rw [← pow_add, show d - 1 + (d + 1) = 2 * d by omega]
    calc (Real.exp (-(lam : ℝ)) ^ (d - 1) * (lam : ℝ) ^ (d - 1)) *
          (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (d + 1) / ((d + 1)! : ℝ))
        = (Real.exp (-(lam : ℝ)) ^ (d - 1) * Real.exp (-(lam : ℝ))) *
            ((lam : ℝ) ^ (d - 1) * (lam : ℝ) ^ (d + 1)) / ((d + 1)! : ℝ) := by ring
      _ = (Real.exp (-(lam : ℝ)) ^ d * (lam : ℝ) ^ (2 * d)) / ((d + 1)! : ℝ) := by rw [he, hl]
  rw [hnum]
  field_simp [hexp_pos.ne', hlam_pos.ne', hfac_pos.ne']

/-- **Poisson offspring, Poisson limit PMF (`main.tex` lines 88–91)**:
when $\mu = \mathrm{Poi}(\lambda)$ ($\lambda > 0$) and $k_n / n^{(d-1)/d} \to c$,
$\mathbb{P}(\phi_{d+1}(T_n^{k_n}) = m) \to \mathrm{Poi}(2^d c^d / (d+1)!)(\{m\})$. -/
theorem tendsto_condBGWMeasure_poisson_poisson_pmf {lam : ℝ≥0} (hlam : 0 < lam)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (condBGWMeasure (poissonMeasure lam) n (k n)).real
        {ω | treePhi (d + 1) ω = m}) atTop
      (𝓝 ((poissonMeasure (Real.toNNReal
        (((2 : ℝ) ^ d / ((d + 1)! : ℝ)) * c ^ d))).real {m})) := by
  have hratio : (poissonMeasure lam).real {d + 1} * (poissonMeasure lam).real {1} ^ (d - 1) /
      (poissonMeasure lam).real {2} ^ d = (2 : ℝ) ^ d / ((d + 1)! : ℝ) := by
    rw [mul_comm]; exact poissonMeasure_ratio_eq hlam (by omega)
  simpa only [hratio, mul_comm (c ^ d) ((2 : ℝ) ^ d / ((d + 1)! : ℝ))] using
    tendsto_condBGWMeasure_treePhi_eq
      (sublinearLeafRegime_poissonMeasure hlam hk_sub hk_top)
      (hasPosBinaryOffspring_poissonMeasure hlam) hd m hk_crit

/-- **Poisson offspring, weak Poisson convergence (`main.tex` lines 88–91)**:
when $\mu = \mathrm{Poi}(\lambda)$ ($\lambda > 0$) and $k_n / n^{(d-1)/d} \to c$,
the conditioned law of $\phi_{d+1}(T_n^{k_n})$ converges weakly in `ProbabilityMeasure ℕ` to
$\mathrm{Poi}(2^d c^d / (d+1)!)$. -/
theorem tendsto_condBGWMeasure_poisson_poisson {lam : ℝ≥0} (hlam : 0 < lam)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hk_crit : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (condBGWProbMeasure (poissonMeasure lam) n (k n)).map (treePhi (d + 1)))
      atTop
      (𝓝 ((poissonMeasure (Real.toNNReal
        (((2 : ℝ) ^ d / ((d + 1)! : ℝ)) * c ^ d))).toProbabilityMeasure)) := by
  have hratio : (poissonMeasure lam).real {d + 1} * (poissonMeasure lam).real {1} ^ (d - 1) /
      (poissonMeasure lam).real {2} ^ d = (2 : ℝ) ^ d / ((d + 1)! : ℝ) := by
    rw [mul_comm]; exact poissonMeasure_ratio_eq hlam (by omega)
  simpa only [hratio, mul_comm (c ^ d) ((2 : ℝ) ^ d / ((d + 1)! : ℝ))] using
    tendsto_condBGWMeasure_map_treePhi_poissonMeasure
      (sublinearLeafRegime_poissonMeasure hlam hk_sub hk_top)
      (hasPosBinaryOffspring_poissonMeasure hlam) hd hk_crit

/-- **Poisson offspring, $L^p$ convergence (`main.tex` lines 92–95)**:
for $\mu = \mathrm{Poi}(\lambda)$ ($\lambda > 0$), $d \ge 2$, $p \ge 1$, and
$k_n^d / n^{d-1} \to \infty$, $(n^{d-1}/k_n^d) \phi_{d+1}(T_n^{k_n}) \to_{L^p} 2^d / (d+1)!$
(`eLpNorm` form). -/
theorem tendsto_condBGWMeasure_poisson_eLpNorm {lam : ℝ≥0} (hlam : 0 < lam)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ eLpNorm
        (fun ω ↦ ((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ) -
          (2 : ℝ) ^ d / ((d + 1)! : ℝ))
        (ENNReal.ofReal p) (condBGWMeasure (poissonMeasure lam) n (k n)))
      atTop (𝓝 0) := by
  simpa only [poissonMeasure_ratio_eq hlam (by omega : 1 ≤ d)] using
    tendsto_condBGWMeasure_treePhi_eLpNorm
      (sublinearLeafRegime_poissonMeasure hlam hk_sub hk_top)
      (hasPosBinaryOffspring_poissonMeasure hlam) hd hk_sup hp

/-- **Poisson offspring, $L^p$ integral convergence (`main.tex` lines 92–95)**:
$\mathbb{E}[|(n^{d-1}/k_n^d)\phi_{d+1}(T_n^{k_n}) - 2^d/(d+1)!|^p] \to 0$. -/
theorem tendsto_condBGWMeasure_poisson_Lp {lam : ℝ≥0} (hlam : 0 < lam)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {d : ℕ} (hd : 2 ≤ d)
    (hk_sup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ d / (n : ℝ) ^ (d - 1)) atTop atTop)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
        |((n : ℝ) ^ (d - 1) / (k n : ℝ) ^ d) * (treePhi (d + 1) ω : ℝ) -
          (2 : ℝ) ^ d / ((d + 1)! : ℝ)| ^ p
        ∂(condBGWMeasure (poissonMeasure lam) n (k n)))
      atTop (𝓝 0) := by
  simpa only [poissonMeasure_ratio_eq hlam (by omega : 1 ≤ d)] using
    tendsto_condBGWMeasure_treePhi_Lp_integral
      (sublinearLeafRegime_poissonMeasure hlam hk_sub hk_top)
      (hasPosBinaryOffspring_poissonMeasure hlam) hd hk_sup hp

end PoissonSpecialization

/-! ### 4. Joint non-vacuity witnesses for subcritical, critical, and supercritical regimes -/

section RegimeWitnesses

private lemma tendsto_sqrt_div_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ ↦ ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hle : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
    calc ((Nat.sqrt n : ℝ) / (n : ℝ)) ^ 2
        = ((Nat.sqrt n : ℝ)) ^ 2 / ((n : ℝ) * (n : ℝ)) := by ring
      _ ≤ (n : ℝ) / ((n : ℝ) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hle (mul_nonneg hnpos.le hnpos.le)
      _ = ((n : ℝ))⁻¹ := by field_simp [hnpos.ne']
  have habs : Tendsto (fun n : ℕ ↦ |(Nat.sqrt n : ℝ) / (n : ℝ)|) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hcomp
    exact hcomp
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs

private lemma tendsto_sqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun _ hn ↦ Nat.le_sqrt.mpr hn⟩

/-- Non-vacuity witness for the critical ($d = 2, c = 1$) and subcritical ($d = 3$) regimes on
the non-degenerate geometric offspring distribution $\mathrm{Geom}(1/2)$ with
$k_n = \lfloor \sqrt{n} \rfloor$. -/
theorem geometric_half_sqrt_witness :
    let p₀ : unitInterval := ⟨1 / 2, by norm_num⟩
    SublinearLeafRegime (geometricMeasure p₀) Nat.sqrt ∧
      HasPosBinaryOffspring (geometricMeasure p₀) ∧
      Tendsto (fun n ↦ (Nat.sqrt n : ℝ) / (n : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)))
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (Nat.sqrt n : ℝ) / (n : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
  have hp0 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by simp [Subtype.ext_iff]
  have hp1 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 1 := by simp [Subtype.ext_iff]
  have hcrit2 : Tendsto
      (fun n ↦ (Nat.sqrt n : ℝ) / (n : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have hlim_sq : Tendsto (fun n : ℕ ↦ ((Nat.sqrt n : ℝ) ^ 2) / (n : ℝ)) atTop (𝓝 1) := by
      have hlo : Tendsto (fun n : ℕ ↦ 1 - 2 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn1
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hsqrt_le : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
          rw [Real.sqrt_lt' (by positivity)]; exact_mod_cast Nat.lt_succ_sqrt' n
        have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
        have h1 : Real.sqrt (n : ℝ) - 1 < (Nat.sqrt n : ℝ) := by linarith
        by_cases hge1 : 1 ≤ Real.sqrt (n : ℝ)
        · have hpow : (Real.sqrt (n : ℝ) - 1) ^ 2 ≤ (Nat.sqrt n : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1.le 2
          have h2div : 2 * Real.sqrt (n : ℝ) / (n : ℝ) = 2 / Real.sqrt (n : ℝ) := by
            rw [div_eq_div_iff hnpos.ne' hsq_pos.ne']
            calc 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)
                = 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
              _ = 2 * (n : ℝ) := by rw [Real.sq_sqrt hnpos.le]
          have hexp : (Real.sqrt (n : ℝ) - 1) ^ 2 / (n : ℝ) =
              1 - 2 / Real.sqrt (n : ℝ) + 1 / (n : ℝ) := by
            calc (Real.sqrt (n : ℝ) - 1) ^ 2 / (n : ℝ)
                = ((n : ℝ) - 2 * Real.sqrt (n : ℝ) + 1) / (n : ℝ) := by
                    rw [sub_sq, one_pow, mul_one, Real.sq_sqrt hnpos.le]
              _ = (n : ℝ) / (n : ℝ) - 2 * Real.sqrt (n : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
              _ = 1 - 2 / Real.sqrt (n : ℝ) + 1 / (n : ℝ) := by
                    rw [div_self hnpos.ne', h2div]
          calc 1 - 2 / Real.sqrt (n : ℝ)
              ≤ (Real.sqrt (n : ℝ) - 1) ^ 2 / (n : ℝ) := by
                rw [hexp]; linarith [show 0 ≤ 1 / (n : ℝ) by positivity]
            _ ≤ (Nat.sqrt n : ℝ) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right hpow hnpos.le
        · push Not at hge1
          have : 1 - 2 / Real.sqrt (n : ℝ) ≤ 0 := by
            rw [sub_nonpos, one_le_div hsq_pos]; linarith
          exact this.trans (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n hn1
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [div_le_one hnpos, sq]; exact_mod_cast Nat.sqrt_le n
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hlim_sq
    simp only [Function.comp_def, Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
      show (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  have hsub3 : Tendsto
      (fun n ↦ (Nat.sqrt n : ℝ) / (n : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have hdecay : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
    have hprod : Tendsto (fun n ↦
        ((Nat.sqrt n : ℝ) / (n : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ))) *
          (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
      simpa only [one_mul] using hcrit2.mul hdecay
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hexp : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) =
        ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) + (1 / 6 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hnpos, Real.rpow_neg hnpos.le]
    field_simp [(Real.rpow_pos_of_pos hnpos _).ne']
  exact ⟨sublinearLeafRegime_geometricMeasure hp0 hp1 tendsto_sqrt_div_atTop tendsto_sqrt_atTop,
    hasPosBinaryOffspring_geometricMeasure hp0 hp1, hcrit2, hsub3⟩

/-- Non-vacuity witness for the supercritical ($d = 2$) regime on the Poisson offspring
distribution $\mathrm{Poi}(1)$ with $k_n = \lfloor n^{3/4} \rfloor$. -/
theorem poisson_one_supercritical_witness :
    let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ))
    SublinearLeafRegime (poissonMeasure 1) k ∧
      HasPosBinaryOffspring (poissonMeasure 1) ∧
      Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ 2 / (n : ℝ) ^ (2 - 1)) atTop atTop := by
  intro k
  have hk_top : Tendsto k atTop atTop := by
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hrpow.eventually_ge_atTop (b : ℝ))
    exact ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩
  have hk_sub : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hfl : (k n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
    calc (k n : ℝ) / (n : ℝ)
        ≤ (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hfl hnpos.le
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num, Real.rpow_sub hnpos, Real.rpow_one]
  have hsup : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ 2 / (n : ℝ) ^ (2 - 1)) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hsq : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hnpos.le]; exact_mod_cast hn4
      rw [Real.sqrt_eq_rpow] at hsq
      exact hsq.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have hk_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (k n : ℝ) := by
      have hlt : (n : ℝ) ^ (3 / 4 : ℝ) - 1 < (k n : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hsq_le : ((1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤ (k n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_ge 2
    calc (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
        = ((1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (n : ℝ) ^ (2 - 1) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnpos.le,
            show (2 - 1 : ℕ) = 1 by rfl, pow_one]
          have hadd : (n : ℝ) ^ ((3 / 4 : ℝ) * ((2 : ℕ) : ℝ)) =
              (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) := by
            rw [show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
              Real.rpow_add hnpos, Real.rpow_one]
          rw [hadd]; field_simp [hnpos.ne']; norm_num
      _ ≤ (k n : ℝ) ^ 2 / (n : ℝ) ^ (2 - 1) := div_le_div_of_nonneg_right hsq_le (by positivity)
  exact ⟨sublinearLeafRegime_poissonMeasure one_pos hk_sub hk_top,
    hasPosBinaryOffspring_poissonMeasure one_pos, hsup⟩

end RegimeWitnesses

end Papers.arxiv_2607_14792
