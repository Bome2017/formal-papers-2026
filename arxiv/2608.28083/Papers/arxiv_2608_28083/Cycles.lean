module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28083/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2608_28083.Reduction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Convergence of the Diagonal $F$-Threshold, General Lower Bound, and Cycles

This module establishes the existence of the diagonal $F$-threshold limit for arbitrary finite
simple graphs, the general lower bound $c_G(\mathfrak{m}) \ge |V(G)|$, and exact formulas for
$K_2$ and odd cycles:
- Scaling and translation invariance of `BinomEquiv` (`BinomEquiv.add_right`, `BinomEquiv.nsmul`),
  the division bound `diagNu_mul_le`, and existence of the limit `tendsto_diagFThreshold`.
- Additivity of `diagFThreshold` across disjoint sums of graphs (`diagFThreshold_sum`),
  antitone monotonicity `diagFThreshold_anti`, and the positive-characteristic quotient bridge
  `diagFThreshold_eq_fThreshold_quotient`.
- General lower bound `card_mul_pred_le_diagNu` ($v_G(k) \ge n(k - 1)$) and
  `card_le_diagFThreshold` ($c_G(\mathfrak{m}) \ge n$).
- Exact diagonal $F$-threshold of $K_2$ (`diagNu_K2`, `diagFThreshold_K2`, `diagNu_top_fin_two`,
  `diagFThreshold_top_fin_two`) and of odd cycles `cycleGraph n` for odd $n \ge 3$
  (`diagNu_odd_cycle`, `diagFThreshold_odd_cycle`).

## Main declarations

- `Papers.arxiv_2608_28083.diagNu_mono`, `Papers.arxiv_2608_28083.diagNu_mul_le`,
  `Papers.arxiv_2608_28083.tendsto_diagFThreshold`,
  `Papers.arxiv_2608_28083.diagFThreshold_anti`,
  `Papers.arxiv_2608_28083.diagFThreshold_sum`,
  `Papers.arxiv_2608_28083.diagFThreshold_eq_fThreshold_quotient`.
- `Papers.arxiv_2608_28083.card_mul_pred_le_diagNu`,
  `Papers.arxiv_2608_28083.card_le_diagFThreshold`.
- `Papers.arxiv_2608_28083.diagNu_K2`, `Papers.arxiv_2608_28083.diagFThreshold_K2`,
  `Papers.arxiv_2608_28083.diagNu_odd_cycle`,
  `Papers.arxiv_2608_28083.diagFThreshold_odd_cycle`.

## Source correspondence

- `Introduction.tex` (lines 28–39): `tendsto_diagFThreshold`,
  `diagFThreshold_eq_fThreshold_quotient`.
- `Preliminaries.tex` (lines 9–17): `diagFThreshold_sum`.
- `Preliminaries.tex` (lines 107–127): `card_mul_pred_le_diagNu`, `card_le_diagFThreshold`.
- `Preliminaries.tex` (lines 128–141): `diagNu_K2`, `diagFThreshold_K2`, `diagNu_top_fin_two`,
  `diagFThreshold_top_fin_two`.
- `Preliminaries.tex` (lines 144–187): `diagNu_odd_cycle`, `diagFThreshold_odd_cycle`.
-/

public section

namespace Papers.arxiv_2608_28083

/-! ### 1. Monotonicity, Scaling Bound, and Convergence of `diagFThreshold` -/

section Convergence

/-- Adding a fixed multidegree `w` preserves `BinomStep`. -/
theorem BinomStep.add_right {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomStep G d d') (w : (V ⊕ V) →₀ ℕ) : BinomStep G (d + w) (d' + w) := by
  rcases h with ⟨i, j, m, hadj, rfl, rfl⟩
  exact ⟨i, j, m + w, hadj, by ac_rfl, by ac_rfl⟩

/-- Adding a fixed multidegree `w` on the right preserves `BinomEquiv`. -/
theorem BinomEquiv.add_right {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') (w : (V ⊕ V) →₀ ℕ) : BinomEquiv G (d + w) (d' + w) := by
  induction h with
  | rel _ _ hab => exact (hab.add_right w).binomEquiv
  | refl _ => exact BinomEquiv.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Adding a fixed multidegree `w` on the left preserves `BinomEquiv`. -/
theorem BinomEquiv.add_left {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (w : (V ⊕ V) →₀ ℕ) (h : BinomEquiv G d d') : BinomEquiv G (w + d) (w + d') := by
  simpa only [add_comm w] using h.add_right w

/-- `BinomEquiv` is compatible with addition of multidegrees. -/
theorem BinomEquiv.add {V : Type*} {G : SimpleGraph V} {d₁ d₁' d₂ d₂' : (V ⊕ V) →₀ ℕ}
    (h₁ : BinomEquiv G d₁ d₁') (h₂ : BinomEquiv G d₂ d₂') :
    BinomEquiv G (d₁ + d₂) (d₁' + d₂') :=
  (h₁.add_right d₂).trans (h₂.add_left d₁')

/-- Scalar multiplication by `m : ℕ` preserves `BinomEquiv`. -/
theorem BinomEquiv.nsmul {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') (m : ℕ) : BinomEquiv G (m • d) (m • d') := by
  induction m with
  | zero => simp [BinomEquiv.refl]
  | succ m ih => simpa only [succ_nsmul] using ih.add h

/-- Generalized bracket powers are antitone in `k`. -/
theorem varsBracketPow_anti {σ R : Type*} [CommSemiring R] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    varsBracketPow σ R k₂ ≤ varsBracketPow σ R k₁ := by
  rw [varsBracketPow_def, varsBracketPow_def, Ideal.span_le]
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  rw [ht]; dsimp only; rw [pow_add]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨z, rfl⟩)

/-- Monotonicity of `diagNu` in `k`. -/
theorem diagNu_mono {V : Type*} [Finite V] (G : SimpleGraph V) (K : Type*) [CommRing K]
    [Nontrivial K] {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    diagNu G K k₁ ≤ diagNu G K k₂ := by
  have hk₂ : 1 ≤ k₂ := hk₁.trans hk
  rw [le_diagNu_iff G K hk₂]
  have h1 : ¬ (varsMaximalIdeal (V ⊕ V) K) ^ diagNu G K k₁ ≤
      varsBracketPow (V ⊕ V) K k₁ ⊔ binomialEdgeIdeal G K :=
    (le_diagNu_iff G K hk₁).mp le_rfl
  exact fun h2 ↦ h1 (h2.trans (sup_le_sup_right (varsBracketPow_anti hk) _))

/-- Division bound `diagNu G K (m * k) ≤ m * diagNu G K k + 2 * card V * (m - 1)` for
`1 ≤ m` and `1 ≤ k`. -/
theorem diagNu_mul_le {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Type*) [CommRing K]
    [Nontrivial K] {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    diagNu G K (m * k) ≤ m * diagNu G K k + 2 * Fintype.card V * (m - 1) := by
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  have hnot := (le_diagNu_iff G K hmk).mp le_rfl
  rw [varsMaximalIdeal_pow_le_iff] at hnot
  push Not at hnot
  obtain ⟨d, hdeg, hnotMem⟩ := hnot
  let d₁ : (V ⊕ V) →₀ ℕ := d.mapRange (· / m) (Nat.zero_div m)
  let rem : (V ⊕ V) →₀ ℕ := d.mapRange (· % m) (Nat.zero_mod m)
  have hd_eq : d = m • d₁ + rem := by
    ext z
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, d₁, rem, Finsupp.mapRange_apply]
    exact (Nat.div_add_mod (d z) m).symm
  have hd₁_notMem :
      MvPolynomial.monomial d₁ (1 : K) ∉ varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K := by
    intro hmem
    rw [monomial_mem_sup_binomialEdgeIdeal_iff] at hmem
    obtain ⟨d₁', hdd₁', z, hz⟩ := hmem
    have heqv : BinomEquiv G d (m • d₁' + rem) := hd_eq ▸ (hdd₁'.nsmul m).add_right rem
    have hkz : m * k ≤ (m • d₁' + rem) z := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact (Nat.mul_le_mul_left m hz).trans (Nat.le_add_right _ _)
    exact hnotMem ((monomial_mem_sup_binomialEdgeIdeal_iff G K (m * k) d).mpr
      ⟨m • d₁' + rem, heqv, z, hkz⟩)
  have hd₁_deg : d₁.degree ≤ diagNu G K k := by
    by_contra hlt
    have hpow : MvPolynomial.monomial d₁ (1 : K) ∈
        varsMaximalIdeal (V ⊕ V) K ^ (diagNu G K k + 1) :=
      (monomial_mem_varsMaximalIdeal_pow_iff d₁ (diagNu G K k + 1)).mpr (by omega)
    exact hd₁_notMem (((diagNu_le_iff G K hk).mp le_rfl) hpow)
  have hrem_deg : rem.degree ≤ 2 * Fintype.card V * (m - 1) := by
    rw [Finsupp.degree_eq_sum]
    have hle : ∑ z : V ⊕ V, rem z ≤ ∑ _z : V ⊕ V, (m - 1) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      simp only [rem, Finsupp.mapRange_apply]
      have hlt := Nat.mod_lt (d z) hm
      omega
    refine hle.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, ← two_mul, smul_eq_mul]
  have hdeg_eq : d.degree = m * d₁.degree + rem.degree := by
    rw [hd_eq, map_add, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    congr 1
    simp only [Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finsupp.degree_eq_sum]
  have hmul_le : m * d₁.degree ≤ m * diagNu G K k := Nat.mul_le_mul_left m hd₁_deg
  omega

/-- Convergence of `(diagNu G K k : ℝ) / k` to `diagFThreshold G K` for any finite graph `G` and
any nontrivial commutative ring `K`. -/
theorem tendsto_diagFThreshold {V : Type*} [Finite V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] :
    Filter.Tendsto (fun k : ℕ ↦ (diagNu G K k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (diagFThreshold G K)) := by
  have _ : Fintype V := Fintype.ofFinite V
  let N : ℕ := 2 * Fintype.card V
  let g : ℕ → ℝ := fun k ↦ ((diagNu G K (k + 1) + N : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hbdd : BddBelow (Set.range g) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  let L : ℝ := sInf (Set.range g)
  have hupper : ∀ (k : ℕ) {M : ℕ}, 1 ≤ M →
      (diagNu G K M : ℝ) / (M : ℝ) ≤ g k + (diagNu G K (k + 1) : ℝ) / (M : ℝ) := by
    intro k M hM
    let q := M / (k + 1)
    let m := q + 1
    have hMm : M ≤ m * (k + 1) := by
      have hdiv := Nat.div_add_mod M (k + 1)
      have hmod := Nat.mod_lt M (Nat.succ_pos k)
      change (k + 1) * q + M % (k + 1) = M at hdiv
      dsimp only [m]; nlinarith
    have h1 : diagNu G K M ≤ diagNu G K (m * (k + 1)) := diagNu_mono G K hM hMm
    have h2 : diagNu G K (m * (k + 1)) ≤ m * diagNu G K (k + 1) + N * (m - 1) :=
      diagNu_mul_le G K (Nat.succ_pos q) (Nat.succ_pos k)
    have hnat : diagNu G K M ≤ q * (diagNu G K (k + 1) + N) + diagNu G K (k + 1) := by
      have hm1 : m - 1 = q := Nat.add_sub_cancel q 1
      have hN : N * (m - 1) = q * N := by rw [hm1, mul_comm]
      have hmul : m * diagNu G K (k + 1) = q * diagNu G K (k + 1) + diagNu G K (k + 1) := by
        dsimp only [m]; ring
      have hqadd : q * (diagNu G K (k + 1) + N) = q * diagNu G K (k + 1) + q * N := by ring
      linarith
    have hq_le : (q : ℝ) ≤ (M : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hqm : q * (k + 1) ≤ M := Nat.div_mul_le_self M (k + 1)
      have hqm' : (q : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqm
      exact (le_div_iff₀ (by positivity)).mpr hqm'
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hreal : (diagNu G K M : ℝ) ≤
        ((M : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          ((diagNu G K (k + 1) + N : ℕ) : ℝ) + (diagNu G K (k + 1) : ℝ) := by
      have hnat' : (diagNu G K M : ℝ) ≤
          (q : ℝ) * ((diagNu G K (k + 1) + N : ℕ) : ℝ) + (diagNu G K (k + 1) : ℝ) := by
        exact_mod_cast hnat
      refine hnat'.trans (add_le_add (mul_le_mul_of_nonneg_right hq_le (by positivity)) le_rfl)
    rw [div_le_iff₀ hMpos]
    calc
      (diagNu G K M : ℝ) ≤
          ((M : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((diagNu G K (k + 1) + N : ℕ) : ℝ) +
            (diagNu G K (k + 1) : ℝ) := hreal
      _ = (g k + (diagNu G K (k + 1) : ℝ) / (M : ℝ)) * (M : ℝ) := by
        dsimp only [g]; field_simp [hMpos.ne']
  have hconv : Filter.Tendsto (fun M : ℕ ↦ (diagNu G K M : ℝ) / (M : ℝ)) Filter.atTop (nhds L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := exists_lt_of_csInf_lt (Set.range_nonempty g)
      (lt_add_of_pos_right L (half_pos hε))
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((N : ℝ) / ε)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((diagNu G K (k₀ + 1) : ℝ) / (ε / 2))
    refine ⟨max 1 (max M₁ M₂), fun M hM ↦ ?_⟩
    have h1M : 1 ≤ M := (le_max_left _ _).trans hM
    have hM₁' : (N : ℝ) / ε < (M : ℝ) := hM₁.trans_le
      (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hM)))
    have hM₂' : (diagNu G K (k₀ + 1) : ℝ) / (ε / 2) < (M : ℝ) := hM₂.trans_le
      (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr h1M
    have hN_lt : (N : ℝ) / (M : ℝ) < ε := (div_lt_iff₀ hMpos).mpr
      ((div_lt_iff₀ hε).mp hM₁' |>.trans_eq (mul_comm _ _))
    have hC_lt : (diagNu G K (k₀ + 1) : ℝ) / (M : ℝ) < ε / 2 := (div_lt_iff₀ hMpos).mpr
      ((div_lt_iff₀ (half_pos hε)).mp hM₂' |>.trans_eq (mul_comm _ _))
    have hlow : L - (N : ℝ) / (M : ℝ) ≤ (diagNu G K M : ℝ) / (M : ℝ) := by
      have hLg : L ≤ g (M - 1) := csInf_le hbdd ⟨M - 1, rfl⟩
      have hgeq : g (M - 1) = (diagNu G K M : ℝ) / (M : ℝ) + (N : ℝ) / (M : ℝ) := by
        dsimp only [g]
        rw [Nat.sub_add_cancel h1M, Nat.cast_add, add_div]
      linarith
    have hup := hupper k₀ h1M
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rwa [diagFThreshold_def, hconv.limUnder_eq]

/-- Antitone monotonicity of `diagFThreshold`: if `G ≤ H`, then
`diagFThreshold H K ≤ diagFThreshold G K`. -/
theorem diagFThreshold_anti {V : Type*} [Finite V] {G H : SimpleGraph V} (K : Type*) [CommRing K]
    [Nontrivial K] (hGH : G ≤ H) : diagFThreshold H K ≤ diagFThreshold G K := by
  refine le_of_tendsto_of_tendsto (tendsto_diagFThreshold H K) (tendsto_diagFThreshold G K) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (diagNu_anti K hGH hk)) (Nat.cast_nonneg k)

/-- Additivity of `diagFThreshold` across disjoint sums of graphs `G₁ ⊕g G₂`. -/
theorem diagFThreshold_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold (G₁ ⊕g G₂) K = diagFThreshold G₁ K + diagFThreshold G₂ K := by
  have hsum := (tendsto_diagFThreshold G₁ K).add (tendsto_diagFThreshold G₂ K)
  have hadd : Filter.Tendsto (fun k : ℕ ↦ (diagNu (G₁ ⊕g G₂) K k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (diagFThreshold G₁ K + diagFThreshold G₂ K)) := by
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [diagNu_sum G₁ G₂ K hk]
    push_cast; ring
  exact tendsto_nhds_unique (tendsto_diagFThreshold (G₁ ⊕g G₂) K) hadd

/-- Positive-characteristic quotient bridge for `diagFThreshold`: over a nontrivial commutative
ring `K` of prime characteristic `p`, `diagFThreshold G K` equals the characteristic-`p`
`fThreshold` of the homogeneous maximal ideal in `K[x, y] ⧸ binomialEdgeIdeal G K`. -/
theorem diagFThreshold_eq_fThreshold_quotient {V : Type*} [Finite V] (G : SimpleGraph V)
    (K : Type*) [CommRing K] [Nontrivial K] (p : ℕ) [CharP K p] [hp : Fact p.Prime] :
    diagFThreshold G K =
      fThreshold
        ((varsMaximalIdeal (V ⊕ V) K).map (Ideal.Quotient.mk (binomialEdgeIdeal G K)))
        ((varsMaximalIdeal (V ⊕ V) K).map (Ideal.Quotient.mk (binomialEdgeIdeal G K))) p := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let π := Ideal.Quotient.mk (binomialEdgeIdeal G K)
  let m_bar := (varsMaximalIdeal (V ⊕ V) K).map π
  have hmFG : m_bar.FG := by
    refine ⟨Finset.univ.image (fun z : V ⊕ V ↦ π (MvPolynomial.X z)), ?_⟩
    dsimp only [m_bar]
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, varsMaximalIdeal_def, Ideal.map_span]
    congr 1
    exact Set.range_comp π MvPolynomial.X
  have hmNeTop : m_bar ≠ ⊤ := by
    intro htop
    have h1 := Ideal.comap_mono (f := π) htop.ge
    rw [Ideal.comap_top, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr (binomialEdgeIdeal_le_varsMaximalIdeal G K)] at h1
    exact varsMaximalIdeal_ne_top (V ⊕ V) K (top_unique h1)
  have hsub : Filter.Tendsto (fun e : ℕ ↦ (p : ℕ) ^ e) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt
  have h1 : Filter.Tendsto (fun e : ℕ ↦ (diagNu G K (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ))
      Filter.atTop (nhds (diagFThreshold G K)) :=
    (tendsto_diagFThreshold G K).comp hsub
  have h2 : Filter.Tendsto (fun e : ℕ ↦ (diagNu G K (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ))
      Filter.atTop (nhds (fThreshold m_bar m_bar p)) := by
    have hf := tendsto_fThreshold (R := MvPolynomial (V ⊕ V) K ⧸ binomialEdgeIdeal G K)
      p hmFG Ideal.le_radical hmNeTop
    refine hf.congr fun e ↦ ?_
    rw [diagNu_eq_fThresholdNu_quotient G K p e]
    push_cast; rfl
  exact tendsto_nhds_unique h1 h2

end Convergence

/-! ### 2. General Lower Bound, $K_2$, and Odd Cycles -/

section GeneralLowerBoundAndCycles

/-- General lower bound on the $v$-function: $v_G(k) \ge |V|(k - 1)$ for every `1 ≤ k`. -/
theorem card_mul_pred_le_diagNu {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card V * (k - 1) ≤ diagNu G K k := by
  classical
  rw [le_diagNu_iff G K hk, varsMaximalIdeal_pow_le_iff]
  push Not
  let d : (V ⊕ V) →₀ ℕ := exponentOfMatrix (Matrix.of ![fun _ ↦ k - 1, fun _ ↦ 0])
  have hd_inl : ∀ v : V, d (Sum.inl v) = k - 1 := fun _ ↦ rfl
  have hd_inr : ∀ v : V, d (Sum.inr v) = 0 := fun _ ↦ rfl
  have hdeg : d.degree = Fintype.card V * (k - 1) := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    simp [hd_inl, hd_inr]
  refine ⟨d, hdeg.ge, ?_⟩
  rw [monomial_mem_sup_binomialEdgeIdeal_iff]
  rintro ⟨d', hdd', z, hz⟩
  rcases z with v | v
  · have hcol := hdd'.colSum_eq v
    rw [hd_inl, hd_inr] at hcol
    omega
  · have hcol := hdd'.colSum_eq v
    rw [hd_inl, hd_inr] at hcol
    omega

private theorem tendsto_nat_mul_pred_div (c : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ ((c * (k - 1) : ℕ) : ℝ) / (k : ℝ))
      Filter.atTop (nhds (c : ℝ)) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (c : ℝ) * (1 - 1 / (k : ℝ)))
      Filter.atTop (nhds ((c : ℝ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop))
  rw [sub_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  field_simp [hk0]

/-- If `diagNu G K k = c * (k - 1)` for all `1 ≤ k`, then `diagFThreshold G K = c`. -/
theorem diagFThreshold_eq_of_diagNu_eq {V : Type*} [Finite V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] {c : ℕ} (h : ∀ {k : ℕ}, 1 ≤ k → diagNu G K k = c * (k - 1)) :
    diagFThreshold G K = (c : ℝ) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (diagNu G K k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (c : ℝ)) := by
    refine (tendsto_nat_mul_pred_div c).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [h hk]
  exact tendsto_nhds_unique (tendsto_diagFThreshold G K) hlim

/-- General lower bound on the diagonal $F$-threshold: $c_G(\mathfrak{m}) \ge |V|$. -/
theorem card_le_diagFThreshold {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] :
    (Fintype.card V : ℝ) ≤ diagFThreshold G K := by
  refine le_of_tendsto_of_tendsto (tendsto_nat_mul_pred_div (Fintype.card V))
    (tendsto_diagFThreshold G K) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
  exact_mod_cast card_mul_pred_le_diagNu G K hk

/-- Exact $v$-function of any $2$-vertex graph with an edge (in particular $K_2$):
$v_G(k) = 2(k - 1)$ for $1 \le k$. -/
theorem diagNu_K2 {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Type*) [CommRing K]
    [Nontrivial K] (hcard : Fintype.card V = 2) {i j : V} (hadj : G.Adj i j) {k : ℕ}
    (hk : 1 ≤ k) :
    diagNu G K k = 2 * (k - 1) := by
  classical
  refine le_antisymm ?_ (hcard ▸ card_mul_pred_le_diagNu G K hk)
  rw [diagNu_le_iff G K hk, varsMaximalIdeal_pow_le_iff]
  intro d hd
  have hij : i ≠ j := G.ne_of_adj hadj
  have huniv : (Finset.univ : Finset V) = ({i, j} : Finset V) :=
    (Finset.eq_univ_of_card ({i, j} : Finset V) (by rw [Finset.card_pair hij, hcard])).symm
  have hsum : 2 * (k - 1) + 1 ≤ d (Sum.inl i) + d (Sum.inl j) + d (Sum.inr i) + d (Sum.inr j) := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, huniv,
      Finset.sum_pair hij, Finset.sum_pair hij] at hd
    omega
  exact monomial_mem_of_edge_sum_ge K hadj d k hsum

/-- Exact diagonal $F$-threshold of any $2$-vertex graph with an edge (in particular $K_2$):
$c_G(\mathfrak{m}) = 2$. -/
theorem diagFThreshold_K2 {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Type*) [CommRing K]
    [Nontrivial K] (hcard : Fintype.card V = 2) {i j : V} (hadj : G.Adj i j) :
    diagFThreshold G K = 2 := by
  simpa using diagFThreshold_eq_of_diagNu_eq G K (c := 2) (fun hk ↦ diagNu_K2 G K hcard hadj hk)

/-- Specialization of `diagNu_K2` to `⊤ : SimpleGraph (Fin 2)`. -/
theorem diagNu_top_fin_two (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu (⊤ : SimpleGraph (Fin 2)) K k = 2 * (k - 1) :=
  diagNu_K2 ⊤ K (Fintype.card_fin 2) (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) hk

/-- Specialization of `diagFThreshold_K2` to `⊤ : SimpleGraph (Fin 2)`. -/
theorem diagFThreshold_top_fin_two (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold (⊤ : SimpleGraph (Fin 2)) K = 2 :=
  diagFThreshold_K2 ⊤ K (Fintype.card_fin 2) (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)

private theorem cycleGraph_adj_add_one : ∀ {n : ℕ} (hn : 3 ≤ n) (a : Fin n),
    (SimpleGraph.cycleGraph n).Adj a (a + ⟨1 % n, Nat.mod_lt 1 (Nat.lt_of_lt_of_le (by decide) hn)⟩)
  | 0, hn, _ => by omega
  | 1, hn, _ => by omega
  | m + 2, hn, a => by
    rw [SimpleGraph.cycleGraph_adj]
    right
    have h1 : (⟨1 % (m + 2), Nat.mod_lt 1 (Nat.lt_of_lt_of_le (by decide) hn)⟩ :
        Fin (m + 2)) = 1 := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact add_sub_cancel_left a 1

private theorem sum_fin_eq_sum_range (m : ℕ) (g : ℕ → ℕ) :
    (∑ i : Fin m, g i.val) = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]; simp [ih]

private theorem sum_fin_two_mul (t : ℕ) (g : ℕ → ℕ) :
    (∑ i : Fin (2 * t), g i.val) = ∑ s : Fin t, (g (2 * s.val) + g (2 * s.val + 1)) := by
  rw [sum_fin_eq_sum_range, sum_fin_eq_sum_range t (fun s ↦ g (2 * s) + g (2 * s + 1))]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

private theorem sum_odd_fin_left (m : ℕ) (g : ℕ → ℕ) :
    (∑ v : Fin (2 * m + 1), g v.val) =
      (∑ s : Fin m, (g (2 * s.val) + g (2 * s.val + 1))) + g (2 * m) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, sum_fin_two_mul]

private theorem sum_odd_fin_right (m : ℕ) (g : ℕ → ℕ) :
    (∑ v : Fin (2 * m + 1), g v.val) =
      g 0 + ∑ s : Fin m, (g (2 * s.val + 1) + g (2 * s.val + 2)) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, sum_fin_two_mul m (fun r ↦ g (r + 1)), add_assoc]

/-- Exact $v$-function of an odd cycle `cycleGraph n` ($n \ge 3$, `Odd n`):
$v_{C_n}(k) = n(k - 1)$ for every `1 ≤ k`. -/
theorem diagNu_odd_cycle {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (K : Type*) [CommRing K]
    [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu (SimpleGraph.cycleGraph n) K k = n * (k - 1) := by
  refine le_antisymm ?_ ?_
  · rw [diagNu_le_iff (SimpleGraph.cycleGraph n) K hk, varsMaximalIdeal_pow_le_iff]
    intro d hd
    obtain ⟨m, rfl⟩ := hodd
    let oneF : Fin (2 * m + 1) :=
      ⟨1 % (2 * m + 1), Nat.mod_lt 1 (Nat.lt_of_lt_of_le (by decide) hn)⟩
    have honeF : oneF.val = 1 := Nat.mod_eq_of_lt (by omega)
    let col : Fin (2 * m + 1) → ℕ := fun v ↦ d (Sum.inl v) + d (Sum.inr v)
    let g : ℕ → ℕ := fun r ↦ col ⟨r % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
    have hg_fin : ∀ v : Fin (2 * m + 1), g v.val = col v := fun v ↦ by
      dsimp only [g]; congr 1; ext; exact Nat.mod_eq_of_lt v.isLt
    have hdeg : (∑ v : Fin (2 * m + 1), g v.val) = d.degree := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hg_fin v]
    by_cases hL : ∃ s : Fin m, 2 * (k - 1) + 1 ≤ g (2 * s.val) + g (2 * s.val + 1)
    · obtain ⟨s, hs⟩ := hL
      have hslt := s.isLt
      let a : Fin (2 * m + 1) := ⟨2 * s.val, by omega⟩
      have ha1 : a + oneF = ⟨2 * s.val + 1, by omega⟩ := by
        rw [Fin.ext_iff, Fin.val_add, honeF]
        dsimp only [a]
        exact Nat.mod_eq_of_lt (by omega)
      have hsum : 2 * (k - 1) + 1 ≤
          d (Sum.inl a) + d (Sum.inl (a + oneF)) + d (Sum.inr a) + d (Sum.inr (a + oneF)) := by
        have hga : g (2 * s.val) = d (Sum.inl a) + d (Sum.inr a) := hg_fin a
        have ha1_val : (a + oneF).val = 2 * s.val + 1 := congrArg Fin.val ha1
        have hga1 : g (2 * s.val + 1) = d (Sum.inl (a + oneF)) + d (Sum.inr (a + oneF)) := by
          rw [← ha1_val]; exact hg_fin (a + oneF)
        omega
      exact monomial_mem_of_edge_sum_ge K (cycleGraph_adj_add_one hn a) d k hsum
    · by_cases hR : ∃ s : Fin m, 2 * (k - 1) + 1 ≤ g (2 * s.val + 1) + g (2 * s.val + 2)
      · obtain ⟨s, hs⟩ := hR
        have hslt := s.isLt
        let a : Fin (2 * m + 1) := ⟨2 * s.val + 1, by omega⟩
        have ha1 : a + oneF = ⟨2 * s.val + 2, by omega⟩ := by
          rw [Fin.ext_iff, Fin.val_add, honeF]
          dsimp only [a]
          exact Nat.mod_eq_of_lt (by omega)
        have hsum : 2 * (k - 1) + 1 ≤
            d (Sum.inl a) + d (Sum.inl (a + oneF)) + d (Sum.inr a) + d (Sum.inr (a + oneF)) := by
          have hga1 : g (2 * s.val + 1) = d (Sum.inl a) + d (Sum.inr a) := hg_fin a
          have ha1_val : (a + oneF).val = 2 * s.val + 2 := congrArg Fin.val ha1
          have hga2 : g (2 * s.val + 2) = d (Sum.inl (a + oneF)) + d (Sum.inr (a + oneF)) := by
            rw [← ha1_val]; exact hg_fin (a + oneF)
          omega
        exact monomial_mem_of_edge_sum_ge K (cycleGraph_adj_add_one hn a) d k hsum
      · push Not at hL hR
        have hsumL : ∑ s : Fin m, (g (2 * s.val) + g (2 * s.val + 1)) ≤ 2 * m * (k - 1) := by
          have h1 : ∑ s : Fin m, (g (2 * s.val) + g (2 * s.val + 1)) ≤
              ∑ _s : Fin m, (2 * (k - 1)) :=
            Finset.sum_le_sum fun s _ ↦ Nat.le_of_lt_succ (hL s)
          refine h1.trans_eq ?_
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
        have hsumR : ∑ s : Fin m, (g (2 * s.val + 1) + g (2 * s.val + 2)) ≤ 2 * m * (k - 1) := by
          have h1 : ∑ s : Fin m, (g (2 * s.val + 1) + g (2 * s.val + 2)) ≤
              ∑ _s : Fin m, (2 * (k - 1)) :=
            Finset.sum_le_sum fun s _ ↦ Nat.le_of_lt_succ (hR s)
          refine h1.trans_eq ?_
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
        have htotL := sum_odd_fin_left m g
        have htotR := sum_odd_fin_right m g
        have hlast : k ≤ g (2 * m) := by
          have : (2 * m + 1) * (k - 1) + 1 ≤ d.degree := hd
          have : (2 * m + 1) * (k - 1) = 2 * m * (k - 1) + (k - 1) := by ring
          omega
        have hzero : k ≤ g 0 := by
          have : (2 * m + 1) * (k - 1) + 1 ≤ d.degree := hd
          have : (2 * m + 1) * (k - 1) = 2 * m * (k - 1) + (k - 1) := by ring
          omega
        let a : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
        have ha1 : a + oneF = ⟨0, by omega⟩ := by
          rw [Fin.ext_iff, Fin.val_add, honeF]
          simp [a]
        have hsum : 2 * (k - 1) + 1 ≤
            d (Sum.inl a) + d (Sum.inl (a + oneF)) + d (Sum.inr a) + d (Sum.inr (a + oneF)) := by
          have hga : g (2 * m) = d (Sum.inl a) + d (Sum.inr a) := hg_fin a
          have ha1_val : (a + oneF).val = 0 := congrArg Fin.val ha1
          have hg0 : g 0 = d (Sum.inl (a + oneF)) + d (Sum.inr (a + oneF)) := by
            rw [← ha1_val]; exact hg_fin (a + oneF)
          omega
        exact monomial_mem_of_edge_sum_ge K (cycleGraph_adj_add_one hn a) d k hsum
  · simpa only [Fintype.card_fin] using card_mul_pred_le_diagNu (SimpleGraph.cycleGraph n) K hk

/-- Exact diagonal $F$-threshold of an odd cycle `cycleGraph n` ($n \ge 3$, `Odd n`):
$c_{C_n}(\mathfrak{m}) = n$. -/
theorem diagFThreshold_odd_cycle {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (K : Type*) [CommRing K]
    [Nontrivial K] :
    diagFThreshold (SimpleGraph.cycleGraph n) K = (n : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq (SimpleGraph.cycleGraph n) K
    (fun hk ↦ diagNu_odd_cycle hn hodd K hk)

end GeneralLowerBoundAndCycles

end Papers.arxiv_2608_28083
