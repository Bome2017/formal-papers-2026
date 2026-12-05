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

public import Papers.arxiv_2609_35213.CoveringAndSpectral
public import Papers.arxiv_2609_35213.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_35213.SpectralApprox
import Papers.arxiv_2609_35213.TreeBridgeTails
import Papers.arxiv_2609_35213.TreeReturnAsymptotics

/-!
# Sharp Height Phase Transition for Random Walk Bridges on Ramanujan Graphs

This module formalizes the height phase transition of random walk bridges from Itai Benjamini,
*Very sharp distance and range transitions for random walk bridges on Ramanujan graphs*
(`arXiv:2609.35213`), covering `\label{eq:heightmixweight}`, `\label{eq:heightcoupling}`,
`\label{eq:heightcenterratio}`, all three regimes of Theorem `thm:height`
(`\label{eq:heightweight}`), and the linear-scale corollary (`m / \log N \to C`), proved under
standard Lean axioms.

## Main declarations

- **Critical mixture weight and `\label{eq:heightmixweight}`**:
  `criticalWeight`, `criticalWeight_def`, `criticalWeight_nonneg`, `criticalWeight_le_one`,
  `criticalWeight_pos`, `criticalWeight_lt_one`,
  `tendsto_bridgeProb_closedLiftEvent_sub_criticalWeight`.
- **Tree ball radius and height coupling (`\label{eq:heightcoupling}`)**:
  `treeBallRadius_le_log_div`, `tendsto_bridgeProb_closedLift_diff_maxDist_div`,
  `tendsto_bridgeProb_closedLift_diff_maxDist`.
- **Critical-center odds ratio and offset regimes (`\label{eq:heightcenterratio}`)**:
  `tendsto_criticalCenter_div_log`, `tendsto_treeReturnProb_div_stationaryWeight_ratio`,
  `tendsto_criticalWeight_one_of_sub_tendsto_atBot`,
  `tendsto_criticalWeight_zero_of_sub_tendsto_atTop`,
  `tendsto_criticalWeight_of_sub_tendsto_nhds`.
- **Theorem `thm:height` and `m / \log N \to C` corollary**:
  `theorem_height_subcritical`, `theorem_height_supercritical`, `theorem_height_window`,
  `theorem_height`, `theorem_height_ratio_corollary`.

## Source correspondence

Corresponds to Section 2 (`\label{thm:height}`, `\label{eq:heightweight}`, and the
$m / \log N \to C$ corollary on lines 175--204) and Section 4 (`Proof of Theorem~\ref{thm:height}`,
including `\label{eq:heightmixweight}`, `\label{eq:heightcoupling}`, and
`\label{eq:heightcenterratio}`, lines 631--670) of
`R-bridges.tex` (`arXiv:2609.35213`).

-/

public section

namespace Papers.arxiv_2609_35213

open Filter Finset SimpleGraph
open scoped Topology

/-! ### 1. Bridge-Event Utilities and Critical Mixture Weight -/

section CriticalWeight

private lemma bridgeProb_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (E : Set (WalkOfLength G o o m)) : 0 ≤ bridgeProb G o m E := by
  classical rw [bridgeProb_def]; positivity

private lemma bridgeProb_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (E : Set (WalkOfLength G o o m)) : bridgeProb G o m E ≤ 1 := by
  classical
  rw [bridgeProb_def]
  rcases Nat.eq_zero_or_pos (bridgeCount G o m) with h0 | _
  · simp [h0]
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    rw [bridgeCount_def, walkCount_def]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ

private lemma bridgeProb_mono {V : Type*} [Fintype V] {G : SimpleGraph V} {o : V} {m : ℕ}
    {E F : Set (WalkOfLength G o o m)} (hEF : E ⊆ F) :
    bridgeProb G o m E ≤ bridgeProb G o m F := by
  classical
  rw [bridgeProb_def, bridgeProb_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun w hw ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact hEF hw

private lemma bridgeProb_compl {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] (E : Set (WalkOfLength G o o m)) :
    bridgeProb G o m Eᶜ = 1 - bridgeProb G o m E := by
  classical
  have hpos : (0 : ℝ) < bridgeCount G o m := Nat.cast_pos.mpr (bridgeCount_pos G o m)
  rw [bridgeProb_def, bridgeProb_def, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
  have hsum : (Finset.univ.filter (· ∈ Eᶜ)).card + (Finset.univ.filter (· ∈ E)).card =
      Fintype.card (WalkOfLength G o o m) := by
    have heq : (Finset.univ.filter (· ∈ Eᶜ)) = Finset.univ.filter (fun w ↦ ¬ w ∈ E) := rfl
    rw [heq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [bridgeCount_def, walkCount_def]
  exact_mod_cast hsum

private lemma bridgeProb_union_le {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (E F : Set (WalkOfLength G o o m)) :
    bridgeProb G o m (E ∪ F) ≤ bridgeProb G o m E + bridgeProb G o m F := by
  classical
  rw [bridgeProb_def, bridgeProb_def, bridgeProb_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (· ∈ E ∪ F) ⊆
      Finset.univ.filter (· ∈ E) ∪ Finset.univ.filter (· ∈ F) := fun w hw ↦ by
    simpa only [Finset.mem_filter, Finset.mem_univ, Set.mem_union, true_and,
      Finset.mem_union] using hw
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma abs_bridgeProb_sub_le {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (E F : Set (WalkOfLength G o o m)) :
    |bridgeProb G o m E - bridgeProb G o m F| ≤
      bridgeProb G o m (E \ F) + bridgeProb G o m (F \ E) := by
  have h1 := (bridgeProb_mono (fun x hx ↦ by
    by_cases h : x ∈ F <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩] : E ⊆ F ∪ (E \ F))).trans
    (bridgeProb_union_le G o m F (E \ F))
  have h2 := (bridgeProb_mono (fun x hx ↦ by
    by_cases h : x ∈ E <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩] : F ⊆ E ∪ (F \ E))).trans
    (bridgeProb_union_le G o m E (F \ E))
  have := bridgeProb_nonneg G o m (E \ F)
  have := bridgeProb_nonneg G o m (F \ E)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma closedLiftEvent_bridgeProb_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hR : IsRamanujan G D) (hD : 3 ≤ D) (o : V) {m : ℕ}
    (hm : Even m) :
    0 < bridgeProb G o m (closedLiftEvent hR.isRegularOfDegree (by omega) o m) := by
  rw [bridgeProb_closedLiftEvent hR.isRegularOfDegree (by omega) o hm]
  exact div_pos (treeReturnProb_even_pos hD hm)
    (returnProb_pos_of_even hR.isRegularOfDegree (by omega) o hm)

/-- Critical-center mixture weight $\theta_N = t_m / (s_N + t_m)$ balancing tree return paths
against stationary global returns. -/
noncomputable def criticalWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (D m : ℕ) : ℝ :=
  treeReturnProb D m / (stationaryWeight G + treeReturnProb D m)

/-- Definitional expansion of `criticalWeight`. -/
theorem criticalWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) (D m : ℕ) :
    criticalWeight G D m = treeReturnProb D m / (stationaryWeight G + treeReturnProb D m) := by rfl

/-- Nonnegativity $0 \le \theta_N$ of `criticalWeight`. -/
theorem criticalWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (D m : ℕ) :
    0 ≤ criticalWeight G D m := by
  rw [criticalWeight_def]
  exact div_nonneg (treeReturnProb_nonneg D m)
    (add_nonneg (stationaryWeight_nonneg G) (treeReturnProb_nonneg D m))

/-- Upper bound $\theta_N \le 1$ on `criticalWeight`. -/
theorem criticalWeight_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (D m : ℕ) :
    criticalWeight G D m ≤ 1 := by
  rw [criticalWeight_def]
  rcases eq_or_lt_of_le (add_nonneg (stationaryWeight_nonneg G) (treeReturnProb_nonneg D m)) with
    h0 | hpos
  · simp [← h0]
  · rw [div_le_one hpos]; linarith [stationaryWeight_nonneg G]

/-- Strict positivity $0 < \theta_N$ for $3 \le D$ and even `m`. -/
theorem criticalWeight_pos {V : Type*} [Fintype V] (G : SimpleGraph V) {D m : ℕ} (hD : 3 ≤ D)
    (hm : Even m) : 0 < criticalWeight G D m := by
  rw [criticalWeight_def]
  have ht := treeReturnProb_even_pos hD hm
  exact div_pos ht (add_pos_of_nonneg_of_pos (stationaryWeight_nonneg G) ht)

/-- Strict upper bound $\theta_N < 1$ for nonempty `V`, $3 \le D$, and even `m`. -/
theorem criticalWeight_lt_one {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {D m : ℕ} (hD : 3 ≤ D) (hm : Even m) : criticalWeight G D m < 1 := by
  rw [criticalWeight_def]
  have hs := stationaryWeight_pos G
  have ht := treeReturnProb_even_pos hD hm
  rw [div_lt_one (add_pos hs ht)]; linarith

private lemma tendsto_abs_returnProb_sub_stationaryWeight_sub_treeReturnProb_div
    {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    {V : ι → Type*} [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_pos : ∀ᶠ i in l, 1 ≤ m i)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ)) :
    Tendsto
      (fun i ↦
        |returnProb (G i) (o i) (m i) - stationaryWeight (G i) - treeReturnProb D (m i)| /
          treeReturnProb D (m i))
      l (𝓝 0) := by
  obtain ⟨ε₀, hε₀_nonneg, hε₀_lim, hε₀_bd⟩ := lemma_approx hD hc hB o hR hvt hgirth hcard
  obtain ⟨cD, _, hcD_pos, _, hcD_bd⟩ := exists_treeReturnProb_even_bounds hD
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hmul_lim :
      Tendsto (fun i ↦ (ε₀ i * (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2)) / cD)
        l (𝓝 0) := by
    have h0 := ((tendsto_const_nhds (x := (2 * B) ^ ((3 : ℝ) / 2))).mul hε₀_lim).div_const cD
    rw [mul_zero, zero_div] at h0
    refine h0.congr' ?_
    filter_upwards [hL_atTop.eventually_ge_atTop 0] with i hLi
    have hpow : (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2) =
        (2 * B) ^ ((3 : ℝ) / 2) * Real.log (Fintype.card (V i) : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.mul_rpow (by positivity) hLi
    rw [hpow]; ring
  refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦
      div_nonneg (abs_nonneg _) (treeReturnProb_nonneg D (m i))) ?_ hmul_lim
  filter_upwards [hL_atTop.eventually_ge_atTop (1 / B), hm_even, hm_pos, hm_ub]
    with i hLi hev hpos hle
  have h1BL : 1 ≤ B * Real.log (Fintype.card (V i) : ℝ) := (div_le_iff₀' hB).mp hLi
  have htr_pos : 0 < treeReturnProb D (m i) := treeReturnProb_even_pos hD hev
  have happ := hε₀_bd i (m i) hpos hle
  rw [trivialSpectralTerm_eq_stationaryWeight_of_even (G i) hev] at happ
  have hrpow_le : ((m i : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
      (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hden_pos : 0 < ((m i : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [div_le_div_iff₀ htr_pos hcD_pos]
  calc
    |returnProb (G i) (o i) (m i) - stationaryWeight (G i) - treeReturnProb D (m i)| * cD
        ≤ (ε₀ i * rho D ^ m i) * cD := mul_le_mul_of_nonneg_right happ hcD_pos.le
    _ = (ε₀ i * ((m i : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
          (cD * (rho D ^ m i / ((m i : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
          field_simp [hden_pos.ne']
    _ ≤ (ε₀ i * (2 * B * Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2)) *
          treeReturnProb D (m i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (hε₀_nonneg i))
            (hcD_bd (m i) hev).1
            (mul_nonneg hcD_pos.le (div_nonneg (pow_nonneg (rho_pos hD).le _) hden_pos.le))
            (mul_nonneg (hε₀_nonneg i) (Real.rpow_nonneg (by linarith) _))

/-- Equation `\eqref{eq:heightmixweight}` (`R-bridges.tex`, lines 633--636): the bridge
probability of a closed lift satisfies
$\mathbb{P}^{\mathrm{br}}_{N,m}(\mathcal{C}_m) = \theta_N + o(1)$ uniformly for even
$1 \le m \le B \log N$. -/
theorem tendsto_bridgeProb_closedLiftEvent_sub_criticalWeight {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*}
    [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
    (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_pos : ∀ᶠ i in l, 1 ≤ m i)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ)) :
    Tendsto
      (fun i ↦
        bridgeProb (G i) (o i) (m i)
          (closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i)) -
          criticalWeight (G i) D (m i))
      l (𝓝 0) := by
  have hrel := tendsto_abs_returnProb_sub_stationaryWeight_sub_treeReturnProb_div hD hc hB o hR
    hvt hgirth hcard hm_even hm_pos hm_ub
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ norm_nonneg _) ?_ hrel
  filter_upwards [hm_even] with i hev
  rw [Real.norm_eq_abs, bridgeProb_closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) hev,
    criticalWeight_def]
  have ht_pos : 0 < treeReturnProb D (m i) := treeReturnProb_even_pos hD hev
  have hu_ge : treeReturnProb D (m i) ≤ returnProb (G i) (o i) (m i) :=
    treeReturnProb_le_returnProb (hR i).isRegularOfDegree (by omega) (o i) (m i)
  have hu_pos : 0 < returnProb (G i) (o i) (m i) := lt_of_lt_of_le ht_pos hu_ge
  have hst_pos : 0 < stationaryWeight (G i) + treeReturnProb D (m i) :=
    add_pos_of_nonneg_of_pos (stationaryWeight_nonneg (G i)) ht_pos
  have hdiff :
      treeReturnProb D (m i) / returnProb (G i) (o i) (m i) -
          treeReturnProb D (m i) / (stationaryWeight (G i) + treeReturnProb D (m i)) =
        -(treeReturnProb D (m i) *
          (returnProb (G i) (o i) (m i) - stationaryWeight (G i) - treeReturnProb D (m i))) /
          (returnProb (G i) (o i) (m i) * (stationaryWeight (G i) + treeReturnProb D (m i))) := by
    field_simp [hu_pos.ne', hst_pos.ne']; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos ht_pos, abs_of_pos (mul_pos hu_pos hst_pos)]
  have hden_le : treeReturnProb D (m i) * treeReturnProb D (m i) ≤
      returnProb (G i) (o i) (m i) * (stationaryWeight (G i) + treeReturnProb D (m i)) :=
    mul_le_mul hu_ge (by linarith [stationaryWeight_nonneg (G i)]) ht_pos.le hu_pos.le
  calc
    treeReturnProb D (m i) *
        |returnProb (G i) (o i) (m i) - stationaryWeight (G i) - treeReturnProb D (m i)| /
        (returnProb (G i) (o i) (m i) * (stationaryWeight (G i) + treeReturnProb D (m i)))
        ≤ treeReturnProb D (m i) *
            |returnProb (G i) (o i) (m i) - stationaryWeight (G i) - treeReturnProb D (m i)| /
            (treeReturnProb D (m i) * treeReturnProb D (m i)) :=
          div_le_div_of_nonneg_left (mul_nonneg ht_pos.le (abs_nonneg _))
            (mul_pos ht_pos ht_pos) hden_le
    _ = |returnProb (G i) (o i) (m i) - stationaryWeight (G i) - treeReturnProb D (m i)| /
          treeReturnProb D (m i) := by field_simp [ht_pos.ne']

end CriticalWeight

/-! ### 2. Tree Ball Radius Bound and Height Coupling (`\label{eq:heightcoupling}`) -/

section HeightCoupling

/-- Logarithmic upper bound on the injective tree-ball radius $R_N = \lfloor (g_N - 2) / 2 \rfloor$:
$R_N \le \log |V| / \log(D - 1)$ for any non-acyclic finite $D$-regular graph with $3 \le D$. -/
theorem treeBallRadius_le_log_div {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 3 ≤ D)
    (hacyc : ¬ G.IsAcyclic) :
    (treeBallRadius G : ℝ) ≤ Real.log (Fintype.card V : ℝ) / Real.log ((D : ℝ) - 1) := by
  have hpow : ((D - 1 : ℕ) ^ treeBallRadius G : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast pow_treeBallRadius_le_card hreg hD hacyc
  have hDm1_eq : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  have hD_real : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog_pos : 0 < Real.log ((D : ℝ) - 1) := Real.log_pos (by linarith)
  have hpow_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) ^ treeBallRadius G := by
    rw [hDm1_eq]; exact pow_pos (by linarith) _
  have hlog_le := Real.log_le_log hpow_pos hpow
  rw [Real.log_pow, hDm1_eq] at hlog_le
  exact (le_div_iff₀ hlog_pos).mpr hlog_le

private lemma eventually_div_four_mul_log_le_treeBallRadius {ι : Type*} {l : Filter ι}
    {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∀ᶠ i in l, (c / 4) * Real.log (Fintype.card (V i) : ℝ) ≤ (treeBallRadius (G i) : ℝ) := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  filter_upwards [hL_atTop.eventually_ge_atTop (6 / c)] with i hi
  have hcL : 6 ≤ c * Real.log (Fintype.card (V i) : ℝ) := (div_le_iff₀' hc).mp hi
  have hg_nat : 6 ≤ (G i).girth := by
    exact_mod_cast (by linarith [hgirth i] : (5 : ℝ) < ((G i).girth : ℝ))
  have hnat_div : (G i).girth - 3 ≤ 2 * treeBallRadius (G i) := by rw [treeBallRadius_def]; omega
  have h1 : (((G i).girth - 3 : ℕ) : ℝ) ≤ ((2 * treeBallRadius (G i) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat_div
  rw [Nat.cast_sub (by omega : 3 ≤ (G i).girth), Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_ofNat] at h1
  linarith [hgirth i]

private lemma eventually_div_four_mul_log_le_girth_div_two {ι : Type*} {l : Filter ι}
    {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∀ᶠ i in l, (c / 4) * Real.log (Fintype.card (V i) : ℝ) ≤ (((G i).girth / 2 : ℕ) : ℝ) := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  filter_upwards [hL_atTop.eventually_ge_atTop (2 / c)] with i hi
  have hcL : 2 ≤ c * Real.log (Fintype.card (V i) : ℝ) := (div_le_iff₀' hc).mp hi
  have hg_nat : 2 ≤ (G i).girth := by
    exact_mod_cast (by linarith [hgirth i] : (1 : ℝ) < ((G i).girth : ℝ))
  have hnat_div : (G i).girth - 1 ≤ 2 * ((G i).girth / 2) := by omega
  have h1 : (((G i).girth - 1 : ℕ) : ℝ) ≤ ((2 * ((G i).girth / 2) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat_div
  rw [Nat.cast_sub (by omega : 1 ≤ (G i).girth), Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat] at h1
  linarith [hgirth i]

private lemma bridgeProb_closedLift_diff_maxDist_le_of_even {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hR : IsRamanujan G D) (hD : 3 ≤ D)
    (o : V) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) :
    bridgeProb G o m
        {w | w ∈ closedLiftEvent hR.isRegularOfDegree (by omega) o m ∧
          bridgeMaxDist w ≠ liftedMaxDist hR.isRegularOfDegree (by omega) o w} ≤
      bridgeProb G o m (closedLiftEvent hR.isRegularOfDegree (by omega) o m) *
        (128 * Real.exp (-(1 / 27 : ℝ) * (treeBallRadius G : ℝ) ^ 2 / (m : ℝ))) := by
  have hm_eq : m = 2 * (m / 2) := by obtain ⟨k, hk⟩ := hm; omega
  set n := m / 2
  have hn : 1 ≤ n := by omega
  clear_value n
  subst hm_eq
  have hsub :
      {w : WalkOfLength G o o (2 * n) |
          w ∈ closedLiftEvent hR.isRegularOfDegree (by omega) o (2 * n) ∧
            bridgeMaxDist w ≠ liftedMaxDist hR.isRegularOfDegree (by omega) o w} ⊆
        {w | ∃ hw : w ∈ closedLiftEvent hR.isRegularOfDegree (by omega) o (2 * n),
          (treeBallRadius G : ℝ) ≤ (treeBridgeMaxDist (closedLiftToTreeBridge hw) : ℝ)} := by
    rintro w ⟨hw, hne⟩
    refine ⟨hw, ?_⟩
    rw [treeBridgeMaxDist_closedLiftToTreeBridge]
    have hgt : treeBallRadius G < liftedMaxDist hR.isRegularOfDegree (by omega) o w := by
      by_contra! hle
      exact hne (bridgeMaxDist_eq_liftedMaxDist_of_le hR.isRegularOfDegree (by omega)
        (hR.not_isAcyclic hD) hle)
    exact_mod_cast hgt.le
  have hmono := bridgeProb_mono hsub
  have hinter := bridgeProb_closedLiftEvent_inter hR.isRegularOfDegree (by omega) o n
    (fun tb ↦ (treeBallRadius G : ℝ) ≤ (treeBridgeMaxDist tb : ℝ))
  rw [hinter] at hmono
  refine hmono.trans (mul_le_mul_of_nonneg_left ?_ (bridgeProb_nonneg G o (2 * n) _))
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr hn_pos
  let A : ℝ := (treeBallRadius G : ℝ) / Real.sqrt (2 * (n : ℝ))
  have hupper := treeBridgeHeight_upper_all hD hn (div_nonneg (Nat.cast_nonneg _) hsqrt_pos.le)
    (A := A)
  have hA_eq : A * Real.sqrt (2 * (n : ℝ)) = (treeBallRadius G : ℝ) :=
    div_mul_cancel₀ _ hsqrt_pos.ne'
  have hA_sq : -(1 / 27 : ℝ) * A ^ 2 =
      -(1 / 27 : ℝ) * (treeBallRadius G : ℝ) ^ 2 / ((2 * n : ℕ) : ℝ) := by
    dsimp [A]; rw [div_pow, Real.sq_sqrt hn_pos.le]; push_cast; ring
  rwa [hA_eq, hA_sq] at hupper

/-- Conditional tree-coupling bound (`\label{eq:heightcoupling}`, `R-bridges.tex`, lines 639--643):
conditional on `closedLiftEvent`, the probability that $H_m \neq \widetilde{H}_m$ tends to zero. -/
theorem tendsto_bridgeProb_closedLift_diff_maxDist_div {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*}
    [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
    (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_pos : ∀ᶠ i in l, 1 ≤ m i)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ)) :
    Tendsto
      (fun i ↦
        bridgeProb (G i) (o i) (m i)
          {w | w ∈ closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i) ∧
            bridgeMaxDist w ≠ liftedMaxDist (hR i).isRegularOfDegree (by omega) (o i) w} /
          bridgeProb (G i) (o i) (m i)
            (closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i)))
      l (𝓝 0) := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hR_lb := eventually_div_four_mul_log_le_treeBallRadius hc hgirth hcard
  have hexp_lim :
      Tendsto (fun i ↦ 128 * Real.exp (-(c ^ 2 / (432 * B)) * Real.log (Fintype.card (V i) : ℝ)))
        l (𝓝 0) := by
    have hcoeff : -(c ^ 2 / (432 * B)) < 0 := neg_lt_zero.mpr (by positivity)
    simpa using (Real.tendsto_exp_atBot.comp (hL_atTop.const_mul_atTop_of_neg hcoeff)).const_mul 128
  refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦
    div_nonneg (bridgeProb_nonneg _ _ _ _) (bridgeProb_nonneg _ _ _ _)) ?_ hexp_lim
  filter_upwards [hL_atTop.eventually_gt_atTop 0, hR_lb, hm_even, hm_pos, hm_ub]
    with i hLi hRi hev hpos hmle
  have hm2 : 2 ≤ m i := by obtain ⟨k, hk⟩ := hev; omega
  have hm_posR : (0 : ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
  have hp_pos := closedLiftEvent_bridgeProb_pos (hR i) hD (o i) hev
  have hdiv := (div_le_iff₀' hp_pos).mpr
    (bridgeProb_closedLift_diff_maxDist_le_of_even (hR i) hD (o i) hev hm2)
  refine hdiv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hsq : (c / 4 * Real.log (Fintype.card (V i) : ℝ)) ^ 2 ≤ (treeBallRadius (G i) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hRi 2
  have hquot : (c / 4 * Real.log (Fintype.card (V i) : ℝ)) ^ 2 /
      (B * Real.log (Fintype.card (V i) : ℝ)) ≤ (treeBallRadius (G i) : ℝ) ^ 2 / (m i : ℝ) :=
    div_le_div₀ (by positivity) hsq hm_posR hmle
  have hquot' : c ^ 2 / (16 * B) * Real.log (Fintype.card (V i) : ℝ) ≤
      (treeBallRadius (G i) : ℝ) ^ 2 / (m i : ℝ) := by
    refine le_trans ?_ hquot
    field_simp [hB.ne', hLi.ne']; norm_num
  rw [show -(1 / 27 : ℝ) * (treeBallRadius (G i) : ℝ) ^ 2 / (m i : ℝ) =
    -(1 / 27 : ℝ) * ((treeBallRadius (G i) : ℝ) ^ 2 / (m i : ℝ)) by ring]
  have hquot'' := mul_le_mul_of_nonneg_left hquot' (by norm_num : (0 : ℝ) ≤ 1 / 27)
  rw [show (1 / 27 : ℝ) * (c ^ 2 / (16 * B) * Real.log (Fintype.card (V i) : ℝ)) =
    (c ^ 2 / (432 * B)) * Real.log (Fintype.card (V i) : ℝ) by ring] at hquot''
  linarith

/-- Joint tree-coupling vanishing (`\label{eq:heightcoupling}`, `R-bridges.tex`, lines 639--643):
the bridge probability that the lift closes and $H_m \neq \widetilde{H}_m$ tends to zero. -/
theorem tendsto_bridgeProb_closedLift_diff_maxDist {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*}
    [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
    (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_pos : ∀ᶠ i in l, 1 ≤ m i)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ)) :
    Tendsto
      (fun i ↦
        bridgeProb (G i) (o i) (m i)
          {w | w ∈ closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i) ∧
            bridgeMaxDist w ≠ liftedMaxDist (hR i).isRegularOfDegree (by omega) (o i) w})
      l (𝓝 0) := by
  have hcond := tendsto_bridgeProb_closedLift_diff_maxDist_div hD hc hB o hR hgirth hcard hm_even
    hm_pos hm_ub
  refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ bridgeProb_nonneg _ _ _ _) ?_ hcond
  filter_upwards [hm_even] with i hev
  exact (le_div_iff₀ (closedLiftEvent_bridgeProb_pos (hR i) hD (o i) hev)).mpr
    (mul_le_of_le_one_right (bridgeProb_nonneg _ _ _ _) (bridgeProb_le_one _ _ _ _))

end HeightCoupling

/-! ### 3. Critical-Center Odds Ratio and Window Limits (`\label{eq:heightcenterratio}`) -/

section CriticalOddsRatio

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  refine h1.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
  dsimp only [Function.comp_def]
  rw [pow_one, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

/-- Uniform first-order scaling of the critical center: $m_N^* / \log N \to \gamma^{-1}$ as
$N \to \infty$, uniformly across arbitrary vertex-transitive or general graphs `G i` (since
$1 \le a_N \le 2$). -/
theorem tendsto_criticalCenter_div_log {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    Tendsto
      (fun i ↦
        criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)) /
          Real.log (Fintype.card (V i) : ℝ))
      l (𝓝 (gamma D)⁻¹) := by
  have hN_real : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hcard
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp hN_real
  have hloglog := tendsto_log_log_div_log_atTop.comp hN_real
  have hγ_pos : 0 < gamma D := gamma_pos hD
  have hb_pos : 0 < treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) :=
    mul_pos (treeReturnConst_pos hD) (Real.rpow_pos_of_pos hγ_pos _)
  let M : ℝ := max |Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / 2)|
    |Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2))|
  have hconst_err :
      Tendsto
        (fun i ↦
          Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / bipartiteFactor (G i)) /
            Real.log (Fintype.card (V i) : ℝ))
        l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hM_lim : Tendsto (fun i ↦ M / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M)).mul hL_atTop.inv_tendsto_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ norm_nonneg _) ?_ hM_lim
    filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLi]
    refine div_le_div_of_nonneg_right ?_ hLi.le
    have hlo : treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / 2 ≤
        treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / bipartiteFactor (G i) :=
      div_le_div_of_nonneg_left hb_pos.le (bipartiteFactor_pos (G i)) (bipartiteFactor_le_two (G i))
    have hhi : treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / bipartiteFactor (G i) ≤
        treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) :=
      div_le_self hb_pos.le (one_le_bipartiteFactor (G i))
    have hlog_lo := Real.log_le_log (div_pos hb_pos two_pos) hlo
    have hlog_hi := Real.log_le_log (div_pos hb_pos (bipartiteFactor_pos (G i))) hhi
    have hM1 : |Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / 2)| ≤ M := le_max_left _ _
    have hM2 : |Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2))| ≤ M := le_max_right _ _
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / 2))],
      by linarith [le_abs_self (Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2)))]⟩
  have hlim :
      Tendsto
        (fun i ↦
          (1 - (3 / 2 : ℝ) *
              (Real.log (Real.log (Fintype.card (V i) : ℝ)) / Real.log (Fintype.card (V i) : ℝ)) +
            Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / bipartiteFactor (G i)) /
              Real.log (Fintype.card (V i) : ℝ)) /
            gamma D)
        l (𝓝 (gamma D)⁻¹) := by
    have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hloglog.const_mul (3 / 2 : ℝ))).add
      hconst_err
    simpa [one_div] using hnum.div_const (gamma D)
  refine hlim.congr' ?_
  filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
  rw [criticalCenter_def]
  field_simp [hγ_pos.ne', hLi.ne']

/-- Equation `\eqref{eq:heightcenterratio}` (`R-bridges.tex`, lines 658--661): uniformly along
even bridge lengths $m_i \to \infty$,
$$\frac{t_m / s_N}{(\log N / (\gamma m))^{3/2} e^{-\gamma (m - m_N^*)}} \longrightarrow 1.$$ -/
theorem tendsto_treeReturnProb_div_stationaryWeight_ratio {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_atTop : Tendsto m l atTop) :
    Tendsto
      (fun i ↦
        (treeReturnProb D (m i) / stationaryWeight (G i)) /
          ((Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
            Real.exp
              (-gamma D * ((m i : ℝ) -
                criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))))))
      l (𝓝 1) := by
  have hm_half : Tendsto (fun i ↦ m i / 2) l atTop := by
    rw [tendsto_atTop] at hm_atTop ⊢
    intro b
    filter_upwards [hm_atTop (2 * b)] with i hi
    omega
  refine ((treeReturnProb_even_asymptotic hD).comp hm_half).congr' ?_
  filter_upwards [hcard.eventually_ge_atTop 2, hm_even, hm_atTop.eventually_ge_atTop 2]
    with i hN2 hev hm2
  obtain ⟨k, hk⟩ := hev
  have hm_eq : 2 * (m i / 2) = m i := by omega
  have hm_real_eq : 2 * ((m i / 2 : ℕ) : ℝ) = (m i : ℝ) := by exact_mod_cast hm_eq
  dsimp only [Function.comp_def]
  rw [hm_eq, hm_real_eq]
  have hN1 : (1 : ℝ) < Fintype.card (V i) := by exact_mod_cast (by omega : 1 < Fintype.card (V i))
  have hN_pos : (0 : ℝ) < Fintype.card (V i) := by positivity
  have hL_pos : 0 < Real.log (Fintype.card (V i) : ℝ) := Real.log_pos hN1
  have hγ_pos : 0 < gamma D := gamma_pos hD
  have hm_pos : (0 : ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
  have ha_pos : 0 < bipartiteFactor (G i) := bipartiteFactor_pos (G i)
  have hden_alg :
      (Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
          Real.exp
            (-gamma D * ((m i : ℝ) -
              criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) =
        (treeReturnConst D * ((m i : ℝ) ^ (-(3 / 2 : ℝ)) * rho D ^ m i)) /
          stationaryWeight (G i) := by
    rw [exp_neg_gamma_mul_sub_criticalCenter hD ha_pos hN2 (m i : ℝ),
      exp_neg_gamma_mul_natCast hD (m i), stationaryWeight_def,
      Real.div_rpow hL_pos.le (by positivity), Real.mul_rpow hγ_pos.le hm_pos.le]
    have hL_cancel :
        Real.log (Fintype.card (V i) : ℝ) ^ ((3 : ℝ) / 2) *
          Real.log (Fintype.card (V i) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hγ_cancel : gamma D ^ ((3 : ℝ) / 2) * (gamma D ^ ((3 : ℝ) / 2))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hγ_pos _).ne'
    have hm_neg : (m i : ℝ) ^ (-(3 / 2 : ℝ)) = ((m i : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [show (-(3 / 2 : ℝ)) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hm_pos.le]
    rw [hm_neg]
    calc
      Real.log (Fintype.card (V i) : ℝ) ^ ((3 : ℝ) / 2) /
            (gamma D ^ ((3 : ℝ) / 2) * (m i : ℝ) ^ ((3 : ℝ) / 2)) *
          (rho D ^ m i * (Fintype.card (V i) : ℝ) *
            Real.log (Fintype.card (V i) : ℝ) ^ (-(3 / 2 : ℝ)) *
            (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / bipartiteFactor (G i)))
          = (Real.log (Fintype.card (V i) : ℝ) ^ ((3 : ℝ) / 2) *
              Real.log (Fintype.card (V i) : ℝ) ^ (-(3 / 2 : ℝ))) *
            (gamma D ^ ((3 : ℝ) / 2) * (gamma D ^ ((3 : ℝ) / 2))⁻¹) *
            (treeReturnConst D * (((m i : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * rho D ^ m i) /
              (bipartiteFactor (G i) / (Fintype.card (V i) : ℝ))) := by
            field_simp [hN_pos.ne', ha_pos.ne', hγ_pos.ne',
              (Real.rpow_pos_of_pos hm_pos _).ne']
      _ = treeReturnConst D * (((m i : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * rho D ^ m i) /
            (bipartiteFactor (G i) / (Fintype.card (V i) : ℝ)) := by
            rw [hL_cancel, hγ_cancel, one_mul, one_mul]
  have hs_ne : stationaryWeight (G i) ≠ 0 := by
    rw [stationaryWeight_def]; exact (div_pos ha_pos hN_pos).ne'
  rw [hden_alg, div_div_div_cancel_right₀ hs_ne]

private lemma tendsto_nat_atTop_of_mul_log_le {ι : Type*} {l : Filter ι} {b : ℝ} (hb : 0 < b)
    {N : ι → ℕ} (hcard : Tendsto N l atTop) {m : ι → ℕ}
    (hm_lb : ∀ᶠ i in l, b * Real.log (N i : ℝ) ≤ (m i : ℝ)) : Tendsto m l atTop := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (N i : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hm_real := tendsto_atTop_mono' l hm_lb (hL_atTop.const_mul_atTop hb)
  rw [tendsto_atTop]
  intro n
  filter_upwards [hm_real.eventually_ge_atTop (n : ℝ)] with i hi
  exact Nat.cast_le.mp hi

private lemma eventually_one_le_of_mul_log_le {ι : Type*} {l : Filter ι} {b : ℝ} (hb : 0 < b)
    {N : ι → ℕ} (hcard : Tendsto N l atTop) {m : ι → ℕ}
    (hm_lb : ∀ᶠ i in l, b * Real.log (N i : ℝ) ≤ (m i : ℝ)) : ∀ᶠ i in l, 1 ≤ m i := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (N i : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  filter_upwards [hL_atTop.eventually_ge_atTop (1 / b), hm_lb] with i hLi hmlb
  have h1 : (1 : ℝ) ≤ b * Real.log (N i : ℝ) := (div_le_iff₀' hb).mp hLi
  exact_mod_cast (by linarith : (0 : ℝ) < m i)

private lemma criticalWeight_eq_inv_one_add {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {D m : ℕ} (hD : 3 ≤ D) (hm : Even m) :
    criticalWeight G D m = (1 + (treeReturnProb D m / stationaryWeight G)⁻¹)⁻¹ := by
  have hs_pos := stationaryWeight_pos G
  have ht_pos := treeReturnProb_even_pos hD hm
  rw [criticalWeight_def]
  field_simp [hs_pos.ne', ht_pos.ne']
  ring

private lemma criticalWeight_eq_div_one_add {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (D m : ℕ) :
    criticalWeight G D m =
      (treeReturnProb D m / stationaryWeight G) /
        (1 + treeReturnProb D m / stationaryWeight G) := by
  have hs_pos := stationaryWeight_pos G
  rw [criticalWeight_def]
  field_simp [hs_pos.ne']

/-- Subcritical offset limit: when $m_i - m_N^* \to -\infty$ with $b \log N \le m_i \le B \log N$,
$t_m / s_N \to +\infty$ and $\theta_N \to 1$. -/
theorem tendsto_criticalWeight_one_of_sub_tendsto_atBot {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_lb : ∀ᶠ i in l, b * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ))
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atBot) :
    Tendsto (fun i ↦ treeReturnProb D (m i) / stationaryWeight (G i)) l atTop ∧
      Tendsto (fun i ↦ criticalWeight (G i) D (m i)) l (𝓝 1) := by
  have hratio := tendsto_treeReturnProb_div_stationaryWeight_ratio hD G hcard hm_even
    (tendsto_nat_atTop_of_mul_log_le hb hcard hm_lb)
  have hγ_pos : 0 < gamma D := gamma_pos hD
  have hexp_atTop := Real.tendsto_exp_atTop.comp
    (hoff.const_mul_atBot_of_neg (neg_lt_zero.mpr hγ_pos))
  let c₀ : ℝ := (1 / 2 : ℝ) * (1 / (gamma D * B)) ^ ((3 : ℝ) / 2)
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hratio_ge : ∀ᶠ i in l,
      c₀ * Real.exp (-gamma D * ((m i : ℝ) -
        criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) ≤
        treeReturnProb D (m i) / stationaryWeight (G i) := by
    filter_upwards [(tendsto_order.mp hratio).1 (1 / 2 : ℝ) (by norm_num),
      hL_atTop.eventually_gt_atTop 0, hm_lb, hm_ub] with i hri hLi hmlb hmub
    have hm_pos : (0 : ℝ) < m i := lt_of_lt_of_le (mul_pos hb hLi) hmlb
    have hpre_lb : (1 / (gamma D * B)) ^ ((3 : ℝ) / 2) ≤
        (Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        1 * (gamma D * (m i : ℝ)) ≤ 1 * (gamma D * (B * Real.log (Fintype.card (V i) : ℝ))) := by
          gcongr
        _ = Real.log (Fintype.card (V i) : ℝ) * (gamma D * B) := by ring
    have hden_pos :
        0 < (Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
          Real.exp (-gamma D * ((m i : ℝ) -
            criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos hLi (mul_pos hγ_pos hm_pos)) _) (Real.exp_pos _)
    have h1 := ((lt_div_iff₀ hden_pos).mp hri).le
    calc
      c₀ * Real.exp (-gamma D * ((m i : ℝ) -
          criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))))
          ≤ (1 / 2 : ℝ) *
              ((Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
                Real.exp (-gamma D * ((m i : ℝ) -
                  criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))))) := by
            dsimp only [c₀]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpre_lb
              (Real.exp_pos _).le) (by norm_num)
      _ ≤ treeReturnProb D (m i) / stationaryWeight (G i) := h1
  have hodds := tendsto_atTop_mono' l hratio_ge (hexp_atTop.const_mul_atTop (by positivity))
  refine ⟨hodds, ?_⟩
  have hinv_lim :
      Tendsto (fun i ↦ (1 + (treeReturnProb D (m i) / stationaryWeight (G i))⁻¹)⁻¹) l (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hodds.inv_tendsto_atTop).inv₀
      (by norm_num)
    simpa using h1
  refine hinv_lim.congr' ?_
  filter_upwards [hcard.eventually_ge_atTop 1, hm_even] with i hN1 hev
  have : Nonempty (V i) := Fintype.card_pos_iff.mp hN1
  exact (criticalWeight_eq_inv_one_add (G i) hD hev).symm

/-- Supercritical offset limit: when $m_i - m_N^* \to +\infty$ with $b \log N \le m_i$,
$t_m / s_N \to 0$ and $\theta_N \to 0$. -/
theorem tendsto_criticalWeight_zero_of_sub_tendsto_atTop {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {b : ℝ} (hb : 0 < b) {V : ι → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_lb : ∀ᶠ i in l, b * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ))
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atTop) :
    Tendsto (fun i ↦ treeReturnProb D (m i) / stationaryWeight (G i)) l (𝓝 0) ∧
      Tendsto (fun i ↦ criticalWeight (G i) D (m i)) l (𝓝 0) := by
  have hratio := tendsto_treeReturnProb_div_stationaryWeight_ratio hD G hcard hm_even
    (tendsto_nat_atTop_of_mul_log_le hb hcard hm_lb)
  have hγ_pos : 0 < gamma D := gamma_pos hD
  have hexp_zero := Real.tendsto_exp_atBot.comp
    (hoff.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos))
  let C₀ : ℝ := 2 * (1 / (gamma D * b)) ^ ((3 : ℝ) / 2)
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hodds : Tendsto (fun i ↦ treeReturnProb D (m i) / stationaryWeight (G i)) l (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦
        div_nonneg (treeReturnProb_nonneg D (m i)) (stationaryWeight_nonneg (G i))) ?_
      (by simpa only [mul_zero] using hexp_zero.const_mul C₀)
    filter_upwards [(tendsto_order.mp hratio).2 2 (by norm_num),
      hL_atTop.eventually_gt_atTop 0, hm_lb] with i hri hLi hmlb
    have hm_pos : (0 : ℝ) < m i := lt_of_lt_of_le (mul_pos hb hLi) hmlb
    have hpre_ub :
        (Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) ≤
          (1 / (gamma D * b)) ^ ((3 : ℝ) / 2) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        Real.log (Fintype.card (V i) : ℝ) * (gamma D * b)
            = gamma D * (b * Real.log (Fintype.card (V i) : ℝ)) := by ring
        _ ≤ gamma D * (m i : ℝ) := by gcongr
        _ = 1 * (gamma D * (m i : ℝ)) := (one_mul _).symm
    have hden_pos :
        0 < (Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
          Real.exp (-gamma D * ((m i : ℝ) -
            criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos hLi (mul_pos hγ_pos hm_pos)) _) (Real.exp_pos _)
    have h1 := ((div_lt_iff₀ hden_pos).mp hri).le
    calc
      treeReturnProb D (m i) / stationaryWeight (G i)
          ≤ 2 * ((Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
              Real.exp (-gamma D * ((m i : ℝ) -
                criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))))) := h1
      _ ≤ 2 * ((1 / (gamma D * b)) ^ ((3 : ℝ) / 2) *
            Real.exp (-gamma D * ((m i : ℝ) -
              criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpre_ub (Real.exp_pos _).le)
              (by norm_num)
      _ = C₀ * Real.exp (-gamma D * ((m i : ℝ) -
            criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) := by
          dsimp only [C₀]; ring
  refine ⟨hodds, ?_⟩
  have hwt_lim :
      Tendsto
        (fun i ↦ (treeReturnProb D (m i) / stationaryWeight (G i)) /
          (1 + treeReturnProb D (m i) / stationaryWeight (G i)))
        l (𝓝 0) := by
    have h1 := hodds.div ((tendsto_const_nhds (x := (1 : ℝ))).add hodds) (by norm_num)
    rw [zero_div] at h1
    exact h1
  refine hwt_lim.congr' ?_
  filter_upwards [hcard.eventually_ge_atTop 1] with i hN1
  have : Nonempty (V i) := Fintype.card_pos_iff.mp hN1
  exact (criticalWeight_eq_div_one_add (G i) D (m i)).symm

/-- Fixed-offset window limit: if $m_i - m_N^* \to x \in \mathbb{R}$ along even $m_i$, then
$m_i / \log N_i \to \gamma^{-1}$, $t_m / s_N \to e^{-\gamma x}$, and
$\theta_N \to (1 + e^{\gamma x})^{-1}$. -/
theorem tendsto_criticalWeight_of_sub_tendsto_nhds {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) {x : ℝ}
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l (𝓝 x)) :
    Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 (gamma D)⁻¹) ∧
      Tendsto (fun i ↦ treeReturnProb D (m i) / stationaryWeight (G i)) l
        (𝓝 (Real.exp (-gamma D * x))) ∧
      Tendsto (fun i ↦ criticalWeight (G i) D (m i)) l
        (𝓝 ((1 + Real.exp (gamma D * x))⁻¹)) := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hdiff_div :
      Tendsto
        (fun i ↦
          ((m i : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) /
            Real.log (Fintype.card (V i) : ℝ))
        l (𝓝 0) := by
    simpa [div_eq_mul_inv] using hoff.mul hL_atTop.inv_tendsto_atTop
  have hm_div : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l
      (𝓝 (gamma D)⁻¹) := by
    have hsum := hdiff_div.add (tendsto_criticalCenter_div_log hD G hcard)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
    field_simp [hLi.ne']; ring
  have hγ_pos : 0 < gamma D := gamma_pos hD
  have hγinv_pos : 0 < (gamma D)⁻¹ := inv_pos.mpr hγ_pos
  have hm_atTop : Tendsto m l atTop := by
    have hm_lb : ∀ᶠ i in l, ((gamma D)⁻¹ / 2) * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ) := by
      filter_upwards [(tendsto_order.mp hm_div).1 ((gamma D)⁻¹ / 2) (by linarith),
        hL_atTop.eventually_gt_atTop 0] with i hi hLi
      exact ((lt_div_iff₀ hLi).mp hi).le
    exact tendsto_nat_atTop_of_mul_log_le (half_pos hγinv_pos) hcard hm_lb
  have hratio := tendsto_treeReturnProb_div_stationaryWeight_ratio hD G hcard hm_even hm_atTop
  have hpre :
      Tendsto (fun i ↦ (Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2))
        l (𝓝 1) := by
    have harg : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) l
        (𝓝 1) := by
      have hinv :
          Tendsto (fun i ↦ (gamma D * ((m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)))⁻¹) l
            (𝓝 1) := by
        simpa [hγ_pos.ne'] using (hm_div.const_mul (gamma D)).inv₀ (by simp [hγ_pos.ne'])
      refine hinv.congr' ?_
      filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
      field_simp [hLi.ne']
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2)) 1 :=
      Real.continuousAt_rpow_const 1 ((3 : ℝ) / 2) (Or.inl one_ne_zero)
    simpa [Function.comp_def] using hcont.tendsto.comp harg
  have hexp := (Real.continuous_exp.tendsto _).comp (hoff.const_mul (-gamma D))
  have hodds :
      Tendsto (fun i ↦ treeReturnProb D (m i) / stationaryWeight (G i)) l
        (𝓝 (Real.exp (-gamma D * x))) := by
    have hmul :
        Tendsto
          (fun i ↦
            (treeReturnProb D (m i) / stationaryWeight (G i) /
                ((Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
                  Real.exp (-gamma D * ((m i : ℝ) -
                    criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))))) *
              ((Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
                Real.exp (-gamma D * ((m i : ℝ) -
                  criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))))))
          l (𝓝 (Real.exp (-gamma D * x))) := by
      simpa only [one_mul, Function.comp_apply] using hratio.mul (hpre.mul hexp)
    refine hmul.congr' ?_
    · filter_upwards [hL_atTop.eventually_gt_atTop 0, (tendsto_order.mp hm_div).1 0 hγinv_pos]
        with i hLi hmi
      have hm_pos : 0 < (m i : ℝ) := by
        by_contra! hm0
        linarith [div_nonpos_of_nonpos_of_nonneg hm0 hLi.le]
      have hden_ne :
          (Real.log (Fintype.card (V i) : ℝ) / (gamma D * (m i : ℝ))) ^ ((3 : ℝ) / 2) *
            Real.exp (-gamma D * ((m i : ℝ) -
              criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i)))) ≠ 0 :=
        (mul_pos (Real.rpow_pos_of_pos (div_pos hLi (mul_pos hγ_pos hm_pos)) _)
          (Real.exp_pos _)).ne'
      exact div_mul_cancel₀ _ hden_ne
  refine ⟨hm_div, hodds, ?_⟩
  have hwt_lim :
      Tendsto
        (fun i ↦ (treeReturnProb D (m i) / stationaryWeight (G i)) /
          (1 + treeReturnProb D (m i) / stationaryWeight (G i)))
        l (𝓝 ((1 + Real.exp (gamma D * x))⁻¹)) := by
    have hlim := hodds.div ((tendsto_const_nhds (x := (1 : ℝ))).add hodds) (by positivity)
    have hlim_eq :
        Real.exp (-gamma D * x) / (1 + Real.exp (-gamma D * x)) =
          (1 + Real.exp (gamma D * x))⁻¹ := by
      have hexp_pos : 0 < Real.exp (gamma D * x) := Real.exp_pos _
      rw [neg_mul, Real.exp_neg]
      field_simp [hexp_pos.ne']; ring
    rwa [hlim_eq] at hlim
  refine hwt_lim.congr' ?_
  filter_upwards [hcard.eventually_ge_atTop 1] with i hN1
  have : Nonempty (V i) := Fintype.card_pos_iff.mp hN1
  exact (criticalWeight_eq_div_one_add (G i) D (m i)).symm

end CriticalOddsRatio

/-! ### 4. Theorem `thm:height` and Linear-Scale Corollary -/

section HeightTheorem

private lemma bridgeProb_subcritical_lift_step {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hR : IsRamanujan G D) (hD : 3 ≤ D) (o : V) {m : ℕ}
    (hm : Even m) {c₀ C₀ c' C' L ε : ℝ}
    (hc_mul : c' * Real.sqrt L ≤ c₀ * Real.sqrt ((m / 2 : ℕ) : ℝ))
    (hC_mul : C₀ * Real.sqrt ((m / 2 : ℕ) : ℝ) ≤ C' * Real.sqrt L)
    (htight :
      1 - ε / 3 ≤
        treeBridgeProb D (m / 2) fun w ↦
          c₀ * Real.sqrt ((m / 2 : ℕ) : ℝ) ≤ (treeBridgeMaxDist w : ℝ) ∧
            (treeBridgeMaxDist w : ℝ) ≤ C₀ * Real.sqrt ((m / 2 : ℕ) : ℝ)) :
    bridgeProb G o m (closedLiftEvent hR.isRegularOfDegree (by omega) o m) * (1 - ε / 3) ≤
      bridgeProb G o m
          {w | c' * Real.sqrt L ≤ (bridgeMaxDist w : ℝ) ∧
            (bridgeMaxDist w : ℝ) ≤ C' * Real.sqrt L} +
        bridgeProb G o m
          {w | w ∈ closedLiftEvent hR.isRegularOfDegree (by omega) o m ∧
            bridgeMaxDist w ≠ liftedMaxDist hR.isRegularOfDegree (by omega) o w} := by
  have hm_eq : m = 2 * (m / 2) := by obtain ⟨k, hk⟩ := hm; omega
  set n : ℕ := m / 2
  clear_value n
  subst hm_eq
  let E_lift : Set (WalkOfLength G o o (2 * n)) :=
    {w | ∃ hw : w ∈ closedLiftEvent hR.isRegularOfDegree (by omega) o (2 * n),
      c₀ * Real.sqrt (n : ℝ) ≤ (treeBridgeMaxDist (closedLiftToTreeBridge hw) : ℝ) ∧
        (treeBridgeMaxDist (closedLiftToTreeBridge hw) : ℝ) ≤ C₀ * Real.sqrt (n : ℝ)}
  have hsub :
      E_lift ⊆
        {w | c' * Real.sqrt L ≤ (bridgeMaxDist w : ℝ) ∧
            (bridgeMaxDist w : ℝ) ≤ C' * Real.sqrt L} ∪
        {w | w ∈ closedLiftEvent hR.isRegularOfDegree (by omega) o (2 * n) ∧
          bridgeMaxDist w ≠ liftedMaxDist hR.isRegularOfDegree (by omega) o w} := by
    rintro w ⟨hw, hlo, hhi⟩
    by_cases hdiff :
        bridgeMaxDist w = liftedMaxDist hR.isRegularOfDegree (by omega) o w
    · left
      simp only [Set.mem_ofPred_eq]
      rw [hdiff]
      rw [treeBridgeMaxDist_closedLiftToTreeBridge hw] at hlo hhi
      exact ⟨hc_mul.trans hlo, hhi.trans hC_mul⟩
    · exact Or.inr ⟨hw, hdiff⟩
  have hmono := (bridgeProb_mono hsub).trans (bridgeProb_union_le G o (2 * n) _ _)
  have hinter := bridgeProb_closedLiftEvent_inter hR.isRegularOfDegree (by omega) o n
    (fun tb ↦ c₀ * Real.sqrt (n : ℝ) ≤ (treeBridgeMaxDist tb : ℝ) ∧
      (treeBridgeMaxDist tb : ℝ) ≤ C₀ * Real.sqrt (n : ℝ))
  rw [hinter] at hmono
  exact (mul_le_mul_of_nonneg_left htight (bridgeProb_nonneg _ _ _ _)).trans hmono

/-- Theorem `thm:height` (1), subcritical regime (`R-bridges.tex`, lines 179--182): when
$m_i - m_N^* \to -\infty$ with $m_i$ even and $b \log N \le m_i \le B \log N$, the bridge
maximum distance satisfies $H_m = \Theta_{\mathbb{P}}(\sqrt{\log N})$. -/
theorem theorem_height_subcritical {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c b B : ℝ} (hc : 0 < c) (hb : 0 < b) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_lb : ∀ᶠ i in l, b * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ))
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atBot) :
    IsThetaProb l (fun i ↦ uniformWalkMeasure (G i) (o i) (m i))
      (fun _ w ↦ (bridgeMaxDist w : ℝ))
      (fun i ↦ Real.sqrt (Real.log (Fintype.card (V i) : ℝ))) := by
  classical
  rw [isThetaProb_uniformWalkMeasure_iff]
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, 2, one_pos, one_lt_two, Filter.Eventually.of_forall fun i ↦ ?_⟩
    exact le_trans (by linarith) (bridgeProb_nonneg _ _ _ _)
  · push Not at hε1
    obtain ⟨c₀, C₀, hc₀_pos, hc₀_lt, htight⟩ := treeBridgeMaxDist_tight hD (ε / 3) (by positivity)
    have hC₀_pos : 0 < C₀ := hc₀_pos.trans hc₀_lt
    let c' : ℝ := c₀ * Real.sqrt (b / 2)
    let C' : ℝ := max (c' + 1) (C₀ * Real.sqrt (B / 2))
    refine ⟨c', C', mul_pos hc₀_pos (Real.sqrt_pos.mpr (half_pos hb)),
      lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    have hm_pos := eventually_one_le_of_mul_log_le hb hcard hm_lb
    have hmix := tendsto_bridgeProb_closedLiftEvent_sub_criticalWeight hD hc hB o hR hvt hgirth
      hcard hm_even hm_pos hm_ub
    have hwt := (tendsto_criticalWeight_one_of_sub_tendsto_atBot hD hb hB G hcard hm_even hm_lb
      hm_ub hoff).2
    have hp_lim :
        Tendsto
          (fun i ↦ bridgeProb (G i) (o i) (m i)
            (closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i)))
          l (𝓝 1) := by simpa using hmix.add hwt
    have hcoup := tendsto_bridgeProb_closedLift_diff_maxDist hD hc hB o hR hgirth hcard hm_even
      hm_pos hm_ub
    filter_upwards [(tendsto_order.mp hp_lim).1 (1 - ε / 3) (by linarith),
      (tendsto_order.mp hcoup).2 (ε / 3) (by positivity), hm_even, hm_pos, hm_lb, hm_ub]
      with i hp_gt hcoup_lt hev hpos hmlb hmub
    have ⟨k, hk⟩ := hev
    have hm_eq : m i = 2 * (m i / 2) := by omega
    let n : ℕ := m i / 2
    have htight_n := htight n (by omega)
    have hn_eq : 2 * (n : ℝ) = (m i : ℝ) := by exact_mod_cast hm_eq.symm
    have hb_sqrt : Real.sqrt (b / 2) * Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) ≤
        Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (half_pos hb).le]; exact Real.sqrt_le_sqrt (by linarith)
    have hB_sqrt : Real.sqrt (n : ℝ) ≤
        Real.sqrt (B / 2) * Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) := by
      rw [← Real.sqrt_mul (half_pos hB).le]; exact Real.sqrt_le_sqrt (by linarith)
    have hc_mul : c' * Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) ≤ c₀ * Real.sqrt (n : ℝ) := by
      dsimp only [c']; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb_sqrt hc₀_pos.le
    have hC_mul : C₀ * Real.sqrt (n : ℝ) ≤ C' * Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) :=
      calc
        C₀ * Real.sqrt (n : ℝ)
            ≤ (C₀ * Real.sqrt (B / 2)) * Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB_sqrt hC₀_pos.le
        _ ≤ C' * Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    have hprob_lift :=
      bridgeProb_subcritical_lift_step (hR i) hD (o i) hev hc_mul hC_mul htight_n
    have hsq_ge := mul_le_mul_of_nonneg_right hp_gt.le (by linarith : 0 ≤ 1 - ε / 3)
    nlinarith [sq_nonneg ε]

/-- Theorem `thm:height` (2), supercritical regime (`R-bridges.tex`, lines 183--189): when
$m_i - m_N^* \to +\infty$ with $m_i$ even and $b \log N \le m_i \le B \log N$, we have
$\mathbb{P}^{\mathrm{br}}_{N,m}(\lfloor g_N / 2 \rfloor \le H_m \le m / 2) \to 1$, and in
particular $H_m$ lies between fixed positive multiples of $\log N$ with probability tending to
one. -/
theorem theorem_height_supercritical {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c b B : ℝ} (hc : 0 < c) (hb : 0 < b) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_lb : ∀ᶠ i in l, b * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ))
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atTop) :
    Tendsto
        (fun i ↦ bridgeProb (G i) (o i) (m i)
          {w | (G i).girth / 2 ≤ bridgeMaxDist w ∧ bridgeMaxDist w ≤ m i / 2})
        l (𝓝 1) ∧
      ∃ c' C' : ℝ, 0 < c' ∧ c' ≤ C' ∧
        Tendsto
          (fun i ↦ bridgeProb (G i) (o i) (m i)
            {w | c' * Real.log (Fintype.card (V i) : ℝ) ≤ (bridgeMaxDist w : ℝ) ∧
              (bridgeMaxDist w : ℝ) ≤ C' * Real.log (Fintype.card (V i) : ℝ)})
          l (𝓝 1) := by
  classical
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hm_pos := eventually_one_le_of_mul_log_le hb hcard hm_lb
  have hmix := tendsto_bridgeProb_closedLiftEvent_sub_criticalWeight hD hc hB o hR hvt hgirth
    hcard hm_even hm_pos hm_ub
  have hwt := (tendsto_criticalWeight_zero_of_sub_tendsto_atTop hD hb G hcard hm_even hm_lb
    hoff).2
  have hp_zero :
      Tendsto
        (fun i ↦ bridgeProb (G i) (o i) (m i)
          (closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i)))
        l (𝓝 0) := by simpa using hmix.add hwt
  have h1mp_one :
      Tendsto
        (fun i ↦ 1 - bridgeProb (G i) (o i) (m i)
          (closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i)))
        l (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero
  have hmain :
      Tendsto
        (fun i ↦ bridgeProb (G i) (o i) (m i)
          {w | (G i).girth / 2 ≤ bridgeMaxDist w ∧ bridgeMaxDist w ≤ m i / 2})
        l (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1mp_one tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun i ↦ bridgeProb_le_one _ _ _ _)
    filter_upwards [hm_even] with i hev
    have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) :=
      nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
    rw [← bridgeProb_compl]
    exact bridgeProb_mono fun w hw ↦ bridgeMaxDist_bounds_of_notMem_closedLiftEvent
      (hR i).isRegularOfDegree (by omega) ((hR i).not_isAcyclic hD) hw
  refine ⟨hmain, c / 4, max (c / 4) (B / 2), by positivity, le_max_left _ _, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun i ↦ bridgeProb_le_one _ _ _ _)
  filter_upwards [eventually_div_four_mul_log_le_girth_div_two hc hgirth hcard,
    hL_atTop.eventually_ge_atTop 0, hm_ub] with i hg_lb hL0 hmub
  refine bridgeProb_mono fun w hw ↦ ⟨hg_lb.trans (by exact_mod_cast hw.1), ?_⟩
  have h1 : (bridgeMaxDist w : ℝ) ≤ ((m i / 2 : ℕ) : ℝ) := by exact_mod_cast hw.2
  have h2 : ((m i / 2 : ℕ) : ℝ) ≤ (m i : ℝ) / 2 := by
    have hcast : ((2 * (m i / 2) : ℕ) : ℝ) ≤ (m i : ℝ) := Nat.cast_le.mpr (Nat.mul_div_le _ 2)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
  exact (h1.trans (h2.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0)

private lemma bridgeProb_closedLift_gt_le_of_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hR : IsRamanujan G D) (hD : 3 ≤ D) (o : V) {m : ℕ}
    (hm : Even m) (hm2 : 2 ≤ m) {r L B : ℝ} (hr_pos : 0 < r) (hL_pos : 0 < L)
    (hmub : (m : ℝ) ≤ B * L) :
    bridgeProb G o m
        (closedLiftEvent hR.isRegularOfDegree (by omega) o m \
          {w | (bridgeMaxDist w : ℝ) ≤ r}) ≤
      128 * Real.exp (-(1 / 27 : ℝ) * (r / Real.sqrt L) ^ 2 / B) := by
  obtain ⟨k, hk⟩ := hm
  have hm_eq : m = 2 * (m / 2) := by omega
  set n : ℕ := m / 2
  have hn : 1 ≤ n := by omega
  have hm_posR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  clear_value n
  subst hm_eq
  have hsub :
      closedLiftEvent hR.isRegularOfDegree (by omega) o (2 * n) \
          {w | (bridgeMaxDist w : ℝ) ≤ r} ⊆
        {w | ∃ hw : w ∈ closedLiftEvent hR.isRegularOfDegree (by omega) o (2 * n),
          r ≤ (treeBridgeMaxDist (closedLiftToTreeBridge hw) : ℝ)} := by
    rintro w ⟨hw, hnot⟩
    simp only [Set.mem_ofPred_eq, not_le] at hnot
    refine ⟨hw, ?_⟩
    rw [treeBridgeMaxDist_closedLiftToTreeBridge]
    have hproj : (bridgeMaxDist w : ℝ) ≤
        (liftedMaxDist hR.isRegularOfDegree (by omega) o w : ℝ) := by
      exact_mod_cast bridgeMaxDist_le_liftedMaxDist hR.isRegularOfDegree (by omega) o w
    linarith
  have hmono := bridgeProb_mono hsub
  have hinter := bridgeProb_closedLiftEvent_inter hR.isRegularOfDegree (by omega) o n
    (fun tb ↦ r ≤ (treeBridgeMaxDist tb : ℝ))
  rw [hinter] at hmono
  have h1 := mul_le_of_le_one_left
    (treeBridgeProb_nonneg D n (fun tb ↦ r ≤ (treeBridgeMaxDist tb : ℝ)))
    (bridgeProb_le_one G o (2 * n) (closedLiftEvent hR.isRegularOfDegree (by omega) o (2 * n)))
  have hn_posR : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hsqrt2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr hn_posR
  let A : ℝ := r / Real.sqrt (2 * (n : ℝ))
  have hupper := treeBridgeHeight_upper_all hD hn (div_nonneg hr_pos.le hsqrt2n_pos.le) (A := A)
  have hA_eq : A * Real.sqrt (2 * (n : ℝ)) = r := div_mul_cancel₀ _ hsqrt2n_pos.ne'
  have hA_sq :
      -(1 / 27 : ℝ) * A ^ 2 ≤ -(1 / 27 : ℝ) * (r / Real.sqrt L) ^ 2 / B := by
    have hm2n_eq : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    have hAsq_eq : A ^ 2 = r ^ 2 / ((2 * n : ℕ) : ℝ) := by
      dsimp [A]; rw [div_pow, Real.sq_sqrt hn_posR.le, hm2n_eq]
    have hquot := div_le_div_of_nonneg_left (sq_nonneg r) hm_posR hmub
    have hr_sq_eq : (r / Real.sqrt L) ^ 2 / B = r ^ 2 / (B * L) := by
      rw [div_pow, Real.sq_sqrt hL_pos.le, div_div, mul_comm _ B]
    rw [mul_div_assoc, hAsq_eq, hr_sq_eq]
    have hmul := mul_le_mul_of_nonneg_left hquot (by norm_num : (0 : ℝ) ≤ 1 / 27)
    linarith
  rw [hA_eq] at hupper
  exact (hmono.trans h1).trans
    (hupper.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA_sq) (by norm_num)))

/-- Theorem `thm:height` (3), critical window (`\label{eq:heightweight}`, `R-bridges.tex`, lines
190--198): for any intermediate threshold sequence $\sqrt{\log N} \ll r_N \ll \log N$ (with
$r_N > 0$ eventually), $\mathbb{P}^{\mathrm{br}}_{N,m}(H_m \le r_N) = \theta_N + o(1)$; in
particular, if $m_i - m_N^* \to x \in \mathbb{R}$, then
$\mathbb{P}^{\mathrm{br}}_{N,m}(H_m \le r_N) \to (1 + e^{\gamma x})^{-1}$. -/
theorem theorem_height_window {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_pos : ∀ᶠ i in l, 1 ≤ m i)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    {r : ι → ℝ} (hr_pos : ∀ᶠ i in l, 0 < r i)
    (hr_lb : Tendsto (fun i ↦ Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) / r i) l (𝓝 0))
    (hr_ub : Tendsto (fun i ↦ r i / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0)) :
    Tendsto
        (fun i ↦
          bridgeProb (G i) (o i) (m i) {w | (bridgeMaxDist w : ℝ) ≤ r i} -
            criticalWeight (G i) D (m i))
        l (𝓝 0) ∧
      (∀ x : ℝ,
        Tendsto (fun i ↦ (m i : ℝ) -
          criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l (𝓝 x) →
        Tendsto (fun i ↦ bridgeProb (G i) (o i) (m i) {w | (bridgeMaxDist w : ℝ) ≤ r i})
          l (𝓝 ((1 + Real.exp (gamma D * x))⁻¹))) := by
  classical
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hmix := tendsto_bridgeProb_closedLiftEvent_sub_criticalWeight hD hc hB o hR hvt hgirth
    hcard hm_even hm_pos hm_ub
  have h_sub_C :
      Tendsto
        (fun i ↦
          bridgeProb (G i) (o i) (m i) {w | (bridgeMaxDist w : ℝ) ≤ r i} -
            bridgeProb (G i) (o i) (m i)
              (closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i)))
        l (𝓝 0) := by
    have h_ratio_atTop :
        Tendsto (fun i ↦ r i / Real.sqrt (Real.log (Fintype.card (V i) : ℝ))) l atTop := by
      have hnhds :
          Tendsto (fun i ↦ Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) / r i) l (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hr_lb, ?_⟩
        filter_upwards [hL_atTop.eventually_gt_atTop 0, hr_pos] with i hLi hri
        exact Set.mem_Ioi.mpr (div_pos (Real.sqrt_pos.mpr hLi) hri)
      exact hnhds.inv_tendsto_nhdsGT_zero.congr fun i ↦ by simp
    have h_exp_zero :
        Tendsto (fun i ↦
            128 * Real.exp
              (-(1 / 27 : ℝ) *
                (r i / Real.sqrt (Real.log (Fintype.card (V i) : ℝ))) ^ 2 / B))
          l (𝓝 0) := by
      have hsq :
          Tendsto (fun i ↦ (r i / Real.sqrt (Real.log (Fintype.card (V i) : ℝ))) ^ 2) l atTop :=
        (h_ratio_atTop.atTop_mul_atTop₀ h_ratio_atTop).congr fun i ↦ (sq _).symm
      have hbot :
          Tendsto
            (fun i ↦ -(1 / 27 : ℝ) * (r i / Real.sqrt (Real.log (Fintype.card (V i) : ℝ))) ^ 2 / B)
            l atBot :=
        (hsq.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity :
          (0 : ℝ) < 1 / (27 * B)))).congr fun i ↦ by ring
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_atBot.comp hbot).const_mul 128
    have h_diff_zero :
        Tendsto
          (fun i ↦
            bridgeProb (G i) (o i) (m i)
                ({w | (bridgeMaxDist w : ℝ) ≤ r i} \
                  closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i)) +
              bridgeProb (G i) (o i) (m i)
                (closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i) \
                  {w | (bridgeMaxDist w : ℝ) ≤ r i}))
          l (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦
        add_nonneg (bridgeProb_nonneg _ _ _ _) (bridgeProb_nonneg _ _ _ _)) ?_ h_exp_zero
      filter_upwards [eventually_div_four_mul_log_le_girth_div_two hc hgirth hcard,
        hL_atTop.eventually_gt_atTop 0, (tendsto_order.mp hr_ub).2 (c / 4) (by positivity),
        hr_pos, hm_even, hm_pos, hm_ub] with i hg_lb hL_pos hri_ub hri_pos hev hpos hmub
      have hri_lt : r i < (c / 4) * Real.log (Fintype.card (V i) : ℝ) :=
        (div_lt_iff₀ hL_pos).mp hri_ub
      have hleft_empty :
          {w : WalkOfLength (G i) (o i) (o i) (m i) | (bridgeMaxDist w : ℝ) ≤ r i} \
              closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i) = ∅ := by
        ext w
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw_le hw_notC
        have hbds := (bridgeMaxDist_bounds_of_notMem_closedLiftEvent (hR i).isRegularOfDegree
          (by omega) ((hR i).not_isAcyclic hD) hw_notC).1
        have : (c / 4) * Real.log (Fintype.card (V i) : ℝ) ≤ (bridgeMaxDist w : ℝ) :=
          hg_lb.trans (by exact_mod_cast hbds)
        linarith
      have hleft_zero :
          bridgeProb (G i) (o i) (m i)
              ({w | (bridgeMaxDist w : ℝ) ≤ r i} \
                closedLiftEvent (hR i).isRegularOfDegree (by omega) (o i) (m i)) = 0 := by
        rw [hleft_empty]; simp [bridgeProb_def]
      rw [hleft_zero, zero_add]
      have hm2 : 2 ≤ m i := by obtain ⟨k, hk⟩ := hev; omega
      exact bridgeProb_closedLift_gt_le_of_even (hR i) hD (o i) hev hm2 hri_pos hL_pos hmub
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ norm_nonneg _) ?_ h_diff_zero
    filter_upwards with i
    rw [Real.norm_eq_abs]
    exact abs_bridgeProb_sub_le (G i) (o i) (m i) _ _
  have hweight :
      Tendsto
        (fun i ↦
          bridgeProb (G i) (o i) (m i) {w | (bridgeMaxDist w : ℝ) ≤ r i} -
            criticalWeight (G i) D (m i))
        l (𝓝 0) := by
    have hsum := h_sub_C.add hmix
    rw [add_zero] at hsum
    exact hsum.congr fun i ↦ by ring
  refine ⟨hweight, fun x hoff ↦ ?_⟩
  have hlim := hweight.add
    (tendsto_criticalWeight_of_sub_tendsto_nhds hD G hcard hm_even hoff).2.2
  rw [zero_add] at hlim
  exact hlim.congr fun i ↦ sub_add_cancel _ _

/-- Consolidated statement of Theorem `thm:height` (`R-bridges.tex`, lines 175--199), packaging
the subcritical $\Theta_{\mathbb{P}}(\sqrt{\log N})$ regime, the supercritical linear-height
regime, and the critical-window formula (`\label{eq:heightweight}`). -/
theorem theorem_height {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c b B : ℝ} (hc : 0 < c) (hb : 0 < b) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_lb : ∀ᶠ i in l, b * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ))
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ)) :
    (Tendsto (fun i ↦ (m i : ℝ) -
        criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atBot →
      IsThetaProb l (fun i ↦ uniformWalkMeasure (G i) (o i) (m i))
        (fun _ w ↦ (bridgeMaxDist w : ℝ))
        (fun i ↦ Real.sqrt (Real.log (Fintype.card (V i) : ℝ)))) ∧
    (Tendsto (fun i ↦ (m i : ℝ) -
        criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atTop →
      Tendsto
          (fun i ↦ bridgeProb (G i) (o i) (m i)
            {w | (G i).girth / 2 ≤ bridgeMaxDist w ∧ bridgeMaxDist w ≤ m i / 2})
          l (𝓝 1) ∧
        ∃ c' C' : ℝ, 0 < c' ∧ c' ≤ C' ∧
          Tendsto
            (fun i ↦ bridgeProb (G i) (o i) (m i)
              {w | c' * Real.log (Fintype.card (V i) : ℝ) ≤ (bridgeMaxDist w : ℝ) ∧
                (bridgeMaxDist w : ℝ) ≤ C' * Real.log (Fintype.card (V i) : ℝ)})
            l (𝓝 1)) ∧
    (∀ r : ι → ℝ, (∀ᶠ i in l, 0 < r i) →
      Tendsto (fun i ↦ Real.sqrt (Real.log (Fintype.card (V i) : ℝ)) / r i) l (𝓝 0) →
      Tendsto (fun i ↦ r i / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0) →
      Tendsto
          (fun i ↦
            bridgeProb (G i) (o i) (m i) {w | (bridgeMaxDist w : ℝ) ≤ r i} -
              criticalWeight (G i) D (m i))
          l (𝓝 0) ∧
        ∀ x : ℝ,
          Tendsto (fun i ↦ (m i : ℝ) -
            criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l (𝓝 x) →
          Tendsto (fun i ↦ bridgeProb (G i) (o i) (m i) {w | (bridgeMaxDist w : ℝ) ≤ r i})
            l (𝓝 ((1 + Real.exp (gamma D * x))⁻¹))) :=
  ⟨theorem_height_subcritical hD hc hb hB o hR hvt hgirth hcard hm_even hm_lb hm_ub,
    theorem_height_supercritical hD hc hb hB o hR hvt hgirth hcard hm_even hm_lb hm_ub,
    fun _ hr_pos hr_lb hr_ub ↦
      theorem_height_window hD hc hB o hR hvt hgirth hcard hm_even
        (eventually_one_le_of_mul_log_le hb hcard hm_lb) hm_ub hr_pos hr_lb hr_ub⟩

/-- Linear-scale corollary (`R-bridges.tex`, lines 202--203): if
$m_i / \log N_i \to C \in (0, \infty)$ along even bridge lengths, then the subcritical height
conclusion holds when $C < \gamma^{-1}$, and the supercritical height conclusions hold when
$\gamma^{-1} < C$. -/
theorem theorem_height_ratio_corollary {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C)) :
    (C < (gamma D)⁻¹ →
      IsThetaProb l (fun i ↦ uniformWalkMeasure (G i) (o i) (m i))
        (fun _ w ↦ (bridgeMaxDist w : ℝ))
        (fun i ↦ Real.sqrt (Real.log (Fintype.card (V i) : ℝ)))) ∧
    ((gamma D)⁻¹ < C →
      Tendsto
          (fun i ↦ bridgeProb (G i) (o i) (m i)
            {w | (G i).girth / 2 ≤ bridgeMaxDist w ∧ bridgeMaxDist w ≤ m i / 2})
          l (𝓝 1) ∧
        ∃ c' C' : ℝ, 0 < c' ∧ c' ≤ C' ∧
          Tendsto
            (fun i ↦ bridgeProb (G i) (o i) (m i)
              {w | c' * Real.log (Fintype.card (V i) : ℝ) ≤ (bridgeMaxDist w : ℝ) ∧
                (bridgeMaxDist w : ℝ) ≤ C' * Real.log (Fintype.card (V i) : ℝ)})
            l (𝓝 1)) := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hm_lb : ∀ᶠ i in l, (C / 2) * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ) := by
    filter_upwards [(tendsto_order.mp hm_ratio).1 (C / 2) (by linarith),
      hL_atTop.eventually_gt_atTop 0] with i hi hLi
    exact ((lt_div_iff₀ hLi).mp hi).le
  have hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ (2 * C) * Real.log (Fintype.card (V i) : ℝ) := by
    filter_upwards [(tendsto_order.mp hm_ratio).2 (2 * C) (by linarith),
      hL_atTop.eventually_gt_atTop 0] with i hi hLi
    exact ((div_lt_iff₀ hLi).mp hi).le
  have hdiff_ratio :
      Tendsto
        (fun i ↦
          ((m i : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) /
            Real.log (Fintype.card (V i) : ℝ))
        l (𝓝 (C - (gamma D)⁻¹)) := by
    refine (hm_ratio.sub (tendsto_criticalCenter_div_log hD G hcard)).congr' ?_
    filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
    field_simp [hLi.ne']
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hoff_bot :
        Tendsto (fun i ↦ (m i : ℝ) -
          criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atBot := by
      refine (hdiff_ratio.neg_mul_atTop (sub_neg.mpr hlt) hL_atTop).congr' ?_
      filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
      exact div_mul_cancel₀ _ hLi.ne'
    exact theorem_height_subcritical hD hc (half_pos hC) (by positivity : 0 < 2 * C) o hR hvt
      hgirth hcard hm_even hm_lb hm_ub hoff_bot
  · have hoff_top :
        Tendsto (fun i ↦ (m i : ℝ) -
          criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atTop := by
      refine (hdiff_ratio.pos_mul_atTop (sub_pos.mpr hgt) hL_atTop).congr' ?_
      filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
      exact div_mul_cancel₀ _ hLi.ne'
    exact theorem_height_supercritical hD hc (half_pos hC) (by positivity : 0 < 2 * C) o hR hvt
      hgirth hcard hm_even hm_lb hm_ub hoff_top

end HeightTheorem

end Papers.arxiv_2609_35213
