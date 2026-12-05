module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romano Li, Jianfei Cao, "The
   Condition-Number Principle for Prototype Clustering", arXiv:2604.07744 (v1),
   https://arxiv.org/abs/2604.07744v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Papers.arxiv_2604_07744.Defs
public import Papers.arxiv_2604_07744.LossExamples
public import Papers.arxiv_2604_07744.TwoClusterThresholds

/-!
# Tightness and Worst-Case Heavy-Cluster-Splitting Constructions

Formalization of Appendix A.2 (`app:tightness`, `A.tex:560-678`) from Li and Cao
(`arXiv:2604.07744v1`), showing order-wise tightness of the two-cluster exact-recovery thresholds
$1 / \sqrt{c_b}$ ($k$-means) and $1 / c_b$ (continuous $k$-median / discrete $k$-medoids) via
the 1D heavy-cluster-splitting family, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_07744.tightnessPoints`,
  `Papers.arxiv_2604_07744.tightnessBenchPart`,
  `Papers.arxiv_2604_07744.tightnessBenchProto`,
  `Papers.arxiv_2604_07744.tightnessSplitPart`,
  `Papers.arxiv_2604_07744.tightnessSplitProto`: adversarial 1D heavy-cluster-splitting
  configuration (`A.tex:566-582`) with $n_1$ victim points at $0$ and $m_2 + m_2$ heavy-cluster
  points at $\Delta \pm D$.
- `Papers.arxiv_2604_07744.effRadius_tightnessPoints`,
  `Papers.arxiv_2604_07744.protoSep_tightnessBenchProto`,
  `Papers.arxiv_2604_07744.geomMargin_tightness`,
  `Papers.arxiv_2604_07744.balanceCoeff_tightnessBenchPart`,
  `Papers.arxiv_2604_07744.hammingDist_tightnessSplitPart_pos`: exact geometric parameters
  ($D_{\mathrm{eff}} = D$, $\Delta_0 = \Delta$, $\gamma = \Delta - 2 D$,
  $c_b = n_1 / (n_1 + 2 m_2)$) and non-equivalence of `tightnessSplitPart` and
  `tightnessBenchPart`.
- `Papers.arxiv_2604_07744.partitionOptObj_sq_tightness_correct`,
  `Papers.arxiv_2604_07744.clusteringObj_sq_tightness_split`,
  `Papers.arxiv_2604_07744.tightness_kmeans_split_lt_correct`,
  `Papers.arxiv_2604_07744.tightness_kmeans_cb_form`: $k$-means tightness (`A.tex:583-627`)
  showing exact-recovery failure whenever $\Delta / D < 1 + \sqrt{2 m_2 / n_1} =
  1 + \sqrt{1 / c_b - 1}$.
- `Papers.arxiv_2604_07744.partitionOptObj_id_tightness_correct`,
  `Papers.arxiv_2604_07744.clusteringObj_id_tightness_split`,
  `Papers.arxiv_2604_07744.tightness_kmedoids_split_lt_correct`,
  `Papers.arxiv_2604_07744.tightness_kmedoids_cb_form`: linear-loss tightness for both
  continuous $k$-median ($\Theta = \mathbb{R}$) and discrete $k$-medoids ($\Theta = S$) whenever
  $\Delta / D < 1 + 2 m_2 / n_1 = 1 / c_b$ (`A.tex:630-668`).
- `Papers.arxiv_2604_07744.tightness_scaling_lt`: strict separation between the $k$-means and
  $k$-medoids failure thresholds (`A.tex:670-677`).
- `Papers.arxiv_2604_07744.exists_nondegenerate_two_cluster_tightness`: concrete witnesses in
  the separated regime ($\gamma > 0$) demonstrating joint failure at $\Delta = 7/2$ and a
  regime split at $(n_1, m_2, D, \Delta) = (1, 25, 1, 20)$ where $k$-means recovers `cStar` via
  Theorem 4.1(i) while both continuous and discrete $k$-medoids fail.

## Source correspondence (`arXiv:2604.07744v1`)

- Adversarial 1D configuration (`A.tex:566-582`): `tightnessPoints`, `tightnessBenchPart`,
  `tightnessBenchProto`, `tightnessSplitPart`, `tightnessSplitProto`,
  `effRadius_tightnessPoints`, `protoSep_tightnessBenchProto`, `geomMargin_tightness`,
  `balanceCoeff_tightnessBenchPart`, `hammingDist_tightnessSplitPart_pos`.
- Tightness for $k$-means (`A.tex:583-627`): `clusteringObj_sq_tightness_correct`,
  `partitionOptObj_sq_tightness_correct`, `clusteringObj_sq_tightness_split`,
  `tightness_kmeans_split_lt_correct`, `tightness_kmeans_cb_form`.
- Tightness for $k$-medoids / continuous $k$-median (`A.tex:630-668`):
  `tightnessSplitProto_mem_range`, `clusteringObj_id_tightness_correct`,
  `partitionOptObj_id_tightness_correct`, `clusteringObj_id_tightness_split`,
  `tightness_kmedoids_split_lt_correct`, `tightness_kmedoids_cb_form`.
- Sharpness comparison (`A.tex:670-677`): `tightness_scaling_lt`,
  `exists_nondegenerate_two_cluster_tightness`.

## Formalization Notes
None in the heavy-cluster-splitting constructions; the exact algebraic condition for linear-loss
splitting failure is $\Delta / D < 1 + n_2 / n_1 = 1 / c_b$ (`A.tex:661`), which lies strictly
below $1 + 1 / c_b$.
-/

public section

namespace Papers.arxiv_2604_07744

open ProbabilityTheory

/-! ### Section 1: Adversarial 1D Configuration (`A.tex:566-582`) -/

section TightnessSetup

/-- Adversarial 1D dataset of size $n_1 + 2 m_2$ (`A.tex:566-574`): $n_1$ victim points at $0$,
$m_2$ points at $\Delta - D$, and $m_2$ points at $\Delta + D$. -/
def tightnessPoints (n₁ m₂ : ℕ) (Δ D : ℝ) : Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => Δ - D
  | Sum.inr (Sum.inr _) => Δ + D

/-- Benchmark two-cluster partition separating the victim mass at $0$ (cluster `0`) from the
heavy target mass at $\Delta \pm D$ (cluster `1`). -/
def tightnessBenchPart (n₁ m₂ : ℕ) : Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂) → Fin 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Benchmark prototype centers $\theta^* = (0, \Delta)$. -/
def tightnessBenchProto (Δ : ℝ) : Fin 2 → ℝ := ![0, Δ]

/-- Heavy-cluster-splitting partition placing the victim cluster together with the left sub-mode
$\Delta - D$ into cluster `0` and isolating the right sub-mode $\Delta + D$ as cluster `1`. -/
def tightnessSplitPart (n₁ m₂ : ℕ) : Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂) → Fin 2
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

/-- Splitting prototype centers $\hat{\theta} = (\Delta - D, \Delta + D)$, both belonging to the
dataset support when $m_2 > 0$. -/
def tightnessSplitProto (Δ D : ℝ) : Fin 2 → ℝ := ![Δ - D, Δ + D]

/-- Both prototypes of `tightnessSplitProto` lie in the dataset support `Set.range (tightnessPoints
n₁ m₂ Δ D)` whenever $m_2 > 0$. -/
lemma tightnessSplitProto_mem_range {n₁ m₂ : ℕ} (hm₂ : 0 < m₂) (Δ D : ℝ) (j : Fin 2) :
    tightnessSplitProto Δ D j ∈ Set.range (tightnessPoints n₁ m₂ Δ D) := by
  fin_cases j
  · exact ⟨Sum.inr (Sum.inl ⟨0, hm₂⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, hm₂⟩), rfl⟩

/-- Every sum over `Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)` splits into the three point-mass blocks. -/
private lemma sum_tightness_split {n₁ m₂ : ℕ} (f : Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂) → ℝ) :
    ∑ i, f i =
      (∑ i : Fin n₁, f (Sum.inl i)) +
        ((∑ j : Fin m₂, f (Sum.inr (Sum.inl j))) + (∑ k : Fin m₂, f (Sum.inr (Sum.inr k)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

/-- Exact effective radius of the adversarial benchmark configuration: $D_{\mathrm{eff}} = D$. -/
theorem effRadius_tightnessPoints {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hm₂ : 0 < m₂)
    {Δ D : ℝ} (hD : 0 ≤ D) :
    let _ : Nonempty (Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)) := ⟨Sum.inl ⟨0, hn₁⟩⟩
    effRadius (tightnessPoints n₁ m₂ Δ D) (tightnessBenchPart n₁ m₂)
      (tightnessBenchProto Δ) = D := by
  let _ : Nonempty (Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)) := ⟨Sum.inl ⟨0, hn₁⟩⟩
  refine le_antisymm ((effRadius_le_iff _ _ _ _).mpr fun i ↦ ?_) ?_
  · rcases i with _ | _ | _ <;> simp [tightnessPoints, tightnessBenchPart, tightnessBenchProto,
      hD, abs_of_nonneg]
  · have hle := dist_le_effRadius (tightnessPoints n₁ m₂ Δ D) (tightnessBenchPart n₁ m₂)
      (tightnessBenchProto Δ) (Sum.inr (Sum.inl ⟨0, hm₂⟩))
    have hd : dist (tightnessPoints n₁ m₂ Δ D (Sum.inr (Sum.inl ⟨0, hm₂⟩)))
        (tightnessBenchProto Δ (tightnessBenchPart n₁ m₂ (Sum.inr (Sum.inl ⟨0, hm₂⟩)))) = D := by
      simp [tightnessPoints, tightnessBenchPart, tightnessBenchProto, abs_of_nonneg hD]
    linarith

/-- Exact prototype separation of the adversarial benchmark centers: $\Delta_0 = \Delta$. -/
theorem protoSep_tightnessBenchProto {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    protoSep (tightnessBenchProto Δ) = Δ := by
  refine le_antisymm ?_ ((le_protoSep_iff _ _).mpr fun j l hne ↦ ?_)
  · refine (protoSep_le (tightnessBenchProto Δ) (by decide : (0 : Fin 2) ≠ 1)).trans_eq ?_
    simp [tightnessBenchProto, Real.dist_eq, abs_of_nonneg hΔ]
  · fin_cases j <;> fin_cases l <;> first | exact absurd rfl hne |
      simp [tightnessBenchProto, Real.dist_eq, abs_of_nonneg hΔ]

/-- Exact geometric margin of the adversarial benchmark: $\gamma = \Delta - 2 D$. -/
theorem geomMargin_tightness {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hm₂ : 0 < m₂) {Δ D : ℝ}
    (hD : 0 ≤ D) (hΔ : 0 ≤ Δ) :
    let _ : Nonempty (Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)) := ⟨Sum.inl ⟨0, hn₁⟩⟩
    geomMargin (tightnessPoints n₁ m₂ Δ D) (tightnessBenchPart n₁ m₂)
      (tightnessBenchProto Δ) = Δ - 2 * D := by
  let _ : Nonempty (Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)) := ⟨Sum.inl ⟨0, hn₁⟩⟩
  dsimp only
  rw [geomMargin_def, protoSep_tightnessBenchProto hΔ, effRadius_tightnessPoints hn₁ hm₂ hD]

/-- Exact cluster fiber cardinalities for `tightnessBenchPart`. -/
private lemma card_clusterFiber_tightnessBenchPart (n₁ m₂ : ℕ) :
    (clusterFiber (tightnessBenchPart n₁ m₂) 0).card = n₁ ∧
    (clusterFiber (tightnessBenchPart n₁ m₂) 1).card = 2 * m₂ := by
  classical
  have hf0 : clusterFiber (tightnessBenchPart n₁ m₂) 0 =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext i; simp only [mem_clusterFiber_iff, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    rcases i with a | a
    · exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ by dsimp only [tightnessBenchPart] at h; exact absurd h (by decide),
        fun ⟨_, h⟩ ↦ nomatch h⟩
  have hf1 : clusterFiber (tightnessBenchPart n₁ m₂) 1 =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext i; simp only [mem_clusterFiber_iff, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    rcases i with a | a
    · exact ⟨fun h ↦ by dsimp only [tightnessBenchPart] at h; exact absurd h (by decide),
        fun ⟨_, h⟩ ↦ nomatch h⟩
    · exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ rfl⟩
  rw [hf0, hf1, Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, two_mul]
  exact ⟨rfl, rfl⟩

/-- Exact balance coefficient of the adversarial benchmark when $n_1 \le 2 m_2$:
$c_b = n_1 / (n_1 + 2 m_2)$. -/
theorem balanceCoeff_tightnessBenchPart {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (himbal : n₁ ≤ 2 * m₂) :
    balanceCoeff (tightnessBenchPart n₁ m₂) =
      (n₁ : ℝ) / ((n₁ : ℝ) + 2 * (m₂ : ℝ)) := by
  obtain ⟨hc0, hc1⟩ := card_clusterFiber_tightnessBenchPart n₁ m₂
  have hcard_tot : (Fintype.card (Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)) : ℝ) =
      (n₁ : ℝ) + 2 * (m₂ : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have hpos : (0 : ℝ) < (n₁ : ℝ) + 2 * (m₂ : ℝ) := by positivity
  refine le_antisymm ?_ ?_
  · have hle := balanceCoeff_le (tightnessBenchPart n₁ m₂) 0
    rwa [hc0, hcard_tot] at hle
  · rw [balanceCoeff_def, Finset.le_inf'_iff]; intro j _
    have hfin2 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hfin2 with rfl | rfl
    · rw [hc0, hcard_tot]
    · rw [hc1, hcard_tot]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      exact_mod_cast himbal

/-- The splitting partition is never permutation-equivalent to the benchmark partition when
$n_1 > 0$ and $m_2 > 0$. -/
theorem tightnessSplitPart_ne_perm_bench {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hm₂ : 0 < m₂)
    (π : Equiv.Perm (Fin 2)) :
    tightnessSplitPart n₁ m₂ ≠ π ∘ tightnessBenchPart n₁ m₂ := by
  intro h
  have h1 := congrFun h (Sum.inl ⟨0, hn₁⟩)
  have h2 := congrFun h (Sum.inr (Sum.inl ⟨0, hm₂⟩))
  simp only [tightnessSplitPart, Function.comp_apply, tightnessBenchPart] at h1 h2
  have hinj : (0 : Fin 2) = 1 := π.injective (h1.symm.trans h2)
  exact absurd hinj (by decide)

/-- The splitting partition has strictly positive Hamming distance to the benchmark partition
whenever $n_1 > 0$ and $m_2 > 0$. -/
theorem hammingDist_tightnessSplitPart_pos {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hm₂ : 0 < m₂) :
    0 < hammingDist (tightnessSplitPart n₁ m₂) (tightnessBenchPart n₁ m₂) := by
  let _ : Nonempty (Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)) := ⟨Sum.inl ⟨0, hn₁⟩⟩
  by_contra hle; push Not at hle
  obtain ⟨π, hπ⟩ := (hammingDist_eq_zero_iff (tightnessSplitPart n₁ m₂)
    (tightnessBenchPart n₁ m₂)).mp (le_antisymm hle (hammingDist_nonneg _ _))
  exact tightnessSplitPart_ne_perm_bench hn₁ hm₂ π hπ

/-- Any partition with strictly lower profiled objective than `cStar` lies at strictly positive
Hamming distance from `cStar`. -/
theorem hammingDist_pos_of_partitionOptObj_lt {ι κ X : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [PseudoMetricSpace X]
    (x : ι → X) (g : ℝ → ℝ) {cHat cStar : ι → κ}
    (hlt : partitionOptObj x g cHat < partitionOptObj x g cStar) :
    0 < hammingDist cHat cStar := by
  by_contra hle; push Not at hle
  obtain ⟨π, rfl⟩ := (hammingDist_eq_zero_iff cHat cStar).mp
    (le_antisymm hle (hammingDist_nonneg cHat cStar))
  rw [partitionOptObj_perm] at hlt
  exact lt_irrefl _ hlt

end TightnessSetup

/-! ### Section 2: Tightness for $k$-Means (`A.tex:583-627`) -/

section KMeansTightness

/-- Exact $k$-means objective of the benchmark pair $(\mathcal{C}^*, \theta^*)$ (`A.tex:596`):
$\mathcal{L}_{\mathrm{correct}} = 2 m_2 D^2 = n_2 D^2$. -/
theorem clusteringObj_sq_tightness_correct (n₁ m₂ : ℕ) (Δ D : ℝ) :
    clusteringObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
      (tightnessBenchPart n₁ m₂) (tightnessBenchProto Δ) = 2 * (m₂ : ℝ) * D ^ 2 := by
  rw [clusteringObj_eq_sum, sum_tightness_split]
  simp only [tightnessPoints, tightnessBenchPart, tightnessBenchProto, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.dist_eq, sub_zero, abs_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_add, sq_abs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact $k$-means profiled objective of the benchmark partition $\mathcal{C}^*$:
$\min_{\theta} \mathcal{L}_n(\mathcal{C}^*, \theta) = 2 m_2 D^2 = n_2 D^2$. -/
theorem partitionOptObj_sq_tightness_correct (n₁ m₂ : ℕ) (Δ D : ℝ) :
    partitionOptObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
      (tightnessBenchPart n₁ m₂) = 2 * (m₂ : ℝ) * D ^ 2 := by
  refine le_antisymm ?_ (le_partitionOptObj _ _ _ fun θ ↦ ?_)
  · exact (partitionOptObj_le _ isAdmissibleLoss_sq _ (tightnessBenchProto Δ)).trans_eq
      (clusteringObj_sq_tightness_correct n₁ m₂ Δ D)
  · rw [clusteringObj_eq_sum, sum_tightness_split]
    simp only [tightnessPoints, tightnessBenchPart, Real.dist_eq, sq_abs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : 0 ≤ (n₁ : ℝ) * (0 - θ 0) ^ 2 := by positivity
    have h1 : 2 * (m₂ : ℝ) * D ^ 2 ≤
        (m₂ : ℝ) * (Δ - D - θ 1) ^ 2 + (m₂ : ℝ) * (Δ + D - θ 1) ^ 2 := by
      have hid : (m₂ : ℝ) * (Δ - D - θ 1) ^ 2 + (m₂ : ℝ) * (Δ + D - θ 1) ^ 2 =
          2 * (m₂ : ℝ) * D ^ 2 + 2 * (m₂ : ℝ) * (Δ - θ 1) ^ 2 := by ring
      nlinarith [mul_nonneg (Nat.cast_nonneg m₂) (sq_nonneg (Δ - θ 1))]
    linarith

/-- Exact $k$-means objective of the splitting solution (`A.tex:606`):
$\mathcal{L}_{\mathrm{split}} = n_1 (\Delta - D)^2$. -/
theorem clusteringObj_sq_tightness_split (n₁ m₂ : ℕ) (Δ D : ℝ) :
    clusteringObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
      (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) =
      (n₁ : ℝ) * (Δ - D) ^ 2 := by
  rw [clusteringObj_eq_sum, sum_tightness_split]
  simp only [tightnessPoints, tightnessSplitPart, tightnessSplitProto, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.dist_eq, sub_self, abs_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- **$k$-means heavy-cluster-splitting failure (`A.tex:609-626`)**: whenever
$\Delta / D < 1 + \sqrt{2 m_2 / n_1}$, the splitting solution strictly improves on the benchmark
profiled objective $\min_{\theta} \mathcal{L}_n(\mathcal{C}^*, \theta)$, so $\mathcal{C}^*$ is
strictly suboptimal and no solution achieving at most $\mathcal{L}_{\mathrm{split}}$ (in
particular, no global minimizer) can recover $\mathcal{C}^*$ up to relabeling. -/
theorem tightness_kmeans_split_lt_correct {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hm₂ : 0 < m₂)
    {Δ D : ℝ} (hD : 0 < D) (hΔ : D ≤ Δ)
    (hratio : Δ / D < 1 + Real.sqrt ((2 * (m₂ : ℝ)) / (n₁ : ℝ))) :
    clusteringObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
        (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) <
      partitionOptObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
        (tightnessBenchPart n₁ m₂) ∧
    optObj (Fin 2) (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2) Set.univ <
      partitionOptObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
        (tightnessBenchPart n₁ m₂) ∧
    ∀ cOpt : Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂) → Fin 2,
      partitionOptObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2) cOpt ≤
        clusteringObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
          (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) →
      0 < hammingDist cOpt (tightnessBenchPart n₁ m₂) := by
  let _ : Nonempty (Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)) := ⟨Sum.inl ⟨0, hn₁⟩⟩
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hsub_nn : 0 ≤ (Δ - D) / D := div_nonneg (sub_nonneg.mpr hΔ) hD.le
  have hlt_sqrt : (Δ - D) / D < Real.sqrt ((2 * (m₂ : ℝ)) / (n₁ : ℝ)) := by
    have h1 : Δ / D - 1 = (Δ - D) / D := by field_simp [hD.ne']
    linarith
  have hsq_lt : ((Δ - D) / D) ^ 2 < (2 * (m₂ : ℝ)) / (n₁ : ℝ) := by
    have hr := pow_lt_pow_left₀ hlt_sqrt hsub_nn (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hr
  have hcost_lt : (n₁ : ℝ) * (Δ - D) ^ 2 < 2 * (m₂ : ℝ) * D ^ 2 := by
    rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hD) hn₁_pos] at hsq_lt
    linarith
  have hsplit_lt :
      clusteringObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
          (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) <
        partitionOptObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
          (tightnessBenchPart n₁ m₂) := by
    rw [clusteringObj_sq_tightness_split, partitionOptObj_sq_tightness_correct]
    exact hcost_lt
  have hopt_le : optObj (Fin 2) (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2) Set.univ ≤
      clusteringObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
        (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) :=
    optObj_le _ isAdmissibleLoss_sq _ fun _ ↦ Set.mem_univ _
  exact ⟨hsplit_lt, hopt_le.trans_lt hsplit_lt, fun cOpt hcOpt ↦
    hammingDist_pos_of_partitionOptObj_lt _ _ (hcOpt.trans_lt hsplit_lt)⟩

/-- Exact $c_b$-parameterized form of the $k$-means tightness threshold (`A.tex:622-626`):
when $n_1 \le 2 m_2$, we have $2 m_2 / n_1 = 1 / c_b - 1 < 1 / c_b$, so $\Delta / D <
1 + \sqrt{1 / c_b - 1}$ triggers heavy-cluster-splitting failure. -/
theorem tightness_kmeans_cb_form {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hm₂ : 0 < m₂)
    (himbal : n₁ ≤ 2 * m₂) {Δ D : ℝ} (hD : 0 < D) (hΔ : D ≤ Δ) :
    let cb := balanceCoeff (tightnessBenchPart n₁ m₂)
    ((2 * (m₂ : ℝ)) / (n₁ : ℝ) = 1 / cb - 1 ∧
      Real.sqrt ((2 * (m₂ : ℝ)) / (n₁ : ℝ)) < 1 / Real.sqrt cb) ∧
    (Δ / D < 1 + Real.sqrt (1 / cb - 1) →
      optObj (Fin 2) (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2) Set.univ <
        partitionOptObj (tightnessPoints n₁ m₂ Δ D) (fun r ↦ r ^ 2)
          (tightnessBenchPart n₁ m₂)) := by
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hcb : balanceCoeff (tightnessBenchPart n₁ m₂) =
      (n₁ : ℝ) / ((n₁ : ℝ) + 2 * (m₂ : ℝ)) :=
    balanceCoeff_tightnessBenchPart hn₁ himbal
  have hcb_pos : 0 < balanceCoeff (tightnessBenchPart n₁ m₂) := by rw [hcb]; positivity
  have hratio_eq : (2 * (m₂ : ℝ)) / (n₁ : ℝ) =
      1 / balanceCoeff (tightnessBenchPart n₁ m₂) - 1 := by
    rw [hcb]; field_simp [hn₁_pos.ne']; ring
  have hsqrt_lt : Real.sqrt ((2 * (m₂ : ℝ)) / (n₁ : ℝ)) <
      1 / Real.sqrt (balanceCoeff (tightnessBenchPart n₁ m₂)) := by
    have hrhs : 1 / Real.sqrt (balanceCoeff (tightnessBenchPart n₁ m₂)) =
        Real.sqrt (1 / balanceCoeff (tightnessBenchPart n₁ m₂)) := by
      simp only [one_div, Real.sqrt_inv]
    rw [hratio_eq, hrhs]
    exact Real.sqrt_lt_sqrt (by rw [← hratio_eq]; positivity) (by linarith)
  refine ⟨⟨hratio_eq, hsqrt_lt⟩, fun hlt ↦ ?_⟩
  rw [← hratio_eq] at hlt
  exact (tightness_kmeans_split_lt_correct hn₁ hm₂ hD hΔ hlt).2.1

end KMeansTightness

/-! ### Section 3: Tightness for $k$-Medoids / Continuous $k$-Median (`A.tex:630-668`) -/

section KMedoidsTightness

/-- Exact linear-loss objective of the benchmark pair $(\mathcal{C}^*, \theta^*)$ (`A.tex:641`):
$\mathcal{L}_{\mathrm{correct}} = 2 m_2 D = n_2 D$. -/
theorem clusteringObj_id_tightness_correct (n₁ m₂ : ℕ) (Δ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    clusteringObj (tightnessPoints n₁ m₂ Δ D) id
      (tightnessBenchPart n₁ m₂) (tightnessBenchProto Δ) = 2 * (m₂ : ℝ) * D := by
  rw [clusteringObj_eq_sum, sum_tightness_split]
  simp only [tightnessPoints, tightnessBenchPart, tightnessBenchProto, Matrix.cons_val_zero,
    Matrix.cons_val_one, id_eq, Real.dist_eq, sub_zero, abs_zero, Finset.sum_const_zero, zero_add]
  have h1 : |Δ - D - Δ| = D := by rw [show Δ - D - Δ = -D by ring, abs_neg, abs_of_nonneg hD]
  have h2 : |Δ + D - Δ| = D := by rw [show Δ + D - Δ = D by ring, abs_of_nonneg hD]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact linear-loss profiled objective of the benchmark partition $\mathcal{C}^*$:
$\min_{\theta} \mathcal{L}_n(\mathcal{C}^*, \theta) = 2 m_2 D = n_2 D$. -/
theorem partitionOptObj_id_tightness_correct (n₁ m₂ : ℕ) (Δ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    partitionOptObj (tightnessPoints n₁ m₂ Δ D) id
      (tightnessBenchPart n₁ m₂) = 2 * (m₂ : ℝ) * D := by
  refine le_antisymm ?_ (le_partitionOptObj _ _ _ fun θ ↦ ?_)
  · exact (partitionOptObj_le _ isAdmissibleLoss_id _ (tightnessBenchProto Δ)).trans_eq
      (clusteringObj_id_tightness_correct n₁ m₂ Δ hD)
  · rw [clusteringObj_eq_sum, sum_tightness_split]
    simp only [tightnessPoints, tightnessBenchPart, id_eq, Real.dist_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : 0 ≤ (n₁ : ℝ) * |0 - θ 0| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have htri : 2 * D ≤ |Δ - D - θ 1| + |Δ + D - θ 1| := by
      have hsub : (Δ + D - θ 1) - (Δ - D - θ 1) = 2 * D := by ring
      have h := abs_sub (Δ + D - θ 1) (Δ - D - θ 1)
      rw [hsub, abs_of_nonneg (by linarith)] at h
      linarith
    have hm_tri : 2 * (m₂ : ℝ) * D ≤ (m₂ : ℝ) * (|Δ - D - θ 1| + |Δ + D - θ 1|) := by
      have hm_nn : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg m₂
      nlinarith [mul_nonneg hm_nn (by linarith : 0 ≤ |Δ - D - θ 1| + |Δ + D - θ 1| - 2 * D)]
    linarith

/-- Exact linear-loss objective of the splitting solution (`A.tex:651`):
$\mathcal{L}_{\mathrm{split}} = n_1 (\Delta - D)$ when $D \le \Delta$. -/
theorem clusteringObj_id_tightness_split (n₁ m₂ : ℕ) {Δ D : ℝ} (hΔ : D ≤ Δ) :
    clusteringObj (tightnessPoints n₁ m₂ Δ D) id
      (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) = (n₁ : ℝ) * (Δ - D) := by
  rw [clusteringObj_eq_sum, sum_tightness_split]
  simp only [tightnessPoints, tightnessSplitPart, tightnessSplitProto, Matrix.cons_val_zero,
    Matrix.cons_val_one, id_eq, Real.dist_eq, sub_self, abs_zero, Finset.sum_const_zero, add_zero,
    zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hΔ), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Linear-loss heavy-cluster-splitting failure (`A.tex:655-667`)**: for any feasible prototype
set $\Theta$ containing $\{\Delta - D, \Delta + D\}$ (covering both continuous $k$-median with
$\Theta = \mathbb{R}$ and discrete $k$-medoids with $\Theta = S$), whenever
$\Delta / D < 1 + 2 m_2 / n_1$, the splitting solution strictly beats $\min_\theta
\mathcal{L}_n(\mathcal{C}^*, \theta)$, so no global minimizer over $\Theta^2$ can recover
$\mathcal{C}^*$. -/
theorem tightness_kmedoids_split_lt_correct {n₁ m₂ : ℕ} (hn₁ : 0 < n₁)
    {Δ D : ℝ} (hD : 0 < D) (hΔ : D ≤ Δ) (Θ : Set ℝ)
    (hΘ : ∀ j : Fin 2, tightnessSplitProto Δ D j ∈ Θ)
    (hratio : Δ / D < 1 + (2 * (m₂ : ℝ)) / (n₁ : ℝ)) :
    clusteringObj (tightnessPoints n₁ m₂ Δ D) id
        (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) <
      partitionOptObj (tightnessPoints n₁ m₂ Δ D) id (tightnessBenchPart n₁ m₂) ∧
    optObj (Fin 2) (tightnessPoints n₁ m₂ Δ D) id Θ <
      partitionOptObj (tightnessPoints n₁ m₂ Δ D) id (tightnessBenchPart n₁ m₂) ∧
    ∀ cOpt : Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂) → Fin 2,
      partitionOptObj (tightnessPoints n₁ m₂ Δ D) id cOpt ≤
        clusteringObj (tightnessPoints n₁ m₂ Δ D) id
          (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) →
      0 < hammingDist cOpt (tightnessBenchPart n₁ m₂) := by
  let _ : Nonempty (Fin n₁ ⊕ (Fin m₂ ⊕ Fin m₂)) := ⟨Sum.inl ⟨0, hn₁⟩⟩
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hlt : (Δ - D) / D < (2 * (m₂ : ℝ)) / (n₁ : ℝ) := by
    have h1 : Δ / D - 1 = (Δ - D) / D := by field_simp [hD.ne']
    linarith
  have hcost_lt : (n₁ : ℝ) * (Δ - D) < 2 * (m₂ : ℝ) * D := by
    rw [div_lt_div_iff₀ hD hn₁_pos] at hlt
    linarith
  have hsplit_lt :
      clusteringObj (tightnessPoints n₁ m₂ Δ D) id
          (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) <
        partitionOptObj (tightnessPoints n₁ m₂ Δ D) id (tightnessBenchPart n₁ m₂) := by
    rw [clusteringObj_id_tightness_split n₁ m₂ hΔ,
      partitionOptObj_id_tightness_correct n₁ m₂ Δ hD.le]
    exact hcost_lt
  have hopt_le : optObj (Fin 2) (tightnessPoints n₁ m₂ Δ D) id Θ ≤
      clusteringObj (tightnessPoints n₁ m₂ Δ D) id
        (tightnessSplitPart n₁ m₂) (tightnessSplitProto Δ D) :=
    optObj_le _ isAdmissibleLoss_id _ hΘ
  exact ⟨hsplit_lt, hopt_le.trans_lt hsplit_lt, fun cOpt hcOpt ↦
    hammingDist_pos_of_partitionOptObj_lt _ _ (hcOpt.trans_lt hsplit_lt)⟩

/-- Exact $c_b$-parameterized form for both continuous $k$-median ($\Theta = \mathbb{R}$) and
discrete $k$-medoids ($\Theta = S$) (`A.tex:663-667`): when $n_1 \le 2 m_2$, we have
$1 + 2 m_2 / n_1 = 1 / c_b < 1 + 1 / c_b$, and $\Delta / D < 1 / c_b$ triggers splitting failure
for both continuous and discrete $k$-medoids. -/
theorem tightness_kmedoids_cb_form {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hm₂ : 0 < m₂)
    (himbal : n₁ ≤ 2 * m₂) {Δ D : ℝ} (hD : 0 < D) (hΔ : D ≤ Δ) :
    let x := tightnessPoints n₁ m₂ Δ D
    let cStar := tightnessBenchPart n₁ m₂
    let cb := balanceCoeff cStar
    (1 + (2 * (m₂ : ℝ)) / (n₁ : ℝ) = 1 / cb ∧ 1 / cb < 1 + 1 / cb) ∧
    (Δ / D < 1 / cb →
      optObj (Fin 2) x id Set.univ < partitionOptObj x id cStar ∧
      optObj (Fin 2) x id (Set.range x) < partitionOptObj x id cStar) := by
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hcb : balanceCoeff (tightnessBenchPart n₁ m₂) =
      (n₁ : ℝ) / ((n₁ : ℝ) + 2 * (m₂ : ℝ)) :=
    balanceCoeff_tightnessBenchPart hn₁ himbal
  have heq : 1 + (2 * (m₂ : ℝ)) / (n₁ : ℝ) = 1 / balanceCoeff (tightnessBenchPart n₁ m₂) := by
    rw [hcb]; field_simp [hn₁_pos.ne']
  refine ⟨⟨heq, by linarith⟩, fun hlt ↦ ?_⟩
  rw [← heq] at hlt
  exact ⟨(tightness_kmedoids_split_lt_correct hn₁ hD hΔ Set.univ (fun _ ↦ Set.mem_univ _) hlt).2.1,
    (tightness_kmedoids_split_lt_correct hn₁ hD hΔ (Set.range (tightnessPoints n₁ m₂ Δ D))
      (tightnessSplitProto_mem_range hm₂ Δ D) hlt).2.1⟩

end KMedoidsTightness

/-! ### Section 4: Scaling Separation and Non-Degenerate Witnesses (`A.tex:670-677`) -/

section TightnessComparison

/-- Strict scaling separation (`A.tex:670-677`): in the imbalance regime $n_1 < n_2 = 2 m_2$
(equivalently $c_b < 1 / 2$), the linear-loss splitting failure threshold $1 + n_2 / n_1 = 1 / c_b$
strictly exceeds the $k$-means splitting threshold $1 + \sqrt{n_2 / n_1} = 1 + \sqrt{1 / c_b - 1}$.
-/
theorem tightness_scaling_lt {n₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hstrict : n₁ < 2 * m₂) :
    let r : ℝ := (2 * (m₂ : ℝ)) / (n₁ : ℝ)
    1 + Real.sqrt r < 1 + r := by
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hr : 1 < (2 * (m₂ : ℝ)) / (n₁ : ℝ) := by
    rw [one_lt_div hn₁_pos]; exact_mod_cast hstrict
  have hsqrt : Real.sqrt ((2 * (m₂ : ℝ)) / (n₁ : ℝ)) < (2 * (m₂ : ℝ)) / (n₁ : ℝ) := by
    have hr_sq : (2 * (m₂ : ℝ)) / (n₁ : ℝ) < ((2 * (m₂ : ℝ)) / (n₁ : ℝ)) ^ 2 := by nlinarith
    conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ (2 * (m₂ : ℝ)) / (n₁ : ℝ))]
    exact Real.sqrt_lt_sqrt (by positivity) hr_sq
  linarith

/-- Non-degenerate separated witnesses ($\gamma > 0$, $0 < c_b < 1 / 2$) instantiating
Appendix A.2 (`A.tex:560-678`):
1. With $(n_1, m_2, D, \Delta) = (1, 4, 1, 7 / 2)$ ($\gamma = 3 / 2 > 0$, $c_b = 1 / 9$), both
   $k$-means and continuous/discrete $k$-medoids suffer heavy-cluster-splitting failure.
2. With $(n_1, m_2, D, \Delta) = (1, 25, 1, 20)$ ($\gamma = 18 > 0$, $c_b = 1 / 51$), Theorem 4.1(i)
   certifies strict exact recovery of `cStar` for $k$-means while both continuous $k$-median and
   discrete $k$-medoids strictly fail via heavy-cluster splitting. -/
theorem exists_nondegenerate_two_cluster_tightness :
    (∃ (Δ D : ℝ), 0 < D ∧ 2 * D < Δ ∧ 0 < balanceCoeff (tightnessBenchPart 1 4) ∧
        balanceCoeff (tightnessBenchPart 1 4) < 1 / 2 ∧
        optObj (Fin 2) (tightnessPoints 1 4 Δ D) (fun r ↦ r ^ 2) Set.univ <
          partitionOptObj (tightnessPoints 1 4 Δ D) (fun r ↦ r ^ 2) (tightnessBenchPart 1 4) ∧
        optObj (Fin 2) (tightnessPoints 1 4 Δ D) id Set.univ <
          partitionOptObj (tightnessPoints 1 4 Δ D) id (tightnessBenchPart 1 4) ∧
        optObj (Fin 2) (tightnessPoints 1 4 Δ D) id (Set.range (tightnessPoints 1 4 Δ D)) <
          partitionOptObj (tightnessPoints 1 4 Δ D) id (tightnessBenchPart 1 4)) ∧
    (∃ (Δ D : ℝ), 0 < D ∧ 2 * D < Δ ∧ 0 < balanceCoeff (tightnessBenchPart 1 25) ∧
        balanceCoeff (tightnessBenchPart 1 25) < 1 / 2 ∧
        (∀ cHat : Fin 1 ⊕ (Fin 25 ⊕ Fin 25) → Fin 2,
          0 < hammingDist cHat (tightnessBenchPart 1 25) →
          partitionOptObj (tightnessPoints 1 25 Δ D) (fun r ↦ r ^ 2) (tightnessBenchPart 1 25) <
            partitionOptObj (tightnessPoints 1 25 Δ D) (fun r ↦ r ^ 2) cHat) ∧
        optObj (Fin 2) (tightnessPoints 1 25 Δ D) id Set.univ <
          partitionOptObj (tightnessPoints 1 25 Δ D) id (tightnessBenchPart 1 25) ∧
        optObj (Fin 2) (tightnessPoints 1 25 Δ D) id (Set.range (tightnessPoints 1 25 Δ D)) <
          partitionOptObj (tightnessPoints 1 25 Δ D) id (tightnessBenchPart 1 25)) := by
  constructor
  · refine ⟨7 / 2, 1, one_pos, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · rw [balanceCoeff_tightnessBenchPart one_pos (by decide)]; norm_num
    · rw [balanceCoeff_tightnessBenchPart one_pos (by decide)]; norm_num
    · refine (tightness_kmeans_split_lt_correct one_pos (by decide) one_pos (by norm_num) ?_).2.1
      have h2 : (5 / 2 : ℝ) < Real.sqrt 8 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      norm_num; linarith
    · exact (tightness_kmedoids_split_lt_correct one_pos one_pos (by norm_num) Set.univ
        (fun _ ↦ Set.mem_univ _) (by norm_num)).2.1
    · exact (tightness_kmedoids_split_lt_correct one_pos one_pos (by norm_num)
        (Set.range (tightnessPoints 1 4 (7 / 2) 1))
        (tightnessSplitProto_mem_range (by decide) (7 / 2) 1) (by norm_num)).2.1
  · refine ⟨20, 1, one_pos, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · rw [balanceCoeff_tightnessBenchPart one_pos (by decide)]; norm_num
    · rw [balanceCoeff_tightnessBenchPart one_pos (by decide)]; norm_num
    · intro cHat hdiff
      have hx : ∀ i, dist (tightnessPoints 1 25 20 1 i)
          (tightnessBenchProto 20 (tightnessBenchPart 1 25 i)) ≤ 1 := fun i ↦ by
        rcases i with _ | _ | _ <;> simp [tightnessPoints, tightnessBenchPart,
          tightnessBenchProto]
      have hsep : (20 : ℝ) ≤ dist (tightnessBenchProto 20 0) (tightnessBenchProto 20 1) := by
        simp [tightnessBenchProto, Real.dist_eq]
      have hthr : balanceCoeff (tightnessBenchPart 1 25) * (20 - 2 * 1) ^ 2 > 4 * 1 ^ 2 := by
        rw [balanceCoeff_tightnessBenchPart one_pos (by decide)]; norm_num
      exact two_cluster_exact_recovery_kmeans hx (by norm_num) hsep hthr hdiff
    · exact (tightness_kmedoids_split_lt_correct one_pos one_pos (by norm_num) Set.univ
        (fun _ ↦ Set.mem_univ _) (by norm_num)).2.1
    · exact (tightness_kmedoids_split_lt_correct one_pos one_pos (by norm_num)
        (Set.range (tightnessPoints 1 25 20 1))
        (tightnessSplitProto_mem_range (by decide) 20 1) (by norm_num)).2.1

end TightnessComparison

end Papers.arxiv_2604_07744
