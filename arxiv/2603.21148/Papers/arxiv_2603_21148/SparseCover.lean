module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.Defs

/-!
# Sparse Neighborhood Covers and Space-Charging Lemmas

This module formalizes the sparse neighborhood cover theorem, its sharp threshold analysis, and
the cluster-sum space-charging inequalities from `arXiv:2603.21148v1` under standard Lean axioms:
1. A counterexample disproving the literal statement of Theorem `thm:Sparse-Cover` (`ANN.tex:60-64`)
   for $1 < \beta < 2$, together with a non-vacuity witness.
2. A self-contained finite-sample-space Thorup--Zwick proof of the sharp repaired sparse
   neighborhood cover theorem: for every finite nonempty pseudometric space $X$, integer $k \ge 1$,
   and $r > 0$, there exists a $(4k - 2, r)$-sparse cover of nonempty clusters with sparsity at
   most $2k |X|^{1 + 1/k}$.
3. Superadditivity / cluster-sum space-charging inequalities (`ANN.tex:227-233`,
   `rem:ANN_General_Norms` at `ANN.tex:299-301`).

## Main declarations

* `Papers.arxiv_2603_21148.not_exists_sparseCover_of_lt_two`: counterexample showing no
  $(\beta, r)$-sparse cover exists on a 3-point metric space when $\beta < 2$ and $r > 0$.
* `Papers.arxiv_2603_21148.sparseCover_counterexample_nonvacuous`: non-vacuity witness with
  $1 < \beta < 2$ and $r > 0$.
* `Papers.arxiv_2603_21148.cover_card_le_sparsity`: a collection of nonempty clusters has
  cardinality at most its sparsity.
* `Papers.arxiv_2603_21148.sum_card_rpow_le_sparsity_mul`: space-charging inequality
  $\sum_{S \in \mathcal{S}} |S|^{\alpha} \le \left(\sum_{S \in \mathcal{S}} |S|\right)
  m^{\alpha - 1}$ for $\alpha \ge 1$ and $|S| \le m$.
* `Papers.arxiv_2603_21148.exists_sparseCover_sharp`: sharp repaired sparse cover existence
  theorem with diameter parameter $4k - 2$ and sparsity at most $2k |X|^{1 + 1/k}$.
* `Papers.arxiv_2603_21148.exists_sparseCover_general_shaving`: parameter specialization
  $k = \lceil 1/\delta \rceil$ yielding $\sum_{S \in \mathcal{S}} |S|^{\alpha} \le
  2k |X|^{\alpha + \delta}$ for all $\alpha \ge 1$.

## Source correspondence

* Theorem `thm:Sparse-Cover` (`ANN.tex:60-64`): `not_exists_sparseCover_of_lt_two`,
  `sparseCover_counterexample_nonvacuous`, `exists_sparseCover_sharp`
* Space-charging step (`ANN.tex:227-233`): `sum_card_rpow_le_sparsity_mul`
* Remark `rem:ANN_General_Norms` (`ANN.tex:299-301`): `exists_sparseCover_general_shaving`

## Formalization Notes

Theorem `thm:Sparse-Cover` (`ANN.tex:60-64`, `arXiv:2603.21148v1`) states that a $(\beta, r)$-sparse
cover exists for all $\beta > 1$ and $r > 0$. For $\beta < 2$ this is impossible on the 3-point
metric space $\{0, r, 2r\} \subset \mathbb{R}$, because the closed ball of radius $r$ around $r$
equals $\{0, r, 2r\}$ and has diameter $2r > \beta r$. The theorem holds with the sharp threshold
$\beta = 4k - 2 \ge 2$ for integers $k \ge 1$, proved in `exists_sparseCover_sharp`.
-/

public section

namespace Papers.arxiv_2603_21148

open scoped BigOperators
open Finset

/-! ### 1. Disproof of Literal `thm:Sparse-Cover` for $\beta < 2$ -/

/-- For any $\beta < 2$ and $r > 0$, there exists a 3-point finite subset $X \subset \mathbb{R}$
admitting no $(\beta, r)$-sparse cover. Specifically, for $X = \{0, r, 2r\}$, the closed ball
$B(r, r) \cap X$ contains both $0$ and $2r$, forcing any cluster containing it to have diameter at
least $2r > \beta r$. -/
theorem not_exists_sparseCover_of_lt_two {β r : ℝ} (hβ : β < 2) (hr : 0 < r) :
    ∃ X : Finset ℝ, X.card = 3 ∧ ∀ 𝒮 : Finset (Finset ℝ), ¬ IsSparseCover X β r 𝒮 := by
  refine ⟨{0, r, 2 * r}, ?_, ?_⟩
  · have h0r : (0 : ℝ) ≠ r := ne_of_lt hr
    have h02r : (0 : ℝ) ≠ 2 * r := ne_of_lt (by linarith)
    have hr2r : r ≠ 2 * r := ne_of_lt (by linarith)
    simp [Finset.card_insert_of_notMem, h0r, h02r, hr2r]
  · intro 𝒮 h𝒮
    rw [isSparseCover_iff] at h𝒮
    have hr_mem : r ∈ ({0, r, 2 * r} : Finset ℝ) := by simp
    obtain ⟨S, hS, hcov⟩ := h𝒮.2.2 r hr_mem
    have h0_ball : (0 : ℝ) ∈ metricBallIn ({0, r, 2 * r} : Finset ℝ) r r := by
      rw [mem_metricBallIn_iff]
      refine ⟨by simp, ?_⟩
      rw [Real.dist_eq]
      simp [abs_of_pos hr]
    have h2r_ball : (2 * r : ℝ) ∈ metricBallIn ({0, r, 2 * r} : Finset ℝ) r r := by
      rw [mem_metricBallIn_iff]
      refine ⟨by simp, ?_⟩
      rw [Real.dist_eq]
      have hsub : r - 2 * r = -r := by ring
      rw [hsub, abs_neg, abs_of_pos hr]
    have hdiam := h𝒮.2.1 S hS 0 (hcov h0_ball) (2 * r) (hcov h2r_ball)
    rw [Real.dist_eq] at hdiam
    have hsub : (0 : ℝ) - 2 * r = -(2 * r) := by ring
    rw [hsub, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2 * r)] at hdiam
    nlinarith

/-- Non-vacuity witness for `not_exists_sparseCover_of_lt_two` in the stated range $1 < \beta < 2$
and $r > 0$. -/
theorem sparseCover_counterexample_nonvacuous :
    ∃ β r : ℝ, 1 < β ∧ β < 2 ∧ 0 < r ∧
      ∃ X : Finset ℝ, X.card = 3 ∧ ∀ 𝒮 : Finset (Finset ℝ), ¬ IsSparseCover X β r 𝒮 :=
  ⟨3 / 2, 1, by norm_num, by norm_num, by norm_num,
    not_exists_sparseCover_of_lt_two (by norm_num) (by norm_num)⟩

/-! ### 2. Basic Sparsity and Space-Charging Inequalities -/

/-- A collection of nonempty clusters has cardinality at most its sparsity. -/
theorem cover_card_le_sparsity {M : Type*} {𝒮 : Finset (Finset M)}
    (h : ∀ S ∈ 𝒮, S.Nonempty) : 𝒮.card ≤ coverSparsity 𝒮 := by
  rw [coverSparsity_def]
  calc
    𝒮.card = ∑ _S ∈ 𝒮, 1 := by simp
    _ ≤ ∑ S ∈ 𝒮, S.card := Finset.sum_le_sum fun S hS ↦ Finset.one_le_card.mpr (h S hS)

/-- Space-charging inequality: for $\alpha \ge 1$ and any collection of clusters $\mathcal{S}$ each
of size at most $m$,
$\sum_{S \in \mathcal{S}} |S|^{\alpha} \le \left(\sum_{S \in \mathcal{S}} |S|\right)
m^{\alpha - 1}$. -/
theorem sum_card_rpow_le_sparsity_mul {M : Type*} (𝒮 : Finset (Finset M)) (m : ℕ)
    {α : ℝ} (hα : 1 ≤ α) (hm : ∀ S ∈ 𝒮, S.card ≤ m) :
    ∑ S ∈ 𝒮, (S.card : ℝ) ^ α ≤ (coverSparsity 𝒮 : ℝ) * (m : ℝ) ^ (α - 1) := by
  rw [coverSparsity_def, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  by_cases h0 : S.card = 0
  · have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
    simp [h0, Real.zero_rpow hαpos.ne']
  · have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hsplit : (S.card : ℝ) ^ α = (S.card : ℝ) * (S.card : ℝ) ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [Real.rpow_add hSpos, Real.rpow_one]
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ hSpos.le
    exact Real.rpow_le_rpow hSpos.le (Nat.cast_le.mpr (hm S hS)) (by linarith)

/-! ### 3. Thorup--Zwick Hierarchy and Finite-Sample-Space Averaging -/

section ThorupZwick

/-- The $j$-th sampled layer $A_j(\omega)$ over a finite type $\alpha$:
$A_0(\omega) = \alpha$, $A_j(\omega) = \{x : \forall i < j,\, \omega_i(x) = 0\}$ for $j \le K$,
and $A_j(\omega) = \emptyset$ for $j > K$. -/
private def sampledSub {α : Type*} [Fintype α] {K q : ℕ}
    (ω : Fin K → α → Fin q) (j : ℕ) : Finset α :=
  if j ≤ K then
    Finset.univ.filter (fun x ↦ ∀ i : Fin K, i.val < j → (ω i x).val = 0)
  else
    ∅

private theorem sampledSub_zero {α : Type*} [Fintype α] {K q : ℕ}
    (ω : Fin K → α → Fin q) :
    sampledSub ω 0 = Finset.univ := by
  ext x
  simp [sampledSub]

private theorem sampledSub_gt {α : Type*} [Fintype α] {K q : ℕ}
    (ω : Fin K → α → Fin q) {j : ℕ} (hj : K < j) :
    sampledSub ω j = ∅ := by
  simp [sampledSub, Nat.not_le_of_lt hj]

private theorem mem_sampledSub_succ_iff {α : Type*} [Fintype α] {K q : ℕ}
    (ω : Fin K → α → Fin q) {j : ℕ} (hj : j < K) (x : α) :
    x ∈ sampledSub ω (j + 1) ↔ x ∈ sampledSub ω j ∧ (ω ⟨j, hj⟩ x).val = 0 := by
  have hj1 : j + 1 ≤ K := hj
  have hj0 : j ≤ K := Nat.le_of_lt hj
  simp only [sampledSub, hj1, hj0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h ⟨j, hj⟩ (Nat.lt_succ_self j)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact h1 i hlt
    · have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq
      simpa [hi_eq] using h2

private theorem mem_sampledSub_top_iff {α : Type*} [Fintype α] {K q : ℕ}
    (ω : Fin K → α → Fin q) (x : α) :
    x ∈ sampledSub ω K ↔ ∀ i : Fin K, (ω i x).val = 0 := by
  simp only [sampledSub, le_refl, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i ↦ h i i.isLt, fun h i _ ↦ h i⟩

/-- Subadditivity of `Finset.sum` over `Finset.biUnion` for `ℕ`-valued functions. -/
private theorem sum_biUnion_le_nat {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (g : ι → Finset β) (f : β → ℕ) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ i ∈ s, ∑ b ∈ g i, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion :
        ∑ b ∈ g a ∪ s.biUnion g, f b ≤ ∑ b ∈ g a, f b + ∑ b ∈ s.biUnion g, f b := by
      have h := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
      omega
    exact hunion.trans (Nat.add_le_add_left ih _)

/-- Predicate stating that every point $a \in A$ lies at distance strictly greater than $R$ from
$x$. Vacuously true when $A = \emptyset$. -/
private def farFrom {M : Type*} [PseudoMetricSpace M] {X : Finset M}
    (A : Finset {x // x ∈ X}) (x : M) (R : ℝ) : Prop :=
  ∀ a ∈ A, R < dist x a.val

/-- The Thorup--Zwick cluster around $w \in A_j(\omega)$ at level $j$:
$\{x \in X : d(w, x) \le (2j + 1) r \wedge \forall a \in A_{j+1}(\omega),\, d(w, x) < d(x, a)\}$. -/
private noncomputable def tzCluster {M : Type*} [PseudoMetricSpace M] {X : Finset M} {K q : ℕ}
    (r : ℝ) (ω : Fin K → {x // x ∈ X} → Fin q) (j : ℕ) (w : {x // x ∈ X}) : Finset M :=
  @Finset.filter M
    (fun x ↦
      dist w.val x ≤ (2 * (j : ℝ) + 1) * r ∧ farFrom (sampledSub ω (j + 1)) x (dist w.val x))
    (Classical.decPred _) X

private theorem mem_tzCluster_iff {M : Type*} [PseudoMetricSpace M] {X : Finset M} {K q : ℕ}
    {r : ℝ} {ω : Fin K → {x // x ∈ X} → Fin q} {j : ℕ} {w : {x // x ∈ X}} {x : M} :
    x ∈ tzCluster r ω j w ↔
      x ∈ X ∧ dist w.val x ≤ (2 * (j : ℝ) + 1) * r ∧
        farFrom (sampledSub ω (j + 1)) x (dist w.val x) := by
  simp [tzCluster]

/-- The collection of all nonempty Thorup--Zwick clusters across levels $j \in \{0, \dots, K\}$. -/
private noncomputable def tzCover {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {X : Finset M} {K q : ℕ}
    (r : ℝ) (ω : Fin K → {x // x ∈ X} → Fin q) : Finset (Finset M) :=
  ((Finset.range (K + 1)).biUnion fun j ↦
    (sampledSub ω j).image (tzCluster r ω j)).filter Finset.Nonempty

private theorem tzCover_nonempty {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {X : Finset M} {K q : ℕ} (r : ℝ) (ω : Fin K → {x // x ∈ X} → Fin q) :
    ∀ S ∈ tzCover r ω, S.Nonempty := by
  intro S hS
  exact (Finset.mem_filter.mp hS).2

private theorem tzCover_isSparseCover {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {X : Finset M} {K q : ℕ} {r : ℝ} (hr : 0 < r) (ω : Fin K → {x // x ∈ X} → Fin q) :
    IsSparseCover X (4 * ((K + 1 : ℕ) : ℝ) - 2) r (tzCover r ω) := by
  classical
  rw [isSparseCover_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    have hmem := (Finset.mem_filter.mp hS).1
    rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨w, _, rfl⟩
    intro x hx
    exact (mem_tzCluster_iff.mp hx).1
  · intro S hS x hx y hy
    have hmem := (Finset.mem_filter.mp hS).1
    rcases Finset.mem_biUnion.mp hmem with ⟨j, hj_range, hj⟩
    rcases Finset.mem_image.mp hj with ⟨w, _, rfl⟩
    have hx' : dist w.val x ≤ (2 * (j : ℝ) + 1) * r := (mem_tzCluster_iff.mp hx).2.1
    have hy' : dist w.val y ≤ (2 * (j : ℝ) + 1) * r := (mem_tzCluster_iff.mp hy).2.1
    have hj_le : (j : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_range))
    have htri : dist x y ≤ dist x w.val + dist w.val y := dist_triangle x w.val y
    rw [dist_comm x w.val] at htri
    have hKcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hKcast]
    nlinarith
  · intro u hu
    let P : ℕ → Prop := fun j ↦ farFrom (sampledSub ω (j + 1)) u ((2 * (j : ℝ) + 2) * r)
    have hPK : P K := by
      intro a ha
      rw [sampledSub_gt ω (Nat.lt_succ_self K)] at ha
      exact False.elim (Finset.notMem_empty a ha)
    have hex : ∃ j, P j := ⟨K, hPK⟩
    set j : ℕ := Nat.find hex with hj_eq
    have hjP : P j := Nat.find_spec hex
    have hj_le : j ≤ K := Nat.find_min' hex hPK
    have hj_range : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
    have hw_ex : ∃ w ∈ sampledSub ω j, dist u w.val ≤ 2 * (j : ℝ) * r := by
      cases hj_val : j with
      | zero =>
        refine ⟨⟨u, hu⟩, ?_, ?_⟩
        · rw [sampledSub_zero]
          exact Finset.mem_univ _
        · simp
      | succ m =>
        have hlt : m < Nat.find hex := by omega
        have hnot : ¬ P m := Nat.find_min hex hlt
        dsimp only [P, farFrom] at hnot
        push Not at hnot
        rcases hnot with ⟨w, hw, hdist⟩
        refine ⟨w, hw, ?_⟩
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
    rcases hw_ex with ⟨w, hw, hdist_uw⟩
    have hsub : metricBallIn X u r ⊆ tzCluster r ω j w := by
      intro x hx
      rw [mem_metricBallIn_iff] at hx
      rw [mem_tzCluster_iff]
      refine ⟨hx.1, ?_, ?_⟩
      · have htri : dist w.val x ≤ dist w.val u + dist u x := dist_triangle w.val u x
        rw [dist_comm w.val u] at htri
        linarith
      · intro a ha
        have hfar := hjP a ha
        have htri1 : dist u a.val ≤ dist u x + dist x a.val := dist_triangle u x a.val
        have htri2 : dist w.val x ≤ dist w.val u + dist u x := dist_triangle w.val u x
        rw [dist_comm w.val u] at htri2
        linarith
    refine ⟨tzCluster r ω j w, ?_, hsub⟩
    rw [tzCover, Finset.mem_filter]
    refine ⟨Finset.mem_biUnion.mpr ⟨j, hj_range, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩, ?_⟩
    exact ⟨u, hsub (self_mem_metricBallIn hu hr.le)⟩

/-- Closed-form geometric series identity for $\rho = (q - 1)/q$ with $q \ge 1$. -/
private theorem geom_sum_sub_one_div {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ∑ t ∈ Finset.range m, (((q : ℝ) - 1) / (q : ℝ)) ^ (t + 1) =
      ((q : ℝ) - 1) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ m) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hq)
  have hstep : ((q : ℝ) - 1) - ((q : ℝ) - 1) / (q : ℝ) =
      ((q : ℝ) - 1) * (((q : ℝ) - 1) / (q : ℝ)) := by
    field_simp [hq0]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    set ρ : ℝ := ((q : ℝ) - 1) / (q : ℝ)
    calc
      ((q : ℝ) - 1) * (1 - ρ ^ m) + ρ ^ (m + 1)
          = ((q : ℝ) - 1) - (((q : ℝ) - 1) - ρ) * ρ ^ m := by ring
      _ = ((q : ℝ) - 1) - (((q : ℝ) - 1) * ρ) * ρ ^ m := by rw [hstep]
      _ = ((q : ℝ) - 1) * (1 - ρ ^ (m + 1)) := by ring

private theorem geom_sum_sub_one_div_le {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ∑ t ∈ Finset.range m, (((q : ℝ) - 1) / (q : ℝ)) ^ (t + 1) ≤ (q : ℝ) - 1 := by
  rw [geom_sum_sub_one_div hq m]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hρ0 : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := div_nonneg (by linarith) (by linarith)
  have hpow0 : 0 ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ m := pow_nonneg hρ0 m
  nlinarith

/-- Induction bound on lower-level-set sizes: for any finite set $B$, key function $d : \alpha \to
\mathbb{R}$, and $\rho \in [0, 1]$,
$\sum_{w \in B} \rho^{|\{a \in B : d(a) \le d(w)\}|} \le \sum_{t=0}^{|B|-1} \rho^{t+1}$. -/
private theorem sum_pow_card_le_geom {α : Type*} (d : α → ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ (n : ℕ) (B : Finset α), B.card = n →
      ∑ w ∈ B, ρ ^ (@Finset.filter α (fun a ↦ d a ≤ d w) (Classical.decPred _) B).card ≤
        ∑ t ∈ Finset.range n, ρ ^ (t + 1) := by
  classical
  intro n
  induction n with
  | zero =>
    intro B hB
    rw [Finset.card_eq_zero.mp hB]
    simp
  | succ n ih =>
    intro B hB
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image B d hBne
    let B' : Finset α := B.erase w₀
    have hB'_card : B'.card = n := by
      rw [Finset.card_erase_of_mem hw₀, hB]
      simp
    have hfilt_w₀ :
        @Finset.filter α (fun a ↦ d a ≤ d w₀) (Classical.decPred _) B = B := by
      ext a
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun ha ↦ hmax a ha
    rw [← Finset.add_sum_erase B _ hw₀, hfilt_w₀, hB, Finset.sum_range_succ, add_comm]
    gcongr
    calc
      ∑ w ∈ B', ρ ^ (@Finset.filter α (fun a ↦ d a ≤ d w) (Classical.decPred _) B).card
          ≤ ∑ w ∈ B',
              ρ ^ (@Finset.filter α (fun a ↦ d a ≤ d w) (Classical.decPred _) B').card := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            refine pow_le_pow_of_le_one hρ0 hρ1 ?_
            refine Finset.card_le_card fun a ha ↦ ?_
            rw [Finset.mem_filter] at ha ⊢
            exact ⟨Finset.erase_subset w₀ B ha.1, ha.2⟩
      _ ≤ ∑ t ∈ Finset.range n, ρ ^ (t + 1) := ih B' hB'_card

/-- Fraction of functions $f : \alpha \to \mathrm{Fin}\ q$ avoiding $0$ on a subset $S$. -/
private theorem card_avoid_finset_div {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ} (hq : 1 ≤ q)
    (S : Finset α) :
    ((Finset.univ.filter (fun f : α → Fin q ↦ ∀ a ∈ S, (f a).val ≠ 0)).card : ℝ) /
        (Fintype.card (α → Fin q) : ℝ) =
      (((q : ℝ) - 1) / (q : ℝ)) ^ S.card := by
  let nonZero : Finset (Fin q) := Finset.univ.filter (fun c : Fin q ↦ c.val ≠ 0)
  have hcard_nz : nonZero.card = q - 1 := by
    let zeroFin : Fin q := ⟨0, Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)⟩
    have hEq : nonZero = Finset.univ.erase zeroFin := by
      ext c
      simp [nonZero, zeroFin, Fin.ext_iff]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let T : α → Finset (Fin q) := fun a ↦ if a ∈ S then nonZero else Finset.univ
  have hpi :
      Finset.univ.filter (fun f : α → Fin q ↦ ∀ a ∈ S, (f a).val ≠ 0) = Fintype.piFinset T := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · intro hf a
      split_ifs with ha
      · simp [nonZero, hf a ha]
      · exact Finset.mem_univ _
    · intro hf a ha
      have hfa := hf a
      simp only [ha, ↓reduceIte] at hfa
      exact (Finset.mem_filter.mp hfa).2
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hq)
  rw [hpi, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hdenom : ((q : ℝ) ^ Fintype.card α) = ∏ _a : α, (q : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [hdenom, ← Finset.prod_div_distrib]
  have hterm :
      (∏ a : α, ((T a).card : ℝ) / (q : ℝ)) =
        ∏ a : α, if a ∈ S then ((q : ℝ) - 1) / (q : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    dsimp only [T]
    split_ifs with ha
    · rw [hcard_nz, Nat.cast_sub hq, Nat.cast_one]
    · rw [Finset.card_univ, Fintype.card_fin, div_self hq0]
  rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilter : Finset.univ.filter (fun a : α ↦ a ∈ S) = S := by
    ext a
    simp
  rw [hfilter]

/-- Fraction of functions $f : \alpha \to \mathrm{Fin}\ q$ mapping a fixed $w$ to $0$. -/
private theorem card_zero_at_div {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ} (hq : 1 ≤ q)
    (w : α) :
    ((Finset.univ.filter (fun f : α → Fin q ↦ (f w).val = 0)).card : ℝ) /
        (Fintype.card (α → Fin q) : ℝ) =
      1 / (q : ℝ) := by
  let zeroFin : Fin q := ⟨0, Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)⟩
  let T : α → Finset (Fin q) := fun a ↦ if a = w then {zeroFin} else Finset.univ
  have hpi :
      Finset.univ.filter (fun f : α → Fin q ↦ (f w).val = 0) = Fintype.piFinset T := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · intro hf a
      split_ifs with ha
      · subst ha
        simp [zeroFin, Fin.ext_iff, hf]
      · exact Finset.mem_univ _
    · intro hf
      have hfw := hf w
      simp only [↓reduceIte, Finset.mem_singleton] at hfw
      simp [hfw, zeroFin]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hq)
  rw [hpi, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hdenom : ((q : ℝ) ^ Fintype.card α) = ∏ _a : α, (q : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [hdenom, ← Finset.prod_div_distrib]
  have hterm :
      (∏ a : α, ((T a).card : ℝ) / (q : ℝ)) =
        ∏ a : α, if a = w then 1 / (q : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    dsimp only [T]
    split_ifs with ha
    · simp
    · rw [Finset.card_univ, Fintype.card_fin, div_self hq0]
  rw [hterm, Finset.prod_ite_eq']
  simp

/-- Expected number of elements $w \in B$ that are strictly closer (under $d$) than every
element of $B$ sampled with $f(a) = 0$ is at most $q - 1$. -/
private theorem sum_hits_fixed_le {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ} (hq : 1 ≤ q)
    (B : Finset α) (d : α → ℝ) :
    ∑ f : α → Fin q,
        ((@Finset.filter α (fun w ↦ ∀ a ∈ B, (f a).val = 0 → d w < d a)
          (Classical.decPred _) B).card : ℝ) ≤
      ((q : ℝ) - 1) * (Fintype.card (α → Fin q) : ℝ) := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)⟩⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (α → Fin q) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_le_iff₀ hcard_pos]
  have hswap :
      (∑ f : α → Fin q,
          ((@Finset.filter α (fun w ↦ ∀ a ∈ B, (f a).val = 0 → d w < d a)
            (Classical.decPred _) B).card : ℝ)) =
        ∑ w ∈ B,
          ((Finset.univ.filter (fun f : α → Fin q ↦
            ∀ a ∈ @Finset.filter α (fun a ↦ d a ≤ d w) (Classical.decPred _) B,
              (f a).val ≠ 0)).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hiff :
        (∀ a ∈ B, (f a).val = 0 → d w < d a) ↔
          (∀ a ∈ @Finset.filter α (fun a ↦ d a ≤ d w) (Classical.decPred _) B, (f a).val ≠ 0) := by
      simp only [Finset.mem_filter]
      constructor
      · intro h a ⟨haB, hle⟩ hzero
        exact not_lt_of_ge hle (h a haB hzero)
      · intro h a haB hzero
        by_contra hlt
        exact h a ⟨haB, le_of_not_gt hlt⟩ hzero
    simp [hiff]
  rw [hswap, Finset.sum_div]
  simp_rw [card_avoid_finset_div hq]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hρ0 : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := div_nonneg (by linarith) (by linarith)
  have hρ1 : ((q : ℝ) - 1) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact (sum_pow_card_le_geom d hρ0 hρ1 B.card B rfl).trans (geom_sum_sub_one_div_le hq B.card)

/-- Explicit coordinate-splitting equivalence on `Fin K → β` at index `j'`. -/
private def splitAtFin {K : ℕ} {β : Type*} (j' : Fin K) :
    (Fin K → β) ≃ β × ({i : Fin K // i ≠ j'} → β) where
  toFun ω := (ω j', fun i ↦ ω i.1)
  invFun p i := if h : i = j' then p.1 else p.2 ⟨i, h⟩
  left_inv ω := by
    funext i
    by_cases h : i = j'
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨f, g⟩
    ext
    · simp
    · rename_i i
      simp [i.2]

/-- For any level $j < K$ and key function $d : \alpha \to \mathbb{R}$, the sum over $\omega$ of
the number of $w \in A_j(\omega)$ strictly smaller under $d$ than every element of
$A_{j+1}(\omega)$ is at most $(q - 1) |\Omega|$. -/
private theorem sum_layer_hits_lt_le {α : Type*} [Fintype α] [DecidableEq α] {K q : ℕ}
    (hq : 1 ≤ q) {j : ℕ} (hj : j < K) (d : α → ℝ) :
    ∑ ω : Fin K → α → Fin q,
        ((@Finset.filter α (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), d w < d a)
          (Classical.decPred _) (sampledSub ω j)).card : ℝ) ≤
      ((q : ℝ) - 1) * (Fintype.card (Fin K → α → Fin q) : ℝ) := by
  classical
  let j' : Fin K := ⟨j, hj⟩
  let e := splitAtFin (β := α → Fin q) j'
  have hsplit :
      (∑ ω : Fin K → α → Fin q,
          ((@Finset.filter α (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), d w < d a)
            (Classical.decPred _) (sampledSub ω j)).card : ℝ)) =
        ∑ g : ({i : Fin K // i ≠ j'} → α → Fin q),
          ∑ f : α → Fin q,
            ((@Finset.filter α (fun w ↦ ∀ a ∈ sampledSub (e.symm (f, g)) (j + 1), d w < d a)
              (Classical.decPred _) (sampledSub (e.symm (f, g)) j)).card : ℝ) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsplit]
  have hcard :
      (Fintype.card (Fin K → α → Fin q) : ℝ) =
        (Fintype.card ({i : Fin K // i ≠ j'} → α → Fin q) : ℝ) *
          (Fintype.card (α → Fin q) : ℝ) := by
    have h1 : Fintype.card (Fin K → α → Fin q) =
        Fintype.card ((α → Fin q) × ({i : Fin K // i ≠ j'} → α → Fin q)) :=
      Fintype.card_congr e
    rw [h1, Fintype.card_prod, Nat.cast_mul, mul_comm]
  rw [hcard, ← mul_assoc, mul_comm ((q : ℝ) - 1), mul_assoc]
  have hrhs :
      (Fintype.card ({i : Fin K // i ≠ j'} → α → Fin q) : ℝ) *
          (((q : ℝ) - 1) * (Fintype.card (α → Fin q) : ℝ)) =
        ∑ _g : ({i : Fin K // i ≠ j'} → α → Fin q),
          ((q : ℝ) - 1) * (Fintype.card (α → Fin q) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hrhs]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  let B : Finset α :=
    Finset.univ.filter (fun y ↦ ∀ i : Fin K, (hi : i.val < j) →
      (g ⟨i, fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h)⟩ y).val = 0)
  have hsub_eq : ∀ f : α → Fin q, sampledSub (e.symm (f, g)) j = B := by
    intro f
    ext y
    have hjle : j ≤ K := Nat.le_of_lt hj
    simp only [sampledSub, hjle, ↓reduceIte, B, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    have hne : i ≠ j' := fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h)
    have hev : e.symm (f, g) i = g ⟨i, hne⟩ := by simp [e, splitAtFin, hne]
    rw [hev]
  have hinner :
      (∑ f : α → Fin q,
          ((@Finset.filter α (fun w ↦ ∀ a ∈ sampledSub (e.symm (f, g)) (j + 1), d w < d a)
            (Classical.decPred _) (sampledSub (e.symm (f, g)) j)).card : ℝ)) =
        ∑ f : α → Fin q,
          ((@Finset.filter α (fun w ↦ ∀ a ∈ B, (f a).val = 0 → d w < d a)
            (Classical.decPred _) B).card : ℝ) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    congr 2
    rw [hsub_eq f]
    ext w
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    have hevj : e.symm (f, g) j' = f := by simp [e, splitAtFin]
    constructor
    · intro h a haB hfa
      have ha1 : a ∈ sampledSub (e.symm (f, g)) (j + 1) := by
        rw [mem_sampledSub_succ_iff _ hj, hsub_eq f]
        exact ⟨haB, by simpa [j', hevj] using hfa⟩
      exact h a ha1
    · intro h a ha1
      rw [mem_sampledSub_succ_iff _ hj, hsub_eq f] at ha1
      have hfa : (f a).val = 0 := by simpa [j', hevj] using ha1.2
      exact h a ha1.1 hfa
  rw [hinner]
  exact sum_hits_fixed_le hq B d

/-- Average size of the top sampled layer $A_K(\omega)$ over $\Omega$:
$\frac{1}{|\Omega|} \sum_{\omega \in \Omega} |A_K(\omega)| = |\alpha| / q^K$. -/
private theorem sum_top_layer_eq {α : Type*} [Fintype α] [DecidableEq α] {K q : ℕ}
    (hq : 1 ≤ q) :
    (∑ ω : Fin K → α → Fin q, ((sampledSub ω K).card : ℝ)) /
        (Fintype.card (Fin K → α → Fin q) : ℝ) =
      (Fintype.card α : ℝ) / (q : ℝ) ^ K := by
  have hswap :
      (∑ ω : Fin K → α → Fin q, ((sampledSub ω K).card : ℝ)) =
        ∑ w : α,
          ((Finset.univ.filter (fun ω : Fin K → α → Fin q ↦
            ∀ i : Fin K, (ω i w).val = 0)).card : ℝ) := by
    have hcard : ∀ ω : Fin K → α → Fin q,
        ((sampledSub ω K).card : ℝ) =
          ∑ w : α, if ∀ i : Fin K, (ω i w).val = 0 then (1 : ℝ) else 0 := by
      intro ω
      have h1 : (sampledSub ω K).card =
          ∑ w : α, if w ∈ sampledSub ω K then 1 else 0 := by
        rw [Finset.sum_boole]
        simp
      rw [h1, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mem_sampledSub_top_iff]
    simp_rw [hcard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hswap, Finset.sum_div]
  have hterm : ∀ w : α,
      ((Finset.univ.filter (fun ω : Fin K → α → Fin q ↦
          ∀ i : Fin K, (ω i w).val = 0)).card : ℝ) /
        (Fintype.card (Fin K → α → Fin q) : ℝ) =
        (1 / (q : ℝ)) ^ K := by
    intro w
    let S : Finset (α → Fin q) := Finset.univ.filter (fun f : α → Fin q ↦ (f w).val = 0)
    have hpi :
        Finset.univ.filter (fun ω : Fin K → α → Fin q ↦ ∀ i : Fin K, (ω i w).val = 0) =
          Fintype.piFinset (fun _ : Fin K ↦ S) := by
      ext ω
      simp [S, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← div_pow]
    dsimp only [S]
    rw [card_zero_at_div hq w]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div_pow, mul_one_div]

/-- Deterministic upper bound on `coverSparsity (tzCover r ω)` by double counting pairs $(x, w)$. -/
private theorem coverSparsity_tzCover_le {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {X : Finset M} {K q : ℕ} (r : ℝ) (ω : Fin K → {y // y ∈ X} → Fin q) :
    (coverSparsity (tzCover r ω) : ℝ) ≤
      ∑ x ∈ X, ∑ j ∈ Finset.range (K + 1),
        ((@Finset.filter {y // y ∈ X}
          (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
          (Classical.decPred _) (sampledSub ω j)).card : ℝ) := by
  classical
  have hnat :
      coverSparsity (tzCover r ω) ≤
        ∑ x ∈ X, ∑ j ∈ Finset.range (K + 1),
          (@Finset.filter {y // y ∈ X}
            (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
            (Classical.decPred _) (sampledSub ω j)).card := by
    rw [coverSparsity_def]
    calc
      ∑ S ∈ tzCover r ω, S.card
          ≤ ∑ S ∈ (Finset.range (K + 1)).biUnion
              (fun j ↦ (sampledSub ω j).image (tzCluster r ω j)), S.card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ j ∈ Finset.range (K + 1),
            ∑ S ∈ (sampledSub ω j).image (tzCluster r ω j), S.card :=
            sum_biUnion_le_nat _ _ _
      _ ≤ ∑ j ∈ Finset.range (K + 1),
            ∑ w ∈ sampledSub ω j, (tzCluster r ω j w).card := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact Finset.sum_image_le_of_nonneg (fun _ _ ↦ Nat.zero_le _)
      _ ≤ ∑ j ∈ Finset.range (K + 1),
            ∑ x ∈ X, (@Finset.filter {y // y ∈ X}
              (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
              (Classical.decPred _) (sampledSub ω j)).card := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc
              ∑ w ∈ sampledSub ω j, (tzCluster r ω j w).card
                  ≤ ∑ w ∈ sampledSub ω j,
                      (@Finset.filter M
                        (fun x ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
                        (Classical.decPred _) X).card := by
                    refine Finset.sum_le_sum fun w _ ↦ ?_
                    refine Finset.card_le_card fun x hx ↦ ?_
                    have hx' := mem_tzCluster_iff.mp hx
                    simp only [Finset.mem_filter]
                    refine ⟨hx'.1, fun a ha ↦ ?_⟩
                    simpa [dist_comm] using hx'.2.2 a ha
              _ = ∑ x ∈ X, (@Finset.filter {y // y ∈ X}
                    (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
                    (Classical.decPred _) (sampledSub ω j)).card := by
                    simp_rw [Finset.card_filter]
                    rw [Finset.sum_comm]
      _ = ∑ x ∈ X, ∑ j ∈ Finset.range (K + 1),
            (@Finset.filter {y // y ∈ X}
              (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
              (Classical.decPred _) (sampledSub ω j)).card :=
            Finset.sum_comm
  exact_mod_cast hnat

end ThorupZwick

/-- Sharp repaired Sparse Neighborhood Cover Theorem (Awerbuch--Peleg, Awerbuch--Berger--Cowen--
Peleg, Thorup--Zwick hierarchy): for every finite nonempty pseudometric space $X$, integer
$k \ge 1$, and $r > 0$, there exists a $(4k - 2, r)$-sparse cover $\mathcal{S}$ of nonempty
clusters with sparsity at most $2k |X|^{1 + 1/k}$. -/
theorem exists_sparseCover_sharp {M : Type*} [PseudoMetricSpace M]
    (X : Finset M) (hX : X.Nonempty) (k : ℕ) (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    ∃ 𝒮 : Finset (Finset M),
      IsSparseCover X (4 * (k : ℝ) - 2) r 𝒮 ∧
      (∀ S ∈ 𝒮, S.Nonempty) ∧
      (coverSparsity 𝒮 : ℝ) ≤ 2 * (k : ℝ) * (X.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  classical
  let K : ℕ := k - 1
  have hK1 : K + 1 = k := Nat.sub_add_cancel hk
  have hn1 : (1 : ℝ) ≤ (X.card : ℝ) := Nat.one_le_cast.mpr (Finset.one_le_card.mpr hX)
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk))
  have hbase_ge1 : (1 : ℝ) ≤ (X.card : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow hn1 (by positivity)
  let q : ℕ := Nat.ceil ((X.card : ℝ) ^ (1 / (k : ℝ)))
  have hq_ge : (X.card : ℝ) ^ (1 / (k : ℝ)) ≤ (q : ℝ) := Nat.le_ceil _
  have hq1 : 1 ≤ q := Nat.one_le_cast.mp (hbase_ge1.trans hq_ge)
  have hq_le : (q : ℝ) ≤ 2 * (X.card : ℝ) ^ (1 / (k : ℝ)) := by
    have hlt : (q : ℝ) < (X.card : ℝ) ^ (1 / (k : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  have : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq1)⟩⟩
  have hΩ_ne : (Finset.univ : Finset (Fin K → {y // y ∈ X} → Fin q)).Nonempty :=
    Finset.univ_nonempty
  have hΩ_pos : (0 : ℝ) < Fintype.card (Fin K → {y // y ∈ X} → Fin q) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have htop_bound : (X.card : ℝ) / (q : ℝ) ^ K ≤ (X.card : ℝ) ^ (1 / (k : ℝ)) := by
    have hpow_ge : ((X.card : ℝ) ^ (1 / (k : ℝ))) ^ K ≤ (q : ℝ) ^ K :=
      pow_le_pow_left₀ (by linarith) hq_ge K
    have hpow_pos : 0 < ((X.card : ℝ) ^ (1 / (k : ℝ))) ^ K := pow_pos (by linarith) K
    have hpow_eq : ((X.card : ℝ) ^ (1 / (k : ℝ))) ^ K = (X.card : ℝ) ^ ((K : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1
      ring
    have hmul_eq :
        (X.card : ℝ) ^ (1 / (k : ℝ)) * ((X.card : ℝ) ^ (1 / (k : ℝ))) ^ K = (X.card : ℝ) := by
      rw [hpow_eq, ← Real.rpow_add hn_pos]
      have hexp : 1 / (k : ℝ) + (K : ℝ) / (k : ℝ) = 1 := by
        have hKcast : (K : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hK1
        field_simp [hk_pos.ne']
        linarith
      rw [hexp, Real.rpow_one]
    calc
      (X.card : ℝ) / (q : ℝ) ^ K
          ≤ (X.card : ℝ) / ((X.card : ℝ) ^ (1 / (k : ℝ))) ^ K :=
            div_le_div_of_nonneg_left hn_pos.le hpow_pos hpow_ge
      _ = (X.card : ℝ) ^ (1 / (k : ℝ)) := by
            rw [div_eq_iff hpow_pos.ne', hmul_eq]
  have havg_bound :
      (∑ ω : Fin K → {y // y ∈ X} → Fin q, (coverSparsity (tzCover r ω) : ℝ)) /
          (Fintype.card (Fin K → {y // y ∈ X} → Fin q) : ℝ) ≤
        2 * (k : ℝ) * (X.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by
    calc
      (∑ ω : Fin K → {y // y ∈ X} → Fin q, (coverSparsity (tzCover r ω) : ℝ)) /
          (Fintype.card (Fin K → {y // y ∈ X} → Fin q) : ℝ)
          ≤ (∑ ω : Fin K → {y // y ∈ X} → Fin q, ∑ x ∈ X, ∑ j ∈ Finset.range (K + 1),
              ((@Finset.filter {y // y ∈ X}
                (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
                (Classical.decPred _) (sampledSub ω j)).card : ℝ)) /
              (Fintype.card (Fin K → {y // y ∈ X} → Fin q) : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hΩ_pos.le
            exact Finset.sum_le_sum fun ω _ ↦ coverSparsity_tzCover_le r ω
      _ = ∑ x ∈ X, ∑ j ∈ Finset.range (K + 1),
            (∑ ω : Fin K → {y // y ∈ X} → Fin q,
              ((@Finset.filter {y // y ∈ X}
                (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
                (Classical.decPred _) (sampledSub ω j)).card : ℝ)) /
              (Fintype.card (Fin K → {y // y ∈ X} → Fin q) : ℝ) := by
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm, Finset.sum_div]
      _ ≤ ∑ _x ∈ X, ∑ _j ∈ Finset.range (K + 1), (2 * (X.card : ℝ) ^ (1 / (k : ℝ))) := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with hjlt | rfl
            · have h1 := sum_layer_hits_lt_le hq1 hjlt (fun w : {y // y ∈ X} ↦ dist x w.val)
              have h2 :
                  (∑ ω : Fin K → {y // y ∈ X} → Fin q,
                    ((@Finset.filter {y // y ∈ X}
                      (fun w ↦ ∀ a ∈ sampledSub ω (j + 1), dist x w.val < dist x a.val)
                      (Classical.decPred _) (sampledSub ω j)).card : ℝ)) /
                    (Fintype.card (Fin K → {y // y ∈ X} → Fin q) : ℝ) ≤ (q : ℝ) - 1 :=
                (div_le_iff₀ hΩ_pos).mpr h1
              linarith
            · have hfilt : ∀ ω : Fin K → {y // y ∈ X} → Fin q,
                  @Finset.filter {y // y ∈ X}
                    (fun w ↦ ∀ a ∈ sampledSub ω (K + 1), dist x w.val < dist x a.val)
                    (Classical.decPred _) (sampledSub ω K) = sampledSub ω K := by
                intro ω
                ext w
                simp only [Finset.mem_filter, and_iff_left_iff_imp]
                intro _ a ha
                rw [sampledSub_gt ω (Nat.lt_succ_self K)] at ha
                exact False.elim (Finset.notMem_empty a ha)
              simp_rw [hfilt]
              rw [sum_top_layer_eq hq1, Fintype.card_coe]
              linarith
      _ = 2 * (k : ℝ) * (X.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hK1]
            rw [Real.rpow_add hn_pos, Real.rpow_one]
            ring
  have hsum_le :
      ∑ ω ∈ (Finset.univ : Finset (Fin K → {y // y ∈ X} → Fin q)),
          (coverSparsity (tzCover r ω) : ℝ) ≤
        ∑ _ω ∈ (Finset.univ : Finset (Fin K → {y // y ∈ X} → Fin q)),
          (2 * (k : ℝ) * (X.card : ℝ) ^ (1 + 1 / (k : ℝ))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (div_le_iff₀ hΩ_pos).mp havg_bound
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le hΩ_ne hsum_le
  refine ⟨tzCover r ω, ?_, tzCover_nonempty r ω, hω⟩
  have hcov := tzCover_isSparseCover hr ω
  rwa [hK1] at hcov

/-- General space-shaving corollary: for any $\delta > 0$, finite nonempty pseudometric space $X$,
and $r > 0$, taking $k = \lceil 1 / \delta \rceil$ yields a $(4k - 2, r)$-sparse cover
$\mathcal{S}$ of nonempty clusters such that
$\sum_{S \in \mathcal{S}} |S|^{\alpha} \le 2k |X|^{\alpha + \delta}$ for all $\alpha \ge 1$. -/
theorem exists_sparseCover_general_shaving {M : Type*} [PseudoMetricSpace M]
    (X : Finset M) (hX : X.Nonempty) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    let k := Nat.ceil (1 / δ)
    ∃ 𝒮 : Finset (Finset M),
      IsSparseCover X (4 * (k : ℝ) - 2) r 𝒮 ∧
      (∀ S ∈ 𝒮, S.Nonempty) ∧
      ∀ α : ℝ, 1 ≤ α →
        ∑ S ∈ 𝒮, (S.card : ℝ) ^ α ≤ 2 * (k : ℝ) * (X.card : ℝ) ^ (α + δ) := by
  intro k
  have hk_pos_nat : 0 < k := Nat.ceil_pos.mpr (one_div_pos.mpr hδ)
  have hk1 : 1 ≤ k := hk_pos_nat
  obtain ⟨𝒮, hcov, hne, hsp⟩ := exists_sparseCover_sharp X hX k hk1 hr
  refine ⟨𝒮, hcov, hne, fun α hα ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (X.card : ℝ) := Nat.one_le_cast.mpr (Finset.one_le_card.mpr hX)
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hinv_le : 1 / (k : ℝ) ≤ δ := by
    rw [div_le_iff₀ hk_pos]
    have hceil : 1 / δ ≤ (k : ℝ) := Nat.le_ceil (1 / δ)
    have hmul := mul_le_mul_of_nonneg_left hceil hδ.le
    rw [mul_one_div_cancel hδ.ne'] at hmul
    exact hmul
  have hsub_card : ∀ S ∈ 𝒮, S.card ≤ X.card := fun S hS ↦
    Finset.card_le_card (((isSparseCover_iff X _ r 𝒮).mp hcov).1 S hS)
  calc
    ∑ S ∈ 𝒮, (S.card : ℝ) ^ α
        ≤ (coverSparsity 𝒮 : ℝ) * (X.card : ℝ) ^ (α - 1) :=
          sum_card_rpow_le_sparsity_mul 𝒮 X.card hα hsub_card
    _ ≤ (2 * (k : ℝ) * (X.card : ℝ) ^ (1 + 1 / (k : ℝ))) * (X.card : ℝ) ^ (α - 1) :=
          mul_le_mul_of_nonneg_right hsp (Real.rpow_nonneg hn_pos.le _)
    _ = 2 * (k : ℝ) * (X.card : ℝ) ^ (α + 1 / (k : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]
          congr 2
          ring
    _ ≤ 2 * (k : ℝ) * (X.card : ℝ) ^ (α + δ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

end Papers.arxiv_2603_21148
