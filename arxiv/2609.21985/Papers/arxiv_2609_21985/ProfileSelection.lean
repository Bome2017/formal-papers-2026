module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.HierarchicalClustering
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Profile Distance, Merge-Height Threshold, and Cluster-Number Selection

This module formalizes the pairwise profile distance `\rho_{N,n}`, single-linkage merge heights
`h_m^\rho`, median and maximum merge heights `h_{\mathrm{med}}^\rho` and `h_{\max}^\rho`, the
data-driven threshold `a_{N,n}`, the profile graph `H_{N,n}`, the cluster-number estimator
`\hat{K}_{N,n}`, and the deterministic exact cluster-number recovery theorem (`thm:K-selection`).

## Main declarations

- `profileDist`, `profileDist_symm`, `le_profileDist_of_ne`, `profileDist_le_of_forall`:
  pairwise profile distance `\rho_{N,n}(i, j) = \max_{\ell \notin \{i, j\}} |d(i, \ell) -
  d(j, \ell)|`.
- `candidateThresholds`, `mergeHeight`, `hMed`, `hMax`, `profileThreshold`: single-linkage
  merge heights and data-driven threshold `a_{N,n}`.
- `profileGraph`, `kHatProfile`, `kHatProfile_eq_singleLinkCount`: profile adjacency graph `H_{N,n}`
  and connected-component count `\hat{K}_{N,n}`.
- `kHatProfile_eq_of_bounds`: deterministic exact recovery `2\varepsilon < a_{N,n} < \beta`
  and `\hat{K}_{N,n} = K` on `\mathcal{E}_{N,n}(\varepsilon_{N,n}) \cap \{\min_k |G_k| \ge 2\}`.

## Source correspondence

- `main.tex` (Section 3.4 and Section 6.2):
  - Equations `\eqref{eq:profile-distance}`, `\eqref{eq:profile-threshold}`, and
    `\eqref{eq:Khat-profile}`: `profileDist`, `hMed`, `hMax`, `profileThreshold`, `profileGraph`,
    `kHatProfile`.
  - Theorem `thm:K-selection` (deterministic core): `kHatProfile_eq_of_bounds`.

-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_21985

/-! ### 1. Profile Distance, Merge Heights, and Cluster-Number Estimator -/

section KSelection

/-- Pairwise profile distance `\rho_{N,n}(i, j) = \max_{\ell \notin \{i, j\}}
|d(i, \ell) - d(j, \ell)|` for `i \neq j` (and `0` on the diagonal or when `N \le 2`). -/
def profileDist {N : ℕ} (d : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i = j then 0
  else
    let S := ((Finset.univ : Finset (Fin N)).erase i).erase j
    if hS : S.Nonempty then S.sup' hS (fun ℓ ↦ |d i ℓ - d j ℓ|) else 0

/-- Unfolding formula for `profileDist`. -/
lemma profileDist_def {N : ℕ} (d : Fin N → Fin N → ℝ) (i j : Fin N) :
    profileDist d i j =
      if i = j then 0
      else
        let S := ((Finset.univ : Finset (Fin N)).erase i).erase j
        if hS : S.Nonempty then S.sup' hS (fun ℓ ↦ |d i ℓ - d j ℓ|) else 0 := rfl

/-- Diagonal vanishing of `profileDist`. -/
@[simp, grind =]
lemma profileDist_self {N : ℕ} (d : Fin N → Fin N → ℝ) (i : Fin N) :
    profileDist d i i = 0 := by simp [profileDist_def]

/-- Nonnegativity of `profileDist`. -/
lemma profileDist_nonneg {N : ℕ} (d : Fin N → Fin N → ℝ) (i j : Fin N) :
    0 ≤ profileDist d i j := by
  dsimp only [profileDist]; split_ifs with h hS
  · exact le_rfl
  · obtain ⟨ℓ, hℓ⟩ := hS
    exact (abs_nonneg _).trans (Finset.le_sup' (fun ℓ ↦ |d i ℓ - d j ℓ|) hℓ)
  · exact le_rfl

/-- Symmetry of `profileDist`. -/
lemma profileDist_symm {N : ℕ} (d : Fin N → Fin N → ℝ) (i j : Fin N) :
    profileDist d i j = profileDist d j i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · have h1 : i ≠ j := hij; have h2 : j ≠ i := hij.symm
    have hS : (((Finset.univ : Finset (Fin N)).erase i).erase j) =
        (((Finset.univ : Finset (Fin N)).erase j).erase i) := Finset.erase_right_comm
    simp only [profileDist_def, h1, ↓reduceIte, h2, hS, abs_sub_comm]

/-- Lower bound on `profileDist d i j` from any witness `\ell \notin \{i, j\}`. -/
lemma le_profileDist_of_ne {N : ℕ} (d : Fin N → Fin N → ℝ) {i j ℓ : Fin N}
    (hi : ℓ ≠ i) (hj : ℓ ≠ j) : |d i ℓ - d j ℓ| ≤ profileDist d i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hmem : ℓ ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ ℓ⟩⟩
    have hne : (((Finset.univ : Finset (Fin N)).erase i).erase j).Nonempty := ⟨ℓ, hmem⟩
    simp only [profileDist_def, hij, ↓reduceIte, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun ℓ' ↦ |d i ℓ' - d j ℓ'|) hmem

/-- Upper bound on `profileDist d i j` from a uniform bound over all `\ell \notin \{i, j\}`. -/
lemma profileDist_le_of_forall {N : ℕ} (d : Fin N → Fin N → ℝ) {i j : Fin N} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ ℓ : Fin N, ℓ ≠ i → ℓ ≠ j → |d i ℓ - d j ℓ| ≤ c) :
    profileDist d i j ≤ c := by
  dsimp only [profileDist]; split_ifs with hij hS
  · exact hc
  · refine Finset.sup'_le hS _ fun ℓ hℓ ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hℓ; exact h ℓ hℓ.2.1 hℓ.1
  · exact hc

/-- Finite set of candidate single-linkage threshold values for dissimilarity `\rho`. -/
noncomputable def candidateThresholds (N : ℕ) (ρ : Fin N → Fin N → ℝ) : Finset ℝ :=
  insert 0 ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin N × Fin N ↦ ρ p.1 p.2))

/-- `m`-th single-linkage merge height `h_m^\rho` (`1 \le m \le N - 1`): smallest threshold `\delta`
at which at most `N - m` single-linkage clusters remain. -/
noncomputable def mergeHeight {N : ℕ} (ρ : Fin N → Fin N → ℝ) (m : ℕ) : ℝ :=
  let C := (candidateThresholds N ρ).filter
    (fun δ ↦ ProbabilityTheory.singleLinkCount Finset.univ ρ δ ≤ N - m)
  if hC : C.Nonempty then C.min' hC else 0

lemma mergeHeight_nonneg {N : ℕ} {ρ : Fin N → Fin N → ℝ}
    (hρ : ∀ i j, 0 ≤ ρ i j) (m : ℕ) : 0 ≤ mergeHeight ρ m := by
  dsimp only [mergeHeight]; split_ifs with hC
  · rcases Finset.mem_insert.mp (Finset.mem_filter.mp (Finset.min'_mem _ hC)).1 with h0 | himg
    · linarith
    · obtain ⟨⟨i, j⟩, _, h⟩ := Finset.mem_image.mp himg; linarith [hρ i j]
  · exact le_rfl

private lemma mergeHeight_filter_nonempty {N : ℕ} {ρ : Fin N → Fin N → ℝ}
    (hN : 1 ≤ N) {m : ℕ} (hm : m ≤ N - 1) :
    ((candidateThresholds N ρ).filter
      (fun δ ↦ ProbabilityTheory.singleLinkCount Finset.univ ρ δ ≤ N - m)).Nonempty := by
  have h0 : (0 : ℝ) ∈ candidateThresholds N ρ := Finset.mem_insert_self _ _
  set M₀ := (candidateThresholds N ρ).max' ⟨0, h0⟩
  have htop : ∀ x ∈ (Finset.univ : Finset (Fin N)),
      ∀ y ∈ (Finset.univ : Finset (Fin N)), ρ x y ≤ M₀ := fun x _ y _ ↦
    Finset.le_max' (candidateThresholds N ρ) (ρ x y) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
        ⟨Finset.mem_univ x, Finset.mem_univ y⟩, rfl⟩))
  have hcnt := ProbabilityTheory.singleLinkCount_eq_one ⟨⟨0, hN⟩, Finset.mem_univ _⟩ htop
  refine ⟨M₀, Finset.mem_filter.mpr ⟨Finset.max'_mem _ ⟨0, h0⟩, ?_⟩⟩; omega

lemma singleLinkCount_mergeHeight_le {N : ℕ} (ρ : Fin N → Fin N → ℝ)
    (hN : 1 ≤ N) {m : ℕ} (hm : m ≤ N - 1) :
    ProbabilityTheory.singleLinkCount Finset.univ ρ (mergeHeight ρ m) ≤ N - m := by
  have hne := mergeHeight_filter_nonempty (ρ := ρ) hN hm
  simp only [mergeHeight, hne, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

lemma mergeHeight_mono {N : ℕ} (ρ : Fin N → Fin N → ℝ) (hN : 1 ≤ N)
    {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ N - 1) :
    mergeHeight ρ m₁ ≤ mergeHeight ρ m₂ := by
  have hne₁ := mergeHeight_filter_nonempty (ρ := ρ) hN (hm₁₂.trans hm₂)
  have hne₂ := mergeHeight_filter_nonempty (ρ := ρ) hN hm₂
  simp only [mergeHeight, hne₁, ↓reduceDIte, hne₂]
  have hmem₂ := Finset.mem_filter.mp (Finset.min'_mem _ hne₂)
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hmem₂.1, hmem₂.2.trans (by omega)⟩)

lemma mergeHeight_le_of_singleLinkCount_le {N : ℕ} (ρ : Fin N → Fin N → ℝ)
    (hN : 1 ≤ N) {m : ℕ} (hm : m ≤ N - 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcnt : ProbabilityTheory.singleLinkCount Finset.univ ρ δ ≤ N - m) :
    mergeHeight ρ m ≤ δ := by
  let T := (candidateThresholds N ρ).filter (fun t ↦ t ≤ δ)
  have h0T : (0 : ℝ) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hδ⟩
  set δ₀ := T.max' ⟨0, h0T⟩
  have hδ₀_mem := (Finset.mem_filter.mp (Finset.max'_mem T ⟨0, h0T⟩)).1
  have hδ₀_le := (Finset.mem_filter.mp (Finset.max'_mem T ⟨0, h0T⟩)).2
  have hstep : ProbabilityTheory.SingleLinkStep Finset.univ ρ δ₀ =
      ProbabilityTheory.SingleLinkStep Finset.univ ρ δ := by
    ext x y; simp only [ProbabilityTheory.singleLinkStep_iff]
    exact ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, h.trans hδ₀_le⟩, fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy,
      Finset.le_max' T (ρ x y) (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
          ⟨Finset.mem_univ x, Finset.mem_univ y⟩, rfl⟩), h⟩)⟩⟩
  have hcnt₀ : ProbabilityTheory.singleLinkCount Finset.univ ρ δ₀ =
      ProbabilityTheory.singleLinkCount Finset.univ ρ δ := by
    have hclus : ∀ x, ProbabilityTheory.singleLinkCluster Finset.univ ρ δ₀ x =
        ProbabilityTheory.singleLinkCluster Finset.univ ρ δ x := fun x ↦ by
      ext y; simp only [ProbabilityTheory.mem_singleLinkCluster,
        ProbabilityTheory.singleLinkRel_iff, hstep]
    simp only [ProbabilityTheory.singleLinkCount_apply]; congr 1; ext C
    simp only [ProbabilityTheory.mem_singleLinkPartition, hclus]
  have hne := mergeHeight_filter_nonempty (ρ := ρ) hN hm
  simp only [mergeHeight, hne, ↓reduceDIte]
  exact (Finset.min'_le _ δ₀ (Finset.mem_filter.mpr ⟨hδ₀_mem, hcnt₀ ▸ hcnt⟩)).trans hδ₀_le

lemma le_mergeHeight_of_lt_singleLinkCount {N : ℕ} {ρ : Fin N → Fin N → ℝ}
    (hρ : ∀ i j, 0 ≤ ρ i j) (hN : 1 ≤ N) {m : ℕ} (hm : m ≤ N - 1) {β : ℝ}
    (h : ∀ δ : ℝ, 0 ≤ δ → δ < β → N - m < ProbabilityTheory.singleLinkCount Finset.univ ρ δ) :
    β ≤ mergeHeight ρ m := by
  by_contra! hlt
  have h1 := h (mergeHeight ρ m) (mergeHeight_nonneg hρ m) hlt
  have h2 := singleLinkCount_mergeHeight_le ρ hN hm; omega

/-- Median single-linkage profile merge height
`h_{\mathrm{med}}^\rho = h_{\lceil(N-1)/2\rceil}^\rho`. -/
noncomputable def hMed {N : ℕ} (d : Fin N → Fin N → ℝ) : ℝ := mergeHeight (profileDist d) (N / 2)

/-- Maximum single-linkage profile merge height `h_{\max}^\rho = h_{N-1}^\rho`. -/
noncomputable def hMax {N : ℕ} (d : Fin N → Fin N → ℝ) : ℝ := mergeHeight (profileDist d) (N - 1)

/-- Data-driven threshold `a_{N,n} = \max\bigl(\sqrt{h_{\mathrm{med}}^\rho h_{\max}^\rho},\;
h_{\max}^\rho x^{1/4}\bigr)` for profile-based cluster-number selection. -/
noncomputable def profileThreshold {N : ℕ} (d : Fin N → Fin N → ℝ) (x : ℝ) : ℝ :=
  max (Real.sqrt (hMed d * hMax d)) (hMax d * x ^ ((1 : ℝ) / 4))

/-- Profile adjacency graph `H_{N,n}` on `\mathrm{Fin}\,N`, connecting distinct `i \neq j` when
`\rho_{N,n}(i, j) \le a_{N,n}`. -/
def profileGraph {N : ℕ} (d : Fin N → Fin N → ℝ) (x : ℝ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ profileDist d i j ≤ profileThreshold d x
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, profileDist_symm d _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Profile-based estimator `\hat{K}_{N,n}` of the number of clusters, defined as the number of
connected components of `profileGraph d x`. -/
noncomputable def kHatProfile {N : ℕ} (d : Fin N → Fin N → ℝ) (x : ℝ) : ℕ :=
  Fintype.card (profileGraph d x).ConnectedComponent

/-- `kHatProfile d x` coincides with the single-linkage cluster count of `profileDist d` at
threshold `profileThreshold d x`. -/
theorem kHatProfile_eq_singleLinkCount {N : ℕ} (d : Fin N → Fin N → ℝ) (x : ℝ) :
    kHatProfile d x =
      ProbabilityTheory.singleLinkCount Finset.univ (profileDist d) (profileThreshold d x) := by
  let G := profileGraph d x; let ρ := profileDist d; let a := profileThreshold d x
  have hreach : ∀ i j : Fin N,
      G.Reachable i j ↔ j ∈ ProbabilityTheory.singleLinkCluster Finset.univ ρ a i := fun i j ↦
    ⟨by rintro ⟨w⟩; induction w with
      | nil => exact ProbabilityTheory.self_mem_singleLinkCluster (Finset.mem_univ _)
      | cons hadj _ ih =>
        rw [ProbabilityTheory.mem_singleLinkCluster] at ih ⊢
        exact (ProbabilityTheory.SingleLinkRel.of_step
          ⟨Finset.mem_univ _, Finset.mem_univ _, hadj.2⟩).trans ih,
     fun hj ↦ by
      rw [ProbabilityTheory.mem_singleLinkCluster, ProbabilityTheory.singleLinkRel_iff] at hj
      rcases hj with ⟨-, -, hrel⟩; induction hrel with
      | refl => exact SimpleGraph.Reachable.refl i
      | @tail b c _ hbc ih =>
        rw [ProbabilityTheory.singleLinkStep_iff] at hbc
        rcases eq_or_ne b c with rfl | hne
        · exact ih
        · exact ih.trans (SimpleGraph.Adj.reachable ⟨hne, hbc.2.2⟩)⟩
  have hsym : ∀ u ∈ (Finset.univ : Finset (Fin N)),
      ∀ v ∈ (Finset.univ : Finset (Fin N)), ρ u v = ρ v u := fun u _ v _ ↦ profileDist_symm d u v
  let φ : G.ConnectedComponent ≃ ProbabilityTheory.singleLinkPartition Finset.univ ρ a :=
    { toFun := SimpleGraph.ConnectedComponent.lift
        (fun i ↦ ⟨ProbabilityTheory.singleLinkCluster Finset.univ ρ a i,
          (ProbabilityTheory.mem_singleLinkPartition _ _ _ _).mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
        (fun i j hij _ ↦ Subtype.ext ((ProbabilityTheory.mem_singleLinkCluster_iff_eq hsym
          (Finset.mem_univ i)).mp ((hreach i j).mp ⟨hij⟩)))
      invFun := fun C ↦ G.connectedComponentMk
        (Classical.choose ((ProbabilityTheory.mem_singleLinkPartition _ _ _ _).mp C.2))
      left_inv := fun c ↦ by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h i =>
          set hspec := Classical.choose_spec
            ((ProbabilityTheory.mem_singleLinkPartition Finset.univ ρ a _).mp
              ((ProbabilityTheory.mem_singleLinkPartition _ _ _ _).mpr ⟨i, Finset.mem_univ i, rfl⟩))
          apply SimpleGraph.ConnectedComponent.sound; rw [hreach]
          exact hspec.2 ▸ ProbabilityTheory.self_mem_singleLinkCluster (Finset.mem_univ _)
      right_inv := fun C ↦ Subtype.ext (Classical.choose_spec
        ((ProbabilityTheory.mem_singleLinkPartition _ _ _ _).mp C.2)).2 }
  rw [kHatProfile, Fintype.card_congr φ, Fintype.card_coe, ProbabilityTheory.singleLinkCount_apply]

/-- **Deterministic cluster-number selection theorem**: on `\mathcal{E}_{N,n}(\varepsilon_{N,n})`
when every true class has size at least `2` and the asymptotic separation bounds hold,
`2\varepsilon_{N,n} < a_{N,n} < \beta_{N,n}` and `\hat{K}_{N,n} = K`. -/
theorem kHatProfile_eq_of_bounds {N K : ℕ} (Z : Fin N → Fin K)
    (d : Fin N → Fin N → ℝ) (Γ_n : Fin K → Fin K → ℝ) {M x ε u₀ v₀ β : ℝ}
    (hK : 2 ≤ K) (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (hd_bounds : ∀ i j : Fin N, 0 ≤ d i j ∧ d i j ≤ M)
    (hE : ∀ i j : Fin N, i ≠ j → |d i j - Γ_n (Z i) (Z j)| ≤ ε)
    (hΓ_in : ∀ k : Fin K, Γ_n k k ≤ u₀)
    (hΓ_out : ∀ k k' : Fin K, k ≠ k' → v₀ ≤ Γ_n k k')
    (hβ_eq : β = (v₀ - u₀) - 2 * ε)
    (hmin_card : ∀ k : Fin K, 2 ≤ (clusterClass Z k).card)
    (h1 : 2 * ε < β * x ^ ((1 : ℝ) / 4))
    (h2 : Real.sqrt (2 * M * ε) < β) (h3 : M * x ^ ((1 : ℝ) / 4) < β) :
    2 * ε < profileThreshold d x ∧ profileThreshold d x < β ∧ kHatProfile d x = K := by
  have h2K : 2 * K ≤ N := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hmin_card k
    rw [sum_card_clusterClass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum; omega
  have hN1 : 1 ≤ N := by omega
  have hM_nonneg : 0 ≤ M := (hd_bounds ⟨0, hN1⟩ ⟨0, hN1⟩).1.trans (hd_bounds ⟨0, hN1⟩ ⟨0, hN1⟩).2
  have hx4 : 0 ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hx _
  have hβ_pos : 0 < β := by
    by_contra! hle
    have : β * x ^ ((1 : ℝ) / 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hx4; linarith
  have hpick : ∀ k : Fin K, ∃ i, i ∈ clusterClass Z k := fun k ↦
    Finset.card_pos.mp (by have := hmin_card k; omega)
  choose rep hrep using hpick
  have hρ_within : ∀ i j : Fin N, Z i = Z j → profileDist d i j ≤ 2 * ε := fun i j hij ↦
    profileDist_le_of_forall d (by linarith) fun ℓ hℓi hℓj ↦ by
      have hi := abs_sub_le_iff.mp (hE i ℓ hℓi.symm)
      have hj := abs_sub_le_iff.mp (hE j ℓ hℓj.symm)
      rw [hij] at hi; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hρ_between : ∀ i j : Fin N, Z i ≠ Z j → β ≤ profileDist d i j := by
    intro i j hij; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hmin_card (Z i))
    obtain ⟨ℓ, hℓ_mem, hℓi⟩ : ∃ ℓ ∈ clusterClass Z (Z i), ℓ ≠ i := by
      by_cases hai : a = i
      · exact ⟨b, hb, fun h ↦ hab (hai.trans h.symm)⟩
      · exact ⟨a, ha, hai⟩
    have hZℓ : Z ℓ = Z i := (mem_clusterClass Z (Z i) ℓ).mp hℓ_mem
    have hℓj : ℓ ≠ j := fun h ↦ hij (hZℓ.symm.trans (congrArg Z h))
    have hle := le_profileDist_of_ne d hℓi hℓj
    have hi := (abs_sub_le_iff.mp (hE i ℓ hℓi.symm)).1
    have hj := (abs_sub_le_iff.mp (hE j ℓ hℓj.symm)).2
    have hu := hΓ_in (Z i); have hv := hΓ_out (Z j) (Z ℓ) (fun h ↦ hij (hZℓ ▸ h.symm))
    rw [← hZℓ] at hi hu; linarith [(abs_sub_le_iff.mp hle).2]
  have hρ_le_M : ∀ i j : Fin N, profileDist d i j ≤ M := fun i j ↦
    profileDist_le_of_forall d hM_nonneg fun ℓ _ _ ↦ abs_sub_le_iff.mpr
      ⟨by linarith [(hd_bounds i ℓ).2, (hd_bounds j ℓ).1],
       by linarith [(hd_bounds j ℓ).2, (hd_bounds i ℓ).1]⟩
  have hcnt_2ε : ProbabilityTheory.singleLinkCount Finset.univ (profileDist d) (2 * ε) ≤ K := by
    have hsub : ProbabilityTheory.singleLinkPartition Finset.univ (profileDist d) (2 * ε) ⊆
        Finset.univ.image (fun k : Fin K ↦
          ProbabilityTheory.singleLinkCluster Finset.univ (profileDist d) (2 * ε) (rep k)) := by
      intro C hC; obtain ⟨i, _, rfl⟩ := (ProbabilityTheory.mem_singleLinkPartition _ _ _ C).mp hC
      refine Finset.mem_image.mpr ⟨Z i, Finset.mem_univ _, ?_⟩
      exact (ProbabilityTheory.mem_singleLinkCluster_iff_eq
        (fun u _ v _ ↦ profileDist_symm d u v) (Finset.mem_univ (rep (Z i)))).mp
        ((ProbabilityTheory.mem_singleLinkCluster _ _ _ _ _).mpr
          (ProbabilityTheory.SingleLinkRel.of_step ⟨Finset.mem_univ _, Finset.mem_univ _,
            hρ_within (rep (Z i)) i ((mem_clusterClass Z (Z i) (rep (Z i))).mp (hrep (Z i)))⟩))
    rw [ProbabilityTheory.singleLinkCount_apply]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hhMed_le : hMed d ≤ 2 * ε :=
    (mergeHeight_mono (profileDist d) hN1 (by omega : N / 2 ≤ N - K) (by omega)).trans
      (mergeHeight_le_of_singleLinkCount_le (profileDist d) hN1 (by omega : N - K ≤ N - 1)
        (by linarith) (by omega))
  have hβ_le_hMax : β ≤ hMax d := by
    refine le_trans ?_ (mergeHeight_mono (profileDist d) hN1 (by omega : N - K + 1 ≤ N - 1) le_rfl)
    refine le_mergeHeight_of_lt_singleLinkCount (profileDist_nonneg d) hN1
      (by omega : N - K + 1 ≤ N - 1) fun δ hδ hδβ ↦ ?_
    have hstay : ∀ i j : Fin N,
        j ∈ ProbabilityTheory.singleLinkCluster Finset.univ (profileDist d) δ i → Z i = Z j := by
      intro i j hj
      rw [ProbabilityTheory.mem_singleLinkCluster, ProbabilityTheory.singleLinkRel_iff] at hj
      rcases hj with ⟨-, -, hrel⟩; induction hrel with
      | refl => rfl
      | @tail b c _ hbc ih =>
        rw [ProbabilityTheory.singleLinkStep_iff] at hbc; by_contra hne_z
        linarith [hρ_between b c (fun h ↦ hne_z (ih.trans h)), hbc.2.2]
    let f : Fin K → Finset (Fin N) := fun k ↦
      ProbabilityTheory.singleLinkCluster Finset.univ (profileDist d) δ (rep k)
    have hinj : Function.Injective f := fun k₁ k₂ heq ↦ by
      have hmem : rep k₁ ∈ ProbabilityTheory.singleLinkCluster Finset.univ (profileDist d) δ
          (rep k₂) := by
        change rep k₁ ∈ f k₂
        rw [← heq]
        exact ProbabilityTheory.self_mem_singleLinkCluster (Finset.mem_univ (rep k₁))
      have hZ := hstay (rep k₂) (rep k₁) hmem
      rw [(mem_clusterClass Z k₂ (rep k₂)).mp (hrep k₂),
        (mem_clusterClass Z k₁ (rep k₁)).mp (hrep k₁)] at hZ
      exact hZ.symm
    have hcard_le : K ≤ ProbabilityTheory.singleLinkCount Finset.univ (profileDist d) δ := by
      rw [ProbabilityTheory.singleLinkCount_apply, ← Fintype.card_fin K]
      exact Finset.card_le_card_of_injOn f (fun k _ ↦ (ProbabilityTheory.mem_singleLinkPartition _ _
        _ _).mpr ⟨rep k, Finset.mem_univ _, rfl⟩) (fun _ _ _ _ h ↦ hinj h)
    omega
  have hhMax_le_M : hMax d ≤ M := by
    refine mergeHeight_le_of_singleLinkCount_le (profileDist d) hN1 le_rfl hM_nonneg ?_
    rw [ProbabilityTheory.singleLinkCount_eq_one ⟨⟨0, hN1⟩, Finset.mem_univ _⟩
      (fun x _ y _ ↦ hρ_le_M x y)]; omega
  have ha_low : 2 * ε < profileThreshold d x :=
    lt_of_lt_of_le (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hβ_le_hMax hx4))
      (le_max_right _ _)
  have ha_high : profileThreshold d x < β := by
    refine max_lt ?_ ((mul_le_mul_of_nonneg_right hhMax_le_M hx4).trans_lt h3)
    have hmul : hMed d * hMax d ≤ 2 * M * ε := by
      have h1' := mul_le_mul hhMed_le hhMax_le_M (mergeHeight_nonneg (profileDist_nonneg d) _)
        (by linarith)
      linarith
    exact (Real.sqrt_le_sqrt hmul).trans_lt h2
  refine ⟨ha_low, ha_high, ?_⟩
  have hreach_iff : ∀ i j : Fin N, (profileGraph d x).Reachable i j ↔ Z i = Z j := fun i j ↦
    ⟨by rintro ⟨w⟩; induction w with
      | nil => rfl
      | @cons u v _ hadj _ ih =>
        by_contra hne_z; linarith [hρ_between u v (fun h ↦ hne_z (h.trans ih)), hadj.2],
     fun hij ↦ by
      by_cases hij_eq : i = j
      · subst hij_eq; exact SimpleGraph.Reachable.refl i
      · exact SimpleGraph.Adj.reachable ⟨hij_eq, (hρ_within i j hij).trans ha_low.le⟩⟩
  let ψ : (profileGraph d x).ConnectedComponent ≃ Fin K :=
    { toFun := SimpleGraph.ConnectedComponent.lift Z
        (fun i j hij _ ↦ (hreach_iff i j).mp ⟨hij⟩)
      invFun := fun k ↦ (profileGraph d x).connectedComponentMk (rep k)
      left_inv := fun c ↦ by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h i =>
          apply SimpleGraph.ConnectedComponent.sound
          change (profileGraph d x).Reachable (rep (Z i)) i
          rw [hreach_iff]; exact (mem_clusterClass Z (Z i) (rep (Z i))).mp (hrep (Z i))
      right_inv := fun k ↦ (mem_clusterClass Z k (rep k)).mp (hrep k) }
  rw [kHatProfile, Fintype.card_congr ψ, Fintype.card_fin]

end KSelection

end Papers.arxiv_2609_21985
