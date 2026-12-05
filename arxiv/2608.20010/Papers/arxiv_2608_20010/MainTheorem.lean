module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Lepsveridze, Sam Zhang, "Graphs with
   connectivity $3/4 - \varepsilon$ are globally synchronizing", arXiv:2608.20010,
   https://arxiv.org/abs/2608.20010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20010.Clustering
public import Papers.arxiv_2608_20010.Defs
public import Papers.arxiv_2608_20010.ExactFourCluster
public import Papers.arxiv_2608_20010.ExceptionalVertices

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Global Synchronization Theorem Below Connectivity 3 / 4

Main theorem of Lepsveridze–Zhang (`arXiv:2608.20010`): there exists an absolute constant
$\eta > 0$ such that every finite simple graph $G$ on $n$ vertices with minimum degree at least
$(3 / 4 - \eta) n$ is globally synchronizing, and hence the critical connectivity satisfies
$\mu_{\mathrm{c}} < 3 / 4$.

## Main declarations

- `Papers.arxiv_2608_20010.globallySynchronizing_of_connectivity_ge`: connectivity threshold
  $\mu(G) \ge 3 / 4 - \eta$ implies `IsGloballySynchronizing G`.
- `Papers.arxiv_2608_20010.main_theorem`: minimum degree $\min_v \deg(v) \ge (3 / 4 - \eta) n$
  implies `IsGloballySynchronizing G`.
- `Papers.arxiv_2608_20010.criticalConnectivity_nonneg`: nonnegativity
  $0 \le \mu_{\mathrm{c}}$.
- `Papers.arxiv_2608_20010.criticalConnectivity_lt_three_fourths`: strict upper bound
  $\mu_{\mathrm{c}} < 3 / 4$.
- `Papers.arxiv_2608_20010.completeGraph_four_isGloballySynchronizing`,
  `Papers.arxiv_2608_20010.fourK2_nontrivial_localMin_clustered`: intended-domain non-vacuity
  and sanity checks.

## Source correspondence

Corresponds to Section 1 (`Introduction`) and Section 6 (`\label{sec:exact-four-clusters}`,
lines 1080–1113) of `main.tex` (`arXiv:2608.20010`):
- `\label{thm:main}`: `main_theorem` (via `globallySynchronizing_of_connectivity_ge`).
- Critical connectivity bound (`\mu_{\mathrm{c}} < 3/4`):
  `criticalConnectivity_lt_three_fourths`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_20010

/-! ### Main synchronization theorem and critical connectivity bound -/

/-- There exists an absolute constant `η ∈ (0, 3/4]` such that every finite simple graph `G` with
normalized connectivity `μ(G) ≥ 3/4 - η` is globally synchronizing. -/
theorem globallySynchronizing_of_connectivity_ge.{u} :
    ∃ η : ℝ, 0 < η ∧ η ≤ 3 / 4 ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        3 / 4 - η ≤ connectivity G → IsGloballySynchronizing G := by
  obtain ⟨h₀, hh₀_pos, hh₀_le, hτ_spec⟩ := eliminate_exceptional_vtx_and_perturbation.{u}
  let h : ℝ := h₀ / 2
  have hh_pos : 0 < h := half_pos hh₀_pos
  have hh_lt_h₀ : h < h₀ := half_lt_self hh₀_pos
  have hh_pi : h < Real.pi / 4 := lt_of_lt_of_le hh_lt_h₀ hh₀_le
  obtain ⟨τ, hτ_pos, hτ⟩ := hτ_spec ⟨hh_pos, hh_lt_h₀⟩
  let ρ : ℝ := min (τ / 2) (1 / 8)
  have hρ_pos : 0 < ρ := lt_min (half_pos hτ_pos) (by norm_num)
  have hρ_le_τ : ρ ≤ τ := (min_le_left _ _).trans (half_lt_self hτ_pos).le
  have hρ_le_8 : ρ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨η_cl, hη_cl_pos, hclust_main⟩ :=
    clustering_main.{u} ⟨hh_pos, hh_pi⟩ hρ_pos hρ_pos hρ_pos
  let η : ℝ := min η_cl (min τ (1 / 8))
  have hη_pos : 0 < η := lt_min hη_cl_pos (lt_min hτ_pos (by norm_num))
  have hη_le_cl : η ≤ η_cl := min_le_left _ _
  have hη_le_τ : η ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_8 : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη_pos, by linarith, ?_⟩
  intro V _ G _ hμ θ hmin
  by_contra hnonsync
  have hconn_pos : 0 < connectivity G := by linarith
  have : Nonempty V := nonempty_of_connectivity_pos G hconn_pos
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨θ₀, hclust⟩ := hclust_main G θ (by linarith) hmin hnonsync
  let ψ : V → Real.Angle := rotateConfig θ θ₀
  have hmin_ψ : IsLocalMin (kuramotoEnergy G) ψ :=
    (isLocalMin_rotateConfig G θ θ₀).mpr hmin
  obtain ⟨hE_empty, ht_zero⟩ := hτ hmin_ψ hclust (by linarith)
    ⟨hη_pos.le, hη_le_τ⟩ ⟨hρ_pos.le, hρ_le_τ⟩ ⟨hρ_pos.le, hρ_le_τ⟩ ⟨hρ_pos.le, hρ_le_τ⟩
  let tbar : Real.Angle := ((bulkMeanOffset ψ h : ℝ) : Real.Angle)
  let ϕ : V → Real.Angle := rotateConfig ψ (-tbar)
  have hmin_ϕ : IsLocalMin (kuramotoEnergy G) ϕ :=
    (isLocalMin_rotateConfig G ψ (-tbar)).mpr hmin_ψ
  let B : ZMod 4 → Finset V := clusterSet ψ h
  have hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k) :=
    fun j k hjk ↦ disjoint_clusterSet hh_pi hjk
  have hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j := by
    intro v
    have hvE : v ∉ exceptionalSet ψ h := by rw [hE_empty]; simp
    exact mem_bulkSet_iff_exists.mp
      (not_not.mp ((mem_exceptionalSet_iff_not_mem_bulkSet).not.mp hvE))
  have hphase : ∀ j : ZMod 4, ∀ v ∈ B j, ϕ v = quarterTurn j := by
    intro j v hv
    have hvB : v ∈ bulkSet ψ h := clusterSet_subset_bulkSet ψ h j hv
    have hψv := theta_eq_quarterTurn_add_centeredOffset hh_pi hv
    rw [ht_zero v hvB, Real.Angle.coe_zero, add_zero] at hψv
    change ψ v + (-tbar) = quarterTurn j
    rw [hψv]
    dsimp [tbar]
    abel
  obtain ⟨j, hj⟩ := exact_four_cluster_exists_card_ge hmin_ϕ B hdisj hcover hphase
  have hj_ub : ((B j).card : ℝ) ≤ (1 / 4 + ρ) * n :=
    isClustered_clusterSet_card_le hclust j
  have hj_lb : (3 / 4 - η) * n ≤ ((G.minDegree : ℝ) + 1) := by
    rw [connectivity_def] at hμ
    exact (le_div_iff₀ hn_pos).mp hμ
  have hj_deg : ((G.minDegree : ℝ) + 1) ≤ ((B j).card : ℝ) := by exact_mod_cast hj
  have hsep : (1 / 4 + ρ) * n < (3 / 4 - η) * n := by nlinarith
  linarith

/-- Main theorem: there exists an absolute constant `η > 0` such that every
finite simple graph `G` on `n` vertices with `min_v deg(v) ≥ (3/4 - η) n` is globally
synchronizing. -/
theorem main_theorem.{u} :
    ∃ η : ℝ, 0 < η ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (3 / 4 - η) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) → IsGloballySynchronizing G := by
  obtain ⟨η, hη_pos, _, hη_spec⟩ := globallySynchronizing_of_connectivity_ge.{u}
  refine ⟨η, hη_pos, fun {V} _ G _ hdeg ↦ ?_⟩
  by_cases hemp : IsEmpty V
  · intro θ _ u _
    exact False.elim (hemp.false u)
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    apply hη_spec G
    rw [connectivity_def, le_div_iff₀ hn_pos]
    linarith

/-- Critical connectivity `μ_c` is nonnegative. -/
theorem criticalConnectivity_nonneg : 0 ≤ criticalConnectivity := by
  rw [criticalConnectivity_def]
  let S : Set ℝ := {μ : ℝ | μ ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      μ ≤ connectivity G → IsGloballySynchronizing G}
  obtain ⟨η, hη_pos, hη_le, hη_spec⟩ := globallySynchronizing_of_connectivity_ge.{0}
  have hmem : 3 / 4 - η ∈ S := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro n _ G _ hμ
    exact hη_spec G hμ
  exact le_csInf ⟨3 / 4 - η, hmem⟩ fun μ hμ ↦ hμ.1.1

/-- Strict upper bound `μ_c < 3/4` on critical connectivity, refuting the `3/4` threshold
conjecture. -/
theorem criticalConnectivity_lt_three_fourths : criticalConnectivity < 3 / 4 := by
  rw [criticalConnectivity_def]
  let S : Set ℝ := {μ : ℝ | μ ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      μ ≤ connectivity G → IsGloballySynchronizing G}
  obtain ⟨η, hη_pos, hη_le, hη_spec⟩ := globallySynchronizing_of_connectivity_ge.{0}
  have hmem : 3 / 4 - η ∈ S := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro n _ G _ hμ
    exact hη_spec G hμ
  have hbdd : BddBelow S := ⟨0, fun μ hμ ↦ hμ.1.1⟩
  have hle : sInf S ≤ 3 / 4 - η := csInf_le hbdd hmem
  linarith

/-! ### Intended-domain non-vacuity and sanity checks -/

private lemma completeGraph_four_minDegree :
    (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := fun v ↦ by
    have hnb : (⊤ : SimpleGraph (Fin 4)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  apply le_antisymm
  · exact ((⊤ : SimpleGraph (Fin 4)).minDegree_le_degree 0).trans (hdeg 0).le
  · exact SimpleGraph.le_minDegree_of_forall_le_degree (⊤ : SimpleGraph (Fin 4)) 3
      fun v ↦ (hdeg v).ge

/-- The complete graph `K₄` has connectivity `1` and satisfies the main theorem's global
synchronization conclusion. -/
theorem completeGraph_four_isGloballySynchronizing :
    connectivity (⊤ : SimpleGraph (Fin 4)) = 1 ∧
      IsGloballySynchronizing (⊤ : SimpleGraph (Fin 4)) := by
  have hconn : connectivity (⊤ : SimpleGraph (Fin 4)) = 1 := by
    rw [connectivity_def, completeGraph_four_minDegree, Fintype.card_fin]
    norm_num
  refine ⟨hconn, ?_⟩
  obtain ⟨η, hη_pos, _, hη_spec⟩ := globallySynchronizing_of_connectivity_ge.{0}
  exact hη_spec (⊤ : SimpleGraph (Fin 4)) (by linarith)

/-- Disjoint union of four `K₂` cliques on `ZMod 4 × Fin 2`, used to exhibit a nontrivial
exact four-cluster local minimum. -/
def fourK2Graph : SimpleGraph (ZMod 4 × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Decidability of adjacency on `fourK2Graph`. -/
instance instDecidableRelFourK2Graph : DecidableRel fourK2Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Exact quarter-turn configuration on `fourK2Graph` assigning phase `π j / 2` to `(j, a)`. -/
noncomputable def fourK2Phase (v : ZMod 4 × Fin 2) : Real.Angle :=
  quarterTurn v.1

/-- Non-vacuity witness: `(fourK2Graph, fourK2Phase)` is a nontrivial (`¬ IsSynchronized`)
local minimum of `kuramotoEnergy` that is `(h, 0, 0, 0)`-clustered for every `h ∈ [0, π/4)`
and saturates the `exact_four_cluster_final_step` degree bound. -/
theorem fourK2_nontrivial_localMin_clustered {h : ℝ} (hh : h ∈ Set.Ico 0 (Real.pi / 4)) :
    ¬ IsSynchronized fourK2Phase ∧
      IsLocalMin (kuramotoEnergy fourK2Graph) fourK2Phase ∧
      IsEquilibrium fourK2Graph fourK2Phase ∧
      IsSecondOrderStable fourK2Graph fourK2Phase ∧
      IsClustered fourK2Phase h 0 0 0 ∧
      (fourK2Graph.minDegree : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : ZMod 4 ↦ ((clusterSet fourK2Phase h j).card : ℝ) - 1) := by
  have hnonsync : ¬ IsSynchronized fourK2Phase := by
    intro hsync
    have h01 := hsync (0, 0) (1, 0)
    have hne : (0 : ZMod 4) ≠ 1 := by decide
    exact hne (quarterTurn_injective h01)
  have henergy : kuramotoEnergy fourK2Graph fourK2Phase = 0 := by
    rw [kuramotoEnergy_def]
    have hzero : ∀ u v : ZMod 4 × Fin 2,
        adjWeight fourK2Graph u v * (1 - Real.Angle.cos (fourK2Phase u - fourK2Phase v)) = 0 := by
      intro u v
      by_cases hadj : fourK2Graph.Adj u v
      · have heq : u.1 = v.1 := hadj.1
        simp [fourK2Phase, heq]
      · simp [adjWeight_def, hadj]
    simp [hzero]
  have hmin : IsLocalMin (kuramotoEnergy fourK2Graph) fourK2Phase := by
    refine Filter.Eventually.of_forall fun ψ ↦ ?_
    rw [henergy]
    exact kuramotoEnergy_nonneg fourK2Graph ψ
  have heq : IsEquilibrium fourK2Graph fourK2Phase :=
    isEquilibrium_of_isLocalMin fourK2Graph hmin
  have h2nd : IsSecondOrderStable fourK2Graph fourK2Phase :=
    isSecondOrderStable_of_isLocalMin fourK2Graph hmin
  have hcluster_eq : ∀ j : ZMod 4,
      clusterSet fourK2Phase h j = Finset.univ.filter (fun v : ZMod 4 × Fin 2 ↦ v.1 = j) := by
    intro j
    ext v
    simp only [mem_clusterSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle
      by_contra hne
      have hsep := norm_quarterTurn_sub hne
      change ‖quarterTurn v.1 - quarterTurn j‖ ≤ h at hle
      linarith [hh.2, Real.pi_pos]
    · intro hv
      simp [fourK2Phase, hv, hh.1]
  have hcard_j : ∀ j : ZMod 4, (clusterSet fourK2Phase h j).card = 2 := by
    intro j
    rw [hcluster_eq j]
    have heq_set : Finset.univ.filter (fun v : ZMod 4 × Fin 2 ↦ v.1 = j) = {(j, 0), (j, 1)} := by
      ext ⟨k, a⟩
      fin_cases a <;> simp [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, eq_comm]
    rw [heq_set, Finset.card_pair (by simp)]
  have hbulk_eq : bulkSet fourK2Phase h = Finset.univ := by
    ext v
    rw [mem_bulkSet_iff_exists]
    refine ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ ⟨v.1, ?_⟩⟩
    rw [hcluster_eq]
    simp
  have hexc_eq : exceptionalSet fourK2Phase h = ∅ := by
    ext v
    rw [mem_exceptionalSet_iff_not_mem_bulkSet, hbulk_eq]
    simp
  have hoffset_zero : ∀ v : ZMod 4 × Fin 2, clusterOffset fourK2Phase h v = 0 := by
    intro v
    have hv : v ∈ clusterSet fourK2Phase h v.1 := by rw [hcluster_eq]; simp
    rw [clusterOffset_eq_toReal_sub hh.2 hv, fourK2Phase, sub_self, Real.Angle.toReal_zero]
  have htbar_zero : bulkMeanOffset fourK2Phase h = 0 := by
    rw [bulkMeanOffset_def]
    simp [hoffset_zero]
  have hcentered_zero : ∀ v : ZMod 4 × Fin 2, centeredOffset fourK2Phase h v = 0 := by
    intro v
    rw [centeredOffset_def, hoffset_zero, htbar_zero, sub_zero]
  have hclust : IsClustered fourK2Phase h 0 0 0 := by
    refine ⟨hh, le_rfl, le_rfl, le_rfl, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro j
      rw [hcard_j j]
      have hcardV : Fintype.card (ZMod 4 × Fin 2) = 8 := by decide
      rw [hcardV]
      norm_num
    · simp [hcentered_zero]
    · simp [htbar_zero]
    · simp [hexc_eq]
  have hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (clusterSet fourK2Phase h j)
      (clusterSet fourK2Phase h k) := fun j k hjk ↦ disjoint_clusterSet hh.2 hjk
  have hcover : ∀ v : ZMod 4 × Fin 2, ∃ j : ZMod 4, v ∈ clusterSet fourK2Phase h j := by
    intro v
    refine ⟨v.1, ?_⟩
    rw [hcluster_eq]
    simp
  have hphase : ∀ j : ZMod 4, ∀ v ∈ clusterSet fourK2Phase h j, fourK2Phase v = quarterTurn j := by
    intro j v hv
    rw [hcluster_eq] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp [fourK2Phase, hv]
  have hfinal := (exact_four_cluster_final_step hmin (clusterSet fourK2Phase h) hdisj
    hcover hphase).2
  exact ⟨hnonsync, hmin, heq, h2nd, hclust, hfinal⟩

end Papers.arxiv_2608_20010
