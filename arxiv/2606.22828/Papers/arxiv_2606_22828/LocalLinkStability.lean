module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.JFreeLinkStability

import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteSupersaturation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colored Blowup Supersaturation and General Local Link Stability

This module completes Section 4.2 of `arXiv:2606.22828` in Lean with standard axioms, proving:

1. **Colored blowup supersaturation from $\mathcal{J}$ to $\mathcal{P}$**:
   `exists_colorCopyCount_configJ_le`, combining `exists_colorHom_configP_configJ` and
   `Finset.card_blowup_hom_ge` with the `≤ 10 * n^4` bound on non-injective `Fin 5 → V` maps to show
   that few labeled copies of every `configP i` force few labeled copies of every `configJ i`.
2. **Elementary colored removal for $\mathcal{J}$**: `exists_jFree_of_colorCopyCount_configJ_le`,
   bounding `∑ p, #(linkA L p) * #(linkB L p)` by total labeled $\mathcal{J}$-copies and deleting
   for each `2`-subset `p` all hyperedges through the smaller of `linkA L p` and `linkB L p`.
3. **General local link stability**: `local_link_stability`, combining colored supersaturation,
   elementary $\mathcal{J}$-removal, and `jFree_local_link_stability`.

## Main declarations

- `Papers.arxiv_2606_22828.exists_colorCopyCount_configJ_le`
- `Papers.arxiv_2606_22828.exists_jFree_of_colorCopyCount_configJ_le`
- `Papers.arxiv_2606_22828.local_link_stability`

## Source correspondence

- `main.tex`:
  - `\label{clm:few-J-copies}`: `exists_colorCopyCount_configJ_le`,
    `exists_jFree_of_colorCopyCount_configJ_le`.
  - `\label{lem:local-link-stability}`: `local_link_stability`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2606_22828

/-! ### 1. Homomorphism counts vs. labeled copy counts on `Fin 5` -/

private lemma card_not_injective_fin5_le {V : Type*} [Fintype V] [DecidableEq V] :
    #(Finset.univ.filter fun ψ : Fin 5 → V ↦ ¬ Function.Injective ψ) ≤
      10 * (Fintype.card V) ^ 4 := by
  let OrdPairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun uv ↦ uv.1 < uv.2
  let Sp (uv : Fin 5 × Fin 5) : Finset (Fin 5 → V) :=
    Finset.univ.filter fun ψ ↦ ψ uv.1 = ψ uv.2
  have hsub : (Finset.univ.filter fun ψ : Fin 5 → V ↦ ¬ Function.Injective ψ) ⊆
      OrdPairs.biUnion Sp := by
    intro ψ hψ
    have hni : ¬ Function.Injective ψ := (mem_filter.mp hψ).2
    rw [Function.Injective] at hni; push Not at hni
    rcases hni with ⟨a, b, heq, hne⟩
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab⟩,
        mem_filter.mpr ⟨mem_univ _, heq⟩⟩
    · exact mem_biUnion.mpr ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hba⟩,
        mem_filter.mpr ⟨mem_univ _, heq.symm⟩⟩
  have hSp : ∀ uv ∈ OrdPairs, #(Sp uv) ≤ (Fintype.card V) ^ 4 := by
    intro uv huv
    have hne : uv.1 ≠ uv.2 := ne_of_lt (mem_filter.mp huv).2
    let rest (ψ : Fin 5 → V) : {w : Fin 5 // w ≠ uv.2} → V := fun w ↦ ψ w.1
    have hinj : Set.InjOn rest (Sp uv) := by
      intro ψ₁ h₁ ψ₂ h₂ h
      rw [mem_coe, mem_filter] at h₁ h₂
      funext w
      by_cases hw : w = uv.2
      · rw [hw, ← h₁.2, ← h₂.2]
        exact congr_fun h ⟨uv.1, hne⟩
      · exact congr_fun h ⟨w, hw⟩
    have hc4 : Fintype.card {w : Fin 5 // w ≠ uv.2} = 4 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcard_fun : Fintype.card ({w : Fin 5 // w ≠ uv.2} → V) = (Fintype.card V) ^ 4 := by
      rw [Fintype.card_fun, hc4]
    rw [← hcard_fun]
    exact Finset.card_le_card_of_injOn rest (fun _ _ ↦ mem_coe.mpr (mem_univ _)) hinj
  have hOrd : #OrdPairs = 10 := by decide
  calc #(Finset.univ.filter fun ψ : Fin 5 → V ↦ ¬ Function.Injective ψ)
      ≤ #(OrdPairs.biUnion Sp) := card_le_card hsub
    _ ≤ ∑ uv ∈ OrdPairs, #(Sp uv) := card_biUnion_le
    _ ≤ ∑ _uv ∈ OrdPairs, (Fintype.card V) ^ 4 := sum_le_sum hSp
    _ = 10 * (Fintype.card V) ^ 4 := by rw [sum_const, hOrd, smul_eq_mul]

private lemma card_isColorHom_fin5_le_colorCopyCount_add {V : Type*} [Fintype V] [DecidableEq V]
    (F : TwoColoredThreeGraph (Fin 5)) (L : TwoColoredThreeGraph V) :
    #(Finset.univ.filter fun ψ : Fin 5 → V ↦ IsColorHom F L ψ) ≤
      colorCopyCount F L + 10 * (Fintype.card V) ^ 4 := by
  let HomSet : Finset (Fin 5 → V) := Finset.univ.filter fun ψ ↦ IsColorHom F L ψ
  have hsplit : #HomSet =
      #(HomSet.filter Function.Injective) + #(HomSet.filter fun ψ ↦ ¬ Function.Injective ψ) :=
    (card_filter_add_card_filter_not (s := HomSet) (p := Function.Injective)).symm
  have hinj : #(HomSet.filter Function.Injective) = colorCopyCount F L := by
    rw [← card_filter_isColorEmbed_eq_colorCopyCount F L]
    congr 1; ext ψ; simp [HomSet, and_comm]
  have hnoninj : #(HomSet.filter fun ψ ↦ ¬ Function.Injective ψ) ≤ 10 * (Fintype.card V) ^ 4 :=
    (card_le_card fun ψ hψ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hψ).2⟩).trans
      card_not_injective_fin5_le
  rw [hsplit, hinj]
  exact Nat.add_le_add_left hnoninj _

/-! ### 2. Surjectivity of $\mathcal{P} \to \mathcal{J}$ homomorphisms and blowup supersaturation -/

private lemma surjective_of_isColorHom_P1_J1 {φ : Fin 5 → Fin 4}
    (h : IsColorHom configP1 configJ1 φ) : Function.Surjective φ := by
  rcases isColorHom_iff.mp h with ⟨hA, hB, hhom⟩
  rw [TauCeti.UniformHypergraph.isHom_iff] at hhom
  have h4 : φ 4 = 3 := by simpa using hB 4 (by simp)
  have he : ({0, 1, 2} : Finset (Fin 5)).image φ ∈ configJ1.graph.edges :=
    hhom {0, 1, 2} (by simp)
  have hsub : ({0, 1, 2} : Finset (Fin 5)).image φ ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
    intro z hz
    rcases mem_image.mp hz with ⟨u, hu, rfl⟩
    have huA : u ∈ configP1.partA := by
      simp only [configP1_partA]
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> decide
    simpa using hA u huA
  have hcard : #(({0, 1, 2} : Finset (Fin 5)).image φ) = 3 := configJ1.graph.edge_card _ he
  have heq : ({0, 1, 2} : Finset (Fin 5)).image φ = {0, 1, 2} :=
    eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  have hmem : ∀ y ∈ ({0, 1, 2} : Finset (Fin 4)), ∃ x : Fin 5, φ x = y := fun y hy ↦ by
    rw [← heq] at hy
    exact (mem_image.mp hy).imp fun _ hx ↦ hx.2
  intro y
  fin_cases y
  · exact hmem 0 (by decide)
  · exact hmem 1 (by decide)
  · exact hmem 2 (by decide)
  · exact ⟨4, h4⟩

private lemma surjective_of_isColorHom_P2_J2 {φ : Fin 5 → Fin 4}
    (h : IsColorHom configP2 configJ2 φ) : Function.Surjective φ := by
  rcases isColorHom_iff.mp h with ⟨hA, hB, hhom⟩
  rw [TauCeti.UniformHypergraph.isHom_iff] at hhom
  have he1 : ({0, 1, 2} : Finset (Fin 5)).image φ ∈ configJ2.graph.edges :=
    hhom {0, 1, 2} (by simp)
  have hc1 : #(({0, 1, 2} : Finset (Fin 5)).image φ) = 3 := configJ2.graph.edge_card _ he1
  have hinj1 : Set.InjOn φ ({0, 1, 2} : Finset (Fin 5)) :=
    Finset.injOn_of_card_image_eq (hc1.trans (by decide : 3 = #({0, 1, 2} : Finset (Fin 5))))
  have hne01 : φ 0 ≠ φ 1 := hinj1.ne (by decide) (by decide) (by decide)
  have hsubB : ({φ 0, φ 1} : Finset (Fin 4)) ⊆ {2, 3} := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simpa using hB 0 (by simp)
    · simpa using hB 1 (by simp)
  have heqB : ({φ 0, φ 1} : Finset (Fin 4)) = {2, 3} :=
    eq_of_subset_of_card_le hsubB (by rw [card_pair hne01]; decide)
  have he2 : ({0, 2, 4} : Finset (Fin 5)).image φ ∈ configJ2.graph.edges :=
    hhom {0, 2, 4} (by simp)
  have hc2 : #(({0, 2, 4} : Finset (Fin 5)).image φ) = 3 := configJ2.graph.edge_card _ he2
  have hinj2 : Set.InjOn φ ({0, 2, 4} : Finset (Fin 5)) :=
    Finset.injOn_of_card_image_eq (hc2.trans (by decide : 3 = #({0, 2, 4} : Finset (Fin 5))))
  have hne24 : φ 2 ≠ φ 4 := hinj2.ne (by decide) (by decide) (by decide)
  have hsubA : ({φ 2, φ 4} : Finset (Fin 4)) ⊆ {0, 1} := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simpa using hA 2 (by simp)
    · simpa using hA 4 (by simp)
  have heqA : ({φ 2, φ 4} : Finset (Fin 4)) = {0, 1} :=
    eq_of_subset_of_card_le hsubA (by rw [card_pair hne24]; decide)
  have hmemA : ∀ y ∈ ({0, 1} : Finset (Fin 4)), ∃ x : Fin 5, φ x = y := fun y hy ↦ by
    rw [← heqA] at hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact ⟨2, rfl⟩
    · exact ⟨4, (mem_singleton.mp hy').symm⟩
  have hmemB : ∀ y ∈ ({2, 3} : Finset (Fin 4)), ∃ x : Fin 5, φ x = y := fun y hy ↦ by
    rw [← heqB] at hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact ⟨0, rfl⟩
    · exact ⟨1, (mem_singleton.mp hy').symm⟩
  intro y
  fin_cases y
  · exact hmemA 0 (by decide)
  · exact hmemA 1 (by decide)
  · exact hmemB 2 (by decide)
  · exact hmemB 3 (by decide)

private lemma surjective_of_isColorHom_configP_configJ {i : Fin 4} {φ : Fin 5 → Fin 4}
    (h : IsColorHom (configP i) (configJ i) φ) : Function.Surjective φ := by
  fin_cases i
  · exact surjective_of_isColorHom_P1_J1 (by simpa using h)
  · exact surjective_of_isColorHom_P2_J2 (by simpa using h)
  · exact surjective_of_isColorHom_P1_J1 (isColorHom_swapColors_iff.mp (by simpa using h))
  · exact surjective_of_isColorHom_P2_J2 (isColorHom_swapColors_iff.mp (by simpa using h))

private lemma colorCopyCount_configJ_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (i : Fin 4) :
    (colorCopyCount (configJ i) L : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 5 ≤
      ((colorCopyCount (configP i) L : ℝ) + 10 * (Fintype.card V : ℝ) ^ 4) *
        (Fintype.card V : ℝ) ^ 8 := by
  set n : ℕ := Fintype.card V
  obtain ⟨φ, hφ_hom, hφ_le2⟩ := exists_colorHom_configP_configJ i
  have hφ_surj := surjective_of_isColorHom_configP_configJ hφ_hom
  let t : Fin 4 → ℕ := fun y ↦ #(Finset.univ.filter (φ · = y))
  have ht_pos : ∀ y : Fin 4, 0 < t y := fun y ↦ by
    rcases hφ_surj y with ⟨x, rfl⟩
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩
  have ht_sum : ∑ y : Fin 4, t y = 5 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ mem_univ _)
    simpa [t] using h.symm
  have ht_prod : ∏ y : Fin 4, t y = 2 := by
    have h0a := ht_pos 0; have h0b : t 0 ≤ 2 := hφ_le2 0
    have h1a := ht_pos 1; have h1b : t 1 ≤ 2 := hφ_le2 1
    have h2a := ht_pos 2; have h2b : t 2 ≤ 2 := hφ_le2 2
    have h3a := ht_pos 3; have h3b : t 3 ≤ 2 := hφ_le2 3
    rw [Fin.sum_univ_four] at ht_sum
    rw [Fin.prod_univ_four]
    interval_cases t 0 <;> interval_cases t 1 <;> interval_cases t 2 <;> interval_cases t 3 <;>
      omega
  have hcard_fib : ∀ y : Fin 4, Fintype.card {x : Fin 5 // φ x = y} = t y := fun y ↦ by
    simp [t, Fintype.card_subtype]
  let ey : ∀ y : Fin 4, {x : Fin 5 // φ x = y} ≃ Fin (t y) :=
    fun y ↦ Fintype.equivFinOfCardEq (hcard_fib y)
  let B := Σ y : Fin 4, Fin (t y)
  let e : Fin 5 ≃ B := (Equiv.sigmaFiberEquiv φ).symm.trans (Equiv.sigmaCongrRight ey)
  let idx (x : Fin 5) : Fin (t (φ x)) := (e x).2
  have hcast_idx : ∀ {z w : Fin 5} (_ : z = w) (hφ : φ z = φ w), hφ ▸ idx z = idx w := by
    rintro z _ rfl _; rfl
  let J : Finset (Fin 4 → V) := Finset.univ.filter fun u ↦ IsColorEmbed (configJ i) L u
  have hJ_card : #J = colorCopyCount (configJ i) L :=
    card_filter_isColorEmbed_eq_colorCopyCount (configJ i) L
  let BlowupHom : Finset (B → V) :=
    Finset.univ.filter fun ψ : B → V ↦ ∀ g : (y : Fin 4) → Fin (t y), (fun y ↦ ψ ⟨y, g y⟩) ∈ J
  have hblow := Finset.card_blowup_hom_ge 4 t ht_pos J
  change (#J : ℝ) ^ (∏ y : Fin 4, t y) * (n : ℝ) ^ (∑ y : Fin 4, t y) ≤
    (#BlowupHom : ℝ) * (n : ℝ) ^ (4 * ∏ y : Fin 4, t y) at hblow
  rw [ht_prod, ht_sum, hJ_card, show 4 * 2 = 8 by rfl] at hblow
  let HomP : Finset (Fin 5 → V) := Finset.univ.filter fun f ↦ IsColorHom (configP i) L f
  have hBlow_le_HomP : #BlowupHom ≤ #HomP := by
    refine Finset.card_le_card_of_injOn (fun ψ ↦ ψ ∘ e)
      (fun ψ hψ ↦ ?_) (fun ψ₁ _ ψ₂ _ heq ↦ ?_)
    · rw [mem_coe, mem_filter] at hψ
      rw [mem_coe, mem_filter]
      rcases isColorHom_iff.mp hφ_hom with ⟨hφA, hφB, hφH⟩
      rw [TauCeti.UniformHypergraph.isHom_iff] at hφH
      refine ⟨mem_univ _, isColorHom_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · intro x hxA
        let g : (y : Fin 4) → Fin (t y) := fun y ↦
          if h : y = φ x then h ▸ idx x else ⟨0, ht_pos y⟩
        have hgJ := (isColorEmbed_iff.mp (mem_filter.mp (hψ.2 g)).2).2
        have huA := (isColorHom_iff.mp hgJ).1 (φ x) (hφA x hxA)
        have hgx : g (φ x) = idx x := by simp [g]
        rw [hgx] at huA
        exact huA
      · intro x hxB
        let g : (y : Fin 4) → Fin (t y) := fun y ↦
          if h : y = φ x then h ▸ idx x else ⟨0, ht_pos y⟩
        have hgJ := (isColorEmbed_iff.mp (mem_filter.mp (hψ.2 g)).2).2
        have huB := (isColorHom_iff.mp hgJ).2.1 (φ x) (hφB x hxB)
        have hgx : g (φ x) = idx x := by simp [g]
        rw [hgx] at huB
        exact huB
      · rw [TauCeti.UniformHypergraph.isHom_iff]
        intro E hE
        have hEφ : E.image φ ∈ (configJ i).graph.edges := hφH E hE
        have hcEφ : #(E.image φ) = #E :=
          ((configJ i).graph.edge_card _ hEφ).trans ((configP i).graph.edge_card E hE).symm
        have hinjE : Set.InjOn φ E := Finset.injOn_of_card_image_eq hcEφ
        let m (y : Fin 4) (hy : (E.filter (φ · = y)).Nonempty) : Fin 5 :=
          (E.filter (φ · = y)).min' hy
        have hm (y : Fin 4) (hy : (E.filter (φ · = y)).Nonempty) : φ (m y hy) = y :=
          (mem_filter.mp ((E.filter (φ · = y)).min'_mem hy)).2
        let g : (y : Fin 4) → Fin (t y) := fun y ↦
          if hy : (E.filter (φ · = y)).Nonempty then hm y hy ▸ idx (m y hy)
          else ⟨0, ht_pos y⟩
        have hgJ := (isColorEmbed_iff.mp (mem_filter.mp (hψ.2 g)).2).2
        have hhom_g := TauCeti.UniformHypergraph.isHom_iff.mp (isColorHom_iff.mp hgJ).2.2
        have himg_eq : E.image (ψ ∘ e) = (E.image φ).image (fun y ↦ ψ ⟨y, g y⟩) := by
          rw [Finset.image_image]
          refine Finset.image_congr fun x hx ↦ ?_
          have hne : (E.filter (φ · = φ x)).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
          have hm_eq : m (φ x) hne = x :=
            hinjE (mem_filter.mp ((E.filter (φ · = φ x)).min'_mem hne)).1 hx (hm (φ x) hne)
          have hgx : g (φ x) = idx x := by
            simp only [g, hne, ↓reduceDIte]
            exact hcast_idx hm_eq (hm (φ x) hne)
          simp only [Function.comp_apply, hgx]
          rfl
        rw [himg_eq]
        exact hhom_g _ hEφ
    · funext b
      simpa using congr_fun heq (e.symm b)
  have hHomP_le : (#BlowupHom : ℝ) ≤ (colorCopyCount (configP i) L : ℝ) + 10 * (n : ℝ) ^ 4 := by
    exact_mod_cast hBlow_le_HomP.trans (card_isColorHom_fin5_le_colorCopyCount_add (configP i) L)
  exact hblow.trans (mul_le_mul_of_nonneg_right hHomP_le (by positivity))

/-- Colored blowup supersaturation from `\mathcal{J}` to `\mathcal{P}`: for every `μ > 0`, there
exist `ζ₁ > 0` and `n₂ : ℕ` such that every two-colored `3`-graph `L` on `n ≥ n₂` vertices with
at most `ζ₁ * n^5` labeled color-preserving copies of each `configP i` contains at most `μ * n^4`
labeled color-preserving copies of each `configJ i`. -/
theorem exists_colorCopyCount_configJ_le {μ : ℝ} (hμ : 0 < μ) :
    ∃ ζ₁ : ℝ, 0 < ζ₁ ∧ ∃ n₂ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (L : TwoColoredThreeGraph V),
        n₂ ≤ Fintype.card V →
        (∀ i : Fin 4, (colorCopyCount (configP i) L : ℝ) ≤ ζ₁ * (Fintype.card V : ℝ) ^ 5) →
        ∀ i : Fin 4, (colorCopyCount (configJ i) L : ℝ) ≤ μ * (Fintype.card V : ℝ) ^ 4 := by
  let ζ₁ : ℝ := μ ^ 2 / 2
  have hζ₁ : 0 < ζ₁ := by positivity
  let n₂ : ℕ := max 1 ⌈20 / μ ^ 2⌉₊
  refine ⟨ζ₁, hζ₁, n₂, ?_⟩
  intro V _ _ L hn₂ hP i
  set n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn₂
  have hn_ceil : 20 / μ ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn₂))
  have h10 : (10 : ℝ) * (n : ℝ) ^ 4 ≤ (μ ^ 2 / 2) * (n : ℝ) ^ 5 := by
    have h20 : (20 : ℝ) ≤ μ ^ 2 * (n : ℝ) :=
      (div_le_iff₀ (pow_pos hμ 2)).mp hn_ceil |>.trans_eq (mul_comm _ _)
    calc (10 : ℝ) * (n : ℝ) ^ 4 = ((20 : ℝ) / 2) * (n : ℝ) ^ 4 := by ring
      _ ≤ ((μ ^ 2 * (n : ℝ)) / 2) * (n : ℝ) ^ 4 := by gcongr
      _ = (μ ^ 2 / 2) * (n : ℝ) ^ 5 := by ring
  have hsq := colorCopyCount_configJ_sq_le L i
  have hrhs : ((colorCopyCount (configP i) L : ℝ) + 10 * (n : ℝ) ^ 4) * (n : ℝ) ^ 8 ≤
      ((μ * (n : ℝ) ^ 4) ^ 2) * (n : ℝ) ^ 5 := by
    have hsum : (colorCopyCount (configP i) L : ℝ) + 10 * (n : ℝ) ^ 4 ≤ μ ^ 2 * (n : ℝ) ^ 5 := by
      have hPi := hP i
      dsimp [ζ₁] at hPi
      linarith
    calc ((colorCopyCount (configP i) L : ℝ) + 10 * (n : ℝ) ^ 4) * (n : ℝ) ^ 8
        ≤ (μ ^ 2 * (n : ℝ) ^ 5) * (n : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = ((μ * (n : ℝ) ^ 4) ^ 2) * (n : ℝ) ^ 5 := by ring
  have hsq_le : (colorCopyCount (configJ i) L : ℝ) ^ 2 ≤ (μ * (n : ℝ) ^ 4) ^ 2 :=
    le_of_mul_le_mul_right (hsq.trans hrhs) (by positivity)
  by_contra hgt
  push Not at hgt
  have hlt_sq : (μ * (n : ℝ) ^ 4) ^ 2 < (colorCopyCount (configJ i) L : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hgt (by positivity) (by decide)
  linarith

/-! ### 3. Elementary colored removal for $\mathcal{J}$ and general local link stability -/

private lemma sum_card_linkA_mul_card_linkB_le {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) :
    ∑ p ∈ (Finset.univ : Finset V).powersetCard 2, #(linkA L p) * #(linkB L p) ≤
      ∑ i : Fin 4, colorCopyCount (configJ i) L := by
  let P2 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2
  let OP : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun xy ↦ xy.1 ≠ xy.2
  have hsum_op : ∑ p ∈ P2, #(linkA L p) * #(linkB L p) ≤
      ∑ xy ∈ OP, #(linkA L {xy.1, xy.2}) * #(linkB L {xy.1, xy.2}) := by
    let fib (p : Finset V) : Finset (V × V) := OP.filter fun xy ↦ ({xy.1, xy.2} : Finset V) = p
    have hdisj : (P2 : Set (Finset V)).PairwiseDisjoint fib := fun p₁ _ p₂ _ hne ↦
      Finset.disjoint_left.mpr fun xy h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    have hsub : P2.biUnion fib ⊆ OP := biUnion_subset.mpr fun _ _ ↦ filter_subset _ _
    have hterm : ∀ p ∈ P2, #(linkA L p) * #(linkB L p) ≤
        ∑ xy ∈ fib p, #(linkA L {xy.1, xy.2}) * #(linkB L {xy.1, xy.2}) := by
      intro p hp
      rcases card_eq_two.mp (mem_powersetCard.mp hp).2 with ⟨u, v, huv, rfl⟩
      have huv_mem : (u, v) ∈ fib {u, v} :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ u, mem_univ v⟩, huv⟩, rfl⟩
      exact single_le_sum (f := fun xy : V × V ↦ #(linkA L {xy.1, xy.2}) * #(linkB L {xy.1, xy.2}))
        (fun _ _ ↦ Nat.zero_le _) huv_mem
    calc ∑ p ∈ P2, #(linkA L p) * #(linkB L p)
        ≤ ∑ p ∈ P2, ∑ xy ∈ fib p, #(linkA L {xy.1, xy.2}) * #(linkB L {xy.1, xy.2}) :=
            sum_le_sum hterm
      _ = ∑ xy ∈ P2.biUnion fib, #(linkA L {xy.1, xy.2}) * #(linkB L {xy.1, xy.2}) :=
            (sum_biUnion hdisj).symm
      _ ≤ ∑ xy ∈ OP, #(linkA L {xy.1, xy.2}) * #(linkB L {xy.1, xy.2}) :=
            sum_le_sum_of_subset hsub
  let Cherries := OP.sigma fun xy ↦ linkA L {xy.1, xy.2} ×ˢ linkB L {xy.1, xy.2}
  have hcard_C : #Cherries = ∑ xy ∈ OP, #(linkA L {xy.1, xy.2}) * #(linkB L {xy.1, xy.2}) := by
    simp [Cherries, card_sigma, card_product]
  let Copies := (Finset.univ : Finset (Fin 4)).sigma fun i ↦
    Finset.univ.filter fun φ : Fin 4 → V ↦ IsColorEmbed (configJ i) L φ
  have hcard_Copies : #Copies = ∑ i : Fin 4, colorCopyCount (configJ i) L := by
    rw [card_sigma]
    exact sum_congr rfl fun i _ ↦ card_filter_isColorEmbed_eq_colorCopyCount (configJ i) L
  let toCopy (c : Σ _ : V × V, V × V) : Σ _ : Fin 4, Fin 4 → V :=
    if c.1.1 ∈ L.partA then
      if c.1.2 ∈ L.partA then ⟨0, ![c.1.1, c.1.2, c.2.1, c.2.2]⟩
      else ⟨1, ![c.1.1, c.2.1, c.1.2, c.2.2]⟩
    else
      if c.1.2 ∈ L.partA then ⟨3, ![c.1.1, c.2.2, c.1.2, c.2.1]⟩
      else ⟨2, ![c.1.1, c.1.2, c.2.2, c.2.1]⟩
  have hC_le : #Cherries ≤ #Copies := by
    refine Finset.card_le_card_of_injOn toCopy (fun c hc ↦ ?_) (fun c₁ _ c₂ _ heq ↦ ?_)
    · rw [mem_coe, mem_sigma] at hc
      rcases hc with ⟨hxy_op, hab⟩
      have hxy : c.1.1 ≠ c.1.2 := (mem_filter.mp hxy_op).2
      rcases mem_product.mp hab with ⟨ha, hb⟩
      have hem := isColorEmbed_of_linkA_linkB L hxy ha hb
      rw [mem_coe, mem_sigma]
      dsimp only [toCopy]
      split_ifs with hxA hyA hyA'
      · exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hem.1 ⟨hxA, hyA⟩⟩⟩
      · have hyB : c.1.2 ∈ L.partB := L.mem_partB_iff_not_mem_partA.mpr hyA
        exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hem.2.1 ⟨hxA, hyB⟩⟩⟩
      · have hxB : c.1.1 ∈ L.partB := L.mem_partB_iff_not_mem_partA.mpr hxA
        exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hem.2.2.2 ⟨hxB, hyA'⟩⟩⟩
      · have hxB : c.1.1 ∈ L.partB := L.mem_partB_iff_not_mem_partA.mpr hxA
        have hyB : c.1.2 ∈ L.partB := L.mem_partB_iff_not_mem_partA.mpr hyA'
        exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hem.2.2.1 ⟨hxB, hyB⟩⟩⟩
    · rcases c₁ with ⟨⟨x₁, y₁⟩, ⟨a₁, b₁⟩⟩
      rcases c₂ with ⟨⟨x₂, y₂⟩, ⟨a₂, b₂⟩⟩
      dsimp only [toCopy] at heq
      by_cases hx₁ : x₁ ∈ L.partA <;> by_cases hy₁ : y₁ ∈ L.partA <;>
        by_cases hx₂ : x₂ ∈ L.partA <;> by_cases hy₂ : y₂ ∈ L.partA <;>
        simp only [hx₁, hy₁, hx₂, hy₂, ↓reduceIte] at heq
      all_goals
        rcases Sigma.mk.inj_iff.mp heq with ⟨hfst, hsnd⟩
        try exact absurd hfst (by decide)
      all_goals
        replace hsnd := eq_of_heq hsnd
        have h0 := congr_fun hsnd 0
        have h1 := congr_fun hsnd 1
        have h2 := congr_fun hsnd 2
        have h3 := congr_fun hsnd 3
        simp only [Fin.isValue, Matrix.cons_val_zero] at h0 h1 h2 h3
        subst_vars; rfl
  dsimp only [P2] at hsum_op
  omega

private lemma choose_two_le_sq_div_two' (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h2 : n.choose 2 * 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have h2R : (n.choose 2 : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by
    have hcast : ((n.choose 2 * 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← sq] at hcast
    exact hcast
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr h2R

/-- Elementary colored removal for `\mathcal{J}`: for every `θ > 0`, there exists `μ > 0` such that
whenever a two-colored `3`-graph `L` has at most `μ * n^4` labeled color-preserving copies of each
`configJ i`, deleting at most `θ * n^3` hyperedges yields a `\mathcal{J}`-free subhypergraph `L'`
on the same vertex color classes `(L.partA, L.partB)`. -/
theorem exists_jFree_of_colorCopyCount_configJ_le {θ : ℝ} (hθ : 0 < θ) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (L : TwoColoredThreeGraph V),
        (∀ i : Fin 4, (colorCopyCount (configJ i) L : ℝ) ≤ μ * (Fintype.card V : ℝ) ^ 4) →
        ∃ L' : TwoColoredThreeGraph V,
          L'.partA = L.partA ∧ L'.partB = L.partB ∧ L'.graph.edges ⊆ L.graph.edges ∧
          (∀ i : Fin 4, IsColorFree (configJ i) L') ∧
          (L.graph.editDist L'.graph : ℝ) ≤ θ * (Fintype.card V : ℝ) ^ 3 := by
  let μ : ℝ := θ ^ 2 / 16
  refine ⟨μ, by positivity, ?_⟩
  intro V _ _ L hJ
  set n : ℕ := Fintype.card V
  let P2 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2
  let smallLink (p : Finset V) : Finset V :=
    if #(linkA L p) ≤ #(linkB L p) then linkA L p else linkB L p
  let del : Finset (Finset V) := P2.biUnion fun p ↦ (smallLink p).image (insert · p)
  let L' : TwoColoredThreeGraph V :=
    { graph := ⟨L.graph.edges \ del, fun e he ↦ L.graph.edge_card e (mem_sdiff.mp he).1⟩
      partA := L.partA
      partB := L.partB
      disjoint_parts := L.disjoint_parts
      mem_parts := L.mem_parts }
  have hfree' : ∀ i : Fin 4, IsColorFree (configJ i) L' := by
    rw [jFree_iff_linkA_or_linkB_eq_empty]
    intro p hp
    have hpP2 : p ∈ P2 := mem_powersetCard.mpr ⟨subset_univ p, hp⟩
    by_cases hle : #(linkA L p) ≤ #(linkB L p)
    · left
      ext z; simp only [mem_linkA_iff, notMem_empty, iff_false, not_and]
      intro hzA hzE
      rcases mem_sdiff.mp hzE with ⟨hzL, hz_not_del⟩
      apply hz_not_del
      refine mem_biUnion.mpr ⟨p, hpP2, mem_image.mpr ⟨z, ?_, rfl⟩⟩
      simp only [smallLink, hle, ↓reduceIte, mem_linkA_iff]
      exact ⟨hzA, hzL⟩
    · right
      ext z; simp only [mem_linkB_iff, notMem_empty, iff_false, not_and]
      intro hzB hzE
      rcases mem_sdiff.mp hzE with ⟨hzL, hz_not_del⟩
      apply hz_not_del
      refine mem_biUnion.mpr ⟨p, hpP2, mem_image.mpr ⟨z, ?_, rfl⟩⟩
      simp only [smallLink, hle, ↓reduceIte, mem_linkB_iff]
      exact ⟨hzB, hzL⟩
  have hedit_le_del : L.graph.editDist L'.graph ≤ #del := by
    rw [TauCeti.UniformHypergraph.editDist_def]
    have hsub : L.graph.edges ∆ (L.graph.edges \ del) ⊆ del := by
      intro e he
      rw [mem_symmDiff, mem_sdiff] at he
      rcases he with ⟨heL, hnot⟩ | ⟨⟨heL, _⟩, hnot⟩
      · by_contra hnd; exact hnot ⟨heL, hnd⟩
      · exact absurd heL hnot
    exact card_le_card hsub
  have hdel_le_sum : #del ≤ ∑ p ∈ P2, min #(linkA L p) #(linkB L p) := by
    have h1 : #del ≤ ∑ p ∈ P2, #(smallLink p) :=
      card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
    refine h1.trans (le_of_eq (sum_congr rfl fun p _ ↦ ?_))
    dsimp only [smallLink]
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have hsum_R : (∑ p ∈ P2, (min #(linkA L p) #(linkB L p) : ℝ)) ≤ θ * (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos_nat
    · have hemp : P2 = ∅ := by
        ext p; simp only [P2, mem_powersetCard, notMem_empty, iff_false, not_and]
        intro hsub hc
        have := (card_le_card hsub).trans_eq (card_univ (α := V))
        omega
      rw [hemp, sum_empty, hn0, Nat.cast_zero]; norm_num
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
      let m (p : Finset V) : ℝ := (min #(linkA L p) #(linkB L p) : ℝ)
      have hsplit : ∑ p ∈ P2, m p =
          ∑ p ∈ P2.filter (fun p ↦ m p < (θ / 2) * (n : ℝ)), m p +
            ∑ p ∈ P2.filter (fun p ↦ ¬ m p < (θ / 2) * (n : ℝ)), m p :=
        (sum_filter_add_sum_filter_not P2 (fun p ↦ m p < (θ / 2) * (n : ℝ)) m).symm
      have hsmall : ∑ p ∈ P2.filter (fun p ↦ m p < (θ / 2) * (n : ℝ)), m p ≤
          (θ / 2) * (n : ℝ) ^ 3 := by
        let Ps := P2.filter fun p ↦ m p < (θ / 2) * (n : ℝ)
        have hPs_card : (#Ps : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
          have hc : #Ps ≤ n.choose 2 :=
            (card_le_card (filter_subset _ _)).trans_eq (by rw [card_powersetCard, card_univ])
          exact (Nat.cast_le.mpr hc).trans (choose_two_le_sq_div_two' n)
        calc ∑ p ∈ Ps, m p
            ≤ ∑ _p ∈ Ps, (θ / 2) * (n : ℝ) := sum_le_sum fun p hp ↦ (mem_filter.mp hp).2.le
          _ = (#Ps : ℝ) * ((θ / 2) * (n : ℝ)) := by simp [nsmul_eq_mul]
          _ ≤ ((n : ℝ) ^ 2 / 2) * ((θ / 2) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hPs_card (by positivity)
          _ = (θ / 4) * (n : ℝ) ^ 3 := by ring
          _ ≤ (θ / 2) * (n : ℝ) ^ 3 := by nlinarith [pow_pos hn_pos 3]
      have hlarge : ∑ p ∈ P2.filter (fun p ↦ ¬ m p < (θ / 2) * (n : ℝ)), m p ≤
          (θ / 2) * (n : ℝ) ^ 3 := by
        let Pl := P2.filter fun p ↦ ¬ m p < (θ / 2) * (n : ℝ)
        have hprod_sum : ∑ p ∈ P2, (#(linkA L p) : ℝ) * (#(linkB L p) : ℝ) ≤
            4 * μ * (n : ℝ) ^ 4 := by
          have h1 : ∑ p ∈ P2, (#(linkA L p) : ℝ) * (#(linkB L p) : ℝ) ≤
              ∑ i : Fin 4, (colorCopyCount (configJ i) L : ℝ) := by
            exact_mod_cast sum_card_linkA_mul_card_linkB_le L
          have h2 : ∑ i : Fin 4, (colorCopyCount (configJ i) L : ℝ) ≤
              ∑ _i : Fin 4, μ * (n : ℝ) ^ 4 := sum_le_sum fun i _ ↦ hJ i
          rw [sum_const, Finset.card_fin, nsmul_eq_mul] at h2
          exact h1.trans (h2.trans_eq (by ring))
        have hterm_Pl : ∀ p ∈ Pl, ((θ / 2) * (n : ℝ)) * m p ≤
            (#(linkA L p) : ℝ) * (#(linkB L p) : ℝ) := by
          intro p hp
          have hge : (θ / 2) * (n : ℝ) ≤ m p := le_of_not_gt (mem_filter.mp hp).2
          have hmA : m p ≤ (#(linkA L p) : ℝ) := by
            dsimp [m]; exact_mod_cast min_le_left _ _
          have hmB : m p ≤ (#(linkB L p) : ℝ) := by
            dsimp [m]; exact_mod_cast min_le_right _ _
          have hm_nn : 0 ≤ m p := by dsimp [m]; positivity
          exact (mul_le_mul_of_nonneg_right hge hm_nn).trans
            (mul_le_mul hmA hmB hm_nn (Nat.cast_nonneg _))
        have hmul : ((θ / 2) * (n : ℝ)) * ∑ p ∈ Pl, m p ≤
            ((θ / 2) * (n : ℝ)) * ((θ / 2) * (n : ℝ) ^ 3) := by
          calc ((θ / 2) * (n : ℝ)) * ∑ p ∈ Pl, m p
              = ∑ p ∈ Pl, ((θ / 2) * (n : ℝ)) * m p := mul_sum _ _ _
            _ ≤ ∑ p ∈ Pl, (#(linkA L p) : ℝ) * (#(linkB L p) : ℝ) := sum_le_sum hterm_Pl
            _ ≤ ∑ p ∈ P2, (#(linkA L p) : ℝ) * (#(linkB L p) : ℝ) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
            _ ≤ 4 * μ * (n : ℝ) ^ 4 := hprod_sum
            _ = ((θ / 2) * (n : ℝ)) * ((θ / 2) * (n : ℝ) ^ 3) := by dsimp [μ]; ring
        exact le_of_mul_le_mul_left hmul (by positivity)
      change ∑ p ∈ P2, m p ≤ θ * (n : ℝ) ^ 3
      linarith
  refine ⟨L', rfl, rfl, sdiff_subset, hfree', ?_⟩
  have hcast : (L.graph.editDist L'.graph : ℝ) ≤
      ∑ p ∈ P2, (min #(linkA L p) #(linkB L p) : ℝ) := by
    exact_mod_cast hedit_le_del.trans hdel_le_sum
  exact hcast.trans hsum_R

private lemma cube_le_twelve_mul_choose_three {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) ^ 3 ≤ 12 * (n.choose 3 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnat : (m + 6) ^ 3 ≤ 2 * ((m + 6) * (m + 5) * (m + 4)) := by
    have hexp : 2 * ((m + 6) * (m + 5) * (m + 4)) =
        (m + 6) ^ 3 + ((m + 6) * m * (m + 6) + 4 * (m + 6)) := by ring
    omega
  have hchoose : 6 * (m + 6).choose 3 = (m + 6) * (m + 5) * (m + 4) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := m + 6) (k := 3) (by omega)
    have hf3 : Nat.factorial 3 = 6 := by decide
    have hsub : m + 6 - 3 = m + 3 := by omega
    rw [hf3, hsub] at h
    have hprod : (m + 6) * (m + 5) * (m + 4) * Nat.factorial (m + 3) =
        Nat.factorial (m + 6) := by
      simp only [Nat.factorial_succ]; ring
    have h1 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m + 3)) (h.trans hprod.symm)
    omega
  have h12 : (m + 6) ^ 3 ≤ 12 * (m + 6).choose 3 := by omega
  exact_mod_cast h12

/-- Local link stability for dense balanced two-colored `3`-graphs: for every `ξ > 0`, there exist
`δ > 0`, `ζ > 0`, and `n₀ : ℕ` such that every two-colored `3`-graph `L` on `n ≥ n₀` vertices with
`||A| - |B|| ≤ δ n`, `#L.graph.edges ≥ (1/2 - δ) n.choose 3`, and at most `ζ n^5` labeled
color-preserving copies of each `configP i` has edit distance at most `ξ n^3` to either
`oddTriples L.partA L.partB` or `evenTriples L.partA L.partB`. -/
theorem local_link_stability {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ζ : ℝ, 0 < ζ ∧ ∃ n₀ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (L : TwoColoredThreeGraph V),
        n₀ ≤ Fintype.card V →
        |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ δ * (Fintype.card V : ℝ) →
        (1 / 2 - δ) * ((Fintype.card V).choose 3 : ℝ) ≤ (#L.graph.edges : ℝ) →
        (∀ i : Fin 4, (colorCopyCount (configP i) L : ℝ) ≤ ζ * (Fintype.card V : ℝ) ^ 5) →
        (min (L.graph.editDist (oddTriples L.partA L.partB))
          (L.graph.editDist (evenTriples L.partA L.partB)) : ℝ) ≤
          ξ * (Fintype.card V : ℝ) ^ 3 := by
  obtain ⟨β, hβ, nJ, hjFree⟩ := jFree_local_link_stability (ξ₀ := ξ / 2) (by positivity)
  let δ : ℝ := β / 2
  have hδ : 0 < δ := by positivity
  let θ : ℝ := min (ξ / 2) (β / 24)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  obtain ⟨μ, hμ, hrem⟩ := exists_jFree_of_colorCopyCount_configJ_le hθ
  obtain ⟨ζ, hζ, n₂, hsup⟩ := exists_colorCopyCount_configJ_le hμ
  let n₀ : ℕ := max (max nJ n₂) 6
  refine ⟨δ, hδ, ζ, hζ, n₀, ?_⟩
  intro V _ _ L hn₀ hbal hedges hP
  set n : ℕ := Fintype.card V
  have hnJ : nJ ≤ n := (le_max_left nJ n₂).trans ((le_max_left _ 6).trans hn₀)
  have hn₂ : n₂ ≤ n := (le_max_right nJ n₂).trans ((le_max_left _ 6).trans hn₀)
  have hn6 : 6 ≤ n := (le_max_right _ 6).trans hn₀
  have hJ_le := hsup L hn₂ hP
  obtain ⟨L', hA', hB', hsub', hfree', hedit_LL'⟩ := hrem L hJ_le
  have hbal' : |(#L'.partA : ℝ) - (#L'.partB : ℝ)| ≤ β * (n : ℝ) := by
    rw [hA', hB']
    exact hbal.trans (mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) (Nat.cast_nonneg n))
  have hedges' : (1 / 2 - β) * (n.choose 3 : ℝ) ≤ (#L'.graph.edges : ℝ) := by
    have hcard_eq : #L'.graph.edges + L.graph.editDist L'.graph = #L.graph.edges := by
      rw [TauCeti.UniformHypergraph.editDist_def]
      have hsd : L.graph.edges ∆ L'.graph.edges = L.graph.edges \ L'.graph.edges := by
        rw [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr hsub', union_empty]
      rw [hsd, add_comm, card_sdiff_add_card_eq_card hsub']
    have hcard_R : (#L'.graph.edges : ℝ) + (L.graph.editDist L'.graph : ℝ) =
        (#L.graph.edges : ℝ) := by exact_mod_cast hcard_eq
    have hθ_c3 : θ * (n : ℝ) ^ 3 ≤ (β / 2) * (n.choose 3 : ℝ) := by
      have hθ24 : θ ≤ β / 24 := min_le_right _ _
      have hc3 := cube_le_twelve_mul_choose_three hn6
      calc θ * (n : ℝ) ^ 3 ≤ (β / 24) * (12 * (n.choose 3 : ℝ)) :=
            mul_le_mul hθ24 hc3 (by positivity) (by positivity)
        _ = (β / 2) * (n.choose 3 : ℝ) := by ring
    dsimp [δ] at hedges
    linarith
  have hedit_L' := hjFree L' hnJ hfree' hbal' hedges'
  rw [hA', hB'] at hedit_L'
  have htri_odd : L.graph.editDist (oddTriples L.partA L.partB) ≤
      L.graph.editDist L'.graph + L'.graph.editDist (oddTriples L.partA L.partB) :=
    TauCeti.UniformHypergraph.editDist_triangle _ _ _
  have htri_even : L.graph.editDist (evenTriples L.partA L.partB) ≤
      L.graph.editDist L'.graph + L'.graph.editDist (evenTriples L.partA L.partB) :=
    TauCeti.UniformHypergraph.editDist_triangle _ _ _
  have hmin_nat : min (L.graph.editDist (oddTriples L.partA L.partB))
      (L.graph.editDist (evenTriples L.partA L.partB)) ≤
      L.graph.editDist L'.graph + min (L'.graph.editDist (oddTriples L.partA L.partB))
        (L'.graph.editDist (evenTriples L.partA L.partB)) := by omega
  have hmin_R : (min (L.graph.editDist (oddTriples L.partA L.partB))
      (L.graph.editDist (evenTriples L.partA L.partB)) : ℝ) ≤
      (L.graph.editDist L'.graph : ℝ) + (min (L'.graph.editDist (oddTriples L.partA L.partB))
        (L'.graph.editDist (evenTriples L.partA L.partB)) : ℝ) := by
    exact_mod_cast hmin_nat
  have hθ_xi : θ * (n : ℝ) ^ 3 ≤ (ξ / 2) * (n : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  linarith

end Papers.arxiv_2606_22828
