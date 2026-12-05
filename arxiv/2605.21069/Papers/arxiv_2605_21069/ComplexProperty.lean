module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.Localization
public import Papers.arxiv_2605_21069.GraphPotentialTheory

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Characterization of the Complex Property `∂∂ = 0`

This module formalizes Section 4 of Bartmann and Keller, *The complex property of the boundary
operator on simplicial complexes* (`arXiv:2605.21069`):

- **Theorem 4.1**: For an active simplex `ρ ∈ Σ`, `∂∂ω(ρ) = 0` for all
  `ω ∈ D(∂∂) ∩ ℓ²` if and only if all connected components of the link graph `b_ρ` over `lk(ρ)`
  are recurrent.
- **Local balancedness and balancedness**: Definitions `IsLocallyBalanced W` and `IsBalanced W`,
  and the implication `IsBalanced W → IsLocallyBalanced W`.
- **Theorem 4.2**: On a locally balanced weighted simplicial complex `(Σ, m)`, `∂ ∂_N = 0` if and
  only if for every `ρ ∈ Σ`, all connected components of the link graph `b_ρ` are recurrent.

## Main declarations

- `Papers.arxiv_2605_21069.boundary_double_eq_zero_iff_link_recurrent` (Theorem 4.1).
- `Papers.arxiv_2605_21069.IsLocallyBalanced`, `Papers.arxiv_2605_21069.IsBalanced`,
  `Papers.arxiv_2605_21069.IsBalanced.isLocallyBalanced`.
- `Papers.arxiv_2605_21069.boundary_boundaryN_eq_zero_iff_link_recurrent` (Theorem 4.2).

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 4 (lines 219–334), Theorem 4.1 and
  Theorem 4.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069

section Helpers

variable {X : Type*} {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

private theorem abs_sign_of_isFace' {τ σ : W.Simplex} (hf : IsFace τ.1 σ.1) :
    |δ.sign τ σ| = 1 := by
  have hsq : |δ.sign τ σ| ^ 2 = 1 := by
    rw [sq_abs]
    exact δ.sign_sq_of_isFace hf
  nlinarith [abs_nonneg (δ.sign τ σ)]

private theorem countable_linkVertex [DecidableEq X] (ρ : W.Simplex) :
    Countable (LinkVertex W ρ) := by
  have hs := summable_linkGraph_m W ρ
  have hsupp : Function.support (linkGraph W ρ).m = Set.univ := by
    ext v
    simp [((linkGraph W ρ).m_pos v).ne']
  have hc : (Function.support (linkGraph W ρ).m).Countable := hs.countable_support
  rw [hsupp, Set.countable_univ_iff] at hc
  exact hc

private theorem energyPlus_finsupp_eq_l2NormSq (φ : W.Simplex →₀ ℂ) :
    energyPlus W δ (φ : W.Simplex → ℂ) =
      ENNReal.ofReal (‖deltaN W δ ⟨finsuppToL2 W φ, finsupp_mem_domPlusN W δ φ⟩‖ ^ 2) := by
  have hdom := finsupp_mem_domPlusN W δ φ
  have hfn : ((finsuppToL2 W φ : L2Form W) : W.Simplex → ℂ) = (φ : W.Simplex → ℂ) :=
    funext (finsuppToL2_apply W φ)
  have hdom_fn : energyPlus W δ (φ : W.Simplex → ℂ) < ⊤ := by
    rw [← hfn]; exact hdom
  change energyPlus W δ (φ : W.Simplex → ℂ) =
    ENNReal.ofReal (‖toL2Form W (δ.toLinearMap ((finsuppToL2 W φ : L2Form W) :
      W.Simplex → ℂ)) ((energyPlus_lt_top_iff W δ _).mp hdom)‖ ^ 2)
  rw [norm_sq_l2Form_eq_tsum]
  simp_rw [toL2Form_apply, hfn]
  rw [energyPlus_def, ← ENNReal.ofReal_tsum_of_nonneg
    (fun τ ↦ mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _))
    ((energyPlus_lt_top_iff W δ (φ : W.Simplex → ℂ)).mp hdom_fn)]

private theorem norm_tsum_weight_mul_l2_le (ω ψ : L2Form W) :
    ‖∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * (ω : W.Simplex → ℂ) τ * (ψ : W.Simplex → ℂ) τ‖ ≤
      ‖ω‖ * ‖ψ‖ := by
  let ψ_conj : L2Form W := toL2Form W (fun τ ↦ starRingEnd ℂ ((ψ : W.Simplex → ℂ) τ))
    (((memLp_two_iff_summable W (ψ : W.Simplex → ℂ)).mp (Lp.memLp ψ)).congr fun τ ↦ by simp)
  have hinner : ⟪ψ_conj, ω⟫_ℂ =
      ∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * (ω : W.Simplex → ℂ) τ * (ψ : W.Simplex → ℂ) τ := by
    rw [inner_l2Form_eq_tsum]
    refine tsum_congr fun τ ↦ ?_
    have hψc : (ψ_conj : W.Simplex → ℂ) τ = starRingEnd ℂ ((ψ : W.Simplex → ℂ) τ) :=
      toL2Form_apply W _ _ τ
    rw [hψc, starRingEnd_self_apply]
    ring
  have hnorm_eq : ‖ψ_conj‖ = ‖ψ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_l2Form_eq_tsum,
      norm_sq_l2Form_eq_tsum]
    refine tsum_congr fun τ ↦ ?_
    have hψc : (ψ_conj : W.Simplex → ℂ) τ = starRingEnd ℂ ((ψ : W.Simplex → ℂ) τ) :=
      toL2Form_apply W _ _ τ
    rw [hψc, RCLike.norm_conj]
  rw [← hinner, ← hnorm_eq, mul_comm]
  exact norm_inner_le_norm ψ_conj ω

private theorem isConnectedComponent_of_mem {V : Type*} (G : WeightedGraph V) (v : V) :
    G.IsConnectedComponent {w | G.Reachable v w} :=
  ⟨v, G.reachable_refl v, rfl⟩

private theorem isConnectedComponent_disjoint_of_ne {V : Type*} (G : WeightedGraph V)
    {C₁ C₂ : Set V} (hC₁ : G.IsConnectedComponent C₁) (hC₂ : G.IsConnectedComponent C₂)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rcases hC₁ with ⟨r₁, _, rfl⟩
  rcases hC₂ with ⟨r₂, _, rfl⟩
  ext y
  exact ⟨fun hy ↦ G.reachable_trans hx₂ (G.reachable_trans (G.reachable_symm hx₁) hy),
    fun hy ↦ G.reachable_trans hx₁ (G.reachable_trans (G.reachable_symm hx₂) hy)⟩

private theorem realToComplexFinsupp_support {V : Type*} (φ : V → ℝ) :
    Function.support (fun v : V ↦ (φ v : ℂ)) = Function.support φ := by
  ext v
  simp

private def realToComplexFinsupp {V : Type*} (φ : V → ℝ)
    (hfin : (Function.support φ).Finite) : V →₀ ℂ :=
  have hfinC : (Function.support (fun v : V ↦ (φ v : ℂ))).Finite := by
    rw [realToComplexFinsupp_support φ]; exact hfin
  Finsupp.ofSupportFinite (fun v ↦ (φ v : ℂ)) hfinC

@[simp]
private theorem realToComplexFinsupp_apply {V : Type*} (φ : V → ℝ)
    (hfin : (Function.support φ).Finite) (v : V) :
    realToComplexFinsupp φ hfin v = (φ v : ℂ) := rfl

end Helpers

section Theorem41

variable {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

private theorem recurrence_implies_double_boundary_zero {ρ : W.Simplex}
    (hrec : ∀ C : Set (LinkVertex W ρ),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C)
    (ω : L2Form W) (hω : (ω : W.Simplex → ℂ) ∈ doubleBoundaryDom W δ) :
    boundary W δ (boundary W δ (ω : W.Simplex → ℂ)) ρ = 0 := by
  classical
  let G := linkGraph W ρ
  have : Countable (LinkVertex W ρ) := countable_linkVertex W ρ
  by_cases hemp : IsEmpty (LinkVertex W ρ)
  · rw [boundary_def]
    have hzero : ∀ τ : W.Simplex,
        (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * boundary W δ (ω : W.Simplex → ℂ) τ = 0 := by
      intro τ
      by_cases hf : IsFace ρ.1 τ.1
      · exact False.elim (hemp.false (cofaceToLinkVertex W ρ τ hf))
      · simp [δ.sign_eq_zero_of_not_isFace hf]
    simp [hzero]
  · rw [not_isEmpty_iff] at hemp
    let Comps := {C : Set (LinkVertex W ρ) // G.IsConnectedComponent C}
    have : Countable Comps := by
      let f : LinkVertex W ρ → Comps :=
        fun v ↦ ⟨{w | G.Reachable v w}, isConnectedComponent_of_mem G v⟩
      have hf_surj : Function.Surjective f := by
        rintro ⟨C, hC⟩
        have hC_copy := hC
        obtain ⟨r, _, hCeq⟩ := hC_copy
        exact ⟨r, Subtype.ext hCeq.symm⟩
      exact Function.Surjective.countable hf_surj
    obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat Comps
    let dec : ℕ → Option Comps := fun k ↦
      if h : ∃ c : Comps, enc c = k then some (Classical.choose h) else none
    have hdec_enc : ∀ c : Comps, dec (enc c) = some c := by
      intro c
      have hex : ∃ c' : Comps, enc c' = enc c := ⟨c, rfl⟩
      dsimp [dec]
      rw [dite_eq_left hex]
      exact congrArg some (henc_inj (Classical.choose_spec hex))
    have henc_of_dec : ∀ {k : ℕ} {c : Comps}, dec k = some c → enc c = k := by
      intro k c h
      dsimp [dec] at h
      split_ifs at h with hex
      cases h
      exact Classical.choose_spec hex
    have hex_seq : ∀ c : Comps, ∃ ψ : ℕ → (LinkVertex W ρ → ℝ),
        (∀ n, Function.support (ψ n) ⊆ c.1 ∧ (Function.support (ψ n)).Finite) ∧
        (∀ n v, 0 ≤ ψ n v ∧ ψ n v ≤ 1) ∧
        (∀ v, Tendsto (fun n ↦ ψ n v) atTop (𝓝 (c.1.indicator 1 v))) ∧
        Tendsto (fun n ↦ G.graphEnergy (fun v ↦ (ψ n v : ℂ))) atTop (𝓝 0) :=
      fun c ↦ G.exists_cutoff_seq_of_isRecurrentComponent c.2 (hrec c.1 c.2)
    choose ψ hψ_supp hψ_bound hψ_lim hψ_en using hex_seq
    have hex_idx : ∀ (k n : ℕ) (c : Comps), ∃ m : ℕ,
        n ≤ m ∧ G.graphEnergy (fun v ↦ (ψ c m v : ℂ)) ≤
          ENNReal.ofReal (1 / (((n + 1 : ℝ)) * (2 : ℝ) ^ (k + 1))) := by
      intro k n c
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (((n + 1 : ℝ)) * (2 : ℝ) ^ (k + 1))) := by
        rw [ENNReal.ofReal_pos]
        positivity
      obtain ⟨m, hm⟩ :=
        ((eventually_ge_atTop n).and ((hψ_en c).eventually (gt_mem_nhds hpos))).exists
      exact ⟨m, hm.1, hm.2.le⟩
    choose idx hidx_ge hidx_en using hex_idx
    let φk : ℕ → ℕ → LinkVertex W ρ → ℝ := fun n k v ↦
      match dec k with
      | some c => ψ c (idx k n c) v
      | none => 0
    have hφk_fin : ∀ n k, (Function.support (φk n k)).Finite := by
      intro n k
      cases hdec : dec k with
      | some c =>
        simpa [φk, hdec] using (hψ_supp c (idx k n c)).2
      | none =>
        have : Function.support (φk n k) = ∅ := by ext v; simp [φk, hdec]
        rw [this]; exact Set.finite_empty
    let φn : ℕ → LinkVertex W ρ → ℝ := fun n v ↦ ∑ k ∈ Finset.range (n + 1), φk n k v
    have hφn_fin : ∀ n, (Function.support (φn n)).Finite := by
      intro n
      have hsub : Function.support (φn n) ⊆
          ⋃ k ∈ Finset.range (n + 1), Function.support (φk n k) := by
        intro v hv
        simp only [φn, Function.mem_support, ne_eq] at hv
        by_contra hnot
        apply hv
        apply Finset.sum_eq_zero
        intro k hk
        by_contra hne
        exact hnot (Set.mem_biUnion hk hne)
      exact ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦ hφk_fin n k).subset hsub
    have hφn_bound : ∀ n v, 0 ≤ φn n v ∧ φn n v ≤ 1 := by
      intro n v
      refine ⟨Finset.sum_nonneg fun k _ ↦ ?_, ?_⟩
      · cases hdec : dec k with
        | some c => simp only [φk, hdec]; exact (hψ_bound c (idx k n c) v).1
        | none => simp [φk, hdec]
      · by_cases hex : ∃ k ∈ Finset.range (n + 1), φk n k v ≠ 0
        · obtain ⟨k₀, hk₀, hne₀⟩ := hex
          have hsum_eq : φn n v = φk n k₀ v := by
            dsimp [φn]
            rw [Finset.sum_eq_single k₀]
            · intro k hk hkne
              by_contra hnek
              cases hdec₀ : dec k₀ with
              | none => simp [φk, hdec₀] at hne₀
              | some c₀ =>
                cases hdec : dec k with
                | none => simp [φk, hdec] at hnek
                | some c =>
                  have hc_ne : c ≠ c₀ := fun heq ↦ hkne (by
                    rw [← henc_of_dec hdec, ← henc_of_dec hdec₀, heq])
                  have hdisj := isConnectedComponent_disjoint_of_ne G c.2 c₀.2
                    (fun h ↦ hc_ne (Subtype.ext h))
                  have hv_c : v ∈ c.1 := (hψ_supp c (idx k n c)).1 (by simpa [φk, hdec] using hnek)
                  have hv_c₀ : v ∈ c₀.1 :=
                    (hψ_supp c₀ (idx k₀ n c₀)).1 (by simpa [φk, hdec₀] using hne₀)
                  exact Set.disjoint_left.mp hdisj hv_c hv_c₀
            · intro hnot; exact absurd hk₀ hnot
          rw [hsum_eq]
          cases hdec₀ : dec k₀ with
          | some c₀ => simp only [φk, hdec₀]; exact (hψ_bound c₀ (idx k₀ n c₀) v).2
          | none => simp [φk, hdec₀]
        · push Not at hex
          have : φn n v = 0 := Finset.sum_eq_zero hex
          linarith
    have hφn_lim : ∀ v : LinkVertex W ρ, Tendsto (fun n ↦ φn n v) atTop (𝓝 1) := by
      intro v
      let c : Comps := ⟨{w | G.Reachable v w}, isConnectedComponent_of_mem G v⟩
      let k₀ : ℕ := enc c
      have hdec₀ : dec k₀ = some c := hdec_enc c
      have hev : ∀ n ≥ k₀, φn n v = ψ c (idx k₀ n c) v := by
        intro n hn
        have hk₀_mem : k₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        dsimp [φn]
        rw [Finset.sum_eq_single k₀]
        · simp [φk, hdec₀]
        · intro k _ hkne
          cases hdec : dec k with
          | none => simp [φk, hdec]
          | some c' =>
            have hc_ne : c' ≠ c := fun heq ↦ hkne (by
              rw [← henc_of_dec hdec, heq])
            have hdisj := isConnectedComponent_disjoint_of_ne G c'.2 c.2
              (fun h ↦ hc_ne (Subtype.ext h))
            by_contra hne
            have hv_c' : v ∈ c'.1 := (hψ_supp c' (idx k n c')).1 (by simpa [φk, hdec] using hne)
            have hv_c : v ∈ c.1 := G.reachable_refl v
            exact Set.disjoint_left.mp hdisj hv_c' hv_c
        · intro hnot; exact absurd hk₀_mem hnot
      have hsub_tendsto : Tendsto (fun n ↦ ψ c (idx k₀ n c) v) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m ↦ ψ c m v) atTop (𝓝 1) := by
          have hv_c : v ∈ c.1 := G.reachable_refl v
          simpa [Set.indicator_of_mem hv_c] using hψ_lim c v
        exact h1.comp (tendsto_atTop_mono (fun n ↦ hidx_ge k₀ n c) tendsto_id)
      exact hsub_tendsto.congr'
        (by filter_upwards [eventually_ge_atTop k₀] with n hn; exact (hev n hn).symm)
    have he_le : ∀ n : ℕ, G.graphEnergy (fun v ↦ (φn n v : ℂ)) ≤
        ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      intro n
      have hsplit : G.graphEnergy (fun v ↦ (φn n v : ℂ)) =
          ∑ k ∈ Finset.range (n + 1), G.graphEnergy (fun v ↦ (φk n k v : ℂ)) := by
        simp only [WeightedGraph.graphEnergy_def, ← Finset.mul_sum]
        congr 1
        rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
        refine tsum_congr fun p ↦ ?_
        by_cases hadj : G.Adj p.1 p.2
        · by_cases hex : ∃ k₀ ∈ Finset.range (n + 1), φk n k₀ p.1 ≠ 0 ∨ φk n k₀ p.2 ≠ 0
          · obtain ⟨k₀, hk₀, hne₀⟩ := hex
            have hall0 : ∀ k ∈ Finset.range (n + 1), k ≠ k₀ →
                φk n k p.1 = 0 ∧ φk n k p.2 = 0 := by
              intro k _ hkne
              have hreach : G.Reachable p.1 p.2 := Relation.ReflTransGen.single hadj
              have hsame_comp : ∀ u w, G.Reachable u w →
                  ∀ C, G.IsConnectedComponent C → (u ∈ C ↔ w ∈ C) := by
                intro u w huw C hC
                rcases hC with ⟨r, _, hCeq⟩
                rw [hCeq]
                exact ⟨fun hru ↦ G.reachable_trans hru huw,
                  fun hrw ↦ G.reachable_trans hrw (G.reachable_symm huw)⟩
              have hcomp_ne : ∀ {c c₀ : Comps}, dec k = some c → dec k₀ = some c₀ →
                  Disjoint c.1 c₀.1 := by
                intro c c₀ hdec hdec₀
                refine isConnectedComponent_disjoint_of_ne G c.2 c₀.2 fun heq ↦ ?_
                have heq' : c = c₀ := Subtype.ext heq
                exact hkne (by rw [← henc_of_dec hdec, ← henc_of_dec hdec₀, heq'])
              refine ⟨?_, ?_⟩
              · by_contra h1
                cases hdec₀ : dec k₀ with
                | none => simp [φk, hdec₀] at hne₀
                | some c₀ =>
                  cases hdec : dec k with
                  | none => simp [φk, hdec] at h1
                  | some c =>
                    have hp1_c : p.1 ∈ c.1 :=
                      (hψ_supp c (idx k n c)).1 (by simpa [φk, hdec] using h1)
                    have hp2_c : p.2 ∈ c.1 := (hsame_comp p.1 p.2 hreach c.1 c.2).mp hp1_c
                    have hdisj := hcomp_ne hdec hdec₀
                    rcases hne₀ with h01 | h02
                    · have hp1_c₀ : p.1 ∈ c₀.1 :=
                        (hψ_supp c₀ (idx k₀ n c₀)).1 (by simpa [φk, hdec₀] using h01)
                      exact Set.disjoint_left.mp hdisj hp1_c hp1_c₀
                    · have hp2_c₀ : p.2 ∈ c₀.1 :=
                        (hψ_supp c₀ (idx k₀ n c₀)).1 (by simpa [φk, hdec₀] using h02)
                      exact Set.disjoint_left.mp hdisj hp2_c hp2_c₀
              · by_contra h2
                cases hdec₀ : dec k₀ with
                | none => simp [φk, hdec₀] at hne₀
                | some c₀ =>
                  cases hdec : dec k with
                  | none => simp [φk, hdec] at h2
                  | some c =>
                    have hp2_c : p.2 ∈ c.1 :=
                      (hψ_supp c (idx k n c)).1 (by simpa [φk, hdec] using h2)
                    have hp1_c : p.1 ∈ c.1 := (hsame_comp p.1 p.2 hreach c.1 c.2).mpr hp2_c
                    have hdisj := hcomp_ne hdec hdec₀
                    rcases hne₀ with h01 | h02
                    · have hp1_c₀ : p.1 ∈ c₀.1 :=
                        (hψ_supp c₀ (idx k₀ n c₀)).1 (by simpa [φk, hdec₀] using h01)
                      exact Set.disjoint_left.mp hdisj hp1_c hp1_c₀
                    · have hp2_c₀ : p.2 ∈ c₀.1 :=
                        (hψ_supp c₀ (idx k₀ n c₀)).1 (by simpa [φk, hdec₀] using h02)
                      exact Set.disjoint_left.mp hdisj hp2_c hp2_c₀
            have hφ1 : φn n p.1 = φk n k₀ p.1 := by
              dsimp [φn]; rw [Finset.sum_eq_single k₀]
              · intro k hk hkne; exact (hall0 k hk hkne).1
              · intro hnot; exact absurd hk₀ hnot
            have hφ2 : φn n p.2 = φk n k₀ p.2 := by
              dsimp [φn]; rw [Finset.sum_eq_single k₀]
              · intro k hk hkne; exact (hall0 k hk hkne).2
              · intro hnot; exact absurd hk₀ hnot
            rw [Finset.sum_eq_single k₀]
            · simp [hφ1, hφ2]
            · intro k hk hkne
              obtain ⟨h1, h2⟩ := hall0 k hk hkne
              simp [h1, h2]
            · intro hnot; exact absurd hk₀ hnot
          · push Not at hex
            have hφ1 : φn n p.1 = 0 := Finset.sum_eq_zero fun k hk ↦ (hex k hk).1
            have hφ2 : φn n p.2 = 0 := Finset.sum_eq_zero fun k hk ↦ (hex k hk).2
            rw [hφ1, hφ2]
            simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, mul_zero, ENNReal.ofReal_zero]
            symm
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            obtain ⟨h1, h2⟩ := hex k hk
            simp [h1, h2]
        · have hb0 : G.b p.1 p.2 = 0 :=
            le_antisymm (not_lt.mp hadj) (G.b_nonneg p.1 p.2)
          simp [hb0]
      rw [hsplit]
      calc
        ∑ k ∈ Finset.range (n + 1), G.graphEnergy (fun v ↦ (φk n k v : ℂ))
          ≤ ∑ k ∈ Finset.range (n + 1),
              ENNReal.ofReal (1 / (((n + 1 : ℝ)) * (2 : ℝ) ^ (k + 1))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            cases hdec : dec k with
            | some c =>
              simp only [φk, hdec]
              exact hidx_en k n c
            | none =>
              have he0 : G.graphEnergy (fun v ↦ (φk n k v : ℂ)) = 0 := by
                rw [WeightedGraph.graphEnergy_def]
                have : ∀ p : LinkVertex W ρ × LinkVertex W ρ,
                    ENNReal.ofReal (G.b p.1 p.2 *
                      ‖(φk n k p.1 : ℂ) - (φk n k p.2 : ℂ)‖ ^ 2) = 0 := by
                  intro p; simp [φk, hdec]
                simp [this]
              rw [he0]; exact bot_le
        _ = ENNReal.ofReal
              (∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℝ)) * (2 : ℝ) ^ (k + 1))) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
        _ ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hfactor :
                (∑ k ∈ Finset.range (n + 1), 1 / (((n + 1 : ℝ)) * (2 : ℝ) ^ (k + 1))) =
                (1 / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), ((1 / 2 : ℝ) ^ (k + 1)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              field_simp
              rw [← mul_pow]
              norm_num
            rw [hfactor]
            have hgeom : (∑ k ∈ Finset.range (n + 1), ((1 / 2 : ℝ) ^ (k + 1))) ≤ 1 := by
              have hshift : (∑ k ∈ Finset.range (n + 1), ((1 / 2 : ℝ) ^ (k + 1))) =
                  (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), ((1 / 2 : ℝ) ^ k) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
              rw [hshift, geom_sum_eq (by norm_num)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
              norm_num
              linarith
            nlinarith [show (0 : ℝ) ≤ 1 / (n + 1 : ℝ) by positivity]
    have hφn_en : Tendsto (fun n ↦ G.graphEnergy (fun v ↦ (φn n v : ℂ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun _ ↦ by simp) he_le
    let Φ : ℕ → LinkVertex W ρ →₀ ℂ := fun n ↦ realToComplexFinsupp (φn n) (hφn_fin n)
    have hloc_a := localization_lemma_a W δ ρ hω.2
    have hlim1 : Tendsto
        (fun n ↦ ∑' v : LinkVertex W ρ,
          ((G.m v : ℂ) * piDown W δ ρ (boundary W δ (ω : W.Simplex → ℂ)) v) * Φ n v)
        atTop (𝓝 ((W.weight ρ.1 : ℂ) * boundary W δ (boundary W δ (ω : W.Simplex → ℂ)) ρ)) := by
      rw [hloc_a.2]
      refine tendsto_tsum_of_dominated_convergence hloc_a.1
        (fun v ↦ ?_) (Eventually.of_forall fun n v ↦ ?_)
      · have h1 : Tendsto (fun n ↦ (Φ n v : ℂ)) atTop (𝓝 1) := by
          simpa [Φ, Function.comp_def] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp (hφn_lim v)
        simpa using h1.const_mul
          ((G.m v : ℂ) * piDown W δ ρ (boundary W δ (ω : W.Simplex → ℂ)) v)
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (G.m_pos v).le]
        have hΦv : ‖(Φ n v : ℂ)‖ ≤ 1 := by
          have hval : (Φ n v : ℂ) = (φn n v : ℂ) := rfl
          rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφn_bound n v).1]
          exact (hφn_bound n v).2
        calc
          G.m v * ‖piDown W δ ρ (boundary W δ (ω : W.Simplex → ℂ)) v‖ * ‖(Φ n v : ℂ)‖
            ≤ G.m v * ‖piDown W δ ρ (boundary W δ (ω : W.Simplex → ℂ)) v‖ * 1 :=
              mul_le_mul_of_nonneg_left hΦv
                (mul_nonneg (G.m_pos v).le (norm_nonneg _))
          _ = G.m v * ‖piDown W δ ρ (boundary W δ (ω : W.Simplex → ℂ)) v‖ := mul_one _
    have hlim2 : Tendsto
        (fun n ↦ ∑' v : LinkVertex W ρ,
          ((G.m v : ℂ) * piDown W δ ρ (boundary W δ (ω : W.Simplex → ℂ)) v) * Φ n v)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ n : ℕ,
          ‖∑' v : LinkVertex W ρ,
            ((G.m v : ℂ) * piDown W δ ρ (boundary W δ (ω : W.Simplex → ℂ)) v) * Φ n v‖ ≤
          ‖ω‖ * Real.sqrt ((G.graphEnergy (fun v ↦ (φn n v : ℂ))).toReal) := by
        intro n
        rw [sum_link_piDown_mul_eq_sum_piUp W δ ρ (boundary W δ (ω : W.Simplex → ℂ)) (Φ n)]
        have hstokes := stokes_theorem W δ hω.1 (piUpFinsupp W δ ρ (Φ n))
        let Ψn : L2Form W := deltaN W δ ⟨finsuppToL2 W (piUpFinsupp W δ ρ (Φ n)),
          finsupp_mem_domPlusN W δ (piUpFinsupp W δ ρ (Φ n))⟩
        have hΨn_fn : (Ψn : W.Simplex → ℂ) =
            δ.toLinearMap (piUpFinsupp W δ ρ (Φ n) : W.Simplex → ℂ) := by
          ext τ
          have hs := (energyPlus_lt_top_iff W δ _).mp
            (finsupp_mem_domPlusN W δ (piUpFinsupp W δ ρ (Φ n)))
          change toL2Form W (δ.toLinearMap ((finsuppToL2 W (piUpFinsupp W δ ρ (Φ n)) :
            L2Form W) : W.Simplex → ℂ)) hs τ = _
          rw [toL2Form_apply]
          have hfn2 : ((finsuppToL2 W (piUpFinsupp W δ ρ (Φ n)) : L2Form W) :
              W.Simplex → ℂ) = (piUpFinsupp W δ ρ (Φ n) : W.Simplex → ℂ) :=
            funext (finsuppToL2_apply W _)
          rw [hfn2]
        have hstokes' : (∑' τ : W.Simplex,
            (W.weight τ.1 : ℂ) * boundary W δ (ω : W.Simplex → ℂ) τ * piUp W δ ρ (Φ n) τ) =
            ∑' τ : W.Simplex,
              (W.weight τ.1 : ℂ) * (ω : W.Simplex → ℂ) τ * (Ψn : W.Simplex → ℂ) τ := by
          rw [hΨn_fn]
          exact hstokes
        rw [hstokes']
        refine (norm_tsum_weight_mul_l2_le W ω Ψn).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ω)
        have hΦ_lt : G.graphEnergy (Φ n : LinkVertex W ρ → ℂ) < ⊤ := by
          have hfn : (Φ n : LinkVertex W ρ → ℂ) = fun v ↦ (φn n v : ℂ) := by
            ext v; simp [Φ]
          rw [hfn]
          exact lt_of_le_of_lt (he_le n) ENNReal.ofReal_lt_top
        have hΦ_mem : (Φ n : LinkVertex W ρ → ℂ) ∈ G.finiteEnergySpace := by
          rw [WeightedGraph.mem_finiteEnergySpace_iff]
          rw [WeightedGraph.graphEnergy_def, ENNReal.mul_lt_top_iff] at hΦ_lt
          have hts : (∑' p : LinkVertex W ρ × LinkVertex W ρ,
              ENNReal.ofReal (G.b p.1 p.2 *
                ‖(Φ n : LinkVertex W ρ → ℂ) p.1 - (Φ n : LinkVertex W ρ → ℂ) p.2‖ ^ 2)) < ⊤ :=
            hΦ_lt.elim (fun h ↦ h.2)
              (fun h ↦ h.elim (fun h1 ↦ absurd h1 (by simp)) (fun h2 ↦ h2 ▸ ENNReal.zero_lt_top))
          exact (tsum_ofReal_lt_top_iff_summable
            (fun p ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))).mp hts
        have hloc_c := localization_lemma_c W δ ρ hΦ_mem
        have hen_eq : G.graphEnergy (Φ n : LinkVertex W ρ → ℂ) =
            ENNReal.ofReal (‖Ψn‖ ^ 2) := by
          rw [hloc_c.2]
          have hpi : piUp W δ ρ (Φ n : LinkVertex W ρ → ℂ) =
              (piUpFinsupp W δ ρ (Φ n) : W.Simplex → ℂ) := rfl
          rw [hpi, energyPlus_finsupp_eq_l2NormSq W δ]
        have hfn_phi : (Φ n : LinkVertex W ρ → ℂ) = fun v ↦ (φn n v : ℂ) := by
          ext v; simp [Φ]
        rw [hfn_phi] at hen_eq
        have htoReal := congrArg ENNReal.toReal hen_eq
        rw [ENNReal.toReal_ofReal (sq_nonneg _)] at htoReal
        rw [← Real.sqrt_sq (norm_nonneg Ψn), ← htoReal]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          have h1 : Tendsto (fun n ↦ (G.graphEnergy (fun v ↦ (φn n v : ℂ))).toReal)
              atTop (𝓝 0) := by
            simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hφn_en
          have h2 : Tendsto
              (fun n ↦ ‖ω‖ * Real.sqrt ((G.graphEnergy (fun v ↦ (φn n v : ℂ))).toReal))
              atTop (𝓝 0) := by
            simpa using h1.sqrt.const_mul ‖ω‖
          exact h2)
        (fun _ ↦ norm_nonneg _) hbound
    have heq0 : (W.weight ρ.1 : ℂ) * boundary W δ (boundary W δ (ω : W.Simplex → ℂ)) ρ = 0 :=
      tendsto_nhds_unique hlim1 hlim2
    exact (mul_eq_zero.mp heq0).resolve_left (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ))

private theorem monopole_witness_of_transient_link {ρ : W.Simplex}
    {C : Set (LinkVertex W ρ)} (hC : (linkGraph W ρ).IsConnectedComponent C)
    (htrans : ¬ (linkGraph W ρ).IsRecurrentComponent C) :
    ∃ (v₀ : LinkVertex W ρ) (u : LinkVertex W ρ → ℂ),
      u ∈ (linkGraph W ρ).finiteEnergySpace ∧
      (∀ v : LinkVertex W ρ, (linkGraph W ρ).formalLaplacian u v =
        by classical exact if v = v₀ then 1 else 0) ∧
      (δ.toLinearMap (piUp W δ ρ u)) ∈ doubleBoundaryDom W δ ∧
      boundary W δ (boundary W δ (δ.toLinearMap (piUp W δ ρ u))) ρ ≠ 0 := by
  classical
  let G := linkGraph W ρ
  obtain ⟨v₀, _, u_real, hu_mem_r, hLu_r⟩ :=
    G.exists_monopole_of_not_isRecurrentComponent hC htrans
  let u : LinkVertex W ρ → ℂ := fun v ↦ (u_real v : ℂ)
  have hu_mem : u ∈ G.finiteEnergySpace := by
    rw [WeightedGraph.mem_finiteEnergySpace_iff] at hu_mem_r ⊢
    refine hu_mem_r.congr fun p ↦ ?_
    rfl
  have hLu : ∀ v : LinkVertex W ρ, G.formalLaplacian u v = if v = v₀ then 1 else 0 :=
    fun v ↦ hLu_r v
  have hLu_l1 : Summable (fun v : LinkVertex W ρ ↦ G.m v * ‖G.formalLaplacian u v‖) := by
    refine summable_of_ne_finset_zero (s := {v₀}) fun v hv ↦ ?_
    rw [Finset.mem_singleton] at hv
    simp [hLu v, hv]
  have hloc_c := localization_lemma_c W δ ρ hu_mem
  have hloc_e := localization_lemma_e W δ ρ hu_mem hLu_l1
  have hω_bd : δ.toLinearMap (piUp W δ ρ u) ∈ boundaryDom W := by
    intro ρ'
    refine (l2Form_mem_boundaryDom W
      (toL2Form W (δ.toLinearMap (piUp W δ ρ u)) hloc_c.1) ρ').congr fun τ ↦ ?_
    simp [toL2Form_apply]
  refine ⟨v₀, u, hu_mem, hLu, ⟨hω_bd, hloc_e⟩, ?_⟩
  have hloc_a := localization_lemma_a W δ ρ hloc_e
  have hsum_eq : (∑' v : LinkVertex W ρ,
      (G.m v : ℂ) * piDown W δ ρ (boundary W δ (δ.toLinearMap (piUp W δ ρ u))) v) =
      (G.m v₀ : ℂ) := by
    rw [tsum_eq_single v₀]
    · have hf := isFace_linkSimplex W ρ v₀
      rw [piDown_apply, ← localization_lemma_d W δ ρ hu_mem hf, piUp_linkSimplex, hLu v₀,
        ite_eq_left rfl, one_mul]
      have hsq : (δ.sign ρ (linkSimplex W ρ v₀) : ℂ) * (δ.sign ρ (linkSimplex W ρ v₀) : ℂ) = 1 := by
        have h1 : δ.sign ρ (linkSimplex W ρ v₀) * δ.sign ρ (linkSimplex W ρ v₀) = 1 := by
          linarith [sq (δ.sign ρ (linkSimplex W ρ v₀)), δ.sign_sq_of_isFace hf]
        exact_mod_cast h1
      calc
        (G.m v₀ : ℂ) * ((δ.sign ρ (linkSimplex W ρ v₀) : ℂ) *
            (δ.sign ρ (linkSimplex W ρ v₀) : ℂ)) = (G.m v₀ : ℂ) * 1 := by rw [hsq]
        _ = (G.m v₀ : ℂ) := mul_one _
    · intro v hv
      have hf := isFace_linkSimplex W ρ v
      rw [piDown_apply, ← localization_lemma_d W δ ρ hu_mem hf, piUp_linkSimplex, hLu v,
        ite_eq_right hv]
      simp
  intro hb0
  have hlhs0 : (W.weight ρ.1 : ℂ) *
      boundary W δ (boundary W δ (δ.toLinearMap (piUp W δ ρ u))) ρ = 0 := by
    rw [hb0, mul_zero]
  rw [hloc_a.2, hsum_eq] at hlhs0
  exact Complex.ofReal_ne_zero.mpr (G.m_ne_zero v₀) hlhs0

/-- **Theorem 4.1**: Let `ρ ∈ Σ` be an active simplex. Then
`∂∂ω(ρ) = 0` for all `ω ∈ D(∂∂) ∩ ℓ²` if and only if all connected components of the link
graph `b_ρ` over `lk(ρ)` are recurrent. -/
theorem boundary_double_eq_zero_iff_link_recurrent (ρ : W.Simplex) :
    (∀ ω : L2Form W, (ω : W.Simplex → ℂ) ∈ doubleBoundaryDom W δ →
      boundary W δ (boundary W δ (ω : W.Simplex → ℂ)) ρ = 0) ↔
    (∀ C : Set (LinkVertex W ρ),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C) := by
  constructor
  · intro hall C hC
    by_contra htrans
    obtain ⟨_, u, hu_mem, _, hdd, hne⟩ := monopole_witness_of_transient_link W δ hC htrans
    have hl2 : Summable (fun σ : W.Simplex ↦
        W.weight σ.1 * ‖δ.toLinearMap (piUp W δ ρ u) σ‖ ^ 2) :=
      (localization_lemma_c W δ ρ hu_mem).1
    let ω : L2Form W := toL2Form W (δ.toLinearMap (piUp W δ ρ u)) hl2
    have hω_fn : (ω : W.Simplex → ℂ) = δ.toLinearMap (piUp W δ ρ u) :=
      funext (toL2Form_apply W _ hl2)
    have hω_dd : (ω : W.Simplex → ℂ) ∈ doubleBoundaryDom W δ := by
      rw [hω_fn]; exact hdd
    have h0 := hall ω hω_dd
    rw [hω_fn] at h0
    exact hne h0
  · intro hrec ω hω
    exact recurrence_implies_double_boundary_zero W δ hrec ω hω

end Theorem41

section BalancedAndTheorem42

variable {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

/-- Local balancedness (Section 4 of Bartmann–Keller): for every active simplex `ρ ∈ Σ`, the
ratios `m(vv'ρ) / m(vv'ρ \ {w})` for `v ≠ v'` in `lk(ρ)` with `vv'ρ ∈ Σ` and `w ∈ ρ` are
uniformly bounded. -/
def IsLocallyBalanced : Prop :=
  ∀ ρ : W.Simplex, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (v v' : LinkVertex W ρ) (w : X),
      v ≠ v' →
      insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight →
      w ∈ ρ.1 →
      W.weight (insert v.1 (insert v'.1 ρ.1)) /
        W.weight ((insert v.1 (insert v'.1 ρ.1)).erase w) ≤ C

/-- Global balancedness (`[BK]`): the coface-to-face weight ratios `m(σ) / m(τ)` for all `τ ≺ σ`
in `Σ` are uniformly bounded. -/
def IsBalanced : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ τ σ : W.Simplex, IsFace τ.1 σ.1 → W.weight σ.1 / W.weight τ.1 ≤ C

/-- Global balancedness implies local balancedness (Section 4 of Bartmann–Keller). -/
theorem IsBalanced.isLocallyBalanced (hbal : IsBalanced W) : IsLocallyBalanced W := by
  obtain ⟨C, hC0, hC⟩ := hbal
  intro ρ
  refine ⟨C, hC0, fun v v' w _ hmem hw ↦ ?_⟩
  let σ : W.Simplex := ⟨insert v.1 (insert v'.1 ρ.1), hmem⟩
  have hw_σ : w ∈ σ.1 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
  have hτ_ne : (σ.1.erase w).Nonempty := by
    refine ⟨v.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
    intro hvw
    exact v.2.1 (hvw ▸ hw)
  let τ : W.Simplex := ⟨σ.1.erase w,
    nonempty_subset_mem_activeSimplices hmem (Finset.erase_subset w σ.1) hτ_ne⟩
  have hface : IsFace τ.1 σ.1 := by
    refine isFace_iff_exists_insert.mpr ⟨w, Finset.notMem_erase w σ.1, ?_⟩
    exact (Finset.insert_erase hw_σ).symm
  exact hC τ σ hface

private theorem coboundary_piUp_support_diamond (ρ : W.Simplex) (u : LinkVertex W ρ → ℂ)
    (σ : W.Simplex) (hnot : ¬ (ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2)) :
    δ.toLinearMap (piUp W δ ρ u) σ = 0 := by
  classical
  rw [δ.apply_eq_tsum]
  have hzero : ∀ τ : W.Simplex, (δ.sign τ σ : ℂ) * piUp W δ ρ u τ = 0 := by
    intro τ
    by_cases hf1 : IsFace τ.1 σ.1
    · by_cases hf2 : IsFace ρ.1 τ.1
      · exfalso
        apply hnot
        exact ⟨hf2.1.trans hf1.1, by have := hf1.2; have := hf2.2; omega⟩
      · simp [piUp_of_not_isFace W δ ρ u hf2]
    · simp [δ.sign_eq_zero_of_not_isFace hf1]
  simp [hzero]

private theorem monopole_boundary_in_domMinusN_of_locallyBalanced
    (hlb : IsLocallyBalanced W) {ρ : W.Simplex}
    {C : Set (LinkVertex W ρ)} (hC : (linkGraph W ρ).IsConnectedComponent C)
    (htrans : ¬ (linkGraph W ρ).IsRecurrentComponent C) :
    ∃ f : domMinusN W δ,
      boundary W δ ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ) ≠ 0 := by
  classical
  obtain ⟨v₀, u, hu_mem, hLu, hdd, hne⟩ := monopole_witness_of_transient_link W δ hC htrans
  let ω_fn : W.Simplex → ℂ := δ.toLinearMap (piUp W δ ρ u)
  have hω_l2 : Summable (fun σ : W.Simplex ↦ W.weight σ.1 * ‖ω_fn σ‖ ^ 2) :=
    (localization_lemma_c W δ ρ hu_mem).1
  obtain ⟨C_ρ, hC_ρ0, hC_ρ⟩ := hlb ρ
  have hbω_l2 : Summable (fun τ : W.Simplex ↦ W.weight τ.1 * ‖boundary W δ ω_fn τ‖ ^ 2) := by
    have hpart1 : Summable (fun τ : W.Simplex ↦
        if IsFace ρ.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω_fn τ‖ ^ 2 else 0) := by
      refine summable_of_ne_finset_zero (s := {linkSimplex W ρ v₀}) fun τ hτ ↦ ?_
      rw [Finset.mem_singleton] at hτ
      split_ifs with hf
      · dsimp only [ω_fn]
        rw [← localization_lemma_d W δ ρ hu_mem hf]
        have hnot_v₀ : cofaceToLinkVertex W ρ τ hf ≠ v₀ := fun heq ↦ hτ (by
          rw [← heq, linkSimplex_cofaceToLinkVertex])
        have hpi0 : piUp W δ ρ ((linkGraph W ρ).formalLaplacian u) τ = 0 := by
          rw [piUp_apply, dite_eq_left hf, hLu, ite_eq_right hnot_v₀]
          simp
        rw [hpi0]
        simp
      · rfl
    let T : Set W.Simplex := {τ : W.Simplex | ¬ IsFace ρ.1 τ.1 ∧
      ∃ σ : W.Simplex, IsFace τ.1 σ.1 ∧ ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2}
    have hpart2_vanish : ∀ τ : W.Simplex, τ ∉ T →
        (if ¬ IsFace ρ.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω_fn τ‖ ^ 2 else 0) = 0 := by
      intro τ hτ
      by_cases hf : IsFace ρ.1 τ.1
      · simp [hf]
      · rw [ite_eq_left hf]
        have hno_σ : ¬ ∃ σ : W.Simplex, IsFace τ.1 σ.1 ∧ ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2 :=
          fun hex ↦ hτ ⟨hf, hex⟩
        have hb0 : boundary W δ ω_fn τ = 0 := by
          rw [boundary_def]
          have hzero : ∀ σ : W.Simplex, (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω_fn σ = 0 := by
            intro σ
            by_cases hf_τσ : IsFace τ.1 σ.1
            · have hnot_d : ¬ (ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2) :=
                fun hd ↦ hno_σ ⟨σ, hf_τσ, hd.1, hd.2⟩
              simp [ω_fn, coboundary_piUp_support_diamond W δ ρ u σ hnot_d]
            · simp [δ.sign_eq_zero_of_not_isFace hf_τσ]
          simp [hzero]
        simp [hb0]
    have hT_props : ∀ τ : T, ∃ (w : ρ.1) (σ : W.Simplex),
        IsFace τ.1.1 σ.1 ∧ ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2 ∧
        τ.1.1 = σ.1.erase w.1 ∧
        W.weight τ.1.1 * ‖boundary W δ ω_fn τ.1‖ ^ 2 ≤
          C_ρ * (W.weight σ.1 * ‖ω_fn σ‖ ^ 2) := by
      rintro ⟨τ, hnot_f, σ, hf_τσ, hρσ, hcardσ⟩
      have hρ_not_sub : ¬ ρ.1 ⊆ τ.1 := fun hsub ↦
        hnot_f ⟨hsub, by have := hf_τσ.2; omega⟩
      obtain ⟨w, hwρ, hwτ⟩ := Finset.not_subset.mp hρ_not_sub
      have hwσ : w ∈ σ.1 := hρσ hwρ
      have hτ_eq_erase : τ.1 = σ.1.erase w := by
        refine Finset.eq_of_subset_of_card_le
          (Finset.subset_erase.mpr ⟨hf_τσ.1, hwτ⟩) ?_
        rw [Finset.card_erase_of_mem hwσ, hf_τσ.2]
        omega
      have huniq_σ : ∀ σ' : W.Simplex,
          IsFace τ.1 σ'.1 → ρ.1 ⊆ σ'.1 → σ'.1.card = ρ.1.card + 2 → σ' = σ := by
        intro σ' hf_τσ' hρσ' _
        have hunion_sub : ρ.1 ∪ τ.1 ⊆ σ'.1 := Finset.union_subset hρσ' hf_τσ'.1
        have hunion_sub0 : ρ.1 ∪ τ.1 ⊆ σ.1 := Finset.union_subset hρσ hf_τσ.1
        have hlt_card : τ.1.card < (ρ.1 ∪ τ.1).card := by
          refine Finset.card_lt_card ⟨Finset.subset_union_right, fun hsub ↦ hwτ ?_⟩
          exact hsub (Finset.mem_union_left _ hwρ)
        have heq1 : ρ.1 ∪ τ.1 = σ'.1 :=
          Finset.eq_of_subset_of_card_le hunion_sub (by have := hf_τσ'.2; omega)
        have heq2 : ρ.1 ∪ τ.1 = σ.1 :=
          Finset.eq_of_subset_of_card_le hunion_sub0 (by have := hf_τσ.2; omega)
        exact Subtype.ext (heq1.symm.trans heq2)
      have hb_eq : boundary W δ ω_fn τ =
          ((W.weight τ.1 : ℂ))⁻¹ * ((W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω_fn σ) := by
        rw [boundary_def]
        congr 1
        rw [tsum_eq_single σ]
        intro σ' hσ'
        by_cases hf_τσ' : IsFace τ.1 σ'.1
        · have hnot_d : ¬ (ρ.1 ⊆ σ'.1 ∧ σ'.1.card = ρ.1.card + 2) :=
            fun hd ↦ hσ' (huniq_σ σ' hf_τσ' hd.1 hd.2)
          simp [ω_fn, coboundary_piUp_support_diamond W δ ρ u σ' hnot_d]
        · simp [δ.sign_eq_zero_of_not_isFace hf_τσ']
      have hsign_norm : ‖(δ.sign τ σ : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sign_of_isFace' W δ hf_τσ]
      have hnorm_b : ‖boundary W δ ω_fn τ‖ =
          (W.weight τ.1)⁻¹ * (W.weight σ.1 * ‖ω_fn σ‖) := by
        rw [hb_eq, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (W.weight_pos_simplex τ),
          abs_of_pos (W.weight_pos_simplex σ), hsign_norm, mul_one]
      have hsd_card : (σ.1 \ ρ.1).card = 2 := by
        rw [Finset.card_sdiff_of_subset hρσ, hcardσ]; omega
      obtain ⟨x₁, x₂, hx₁₂, hsd⟩ := Finset.card_eq_two.mp hsd_card
      have hx₁_mem : x₁ ∈ σ.1 \ ρ.1 := by rw [hsd]; simp
      have hx₂_mem : x₂ ∈ σ.1 \ ρ.1 := by rw [hsd]; simp
      have hx₁_σ : x₁ ∈ σ.1 := (Finset.mem_sdiff.mp hx₁_mem).1
      have hx₁_not : x₁ ∉ ρ.1 := (Finset.mem_sdiff.mp hx₁_mem).2
      have hx₂_σ : x₂ ∈ σ.1 := (Finset.mem_sdiff.mp hx₂_mem).1
      have hx₂_not : x₂ ∉ ρ.1 := (Finset.mem_sdiff.mp hx₂_mem).2
      have hx₁ρ : insert x₁ ρ.1 ∈ activeSimplices K W.weight :=
        nonempty_subset_mem_activeSimplices σ.2
          (Finset.insert_subset hx₁_σ hρσ) (Finset.insert_nonempty _ _)
      have hx₂ρ : insert x₂ ρ.1 ∈ activeSimplices K W.weight :=
        nonempty_subset_mem_activeSimplices σ.2
          (Finset.insert_subset hx₂_σ hρσ) (Finset.insert_nonempty _ _)
      let v₁ : LinkVertex W ρ := ⟨x₁, hx₁_not, hx₁ρ⟩
      let v₂ : LinkVertex W ρ := ⟨x₂, hx₂_not, hx₂ρ⟩
      have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hx₁₂ (congrArg LinkVertex.val h)
      have hσ_eq : insert v₁.1 (insert v₂.1 ρ.1) = σ.1 := by
        ext z
        simp only [v₁, v₂, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl | hz)
          · exact hx₁_σ
          · exact hx₂_σ
          · exact hρσ hz
        · intro hz
          by_cases hzr : z ∈ ρ.1
          · exact Or.inr (Or.inr hzr)
          · have : z ∈ ({x₁, x₂} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hz, hzr⟩
            rcases Finset.mem_insert.mp this with rfl | hz'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp hz'))
      have hratio : W.weight σ.1 / W.weight τ.1 ≤ C_ρ := by
        have hmem_ins : insert v₁.1 (insert v₂.1 ρ.1) ∈ activeSimplices K W.weight :=
          hσ_eq ▸ σ.2
        have hb := hC_ρ v₁ v₂ w hv₁₂ hmem_ins hwρ
        rwa [hσ_eq, ← hτ_eq_erase] at hb
      refine ⟨⟨w, hwρ⟩, σ, hf_τσ, hρσ, hcardσ, hτ_eq_erase, ?_⟩
      have hwτ_pos := W.weight_pos_simplex τ
      have hwσ_pos := W.weight_pos_simplex σ
      calc
        W.weight τ.1 * ‖boundary W δ ω_fn τ‖ ^ 2
          = W.weight τ.1 * ((W.weight τ.1)⁻¹ * (W.weight σ.1 * ‖ω_fn σ‖)) ^ 2 := by
              rw [hnorm_b]
        _ = (W.weight σ.1 / W.weight τ.1) * (W.weight σ.1 * ‖ω_fn σ‖ ^ 2) := by
              field_simp [hwτ_pos.ne']
        _ ≤ C_ρ * (W.weight σ.1 * ‖ω_fn σ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hratio
                (mul_nonneg hwσ_pos.le (sq_nonneg _))
    choose wT σT hfT hρT hcardT heraseT hleT using hT_props
    let g : T → ρ.1 × W.Simplex := fun τ ↦ (wT τ, σT τ)
    have hg_inj : Function.Injective g := by
      intro τ₁ τ₂ h
      have hw_eq : (wT τ₁).1 = (wT τ₂).1 := congrArg (fun p ↦ p.1.1) h
      have hσ_eq : (σT τ₁).1 = (σT τ₂).1 := congrArg (fun p ↦ p.2.1) h
      have hset : τ₁.1.1 = τ₂.1.1 := by
        rw [heraseT τ₁, heraseT τ₂, hw_eq, hσ_eq]
      exact Subtype.ext (Subtype.ext hset)
    have hprod_sum : Summable (fun p : ρ.1 × W.Simplex ↦
        C_ρ * (W.weight p.2.1 * ‖ω_fn p.2‖ ^ 2)) := by
      rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg hC_ρ0
        (mul_nonneg (W.weight_pos_simplex p.2).le (sq_nonneg _)))]
      refine ⟨fun _ ↦ hω_l2.mul_left C_ρ, ?_⟩
      exact summable_of_ne_finset_zero (s := Finset.univ) fun x hx ↦ absurd (Finset.mem_univ x) hx
    have hT_sum : Summable (fun τ : T ↦ W.weight τ.1.1 * ‖boundary W δ ω_fn τ.1‖ ^ 2) :=
      Summable.of_nonneg_of_le
        (fun τ ↦ mul_nonneg (W.weight_pos_simplex τ.1).le (sq_nonneg _))
        hleT (hprod_sum.comp_injective hg_inj)
    have hpart2 : Summable (fun τ : W.Simplex ↦
        if ¬ IsFace ρ.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω_fn τ‖ ^ 2 else 0) := by
      have hind : (fun τ : W.Simplex ↦
          if ¬ IsFace ρ.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω_fn τ‖ ^ 2 else 0) =
        T.indicator (fun τ ↦ W.weight τ.1 * ‖boundary W δ ω_fn τ‖ ^ 2) := by
        ext τ
        by_cases hτ : τ ∈ T
        · rw [Set.indicator_of_mem hτ, ite_eq_left hτ.1]
        · rw [Set.indicator_of_notMem hτ, hpart2_vanish τ hτ]
      rw [hind, ← summable_subtype_iff_indicator (s := T)]
      exact hT_sum
    refine (hpart1.add hpart2).congr fun τ ↦ ?_
    by_cases hf : IsFace ρ.1 τ.1 <;> simp [hf]
  let ω : L2Form W := toL2Form W ω_fn hω_l2
  have hω_eq : (ω : W.Simplex → ℂ) = ω_fn := funext (toL2Form_apply W ω_fn hω_l2)
  have hω_dom : ω ∈ domMinusN W δ := by
    change energyMinus W δ (ω : W.Simplex → ℂ) < ⊤
    rw [energyMinus_lt_top_iff, hω_eq]
    exact hbω_l2
  refine ⟨⟨ω, hω_dom⟩, fun hzero ↦ hne ?_⟩
  have hrho0 : boundary W δ ((boundaryN W δ ⟨ω, hω_dom⟩ : L2Form W) : W.Simplex → ℂ) ρ = 0 :=
    congrFun hzero ρ
  have hb_eq : ((boundaryN W δ ⟨ω, hω_dom⟩ : L2Form W) : W.Simplex → ℂ) = boundary W δ ω_fn := by
    ext τ
    have hs := (energyMinus_lt_top_iff W δ (ω : W.Simplex → ℂ)).mp hω_dom
    change toL2Form W (boundary W δ (ω : W.Simplex → ℂ)) hs τ = boundary W δ ω_fn τ
    rw [toL2Form_apply, hω_eq]
  rw [hb_eq] at hrho0
  exact hrho0

/-- **Theorem 4.2**: Assume `(Σ, m)` is locally balanced. Then `∂ ∂_N = 0` on `D(∂_N)` if and only
if for every active simplex `ρ ∈ Σ`, all connected components of the link graph `b_ρ` over `lk(ρ)`
are recurrent. -/
theorem boundary_boundaryN_eq_zero_iff_link_recurrent (hlb : IsLocallyBalanced W) :
    (∀ f : domMinusN W δ,
      boundary W δ ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ) = 0) ↔
    (∀ (ρ : W.Simplex) (C : Set (LinkVertex W ρ)),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C) := by
  constructor
  · intro hall ρ C hC
    by_contra htrans
    obtain ⟨f, hf⟩ := monopole_boundary_in_domMinusN_of_locallyBalanced W δ hlb hC htrans
    exact hf (hall f)
  · intro hrec f
    ext ρ
    have hb_eq : ((boundaryN W δ f : L2Form W) : W.Simplex → ℂ) =
        boundary W δ ((f.1 : L2Form W) : W.Simplex → ℂ) := by
      ext τ
      have hs := (energyMinus_lt_top_iff W δ ((f.1 : L2Form W) : W.Simplex → ℂ)).mp f.2
      change toL2Form W (boundary W δ ((f.1 : L2Form W) : W.Simplex → ℂ)) hs τ =
        boundary W δ ((f.1 : L2Form W) : W.Simplex → ℂ) τ
      rw [toL2Form_apply]
    have hf_dd : ((f.1 : L2Form W) : W.Simplex → ℂ) ∈ doubleBoundaryDom W δ := by
      refine ⟨l2Form_mem_boundaryDom W f.1, ?_⟩
      rw [← hb_eq]
      exact l2Form_mem_boundaryDom W (boundaryN W δ f)
    rw [hb_eq]
    exact (boundary_double_eq_zero_iff_link_recurrent W δ ρ).mpr (hrec ρ) f.1 hf_dd

end BalancedAndTheorem42

end Papers.arxiv_2605_21069
