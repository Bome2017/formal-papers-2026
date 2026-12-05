module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri, Michel
   Théra, "Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone
   Operators Problem", arXiv:2609.27974, https://arxiv.org/abs/2609.27974. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2609_27974.AlgorithmOne
public import Papers.arxiv_2609_27974.AlgorithmTwo

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Compiled-Source Counterexamples and Discrepancy Witnesses

This module formalizes compiling counterexamples on genuine Hilbert spaces satisfying every
standing and local assumption of `arXiv:2609.27974`
(`Sum_LMT_2026.tex`, compiled lines 1–1621) for the following four
items:

1. **Theorem 4(ii), part 1 (line 771)**: dropping "sequential" from "weak cluster point of
   `(y_k)`" makes the assertion `y* ∈ S` false on the infinite-dimensional Hilbert space
   `lp (fun _ : ℕ ↦ ℝ) 2` when `v` is non-injective and `(y_k)` is unbounded
   (`MonotoneOperator.erratum_thm4_topological_weakClusterPt_not_mem_zeroSet`).
2. **Theorem 4(ii) proof step (lines 923–926)**: convergence of `(‖v (x (k + 1)) - v x*‖)`
   together with Lipschitz continuity of `v⁻¹ : ran v → H` does not imply convergence of
   `(‖x (k + 1) - x*‖)` (`MonotoneOperator.erratum_thm4_proof_norm_step_counterexample`).
3. **Remark 3.5(a) (lines 965–966)**: replacing `v⁻¹` by a single-valued Lipschitz continuous
   selection `ṽ⁻¹ : ran v → H` in Algorithm 2 does not imply weak convergence of `(x_k)` to a
   point of `S`, because `y_k ∈ (γ B + v)⁻¹(...)` is unconstrained modulo `ker v`
   (`MonotoneOperator.erratum_remark35a_selection_unbounded`).
4. **Theorem 3(b) proof step (line 720)**: `0 < γ < 2 α / L ^ 2` does not guarantee
   `κ := γ * (2 * α - γ * L ^ 2) < 1`, since `κ = 1` occurs when `(A, v)` is nonconstant with
   `α = L` and `γ = 1 / L` (`MonotoneOperator.erratum_thm3b_kappa_eq_one_witness`).

## Source correspondence

- `Sum_LMT_2026.tex`:
  - Theorem 4(ii), first sentence (, line 771):
    `erratum_thm4_topological_weakClusterPt_not_mem_zeroSet`
  - Theorem 4(ii), proof lines 923–926: `erratum_thm4_proof_norm_step_counterexample`
  - Remark 3.5(a) (, lines 965–966): `erratum_remark35a_selection_unbounded`
  - Theorem 3(b), proof line 720: `erratum_thm3b_kappa_eq_one_witness`

## Formalization Notes

See `README.md#formalization-notes` for full prose citations and repairs.
-/

@[expose] public section

open Filter Set Topology
open PaperLib.MonotoneOperator
open scoped InnerProductSpace

namespace MonotoneOperator

section TopologicalWeakClusterErratum

/-- Standard orthonormal basis vector `e_n` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2Basis (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 n 1

private lemma lp_add_apply (f g : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (f + g) n = f n + g n := rfl

private lemma lp_smul_apply (c : ℝ) (f : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (c • f) n = c * f n := rfl

private lemma inner_l2Basis (g : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ⟪g, l2Basis n⟫_ℝ = g n := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ i : ℕ, ⟪g i, (l2Basis n : lp (fun _ : ℕ ↦ ℝ) 2) i⟫_ℝ =
      if i = n then g n else 0 := fun i ↦ by
    simp only [l2Basis, lp.single_apply, Pi.single_apply]
    split_ifs with hin
    · subst hin; simp
    · simp
  simp_rw [hterm]
  exact tsum_ite_eq n (fun _ ↦ g n)

private lemma l2Basis_apply (m n : ℕ) : (l2Basis m) n = if n = m then (1 : ℝ) else 0 := by
  simp [l2Basis, lp.single_apply, Pi.single_apply]

/-- Rank-one coordinate projection `v(x) = x₀ e₀` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def errThm4V :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := x 0 • l2Basis 0
  map_add' x y := by
    ext i
    simp [add_smul]
  map_smul' c x := by
    ext i
    simp [smul_smul]

/-- Single-valued operator `A = errThm4V` in the topological weak cluster-point counterexample. -/
noncomputable def errThm4A (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  errThm4V x

/-- Auxiliary sequence `y_k = (1 / 2)(3 / 4)^k e_0 + √(k + 1) e_{k + 2}` in
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def errThm4Y (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) • l2Basis 0 + Real.sqrt ((k : ℝ) + 1) • l2Basis (k + 2)

/-- Iterate sequence `x_k` satisfying the generalized Tseng splitting recurrence for
`(errThm4A, errThm4V, errThm4B)` with step `γ = 1 / 2`. -/
noncomputable def errThm4X : ℕ → lp (fun _ : ℕ ↦ ℝ) 2
  | 0 => l2Basis 0
  | k + 1 => ((3 / 4 : ℝ) ^ (k + 1)) • l2Basis 0 + Real.sqrt ((k : ℝ) + 1) • l2Basis (k + 2)

/-- Set-valued operator `B(x) = {0}` on `{t e₀ + e₁ | t ∈ ℝ} ∪ range errThm4Y` and `∅`
otherwise. -/
def errThm4B (x : lp (fun _ : ℕ ↦ ℝ) 2) : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {b | ((∃ t : ℝ, x = t • l2Basis 0 + l2Basis 1) ∨ x ∈ Set.range errThm4Y) ∧ b = 0}

private lemma mem_errThm4B_iff {x b : lp (fun _ : ℕ ↦ ℝ) 2} :
    b ∈ errThm4B x ↔
      ((∃ t : ℝ, x = t • l2Basis 0 + l2Basis 1) ∨ x ∈ Set.range errThm4Y) ∧ b = 0 :=
  Iff.rfl

private lemma errThm4V_apply_eq (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (errThm4V x) n = if n = 0 then x 0 else 0 := by
  change (x 0 • l2Basis 0) n = _
  rw [lp_smul_apply, l2Basis_apply]
  split_ifs <;> simp

private lemma errThm4Y_apply_zero (k : ℕ) :
    (errThm4Y k) 0 = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by
  simp [errThm4Y, lp_add_apply, lp_smul_apply, l2Basis_apply]

private lemma errThm4Y_apply_succ_succ (k : ℕ) :
    (errThm4Y k) (k + 2) = Real.sqrt ((k : ℝ) + 1) := by
  simp [errThm4Y, lp_add_apply, lp_smul_apply, l2Basis_apply]

private lemma errThm4_weakClusterPt_helper {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (y : ℕ → E) (x₀ : E)
    (h : ∀ (F : Finset (StrongDual ℝ E)) (ε : ℝ), 0 < ε → ∀ N : ℕ,
      ∃ k ≥ N, ∀ f ∈ F, |f (y k) - f x₀| < ε) :
    MapClusterPt (toWeakSpace ℝ E x₀) atTop (fun k ↦ toWeakSpace ℝ E (y k)) := by
  rw [mapClusterPt_iff_frequently]
  intro U hU
  have hnhds :
      𝓝 (toWeakSpace ℝ E x₀) =
        Filter.comap (fun (x : WeakSpace ℝ E) (f : StrongDual ℝ E) ↦
          (topDualPairing ℝ E).flip x f)
          (𝓝 (fun f : StrongDual ℝ E ↦ f x₀)) :=
    (IsInducing.induced (fun (x : WeakSpace ℝ E) (f : StrongDual ℝ E) ↦
      (topDualPairing ℝ E).flip x f)).nhds_eq_comap ((toWeakSpace ℝ E) x₀)
  have hU_comap :
      U ∈ Filter.comap (fun (x : WeakSpace ℝ E) (f : StrongDual ℝ E) ↦
        (topDualPairing ℝ E).flip x f) (𝓝 (fun f : StrongDual ℝ E ↦ f x₀)) :=
    hnhds ▸ hU
  rw [Filter.mem_comap] at hU_comap
  obtain ⟨V, hV, hVU⟩ := hU_comap
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨F, hF_fin, t, ht_nhds, htV⟩ := hV
  classical
  have hε : ∀ f : StrongDual ℝ E, ∃ ε > (0 : ℝ),
      f ∈ F → Metric.ball (f x₀) ε ⊆ t f := by
    intro f
    by_cases hf : f ∈ F
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ht_nhds f)
      exact ⟨ε, hε, fun _ ↦ hball⟩
    · exact ⟨1, zero_lt_one, fun h' ↦ absurd h' hf⟩
  choose ε hε_pos hε_ball using hε
  let Fset : Finset (StrongDual ℝ E) := hF_fin.toFinset
  let δ : ℝ := if hne : Fset.Nonempty then Fset.inf' hne ε else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun f _ ↦ hε_pos f
    · exact one_pos
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨k, hkN, hk_lt⟩ := h Fset δ hδ_pos N
  refine ⟨k, hkN, hVU (htV ?_)⟩
  intro f hf
  have hf_mem : f ∈ Fset := hF_fin.mem_toFinset.mpr hf
  have hne : Fset.Nonempty := ⟨f, hf_mem⟩
  have hδ_le : δ ≤ ε f := by
    dsimp only [δ]
    rw [dite_eq_left hne]
    exact Finset.inf'_le ε hf_mem
  refine hε_ball f hf ?_
  rw [Metric.mem_ball, Real.dist_eq]
  exact (hk_lt f hf_mem).trans_le hδ_le

/-- **Topological weak cluster-point counterexample for generalized Tseng splitting**: on the
Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, `S = zer(A + B) = {l2Basis 1} ≠ ∅`, `(A, v)` and `(B, v)`
are monotone, `(A, v)` is `1`-Lipschitz, `0 < γ = 1 / 2 < 1`,
`ran A ⊆ ran v ⊆ ran (γ B + v)`, and `A + B` is sequentially weak-to-strong closed, yet the
generalized Tseng splitting recurrence (`IsAlgTwoSeq`) produces an unbounded sequence `(y_k)`
admitting `0 ∉ S` as a topological weak cluster point (`MapClusterPt`). -/
theorem erratum_thm4_topological_weakClusterPt_not_mem_zeroSet :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    (zeroSet (opAdd (ofFun errThm4A) errThm4B)).Nonempty ∧
      IsPairMonotone errThm4A errThm4V ∧
      IsSetPairMonotone errThm4B (ofFun errThm4V) ∧
      IsPairLipschitz (1 : ℝ) errThm4A errThm4V ∧
      ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / 1) ∧
      Set.range errThm4A ⊆ Set.range errThm4V ∧
      Set.range errThm4V ⊆ operatorRange (opAdd (opSmul (1 / 2 : ℝ) errThm4B) (ofFun errThm4V)) ∧
      IsSeqWeakToStrongClosed (opAdd (ofFun errThm4A) errThm4B) ∧
      IsAlgTwoSeq errThm4A errThm4V errThm4B (1 / 2 : ℝ) errThm4X errThm4Y ∧
      MapClusterPt (toWeakSpace ℝ H 0) atTop (fun k ↦ toWeakSpace ℝ H (errThm4Y k)) ∧
      (0 : H) ∉ zeroSet (opAdd (ofFun errThm4A) errThm4B) := by
  have hS_eq : zeroSet (opAdd (ofFun errThm4A) errThm4B) = {l2Basis 1} := by
    ext x
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, b, hb, hsum⟩
      obtain ⟨hb_cond, hb0⟩ := mem_errThm4B_iff.mp hb
      rw [hb0, add_zero] at hsum
      have hx0 : x 0 = 0 := by
        have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) hsum
        simpa [errThm4A, errThm4V_apply_eq] using h0
      rcases hb_cond with ⟨t, rfl⟩ | ⟨k, rfl⟩
      · have ht0 : t = 0 := by
          simpa [lp_add_apply, lp_smul_apply, l2Basis_apply] using hx0
        subst ht0
        simp
      · exfalso
        have hpos : (0 : ℝ) < (errThm4Y k) 0 := by
          rw [errThm4Y_apply_zero]
          positivity
        linarith
    · rintro rfl
      refine ⟨errThm4A (l2Basis 1), rfl, 0, ?_, ?_⟩
      · exact mem_errThm4B_iff.mpr ⟨Or.inl ⟨0, by simp⟩, rfl⟩
      · ext n
        simp [errThm4A, errThm4V_apply_eq, l2Basis_apply]
  have hS_ne : (zeroSet (opAdd (ofFun errThm4A) errThm4B)).Nonempty := by
    rw [hS_eq]
    exact singleton_nonempty (l2Basis 1)
  have hA_mono : IsPairMonotone errThm4A errThm4V := fun x y ↦ by
    change 0 ≤ ⟪errThm4V x - errThm4V y, errThm4V x - errThm4V y⟫_ℝ
    exact real_inner_self_nonneg
  have hB_mono : IsSetPairMonotone errThm4B (ofFun errThm4V) := by
    rw [isSetPairMonotone_ofFun_right_iff]
    intro x y u w hu hw
    obtain ⟨-, hu0⟩ := mem_errThm4B_iff.mp hu
    obtain ⟨-, hw0⟩ := mem_errThm4B_iff.mp hw
    subst hu0 hw0
    simp
  have hA_lip : IsPairLipschitz (1 : ℝ) errThm4A errThm4V := fun x y ↦ by
    simp [errThm4A]
  have hA_ran : Set.range errThm4A ⊆ Set.range errThm4V := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have hB_ran :
      Set.range errThm4V ⊆
        operatorRange (opAdd (opSmul (1 / 2 : ℝ) errThm4B) (ofFun errThm4V)) := by
    rintro _ ⟨x, rfl⟩
    refine mem_operatorRange_iff.mpr ⟨x 0 • l2Basis 0 + l2Basis 1, 0, ⟨0, ?_, smul_zero _⟩,
      errThm4V (x 0 • l2Basis 0 + l2Basis 1), rfl, ?_⟩
    · exact mem_errThm4B_iff.mpr ⟨Or.inl ⟨x 0, rfl⟩, rfl⟩
    · ext n
      rw [zero_add]
      change (errThm4V (x 0 • l2Basis 0 + l2Basis 1)) n = (errThm4V x) n
      rw [errThm4V_apply_eq, errThm4V_apply_eq, lp_add_apply, lp_smul_apply, l2Basis_apply,
        l2Basis_apply]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [hn0]
  have hclosed : IsSeqWeakToStrongClosed (opAdd (ofFun errThm4A) errThm4B) := by
    intro z u z₀ u₀ hmem hz hu
    have hz_mem_dom : ∀ n : ℕ,
        (∃ t : ℝ, z n = t • l2Basis 0 + l2Basis 1) ∨ z n ∈ Set.range errThm4Y := fun n ↦ by
      rcases mem_opAdd_iff.mp (hmem n) with ⟨_, _, b, hb, _⟩
      exact (mem_errThm4B_iff.mp hb).1
    have hu_eq : ∀ n : ℕ, u n = errThm4A (z n) := fun n ↦ by
      rcases mem_opAdd_iff.mp (hmem n) with ⟨_, hA, b, hb, hsum⟩
      rw [mem_ofFun_iff] at hA
      have hb0 : b = 0 := (mem_errThm4B_iff.mp hb).2
      rw [← hsum, hA, hb0, add_zero]
    have hz_bdd : Bornology.IsBounded (Set.range z) := hz.isBounded_range_of_toWeakSpace
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hz_bdd
    have hnot_inf_range :
        ¬ ∃ᶠ n in atTop, ∃ k : ℕ, z n = errThm4Y k ∧ M + 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
      intro hfreq
      obtain ⟨n, hn⟩ := hfreq.exists
      rcases hn with ⟨k, hzn, hk_norm⟩
      have hzn_le : ‖z n‖ ≤ M := hM (z n) (mem_range_self n)
      have hcoord_le : Real.sqrt ((k : ℝ) + 1) ≤ ‖z n‖ := by
        rw [hzn, ← errThm4Y_apply_succ_succ k]
        exact le_trans (le_abs_self _) (lp.norm_apply_le_norm (by norm_num) (errThm4Y k) (k + 2))
      linarith
    rcases (em (∃ᶠ n in atTop, z n ∈ Set.range errThm4Y)) with hfreqY | hnotY
    · have ⟨K, hK_const⟩ : ∃ K : ℕ, ∃ᶠ n in atTop, z n = errThm4Y K := by
        by_contra hnoK
        push Not at hnoK
        have hlt_K : ∀ N : ℕ, ∃ᶠ n in atTop, ∃ k : ℕ, N ≤ k ∧ z n = errThm4Y k := by
          intro N
          induction N with
          | zero => exact hfreqY.mono fun n ⟨k, hk⟩ ↦ ⟨k, Nat.zero_le k, hk.symm⟩
          | succ m ih =>
            have hne_m := hnoK m
            exact (ih.and_eventually hne_m).mono fun n ⟨⟨k, hmk, hzk⟩, hne⟩ ↦ by
              refine ⟨k, ?_, hzk⟩
              by_contra hlt
              have heq : k = m := by omega
              exact hne (heq ▸ hzk)
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M + 1) ^ 2)
        have hfreq_large := hlt_K N₀
        apply hnot_inf_range
        refine hfreq_large.mono fun n ⟨k, hNk, hzk⟩ ↦ ⟨k, hzk, ?_⟩
        rw [Real.le_sqrt (by linarith [norm_nonneg (z 0), hM (z 0) (mem_range_self 0)])
          (by positivity)]
        have hk_real : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
        linarith
      have hconst_weak :
          Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (errThm4Y K)) atTop
            (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) z₀)) := by
        have hsubseq := hK_const.forall_exists_of_atTop
        choose φ hφ_ge hφ_eq using hsubseq
        let ψ : ℕ → ℕ := Nat.rec (φ 0) (fun _ cur ↦ φ (cur + 1))
        have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ by
          have := hφ_ge (ψ m + 1)
          change ψ m + 1 ≤ φ (ψ m + 1) at this
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) this
        have hψ_eq : ∀ m : ℕ, z (ψ m) = errThm4Y K := fun m ↦ by
          cases m with
          | zero => exact hφ_eq 0
          | succ m => exact hφ_eq (ψ m + 1)
        have hlim : Tendsto (fun m ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (z (ψ m))) atTop
            (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) z₀)) := hz.comp hψ.tendsto_atTop
        exact hlim.congr fun m ↦ by rw [hψ_eq m]
      have hz₀_eq : z₀ = errThm4Y K :=
        (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).injective
          (tendsto_nhds_unique hconst_weak tendsto_const_nhds)
      have hu_const : ∃ᶠ n in atTop, u n = errThm4A (errThm4Y K) :=
        hK_const.mono fun n hn ↦ by rw [hu_eq n, hn]
      have hu₀_eq : u₀ = errThm4A (errThm4Y K) := by
        have hsubseq := hu_const.forall_exists_of_atTop
        choose φ hφ_ge hφ_eq using hsubseq
        let ψ : ℕ → ℕ := Nat.rec (φ 0) (fun _ cur ↦ φ (cur + 1))
        have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (ψ m + 1))
        have hψ_eq : ∀ m : ℕ, u (ψ m) = errThm4A (errThm4Y K) := fun m ↦ by
          cases m with
          | zero => exact hφ_eq 0
          | succ m => exact hφ_eq (ψ m + 1)
        exact tendsto_nhds_unique (hu.comp hψ.tendsto_atTop)
          (tendsto_const_nhds.congr fun m ↦ (hψ_eq m).symm)
      rw [hz₀_eq, hu₀_eq]
      refine mem_opAdd_iff.mpr ⟨errThm4A (errThm4Y K), rfl, 0, ?_, add_zero _⟩
      exact mem_errThm4B_iff.mpr ⟨Or.inr ⟨K, rfl⟩, rfl⟩
    · rw [Filter.not_frequently] at hnotY
      have hev_line : ∀ᶠ n in atTop, ∃ t : ℝ, z n = t • l2Basis 0 + l2Basis 1 :=
        hnotY.mono fun n hn ↦ (hz_mem_dom n).resolve_right hn
      have hz_line : ∀ᶠ n in atTop, z n = (z n 0) • l2Basis 0 + l2Basis 1 :=
        hev_line.mono fun n ⟨t, hzn⟩ ↦ by
          have ht : t = z n 0 := by
            have h0 := congrArg (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ w 0) hzn
            simpa [lp_add_apply, lp_smul_apply, l2Basis_apply] using h0.symm
          rw [← ht]
          exact hzn
      have hz0_lim : Tendsto (fun n ↦ z n 0) atTop (𝓝 (z₀ 0)) := by
        have hw :=
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz) (innerSL ℝ (l2Basis 0))
        have hev : ∀ w : lp (fun _ : ℕ ↦ ℝ) 2, (innerSL ℝ (l2Basis 0)) w = w 0 := fun w ↦ by
          rw [innerSL_apply_apply, real_inner_comm, inner_l2Basis]
        simpa only [hev] using hw
      have hz_strong : Tendsto (fun n ↦ z n) atTop (𝓝 ((z₀ 0) • l2Basis 0 + l2Basis 1)) := by
        have h1 : Tendsto (fun n ↦ (z n 0) • l2Basis 0 + l2Basis 1) atTop
            (𝓝 ((z₀ 0) • l2Basis 0 + l2Basis 1)) :=
          (hz0_lim.smul_const (l2Basis 0)).add tendsto_const_nhds
        exact h1.congr' (hz_line.mono fun _ h ↦ h.symm)
      have hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (z n)) atTop
          (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ((z₀ 0) • l2Basis 0 + l2Basis 1))) :=
        ((toWeakSpaceCLM ℝ _).continuous.tendsto _).comp hz_strong
      have hz₀_eq : z₀ = (z₀ 0) • l2Basis 0 + l2Basis 1 :=
        (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).injective (tendsto_nhds_unique hz hz_weak)
      have hu_lim : Tendsto u atTop (𝓝 ((z₀ 0) • l2Basis 0)) := by
        have h1 : Tendsto (fun n ↦ (z n 0) • l2Basis 0) atTop (𝓝 ((z₀ 0) • l2Basis 0)) :=
          hz0_lim.smul_const (l2Basis 0)
        exact h1.congr fun n ↦ (hu_eq n).symm
      have hu₀_eq : u₀ = (z₀ 0) • l2Basis 0 := tendsto_nhds_unique hu hu_lim
      have hAz₀ : errThm4A z₀ = (z₀ 0) • l2Basis 0 := by
        change errThm4V z₀ = (z₀ 0) • l2Basis 0
        rfl
      rw [hu₀_eq, ← hAz₀]
      refine mem_opAdd_iff.mpr ⟨errThm4A z₀, rfl, 0, ?_, add_zero _⟩
      exact mem_errThm4B_iff.mpr ⟨Or.inl ⟨z₀ 0, hz₀_eq⟩, rfl⟩
  have hseq : IsAlgTwoSeq errThm4A errThm4V errThm4B (1 / 2 : ℝ) errThm4X errThm4Y := by
    rw [isAlgTwoSeq_iff]
    intro k
    have hx_apply_zero : (errThm4X k) 0 = (3 / 4 : ℝ) ^ k := by
      cases k with
      | zero => simp [errThm4X, l2Basis_apply]
      | succ m => simp [errThm4X, lp_add_apply, lp_smul_apply, l2Basis_apply]
    have hV_x : errThm4V (errThm4X k) = ((3 / 4 : ℝ) ^ k) • l2Basis 0 := by
      change (errThm4X k) 0 • l2Basis 0 = _
      rw [hx_apply_zero]
    have hA_x : errThm4A (errThm4X k) = ((3 / 4 : ℝ) ^ k) • l2Basis 0 := hV_x
    have hV_y : errThm4V (errThm4Y k) = ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) • l2Basis 0 := by
      change (errThm4Y k) 0 • l2Basis 0 = _
      rw [errThm4Y_apply_zero]
    have hA_y : errThm4A (errThm4Y k) = ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) • l2Basis 0 := hV_y
    refine ⟨⟨0, ?_, ?_⟩, ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) • l2Basis 0, ?_, ?_⟩
    · exact mem_errThm4B_iff.mpr ⟨Or.inr ⟨k, rfl⟩, rfl⟩
    · rw [smul_zero, zero_add, hV_y, hV_x, hA_x, smul_smul, ← sub_smul]
      congr 1
      ring
    · ext n
      rw [hA_x, hA_y, ← sub_smul, errThm4V_apply_eq]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l2Basis_apply]
      split_ifs <;> ring
    · ext n
      simp only [errThm4X, errThm4Y, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, l2Basis_apply]
      split_ifs <;> ring
  have hcl :
      MapClusterPt (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0) atTop
        (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (errThm4Y k)) := by
    refine errThm4_weakClusterPt_helper errThm4Y 0 fun F ε hε N ↦ ?_
    have hRiesz : ∀ f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        ∃ g : lp (fun _ : ℕ ↦ ℝ) 2, ∀ z, f z = ⟪g, z⟫_ℝ := fun f ↦
      ⟨(InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm f, fun z ↦ by
        rw [← InnerProductSpace.toDual_apply_apply
            (x := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm f) (y := z),
          LinearIsometryEquiv.apply_symm_apply]⟩
    choose g hg using hRiesz
    have ht_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 2 : ℝ)
    have hN1_ex : ∃ N₁ ≥ N, ∀ k ≥ N₁, ∀ f ∈ F,
        |(1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k * f (l2Basis 0)| < ε / 2 := by
      rcases Finset.eq_empty_or_nonempty F with rfl | hF_ne
      · exact ⟨N, le_rfl, fun _ _ _ hf ↦ absurd hf (Finset.notMem_empty _)⟩
      · let C : ℝ := 1 + F.sup' hF_ne fun f ↦ |f (l2Basis 0)|
        have hC_pos : 0 < C := by
          obtain ⟨f₀, hf₀⟩ := id hF_ne
          have hnn : 0 ≤ F.sup' hF_ne fun f ↦ |f (l2Basis 0)| :=
            (abs_nonneg _).trans (Finset.le_sup' (fun f ↦ |f (l2Basis 0)|) hf₀)
          linarith
        have htC : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k * C) atTop (𝓝 0) := by
          simpa using ht_lim.mul_const C
        have hev := (tendsto_order.mp htC).2 (ε / 2) (half_pos hε)
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
        refine ⟨max N N₀, le_max_left _ _, fun k hk f hf ↦ ?_⟩
        have hkf := hN₀ k ((le_max_right N N₀).trans hk)
        have hleC : |f (l2Basis 0)| ≤ C := by
          have := Finset.le_sup' (fun f ↦ |f (l2Basis 0)|) hf
          dsimp only [C]
          linarith
        have hpow_nn : 0 ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by positivity
        calc |(1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k * f (l2Basis 0)|
            = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k * |f (l2Basis 0)| := by
              rw [abs_mul, abs_of_nonneg hpow_nn]
          _ ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k * C := mul_le_mul_of_nonneg_left hleC hpow_nn
          _ < ε / 2 := hkf
    obtain ⟨N₁, hN₁_ge, hN₁⟩ := hN1_ex
    have hsum_F : Summable (fun k : ℕ ↦ ∑ f ∈ F, (g f (k + 2)) ^ 2) := by
      refine summable_sum fun f _ ↦ ?_
      have hg_lp := lp.memℓp (g f)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hg_lp
      have hsq : Summable (fun k : ℕ ↦ (g f k) ^ 2) := by
        simpa [ENNReal.toReal_ofNat] using hg_lp
      exact (summable_nat_add_iff 2).mpr hsq
    have hex_k : ∃ k ≥ N₁, ∀ f ∈ F,
        Real.sqrt ((k : ℝ) + 1) * |g f (k + 2)| < ε / 2 := by
      by_contra hnone
      push Not at hnone
      have hdiv_sum : Summable (fun k : ℕ ↦ (ε / 2) ^ 2 * (((k + N₁ : ℕ) : ℝ) + 1)⁻¹) := by
        refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
          ((summable_nat_add_iff N₁).mpr hsum_F)
        obtain ⟨f, hf, hf_ge⟩ := hnone (k + N₁) (Nat.le_add_left N₁ k)
        have hsq_ge : (ε / 2) ^ 2 ≤ (((k + N₁ : ℕ) : ℝ) + 1) * (g f (k + N₁ + 2)) ^ 2 := by
          have h1 : (ε / 2) ^ 2 ≤
              (Real.sqrt (((k + N₁ : ℕ) : ℝ) + 1) * |g f (k + N₁ + 2)|) ^ 2 :=
            pow_le_pow_left₀ (half_pos hε).le hf_ge 2
          rwa [mul_pow, Real.sq_sqrt (by positivity), sq_abs] at h1
        have hk_le : (ε / 2) ^ 2 * (((k + N₁ : ℕ) : ℝ) + 1)⁻¹ ≤ (g f (k + N₁ + 2)) ^ 2 := by
          rw [mul_comm, inv_mul_le_iff₀ (by positivity)]
          linarith
        exact hk_le.trans
          (Finset.single_le_sum (f := fun f' ↦ ((g f' : ℕ → ℝ) (k + N₁ + 2)) ^ 2)
            (fun f' _ ↦ sq_nonneg _) hf)
      have h1_sum : Summable (fun k : ℕ ↦ (((k + (N₁ + 1) : ℕ) : ℝ))⁻¹) := by
        have hmul := hdiv_sum.mul_left (((ε / 2) ^ 2)⁻¹)
        have heq : (fun k : ℕ ↦ (((k + (N₁ + 1) : ℕ) : ℝ))⁻¹) =
            (fun k : ℕ ↦ ((ε / 2) ^ 2)⁻¹ * ((ε / 2) ^ 2 * (((k + N₁ : ℕ) : ℝ) + 1)⁻¹)) := by
          funext k
          rw [inv_mul_cancel_left₀ (pow_ne_zero 2 (half_pos hε).ne')]
          push_cast
          ring_nf
        exact heq ▸ hmul
      exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N₁ + 1)).mp h1_sum)
    obtain ⟨k, hkN₁, hkF⟩ := hex_k
    refine ⟨k, hN₁_ge.trans hkN₁, fun f hf ↦ ?_⟩
    have hfk : f (errThm4Y k) - f 0 =
        ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) * f (l2Basis 0) +
          Real.sqrt ((k : ℝ) + 1) * f (l2Basis (k + 2)) := by
      simp [errThm4Y, map_add, map_smul, smul_eq_mul]
    rw [hfk]
    have hfg : f (l2Basis (k + 2)) = g f (k + 2) := by
      rw [hg f, inner_l2Basis]
    have htri := abs_add_le (((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) * f (l2Basis 0))
      (Real.sqrt ((k : ℝ) + 1) * f (l2Basis (k + 2)))
    have h2 : |Real.sqrt ((k : ℝ) + 1) * f (l2Basis (k + 2))| < ε / 2 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hfg]
      exact hkF f hf
    linarith [hN₁ k hkN₁ f hf]
  have h0_not_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ zeroSet (opAdd (ofFun errThm4A) errThm4B) := by
    rw [hS_eq, mem_singleton_iff]
    intro h0
    have h1 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 1) h0
    simp [l2Basis_apply] at h1
  exact ⟨hS_ne, hA_mono, hB_mono, hA_lip, ⟨by norm_num, by norm_num⟩, hA_ran, hB_ran, hclosed,
    hseq, hcl, h0_not_mem⟩

end TopologicalWeakClusterErratum

section ProofAndRemarkErrata

/-- Invertible diagonal linear map `v(a, b) = (a, 2 b)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def errDiagV (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 2 * x 1]

/-- Alternating sequence `x_{2k} = (1, 0)`, `x_{2k+1} = (0, 1 / 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def errAltX (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if Even k then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1 / 2]

/-- **Norm-convergence proof-step counterexample**: on `EuclideanSpace ℝ (Fin 2)` with
`v(a, b) = (a, 2 b)` (so `v⁻¹` is `1`-Lipschitz), `‖v (x (k + 1)) - v 0‖ = 1` converges while
`‖x (k + 1) - 0‖` alternates between `1` and `1 / 2` and fails to converge. -/
theorem erratum_thm4_proof_norm_step_counterexample :
    (∀ x y : EuclideanSpace ℝ (Fin 2), ‖x - y‖ ≤ 1 * ‖errDiagV x - errDiagV y‖) ∧
      Tendsto (fun k ↦ ‖errDiagV (errAltX (k + 1)) - errDiagV 0‖) atTop (𝓝 1) ∧
      ¬ ∃ l : ℝ, Tendsto (fun k ↦ ‖errAltX (k + 1) - 0‖) atTop (𝓝 l) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hsq : ‖x - y‖ ^ 2 ≤ (1 * ‖errDiagV x - errDiagV y‖) ^ 2 := by
      rw [mul_pow, one_pow, one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, errDiagV, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 1 - y 1)]
    nlinarith [norm_nonneg (x - y), norm_nonneg (errDiagV x - errDiagV y)]
  · have hconst : ∀ k : ℕ, ‖errDiagV (errAltX (k + 1)) - errDiagV 0‖ = 1 := fun k ↦ by
      rw [EuclideanSpace.norm_eq]
      dsimp only [errAltX]
      split_ifs <;> simp [errDiagV, Real.norm_eq_abs]
    exact tendsto_const_nhds.congr fun k ↦ (hconst k).symm
  · rintro ⟨l, hl⟩
    have heven : ∀ k : ℕ, ‖errAltX (2 * k + 1 + 1) - 0‖ = 1 := fun k ↦ by
      have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      rw [sub_zero, EuclideanSpace.norm_eq]
      simp [errAltX, hev, Real.norm_eq_abs]
    have hodd : ∀ k : ℕ, ‖errAltX (2 * k + 1) - 0‖ = 1 / 2 := fun k ↦ by
      have hno : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      rw [sub_zero, EuclideanSpace.norm_eq]
      simp [errAltX, hno, Real.norm_eq_abs]
    have hφ1 : StrictMono (fun k : ℕ ↦ 2 * k + 1) := strictMono_nat_of_lt_succ fun _ ↦ by omega
    have hφ2 : StrictMono (fun k : ℕ ↦ 2 * k) := strictMono_nat_of_lt_succ fun _ ↦ by omega
    have hl1 : l = 1 := tendsto_nhds_unique (hl.comp hφ1.tendsto_atTop)
      (tendsto_const_nhds.congr fun k ↦ (heven k).symm)
    have hl2 : l = 1 / 2 := tendsto_nhds_unique (hl.comp hφ2.tendsto_atTop)
      (tendsto_const_nhds.congr fun k ↦ (hodd k).symm)
    linarith

/-- Projection map `v(a, b) = (a, 0)` on `EuclideanSpace ℝ (Fin 2)` for the Lipschitz-selection
counterexample. -/
noncomputable def errRem35V :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- Auxiliary sequence `y_k = ((1 / 2)(3 / 4)^k, k)` for the Lipschitz-selection counterexample. -/
noncomputable def errRem35Y (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k, (k : ℝ)]

/-- Iterate sequence `(x_k)` generated using the Lipschitz selection `ṽ⁻¹(a, b) = (a, 0)` for
the Lipschitz-selection counterexample. -/
noncomputable def errRem35X : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | k + 1 =>
    let vSelInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ WithLp.toLp 2 ![w 0, 0]
    errRem35Y k + (1 / 2 : ℝ) • vSelInv (errRem35V (errRem35X k) - errRem35V (errRem35Y k))

/-- **Lipschitz-selection counterexample for generalized Tseng splitting**: on
`EuclideanSpace ℝ (Fin 2)` with `v(a, b) = (a, 0)`, single-valued `1`-Lipschitz right-inverse
selection `ṽ⁻¹(a, b) = (a, 0)`, `A = v`, `B = {0}`, and `γ = 1 / 2`, we have `S ≠ ∅`, `(A, v)`
and `(B, v)` monotone, `(A, v)` `1`-Lipschitz, `0 < γ < 1`, `ran A ⊆ ran v ⊆ ran (γ B + v)`,
and `A + B` sequentially weak-to-strong closed, yet `(y_k)` and `(x_k)` generated with `ṽ⁻¹`
satisfy `‖x (k + 1)‖ ≥ k` and fail to converge weakly. -/
theorem erratum_remark35a_selection_unbounded :
    let E := EuclideanSpace ℝ (Fin 2)
    let vSelInv : E → E := fun y ↦ WithLp.toLp 2 ![y 0, 0]
    let A : E → E := fun x ↦ errRem35V x
    let B : E → Set E := fun _ ↦ {0}
    (∀ y ∈ Set.range errRem35V, errRem35V (vSelInv y) = y) ∧
      (∀ u w : E, ‖vSelInv u - vSelInv w‖ ≤ 1 * ‖u - w‖) ∧
      (zeroSet (opAdd (ofFun A) B)).Nonempty ∧
      IsPairMonotone A errRem35V ∧
      IsSetPairMonotone B (ofFun errRem35V) ∧
      IsPairLipschitz (1 : ℝ) A errRem35V ∧
      ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / 1) ∧
      Set.range A ⊆ Set.range errRem35V ∧
      Set.range errRem35V ⊆
        operatorRange (opAdd (opSmul (1 / 2 : ℝ) B) (ofFun errRem35V)) ∧
      IsSeqWeakToStrongClosed (opAdd (ofFun A) B) ∧
      IsAlgTwoSeq A errRem35V B (1 / 2 : ℝ) errRem35X errRem35Y ∧
      (∀ k : ℕ, errRem35X (k + 1) =
        errRem35Y k + (1 / 2 : ℝ) • vSelInv (A (errRem35X k) - A (errRem35Y k))) ∧
      ¬ ∃ x_inf : E,
        Tendsto (fun k ↦ toWeakSpace ℝ E (errRem35X k)) atTop (𝓝 (toWeakSpace ℝ E x_inf)) := by
  intro E vSelInv A B
  have hsel : ∀ w ∈ Set.range errRem35V, errRem35V (vSelInv w) = w := by
    rintro _ ⟨u, rfl⟩
    ext i
    fin_cases i <;> simp [errRem35V, vSelInv]
  have hsel_lip : ∀ u w : E, ‖vSelInv u - vSelInv w‖ ≤ 1 * ‖u - w‖ := fun u w ↦ by
    have hsq : ‖vSelInv u - vSelInv w‖ ^ 2 ≤ (1 * ‖u - w‖) ^ 2 := by
      have hd0 : (vSelInv u - vSelInv w) 0 = u 0 - w 0 := rfl
      have hd1 : (vSelInv u - vSelInv w) 1 = 0 := by
        change (0 : ℝ) - 0 = 0
        ring
      have he0 : (u - w) 0 = u 0 - w 0 := rfl
      have he1 : (u - w) 1 = u 1 - w 1 := rfl
      rw [mul_pow, one_pow, one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖(vSelInv u - vSelInv w) 0‖ ^ 2 + ‖(vSelInv u - vSelInv w) 1‖ ^ 2 ≤
        ‖(u - w) 0‖ ^ 2 + ‖(u - w) 1‖ ^ 2
      rw [hd0, hd1, he0, he1, norm_zero, zero_pow two_ne_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [norm_nonneg (vSelInv u - vSelInv w), norm_nonneg (u - w)]
  have h0_mem : (0 : E) ∈ zeroSet (opAdd (ofFun A) B) := by
    refine mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨0, ?_, 0, rfl, add_zero 0⟩)
    rw [mem_ofFun_iff]
    ext i
    fin_cases i <;> simp [A, errRem35V]
  have hA_mono : IsPairMonotone A errRem35V := fun _ _ ↦ real_inner_self_nonneg
  have hB_mono : IsSetPairMonotone B (ofFun errRem35V) := by
    rw [isSetPairMonotone_ofFun_right_iff]
    rintro _ _ _ _ rfl rfl
    simp
  have hA_lip : IsPairLipschitz (1 : ℝ) A errRem35V := fun u w ↦ by simp [A]
  have hA_ran : Set.range A ⊆ Set.range errRem35V := fun _ ⟨u, hu⟩ ↦ ⟨u, hu⟩
  have hB_ran :
      Set.range errRem35V ⊆
        operatorRange (opAdd (opSmul (1 / 2 : ℝ) B) (ofFun errRem35V)) := by
    rintro _ ⟨u, rfl⟩
    exact mem_operatorRange_iff.mpr ⟨u, 0, ⟨0, rfl, smul_zero _⟩, errRem35V u, rfl, zero_add _⟩
  have hclosed : IsSeqWeakToStrongClosed (opAdd (ofFun A) B) := by
    intro u s u₀ s₀ hmem hu hs
    have hu0 : Tendsto (fun k ↦ u k 0) atTop (𝓝 (u₀ 0)) := by
      have hw := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
        (innerSL ℝ (WithLp.toLp 2 ![1, 0]))
      have hev : ∀ w : E, (innerSL ℝ (WithLp.toLp 2 ![1, 0])) w = w 0 := fun w ↦ by
        rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp
      simpa only [hev] using hw
    have hs_eq : ∀ k : ℕ, s k = A (u k) := fun k ↦ by
      rcases mem_opAdd_iff.mp (hmem k) with ⟨_, hA, _, rfl, hsum⟩
      rw [mem_ofFun_iff] at hA
      simpa [hA] using hsum.symm
    have hA_lim : Tendsto s atTop (𝓝 (A u₀)) := by
      have hpi : Tendsto (fun k ↦ WithLp.toLp 2 ![u k 0, (0 : ℝ)]) atTop
          (𝓝 (WithLp.toLp 2 ![u₀ 0, 0])) := by
        refine (PiLp.continuous_toLp 2 _).tendsto _ |>.comp ?_
        rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · exact hu0
        · exact tendsto_const_nhds
      exact hpi.congr fun k ↦ (hs_eq k).symm
    have hs₀ : s₀ = A u₀ := tendsto_nhds_unique hs hA_lim
    exact mem_opAdd_iff.mpr ⟨A u₀, rfl, 0, rfl, by rw [hs₀, add_zero]⟩
  have hx_coord0 : ∀ k : ℕ, (errRem35X k) 0 = (3 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [errRem35X]
    | succ m ih =>
      simp only [errRem35X, errRem35Y, errRem35V, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, Matrix.cons_val_zero]
      rw [ih, pow_succ']
      ring
  have hx_succ_coord1 : ∀ k : ℕ, (errRem35X (k + 1)) 1 = (k : ℝ) := fun k ↦ by
    simp [errRem35X, errRem35Y]
  have hseq : IsAlgTwoSeq A errRem35V B (1 / 2 : ℝ) errRem35X errRem35Y := by
    rw [isAlgTwoSeq_iff]
    intro k
    refine ⟨⟨0, rfl, ?_⟩, vSelInv (A (errRem35X k) - A (errRem35Y k)), ?_, rfl⟩
    · rw [smul_zero, zero_add]
      ext i
      fin_cases i
      · change (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k = (errRem35X k) 0 - (1 / 2 : ℝ) * (errRem35X k) 0
        rw [hx_coord0 k]
        ring
      · change (0 : ℝ) = 0 - (1 / 2 : ℝ) * 0
        norm_num
    · ext i
      fin_cases i
      · change (errRem35X k) 0 - (errRem35Y k) 0 = (errRem35X k) 0 - (errRem35Y k) 0
        rfl
      · change (0 : ℝ) = 0 - 0
        norm_num
  refine ⟨hsel, hsel_lip, ⟨0, h0_mem⟩, hA_mono, hB_mono, hA_lip, ⟨by norm_num, by norm_num⟩,
    hA_ran, hB_ran, hclosed, hseq, fun _ ↦ rfl, ?_⟩
  rintro ⟨x_inf, hx_lim⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx_lim.isBounded_range_of_toWeakSpace
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  have hle : (k : ℝ) ≤ ‖errRem35X (k + 1)‖ := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (k : ℝ) = |(errRem35X (k + 1)) 1| := by rw [hx_succ_coord1 k, abs_of_nonneg hk_nn]
      _ ≤ ‖errRem35X (k + 1)‖ := PiLp.norm_apply_le (errRem35X (k + 1)) 1
  have hM_le : ‖errRem35X (k + 1)‖ ≤ M := hM _ (mem_range_self (k + 1))
  linarith [le_max_left M 0]

/-- **Boundary `κ = 1` witness under `(v, A)` cocoercivity**: on `EuclideanSpace ℝ (Fin 2)` with
`A = v = id` (`α = 1`, `L = 1`), `B = {0}`, and `γ = 1 < 2 = 2 * α / L ^ 2`, all hypotheses for
Q-linear convergence of `(v (x k))` hold (including `S = {0} ≠ ∅`, nonconstancy of `v`,
`ran(γ B + v) = univ`, and existence of an `IsAlgOneSeq` sequence), while
`κ := γ * (2 * α - γ * L ^ 2) = 1` attains the boundary `κ = 1` rather than `κ < 1`. -/
theorem erratum_thm3b_kappa_eq_one_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E → E := id
    let v : E → E := id
    let B : E → Set E := fun _ ↦ {0}
    let α : ℝ := 1
    let L : ℝ := 1
    let γ : ℝ := 1
    (zeroSet (opAdd (ofFun A) B)).Nonempty ∧
      (∃ u w : E, v u ≠ v w) ∧
      IsPairCocoercive α v A ∧
      IsPairLipschitz L A v ∧
      IsSetPairMonotone B (ofFun v) ∧
      0 < γ ∧ γ < 2 * α / L ^ 2 ∧
      operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ ∧
      (∃ x : ℕ → E, IsAlgOneSeq A v B γ x) ∧
      γ * (2 * α - γ * L ^ 2) = 1 := by
  intro E A v B α L γ
  have hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ := by
    ext w
    simp only [mem_operatorRange_iff, mem_opAdd_iff, mem_opSmul_iff, one_smul, mem_ofFun_iff,
      γ, B, v, id_eq, mem_univ, iff_true]
    exact ⟨w, 0, ⟨0, rfl, rfl⟩, w, rfl, zero_add w⟩
  have hnc : ∃ u w : E, v u ≠ v w := by
    refine ⟨0, WithLp.toLp 2 ![1, 0], fun h ↦ ?_⟩
    have h0 := congrArg (fun z : E ↦ z 0) h
    simp [v] at h0
  obtain ⟨x, -, hx_seq⟩ := exists_isAlgOneSeq (A := A) (v := v) (B := B) hran (0 : E)
  refine ⟨⟨0, mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨0, rfl, 0, rfl, add_zero 0⟩)⟩,
    hnc, fun x y ↦ ?_, fun x y ↦ ?_, ?_, one_pos, by norm_num, hran, ⟨x, hx_seq⟩, by norm_num⟩
  · simp [A, v, α]
  · simp [A, v, L]
  · rw [isSetPairMonotone_ofFun_right_iff]
    rintro x y _ _ rfl rfl
    simp [v]

end ProofAndRemarkErrata

end MonotoneOperator
