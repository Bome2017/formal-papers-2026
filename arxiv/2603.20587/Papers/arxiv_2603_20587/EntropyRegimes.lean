module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Rayna Andreeva, Vladimir A.
   Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie, "Neural collapse in the
   orthoplex regime", arXiv:2603.20587 (v1), https://arxiv.org/abs/2603.20587. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20587.BatchSimplex
public import Papers.arxiv_2603_20587.Defs
public import Papers.arxiv_2603_20587.OrthoplexBound
public import Papers.arxiv_2603_20587.OrthoplexStructure
public import Papers.arxiv_2603_20587.ScalarConvexity
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Low- and High-Entropy Regimes for Self-Dual Cross-Entropy Minimization

This module formalizes Lemma 14 (`\label{lem.empty S_0}`) and Theorem 12
(`\label{thm.low high entropy}`) of `arXiv:2603.20587v1`, proving that minimizers of the
self-dual cross-entropy loss $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$ over softmax codes
$W \in \mathrm{SMC}(d, n)$ in the orthoplex regime $d + 2 \le n \le 2d$ consist solely of
mutually orthogonal origin-centered regular simplices spanning $\mathbb{R}^d$ (so $S_0 = \emptyset$
and $l = n - d$), and decompose into low-entropy softmax codes at sufficiently small temperature
$\tau < \tau_-(n)$ and high-entropy softmax codes at sufficiently large temperature
$\tau > \tau_+(n)$.

## Main declarations

- `selfCrossEntropyLoss_minimizer_empty_S0`: Lemma 14 (`\label{lem.empty S_0}`), showing that any
  minimizer $W \in \mathrm{SMC}(d, n)$ of $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$ in the
  orthoplex regime has empty independent block $S_0 = \emptyset$, spans $\mathbb{R}^d$, and
  decomposes into $l = n - d$ minimally dependent blocks.
- `exists_selfCrossEntropyLoss_minimizer_witness`: unconditional non-degenerate intended-domain
  witness for Lemma 14 and Theorem 12 in $(d, n) = (2, 4)$ at $\tau = 1$.
- `low_high_entropy_regimes_uniform`, `low_high_entropy_regimes_iff`, and
  `low_high_entropy_regimes`: Theorem 12 (`\label{thm.low high entropy}`), establishing the
  uniform temperature thresholds $0 < \tau_-(n) < \tau_+(n)$ characterizing low-entropy and
  high-entropy minimizers of $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$ over $\mathrm{SMC}(d, n)$.

## Source correspondence

- `nc_submitted_version.tex`, Section 4 (`\label{lem.empty S_0}` and
  `\label{thm.low high entropy}`).
-/

namespace Papers.arxiv_2603_20587

open scoped InnerProductSpace
open Finset Set

public section

/-! ### 1. Simplex Replacement on Orthogonal Blocks -/

private lemma exists_strictly_better_softmaxCode_of_not_simplex {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d) {τ : ℝ} (hτ : 0 < τ)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : W ∈ softmaxCodes d n)
    {T : Finset (Fin n)} (hT_card : 2 ≤ T.card)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hU_dim : T.card ≤ Module.finrank ℝ U + 1)
    (hU_ortho : U ⟂
      Submodule.span ℝ (W '' ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n))))
    (hW_ortho : Submodule.span ℝ (W '' (T : Set (Fin n))) ⟂
      Submodule.span ℝ (W '' ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n))))
    (hnot_simp : ¬ IsOriginRegularSimplex T W) :
    ∃ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W' < selfCrossEntropyLoss τ W := by
  classical
  have hn_pos : 0 < n := by omega
  have hW_code : IsSoftmaxCode W := mem_softmaxCodes_iff.mp hW
  have hW_min : IsSphericalCodeMin W :=
    (isSoftmaxCode_iff_isSphericalCodeMin hd hn_lo hn_hi W).mp hW_code
  obtain ⟨Y₀, hY₀_cfg, hY₀_α⟩ := (rankin_orthoplex_bound hd hn_lo).2.mpr hn_hi
  have hW_α_le : sphericalMaxInner W ≤ 0 := hY₀_α ▸ hW_min.2 Y₀ hY₀_cfg
  have hW_inner_nonpos : ∀ i j : Fin n, i ≠ j → ⟪W i, W j⟫_ℝ ≤ 0 := fun i j hij ↦
    (inner_le_sphericalMaxInner W hij).trans hW_α_le
  obtain ⟨y, hy_mem, hy_norm, hy_inner⟩ :=
    exists_originRegularSimplex_in_subspace hT_card U hU_dim
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let W' : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ if hk : k ∈ T then y (eT.symm ⟨k, hk⟩) else W k
  have hW'_cfg : IsSphericalConfig W' := by
    intro k
    dsimp only [W']
    split_ifs with hk
    · exact hy_norm _
    · exact hW_code.1 k
  have hW'_inner_nonpos : ∀ i j : Fin n, i ≠ j → ⟪W' i, W' j⟫_ℝ ≤ 0 := by
    intro i j hij
    dsimp only [W']
    split_ifs with hi hj hj
    · have hne_idx : eT.symm ⟨i, hi⟩ ≠ eT.symm ⟨j, hj⟩ := by
        intro h
        apply hij
        have hsub := congrArg eT h
        simp only [Equiv.apply_symm_apply] at hsub
        exact congrArg Subtype.val hsub
      rw [hy_inner _ _ hne_idx]
      have hm1_pos : (0 : ℝ) < ((T.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith [inv_pos.mpr hm1_pos]
    · have hj_sdiff : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have horth_ij : ⟪y (eT.symm ⟨i, hi⟩), W j⟫_ℝ = 0 :=
        hU_ortho.inner_eq (hy_mem _) (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj_sdiff, rfl⟩)
      linarith
    · have hi_sdiff : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have horth_ji : ⟪y (eT.symm ⟨j, hj⟩), W i⟫_ℝ = 0 :=
        hU_ortho.inner_eq (hy_mem _) (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi_sdiff, rfl⟩)
      rw [real_inner_comm]
      linarith
    · exact hW_inner_nonpos i j hij
  have hW'_α : sphericalMaxInner W' = 0 := by
    have hle : sphericalMaxInner W' ≤ 0 :=
      (sphericalMaxInner_le_iff (by omega) W' 0).mpr hW'_inner_nonpos
    exact le_antisymm hle ((rankin_orthoplex_bound hd hn_lo).1 W' hW'_cfg)
  have hW'_min : IsSphericalCodeMin W' := ⟨hW'_cfg, fun Y hY ↦ by
    rw [hW'_α]
    exact (rankin_orthoplex_bound hd hn_lo).1 Y hY⟩
  have hW'_mem : W' ∈ softmaxCodes d n :=
    mem_softmaxCodes_iff.mpr ((isSoftmaxCode_iff_isSphericalCodeMin hd hn_lo hn_hi W').mpr hW'_min)
  let B : Fin 2 → Finset (Fin n) := ![T, Finset.univ \ T]
  have hB_disj : ∀ a b : Fin 2, a ≠ b → Disjoint (B a) (B b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_sdiff.symm
    · exact (hab rfl).elim
  have hB_cov : Finset.univ.biUnion B = Finset.univ := by
    ext k
    simp only [B, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
      iff_true]
    by_cases hk : k ∈ T
    · exact Or.inl hk
    · exact Or.inr hk
  have hW'_ortho : ∀ a b : Fin 2, a ≠ b →
      Submodule.span ℝ (W' '' (B a : Set (Fin n))) ⟂
        Submodule.span ℝ (W' '' (B b : Set (Fin n))) := by
    have himg0 : W' '' (T : Set (Fin n)) ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨k, hk, rfl⟩
      have hk' : k ∈ T := Finset.mem_coe.mp hk
      simp only [W', hk', ↓reduceDIte]
      exact hy_mem _
    have himg1 : W' '' ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n)) =
        W '' ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n)) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, hk, by simp only [W', hk, ↓reduceDIte]⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, hk, by simp only [W', hk, ↓reduceDIte]⟩
    have h01 : Submodule.span ℝ (W' '' (T : Set (Fin n))) ⟂
        Submodule.span ℝ (W' '' ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n))) := by
      rw [himg1]
      exact hU_ortho.mono_left (Submodule.span_le.mpr himg0)
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact h01
    · exact h01.symm
    · exact (hab rfl).elim
  have hW_ortho2 : ∀ a b : Fin 2, a ≠ b →
      Submodule.span ℝ (W '' (B a : Set (Fin n))) ⟂
        Submodule.span ℝ (W '' (B b : Set (Fin n))) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hW_ortho
    · exact hW_ortho.symm
    · exact (hab rfl).elim
  refine ⟨W', hW'_mem, ?_⟩
  rw [selfCrossEntropyLoss_eq_sum_finsetBatchLoss hn_pos hW'_cfg hB_disj hB_cov hW'_ortho,
    selfCrossEntropyLoss_eq_sum_finsetBatchLoss hn_pos hW_code.1 hB_disj hB_cov hW_ortho2]
  simp only [Fin.sum_univ_two, B, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hrest_eq :
      finsetBatchLoss τ (((n - (Finset.univ \ T).card : ℕ) : ℝ) + Real.exp (1 / τ))
        (Finset.univ \ T) W' =
      finsetBatchLoss τ (((n - (Finset.univ \ T).card : ℕ) : ℝ) + Real.exp (1 / τ))
        (Finset.univ \ T) W := by
    simp only [finsetBatchLoss_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkT : k ∉ T := (Finset.mem_sdiff.mp hk).2
    have hwk : W' k = W k := by simp only [W', hkT, ↓reduceDIte]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjT : j ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).2
    have hwj : W' j = W j := by simp only [W', hjT, ↓reduceDIte]
    rw [hwj, hwk]
  rw [hrest_eq]
  let c₀ : ℝ := ((n - T.card : ℕ) : ℝ) + Real.exp (1 / τ)
  have hc₀ : 0 < c₀ := by positivity
  have hW'_simp : IsOriginRegularSimplex T W' := by
    refine ⟨hT_card, fun k hk ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · simp only [W', hk, ↓reduceDIte]
      exact hy_norm _
    · simp only [W', hi, hj, ↓reduceDIte]
      have hne_idx : eT.symm ⟨i, hi⟩ ≠ eT.symm ⟨j, hj⟩ := by
        intro h
        apply hij
        have hsub := congrArg eT h
        simp only [Equiv.apply_symm_apply] at hsub
        exact congrArg Subtype.val hsub
      exact hy_inner _ _ hne_idx
  have hloss_W' : finsetBatchLoss τ c₀ T W' =
      (T.card : ℝ) *
        Real.log (c₀ + ((T.card : ℝ) - 1) * Real.exp (-1 / (τ * ((T.card : ℝ) - 1)))) :=
    (finsetBatchLoss_eq_regularSimplex_iff hτ hc₀ hT_card hW'_cfg).mpr hW'_simp
  have hloss_W_ge := finsetBatchLoss_ge_regularSimplex hτ hc₀ hT_card hW_code.1
  have hloss_W_ne : finsetBatchLoss τ c₀ T W ≠
      (T.card : ℝ) *
        Real.log (c₀ + ((T.card : ℝ) - 1) * Real.exp (-1 / (τ * ((T.card : ℝ) - 1)))) := by
    intro heq
    exact hnot_simp ((finsetBatchLoss_eq_regularSimplex_iff hτ hc₀ hT_card hW_code.1).mp heq)
  have hloss_lt : finsetBatchLoss τ c₀ T W' < finsetBatchLoss τ c₀ T W := by
    rw [hloss_W']
    exact lt_of_le_of_ne hloss_W_ge hloss_W_ne.symm
  have hn_inv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  nlinarith

/-! ### 2. Lemma 14: Empty Independent Block $S_0$ and Exact Block Count $l = n - d$ -/

private lemma two_le_card_of_card_eq_finrank_add_one {d n : ℕ}
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W)
    {B : Finset (Fin n)}
    (hB : B.card = Module.finrank ℝ (Submodule.span ℝ (W '' (B : Set (Fin n)))) + 1) :
    2 ≤ B.card := by
  by_contra hlt
  have hcard1 : B.card = 1 := by omega
  have hfin0 : Module.finrank ℝ (Submodule.span ℝ (W '' (B : Set (Fin n)))) = 0 := by omega
  have hbot : Submodule.span ℝ (W '' (B : Set (Fin n))) = ⊥ :=
    Submodule.finrank_eq_zero.mp hfin0
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
  have hmem : W i ∈ Submodule.span ℝ (W '' (B : Set (Fin n))) :=
    Submodule.subset_span ⟨i, Finset.mem_coe.mpr (hi ▸ Finset.mem_singleton_self i), rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hn1 := hW.norm_eq_one i
  rw [hmem, norm_zero] at hn1
  exact zero_ne_one hn1

private lemma span_biUnion_eq_iSup_local {d n : ℕ} {ι : Type*}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (T : Finset ι) (F : ι → Finset (Fin n)) :
    Submodule.span ℝ (W '' ((T.biUnion F : Finset (Fin n)) : Set (Fin n))) =
      ⨆ (a) (_ : a ∈ T), Submodule.span ℝ (W '' (F a : Set (Fin n))) := by
  have hcoe : ((T.biUnion F : Finset (Fin n)) : Set (Fin n)) =
      ⋃ a ∈ T, (F a : Set (Fin n)) := by
    ext i
    simp
  rw [hcoe, Set.image_iUnion₂, Submodule.span_iUnion₂]

private lemma finrank_iSup_eq_sum_ortho_local {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Finset ι) (V : ι → Submodule ℝ E)
    (hortho : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → V a ⟂ V b) :
    Module.finrank ℝ ((⨆ (a) (_ : a ∈ T), V a) : Submodule ℝ E) =
      ∑ a ∈ T, Module.finrank ℝ (V a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T' ha ih =>
    let U : Submodule ℝ E := ⨆ (b) (_ : b ∈ T'), V b
    have hsup : ((⨆ (b) (_ : b ∈ insert a T'), V b) : Submodule ℝ E) = V a ⊔ U := by
      simp [U, Finset.mem_insert, iSup_or, iSup_sup_eq]
    have hortho' : V a ⟂ U := by
      rw [Submodule.isOrtho_iSup_right]
      intro b
      rw [Submodule.isOrtho_iSup_right]
      intro hb
      exact hortho a (Finset.mem_insert_self a T') b (Finset.mem_insert_of_mem hb)
        (fun h ↦ ha (h ▸ hb))
    have hinf : V a ⊓ U = ⊥ := hortho'.disjoint.eq_bot
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (V a) U
    rw [hinf, finrank_bot, add_zero] at hdim
    rw [hsup, hdim, Finset.sum_insert ha,
      ih fun b hb c hc hbc ↦ hortho b (Finset.mem_insert_of_mem hb)
        c (Finset.mem_insert_of_mem hc) hbc]

/-- **Lemma 14 (`\label{lem.empty S_0}`)**: for `d ≥ 2`, `d + 2 ≤ n ≤ 2d`, and `τ > 0`, any
minimizer $W \in \mathrm{SMC}(d, n)$ of $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$ has empty
linearly independent block $S_0 = \emptyset$, spans $\mathbb{R}^d$, and decomposes into
$l = n - d$ minimally dependent blocks. -/
theorem selfCrossEntropyLoss_minimizer_empty_S0 {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d) {τ : ℝ} (hτ : 0 < τ)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : W ∈ softmaxCodes d n)
    (hmin : ∀ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W')
    {l : ℕ} {S0 : Finset (Fin n)} {S : Fin l → Finset (Fin n)}
    (hl : n - d ≤ l)
    (hdisj0 : ∀ a : Fin l, Disjoint S0 (S a))
    (hdisj : ∀ a b : Fin l, a ≠ b → Disjoint (S a) (S b))
    (hcov : S0 ∪ Finset.univ.biUnion S = Finset.univ)
    (hcard0 : S0.card = Module.finrank ℝ (Submodule.span ℝ (W '' (S0 : Set (Fin n)))))
    (hcardS : ∀ a : Fin l,
      (S a).card = Module.finrank ℝ (Submodule.span ℝ (W '' (S a : Set (Fin n)))) + 1)
    (horth0 : ∀ a : Fin l,
      Submodule.span ℝ (W '' (S0 : Set (Fin n))) ⟂
        Submodule.span ℝ (W '' (S a : Set (Fin n))))
    (horth : ∀ a b : Fin l, a ≠ b →
      Submodule.span ℝ (W '' (S a : Set (Fin n))) ⟂
        Submodule.span ℝ (W '' (S b : Set (Fin n)))) :
    S0 = ∅ ∧ Submodule.span ℝ (Set.range W) = ⊤ ∧ l = n - d := by
  classical
  have hl2 : 2 ≤ l := by omega
  have hW_cfg : IsSphericalConfig W := (mem_softmaxCodes_iff.mp hW).1
  have hS_ge2 : ∀ a : Fin l, 2 ≤ (S a).card :=
    fun a ↦ two_le_card_of_card_eq_finrank_add_one hW_cfg (hcardS a)
  have hS0_empty : S0 = ∅ := by
    by_contra hne0
    rw [← ne_eq, ← Finset.nonempty_iff_ne_empty] at hne0
    by_cases hcard0_eq1 : S0.card = 1
    · let a0 : Fin l := ⟨0, by omega⟩
      let T : Finset (Fin n) := S0 ∪ S a0
      have hT_card : T.card = 1 + (S a0).card := by
        rw [Finset.card_union_of_disjoint (hdisj0 a0), hcard0_eq1]
      have hT_ge3 : 3 ≤ T.card := by
        have := hS_ge2 a0
        omega
      let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℝ (W '' (T : Set (Fin n)))
      have hU_eq : U = Submodule.span ℝ (W '' (S0 : Set (Fin n))) ⊔
          Submodule.span ℝ (W '' (S a0 : Set (Fin n))) := by
        dsimp only [U, T]
        rw [Finset.coe_union, Set.image_union, Submodule.span_union]
      have hU_dim : T.card ≤ Module.finrank ℝ U + 1 := by
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span ℝ (W '' (S0 : Set (Fin n))))
          (Submodule.span ℝ (W '' (S a0 : Set (Fin n))))
        rw [(horth0 a0).disjoint.eq_bot, finrank_bot, add_zero, ← hU_eq] at hdim
        have h0 := hcard0
        have ha := hcardS a0
        omega
      have hT_ortho : U ⟂
          Submodule.span ℝ (W '' ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n))) := by
        have hsub_rest : Finset.univ \ T ⊆ (Finset.univ.erase a0).biUnion S := by
          intro k hk
          rw [Finset.mem_sdiff] at hk
          have hk_cov : k ∈ S0 ∪ Finset.univ.biUnion S := by
            rw [hcov]
            exact Finset.mem_univ k
          rcases Finset.mem_union.mp hk_cov with hk0 | hkS
          · exact absurd (Finset.mem_union_left _ hk0) hk.2
          · rw [Finset.mem_biUnion] at hkS
            rcases hkS with ⟨a, _, hka⟩
            have ha_ne : a ≠ a0 := fun h ↦ hk.2 (Finset.mem_union_right _ (h ▸ hka))
            exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩, hka⟩
        have hspan_le : Submodule.span ℝ (W '' ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n))) ≤
            ⨆ (a) (_ : a ∈ Finset.univ.erase a0), Submodule.span ℝ (W '' (S a : Set (Fin n))) := by
          rw [← span_biUnion_eq_iSup_local]
          exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_rest))
        refine Submodule.IsOrtho.mono_right hspan_le ?_
        rw [hU_eq, Submodule.isOrtho_sup_left, Submodule.isOrtho_iSup_right]
        refine ⟨?_, ?_⟩
        · intro a
          rw [Submodule.isOrtho_iSup_right]
          intro _
          exact horth0 a
        · rw [Submodule.isOrtho_iSup_right]
          intro a
          rw [Submodule.isOrtho_iSup_right]
          intro ha
          exact horth a0 a (Finset.ne_of_mem_erase ha).symm
      have hnot_simp : ¬ IsOriginRegularSimplex T W := by
        intro hsimp
        obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp hcard0_eq1
        obtain ⟨k1, hk1⟩ := Finset.card_pos.mp (by have := hS_ge2 a0; omega : 0 < (S a0).card)
        have hk0_S0 : k0 ∈ S0 := hk0 ▸ Finset.mem_singleton_self k0
        have hk01 : k0 ≠ k1 := fun h ↦ Finset.disjoint_left.mp (hdisj0 a0) hk0_S0 (h ▸ hk1)
        have hinner0 : ⟪W k0, W k1⟫_ℝ = 0 :=
          (horth0 a0).inner_eq
            (Submodule.subset_span ⟨k0, Finset.mem_coe.mpr hk0_S0, rfl⟩)
            (Submodule.subset_span ⟨k1, Finset.mem_coe.mpr hk1, rfl⟩)
        have hinner_simp := hsimp.2.2 k0 (Finset.mem_union_left _ hk0_S0)
          k1 (Finset.mem_union_right _ hk1) hk01
        rw [hinner0] at hinner_simp
        have hm1_pos : (0 : ℝ) < ((T.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith [inv_pos.mpr hm1_pos]
      obtain ⟨W', hW'_mem, hW'_lt⟩ := exists_strictly_better_softmaxCode_of_not_simplex
        hd hn_lo hn_hi hτ hW (by omega) hU_dim hT_ortho hT_ortho hnot_simp
      linarith [hmin W' hW'_mem]
    · have hS0_ge2 : 2 ≤ S0.card := by
        have := Finset.card_pos.mpr hne0
        omega
      let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℝ (W '' (S0 : Set (Fin n)))
      have hU_dim : S0.card ≤ Module.finrank ℝ U + 1 := by
        dsimp only [U]
        omega
      have hS0_ortho : U ⟂
          Submodule.span ℝ (W '' ((Finset.univ \ S0 : Finset (Fin n)) : Set (Fin n))) := by
        have hsub_rest : Finset.univ \ S0 ⊆ Finset.univ.biUnion S := by
          intro k hk
          rw [Finset.mem_sdiff] at hk
          have hk_cov : k ∈ S0 ∪ Finset.univ.biUnion S := by
            rw [hcov]
            exact Finset.mem_univ k
          exact (Finset.mem_union.mp hk_cov).resolve_left hk.2
        have hspan_le :
            Submodule.span ℝ (W '' ((Finset.univ \ S0 : Finset (Fin n)) : Set (Fin n))) ≤
              ⨆ (a) (_ : a ∈ (Finset.univ : Finset (Fin l))),
                Submodule.span ℝ (W '' (S a : Set (Fin n))) := by
          rw [← span_biUnion_eq_iSup_local]
          exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_rest))
        refine Submodule.IsOrtho.mono_right hspan_le ?_
        rw [Submodule.isOrtho_iSup_right]
        intro a
        rw [Submodule.isOrtho_iSup_right]
        intro _
        exact horth0 a
      have hnot_simp : ¬ IsOriginRegularSimplex S0 W :=
        fun hsimp ↦ card_ne_finrank_of_originRegularSimplex hsimp hcard0
      obtain ⟨W', hW'_mem, hW'_lt⟩ := exists_strictly_better_softmaxCode_of_not_simplex
        hd hn_lo hn_hi hτ hW hS0_ge2 hU_dim hS0_ortho hS0_ortho hnot_simp
      linarith [hmin W' hW'_mem]
  have hspan_top : Submodule.span ℝ (Set.range W) = ⊤ := by
    by_contra hne_top
    let V_all : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range W)
    have hV_lt : Module.finrank ℝ V_all < d := by
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
      rwa [finrank_top, finrank_euclideanSpace_fin] at hlt
    have horth_sum := Submodule.finrank_add_finrank_orthogonal V_all
    rw [finrank_euclideanSpace_fin] at horth_sum
    have horth_pos : 1 ≤ Module.finrank ℝ V_allᗮ := by omega
    let a0 : Fin l := ⟨0, by omega⟩
    let a1 : Fin l := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := by
      intro h
      have := congrArg Fin.val h
      dsimp [a0, a1] at this
      omega
    let T : Finset (Fin n) := S a0 ∪ S a1
    have hT_card : T.card = (S a0).card + (S a1).card :=
      Finset.card_union_of_disjoint (hdisj a0 a1 ha01)
    have hT_ge4 : 4 ≤ T.card := by
      have h0 := hS_ge2 a0
      have h1 := hS_ge2 a1
      omega
    let VT : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (W '' (T : Set (Fin n)))
    have hVT_eq : VT = Submodule.span ℝ (W '' (S a0 : Set (Fin n))) ⊔
        Submodule.span ℝ (W '' (S a1 : Set (Fin n))) := by
      dsimp only [VT, T]
      rw [Finset.coe_union, Set.image_union, Submodule.span_union]
    have hVT_dim : Module.finrank ℝ VT =
        Module.finrank ℝ (Submodule.span ℝ (W '' (S a0 : Set (Fin n)))) +
          Module.finrank ℝ (Submodule.span ℝ (W '' (S a1 : Set (Fin n)))) := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℝ (W '' (S a0 : Set (Fin n))))
        (Submodule.span ℝ (W '' (S a1 : Set (Fin n))))
      rw [(horth a0 a1 ha01).disjoint.eq_bot, finrank_bot, add_zero, ← hVT_eq] at hdim
      exact hdim
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := VT ⊔ V_allᗮ
    have hVT_le_Vall : VT ≤ V_all :=
      Submodule.span_mono (Set.image_subset_range W (T : Set (Fin n)))
    have hVT_ortho_perp : VT ⟂ V_allᗮ :=
      (Submodule.isOrtho_orthogonal_right V_all).mono_left hVT_le_Vall
    have hU_dim : T.card ≤ Module.finrank ℝ U + 1 := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq VT V_allᗮ
      rw [hVT_ortho_perp.disjoint.eq_bot, finrank_bot, add_zero] at hdim
      have h0 := hcardS a0
      have h1 := hcardS a1
      dsimp only [U]
      omega
    let restIdx : Finset (Fin l) := (Finset.univ.erase a0).erase a1
    have hsub_rest : Finset.univ \ T ⊆ restIdx.biUnion S := by
      intro k hk
      rw [Finset.mem_sdiff] at hk
      have hk_cov : k ∈ Finset.univ.biUnion S := by
        have h := hcov
        rw [hS0_empty, Finset.empty_union] at h
        rw [h]
        exact Finset.mem_univ k
      rw [Finset.mem_biUnion] at hk_cov
      rcases hk_cov with ⟨a, _, hka⟩
      have ha_ne0 : a ≠ a0 := fun h ↦ hk.2 (Finset.mem_union_left _ (h ▸ hka))
      have ha_ne1 : a ≠ a1 := fun h ↦ hk.2 (Finset.mem_union_right _ (h ▸ hka))
      refine Finset.mem_biUnion.mpr ⟨a, ?_, hka⟩
      exact Finset.mem_erase.mpr ⟨ha_ne1, Finset.mem_erase.mpr ⟨ha_ne0, Finset.mem_univ a⟩⟩
    let W_rest : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      ⨆ (a) (_ : a ∈ restIdx), Submodule.span ℝ (W '' (S a : Set (Fin n)))
    have hspan_rest_le :
        Submodule.span ℝ (W '' ((Finset.univ \ T : Finset (Fin n)) : Set (Fin n))) ≤ W_rest := by
      dsimp only [W_rest]
      rw [← span_biUnion_eq_iSup_local]
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_rest))
    have hVT_ortho_rest : VT ⟂ W_rest := by
      rw [hVT_eq, Submodule.isOrtho_sup_left]
      refine ⟨?_, ?_⟩
      · rw [Submodule.isOrtho_iSup_right]
        intro a
        rw [Submodule.isOrtho_iSup_right]
        intro ha
        have ha_ne0 : a ≠ a0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
        exact horth a0 a ha_ne0.symm
      · rw [Submodule.isOrtho_iSup_right]
        intro a
        rw [Submodule.isOrtho_iSup_right]
        intro ha
        have ha_ne1 : a ≠ a1 := (Finset.mem_erase.mp ha).1
        exact horth a1 a ha_ne1.symm
    have hW_rest_le_Vall : W_rest ≤ V_all := by
      dsimp only [W_rest]
      rw [← span_biUnion_eq_iSup_local]
      exact Submodule.span_mono (Set.image_subset_range W _)
    have hU_ortho_rest : U ⟂ W_rest := by
      dsimp only [U]
      rw [Submodule.isOrtho_sup_left]
      exact ⟨hVT_ortho_rest,
        (Submodule.isOrtho_orthogonal_right V_all).symm.mono_right hW_rest_le_Vall⟩
    have hnot_simp : ¬ IsOriginRegularSimplex T W := by
      intro hsimp
      obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by have := hS_ge2 a0; omega : 0 < (S a0).card)
      obtain ⟨k1, hk1⟩ := Finset.card_pos.mp (by have := hS_ge2 a1; omega : 0 < (S a1).card)
      have hk01 : k0 ≠ k1 := fun h ↦ Finset.disjoint_left.mp (hdisj a0 a1 ha01) hk0 (h ▸ hk1)
      have hinner0 : ⟪W k0, W k1⟫_ℝ = 0 :=
        (horth a0 a1 ha01).inner_eq
          (Submodule.subset_span ⟨k0, Finset.mem_coe.mpr hk0, rfl⟩)
          (Submodule.subset_span ⟨k1, Finset.mem_coe.mpr hk1, rfl⟩)
      have hinner_simp := hsimp.2.2 k0 (Finset.mem_union_left _ hk0)
        k1 (Finset.mem_union_right _ hk1) hk01
      rw [hinner0] at hinner_simp
      have hm1_pos : (0 : ℝ) < ((T.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith [inv_pos.mpr hm1_pos]
    obtain ⟨W', hW'_mem, hW'_lt⟩ := exists_strictly_better_softmaxCode_of_not_simplex hd hn_lo hn_hi
      hτ hW (by omega) hU_dim (hU_ortho_rest.mono_right hspan_rest_le)
      (hVT_ortho_rest.mono_right hspan_rest_le) hnot_simp
    linarith [hmin W' hW'_mem]
  have hl_eq : l = n - d := by
    have hcov_S : Finset.univ.biUnion S = Finset.univ := by
      have h := hcov
      rw [hS0_empty, Finset.empty_union] at h
      exact h
    have hn_sum : n = ∑ a : Fin l, (S a).card := by
      have h1 : (Finset.univ.biUnion S).card = n := by
        rw [hcov_S, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_biUnion fun a _ b _ hab ↦ hdisj a b hab] at h1
      exact h1.symm
    have hspan_range : Submodule.span ℝ (Set.range W) =
        ⨆ (a) (_ : a ∈ (Finset.univ : Finset (Fin l))),
          Submodule.span ℝ (W '' (S a : Set (Fin n))) := by
      rw [← span_biUnion_eq_iSup_local, hcov_S, Finset.coe_univ, Set.image_univ]
    have hd_sum : d = ∑ a : Fin l,
        Module.finrank ℝ (Submodule.span ℝ (W '' (S a : Set (Fin n)))) := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = d := by
        rw [hspan_top, finrank_top, finrank_euclideanSpace_fin]
      rw [hspan_range,
        finrank_iSup_eq_sum_ortho_local Finset.univ _
          fun a _ b _ hab ↦ horth a b hab] at h1
      exact h1.symm
    have hsum_S : ∑ a : Fin l, (S a).card =
        (∑ a : Fin l, Module.finrank ℝ (Submodule.span ℝ (W '' (S a : Set (Fin n))))) + l := by
      simp [hcardS, Finset.sum_add_distrib]
    omega
  exact ⟨hS0_empty, hspan_top, hl_eq⟩

/-! ### 3. Theorem 12: Low- and High-Entropy Regimes -/

private lemma exists_finset_partition_of_sum_eq {l N : ℕ} (sz : Fin l → ℕ)
    (hsum : ∑ a : Fin l, sz a = N) :
    ∃ B : Fin l → Finset (Fin N),
      (∀ a b : Fin l, a ≠ b → Disjoint (B a) (B b)) ∧
      Finset.univ.biUnion B = Finset.univ ∧
      ∀ a : Fin l, (B a).card = sz a := by
  classical
  let pref : Fin l → ℕ := fun a ↦ ∑ b ∈ Finset.univ.filter (fun b : Fin l ↦ b < a), sz b
  have hpref_add_le : ∀ a : Fin l, pref a + sz a ≤ N := by
    intro a
    let T : Finset (Fin l) := insert a (Finset.univ.filter (fun b : Fin l ↦ b < a))
    have ha_not_mem : a ∉ Finset.univ.filter (fun b : Fin l ↦ b < a) := by simp
    have hsum_T : ∑ b ∈ T, sz b = pref a + sz a := by
      rw [Finset.sum_insert ha_not_mem]
      dsimp only [pref]
      omega
    have hle : ∑ b ∈ T, sz b ≤ ∑ b : Fin l, sz b :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ T)
    omega
  have hpref_mono : ∀ {a b : Fin l}, a < b → pref a + sz a ≤ pref b := by
    intro a b hab
    let Ta : Finset (Fin l) := insert a (Finset.univ.filter (fun c : Fin l ↦ c < a))
    let Tb : Finset (Fin l) := Finset.univ.filter (fun c : Fin l ↦ c < b)
    have hsub : Ta ⊆ Tb := by
      intro c hc
      simp only [Ta, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Tb, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hc with rfl | hca
      · exact hab
      · exact lt_trans hca hab
    have ha_not_mem : a ∉ Finset.univ.filter (fun c : Fin l ↦ c < a) := by simp
    have hsum_Ta : ∑ c ∈ Ta, sz c = pref a + sz a := by
      rw [Finset.sum_insert ha_not_mem]
      dsimp only [pref]
      omega
    have hle : ∑ c ∈ Ta, sz c ≤ ∑ c ∈ Tb, sz c := Finset.sum_le_sum_of_subset hsub
    dsimp only [pref, Tb] at hsum_Ta hle ⊢
    linarith
  let B : Fin l → Finset (Fin N) :=
    fun a ↦ Finset.univ.filter fun k : Fin N ↦ pref a ≤ k.1 ∧ k.1 < pref a + sz a
  have hB_disj : ∀ a b : Fin l, a ≠ b → Disjoint (B a) (B b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro k hka hkb
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hka hkb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have := hpref_mono hlt
      omega
    · exact hab rfl
    · have := hpref_mono hgt
      omega
  have hB_card : ∀ a : Fin l, (B a).card = sz a := by
    intro a
    have hbound := hpref_add_le a
    have hcard_eq : (B a).card = (Finset.univ : Finset (Fin (sz a))).card := by
      refine Finset.card_bij (fun k _ ↦ (⟨k.1 - pref a, by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ‹k ∈ B a›
          omega⟩ : Fin (sz a))) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have hv : k₁.1 - pref a = k₂.1 - pref a := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨pref a + i.1, by omega⟩, ?_, ?_⟩
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · ext
          simp
    simpa using hcard_eq
  have hB_cov : Finset.univ.biUnion B = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_biUnion fun a _ b _ hab ↦ hB_disj a b hab]
    simp_rw [hB_card]
    rw [hsum, Finset.card_univ, Fintype.card_fin]
  exact ⟨B, hB_disj, hB_cov, hB_card⟩

private noncomputable def coordSubspace {d : ℕ} (I : Finset (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ ((fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) '' (I : Set (Fin d)))

private lemma finrank_coordSubspace {d : ℕ} (I : Finset (Fin d)) :
    Module.finrank ℝ (coordSubspace I) = I.card := by
  let f : I → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i.1 (1 : ℝ)
  have hlin : LinearIndependent ℝ f := by
    have hstd : LinearIndependent ℝ (EuclideanSpace.basisFun (Fin d) ℝ) :=
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent
    have heq : f = (EuclideanSpace.basisFun (Fin d) ℝ) ∘ Subtype.val := by
      ext i
      simp [f, EuclideanSpace.basisFun_apply]
    rw [heq]
    exact hstd.comp Subtype.val Subtype.val_injective
  have hspan_eq : coordSubspace I = Submodule.span ℝ (Set.range f) := by
    dsimp only [coordSubspace, f]
    congr 1
    ext x
    simp
  rw [hspan_eq, finrank_span_eq_card hlin, Fintype.card_coe]

private lemma coordSubspace_ortho_of_disjoint {d : ℕ} {I J : Finset (Fin d)}
    (hdisj : Disjoint I J) :
    coordSubspace I ⟂ coordSubspace J := by
  dsimp only [coordSubspace]
  rw [Submodule.isOrtho_span]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_coe.mpr hi) (h ▸ Finset.mem_coe.mpr hj)
  rw [EuclideanSpace.inner_single_left]
  simp [hij]

private lemma exists_orthogonal_simplices_realizing_dims {d n l : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d) (hl : l = n - d)
    {d' : Fin l → ℕ} (hd'_pos : ∀ a : Fin l, 1 ≤ d' a) (hd'_sum : ∑ a : Fin l, d' a = d) :
    ∃ W' ∈ softmaxCodes d n,
      ∀ τ : ℝ, 0 < τ →
        selfCrossEntropyLoss τ W' =
          (n : ℝ)⁻¹ * (∑ a : Fin l, scalarBatchObj n τ (d' a)) - 1 / τ := by
  classical
  have hn_pos : 0 < n := by omega
  obtain ⟨I, hI_disj, _, hI_card⟩ := exists_finset_partition_of_sum_eq d' hd'_sum
  let szB : Fin l → ℕ := fun a ↦ d' a + 1
  have hszB_sum : ∑ a : Fin l, szB a = n := by
    calc ∑ a : Fin l, szB a = (∑ a : Fin l, d' a) + l := by
          simp [szB, Finset.sum_add_distrib]
      _ = d + (n - d) := by rw [hd'_sum, hl]
      _ = n := by omega
  obtain ⟨B, hB_disj, hB_cov, hB_card⟩ := exists_finset_partition_of_sum_eq szB hszB_sum
  let U : Fin l → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun a ↦ coordSubspace (I a)
  have hU_dim : ∀ a : Fin l, Module.finrank ℝ (U a) = d' a :=
    fun a ↦ (finrank_coordSubspace (I a)).trans (hI_card a)
  have hU_ortho : ∀ a b : Fin l, a ≠ b → U a ⟂ U b :=
    fun a b hab ↦ coordSubspace_ortho_of_disjoint (hI_disj a b hab)
  have hex_simp : ∀ a : Fin l,
      ∃ y : Fin (d' a + 1) → EuclideanSpace ℝ (Fin d),
        (∀ m : Fin (d' a + 1), y m ∈ U a) ∧
        (∀ m : Fin (d' a + 1), ‖y m‖ = 1) ∧
        (∀ m₁ m₂ : Fin (d' a + 1), m₁ ≠ m₂ → ⟪y m₁, y m₂⟫_ℝ = -((d' a : ℕ) : ℝ)⁻¹) := by
    intro a
    have hk2 : 2 ≤ d' a + 1 := by have := hd'_pos a; omega
    have hdim : d' a + 1 ≤ Module.finrank ℝ (U a) + 1 := by rw [hU_dim a]
    obtain ⟨y, hy1, hy2, hy3⟩ := exists_originRegularSimplex_in_subspace hk2 (U a) hdim
    refine ⟨y, hy1, hy2, fun m₁ m₂ hm ↦ ?_⟩
    simpa using hy3 m₁ m₂ hm
  choose y hy_mem hy_norm hy_inner using hex_simp
  let eB : ∀ a : Fin l, Fin (d' a + 1) ≃ B a :=
    fun a ↦ (finCongr (hB_card a)).symm.trans (B a).equivFin.symm
  have hmem_unique : ∀ k : Fin n, ∃! a : Fin l, k ∈ B a := by
    intro k
    have hk_cov : k ∈ Finset.univ.biUnion B := by
      rw [hB_cov]
      exact Finset.mem_univ k
    rw [Finset.mem_biUnion] at hk_cov
    rcases hk_cov with ⟨a, _, hka⟩
    exact ⟨a, hka, fun b hkb ↦ by_contra fun hba ↦
      Finset.disjoint_left.mp (hB_disj b a hba) hkb hka⟩
  let blk : Fin n → Fin l := fun k ↦ (hmem_unique k).choose
  have hblk_mem : ∀ k : Fin n, k ∈ B (blk k) := fun k ↦ (hmem_unique k).choose_spec.1
  have hblk_eq : ∀ {a : Fin l} {k : Fin n}, k ∈ B a → blk k = a :=
    fun {a k} hk ↦ ((hmem_unique k).choose_spec.2 a hk).symm
  let W' : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ y (blk k) ((eB (blk k)).symm ⟨k, hblk_mem k⟩)
  have hW'_eval : ∀ {a : Fin l} {k : Fin n} (hk : k ∈ B a),
      W' k = y a ((eB a).symm ⟨k, hk⟩) := by
    intro a k hk
    have hbk : blk k = a := hblk_eq hk
    dsimp only [W']
    cases hbk
    rfl
  have hW'_cfg : IsSphericalConfig W' := fun k ↦ hy_norm (blk k) _
  have hW'_inner_nonpos : ∀ i j : Fin n, i ≠ j → ⟪W' i, W' j⟫_ℝ ≤ 0 := by
    intro i j hij
    by_cases hblk : blk i = blk j
    · let a := blk i
      have hiB : i ∈ B a := hblk_mem i
      have hjB : j ∈ B a := by
        have hj0 := hblk_mem j
        rwa [← hblk] at hj0
      rw [hW'_eval hiB, hW'_eval hjB]
      have hne_idx : (eB a).symm ⟨i, hiB⟩ ≠ (eB a).symm ⟨j, hjB⟩ := by
        intro h
        apply hij
        have hsub := congrArg (eB a) h
        simp only [Equiv.apply_symm_apply] at hsub
        exact congrArg Subtype.val hsub
      rw [hy_inner a _ _ hne_idx]
      have hda_pos : (0 : ℝ) < (d' a : ℝ) := Nat.cast_pos.mpr (hd'_pos a)
      linarith [inv_pos.mpr hda_pos]
    · have horth0 : ⟪W' i, W' j⟫_ℝ = 0 :=
        (hU_ortho (blk i) (blk j) hblk).inner_eq (hy_mem (blk i) _) (hy_mem (blk j) _)
      linarith
  have hW'_α : sphericalMaxInner W' = 0 := by
    have hle : sphericalMaxInner W' ≤ 0 :=
      (sphericalMaxInner_le_iff (by omega) W' 0).mpr hW'_inner_nonpos
    exact le_antisymm hle ((rankin_orthoplex_bound hd hn_lo).1 W' hW'_cfg)
  have hW'_min : IsSphericalCodeMin W' := ⟨hW'_cfg, fun Y hY ↦ by
    rw [hW'_α]
    exact (rankin_orthoplex_bound hd hn_lo).1 Y hY⟩
  have hW'_mem : W' ∈ softmaxCodes d n :=
    mem_softmaxCodes_iff.mpr ((isSoftmaxCode_iff_isSphericalCodeMin hd hn_lo hn_hi W').mpr hW'_min)
  have hW'_ortho : ∀ a b : Fin l, a ≠ b →
      Submodule.span ℝ (W' '' (B a : Set (Fin n))) ⟂
        Submodule.span ℝ (W' '' (B b : Set (Fin n))) := by
    intro a b hab
    refine (hU_ortho a b hab).mono (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, hk, rfl⟩
      rw [hW'_eval (Finset.mem_coe.mp hk)]
      exact hy_mem a _
    · rintro _ ⟨k, hk, rfl⟩
      rw [hW'_eval (Finset.mem_coe.mp hk)]
      exact hy_mem b _
  refine ⟨W', hW'_mem, fun τ hτ ↦ ?_⟩
  rw [selfCrossEntropyLoss_eq_sum_finsetBatchLoss hn_pos hW'_cfg hB_disj hB_cov hW'_ortho]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hB_card a]
  have hcardBa : (B a).card = d' a + 1 := hB_card a
  have hsimp_a : IsOriginRegularSimplex (B a) W' := by
    refine ⟨by have := hd'_pos a; omega, fun k _ ↦ hW'_cfg k, fun i hi j hj hij ↦ ?_⟩
    rw [hW'_eval hi, hW'_eval hj]
    have hne_idx : (eB a).symm ⟨i, hi⟩ ≠ (eB a).symm ⟨j, hj⟩ := by
      intro h
      apply hij
      have hsub := congrArg (eB a) h
      simp only [Equiv.apply_symm_apply] at hsub
      exact congrArg Subtype.val hsub
    rw [hy_inner a _ _ hne_idx, hcardBa]
    simp
  have hmn : d' a + 1 ≤ n := by
    have : d' a ≤ d := by
      rw [← hd'_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    omega
  exact finsetBatchLoss_eq_scalarBatchObj hmn hτ hcardBa hW'_cfg hsimp_a

/-- Non-vacuity witness for Lemma 14 (`selfCrossEntropyLoss_minimizer_empty_S0`) and Theorem 12
(`low_high_entropy_regimes`) in $(d, n) = (2, 4)$ at $\tau = 1$. -/
theorem exists_selfCrossEntropyLoss_minimizer_witness :
    ∃ (W : Fin 4 → EuclideanSpace ℝ (Fin 2)) (l : ℕ) (S0 : Finset (Fin 4))
      (S : Fin l → Finset (Fin 4)),
      W ∈ softmaxCodes 2 4 ∧
      (∀ W' ∈ softmaxCodes 2 4,
        selfCrossEntropyLoss 1 W ≤ selfCrossEntropyLoss 1 W') ∧
      4 - 2 ≤ l ∧
      (∀ a : Fin l, Disjoint S0 (S a)) ∧
      (∀ a b : Fin l, a ≠ b → Disjoint (S a) (S b)) ∧
      S0 ∪ Finset.univ.biUnion S = Finset.univ ∧
      S0.card = Module.finrank ℝ (Submodule.span ℝ (W '' (S0 : Set (Fin 4)))) ∧
      (∀ a : Fin l,
        (S a).card = Module.finrank ℝ (Submodule.span ℝ (W '' (S a : Set (Fin 4)))) + 1) ∧
      (∀ a : Fin l,
        Submodule.span ℝ (W '' (S0 : Set (Fin 4))) ⟂
          Submodule.span ℝ (W '' (S a : Set (Fin 4)))) ∧
      (∀ a b : Fin l, a ≠ b →
        Submodule.span ℝ (W '' (S a : Set (Fin 4))) ⟂
          Submodule.span ℝ (W '' (S b : Set (Fin 4)))) := by
  obtain ⟨W, hW_mem, hW_min⟩ :=
    exists_selfCrossEntropyLoss_minimizer_on_softmaxCodes (by decide : 1 ≤ 2) 4 1
  have hW_code : IsSoftmaxCode W := mem_softmaxCodes_iff.mp hW_mem
  have hW_smin : IsSphericalCodeMin W :=
    (isSoftmaxCode_iff_isSphericalCodeMin (by decide) (by decide) (by decide) W).mp hW_code
  obtain ⟨Y₀, hY₀_cfg, hY₀_α⟩ :=
    (rankin_orthoplex_bound (by decide : 2 ≤ 2) (by decide : 2 + 2 ≤ 4)).2.mpr
      (by decide : 4 ≤ 2 * 2)
  have hW_α : sphericalMaxInner W = 0 :=
    le_antisymm (hY₀_α ▸ hW_smin.2 Y₀ hY₀_cfg)
      ((rankin_orthoplex_bound (by decide) (by decide)).1 W hW_code.1)
  obtain ⟨l, S0, S, hl, hdisj0, hdisj, hcov, hcard0, hcardS, horth0, horth⟩ :=
    orthoplex_structure_theorem (by decide : 2 ≤ 2) (by decide : 2 + 2 ≤ 4)
      (by decide : 4 ≤ 2 * 2) hW_code.1 hW_α
  exact ⟨W, l, S0, S, hW_mem, hW_min, hl, hdisj0, hdisj, hcov, hcard0, hcardS, horth0, horth⟩

/-! ### 3. Theorem 12: Low- and High-Entropy Regimes -/

private lemma ortho_sdiff_of_partition {d n l : ℕ} {W : Fin n → EuclideanSpace ℝ (Fin d)}
    {S : Fin l → Finset (Fin n)} (hcov : Finset.univ.biUnion S = Finset.univ)
    (horth : ∀ a b : Fin l, a ≠ b →
      Submodule.span ℝ (W '' (S a : Set (Fin n))) ⟂
        Submodule.span ℝ (W '' (S b : Set (Fin n)))) (a : Fin l) :
    Submodule.span ℝ (W '' (S a : Set (Fin n))) ⟂
      Submodule.span ℝ (W '' ((Finset.univ \ S a : Finset (Fin n)) : Set (Fin n))) := by
  have hsub_rest : Finset.univ \ S a ⊆ (Finset.univ.erase a).biUnion S := by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    rcases Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ k) with ⟨b, _, hkb⟩
    exact Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_erase.mpr ⟨fun h ↦ hk.2 (h ▸ hkb), Finset.mem_univ b⟩, hkb⟩
  have hspan_rest_le :
      Submodule.span ℝ (W '' ((Finset.univ \ S a : Finset (Fin n)) : Set (Fin n))) ≤
        ⨆ (b) (_ : b ∈ Finset.univ.erase a), Submodule.span ℝ (W '' (S b : Set (Fin n))) := by
    rw [← span_biUnion_eq_iSup_local]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_rest))
  refine Submodule.IsOrtho.mono_right hspan_rest_le ?_
  rw [Submodule.isOrtho_iSup_right]; intro b
  rw [Submodule.isOrtho_iSup_right]; intro hb
  exact horth a b (Finset.ne_of_mem_erase hb).symm

private lemma finrank_span_of_originRegularSimplex {d n : ℕ} {S : Finset (Fin n)}
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hS : IsOriginRegularSimplex S W) :
    Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n)))) = S.card - 1 := by
  classical
  have hk : 2 ≤ S.card := hS.1
  have hne : Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n)))) ≠ S.card :=
    (card_ne_finrank_of_originRegularSimplex hS).symm
  have hle : Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n)))) ≤ S.card := by
    have himg : (W '' (S : Set (Fin n))).toFinset = S.image W := by ext x; simp
    calc Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n))))
        ≤ (W '' (S : Set (Fin n))).toFinset.card := finrank_span_le_card _
      _ ≤ S.card := by rw [himg]; exact Finset.card_image_le
  let e : Fin S.card ≃ S := S.equivFin.symm
  let y : Fin S.card → EuclideanSpace ℝ (Fin d) := fun i ↦ W (e i).1
  have hy_norm : ∀ i : Fin S.card, ‖y i‖ = 1 := fun i ↦ hS.2.1 (e i).1 (e i).2
  have hy_inner : ∀ i j : Fin S.card, i ≠ j →
      ⟪y i, y j⟫_ℝ = -((S.card - 1 : ℕ) : ℝ)⁻¹ := fun i j hij ↦
    hS.2.2 (e i).1 (e i).2 (e j).1 (e j).2 fun h ↦ hij (e.injective (Subtype.ext h))
  let i₀ : Fin S.card := ⟨0, by omega⟩
  let t : Finset (Fin S.card) := Finset.univ.erase i₀
  have ht_card : t.card = S.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hm1_pos : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlin : LinearIndependent ℝ (fun i : t ↦ y i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnorm_sq : ‖∑ i : t, c i • y i.1‖ ^ 2 = 0 := by rw [hc, norm_zero]; norm_num
    have hquad : ‖∑ i : t, c i • y i.1‖ ^ 2 =
        (1 + ((S.card - 1 : ℕ) : ℝ)⁻¹) * ∑ i : t, c i ^ 2 -
          ((S.card - 1 : ℕ) : ℝ)⁻¹ * (∑ i : t, c i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hrow : ∀ i : t, ⟪c i • y i.1, ∑ j : t, c j • y j.1⟫_ℝ =
          (1 + ((S.card - 1 : ℕ) : ℝ)⁻¹) * c i ^ 2 -
            ((S.card - 1 : ℕ) : ℝ)⁻¹ * (c i * ∑ j : t, c j) := by
        intro i
        rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hy_norm i.1, one_pow, mul_one]
        have hoff : ∑ j ∈ Finset.univ.erase i, ⟪c i • y i.1, c j • y j.1⟫_ℝ =
            ∑ j ∈ Finset.univ.erase i, c i * c j * (-((S.card - 1 : ℕ) : ℝ)⁻¹) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hji : j.1 ≠ i.1 := fun h ↦ Finset.ne_of_mem_erase hj (Subtype.ext h)
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
              hy_inner i.1 j.1 hji.symm]; ring
        have hsum_j : ∑ j ∈ Finset.univ.erase i, c i * c j =
            c i * (∑ j : t, c j) - c i * c i := by
          rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)]; ring
        rw [hoff, ← Finset.sum_mul, hsum_j]; ring
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul]; ring
    let u : EuclideanSpace ℝ t := (WithLp.equiv 2 (t → ℝ)).symm fun _ ↦ 1
    let v : EuclideanSpace ℝ t := (WithLp.equiv 2 (t → ℝ)).symm c
    have hcs : (∑ i : t, c i) ^ 2 ≤ ((S.card - 1 : ℕ) : ℝ) * ∑ i : t, c i ^ 2 := by
      have huv : ⟪u, v⟫_ℝ = ∑ i : t, c i := by simp [u, v, PiLp.inner_apply]
      have hu : ‖u‖ ^ 2 = ((S.card - 1 : ℕ) : ℝ) := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [u, ht_card]
      have hv : ‖v‖ ^ 2 = ∑ i : t, c i ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [v, sq]
      have hle_uv : ⟪u, v⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        have habs := abs_real_inner_le_norm u v
        nlinarith [sq_abs ⟪u, v⟫_ℝ, abs_nonneg ⟪u, v⟫_ℝ, norm_nonneg u, norm_nonneg v]
      rw [huv, hu, hv] at hle_uv
      exact hle_uv
    have hmul : ((S.card - 1 : ℕ) : ℝ)⁻¹ * (∑ i : t, c i) ^ 2 ≤ ∑ i : t, c i ^ 2 := by
      calc ((S.card - 1 : ℕ) : ℝ)⁻¹ * (∑ i : t, c i) ^ 2
          ≤ ((S.card - 1 : ℕ) : ℝ)⁻¹ * (((S.card - 1 : ℕ) : ℝ) * ∑ i : t, c i ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hm1_pos.le)
        _ = ∑ i : t, c i ^ 2 := by field_simp
    have hsum_sq_eq : ∑ i : t, c i ^ 2 = 0 := by
      have hnonneg : 0 ≤ ∑ i : t, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
      nlinarith [inv_pos.mpr hm1_pos]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)] at hsum_sq_eq
    exact fun i ↦ sq_eq_zero_iff.mp (hsum_sq_eq i (Finset.mem_univ i))
  have hsub : Submodule.span ℝ (Set.range (fun i : t ↦ y i.1)) ≤
      Submodule.span ℝ (W '' (S : Set (Fin n))) :=
    Submodule.span_mono <| by rintro _ ⟨i, rfl⟩; exact ⟨(e i.1).1, Finset.mem_coe.mpr (e i.1).2,
      rfl⟩
  have hge : S.card - 1 ≤ Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n)))) := by
    calc S.card - 1 = Fintype.card t := by rw [Fintype.card_coe, ht_card]
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : t ↦ y i.1))) :=
          (finrank_span_eq_card hlin).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n)))) :=
        Submodule.finrank_mono hsub
  omega

private lemma selfCrossEntropyLoss_eq_of_isLowEntropySoftmaxCode {d n p : ℕ}
    {τ : ℝ} (hτ : 0 < τ) {W : Fin n → EuclideanSpace ℝ (Fin d)}
    (hW : IsLowEntropySoftmaxCode p W) :
    selfCrossEntropyLoss τ W =
      (n : ℝ)⁻¹ * (scalarBatchObj n τ ((2 * d - n + 1 : ℕ) : ℝ) +
        ((n - d - 1 : ℕ) : ℝ) * scalarBatchObj n τ 1) - 1 / τ := by
  classical
  obtain ⟨hW_code, S_simp, S_orth, hdisj_so, hcov_so, hcard_simp, hsimp, horthplex, hortho_so,
    hspan_top⟩ := hW
  obtain ⟨r, P, hr1, hP_disj, hP_cov, hP_simp, hP_ortho⟩ := horthplex
  have hp2 : 2 ≤ p := hcard_simp ▸ hsimp.1
  let B : Fin (r + 1) → Finset (Fin n) := Fin.cases S_simp P
  have hB_disj : ∀ a b : Fin (r + 1), a ≠ b → Disjoint (B a) (B b) := by
    intro a b hab
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => exact (hab rfl).elim
      | succ b' =>
        refine Disjoint.mono_right ?_ hdisj_so
        rw [← hP_cov]; exact Finset.subset_biUnion_of_mem P (Finset.mem_univ b')
    | succ a' => induction b using Fin.cases with
      | zero =>
        refine Disjoint.mono_left ?_ hdisj_so.symm
        rw [← hP_cov]; exact Finset.subset_biUnion_of_mem P (Finset.mem_univ a')
      | succ b' => exact hP_disj a' b' fun h ↦ hab (congrArg Fin.succ h)
  have hB_cov : Finset.univ.biUnion B = Finset.univ := by
    ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases Finset.mem_union.mp (hcov_so ▸ Finset.mem_univ k) with hk0 | hk1
    · exact ⟨0, hk0⟩
    · rcases Finset.mem_biUnion.mp (hP_cov ▸ hk1) with ⟨a', _, hka⟩; exact ⟨a'.succ, hka⟩
  have hB_ortho : ∀ a b : Fin (r + 1), a ≠ b →
      Submodule.span ℝ (W '' (B a : Set (Fin n))) ⟂
        Submodule.span ℝ (W '' (B b : Set (Fin n))) := by
    intro a b hab
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => exact (hab rfl).elim
      | succ b' =>
        refine hortho_so.mono_right (Submodule.span_mono (Set.image_mono
          (Finset.coe_subset.mpr ?_)))
        rw [← hP_cov]; exact Finset.subset_biUnion_of_mem P (Finset.mem_univ b')
    | succ a' => induction b using Fin.cases with
      | zero =>
        refine hortho_so.symm.mono_left (Submodule.span_mono (Set.image_mono
          (Finset.coe_subset.mpr ?_)))
        rw [← hP_cov]; exact Finset.subset_biUnion_of_mem P (Finset.mem_univ a')
      | succ b' => exact hP_ortho a' b' fun h ↦ hab (congrArg Fin.succ h)
  have hn_eq : n = p + 2 * r := by
    have h1 : (Finset.univ.biUnion B).card = n := by
      rw [hB_cov, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_biUnion fun a _ b _ hab ↦ hB_disj a b hab, Fin.sum_univ_succ] at h1
    simp only [B, Fin.cases_zero, Fin.cases_succ, hcard_simp] at h1
    have hP_sum : ∑ a' : Fin r, (P a').card = 2 * r := by
      simp [fun a' ↦ (hP_simp a').2, mul_comm]
    omega
  have hd_eq : d = (p - 1) + r := by
    have hspan_range : Submodule.span ℝ (Set.range W) =
        ⨆ (a) (_ : a ∈ (Finset.univ : Finset (Fin (r + 1)))),
          Submodule.span ℝ (W '' (B a : Set (Fin n))) := by
      rw [← span_biUnion_eq_iSup_local, hB_cov, Finset.coe_univ, Set.image_univ]
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = d := by
      rw [hspan_top, finrank_top, finrank_euclideanSpace_fin]
    rw [hspan_range, finrank_iSup_eq_sum_ortho_local Finset.univ _
      fun a _ b _ hab ↦ hB_ortho a b hab, Fin.sum_univ_succ] at h1
    have h0_dim : Module.finrank ℝ (Submodule.span ℝ (W '' (B 0 : Set (Fin n)))) = p - 1 := by
      change Module.finrank ℝ (Submodule.span ℝ (W '' (S_simp : Set (Fin n)))) = p - 1
      rw [finrank_span_of_originRegularSimplex hsimp, hcard_simp]
    have hsucc_dim : ∀ a' : Fin r,
        Module.finrank ℝ (Submodule.span ℝ (W '' (B a'.succ : Set (Fin n)))) = 1 := by
      intro a'
      change Module.finrank ℝ (Submodule.span ℝ (W '' (P a' : Set (Fin n)))) = 1
      rw [finrank_span_of_originRegularSimplex (hP_simp a').1, (hP_simp a').2]
    rw [h0_dim] at h1
    simp_rw [hsucc_dim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h1
    omega
  have hr_eq : r = n - d - 1 := by omega
  have hn_pos : 0 < n := by omega
  rw [selfCrossEntropyLoss_eq_sum_finsetBatchLoss hn_pos hW_code.1 hB_disj hB_cov hB_ortho,
    Fin.sum_univ_succ]
  simp only [B, Fin.cases_zero, Fin.cases_succ]
  have h0 : finsetBatchLoss τ (((n - S_simp.card : ℕ) : ℝ) + Real.exp (1 / τ)) S_simp W =
      scalarBatchObj n τ ((2 * d - n + 1 : ℕ) : ℝ) := by
    have hcard0 : S_simp.card = (2 * d - n + 1) + 1 := by omega
    rw [hcard0]; exact finsetBatchLoss_eq_scalarBatchObj (by omega) hτ hcard0 hW_code.1 hsimp
  have hsucc : ∀ a' : Fin r,
      finsetBatchLoss τ (((n - (P a').card : ℕ) : ℝ) + Real.exp (1 / τ)) (P a') W =
        scalarBatchObj n τ 1 := by
    intro a'; have hcarda : (P a').card = 1 + 1 := by have := (hP_simp a').2; omega
    rw [hcarda]
    simpa using finsetBatchLoss_eq_scalarBatchObj (by omega) hτ hcarda hW_code.1 (hP_simp a').1
  rw [h0]
  simp_rw [hsucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr_eq]

private lemma selfCrossEntropyLoss_eq_of_isHighEntropySoftmaxCode {d n p : ℕ}
    {τ : ℝ} (hτ : 0 < τ) {W : Fin n → EuclideanSpace ℝ (Fin d)}
    (hW : IsHighEntropySoftmaxCode p W) :
    selfCrossEntropyLoss τ W =
      (n : ℝ)⁻¹ * (((d % (n - d) : ℕ) : ℝ) *
          scalarBatchObj n τ (((d / (n - d) + 1 : ℕ) : ℝ)) +
        ((n - d - d % (n - d) : ℕ) : ℝ) *
          scalarBatchObj n τ ((d / (n - d) : ℕ) : ℝ)) - 1 / τ := by
  classical
  obtain ⟨hW_code, l, S, hl1, hdisj, hcov, hS_prop, horth, hspan_top⟩ := hW
  let d_vec : Fin l → ℕ :=
    fun a ↦ Module.finrank ℝ (Submodule.span ℝ (W '' (S a : Set (Fin n))))
  have hcardS : ∀ a : Fin l, (S a).card = d_vec a + 1 := by
    intro a; have := finrank_span_of_originRegularSimplex (hS_prop a).2
    have := (hS_prop a).2.1; dsimp only [d_vec]; omega
  have hn_eq : n = (∑ a : Fin l, d_vec a) + l := by
    have h1 : (Finset.univ.biUnion S).card = n := by
      rw [hcov, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_biUnion fun a _ b _ hab ↦ hdisj a b hab] at h1
    simp [hcardS, Finset.sum_add_distrib] at h1; omega
  have hd_sum : ∑ a : Fin l, d_vec a = d := by
    have hspan_range : Submodule.span ℝ (Set.range W) =
        ⨆ (a) (_ : a ∈ (Finset.univ : Finset (Fin l))),
          Submodule.span ℝ (W '' (S a : Set (Fin n))) := by
      rw [← span_biUnion_eq_iSup_local, hcov, Finset.coe_univ, Set.image_univ]
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = d := by
      rw [hspan_top, finrank_top, finrank_euclideanSpace_fin]
    rw [hspan_range, finrank_iSup_eq_sum_ortho_local Finset.univ _
      fun a _ b _ hab ↦ horth a b hab] at h1
    exact h1
  have hl_eq : l = n - d := by omega
  have hn_pos : 0 < n := by omega
  let q : ℕ := if p ≤ 1 then 1 else p - 1
  have hq : ∀ a : Fin l, d_vec a = q ∨ d_vec a = q + 1 := by
    intro a; have := (hS_prop a).1; have := hcardS a; have := (hS_prop a).2.1
    dsimp only [q]; split_ifs <;> omega
  let F : Finset (Fin l) := Finset.univ.filter fun a : Fin l ↦ d_vec a = q + 1
  have hF_le : F.card ≤ l := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin l)
  have hd_decomp : d = l * q + F.card := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l))
      (fun a ↦ d_vec a = q + 1) d_vec).symm
    have h1 : ∑ a ∈ F, d_vec a = F.card * (q + 1) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ q + 1) fun a ha ↦ (Finset.mem_filter.mp ha).2,
        Finset.sum_const, smul_eq_mul]
    have hadd := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l))
      (fun a ↦ d_vec a = q + 1) (fun _ ↦ (1 : ℕ))).symm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    change l = F.card + (Finset.univ.filter (fun a : Fin l ↦ ¬ d_vec a = q + 1)).card at hadd
    have h2 : ∑ a ∈ Finset.univ.filter (fun a : Fin l ↦ ¬ d_vec a = q + 1), d_vec a =
        (l - F.card) * q := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ q) fun a ha ↦
        (hq a).resolve_right (Finset.mem_filter.mp ha).2, Finset.sum_const, smul_eq_mul,
        show (Finset.univ.filter (fun a : Fin l ↦ ¬ d_vec a = q + 1)).card = l - F.card by omega]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hF_le
    have hl_sub : l - F.card = m := by omega
    have hl_mul : l * q = (F.card + m) * q := congrArg (· * q) hm
    rw [hd_sum] at hsplit; rw [hsplit, h1, h2, hl_sub, hl_mul]; ring
  let T_hi : Finset (Fin l) := Finset.univ.filter fun a : Fin l ↦ d_vec a = d / l + 1
  let T_lo : Finset (Fin l) := Finset.univ.filter fun a : Fin l ↦ ¬ d_vec a = d / l + 1
  have hdiv_case : (F.card < l ∧ d / l = q ∧ d % l = F.card) ∨
      (F.card = l ∧ d / l = q + 1 ∧ d % l = 0 ∧ ∀ a : Fin l, d_vec a = q + 1) := by
    by_cases hFl : F.card < l
    · exact Or.inl ⟨hFl,
        by rw [hd_decomp, Nat.mul_add_div (by omega : 0 < l), Nat.div_eq_of_lt hFl, add_zero],
        by rw [hd_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hFl]⟩
    · have hFeq : F.card = l := by omega
      have hd_eq_mul : d = l * (q + 1) := by rw [hd_decomp, hFeq]; ring
      have hF_univ : F = Finset.univ :=
        Finset.eq_univ_of_card F (by rw [Fintype.card_fin, hFeq])
      refine Or.inr ⟨hFeq,
        by rw [hd_eq_mul, Nat.mul_div_right (q + 1) (by omega : 0 < l)],
        by rw [hd_eq_mul, Nat.mul_mod_right], fun a ↦ ?_⟩
      have haF : a ∈ F := by rw [hF_univ]; exact Finset.mem_univ a
      exact (Finset.mem_filter.mp haF).2
  have hT_hi_card : T_hi.card = d % l := by
    rcases hdiv_case with ⟨_, hdiv, hmod⟩ | ⟨_, hdiv, hmod, hall⟩
    · have hTeq : T_hi = F := by simp only [T_hi, F, hdiv]
      rw [hTeq, hmod]
    · have hT_empty : T_hi = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
        have := (Finset.mem_filter.mp ha).2; have := hall a; omega
      rw [hT_empty, Finset.card_empty, hmod]
  have hT_lo_val : ∀ a ∈ T_lo, d_vec a = d / l := fun a ha ↦ by
    have hne : d_vec a ≠ d / l + 1 := (Finset.mem_filter.mp ha).2
    rcases hdiv_case with ⟨_, hdiv, _⟩ | ⟨_, hdiv, _, hall⟩
    · rw [hdiv] at hne ⊢; exact (hq a).resolve_right hne
    · rw [hdiv]; exact hall a
  have hT_lo_card : T_lo.card = l - d % l := by
    rcases hdiv_case with ⟨hFl, hdiv, hmod⟩ | ⟨_, hdiv, hmod, hall⟩
    · have hTeq : T_lo = Finset.univ.filter fun a : Fin l ↦ ¬ d_vec a = q + 1 := by
        simp only [T_lo, hdiv]
      have hadd := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l))
        (fun a ↦ d_vec a = q + 1) (fun _ ↦ (1 : ℕ))).symm
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
      change l = F.card + (Finset.univ.filter (fun a : Fin l ↦ ¬ d_vec a = q + 1)).card at hadd
      rw [hTeq, hmod]; omega
    · have hT_univ : T_lo = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, by rw [hdiv, hall a]; omega⟩
      rw [hT_univ, Finset.card_univ, Fintype.card_fin, hmod, Nat.sub_zero]
  rw [selfCrossEntropyLoss_eq_sum_finsetBatchLoss hn_pos hW_code.1 hdisj hcov horth]
  have hbatch : ∀ a : Fin l,
      finsetBatchLoss τ (((n - (S a).card : ℕ) : ℝ) + Real.exp (1 / τ)) (S a) W =
        scalarBatchObj n τ (d_vec a) := by
    intro a; rw [hcardS a]
    have hmn : d_vec a + 1 ≤ n := by
      have : d_vec a ≤ d := hd_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ a)
      omega
    exact finsetBatchLoss_eq_scalarBatchObj hmn hτ (hcardS a) hW_code.1 (hS_prop a).2
  simp_rw [hbatch]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l))
    (fun a ↦ d_vec a = d / l + 1) (fun a ↦ scalarBatchObj n τ (d_vec a))]
  change (n : ℝ)⁻¹ * ((∑ a ∈ T_hi, scalarBatchObj n τ (d_vec a)) +
    (∑ a ∈ T_lo, scalarBatchObj n τ (d_vec a))) - 1 / τ = _
  have hsum_hi : ∑ a ∈ T_hi, scalarBatchObj n τ (d_vec a) =
      ((d % l : ℕ) : ℝ) * scalarBatchObj n τ (((d / l + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ scalarBatchObj n τ (((d / l + 1 : ℕ) : ℝ)))
      fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, hT_hi_card, nsmul_eq_mul]
  have hsum_lo : ∑ a ∈ T_lo, scalarBatchObj n τ (d_vec a) =
      ((l - d % l : ℕ) : ℝ) * scalarBatchObj n τ ((d / l : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ scalarBatchObj n τ ((d / l : ℕ) : ℝ))
      fun a ha ↦ by rw [hT_lo_val a ha],
      Finset.sum_const, hT_lo_card, nsmul_eq_mul]
  rw [hsum_hi, hsum_lo, hl_eq]

private lemma minimizer_imp_low_high_entropy_of_thresholds {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d) {τ_minus τ_plus : ℝ}
    (hτ_minus_pos : 0 < τ_minus) (hτ_lt : τ_minus < τ_plus)
    (hconc : ∀ τ : ℝ, 0 < τ → τ < τ_minus →
      StrictConcaveOn ℝ (Set.Icc (1 : ℝ) ((n : ℝ) - 1)) (scalarBatchObj n τ))
    (hconv : ∀ τ : ℝ, τ_plus < τ →
      StrictConvexOn ℝ (Set.Icc (1 : ℝ) ((n : ℝ) - 1)) (scalarBatchObj n τ)) :
    (∀ τ : ℝ, 0 < τ → τ < τ_minus →
      ∀ W ∈ softmaxCodes d n,
        (∀ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') →
        ∃ p : ℕ, IsLowEntropySoftmaxCode p W) ∧
    (∀ τ : ℝ, τ_plus < τ →
      ∀ W ∈ softmaxCodes d n,
        (∀ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') →
        ∃ p : ℕ, IsHighEntropySoftmaxCode p W) := by
  classical
  have hn_pos : 0 < n := by omega
  have hdecomp : ∀ {τ : ℝ}, 0 < τ → ∀ W ∈ softmaxCodes d n,
      (∀ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') →
      ∃ (l : ℕ) (S : Fin l → Finset (Fin n)) (d_vec : Fin l → ℕ),
        l = n - d ∧
        (∀ a b : Fin l, a ≠ b → Disjoint (S a) (S b)) ∧
        Finset.univ.biUnion S = Finset.univ ∧
        (∀ a : Fin l, (S a).card = d_vec a + 1) ∧
        (∀ a : Fin l, IsOriginRegularSimplex (S a) W) ∧
        (∀ a b : Fin l, a ≠ b →
          Submodule.span ℝ (W '' (S a : Set (Fin n))) ⟂
            Submodule.span ℝ (W '' (S b : Set (Fin n)))) ∧
        Submodule.span ℝ (Set.range W) = ⊤ ∧
        (∀ a : Fin l, 1 ≤ d_vec a) ∧
        ∑ a : Fin l, d_vec a = d ∧
        (∀ d' : Fin l → ℕ, (∀ a : Fin l, 1 ≤ d' a) → ∑ a : Fin l, d' a = d →
          ∑ a : Fin l, scalarBatchObj n τ (d_vec a) ≤
            ∑ a : Fin l, scalarBatchObj n τ (d' a)) := by
    intro τ hτ W hW hmin
    have hW_code : IsSoftmaxCode W := mem_softmaxCodes_iff.mp hW
    have hW_min : IsSphericalCodeMin W :=
      (isSoftmaxCode_iff_isSphericalCodeMin hd hn_lo hn_hi W).mp hW_code
    obtain ⟨Y₀, hY₀_cfg, hY₀_α⟩ := (rankin_orthoplex_bound hd hn_lo).2.mpr hn_hi
    have hW_α : sphericalMaxInner W = 0 :=
      le_antisymm (hY₀_α ▸ hW_min.2 Y₀ hY₀_cfg) ((rankin_orthoplex_bound hd hn_lo).1 W hW_code.1)
    obtain ⟨l, S0, S, hl, hdisj0, hdisj, hcov, hcard0, hcardS, horth0, horth⟩ :=
      orthoplex_structure_theorem hd hn_lo hn_hi hW_code.1 hW_α
    obtain ⟨hS0_empty, hspan_top, hl_eq⟩ := selfCrossEntropyLoss_minimizer_empty_S0 hd hn_lo hn_hi
      hτ hW hmin hl hdisj0 hdisj hcov hcard0 hcardS horth0 horth
    have hcov_S : Finset.univ.biUnion S = Finset.univ := by
      have h := hcov; rw [hS0_empty, Finset.empty_union] at h; exact h
    have hS_ge2 : ∀ a : Fin l, 2 ≤ (S a).card :=
      fun a ↦ two_le_card_of_card_eq_finrank_add_one hW_code.1 (hcardS a)
    have hS_simp : ∀ a : Fin l, IsOriginRegularSimplex (S a) W := by
      intro a
      by_contra hnot_simp
      obtain ⟨W', hW'_mem, hW'_lt⟩ := exists_strictly_better_softmaxCode_of_not_simplex
        hd hn_lo hn_hi hτ hW (hS_ge2 a) (by have := hcardS a; omega)
        (ortho_sdiff_of_partition hcov_S horth a)
        (ortho_sdiff_of_partition hcov_S horth a) hnot_simp
      linarith [hmin W' hW'_mem]
    let d_vec : Fin l → ℕ :=
      fun a ↦ Module.finrank ℝ (Submodule.span ℝ (W '' (S a : Set (Fin n))))
    have hd_pos : ∀ a : Fin l, 1 ≤ d_vec a := by
      intro a; have := hcardS a; have := hS_ge2 a; dsimp only [d_vec]; omega
    have hd_sum : ∑ a : Fin l, d_vec a = d := by
      have hn_sum : n = ∑ a : Fin l, (S a).card := by
        have h1 : (Finset.univ.biUnion S).card = n := by
          rw [hcov_S, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_biUnion fun a _ b _ hab ↦ hdisj a b hab] at h1
        exact h1.symm
      have hsum_S : ∑ a : Fin l, (S a).card = (∑ a : Fin l, d_vec a) + l := by
        simp [d_vec, hcardS, Finset.sum_add_distrib]
      omega
    have hloss_W : selfCrossEntropyLoss τ W =
        (n : ℝ)⁻¹ * (∑ a : Fin l, scalarBatchObj n τ (d_vec a)) - 1 / τ := by
      rw [selfCrossEntropyLoss_eq_sum_finsetBatchLoss hn_pos hW_code.1 hdisj hcov_S horth]
      congr 2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hcardS a]
      have hmn : d_vec a + 1 ≤ n := by
        have : d_vec a ≤ d :=
          hd_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        omega
      exact finsetBatchLoss_eq_scalarBatchObj hmn hτ (hcardS a) hW_code.1 (hS_simp a)
    refine ⟨l, S, d_vec, hl_eq, hdisj, hcov_S, hcardS, hS_simp, horth, hspan_top,
      hd_pos, hd_sum, fun d' hd'_pos hd'_sum ↦ ?_⟩
    obtain ⟨W', hW'_mem, hloss_W'⟩ :=
      exists_orthogonal_simplices_realizing_dims hd hn_lo hn_hi hl_eq hd'_pos hd'_sum
    have hle := hmin W' hW'_mem
    rw [hloss_W, hloss_W' τ hτ] at hle
    exact le_of_mul_le_mul_left (by linarith) (inv_pos.mpr (Nat.cast_pos.mpr hn_pos))
  refine ⟨?_, ?_⟩
  · intro τ hτ_pos hτ_small W hW hmin
    obtain ⟨l, S, d_vec, hl_eq, hdisj, hcov_S, hcardS, hS_simp, horth, hspan_top,
      hd_pos, hd_sum, hd_min⟩ := hdecomp hτ_pos W hW hmin
    have hl2 : 2 ≤ l := by omega
    obtain ⟨i₀, hi₀_one⟩ := strictConcave_sum_minimizer_imp_low_entropy_dims
      hl2 (by omega) (hconc τ hτ_pos hτ_small) hd_pos hd_sum hd_min
    let r := l - 1
    have hl_succ : r + 1 = l := by omega
    let i₀' : Fin (r + 1) := Fin.cast hl_succ.symm i₀
    let emb : Fin r ↪ Fin l :=
      ⟨fun m ↦ Fin.cast hl_succ (i₀'.succAbove m), fun _ _ h ↦
        Fin.succAbove_right_injective (Fin.cast_injective hl_succ h)⟩
    have hemb_ne : ∀ m : Fin r, emb m ≠ i₀ := fun m h ↦
      Fin.succAbove_ne i₀' m (congrArg (Fin.cast hl_succ.symm) h)
    have hemb_surj : ∀ a : Fin l, a ≠ i₀ → ∃ m : Fin r, emb m = a := by
      intro a ha
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq fun h ↦ ha (Fin.cast_injective hl_succ.symm h)
      exact ⟨m, Fin.cast_injective hl_succ.symm hm⟩
    refine ⟨d_vec i₀ + 1, mem_softmaxCodes_iff.mp hW, S i₀, Finset.univ \ S i₀,
      Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _),
      hcardS i₀, hS_simp i₀, ⟨r, fun m ↦ S (emb m), by omega,
        fun _ _ hm ↦ hdisj _ _ (emb.injective.ne hm), ?_, fun m ↦ ⟨hS_simp (emb m), by
          rw [hcardS (emb m), hi₀_one (emb m) (hemb_ne m)]⟩,
        fun _ _ hm ↦ horth _ _ (emb.injective.ne hm)⟩,
      ortho_sdiff_of_partition hcov_S horth i₀, hspan_top⟩
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨m, hkm⟩ hki₀
      exact Finset.disjoint_left.mp (hdisj (emb m) i₀ (hemb_ne m)) hkm hki₀
    · intro hki₀
      rcases Finset.mem_biUnion.mp (hcov_S ▸ Finset.mem_univ k) with ⟨a, _, hka⟩
      obtain ⟨m, rfl⟩ := hemb_surj a fun h ↦ hki₀ (h ▸ hka)
      exact ⟨m, hka⟩
  · intro τ hτ_big W hW hmin
    obtain ⟨l, S, d_vec, hl_eq, hdisj, hcov_S, hcardS, hS_simp, horth, hspan_top,
      hd_pos, hd_sum, hd_min⟩ := hdecomp (lt_trans (lt_trans hτ_minus_pos hτ_lt) hτ_big) W hW hmin
    have hl2 : 2 ≤ l := by omega
    obtain ⟨q, _, hq_bal⟩ := strictConvex_sum_minimizer_imp_high_entropy_dims
      hl2 (by omega) (hconv τ hτ_big) hd_pos hd_sum hd_min
    refine ⟨q + 1, mem_softmaxCodes_iff.mp hW, l, S, by omega, hdisj, hcov_S, fun a ↦ ⟨?_,
      hS_simp a⟩, horth, hspan_top⟩
    rcases hq_bal a with hq0 | hq1 <;> [left; right] <;> have := hcardS a <;> omega

/-- Uniform-threshold version of **Theorem 12 (`\label{thm.low high entropy}`)**: for `n ≥ 4`,
there exist temperature thresholds $0 < \tau_-(n) < \tau_+(n)$ depending only on $n$ such that
for every $d \ge 2$ with $d + 2 \le n \le 2d$ and every $W \in \mathrm{SMC}(d, n)$, $W$ minimizes
$\mathcal{L}_{\mathrm{CE}}^{(\tau)}(\cdot, \cdot)$ over $\mathrm{SMC}(d, n)$ if and only if
$W$ is a low-entropy softmax code when $0 < \tau < \tau_-(n)$ and if and only if $W$ is a
high-entropy softmax code when $\tau > \tau_+(n)$. -/
theorem low_high_entropy_regimes_uniform {n : ℕ} (hn : 4 ≤ n) :
    ∃ (τ_minus τ_plus : ℝ), 0 < τ_minus ∧ τ_minus < τ_plus ∧
      ∀ {d : ℕ}, 2 ≤ d → d + 2 ≤ n → n ≤ 2 * d →
        (∀ τ : ℝ, 0 < τ → τ < τ_minus →
          ∀ W ∈ softmaxCodes d n,
            (∀ W' ∈ softmaxCodes d n,
              selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') ↔
              ∃ p : ℕ, IsLowEntropySoftmaxCode p W) ∧
        (∀ τ : ℝ, τ_plus < τ →
          ∀ W ∈ softmaxCodes d n,
            (∀ W' ∈ softmaxCodes d n,
              selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') ↔
              ∃ p : ℕ, IsHighEntropySoftmaxCode p W) := by
  obtain ⟨τ_minus, τ_plus, hτ_minus_pos, hτ_lt, hconc, hconv⟩ :=
    scalarBatchObj_strictConcave_strictConvex (by omega : 1 < n)
  refine ⟨τ_minus, τ_plus, hτ_minus_pos, hτ_lt, fun {d} hd hn_lo hn_hi ↦ ?_⟩
  obtain ⟨hlow_imp, hhigh_imp⟩ := minimizer_imp_low_high_entropy_of_thresholds
    hd hn_lo hn_hi hτ_minus_pos hτ_lt hconc hconv
  refine ⟨?_, ?_⟩
  · intro τ hτ_pos hτ_small W hW
    refine ⟨hlow_imp τ hτ_pos hτ_small W hW, ?_⟩
    rintro ⟨p, hW_low⟩ W' hW'
    obtain ⟨W₀, hW₀_mem, hW₀_min⟩ :=
      exists_selfCrossEntropyLoss_minimizer_on_softmaxCodes (by omega : 1 ≤ d) n τ
    obtain ⟨p₀, hW₀_low⟩ := hlow_imp τ hτ_pos hτ_small W₀ hW₀_mem hW₀_min
    rw [selfCrossEntropyLoss_eq_of_isLowEntropySoftmaxCode hτ_pos hW_low,
      ← selfCrossEntropyLoss_eq_of_isLowEntropySoftmaxCode hτ_pos hW₀_low]
    exact hW₀_min W' hW'
  · intro τ hτ_big W hW
    refine ⟨hhigh_imp τ hτ_big W hW, ?_⟩
    rintro ⟨p, hW_high⟩ W' hW'
    have hτ_pos : 0 < τ := lt_trans (lt_trans hτ_minus_pos hτ_lt) hτ_big
    obtain ⟨W₀, hW₀_mem, hW₀_min⟩ :=
      exists_selfCrossEntropyLoss_minimizer_on_softmaxCodes (by omega : 1 ≤ d) n τ
    obtain ⟨p₀, hW₀_high⟩ := hhigh_imp τ hτ_big W₀ hW₀_mem hW₀_min
    rw [selfCrossEntropyLoss_eq_of_isHighEntropySoftmaxCode hτ_pos hW_high,
      ← selfCrossEntropyLoss_eq_of_isHighEntropySoftmaxCode hτ_pos hW₀_high]
    exact hW₀_min W' hW'

/-- Equivalence characterization of **Theorem 12 (`\label{thm.low high entropy}`)**: for `d ≥ 2`
and `d + 2 ≤ n ≤ 2d`, there exist temperature thresholds $0 < \tau_-(n) < \tau_+(n)$ such that
$W \in \mathrm{SMC}(d, n)$ minimizes $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(\cdot, \cdot)$ over
$\mathrm{SMC}(d, n)$ if and only if $W$ is a low-entropy softmax code for $0 < \tau < \tau_-(n)$
and a high-entropy softmax code for $\tau > \tau_+(n)$. -/
theorem low_high_entropy_regimes_iff {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d) :
    ∃ (τ_minus τ_plus : ℝ), 0 < τ_minus ∧ τ_minus < τ_plus ∧
      (∀ τ : ℝ, 0 < τ → τ < τ_minus →
        ∀ W ∈ softmaxCodes d n,
          (∀ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') ↔
          ∃ p : ℕ, IsLowEntropySoftmaxCode p W) ∧
      (∀ τ : ℝ, τ_plus < τ →
        ∀ W ∈ softmaxCodes d n,
          (∀ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') ↔
          ∃ p : ℕ, IsHighEntropySoftmaxCode p W) := by
  obtain ⟨τ_minus, τ_plus, hτ_minus_pos, hτ_lt, hreg⟩ :=
    low_high_entropy_regimes_uniform (by omega : 4 ≤ n)
  exact ⟨τ_minus, τ_plus, hτ_minus_pos, hτ_lt, hreg hd hn_lo hn_hi⟩

/-- **Theorem 12 (`\label{thm.low high entropy}`)**: for `d ≥ 2` and `d + 2 ≤ n ≤ 2d`, there exist
temperature thresholds $0 < \tau_-(n) < \tau_+(n)$ such that every global minimizer
$W \in \mathrm{SMC}(d, n)$ of $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$ is a low-entropy softmax
code when $0 < \tau < \tau_-(n)$ and a high-entropy softmax code when $\tau > \tau_+(n)$. -/
theorem low_high_entropy_regimes {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d) :
    ∃ (τ_minus τ_plus : ℝ), 0 < τ_minus ∧ τ_minus < τ_plus ∧
      (∀ τ : ℝ, 0 < τ → τ < τ_minus →
        ∀ W ∈ softmaxCodes d n,
          (∀ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') →
          ∃ p : ℕ, IsLowEntropySoftmaxCode p W) ∧
      (∀ τ : ℝ, τ_plus < τ →
        ∀ W ∈ softmaxCodes d n,
          (∀ W' ∈ softmaxCodes d n, selfCrossEntropyLoss τ W ≤ selfCrossEntropyLoss τ W') →
          ∃ p : ℕ, IsHighEntropySoftmaxCode p W) := by
  obtain ⟨τ_minus, τ_plus, hτ_minus_pos, hτ_lt, hlow, hhigh⟩ :=
    low_high_entropy_regimes_iff hd hn_lo hn_hi
  exact ⟨τ_minus, τ_plus, hτ_minus_pos, hτ_lt,
    fun τ hτ_pos hτ_small W hW hmin ↦ (hlow τ hτ_pos hτ_small W hW).mp hmin,
    fun τ hτ_big W hW hmin ↦ (hhigh τ hτ_big W hW).mp hmin⟩

end

end Papers.arxiv_2603_20587
