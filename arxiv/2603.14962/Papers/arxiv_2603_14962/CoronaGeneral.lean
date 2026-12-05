module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Aditya Purwa
   Santika, "Further Results on the Quadratic Embedding Constants of Corona Graphs",
   arXiv:2603.14962, https://arxiv.org/abs/2603.14962. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2603_14962.GammaSpectrum

/-!
# General Corona QEC Formulas, Regular-Fiber Bridge, and Boundary Witnesses

This module establishes the general extended-real and real-valued formulas for
`(G.corona H).qec` in terms of `coronaPsiInv H G.qec`, `coronaGamma G H` (`γ`),
`coronaGamma2 G H` (`γ₂`), and `coronaGamma3 H` (`γ₃`), derives the unconditional regular-fiber
bridge `(G.corona H).qec = max (coronaPsiInv H G.qec) (-2 - minAdjEigenvalue H)`, and provides
explicit finite-graph boundary witnesses and counterexamples for the Section 3 partition
characterizations under standard Lean axioms.

## Main declarations

- **General corona QEC formulas & regular-fiber bridge**:
  `coronaPsiInv_qec_mem_qecLagrangeSpectrum`, `le_max_of_mem_qecLagrangeSpectrum_corona`,
  `qec_corona_eq_max_coronaGamma`, `qec_corona_eq_coronaPsiInv_of_gamma_empty`,
  `qec_corona_eq_max_toReal_of_gamma_nonempty`, `qec_corona_eq_max_gamma2_gamma3`,
  `max_coronaPsiInv_coronaGamma_eq_max_gamma2_gamma3`,
  `coronaGamma3_of_isRegularOfDegree`, `qec_corona_ereal_of_isRegularOfDegree`,
  `qec_corona_of_isRegularOfDegree`.
- **Boundary witnesses and counterexamples**:
  `gamma1_nonmax_witness`, `counterexample_lemma_gamma2`, `counterexample_lemma_gamma3`.

## Source correspondence

Corresponds to `FBS-Mathematical_Sciences.tex`:
- Section 2 (lines 353--387, `\label{thm:corona-general}`, `\label{eq:qec-corona}`):
  `qec_corona_eq_max_coronaGamma`, `qec_corona_eq_coronaPsiInv_of_gamma_empty`,
  `qec_corona_eq_max_toReal_of_gamma_nonempty`.
- Section 3 (lines 674--709, `\label{thm:corona-general  new}`):
  `coronaPsiInv_qec_mem_qecLagrangeSpectrum`, `le_max_of_mem_qecLagrangeSpectrum_corona`,
  `qec_corona_eq_max_gamma2_gamma3`, `max_coronaPsiInv_coronaGamma_eq_max_gamma2_gamma3`.
- Section 4 bridge (lines 717--815, `\label{prop:corona graph of G and H}`):
  `coronaGamma3_of_isRegularOfDegree`, `qec_corona_ereal_of_isRegularOfDegree`,
  `qec_corona_of_isRegularOfDegree`.
- Section 3 witnesses (lines 419--657): `gamma1_nonmax_witness`,
  `counterexample_lemma_gamma2`, `counterexample_lemma_gamma3`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_14962

/-! ### 1. General Corona QEC Formulas and Regular-Fiber Bridge -/

section MainFormulas

/-- **Unconditional feasibility of `ψ_H⁻¹(QEC(G))`**: for every nontrivial finite connected graph
`G` and nonempty finite graph `H`, `coronaPsiInv H G.qec` belongs to
`(G.corona H).qecLagrangeSpectrum` without any spectral exclusion hypothesis. -/
theorem coronaPsiInv_qec_mem_qecLagrangeSpectrum {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) :
    coronaPsiInv H G.qec ∈ (G.corona H).qecLagrangeSpectrum := by
  let lam := coronaPsiInv H G.qec
  have hpart : lam ∈ coronaGamma1Set H ∪ coronaGamma2Set ∪ coronaGamma3Set H := by
    rw [coronaGamma1Set_union_gamma2_union_gamma3]
    trivial
  rcases hpart with (h1 | h2) | h3
  · exact (isGreatest_gamma1_inter_qecLagrangeSpectrum hG h1).1.1
  · have hlam0 : lam = 0 := mem_coronaGamma2Set_iff.mp h2
    have hqec0 : G.qec = 0 := by
      have hpsi := coronaPsi_coronaPsiInv H G.qec
      change coronaPsi H lam = G.qec at hpsi
      rw [hlam0, coronaPsi_def, zero_mul, zero_div] at hpsi
      exact hpsi.symm
    have hmem0 := zero_mem_qecLagrangeSpectrum_corona_of_qec_eq_zero_or_neg_two_mem
      (H := H) hG (Or.inl hqec0)
    change lam ∈ (G.corona H).qecLagrangeSpectrum
    rwa [hlam0]
  · rw [mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff H hG h3]
    by_cases hker : ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0
    · exact Or.inl hker
    · right
      classical
      have hspec : -2 - lam ∈ adjSpectrum H := (mem_coronaGamma3Set_iff.mp h3).1
      have hkerM : ¬ ∃ x : V₂ → ℝ, x ≠ 0 ∧
          ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0 := by
        rwa [← shiftedAdj_def]
      have hmain : -2 - lam ∈ mainEigenvalueFinset H :=
        (mem_mainEigenvalueFinset_iff H _).mpr
          (exists_main_unit_ker_basis_of_ker_inter_ortho_eq_bot H hspec hkerM).1
      have hP0 : coronaPsiNumerPoly H lam = 0 := by
        rw [coronaPsiNumerPoly_def]
        exact Finset.prod_eq_zero hmain (by ring)
      have hqec0 : G.qec = 0 := by
        have hpsi := coronaPsi_coronaPsiInv H G.qec
        change coronaPsi H lam = G.qec at hpsi
        rw [coronaPsi_def, hP0, mul_zero, zero_div] at hpsi
        exact hpsi.symm
      exact hqec0 ▸ G.isGreatest_qecLagrangeSpectrum.1

/-- **Universal upper bounds on `(G.corona H).qecLagrangeSpectrum`**: every multiplier
`λ ∈ (G.corona H).qecLagrangeSpectrum` is bounded above in `EReal` both by
`max (coronaPsiInv H G.qec : EReal) (max (coronaGamma2 G H) (coronaGamma3 H))` and by
`max (coronaPsiInv H G.qec : EReal) (coronaGamma G H)`. -/
theorem le_max_of_mem_qecLagrangeSpectrum_corona {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected) {lam : ℝ}
    (hlam : lam ∈ (G.corona H).qecLagrangeSpectrum) :
    (lam : EReal) ≤
        max (coronaPsiInv H G.qec : EReal) (max (coronaGamma2 G H) (coronaGamma3 H)) ∧
      (lam : EReal) ≤ max (coronaPsiInv H G.qec : EReal) (coronaGamma G H) := by
  have hpart : lam ∈ coronaGamma1Set H ∪ coronaGamma2Set ∪ coronaGamma3Set H := by
    rw [coronaGamma1Set_union_gamma2_union_gamma3]; trivial
  rcases hpart with (h1 | h2) | h3
  · have hle : (lam : EReal) ≤ (coronaPsiInv H G.qec : EReal) :=
      EReal.coe_le_coe (le_coronaPsiInv_qec_of_mem_gamma1 hG hlam h1)
    exact ⟨hle.trans (le_max_left _ _), hle.trans (le_max_left _ _)⟩
  · have h0 : lam = 0 := mem_coronaGamma2Set_iff.mp h2
    subst h0
    rcases (mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff H hG h2).mp hlam with h0G | hm2
    · have hqec_nn : 0 ≤ G.qec := G.isGreatest_qecLagrangeSpectrum.2 h0G
      have hinv_nn : 0 ≤ coronaPsiInv H G.qec :=
        (coronaPsiInv_zero_nonneg H).trans ((strictMono_coronaPsiInv H).monotone hqec_nn)
      have hle : ((0 : ℝ) : EReal) ≤ (coronaPsiInv H G.qec : EReal) := EReal.coe_le_coe hinv_nn
      exact ⟨hle.trans (le_max_left _ _), hle.trans (le_max_left _ _)⟩
    · have hg2 : coronaGamma2 G H = 0 := coronaGamma2_eq_zero_iff.mpr (Or.inr hm2)
      have hdet : (0 : ℝ) ∈ coronaGammaDetSet G H :=
        mem_coronaGammaDetSet_iff.mpr ⟨hlam, by simpa using hm2⟩
      refine ⟨?_, ?_⟩
      · rw [EReal.coe_zero, ← hg2]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_sSup (Set.mem_image_of_mem _ hdet)).trans (le_max_right _ _)
  · have hdet : lam ∈ coronaGammaDetSet G H :=
      mem_coronaGammaDetSet_iff.mpr ⟨hlam, (mem_coronaGamma3Set_iff.mp h3).1⟩
    have hle_gamma : (lam : EReal) ≤ max (coronaPsiInv H G.qec : EReal) (coronaGamma G H) :=
      (le_sSup (Set.mem_image_of_mem _ hdet)).trans (le_max_right _ _)
    refine ⟨?_, hle_gamma⟩
    by_cases hker : ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0
    · have hg3 : (lam : EReal) ≤ coronaGamma3 H :=
        le_sSup (Set.mem_image_of_mem _ ⟨h3, hker⟩)
      exact (hg3.trans (le_max_right _ _)).trans (le_max_right _ _)
    · have h0G : (0 : ℝ) ∈ G.qecLagrangeSpectrum :=
        ((mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff H hG h3).mp hlam).resolve_left hker
      classical
      have hspec : -2 - lam ∈ adjSpectrum H := (mem_coronaGamma3Set_iff.mp h3).1
      have hkerM : ¬ ∃ x : V₂ → ℝ, x ≠ 0 ∧
          ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0 := by
        rwa [← shiftedAdj_def]
      have hmain : -2 - lam ∈ mainEigenvalueFinset H :=
        (mem_mainEigenvalueFinset_iff H _).mpr
          (exists_main_unit_ker_basis_of_ker_inter_ortho_eq_bot H hspec hkerM).1
      have hle_max0 : lam ≤ coronaPsiMaxZero H := by
        have h := neg_two_sub_le_coronaPsiMaxZero H hmain
        linarith
      have hqec_nn : 0 ≤ G.qec := G.isGreatest_qecLagrangeSpectrum.2 h0G
      have hinv_le : coronaPsiMaxZero H ≤ coronaPsiInv H G.qec := by
        rw [← coronaPsiInv_zero_eq_maxZero]
        exact (strictMono_coronaPsiInv H).monotone hqec_nn
      exact (EReal.coe_le_coe (hle_max0.trans hinv_le)).trans (le_max_left _ _)

/-- **General corona QEC formula via `γ`** (unconditional generalization): for any nontrivial
finite connected graph `G` and nonempty finite graph `H`,
`((G.corona H).qec : EReal) = max (coronaPsiInv H G.qec : EReal) (coronaGamma G H)`. -/
theorem qec_corona_eq_max_coronaGamma {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected) :
    ((G.corona H).qec : EReal) = max (coronaPsiInv H G.qec : EReal) (coronaGamma G H) := by
  have hmax := (G.corona H).isGreatest_qecLagrangeSpectrum
  refine le_antisymm
    ((le_max_of_mem_qecLagrangeSpectrum_corona hG hmax.1).2)
    (max_le ?_ (sSup_le ?_))
  · exact EReal.coe_le_coe (hmax.2 (coronaPsiInv_qec_mem_qecLagrangeSpectrum H hG))
  · rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe (hmax.2 (mem_coronaGammaDetSet_iff.mp hr).1)

/-- Real-valued specialization when `coronaGammaDetSet G H = ∅` (`γ = -∞`):
`(G.corona H).qec = coronaPsiInv H G.qec`. -/
theorem qec_corona_eq_coronaPsiInv_of_gamma_empty {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (hemp : coronaGammaDetSet G H = ∅) :
    (G.corona H).qec = coronaPsiInv H G.qec := by
  apply EReal.coe_injective
  rw [qec_corona_eq_max_coronaGamma hG, coronaGamma_eq_bot_of_empty hemp, max_bot_right]

/-- Real-valued specialization when `(coronaGammaDetSet G H).Nonempty`:
`(G.corona H).qec = max (coronaPsiInv H G.qec) (coronaGamma G H).toReal`. -/
theorem qec_corona_eq_max_toReal_of_gamma_nonempty {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (hne : (coronaGammaDetSet G H).Nonempty) :
    (G.corona H).qec = max (coronaPsiInv H G.qec) (coronaGamma G H).toReal := by
  obtain ⟨m, hm, hm_eq⟩ := (isGreatest_image_coronaGammaDetSet hne).1
  have htr : ((coronaGamma G H).toReal : EReal) = coronaGamma G H := by
    rw [← hm_eq, EReal.toReal_coe]
  apply EReal.coe_injective
  rw [qec_corona_eq_max_coronaGamma hG, ← htr]
  exact (EReal.coe_strictMono.monotone.map_max).symm

/-- **General corona QEC formula via `γ₂` and `γ₃`** (unconditional generalization): for any
nontrivial finite connected graph `G` and nonempty finite graph `H`,
`((G.corona H).qec : EReal) = max (coronaPsiInv H G.qec : EReal) (max (coronaGamma2 G H)
(coronaGamma3 H))`. -/
theorem qec_corona_eq_max_gamma2_gamma3 {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected) :
    ((G.corona H).qec : EReal) =
      max (coronaPsiInv H G.qec : EReal) (max (coronaGamma2 G H) (coronaGamma3 H)) := by
  have hmax := (G.corona H).isGreatest_qecLagrangeSpectrum
  refine le_antisymm
    ((le_max_of_mem_qecLagrangeSpectrum_corona hG hmax.1).1)
    (max_le ?_ (max_le ?_ (sSup_le ?_)))
  · exact EReal.coe_le_coe (hmax.2 (coronaPsiInv_qec_mem_qecLagrangeSpectrum H hG))
  · rcases coronaGamma2_def G H with ⟨hg2, hp⟩ | ⟨hg2, _⟩
    · rw [hg2, ← EReal.coe_zero]
      exact EReal.coe_le_coe
        (hmax.2 (zero_mem_qecLagrangeSpectrum_corona_of_qec_eq_zero_or_neg_two_mem hG hp))
    · rw [hg2]; exact bot_le
  · rintro _ ⟨lam, ⟨h3, hker⟩, rfl⟩
    exact EReal.coe_le_coe
      (hmax.2 ((mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff H hG h3).mpr (Or.inl hker)))

/-- Equality of the two extended-real right-hand sides `max (ψ_H⁻¹(QEC(G))) γ` and
`max (ψ_H⁻¹(QEC(G))) (max γ₂ γ₃)`. -/
theorem max_coronaPsiInv_coronaGamma_eq_max_gamma2_gamma3 {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected) :
    max (coronaPsiInv H G.qec : EReal) (coronaGamma G H) =
      max (coronaPsiInv H G.qec : EReal) (max (coronaGamma2 G H) (coronaGamma3 H)) :=
  (qec_corona_eq_max_coronaGamma hG).symm.trans (qec_corona_eq_max_gamma2_gamma3 hG)

/-- When `H` is a `κ`-regular graph on at least two vertices with `minAdjEigenvalue H ≠ -2`,
`coronaGamma3 H` equals `((-2 - minAdjEigenvalue H : ℝ) : EReal)`. -/
theorem coronaGamma3_of_isRegularOfDegree {V₂ : Type*} [Fintype V₂] [Nontrivial V₂]
    {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ)
    (hmin : minAdjEigenvalue H ≠ -2) :
    coronaGamma3 H = ((-2 - minAdjEigenvalue H : ℝ) : EReal) := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨lam, ⟨h3, _⟩, rfl⟩
    have hle := minAdjEigenvalue_le_of_mem_adjSpectrum H (mem_coronaGamma3Set_iff.mp h3).1
    exact EReal.coe_le_coe (by linarith)
  · obtain ⟨x, hx0, hx_eig, hx_sum⟩ :=
      exists_zero_sum_eigenvector_minAdjEigenvalue_of_isRegularOfDegree hH
    let lam₀ : ℝ := -2 - minAdjEigenvalue H
    have h3 : lam₀ ∈ coronaGamma3Set H := by
      rw [mem_coronaGamma3Set_iff]
      refine ⟨?_, fun h0 ↦ hmin (by dsimp [lam₀] at h0; linarith)⟩
      have heq : -2 - lam₀ = minAdjEigenvalue H := by dsimp [lam₀]; ring
      rw [heq]
      exact minAdjEigenvalue_mem_adjSpectrum H
    have hker : shiftedAdj H (2 + lam₀) *ᵥ x = 0 := by
      rw [shiftedAdj_mulVec_eq_zero_iff_clAdj, clAdjMatrix_def]
      have heq : -2 - lam₀ = minAdjEigenvalue H := by dsimp [lam₀]; ring
      rw [heq]
      exact hx_eig
    exact le_sSup (Set.mem_image_of_mem _ ⟨h3, x, hx0, hker, hx_sum⟩)

/-- **Extended-real regular-fiber corona QEC formula**: for any nontrivial finite connected graph
`G` and `κ`-regular graph `H` on `|V₂| ≥ 1` vertices,
`((G.corona H).qec : EReal) = max (coronaPsiInv H G.qec : EReal) (max (coronaGamma2 G H)
((-2 - minAdjEigenvalue H : ℝ) : EReal))`. -/
theorem qec_corona_ereal_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    ((G.corona H).qec : EReal) =
      max (coronaPsiInv H G.qec : EReal)
        (max (coronaGamma2 G H) ((-2 - minAdjEigenvalue H : ℝ) : EReal)) := by
  rw [qec_corona_eq_max_gamma2_gamma3 hG]
  rcases subsingleton_or_nontrivial V₂ with hsub | hnt
  · have hcard : Fintype.card V₂ = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos
    have hspec0 : adjSpectrum H = {0} := by
      ext θ
      rw [adjSpectrum_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hadj0 : H.adjMatrix ℝ = 0 := by
        ext i j
        have hij : i = j := Subsingleton.elim i j
        subst hij
        simp
      rw [hadj0]
      simp only [Matrix.zero_mulVec]
      exact ⟨fun ⟨x, hx0, h0⟩ ↦ (smul_eq_zero.mp h0.symm).resolve_right hx0, fun hθ ↦ by
        subst hθ
        refine ⟨fun _ ↦ 1, Function.ne_iff.mpr ⟨Classical.arbitrary V₂, one_ne_zero⟩, by simp⟩⟩
    have hmin0 : minAdjEigenvalue H = 0 := by
      rw [minAdjEigenvalue_def, hspec0, csInf_singleton]
    have hg3_bot : coronaGamma3 H = ⊥ := by
      refine coronaGamma3_eq_bot_of_empty (Set.eq_empty_iff_forall_notMem.mpr ?_)
      rintro lam ⟨_, x, hx0, _, hx_sum⟩
      apply hx0
      ext v
      have hv : ∑ i : V₂, x i = x v := Finset.sum_eq_single v
        (fun w _ hw ↦ (hw (Subsingleton.elim w v)).elim)
        (fun hv ↦ (hv (Finset.mem_univ v)).elim)
      change x v = 0
      linarith
    have hlt : -2 < coronaPsiInv H G.qec := neg_two_lt_coronaPsiInv_of_card_eq_one hcard G.qec
    have hm2_not : (-2 : ℝ) ∉ adjSpectrum H := by rw [hspec0]; norm_num
    rw [hg3_bot, hmin0]
    have hnum : (-2 - (0 : ℝ)) = -2 := by ring
    rw [hnum]
    by_cases hqec0 : G.qec = 0
    · have hg2 : coronaGamma2 G H = 0 := coronaGamma2_eq_zero_iff.mpr (Or.inl hqec0)
      have hinv0 : coronaPsiInv H G.qec = 0 := by
        rw [hqec0, coronaPsiInv_zero_of_isRegularOfDegree hH]
      rw [hg2, hinv0]
      have hle2 : ((-2 : ℝ) : EReal) ≤ (0 : EReal) := EReal.coe_le_coe (by norm_num)
      rw [max_eq_left bot_le, max_eq_left hle2]
    · have hg2 : coronaGamma2 G H = ⊥ := coronaGamma2_eq_bot_iff.mpr ⟨hqec0, hm2_not⟩
      rw [hg2, max_bot_left, max_bot_left, max_bot_right,
        max_eq_left (EReal.coe_le_coe hlt.le)]
  · by_cases hmin : minAdjEigenvalue H = -2
    · have hm2_mem : (-2 : ℝ) ∈ adjSpectrum H := hmin ▸ minAdjEigenvalue_mem_adjSpectrum H
      have hg2 : coronaGamma2 G H = 0 := coronaGamma2_eq_zero_iff.mpr (Or.inr hm2_mem)
      have hg3_le : coronaGamma3 H ≤ 0 := sSup_le fun _ ↦ by
        rintro ⟨lam, ⟨h3, _⟩, rfl⟩
        have hle := minAdjEigenvalue_le_of_mem_adjSpectrum H (mem_coronaGamma3Set_iff.mp h3).1
        rw [← EReal.coe_zero]
        exact EReal.coe_le_coe (by linarith)
      have hnum : -2 - minAdjEigenvalue H = 0 := by linarith
      rw [hg2, hnum, EReal.coe_zero, max_eq_left hg3_le, max_self]
    · rw [coronaGamma3_of_isRegularOfDegree hH hmin]

/-- **Real-valued regular-fiber corona QEC formula**: for any nontrivial finite connected graph `G`
and `κ`-regular graph `H` on `|V₂| ≥ 1` vertices, `coronaGamma2 G H` is redundant and
`(G.corona H).qec = max (coronaPsiInv H G.qec) (-2 - minAdjEigenvalue H)`. -/
theorem qec_corona_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    (G.corona H).qec = max (coronaPsiInv H G.qec) (-2 - minAdjEigenvalue H) := by
  apply EReal.coe_injective
  rw [qec_corona_ereal_of_isRegularOfDegree hG hH, EReal.coe_strictMono.monotone.map_max]
  have hg2_le : coronaGamma2 G H ≤
      max (coronaPsiInv H G.qec : EReal) ((-2 - minAdjEigenvalue H : ℝ) : EReal) := by
    rcases coronaGamma2_def G H with ⟨hg2, hq0 | hm2⟩ | ⟨hg2, _⟩
    · rw [hg2, hq0, coronaPsiInv_zero_of_isRegularOfDegree hH, EReal.coe_zero]
      exact le_max_left _ _
    · rw [hg2, ← EReal.coe_zero]
      have hle := minAdjEigenvalue_le_of_mem_adjSpectrum H hm2
      exact (EReal.coe_le_coe (by linarith)).trans (le_max_right _ _)
    · rw [hg2]; exact bot_le
  exact le_antisymm
    (max_le (le_max_left _ _) (max_le hg2_le (le_max_right _ _)))
    (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))

end MainFormulas

/-! ### 2. Boundary Witnesses and Counterexamples for Section 3 -/

section Counterexamples

private lemma connected_completeBipartiteGraph {α β : Type*} [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  refine ⟨fun u v ↦ ?_⟩
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · exact ⟨.cons (show (completeBipartiteGraph α β).Adj (.inl a₁) (.inr b₀) from
        Or.inl ⟨rfl, rfl⟩)
      (.cons (show (completeBipartiteGraph α β).Adj (.inr b₀) (.inl a₂) from
        Or.inr ⟨rfl, rfl⟩) .nil)⟩
  · exact ⟨.cons (Or.inl ⟨rfl, rfl⟩) .nil⟩
  · exact ⟨.cons (Or.inr ⟨rfl, rfl⟩) .nil⟩
  · exact ⟨.cons (show (completeBipartiteGraph α β).Adj (.inr b₁) (.inl a₀) from
        Or.inr ⟨rfl, rfl⟩)
      (.cons (show (completeBipartiteGraph α β).Adj (.inl a₀) (.inr b₂) from
        Or.inl ⟨rfl, rfl⟩) .nil)⟩

private lemma isRegularOfDegree_zero_completeGraph_fin_one :
    (SimpleGraph.completeGraph (Fin 1)).IsRegularOfDegree 0 := by
  intro v
  have hlt := (SimpleGraph.completeGraph (Fin 1)).degree_lt_card_verts v
  simp only [Fintype.card_fin] at hlt
  omega

private lemma adjSpectrum_completeGraph_fin_one :
    adjSpectrum (SimpleGraph.completeGraph (Fin 1)) = {0} := by
  ext θ
  rw [adjSpectrum_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hadj0 : (SimpleGraph.completeGraph (Fin 1)).adjMatrix ℝ = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [hadj0]
  simp only [Matrix.zero_mulVec]
  exact ⟨fun ⟨x, hx0, h0⟩ ↦ (smul_eq_zero.mp h0.symm).resolve_right hx0, fun hθ ↦ by
    subst hθ
    exact ⟨fun _ ↦ 1, Function.ne_iff.mpr ⟨0, one_ne_zero⟩, by simp⟩⟩

/-- **Boundary witness for the `Γ₁` characterization**: on `G = K₂` and `H = K₁`, `-1` belongs
to `(G.corona H).qecLagrangeSpectrum ∩ coronaGamma1Set H` (at the pole `Q_H(-1) = 0`), whereas
`coronaPsiInv H G.qec = -2 + √2 ≠ -1`. Moreover `-3 ∈ coronaGamma1Set H` does not belong to
`(G.corona H).qecLagrangeSpectrum`. -/
theorem gamma1_nonmax_witness :
    let G := SimpleGraph.completeGraph (Fin 2)
    let H := SimpleGraph.completeGraph (Fin 1)
    G.Connected ∧
      2 ≤ Fintype.card (Fin 2) ∧
      1 ≤ Fintype.card (Fin 1) ∧
      (-1 : ℝ) ∈ (G.corona H).qecLagrangeSpectrum ∩ coronaGamma1Set H ∧
      coronaPsiInv H G.qec = -2 + Real.sqrt 2 ∧
      (-1 : ℝ) ≠ coronaPsiInv H G.qec ∧
      (-3 : ℝ) ∈ coronaGamma1Set H ∧
      (-3 : ℝ) ∉ (G.corona H).qecLagrangeSpectrum := by
  dsimp only
  let G := SimpleGraph.completeGraph (Fin 2)
  let H := SimpleGraph.completeGraph (Fin 1)
  have hG : G.Connected := SimpleGraph.connected_top
  have hH_reg : H.IsRegularOfDegree 0 := isRegularOfDegree_zero_completeGraph_fin_one
  have hmem_g1 : (-1 : ℝ) ∈ coronaGamma1Set H := by
    rw [mem_coronaGamma1Set_iff, adjSpectrum_completeGraph_fin_one]
    norm_num
  have hpole : coronaPsiPole H = -1 := by
    rw [coronaPsiPole_of_isRegularOfDegree hH_reg]
    norm_num
  have hQ0 : coronaPsiDenomPoly H (-1) = 0 := by
    rw [← hpole]
    exact coronaPsiDenomPoly_coronaPsiPole H
  have hmem_spec : (-1 : ℝ) ∈ (G.corona H).qecLagrangeSpectrum :=
    (mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff H hG hmem_g1).mpr (Or.inl hQ0)
  have hinv : coronaPsiInv H G.qec = -2 + Real.sqrt 2 := by
    have hqec : G.qec = -1 := SimpleGraph.qec_completeGraph
    rw [hqec, coronaPsiInv_of_isRegularOfDegree hH_reg]
    have hcard : (Fintype.card (Fin 1) : ℝ) = 1 := by norm_num
    rw [hcard, Nat.cast_zero]
    have hrad : ((-1 : ℝ) * (1 + 1) - 0 - 2) ^ 2 + 4 * (-1) * (0 + 2) = 2 ^ 2 * 2 := by norm_num
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have hne : (-1 : ℝ) ≠ coronaPsiInv H G.qec := by
    rw [hinv]
    intro heq
    have h1 : Real.sqrt 2 = 1 := by linarith
    have h2 : Real.sqrt 2 ^ 2 = 1 := by rw [h1]; norm_num
    rw [Real.sq_sqrt zero_le_two] at h2
    norm_num at h2
  have hmem_m3 : (-3 : ℝ) ∈ coronaGamma1Set H := by
    rw [mem_coronaGamma1Set_iff, adjSpectrum_completeGraph_fin_one]
    norm_num
  have hnot_m3 : (-3 : ℝ) ∉ (G.corona H).qecLagrangeSpectrum := by
    rw [mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff H hG hmem_m3]
    rintro (hQ | ⟨_, hlam⟩)
    · have hM := mainEigenvalueFinset_eq_singleton_of_isRegularOfDegree hH_reg
      have hw := mainEigenvalueWeight_of_isRegularOfDegree hH_reg
      have hQ_val : coronaPsiDenomPoly H (-3) = -4 := by
        rw [coronaPsiDenomPoly_def, coronaPsiNumerPoly_def, hM, Finset.prod_singleton,
          Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, mul_one, hw]
        norm_num
      linarith
    · have hpsi_val : coronaPsi H (-3) = -3 / 4 := by
        rw [coronaPsi_of_isRegularOfDegree hH_reg]
        norm_num
      rw [hpsi_val] at hlam
      obtain ⟨f, mu, hsol⟩ := hlam
      obtain ⟨hf_eq, hf_sum, hf_sq⟩ := SimpleGraph.isQECLagrangeSolution_iff_mulVec.mp hsol
      have hquad : f ⬝ᵥ (G.distanceMatrix ℝ *ᵥ f) = -1 := by
        simp only [Fin.sum_univ_two] at hf_sum hf_sq
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, SimpleGraph.distanceMatrix_apply,
          G, SimpleGraph.dist_self, SimpleGraph.dist_top_of_ne (by decide : (0 : Fin 2) ≠ 1),
          SimpleGraph.dist_top_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_zero, Nat.cast_one]
        nlinarith
      have hlam_eq := hsol.lam_eq
      rw [hquad] at hlam_eq
      norm_num at hlam_eq
  exact ⟨hG, by decide, by decide, ⟨hmem_spec, hmem_g1⟩, hinv, hne, hmem_m3, hnot_m3⟩

/-- **Counterexample to the unamended `⇒` implication on `Γ₂`**: on
`G = K_{2,3} ⊙ K_{2,2}` and `H = K₁`, `G` is connected on `25 ≥ 2` vertices, `0 ∈ coronaGamma2Set`
belongs to `(G.corona H).qecLagrangeSpectrum`, yet `G.qec ≠ 0` (in fact `0 < G.qec`) and
`-2 ∉ adjSpectrum H`. -/
theorem counterexample_lemma_gamma2 :
    let G₀ := completeBipartiteGraph (Fin 2) (Fin 3)
    let H₀ := completeBipartiteGraph (Fin 2) (Fin 2)
    let G := G₀.corona H₀
    let H := SimpleGraph.completeGraph (Fin 1)
    G.Connected ∧
      2 ≤ Fintype.card ((Fin 2 ⊕ Fin 3) ⊕ ((Fin 2 ⊕ Fin 3) × (Fin 2 ⊕ Fin 2))) ∧
      1 ≤ Fintype.card (Fin 1) ∧
      (0 : ℝ) ∈ coronaGamma2Set ∧
      (0 : ℝ) ∈ (G.corona H).qecLagrangeSpectrum ∧
      G.qec ≠ 0 ∧
      (-2 : ℝ) ∉ adjSpectrum H := by
  dsimp only
  let G₀ := completeBipartiteGraph (Fin 2) (Fin 3)
  let H₀ := completeBipartiteGraph (Fin 2) (Fin 2)
  let G := G₀.corona H₀
  let H := SimpleGraph.completeGraph (Fin 1)
  have hG₀ : G₀.Connected := connected_completeBipartiteGraph
  have hG : G.Connected := hG₀.corona H₀
  have hm2_H₀ : (-2 : ℝ) ∈ adjSpectrum H₀ := by
    classical
    rw [adjSpectrum_def]
    let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    refine ⟨x, Function.ne_iff.mpr ⟨.inl 0, by simp [x]⟩, ?_⟩
    ext v
    rcases v with a | b <;>
      simp [H₀, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply]
  have h0_in_G : (0 : ℝ) ∈ G.qecLagrangeSpectrum :=
    zero_mem_qecLagrangeSpectrum_corona_of_qec_eq_zero_or_neg_two_mem hG₀ (Or.inr hm2_H₀)
  have h0_in_GH : (0 : ℝ) ∈ (G.corona H).qecLagrangeSpectrum :=
    (mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff H hG
      (mem_coronaGamma2Set_iff.mpr rfl)).mpr (Or.inl h0_in_G)
  have hqec_pos : 0 < G.qec := by
    have hpos₀ : 0 < G₀.qec := SimpleGraph.qec_completeBipartiteGraph_two_three_pos
    have hinv_pos : 0 < coronaPsiInv H₀ G₀.qec :=
      lt_of_le_of_lt (coronaPsiInv_zero_nonneg H₀) (strictMono_coronaPsiInv H₀ hpos₀)
    have hinv_mem : coronaPsiInv H₀ G₀.qec ∈ G.qecLagrangeSpectrum :=
      coronaPsiInv_qec_mem_qecLagrangeSpectrum H₀ hG₀
    exact hinv_pos.trans_le (G.isGreatest_qecLagrangeSpectrum.2 hinv_mem)
  have hm2_not_H : (-2 : ℝ) ∉ adjSpectrum H := by
    rw [adjSpectrum_completeGraph_fin_one]
    norm_num
  exact ⟨hG, by decide, by decide, mem_coronaGamma2Set_iff.mpr rfl, h0_in_GH, hqec_pos.ne',
    hm2_not_H⟩

/-- **Counterexample to the unamended `⇒` implication on `Γ₃`**: on `G = K_{2,2}`, `H = K_{1,5}`,
and `λ = √5 - 2`, `G` is connected on `4 ≥ 2` vertices, `λ ∈ coronaGamma3Set H`, and
`λ ∈ (G.corona H).qecLagrangeSpectrum`, yet `ker(A_H + (2 + λ) I)` contains no nonzero zero-sum
vector. -/
theorem counterexample_lemma_gamma3 :
    let G := completeBipartiteGraph (Fin 2) (Fin 2)
    let H := completeBipartiteGraph (Fin 1) (Fin 5)
    let lam := Real.sqrt 5 - 2
    G.Connected ∧
      2 ≤ Fintype.card (Fin 2 ⊕ Fin 2) ∧
      1 ≤ Fintype.card (Fin 1 ⊕ Fin 5) ∧
      lam ∈ coronaGamma3Set H ∧
      lam ∈ (G.corona H).qecLagrangeSpectrum ∧
      ¬ ∃ x : Fin 1 ⊕ Fin 5 → ℝ,
          x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ v, x v = 0 := by
  dsimp only
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  let H := completeBipartiteGraph (Fin 1) (Fin 5)
  let lam := Real.sqrt 5 - 2
  have hG : G.Connected := connected_completeBipartiteGraph
  have hr5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have h2 : Real.sqrt 5 = 2 := by dsimp [lam] at h0; linarith
    have h4 : Real.sqrt 5 ^ 2 = 4 := by rw [h2]; norm_num
    linarith
  have hspec : -2 - lam ∈ adjSpectrum H := by
    classical
    have heq : -2 - lam = -Real.sqrt 5 := by dsimp [lam]; ring
    rw [heq, adjSpectrum_def]
    let w : Fin 1 ⊕ Fin 5 → ℝ := Sum.elim (fun _ ↦ Real.sqrt 5) (fun _ ↦ -1)
    refine ⟨w, Function.ne_iff.mpr ⟨.inr 0, by simp [w]⟩, ?_⟩
    ext v
    rcases v with a | b
    · fin_cases a
      simp [H, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply]
    · simp [H, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply]
  have h3 : lam ∈ coronaGamma3Set H := mem_coronaGamma3Set_iff.mpr ⟨hspec, hlam_ne⟩
  have h0G : (0 : ℝ) ∈ G.qecLagrangeSpectrum := by
    have hqec0 : G.qec = 0 := SimpleGraph.qec_completeBipartiteGraph_two_two
    exact hqec0 ▸ G.isGreatest_qecLagrangeSpectrum.1
  have hmem_GH : lam ∈ (G.corona H).qecLagrangeSpectrum :=
    (mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff H hG h3).mpr (Or.inr h0G)
  have hno_ker : ¬ ∃ x : Fin 1 ⊕ Fin 5 → ℝ,
      x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ v, x v = 0 := by
    classical
    rintro ⟨x, hx0, hker, hsum⟩
    have hshift : 2 + lam = Real.sqrt 5 := by dsimp [lam]; ring
    rw [hshift, shiftedAdj_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hker
    have hleaf : ∀ b : Fin 5, x (.inl 0) + Real.sqrt 5 * x (.inr b) = 0 := fun b ↦ by
      have hb := congrFun hker (.inr b)
      have hadj : ((H.adjMatrix ℝ) *ᵥ x) (.inr b) = x (.inl 0) := by
        simp [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply]
      simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hadj] using hb
    have hsum_split : x (.inl 0) + ∑ b : Fin 5, x (.inr b) = 0 := by
      simpa [Fintype.sum_sum_type, Fin.sum_univ_one] using hsum
    have hsum_leaf : (5 : ℝ) * x (.inl 0) + Real.sqrt 5 * ∑ b : Fin 5, x (.inr b) = 0 := by
      have h1 : ∑ b : Fin 5, (x (.inl 0) + Real.sqrt 5 * x (.inr b)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ hleaf b
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at h1
      norm_num at h1
      exact h1
    have hr5_ne_5 : (5 : ℝ) - Real.sqrt 5 ≠ 0 := by
      intro heq
      have h5 : Real.sqrt 5 = 5 := by linarith
      have h25 : Real.sqrt 5 ^ 2 = 25 := by rw [h5]; norm_num
      linarith
    have hx_inl : x (.inl 0) = 0 := by
      have hmul : (5 - Real.sqrt 5) * x (.inl 0) = 0 := by
        have hsum_inr : ∑ b : Fin 5, x (.inr b) = -x (.inl 0) := by linarith
        rw [hsum_inr] at hsum_leaf
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr5_ne_5
    apply hx0
    ext v
    rcases v with a | b
    · fin_cases a; exact hx_inl
    · have hb := hleaf b
      rw [hx_inl, zero_add] at hb
      exact (mul_eq_zero.mp hb).resolve_left hr5_pos.ne'
  exact ⟨hG, by decide, by decide, h3, hmem_GH, hno_ker⟩

end Counterexamples

end Papers.arxiv_2603_14962
