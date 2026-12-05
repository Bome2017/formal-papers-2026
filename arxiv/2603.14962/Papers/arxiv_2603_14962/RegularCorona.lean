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
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2603_14962.CoronaGeneral

/-!
# Regular-Fiber Corona QEC Classification, Boundary Errata, and QE Class Characterization

This module formalizes Section 4 of `arXiv:2603.14962`, characterizing `(G.corona H).qec` and
QE-class membership of the corona graph `G ⊙ H` when `G` is connected (`|V₁| ≥ 2`) and `H` is
finite `κ`-regular (`|V₂| ≥ 1`), under standard Lean axioms.

## Main declarations

- **Proposition 6 & edge cases**:
  `qec_corona_prop_of_isRegularOfDegree`, `prop_gamma3_subclaim_edge_cases`.
- **Theorem 7 (`ψ_H⁻¹(QEC(G))` regime)**:
  `le_coronaPsiInv_iff_of_isRegularOfDegree`,
  `qec_corona_eq_coronaPsiInv_iff_of_isRegularOfDegree`,
  `qec_corona_eq_coronaPsiInv_quad_of_isRegularOfDegree`,
  `qec_corona_eq_coronaPsiInv_of_threshold_nonpos`, `qec_corona_eq_coronaPsiInv_case_i`,
  `qec_corona_eq_coronaPsiInv_case_ii`, `qec_corona_eq_coronaPsiInv_case_iii`.
- **Theorem 8 (`QEC(G ⊙ H) = 0`)**:
  `qec_corona_eq_zero_iff_of_isRegularOfDegree`, `qec_corona_eq_zero_case_i`,
  `qec_corona_eq_zero_case_ii`.
- **Theorem 9 (`-2 - min ev(A_H)` regime & errata)**:
  `qec_corona_eq_gamma3_iff_of_isRegularOfDegree`, `qec_corona_eq_gamma3_case_i_repaired`,
  `qec_corona_eq_gamma3_case_ii`, `qec_corona_eq_gamma3_case_iii`,
  `counterexample_theoIII_case_i`, `counterexample_theoIII_case_i_nontrivial`.
- **Corollary 10 & joint-satisfiability witnesses**:
  `isOfQEClass_corona_iff_of_isRegularOfDegree`, `witness_corona_qe_c4`,
  `witness_corona_non_qe_k33`, `witness_corona_psi_p3_k1`.

## Source correspondence

`FBS-Mathematical_Sciences.tex` (Section 4, lines 713--1208):
Proposition 6 (`\label{prop:corona graph of G and H}`, lines 717--754), Theorem 7
(`\label{theo II : QEC of corona graph G and H}`, lines 825--852), Theorem 8
(`\label{theorem corona graph with lambda equal zero}`, lines 968--984), Theorem 9
(`\label{theo III : QEC of corona graph G and H - min eigenvalue case}`, lines 1047--1077), and
Corollary 10 (`\label{corollary IV : corona QE class}`, lines 1196--1201).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2603_14962

/-! ### 1. Finite-Graph Spectral Helpers -/

section SpectralHelpers

private lemma isRegularOfDegree_congr_locallyFinite {V : Type*} {H : SimpleGraph V}
    {inst₁ inst₂ : H.LocallyFinite} {κ : ℕ}
    (h : @SimpleGraph.IsRegularOfDegree V H inst₁ κ) :
    @SimpleGraph.IsRegularOfDegree V H inst₂ κ :=
  (funext fun _ ↦ Subsingleton.elim _ _ : inst₁ = inst₂) ▸ h

private lemma isRegularOfDegree_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    {d : ℕ} (ha : Fintype.card α = d) (hb : Fintype.card β = d)
    [DecidableRel (_root_.completeBipartiteGraph α β).Adj] :
    (_root_.completeBipartiteGraph α β).IsRegularOfDegree d := by
  classical
  intro v
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  rcases v with _ | _
  · rw [← hb]; exact Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ match w, hw with | .inr y, _ => y
        invFun := fun y ↦ ⟨.inr y, by simp [SimpleGraph.mem_neighborSet]⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          rcases w with _ | _ <;> simp [SimpleGraph.mem_neighborSet] at hw ⊢
        right_inv := fun _ ↦ rfl }
  · rw [← ha]; exact Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ match w, hw with | .inl x, _ => x
        invFun := fun x ↦ ⟨.inl x, by simp [SimpleGraph.mem_neighborSet]⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          rcases w with _ | _ <;> simp [SimpleGraph.mem_neighborSet] at hw ⊢
        right_inv := fun _ ↦ rfl }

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
    ext i j; fin_cases i; fin_cases j; simp
  rw [hadj0]
  simp only [Matrix.zero_mulVec]
  exact ⟨fun ⟨x, hx0, h0⟩ ↦ (smul_eq_zero.mp h0.symm).resolve_right hx0, fun hθ ↦ by
    subst hθ; exact ⟨fun _ ↦ 1, Function.ne_iff.mpr ⟨0, one_ne_zero⟩, by simp⟩⟩

private lemma minAdjEigenvalue_completeGraph_fin_one :
    minAdjEigenvalue (SimpleGraph.completeGraph (Fin 1)) = 0 := by
  rw [minAdjEigenvalue_def, adjSpectrum_completeGraph_fin_one, csInf_singleton]

private lemma coronaGamma3_completeGraph_fin_one :
    coronaGamma3 (SimpleGraph.completeGraph (Fin 1)) = ⊥ := by
  refine coronaGamma3_eq_bot_of_empty (Set.eq_empty_iff_forall_notMem.mpr ?_)
  rintro lam ⟨_, x, hx0, _, hx_sum⟩
  apply hx0; ext v; fin_cases v
  simpa [Fin.sum_univ_one] using hx_sum

private lemma completeBipartite_mulVec_sum {m : ℕ} (x : Fin m ⊕ Fin m → ℝ) :
    let _ : DecidableRel (_root_.completeBipartiteGraph (Fin m) (Fin m)).Adj :=
      Classical.decRel _
    (∀ i : Fin m, ((_root_.completeBipartiteGraph (Fin m) (Fin m)).adjMatrix ℝ *ᵥ x) (.inl i) =
      ∑ j : Fin m, x (.inr j)) ∧
    (∀ j : Fin m, ((_root_.completeBipartiteGraph (Fin m) (Fin m)).adjMatrix ℝ *ᵥ x) (.inr j) =
      ∑ i : Fin m, x (.inl i)) := by
  classical
  constructor <;> intro idx <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma minAdjEigenvalue_completeBipartite_diag (m : ℕ) [NeZero m] :
    minAdjEigenvalue (_root_.completeBipartiteGraph (Fin m) (Fin m)) = -(m : ℝ) := by
  classical
  let H := _root_.completeBipartiteGraph (Fin m) (Fin m)
  have hmem : (-(m : ℝ)) ∈ adjSpectrum H := by
    rw [adjSpectrum_def]
    let x : Fin m ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    refine ⟨x, Function.ne_iff.mpr ⟨.inl ⟨0, NeZero.pos m⟩, by simp [x]⟩, ?_⟩
    ext v; rcases v with i | j <;> simp [H, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  refine le_antisymm (minAdjEigenvalue_le_of_mem_adjSpectrum H hmem) ?_
  have hspec := minAdjEigenvalue_mem_adjSpectrum H
  rw [adjSpectrum_def] at hspec
  obtain ⟨x, hx0, hx⟩ := hspec
  let θ := minAdjEigenvalue H
  obtain ⟨hL, hR⟩ := completeBipartite_mulVec_sum x
  let sL : ℝ := ∑ i : Fin m, x (.inl i)
  let sR : ℝ := ∑ j : Fin m, x (.inr j)
  have hL_eq : ∀ i : Fin m, sR = θ * x (.inl i) := fun i ↦ by
    have h := congrFun hx (.inl i); rw [hL i, Pi.smul_apply, smul_eq_mul] at h; exact h
  have hR_eq : ∀ j : Fin m, sL = θ * x (.inr j) := fun j ↦ by
    have h := congrFun hx (.inr j); rw [hR j, Pi.smul_apply, smul_eq_mul] at h; exact h
  have hs1 : (m : ℝ) * sR = θ * sL := by
    have h : ∑ _ : Fin m, sR = ∑ i : Fin m, θ * x (.inl i) :=
      Finset.sum_congr rfl fun i _ ↦ hL_eq i
    simpa [sL, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum] using h
  have hs2 : (m : ℝ) * sL = θ * sR := by
    have h : ∑ _ : Fin m, sL = ∑ j : Fin m, θ * x (.inr j) :=
      Finset.sum_congr rfl fun j _ ↦ hR_eq j
    simpa [sR, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum] using h
  by_cases hθ0 : θ = 0
  · change -(m : ℝ) ≤ θ; linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hsqL : (θ ^ 2 - (m : ℝ) ^ 2) * sL = 0 := by
      linear_combination -θ * hs1 - (m : ℝ) * hs2
    have hsqR : (θ ^ 2 - (m : ℝ) ^ 2) * sR = 0 := by
      linear_combination -θ * hs2 - (m : ℝ) * hs1
    have hne : sL ≠ 0 ∨ sR ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hx0; ext v
      rcases v with i | j
      · exact (mul_eq_zero.mp ((hL_eq i).symm.trans hboth.2)).resolve_left hθ0
      · exact (mul_eq_zero.mp ((hR_eq j).symm.trans hboth.1)).resolve_left hθ0
    have hsq : θ ^ 2 - (m : ℝ) ^ 2 = 0 := hne.elim
      (fun h ↦ (mul_eq_zero.mp hsqL).resolve_right h)
      (fun h ↦ (mul_eq_zero.mp hsqR).resolve_right h)
    rcases mul_eq_zero.mp (by linarith : (θ - m) * (θ + m) = 0) with _ | _ <;>
      · change -(m : ℝ) ≤ θ; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma coronaGamma3_k22 :
    coronaGamma3 (_root_.completeBipartiteGraph (Fin 2) (Fin 2)) = (-2 : EReal) := by
  classical
  let H := _root_.completeBipartiteGraph (Fin 2) (Fin 2)
  have hle : coronaGamma3 H ≤ (-2 : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨lam, ⟨h3, x, hx0, hker, hx_sum⟩, rfl⟩
    rw [mem_coronaGamma3Set_iff] at h3
    have heig : H.adjMatrix ℝ *ᵥ x = (-2 - lam) • x := by
      simpa [clAdjMatrix_def] using shiftedAdj_mulVec_eq_zero_iff_clAdj.mp hker
    obtain ⟨hL, hR⟩ := completeBipartite_mulVec_sum x
    let sL : ℝ := ∑ i : Fin 2, x (.inl i)
    let sR : ℝ := ∑ j : Fin 2, x (.inr j)
    have hL_eq : ∀ i : Fin 2, sR = (-2 - lam) * x (.inl i) := fun i ↦ by
      have h := congrFun heig (.inl i); rw [hL i, Pi.smul_apply, smul_eq_mul] at h; exact h
    have hR_eq : ∀ j : Fin 2, sL = (-2 - lam) * x (.inr j) := fun j ↦ by
      have h := congrFun heig (.inr j); rw [hR j, Pi.smul_apply, smul_eq_mul] at h; exact h
    have hs1 : 2 * sR = (-2 - lam) * sL := by
      have := hL_eq 0; have := hL_eq 1; simp only [sL, Fin.sum_univ_two]; linarith
    have hsum : sL + sR = 0 := by simpa [sL, sR, Fintype.sum_sum_type] using hx_sum
    have hsL0 : sL = 0 := (mul_eq_zero.mp (by linarith : lam * sL = 0)).resolve_left h3.2
    have hsR0 : sR = 0 := by linarith
    have hθ0 : -2 - lam = 0 := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
      rcases v with i | j
      · exact (mul_eq_zero.mp ((hL_eq i).symm.trans hsR0)).resolve_right (by simpa using hv)
      · exact (mul_eq_zero.mp ((hR_eq j).symm.trans hsL0)).resolve_right (by simpa using hv)
    exact (EReal.coe_neg 2) ▸ EReal.coe_le_coe (by linarith)
  refine le_antisymm hle ?_
  let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, -1] ![0, 0]
  have hx0 : x ≠ 0 := Function.ne_iff.mpr ⟨.inl 0, by simp [x]⟩
  have hspec0 : -2 - (-2 : ℝ) ∈ adjSpectrum H := by
    rw [show -2 - (-2 : ℝ) = 0 by ring, adjSpectrum_def]
    refine ⟨x, hx0, ?_⟩
    ext v; rcases v with a | b <;> [fin_cases a; fin_cases b] <;>
      simp [H, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hker : shiftedAdj H (2 + (-2 : ℝ)) *ᵥ x = 0 := by
    rw [shiftedAdj_mulVec_eq_zero_iff_clAdj, clAdjMatrix_def]
    ext v; rcases v with a | b <;> [fin_cases a; fin_cases b] <;>
      simp [H, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hmem : ((-2 : ℝ) : EReal) ≤ coronaGamma3 H :=
    le_sSup (Set.mem_image_of_mem (fun r : ℝ ↦ (r : EReal))
      ⟨mem_coronaGamma3Set_iff.mpr ⟨hspec0, by norm_num⟩, x, hx0, hker,
        by simp [x, Fintype.sum_sum_type, Fin.sum_univ_two]⟩)
  rwa [EReal.coe_neg] at hmem

private lemma isRegularOfDegree_one_k2_sum_k2 :
    ((SimpleGraph.completeGraph (Fin 2)).sum
      (SimpleGraph.completeGraph (Fin 2))).IsRegularOfDegree 1 := by
  intro v
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_one_iff]
  rcases v with a | b <;> [rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl;
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl] <;>
    [refine ⟨⟨.inl 1, by simp [SimpleGraph.mem_neighborSet]⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩;
     refine ⟨⟨.inl 0, by simp [SimpleGraph.mem_neighborSet]⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩;
     refine ⟨⟨.inr 1, by simp [SimpleGraph.mem_neighborSet]⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩;
     refine ⟨⟨.inr 0, by simp [SimpleGraph.mem_neighborSet]⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩] <;>
    · simp only [SimpleGraph.mem_neighborSet] at hw
      rcases w with c | d <;> [rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl;
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl] <;> simp_all

private lemma minAdjEigenvalue_k2_sum_k2 :
    minAdjEigenvalue
      ((SimpleGraph.completeGraph (Fin 2)).sum (SimpleGraph.completeGraph (Fin 2))) = -1 := by
  classical
  let H := (SimpleGraph.completeGraph (Fin 2)).sum (SimpleGraph.completeGraph (Fin 2))
  have hmem : (-1 : ℝ) ∈ adjSpectrum H := by
    rw [adjSpectrum_def]
    let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, -1] ![0, 0]
    refine ⟨x, Function.ne_iff.mpr ⟨.inl 0, by simp [x]⟩, ?_⟩
    ext v; rcases v with a | b <;> [fin_cases a; fin_cases b] <;>
      simp [H, x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  refine le_antisymm (minAdjEigenvalue_le_of_mem_adjSpectrum H hmem) ?_
  have hmin_spec := minAdjEigenvalue_mem_adjSpectrum H
  rw [adjSpectrum_def] at hmin_spec
  obtain ⟨x, hx0, hx⟩ := hmin_spec
  let θ := minAdjEigenvalue H
  have hL0 : x (.inl 1) = θ * x (.inl 0) := by
    simpa [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] using
      congrFun hx (.inl 0)
  have hL1 : x (.inl 0) = θ * x (.inl 1) := by
    simpa [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] using
      congrFun hx (.inl 1)
  have hR0 : x (.inr 1) = θ * x (.inr 0) := by
    simpa [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] using
      congrFun hx (.inr 0)
  have hR1 : x (.inr 0) = θ * x (.inr 1) := by
    simpa [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] using
      congrFun hx (.inr 1)
  have hsq_all : ∀ w, (θ ^ 2 - 1) * x w = 0 := fun w ↦ by
    rcases w with a | b
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · linear_combination -θ * hL0 - hL1
      · linear_combination -θ * hL1 - hL0
    · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · linear_combination -θ * hR0 - hR1
      · linear_combination -θ * hR1 - hR0
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hx0
  have hsq : θ ^ 2 - 1 = 0 := (mul_eq_zero.mp (hsq_all w)).resolve_right (by simpa using hw)
  rcases mul_eq_zero.mp (by linarith : (θ - 1) * (θ + 1) = 0) with _ | _ <;>
    · change -1 ≤ θ; linarith

end SpectralHelpers

/-! ### 2. Proposition 6 and Subclaim Edge Cases -/

section Proposition6

/-- **Proposition 6 (`\label{prop:corona graph of G and H}`)**: for any nontrivial finite
connected graph `G` and `κ`-regular graph `H` on `n = |V₂| ≥ 1` vertices, `((G.corona H).qec :
EReal)` equals `max (ψ_H⁻¹(G.qec)) (max γ₂ (-2 - min ev(A_H)))` (without requiring
`-2 - ψ_H⁻¹(G.qec) ∉ ev(A_H)`), `G.corona H` satisfies the real identity `(G.corona H).qec =
max (ψ_H⁻¹(G.qec)) (-2 - min ev(A_H))`, `ψ_H⁻¹(G.qec)` has the closed-form quadratic formula,
`γ₂` satisfies its piecewise characterization, and `coronaGamma3 H = -2 - min ev(A_H)` whenever
`|V₂| ≥ 2` and `min ev(A_H) ≠ -2`. -/
theorem qec_corona_prop_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    let n := (Fintype.card V₂ : ℝ)
    ((G.corona H).qec : EReal) =
        max (coronaPsiInv H G.qec : EReal)
          (max (coronaGamma2 G H) ((-2 - minAdjEigenvalue H : ℝ) : EReal)) ∧
      (G.corona H).qec = max (coronaPsiInv H G.qec) (-2 - minAdjEigenvalue H) ∧
      coronaPsiInv H G.qec = (((n + 1) * G.qec - ((κ : ℝ) + 2)) + Real.sqrt
        (((n + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 + 4 * ((κ : ℝ) + 2) * G.qec)) / 2 ∧
      (coronaGamma2 G H = 0 ↔ G.qec = 0 ∨ (-2 : ℝ) ∈ adjSpectrum H) ∧
      (coronaGamma2 G H = ⊥ ↔ G.qec ≠ 0 ∧ (-2 : ℝ) ∉ adjSpectrum H) ∧
      (Nontrivial V₂ → minAdjEigenvalue H ≠ -2 →
        coronaGamma3 H = ((-2 - minAdjEigenvalue H : ℝ) : EReal)) := by
  refine ⟨qec_corona_ereal_of_isRegularOfDegree hG hH,
    qec_corona_of_isRegularOfDegree hG hH, ?_, coronaGamma2_eq_zero_iff,
    coronaGamma2_eq_bot_iff, fun _ hmin ↦ coronaGamma3_of_isRegularOfDegree hH hmin⟩
  rw [coronaPsiInv_of_isRegularOfDegree hH]; simp only [sub_sub, mul_assoc, mul_comm G.qec]

/-- **Boundary edge cases for the Proposition 6 subclaim `γ₃ = -2 - min ev(A_H)`**: the literal
sub-identity fails both when `|V₂| = 1` (`H = K₁`: `coronaGamma3 K₁ = ⊥ ≠ -2`) and when
`min ev(A_H) = -2` (`H = K₂,₂`: `coronaGamma3 K₂,₂ = -2 ≠ 0`), while the full regular-fiber QEC
formula continues to hold unconditionally in both cases. -/
theorem prop_gamma3_subclaim_edge_cases :
    let G := SimpleGraph.completeGraph (Fin 2)
    let H₁ := SimpleGraph.completeGraph (Fin 1)
    let H₂ := _root_.completeBipartiteGraph (Fin 2) (Fin 2)
    let _ : DecidableRel H₂.Adj := Classical.decRel H₂.Adj
    H₁.IsRegularOfDegree 0 ∧ minAdjEigenvalue H₁ = 0 ∧ coronaGamma3 H₁ = ⊥ ∧
      coronaGamma3 H₁ ≠ ((-2 - minAdjEigenvalue H₁ : ℝ) : EReal) ∧
      (G.corona H₁).qec = max (coronaPsiInv H₁ G.qec) (-2 - minAdjEigenvalue H₁) ∧
      H₂.IsRegularOfDegree 2 ∧ minAdjEigenvalue H₂ = -2 ∧ coronaGamma3 H₂ = (-2 : EReal) ∧
      ((-2 - minAdjEigenvalue H₂ : ℝ) : EReal) = 0 ∧
      coronaGamma3 H₂ ≠ ((-2 - minAdjEigenvalue H₂ : ℝ) : EReal) ∧
      (G.corona H₂).qec = max (coronaPsiInv H₂ G.qec) (-2 - minAdjEigenvalue H₂) := by
  dsimp only
  let G := SimpleGraph.completeGraph (Fin 2)
  let H₁ := SimpleGraph.completeGraph (Fin 1)
  let H₂ := _root_.completeBipartiteGraph (Fin 2) (Fin 2)
  let _ : DecidableRel H₂.Adj := Classical.decRel H₂.Adj
  have hG : G.Connected := SimpleGraph.connected_top
  have hreg1 : H₁.IsRegularOfDegree 0 := isRegularOfDegree_zero_completeGraph_fin_one
  have hmin1 : minAdjEigenvalue H₁ = 0 := minAdjEigenvalue_completeGraph_fin_one
  have hg3_1 : coronaGamma3 H₁ = ⊥ := coronaGamma3_completeGraph_fin_one
  have hne1 : coronaGamma3 H₁ ≠ ((-2 - minAdjEigenvalue H₁ : ℝ) : EReal) :=
    hg3_1 ▸ EReal.bot_ne_coe _
  have hreg2 : H₂.IsRegularOfDegree 2 :=
    isRegularOfDegree_completeBipartiteGraph (Fintype.card_fin 2) (Fintype.card_fin 2)
  have hmin2 : minAdjEigenvalue H₂ = -2 := minAdjEigenvalue_completeBipartite_diag 2
  have hg3_2 : coronaGamma3 H₂ = (-2 : EReal) := coronaGamma3_k22
  have hrhs2 : ((-2 - minAdjEigenvalue H₂ : ℝ) : EReal) = 0 := by rw [hmin2]; norm_num
  have hne2 : coronaGamma3 H₂ ≠ ((-2 - minAdjEigenvalue H₂ : ℝ) : EReal) := by
    rw [hg3_2, hrhs2]; norm_num
  exact ⟨hreg1, hmin1, hg3_1, hne1, qec_corona_of_isRegularOfDegree hG hreg1,
    hreg2, hmin2, hg3_2, hrhs2, hne2, qec_corona_of_isRegularOfDegree hG hreg2⟩

end Proposition6

/-! ### 3. Theorem 7 (`ψ_H⁻¹(QEC(G))` Regime) -/

section Theorem7

/-- Sharp lower threshold characterization for `γ ≤ ψ_H⁻¹(q)` when `H` is `κ`-regular on
`n = |V₂|` vertices. -/
theorem le_coronaPsiInv_iff_of_isRegularOfDegree {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ)
    {q γ : ℝ} :
    γ ≤ coronaPsiInv H q ↔
      γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) ≤ 0 ∨
        (0 < γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) ∧
          (γ ^ 2 + γ * ((κ : ℝ) + 2)) /
            (γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) ≤ q) := by
  have hden_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) + 1 := by positivity
  have hpole_iff : coronaPsiPole H < γ ↔ 0 < γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) := by
    rw [coronaPsiPole_of_isRegularOfDegree hH, neg_lt_iff_pos_add']
    have hdiv : (2 + (κ : ℝ)) / (1 + (Fintype.card V₂ : ℝ)) + γ =
        (γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) / ((Fintype.card V₂ : ℝ) + 1) := by
      field_simp [hden_pos.ne']; ring
    rw [hdiv, div_pos_iff_of_pos_right hden_pos]
  have hpsi_eq : coronaPsi H γ = (γ ^ 2 + γ * ((κ : ℝ) + 2)) /
      (γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) := by
    rw [coronaPsi_of_isRegularOfDegree hH]; ring_nf
  constructor
  · intro hle
    by_cases hpos : 0 < γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)
    · have hpole : coronaPsiPole H < γ := hpole_iff.mpr hpos
      have hle' : coronaPsiInv H (coronaPsi H γ) ≤ coronaPsiInv H q := by
        rwa [coronaPsiInv_coronaPsi H hpole]
      exact Or.inr ⟨hpos, hpsi_eq ▸ (strictMono_coronaPsiInv H).le_iff_le.mp hle'⟩
    · exact Or.inl (le_of_not_gt hpos)
  · rintro (hnonpos | ⟨hpos, hq⟩)
    · have hpole_le : γ ≤ coronaPsiPole H := by
        by_contra hlt; exact not_lt_of_ge hnonpos (hpole_iff.mp (lt_of_not_ge hlt))
      exact hpole_le.trans (coronaPsiPole_lt_coronaPsiInv H q).le
    · have hpole : coronaPsiPole H < γ := hpole_iff.mpr hpos
      rw [← coronaPsiInv_coronaPsi H hpole]
      exact (strictMono_coronaPsiInv H).monotone (hpsi_eq.symm ▸ hq)

/-- **Sharp equivalence for Theorem 7**: `(G.corona H).qec = coronaPsiInv H G.qec` if and only
if either `γ₃(n + 1) + κ + 2 ≤ 0` or `0 < γ₃(n + 1) + κ + 2` and
`(γ₃² + γ₃(κ + 2)) / (γ₃(n + 1) + κ + 2) ≤ G.qec`. -/
theorem qec_corona_eq_coronaPsiInv_iff_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    let γ₃ := -2 - minAdjEigenvalue H
    let n := (Fintype.card V₂ : ℝ)
    (G.corona H).qec = coronaPsiInv H G.qec ↔
      γ₃ * (n + 1) + ((κ : ℝ) + 2) ≤ 0 ∨
        (0 < γ₃ * (n + 1) + ((κ : ℝ) + 2) ∧
          (γ₃ ^ 2 + γ₃ * ((κ : ℝ) + 2)) / (γ₃ * (n + 1) + ((κ : ℝ) + 2)) ≤ G.qec) := by
  dsimp only
  rw [qec_corona_of_isRegularOfDegree hG hH, max_eq_left_iff]
  exact le_coronaPsiInv_iff_of_isRegularOfDegree hH

/-- Closed-form quadratic root expression whenever `(G.corona H).qec = coronaPsiInv H G.qec`. -/
theorem qec_corona_eq_coronaPsiInv_quad_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ)
    (h : (G.corona H).qec = coronaPsiInv H G.qec) :
    let n := (Fintype.card V₂ : ℝ)
    (G.corona H).qec = (((n + 1) * G.qec - ((κ : ℝ) + 2)) + Real.sqrt
      (((n + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 + 4 * ((κ : ℝ) + 2) * G.qec)) / 2 := by
  dsimp only
  rw [h, coronaPsiInv_of_isRegularOfDegree hH]; simp only [sub_sub, mul_assoc, mul_comm G.qec]

private lemma corona_eq_psi_pair {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hH : H.IsRegularOfDegree κ) (h : (G.corona H).qec = coronaPsiInv H G.qec) :
    (G.corona H).qec = coronaPsiInv H G.qec ∧
      (G.corona H).qec = ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) + Real.sqrt
        ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 +
          4 * ((κ : ℝ) + 2) * G.qec)) / 2 :=
  ⟨h, qec_corona_eq_coronaPsiInv_quad_of_isRegularOfDegree hH h⟩

/-- **Nonpositive-denominator regime of Theorem 7**: whenever
`(-2 - minAdjEigenvalue H) * (n + 1) + (κ + 2) ≤ 0`, `(G.corona H).qec` unconditionally equals
`coronaPsiInv H G.qec` and its closed-form quadratic formula. -/
theorem qec_corona_eq_coronaPsiInv_of_threshold_nonpos {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hle : (-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) ≤ 0) :
    (G.corona H).qec = coronaPsiInv H G.qec ∧
      (G.corona H).qec = ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) + Real.sqrt
        ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 +
          4 * ((κ : ℝ) + 2) * G.qec)) / 2 :=
  corona_eq_psi_pair hH ((qec_corona_eq_coronaPsiInv_iff_of_isRegularOfDegree hG hH).mpr
    (Or.inl hle))

/-- **Theorem 7(i) (`\label{theo II : QEC of corona graph G and H}`)**: generalized without the
unneeded spectral exclusion assumption `-2 - ψ_H⁻¹(QEC(G)) ∉ ev(A_H)`. -/
theorem qec_corona_eq_coronaPsiInv_case_i {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (h1 : ((-2 - minAdjEigenvalue H) ^ 2 + (-2 - minAdjEigenvalue H) * ((κ : ℝ) + 2)) /
        ((-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) < G.qec)
    (h2 : G.qec < 0) (h3 : -2 - minAdjEigenvalue H < 0) :
    (G.corona H).qec = coronaPsiInv H G.qec ∧
      (G.corona H).qec = ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) + Real.sqrt
        ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 +
          4 * ((κ : ℝ) + 2) * G.qec)) / 2 := by
  have hm2_not : (-2 : ℝ) ∉ adjSpectrum H := fun hmem ↦
    not_le_of_gt (by linarith : -2 < minAdjEigenvalue H)
      (minAdjEigenvalue_le_of_mem_adjSpectrum H hmem)
  have hg2 : coronaGamma2 G H = ⊥ := coronaGamma2_eq_bot_iff.mpr ⟨h2.ne, hm2_not⟩
  have hereal : ((G.corona H).qec : EReal) =
      max (coronaPsiInv H G.qec : EReal) ((-2 - minAdjEigenvalue H : ℝ) : EReal) := by
    rw [qec_corona_ereal_of_isRegularOfDegree hG hH, hg2, max_bot_left]
  have hle : -2 - minAdjEigenvalue H ≤ coronaPsiInv H G.qec :=
    (le_coronaPsiInv_iff_of_isRegularOfDegree hH).mpr (by
      by_cases hden : (-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) ≤ 0
      exacts [Or.inl hden, Or.inr ⟨lt_of_not_ge hden, h1.le⟩])
  refine corona_eq_psi_pair hH (EReal.coe_injective ?_)
  rw [hereal, max_eq_left (EReal.coe_le_coe hle)]

/-- **Theorem 7(ii) (`\label{theo II : QEC of corona graph G and H}`)**: generalized without the
unneeded spectral exclusion assumption `-2 - ψ_H⁻¹(QEC(G)) ∉ ev(A_H)`. -/
theorem qec_corona_eq_coronaPsiInv_case_ii {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hqec : 0 < G.qec) (hγ : -2 - minAdjEigenvalue H ≤ 0) :
    (G.corona H).qec = coronaPsiInv H G.qec ∧
      (G.corona H).qec = ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) + Real.sqrt
        ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 +
          4 * ((κ : ℝ) + 2) * G.qec)) / 2 := by
  have hinv_pos := (coronaPsiInv_pos_iff_of_isRegularOfDegree hH).mpr hqec
  refine corona_eq_psi_pair hH ?_
  rw [qec_corona_of_isRegularOfDegree hG hH, max_eq_left (hγ.trans hinv_pos.le)]

/-- **Theorem 7(iii) (`\label{theo II : QEC of corona graph G and H}`)**: generalized without the
unneeded spectral exclusion assumption `-2 - ψ_H⁻¹(QEC(G)) ∉ ev(A_H)`. -/
theorem qec_corona_eq_coronaPsiInv_case_iii {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (h1 : ((-2 - minAdjEigenvalue H) ^ 2 + (-2 - minAdjEigenvalue H) * ((κ : ℝ) + 2)) /
        ((-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) < G.qec)
    (h2 : 0 < -2 - minAdjEigenvalue H) :
    (G.corona H).qec = coronaPsiInv H G.qec ∧
      (G.corona H).qec = ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) + Real.sqrt
        ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 +
          4 * ((κ : ℝ) + 2) * G.qec)) / 2 := by
  have hden : 0 < (-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) :=
    add_pos (mul_pos h2 (by positivity)) (by positivity)
  exact corona_eq_psi_pair hH
    ((qec_corona_eq_coronaPsiInv_iff_of_isRegularOfDegree hG hH).mpr (Or.inr ⟨hden, h1.le⟩))

end Theorem7

/-! ### 4. Theorem 8 (`QEC(G ⊙ H) = 0` Regime) -/

section Theorem8

/-- **Sharp characterization for Theorem 8**: `(G.corona H).qec = 0` if and only if either
`G.qec = 0 ∧ -2 - minAdjEigenvalue H ≤ 0` or `G.qec ≤ 0 ∧ -2 - minAdjEigenvalue H = 0`. -/
theorem qec_corona_eq_zero_iff_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    (G.corona H).qec = 0 ↔
      (G.qec = 0 ∧ -2 - minAdjEigenvalue H ≤ 0) ∨
        (G.qec ≤ 0 ∧ -2 - minAdjEigenvalue H = 0) := by
  rw [qec_corona_of_isRegularOfDegree hG hH]
  have hinv_eq_zero : coronaPsiInv H G.qec = 0 ↔ G.qec = 0 := by
    simpa only [coronaPsiInv_zero_of_isRegularOfDegree hH] using
      (strictMono_coronaPsiInv H).injective.eq_iff (a := G.qec) (b := 0)
  have hinv_le0 : coronaPsiInv H G.qec ≤ 0 ↔ G.qec ≤ 0 :=
    coronaPsiInv_nonpos_iff_of_isRegularOfDegree hH
  rcases le_total (coronaPsiInv H G.qec) (-2 - minAdjEigenvalue H) with hle | hle
  · rw [max_eq_right hle]
    exact ⟨fun h0 ↦ Or.inr ⟨hinv_le0.mp (h0 ▸ hle), h0⟩, by
      rintro (⟨h0, hle'⟩ | ⟨_, h0⟩)
      exacts [le_antisymm hle' ((hinv_eq_zero.mpr h0) ▸ hle), h0]⟩
  · rw [max_eq_left hle]
    exact ⟨fun h0 ↦ Or.inl ⟨hinv_eq_zero.mp h0, h0 ▸ hle⟩, by
      rintro (⟨h0, _⟩ | ⟨hle', h0⟩)
      exacts [hinv_eq_zero.mpr h0, le_antisymm (hinv_le0.mpr hle') (h0 ▸ hle)]⟩

/-- **Theorem 8(i) (`\label{theorem corona graph with lambda equal zero}`)**:
`G.qec = 0 → -2 - minAdjEigenvalue H ≤ 0 → (G.corona H).qec = 0`. -/
theorem qec_corona_eq_zero_case_i {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hqec : G.qec = 0) (hγ : -2 - minAdjEigenvalue H ≤ 0) :
    (G.corona H).qec = 0 :=
  (qec_corona_eq_zero_iff_of_isRegularOfDegree hG hH).mpr (Or.inl ⟨hqec, hγ⟩)

/-- **Theorem 8(ii) (`\label{theorem corona graph with lambda equal zero}`)**:
`G.qec ≤ 0 → -2 - minAdjEigenvalue H = 0 → (G.corona H).qec = 0`. -/
theorem qec_corona_eq_zero_case_ii {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hqec : G.qec ≤ 0) (hγ : -2 - minAdjEigenvalue H = 0) :
    (G.corona H).qec = 0 :=
  (qec_corona_eq_zero_iff_of_isRegularOfDegree hG hH).mpr (Or.inr ⟨hqec, hγ⟩)

end Theorem8

/-! ### 5. Theorem 9 (`-2 - min ev(A_H)` Regime) and Counterexamples -/

section Theorem9

/-- **Sharp characterization for Theorem 9**: `(G.corona H).qec = -2 - minAdjEigenvalue H` if and
only if `0 < γ₃(n + 1) + κ + 2` and `G.qec ≤ (γ₃² + γ₃(κ + 2)) / (γ₃(n + 1) + κ + 2)`. -/
theorem qec_corona_eq_gamma3_iff_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    let γ₃ := -2 - minAdjEigenvalue H
    let n := (Fintype.card V₂ : ℝ)
    (G.corona H).qec = γ₃ ↔
      0 < γ₃ * (n + 1) + ((κ : ℝ) + 2) ∧
        G.qec ≤ (γ₃ ^ 2 + γ₃ * ((κ : ℝ) + 2)) / (γ₃ * (n + 1) + ((κ : ℝ) + 2)) := by
  dsimp only
  rw [qec_corona_of_isRegularOfDegree hG hH, max_eq_right_iff]
  exact coronaPsiInv_le_iff_of_isRegularOfDegree hH

/-- **Repaired Theorem 9(i) (`\label{theo III : QEC of corona graph G and H - min eigenvalue
case}`)**: adding the sharp positivity hypothesis `0 < γ₃(n + 1) + κ + 2` repairs part `(i)`. -/
theorem qec_corona_eq_gamma3_case_i_repaired {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hden : 0 < (-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2))
    (hqec : G.qec ≤
      ((-2 - minAdjEigenvalue H) ^ 2 + (-2 - minAdjEigenvalue H) * ((κ : ℝ) + 2)) /
        ((-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)))
    (hγ : -2 - minAdjEigenvalue H < 0) :
    (G.corona H).qec = -2 - minAdjEigenvalue H := by
  let γ₃ := -2 - minAdjEigenvalue H
  have h1_le_n1 : (1 : ℝ) ≤ (Fintype.card V₂ : ℝ) + 1 := by
    have : 1 ≤ Fintype.card V₂ := Fintype.card_pos; exact_mod_cast Nat.le_add_left 1 _
  have hmul := mul_le_mul_of_nonpos_left h1_le_n1 hγ.le
  have hsum_pos : 0 < γ₃ + ((κ : ℝ) + 2) := by
    change 0 < (-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) at hden
    linarith
  have hnum_neg : γ₃ ^ 2 + γ₃ * ((κ : ℝ) + 2) < 0 := by
    rw [show γ₃ ^ 2 + γ₃ * ((κ : ℝ) + 2) = γ₃ * (γ₃ + ((κ : ℝ) + 2)) by ring]
    exact mul_neg_of_neg_of_pos hγ hsum_pos
  have hqec_neg : G.qec < 0 := hqec.trans_lt (div_neg_of_neg_of_pos hnum_neg hden)
  have hm2_not : (-2 : ℝ) ∉ adjSpectrum H := fun hmem ↦
    not_le_of_gt (by change -2 < minAdjEigenvalue H; linarith)
      (minAdjEigenvalue_le_of_mem_adjSpectrum H hmem)
  have hg2 : coronaGamma2 G H = ⊥ := coronaGamma2_eq_bot_iff.mpr ⟨hqec_neg.ne, hm2_not⟩
  have hinv_le : coronaPsiInv H G.qec ≤ γ₃ :=
    (coronaPsiInv_le_iff_of_isRegularOfDegree hH).mpr ⟨hden, hqec⟩
  apply EReal.coe_injective
  rw [qec_corona_ereal_of_isRegularOfDegree hG hH, hg2, max_bot_left,
    max_eq_right (EReal.coe_le_coe hinv_le)]

/-- **Theorem 9(ii) (`\label{theo III : QEC of corona graph G and H - min eigenvalue case}`)**:
`G.qec ≤ 0 → 0 < -2 - minAdjEigenvalue H → (G.corona H).qec = -2 - minAdjEigenvalue H`. -/
theorem qec_corona_eq_gamma3_case_ii {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hqec : G.qec ≤ 0) (hγ : 0 < -2 - minAdjEigenvalue H) :
    (G.corona H).qec = -2 - minAdjEigenvalue H := by
  have hinv_le := (coronaPsiInv_nonpos_iff_of_isRegularOfDegree hH).mpr hqec
  rw [qec_corona_of_isRegularOfDegree hG hH, max_eq_right (hinv_le.trans hγ.le)]

/-- **Theorem 9(iii) (`\label{theo III : QEC of corona graph G and H - min eigenvalue case}`)**:
`0 < G.qec → G.qec ≤ (γ₃² + γ₃(κ + 2)) / (γ₃(n + 1) + κ + 2) → 0 < γ₃ →
(G.corona H).qec = -2 - minAdjEigenvalue H`. -/
theorem qec_corona_eq_gamma3_case_iii {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hpos : 0 < G.qec)
    (hle : G.qec ≤
      ((-2 - minAdjEigenvalue H) ^ 2 + (-2 - minAdjEigenvalue H) * ((κ : ℝ) + 2)) /
        ((-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)))
    (hγ : 0 < -2 - minAdjEigenvalue H) :
    (G.corona H).qec = -2 - minAdjEigenvalue H := by
  have hden : 0 < (-2 - minAdjEigenvalue H) * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) :=
    add_pos (mul_pos hγ (by positivity)) (by positivity)
  have hinv_pos := (coronaPsiInv_pos_iff_of_isRegularOfDegree hH).mpr hpos
  have hg2_le : coronaGamma2 G H ≤ (coronaPsiInv H G.qec : EReal) := by
    rcases coronaGamma2_def G H with ⟨hg2, _⟩ | ⟨hg2, _⟩
    · rw [hg2, ← EReal.coe_zero]; exact EReal.coe_le_coe hinv_pos.le
    · rw [hg2]; exact bot_le
  have hinv_le : coronaPsiInv H G.qec ≤ -2 - minAdjEigenvalue H :=
    (coronaPsiInv_le_iff_of_isRegularOfDegree hH).mpr ⟨hden, hle⟩
  apply EReal.coe_injective
  rw [qec_corona_ereal_of_isRegularOfDegree hG hH,
    max_eq_right (hg2_le.trans (EReal.coe_le_coe hinv_le)),
    max_eq_right (EReal.coe_le_coe hinv_le)]

/-- **Counterexample to unamended Theorem 9(i) (`K₂, K₁`)**: on `G = K₂` and `H = K₁` (`n = 1`,
`κ = 0`), `γ₃ = -2 < 0`, the denominator `γ₃(n + 1) + κ + 2 = -2 ≠ 0`, and `G.qec = -1 ≤ 0`, yet
`(G.corona H).qec = -2 + √2 ≠ -2`. -/
theorem counterexample_theoIII_case_i :
    let G := SimpleGraph.completeGraph (Fin 2)
    let H := SimpleGraph.completeGraph (Fin 1)
    let γ₃ := -2 - minAdjEigenvalue H
    let n := (Fintype.card (Fin 1) : ℝ)
    G.Connected ∧ 2 ≤ Fintype.card (Fin 2) ∧ 1 ≤ Fintype.card (Fin 1) ∧
      H.IsRegularOfDegree 0 ∧ minAdjEigenvalue H = 0 ∧ γ₃ < 0 ∧
      γ₃ * (n + 1) + ((0 : ℝ) + 2) = -2 ∧
      G.qec ≤ (γ₃ ^ 2 + γ₃ * ((0 : ℝ) + 2)) / (γ₃ * (n + 1) + ((0 : ℝ) + 2)) ∧
      (G.corona H).qec = -2 + Real.sqrt 2 ∧ (G.corona H).qec ≠ γ₃ := by
  dsimp only
  let G := SimpleGraph.completeGraph (Fin 2)
  let H := SimpleGraph.completeGraph (Fin 1)
  have hG : G.Connected := SimpleGraph.connected_top
  have hreg : H.IsRegularOfDegree 0 := isRegularOfDegree_zero_completeGraph_fin_one
  have hmin : minAdjEigenvalue H = 0 := minAdjEigenvalue_completeGraph_fin_one
  have hqec : G.qec = -1 := SimpleGraph.qec_completeGraph
  have hden : (-2 - minAdjEigenvalue H) * ((Fintype.card (Fin 1) : ℝ) + 1) +
      ((0 : ℝ) + 2) = -2 := by rw [hmin]; norm_num
  have hqec_le : G.qec ≤
      ((-2 - minAdjEigenvalue H) ^ 2 + (-2 - minAdjEigenvalue H) * ((0 : ℝ) + 2)) /
        ((-2 - minAdjEigenvalue H) * ((Fintype.card (Fin 1) : ℝ) + 1) + ((0 : ℝ) + 2)) := by
    rw [hqec, hmin]; norm_num
  have hinv : coronaPsiInv H G.qec = -2 + Real.sqrt 2 := by
    rw [hqec, coronaPsiInv_of_isRegularOfDegree hreg, show (Fintype.card (Fin 1) : ℝ) = 1 by
      norm_num, Nat.cast_zero]
    have hrad : ((-1 : ℝ) * (1 + 1) - 0 - 2) ^ 2 + 4 * (-1) * (0 + 2) = 2 ^ 2 * 2 := by norm_num
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcorona : (G.corona H).qec = -2 + Real.sqrt 2 := by
    rw [qec_corona_of_isRegularOfDegree hG hreg, hinv, hmin]; exact max_eq_left (by linarith)
  exact ⟨hG, by decide, by decide, hreg, hmin, by linarith, hden, hqec_le, hcorona, by linarith⟩

/-- **Nontrivial counterexample to unamended Theorem 9(i) (`K₂, K₂ ⊔ K₂`)**: on `G = K₂` and the
4-vertex `1`-regular graph `H = K₂ ⊔ K₂`, `|V₂| = 4 ≥ 2`, `κ = 1 ≥ 1`, `min ev(A_H) = -1`,
`γ₃ = -1 < 0`, denominator `-2 ≠ 0`, threshold `+1`, and `G.qec = -1 ≤ 1`, yet
`(G.corona H).qec = -4 + √13 ≠ -1`. -/
theorem counterexample_theoIII_case_i_nontrivial :
    let G := SimpleGraph.completeGraph (Fin 2)
    let H := (SimpleGraph.completeGraph (Fin 2)).sum (SimpleGraph.completeGraph (Fin 2))
    let γ₃ := -2 - minAdjEigenvalue H
    let n := (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)
    G.Connected ∧ 2 ≤ Fintype.card (Fin 2) ∧ 2 ≤ Fintype.card (Fin 2 ⊕ Fin 2) ∧
      H.IsRegularOfDegree 1 ∧ minAdjEigenvalue H = -1 ∧ γ₃ = -1 ∧ γ₃ < 0 ∧
      γ₃ * (n + 1) + ((1 : ℝ) + 2) = -2 ∧
      (γ₃ ^ 2 + γ₃ * ((1 : ℝ) + 2)) / (γ₃ * (n + 1) + ((1 : ℝ) + 2)) = 1 ∧
      G.qec ≤ (γ₃ ^ 2 + γ₃ * ((1 : ℝ) + 2)) / (γ₃ * (n + 1) + ((1 : ℝ) + 2)) ∧
      (G.corona H).qec = -4 + Real.sqrt 13 ∧ (G.corona H).qec ≠ γ₃ := by
  dsimp only; classical
  let G := SimpleGraph.completeGraph (Fin 2)
  let H := (SimpleGraph.completeGraph (Fin 2)).sum (SimpleGraph.completeGraph (Fin 2))
  have hG : G.Connected := SimpleGraph.connected_top
  have hreg : H.IsRegularOfDegree 1 := isRegularOfDegree_one_k2_sum_k2
  have hreg_cl : @SimpleGraph.IsRegularOfDegree (Fin 2 ⊕ Fin 2) H
      (fun v ↦ Subtype.fintype (Membership.mem (H.neighborSet v))) 1 :=
    isRegularOfDegree_congr_locallyFinite hreg
  have hmin : minAdjEigenvalue H = -1 := minAdjEigenvalue_k2_sum_k2
  have hγ : -2 - minAdjEigenvalue H = -1 := by rw [hmin]; norm_num
  have hqec : G.qec = -1 := SimpleGraph.qec_completeGraph
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by norm_num
  have hden : (-2 - minAdjEigenvalue H) * ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) + 1) +
      ((1 : ℝ) + 2) = -2 := by rw [hγ, hcard]; norm_num
  have hthr : ((-2 - minAdjEigenvalue H) ^ 2 + (-2 - minAdjEigenvalue H) * ((1 : ℝ) + 2)) /
      ((-2 - minAdjEigenvalue H) * ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) + 1) + ((1 : ℝ) + 2)) =
      1 := by rw [hγ, hcard]; norm_num
  have hqec_le : G.qec ≤
      ((-2 - minAdjEigenvalue H) ^ 2 + (-2 - minAdjEigenvalue H) * ((1 : ℝ) + 2)) /
        ((-2 - minAdjEigenvalue H) * ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) + 1) +
          ((1 : ℝ) + 2)) := by rw [hqec, hthr]; norm_num
  have hinv : coronaPsiInv H G.qec = -4 + Real.sqrt 13 := by
    rw [hqec, coronaPsiInv_of_isRegularOfDegree hreg_cl, hcard, Nat.cast_one]
    have hrad : ((-1 : ℝ) * (4 + 1) - 1 - 2) ^ 2 + 4 * (-1) * (1 + 2) = 2 ^ 2 * 13 := by norm_num
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hr13_gt : 3 < Real.sqrt 13 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hcorona : (G.corona H).qec = -4 + Real.sqrt 13 := by
    rw [qec_corona_of_isRegularOfDegree hG hreg_cl, hinv, hmin]; exact max_eq_left (by linarith)
  exact ⟨hG, by decide, by decide, hreg, hmin, hγ, by linarith, hden, hthr, hqec_le, hcorona,
    by linarith⟩

end Theorem9

/-! ### 6. Corollary 10 (`G ⊙ H` QE Class) and Joint-Satisfiability Witnesses -/

section Corollary10AndWitnesses

/-- **Corollary 10 (`\label{corollary IV : corona QE class}`)**: for any nontrivial finite
connected graph `G` and `κ`-regular graph `H` on `|V₂| ≥ 1` vertices, `G.corona H` belongs to
the QE class if and only if `G` belongs to the QE class and `-2 ≤ minAdjEigenvalue H`. -/
theorem isOfQEClass_corona_iff_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Finite V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ) :
    (G.corona H).IsOfQEClass ↔ G.IsOfQEClass ∧ -2 ≤ minAdjEigenvalue H := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  have hnt : Nontrivial (V₁ ⊕ V₁ × V₂) := Sum.inl_injective.nontrivial
  rw [SimpleGraph.isOfQEClass_iff_qec_le_zero, SimpleGraph.isOfQEClass_iff_qec_le_zero,
    qec_corona_of_isRegularOfDegree hG hH, max_le_iff,
    coronaPsiInv_nonpos_iff_of_isRegularOfDegree hH]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- **Joint-satisfiability witness (`K₃ ⊙ K₂,₂`)**: witnesses Theorem 8(ii) and Corollary 10 at
the sharp boundary `minAdjEigenvalue K₂,₂ = -2`, yielding `(K₃ ⊙ K₂,₂).qec = 0` and QE-class
membership. -/
theorem witness_corona_qe_c4 :
    let G := SimpleGraph.completeGraph (Fin 3)
    let H := _root_.completeBipartiteGraph (Fin 2) (Fin 2)
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    G.Connected ∧ H.IsRegularOfDegree 2 ∧ G.IsOfQEClass ∧ minAdjEigenvalue H = -2 ∧
      (G.corona H).qec = 0 ∧ (G.corona H).IsOfQEClass := by
  dsimp only
  let G := SimpleGraph.completeGraph (Fin 3)
  let H := _root_.completeBipartiteGraph (Fin 2) (Fin 2)
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hG : G.Connected := SimpleGraph.connected_top
  have hreg : H.IsRegularOfDegree 2 :=
    isRegularOfDegree_completeBipartiteGraph (Fintype.card_fin 2) (Fintype.card_fin 2)
  have hmin : minAdjEigenvalue H = -2 := minAdjEigenvalue_completeBipartite_diag 2
  have hqec_le : G.qec ≤ 0 := by rw [SimpleGraph.qec_completeGraph]; norm_num
  have hqeG : G.IsOfQEClass := SimpleGraph.isOfQEClass_iff_qec_le_zero.mpr hqec_le
  exact ⟨hG, hreg, hqeG, hmin, qec_corona_eq_zero_case_ii hG hreg hqec_le (by linarith),
    (isOfQEClass_corona_iff_of_isRegularOfDegree hG hreg).mpr ⟨hqeG, by linarith⟩⟩

/-- **Joint-satisfiability witness (`K₂ ⊙ K₃,₃`)**: witnesses Theorem 9(ii) and failure of
QE-class membership in Corollary 10 when `G` is in the QE class (`G.qec = -1`) yet
`minAdjEigenvalue K₃,₃ = -3 < -2`, yielding `(K₂ ⊙ K₃,₃).qec = 1` and
`¬ (K₂ ⊙ K₃,₃).IsOfQEClass`. -/
theorem witness_corona_non_qe_k33 :
    let G := SimpleGraph.completeGraph (Fin 2)
    let H := _root_.completeBipartiteGraph (Fin 3) (Fin 3)
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    G.Connected ∧ H.IsRegularOfDegree 3 ∧ G.IsOfQEClass ∧ minAdjEigenvalue H = -3 ∧
      (G.corona H).qec = 1 ∧ ¬ (G.corona H).IsOfQEClass := by
  dsimp only
  let G := SimpleGraph.completeGraph (Fin 2)
  let H := _root_.completeBipartiteGraph (Fin 3) (Fin 3)
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hG : G.Connected := SimpleGraph.connected_top
  have hreg : H.IsRegularOfDegree 3 :=
    isRegularOfDegree_completeBipartiteGraph (Fintype.card_fin 3) (Fintype.card_fin 3)
  have hmin : minAdjEigenvalue H = -3 := minAdjEigenvalue_completeBipartite_diag 3
  have hqec_le : G.qec ≤ 0 := by rw [SimpleGraph.qec_completeGraph]; norm_num
  have hqeG : G.IsOfQEClass := SimpleGraph.isOfQEClass_iff_qec_le_zero.mpr hqec_le
  have h1 : (G.corona H).qec = 1 := by
    have h := qec_corona_eq_gamma3_case_ii hG hreg hqec_le (by linarith); linarith
  have hnqeGH : ¬ (G.corona H).IsOfQEClass := by
    rw [isOfQEClass_corona_iff_of_isRegularOfDegree hG hreg]; rintro ⟨_, hge⟩; linarith
  exact ⟨hG, hreg, hqeG, hmin, h1, hnqeGH⟩

/-- **Joint-satisfiability witness (`P₃ ⊙ K₁`)**: witnesses the negative-`QEC(G)`, negative-`γ₃`
quadratic formula regime (`G.qec = -2 / 3 < 0`, `γ₃ = -2 < 0`, `γ₃(n + 1) + κ + 2 = -2 ≤ 0`)
with `(P₃ ⊙ K₁).qec = ψ_{K₁}⁻¹(-2 / 3) = (-5 + √13) / 3` and `(P₃ ⊙ K₁).IsOfQEClass`. -/
theorem witness_corona_psi_p3_k1 :
    let G := SimpleGraph.pathGraph 3
    let H := SimpleGraph.completeGraph (Fin 1)
    G.Connected ∧ H.IsRegularOfDegree 0 ∧ G.qec = -2 / 3 ∧ -2 - minAdjEigenvalue H = -2 ∧
      (-2 - minAdjEigenvalue H) * ((Fintype.card (Fin 1) : ℝ) + 1) + ((0 : ℝ) + 2) = -2 ∧
      (G.corona H).qec = coronaPsiInv H G.qec ∧ (G.corona H).qec = (-5 + Real.sqrt 13) / 3 ∧
      (G.corona H).IsOfQEClass := by
  dsimp only
  let G := SimpleGraph.pathGraph 3
  let H := SimpleGraph.completeGraph (Fin 1)
  have hG : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hreg : H.IsRegularOfDegree 0 := isRegularOfDegree_zero_completeGraph_fin_one
  have hqec : G.qec = -2 / 3 := SimpleGraph.qec_pathGraph_three
  have hmin : minAdjEigenvalue H = 0 := minAdjEigenvalue_completeGraph_fin_one
  have hγ : -2 - minAdjEigenvalue H = -2 := by rw [hmin]; norm_num
  have hden : (-2 - minAdjEigenvalue H) * ((Fintype.card (Fin 1) : ℝ) + 1) +
      ((0 : ℝ) + 2) = -2 := by rw [hγ]; norm_num
  obtain ⟨heq, hquad⟩ := qec_corona_eq_coronaPsiInv_of_threshold_nonpos hG hreg (by
    rw [Nat.cast_zero]; linarith)
  have hval : (G.corona H).qec = (-5 + Real.sqrt 13) / 3 := by
    rw [hquad, hqec, show (Fintype.card (Fin 1) : ℝ) = 1 by norm_num, Nat.cast_zero]
    have hrad : ((1 + 1) * (-2 / 3 : ℝ) - (0 + 2)) ^ 2 + 4 * (0 + 2) * (-2 / 3) =
        (2 / 3) ^ 2 * 13 := by norm_num
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hqe : (G.corona H).IsOfQEClass :=
    (isOfQEClass_corona_iff_of_isRegularOfDegree hG hreg).mpr
      ⟨SimpleGraph.isOfQEClass_iff_qec_le_zero.mpr (by linarith), by linarith⟩
  exact ⟨hG, hreg, hqec, hγ, hden, heq, hval, hqe⟩

end Corollary10AndWitnesses

end Papers.arxiv_2603_14962
