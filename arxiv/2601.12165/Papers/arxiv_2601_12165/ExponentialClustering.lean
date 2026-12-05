module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.TruncatedClustering

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Clustering on Thin Cylinders (`thm:clustering`, Headline Theorem 1.6)

Formalization of Headline Theorem 1.6 (`FQHS_as_MPS_Arxiv.tex`, lines 541--548 and 2024--2031) of
Severin Schraven and Simone Warzel, *"Fractional Quantum Hall States: Infinite Matrix Product
Representation and its Implications"* (`arXiv:2601.12165v1`).

## Main declarations

- `clusterConst`, `clusterConst_pos`: explicit `(q, γ)`-independent prefactor depending only on the
  multiset support cardinalities `A.wordLen` and `B.wordLen` (`FQHS_as_MPS_Arxiv.tex`, lines
  1727--1731).
- `inner_cylWord_right_eq_adjoint`, `inner_cylWord_self_sub_eq`, `norm_endExpectation_word_sub_le`:
  adjoint quadratic-form perturbation identity repairing the bosonic `‖O^* Ψ_{b,N}^{(AB)}‖` step on
  `L2028`.
- `exponential_clustering`: Headline Theorem 1.6 (`thm:clustering`, `L541`--`548`) for all `1 ≤ q`
  and `0 < C_q(γ)`, proving exponential decay `≤ clusterConst A.wordLen B.wordLen *
  exp(-(C_q(γ) / 6) * dist(supp A, supp B))` uniformly across all roots `(N, b)`.
- `exponential_clustering_odd`: fermionic (`Odd q`) refinement with universal `(q, γ, A, B)`-
  independent prefactor `52`.

## Formalization Notes

On `L2028`, the expectation difference `⟨Ψ, O Ψ⟩ - ⟨Ψ^{(AB)}, O Ψ^{(AB)}⟩` is written with
`‖O Ψ‖ + ‖O Ψ^{(AB)}‖`, whereas splitting `⟨Ψ, O Ψ⟩ - ⟨Ψ^{(AB)}, O Ψ^{(AB)}⟩ =
⟨Ψ - Ψ^{(AB)}, O Ψ⟩ + ⟨O^* Ψ^{(AB)}, Ψ - Ψ^{(AB)}⟩` requires bounding `‖O^* Ψ^{(AB)}‖` via
Lemma 4.2 (`inner_cylWord_right_eq_adjoint`). See `README.md#formalization-notes`.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. Adjoint Quadratic-Form Perturbation Bound (`L2025`--`2030`) -/

section AdjointPerturbation

/-- Explicit universal prefactor `C(w_A, w_B)` in Theorem 1.6 (`exponential_clustering`), depending
only on the multiset support cardinalities `w_A = A.wordLen` and `w_B = B.wordLen`
(`L1727`--`1731`). -/
@[expose] def clusterConst (wA wB : ℕ) : ℝ :=
  5 * obsWordConst (wA + wB) + 47 * obsWordConst wA * obsWordConst wB

theorem clusterConst_pos (wA wB : ℕ) : 0 < clusterConst wA wB := by
  unfold clusterConst
  have := obsWordConst_pos (wA + wB)
  have := obsWordConst_pos wA
  have := obsWordConst_pos wB
  positivity

/-- Adjoint identity on `CylFockCore`: `(c_X^* c_Y)^* = c_Y^* c_X` with respect to the Fock inner
product (`FQHS_as_MPS_Arxiv.tex`, line 2028). -/
theorem inner_cylWord_right_eq_adjoint (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X Y : List ℕ)
    (u v : CylFockCore q γ) :
    ⟪(u : CylFockSpace q γ),
        ((cylCreateList q γ X * cylAnnihilList q γ Y) v : CylFockSpace q γ)⟫_ℂ =
      ⟪((cylCreateList q γ Y * cylAnnihilList q γ X) u : CylFockSpace q γ),
        (v : CylFockSpace q γ)⟫_ℂ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← inner_conj_symm,
    inner_cylCreateList_left q γ X (cylAnnihilList q γ Y v) u,
    inner_conj_symm,
    ← inner_cylCreateList_left q γ Y (cylAnnihilList q γ X u) v]

/-- Exact quadratic-form difference identity `⟪u, W u⟫ - ⟪v, W v⟫ = ⟪u - v, W u⟫ + ⟪W^* v, u - v⟫`
avoiding any action of `W` on `u - v`. -/
theorem inner_cylWord_self_sub_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X Y : List ℕ)
    (u v : CylFockCore q γ) :
    ⟪(u : CylFockSpace q γ),
        ((cylCreateList q γ X * cylAnnihilList q γ Y) u : CylFockSpace q γ)⟫_ℂ -
      ⟪(v : CylFockSpace q γ),
        ((cylCreateList q γ X * cylAnnihilList q γ Y) v : CylFockSpace q γ)⟫_ℂ =
      ⟪((u : CylFockSpace q γ) - (v : CylFockSpace q γ)),
        ((cylCreateList q γ X * cylAnnihilList q γ Y) u : CylFockSpace q γ)⟫_ℂ +
      ⟪((cylCreateList q γ Y * cylAnnihilList q γ X) v : CylFockSpace q γ),
        ((u : CylFockSpace q γ) - (v : CylFockSpace q γ))⟫_ℂ := by
  have h1 := inner_sub_left (𝕜 := ℂ) (u : CylFockSpace q γ) (v : CylFockSpace q γ)
    ((cylCreateList q γ X * cylAnnihilList q γ Y) u : CylFockSpace q γ)
  have h2 := inner_sub_right (𝕜 := ℂ)
    ((cylCreateList q γ Y * cylAnnihilList q γ X) v : CylFockSpace q γ)
    (u : CylFockSpace q γ) (v : CylFockSpace q γ)
  have hadj1 := inner_cylWord_right_eq_adjoint q γ X Y v u
  have hadj2 := inner_cylWord_right_eq_adjoint q γ X Y v v
  linear_combination -h1 - h2 + hadj1 - hadj2

private lemma priv_real_perturbation {np nt dn M δ : ℝ}
    (hnp1 : 1 ≤ np) (hnt_le : nt ≤ np) (hM : 0 ≤ M)
    (hδ_half : δ ≤ 1 / 2) (htri : np ≤ nt + dn) (hdiff : dn ≤ δ * np) :
    0 < np ∧ 0 < nt ∧ (1 / 2) * np ≤ nt ∧
      M * nt * np ≤ M * np ^ 2 ∧ M * nt * np ≤ 2 * M * nt ^ 2 ∧
      (1 / 4) * np ^ 2 ≤ nt ^ 2 ∧ |nt ^ 2 - np ^ 2| ≤ 2 * δ * np ^ 2 := by
  have hδ_np : δ * np ≤ (1 / 2) * np := mul_le_mul_of_nonneg_right hδ_half (by linarith)
  have hnt_ge : (1 / 2) * np ≤ nt := by linarith
  have hle_sq : nt ^ 2 ≤ np ^ 2 := by nlinarith
  have hm1 : M * nt * np ≤ M * np ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnt_le hM) (by linarith)).trans_eq
      (by ring)
  have hm2 : M * nt * np ≤ 2 * M * nt ^ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : np ≤ 2 * nt)
      (mul_nonneg hM (by linarith))).trans_eq (by ring)
  refine ⟨by linarith, by linarith, hnt_ge, hm1, hm2, by nlinarith, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  nlinarith

private lemma endExpectation_word_perturbation_of_bounds {q N : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (X Y : List ℕ) {psi psi_t : CylSectorSpace q γ N} {M δ : ℝ}
    (hpsi1 : 1 ≤ ‖psi‖) (ht_le : ‖psi_t‖ ≤ ‖psi‖) (hM : 0 ≤ M)
    (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2) (hdiff : ‖psi - psi_t‖ ≤ δ * ‖psi‖)
    (hW_psi : ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
      (coreOfSector q γ N psi) : CylFockSpace q γ)‖ ≤ M * ‖psi‖)
    (hWadj_t : ‖((cylCreateList q γ Y * cylAnnihilList q γ X)
      (coreOfSector q γ N psi_t) : CylFockSpace q γ)‖ ≤ M * ‖psi‖)
    (hW_t : ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
      (coreOfSector q γ N psi_t) : CylFockSpace q γ)‖ ≤ M * ‖psi‖) :
    ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) psi‖ ≤ M ∧
      ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) psi_t‖ ≤ 2 * M ∧
      ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) psi -
        endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) psi_t‖ ≤
        10 * M * δ := by
  obtain ⟨u, hu_def⟩ : ∃ x, x = coreOfSector q γ N psi := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ x, x = coreOfSector q γ N psi_t := ⟨_, rfl⟩
  have hu_norm : ‖(u : CylFockSpace q γ)‖ = ‖psi‖ := by
    rw [hu_def, coe_coreOfSector, LinearIsometry.norm_map]
  have hv_norm : ‖(v : CylFockSpace q γ)‖ = ‖psi_t‖ := by
    rw [hv_def, coe_coreOfSector, LinearIsometry.norm_map]
  have huv_norm : ‖(u : CylFockSpace q γ) - (v : CylFockSpace q γ)‖ = ‖psi - psi_t‖ := by
    rw [hu_def, hv_def, coe_coreOfSector, coe_coreOfSector, ← map_sub, LinearIsometry.norm_map]
  have htri : ‖psi‖ ≤ ‖psi_t‖ + ‖psi - psi_t‖ := by
    calc ‖psi‖ = ‖psi_t + (psi - psi_t)‖ := by rw [add_sub_cancel]
      _ ≤ ‖psi_t‖ + ‖psi - psi_t‖ := norm_add_le _ _
  obtain ⟨hpsi_pos, ht_pos, _, hnt_np, hnt_2nt, hat_ge_raw, ha_diff_raw⟩ :=
    priv_real_perturbation hpsi1 ht_le hM hδ_half htri hdiff
  obtain ⟨z, hz⟩ :
      ∃ c, c = ⟪(u : CylFockSpace q γ),
        ((cylCreateList q γ X * cylAnnihilList q γ Y) u : CylFockSpace q γ)⟫_ℂ := ⟨_, rfl⟩
  obtain ⟨zt, hzt⟩ :
      ∃ c, c = ⟪(v : CylFockSpace q γ),
        ((cylCreateList q γ X * cylAnnihilList q γ Y) v : CylFockSpace q γ)⟫_ℂ := ⟨_, rfl⟩
  have hz_le : ‖z‖ ≤ M * ‖psi‖ ^ 2 := by
    rw [hz]
    calc ‖⟪(u : CylFockSpace q γ), _⟫_ℂ‖
        ≤ ‖(u : CylFockSpace q γ)‖ * ‖((cylCreateList q γ X * cylAnnihilList q γ Y) u :
            CylFockSpace q γ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖psi‖ * (M * ‖psi‖) := by
          rw [hu_norm]; rw [← hu_def] at hW_psi
          exact mul_le_mul_of_nonneg_left hW_psi hpsi_pos.le
      _ = M * ‖psi‖ ^ 2 := by ring
  have hzt_le1 : ‖zt‖ ≤ M * ‖psi_t‖ * ‖psi‖ := by
    rw [hzt]
    calc ‖⟪(v : CylFockSpace q γ), _⟫_ℂ‖
        ≤ ‖(v : CylFockSpace q γ)‖ * ‖((cylCreateList q γ X * cylAnnihilList q γ Y) v :
            CylFockSpace q γ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖psi_t‖ * (M * ‖psi‖) := by
          rw [hv_norm]; rw [← hv_def] at hW_t
          exact mul_le_mul_of_nonneg_left hW_t ht_pos.le
      _ = M * ‖psi_t‖ * ‖psi‖ := by ring
  have hzt_le : ‖zt‖ ≤ M * ‖psi‖ ^ 2 := hzt_le1.trans hnt_np
  have hzz_diff : ‖z - zt‖ ≤ 2 * M * δ * ‖psi‖ ^ 2 := by
    rw [hz, hzt, inner_cylWord_self_sub_eq q γ X Y u v]
    have hc1 : ‖⟪((u : CylFockSpace q γ) - (v : CylFockSpace q γ)),
          ((cylCreateList q γ X * cylAnnihilList q γ Y) u : CylFockSpace q γ)⟫_ℂ‖ ≤
        M * δ * ‖psi‖ ^ 2 := by
      calc _ ≤ ‖(u : CylFockSpace q γ) - (v : CylFockSpace q γ)‖ *
              ‖((cylCreateList q γ X * cylAnnihilList q γ Y) u : CylFockSpace q γ)‖ :=
            norm_inner_le_norm _ _
        _ ≤ (δ * ‖psi‖) * (M * ‖psi‖) := by
            rw [huv_norm]; rw [← hu_def] at hW_psi
            exact mul_le_mul hdiff hW_psi (norm_nonneg _) (by positivity)
        _ = M * δ * ‖psi‖ ^ 2 := by ring
    have hc2 : ‖⟪((cylCreateList q γ Y * cylAnnihilList q γ X) v : CylFockSpace q γ),
          ((u : CylFockSpace q γ) - (v : CylFockSpace q γ))⟫_ℂ‖ ≤
        M * δ * ‖psi‖ ^ 2 := by
      calc _ ≤ ‖((cylCreateList q γ Y * cylAnnihilList q γ X) v : CylFockSpace q γ)‖ *
              ‖(u : CylFockSpace q γ) - (v : CylFockSpace q γ)‖ :=
            norm_inner_le_norm _ _
        _ ≤ (M * ‖psi‖) * (δ * ‖psi‖) := by
            rw [huv_norm]; rw [← hv_def] at hWadj_t
            exact mul_le_mul hWadj_t hdiff (norm_nonneg _) (by positivity)
        _ = M * δ * ‖psi‖ ^ 2 := by ring
    exact (norm_add_le _ _).trans ((add_le_add hc1 hc2).trans_eq (by ring))
  have he1 : endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) psi =
      z / ((‖psi‖ ^ 2 : ℝ) : ℂ) := by
    rw [endExpectation_def, ← hu_def, ← hz]
  have he2 : endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) psi_t =
      zt / ((‖psi_t‖ ^ 2 : ℝ) : ℂ) := by
    rw [endExpectation_def, ← hv_def, ← hzt]
  let a := ‖psi‖ ^ 2
  let at_ := ‖psi_t‖ ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos hpsi_pos
  have hat_pos : 0 < at_ := sq_pos_of_pos ht_pos
  have hat_ge : (1 / 4) * a ≤ at_ := hat_ge_raw
  have ha_diff : |at_ - a| ≤ 2 * δ * a := ha_diff_raw
  refine ⟨?_, ?_, ?_⟩
  · rw [he1, norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    exact (div_le_iff₀ ha_pos).mpr hz_le
  · rw [he2, norm_div, Complex.norm_real, Real.norm_of_nonneg hat_pos.le, div_le_iff₀ hat_pos]
    exact hzt_le1.trans hnt_2nt
  · rw [he1, he2]
    have haC : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hatC : ((at_ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hat_pos.ne'
    have hfrac : z / (a : ℂ) - zt / (at_ : ℂ) =
        (z - zt) / (a : ℂ) + zt * (((at_ - a : ℝ) : ℂ)) / ((a * at_ : ℝ) : ℂ) := by
      push_cast; field_simp
      ring
    rw [hfrac]
    have hb1 : ‖(z - zt) / (a : ℂ)‖ ≤ 2 * M * δ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_le_iff₀ ha_pos]
      exact hzz_diff
    have hb2 : ‖zt * (((at_ - a : ℝ) : ℂ)) / ((a * at_ : ℝ) : ℂ)‖ ≤ 8 * M * δ := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_pos ha_pos hat_pos).le,
        div_le_iff₀ (mul_pos ha_pos hat_pos)]
      calc ‖zt‖ * |at_ - a|
          ≤ (M * a) * (2 * δ * a) :=
            mul_le_mul hzt_le ha_diff (abs_nonneg _) (by positivity)
        _ = 8 * M * δ * a * ((1 / 4) * a) := by ring
        _ ≤ 8 * M * δ * a * at_ :=
            mul_le_mul_of_nonneg_left hat_ge (by positivity)
        _ = 8 * M * δ * (a * at_) := by ring
    exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-- Universal expectation perturbation bound between `cylWavefn` and `cylTruncWavefn` (`1 ≤ q`,
`0 < C_q(γ)`). -/
theorem norm_endExpectation_word_sub_le {q N : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) (I : Finset ℕ) (l : ℕ)
    (X Y : List ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hdiff : ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ≤ δ * ‖cylWavefn q γ b‖) :
    let M := obsWordConst (X.length + Y.length)
    ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) (cylWavefn q γ b)‖ ≤ M ∧
      ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y)
          (cylTruncWavefn q γ b I l)‖ ≤ 2 * M ∧
      ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) (cylWavefn q γ b) -
        endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y)
          (cylTruncWavefn q γ b I l)‖ ≤ 10 * M * δ := by
  intro M
  refine endExpectation_word_perturbation_of_bounds γ X Y
    (one_le_norm_cylWavefn hq γ b) (norm_cylTruncWavefn_le hq γ b I l)
    (obsWordConst_pos _).le hδ0 hδ_half hdiff
    ((norm_word_cylWavefn_le hq hγ b X Y).trans
      (mul_le_mul_of_nonneg_right (wordNormConst_le_obsWordConst le_rfl) (norm_nonneg _)))
    ((norm_word_cylTruncWavefn_le hq hγ b I l Y X).trans
      (mul_le_mul_of_nonneg_right (wordNormConst_le_obsWordConst (by omega)) (norm_nonneg _)))
    ((norm_word_cylTruncWavefn_le hq hγ b I l X Y).trans
      (mul_le_mul_of_nonneg_right (wordNormConst_le_obsWordConst le_rfl) (norm_nonneg _)))

private lemma norm_endExpectation_word_sub_le_of_odd {q N : ℕ} (hq : 1 ≤ q) (hodd : Odd q)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) (I : Finset ℕ) (l : ℕ)
    (X Y : List ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hdiff : ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ≤ δ * ‖cylWavefn q γ b‖) :
    ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) (cylWavefn q γ b)‖ ≤ 1 ∧
      ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y)
          (cylTruncWavefn q γ b I l)‖ ≤ 2 ∧
      ‖endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y) (cylWavefn q γ b) -
        endExpectation q γ (cylCreateList q γ X * cylAnnihilList q γ Y)
          (cylTruncWavefn q γ b I l)‖ ≤ 10 * δ := by
  simpa only [mul_one, one_mul] using
    endExpectation_word_perturbation_of_bounds γ X Y
      (one_le_norm_cylWavefn hq γ b) (norm_cylTruncWavefn_le hq γ b I l)
      zero_le_one hδ0 hδ_half hdiff
      (by rw [one_mul]
          exact norm_cylCreateList_annihilList_coreOfSector_le_of_odd hodd γ X Y N _)
      (by rw [one_mul]
          exact (norm_cylCreateList_annihilList_coreOfSector_le_of_odd hodd γ Y X N _).trans
            (norm_cylTruncWavefn_le hq γ b I l))
      (by rw [one_mul]
          exact (norm_cylCreateList_annihilList_coreOfSector_le_of_odd hodd γ X Y N _).trans
            (norm_cylTruncWavefn_le hq γ b I l))

end AdjointPerturbation

/-! ### 2. Headline Theorem 1.6 (`thm:clustering`, `L541`--`548`) -/

section Theorem16

private lemma div_pow_le_exp {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : 1 ≤ k) :
    (u / (k : ℝ)) ^ k ≤ Real.exp u := by
  have h1 : u / (k : ℝ) ≤ Real.exp (u / (k : ℝ)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc (u / (k : ℝ)) ^ k
      ≤ Real.exp (u / (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp u := by
        rw [← Real.exp_nat_mul]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        congr 1; field_simp [hk_ne]

private lemma endExpectation_smul_sign (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (m : ℕ) (E : Module.End ℂ (CylFockCore q γ)) (psi : CylSectorSpace q γ N) :
    endExpectation q γ (((-1 : ℂ) ^ m) • E) psi = ((-1 : ℂ) ^ m) * endExpectation q γ E psi := by
  rw [endExpectation_def, endExpectation_def, LinearMap.smul_apply, Submodule.coe_smul,
    inner_smul_right, mul_div_assoc]

/-- Shared distance threshold `d₀ > 0` for Theorem 1.6 (`exponential_clustering` and
`exponential_clustering_odd`). -/
private lemma exists_clustering_threshold {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ {N : ℕ} (b : OrdPartition N) {A B : LocalObs},
      A.maxSupp < B.minSupp → d₀ ≤ obsDist A B →
      3 * q + 9 ≤ obsDist A B ∧
      ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ≤
        ((1 / 2 : ℝ) * Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ))) *
          ‖cylWavefn q γ b‖ ∧
      (obsDist A B : ℝ) ^ 4 * Real.exp (cylDecayRate q γ * (q : ℝ)) *
        Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ)) ≤ 1 := by
  obtain ⟨C_ext, hC_pos, hC_ext⟩ := norm_cylWavefn_sub_cylWavefnAB_extra_le hq hγ
  set c := cylDecayRate q γ
  let T₁ : ℝ := 2 * (72 : ℝ) ^ 3 * C_ext
  let T₂ : ℝ := Real.exp (c * (q : ℝ)) / (c / 30) ^ 5
  let d₀ : ℕ := max (3 * q + 9) (max (Nat.ceil T₁ + 1) (Nat.ceil T₂ + 1))
  refine ⟨d₀, lt_of_lt_of_le (by omega) (le_max_left _ _), fun {N} b {A B} hsep hd ↦ ?_⟩
  set d := obsDist A B
  have hd_3q9 : 3 * q + 9 ≤ d := (le_max_left _ _).trans hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd_T₁ : T₁ ≤ (d : ℝ) := by
    have hnat : Nat.ceil T₁ + 1 ≤ d :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hd)
    have hR : (Nat.ceil T₁ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil T₁]
  have hd_T₂ : T₂ ≤ (d : ℝ) := by
    have hnat : Nat.ceil T₂ + 1 ≤ d :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hd)
    have hR : (Nat.ceil T₂ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil T₂]
  have hsmall_ext : C_ext * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-(d : ℝ) / 24) ≤ 1 / 2 := by
    have hrpow : (d : ℝ) ^ ((3 : ℝ) / 2) ≤ (d : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (d : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
    have hexp3 := div_pow_le_exp (u := (d : ℝ) / 24) (by positivity) (k := 3) (by decide)
    have hpoly : C_ext * (d : ℝ) ^ 2 ≤ (1 / 2) * (((d : ℝ) / 24 / (3 : ℝ)) ^ 3) := by
      have h1 : 2 * (72 : ℝ) ^ 3 * C_ext * (d : ℝ) ^ 2 ≤ (d : ℝ) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hd_T₁ (sq_nonneg _)
      linarith
    have hle_exp : C_ext * (d : ℝ) ^ 2 ≤ (1 / 2) * Real.exp ((d : ℝ) / 24) :=
      hpoly.trans (mul_le_mul_of_nonneg_left hexp3 (by norm_num))
    calc C_ext * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-(d : ℝ) / 24)
        ≤ C_ext * (d : ℝ) ^ 2 * Real.exp (-(d : ℝ) / 24) := by gcongr
      _ ≤ ((1 / 2) * Real.exp ((d : ℝ) / 24)) * Real.exp (-(d : ℝ) / 24) :=
          mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le
      _ = (1 / 2) * (Real.exp ((d : ℝ) / 24) * Real.exp (-(d : ℝ) / 24)) := by ring
      _ = 1 / 2 := by
          rw [← Real.exp_add, show (d : ℝ) / 24 + -(d : ℝ) / 24 = 0 by ring,
            Real.exp_zero, mul_one]
  have htrunc_le : ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ≤
      ((1 / 2 : ℝ) * Real.exp (-(c / 6) * (d : ℝ))) * ‖cylWavefn q γ b‖ := by
    refine (hC_ext b hsep).trans ?_
    have hexp_split : Real.exp (-(c + 1 / 4) * (d : ℝ) / 6) =
        Real.exp (-(d : ℝ) / 24) * Real.exp (-(c / 6) * (d : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc C_ext * (d : ℝ) ^ ((3 : ℝ) / 2) *
            (Real.exp (-(d : ℝ) / 24) * Real.exp (-(c / 6) * (d : ℝ))) * ‖cylWavefn q γ b‖
        = (C_ext * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-(d : ℝ) / 24)) *
            Real.exp (-(c / 6) * (d : ℝ)) * ‖cylWavefn q γ b‖ := by ring
      _ ≤ (1 / 2) * Real.exp (-(c / 6) * (d : ℝ)) * ‖cylWavefn q γ b‖ := by gcongr
  have hsmall_d4 : (d : ℝ) ^ 4 * Real.exp (c * (q : ℝ)) * Real.exp (-(c / 6) * (d : ℝ)) ≤ 1 := by
    have hexp5 := div_pow_le_exp (u := (c / 6) * (d : ℝ)) (by positivity) (k := 5) (by decide)
    have h5_eq : ((c / 6) * (d : ℝ) / ((5 : ℕ) : ℝ)) ^ 5 = (c / 30) ^ 5 * (d : ℝ) ^ 5 := by
      push_cast; ring
    rw [h5_eq] at hexp5
    have hpoly5 : (d : ℝ) ^ 4 * Real.exp (c * (q : ℝ)) ≤ (c / 30) ^ 5 * (d : ℝ) ^ 5 := by
      have hc5_pos : 0 < (c / 30) ^ 5 := by positivity
      have h1 : Real.exp (c * (q : ℝ)) ≤ (c / 30) ^ 5 * (d : ℝ) := by
        have := (div_le_iff₀ hc5_pos).mp hd_T₂
        linarith
      calc (d : ℝ) ^ 4 * Real.exp (c * (q : ℝ))
          ≤ (d : ℝ) ^ 4 * ((c / 30) ^ 5 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (c / 30) ^ 5 * (d : ℝ) ^ 5 := by ring
    calc (d : ℝ) ^ 4 * Real.exp (c * (q : ℝ)) * Real.exp (-(c / 6) * (d : ℝ))
        ≤ Real.exp ((c / 6) * (d : ℝ)) * Real.exp (-(c / 6) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (hpoly5.trans hexp5) (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add, show (c / 6) * (d : ℝ) + -(c / 6) * (d : ℝ) = 0 by ring,
            Real.exp_zero]
  exact ⟨hd_3q9, htrunc_le, hsmall_d4⟩

/-- Algebraic combination of expectation perturbation bounds (`δ = (1/2) * exp(-(c/6) d)`) and
truncated unnormalized covariance bound into the normalized covariance bound. -/
private lemma normalized_cov_bound_of_parts {q N : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) {A B : LocalObs} (hsep : A.maxSupp < B.minSupp)
    {MAB MA MB : ℝ} (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (htrunc : ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ≤
      ((1 / 2 : ℝ) * Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ))) *
        ‖cylWavefn q γ b‖)
    (hd4_le1 : (obsDist A B : ℝ) ^ 4 * Real.exp (cylDecayRate q γ * (q : ℝ)) *
      Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ)) ≤ 1)
    (hpAB : ‖endExpectation q γ ((A.normalProd B).toEnd q γ) (cylWavefn q γ b) -
        endExpectation q γ ((A.normalProd B).toEnd q γ) (cylWavefnAB q γ b A B)‖ ≤
      10 * MAB * ((1 / 2 : ℝ) * Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ))))
    (hpA : ‖obsExpectation q γ A (cylWavefnAB q γ b A B)‖ ≤ 2 * MA ∧
      ‖obsExpectation q γ A (cylWavefn q γ b) - obsExpectation q γ A (cylWavefnAB q γ b A B)‖ ≤
        10 * MA * ((1 / 2 : ℝ) * Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ))))
    (hpB : ‖obsExpectation q γ B (cylWavefn q γ b)‖ ≤ MB ∧
      ‖obsExpectation q γ B (cylWavefn q γ b) - obsExpectation q γ B (cylWavefnAB q γ b A B)‖ ≤
        10 * MB * ((1 / 2 : ℝ) * Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ))))
    (hcov_t : ‖⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          ((A.toEnd q γ * B.toEnd q γ)
            (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) -
      ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ‖ ≤
      2 * MA * MB * (obsDist A B : ℝ) ^ 4 *
        Real.exp (cylDecayRate q γ * (q : ℝ)) *
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
        ‖cylWavefn q γ b‖ ^ 4) :
    ‖endExpectation q γ (A.toEnd q γ * B.toEnd q γ) (cylWavefn q γ b) -
        obsExpectation q γ A (cylWavefn q γ b) * obsExpectation q γ B (cylWavefn q γ b)‖ ≤
      (5 * MAB + 47 * MA * MB) *
        Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ)) := by
  let E := Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le1 : E ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  let δ : ℝ := (1 / 2 : ℝ) * E
  have hδ_half : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
  let psi := cylWavefn q γ b
  let psit := cylWavefnAB q γ b A B
  have ha1 : 1 ≤ ‖psi‖ := one_le_norm_cylWavefn hq γ b
  have htri_p : ‖psi‖ ≤ ‖psit‖ + ‖psi - psit‖ :=
    sub_le_iff_le_add'.mp (norm_sub_norm_le psi psit)
  have hpsit_le : ‖psit‖ ≤ ‖psi‖ := by
    dsimp only [psi, psit]; rw [cylWavefnAB_def, cylWavefnABWith_def]
    exact norm_cylTruncWavefn_le hq γ b _ _
  obtain ⟨_, hat_pos, hat_ge, _, _, _, _⟩ :=
    priv_real_perturbation ha1 hpsit_le zero_le_one hδ_half htri_p htrunc
  have hat4_ge : (1 / 16 : ℝ) * ‖psi‖ ^ 4 ≤ ‖psit‖ ^ 4 := by
    calc (1 / 16 : ℝ) * ‖psi‖ ^ 4 = ((1 / 2 : ℝ) * ‖psi‖) ^ 4 := by ring
      _ ≤ ‖psit‖ ^ 4 := pow_le_pow_left₀ (by positivity) hat_ge 4
  obtain ⟨eAB, heAB⟩ : ∃ z, z = endExpectation q γ (A.toEnd q γ * B.toEnd q γ) psi := ⟨_, rfl⟩
  obtain ⟨eABt, heABt⟩ : ∃ z, z = endExpectation q γ (A.toEnd q γ * B.toEnd q γ) psit := ⟨_, rfl⟩
  obtain ⟨eA, heA⟩ : ∃ z, z = obsExpectation q γ A psi := ⟨_, rfl⟩
  obtain ⟨eAt, heAt⟩ : ∃ z, z = obsExpectation q γ A psit := ⟨_, rfl⟩
  obtain ⟨eB, heB⟩ : ∃ z, z = obsExpectation q γ B psi := ⟨_, rfl⟩
  obtain ⟨eBt, heBt⟩ : ∃ z, z = obsExpectation q γ B psit := ⟨_, rfl⟩
  rw [← heAB, ← heA, ← heB]
  have hsplit : eAB - eA * eB =
      (eAB - eABt) + (eABt - eAt * eBt) + ((eAt - eA) * eB + eAt * (eBt - eB)) := by ring
  have hb_AB : ‖eAB - eABt‖ ≤ 5 * MAB * E := by
    rw [heAB, heABt, LocalObs.toEnd_mul_of_maxSupp_lt_minSupp q γ hsep,
      endExpectation_smul_sign, endExpectation_smul_sign, ← mul_sub, norm_mul,
      show ‖(-1 : ℂ) ^ (q * (A.annihilList.length * B.createList.length))‖ = 1 by simp, one_mul]
    exact hpAB.trans_eq (by dsimp only [E]; ring)
  have hb_covt : ‖eABt - eAt * eBt‖ ≤ 32 * MA * MB * E := by
    obtain ⟨zAB, hzAB⟩ :
        ∃ z, z = ⟪(coreOfSector q γ N psit : CylFockSpace q γ),
          ((A.toEnd q γ * B.toEnd q γ)
            (coreOfSector q γ N psit) : CylFockSpace q γ)⟫_ℂ := ⟨_, rfl⟩
    obtain ⟨zA, hzA⟩ :
        ∃ z, z = ⟪(coreOfSector q γ N psit : CylFockSpace q γ),
          (A.toEnd q γ (coreOfSector q γ N psit) : CylFockSpace q γ)⟫_ℂ := ⟨_, rfl⟩
    obtain ⟨zB, hzB⟩ :
        ∃ z, z = ⟪(coreOfSector q γ N psit : CylFockSpace q γ),
          (B.toEnd q γ (coreOfSector q γ N psit) : CylFockSpace q γ)⟫_ℂ := ⟨_, rfl⟩
    set s : ℂ := ((‖psit‖ ^ 2 : ℝ) : ℂ) with hs
    have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hat_pos).ne'
    have hcov_div : eABt - eAt * eBt = (zAB * s - zA * zB) / (s ^ 2) := by
      rw [heABt, heAt, heBt, endExpectation_def, obsExpectation_def, obsExpectation_def,
        ← hzAB, ← hzA, ← hzB, ← hs]
      field_simp [hs_ne]
    have hs_norm : ‖s ^ 2‖ = ‖psit‖ ^ 4 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul]
    rw [hcov_div, norm_div, hs_norm, div_le_iff₀ (pow_pos hat_pos 4)]
    have hcov_t' : ‖zAB * s - zA * zB‖ ≤
        2 * MA * MB * (obsDist A B : ℝ) ^ 4 *
          Real.exp (cylDecayRate q γ * (q : ℝ)) * (E * E) * ‖psi‖ ^ 4 := by
      rw [hzAB, hzA, hzB, hs]
      have hexp_E2 : Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) = E * E := by
        dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
      simpa only [hexp_E2] using hcov_t
    calc ‖zAB * s - zA * zB‖
        ≤ 2 * MA * MB * (obsDist A B : ℝ) ^ 4 *
            Real.exp (cylDecayRate q γ * (q : ℝ)) * (E * E) * ‖psi‖ ^ 4 := hcov_t'
      _ = (2 * MA * MB * E * ‖psi‖ ^ 4) *
            ((obsDist A B : ℝ) ^ 4 * Real.exp (cylDecayRate q γ * (q : ℝ)) * E) := by ring
      _ ≤ (2 * MA * MB * E * ‖psi‖ ^ 4) * 1 :=
          mul_le_mul_of_nonneg_left hd4_le1 (by positivity)
      _ = 32 * MA * MB * E * ((1 / 16 : ℝ) * ‖psi‖ ^ 4) := by ring
      _ ≤ 32 * MA * MB * E * ‖psit‖ ^ 4 :=
          mul_le_mul_of_nonneg_left hat4_ge (by positivity)
  have hb_A : ‖(eAt - eA) * eB‖ ≤ 5 * MA * MB * E := by
    rw [norm_mul, norm_sub_rev, heA, heAt, heB]
    exact (mul_le_mul hpA.2 hpB.1 (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [E]; ring)
  have hb_B : ‖eAt * (eBt - eB)‖ ≤ 10 * MA * MB * E := by
    rw [norm_mul, norm_sub_rev, heAt, heB, heBt]
    exact (mul_le_mul hpA.1 hpB.2 (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [E]; ring)
  rw [hsplit]
  calc ‖(eAB - eABt) + (eABt - eAt * eBt) + ((eAt - eA) * eB + eAt * (eBt - eB))‖
      ≤ ‖(eAB - eABt) + (eABt - eAt * eBt)‖ + ‖(eAt - eA) * eB + eAt * (eBt - eB)‖ :=
        norm_add_le _ _
    _ ≤ (‖eAB - eABt‖ + ‖eABt - eAt * eBt‖) + (‖(eAt - eA) * eB‖ + ‖eAt * (eBt - eB)‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ (5 * MAB + 47 * MA * MB) * E :=
        (add_le_add (add_le_add hb_AB hb_covt) (add_le_add hb_A hb_B)).trans_eq (by ring)

/-- **Headline Theorem 1.6 (`thm:clustering`, `FQHS_as_MPS_Arxiv.tex`, lines 541--548 and
2024--2031)**: for every `q ≥ 1` and every inverse cylinder radius `γ > 0` with strictly positive
decay rate `C_q(γ) > 0`, there exists a distance threshold `d_q(γ) > 0` such that for all local
observables `A, B ∈ 𝒪_loc` with `max supp A < min supp B` and `dist(supp A, supp B) ≥ d_q(γ)` and
all roots `(N, b)`,
`‖⟨A B⟩_{N,b} - ⟨A⟩_{N,b} ⟨B⟩_{N,b}‖ ≤ clusterConst A.wordLen B.wordLen *
  exp(-(C_q(γ) / 6) * dist(supp A, supp B))`,
where `clusterConst A.wordLen B.wordLen` depends only on the multiset support cardinalities
(`L1727`--`1731`) of `A` and `B`. -/
theorem exponential_clustering {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ {N : ℕ} (b : OrdPartition N) (A B : LocalObs),
      A.maxSupp < B.minSupp → d₀ ≤ obsDist A B →
      ‖endExpectation q γ (A.toEnd q γ * B.toEnd q γ) (cylWavefn q γ b) -
          obsExpectation q γ A (cylWavefn q γ b) * obsExpectation q γ B (cylWavefn q γ b)‖ ≤
        clusterConst A.wordLen B.wordLen *
          Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ)) := by
  obtain ⟨d₀, hd₀_pos, hth⟩ := exists_clustering_threshold hq hγ
  refine ⟨d₀, hd₀_pos, fun {N} b A B hsep hd ↦ ?_⟩
  obtain ⟨hd_3q9, htrunc, hd4_le1⟩ := hth b hsep hd
  let δ : ℝ := (1 / 2 : ℝ) * Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have hE1 : Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    dsimp only [δ]; linarith
  have htrunc' : ‖cylWavefn q γ b -
      cylTruncWavefn q γ b (truncIntervalAB q b A B) (obsDist A B / 3)‖ ≤
      δ * ‖cylWavefn q γ b‖ := htrunc
  have hw_AB : (A.normalProd B).createList.length + (A.normalProd B).annihilList.length =
      A.wordLen + B.wordLen := by
    simpa only [LocalObs.wordLen_def] using A.wordLen_normalProd B
  have hobs_eq : ∀ {M : ℕ} (O : LocalObs) (psi : CylSectorSpace q γ M),
      obsExpectation q γ O psi =
        endExpectation q γ (cylCreateList q γ O.createList * cylAnnihilList q γ O.annihilList)
          psi :=
    fun O psi ↦ by rw [obsExpectation_def, LocalObs.toEnd_def, endExpectation_def]
  have pAB := norm_endExpectation_word_sub_le hq hγ b (truncIntervalAB q b A B) (obsDist A B / 3)
    (A.normalProd B).createList (A.normalProd B).annihilList hδ0 hδ_half htrunc'
  have pA := norm_endExpectation_word_sub_le hq hγ b (truncIntervalAB q b A B) (obsDist A B / 3)
    A.createList A.annihilList hδ0 hδ_half htrunc'
  have pB := norm_endExpectation_word_sub_le hq hγ b (truncIntervalAB q b A B) (obsDist A B / 3)
    B.createList B.annihilList hδ0 hδ_half htrunc'
  exact normalized_cov_bound_of_parts hq hγ b hsep
    (obsWordConst_pos A.wordLen).le
    (obsWordConst_pos B.wordLen).le
    htrunc hd4_le1
    (by rw [LocalObs.toEnd_def, cylWavefnAB_def, cylWavefnABWith_def]
        simpa only [hw_AB] using pAB.2.2)
    ⟨by rw [hobs_eq, cylWavefnAB_def, cylWavefnABWith_def]
        simpa only [← A.wordLen_def] using pA.2.1,
     by rw [hobs_eq, hobs_eq, cylWavefnAB_def, cylWavefnABWith_def]
        simpa only [← A.wordLen_def] using pA.2.2⟩
    ⟨by rw [hobs_eq]; simpa only [← B.wordLen_def] using pB.1,
     by rw [hobs_eq, hobs_eq, cylWavefnAB_def, cylWavefnABWith_def]
        simpa only [← B.wordLen_def] using pB.2.2⟩
    (abs_truncated_cov_cylWavefnAB_le hq hγ b hsep hd_3q9)

/-- Fermionic (`Odd q`) refinement of Theorem 1.6 (`exponential_clustering`) with universal
`(q, γ, A, B)`-independent prefactor `52`. -/
theorem exponential_clustering_odd {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ {N : ℕ} (b : OrdPartition N) (A B : LocalObs),
      A.maxSupp < B.minSupp → d₀ ≤ obsDist A B →
      ‖endExpectation q γ (A.toEnd q γ * B.toEnd q γ) (cylWavefn q γ b) -
          obsExpectation q γ A (cylWavefn q γ b) * obsExpectation q γ B (cylWavefn q γ b)‖ ≤
        52 * Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ)) := by
  obtain ⟨d₀, hd₀_pos, hth⟩ := exists_clustering_threshold hq hγ
  refine ⟨d₀, hd₀_pos, fun {N} b A B hsep hd ↦ ?_⟩
  obtain ⟨hd_3q9, htrunc, hd4_le1⟩ := hth b hsep hd
  let δ : ℝ := (1 / 2 : ℝ) * Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have hE1 : Real.exp (-(cylDecayRate q γ / 6) * (obsDist A B : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    dsimp only [δ]; linarith
  have htrunc' : ‖cylWavefn q γ b -
      cylTruncWavefn q γ b (truncIntervalAB q b A B) (obsDist A B / 3)‖ ≤
      δ * ‖cylWavefn q γ b‖ := htrunc
  have hobs_eq : ∀ {M : ℕ} (O : LocalObs) (psi : CylSectorSpace q γ M),
      obsExpectation q γ O psi =
        endExpectation q γ (cylCreateList q γ O.createList * cylAnnihilList q γ O.annihilList)
          psi :=
    fun O psi ↦ by rw [obsExpectation_def, LocalObs.toEnd_def, endExpectation_def]
  have pAB := norm_endExpectation_word_sub_le_of_odd hq hodd γ b (truncIntervalAB q b A B)
    (obsDist A B / 3) (A.normalProd B).createList (A.normalProd B).annihilList hδ0 hδ_half htrunc'
  have pA := norm_endExpectation_word_sub_le_of_odd hq hodd γ b (truncIntervalAB q b A B)
    (obsDist A B / 3) A.createList A.annihilList hδ0 hδ_half htrunc'
  have pB := norm_endExpectation_word_sub_le_of_odd hq hodd γ b (truncIntervalAB q b A B)
    (obsDist A B / 3) B.createList B.annihilList hδ0 hδ_half htrunc'
  have hcov_odd := abs_truncated_cov_cylWavefnAB_le_of_odd hq hodd hγ b hsep hd_3q9
  simpa only [mul_one, show (5 : ℝ) + 47 = 52 by norm_num] using
    normalized_cov_bound_of_parts (MAB := 1) hq hγ b hsep zero_le_one zero_le_one
      htrunc hd4_le1
      (by rw [LocalObs.toEnd_def, cylWavefnAB_def, cylWavefnABWith_def]
          simpa only [one_mul, mul_one] using pAB.2.2)
      ⟨by rw [hobs_eq, cylWavefnAB_def, cylWavefnABWith_def]; simpa only [mul_one] using pA.2.1,
       by rw [hobs_eq, hobs_eq, cylWavefnAB_def, cylWavefnABWith_def]
          simpa only [one_mul, mul_one] using pA.2.2⟩
      ⟨by rw [hobs_eq]; exact pB.1,
       by rw [hobs_eq, hobs_eq, cylWavefnAB_def, cylWavefnABWith_def]
          simpa only [one_mul, mul_one] using pB.2.2⟩
      (by simpa only [mul_one] using hcov_odd)

end Theorem16

end Papers.arxiv_2601_12165

end
