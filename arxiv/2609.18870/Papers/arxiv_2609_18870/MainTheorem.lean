module

/-
Source paper attribution (adapted work):
- Title: A non-trivial bound for 3AP-intersecting families
- Author: Peter Keevash
- Source: arXiv:2609.18870v1, https://arxiv.org/abs/2609.18870
- Copyright: Copyright © 2026 Peter Keevash (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as is", without warranties or conditions of any kind
  (see Section 5 of CC BY 4.0).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
  from the source preprint above.
- Non-endorsement: Nothing in this formalization constitutes or implies endorsement by the
  licensor or original author.
-/

public import Papers.arxiv_2609_18870.Preliminaries

import Papers.arxiv_2609_18870.AdditiveReduction
import Papers.arxiv_2609_18870.GillottConcentration
import Papers.arxiv_2609_18870.SplittingNoise

/-!
# Bounded-Codegree $3$-Graph Intersecting Families, 3AP Bounds, and Clique Sharpness

Main results and sharpness constructions for Peter Keevash, *A non-trivial bound for
3AP-intersecting families* (`arXiv:2609.18870v1`):

1. **Bounded-codegree $3$-graph intersecting families**:
   combining inhomogeneous Bernoulli concentration on $\mathbb{F}_2^V$ with the spectral splitting
   bound for $\mathbb{P}(Y_p \notin \mathcal{I}(H) + \mathcal{I}(H))$ yields two-step sumset
   expansion `Papers.arxiv_2609_18870.cubeUniformMeasure_add_indepVecFinset_ge`, which via the
   Plünnecke--Cayley additive reduction implies the explicit upper bound
   $|F| \le (\frac{1}{2} - c_\Delta) 2^{|V|}$ with
   $c_\Delta = \frac{1}{2880 (\max(\Delta, 1) + 1)^4}$
   (`Papers.arxiv_2609_18870.codegreeIntersectingConst`,
   `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_codegreeIntersectingConst`, and the
   existential statement
   `Papers.arxiv_2609_18870.exists_pos_const_card_isIntersectingFamily_le`).
2. **3AP-intersecting families on $\{1, \dots, n\}$**:
   evaluating the expansion and additive-reduction pipeline at $\Delta = 3$ and $K = \frac{1}{100}$
   gives $|F| \le (\frac{1}{2} - \frac{1}{18000}) 2^n$ for every 3AP-intersecting family on
   $\{1, \dots, n\}$ (`Papers.arxiv_2609_18870.IsThreeAPIntersecting.card_le`,
   `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersecting_le`,
   `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc.card_le`, and
   `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersectingIcc_le`), together with a
   joint non-vacuity check on $n = 5$
   (`Papers.arxiv_2609_18870.exists_threeAP_intended_domain_witness`).
3. **Clique-majority sharpness construction**:
   taking $H$ to be a complete $3$-graph on $2k + 1$ vertices plus $s$ isolated vertices
   (`Papers.arxiv_2609_18870.cliqueWithIsolatedThreeGraph`) and $F$ to be all subsets meeting the
   clique in at least $k + 2$ vertices (`Papers.arxiv_2609_18870.cliqueMajorityFamily`) produces
   an $H$-intersecting family of exact density
   $\frac{1}{2} - \binom{2k+1}{k+1} / 2^{2k+1} = \frac{1}{2} - o_k(1)$ as $k \to \infty$
   (`Papers.arxiv_2609_18870.tendsto_density_cliqueMajorityFamily`), proving that no positive
   constant $c > 0$ can bound $|F| \le (\frac{1}{2} - c) 2^m$ across arbitrary $3$-graphs without a
   codegree bound
   (`Papers.arxiv_2609_18870.not_exists_pos_const_card_isIntersectingFamily_le_without_codegree`).

## Main declarations

- `Papers.arxiv_2609_18870.cubeUniformMeasure_add_indepVecFinset_ge`
- `Papers.arxiv_2609_18870.codegreeIntersectingConst`,
  `Papers.arxiv_2609_18870.codegreeIntersectingConst_pos`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_codegreeIntersectingConst`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_codegreeIntersectingConst`,
  `Papers.arxiv_2609_18870.exists_pos_const_card_isIntersectingFamily_le`
- `Papers.arxiv_2609_18870.IsThreeAPIntersecting.card_le`,
  `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersecting_le`,
  `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc.card_le`,
  `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersectingIcc_le`,
  `Papers.arxiv_2609_18870.exists_threeAP_intended_domain_witness`
- `Papers.arxiv_2609_18870.cliqueWithIsolatedThreeGraph`,
  `Papers.arxiv_2609_18870.cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.cliqueMajorityFamily_nonempty`,
  `Papers.arxiv_2609_18870.isIntersectingFamily_cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.card_cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.density_cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.choose_succ_div_two_pow_le_one_div_sqrt`,
  `Papers.arxiv_2609_18870.tendsto_density_cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.exists_card_isIntersectingFamily_gt_half_sub`,
  `Papers.arxiv_2609_18870.not_exists_pos_const_card_isIntersectingFamily_le_without_codegree`

## Source correspondence

All source citations refer to `3APint.tex` (`arXiv:2609.18870v1`):

- Bounded-codegree $3$-graph intersecting bound (Theorem 1.1 and its deduction from Lemmas 2.1,
  2.2, and 2.3):
  `Papers.arxiv_2609_18870.cubeUniformMeasure_add_indepVecFinset_ge`,
  `Papers.arxiv_2609_18870.codegreeIntersectingConst`,
  `Papers.arxiv_2609_18870.codegreeIntersectingConst_pos`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_codegreeIntersectingConst`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_codegreeIntersectingConst`,
  `Papers.arxiv_2609_18870.exists_pos_const_card_isIntersectingFamily_le`.
- Non-trivial bound for 3AP-intersecting families on `[n]` (Corollary 1.2):
  `Papers.arxiv_2609_18870.IsThreeAPIntersecting.card_le`,
  `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersecting_le`,
  `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc.card_le`,
  `Papers.arxiv_2609_18870.exists_pos_const_card_isThreeAPIntersectingIcc_le`,
  `Papers.arxiv_2609_18870.exists_threeAP_intended_domain_witness`.
- Section 1 clique-plus-isolated-vertices majority construction showing sharpness of the bounded
  codegree hypothesis in Theorem 1.1:
  `Papers.arxiv_2609_18870.cliqueWithIsolatedThreeGraph`,
  `Papers.arxiv_2609_18870.cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.cliqueMajorityFamily_nonempty`,
  `Papers.arxiv_2609_18870.isIntersectingFamily_cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.card_cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.density_cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.choose_succ_div_two_pow_le_one_div_sqrt`,
  `Papers.arxiv_2609_18870.tendsto_density_cliqueMajorityFamily`,
  `Papers.arxiv_2609_18870.exists_card_isIntersectingFamily_gt_half_sub`,
  `Papers.arxiv_2609_18870.not_exists_pos_const_card_isIntersectingFamily_le_without_codegree`.
-/

public section

namespace Papers.arxiv_2609_18870

open Finset ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped Pointwise symmDiff

/-! ### Bounded-codegree `3`-graph expansion and intersecting family bound -/

section BoundedCodegreeMainTheorem

private lemma zmodTwo_vec_add_self {V : Type*} (u : V → ZMod 2) : u + u = 0 := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  ext v
  exact h2 (u v)

/-- **Two-step independent-set sumset expansion on `V → ZMod 2`**: if `H` is a finite `3`-uniform
hypergraph with `H.maxCodegree 2 ≤ Δ` and `0 < K ≤ 1 / 16` satisfies `Δ * K < 1` and
`(Δ * K) ^ 2 / (1 - Δ * K) < K ^ (3 / 2)`, then every `F ⊆ V → ZMod 2` of uniform measure at least
`1 / 2 - K / 20` expands under `+ indepVecFinset H + indepVecFinset H` to uniform measure at least
`1 / 2 + K / 20`. -/
theorem cubeUniformMeasure_add_indepVecFinset_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {Δ : ℕ} (hΔ : H.maxCodegree 2 ≤ Δ)
    {K : ℝ} (hK₀ : 0 < K) (hK₁ : K ≤ 1 / 16) (hΔK : (Δ : ℝ) * K < 1)
    (hsplit : ((Δ : ℝ) * K) ^ 2 / (1 - (Δ : ℝ) * K) < K ^ ((3 : ℝ) / 2))
    (F : Finset (V → ZMod 2))
    (hF : 1 / 2 - K / 20 ≤
      (cubeUniformMeasure V).real (F : Set (V → ZMod 2))) :
    1 / 2 + K / 20 ≤
      (cubeUniformMeasure V).real
        ((F + indepVecFinset H + indepVecFinset H : Finset (V → ZMod 2)) :
          Set (V → ZMod 2)) := by
  let A : Finset (V → ZMod 2) := gillottGoodFinset K F
  have hA_meas :
      1 / 2 + K / 20 ≤
        (cubeUniformMeasure V).real (A : Set (V → ZMod 2)) :=
    cubeUniformMeasure_gillottGoodFinset_ge_of_le_one_sixteenth hK₀ hK₁ F hF
  have hsub : A ⊆ F + indepVecFinset H + indepVecFinset H := by
    intro x hx
    rcases mem_gillottGoodFinset_iff.mp hx with ⟨p, hpK, hprob_F⟩
    let Kp : ℝ := ∑ v : V, (p v : ℝ) ^ 2
    have hKp₀ : 0 ≤ Kp := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hr_le : (Δ : ℝ) * Kp ≤ (Δ : ℝ) * K :=
      mul_le_mul_of_nonneg_left hpK (Nat.cast_nonneg Δ)
    have hr₀ : 0 ≤ (Δ : ℝ) * Kp := mul_nonneg (Nat.cast_nonneg Δ) hKp₀
    have hΔKp : (Δ : ℝ) * Kp < 1 := lt_of_le_of_lt hr_le hΔK
    have hfrac_le :
        ((Δ : ℝ) * Kp) ^ 2 / (1 - (Δ : ℝ) * Kp) ≤
          ((Δ : ℝ) * K) ^ 2 / (1 - (Δ : ℝ) * K) := by
      have hsq_le : ((Δ : ℝ) * Kp) ^ 2 ≤ ((Δ : ℝ) * K) ^ 2 :=
        pow_le_pow_left₀ hr₀ hr_le 2
      calc ((Δ : ℝ) * Kp) ^ 2 / (1 - (Δ : ℝ) * Kp)
          ≤ ((Δ : ℝ) * K) ^ 2 / (1 - (Δ : ℝ) * Kp) :=
            div_le_div_of_nonneg_right hsq_le (sub_pos.mpr hΔKp).le
        _ ≤ ((Δ : ℝ) * K) ^ 2 / (1 - (Δ : ℝ) * K) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hΔK) (by linarith)
    have hprob_bad :
        (bernoulliProdMeasure p).real
            {ω : V → Bool |
              boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H} <
          K ^ ((3 : ℝ) / 2) :=
      (splitting_prob_notMem_le H hΔ p hΔKp).trans_lt (lt_of_le_of_lt hfrac_le hsplit)
    have hex_ω :
        ∃ ω : V → Bool,
          x + boolToZModTwo ω ∈ F ∧
            boolToZModTwo ω ∈ indepVecFinset H + indepVecFinset H := by
      by_contra! hdisj
      have hev_sub :
          {ω : V → Bool | x + boolToZModTwo ω ∈ F} ⊆
            {ω : V → Bool |
              boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H} :=
        fun ω hω ↦ hdisj ω hω
      have hle :=
        MeasureTheory.measureReal_mono (μ := bernoulliProdMeasure p) hev_sub
          (MeasureTheory.measure_ne_top _ _)
      linarith
    rcases hex_ω with ⟨ω, hy, hz⟩
    rcases Finset.mem_add.mp hz with ⟨i₁, hi₁, i₂, hi₂, hi_sum⟩
    have hx_eq : x = (x + boolToZModTwo ω) + i₁ + i₂ := by
      have hself := zmodTwo_vec_add_self (boolToZModTwo ω)
      calc x
          = x + (boolToZModTwo ω + boolToZModTwo ω) := by
            rw [hself, add_zero]
        _ = (x + boolToZModTwo ω) + boolToZModTwo ω :=
            (add_assoc _ _ _).symm
        _ = (x + boolToZModTwo ω) + (i₁ + i₂) := by rw [hi_sum]
        _ = (x + boolToZModTwo ω) + i₁ + i₂ := (add_assoc _ _ _).symm
    rw [hx_eq]
    exact Finset.add_mem_add (Finset.add_mem_add hy hi₁) hi₂
  exact hA_meas.trans
    (MeasureTheory.measureReal_mono (Finset.coe_subset.mpr hsub)
      (MeasureTheory.measure_ne_top _ _))

/-- Explicit positive density-saving constant
`1 / (2880 * ((max Δ 1 : ℝ) + 1) ^ 4)` for `H`-intersecting families in `3`-uniform hypergraphs of
maximum pair codegree at most `Δ`. -/
noncomputable def codegreeIntersectingConst (Δ : ℕ) : ℝ :=
  1 / (2880 * ((max Δ 1 : ℝ) + 1) ^ 4)

/-- Definitional unfolding of `codegreeIntersectingConst`. -/
lemma codegreeIntersectingConst_def (Δ : ℕ) :
    codegreeIntersectingConst Δ = 1 / (2880 * ((max Δ 1 : ℝ) + 1) ^ 4) := by
  rfl

/-- `codegreeIntersectingConst Δ` is strictly positive for every `Δ : ℕ`. -/
theorem codegreeIntersectingConst_pos (Δ : ℕ) : 0 < codegreeIntersectingConst Δ := by
  rw [codegreeIntersectingConst_def]
  have h1 : (1 : ℝ) ≤ (max Δ 1 : ℝ) := le_max_right _ _
  have hM : (0 : ℝ) < (max Δ 1 : ℝ) + 1 := by linarith
  positivity

/-- Explicit density bound for `H`-intersecting families in bounded-codegree `3`-uniform
hypergraphs: if `H.maxCodegree 2 ≤ Δ` and `IsIntersectingFamily H F`, then
`#F / 2 ^ |V| ≤ 1 / 2 - codegreeIntersectingConst Δ`. -/
theorem IsIntersectingFamily.density_le_codegreeIntersectingConst {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} {Δ : ℕ} (hΔ : H.maxCodegree 2 ≤ Δ)
    {F : Finset (Finset V)} (hF : IsIntersectingFamily H F) :
    (#F : ℝ) / (2 : ℝ) ^ Fintype.card V ≤ 1 / 2 - codegreeIntersectingConst Δ := by
  let M : ℝ := (max Δ 1 : ℝ) + 1
  have h1_le_max : (1 : ℝ) ≤ (max Δ 1 : ℝ) := le_max_right _ _
  have hΔ_le_max : (Δ : ℝ) ≤ (max Δ 1 : ℝ) := le_max_left _ _
  have hM_ge2 : (2 : ℝ) ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hΔ_le_M : (Δ : ℝ) ≤ M := by dsimp [M]; linarith
  let s : ℝ := 1 / (4 * M ^ 2)
  have hs_pos : 0 < s := by positivity
  let K : ℝ := 1 / (16 * M ^ 4)
  have hK_eq_sq : K = s ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    dsimp [K, s]
    field_simp [hM_pos.ne']
    ring
  have hK₀ : 0 < K := by positivity
  have hM4_ge1 : (1 : ℝ) ≤ M ^ 4 := by
    calc (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ M ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
  have hK₁ : K ≤ 1 / 16 := by
    dsimp [K]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hM3_ge8 : (8 : ℝ) ≤ M ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM_ge2 3
  have hMK_eq : M * K = 1 / (16 * M ^ 3) := by
    dsimp [K]
    field_simp [hM_pos.ne']
  have hΔK_le_MK : (Δ : ℝ) * K ≤ M * K := mul_le_mul_of_nonneg_right hΔ_le_M hK₀.le
  have hMK_le : M * K ≤ 1 / 128 := by
    rw [hMK_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hΔK_half : (Δ : ℝ) * K ≤ 1 / 2 := by linarith
  have hΔK : (Δ : ℝ) * K < 1 := by linarith
  have hrpow : K ^ ((3 : ℝ) / 2) = 1 / (64 * M ^ 6) := by
    rw [hK_eq_sq, ← Real.rpow_mul hs_pos.le, show (2 : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    dsimp [s]
    field_simp [hM_pos.ne']
    ring
  have hsplit : ((Δ : ℝ) * K) ^ 2 / (1 - (Δ : ℝ) * K) < K ^ ((3 : ℝ) / 2) := by
    rw [hrpow, div_lt_iff₀ (by linarith)]
    have hΔK_nonneg : 0 ≤ (Δ : ℝ) * K := mul_nonneg (Nat.cast_nonneg Δ) hK₀.le
    have hsq_le : ((Δ : ℝ) * K) ^ 2 ≤ (M * K) ^ 2 :=
      pow_le_pow_left₀ hΔK_nonneg hΔK_le_MK 2
    have hMK_sq : (M * K) ^ 2 = 1 / (256 * M ^ 6) := by
      rw [hMK_eq]
      field_simp [hM_pos.ne']
      ring
    have hM6_pos : 0 < 1 / (256 * M ^ 6) := by positivity
    have hrhs_ge : 2 * (1 / (256 * M ^ 6)) ≤ 1 / (64 * M ^ 6) * (1 - (Δ : ℝ) * K) := by
      have h1m : (1 / 2 : ℝ) ≤ 1 - (Δ : ℝ) * K := by linarith
      calc 2 * (1 / (256 * M ^ 6))
          = 1 / (64 * M ^ 6) * (1 / 2) := by field_simp [hM_pos.ne']; ring
        _ ≤ 1 / (64 * M ^ 6) * (1 - (Δ : ℝ) * K) :=
            mul_le_mul_of_nonneg_left h1m (by positivity)
    linarith
  have hexp : ∀ A : Finset (V → ZMod 2),
      1 / 2 - (K / 20) ≤ (cubeUniformMeasure V).real (A : Set (V → ZMod 2)) →
        1 / 2 + (K / 20) ≤
          (cubeUniformMeasure V).real
            ((A + indepVecFinset H + indepVecFinset H : Finset (V → ZMod 2)) :
              Set (V → ZMod 2)) :=
    cubeUniformMeasure_add_indepVecFinset_ge H hΔ hK₀ hK₁ hΔK hsplit
  have hdens := hF.density_le_half_sub_div_nine (η := K / 20) (by linarith) (by linarith) hexp
  have hconst_eq : (K / 20) / 9 = codegreeIntersectingConst Δ := by
    rw [codegreeIntersectingConst_def]
    change (K / 20) / 9 = 1 / (2880 * M ^ 4)
    dsimp [K]
    field_simp [hM_pos.ne']
    ring
  rwa [hconst_eq] at hdens

/-- Explicit cardinality bound for `H`-intersecting families in bounded-codegree `3`-uniform
hypergraphs: if `H.maxCodegree 2 ≤ Δ` and `IsIntersectingFamily H F`, then
`#F ≤ (1 / 2 - codegreeIntersectingConst Δ) * 2 ^ |V|`. -/
theorem IsIntersectingFamily.card_le_codegreeIntersectingConst {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} {Δ : ℕ} (hΔ : H.maxCodegree 2 ≤ Δ)
    {F : Finset (Finset V)} (hF : IsIntersectingFamily H F) :
    (#F : ℝ) ≤ (1 / 2 - codegreeIntersectingConst Δ) * (2 : ℝ) ^ Fintype.card V :=
  (div_le_iff₀ (by positivity)).mp (hF.density_le_codegreeIntersectingConst hΔ)

/-- **Bounded-codegree `3`-graph intersection bound**: for every `Δ : ℕ`, there exists a constant
`c > 0` such that for every finite vertex type `V`, every `3`-uniform hypergraph `H` on `V` with
`H.maxCodegree 2 ≤ Δ`, and every `H`-intersecting family `F` of subsets of `V`,
`#F ≤ (1 / 2 - c) * 2 ^ |V|`. -/
theorem exists_pos_const_card_isIntersectingFamily_le.{u} (Δ : ℕ) :
    ∃ c > (0 : ℝ), ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (H : UniformHypergraph 3 V), H.maxCodegree 2 ≤ Δ →
      ∀ (F : Finset (Finset V)), IsIntersectingFamily H F →
        (#F : ℝ) ≤ (1 / 2 - c) * (2 : ℝ) ^ Fintype.card V :=
  ⟨codegreeIntersectingConst Δ, codegreeIntersectingConst_pos Δ,
    fun _ hΔ _ hF ↦ hF.card_le_codegreeIntersectingConst hΔ⟩

end BoundedCodegreeMainTheorem

/-! ### Non-trivial bound for 3AP-intersecting families on `{1, ..., n}` -/

section ThreeAPMainCorollary

/-- Every 3AP-intersecting family `F` of subsets of `{1, ..., n}` has cardinality at most
`(1 / 2 - 1 / 18000) * 2 ^ n`. -/
theorem IsThreeAPIntersecting.card_le {n : ℕ}
    {F : Finset (Finset ↥(Finset.Icc 1 n))} (hF : IsThreeAPIntersecting n F) :
    (#F : ℝ) ≤ (1 / 2 - 1 / 18000) * (2 : ℝ) ^ n := by
  have hΔ : (threeAPHypergraph n).maxCodegree 2 ≤ 3 :=
    maxCodegree_threeAPHypergraph_le_three n
  have hrpow : ((1 / 100 : ℝ) ^ ((3 : ℝ) / 2)) = 1 / 1000 := by
    have h100 : (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h100, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsplit :
      ((3 : ℝ) * (1 / 100)) ^ 2 / (1 - (3 : ℝ) * (1 / 100)) <
        (1 / 100 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [hrpow]
    norm_num
  have hexp := cubeUniformMeasure_add_indepVecFinset_ge (threeAPHypergraph n) hΔ
    (K := 1 / 100) (by norm_num) (by norm_num) (by norm_num) hsplit
  have hcard := (isThreeAPIntersecting_iff.mp hF).card_le_half_sub_div_nine
    (η := (1 / 100 : ℝ) / 20) (by norm_num) (by norm_num) hexp
  have hcard_Icc : Fintype.card ↥(Finset.Icc 1 n) = n := by
    rw [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard_Icc] at hcard
  refine hcard.trans_eq ?_
  ring

/-- **3AP-intersecting family bound on `{1, ..., n}`**: there exists an absolute constant `c > 0`
such that for every `n : ℕ` and every 3AP-intersecting family `F` of subsets of `{1, ..., n}`,
`#F ≤ (1 / 2 - c) * 2 ^ n`. -/
theorem exists_pos_const_card_isThreeAPIntersecting_le :
    ∃ c > (0 : ℝ), ∀ (n : ℕ) (F : Finset (Finset ↥(Finset.Icc 1 n))),
      IsThreeAPIntersecting n F → (#F : ℝ) ≤ (1 / 2 - c) * (2 : ℝ) ^ n :=
  ⟨1 / 18000, by norm_num, fun _ _ hF ↦ hF.card_le⟩

/-- Joint intended-domain non-vacuity check on `n = 5`: `threeAPHypergraph 5` has maximum pair
codegree at most `3` and nonempty edge set, while the principal star around `{1, 2, 3}` is
`IsThreeAPIntersecting 5` of exact cardinality `4 = 2 ^ (5 - 3)` satisfying both the general
bounded-codegree bound and the explicit `1 / 18000` 3AP bound simultaneously (whereas `{∅}` is not
`IsThreeAPIntersecting 5`). -/
theorem exists_threeAP_intended_domain_witness :
    (threeAPHypergraph 5).maxCodegree 2 ≤ 3 ∧
    (threeAPHypergraph 5).edges.Nonempty ∧
    ∃ F : Finset (Finset ↥(Finset.Icc 1 5)),
      IsThreeAPIntersecting 5 F ∧
      #F = 4 ∧
      (#F : ℝ) ≤ (1 / 2 - codegreeIntersectingConst 3) *
        (2 : ℝ) ^ Fintype.card ↥(Finset.Icc 1 5) ∧
      (#F : ℝ) ≤ (1 / 2 - 1 / 18000) * (2 : ℝ) ^ 5 ∧
      ¬ IsThreeAPIntersecting 5 ({∅} : Finset (Finset ↥(Finset.Icc 1 5))) := by
  have hΔ : (threeAPHypergraph 5).maxCodegree 2 ≤ 3 :=
    maxCodegree_threeAPHypergraph_le_three 5
  rcases exists_nontrivial_isThreeAPIntersecting_witness (n := 5) (by decide) with
    ⟨e, he_mem, _, hF_int, hF_card, hnot_empty⟩
  exact ⟨hΔ, ⟨e, he_mem⟩, _, hF_int, by simpa using hF_card,
    (isThreeAPIntersecting_iff.mp hF_int).card_le_codegreeIntersectingConst hΔ,
    hF_int.card_le, hnot_empty⟩

/-- Every `IsThreeAPIntersectingIcc n` family `F : Finset (Finset ℕ)` has cardinality at
most `(1 / 2 - 1 / 18000) * 2 ^ n`. -/
theorem IsThreeAPIntersectingIcc.card_le {n : ℕ}
    {F : Finset (Finset ℕ)} (hF : IsThreeAPIntersectingIcc n F) :
    (#F : ℝ) ≤ (1 / 2 - 1 / 18000) * (2 : ℝ) ^ n := by
  rcases hF.exists_isThreeAPIntersecting with ⟨F', hF', hcard⟩
  rw [← hcard]
  exact hF'.card_le

/-- **3AP-intersecting family bound on `Finset.Icc 1 n`**: there exists an absolute constant
`c > 0` such that for every `n : ℕ` and every `F : Finset (Finset ℕ)` satisfying
`IsThreeAPIntersectingIcc n F`, `#F ≤ (1 / 2 - c) * 2 ^ n`. -/
theorem exists_pos_const_card_isThreeAPIntersectingIcc_le :
    ∃ c > (0 : ℝ), ∀ (n : ℕ) (F : Finset (Finset ℕ)),
      IsThreeAPIntersectingIcc n F → (#F : ℝ) ≤ (1 / 2 - c) * (2 : ℝ) ^ n :=
  ⟨1 / 18000, by norm_num, fun _ _ hF ↦ hF.card_le⟩

end ThreeAPMainCorollary

/-! ### Clique-majority sharpness construction -/

section CliqueMajoritySharpness

/-- The `3`-uniform hypergraph on `Fin m ⊕ Fin s` obtained from a complete `3`-graph on the
`Fin m` summand by adding `s` isolated vertices in `Fin s`. -/
def cliqueWithIsolatedThreeGraph (m s : ℕ) : UniformHypergraph 3 (Fin m ⊕ Fin s) where
  edges := (((Finset.univ : Finset (Fin m)).map Function.Embedding.inl :
    Finset (Fin m ⊕ Fin s)).powersetCard 3)
  edge_card _ he := (mem_powersetCard.mp he).2

/-- Definitional unfolding of `cliqueWithIsolatedThreeGraph`. -/
lemma cliqueWithIsolatedThreeGraph_def (m s : ℕ) :
    cliqueWithIsolatedThreeGraph m s =
      ⟨(((Finset.univ : Finset (Fin m)).map Function.Embedding.inl :
          Finset (Fin m ⊕ Fin s)).powersetCard 3),
        fun _ he ↦ (mem_powersetCard.mp he).2⟩ := by
  rfl

/-- Hyperedge finset of `cliqueWithIsolatedThreeGraph m s`. -/
lemma edges_cliqueWithIsolatedThreeGraph (m s : ℕ) :
    (cliqueWithIsolatedThreeGraph m s).edges =
      (((Finset.univ : Finset (Fin m)).map Function.Embedding.inl :
        Finset (Fin m ⊕ Fin s)).powersetCard 3) := by
  rfl

@[simp, grind =]
lemma mem_cliqueWithIsolatedThreeGraph_edges_iff {m s : ℕ}
    {e : Finset (Fin m ⊕ Fin s)} :
    e ∈ (cliqueWithIsolatedThreeGraph m s).edges ↔
      e ⊆ (Finset.univ : Finset (Fin m)).map Function.Embedding.inl ∧ #e = 3 :=
  mem_powersetCard

/-- The **clique-majority family** on `Fin (2 * k + 1) ⊕ Fin s`, consisting of all subsets `A`
that contain at least `k + 2 = ((2 * k + 1) + 3) / 2` vertices of the `Fin (2 * k + 1)` clique. -/
def cliqueMajorityFamily (k s : ℕ) : Finset (Finset (Fin (2 * k + 1) ⊕ Fin s)) :=
  Finset.univ.filter fun A ↦
    k + 2 ≤ #(A ∩ (Finset.univ : Finset (Fin (2 * k + 1))).map Function.Embedding.inl)

/-- Definitional unfolding of `cliqueMajorityFamily`. -/
lemma cliqueMajorityFamily_def (k s : ℕ) :
    cliqueMajorityFamily k s =
      Finset.univ.filter fun A ↦
        k + 2 ≤ #(A ∩ (Finset.univ : Finset (Fin (2 * k + 1))).map Function.Embedding.inl) := by
  rfl

@[simp, grind =]
lemma mem_cliqueMajorityFamily_iff {k s : ℕ}
    {A : Finset (Fin (2 * k + 1) ⊕ Fin s)} :
    A ∈ cliqueMajorityFamily k s ↔
      k + 2 ≤ #(A ∩ (Finset.univ : Finset (Fin (2 * k + 1))).map Function.Embedding.inl) := by
  rw [cliqueMajorityFamily_def, mem_filter]
  exact and_iff_right (mem_univ A)

/-- For `1 ≤ k`, `cliqueMajorityFamily k s` is nonempty (it contains `Finset.univ`). -/
theorem cliqueMajorityFamily_nonempty {k s : ℕ} (hk : 1 ≤ k) :
    (cliqueMajorityFamily k s).Nonempty := by
  refine ⟨Finset.univ, mem_cliqueMajorityFamily_iff.mpr ?_⟩
  rw [univ_inter, card_map, card_univ, Fintype.card_fin]
  omega

/-- Every clique-majority family `cliqueMajorityFamily k s` is
`(cliqueWithIsolatedThreeGraph (2 * k + 1) s)`-intersecting: any two members meet the
`(2 * k + 1)`-vertex clique in at least `k + 2` vertices each, hence share at least
`(k + 2) + (k + 2) - (2 * k + 1) = 3` clique vertices. -/
theorem isIntersectingFamily_cliqueMajorityFamily (k s : ℕ) :
    IsIntersectingFamily (cliqueWithIsolatedThreeGraph (2 * k + 1) s)
      (cliqueMajorityFamily k s) := by
  rw [isIntersectingFamily_iff]
  intro A hA B hB
  let C : Finset (Fin (2 * k + 1) ⊕ Fin s) :=
    (Finset.univ : Finset (Fin (2 * k + 1))).map Function.Embedding.inl
  have hC_card : #C = 2 * k + 1 := by
    dsimp [C]
    rw [card_map, card_univ, Fintype.card_fin]
  have hAC : k + 2 ≤ #(A ∩ C) := mem_cliqueMajorityFamily_iff.mp hA
  have hBC : k + 2 ≤ #(B ∩ C) := mem_cliqueMajorityFamily_iff.mp hB
  have hunion_le : #((A ∩ C) ∪ (B ∩ C)) ≤ 2 * k + 1 :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans_eq hC_card
  have hci := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hinter_ge3 : 3 ≤ #((A ∩ C) ∩ (B ∩ C)) := by omega
  rcases exists_subset_card_eq hinter_ge3 with ⟨e, he_sub, he_card⟩
  refine ⟨e, mem_cliqueWithIsolatedThreeGraph_edges_iff.mpr ⟨?_, he_card⟩, ?_⟩
  · exact he_sub.trans (inter_subset_left.trans inter_subset_right)
  · exact he_sub.trans
      (subset_inter (inter_subset_left.trans inter_subset_left)
        (inter_subset_right.trans inter_subset_left))

private lemma card_filter_clique_ge_add_choose (k : ℕ) :
    #((Finset.univ : Finset (Finset (Fin (2 * k + 1)))).filter (fun A₁ ↦ k + 2 ≤ #A₁)) +
      (2 * k + 1).choose (k + 1) = 2 ^ (2 * k) := by
  let upper : Finset (Finset (Fin (2 * k + 1))) :=
    Finset.univ.filter fun A₁ ↦ k + 1 ≤ #A₁
  let lower : Finset (Finset (Fin (2 * k + 1))) :=
    Finset.univ.filter fun A₁ ↦ #A₁ ≤ k
  have hdisj_ul : Disjoint upper lower := by
    rw [Finset.disjoint_left]
    intro A₁ h₁ h₂
    have := (mem_filter.mp h₁).2
    have := (mem_filter.mp h₂).2
    omega
  have hunion_ul : upper ∪ lower = Finset.univ := by
    ext A₁
    simp only [mem_union, upper, lower, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hcard_ul : #upper = #lower := by
    refine card_bij (fun A₁ _ ↦ Finset.univ \ A₁) ?_ ?_ ?_
    · intro A₁ hA₁
      have hge := (mem_filter.mp hA₁).2
      rw [mem_filter, card_sdiff_of_subset (subset_univ A₁), card_univ, Fintype.card_fin]
      exact ⟨mem_univ _, by omega⟩
    · intro A₁ _ A₂ _ hEq
      rw [← Finset.sdiff_sdiff_eq_self (subset_univ A₁),
        ← Finset.sdiff_sdiff_eq_self (subset_univ A₂), hEq]
    · intro B₁ hB₁
      have hle := (mem_filter.mp hB₁).2
      have hB_max : #B₁ ≤ 2 * k + 1 := by
        simpa [Fintype.card_fin] using card_le_univ B₁
      refine ⟨Finset.univ \ B₁, ?_, Finset.sdiff_sdiff_eq_self (subset_univ B₁)⟩
      rw [mem_filter, card_sdiff_of_subset (subset_univ B₁), card_univ, Fintype.card_fin]
      exact ⟨mem_univ _, by omega⟩
  have hupper_card : #upper = 2 ^ (2 * k) := by
    have hsum : #upper + #lower = 2 ^ (2 * k + 1) := by
      rw [← card_union_of_disjoint hdisj_ul, hunion_ul, card_univ, Fintype.card_finset,
        Fintype.card_fin]
    rw [← hcard_ul, pow_succ] at hsum
    omega
  let strict : Finset (Finset (Fin (2 * k + 1))) :=
    Finset.univ.filter fun A₁ ↦ k + 2 ≤ #A₁
  let mid : Finset (Finset (Fin (2 * k + 1))) :=
    (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard (k + 1)
  have hdisj_sm : Disjoint strict mid := by
    rw [Finset.disjoint_left]
    intro A₁ h₁ h₂
    have := (mem_filter.mp h₁).2
    have := (mem_powersetCard.mp h₂).2
    omega
  have hunion_sm : strict ∪ mid = upper := by
    ext A₁
    simp only [mem_union, strict, mid, upper, mem_filter, mem_powersetCard, mem_univ, subset_univ,
      true_and]
    omega
  have hmid_card : #mid = (2 * k + 1).choose (k + 1) := by
    dsimp [mid]
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  calc #strict + (2 * k + 1).choose (k + 1)
      = #strict + #mid := by rw [hmid_card]
    _ = #(strict ∪ mid) := (card_union_of_disjoint hdisj_sm).symm
    _ = #upper := by rw [hunion_sm]
    _ = 2 ^ (2 * k) := hupper_card

/-- Exact cardinality of `cliqueMajorityFamily k s`:
`#(cliqueMajorityFamily k s) = (2 ^ (2 * k) - (2 * k + 1).choose (k + 1)) * 2 ^ s`. -/
theorem card_cliqueMajorityFamily (k s : ℕ) :
    #(cliqueMajorityFamily k s) = (2 ^ (2 * k) - (2 * k + 1).choose (k + 1)) * 2 ^ s := by
  let strict : Finset (Finset (Fin (2 * k + 1))) :=
    Finset.univ.filter fun A₁ ↦ k + 2 ≤ #A₁
  let C : Finset (Fin (2 * k + 1) ⊕ Fin s) :=
    (Finset.univ : Finset (Fin (2 * k + 1))).map Function.Embedding.inl
  have hbij :
      #(cliqueMajorityFamily k s) =
        #(strict ×ˢ (Finset.univ : Finset (Finset (Fin s)))) := by
    refine card_bij
      (fun A _ ↦
        (Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ Sum.inl i ∈ A),
          Finset.univ.filter (fun j : Fin s ↦ Sum.inr j ∈ A)))
      ?_ ?_ ?_
    · intro A hA
      have hmap_eq :
          (Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ Sum.inl i ∈ A)).map
            Function.Embedding.inl = A ∩ C := by
        ext x
        cases x with
        | inl i => simp [C]
        | inr j => simp [C]
      have hcard_eq :
          #(Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ Sum.inl i ∈ A)) = #(A ∩ C) := by
        rw [← hmap_eq, card_map]
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hcard_eq ▸ mem_cliqueMajorityFamily_iff.mp hA⟩, mem_univ _⟩
    · intro A₁ _ A₂ _ hEq
      have hEq1 := congrArg Prod.fst hEq
      have hEq2 := congrArg Prod.snd hEq
      ext x
      cases x with
      | inl i =>
        have hi := Finset.ext_iff.mp hEq1 i
        simpa using hi
      | inr j =>
        have hj := Finset.ext_iff.mp hEq2 j
        simpa using hj
    · rintro ⟨B₁, B₂⟩ hB
      let A : Finset (Fin (2 * k + 1) ⊕ Fin s) :=
        B₁.map Function.Embedding.inl ∪ B₂.map Function.Embedding.inr
      have hAC : A ∩ C = B₁.map Function.Embedding.inl := by
        ext x
        cases x with
        | inl i => simp [A, C]
        | inr j => simp [A, C]
      refine ⟨A, ?_, ?_⟩
      · rw [mem_cliqueMajorityFamily_iff]
        change k + 2 ≤ #(A ∩ C)
        rw [hAC, card_map]
        exact (mem_filter.mp (mem_product.mp hB).1).2
      · ext x <;> simp [A]
  have hstrict : #strict = 2 ^ (2 * k) - (2 * k + 1).choose (k + 1) := by
    have h := card_filter_clique_ge_add_choose k
    dsimp [strict]
    omega
  rw [hbij, card_product, hstrict, card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Exact uniform density of `cliqueMajorityFamily k s`:
`#(cliqueMajorityFamily k s) / 2 ^ (2 * k + 1 + s)` equals
`1 / 2 - (2 * k + 1).choose (k + 1) / 2 ^ (2 * k + 1)`. -/
theorem density_cliqueMajorityFamily (k s : ℕ) :
    (#(cliqueMajorityFamily k s) : ℝ) /
        (2 : ℝ) ^ Fintype.card (Fin (2 * k + 1) ⊕ Fin s) =
      1 / 2 - ((2 * k + 1).choose (k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) := by
  have hadd := card_filter_clique_ge_add_choose k
  have hle : (2 * k + 1).choose (k + 1) ≤ 2 ^ (2 * k) := by omega
  rw [card_cliqueMajorityFamily, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pow_add]
  push_cast [hle]
  have hpow_s : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hpow_k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hpow_s, hpow_k]

private lemma centralBinom_sq_mul_le (k : ℕ) :
    (((2 * k).choose k : ℝ) ^ 2) * (2 * (k : ℝ) + 1) ≤ (4 : ℝ) ^ (2 * k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsucc_mul : (2 * k + 1) * (2 * k).choose k = (2 * k + 1).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq (2 * k) k
    have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1), hsub]
    have hpascal : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
      have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h1, Nat.choose_succ_succ', hsymm, ← two_mul]
    have hstep_nat :
        (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      rw [hpascal, mul_assoc, ← hsucc_mul, ← mul_assoc]
    have hstep :
        ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      exact_mod_cast hstep_nat
    have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hk1_pos
    have hprod_le : (2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1) + 1) ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
      nlinarith
    have hcast_k1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [hcast_k1]
    calc (((2 * (k + 1)).choose (k + 1) : ℝ) ^ 2) * (2 * ((k : ℝ) + 1) + 1) * ((k : ℝ) + 1) ^ 2
        = (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) ^ 2 *
            (2 * ((k : ℝ) + 1) + 1) := by ring
      _ = 4 * ((2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1) + 1)) *
            ((((2 * k).choose k : ℝ) ^ 2) * (2 * (k : ℝ) + 1)) := by
          rw [hstep]
          ring
      _ ≤ 4 * ((2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1) + 1)) * (4 : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ 4 * (4 * ((k : ℝ) + 1) ^ 2) * (4 : ℝ) ^ (2 * k) := by
          gcongr
      _ = (4 : ℝ) ^ (2 * (k + 1)) * ((k : ℝ) + 1) ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
          ring

/-- Upper bound `((2 * k + 1).choose (k + 1) : ℝ) / 2 ^ (2 * k + 1) ≤ 1 / √(2 * k + 1)` on the
density deficit of `cliqueMajorityFamily k s`. -/
theorem choose_succ_div_two_pow_le_one_div_sqrt (k : ℕ) :
    ((2 * k + 1).choose (k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) ≤
      1 / Real.sqrt (2 * k + 1 : ℝ) := by
  have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1), hsub]
  have hpascal : ((2 * (k + 1)).choose (k + 1) : ℝ) = 2 * ((2 * k + 1).choose (k + 1) : ℝ) := by
    have hnat : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
      have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h1, Nat.choose_succ_succ', hsymm, ← two_mul]
    exact_mod_cast hnat
  have hc := centralBinom_sq_mul_le (k + 1)
  rw [hpascal, Nat.cast_add, Nat.cast_one] at hc
  let r : ℝ := ((2 * k + 1).choose (k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1)
  have hr₀ : 0 ≤ r := by positivity
  have hpow4 : (4 : ℝ) ^ (2 * (k + 1)) = 4 * ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_mul, show 2 * (2 * (k + 1)) = 2 + 2 * (2 * k + 1) by ring, pow_add, pow_mul']
  have hr_sq_mul : r ^ 2 * (2 * (k : ℝ) + 1) ≤ 1 := by
    have hpos_pow : (0 : ℝ) < 4 * ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by positivity
    have hr_sq_succ : r ^ 2 * (2 * ((k : ℝ) + 1) + 1) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hpos_pow
      calc r ^ 2 * (2 * ((k : ℝ) + 1) + 1) * (4 * ((2 : ℝ) ^ (2 * k + 1)) ^ 2)
          = (2 * ((2 * k + 1).choose (k + 1) : ℝ)) ^ 2 * (2 * ((k : ℝ) + 1) + 1) := by
            dsimp [r]
            field_simp
            ring
        _ ≤ (4 : ℝ) ^ (2 * (k + 1)) := hc
        _ = 1 * (4 * ((2 : ℝ) ^ (2 * k + 1)) ^ 2) := by rw [one_mul, hpow4]
    have hle_k : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) + 1 := by linarith
    exact (mul_le_mul_of_nonneg_left hle_k (sq_nonneg r)).trans hr_sq_succ
  have hsqrt_pos : 0 < Real.sqrt (2 * k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : (r * Real.sqrt (2 * k + 1 : ℝ)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    exact hr_sq_mul
  have hmul_nonneg : 0 ≤ r * Real.sqrt (2 * k + 1 : ℝ) := mul_nonneg hr₀ hsqrt_pos.le
  simpa [abs_of_nonneg hmul_nonneg] using sq_le_sq.mp hsq

/-- **Asymptotic `1 / 2 - o_k(1)` density of the clique-majority family**: for any sequence
`s : ℕ → ℕ` of isolated-vertex counts, the uniform density of `cliqueMajorityFamily k (s k)` in
`Fin (2 * k + 1) ⊕ Fin (s k)` converges to `1 / 2` as `k → ∞`. -/
theorem tendsto_density_cliqueMajorityFamily (s : ℕ → ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (#(cliqueMajorityFamily k (s k)) : ℝ) /
          (2 : ℝ) ^ Fintype.card (Fin (2 * k + 1) ⊕ Fin (s k)))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [density_cliqueMajorityFamily, Real.dist_eq]
  let err : ℝ := ((2 * k + 1).choose (k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1)
  have herr₀ : 0 ≤ err := by positivity
  have habs : |(1 / 2 : ℝ) - err - 1 / 2| = err := by
    rw [show (1 / 2 : ℝ) - err - 1 / 2 = -err by ring, abs_neg, abs_of_nonneg herr₀]
  rw [habs]
  have herr_le := choose_succ_div_two_pow_le_one_div_sqrt k
  have h2k1_gt : 1 / ε ^ 2 < (2 * k + 1 : ℝ) := by
    have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have hsqrt_gt : 1 / ε < Real.sqrt (2 * k + 1 : ℝ) := by
    rw [div_lt_iff₀ hε]
    have h1 : (1 : ℝ) < (2 * k + 1 : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h2k1_gt
    have hsq_lt : (1 : ℝ) ^ 2 < (Real.sqrt (2 * k + 1 : ℝ) * ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hinv_lt : 1 / Real.sqrt (2 * k + 1 : ℝ) < ε := by
    have hsqrt_pos : 0 < Real.sqrt (2 * k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_iff₀ hsqrt_pos]
    have hmul : 1 < Real.sqrt (2 * k + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp hsqrt_gt
    linarith
  exact lt_of_le_of_lt herr_le hinv_lt

/-- For every `c > 0`, there exist `m : ℕ`, a `3`-uniform hypergraph `H` on `Fin m`, and an
`H`-intersecting family `F` of subsets of `Fin m` with `(1 / 2 - c) * 2 ^ m < #F`. -/
theorem exists_card_isIntersectingFamily_gt_half_sub {c : ℝ} (hc : 0 < c) :
    ∃ (m : ℕ) (H : UniformHypergraph 3 (Fin m)) (F : Finset (Finset (Fin m))),
      IsIntersectingFamily H F ∧ (1 / 2 - c) * (2 : ℝ) ^ m < (#F : ℝ) := by
  have htend := tendsto_density_cliqueMajorityFamily (fun _ ↦ 0)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨k, hk⟩ := htend c hc
  have hdist := hk k le_rfl
  rw [Real.dist_eq] at hdist
  have hdens_gt :
      1 / 2 - c <
        (#(cliqueMajorityFamily k 0) : ℝ) /
          (2 : ℝ) ^ Fintype.card (Fin (2 * k + 1) ⊕ Fin 0) :=
    by linarith [(abs_lt.mp hdist).1]
  let m : ℕ := 2 * k + 1
  let H : UniformHypergraph 3 (Fin m) := complete 3 (Fin m)
  let F : Finset (Finset (Fin m)) := Finset.univ.filter fun A ↦ k + 2 ≤ #A
  have hF_int : IsIntersectingFamily H F := by
    rw [isIntersectingFamily_iff]
    intro A hA B hB
    have hA_ge : k + 2 ≤ #A := (mem_filter.mp hA).2
    have hB_ge : k + 2 ≤ #B := (mem_filter.mp hB).2
    have hunion_le : #(A ∪ B) ≤ 2 * k + 1 := by
      simpa [m, Fintype.card_fin] using card_le_univ (A ∪ B)
    have hci := card_union_add_card_inter A B
    have hinter_ge3 : 3 ≤ #(A ∩ B) := by omega
    rcases exists_subset_card_eq hinter_ge3 with ⟨e, he_sub, he_card⟩
    exact ⟨e, mem_edges_complete.mpr he_card, he_sub⟩
  have hF_card : #F = #(cliqueMajorityFamily k 0) := by
    have h1 := card_filter_clique_ge_add_choose k
    have h2 := card_cliqueMajorityFamily k 0
    dsimp [F, m]
    omega
  have hcard_sum : Fintype.card (Fin (2 * k + 1) ⊕ Fin 0) = m := by
    simp [m]
  rw [← hF_card, hcard_sum, lt_div_iff₀ (by positivity)] at hdens_gt
  exact ⟨m, H, F, hF_int, hdens_gt⟩

/-- **Sharpness of the bounded-codegree hypothesis**: there is no constant `c > 0` such that
`#F ≤ (1 / 2 - c) * 2 ^ m` holds for all `m : ℕ`, all `3`-uniform hypergraphs `H` on `Fin m`, and
all `H`-intersecting families `F`. -/
theorem not_exists_pos_const_card_isIntersectingFamily_le_without_codegree :
    ¬ ∃ c > (0 : ℝ), ∀ (m : ℕ) (H : UniformHypergraph 3 (Fin m))
      (F : Finset (Finset (Fin m))), IsIntersectingFamily H F →
        (#F : ℝ) ≤ (1 / 2 - c) * (2 : ℝ) ^ m := by
  rintro ⟨c, hc, hbound⟩
  rcases exists_card_isIntersectingFamily_gt_half_sub hc with ⟨m, H, F, hF, hgt⟩
  exact (hbound m H F hF).not_gt hgt

end CliqueMajoritySharpness

end Papers.arxiv_2609_18870
