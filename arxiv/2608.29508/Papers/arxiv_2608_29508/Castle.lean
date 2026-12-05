module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29508.CastleCore
public import Papers.arxiv_2608_29508.Coverage
public import Papers.arxiv_2608_29508.Postcanonical
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Castle Global Staircase, Postcanonical Density, and Asymptotic Coverage

Formalization of Corollaries 7.6–7.8 of `arXiv:2608.29508v1` (Sections 7.3–7.4), together with
concrete instantiations of the postcanonical density and full GHW-diagram coverage theorems on
the Hermitian Castle curve `y ^ 2 - y = x ^ 3` over `GF(4)`.

## Main declarations

* `Papers.arxiv_2608_29508.castleStaircaseOffset`: the minimal residue offset
  `w_0(a) = (-a) mod λ_1 = (λ_1 - a % λ_1) % λ_1`.
* `Papers.arxiv_2608_29508.castle_add_staircaseOffset_mem_fullLevelSet`,
  `castle_global_staircase`: Corollary 7.6, showing `a_j + w_0(a_j) ∈ Φ_X` and deriving the exact
  postcanonical staircase of length `min (g - 1) (γ - 2) - w_0(a_j) + 1` whenever
  `w_0(a_j) ≤ min (g - 1) (γ - 2)`.
* `Papers.arxiv_2608_29508.castle_postcanonical_coverage`,
  `Papers.arxiv_2608_29508.castle_postcanonical_coverage_gt_half`: Corollary 7.7.
* `castle_asymptotic_coverage`: Corollary 7.8, proving `ρ_pc(C_i) → 1` along any sequence of Castle
  triples with `n_i = q_i λ_1^{(i)} → ∞` and `g_i / n_i → 0`.
* `Papers.arxiv_2608_29508.hermitianGF4_headline_coverage`: concrete instantiation of both
  `1 / 2 < ρ_pc` and `1 / 2 < Cov_full` (`Cov_full = 5 / 6`) on the Hermitian Castle triple over
  `GaloisField 2 2`.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Sections 7.3–7.4):
  `\label{cor:castle-global-staircase}`,
  `\label{cor:asymptotic-coverage}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry FunctionField InformationTheory Filter

/-! ### 1. Castle global postcanonical staircase (Corollary 7.6) -/

section CastleStaircase

/-- The minimal nonnegative offset `w_0(a) = (-a) mod λ_1 = (λ_1 - a % λ_1) % λ_1` lifting `a`
to a multiple of the first positive nongap `λ_1`. -/
noncomputable def castleStaircaseOffset (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (a : ℕ) : ℕ :=
  (Q.weierstrassNongap 1 - a % Q.weierstrassNongap 1) % Q.weierstrassNongap 1

/-- Definitional formula for `castleStaircaseOffset`. -/
theorem castleStaircaseOffset_def (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (a : ℕ) :
    castleStaircaseOffset k F Q a =
      (Q.weierstrassNongap 1 - a % Q.weierstrassNongap 1) % Q.weierstrassNongap 1 := rfl

/-- When `1 ≤ λ_1`, `castleStaircaseOffset k F Q a < λ_1`. -/
theorem castleStaircaseOffset_lt {k F : Type*} [Field k] [Field F] [Algebra k F]
    {Q : Place k F} (h1 : 1 ≤ Q.weierstrassNongap 1) (a : ℕ) :
    castleStaircaseOffset k F Q a < Q.weierstrassNongap 1 :=
  Nat.mod_lt _ h1

/-- When `1 ≤ λ_1`, `λ_1` divides `a + castleStaircaseOffset k F Q a`. -/
theorem dvd_add_castleStaircaseOffset {k F : Type*} [Field k] [Field F] [Algebra k F]
    {Q : Place k F} (h1 : 1 ≤ Q.weierstrassNongap 1) (a : ℕ) :
    Q.weierstrassNongap 1 ∣ a + castleStaircaseOffset k F Q a := by
  rw [castleStaircaseOffset_def]
  set m := Q.weierstrassNongap 1
  rcases Nat.eq_zero_or_pos (a % m) with hrem0 | hrem_pos
  · simp only [hrem0, tsub_zero, Nat.mod_self, add_zero]
    exact Nat.dvd_of_mod_eq_zero hrem0
  · have hlt : a % m < m := Nat.mod_lt a h1
    rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨a / m + 1, ?_⟩
    have hdiv := Nat.div_add_mod a m
    have h1' : a + (m - a % m) = m * (a / m) + m := by omega
    rw [h1', mul_add, mul_one]

private lemma add_castleStaircaseOffset_le_mul {q m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ q * m) :
    a + (m - a % m) % m ≤ q * m := by
  rcases Nat.eq_zero_or_pos (a % m) with hrem0 | hrem_pos
  · simp [hrem0, ha]
  · have hlt : a % m < m := Nat.mod_lt a hm
    rw [Nat.mod_eq_of_lt (by omega)]
    have hdiv := Nat.div_add_mod a m
    have hq_gt : a / m < q := by
      by_contra hge; push Not at hge
      have hmul : q * m ≤ m * (a / m) := by rw [mul_comm m]; exact Nat.mul_le_mul_right m hge
      omega
    have hle1 : (a / m + 1) * m ≤ q * m := Nat.mul_le_mul_right m hq_gt
    have hsum : a + (m - a % m) = (a / m + 1) * m := by
      have h1' : a + (m - a % m) = m * (a / m) + m := by omega
      rw [h1']
      ring
    exact hsum ▸ hle1

/-- **Castle universal packing lift**: for any Castle triple and postcanonical row `2 g ≤ λ_j < n`,
putting `a = a_j`, the lifted multiple `a + w_0(a)` belongs to `Φ_X` (and lies in `{λ_1, 2 λ_1,
..., (q - 1) λ_1}` whenever `a + w_0(a) < n`, in particular whenever `w_0(a) ≤ g - 1`). -/
theorem castle_add_staircaseOffset_mem_fullLevelSet {k F ι : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hC : IsCastleTriple k F Q P) {j : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) (hj : Q.weierstrassNongap j < Fintype.card ι) :
    postcanonicalParam k F Q j +
        castleStaircaseOffset k F Q (postcanonicalParam k F Q j) ∈
      fullLevelSet hC.isFunctionField Q P := by
  set a := postcanonicalParam k F Q j
  set m := Q.weierstrassNongap 1
  have hm1 : 1 ≤ m := hC.isCastleCurve.one_le_weierstrassNongap_one
  have hg1 : 1 ≤ genus k F := hC.one_le_genus
  have ha_le : a ≤ Fintype.card k * m := by
    dsimp only [a, m]
    rw [← hC.card_eq, postcanonicalParam_eq_sub_two_mul_genus_add_two hj_ge]; omega
  obtain ⟨t, ht_eq⟩ := dvd_add_castleStaircaseOffset hm1 a
  have ht_le : t ≤ Fintype.card k := by
    have hle := add_castleStaircaseOffset_le_mul hm1 ha_le
    rw [← castleStaircaseOffset_def, ht_eq, mul_comm m t] at hle
    exact Nat.le_of_mul_le_mul_right hle hm1
  rw [ht_eq, mul_comm]
  exact hC.mul_weierstrassNongap_one_mem_fullLevelSet ht_le

/-- **Castle global postcanonical staircase**: for a Castle
triple and `2 g ≤ λ_j < n`, putting `a = a_j` and `w_0 = w_0(a)`, one has `a + w_0 ∈ Φ_X`, and
whenever `w_0 ≤ min (g - 1) (γ - 2)`, every `w` with `w_0 ≤ w ≤ min (g - 1) (γ - 2)` satisfies
`M_{j, g - w} = a + w` and `d_{g - w}(C_j) = q λ_1 - λ_j + 2 g - 2 - w` (an exact staircase of
length `min (g - 1) (γ - 2) - w_0 + 1`). -/
theorem castle_global_staircase {k F ι : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    [Fintype ι] {Q : Place k F} {P : ι → Place k F} (hC : IsCastleTriple k F Q P) {j w : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) (hj : Q.weierstrassNongap j < Fintype.card ι)
    (hw_lo : castleStaircaseOffset k F Q (postcanonicalParam k F Q j) ≤ w)
    (hw_hi : w ≤ min (genus k F - 1) (gonality k F - 2)) :
    zeroRowEntry Q P hC.degree_eval hC.ne_point j (genus k F - w) =
        postcanonicalParam k F Q j + w ∧
      generalizedHammingWeight (nongapCode Q P hC.degree_eval hC.ne_point j) (genus k F - w) =
        Fintype.card k * Q.weierstrassNongap 1 - Q.weierstrassNongap j +
          2 * genus k F - 2 - w := by
  have hAJ := hC.isAJGorenstein
  have hg1 : 1 ≤ genus k F := hC.one_le_genus
  have hb_mem : postcanonicalParam k F Q j +
      castleStaircaseOffset k F Q (postcanonicalParam k F Q j) ∈
      fullLevelSet hAJ.isFunctionField Q P :=
    castle_add_staircaseOffset_mem_fullLevelSet hC hj_ge hj
  have ha_eq := postcanonicalParam_eq_sub_two_mul_genus_add_two hj_ge
  have hw_g : w ≤ genus k F - 1 := hw_hi.trans (Nat.min_le_left _ _)
  have hw_card : postcanonicalParam k F Q j + w ≤ Fintype.card ι - 1 := by omega
  have hstair := global_postcanonical_staircase hAJ hj_ge hj hb_mem
    (Nat.le_add_right _ _) (by omega) hw_hi hw_card
  rwa [hC.card_eq] at hstair

end CastleStaircase

/-! ### 2. Postcanonical density and asymptotic coverage for Castle curves (Corollaries 7.7–7.8) -/

section CastleCoverage

/-- **Castle postcanonical density bound**: for a Castle triple
with `2 g < q λ_1`, the postcanonical adaptive density satisfies
`((q λ_1 - 2 g) (q λ_1 - 2 g + 1)) / ((q λ_1 - g) (q λ_1 - g + 1)) ≤ ρ_pc ≤ 1`. -/
theorem castle_postcanonical_coverage {k F ι : Type*} [Field k] [Fintype k] [Field F]
    [Algebra k F] [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hC : IsCastleTriple k F Q P) (hn : 2 * genus k F < Fintype.card k * Q.weierstrassNongap 1) :
    ((((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - 2 * (genus k F : ℝ)) *
          (((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - 2 * (genus k F : ℝ) + 1)) /
        ((((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - (genus k F : ℝ)) *
          (((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - (genus k F : ℝ) + 1)) ≤
      postcanonicalDensity k F Q (Fintype.card ι) ∧
      postcanonicalDensity k F Q (Fintype.card ι) ≤ 1 := by
  rw [hC.card_eq]
  exact postcanonicalDensity_ge hC.isFunctionField hC.degree_point hn

/-- **Castle half-density sufficiency**: whenever `5 g < q λ_1`,
both the Castle density lower bound and `ρ_pc` strictly exceed `1 / 2`. -/
theorem castle_postcanonical_coverage_gt_half {k F ι : Type*} [Field k] [Fintype k] [Field F]
    [Algebra k F] [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hC : IsCastleTriple k F Q P) (hn : 5 * genus k F < Fintype.card k * Q.weierstrassNongap 1) :
    (1 : ℝ) / 2 <
        ((((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - 2 * (genus k F : ℝ)) *
            (((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - 2 * (genus k F : ℝ) + 1)) /
          ((((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - (genus k F : ℝ)) *
            (((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - (genus k F : ℝ) + 1)) ∧
      (1 : ℝ) / 2 < postcanonicalDensity k F Q (Fintype.card ι) := by
  have hn2 : 2 * genus k F < Fintype.card k * Q.weierstrassNongap 1 := by omega
  have hbd := (castle_postcanonical_coverage hC hn2).1
  have hrt := postcanonical_half_coverage_root_lt_five_mul hC.one_le_genus
  have h5 : 5 * (genus k F : ℝ) < ((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) := by
    exact_mod_cast hn
  have hlo : (1 : ℝ) / 2 <
      ((((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - 2 * (genus k F : ℝ)) *
          (((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - 2 * (genus k F : ℝ) + 1)) /
        ((((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - (genus k F : ℝ)) *
          (((Fintype.card k * Q.weierstrassNongap 1 : ℕ) : ℝ) - (genus k F : ℝ) + 1)) :=
    (postcanonical_lower_bound_gt_half_iff hn2).mpr (by linarith)
  exact ⟨hlo, lt_of_lt_of_le hlo hbd⟩

/-- **Asymptotic postcanonical coverage for Castle curves**:
for any sequence `(k_i, F_i, Q_i, P_i)` of Castle triples with
`n_i = |k_i| * λ_1(Q_i) → ∞` and `g_i / n_i → 0`, the postcanonical density
`ρ_pc(k_i, F_i, Q_i, |ι_i|)` converges to `1` as `i → ∞`. -/
theorem castle_asymptotic_coverage {k : ℕ → Type*} {F : ℕ → Type*} {ι : ℕ → Type*}
    [∀ i, Field (k i)] [∀ i, Fintype (k i)] [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)]
    [∀ i, Fintype (ι i)] {Q : ∀ i, Place (k i) (F i)} {P : ∀ i, ι i → Place (k i) (F i)}
    (hC : ∀ i, IsCastleTriple (k i) (F i) (Q i) (P i))
    (hn_top : Tendsto (fun i ↦ Fintype.card (k i) * (Q i).weierstrassNongap 1) atTop atTop)
    (hgn_zero : Tendsto (fun i ↦ (genus (k i) (F i) : ℝ) /
      ((Fintype.card (k i) * (Q i).weierstrassNongap 1 : ℕ) : ℝ)) atTop (nhds 0)) :
    Tendsto (fun i ↦ postcanonicalDensity (k i) (F i) (Q i) (Fintype.card (ι i)))
      atTop (nhds 1) := by
  let n : ℕ → ℕ := fun i ↦ Fintype.card (k i) * (Q i).weierstrassNongap 1
  let g : ℕ → ℕ := fun i ↦ genus (k i) (F i)
  let r : ℕ → ℝ := fun i ↦ (g i : ℝ) / (n i : ℝ)
  let invN : ℕ → ℝ := fun i ↦ 1 / (n i : ℝ)
  have hinv_zero : Tendsto invN atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hn_top
  let φ : ℕ → ℝ := fun i ↦
    ((1 - 2 * r i) * (1 - 2 * r i + invN i)) / ((1 - r i) * (1 - r i + invN i))
  have hnum : Tendsto (fun i ↦ (1 - 2 * r i) * (1 - 2 * r i + invN i)) atTop
      (nhds ((1 - 2 * (0 : ℝ)) * (1 - 2 * (0 : ℝ) + 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hgn_zero)).mul
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hgn_zero)).add hinv_zero)
  have hden : Tendsto (fun i ↦ (1 - r i) * (1 - r i + invN i)) atTop
      (nhds ((1 - (0 : ℝ)) * (1 - (0 : ℝ) + 0))) :=
    (tendsto_const_nhds.sub hgn_zero).mul ((tendsto_const_nhds.sub hgn_zero).add hinv_zero)
  have hφ_one : Tendsto φ atTop (nhds 1) := by
    have hdiv := hnum.div hden (by norm_num)
    norm_num at hdiv
    exact hdiv
  have hev_n : ∀ᶠ i in atTop, 1 ≤ n i := hn_top.eventually_ge_atTop 1
  have hev_r : ∀ᶠ i in atTop, r i < (1 : ℝ) / 4 :=
    hgn_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_2g : ∀ᶠ i in atTop, 2 * g i < n i := by
    filter_upwards [hev_n, hev_r] with i hni hri
    have hn_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr hni
    have hlt_real : (g i : ℝ) < (1 : ℝ) / 4 * (n i : ℝ) := (div_lt_iff₀ hn_pos).mp hri
    have h2g_real : 2 * (g i : ℝ) < (n i : ℝ) := by linarith
    exact_mod_cast h2g_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hφ_one tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_n, hev_2g] with i hni h2gi
    obtain ⟨hlo, _⟩ := castle_postcanonical_coverage (hC i) h2gi
    have hn_ne : ((n i : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hφ_eq : φ i =
        (((n i : ℝ) - 2 * (g i : ℝ)) * ((n i : ℝ) - 2 * (g i : ℝ) + 1)) /
          (((n i : ℝ) - (g i : ℝ)) * ((n i : ℝ) - (g i : ℝ) + 1)) := by
      dsimp only [φ, r, invN]
      field_simp [hn_ne]
    exact hφ_eq ▸ hlo
  · filter_upwards [hev_2g] with i h2gi
    exact (castle_postcanonical_coverage (hC i) h2gi).2

end CastleCoverage

/-! ### 3. Concrete headline coverage verification on `HermitianGF4` -/

section HermitianHeadlineWitness

/-- End-to-end instantiation of the paper's headline postcanonical density and full GHW-diagram
coverage theorems on the Hermitian Castle triple `(HermitianGF4, hermitianInftyGF4,
hermitianEvalPlaceGF4)` over `GaloisField 2 2` (`q = 4`, `g = 1`, `λ_1 = 2`, `n = 8`):
`1 / 2 < ρ_pc` and `Cov_full(E_unif) = 5 / 6 > 1 / 2`. -/
theorem hermitianGF4_headline_coverage :
    (1 : ℝ) / 2 <
        postcanonicalDensity (GaloisField 2 2) HermitianGF4 hermitianInftyGF4
          (Fintype.card (Fin 8)) ∧
      ghwDiagramCoverage hermitianInftyGF4 hermitianEvalPlaceGF4
          isCastleTriple_hermitianGF4.degree_eval isCastleTriple_hermitianGF4.ne_point
          (uniformExactGhwCells hermitianInftyGF4 hermitianEvalPlaceGF4
            isCastleTriple_hermitianGF4.degree_eval isCastleTriple_hermitianGF4.ne_point) =
        (5 : ℝ) / 6 ∧
      (1 : ℝ) / 2 <
        ghwDiagramCoverage hermitianInftyGF4 hermitianEvalPlaceGF4
          isCastleTriple_hermitianGF4.degree_eval isCastleTriple_hermitianGF4.ne_point
          (uniformExactGhwCells hermitianInftyGF4 hermitianEvalPlaceGF4
            isCastleTriple_hermitianGF4.degree_eval isCastleTriple_hermitianGF4.ne_point) := by
  have h5g : 5 * genus (GaloisField 2 2) HermitianGF4 <
      Fintype.card (GaloisField 2 2) * hermitianInftyGF4.weierstrassNongap 1 := by
    rw [genus_hermitianGF4, hermitianGF4_castle_witness.1, weierstrassNongap_one_hermitianInftyGF4]
    decide
  have h2g : 2 * genus (GaloisField 2 2) HermitianGF4 < Fintype.card (Fin 8) := by
    rw [genus_hermitianGF4, Fintype.card_fin]; decide
  have hpc := (castle_postcanonical_coverage_gt_half isCastleTriple_hermitianGF4 h5g).2
  have hcov_eq := ghwDiagramCoverage_uniformExactGhwCells isAJGorenstein_hermitianGF4 h2g
  rw [Fintype.card_fin, genus_hermitianGF4] at hcov_eq
  norm_num at hcov_eq
  exact ⟨hpc, hcov_eq, by linarith⟩

end HermitianHeadlineWitness

end Papers.arxiv_2608_29508
