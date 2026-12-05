module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongzhang Chen, Jianxi Li, Yongtao Li, Lele
   Liu, Bo Ning, "An exponentially small gap of the Perron vector on independent sets",
   arXiv:2604.24077, https://arxiv.org/abs/2604.24077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24077.ConjecturesAndSplit
public import Papers.arxiv_2604_24077.PerronEstimates
public import Papers.arxiv_2604_24077.LowerBounds

/-!
# Concrete Intended-Domain Witnesses and Joint Hypothesis Verification

This module provides concrete, non-degenerate intended-domain witness theorems verifying the joint
satisfiability of all structural, spectral, and independent-set hypotheses across the main results
of Chen–Li–Li–Liu–Ning (`arXiv:2604.24077`) under standard Lean axioms:

1. **Odd cycle `C_7` (`cycleGraph 7`, order `7`)**: connected, `chromaticNumber = 3`, maximum
   independent set `oddCycleMaxIndepSet 7` of cardinality `3`, `perronMass = 3 / 7`, and explicit
   gap `1 / 2 - perronMass = 1 / 14 < 1 / (2 * √41)` refuting Gregory's conjecture.
2. **Split graph `S_{2, 4}` (`splitExtremalGraph 3 4`, order `4`)**: connected,
   `chromaticNumber = 3`, and `indepPerronMass = 1 / 2 - 1 / (2 * √17)`.
3. **Barbell-path graph `G(6, 2, 3)` (`barbellGraph 6 2 3`, order `19`)**: connected, non-regular,
   `chromaticNumber = 3`, independent set `barbellIndepSet 6 4 3`, `6 < adjSpectralRadius < 7`,
   `1 / 2 - perronMass < 1` (`proposition_weak`), `1 / 2 - perronMass < 90 / 5 ^ 11`
   (`theorem_main_2`), and simultaneous instantiation of `theorem_identity`, `theorem_sum_uv`,
   `theorem_lower_explicit`, `theorem_local`, `corollary_radius`, and `corollary_coarse`.
4. **Complete tripartite graph `K_{3, 3, 3}` (`completeEquipartiteGraph 3 3`, order `9`)**:
   connected, `chromaticNumber = 3`, non-bipartite, `diam = 2`, `adjSpectralRadius = 6`,
   `perronMass = 1 / 3`, `1 / 2 - perronMass = 1 / 6`, and
   `2 / (6 ^ 4 * 9) ≤ perronComplRayleigh`.
-/

public section

namespace Papers.arxiv_2604_24077

open SimpleGraph

/-! ### 1. Odd-Cycle Counterexample Witness `C_7` (`cycleGraph 7`) -/

/-- Concrete intended-domain witness on `C_7` (`cycleGraph 7`): connected, `3`-chromatic, with
maximum independent set `oddCycleMaxIndepSet 7` of size `3`, Perron mass `3 / 7`, and half-mass
gap `1 / 14 < 1 / (2 * √41)` refuting Gregory's conjectured lower bound. -/
theorem witness_cycleGraph_seven :
    (cycleGraph 7).Connected ∧
      (cycleGraph 7).chromaticNumber = 3 ∧
      (cycleGraph 7).IsMaximumIndepSet (oddCycleMaxIndepSet 7) ∧
      (oddCycleMaxIndepSet 7).card = 3 ∧
      (cycleGraph 7).perronMass (oddCycleMaxIndepSet 7 : Set (Fin 7)) = 3 / 7 ∧
      1 / 2 - (cycleGraph 7).perronMass (oddCycleMaxIndepSet 7 : Set (Fin 7)) = 1 / 14 ∧
      1 / 2 - (cycleGraph 7).perronMass (oddCycleMaxIndepSet 7 : Set (Fin 7)) <
        1 / (2 * Real.sqrt 41) := by
  have hconn : (cycleGraph 7).Connected := connected_cycleGraph_add_one (n := 6)
  have hchi : (cycleGraph 7).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 7 (by decide) (by decide)
  have hmax : (cycleGraph 7).IsMaximumIndepSet (oddCycleMaxIndepSet 7) :=
    isMaximumIndepSet_oddCycleMaxIndepSet (n := 7) (by decide) (by decide)
  have hcard : (oddCycleMaxIndepSet 7).card = 3 := by
    rw [oddCycleMaxIndepSet_card]
  have hmass : (cycleGraph 7).perronMass (oddCycleMaxIndepSet 7 : Set (Fin 7)) = 3 / 7 := by
    rw [perronMass_cycleGraph_oddCycleMaxIndepSet (n := 7) (by decide) (by decide)]
    norm_num
  have hgap :
      1 / 2 - (cycleGraph 7).perronMass (oddCycleMaxIndepSet 7 : Set (Fin 7)) = 1 / 14 := by
    rw [hmass]
    norm_num
  have hlt :
      1 / 2 - (cycleGraph 7).perronMass (oddCycleMaxIndepSet 7 : Set (Fin 7)) <
        1 / (2 * Real.sqrt 41) := by
    have h := oddCycle_gap_lt_gregory_bound (n := 7) (le_refl 7)
    norm_num at h
    rw [hgap, show (1 : ℝ) / (2 * Real.sqrt 41) = (Real.sqrt 41)⁻¹ * (1 / 2) by ring]
    exact h
  exact ⟨hconn, hchi, hmax, hcard, hmass, hgap, hlt⟩

/-! ### 2. Split Extremal Graph Witness `S_{2, 4}` (`splitExtremalGraph 3 4`) -/

/-- Concrete intended-domain witness on the split graph `S_{2, 4}` (`splitExtremalGraph 3 4` of
order `4` and chromatic number `3`), with exact independent Perron mass
`1 / 2 - 1 / (2 * √17)`. -/
theorem witness_splitExtremalGraph_three_four :
    Fintype.card (Fin (3 - 1) ⊕ Fin (4 - 3 + 1)) = 4 ∧
      (splitExtremalGraph 3 4).Connected ∧
      (splitExtremalGraph 3 4).chromaticNumber = 3 ∧
      (splitExtremalGraph 3 4).indepPerronMass = 1 / 2 - 1 / (2 * Real.sqrt 17) := by
  have hcard : Fintype.card (Fin (3 - 1) ⊕ Fin (4 - 3 + 1)) = 4 :=
    splitExtremalGraph_card (k := 3) (n := 4) (by decide) (by decide)
  have hconn : (splitExtremalGraph 3 4).Connected :=
    splitExtremalGraph_connected (k := 3) (n := 4) (by decide)
  have hchi : (splitExtremalGraph 3 4).chromaticNumber = 3 :=
    splitExtremalGraph_chromaticNumber (k := 3) (n := 4) (by decide)
  have hmass : (splitExtremalGraph 3 4).indepPerronMass = 1 / 2 - 1 / (2 * Real.sqrt 17) := by
    rw [splitExtremalGraph_indepPerronMass (k := 3) (n := 4) (by decide) (by decide)]
    norm_num
  exact ⟨hcard, hconn, hchi, hmass⟩

/-! ### 3. Barbell-Path Graph Witness `G(6, 2, 3)` (`barbellGraph 6 2 3`) -/

/-- Concrete intended-domain witness on `G(6, 2, 3)` (`barbellGraph 6 2 3` of order `19`)
verifying structural and spectral bounds alongside simultaneous instantiation of
`proposition_weak`, `theorem_main_2`, `theorem_identity`, `theorem_sum_uv`,
`theorem_lower_explicit`, `theorem_local`, `corollary_radius`, and `corollary_coarse`. -/
theorem witness_barbellGraph_six_two_three :
    let G := barbellGraph 6 2 3
    let S := barbellIndepSet 6 4 3
    Fintype.card (BarbellVert 6 4 3) = 19 ∧
      G.Connected ∧
      ¬ G.IsRegular ∧
      G.chromaticNumber = 3 ∧
      ¬ G.IsBipartite ∧
      G.IsIndepSet S ∧
      (6 : ℝ) < G.adjSpectralRadius ∧
      G.adjSpectralRadius < 7 ∧
      1 / 2 - G.perronMass S < 1 ∧
      1 / 2 - G.perronMass S < 90 / (5 : ℝ) ^ 11 ∧
      1 / 2 - G.perronMass S =
        G.perronComplRayleigh S / (4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S) ∧
      1 / 2 - G.perronMass S = (1 / G.adjSpectralRadius) * G.perronComplEdgeSum S ∧
      Real.exp (-3 * (19 : ℝ) * Real.log 19) ≤ 1 / 2 - G.perronMass S ∧
      (∃ (vStar : BarbellVert 6 4 3)
          (instF : Fintype (G.induce (Sᶜ : Set (BarbellVert 6 4 3))).edgeSet),
        (∀ v, G.perronVector v ≤ G.perronVector vStar) ∧
          (1 / (19 : ℝ)) *
              ∑ e ∈ @SimpleGraph.edgeFinset _ (G.induce (Sᶜ : Set (BarbellVert 6 4 3))) instF,
                Sym2.lift
                  ⟨fun u v ↦ (G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1))⁻¹,
                    fun _ _ ↦ by ring_nf⟩ e ≤
            1 / 2 - G.perronMass S) ∧
      1 / ((19 : ℝ) * G.adjSpectralRadius ^ (2 * G.diam + 1)) ≤ 1 / 2 - G.perronMass S ∧
      1 / (19 : ℝ) ^ 37 < 1 / 2 - G.perronMass S := by
  classical
  let G := barbellGraph 6 2 3
  let S := barbellIndepSet 6 4 3
  have hcard : Fintype.card (BarbellVert 6 4 3) = 19 := by
    rw [card_barbellVert]
  have hcard_real : (Fintype.card (BarbellVert 6 4 3) : ℝ) = 19 := by
    exact_mod_cast hcard
  have hconn : G.Connected :=
    barbellPathGraph_connected (m := 6) (t := 4) (k := 3) (by decide) (by decide) (by decide)
  have hnot_reg : ¬ G.IsRegular :=
    barbellPathGraph_not_isRegular (m := 6) (t := 4) (k := 3) (by decide) (by decide)
  have hchi : G.chromaticNumber = 3 :=
    barbellPathGraph_chromaticNumber_eq (m := 6) (t := 4) (k := 3) (by decide)
  have hnb : ¬ G.IsBipartite := by
    rw [← chromaticNumber_le_two_iff_isBipartite, hchi]
    decide
  have hS : G.IsIndepSet S := barbellIndepSet_isIndepSet 6 4 3
  have hbds := barbellPathGraph_adjSpectralRadius_bounds (m := 6) (t := 4) (k := 3)
    (by decide) (by decide) (by decide) (by decide)
  have hlam_gt : (6 : ℝ) < G.adjSpectralRadius := hbds.1
  have hlam_lt : G.adjSpectralRadius < 7 := by
    norm_num at hbds
    exact hbds.2
  have hweak : 1 / 2 - G.perronMass S < 1 := by
    have hw := proposition_weak (m := 6) (ℓ := 2) (k := 3) (by decide) (by decide) (by decide)
    norm_num at hw
    exact hw
  have hmain2 : 1 / 2 - G.perronMass S < 90 / (5 : ℝ) ^ 11 := by
    have hm2 := theorem_main_2_lt (m := 6) (ℓ := 2) (k := 3) (by decide) (by decide) (by decide)
    have hrhs : 30 * ((3 : ℕ) : ℝ) / ((((6 : ℕ) : ℝ) - 1) ^ (4 * 2 + 3)) =
        90 / (5 : ℝ) ^ 11 := by norm_num
    exact hrhs ▸ hm2
  have : Nontrivial (BarbellVert 6 4 3) := barbellVert_nontrivial (by decide)
  have hid1 :
      1 / 2 - G.perronMass S =
        G.perronComplRayleigh S / (4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S) :=
    theorem_identity hconn hS
  have hid2 : 1 / 2 - G.perronMass S = (1 / G.adjSpectralRadius) * G.perronComplEdgeSum S :=
    theorem_sum_uv hconn hS
  have hlow_exp : Real.exp (-3 * (19 : ℝ) * Real.log 19) ≤ 1 / 2 - G.perronMass S := by
    simpa [hcard_real] using theorem_lower_explicit G hconn hnb S hS
  obtain ⟨vStar, hvStar⟩ := hconn.exists_max_perronVector
  have hloc := theorem_local G hconn hS hvStar
  rw [hcard_real] at hloc
  have hrad_cor : 1 / ((19 : ℝ) * G.adjSpectralRadius ^ (2 * G.diam + 1)) ≤
      1 / 2 - G.perronMass S := by
    have hc := corollary_radius G hconn hS (by decide : 3 ≤ 3) hchi
    have hch : (Nat.choose (3 - 1) 2 : ℝ) = 1 := by norm_num
    rw [hch, hcard_real] at hc
    exact hc
  have hcoarse : 1 / (19 : ℝ) ^ 37 < 1 / 2 - G.perronMass S := by
    have hc := corollary_coarse G hconn hS (by decide : 3 ≤ 3) hchi
    rw [hcard] at hc
    simpa using hc
  exact ⟨hcard, hconn, hnot_reg, hchi, hnb, hS, hlam_gt, hlam_lt, hweak, hmain2, hid1, hid2,
    hlow_exp, ⟨vStar, inferInstance, hvStar, hloc⟩, hrad_cor, hcoarse⟩

/-! ### 4. Complete Tripartite Graph Witness `K_{3, 3, 3}` (`completeEquipartiteGraph 3 3`) -/

/-- Concrete intended-domain witness on `K_{3, 3, 3}` (`completeEquipartiteGraph 3 3` of order
`9`): connected, `3`-chromatic, non-bipartite, diameter `2`, spectral radius `6`, with part
`{v | v.1 = 0}` having Perron mass `1 / 3`, gap `1 / 6`, and complement Rayleigh quotient at least
`2 / (6 ^ 4 * 9)`. -/
theorem witness_completeEquipartiteGraph_three_three :
    let G := completeEquipartiteGraph 3 3
    let S : Set (Fin 3 × Fin 3) := {v | v.1 = 0}
    Fintype.card (Fin 3 × Fin 3) = 9 ∧
      G.Connected ∧
      G.chromaticNumber = 3 ∧
      ¬ G.IsBipartite ∧
      G.diam = 2 ∧
      G.adjSpectralRadius = 6 ∧
      G.IsIndepSet S ∧
      G.perronMass S = 1 / 3 ∧
      1 / 2 - G.perronMass S = 1 / 6 ∧
      2 / ((6 : ℝ) ^ 4 * 9) ≤ G.perronComplRayleigh S := by
  let G := completeEquipartiteGraph 3 3
  let S : Set (Fin 3 × Fin 3) := {v | v.1 = 0}
  have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by simp
  have hconn : G.Connected := completeEquipartiteGraph_connected (by decide) (by decide)
  have hchi : G.chromaticNumber = 3 :=
    completeEquipartiteGraph_chromaticNumber_eq (k := 3) (m := 3) (by decide)
  have hnb : ¬ G.IsBipartite :=
    completeEquipartiteGraph_not_isBipartite (k := 3) (m := 3) (by decide) (by decide)
  have hdiam : G.diam = 2 :=
    completeEquipartiteGraph_diam (k := 3) (m := 3) (by decide) (by decide)
  have hlam : G.adjSpectralRadius = 6 := by
    rw [completeEquipartiteGraph_adjSpectralRadius (k := 3) (m := 3) (by decide) (by decide)]
    norm_num
  have hS : G.IsIndepSet S := isIndepSet_completeEquipartiteGraph_part 3 3 0
  have hmass_pair :=
    completeEquipartiteGraph_perronMass_part (k := 3) (m := 3) (by decide) (by decide) 0
  have hmass : G.perronMass S = 1 / 3 := by
    have h1 := hmass_pair.1
    norm_num at h1
    exact h1
  have hgap : 1 / 2 - G.perronMass S = 1 / 6 := by
    rw [hmass]
    norm_num
  have hray : 2 / ((6 : ℝ) ^ 4 * 9) ≤ G.perronComplRayleigh S := by
    have hr :=
      completeEquipartiteGraph_complRayleigh_lower (k := 3) (m := 3) (by decide) (by decide) 0
    have hlhs :
        2 / (((((3 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ)) ^ 4 * (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))) =
          2 / ((6 : ℝ) ^ 4 * 9) := by
      norm_num
    rwa [hlhs] at hr
  exact ⟨hcard, hconn, hchi, hnb, hdiam, hlam, hS, hmass, hgap, hray⟩

end Papers.arxiv_2604_24077
