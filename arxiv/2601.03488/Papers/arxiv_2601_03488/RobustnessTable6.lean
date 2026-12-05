module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.CompleteBipartite
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2601_03488.Defs
public import Papers.arxiv_2601_03488.FlexibilityDefs
public import Papers.arxiv_2601_03488.RobustnessTable5
public import Papers.arxiv_2601_03488.SmallCases

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Dominion-Based Robustness Table for Connected 6-Vertex Graphs and Observations

Formalizes the exact domination numbers, dominions, normalized flexibility parameters,
algebraic connectivities (and certified tight intervals for $T_6^{\mathrm{bin}}$), overlap,
load, and composite robustness invariants for all ten connected graphs on $n = 6$ vertices in
Table `\ref{tab:robustness-n6}`, together with the comparative
observations of Appendix `\ref{app:robustness-observations}`, from Julian Allagan, *"Exact Dominion
of the Prism Graph: Enumeration by Congruence Class via Cyclic Words"* (`arXiv:2601.03488`).
Standard Lean axioms only.

## Main declarations

- **Rayleigh join lemma**: `algebraicConnectivity_join_one`.
- **Table `\ref{tab:robustness-n6}` evaluations**: exact invariant bundles and component theorems
  for $K_6$, $P_6$, $C_6$, $F_6$, $W_6$, $S_6 = K_{1,5}$, $T_6^{\mathrm{bin}}$ (with certified
  bounds $0.3245 < \lambda_2 < 0.3250$ and $0.162 < \mathrm{SFI} < 0.163$), $L_3$, $\Pr_3$, and
  $K_{3,3}$, collected in `robustness_table_n6`.
- **Comparative observations (`\ref{app:robustness-observations}`)**:
  `uniform_rigidity_stars_wheels_fans`, `path_six_vs_cycle_six`,
  `prism_three_vs_k33_load_and_spectral`, and `app_robustness_observations`.

## Source correspondence

- `robustness_table_n6`: Table `\label{tab:robustness-n6}` (Appendix `\ref{app:robustness-tables}`,
  `0_Main.tex` lines 1234–1257).
- `app_robustness_observations`: Appendix `\ref{app:robustness-observations}`
  (`0_Main.tex` lines 1181–1208).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_03488

open SimpleGraph
open scoped PaperLib.SimpleGraph

/-! ### 1. Rayleigh Join Formula and `6`-Vertex Enumeration Helpers -/

section Helpers

private lemma join_one_quad_form {V : Type*} [Fintype V]
    (H : SimpleGraph V) (J : SimpleGraph (Option V))
    [DecidableRel H.Adj] [DecidableRel J.Adj]
    (hnone : ¬ J.Adj none none)
    (hns : ∀ i : V, J.Adj none (some i))
    (hss : ∀ i j : V, J.Adj (some i) (some j) ↔ H.Adj i j)
    (u : Option V → ℝ) :
    (1 / 2 : ℝ) * ∑ x : Option V, ∑ y : Option V,
        (if J.Adj x y then (u x - u y) ^ 2 else 0) =
      ∑ i : V, (u none - u (some i)) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          (if H.Adj i j then (u (some i) - u (some j)) ^ 2 else 0) := by
  have hnone_row :
      ∑ y : Option V, (if J.Adj none y then (u none - u y) ^ 2 else 0) =
        ∑ j : V, (u none - u (some j)) ^ 2 := by
    rw [Fintype.sum_option]
    simp only [hnone, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hns j]
  have hsome_row : ∀ i : V,
      (∑ y : Option V, if J.Adj (some i) y then (u (some i) - u y) ^ 2 else 0) =
        (u none - u (some i)) ^ 2 +
          ∑ j : V, (if H.Adj i j then (u (some i) - u (some j)) ^ 2 else 0) := by
    intro i
    rw [Fintype.sum_option]
    have hsn : J.Adj (some i) none := (J.adj_comm _ _).mp (hns i)
    have h1 : (if J.Adj (some i) none then (u (some i) - u none) ^ 2 else 0) =
        (u none - u (some i)) ^ 2 := by
      simp only [hsn, ↓reduceIte]; ring
    have h2 :
        (∑ j : V, if J.Adj (some i) (some j) then (u (some i) - u (some j)) ^ 2 else 0) =
          ∑ j : V, if H.Adj i j then (u (some i) - u (some j)) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [hss i j]
    rw [h1, h2]
  rw [Fintype.sum_option, hnone_row]
  simp_rw [hsome_row, Finset.sum_add_distrib]
  ring

/-- Algebraic connectivity of a `1`-vertex cone/join `J` over `H` on `Option V`:
$\lambda_2(K_1 \vee H) = 1 + \lambda_2(H)$ whenever $\lambda_2(H) \le |V|$. -/
theorem algebraicConnectivity_join_one {V : Type*} [Fintype V] [Nontrivial V]
    (H : SimpleGraph V) (J : SimpleGraph (Option V))
    (hnone : ¬ J.Adj none none)
    (hns : ∀ i : V, J.Adj none (some i))
    (hss : ∀ i j : V, J.Adj (some i) (some j) ↔ H.Adj i j)
    (hlam : H.algebraicConnectivity ≤ (Fintype.card V : ℝ)) :
    J.algebraicConnectivity = 1 + H.algebraicConnectivity := by
  classical
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hntJ : Nontrivial (Option V) := ⟨⟨none, some v₀, by simp⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, hv0, hveq⟩ := (isLeast_algebraicConnectivity H).1
    let u₀ : Option V → ℝ := fun x ↦ match x with | none => 0 | some i => v i
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      have hv0' : ∑ i : V, v i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : u₀ (some i) = 0 := congr_fun h0 (some i)
        dsimp only [u₀] at hi
        simp [hi]
      linarith
    have hu₀_sum : ∑ x : Option V, u₀ x = 0 := by
      rw [Fintype.sum_option]
      simpa [u₀] using hv0
    have hu₀_ray :
        (1 / 2 : ℝ) * ∑ x : Option V, ∑ y : Option V,
            (if J.Adj x y then (u₀ x - u₀ y) ^ 2 else 0) ≤
          (1 + H.algebraicConnectivity) * ∑ x : Option V, u₀ x ^ 2 := by
      rw [join_one_quad_form H J hnone hns hss u₀, Fintype.sum_option]
      have hsub1 : ∑ i : V, (u₀ none - u₀ (some i)) ^ 2 = 1 := by
        simpa [u₀] using hv1
      have hsub2 :
          (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
              (if H.Adj i j then (u₀ (some i) - u₀ (some j)) ^ 2 else 0) =
            H.algebraicConnectivity := by
        simpa [u₀] using hveq.symm
      have hsq : u₀ none ^ 2 + ∑ i : V, u₀ (some i) ^ 2 = 1 := by
        simpa [u₀] using hv1
      rw [hsub1, hsub2, hsq, mul_one]
    exact algebraicConnectivity_le_of_rayleigh J u₀ hu₀_ne hu₀_sum hu₀_ray
  · refine le_algebraicConnectivity_of_rayleigh J fun u hu ↦ ?_
    set m : ℝ := (Fintype.card V : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
    have hm_ne : m ≠ 0 := hm_pos.ne'
    set c : ℝ := u none
    have hsum_some : ∑ i : V, u (some i) = -c := by
      rw [Fintype.sum_option] at hu
      linarith
    let y : V → ℝ := fun i ↦ u (some i) + c / m
    have hy_sum : ∑ i : V, y i = 0 := by
      simp only [y, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hsum_some]
      change -c + m * (c / m) = 0
      field_simp [hm_ne]
      ring
    have hy_sq : ∑ i : V, y i ^ 2 = ∑ i : V, u (some i) ^ 2 - c ^ 2 / m := by
      have hexp : ∀ i : V, y i ^ 2 = u (some i) ^ 2 + 2 * (c / m) * u (some i) + (c / m) ^ 2 :=
        fun i ↦ by dsimp only [y]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hsum_some]
      change (∑ i : V, u (some i) ^ 2) + 2 * (c / m) * -c + m * (c / m) ^ 2 =
        ∑ i : V, u (some i) ^ 2 - c ^ 2 / m
      field_simp [hm_ne]
      ring
    have hquad_H :
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            (if H.Adj i j then (u (some i) - u (some j)) ^ 2 else 0) =
          (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            (if H.Adj i j then (y i - y j) ^ 2 else 0) := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiff : u (some i) - u (some j) = y i - y j := by dsimp only [y]; ring
      rw [hdiff]
    have hray_H := algebraicConnectivity_mul_sum_sq_le H hy_sum
    rw [hy_sq, ← hquad_H] at hray_H
    have hhub : ∑ i : V, (c - u (some i)) ^ 2 = (m + 2) * c ^ 2 + ∑ i : V, u (some i) ^ 2 := by
      have hexp : ∀ i : V, (c - u (some i)) ^ 2 = c ^ 2 - 2 * c * u (some i) + u (some i) ^ 2 :=
        fun i ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum_some]
      change m * c ^ 2 - 2 * c * -c + ∑ i : V, u (some i) ^ 2 =
        (m + 2) * c ^ 2 + ∑ i : V, u (some i) ^ 2
      ring
    have hdiff_nn : 0 ≤ ((m + 1) / m) * (m - H.algebraicConnectivity) * c ^ 2 := by
      have hm_nn : 0 ≤ m - H.algebraicConnectivity := sub_nonneg.mpr hlam
      positivity
    have hident :
        ((m + 2) * c ^ 2 + ∑ i : V, u (some i) ^ 2) +
            H.algebraicConnectivity * (∑ i : V, u (some i) ^ 2 - c ^ 2 / m) -
            (1 + H.algebraicConnectivity) * (c ^ 2 + ∑ i : V, u (some i) ^ 2) =
          ((m + 1) / m) * (m - H.algebraicConnectivity) * c ^ 2 := by
      field_simp [hm_ne]
      ring
    rw [join_one_quad_form H J hnone hns hss u, Fintype.sum_option]
    change (1 + H.algebraicConnectivity) * (c ^ 2 + ∑ i : V, u (some i) ^ 2) ≤
      ∑ i : V, (c - u (some i)) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          (if H.Adj i j then (u (some i) - u (some j)) ^ 2 else 0)
    rw [hhub]
    linarith

private lemma dominationNumber_eq_two_of_decide {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (S₀ : Finset V) (hS₀ : G.IsDominatingSet (S₀ : Set V))
    (hcard : S₀.card = 2) (hno : ∀ v : V, ¬ G.IsDominatingSet (({v} : Finset V) : Set V)) :
    G.dominationNumber = 2 :=
  dominationNumber_eq_two_of_no_universal G hS₀ hcard fun v hv ↦
    hno v ((isUniversal_iff_isDominatingSet_singleton G v).mp hv)

private lemma invariants_of_domination_two_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset (Finset V)} (z m : ℕ) (zr mr : ℝ)
    (hzr : (z : ℝ) = zr) (hmr : (m : ℝ) = mr) (hc : Fintype.card V = 6)
    (hγ : G.dominationNumber = 2) (hsets : G.dominatingSetsOfCard 2 = F)
    (hz : F.card = z)
    (hm : Finset.univ.sup (fun v : V ↦ (F.filter fun S ↦ v ∈ S).card) = m) :
    dominion G = z ∧ eta G = Real.logb 2 zr / 2 ∧ flexibilityBase G = Real.sqrt zr ∧
      dominionDensity G = zr / 6 ∧ maxDomLoad G = m ∧ ldi G = zr / mr := by
  have hsets' : G.dominatingSetsOfCard G.dominationNumber = F := hγ ▸ hsets
  have hζ : dominion G = z := by rw [dominion_def, SimpleGraph.dominationCount_def, hsets', hz]
  have hη : eta G = Real.logb 2 zr / 2 := by rw [eta_def, hζ, hγ, hzr]; norm_num
  have hE : flexibilityBase G = Real.sqrt zr := by
    rw [flexibilityBase_def, hζ, hγ, hzr, Real.sqrt_eq_rpow]; norm_num
  have hρ : dominionDensity G = zr / 6 := by rw [dominionDensity_def, hζ, hzr, hc]; norm_num
  have hτ : maxDomLoad G = m := maxDomLoad_eq_of_dominatingSets hsets' m hm
  have hLDI : ldi G = zr / mr := by rw [ldi_def, hζ, hτ, hzr, hmr]
  exact ⟨hζ, hη, hE, hρ, hτ, hLDI⟩

end Helpers

/-! ### 2. Table `\ref{tab:robustness-n6}`: Connected 6-Vertex Graphs -/

section Table6Graphs

/-! #### 2.1. Complete Graph $K_6$ -/

/-- Exact robustness invariants for $K_6 = \mathrm{completeGraph}\ (\mathrm{Fin}\ 6)$. -/
theorem robustness_k6 :
    (completeGraph (Fin 6)).dominationNumber = 1 ∧ dominion (completeGraph (Fin 6)) = 6 ∧
      eta (completeGraph (Fin 6)) = Real.logb 2 6 ∧
      flexibilityBase (completeGraph (Fin 6)) = 6 ∧
      dominionDensity (completeGraph (Fin 6)) = 1 ∧
      (completeGraph (Fin 6)).algebraicConnectivity = 6 ∧
      sfi (completeGraph (Fin 6)) = 6 * Real.logb 2 6 ∧
      minDomOverlap (completeGraph (Fin 6)) = 0 ∧ rri (completeGraph (Fin 6)) = 6 ∧
      maxDomLoad (completeGraph (Fin 6)) = 1 ∧ ldi (completeGraph (Fin 6)) = 6 := by
  simpa using domination_completeGraph (n := 6) (by decide)

/-! #### 2.2. Path Graph $P_6$ -/

/-- The unique minimum dominating set of $P_6$: `{1, 4}`. -/
@[expose] def p6MdsList : Finset (Finset (Fin 6)) := { {1, 4} }

lemma p6MdsList_def : p6MdsList = { {1, 4} } := rfl

theorem dominationNumber_pathGraph_six : (pathGraph 6).dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide (pathGraph 6) {1, 4} (by decide) (by decide) (by decide)

theorem pathGraph_six_dominatingSets :
    (pathGraph 6).dominatingSetsOfCard 2 = p6MdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

theorem dominion_pathGraph_six : dominion (pathGraph 6) = 1 := by
  rw [dominion_def, SimpleGraph.dominationCount_def, dominationNumber_pathGraph_six,
    pathGraph_six_dominatingSets]
  decide

theorem algebraicConnectivity_pathGraph_six :
    (pathGraph 6).algebraicConnectivity = 2 - Real.sqrt 3 := by
  rw [algebraicConnectivity_pathGraph_eq_two_sub_two_cos (n := 6) (by decide)]
  norm_num [Real.cos_pi_div_six]; ring

/-- Exact robustness invariants for $P_6$. -/
theorem robustness_p6 :
    (pathGraph 6).dominationNumber = 2 ∧ dominion (pathGraph 6) = 1 ∧
      eta (pathGraph 6) = 0 ∧ flexibilityBase (pathGraph 6) = 1 ∧
      dominionDensity (pathGraph 6) = 1 / 6 ∧
      (pathGraph 6).algebraicConnectivity = 2 - Real.sqrt 3 ∧
      sfi (pathGraph 6) = 0 ∧ minDomOverlap (pathGraph 6) = 1 ∧ rri (pathGraph 6) = 0 ∧
      maxDomLoad (pathGraph 6) = 1 ∧ ldi (pathGraph 6) = 1 := by
  have hγ := dominationNumber_pathGraph_six
  have hζ := dominion_pathGraph_six
  obtain ⟨hη, hE, hω, hRRI, hτ, hLDI, hSFI⟩ := rigidity_of_dominion_eq_one (pathGraph 6) hζ
  have hρ : dominionDensity (pathGraph 6) = 1 / 6 := by
    rw [dominionDensity_def, hζ]; simp
  exact ⟨hγ, hζ, hη, hE, hρ, algebraicConnectivity_pathGraph_six, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 2.3. Cycle Graph $C_6$ -/

/-- The three pairwise disjoint minimum dominating sets of $C_6$: `{0, 3}`, `{1, 4}`, `{2, 5}`. -/
@[expose] def c6MdsList : Finset (Finset (Fin 6)) := { {0, 3}, {1, 4}, {2, 5} }

lemma c6MdsList_def : c6MdsList = { {0, 3}, {1, 4}, {2, 5} } := rfl

theorem dominationNumber_cycleGraph_six : (cycleGraph 6).dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide (cycleGraph 6) {0, 3} (by decide) (by decide) (by decide)

theorem cycleGraph_six_dominatingSets :
    (cycleGraph 6).dominatingSetsOfCard 2 = c6MdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

theorem algebraicConnectivity_cycleGraph_six :
    (cycleGraph 6).algebraicConnectivity = 1 := by
  rw [algebraicConnectivity_cycleGraph (by decide : 3 ≤ 6),
    show 2 * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
    Real.cos_pi_div_three]
  norm_num

/-- Exact robustness invariants for $C_6$. -/
theorem robustness_c6 :
    (cycleGraph 6).dominationNumber = 2 ∧ dominion (cycleGraph 6) = 3 ∧
      eta (cycleGraph 6) = Real.logb 2 3 / 2 ∧
      flexibilityBase (cycleGraph 6) = Real.sqrt 3 ∧ dominionDensity (cycleGraph 6) = 1 / 2 ∧
      (cycleGraph 6).algebraicConnectivity = 1 ∧ sfi (cycleGraph 6) = Real.logb 2 3 / 2 ∧
      minDomOverlap (cycleGraph 6) = 0 ∧ rri (cycleGraph 6) = Real.sqrt 3 ∧
      maxDomLoad (cycleGraph 6) = 1 ∧ ldi (cycleGraph 6) = 3 := by
  have hγ := dominationNumber_cycleGraph_six
  have hsets :
      (cycleGraph 6).dominatingSetsOfCard (cycleGraph 6).dominationNumber = c6MdsList := by
    rw [hγ, cycleGraph_six_dominatingSets]
  obtain ⟨hζ, hη, hE, hρ, hτ, hLDI⟩ := invariants_of_domination_two_six 3 1 3 1 (by norm_num)
    (by norm_num) (by decide) hγ cycleGraph_six_dominatingSets (by decide) (by decide)
  norm_num at hρ hLDI
  have hlam := algebraicConnectivity_cycleGraph_six
  have hSFI : sfi (cycleGraph 6) = Real.logb 2 3 / 2 := by rw [sfi_def, hlam, hη, one_mul]
  have hω : minDomOverlap (cycleGraph 6) = 0 := minDomOverlap_eq_zero_of_disjoint
    (S := {0, 3}) (T := {1, 4}) (hsets ▸ by simp [c6MdsList])
    (hsets ▸ by simp [c6MdsList]) (by decide) (by decide)
  have hRRI : rri (cycleGraph 6) = Real.sqrt 3 := by rw [rri_def, hω, hE]; ring
  exact ⟨hγ, hζ, hη, hE, hρ, hlam, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 2.4. Fan Graph $F_6$ -/

theorem algebraicConnectivity_fanGraph_five :
    (fanGraph 5).algebraicConnectivity = (5 - Real.sqrt 5) / 2 := by
  have hle : (pathGraph 5).algebraicConnectivity ≤ (Fintype.card (Fin 5) : ℝ) := by
    rw [algebraicConnectivity_pathGraph_five, Fintype.card_fin]
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hj := algebraicConnectivity_join_one (pathGraph 5) (fanGraph 5)
    (fanGraph_adj_none_none 5) (fanGraph_adj_none_some 5) (fanGraph_adj_some_some 5) hle
  rw [hj, algebraicConnectivity_pathGraph_five]
  ring

/-- Exact robustness invariants for $F_6 = \mathrm{fanGraph}\ 5$. -/
theorem robustness_f6 :
    (fanGraph 5).dominationNumber = 1 ∧ dominion (fanGraph 5) = 1 ∧ eta (fanGraph 5) = 0 ∧
      flexibilityBase (fanGraph 5) = 1 ∧ dominionDensity (fanGraph 5) = 1 / 6 ∧
      (fanGraph 5).algebraicConnectivity = (5 - Real.sqrt 5) / 2 ∧ sfi (fanGraph 5) = 0 ∧
      minDomOverlap (fanGraph 5) = 1 ∧ rri (fanGraph 5) = 0 ∧ maxDomLoad (fanGraph 5) = 1 ∧
      ldi (fanGraph 5) = 1 := by
  have hdom : ∀ v : Option (Fin 5),
      (fanGraph 5).IsDominatingSet (({v} : Finset (Option (Fin 5))) : Set _) ↔ v = none := by
    decide
  obtain ⟨hγ, hζ, hη, hE, hρ, hω, hRRI, hτ, hLDI, hSFI⟩ := rigidity_of_unique_universal_vertex
    (fanGraph 5) none ((isUniversal_iff_isDominatingSet_singleton _ _).mpr ((hdom none).mpr rfl))
    fun v hv ↦ (hdom v).mp ((isUniversal_iff_isDominatingSet_singleton _ _).mp hv)
  norm_num at hρ
  exact ⟨hγ, hζ, hη, hE, hρ, algebraicConnectivity_fanGraph_five, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 2.5. Wheel Graph $W_6$ -/

theorem algebraicConnectivity_wheelGraph_five :
    (wheelGraph 5).algebraicConnectivity = (7 - Real.sqrt 5) / 2 := by
  have hle : (cycleGraph 5).algebraicConnectivity ≤ (Fintype.card (Fin 5) : ℝ) := by
    rw [algebraicConnectivity_cycleGraph_five, Fintype.card_fin]
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hj := algebraicConnectivity_join_one (cycleGraph 5) (wheelGraph 5)
    (wheelGraph_adj_none_none 5) (wheelGraph_adj_none_some 5) (wheelGraph_adj_some_some 5) hle
  rw [hj, algebraicConnectivity_cycleGraph_five]
  ring

/-- Exact robustness invariants for $W_6 = \mathrm{wheelGraph}\ 5$. -/
theorem robustness_w6 :
    (wheelGraph 5).dominationNumber = 1 ∧ dominion (wheelGraph 5) = 1 ∧ eta (wheelGraph 5) = 0 ∧
      flexibilityBase (wheelGraph 5) = 1 ∧ dominionDensity (wheelGraph 5) = 1 / 6 ∧
      (wheelGraph 5).algebraicConnectivity = (7 - Real.sqrt 5) / 2 ∧ sfi (wheelGraph 5) = 0 ∧
      minDomOverlap (wheelGraph 5) = 1 ∧ rri (wheelGraph 5) = 0 ∧ maxDomLoad (wheelGraph 5) = 1 ∧
      ldi (wheelGraph 5) = 1 := by
  have hdom : ∀ v : Option (Fin 5),
      (wheelGraph 5).IsDominatingSet (({v} : Finset (Option (Fin 5))) : Set _) ↔ v = none := by
    decide
  obtain ⟨hγ, hζ, hη, hE, hρ, hω, hRRI, hτ, hLDI, hSFI⟩ := rigidity_of_unique_universal_vertex
    (wheelGraph 5) none ((isUniversal_iff_isDominatingSet_singleton _ _).mpr ((hdom none).mpr rfl))
    fun v hv ↦ (hdom v).mp ((isUniversal_iff_isDominatingSet_singleton _ _).mp hv)
  norm_num at hρ
  exact ⟨hγ, hζ, hη, hE, hρ, algebraicConnectivity_wheelGraph_five, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 2.6. Star Graph $S_6 = K_{1,5}$ -/

/-- Exact robustness invariants for $S_6 = K_{1,5} = \mathrm{starGraph}\ (0 : \mathrm{Fin}\ 6)$. -/
theorem robustness_s6 :
    (SimpleGraph.starGraph (0 : Fin 6)).dominationNumber = 1 ∧
      dominion (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
      eta (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
      flexibilityBase (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
      dominionDensity (SimpleGraph.starGraph (0 : Fin 6)) = 1 / 6 ∧
      (SimpleGraph.starGraph (0 : Fin 6)).algebraicConnectivity = 1 ∧
      sfi (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
      minDomOverlap (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
      rri (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
      maxDomLoad (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
      ldi (SimpleGraph.starGraph (0 : Fin 6)) = 1 := by
  simpa using domination_starGraph (0 : Fin 6) (by decide)

/-! #### 2.7. Binary Tree $T_6^{\mathrm{bin}}$ -/

/-- The two minimum dominating sets of $T_6^{\mathrm{bin}}$: `{1, 2}` and `{1, 5}`. -/
@[expose] def t6MdsList : Finset (Finset (Fin 6)) := { {1, 2}, {1, 5} }

lemma t6MdsList_def : t6MdsList = { {1, 2}, {1, 5} } := rfl

theorem dominationNumber_binTree_six : (binTree 6).dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide (binTree 6) {1, 2} (by decide) (by decide) (by decide)

theorem binTree_six_dominatingSets :
    (binTree 6).dominatingSetsOfCard 2 = t6MdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

private lemma binTree6_quad_form (u : Fin 6 → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6,
        (if (binTree 6).Adj i j then (u i - u j) ^ 2 else 0) =
      (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 1 - u 3) ^ 2 +
        (u 1 - u 4) ^ 2 + (u 2 - u 5) ^ 2 := by
  simp only [Fin.sum_univ_six, binTree_adj, Fin.isValue]; norm_num; ring

theorem algebraicConnectivity_binTree_six_bounds :
    (3245 / 10000 : ℝ) < (binTree 6).algebraicConnectivity ∧
      (binTree 6).algebraicConnectivity < (3250 / 10000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hle : (1623 / 5000 : ℝ) ≤ (binTree 6).algebraicConnectivity := by
      refine le_algebraicConnectivity_of_rayleigh (binTree 6) fun u hu ↦ ?_
      rw [binTree6_quad_form u, Fin.sum_univ_six (fun i ↦ u i ^ 2)]
      rw [Fin.sum_univ_six] at hu
      set x0 := u 0; set x1 := u 1; set x2 := u 2
      set x3 := u 3; set x4 := u 4; set x5 := u 5
      let s := x3 + x4
      let sos : ℝ := (3377 / 10000 : ℝ) * (x3 - x4) ^ 2 +
        (13377 / 2500 : ℝ) * (x0 + (8377 / 26754 : ℝ) * x1 + (1 / 2 : ℝ) * s +
          (18377 / 26754 : ℝ) * x5) ^ 2 +
        (511832387 / 133770000 : ℝ) * (x1 - (21710871 / 511832387 : ℝ) * s +
          (203944129 / 511832387 : ℝ) * x5) ^ 2 +
        (684335839633 / 1023664774000 : ℝ) * (s +
          (4618621227266 / 3421679198165 : ℝ) * x5) ^ 2 +
        (5966622220923 / 8554197995412500 : ℝ) * x5 ^ 2
      have hnn : 0 ≤ sos := by dsimp only [sos]; positivity
      have hid : ((x0 - x1) ^ 2 + (x0 - x2) ^ 2 + (x1 - x3) ^ 2 +
          (x1 - x4) ^ 2 + (x2 - x5) ^ 2) -
          (1623 / 5000 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2) +
          (x0 + x1 + x2 + x3 + x4 + x5) *
            ((18377 * x0 + 8377 * x1 - 8377 * x2 + 8377 * x3 + 8377 * x4 +
              18377 * x5) / 5000) = sos := by
        dsimp only [sos, s]; ring
      rw [hu, zero_mul, add_zero] at hid; linarith
    linarith
  · let u₀ : Fin 6 → ℝ := fun i ↦ match i with
      | 0 => -3 | 1 => 10 | 2 => -15 | 3 => 15 | 4 => 15 | 5 => -22
    refine algebraicConnectivity_lt_of_rayleigh (binTree 6) u₀ ?_ ?_ ?_
    · intro h0; have h := congr_fun h0 0; simp [u₀] at h
    · rw [Fin.sum_univ_six]; dsimp only [u₀]; norm_num
    · rw [binTree6_quad_form u₀, Fin.sum_univ_six (fun i ↦ u₀ i ^ 2)]
      dsimp only [u₀]; norm_num

/-- Exact robustness invariants and certified spectral bounds for $T_6^{\mathrm{bin}}$. -/
theorem robustness_t6 :
    (binTree 6).dominationNumber = 2 ∧ dominion (binTree 6) = 2 ∧ eta (binTree 6) = 1 / 2 ∧
      flexibilityBase (binTree 6) = Real.sqrt 2 ∧ dominionDensity (binTree 6) = 1 / 3 ∧
      (3245 / 10000 : ℝ) < (binTree 6).algebraicConnectivity ∧
      (binTree 6).algebraicConnectivity < (3250 / 10000 : ℝ) ∧
      sfi (binTree 6) = (binTree 6).algebraicConnectivity / 2 ∧
      (162 / 1000 : ℝ) < sfi (binTree 6) ∧ sfi (binTree 6) < (163 / 1000 : ℝ) ∧
      minDomOverlap (binTree 6) = 1 / 2 ∧ rri (binTree 6) = Real.sqrt 2 / 2 ∧
      maxDomLoad (binTree 6) = 2 ∧ ldi (binTree 6) = 1 := by
  have hγ := dominationNumber_binTree_six
  have hsets : (binTree 6).dominatingSetsOfCard (binTree 6).dominationNumber = t6MdsList := by
    rw [hγ, binTree_six_dominatingSets]
  obtain ⟨hζ, hη, hE, hρ, hτ, hLDI⟩ := invariants_of_domination_two_six 2 2 2 2 (by norm_num)
    (by norm_num) (by decide) hγ binTree_six_dominatingSets (by decide) (by decide)
  rw [Real.logb_self_eq_one (by norm_num)] at hη
  norm_num at hη hρ hLDI
  obtain ⟨hlam_lo, hlam_hi⟩ := algebraicConnectivity_binTree_six_bounds
  have hSFI_eq : sfi (binTree 6) = (binTree 6).algebraicConnectivity / 2 := by
    rw [sfi_def, hη]; ring
  have hSFI_lo : (162 / 1000 : ℝ) < sfi (binTree 6) := by rw [hSFI_eq]; linarith
  have hSFI_hi : sfi (binTree 6) < (163 / 1000 : ℝ) := by rw [hSFI_eq]; linarith
  have hω : minDomOverlap (binTree 6) = 1 / 2 := by
    have h1 := minDomOverlap_eq_of_dominatingSets hsets (by decide) 1 (by decide)
    rw [hγ] at h1; norm_num at h1 ⊢; exact h1
  have hRRI : rri (binTree 6) = Real.sqrt 2 / 2 := by rw [rri_def, hω, hE]; ring
  exact ⟨hγ, hζ, hη, hE, hρ, hlam_lo, hlam_hi, hSFI_eq, hSFI_lo, hSFI_hi, hω, hRRI, hτ, hLDI⟩

/-! #### 2.8. Ladder Graph $L_3 = P_3 \square P_2$ -/

/-- Exact robustness invariants for $L_3 = P_3 \square P_2$. -/
theorem robustness_l3 :
    (ladderGraph 3).dominationNumber = 2 ∧ dominion (ladderGraph 3) = 3 ∧
      eta (ladderGraph 3) = Real.logb 2 3 / 2 ∧
      flexibilityBase (ladderGraph 3) = Real.sqrt 3 ∧ dominionDensity (ladderGraph 3) = 1 / 2 ∧
      (ladderGraph 3).algebraicConnectivity = 1 ∧ sfi (ladderGraph 3) = Real.logb 2 3 / 2 ∧
      minDomOverlap (ladderGraph 3) = 0 ∧ rri (ladderGraph 3) = Real.sqrt 3 ∧
      maxDomLoad (ladderGraph 3) = 1 ∧ ldi (ladderGraph 3) = 3 :=
  ⟨dominationNumber_ladderGraph_three, dominion_ladderGraph_three, eta_ladderGraph_three,
    flexibilityBase_ladderGraph_three, dominionDensity_ladderGraph_three,
    algebraicConnectivity_ladderGraph_three, sfi_ladderGraph_three,
    minDomOverlap_ladderGraph_three, rri_ladderGraph_three, maxDomLoad_ladderGraph_three,
    ldi_ladderGraph_three⟩

/-! #### 2.9. Prism Graph $\Pr_3 = C_3 \square P_2$ -/

/-- Exact robustness invariants for $\Pr_3 = C_3 \square P_2$. -/
theorem robustness_pr3 :
    (prismGraph 3).dominationNumber = 2 ∧ dominion (prismGraph 3) = 9 ∧
      eta (prismGraph 3) = Real.logb 2 9 / 2 ∧
      flexibilityBase (prismGraph 3) = 3 ∧ dominionDensity (prismGraph 3) = 3 / 2 ∧
      (prismGraph 3).algebraicConnectivity = 2 ∧
      sfi (prismGraph 3) = 2 * (Real.logb 2 9 / 2) ∧
      minDomOverlap (prismGraph 3) = 0 ∧ rri (prismGraph 3) = 3 ∧
      maxDomLoad (prismGraph 3) = 3 ∧ ldi (prismGraph 3) = 3 :=
  ⟨dominationNumber_prismGraph_three, dominion_prismGraph_three, eta_prismGraph_three,
    flexibilityBase_prismGraph_three, dominionDensity_prismGraph_three,
    algebraicConnectivity_prismGraph_three, sfi_prismGraph_three,
    minDomOverlap_prismGraph_three, rri_prismGraph_three, maxDomLoad_prismGraph_three,
    ldi_prismGraph_three⟩

/-! #### 2.10. Complete Bipartite Graph $K_{3,3}$ -/

/-- The nine minimum dominating sets of $K_{3,3}$. -/
@[expose] def k33MdsList : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  { {.inl 0, .inr 0}, {.inl 0, .inr 1}, {.inl 0, .inr 2},
    {.inl 1, .inr 0}, {.inl 1, .inr 1}, {.inl 1, .inr 2},
    {.inl 2, .inr 0}, {.inl 2, .inr 1}, {.inl 2, .inr 2} }

lemma k33MdsList_def :
    k33MdsList =
      { {.inl 0, .inr 0}, {.inl 0, .inr 1}, {.inl 0, .inr 2},
        {.inl 1, .inr 0}, {.inl 1, .inr 1}, {.inl 1, .inr 2},
        {.inl 2, .inr 0}, {.inl 2, .inr 1}, {.inl 2, .inr 2} } := rfl

theorem dominationNumber_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide (completeBipartiteGraph (Fin 3) (Fin 3))
    {.inl 0, .inr 0} (by decide) (by decide) (by decide)

theorem k33_dominatingSets :
    (completeBipartiteGraph (Fin 3) (Fin 3)).dominatingSetsOfCard 2 = k33MdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

/-- Exact robustness invariants for $K_{3,3}$. -/
theorem robustness_k33 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).dominationNumber = 2 ∧
      dominion (completeBipartiteGraph (Fin 3) (Fin 3)) = 9 ∧
      eta (completeBipartiteGraph (Fin 3) (Fin 3)) = Real.logb 2 9 / 2 ∧
      flexibilityBase (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 ∧
      dominionDensity (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 / 2 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).algebraicConnectivity = 3 ∧
      sfi (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 * (Real.logb 2 9 / 2) ∧
      minDomOverlap (completeBipartiteGraph (Fin 3) (Fin 3)) = 0 ∧
      rri (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 ∧
      maxDomLoad (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 ∧
      ldi (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 := by
  have hγ := dominationNumber_k33
  have hsets : (completeBipartiteGraph (Fin 3) (Fin 3)).dominatingSetsOfCard
      (completeBipartiteGraph (Fin 3) (Fin 3)).dominationNumber = k33MdsList := by
    rw [hγ, k33_dominatingSets]
  obtain ⟨hζ, hη, hE, hρ, hτ, hLDI⟩ := invariants_of_domination_two_six 9 3 9 3 (by norm_num)
    (by norm_num) (by decide) hγ k33_dominatingSets (by decide) (by decide)
  have hE' : flexibilityBase (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 := by
    rw [hE, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num at hρ hLDI
  have hlam : (completeBipartiteGraph (Fin 3) (Fin 3)).algebraicConnectivity = 3 := by
    rw [PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph (by decide)]
    simp
  have hSFI : sfi (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 * (Real.logb 2 9 / 2) := by
    rw [sfi_def, hlam, hη]
  have hω : minDomOverlap (completeBipartiteGraph (Fin 3) (Fin 3)) = 0 :=
    minDomOverlap_eq_zero_of_disjoint (S := {.inl 0, .inr 0}) (T := {.inl 1, .inr 1})
      (hsets ▸ by simp [k33MdsList]) (hsets ▸ by simp [k33MdsList]) (by decide) (by decide)
  have hRRI : rri (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 := by
    rw [rri_def, hω, hE']; ring
  exact ⟨hγ, hζ, hη, hE', hρ, hlam, hSFI, hω, hRRI, hτ, hLDI⟩

end Table6Graphs

/-! ### 3. Bundled Summary for Table `\ref{tab:robustness-n6}` -/

/-- Complete verified summary of Table `\ref{tab:robustness-n6}` for all ten connected
`6`-vertex graphs ($K_6, P_6, C_6, F_6, W_6, S_6, T_6^{\mathrm{bin}}, L_3, \Pr_3, K_{3,3}$). -/
theorem robustness_table_n6 :
    ((completeGraph (Fin 6)).dominationNumber = 1 ∧ dominion (completeGraph (Fin 6)) = 6 ∧
      eta (completeGraph (Fin 6)) = Real.logb 2 6 ∧
      flexibilityBase (completeGraph (Fin 6)) = 6 ∧
      dominionDensity (completeGraph (Fin 6)) = 1 ∧
      (completeGraph (Fin 6)).algebraicConnectivity = 6 ∧
      sfi (completeGraph (Fin 6)) = 6 * Real.logb 2 6 ∧
      minDomOverlap (completeGraph (Fin 6)) = 0 ∧ rri (completeGraph (Fin 6)) = 6 ∧
      maxDomLoad (completeGraph (Fin 6)) = 1 ∧ ldi (completeGraph (Fin 6)) = 6) ∧
    ((pathGraph 6).dominationNumber = 2 ∧ dominion (pathGraph 6) = 1 ∧
      eta (pathGraph 6) = 0 ∧ flexibilityBase (pathGraph 6) = 1 ∧
      dominionDensity (pathGraph 6) = 1 / 6 ∧
      (pathGraph 6).algebraicConnectivity = 2 - Real.sqrt 3 ∧
      sfi (pathGraph 6) = 0 ∧ minDomOverlap (pathGraph 6) = 1 ∧ rri (pathGraph 6) = 0 ∧
      maxDomLoad (pathGraph 6) = 1 ∧ ldi (pathGraph 6) = 1) ∧
    ((cycleGraph 6).dominationNumber = 2 ∧ dominion (cycleGraph 6) = 3 ∧
      eta (cycleGraph 6) = Real.logb 2 3 / 2 ∧
      flexibilityBase (cycleGraph 6) = Real.sqrt 3 ∧ dominionDensity (cycleGraph 6) = 1 / 2 ∧
      (cycleGraph 6).algebraicConnectivity = 1 ∧ sfi (cycleGraph 6) = Real.logb 2 3 / 2 ∧
      minDomOverlap (cycleGraph 6) = 0 ∧ rri (cycleGraph 6) = Real.sqrt 3 ∧
      maxDomLoad (cycleGraph 6) = 1 ∧ ldi (cycleGraph 6) = 3) ∧
    ((fanGraph 5).dominationNumber = 1 ∧ dominion (fanGraph 5) = 1 ∧ eta (fanGraph 5) = 0 ∧
      flexibilityBase (fanGraph 5) = 1 ∧ dominionDensity (fanGraph 5) = 1 / 6 ∧
      (fanGraph 5).algebraicConnectivity = (5 - Real.sqrt 5) / 2 ∧ sfi (fanGraph 5) = 0 ∧
      minDomOverlap (fanGraph 5) = 1 ∧ rri (fanGraph 5) = 0 ∧ maxDomLoad (fanGraph 5) = 1 ∧
      ldi (fanGraph 5) = 1) ∧
    ((wheelGraph 5).dominationNumber = 1 ∧ dominion (wheelGraph 5) = 1 ∧ eta (wheelGraph 5) = 0 ∧
      flexibilityBase (wheelGraph 5) = 1 ∧ dominionDensity (wheelGraph 5) = 1 / 6 ∧
      (wheelGraph 5).algebraicConnectivity = (7 - Real.sqrt 5) / 2 ∧ sfi (wheelGraph 5) = 0 ∧
      minDomOverlap (wheelGraph 5) = 1 ∧ rri (wheelGraph 5) = 0 ∧ maxDomLoad (wheelGraph 5) = 1 ∧
      ldi (wheelGraph 5) = 1) ∧
    ((SimpleGraph.starGraph (0 : Fin 6)).dominationNumber = 1 ∧
      dominion (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
      eta (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
      flexibilityBase (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
      dominionDensity (SimpleGraph.starGraph (0 : Fin 6)) = 1 / 6 ∧
      (SimpleGraph.starGraph (0 : Fin 6)).algebraicConnectivity = 1 ∧
      sfi (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
      minDomOverlap (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
      rri (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
      maxDomLoad (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
      ldi (SimpleGraph.starGraph (0 : Fin 6)) = 1) ∧
    ((binTree 6).dominationNumber = 2 ∧ dominion (binTree 6) = 2 ∧ eta (binTree 6) = 1 / 2 ∧
      flexibilityBase (binTree 6) = Real.sqrt 2 ∧ dominionDensity (binTree 6) = 1 / 3 ∧
      (3245 / 10000 : ℝ) < (binTree 6).algebraicConnectivity ∧
      (binTree 6).algebraicConnectivity < (3250 / 10000 : ℝ) ∧
      sfi (binTree 6) = (binTree 6).algebraicConnectivity / 2 ∧
      (162 / 1000 : ℝ) < sfi (binTree 6) ∧ sfi (binTree 6) < (163 / 1000 : ℝ) ∧
      minDomOverlap (binTree 6) = 1 / 2 ∧ rri (binTree 6) = Real.sqrt 2 / 2 ∧
      maxDomLoad (binTree 6) = 2 ∧ ldi (binTree 6) = 1) ∧
    ((ladderGraph 3).dominationNumber = 2 ∧ dominion (ladderGraph 3) = 3 ∧
      eta (ladderGraph 3) = Real.logb 2 3 / 2 ∧
      flexibilityBase (ladderGraph 3) = Real.sqrt 3 ∧ dominionDensity (ladderGraph 3) = 1 / 2 ∧
      (ladderGraph 3).algebraicConnectivity = 1 ∧ sfi (ladderGraph 3) = Real.logb 2 3 / 2 ∧
      minDomOverlap (ladderGraph 3) = 0 ∧ rri (ladderGraph 3) = Real.sqrt 3 ∧
      maxDomLoad (ladderGraph 3) = 1 ∧ ldi (ladderGraph 3) = 3) ∧
    ((prismGraph 3).dominationNumber = 2 ∧ dominion (prismGraph 3) = 9 ∧
      eta (prismGraph 3) = Real.logb 2 9 / 2 ∧
      flexibilityBase (prismGraph 3) = 3 ∧ dominionDensity (prismGraph 3) = 3 / 2 ∧
      (prismGraph 3).algebraicConnectivity = 2 ∧
      sfi (prismGraph 3) = 2 * (Real.logb 2 9 / 2) ∧
      minDomOverlap (prismGraph 3) = 0 ∧ rri (prismGraph 3) = 3 ∧
      maxDomLoad (prismGraph 3) = 3 ∧ ldi (prismGraph 3) = 3) ∧
    ((completeBipartiteGraph (Fin 3) (Fin 3)).dominationNumber = 2 ∧
      dominion (completeBipartiteGraph (Fin 3) (Fin 3)) = 9 ∧
      eta (completeBipartiteGraph (Fin 3) (Fin 3)) = Real.logb 2 9 / 2 ∧
      flexibilityBase (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 ∧
      dominionDensity (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 / 2 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).algebraicConnectivity = 3 ∧
      sfi (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 * (Real.logb 2 9 / 2) ∧
      minDomOverlap (completeBipartiteGraph (Fin 3) (Fin 3)) = 0 ∧
      rri (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 ∧
      maxDomLoad (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 ∧
      ldi (completeBipartiteGraph (Fin 3) (Fin 3)) = 3) :=
  ⟨robustness_k6, robustness_p6, robustness_c6, robustness_f6, robustness_w6, robustness_s6,
    robustness_t6, robustness_l3, robustness_pr3, robustness_k33⟩

/-! ### 4. Comparative Observations from Small Cases (`\ref{app:robustness-observations}`) -/

section ComparativeObservations

/-- Uniform rigidity across all six stars, wheels, and fans on `5` and `6` vertices
($S_5, W_5, F_5, S_6, W_6, F_6$): $\zeta = 1$, $\eta = 0$, $\mathrm{SFI} = 0$, $\omega = 1$,
$\mathrm{RRI} = 0$, $\tau = 1$, $\mathrm{LDI} = 1$. -/
theorem uniform_rigidity_stars_wheels_fans :
    (dominion (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
        eta (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
        sfi (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
        minDomOverlap (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
        rri (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
        maxDomLoad (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
        ldi (SimpleGraph.starGraph (0 : Fin 5)) = 1) ∧
      (dominion (wheelGraph 4) = 1 ∧ eta (wheelGraph 4) = 0 ∧ sfi (wheelGraph 4) = 0 ∧
        minDomOverlap (wheelGraph 4) = 1 ∧ rri (wheelGraph 4) = 0 ∧
        maxDomLoad (wheelGraph 4) = 1 ∧ ldi (wheelGraph 4) = 1) ∧
      (dominion (fanGraph 4) = 1 ∧ eta (fanGraph 4) = 0 ∧ sfi (fanGraph 4) = 0 ∧
        minDomOverlap (fanGraph 4) = 1 ∧ rri (fanGraph 4) = 0 ∧
        maxDomLoad (fanGraph 4) = 1 ∧ ldi (fanGraph 4) = 1) ∧
      (dominion (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
        eta (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
        sfi (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
        minDomOverlap (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
        rri (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
        maxDomLoad (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
        ldi (SimpleGraph.starGraph (0 : Fin 6)) = 1) ∧
      (dominion (wheelGraph 5) = 1 ∧ eta (wheelGraph 5) = 0 ∧ sfi (wheelGraph 5) = 0 ∧
        minDomOverlap (wheelGraph 5) = 1 ∧ rri (wheelGraph 5) = 0 ∧
        maxDomLoad (wheelGraph 5) = 1 ∧ ldi (wheelGraph 5) = 1) ∧
      (dominion (fanGraph 5) = 1 ∧ eta (fanGraph 5) = 0 ∧ sfi (fanGraph 5) = 0 ∧
        minDomOverlap (fanGraph 5) = 1 ∧ rri (fanGraph 5) = 0 ∧
        maxDomLoad (fanGraph 5) = 1 ∧ ldi (fanGraph 5) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, hζ, hη, _, _, _, hSFI, hω, hRRI, hτ, hLDI⟩ := robustness_s5
    exact ⟨hζ, hη, hSFI, hω, hRRI, hτ, hLDI⟩
  · obtain ⟨_, hζ, hη, _, _, _, hSFI, hω, hRRI, hτ, hLDI⟩ := robustness_w5
    exact ⟨hζ, hη, hSFI, hω, hRRI, hτ, hLDI⟩
  · obtain ⟨_, hζ, hη, _, _, _, hSFI, hω, hRRI, hτ, hLDI⟩ := robustness_f5
    exact ⟨hζ, hη, hSFI, hω, hRRI, hτ, hLDI⟩
  · obtain ⟨_, hζ, hη, _, _, _, hSFI, hω, hRRI, hτ, hLDI⟩ := robustness_s6
    exact ⟨hζ, hη, hSFI, hω, hRRI, hτ, hLDI⟩
  · obtain ⟨_, hζ, hη, _, _, _, hSFI, hω, hRRI, hτ, hLDI⟩ := robustness_w6
    exact ⟨hζ, hη, hSFI, hω, hRRI, hτ, hLDI⟩
  · obtain ⟨_, hζ, hη, _, _, _, hSFI, hω, hRRI, hτ, hLDI⟩ := robustness_f6
    exact ⟨hζ, hη, hSFI, hω, hRRI, hτ, hLDI⟩

/-- Separation between $P_6$ and $C_6$ at equal domination number $\gamma = 2$: $P_6$ is rigid
with $\zeta = 1$, $\omega = 1$, $\mathrm{SFI} = 0$, $\mathrm{RRI} = 0$, $\mathrm{LDI} = 1$, while
$C_6$ has $\zeta = 3$ pairwise disjoint minimum dominating sets, $\omega = 0$, strictly positive
$\mathrm{SFI}$ and $\mathrm{RRI}$, and $\mathrm{LDI} = 3$. -/
theorem path_six_vs_cycle_six :
    (pathGraph 6).dominationNumber = 2 ∧ (cycleGraph 6).dominationNumber = 2 ∧
      dominion (pathGraph 6) = 1 ∧ dominion (cycleGraph 6) = 3 ∧
      minDomOverlap (pathGraph 6) = 1 ∧ minDomOverlap (cycleGraph 6) = 0 ∧
      sfi (pathGraph 6) = 0 ∧ 0 < sfi (cycleGraph 6) ∧
      rri (pathGraph 6) = 0 ∧ 0 < rri (cycleGraph 6) ∧
      ldi (pathGraph 6) = 1 ∧ ldi (cycleGraph 6) = 3 ∧ ldi (pathGraph 6) < ldi (cycleGraph 6) := by
  obtain ⟨hγp, hζp, _, _, _, _, hSFIp, hωp, hRRIp, _, hLDIp⟩ := robustness_p6
  obtain ⟨hγc, hζc, _, _, _, _, hSFIc, hωc, hRRIc, _, hLDIc⟩ := robustness_c6
  have hlog_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hγp, hγc, hζp, hζc, hωp, hωc, hSFIp, ?_, hRRIp, ?_, hLDIp, hLDIc, ?_⟩
  · rw [hSFIc]; linarith
  · rw [hRRIc]; exact hsqrt_pos
  · rw [hLDIp, hLDIc]; norm_num

/-- Comparison of $\Pr_3$ and $K_{3,3}$: both achieve $\gamma = 2$, $\zeta = 9$, $\omega = 0$,
$\mathrm{RRI} = 3$, $\tau = 3$, and $\mathrm{LDI} = 3$, while algebraic connectivity strictly
separates them ($\lambda_2(\Pr_3) = 2 < 3 = \lambda_2(K_{3,3})$ and
$\mathrm{SFI}(\Pr_3) < \mathrm{SFI}(K_{3,3})$). -/
theorem prism_three_vs_k33_load_and_spectral :
    ((prismGraph 3).dominationNumber = 2 ∧
        (completeBipartiteGraph (Fin 3) (Fin 3)).dominationNumber = 2) ∧
      (dominion (prismGraph 3) = 9 ∧
        dominion (completeBipartiteGraph (Fin 3) (Fin 3)) = 9) ∧
      (minDomOverlap (prismGraph 3) = 0 ∧
        minDomOverlap (completeBipartiteGraph (Fin 3) (Fin 3)) = 0) ∧
      (rri (prismGraph 3) = 3 ∧
        rri (completeBipartiteGraph (Fin 3) (Fin 3)) = 3) ∧
      (maxDomLoad (prismGraph 3) = 3 ∧
        maxDomLoad (completeBipartiteGraph (Fin 3) (Fin 3)) = 3) ∧
      (ldi (prismGraph 3) = 3 ∧
        ldi (completeBipartiteGraph (Fin 3) (Fin 3)) = 3) ∧
      ((prismGraph 3).algebraicConnectivity = 2 ∧
        (completeBipartiteGraph (Fin 3) (Fin 3)).algebraicConnectivity = 3 ∧
        (prismGraph 3).algebraicConnectivity <
          (completeBipartiteGraph (Fin 3) (Fin 3)).algebraicConnectivity) ∧
      sfi (prismGraph 3) < sfi (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨hγp, hζp, _, _, _, hlamp, hSFIp, hωp, hRRIp, hτp, hLDIp⟩ := robustness_pr3
  obtain ⟨hγk, hζk, _, _, _, hlamk, hSFIk, hωk, hRRIk, hτk, hLDIk⟩ := robustness_k33
  have hlog_pos : 0 < Real.logb 2 9 := Real.logb_pos (by norm_num) (by norm_num)
  refine ⟨⟨hγp, hγk⟩, ⟨hζp, hζk⟩, ⟨hωp, hωk⟩, ⟨hRRIp, hRRIk⟩, ⟨hτp, hτk⟩, ⟨hLDIp, hLDIk⟩,
    ⟨hlamp, hlamk, by linarith⟩, ?_⟩
  rw [hSFIp, hSFIk]
  linarith

/-- Bundled comparative observations of Appendix `\ref{app:robustness-observations}`. -/
theorem app_robustness_observations :
    ((dominion (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
        eta (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
        sfi (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
        minDomOverlap (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
        rri (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
        maxDomLoad (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
        ldi (SimpleGraph.starGraph (0 : Fin 5)) = 1) ∧
      (dominion (wheelGraph 4) = 1 ∧ eta (wheelGraph 4) = 0 ∧ sfi (wheelGraph 4) = 0 ∧
        minDomOverlap (wheelGraph 4) = 1 ∧ rri (wheelGraph 4) = 0 ∧
        maxDomLoad (wheelGraph 4) = 1 ∧ ldi (wheelGraph 4) = 1) ∧
      (dominion (fanGraph 4) = 1 ∧ eta (fanGraph 4) = 0 ∧ sfi (fanGraph 4) = 0 ∧
        minDomOverlap (fanGraph 4) = 1 ∧ rri (fanGraph 4) = 0 ∧
        maxDomLoad (fanGraph 4) = 1 ∧ ldi (fanGraph 4) = 1) ∧
      (dominion (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
        eta (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
        sfi (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
        minDomOverlap (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
        rri (SimpleGraph.starGraph (0 : Fin 6)) = 0 ∧
        maxDomLoad (SimpleGraph.starGraph (0 : Fin 6)) = 1 ∧
        ldi (SimpleGraph.starGraph (0 : Fin 6)) = 1) ∧
      (dominion (wheelGraph 5) = 1 ∧ eta (wheelGraph 5) = 0 ∧ sfi (wheelGraph 5) = 0 ∧
        minDomOverlap (wheelGraph 5) = 1 ∧ rri (wheelGraph 5) = 0 ∧
        maxDomLoad (wheelGraph 5) = 1 ∧ ldi (wheelGraph 5) = 1) ∧
      (dominion (fanGraph 5) = 1 ∧ eta (fanGraph 5) = 0 ∧ sfi (fanGraph 5) = 0 ∧
        minDomOverlap (fanGraph 5) = 1 ∧ rri (fanGraph 5) = 0 ∧
        maxDomLoad (fanGraph 5) = 1 ∧ ldi (fanGraph 5) = 1)) ∧
    ((pathGraph 6).dominationNumber = 2 ∧ (cycleGraph 6).dominationNumber = 2 ∧
      dominion (pathGraph 6) = 1 ∧ dominion (cycleGraph 6) = 3 ∧
      minDomOverlap (pathGraph 6) = 1 ∧ minDomOverlap (cycleGraph 6) = 0 ∧
      sfi (pathGraph 6) = 0 ∧ 0 < sfi (cycleGraph 6) ∧
      rri (pathGraph 6) = 0 ∧ 0 < rri (cycleGraph 6) ∧
      ldi (pathGraph 6) = 1 ∧ ldi (cycleGraph 6) = 3 ∧ ldi (pathGraph 6) < ldi (cycleGraph 6)) ∧
    (((prismGraph 3).dominationNumber = 2 ∧
        (completeBipartiteGraph (Fin 3) (Fin 3)).dominationNumber = 2) ∧
      (dominion (prismGraph 3) = 9 ∧
        dominion (completeBipartiteGraph (Fin 3) (Fin 3)) = 9) ∧
      (minDomOverlap (prismGraph 3) = 0 ∧
        minDomOverlap (completeBipartiteGraph (Fin 3) (Fin 3)) = 0) ∧
      (rri (prismGraph 3) = 3 ∧
        rri (completeBipartiteGraph (Fin 3) (Fin 3)) = 3) ∧
      (maxDomLoad (prismGraph 3) = 3 ∧
        maxDomLoad (completeBipartiteGraph (Fin 3) (Fin 3)) = 3) ∧
      (ldi (prismGraph 3) = 3 ∧
        ldi (completeBipartiteGraph (Fin 3) (Fin 3)) = 3) ∧
      ((prismGraph 3).algebraicConnectivity = 2 ∧
        (completeBipartiteGraph (Fin 3) (Fin 3)).algebraicConnectivity = 3 ∧
        (prismGraph 3).algebraicConnectivity <
          (completeBipartiteGraph (Fin 3) (Fin 3)).algebraicConnectivity) ∧
      sfi (prismGraph 3) < sfi (completeBipartiteGraph (Fin 3) (Fin 3))) :=
  ⟨uniform_rigidity_stars_wheels_fans, path_six_vs_cycle_six,
    prism_three_vs_k33_load_and_spectral⟩

end ComparativeObservations

end Papers.arxiv_2601_03488
