module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucija Nora Farkaš, Sebastian Morel Balbi,
   Hrvoje Štefančić, István Zoltán Kiss, Vinko Zlatić, "Variance of the $SIS$ Epidemic on
   Networks: A Diffusion Approximation", arXiv:2607.03300 (v1),
   https://arxiv.org/abs/2607.03300v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03300.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CTMC Generator Identities, AME Conservation Laws, and Exact Jump Drift

Formalization of Sections 2.1–2.3 of Farkaš, Morel Balbi, Štefančić, Kiss, and Zlatić,
*Variance of the SIS Epidemic on Networks: A Diffusion Approximation* (`arXiv:2607.03300v1`):

1. **Section 2.1 (`sec:stochastic$SIS`)**: vertex-count conservation (`susCount_add_infCount`,
   `susCount_eq_card_sub_infCount`), network infection and recovery rates (`sum_infectRate_eq`,
   `sum_recoverRate_eq`), absorption of the all-susceptible state (`sisGenerator_allSusceptible`),
   half-edge conservation `X_{II} + 2 X_{SI} + X_{SS} = ∑_i k_i` (`halfEdge_conservation`), and
   compartment decompositions (`halfEdgeSI_eq_sum_compartment`, `halfEdgeSS_eq_sum_compartment`,
   `wedgeSSI_eq_sum_compartment`, `wedgeISI_eq_sum_compartment`).
2. **Section 2.2 (`sec:AME`)**: degree-resolved and macroscopic complementarity
   (`ame_infDegFrac_complement`, `ame_macroS_complement`), uniform recovery closure
   `γ_S = γ_I = γ` (`effGammaS_eq_gamma`, `effGammaI_eq_gamma`), discrete telescoping probability
   conservation (`sum_ameDriftS_add_ameDriftI`), and AME equation count (`ame_equation_count`).
3. **Section 2.3 (`sec:VarianceEquations`)**: 3D count vector `obsVec`, single-event jump vectors
   (`obsVec_infectFlip`, `obsVec_recoverFlip`), generator evaluation on `obsVec`
   (`generator_obsVec_eq_jumpSum`), unclosed 3D drift `eq:unclosed-drift` (`generator_susCount_eq`,
   `generator_halfEdgeSI_eq`, `generator_halfEdgeSS_eq`), and exact variance ODE `eq:dvars-jump`
   (`generator_susCount_variance_eq`).

## Main declarations

- `Papers.arxiv_2607_03300.susCount_add_infCount`,
  `Papers.arxiv_2607_03300.sum_infectRate_eq`,
  `Papers.arxiv_2607_03300.sum_recoverRate_eq`,
  `Papers.arxiv_2607_03300.sisGenerator_allSusceptible`,
  `Papers.arxiv_2607_03300.halfEdge_conservation`,
  `Papers.arxiv_2607_03300.halfEdgeSI_eq_sum_compartment`,
  `Papers.arxiv_2607_03300.halfEdgeSS_eq_sum_compartment`,
  `Papers.arxiv_2607_03300.wedgeSSI_eq_sum_compartment`,
  `Papers.arxiv_2607_03300.wedgeISI_eq_sum_compartment`.
- `Papers.arxiv_2607_03300.ame_infDegFrac_complement`,
  `Papers.arxiv_2607_03300.ame_macroS_complement`,
  `Papers.arxiv_2607_03300.effGammaS_eq_gamma`,
  `Papers.arxiv_2607_03300.effGammaI_eq_gamma`,
  `Papers.arxiv_2607_03300.sum_ameDriftS_add_ameDriftI`,
  `Papers.arxiv_2607_03300.ame_equation_count`.
- `Papers.arxiv_2607_03300.obsVec`,
  `Papers.arxiv_2607_03300.obsVec_infectFlip`,
  `Papers.arxiv_2607_03300.obsVec_recoverFlip`,
  `Papers.arxiv_2607_03300.generator_obsVec_eq_jumpSum`,
  `Papers.arxiv_2607_03300.generator_susCount_eq`,
  `Papers.arxiv_2607_03300.generator_halfEdgeSI_eq`,
  `Papers.arxiv_2607_03300.generator_halfEdgeSS_eq`,
  `Papers.arxiv_2607_03300.generator_susCount_variance_eq`.

## Source correspondence

- `MainForSubmission.tex` (`arXiv:2607.03300v1`): Section 2.1
  (`sec:stochastic$SIS`), Section 2.2 (`sec:AME`), and Section 2.3 (`sec:VarianceEquations`,
  Eqs. `eq:dvars-jump` and `eq:unclosed-drift`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03300

/-! ### Section 2.1: Exact Stochastic SIS Conservation and Rate Identities -/

private lemma card_filter_false_add_true {α : Type*} (s : Finset α) (p : α → Bool) :
    (s.filter (fun x ↦ p x = false)).card + (s.filter (fun x ↦ p x = true)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : (∑ x ∈ s, ((if p x = false then 1 else 0) + (if p x = true then 1 else 0))) =
      ∑ _x ∈ s, 1 := Finset.sum_congr rfl fun x _ ↦ by cases p x <;> simp
  rw [h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Susceptible and infected vertex counts sum to `|V|`. -/
theorem susCount_add_infCount {V : Type*} [Fintype V] (χ : SisConfig V) :
    susCount χ + infCount χ = Fintype.card V := by
  rw [susCount_def, infCount_def, card_filter_false_add_true, Finset.card_univ]

/-- Susceptible vertex count equals `|V| - N_I(χ)`. -/
theorem susCount_eq_card_sub_infCount {V : Type*} [Fintype V] (χ : SisConfig V) :
    susCount χ = Fintype.card V - infCount χ := by
  have h := susCount_add_infCount χ; omega

/-- Total network infection rate equals `β [SI]`. -/
theorem sum_infectRate_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (χ : SisConfig V) :
    ∑ i : V, infectRate G β χ i = β * (halfEdgeSI G χ : ℝ) := by
  rw [halfEdgeSI_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [infectRate_def]; cases hi : χ i <;> simp [hi]

/-- Total network recovery rate equals `γ N_I`. -/
theorem sum_recoverRate_eq {V : Type*} [Fintype V] (γ : ℝ) (χ : SisConfig V) :
    ∑ i : V, recoverRate γ χ i = γ * (infCount χ : ℝ) := by
  rw [infCount_def, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [recoverRate_def]; cases hi : χ i <;> simp [hi]

/-- The all-susceptible configuration `χ ≡ false` is absorbing (`L f(0) = 0`). -/
theorem sisGenerator_allSusceptible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (f : SisConfig V → ℝ) :
    sisGenerator G β γ f (fun _ ↦ false) = 0 := by
  rw [sisGenerator_def]
  have hinf : ∀ i : V, infectRate G β (fun _ ↦ false) i = 0 := fun i ↦ by
    rw [infectRate_def, infNeighbors_def]; simp
  have hrec : ∀ i : V, recoverRate γ (fun _ ↦ false) i = 0 := fun i ↦ by
    rw [recoverRate_def]; simp
  simp [hinf, hrec]

private lemma infNeighbors_add_susNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) (i : V) :
    infNeighbors G χ i + susNeighbors G χ i = G.degree i := by
  rw [susNeighbors_def, infNeighbors_def]
  have hle : ((G.neighborFinset i).filter (fun j ↦ χ j = true)).card ≤ G.degree i := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _
  omega

private lemma susNeighbors_eq_card_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) (i : V) :
    susNeighbors G χ i = ((G.neighborFinset i).filter (fun j ↦ χ j = false)).card := by
  have hsum : ((G.neighborFinset i).filter (fun j ↦ χ j = false)).card +
      infNeighbors G χ i = G.degree i := by
    rw [infNeighbors_def, card_filter_false_add_true, G.card_neighborFinset_eq_degree]
  have h2 := infNeighbors_add_susNeighbors G χ i; omega

private lemma sum_infected_susNeighbors_eq_halfEdgeSI {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) :
    (∑ i : V, if χ i = true then susNeighbors G χ i else 0) = halfEdgeSI G χ := by
  rw [halfEdgeSI_def]
  have h_lhs :
      (∑ i : V, if χ i = true then susNeighbors G χ i else 0) =
        ∑ i : V, ∑ j : V, if χ i = true ∧ G.Adj i j ∧ χ j = false then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : χ i = true
    · simp only [hi, ↓reduceIte, susNeighbors_eq_card_filter, Finset.card_filter]
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [SimpleGraph.mem_neighborFinset] at hj
        by_cases hxj : χ j = false <;> simp [hj, hxj]
      · intro j _ hj_not; simp only [SimpleGraph.mem_neighborFinset] at hj_not; simp [hj_not]
    · simp [hi]
  have h_rhs :
      (∑ j : V, if χ j = false then infNeighbors G χ j else 0) =
        ∑ j : V, ∑ i : V, if χ i = true ∧ G.Adj i j ∧ χ j = false then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : χ j = false
    · simp only [hj, ↓reduceIte, infNeighbors_def, Finset.card_filter]
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset j))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [SimpleGraph.mem_neighborFinset] at hi
        have hadj : G.Adj i j := (G.adj_comm i j).mpr hi
        by_cases hxi : χ i = true <;> simp [hadj, hxi]
      · intro i _ hi_not; simp only [SimpleGraph.mem_neighborFinset] at hi_not
        have hadj : ¬ G.Adj i j := fun h ↦ hi_not ((G.adj_comm i j).mp h); simp [hadj]
    · simp [hj]
  rw [h_lhs, h_rhs, Finset.sum_comm]

/-- Conservation of half-edges: `X_{II} + 2 X_{SI} + X_{SS} = ∑_{i ∈ V} k_i`. -/
theorem halfEdge_conservation {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) :
    halfEdgeII G χ + 2 * halfEdgeSI G χ + halfEdgeSS G χ = ∑ i : V, G.degree i := by
  have h_inf : halfEdgeII G χ + halfEdgeSI G χ =
      ∑ i : V, if χ i = true then G.degree i else 0 := by
    rw [halfEdgeII_def, ← sum_infected_susNeighbors_eq_halfEdgeSI, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [exact infNeighbors_add_susNeighbors G χ i; rfl]
  have h_sus : halfEdgeSI G χ + halfEdgeSS G χ =
      ∑ i : V, if χ i = false then G.degree i else 0 := by
    rw [halfEdgeSI_def, halfEdgeSS_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [exact infNeighbors_add_susNeighbors G χ i; rfl]
  calc
    halfEdgeII G χ + 2 * halfEdgeSI G χ + halfEdgeSS G χ
        = (halfEdgeII G χ + halfEdgeSI G χ) + (halfEdgeSI G χ + halfEdgeSS G χ) := by omega
    _ = ∑ i : V, ((if χ i = true then G.degree i else 0) +
          (if χ i = false then G.degree i else 0)) := by
        rw [h_inf, h_sus, ← Finset.sum_add_distrib]
    _ = ∑ i : V, G.degree i :=
        Finset.sum_congr rfl fun i _ ↦ by cases hi : χ i <;> simp

private lemma sum_susceptible_weight_eq_sum_compartment {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) (w : ℕ → ℕ → ℕ) :
    (∑ i : V, if χ i = false then w (G.degree i) (infNeighbors G χ i) else 0) =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        ∑ m ∈ Finset.range (k + 1), w k m * compartmentSCount G χ k m := by
  have h_vertex :
      (∑ i : V, if χ i = false then w (G.degree i) (infNeighbors G χ i) else 0) =
        ∑ i : V, ∑ k ∈ Finset.range (Fintype.card V + 1),
          ∑ m ∈ Finset.range (k + 1),
            if χ i = false ∧ G.degree i = k ∧ infNeighbors G χ i = m then w k m else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk_lt : G.degree i < Fintype.card V + 1 := by
      rw [← G.card_neighborFinset_eq_degree]; exact Nat.lt_succ_of_le (Finset.card_le_univ _)
    have hm_lt : infNeighbors G χ i < G.degree i + 1 := by
      have hle := infNeighbors_add_susNeighbors G χ i; omega
    rw [Finset.sum_eq_single (G.degree i)]
    · rw [Finset.sum_eq_single (infNeighbors G χ i)]
      · by_cases hi : χ i = false <;> simp [hi]
      · intro m _ hm_ne; simp [hm_ne.symm]
      · intro hm_not; exact False.elim (hm_not (Finset.mem_range.mpr hm_lt))
    · intro k _ hk_ne; refine Finset.sum_eq_zero fun m _ ↦ ?_; simp [hk_ne.symm]
    · intro hk_not; exact False.elim (hk_not (Finset.mem_range.mpr hk_lt))
  rw [h_vertex, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [compartmentSCount_def, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- Compartment decomposition `X_{SI} = ∑_k ∑_{m=0}^k m X_{S_{k,m}}`. -/
theorem halfEdgeSI_eq_sum_compartment {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) :
    halfEdgeSI G χ = ∑ k ∈ Finset.range (Fintype.card V + 1),
      ∑ m ∈ Finset.range (k + 1), m * compartmentSCount G χ k m := by
  rw [halfEdgeSI_def]; exact sum_susceptible_weight_eq_sum_compartment G χ (fun _ m ↦ m)

/-- Compartment decomposition `X_{SS} = ∑_k ∑_{m=0}^k (k - m) X_{S_{k,m}}`. -/
theorem halfEdgeSS_eq_sum_compartment {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) :
    halfEdgeSS G χ = ∑ k ∈ Finset.range (Fintype.card V + 1),
      ∑ m ∈ Finset.range (k + 1), (k - m) * compartmentSCount G χ k m := by
  rw [halfEdgeSS_def]
  simpa only [susNeighbors_def] using
    sum_susceptible_weight_eq_sum_compartment G χ (fun k m ↦ k - m)

/-- Compartment decomposition `[SSI] = ∑_k ∑_{m=0}^k m (k - m) X_{S_{k,m}}`. -/
theorem wedgeSSI_eq_sum_compartment {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) :
    wedgeSSI G χ = ∑ k ∈ Finset.range (Fintype.card V + 1),
      ∑ m ∈ Finset.range (k + 1), m * (k - m) * compartmentSCount G χ k m := by
  rw [wedgeSSI_def]
  simpa only [susNeighbors_def] using
    sum_susceptible_weight_eq_sum_compartment G χ (fun k m ↦ m * (k - m))

/-- Compartment decomposition `[ISI] = ∑_k ∑_{m=0}^k \binom{m}{2} X_{S_{k,m}}`. -/
theorem wedgeISI_eq_sum_compartment {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) :
    wedgeISI G χ = ∑ k ∈ Finset.range (Fintype.card V + 1),
      ∑ m ∈ Finset.range (k + 1), m.choose 2 * compartmentSCount G χ k m := by
  rw [wedgeISI_def]; exact sum_susceptible_weight_eq_sum_compartment G χ (fun _ m ↦ m.choose 2)

/-! ### Section 2.2: Gleeson Approximate Master Equation Identities -/

/-- Degree-resolved susceptible fraction `1 - ρ_k = ∑_{m=0}^k ϕ(S, m | k)`. -/
theorem ame_infDegFrac_complement {ϕS ϕI : ℕ → ℕ → ℝ} {k : ℕ}
    (hnorm : ∑ m ∈ Finset.range (k + 1), (ϕS k m + ϕI k m) = 1) :
    1 - ameInfDegFrac ϕI k = ∑ m ∈ Finset.range (k + 1), ϕS k m := by
  rw [ameInfDegFrac_def]; rw [Finset.sum_add_distrib] at hnorm; linarith

/-- Macroscopic susceptible fraction `ϕ(S) = 1 - ρ`. -/
theorem ame_macroS_complement {kMin kMax : ℕ} {P : ℕ → ℝ} {ϕS ϕI : ℕ → ℕ → ℝ}
    (hP : ∑ k ∈ Finset.Icc kMin kMax, P k = 1)
    (hnorm : ∀ k ∈ Finset.Icc kMin kMax, ∑ m ∈ Finset.range (k + 1), (ϕS k m + ϕI k m) = 1) :
    ameMacroS kMin kMax P ϕS = 1 - ameInfFrac kMin kMax P ϕI := by
  have hsum : ameMacroS kMin kMax P ϕS + ameInfFrac kMin kMax P ϕI = 1 := by
    rw [ameMacroS_def, ameInfFrac_def, ← Finset.sum_add_distrib]
    have hterm :
        (∑ k ∈ Finset.Icc kMin kMax, (ameJointS P ϕS k + P k * ameInfDegFrac ϕI k)) =
          ∑ k ∈ Finset.Icc kMin kMax, P k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ameJointS_def, ameInfDegFrac_def, ← mul_add, ← Finset.sum_add_distrib,
        hnorm k hk, mul_one]
    rw [hterm, hP]
  linarith

/-- Joint infected-degree conservation identity `ϕ(I, k) = P(k) - ϕ(S, k)` (Eq. (40) of
`arXiv:2607.03300v1`) when `∑_{m=0}^k (ϕ(S, m | k) + ϕ(I, m | k)) = 1`. -/
theorem ameJointI_eq_sub_ameJointS {P : ℕ → ℝ} {ϕS ϕI : ℕ → ℕ → ℝ} {k : ℕ}
    (hnorm : ∑ m ∈ Finset.range (k + 1), (ϕS k m + ϕI k m) = 1) :
    ameJointI P ϕI k = P k - ameJointS P ϕS k := by
  have hsum : ameJointS P ϕS k + ameJointI P ϕI k = P k := by
    rw [ameJointS_def, ameJointI_def, ← mul_add, ← Finset.sum_add_distrib, hnorm, mul_one]
  linarith

/-- Macroscopic half-edge conservation around susceptible vertices:
`ϕ([SI]) + ϕ([SS]) = ∑_{k=kMin}^{kMax} k ϕ(S, k)`. -/
theorem ameMacroSI_add_ameMacroSS_eq (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) :
    ameMacroSI kMin kMax P ϕS + ameMacroSS kMin kMax P ϕS =
      ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ameJointS P ϕS k := by
  rw [ameMacroSI_def, ameMacroSS_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∑ m ∈ Finset.range (k + 1), ((m : ℝ) * ϕS k m + ((k - m : ℕ) : ℝ) * ϕS k m) =
      (k : ℝ) * ∑ m ∈ Finset.range (k + 1), ϕS k m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
    rw [hsub]
    ring
  rw [ameJointS_def, ← mul_add, ← Finset.sum_add_distrib, hinner]
  ring

private lemma weighted_quotient_const {kMin kMax : ℕ} {P : ℕ → ℝ} {w R ϕ : ℕ → ℕ → ℝ} {γ : ℝ}
    (hR : ∀ k ∈ Finset.Icc kMin kMax, ∀ m ∈ Finset.range (k + 1), R k m = γ)
    (hdenom : ∑ k ∈ Finset.Icc kMin kMax,
      P k * ∑ m ∈ Finset.range (k + 1), w k m * ϕ k m ≠ 0) :
    (∑ k ∈ Finset.Icc kMin kMax, P k * ∑ m ∈ Finset.range (k + 1), w k m * R k m * ϕ k m) /
      (∑ k ∈ Finset.Icc kMin kMax, P k * ∑ m ∈ Finset.range (k + 1), w k m * ϕ k m) = γ := by
  have hnum :
      (∑ k ∈ Finset.Icc kMin kMax, P k * ∑ m ∈ Finset.range (k + 1), w k m * R k m * ϕ k m) =
      γ * (∑ k ∈ Finset.Icc kMin kMax, P k * ∑ m ∈ Finset.range (k + 1), w k m * ϕ k m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← mul_assoc, mul_comm γ (P k), mul_assoc]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hR k hk m hm]; ring
  rw [hnum, mul_div_cancel_right₀ _ hdenom]

/-- Under uniform node recovery rate `R_{k,m} = γ`, the effective rate `γ_S` equals `γ`. -/
theorem effGammaS_eq_gamma {kMin kMax : ℕ} {P : ℕ → ℝ} {R ϕI : ℕ → ℕ → ℝ} {γ : ℝ}
    (hR : ∀ k ∈ Finset.Icc kMin kMax, ∀ m ∈ Finset.range (k + 1), R k m = γ)
    (hdenom : ∑ k ∈ Finset.Icc kMin kMax,
      P k * ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * ϕI k m ≠ 0) :
    effGammaS kMin kMax P R ϕI = γ := by
  rw [effGammaS_def]; exact weighted_quotient_const hR hdenom

/-- Under uniform node recovery rate `R_{k,m} = γ`, the effective rate `γ_I` equals `γ`. -/
theorem effGammaI_eq_gamma {kMin kMax : ℕ} {P : ℕ → ℝ} {R ϕI : ℕ → ℕ → ℝ} {γ : ℝ}
    (hR : ∀ k ∈ Finset.Icc kMin kMax, ∀ m ∈ Finset.range (k + 1), R k m = γ)
    (hdenom : ∑ k ∈ Finset.Icc kMin kMax,
      P k * ∑ m ∈ Finset.range (k + 1), (m : ℝ) * ϕI k m ≠ 0) :
    effGammaI kMin kMax P R ϕI = γ := by
  rw [effGammaI_def]; exact weighted_quotient_const hR hdenom

private lemma sum_ame_shifts_zero (ϕ : ℕ → ℝ) (k : ℕ) :
    (∑ m ∈ Finset.range (k + 1),
      ((if m + 1 ≤ k then ((m + 1 : ℕ) : ℝ) * ϕ (m + 1) else 0) - (m : ℝ) * ϕ m)) = 0 ∧
    (∑ m ∈ Finset.range (k + 1),
      ((if 1 ≤ m then ((k - (m - 1) : ℕ) : ℝ) * ϕ (m - 1) else 0) -
        ((k - m : ℕ) : ℝ) * ϕ m)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
    have hkk : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
    simp only [hkk, ↓reduceIte, add_zero, Nat.cast_zero, zero_mul]
    have hcongr :
        (∑ m ∈ Finset.range k, if m + 1 ≤ k then ((m + 1 : ℕ) : ℝ) * ϕ (m + 1) else 0) =
          ∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) * ϕ (m + 1) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_range] at hm; simp [Nat.succ_le_of_lt hm]
    rw [hcongr, sub_self]
  · rw [Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ]; simp

/-- Discrete probability conservation for the AME system: for every degree `k`,
`∑_{m=0}^k (d/dt)(ϕ(S, m | k) + ϕ(I, m | k)) = 0`. -/
theorem sum_ameDriftS_add_ameDriftI (F R : ℕ → ℕ → ℝ) (βS γS βI γI : ℝ)
    (ϕS ϕI : ℕ → ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1),
      (ameDriftS F R βS γS ϕS ϕI k m + ameDriftI F R βI γI ϕS ϕI k m) = 0 := by
  rcases sum_ame_shifts_zero (ϕS k) k with ⟨hS1, hS2⟩
  rcases sum_ame_shifts_zero (ϕI k) k with ⟨hI1, hI2⟩
  have h_split :
      (∑ m ∈ Finset.range (k + 1),
        (ameDriftS F R βS γS ϕS ϕI k m + ameDriftI F R βI γI ϕS ϕI k m)) =
      γS * (∑ m ∈ Finset.range (k + 1),
        ((if m + 1 ≤ k then ((m + 1 : ℕ) : ℝ) * ϕS k (m + 1) else 0) - (m : ℝ) * ϕS k m)) +
      βS * (∑ m ∈ Finset.range (k + 1),
        ((if 1 ≤ m then ((k - (m - 1) : ℕ) : ℝ) * ϕS k (m - 1) else 0) -
          ((k - m : ℕ) : ℝ) * ϕS k m)) +
      γI * (∑ m ∈ Finset.range (k + 1),
        ((if m + 1 ≤ k then ((m + 1 : ℕ) : ℝ) * ϕI k (m + 1) else 0) - (m : ℝ) * ϕI k m)) +
      βI * (∑ m ∈ Finset.range (k + 1),
        ((if 1 ≤ m then ((k - (m - 1) : ℕ) : ℝ) * ϕI k (m - 1) else 0) -
          ((k - m : ℕ) : ℝ) * ϕI k m)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp hm
    simp only [ameDriftS_def, ameDriftI_def, hmk, ↓reduceIte]; ring
  rw [h_split, hS1, hS2, hI1, hI2]; ring

/-- Total number of differential equations in the AME system for `kMin ≤ k ≤ kMax`:
`2 ∑_{k = kMin}^{kMax} (k + 1) = (2 + kMax + kMin) (1 + kMax - kMin)`. -/
theorem ame_equation_count {kMin kMax : ℕ} (hk : kMin ≤ kMax) :
    2 * ∑ k ∈ Finset.Icc kMin kMax, (k + 1) = (2 + kMax + kMin) * (1 + kMax - kMin) := by
  induction kMax, hk using Nat.le_induction with
  | base =>
    have h1 : 1 + kMin - kMin = 1 := by omega
    simp only [Finset.Icc_self, Finset.sum_singleton, h1, mul_one]; omega
  | succ k hk ih =>
    have hIcc : Finset.Icc kMin (k + 1) = insert (k + 1) (Finset.Icc kMin k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set d := k - kMin
    have hsub1 : 1 + k - kMin = 1 + d := by omega
    have hsub2 : 1 + (k + 1) - kMin = 1 + d + 1 := by omega
    have hk_eq : k = kMin + d := (Nat.add_sub_of_le hk).symm
    have hmul : 2 * ((k + 1 + 1) + ∑ j ∈ Finset.Icc kMin k, (j + 1)) =
        2 * (∑ j ∈ Finset.Icc kMin k, (j + 1)) + 2 * (k + 2) := by ring
    rw [hmul, ih, hsub1, hsub2, hk_eq]; ring

/-! ### Section 2.3: Jump Increments, Unclosed 3D Drift, and Exact Variance ODE -/

/-- Three-dimensional macroscopic count vector `X(χ) = (X_S(χ), X_{SI}(χ), X_{SS}(χ))`. -/
@[expose]
def obsVec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : Fin 3 → ℝ :=
  ![(susCount χ : ℝ), (halfEdgeSI G χ : ℝ), (halfEdgeSS G χ : ℝ)]

@[simp]
theorem obsVec_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : obsVec G χ 0 = (susCount χ : ℝ) := rfl

@[simp]
theorem obsVec_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : obsVec G χ 1 = (halfEdgeSI G χ : ℝ) := rfl

@[simp]
theorem obsVec_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : obsVec G χ 2 = (halfEdgeSS G χ : ℝ) := rfl

private lemma susCount_infectFlip {V : Type*} [Fintype V] [DecidableEq V]
    {χ : SisConfig V} {i : V} (hi : χ i = false) :
    susCount (infectFlip χ i) + 1 = susCount χ := by
  rw [susCount_def, susCount_def]
  have hset :
      (Finset.univ.filter (fun j : V ↦ infectFlip χ i j = false)) =
        (Finset.univ.filter (fun j : V ↦ χ j = false)).erase i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      infectFlip_apply]
    by_cases hji : j = i <;> simp [hji]
  rw [hset, Finset.card_erase_add_one (by simp [hi])]

private lemma infNeighbors_infectFlip_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) (i : V) :
    infNeighbors G (infectFlip χ i) i = infNeighbors G χ i := by
  rw [infNeighbors_def, infNeighbors_def]; congr 1; ext j
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, infectFlip_apply]
  refine ⟨fun ⟨hadj, hxj⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, hxj⟩ ↦ ⟨hadj, ?_⟩⟩
  · have hne : j ≠ i := fun h ↦ G.loopless.irrefl i (h ▸ hadj); simpa [hne] using hxj
  · have hne : j ≠ i := fun h ↦ G.loopless.irrefl i (h ▸ hadj); simp [hne, hxj]

private lemma infNeighbors_infectFlip_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : SisConfig V} {i j : V}
    (hi : χ i = false) (hji : j ≠ i) :
    infNeighbors G (infectFlip χ i) j =
      infNeighbors G χ j + if G.Adj j i then 1 else 0 := by
  rw [infNeighbors_def, infNeighbors_def]
  by_cases hadj : G.Adj j i
  · simp only [hadj, ↓reduceIte]
    have hset :
        (G.neighborFinset j).filter (fun u ↦ infectFlip χ i u = true) =
          insert i ((G.neighborFinset j).filter (fun u ↦ χ u = true)) := by
      ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, infectFlip_apply,
        Finset.mem_insert]
      by_cases hui : u = i
      · subst hui; simp [hadj]
      · simp [hui]
    rw [hset, Finset.card_insert_of_notMem (by simp [hi])]
  · simp only [hadj, ↓reduceIte, add_zero]; congr 1; ext u
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, infectFlip_apply]
    by_cases hui : u = i
    · subst hui; simp [hadj]
    · simp [hui]

private lemma sum_sus_adj_eq_susNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : SisConfig V) (i : V) :
    (∑ j : V, if χ j = false ∧ G.Adj j i then 1 else 0) = susNeighbors G χ i := by
  rw [susNeighbors_eq_card_filter, Finset.card_filter]
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [SimpleGraph.mem_neighborFinset] at hj
    have hadj : G.Adj j i := (G.adj_comm i j).mp hj
    by_cases hxj : χ j = false <;> simp [hadj, hxj]
  · intro j _ hj_not; simp only [SimpleGraph.mem_neighborFinset] at hj_not
    have hadj : ¬ G.Adj j i := fun h ↦ hj_not ((G.adj_comm i j).mpr h); simp [hadj]

private lemma sum_univ_split_at {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℕ) (i : V) :
    ∑ j : V, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm

private lemma halfEdgeSI_infectFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : SisConfig V} {i : V} (hi : χ i = false) :
    halfEdgeSI G (infectFlip χ i) + infNeighbors G χ i =
      halfEdgeSI G χ + susNeighbors G χ i := by
  rw [halfEdgeSI_def, halfEdgeSI_def, ← sum_sus_adj_eq_susNeighbors G χ i,
    sum_univ_split_at _ i, sum_univ_split_at _ i, sum_univ_split_at _ i]
  have ht1 : (if infectFlip χ i i = false then infNeighbors G (infectFlip χ i) i else 0) = 0 := by
    simp
  have ht2 : (if χ i = false then infNeighbors G χ i else 0) = infNeighbors G χ i := by simp [hi]
  have ht3 : (if χ i = false ∧ G.Adj i i then 1 else 0) = 0 := by simp
  have hrest :
      (∑ j ∈ Finset.univ.erase i,
        if infectFlip χ i j = false then infNeighbors G (infectFlip χ i) j else 0) =
      (∑ j ∈ Finset.univ.erase i, if χ j = false then infNeighbors G χ j else 0) +
        ∑ j ∈ Finset.univ.erase i, if χ j = false ∧ G.Adj j i then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [infectFlip_apply, hji, ↓reduceIte]
    by_cases hxj : χ j = false
    · simp only [hxj, ↓reduceIte, true_and, infNeighbors_infectFlip_of_ne G hi hji]
    · simp [hxj]
  rw [ht1, ht2, ht3, zero_add, zero_add, hrest]; ac_rfl

private lemma halfEdgeSS_infectFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : SisConfig V} {i : V} (hi : χ i = false) :
    halfEdgeSS G (infectFlip χ i) + 2 * susNeighbors G χ i = halfEdgeSS G χ := by
  rw [halfEdgeSS_def, halfEdgeSS_def]
  have h2sus : 2 * susNeighbors G χ i =
      susNeighbors G χ i + ∑ j : V, if χ j = false ∧ G.Adj j i then 1 else 0 := by
    rw [sum_sus_adj_eq_susNeighbors G χ i]; omega
  rw [h2sus, sum_univ_split_at _ i, sum_univ_split_at _ i, sum_univ_split_at _ i]
  have ht1 : (if infectFlip χ i i = false then susNeighbors G (infectFlip χ i) i else 0) = 0 := by
    simp
  have ht2 : (if χ i = false ∧ G.Adj i i then 1 else 0) = 0 := by simp
  have ht3 : (if χ i = false then susNeighbors G χ i else 0) = susNeighbors G χ i := by simp [hi]
  have hrest :
      (∑ j ∈ Finset.univ.erase i,
        if infectFlip χ i j = false then susNeighbors G (infectFlip χ i) j else 0) +
        (∑ j ∈ Finset.univ.erase i, if χ j = false ∧ G.Adj j i then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, if χ j = false then susNeighbors G χ j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [infectFlip_apply, hji, ↓reduceIte]
    by_cases hxj : χ j = false
    · simp only [hxj, ↓reduceIte, true_and, susNeighbors_def,
        infNeighbors_infectFlip_of_ne G hi hji]
      by_cases hadj : G.Adj j i
      · simp only [hadj, ↓reduceIte]
        have hpos : 0 < susNeighbors G χ j := by
          rw [susNeighbors_eq_card_filter]
          exact Finset.card_pos.mpr ⟨i, by simp [SimpleGraph.mem_neighborFinset, hadj, hi]⟩
        rw [susNeighbors_def] at hpos; omega
      · simp [hadj]
    · simp [hxj]
  rw [ht1, ht2, ht3, zero_add, zero_add, ← hrest]; ac_rfl

/-- Exact 3D jump vector `X(χ^{i,+}) - X(χ) = ΔX_i^{S → I}` upon infecting vertex `i`. -/
theorem obsVec_infectFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : SisConfig V} {i : V} (hi : χ i = false) :
    obsVec G (infectFlip χ i) - obsVec G χ = jumpVecSI G χ i := by
  have h0 : (susCount (infectFlip χ i) : ℝ) + 1 = (susCount χ : ℝ) := by
    exact_mod_cast susCount_infectFlip hi
  have h1 : (halfEdgeSI G (infectFlip χ i) : ℝ) + (infNeighbors G χ i : ℝ) =
      (halfEdgeSI G χ : ℝ) + (susNeighbors G χ i : ℝ) := by
    exact_mod_cast halfEdgeSI_infectFlip G hi
  have h2 : (halfEdgeSS G (infectFlip χ i) : ℝ) + 2 * (susNeighbors G χ i : ℝ) =
      (halfEdgeSS G χ : ℝ) := by
    exact_mod_cast halfEdgeSS_infectFlip G hi
  ext a
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.sub_apply, obsVec_zero, obsVec_one,
      obsVec_two, jumpVecSI_zero, jumpVecSI_one, jumpVecSI_two, susInd_false hi, one_mul] <;>
    linarith

/-- Exact 3D jump vector `X(χ^{i,-}) - X(χ) = ΔX_i^{I → S}` upon recovering vertex `i`. -/
theorem obsVec_recoverFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : SisConfig V} {i : V} (hi : χ i = true) :
    obsVec G (recoverFlip χ i) - obsVec G χ = jumpVecIS G χ i := by
  set χ' := recoverFlip χ i
  have hχ'i : χ' i = false := by simp [χ']
  have hback : infectFlip χ' i = χ := by
    ext j; simp only [χ', infectFlip_apply, recoverFlip_apply]
    split_ifs with hji <;> [subst hji; rfl]; exact hi.symm
  have hstep := obsVec_infectFlip G hχ'i
  rw [hback] at hstep
  have hm : infNeighbors G χ' i = infNeighbors G χ i := by
    rw [← hback, infNeighbors_infectFlip_self]
  have hmbar : susNeighbors G χ' i = susNeighbors G χ i := by
    rw [susNeighbors_def, susNeighbors_def, hm]
  ext a
  have ha := congr_fun hstep a
  simp only [Pi.sub_apply] at ha ⊢
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, jumpVecIS_zero, jumpVecIS_one,
      jumpVecIS_two, jumpVecSI_zero, jumpVecSI_one, jumpVecSI_two, susInd_true hi,
      susInd_false hχ'i, hm, hmbar] at ha ⊢ <;> linarith

/-- Generator action on the 3D observable vector decomposed into infection and recovery jumps. -/
theorem generator_obsVec_eq_jumpSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (χ : SisConfig V) (a : Fin 3) :
    sisGenerator G β γ (fun η ↦ obsVec G η a) χ =
      ∑ i : V, jumpRateSI G β χ i * jumpVecSI G χ i a +
        ∑ i : V, jumpRateIS γ * jumpVecIS G χ i a := by
  rw [sisGenerator_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hi : χ i
    · have hjump := congr_fun (obsVec_infectFlip G hi) a
      simp only [Pi.sub_apply] at hjump
      rw [infectRate_def, jumpRateSI_def, susInd_false hi, hjump]; ring
    · rw [infectRate_def, susInd_true hi, mul_zero, zero_mul, zero_mul]
      have h0 : jumpVecSI G χ i a = 0 := by fin_cases a <;> simp [hi]
      rw [h0, mul_zero]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hi : χ i
    · rw [recoverRate_def, infInd_false hi, mul_zero, zero_mul]
      have h0 : jumpVecIS G χ i a = 0 := by fin_cases a <;> simp [hi]
      rw [h0, mul_zero]
    · have hjump := congr_fun (obsVec_recoverFlip G hi) a
      simp only [Pi.sub_apply] at hjump
      rw [recoverRate_def, jumpRateIS_def, infInd_true hi, hjump]; ring

/-- First component of `eq:unclosed-drift`: `L X_S(χ) = -β X_{SI}(χ) + γ X_I(χ)`. -/
theorem generator_susCount_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (χ : SisConfig V) :
    sisGenerator G β γ (fun η ↦ (susCount η : ℝ)) χ =
      -β * (halfEdgeSI G χ : ℝ) + γ * (infCount χ : ℝ) := by
  have h0 := generator_obsVec_eq_jumpSum G β γ χ 0
  simp only [obsVec_zero, jumpVecSI_zero, jumpVecIS_zero] at h0
  have h1 : (∑ i : V, jumpRateSI G β χ i * (susInd χ i * (-1))) =
      -(∑ i : V, infectRate G β χ i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [jumpRateSI_def, infectRate_def]; ring
  have h2 : (∑ i : V, jumpRateIS γ * ((1 - susInd χ i) * 1)) =
      ∑ i : V, recoverRate γ χ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : 1 - susInd χ i = infInd χ i := by have h := susInd_add_infInd χ i; linarith
    rw [jumpRateIS_def, recoverRate_def, hcomp, mul_one]
  rw [h0, h1, h2, sum_infectRate_eq, sum_recoverRate_eq]; ring

private lemma nat_sq_eq_two_choose_two_add (m : ℕ) :
    (m : ℝ) * (m : ℝ) = 2 * (m.choose 2 : ℝ) + (m : ℝ) := by
  have hnat : m * m = 2 * m.choose 2 + m := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    cases m with | zero => simp | succ k => simp only [Nat.add_sub_cancel, Nat.mul_succ]
  exact_mod_cast hnat

/-- Second component of `eq:unclosed-drift`:
`L X_{SI}(χ) = β ([SSI] - 2[ISI] - X_{SI}) + γ (X_{II} - X_{SI})`. -/
theorem generator_halfEdgeSI_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (χ : SisConfig V) :
    sisGenerator G β γ (fun η ↦ (halfEdgeSI G η : ℝ)) χ =
      β * ((wedgeSSI G χ : ℝ) - 2 * (wedgeISI G χ : ℝ) - (halfEdgeSI G χ : ℝ)) +
        γ * ((halfEdgeII G χ : ℝ) - (halfEdgeSI G χ : ℝ)) := by
  have h1 := generator_obsVec_eq_jumpSum G β γ χ 1
  simp only [obsVec_one, jumpVecSI_one, jumpVecIS_one] at h1
  have h_inf :
      (∑ i : V, jumpRateSI G β χ i *
        (susInd χ i * ((susNeighbors G χ i : ℝ) - (infNeighbors G χ i : ℝ)))) =
      β * ((wedgeSSI G χ : ℝ) - 2 * (wedgeISI G χ : ℝ) - (halfEdgeSI G χ : ℝ)) := by
    rw [wedgeSSI_def, wedgeISI_def, halfEdgeSI_def]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jumpRateSI_def]
    cases hi : χ i
    · simp only [hi, susInd_false, ↓reduceIte]
      have hsq := nat_sq_eq_two_choose_two_add (infNeighbors G χ i)
      calc
        β * (infNeighbors G χ i : ℝ) *
            (1 * ((susNeighbors G χ i : ℝ) - (infNeighbors G χ i : ℝ)))
            = β * ((infNeighbors G χ i : ℝ) * (susNeighbors G χ i : ℝ) -
                (infNeighbors G χ i : ℝ) * (infNeighbors G χ i : ℝ)) := by ring
        _ = β * ((infNeighbors G χ i : ℝ) * (susNeighbors G χ i : ℝ) -
              2 * ((infNeighbors G χ i).choose 2 : ℝ) - (infNeighbors G χ i : ℝ)) := by
            rw [hsq]; ring
    · simp [hi]
  have h_rec :
      (∑ i : V, jumpRateIS γ *
        ((1 - susInd χ i) * ((infNeighbors G χ i : ℝ) - (susNeighbors G χ i : ℝ)))) =
      γ * ((halfEdgeII G χ : ℝ) - (halfEdgeSI G χ : ℝ)) := by
    rw [← sum_infected_susNeighbors_eq_halfEdgeSI G χ, halfEdgeII_def]
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jumpRateIS_def]; cases hi : χ i <;> simp [hi]
  rw [h1, h_inf, h_rec]

/-- Third component of `eq:unclosed-drift`: `L X_{SS}(χ) = -2β [SSI] + 2γ X_{SI}`. -/
theorem generator_halfEdgeSS_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (χ : SisConfig V) :
    sisGenerator G β γ (fun η ↦ (halfEdgeSS G η : ℝ)) χ =
      -2 * β * (wedgeSSI G χ : ℝ) + 2 * γ * (halfEdgeSI G χ : ℝ) := by
  have h2 := generator_obsVec_eq_jumpSum G β γ χ 2
  simp only [obsVec_two, jumpVecSI_two, jumpVecIS_two] at h2
  have h_inf :
      (∑ i : V, jumpRateSI G β χ i * (susInd χ i * (-2 * (susNeighbors G χ i : ℝ)))) =
        -2 * β * (wedgeSSI G χ : ℝ) := by
    rw [wedgeSSI_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jumpRateSI_def]
    cases hi : χ i
    · simp only [hi, susInd_false, ↓reduceIte, Nat.cast_mul]; ring
    · simp [hi]
  have h_rec :
      (∑ i : V, jumpRateIS γ * ((1 - susInd χ i) * (2 * (susNeighbors G χ i : ℝ)))) =
        2 * γ * (halfEdgeSI G χ : ℝ) := by
    rw [← sum_infected_susNeighbors_eq_halfEdgeSI G χ, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jumpRateIS_def]
    cases hi : χ i
    · simp [hi]
    · simp only [hi, susInd_true, ↓reduceIte]; ring
  rw [h2, h_inf, h_rec]

private lemma generator_susCount_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (χ : SisConfig V) :
    sisGenerator G β γ (fun η ↦ (susCount η : ℝ) ^ 2) χ =
      β * (halfEdgeSI G χ : ℝ) * (-2 * (susCount χ : ℝ) + 1) +
        γ * (infCount χ : ℝ) * (2 * (susCount χ : ℝ) + 1) := by
  rw [sisGenerator_def]
  have h_inf :
      (∑ i : V, infectRate G β χ i *
        ((susCount (infectFlip χ i) : ℝ) ^ 2 - (susCount χ : ℝ) ^ 2)) =
      β * (halfEdgeSI G χ : ℝ) * (-2 * (susCount χ : ℝ) + 1) := by
    rw [← sum_infectRate_eq G β χ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hi : χ i
    · have h0 : (susCount (infectFlip χ i) : ℝ) + 1 = (susCount χ : ℝ) := by
        exact_mod_cast susCount_infectFlip hi
      have hsub : (susCount (infectFlip χ i) : ℝ) = (susCount χ : ℝ) - 1 := by linarith
      rw [hsub]; ring
    · rw [infectRate_def, susInd_true hi]; ring
  have h_rec :
      (∑ i : V, recoverRate γ χ i *
        ((susCount (recoverFlip χ i) : ℝ) ^ 2 - (susCount χ : ℝ) ^ 2)) =
      γ * (infCount χ : ℝ) * (2 * (susCount χ : ℝ) + 1) := by
    rw [← sum_recoverRate_eq γ χ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hi : χ i
    · rw [recoverRate_def, infInd_false hi]; ring
    · have h0 := congr_fun (obsVec_recoverFlip G hi) 0
      simp only [Pi.sub_apply, obsVec_zero, jumpVecIS_zero, susInd_true hi] at h0
      have hadd : (susCount (recoverFlip χ i) : ℝ) = (susCount χ : ℝ) + 1 := by linarith
      rw [hadd]; ring
  rw [h_inf, h_rec]

private lemma sum_centered_mul_const {V : Type*} [Fintype V] [DecidableEq V]
    {w : SisConfig V → ℝ} (hw : ∑ χ : SisConfig V, w χ = 1) (f : SisConfig V → ℝ) (c : ℝ) :
    (∑ χ : SisConfig V, w χ * (f χ - ∑ η : SisConfig V, w η * f η) * c) = 0 := by
  have h1 : (∑ χ : SisConfig V, w χ * (f χ - ∑ η : SisConfig V, w η * f η) * c) =
      ((∑ χ : SisConfig V, w χ * f χ) -
        (∑ χ : SisConfig V, w χ) * (∑ η : SisConfig V, w η * f η)) * c := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ by ring
  rw [h1, hw]; ring

/-- Exact variance evolution identity (`eq:dvars-jump`): for any normalized state distribution `w`,
`E_w[L(S^2) - 2⟨S⟩ L(S)] = β⟨[SI]⟩ - 2β Cov_w(S, [SI]) + γ⟨I⟩ - 2γ Var_w(S)`. -/
theorem generator_susCount_variance_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) {w : SisConfig V → ℝ}
    (hw : ∑ χ : SisConfig V, w χ = 1) :
    let μS := ∑ η : SisConfig V, w η * (susCount η : ℝ)
    ∑ χ : SisConfig V, w χ *
      (sisGenerator G β γ (fun η ↦ (susCount η : ℝ) ^ 2) χ -
        2 * μS * sisGenerator G β γ (fun η ↦ (susCount η : ℝ)) χ) =
    β * (∑ χ : SisConfig V, w χ * (halfEdgeSI G χ : ℝ)) -
      2 * β * (∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) *
        ((halfEdgeSI G χ : ℝ) - ∑ η : SisConfig V, w η * (halfEdgeSI G η : ℝ))) +
      γ * (∑ χ : SisConfig V, w χ * (infCount χ : ℝ)) -
      2 * γ * (∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) ^ 2) := by
  intro μS
  set μSI := ∑ η : SisConfig V, w η * (halfEdgeSI G η : ℝ)
  have h_cov :
      (∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) * ((halfEdgeSI G χ : ℝ) - μSI)) =
        ∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) * (halfEdgeSI G χ : ℝ) := by
    have hdiff :
        (∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) * ((halfEdgeSI G χ : ℝ) - μSI)) -
          (∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) * (halfEdgeSI G χ : ℝ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hcongr :
          (∑ χ : SisConfig V,
            (w χ * ((susCount χ : ℝ) - μS) * ((halfEdgeSI G χ : ℝ) - μSI) -
              w χ * ((susCount χ : ℝ) - μS) * (halfEdgeSI G χ : ℝ))) =
          ∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) * (-μSI) :=
        Finset.sum_congr rfl fun χ _ ↦ by ring
      rw [hcongr, sum_centered_mul_const hw (fun χ ↦ (susCount χ : ℝ)) (-μSI)]
    linarith
  have h_var :
      (∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) * (infCount χ : ℝ)) =
        -(∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) ^ 2) := by
    have hdiff :
        (∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) * (infCount χ : ℝ)) +
          (∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) ^ 2) = 0 := by
      rw [← Finset.sum_add_distrib]
      have hcongr :
          (∑ χ : SisConfig V,
            (w χ * ((susCount χ : ℝ) - μS) * (infCount χ : ℝ) +
              w χ * ((susCount χ : ℝ) - μS) ^ 2)) =
          ∑ χ : SisConfig V, w χ * ((susCount χ : ℝ) - μS) * ((Fintype.card V : ℝ) - μS) := by
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        have hcard : (susCount χ : ℝ) + (infCount χ : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast susCount_add_infCount χ
        rw [← hcard]; ring
      rw [hcongr, sum_centered_mul_const hw (fun χ ↦ (susCount χ : ℝ)) ((Fintype.card V : ℝ) - μS)]
    linarith
  rw [h_cov]
  have h_ptwise :
      (∑ χ : SisConfig V, w χ *
        (sisGenerator G β γ (fun η ↦ (susCount η : ℝ) ^ 2) χ -
          2 * μS * sisGenerator G β γ (fun η ↦ (susCount η : ℝ)) χ)) =
      ∑ χ : SisConfig V,
        (β * (w χ * (halfEdgeSI G χ : ℝ)) -
          2 * β * (w χ * ((susCount χ : ℝ) - μS) * (halfEdgeSI G χ : ℝ)) +
          γ * (w χ * (infCount χ : ℝ)) +
          2 * γ * (w χ * ((susCount χ : ℝ) - μS) * (infCount χ : ℝ))) :=
    Finset.sum_congr rfl fun χ _ ↦ by
      rw [generator_susCount_sq_eq, generator_susCount_eq]; ring
  rw [h_ptwise, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h_var]
  ring

end Papers.arxiv_2607_03300
