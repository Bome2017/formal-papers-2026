module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles", arXiv:2607.22211,
   https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mathematical Framework for Closed-Loop Generative Selection

Formalization of Section 2 (`\S 2.1`–`\S 2.3`) of Konstantin Fackeldey and Christof Schütte,
*Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles* (`arXiv:2607.22211`):
chemical space, fitness objective, population space, fitness levels,
absorbing/transient decomposition and hitting times, monotonicity and
absorption under elitism, the generative selection transition step, uniform positivity, and the
Markov-chain
formulations on the augmented state space and on
full adaptive histories.

## Main declarations

- **Spaces and fitness (`\S 2.1`)**:
  - `Population`: $N$-element subsets $\Omega_N = \{P \subseteq \mathcal{X} :
    |P| = N\}$ with `Fintype`, `DecidableEq`, discrete `MeasurableSpace`, discrete topology, and
    `Nonempty` instance when $N \le |\mathcal{X}|$.
  - `optimalFitness`, `targetSet`, `eliteFitness`:
    $\varphi^* = \max_{x \in \mathcal{X}} \varphi(x)$,
    $\mathcal{N}_\varepsilon = \{x \in \mathcal{X} : \varphi(x) \ge \varphi^* - \varepsilon\}$, and
    $f(P) = \max_{x \in P} \varphi(x)$.
- **Fitness levels, absorbing sets, and elitism (`\S 2.2`)**:
  - `fitnessImage`, `numLevels`, `levelVal`, `targetLevel`, `levelSet`, `escapeSet`, `level`,
    `levelNat`, `exists_population_at_level_of_le`: distinct fitness values
    $v_0 < \dots < v_{L-1} = \varphi^*$, level sets $L_j$, escape sets $A_k^+$, and capped level
    $\ell(P) \le K(\varepsilon)$.
  - `OmegaStar`, `OmegaTrans`, `hittingTime`, `levelHittingTime`: absorbing set
    $\Omega^*$, transient set $\Omega^{\mathrm{trans}}$, and hitting time $\tau_\varepsilon$.
  - `monotone_level_and_absorbing`: almost-sure monotonicity of $\ell(P_t)$ and
    absorption of $\Omega^*$ under elitism.
- **Algorithm 1 and Markov formulations (`\S 2.3`)**:
  - `IsTopN`, `defaultTopN`, `eliteFitness_eq_max_of_isTopN`,
    `eliteFitness_le_of_isTopN`, `apply_le_eliteFitness_of_isTopN`, `stepPMF`, `stepKernel`:
    i.i.d.\ proposal sampling via `ProbabilityTheory.prodPMF`, top-$N$ elitist selection, and
    one-step transition kernel.
  - `HasUniformFloor`, `HasUniformFloor.card_mul_le_one`,
    `HasUniformFloor.exists_uniform_mixture`: uniform positivity floor
    $\alpha \le 1 / |\mathcal{X}|$ and mixture decomposition.
  - `ProbDistSpace`, `GenKernelSpace`, `genKernelToPMF`, `AugmentedState`,
    `augmentedStepKernel`, `augmentedChainLaw`, `isMarkovChain_augmentedChain`,
    `ae_eliteFitness_mono_augmentedChain`: compact Polish
    probability-distribution space, augmented state space $(P_t, G_t)$, Markov property, and
    almost-sure elitism.
  - `adaptiveStepKernel`, `adaptivePathLaw`, `ae_eliteFitness_mono_adaptivePathLaw`:
    Ionescu–Tulcea path law and almost-sure elitism for arbitrary history-dependent generative
    kernels.

## Source correspondence

`paper-FINAL-for-SubmissionArxiv.tex` (`\S 2.1`–`\S 2.3`, lines
262–454):
- `\S 2.1`: `Population`, `optimalFitness`, `targetSet`, `eliteFitness`,
  `IsTopN`, `defaultTopN`.
- `\S 2.2`: `fitnessImage`, `numLevels`, `levelVal`, `targetLevel`, `levelSet`,
  `escapeSet`, `level`, `levelNat`, `OmegaStar`, `OmegaTrans`, `hittingTime`, `levelHittingTime`,
  `monotone_level_and_absorbing`.
- `\S 2.3`:
  `HasUniformFloor`, `stepPMF`, `stepKernel`, `ProbDistSpace`, `GenKernelSpace`,
  `AugmentedState`, `augmentedStepKernel`, `augmentedChainLaw`, `isMarkovChain_augmentedChain`,
  `adaptivePathLaw`.

## Formalization Notes

None (indices in `Fin (numLevels φ)` are $0$-based rather than $1$-based as in the paper's
$\{1, \dots, L\}$ notation).
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_22211

/-! ### 1. Chemical space, fitness, and populations -/

section Population

/-- A population of size $N$ in a finite chemical space $X$ is an $N$-element subset of $X$. -/
def Population (X : Type*) (N : ℕ) : Type _ :=
  {P : Finset X // P.card = N}
/-- Fintype instance on `Population X N`. -/
noncomputable instance instFintypePopulation (X : Type*) [Fintype X] (N : ℕ) :
    Fintype (Population X N) :=
  let _ := Classical.decEq X
  inferInstanceAs (Fintype {P : Finset X // P.card = N})
/-- Decidable equality on `Population X N`. -/
instance instDecidableEqPopulation (X : Type*) [DecidableEq X] (N : ℕ) :
    DecidableEq (Population X N) := inferInstanceAs (DecidableEq {P : Finset X // P.card = N})
/-- Discrete topology on `Population X N`. -/
instance instTopologicalSpacePopulation (X : Type*) (N : ℕ) :
    TopologicalSpace (Population X N) := ⊥
/-- Witness that `Population X N` carries the discrete topology. -/
instance instDiscreteTopologyPopulation (X : Type*) (N : ℕ) :
    DiscreteTopology (Population X N) := ⟨rfl⟩
/-- Discrete measurable space `⊤` on `Population X N`. -/
instance instMeasurableSpacePopulation (X : Type*) (N : ℕ) :
    MeasurableSpace (Population X N) := ⊤
/-- Witness that `Population X N` is a discrete measurable space. -/
instance instDiscreteMeasurableSpacePopulation (X : Type*) (N : ℕ) :
    DiscreteMeasurableSpace (Population X N) := ⟨fun _ ↦ trivial⟩
/-- Borel compatibility for the discrete topology and measurable space on `Population X N`. -/
instance instBorelSpacePopulation (X : Type*) (N : ℕ) :
    BorelSpace (Population X N) := ⟨borel_eq_top_of_discrete.symm⟩

/-- When $N \le |X|$, the population space $\Omega_N$ is nonempty. -/
theorem nonempty_population_of_le {X : Type*} [Fintype X] {N : ℕ}
    (h : N ≤ Fintype.card X) : Nonempty (Population X N) := by
  obtain ⟨P, -, hP⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset X)) (by simpa using h)
  exact ⟨⟨P, hP⟩⟩
/-- Nonemptiness of `Population X N` when `N ≤ Fintype.card X`. -/
instance instNonemptyPopulation (X : Type*) [Fintype X] (N : ℕ)
    [h : Fact (N ≤ Fintype.card X)] : Nonempty (Population X N) :=
  nonempty_population_of_le h.out

variable {X : Type*} {N : ℕ}
/-- Extensionality for populations by their underlying finsets. -/
@[ext] theorem Population.ext {P Q : Population X N} (h : P.1 = Q.1) : P = Q := Subtype.ext h
@[simp] theorem Population.card_val (P : Population X N) : P.1.card = N := P.2
/-- Every population of positive size $N \ge 1$ has a nonempty underlying finset. -/
theorem Population.val_nonempty [NeZero N] (P : Population X N) : P.1.Nonempty :=
  Finset.card_pos.mp (by rw [P.2]; exact NeZero.pos N)

end Population

section Fitness

section GlobalFitness
variable {X : Type*} [Fintype X] [Nonempty X]
/-- Global maximum fitness $\varphi^* = \max_{x \in X} \varphi(x)$ on finite nonempty $X$. -/
def optimalFitness (φ : X → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty φ
lemma optimalFitness_def (φ : X → ℝ) :
    optimalFitness φ = Finset.univ.sup' Finset.univ_nonempty φ := rfl
/-- Every element $x \in X$ has fitness at most $\varphi^*$. -/
theorem le_optimalFitness (φ : X → ℝ) (x : X) : φ x ≤ optimalFitness φ :=
  Finset.le_sup' φ (Finset.mem_univ x)
/-- $\varphi^* \le c$ if and only if $\varphi(x) \le c$ for all $x \in X$. -/
theorem optimalFitness_le_iff {φ : X → ℝ} {c : ℝ} :
    optimalFitness φ ≤ c ↔ ∀ x : X, φ x ≤ c := by simp [optimalFitness_def]
/-- There exists a global maximizer $x \in X$ achieving $\varphi(x) = \varphi^*$. -/
theorem exists_eq_optimalFitness (φ : X → ℝ) : ∃ x : X, φ x = optimalFitness φ := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
  exact ⟨x, hx.symm⟩
/-- The $\varepsilon$-target set $\mathcal{N}_\varepsilon = \{x \in X : \varphi(x) \ge
\varphi^* - \varepsilon\}$. -/
def targetSet (φ : X → ℝ) (ε : ℝ) : Set X := {x : X | optimalFitness φ - ε ≤ φ x}
lemma targetSet_def (φ : X → ℝ) (ε : ℝ) :
    targetSet φ ε = {x : X | optimalFitness φ - ε ≤ φ x} := rfl
@[simp, grind =] lemma mem_targetSet_iff {φ : X → ℝ} {ε : ℝ} {x : X} :
    x ∈ targetSet φ ε ↔ optimalFitness φ - ε ≤ φ x := Iff.rfl
/-- For $\varepsilon \ge 0$, the target set $\mathcal{N}_\varepsilon$ is nonempty. -/
theorem targetSet_nonempty (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) : (targetSet φ ε).Nonempty := by
  obtain ⟨x, hx⟩ := exists_eq_optimalFitness φ
  exact ⟨x, by simp [hx, hε]⟩
end GlobalFitness

section EliteFitness
variable {X : Type*} {N : ℕ} [NeZero N]
/-- The elite fitness $f(P) = \max_{x \in P} \varphi(x)$ of a nonempty population $P$. -/
def eliteFitness (φ : X → ℝ) (P : Population X N) : ℝ := P.1.sup' (Population.val_nonempty P) φ
lemma eliteFitness_def (φ : X → ℝ) (P : Population X N) :
    eliteFitness φ P = P.1.sup' (Population.val_nonempty P) φ := rfl
/-- Every member $x \in P$ satisfies $\varphi(x) \le f(P)$. -/
theorem le_eliteFitness (φ : X → ℝ) {P : Population X N} {x : X} (hx : x ∈ P.1) :
    φ x ≤ eliteFitness φ P := Finset.le_sup' φ hx
/-- $f(P) \le c$ if and only if $\varphi(x) \le c$ for all $x \in P$. -/
theorem eliteFitness_le_iff {φ : X → ℝ} {P : Population X N} {c : ℝ} :
    eliteFitness φ P ≤ c ↔ ∀ x ∈ P.1, φ x ≤ c := by simp [eliteFitness_def]
/-- The elite fitness $f(P)$ never exceeds the global optimum $\varphi^*$. -/
theorem eliteFitness_le_optimalFitness [Fintype X] [Nonempty X] (φ : X → ℝ)
    (P : Population X N) : eliteFitness φ P ≤ optimalFitness φ :=
  eliteFitness_le_iff.mpr fun x _ ↦ le_optimalFitness φ x
/-- There exists an elite member $x \in P$ achieving $\varphi(x) = f(P)$. -/
theorem exists_mem_eliteFitness (φ : X → ℝ) (P : Population X N) :
    ∃ x ∈ P.1, φ x = eliteFitness φ P := by
  obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' (Population.val_nonempty P) φ
  exact ⟨x, hx, hfx.symm⟩
end EliteFitness

end Fitness

/-! ### 2. Fitness levels, absorbing sets, and elitism -/

section FitnessLevelsBasic
variable {X : Type*} [Fintype X]

/-- The finset of distinct values attained by $\varphi$ on $X$. -/
noncomputable def fitnessImage (φ : X → ℝ) : Finset ℝ :=
  let _ := Classical.decEq ℝ
  Finset.univ.image φ
lemma fitnessImage_def (φ : X → ℝ) :
    fitnessImage φ = let _ := Classical.decEq ℝ; Finset.univ.image φ := rfl
@[simp] lemma mem_fitnessImage_iff {φ : X → ℝ} {v : ℝ} :
    v ∈ fitnessImage φ ↔ ∃ x : X, φ x = v := by
  classical
  simp [fitnessImage_def]
/-- When $X$ is nonempty, the image of $\varphi$ is nonempty. -/
theorem fitnessImage_nonempty [Nonempty X] (φ : X → ℝ) : (fitnessImage φ).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨φ x, mem_fitnessImage_iff.mpr ⟨x, rfl⟩⟩
/-- The number $L = |\varphi(X)|$ of distinct fitness levels. -/
noncomputable def numLevels (φ : X → ℝ) : ℕ := (fitnessImage φ).card
lemma numLevels_def (φ : X → ℝ) : numLevels φ = (fitnessImage φ).card := rfl
/-- When $X$ is nonempty, there is at least one distinct fitness level. -/
instance instNeZeroNumLevels [Nonempty X] (φ : X → ℝ) : NeZero (numLevels φ) :=
  ⟨Nat.ne_of_gt (Finset.card_pos.mpr (fitnessImage_nonempty φ))⟩
/-- The strictly increasing enumeration $v_0 < v_1 < \dots < v_{L-1}$ of distinct fitness
values of $\varphi$. -/
noncomputable def levelVal (φ : X → ℝ) : Fin (numLevels φ) → ℝ :=
  (fitnessImage φ).orderEmbOfFin rfl
lemma levelVal_def (φ : X → ℝ) : levelVal φ = (fitnessImage φ).orderEmbOfFin rfl := rfl
/-- Level values are strictly increasing in the level index. -/
theorem strictMono_levelVal (φ : X → ℝ) : StrictMono (levelVal φ) :=
  ((fitnessImage φ).orderEmbOfFin rfl).strictMono
/-- Distinct level indices map to distinct fitness values. -/
theorem levelVal_inj (φ : X → ℝ) : Function.Injective (levelVal φ) :=
  (strictMono_levelVal φ).injective
lemma levelVal_le_iff {φ : X → ℝ} {i j : Fin (numLevels φ)} :
    levelVal φ i ≤ levelVal φ j ↔ i ≤ j := (strictMono_levelVal φ).le_iff_le
lemma levelVal_lt_iff {φ : X → ℝ} {i j : Fin (numLevels φ)} :
    levelVal φ i < levelVal φ j ↔ i < j := (strictMono_levelVal φ).lt_iff_lt
/-- Every level value belongs to `fitnessImage φ`. -/
theorem levelVal_mem_fitnessImage (φ : X → ℝ) (j : Fin (numLevels φ)) :
    levelVal φ j ∈ fitnessImage φ := Finset.orderEmbOfFin_mem (fitnessImage φ) rfl j
/-- Every level value lies in the range of $\varphi$. -/
theorem levelVal_mem_range (φ : X → ℝ) (j : Fin (numLevels φ)) :
    levelVal φ j ∈ Set.range φ := mem_fitnessImage_iff.mp (levelVal_mem_fitnessImage φ j)
/-- The range of `levelVal φ` equals the range of $\varphi$. -/
theorem range_levelVal_eq (φ : X → ℝ) : Set.range (levelVal φ) = Set.range φ := by
  have h : Set.range (levelVal φ) = ↑(fitnessImage φ) :=
    Finset.range_orderEmbOfFin (fitnessImage φ) (rfl : (fitnessImage φ).card = numLevels φ)
  rw [h]; ext v; simp
/-- Every element $x \in X$ has fitness equal to `levelVal φ j` for some level $j$. -/
theorem exists_eq_levelVal (φ : X → ℝ) (x : X) :
    ∃ j : Fin (numLevels φ), φ x = levelVal φ j := by
  obtain ⟨j, hj⟩ := (range_levelVal_eq φ).ge ⟨x, rfl⟩
  exact ⟨j, hj.symm⟩
/-- The level set $L_j = \{x \in X : \varphi(x) = v_j\}$. -/
def levelSet (φ : X → ℝ) (j : Fin (numLevels φ)) : Set X := {x : X | φ x = levelVal φ j}
lemma levelSet_def (φ : X → ℝ) (j : Fin (numLevels φ)) :
    levelSet φ j = {x : X | φ x = levelVal φ j} := rfl
@[simp, grind =] lemma mem_levelSet_iff {φ : X → ℝ} {j : Fin (numLevels φ)} {x : X} :
    x ∈ levelSet φ j ↔ φ x = levelVal φ j := Iff.rfl
/-- Every level set $L_j$ is nonempty. -/
theorem levelSet_nonempty (φ : X → ℝ) (j : Fin (numLevels φ)) : (levelSet φ j).Nonempty :=
  levelVal_mem_range φ j
/-- The escape set $A_k^+ = \{y \in X : \varphi(y) > v_k\}$ strictly fitter than level $k$. -/
def escapeSet (φ : X → ℝ) (k : Fin (numLevels φ)) : Set X := {y : X | levelVal φ k < φ y}
lemma escapeSet_def (φ : X → ℝ) (k : Fin (numLevels φ)) :
    escapeSet φ k = {y : X | levelVal φ k < φ y} := rfl
@[simp, grind =] lemma mem_escapeSet_iff {φ : X → ℝ} {k : Fin (numLevels φ)} {y : X} :
    y ∈ escapeSet φ k ↔ levelVal φ k < φ y := Iff.rfl
/-- The escape set $A_k^+$ equals $\bigcup_{j > k} L_j$. -/
theorem escapeSet_eq_biUnion_levelSet (φ : X → ℝ) (k : Fin (numLevels φ)) :
    escapeSet φ k = ⋃ (j : Fin (numLevels φ)) (_ : k < j), levelSet φ j := by
  ext y; simp only [mem_escapeSet_iff, Set.mem_iUnion, mem_levelSet_iff, exists_prop]
  constructor
  · intro hy; obtain ⟨j, hj⟩ := exists_eq_levelVal φ y
    exact ⟨j, levelVal_lt_iff.mp (hj ▸ hy), hj⟩
  · rintro ⟨j, hkj, hj⟩; rw [hj, levelVal_lt_iff]; exact hkj
end FitnessLevelsBasic

section FitnessLevelsTarget
variable {X : Type*} [Fintype X] [Nonempty X]

/-- The top fitness-level index $L - 1 \in \mathrm{Fin}(L)$. -/
noncomputable def lastLevel (φ : X → ℝ) : Fin (numLevels φ) :=
  ⟨numLevels φ - 1, Nat.sub_lt (NeZero.pos (numLevels φ)) Nat.one_pos⟩
lemma lastLevel_def (φ : X → ℝ) :
    lastLevel φ = ⟨numLevels φ - 1, Nat.sub_lt (NeZero.pos (numLevels φ)) Nat.one_pos⟩ := rfl
/-- Every level index is at most `lastLevel φ`. -/
theorem le_lastLevel (φ : X → ℝ) (j : Fin (numLevels φ)) : j ≤ lastLevel φ :=
  Nat.le_sub_one_of_lt j.2
/-- The largest level value equals the global optimal fitness $\varphi^*$. -/
theorem levelVal_last_eq_optimalFitness (φ : X → ℝ) :
    levelVal φ (lastLevel φ) = optimalFitness φ := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := levelVal_mem_range φ (lastLevel φ)
    rw [← hx]; exact le_optimalFitness φ x
  · obtain ⟨x, hx⟩ := exists_eq_optimalFitness φ
    obtain ⟨j, hj⟩ := exists_eq_levelVal φ x
    rw [← hx, hj]; exact (strictMono_levelVal φ).monotone (le_lastLevel φ j)
/-- The first fitness-level index $K(\varepsilon)$ meeting $\varphi^* - \varepsilon$ (for
$\varepsilon \ge 0$; defaults to `lastLevel φ` for $\varepsilon < 0$). -/
noncomputable def targetLevel (φ : X → ℝ) (ε : ℝ) : Fin (numLevels φ) :=
  let _ := Classical.decPred
    (fun j : Fin (numLevels φ) ↦ optimalFitness φ - ε ≤ levelVal φ j)
  let s := Finset.univ.filter
    (fun j : Fin (numLevels φ) ↦ optimalFitness φ - ε ≤ levelVal φ j)
  if hs : s.Nonempty then s.min' hs else lastLevel φ
lemma targetLevel_def (φ : X → ℝ) (ε : ℝ) :
    targetLevel φ ε =
      let _ := Classical.decPred
        (fun j : Fin (numLevels φ) ↦ optimalFitness φ - ε ≤ levelVal φ j)
      let s := Finset.univ.filter
        (fun j : Fin (numLevels φ) ↦ optimalFitness φ - ε ≤ levelVal φ j)
      if hs : s.Nonempty then s.min' hs else lastLevel φ := rfl
private theorem targetLevel_filter_nonempty (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    let _ := Classical.decPred
      (fun j : Fin (numLevels φ) ↦ optimalFitness φ - ε ≤ levelVal φ j)
    (Finset.univ.filter
      (fun j : Fin (numLevels φ) ↦ optimalFitness φ - ε ≤ levelVal φ j)).Nonempty :=
  ⟨lastLevel φ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [levelVal_last_eq_optimalFitness]; linarith⟩⟩
/-- For $\varepsilon \ge 0$, the target level satisfies $\varphi^* - \varepsilon \le
v_{K(\varepsilon)}$. -/
theorem optimalFitness_sub_le_levelVal_targetLevel (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    optimalFitness φ - ε ≤ levelVal φ (targetLevel φ ε) := by
  rw [targetLevel_def]; dsimp only; split_ifs with hs
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
  · exact absurd (targetLevel_filter_nonempty φ hε) hs
/-- For $\varepsilon \ge 0$, $K(\varepsilon) \le j$ iff $\varphi^* - \varepsilon \le v_j$. -/
theorem targetLevel_le_iff (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {j : Fin (numLevels φ)} :
    targetLevel φ ε ≤ j ↔ optimalFitness φ - ε ≤ levelVal φ j := by
  constructor
  · intro hle
    exact (optimalFitness_sub_le_levelVal_targetLevel φ hε).trans
      ((strictMono_levelVal φ).monotone hle)
  · intro hj
    rw [targetLevel_def]; dsimp only; split_ifs with hs
    · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact absurd (targetLevel_filter_nonempty φ hε) hs
/-- For $\varepsilon \ge 0$, $j < K(\varepsilon)$ iff $v_j < \varphi^* - \varepsilon$. -/
theorem lt_targetLevel_iff (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {j : Fin (numLevels φ)} :
    j < targetLevel φ ε ↔ levelVal φ j < optimalFitness φ - ε := by
  rw [← not_le, targetLevel_le_iff φ hε, not_le]
/-- For $\varepsilon \ge 0$, the target set equals $\bigcup_{j \ge K(\varepsilon)} L_j$. -/
theorem targetSet_eq_biUnion_levelSet (φ : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    targetSet φ ε = ⋃ (j : Fin (numLevels φ)) (_ : targetLevel φ ε ≤ j), levelSet φ j := by
  ext x; simp only [mem_targetSet_iff, Set.mem_iUnion, mem_levelSet_iff, exists_prop]
  constructor
  · intro hx; obtain ⟨j, hj⟩ := exists_eq_levelVal φ x
    exact ⟨j, (targetLevel_le_iff φ hε).mpr (hj ▸ hx), hj⟩
  · rintro ⟨j, hKj, hj⟩; rw [hj]; exact (targetLevel_le_iff φ hε).mp hKj
end FitnessLevelsTarget

section PopulationLevels
variable {X : Type*} [Fintype X] {N : ℕ}

/-- The elite fitness of any positive-size population lies in `fitnessImage φ`. -/
theorem eliteFitness_mem_fitnessImage (φ : X → ℝ) [NeZero N] (P : Population X N) :
    eliteFitness φ P ∈ fitnessImage φ := by
  obtain ⟨x, -, hx⟩ := exists_mem_eliteFitness φ P
  exact mem_fitnessImage_iff.mpr ⟨x, hx⟩
/-- Rank $j \in \mathrm{Fin}(L)$ of $f(P)$ among distinct fitness values of $\varphi$. -/
noncomputable def eliteRank (φ : X → ℝ) [NeZero N] (P : Population X N) : Fin (numLevels φ) :=
  ((fitnessImage φ).orderIsoOfFin rfl).symm ⟨eliteFitness φ P, eliteFitness_mem_fitnessImage φ P⟩
lemma eliteRank_def (φ : X → ℝ) [NeZero N] (P : Population X N) :
    eliteRank φ P =
      ((fitnessImage φ).orderIsoOfFin rfl).symm
        ⟨eliteFitness φ P, eliteFitness_mem_fitnessImage φ P⟩ := rfl
@[simp] theorem levelVal_eliteRank (φ : X → ℝ) [NeZero N] (P : Population X N) :
    levelVal φ (eliteRank φ P) = eliteFitness φ P := by
  rw [levelVal_def, eliteRank_def, ← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (((fitnessImage φ).orderIsoOfFin rfl).apply_symm_apply _)
theorem eliteRank_le_iff {φ : X → ℝ} [NeZero N] {P Q : Population X N} :
    eliteRank φ P ≤ eliteRank φ Q ↔ eliteFitness φ P ≤ eliteFitness φ Q := by
  rw [← levelVal_le_iff, levelVal_eliteRank, levelVal_eliteRank]
theorem eliteRank_eq_iff {φ : X → ℝ} [NeZero N] {P : Population X N} {j : Fin (numLevels φ)} :
    eliteRank φ P = j ↔ eliteFitness φ P = levelVal φ j := by
  rw [← levelVal_eliteRank φ P, (levelVal_inj φ).eq_iff, eq_comm]
/-- The absorbing set $\Omega^* = \{P \in \Omega_N : \ell(P) = K(\varepsilon)\}$. -/
def OmegaStar [Nonempty X] (φ : X → ℝ) (ε : ℝ) (N : ℕ) [NeZero N] : Set (Population X N) :=
  {P : Population X N | min (targetLevel φ ε) (eliteRank φ P) = targetLevel φ ε}
/-- The transient set $\Omega^{\mathrm{trans}} = \Omega_N \setminus \Omega^*$. -/
def OmegaTrans [Nonempty X] (φ : X → ℝ) (ε : ℝ) (N : ℕ) [NeZero N] : Set (Population X N) :=
  (OmegaStar φ ε N)ᶜ

variable [Nonempty X] [NeZero N]
/-- The fitness level $\ell(P) = \min(K(\varepsilon), \mathrm{rank}(f(P)))$ capped at
$K(\varepsilon)$. -/
noncomputable def level (φ : X → ℝ) (ε : ℝ) (P : Population X N) : Fin (numLevels φ) :=
  min (targetLevel φ ε) (eliteRank φ P)
lemma level_def (φ : X → ℝ) (ε : ℝ) (P : Population X N) :
    level φ ε P = min (targetLevel φ ε) (eliteRank φ P) := rfl
/-- Natural-number value of `level`. -/
noncomputable def levelNat (φ : X → ℝ) (ε : ℝ) (P : Population X N) : ℕ := (level φ ε P).1
lemma levelNat_def (φ : X → ℝ) (ε : ℝ) (P : Population X N) :
    levelNat φ ε P = (level φ ε P).1 := rfl
/-- Every population level is capped above by the target level $K(\varepsilon)$. -/
theorem level_le_targetLevel (φ : X → ℝ) (ε : ℝ) (P : Population X N) :
    level φ ε P ≤ targetLevel φ ε := min_le_left _ _
/-- Every population level is bounded above by the uncapped elite rank. -/
theorem level_le_eliteRank (φ : X → ℝ) (ε : ℝ) (P : Population X N) :
    level φ ε P ≤ eliteRank φ P := min_le_right _ _
/-- Natural-number population level is at most `(targetLevel φ ε).1`. -/
theorem levelNat_le_targetLevel (φ : X → ℝ) (ε : ℝ) (P : Population X N) :
    levelNat φ ε P ≤ (targetLevel φ ε).1 := level_le_targetLevel φ ε P
/-- Monotonicity of `level` with respect to `eliteFitness`. -/
theorem level_le_level_of_eliteFitness_le {φ : X → ℝ} (ε : ℝ) {P Q : Population X N}
    (h : eliteFitness φ P ≤ eliteFitness φ Q) : level φ ε P ≤ level φ ε Q :=
  min_le_min_left _ (eliteRank_le_iff.mpr h)
/-- If $P_0 \in \Omega_N$ satisfies $\ell(P_0) \le k \le K(\varepsilon)$, then there exists a
population $P \in \Omega_N$ at exact level $\ell(P) = k$. -/
theorem exists_population_at_level_of_le (φ : X → ℝ) (ε : ℝ) {P₀ : Population X N}
    {k : Fin (numLevels φ)} (hP₀ : level φ ε P₀ ≤ k) (hk : k ≤ targetLevel φ ε) :
    ∃ P : Population X N, level φ ε P = k := by
  classical
  rcases eq_or_lt_of_le hP₀ with hEq | hLt
  · exact ⟨P₀, hEq⟩
  · have hP₀_lt_K : level φ ε P₀ < targetLevel φ ε := lt_of_lt_of_le hLt hk
    have hlt_K : eliteRank φ P₀ < targetLevel φ ε := by
      by_contra! hle; exact hP₀_lt_K.not_ge (by rw [level_def, min_eq_left hle])
    have hrank : eliteRank φ P₀ = level φ ε P₀ := (min_eq_right hlt_K.le).symm
    have hfit_lt : eliteFitness φ P₀ < levelVal φ k := by
      rw [← levelVal_eliteRank φ P₀, levelVal_lt_iff]; exact hrank ▸ hLt
    obtain ⟨x, hx⟩ := levelSet_nonempty φ k; rw [mem_levelSet_iff] at hx
    have hx_not_mem : x ∉ P₀.1 := fun hxP ↦ ((le_eliteFitness φ hxP).trans_lt hfit_lt).ne hx
    obtain ⟨z, hz⟩ := Population.val_nonempty P₀
    have hx_not_erase : x ∉ P₀.1.erase z := fun h ↦ hx_not_mem (Finset.erase_subset z P₀.1 h)
    let Pset : Finset X := insert x (P₀.1.erase z)
    have hcard : Pset.card = N := by
      rw [Finset.card_insert_of_notMem hx_not_erase, Finset.card_erase_of_mem hz, P₀.2]
      exact Nat.sub_add_cancel (NeZero.pos N)
    let P : Population X N := ⟨Pset, hcard⟩
    refine ⟨P, ?_⟩
    have hfitP : eliteFitness φ P = levelVal φ k := by
      apply le_antisymm
      · rw [eliteFitness_le_iff]; intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy_erase
        · exact hx.le
        · exact ((le_eliteFitness φ (Finset.erase_subset z P₀.1 hy_erase)).trans_lt hfit_lt).le
      · rw [← hx]; exact le_eliteFitness φ (Finset.mem_insert_self x _)
    rw [level_def, eliteRank_eq_iff.mpr hfitP, min_eq_right hk]

lemma OmegaStar_def (φ : X → ℝ) (ε : ℝ) :
    OmegaStar φ ε N = {P : Population X N | level φ ε P = targetLevel φ ε} := rfl
lemma OmegaTrans_def (φ : X → ℝ) (ε : ℝ) : OmegaTrans φ ε N = (OmegaStar φ ε N)ᶜ := rfl
@[simp, grind =] lemma mem_OmegaStar_iff {φ : X → ℝ} {ε : ℝ} {P : Population X N} :
    P ∈ OmegaStar φ ε N ↔ level φ ε P = targetLevel φ ε := Iff.rfl
@[simp, grind =] lemma mem_OmegaTrans_iff {φ : X → ℝ} {ε : ℝ} {P : Population X N} :
    P ∈ OmegaTrans φ ε N ↔ level φ ε P ≠ targetLevel φ ε := Iff.rfl
/-- For $\varepsilon \ge 0$, $P \in \Omega^*$ if and only if $f(P) \ge \varphi^* - \varepsilon$. -/
theorem mem_OmegaStar_iff_eliteFitness {φ : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (P : Population X N) : P ∈ OmegaStar φ ε N ↔ optimalFitness φ - ε ≤ eliteFitness φ P := by
  rw [mem_OmegaStar_iff, level_def, min_eq_left_iff, targetLevel_le_iff φ hε, levelVal_eliteRank]
theorem mem_OmegaTrans_iff_eliteFitness {φ : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (P : Population X N) : P ∈ OmegaTrans φ ε N ↔ eliteFitness φ P < optimalFitness φ - ε := by
  rw [OmegaTrans_def, Set.mem_compl_iff, mem_OmegaStar_iff_eliteFitness hε, not_le]
theorem mem_OmegaTrans_iff_level_lt {φ : X → ℝ} {ε : ℝ} (P : Population X N) :
    P ∈ OmegaTrans φ ε N ↔ level φ ε P < targetLevel φ ε := by
  rw [mem_OmegaTrans_iff, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨level_le_targetLevel φ ε P, h⟩, fun h ↦ h.2⟩
/-- The hitting time $\tau_\varepsilon = \inf\{t \ge 0 : P_t \in \Omega^*\}$. -/
noncomputable def hittingTime {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter Pseq (OmegaStar φ ε N) 0
lemma hittingTime_def {Ω : Type*} (φ : X → ℝ) (ε : ℝ) (Pseq : ℕ → Ω → Population X N) :
    hittingTime φ ε Pseq = MeasureTheory.hittingAfter Pseq (OmegaStar φ ε N) 0 := rfl
@[simp] lemma hittingTime_apply {Ω : Type*} (φ : X → ℝ) (ε : ℝ) (Pseq : ℕ → Ω → Population X N)
    (ω : Ω) : hittingTime φ ε Pseq ω = MeasureTheory.hittingAfter Pseq (OmegaStar φ ε N) 0 ω := rfl
/-- The hitting time $\inf\{t \ge 0 : \ell(P_t) \ge k\}$ of fitness level $k$. -/
noncomputable def levelHittingTime {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (k : ℕ) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun t ω ↦ levelNat φ ε (Pseq t ω)) (Set.Ici k) 0
lemma levelHittingTime_def {Ω : Type*} (φ : X → ℝ) (ε : ℝ) (Pseq : ℕ → Ω → Population X N)
    (k : ℕ) : levelHittingTime φ ε Pseq k =
      MeasureTheory.hittingAfter (fun t ω ↦ levelNat φ ε (Pseq t ω)) (Set.Ici k) 0 := rfl
@[simp] lemma levelHittingTime_apply {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (k : ℕ) (ω : Ω) : levelHittingTime φ ε Pseq k ω =
      MeasureTheory.hittingAfter (fun t ω ↦ levelNat φ ε (Pseq t ω)) (Set.Ici k) 0 ω := rfl
/-- The target hitting time $\tau_\varepsilon$ coincides with `levelHittingTime` at
`K(ε)`. -/
theorem hittingTime_eq_levelHittingTime_targetLevel {Ω : Type*} (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) :
    hittingTime φ ε Pseq = levelHittingTime φ ε Pseq (targetLevel φ ε).1 := by
  ext ω
  have hmem (t : ℕ) :
      Pseq t ω ∈ OmegaStar φ ε N ↔ levelNat φ ε (Pseq t ω) ∈ Set.Ici (targetLevel φ ε).1 := by
    simp only [mem_OmegaStar_iff, Set.mem_Ici, levelNat_def]
    exact ⟨fun h ↦ h ▸ le_rfl,
      fun h ↦ le_antisymm (level_le_targetLevel φ ε (Pseq t ω)) (Fin.le_def.mpr h)⟩
  have hset : {i : ℕ | 0 ≤ i ∧ Pseq i ω ∈ OmegaStar φ ε N} =
      {i : ℕ | 0 ≤ i ∧ levelNat φ ε (Pseq i ω) ∈ Set.Ici (targetLevel φ ε).1} := by
    ext t; simp [hmem]
  simp only [hittingTime_apply, levelHittingTime_apply, MeasureTheory.hittingAfter_def]
  split_ifs with h1 h2 h2
  · rw [hset]
  · obtain ⟨j, hj0, hj⟩ := h1; exact absurd ⟨j, hj0, (hmem j).mp hj⟩ h2
  · obtain ⟨j, hj0, hj⟩ := h2; exact absurd ⟨j, hj0, (hmem j).mpr hj⟩ h1
  · rfl
/-- Pathwise monotonicity of `levelNat` and absorption of `OmegaStar` under non-decreasing elite
fitness. -/
theorem monotone_levelNat_of_eliteFitness_le_succ {φ : X → ℝ} (ε : ℝ)
    (p : ℕ → Population X N) (hmono : ∀ t : ℕ, eliteFitness φ (p t) ≤ eliteFitness φ (p (t + 1))) :
    Monotone (fun t ↦ levelNat φ ε (p t)) ∧
      ∀ t s : ℕ, t ≤ s → p t ∈ OmegaStar φ ε N → p s ∈ OmegaStar φ ε N := by
  have hfit : Monotone (fun t ↦ eliteFitness φ (p t)) := monotone_nat_of_le_succ hmono
  have hlev : Monotone (fun t ↦ level φ ε (p t)) :=
    fun t s hts ↦ level_le_level_of_eliteFitness_le ε (hfit hts)
  refine ⟨fun t s hts ↦ hlev hts, fun t s hts ht ↦ ?_⟩
  rw [mem_OmegaStar_iff] at ht ⊢
  exact le_antisymm (level_le_targetLevel φ ε (p s)) (ht ▸ hlev hts)
/-- Under elitism (`f(P_{t+1}) ≥ f(P_t)` a.s.), the level sequence `t ↦ levelNat φ ε (Pseq t ω)`
is non-decreasing almost surely, and `OmegaStar φ ε N` is almost surely absorbing. -/
theorem monotone_level_and_absorbing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (φ : X → ℝ) (ε : ℝ) (Pseq : ℕ → Ω → Population X N)
    (h_elit : ∀ t : ℕ, ∀ᵐ ω ∂μ, eliteFitness φ (Pseq t ω) ≤ eliteFitness φ (Pseq (t + 1) ω)) :
    ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (Pseq t ω)) ∧
      ∀ t s : ℕ, t ≤ s → Pseq t ω ∈ OmegaStar φ ε N → Pseq s ω ∈ OmegaStar φ ε N := by
  filter_upwards [ae_all_iff.mpr h_elit] with ω hω
  exact monotone_levelNat_of_eliteFitness_le_succ ε (fun t ↦ Pseq t ω) hω
end PopulationLevels

/-! ### 3. Algorithm 1 and Markov-chain formulations -/

section ProposalsAndSelection


/-- Total linear preorder descending by $\varphi$ with tie-breaking via `Fintype.equivFin X`. -/
def fitnessDescRel {X : Type*} [Fintype X] (φ : X → ℝ) (x y : X) : Prop :=
  φ y < φ x ∨ (φ y = φ x ∧ Fintype.equivFin X x ≤ Fintype.equivFin X y)
/-- Transitivity of `fitnessDescRel φ`. -/
instance instIsTransFitnessDescRel {X : Type*} [Fintype X] (φ : X → ℝ) :
    IsTrans X (fitnessDescRel φ) where
  trans _ _ _ hxy hyz := by
    rcases hxy with hxy | ⟨hxye, hxyi⟩ <;> rcases hyz with hyz | ⟨hyze, hyzi⟩
    · exact Or.inl (hyz.trans hxy)
    · exact Or.inl (hyze ▸ hxy)
    · exact Or.inl (hxye ▸ hyz)
    · exact Or.inr ⟨hyze.trans hxye, hxyi.trans hyzi⟩
/-- Antisymmetry of `fitnessDescRel φ`. -/
instance instAntisymmFitnessDescRel {X : Type*} [Fintype X] (φ : X → ℝ) :
    Std.Antisymm (fitnessDescRel φ) where
  antisymm _ _ hxy hyx := by
    rcases hxy with hxy | ⟨hxye, hxyi⟩
    · rcases hyx with hyx | ⟨hyxe, _⟩
      · exact False.elim (lt_asymm hxy hyx)
      · exact False.elim ((ne_of_lt hxy) hyxe.symm)
    · rcases hyx with hyx | ⟨_, hyxi⟩
      · exact False.elim ((ne_of_lt hyx) hxye.symm)
      · exact (Fintype.equivFin X).injective (le_antisymm hxyi hyxi)
/-- Totality of `fitnessDescRel φ`. -/
instance instTotalFitnessDescRel {X : Type*} [Fintype X] (φ : X → ℝ) :
    Std.Total (fitnessDescRel φ) where
  total x y := by
    rcases lt_trichotomy (φ y) (φ x) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (Fintype.equivFin X x) (Fintype.equivFin X y) with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)
private lemma fitnessDescRel_le {X : Type*} [Fintype X] {φ : X → ℝ} {x y : X}
    (h : fitnessDescRel φ x y) : φ y ≤ φ x := by
  rcases h with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

section IsTopNSection

variable {X : Type*} [DecidableEq X] {N M : ℕ}
/-- Elitist top-$N$ selection predicate: `P'` is a size-$N$ subset of `P ∪ image c` containing
every candidate in `P ∪ image c` strictly fitter than any member of `P'`. -/
def IsTopN (φ : X → ℝ) (P : Population X N) (c : Fin M → X)
    (P' : Population X N) : Prop :=
  P'.1 ⊆ P.1 ∪ Finset.univ.image c ∧
    ∀ x ∈ P.1 ∪ Finset.univ.image c, ∀ y ∈ P'.1, φ y < φ x → x ∈ P'.1
lemma isTopN_def (φ : X → ℝ) (P : Population X N) (c : Fin M → X)
    (P' : Population X N) : IsTopN φ P c P' = (P'.1 ⊆ P.1 ∪ Finset.univ.image c ∧
      ∀ x ∈ P.1 ∪ Finset.univ.image c, ∀ y ∈ P'.1, φ y < φ x → x ∈ P'.1) := rfl
@[simp] lemma isTopN_iff {φ : X → ℝ} {P : Population X N} {c : Fin M → X}
    {P' : Population X N} : IsTopN φ P c P' ↔ P'.1 ⊆ P.1 ∪ Finset.univ.image c ∧
      ∀ x ∈ P.1 ∪ Finset.univ.image c, ∀ y ∈ P'.1, φ y < φ x → x ∈ P'.1 := Iff.rfl

/-- Canonical top-$N$ selector obtained by sorting $P \cup c([M])$ descending by $\varphi$. -/
noncomputable def defaultTopN [Fintype X] (φ : X → ℝ) (P : Population X N) (c : Fin M → X) :
    Population X N :=
  let _ := Classical.decRel (fitnessDescRel φ)
  let L := (P.1 ∪ Finset.univ.image c).sort (fitnessDescRel φ)
  ⟨(L.take N).toFinset, by
    have hnodup : L.Nodup := Finset.sort_nodup _ _
    have hlen : N ≤ L.length := by
      have hcard : N ≤ (P.1 ∪ Finset.univ.image c).card := by
        calc
          N = P.1.card := P.card_val.symm
          _ ≤ (P.1 ∪ Finset.univ.image c).card := Finset.card_le_card Finset.subset_union_left
      simpa [L, Finset.length_sort] using hcard
    rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left hlen]⟩

/-- The canonical sorting selector `defaultTopN` satisfies `IsTopN`. -/
theorem isTopN_defaultTopN [Fintype X] (φ : X → ℝ) (P : Population X N) (c : Fin M → X) :
    IsTopN φ P c (defaultTopN φ P c) := by
  let _ := Classical.decRel (fitnessDescRel φ)
  let L := (P.1 ∪ Finset.univ.image c).sort (fitnessDescRel φ)
  have hval : (defaultTopN φ P c).1 = (L.take N).toFinset := rfl
  have hpair : L.Pairwise (fitnessDescRel φ) := Finset.pairwise_sort _ _
  have htake : L.take N ++ L.drop N = L := List.take_append_drop N L
  refine ⟨fun y hy ↦ ?_, fun x hx y hy hlt ↦ ?_⟩
  · rw [hval, List.mem_toFinset] at hy
    exact (Finset.mem_sort (fitnessDescRel φ)).mp (List.mem_of_mem_take hy)
  · rw [hval, List.mem_toFinset] at hy ⊢
    by_contra hx_not_take
    have hxL : x ∈ L := (Finset.mem_sort (fitnessDescRel φ)).mpr hx
    rw [← htake] at hxL hpair
    have hx_drop : x ∈ L.drop N := (List.mem_append.mp hxL).resolve_left hx_not_take
    have hyx : fitnessDescRel φ y x := (List.pairwise_append.mp hpair).2.2 y hy x hx_drop
    exact (not_le_of_gt hlt) (fitnessDescRel_le hyx)

private lemma le_eliteFitness_of_mem_union_of_isTopN {φ : X → ℝ} [NeZero N]
    {P : Population X N} {c : Fin M → X} {P' : Population X N} (h : IsTopN φ P c P')
    {x : X} (hx : x ∈ P.1 ∪ Finset.univ.image c) : φ x ≤ eliteFitness φ P' := by
  obtain ⟨y, hy, hfy⟩ := exists_mem_eliteFitness φ P'
  by_contra! hgt
  exact (not_le_of_gt hgt) (le_eliteFitness φ (h.2 x hx y hy (hfy ▸ hgt)))
/-- Any top-$N$ selection `P'` attains the maximum fitness of $P \cup \{c_0, \dots, c_{M-1}\}$. -/
theorem eliteFitness_eq_max_of_isTopN {φ : X → ℝ} [NeZero N] {P : Population X N}
    {c : Fin M → X} {P' : Population X N} (h : IsTopN φ P c P') :
    eliteFitness φ P' = (P.1 ∪ Finset.univ.image c).sup'
      ((Population.val_nonempty P).mono Finset.subset_union_left) φ := by
  apply le_antisymm
  · rw [eliteFitness_le_iff]; intro y hy; exact Finset.le_sup' φ (h.1 hy)
  · exact Finset.sup'_le _ _ fun x hx ↦ le_eliteFitness_of_mem_union_of_isTopN h hx
/-- Top-$N$ selection satisfies elitism: $f(P) \le f(P')$. -/
theorem eliteFitness_le_of_isTopN {φ : X → ℝ} [NeZero N] {P : Population X N}
    {c : Fin M → X} {P' : Population X N} (h : IsTopN φ P c P') :
    eliteFitness φ P ≤ eliteFitness φ P' :=
  eliteFitness_le_iff.mpr fun _ hx ↦
    le_eliteFitness_of_mem_union_of_isTopN h (Finset.mem_union_left _ hx)
/-- Every proposed candidate $c_i$ satisfies $\varphi(c_i) \le f(P')$ after top-$N$ selection. -/
theorem apply_le_eliteFitness_of_isTopN {φ : X → ℝ} [NeZero N] {P : Population X N}
    {c : Fin M → X} {P' : Population X N} (h : IsTopN φ P c P') (i : Fin M) :
    φ (c i) ≤ eliteFitness φ P' :=
  le_eliteFitness_of_mem_union_of_isTopN h
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end IsTopNSection

variable {X : Type*} [Fintype X] {N M : ℕ}
/-- One-step transition PMF of Algorithm 1 starting from $P$ with proposal law $G(P)$. -/
noncomputable def stepPMF (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N)
    (G : Population X N → PMF X) (P : Population X N) : PMF (Population X N) :=
  (prodPMF (fun _ : Fin M ↦ G P)).map (sel P)
lemma stepPMF_def (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N)
    (G : Population X N → PMF X) (P : Population X N) :
    stepPMF M sel G P = (prodPMF (fun _ : Fin M ↦ G P)).map (sel P) := rfl
@[simp] lemma stepPMF_apply [DecidableEq X] (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) (G : Population X N → PMF X)
    (P P' : Population X N) :
    stepPMF M sel G P P' =
      ∑ c : Fin M → X, if P' = sel P c then ∏ i : Fin M, G P (c i) else 0 := by
  simp only [stepPMF_def, PMF.map_apply, tsum_fintype, prodPMF_apply]
private theorem toMeasure_stepPMF_not_le_eliteFitness_eq_zero [DecidableEq X]
    (φ : X → ℝ) [NeZero N] (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (G : Population X N → PMF X) (P : Population X N) :
    (stepPMF M sel G P).toMeasure {P' : Population X N | ¬ eliteFitness φ P ≤ eliteFitness φ P'} =
      0 := by
  rw [PMF.toMeasure_apply_eq_zero_iff (stepPMF M sel G P) MeasurableSet.of_discrete]
  apply Set.disjoint_left.mpr
  intro P' hmem hnot
  rw [stepPMF_def, PMF.mem_support_map_iff] at hmem
  obtain ⟨c, -, rfl⟩ := hmem
  exact hnot (eliteFitness_le_of_isTopN (hsel P c))
/-- One-step transition Markov kernel on $\Omega_N$ associated to proposal kernel `G` and
selector `sel`. -/
noncomputable def stepKernel (G : Population X N → PMF X) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    ProbabilityTheory.Kernel (Population X N) (Population X N) :=
  ProbabilityTheory.Kernel.ofPMF (stepPMF M sel G)
lemma stepKernel_def (G : Population X N → PMF X) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    stepKernel G M sel = ProbabilityTheory.Kernel.ofPMF (stepPMF M sel G) := rfl
/-- Markov-kernel instance for `stepKernel`. -/
instance instIsMarkovKernelStepKernel (G : Population X N → PMF X) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    ProbabilityTheory.IsMarkovKernel (stepKernel G M sel) :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofPMF _))
/-- Row measure of `stepKernel` at population $P$. -/
theorem stepKernel_apply (G : Population X N → PMF X) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) (P : Population X N) :
    stepKernel G M sel P = (stepPMF M sel G P).toMeasure :=
  ProbabilityTheory.Kernel.ofPMF_apply (stepPMF M sel G) P
@[simp] theorem stepKernel_apply_singleton (G : Population X N → PMF X) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) (P P' : Population X N) :
    stepKernel G M sel P {P'} = stepPMF M sel G P P' :=
  ProbabilityTheory.Kernel.ofPMF_apply_singleton (stepPMF M sel G) P P'
end ProposalsAndSelection

section UniformPositivity

/-- Uniform positivity floor: $p$ assigns at least mass $\alpha > 0$ to every $x \in X$. -/
def HasUniformFloor {X : Type*} (α : ℝ) (p : PMF X) : Prop := 0 < α ∧ ∀ x : X, α ≤ (p x).toReal
lemma hasUniformFloor_def {X : Type*} (α : ℝ) (p : PMF X) :
    HasUniformFloor α p = (0 < α ∧ ∀ x : X, α ≤ (p x).toReal) := rfl
@[simp, grind =] lemma hasUniformFloor_iff {X : Type*} {α : ℝ} {p : PMF X} :
    HasUniformFloor α p ↔ 0 < α ∧ ∀ x : X, α ≤ (p x).toReal := Iff.rfl
/-- Strict positivity of the uniform floor $\alpha$. -/
theorem HasUniformFloor.pos {X : Type*} {α : ℝ} {p : PMF X} (h : HasUniformFloor α p) :
    0 < α := h.1
/-- Pointwise lower bound $\alpha \le p(x)$ from `HasUniformFloor`. -/
theorem HasUniformFloor.le_toReal {X : Type*} {α : ℝ} {p : PMF X} (h : HasUniformFloor α p)
    (x : X) : α ≤ (p x).toReal := h.2 x
/-- Any uniform floor $\alpha$ on a finite space $X$ necessarily satisfies $\alpha |X| \le 1$. -/
theorem HasUniformFloor.card_mul_le_one {X : Type*} [Fintype X] {α : ℝ} {p : PMF X}
    (h : HasUniformFloor α p) : α * (Fintype.card X : ℝ) ≤ 1 := by
  calc
    α * (Fintype.card X : ℝ) = ∑ _x : X, α := by simp [mul_comm]
    _ ≤ ∑ x : X, (p x).toReal := Finset.sum_le_sum fun x _ ↦ h.2 x
    _ = 1 := PMF.sum_toReal_eq_one p
/-- Any uniform floor $\alpha$ on a finite nonempty space $X$ satisfies $\alpha \le 1 / |X|$. -/
theorem HasUniformFloor.le_inv_card {X : Type*} [Fintype X] [Nonempty X] {α : ℝ} {p : PMF X}
    (h : HasUniformFloor α p) : α ≤ (Fintype.card X : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [← one_div]
  exact (le_div_iff₀ hpos).mpr (by simpa using h.card_mul_le_one)
/-- Mixture decomposition of uniform positivity: if $p(x) \ge \alpha$ for all $x \in X$, then
$p = (1 - \alpha |X|)\, q + \alpha |X|\, U$ for some probability mass function $q$ on $X$. -/
theorem HasUniformFloor.exists_uniform_mixture {X : Type*} [Fintype X] {α : ℝ} {p : PMF X}
    (h : HasUniformFloor α p) :
    ∃ q : PMF X, ∀ x : X, (p x).toReal =
      (1 - α * (Fintype.card X : ℝ)) * (q x).toReal +
        (α * (Fintype.card X : ℝ)) * (1 / (Fintype.card X : ℝ)) := by
  obtain ⟨x₀, -⟩ := p.support_nonempty
  let : Nonempty X := ⟨x₀⟩
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hle : α * (Fintype.card X : ℝ) ≤ 1 := h.card_mul_le_one
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine ⟨uniformPMF X, fun x ↦ ?_⟩
    rw [heq, sub_self, zero_mul, zero_add, one_mul, one_div]
    have hsum : ∑ y : X, ((p y).toReal - α) = 0 := by
      rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm, heq, sub_self]
    have hdiff : (p x).toReal - α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr (h.2 y)).mp hsum x
        (Finset.mem_univ x)
    exact (sub_eq_zero.mp hdiff).trans (eq_inv_of_mul_eq_one_left heq)
  · let c : ℝ := 1 - α * (Fintype.card X : ℝ)
    have hc_pos : 0 < c := sub_pos.mpr hlt
    let qReal : X → ℝ := fun x ↦ ((p x).toReal - α) / c
    have hq_dist : ProbabilityTheory.IsProbDist qReal := by
      refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
      · exact div_nonneg (sub_nonneg.mpr (h.2 x)) hc_pos.le
      · rw [← Finset.sum_div, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm]
        exact div_self hc_pos.ne'
    refine ⟨hq_dist.toPMF, fun x ↦ ?_⟩
    rw [hq_dist.toReal_toPMF_apply]; simp only [qReal, c]
    have hne : (Fintype.card X : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hc_pos.ne', hne]; ring
/-- PMF-valued mixture decomposition of `HasUniformFloor` using `uniformPMF`. -/
theorem HasUniformFloor.exists_uniform_mixture_pmf {X : Type*} [Fintype X] [Nonempty X]
    {α : ℝ} {p : PMF X} (h : HasUniformFloor α p) :
    ∃ q : PMF X, ∀ x : X, p x =
      ENNReal.ofReal (1 - α * (Fintype.card X : ℝ)) * q x +
        ENNReal.ofReal (α * (Fintype.card X : ℝ)) * uniformPMF X x := by
  obtain ⟨q, hq⟩ := h.exists_uniform_mixture
  refine ⟨q, fun x ↦ ?_⟩
  have h1 : 0 ≤ 1 - α * (Fintype.card X : ℝ) := sub_nonneg.mpr h.card_mul_le_one
  have h2 : 0 ≤ α * (Fintype.card X : ℝ) := mul_nonneg h.pos.le (Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), hq x,
    ENNReal.ofReal_add (mul_nonneg h1 ENNReal.toReal_nonneg) (mul_nonneg h2 (by positivity)),
    ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2,
    ENNReal.ofReal_toReal (q.apply_ne_top x), uniformPMF_apply, one_div]
  congr 2
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
end UniformPositivity

/-! ### 4. Augmented state space and adaptive Markov formulations -/

section ProbDistSpace

/-- The compact Polish space $\{p : X \to \mathbb{R} \mid \mathrm{IsProbDist}\,p\}$ of
probability distributions on finite $X$. -/
def ProbDistSpace (X : Type*) [Fintype X] : Type _ :=
  {p : X → ℝ // ProbabilityTheory.IsProbDist p}
/-- Subspace topology on `ProbDistSpace X`. -/
instance instTopologicalSpaceProbDistSpace (X : Type*) [Fintype X] :
    TopologicalSpace (ProbDistSpace X) :=
  inferInstanceAs (TopologicalSpace {p : X → ℝ // ProbabilityTheory.IsProbDist p})
/-- Hausdorff separation on `ProbDistSpace X`. -/
instance instT2SpaceProbDistSpace (X : Type*) [Fintype X] : T2Space (ProbDistSpace X) :=
  inferInstanceAs (T2Space {p : X → ℝ // ProbabilityTheory.IsProbDist p})
/-- Second-countable topology on `ProbDistSpace X`. -/
instance instSecondCountableProbDistSpace (X : Type*) [Fintype X] :
    SecondCountableTopology (ProbDistSpace X) :=
  inferInstanceAs (SecondCountableTopology {p : X → ℝ // ProbabilityTheory.IsProbDist p})
/-- Subspace measurable structure on `ProbDistSpace X`. -/
instance instMeasurableSpaceProbDistSpace (X : Type*) [Fintype X] :
    MeasurableSpace (ProbDistSpace X) :=
  inferInstanceAs (MeasurableSpace {p : X → ℝ // ProbabilityTheory.IsProbDist p})
/-- Borel measurability compatibility on `ProbDistSpace X`. -/
instance instBorelSpaceProbDistSpace (X : Type*) [Fintype X] : BorelSpace (ProbDistSpace X) :=
  inferInstanceAs (BorelSpace {p : X → ℝ // ProbabilityTheory.IsProbDist p})
/-- The probability simplex `{p : X → ℝ | IsProbDist p}` is closed in `X → ℝ`. -/
theorem isClosed_isProbDist {X : Type*} [Fintype X] :
    IsClosed {p : X → ℝ | ProbabilityTheory.IsProbDist p} := by
  have heq : {p : X → ℝ | ProbabilityTheory.IsProbDist p} =
      (⋂ x : X, {p : X → ℝ | 0 ≤ p x}) ∩ {p : X → ℝ | ∑ x : X, p x = 1} := by
    ext p; simp [ProbabilityTheory.isProbDist_iff]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const (_root_.continuous_apply x))
    (isClosed_eq (by fun_prop) continuous_const)
/-- The probability simplex `{p : X → ℝ | IsProbDist p}` is compact in `X → ℝ`. -/
theorem isCompact_isProbDist {X : Type*} [Fintype X] :
    IsCompact {p : X → ℝ | ProbabilityTheory.IsProbDist p} :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : X ↦ isCompact_Icc)
    isClosed_isProbDist fun _ hp x _ ↦ hp.mem_Icc x
/-- Compactness of `ProbDistSpace X`. -/
instance instCompactSpaceProbDistSpace (X : Type*) [Fintype X] : CompactSpace (ProbDistSpace X) :=
  isCompact_iff_compactSpace.mp isCompact_isProbDist
/-- Polish space instance on `ProbDistSpace X`. -/
instance instPolishSpaceProbDistSpace (X : Type*) [Fintype X] : PolishSpace (ProbDistSpace X) :=
  let _ : PolishSpace {p : X → ℝ // ProbabilityTheory.IsProbDist p} :=
    isClosed_isProbDist.polishSpace
  inferInstanceAs (PolishSpace {p : X → ℝ // ProbabilityTheory.IsProbDist p})
/-- Nonemptiness of `ProbDistSpace X` when `X` is nonempty. -/
instance instNonemptyProbDistSpace (X : Type*) [Fintype X] [Nonempty X] :
    Nonempty (ProbDistSpace X) :=
  ⟨⟨(uniformPMF X).toProbDist, (uniformPMF X).isProbDist_toProbDist⟩⟩

variable {X : Type*} [Fintype X]
/-- Extensionality for elements of `ProbDistSpace X`. -/
@[ext] theorem ProbDistSpace.ext {p q : ProbDistSpace X} (h : p.1 = q.1) : p = q := Subtype.ext h
/-- Pointwise nonnegativity of coordinates in `ProbDistSpace X`. -/
theorem ProbDistSpace.nonneg (p : ProbDistSpace X) (x : X) : 0 ≤ p.1 x := p.2.nonneg x
/-- Unit total sum of coordinates in `ProbDistSpace X`. -/
theorem ProbDistSpace.sum_eq_one (p : ProbDistSpace X) : ∑ x : X, p.1 x = 1 := p.2.sum_eq_one
/-- Pointwise upper bound `≤ 1` for coordinates in `ProbDistSpace X`. -/
theorem ProbDistSpace.le_one (p : ProbDistSpace X) (x : X) : p.1 x ≤ 1 := p.2.le_one x
/-- Membership of coordinates in `[0, 1]` for `ProbDistSpace X`. -/
theorem ProbDistSpace.mem_Icc (p : ProbDistSpace X) (x : X) : p.1 x ∈ Set.Icc (0 : ℝ) 1 :=
  p.2.mem_Icc x
/-- Continuity of coordinate evaluation `p ↦ p.1 x` on `ProbDistSpace X`. -/
theorem ProbDistSpace.continuous_apply (x : X) :
    Continuous (fun p : ProbDistSpace X ↦ p.1 x) :=
  (_root_.continuous_apply x).comp continuous_subtype_val
/-- Measurability of coordinate evaluation `p ↦ p.1 x` on `ProbDistSpace X`. -/
theorem ProbDistSpace.measurable_apply (x : X) :
    Measurable (fun p : ProbDistSpace X ↦ p.1 x) :=
  (ProbDistSpace.continuous_apply x).measurable
/-- Measurability of the embedding `ProbDistSpace X → (X → ℝ)`. -/
theorem ProbDistSpace.measurable_val : Measurable (fun p : ProbDistSpace X ↦ p.1) := by
  have hc : Continuous (fun p : ProbDistSpace X ↦ p.1) := continuous_subtype_val
  exact hc.measurable
/-- Measurability criterion for maps into `ProbDistSpace X`. -/
theorem ProbDistSpace.measurable_mk {α : Type*} [MeasurableSpace α] {f : α → X → ℝ}
    (hf : Measurable f) (hp : ∀ a, ProbabilityTheory.IsProbDist (f a)) :
    Measurable (fun a ↦ (⟨f a, hp a⟩ : ProbDistSpace X)) := hf.subtype_mk

end ProbDistSpace

section AugmentedAndAdaptive

/-- Space $\mathcal{G} = \Omega_N \to \mathcal{P}(X)$ of generative proposal kernels. -/
abbrev GenKernelSpace (X : Type*) [Fintype X] (N : ℕ) : Type _ :=
  Population X N → ProbDistSpace X
/-- Augmented state space $\Omega_N \times \mathcal{G}$ tracking population and kernel. -/
abbrev AugmentedState (X : Type*) [Fintype X] (N : ℕ) : Type _ :=
  Population X N × GenKernelSpace X N

variable {X : Type*} [Fintype X] {N : ℕ}
/-- Conversion from $G \in \mathcal{G}$ and population $P \in \Omega_N$ to a PMF on $X$. -/
noncomputable def genKernelToPMF (G : GenKernelSpace X N) (P : Population X N) : PMF X :=
  (G P).2.toPMF
lemma genKernelToPMF_def (G : GenKernelSpace X N) (P : Population X N) :
    genKernelToPMF G P = (G P).2.toPMF := rfl
@[simp] lemma genKernelToPMF_apply (G : GenKernelSpace X N) (P : Population X N) (x : X) :
    genKernelToPMF G P x = ENNReal.ofReal ((G P).1 x) := rfl
/-- Real-valued probability assigned by `genKernelToPMF G P` at `x`. -/
theorem toReal_genKernelToPMF_apply (G : GenKernelSpace X N) (P : Population X N) (x : X) :
    (genKernelToPMF G P x).toReal = (G P).1 x := (G P).2.toReal_toPMF_apply x
/-- Measurability of an uncurried function on a countable discrete second factor. -/
theorem measurable_uncurry_of_discrete {α β γ : Type*} [MeasurableSpace α] [Countable β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [MeasurableSpace γ] {f : α → β → γ}
    (hf : ∀ b : β, Measurable (fun a ↦ f a b)) : Measurable (Function.uncurry f) := by
  intro s hs
  have hpre : Function.uncurry f ⁻¹' s =
      ⋃ b : β, ((fun a ↦ f a b) ⁻¹' s) ×ˢ ({b} : Set β) := by ext ⟨a, b⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun b ↦ ((hf b) hs).prod MeasurableSet.of_discrete
private theorem measurable_of_discrete_left {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {f : α × β → γ}
    (hf : ∀ a : α, Measurable (fun b ↦ f (a, b))) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b ↦ f (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.of_discrete.prod ((hf a) hs)

/-- Population-marginal transition kernel from $(P, G) \in \Omega_N \times \mathcal{G}$ to
$P_{t+1} = \mathrm{sel}(P, C)$. -/
noncomputable def popStepKernel (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    ProbabilityTheory.Kernel (AugmentedState X N) (Population X N) where
  toFun z := (stepPMF M sel (genKernelToPMF z.2) z.1).toMeasure
  measurable' := by
    classical
    apply MeasureTheory.Measure.measurable_of_measurable_coe
    intro s _; apply measurable_of_discrete_left; intro P
    have hsum : (fun G : GenKernelSpace X N ↦
        (stepPMF M sel (genKernelToPMF G) P).toMeasure s) =
        fun G ↦ ∑ P' : Population X N, if P' ∈ s then ∑ c : Fin M → X,
          if P' = sel P c then ∏ i : Fin M, ENNReal.ofReal ((G P).1 (c i)) else 0 else 0 := by
      ext G; rw [PMF.toMeasure_apply_fintype]
      refine Finset.sum_congr rfl fun P' _ ↦ ?_
      by_cases hP' : P' ∈ s
      · simp only [hP', Set.indicator_of_mem, ↓reduceIte, stepPMF_def, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [prodPMF_apply]; split_ifs <;> rfl
      · simp [hP']
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun P' _ ↦ ?_
    by_cases hP' : P' ∈ s
    · simp only [↓reduceIte, hP']
      refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
      by_cases hc : P' = sel P c
      · simp only [↓reduceIte, hc]
        refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
        exact ENNReal.continuous_ofReal.measurable.comp
          ((ProbDistSpace.measurable_apply (c i)).comp (measurable_pi_apply P))
      · simp [hc]
    · simp [hP']
/-- Markov-kernel instance for `popStepKernel`. -/
instance instIsMarkovKernelPopStepKernel (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    ProbabilityTheory.IsMarkovKernel (popStepKernel M sel) :=
  ⟨fun z ↦ by
    change IsProbabilityMeasure (stepPMF M sel (genKernelToPMF z.2) z.1).toMeasure
    infer_instance⟩
lemma popStepKernel_apply (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N)
    (z : AugmentedState X N) :
    popStepKernel M sel z = (stepPMF M sel (genKernelToPMF z.2) z.1).toMeasure := rfl

/-- One-step transition Markov kernel on $\Omega_N \times \mathcal{G}$ induced by `(M, sel, U)`. -/
noncomputable def augmentedStepKernel (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    ProbabilityTheory.Kernel (AugmentedState X N) (AugmentedState X N) :=
  ProbabilityTheory.Kernel.mapOfMeasurable (ProbabilityTheory.Kernel.id ×ₖ popStepKernel M sel)
    (fun p : AugmentedState X N × Population X N ↦ (p.2, U p.1.2 p.2))
    (measurable_snd.prodMk (hU.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
lemma augmentedStepKernel_def (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    augmentedStepKernel M sel U hU =
      (ProbabilityTheory.Kernel.id ×ₖ popStepKernel M sel).map
        fun p : AugmentedState X N × Population X N ↦ (p.2, U p.1.2 p.2) :=
  ProbabilityTheory.Kernel.mapOfMeasurable_eq_map _
    (measurable_snd.prodMk (hU.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
/-- Markov-kernel instance for `augmentedStepKernel`. -/
instance instIsMarkovKernelAugmentedStepKernel (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    ProbabilityTheory.IsMarkovKernel (augmentedStepKernel M sel U hU) := by
  rw [augmentedStepKernel_def]
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _
    (measurable_snd.prodMk (hU.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
/-- Evaluation of `augmentedStepKernel` at $(P, G)$ as pushforward along $P' \mapsto
(P', U(G, P'))$. -/
theorem augmentedStepKernel_apply (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) (P : Population X N) (G : GenKernelSpace X N) :
    augmentedStepKernel M sel U hU (P, G) =
      (stepPMF M sel (genKernelToPMF G) P).toMeasure.map (fun P' ↦ (P', U G P')) := by
  have hm : Measurable (fun p : AugmentedState X N × Population X N ↦ (p.2, U p.1.2 p.2)) :=
    measurable_snd.prodMk (hU.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [augmentedStepKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl
/-- The population marginal of `augmentedStepKernel` at $(P, G)$ is the step PMF measure. -/
theorem augmentedStepKernel_map_fst (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) (P : Population X N) (G : GenKernelSpace X N) :
    (augmentedStepKernel M sel U hU (P, G)).map Prod.fst =
      (stepPMF M sel (genKernelToPMF G) P).toMeasure := by
  have hmG : Measurable (fun P' : Population X N ↦ (P', U G P')) :=
    measurable_id.prodMk (hU.comp (measurable_const.prodMk measurable_id))
  rw [augmentedStepKernel_apply, Measure.map_map measurable_fst hmG,
    show (Prod.fst ∘ fun P' : Population X N ↦ (P', U G P')) = id from rfl, Measure.map_id]

/-- Path law of the static-kernel Markov chain on $\Omega_N$ with initial law $\nu_0$. -/
noncomputable def staticChainLaw (ν₀ : Measure (Population X N))
    (G : Population X N → PMF X) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) : Measure (ℕ → Population X N) :=
  TauCeti.Probability.markovChainLaw ν₀ (stepKernel G M sel)
lemma staticChainLaw_def (ν₀ : Measure (Population X N)) (G : Population X N → PMF X)
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    staticChainLaw ν₀ G M sel = TauCeti.Probability.markovChainLaw ν₀ (stepKernel G M sel) := rfl
/-- Under a static proposal kernel $G$, $(P_t)_{t \ge 0}$ is a time-homogeneous Markov chain on
$\Omega_N$. -/
theorem isMarkovChain_staticChain (ν₀ : Measure (Population X N)) [IsFiniteMeasure ν₀]
    (G : Population X N → PMF X) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N) :
    TauCeti.Probability.IsMarkovChain Filtration.piLE
      (fun t (ω : ℕ → Population X N) ↦ ω t)
      (stepKernel G M sel) (staticChainLaw ν₀ G M sel) :=
  TauCeti.Probability.isMarkovChain_markovChainLaw ν₀ (stepKernel G M sel)

/-- Path law of the augmented Markov chain $(P_t, G_t)_{t \ge 0}$ on $\Omega_N \times \mathcal{G}$
with initial law $\nu_0$. -/
noncomputable def augmentedChainLaw (ν₀ : Measure (AugmentedState X N)) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) : Measure (ℕ → AugmentedState X N) :=
  TauCeti.Probability.markovChainLaw ν₀ (augmentedStepKernel M sel U hU)
lemma augmentedChainLaw_def (ν₀ : Measure (AugmentedState X N)) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    augmentedChainLaw ν₀ M sel U hU =
      TauCeti.Probability.markovChainLaw ν₀ (augmentedStepKernel M sel U hU) := rfl
/-- Probability-measure instance on `augmentedChainLaw` when `ν₀` is a probability measure. -/
instance instIsProbabilityMeasureAugmentedChainLaw (ν₀ : Measure (AugmentedState X N))
    [IsProbabilityMeasure ν₀] (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    IsProbabilityMeasure (augmentedChainLaw ν₀ M sel U hU) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _))
/-- Finite-measure instance on `augmentedChainLaw` when `ν₀` is finite. -/
instance instIsFiniteMeasureAugmentedChainLaw (ν₀ : Measure (AugmentedState X N))
    [IsFiniteMeasure ν₀] (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    IsFiniteMeasure (augmentedChainLaw ν₀ M sel U hU) :=
  inferInstanceAs (IsFiniteMeasure (TauCeti.Probability.markovChainLaw _ _))
@[simp] theorem augmentedChainLaw_map_eval_zero (ν₀ : Measure (AugmentedState X N)) (M : ℕ)
    (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    (augmentedChainLaw ν₀ M sel U hU).map (fun ω ↦ ω 0) = ν₀ :=
  TauCeti.Probability.markovChainLaw_map_eval_zero ν₀ (augmentedStepKernel M sel U hU)
/-- Proposition: the augmented state process $(Z_t) = (P_t, G_t)$ is a
time-homogeneous Markov chain relative to `Filtration.piLE`. -/
theorem isMarkovChain_augmentedChain (ν₀ : Measure (AugmentedState X N)) [IsFiniteMeasure ν₀]
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N)
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    TauCeti.Probability.IsMarkovChain Filtration.piLE
      (fun t (ω : ℕ → AugmentedState X N) ↦ ω t)
      (augmentedStepKernel M sel U hU) (augmentedChainLaw ν₀ M sel U hU) :=
  TauCeti.Probability.isMarkovChain_markovChainLaw ν₀ (augmentedStepKernel M sel U hU)
/-- Elitism holds almost surely at every step of `augmentedChainLaw` when `sel` satisfies
`IsTopN`. -/
theorem ae_eliteFitness_mono_augmentedChain [DecidableEq X] {M : ℕ} (φ : X → ℝ) [NeZero N]
    (ν₀ : Measure (AugmentedState X N)) [SFinite ν₀]
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) (t : ℕ) :
    ∀ᵐ ω ∂(augmentedChainLaw ν₀ M sel U hU),
      eliteFitness φ (ω t).1 ≤ eliteFitness φ (ω (t + 1)).1 := by
  let κ := augmentedStepKernel M sel U hU
  let bad : Set (AugmentedState X N × AugmentedState X N) :=
    {p | ¬ eliteFitness φ p.1.1 ≤ eliteFitness φ p.2.1}
  have hbad : MeasurableSet bad := by
    have h1 : Measurable (fun p : AugmentedState X N × AugmentedState X N ↦
        eliteFitness φ p.1.1) :=
      (measurable_of_countable (eliteFitness φ)).comp (measurable_fst.comp measurable_fst)
    have h2 : Measurable (fun p : AugmentedState X N × AugmentedState X N ↦
        eliteFitness φ p.2.1) :=
      (measurable_of_countable (eliteFitness φ)).comp (measurable_fst.comp measurable_snd)
    exact (measurableSet_le h1 h2).compl
  have hpair : Measurable (fun ω : ℕ → AugmentedState X N ↦ (ω t, ω (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  rw [ae_iff]
  change (augmentedChainLaw ν₀ M sel U hU) ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' bad) = 0
  rw [← Measure.map_apply hpair hbad, augmentedChainLaw_def,
    TauCeti.Probability.markovChainLaw_map_pair_succ ν₀ κ t, Measure.compProd_apply hbad]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z ↦ ?_)
  rcases z with ⟨P, G⟩
  have hfst : Measurable (fun P' : Population X N ↦ (P', U G P')) :=
    measurable_id.prodMk (hU.comp (measurable_const.prodMk measurable_id))
  have hpre : MeasurableSet (Prod.mk (P, G) ⁻¹' bad) :=
    hbad.preimage (measurable_const.prodMk measurable_id)
  change (augmentedStepKernel M sel U hU (P, G)) (Prod.mk (P, G) ⁻¹' bad) = 0
  rw [augmentedStepKernel_apply, Measure.map_apply hfst hpre]
  exact toMeasure_stepPMF_not_le_eliteFitness_eq_zero φ sel hsel (genKernelToPMF G) P
/-- Monotonicity of levels and absorption of $\Omega^*$ along the augmented Markov chain. -/
theorem monotone_level_and_absorbing_augmentedChain [DecidableEq X] [Nonempty X] {M : ℕ}
    (φ : X → ℝ) (ε : ℝ) [NeZero N] (ν₀ : Measure (AugmentedState X N)) [SFinite ν₀]
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (U : GenKernelSpace X N → Population X N → GenKernelSpace X N)
    (hU : Measurable (Function.uncurry U)) :
    ∀ᵐ ω ∂(augmentedChainLaw ν₀ M sel U hU),
      Monotone (fun t ↦ levelNat φ ε (ω t).1) ∧
        ∀ t s : ℕ, t ≤ s → (ω t).1 ∈ OmegaStar φ ε N → (ω s).1 ∈ OmegaStar φ ε N := by
  filter_upwards [ae_all_iff.mpr (ae_eliteFitness_mono_augmentedChain φ ν₀ sel hsel U hU)]
    with ω hω
  exact monotone_levelNat_of_eliteFitness_le_succ ε (fun t ↦ (ω t).1) hω

/-- One-step transition kernel on trajectories up to time $t$ for an arbitrary history-dependent
kernel family $F$. -/
noncomputable def adaptiveStepKernel
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) (t : ℕ) :
    ProbabilityTheory.Kernel ((_ : Finset.Iic t) → Population X N) (Population X N) :=
  ProbabilityTheory.Kernel.ofPMF fun u ↦
    let hist : Fin (t + 1) → Population X N :=
      fun i ↦ u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
    stepPMF M sel (F t hist) (hist (Fin.last t))
lemma adaptiveStepKernel_def
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) (t : ℕ) :
    adaptiveStepKernel F M sel t =
      ProbabilityTheory.Kernel.ofPMF fun u ↦
        let hist : Fin (t + 1) → Population X N :=
          fun i ↦ u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
        stepPMF M sel (F t hist) (hist (Fin.last t)) := rfl
/-- Markov-kernel instance for `adaptiveStepKernel`. -/
instance instIsMarkovKernelAdaptiveStepKernel
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) (t : ℕ) :
    ProbabilityTheory.IsMarkovKernel (adaptiveStepKernel F M sel t) :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofPMF _))
/-- Evaluation of `adaptiveStepKernel` on a trajectory prefix up to time `t`. -/
theorem adaptiveStepKernel_apply
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) (t : ℕ)
    (u : (_ : Finset.Iic t) → Population X N) :
    adaptiveStepKernel F M sel t u =
      (stepPMF M sel
        (F t (fun i ↦ u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩))
        (u ⟨t, Finset.mem_Iic.2 le_rfl⟩)).toMeasure := by
  rw [adaptiveStepKernel_def, ProbabilityTheory.Kernel.ofPMF_apply]; rfl
/-- Ionescu–Tulcea path law on $\mathbb{N} \to \Omega_N$ for an arbitrary history-dependent
generative kernel family `F`. -/
noncomputable def adaptivePathLaw (ν₀ : Measure (Population X N))
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) : Measure (ℕ → Population X N) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ Population X N) ν₀
    (adaptiveStepKernel F M sel)
lemma adaptivePathLaw_def (ν₀ : Measure (Population X N))
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    adaptivePathLaw ν₀ F M sel =
      ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ Population X N) ν₀
        (adaptiveStepKernel F M sel) := rfl
/-- Probability-measure instance on `adaptivePathLaw` when `ν₀` is a probability measure. -/
instance instIsProbabilityMeasureAdaptivePathLaw (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    IsProbabilityMeasure (adaptivePathLaw ν₀ F M sel) :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.Kernel.trajMeasure _ _))
/-- Finite-measure instance on `adaptivePathLaw` when `ν₀` is finite. -/
instance instIsFiniteMeasureAdaptivePathLaw (ν₀ : Measure (Population X N))
    [IsFiniteMeasure ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    IsFiniteMeasure (adaptivePathLaw ν₀ F M sel) :=
  inferInstanceAs (IsFiniteMeasure (ProbabilityTheory.Kernel.trajMeasure _ _))
/-- S-finite-measure instance on `adaptivePathLaw` when `ν₀` is s-finite. -/
instance instSFiniteAdaptivePathLaw (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    SFinite (adaptivePathLaw ν₀ F M sel) :=
  inferInstanceAs (SFinite (ProbabilityTheory.Kernel.trajMeasure _ _))
@[simp] theorem adaptivePathLaw_map_eval_zero (ν₀ : Measure (Population X N))
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (M : ℕ) (sel : Population X N → (Fin M → X) → Population X N) :
    (adaptivePathLaw ν₀ F M sel).map (fun ω ↦ ω 0) = ν₀ := by
  have hcomp : (fun ω : ℕ → Population X N ↦ ω 0) =
      (fun u : ((_ : Finset.Iic (0 : ℕ)) → Population X N) ↦
        u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘ Preorder.frestrictLe 0 := rfl
  have hid : (fun u : ((_ : Finset.Iic (0 : ℕ)) → Population X N) ↦
      u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ Population X N).symm = id := by
    funext P; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  rw [adaptivePathLaw_def, hcomp,
    ← Measure.map_map (g := fun u : (_ : Finset.Iic (0 : ℕ)) → Population X N ↦
      u ⟨0, Finset.mem_Iic.2 le_rfl⟩) (by fun_prop) (Preorder.measurable_frestrictLe 0),
    ProbabilityTheory.Kernel.trajMeasure,
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hid,
    Measure.map_id]
/-- Elitism holds almost surely at every round of `adaptivePathLaw` when `sel` satisfies
`IsTopN`. -/
theorem ae_eliteFitness_mono_adaptivePathLaw [DecidableEq X] {M : ℕ} (φ : X → ℝ) [NeZero N]
    (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (t : ℕ) :
    ∀ᵐ ω ∂(adaptivePathLaw ν₀ F M sel),
      eliteFitness φ (ω t) ≤ eliteFitness φ (ω (t + 1)) := by
  let bad : Set (((_ : Finset.Iic t) → Population X N) × Population X N) :=
    {p | ¬ eliteFitness φ (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩) ≤ eliteFitness φ p.2}
  have hbad : MeasurableSet bad := by
    have h1 : Measurable (fun p : ((_ : Finset.Iic t) → Population X N) × Population X N ↦
        eliteFitness φ (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩)) :=
      (measurable_of_countable (eliteFitness φ)).comp ((measurable_pi_apply _).comp measurable_fst)
    have h2 : Measurable (fun p : ((_ : Finset.Iic t) → Population X N) × Population X N ↦
        eliteFitness φ p.2) :=
      (measurable_of_countable (eliteFitness φ)).comp measurable_snd
    exact (measurableSet_le h1 h2).compl
  have hpair : Measurable (fun ω : ℕ → Population X N ↦ (Preorder.frestrictLe t ω, ω (t + 1))) :=
    (Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  rw [ae_iff]
  change (adaptivePathLaw ν₀ F M sel) ((fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1))) ⁻¹' bad) = 0
  rw [← Measure.map_apply hpair hbad, adaptivePathLaw_def,
    ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite,
    Measure.compProd_apply hbad]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ ?_)
  change (adaptiveStepKernel F M sel t u) (Prod.mk u ⁻¹' bad) = 0
  rw [adaptiveStepKernel_apply]
  exact toMeasure_stepPMF_not_le_eliteFitness_eq_zero φ sel hsel _ _
/-- Monotonicity of levels and absorption of $\Omega^*$ along `adaptivePathLaw`. -/
theorem monotone_level_and_absorbing_adaptivePathLaw [DecidableEq X] [Nonempty X] {M : ℕ}
    (φ : X → ℝ) (ε : ℝ) [NeZero N] (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → (Population X N → PMF X))
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) :
    ∀ᵐ ω ∂(adaptivePathLaw ν₀ F M sel),
      Monotone (fun t ↦ levelNat φ ε (ω t)) ∧
        ∀ t s : ℕ, t ≤ s → ω t ∈ OmegaStar φ ε N → ω s ∈ OmegaStar φ ε N := by
  filter_upwards [ae_all_iff.mpr (ae_eliteFitness_mono_adaptivePathLaw φ ν₀ F sel hsel)]
    with ω hω
  exact monotone_levelNat_of_eliteFitness_le_succ ε (fun t ↦ ω t) hω

end AugmentedAndAdaptive

/-! ### 5. Concrete non-vacuity check on `Fin 3` -/

section Witness

/-- Concrete nontrivial witness on $X = \mathrm{Fin}\,3$ with $N = 2$, $M = 2$, linear fitness
$\varphi(i) = i$, canonical selector `defaultTopN`, and uniform exploration floor
$\alpha = 1/3$. -/
theorem exists_nontrivial_augmentedChain_witness :
    let φ : Fin 3 → ℝ := fun i ↦ (i : ℝ)
    let U : GenKernelSpace (Fin 3) 2 → Population (Fin 3) 2 → GenKernelSpace (Fin 3) 2 :=
      fun G _ ↦ G
    let G₀ : GenKernelSpace (Fin 3) 2 := fun _ ↦
      ⟨(uniformPMF (Fin 3)).toProbDist, (uniformPMF (Fin 3)).isProbDist_toProbDist⟩
    ∃ (P₀ : Population (Fin 3) 2) (hU : Measurable (Function.uncurry U)),
      HasUniformFloor (1 / 3 : ℝ) (genKernelToPMF G₀ P₀) ∧
        levelNat φ 0 P₀ < (targetLevel φ 0).1 ∧
          (∀ᵐ ω ∂(augmentedChainLaw (Measure.dirac (P₀, G₀)) 2 (defaultTopN φ) U hU),
            Monotone (fun t ↦ levelNat φ 0 (ω t).1)) := by
  let φ : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let U : GenKernelSpace (Fin 3) 2 → Population (Fin 3) 2 → GenKernelSpace (Fin 3) 2 :=
    fun G _ ↦ G
  let G₀ : GenKernelSpace (Fin 3) 2 := fun _ ↦
    ⟨(uniformPMF (Fin 3)).toProbDist, (uniformPMF (Fin 3)).isProbDist_toProbDist⟩
  let P₀ : Population (Fin 3) 2 := ⟨{0, 1}, by decide⟩
  have hU : Measurable (Function.uncurry U) := measurable_fst
  refine ⟨P₀, hU, ?_, ?_, ?_⟩
  · refine hasUniformFloor_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
    have hval : (genKernelToPMF G₀ P₀ x).toReal = (uniformPMF (Fin 3) x).toReal := by
      rw [toReal_genKernelToPMF_apply]; rfl
    rw [hval, toReal_uniformPMF_apply]; norm_num
  · have hopt : optimalFitness φ = 2 := by
      apply le_antisymm
      · rw [optimalFitness_le_iff]; intro i; fin_cases i <;> norm_num [φ]
      · simpa [φ] using le_optimalFitness φ 2
    have hfit₀ : eliteFitness φ P₀ = 1 := by
      apply le_antisymm
      · rw [eliteFitness_le_iff]; intro i hi
        have : i = 0 ∨ i = 1 := by simpa [P₀] using hi
        rcases this with rfl | rfl <;> norm_num [φ]
      · simpa [φ] using le_eliteFitness φ (by simp [P₀] : (1 : Fin 3) ∈ P₀.1)
    have hlt_rank : eliteRank φ P₀ < targetLevel φ 0 := by
      rw [lt_targetLevel_iff φ le_rfl, levelVal_eliteRank]; linarith
    have hlev : level φ 0 P₀ < targetLevel φ 0 := by
      rw [level_def]; exact lt_of_le_of_lt (min_le_right _ _) hlt_rank
    exact hlev
  · exact (monotone_level_and_absorbing_augmentedChain φ 0 (Measure.dirac (P₀, G₀))
      (defaultTopN φ) (isTopN_defaultTopN φ) U hU).mono fun _ h ↦ h.1

end Witness

end Papers.arxiv_2607_22211
