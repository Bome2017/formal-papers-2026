module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Mixed $p$-Spin Glasses, Cluster Expansion, and Disorder Regimes

Core mathematical definitions under standard Lean axioms for Qiang Wu, *"Approximate Counting for
Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"* (`arXiv:2610.37630v1`),
stated on canonical `Mathlib` and `PaperLib` carriers (`Fin N → Bool`,
`CommunicationComplexity.boolSign`, `BooleanFunction.walshChar`, and `MeasureTheory.Measure`):

- **Interaction orders and spin glass Hamiltonians**: `MixedSpinOrders` ($\mathcal P$ and
  positive couplings $a_p > 0$), `MixedSpinOrders.IsSK`, `MixedSpinOrders.IsHigherOrder`,
  `MixedSpinOrders.IsSKOrHigherOrder`, `Interaction`, `interactionsOfOrder`, `hamiltonian`, and
  `partitionFn`.
- **Entropy, threshold, disorder, and weak-field regime**: `signEntropy` ($I(x)$), `structureFun`
  ($\xi(x)$), `secondMomentThresholdSq` ($\beta_{\mathrm f}^2$), `InWeakFieldRegime`,
  `IsSymmetricUnitVariance`, `IsIIDDisorder`, and `disorderTailProb` ($\tau_N$).
- **Normalized partition function, cluster weights, and comparison parameters**: `scaledCoupling`
  ($x_e$), `baseNormFactor` ($\overline Z_N$), `normPartitionFn` ($\widehat Z_N$), `edgeWeight`
  ($\omega_e$), `usedVertices` ($V(\Gamma)$), `hyperDegree` ($\deg_\Gamma(i)$), `oddVertices`
  ($\partial \Gamma$), `branchingVertices` ($\mathrm{Br}(\Gamma)$), `clusterEdgeProd`
  ($\omega(\Gamma)$), `clusterWeight` ($W_h(\Gamma)$), `localSpinAvg` ($G(S)$), `compBeta`
  ($\beta_+$), `tempRatio` ($\theta$), `compEdgeMass` ($\bar r_{N,p}$), `edgeSecondMoment`
  ($r_{N,p}$), `diagRemainder` ($\Delta$), `thresholdRatio` ($\lambda_+$), `massBoundConst`
  ($C_+$), `lowerTailExp` ($s$), and `lowerTailCutoff` ($c$).

## Main declarations

- `Papers.arxiv_2610_37630.MixedSpinOrders`, `Papers.arxiv_2610_37630.Interaction`,
  `Papers.arxiv_2610_37630.hamiltonian`, `Papers.arxiv_2610_37630.partitionFn`,
  `Papers.arxiv_2610_37630.signEntropy`, `Papers.arxiv_2610_37630.structureFun`,
  `Papers.arxiv_2610_37630.secondMomentThresholdSq`,
  `Papers.arxiv_2610_37630.InWeakFieldRegime`,
  `Papers.arxiv_2610_37630.IsSymmetricUnitVariance`,
  `Papers.arxiv_2610_37630.IsIIDDisorder`, `Papers.arxiv_2610_37630.disorderTailProb`,
  `Papers.arxiv_2610_37630.normPartitionFn`, `Papers.arxiv_2610_37630.clusterWeight`,
  `Papers.arxiv_2610_37630.localSpinAvg`, `Papers.arxiv_2610_37630.massBoundConst`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`):
  - Section 1.1: `MixedSpinOrders`, `Interaction`, `hamiltonian`
    (`\eqref{eq:hamiltonian}`), `partitionFn` (`\eqref{eq:partition}`), `signEntropy`
    (`\eqref{eq:sign-entropy}`), `structureFun`, `secondMomentThresholdSq`
    (`\eqref{eq:graphical-threshold}`), `InWeakFieldRegime` (`\eqref{eq:field-range}`),
    `IsSymmetricUnitVariance`, `IsIIDDisorder` (`\eqref{eq:disorder}`).
  - Section 1.3–1.4:
    `disorderTailProb` (`\eqref{eq:disorder-tail}`), `baseNormFactor`, `normPartitionFn`
    (`\eqref{eq:algorithm-normalization}`).
  - Section 2.1–2.2: `usedVertices`,
    `hyperDegree`, `oddVertices`, `clusterEdgeProd`, `clusterWeight`, `edgeSecondMoment`
    (`\eqref{eq:edge-second-moment}`), `compBeta`, `tempRatio`
    (`\eqref{eq:algorithm-temperature-constants}`), `compEdgeMass`, `diagRemainder`,
    `thresholdRatio`, `massBoundConst` (`\eqref{eq:algorithm-mass-constant}`).
  - Section 3.2, 4.1, 5.2: `localSpinAvg` (`\eqref{eq:local-spin-average}`),
    `branchingVertices`, `lowerTailExp`, `lowerTailCutoff` (`\eqref{eq:lower-tail-constants}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory ProbabilityTheory BooleanFunction
open CommunicationComplexity (boolSign)
open scoped BigOperators BooleanFunction

section SpinGlassOrders

/-- A finite nonempty collection $\mathcal P \subseteq \{2, 3, \ldots\}$ of spin interaction orders
equipped with positive coupling coefficients $(a_p)_{p \in \mathcal P}$. -/
@[ext]
structure MixedSpinOrders where
  /-- Finite set $\mathcal P$ of interaction orders. -/
  orders : Finset ℕ
  /-- Nonemptiness of $\mathcal P$. -/
  orders_nonempty : orders.Nonempty
  /-- Every interaction order $p \in \mathcal P$ satisfies $p \ge 2$. -/
  two_le_order : ∀ p ∈ orders, 2 ≤ p
  /-- Coupling coefficient $a_p$ for interaction order $p$. -/
  coeff : ℕ → ℝ
  /-- Positivity $a_p > 0$ for every $p \in \mathcal P$. -/
  coeff_pos : ∀ p ∈ orders, 0 < coeff p

/-- Predicate characterizing the Sherrington–Kirkpatrick (SK) model: $\mathcal P = \{2\}$ and
$a_2 = 1$. -/
def MixedSpinOrders.IsSK (M : MixedSpinOrders) : Prop :=
  M.orders = {2} ∧ M.coeff 2 = 1

@[simp]
lemma MixedSpinOrders.isSK_iff (M : MixedSpinOrders) :
    M.IsSK ↔ M.orders = {2} ∧ M.coeff 2 = 1 := by
  unfold MixedSpinOrders.IsSK; rfl

/-- Predicate characterizing pure higher-order mixtures: $\mathcal P \subseteq \{3, 4, \ldots\}$. -/
def MixedSpinOrders.IsHigherOrder (M : MixedSpinOrders) : Prop :=
  ∀ p ∈ M.orders, 3 ≤ p

@[simp]
lemma MixedSpinOrders.isHigherOrder_iff (M : MixedSpinOrders) :
    M.IsHigherOrder ↔ ∀ p ∈ M.orders, 3 ≤ p := by
  unfold MixedSpinOrders.IsHigherOrder; rfl

/-- Interaction regimes covered by the paper: either SK ($\mathcal P = \{2\}, a_2 = 1$) or a pure
higher-order mixture ($\mathcal P \subseteq \{3, 4, \ldots\}$). -/
def MixedSpinOrders.IsSKOrHigherOrder (M : MixedSpinOrders) : Prop :=
  M.IsSK ∨ M.IsHigherOrder

@[simp]
lemma MixedSpinOrders.isSKOrHigherOrder_iff (M : MixedSpinOrders) :
    M.IsSKOrHigherOrder ↔ M.IsSK ∨ M.IsHigherOrder := by
  unfold MixedSpinOrders.IsSKOrHigherOrder; rfl

/-- Minimum interaction order $p_m = \min \mathcal P$. -/
noncomputable def MixedSpinOrders.minOrder (M : MixedSpinOrders) : ℕ :=
  M.orders.min' M.orders_nonempty

lemma MixedSpinOrders.minOrder_def (M : MixedSpinOrders) :
    M.minOrder = M.orders.min' M.orders_nonempty := by
  unfold MixedSpinOrders.minOrder; rfl

/-- Maximum interaction order $P = \max \mathcal P$. -/
noncomputable def MixedSpinOrders.maxOrder (M : MixedSpinOrders) : ℕ :=
  M.orders.max' M.orders_nonempty

lemma MixedSpinOrders.maxOrder_def (M : MixedSpinOrders) :
    M.maxOrder = M.orders.max' M.orders_nonempty := by
  unfold MixedSpinOrders.maxOrder; rfl

lemma MixedSpinOrders.minOrder_mem (M : MixedSpinOrders) : M.minOrder ∈ M.orders :=
  Finset.min'_mem M.orders M.orders_nonempty

lemma MixedSpinOrders.maxOrder_mem (M : MixedSpinOrders) : M.maxOrder ∈ M.orders :=
  Finset.max'_mem M.orders M.orders_nonempty

lemma MixedSpinOrders.minOrder_le (M : MixedSpinOrders) {p : ℕ} (hp : p ∈ M.orders) :
    M.minOrder ≤ p :=
  Finset.min'_le M.orders p hp

lemma MixedSpinOrders.le_maxOrder (M : MixedSpinOrders) {p : ℕ} (hp : p ∈ M.orders) :
    p ≤ M.maxOrder :=
  Finset.le_max' M.orders p hp

lemma MixedSpinOrders.two_le_minOrder (M : MixedSpinOrders) : 2 ≤ M.minOrder :=
  M.two_le_order M.minOrder M.minOrder_mem

lemma MixedSpinOrders.two_le_maxOrder (M : MixedSpinOrders) : 2 ≤ M.maxOrder :=
  M.two_le_order M.maxOrder M.maxOrder_mem

lemma MixedSpinOrders.minOrder_le_maxOrder (M : MixedSpinOrders) :
    M.minOrder ≤ M.maxOrder :=
  M.minOrder_le M.maxOrder_mem

lemma MixedSpinOrders.three_le_minOrder_of_isHigherOrder {M : MixedSpinOrders}
    (hM : M.IsHigherOrder) : 3 ≤ M.minOrder :=
  hM M.minOrder M.minOrder_mem

lemma MixedSpinOrders.minOrder_eq_two_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) :
    M.minOrder = 2 := by
  have h1 : M.minOrder ∈ M.orders := M.minOrder_mem
  rw [hM.1, Finset.mem_singleton] at h1
  exact h1

lemma MixedSpinOrders.maxOrder_eq_two_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) :
    M.maxOrder = 2 := by
  have h1 : M.maxOrder ∈ M.orders := M.maxOrder_mem
  rw [hM.1, Finset.mem_singleton] at h1
  exact h1

lemma MixedSpinOrders.not_isHigherOrder_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) :
    ¬ M.IsHigherOrder := by
  intro hho
  have h2 : (2 : ℕ) ∈ M.orders := by rw [hM.1]; exact Finset.mem_singleton_self 2
  exact absurd (hho 2 h2) (by omega)

/-- Hypergraph interaction set $\mathcal E_N = \bigcup_{p \in \mathcal P} \binom{[N]}{p}$ on $N$
spin sites, represented as `{ e : Finset (Fin N) // e.card ∈ M.orders }`. -/
abbrev Interaction (M : MixedSpinOrders) (N : ℕ) : Type :=
  { e : Finset (Fin N) // e.card ∈ M.orders }

/-- Order-$p$ interaction subset $\mathcal E_{N, p} = \{e \in \mathcal E_N : |e| = p\}$. -/
noncomputable def interactionsOfOrder (M : MixedSpinOrders) (N p : ℕ) :
    Finset (Interaction M N) :=
  Finset.univ.filter fun e ↦ e.1.card = p

lemma interactionsOfOrder_def (M : MixedSpinOrders) (N p : ℕ) :
    interactionsOfOrder M N p = Finset.univ.filter fun e ↦ e.1.card = p := by
  unfold interactionsOfOrder; rfl

@[simp]
lemma mem_interactionsOfOrder_iff (M : MixedSpinOrders) (N p : ℕ) (e : Interaction M N) :
    e ∈ interactionsOfOrder M N p ↔ e.1.card = p := by
  simp [interactionsOfOrder_def]

/-- Equivalence between `interactionsOfOrder M N p` (for $p \in \mathcal P$) and
`(Finset.univ : Finset (Fin N)).powersetCard p`. -/
noncomputable def interactionsOfOrderEquiv (M : MixedSpinOrders) (N : ℕ)
    {p : ℕ} (hp : p ∈ M.orders) :
    interactionsOfOrder M N p ≃ (Finset.univ : Finset (Fin N)).powersetCard p where
  toFun e := ⟨e.1.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    (mem_interactionsOfOrder_iff M N p e.1).mp e.2⟩⟩
  invFun s := ⟨⟨s.1, (Finset.mem_powersetCard.mp s.2).2.symm ▸ hp⟩,
    (mem_interactionsOfOrder_iff M N p _).mpr (Finset.mem_powersetCard.mp s.2).2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp]
lemma interactionsOfOrderEquiv_apply_coe (M : MixedSpinOrders) (N : ℕ) {p : ℕ}
    (hp : p ∈ M.orders) (e : interactionsOfOrder M N p) :
    ((interactionsOfOrderEquiv M N hp e) : Finset (Fin N)) = e.1.1 := by
  unfold interactionsOfOrderEquiv; rfl

@[simp]
lemma card_interactionsOfOrder (M : MixedSpinOrders) (N : ℕ) {p : ℕ} (hp : p ∈ M.orders) :
    (interactionsOfOrder M N p).card = Nat.choose N p := by
  rw [← Fintype.card_coe, Fintype.card_congr (interactionsOfOrderEquiv M N hp),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma univ_interactions_eq_biUnion (M : MixedSpinOrders) (N : ℕ) :
    (Finset.univ : Finset (Interaction M N)) =
      M.orders.biUnion (interactionsOfOrder M N) := by
  ext e
  simp [e.2]

lemma pairwiseDisjoint_interactionsOfOrder (M : MixedSpinOrders) (N : ℕ) :
    Set.PairwiseDisjoint (M.orders : Set ℕ) (interactionsOfOrder M N) := by
  intro p _ q _ hpq
  refine Finset.disjoint_left.mpr fun e hsp hsq ↦ ?_
  have h1 : e.1.card = p := (mem_interactionsOfOrder_iff M N p e).mp hsp
  have h2 : e.1.card = q := (mem_interactionsOfOrder_iff M N q e).mp hsq
  exact hpq (h1.symm.trans h2)

lemma card_interaction_univ (M : MixedSpinOrders) (N : ℕ) :
    Fintype.card (Interaction M N) = ∑ p ∈ M.orders, Nat.choose N p := by
  rw [← Finset.card_univ, univ_interactions_eq_biUnion,
    Finset.card_biUnion (pairwiseDisjoint_interactionsOfOrder M N)]
  exact Finset.sum_congr rfl fun p hp ↦ card_interactionsOfOrder M N hp

lemma nonempty_interaction_of_maxOrder_le (M : MixedSpinOrders) {N : ℕ}
    (hN : M.maxOrder ≤ N) : Nonempty (Interaction M N) := by
  obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq
    (show M.maxOrder ≤ (Finset.univ : Finset (Fin N)).card by simp [hN])
  exact ⟨⟨s, hs.2 ▸ M.maxOrder_mem⟩⟩

/-- Mixed $p$-spin Hamiltonian on `Fin N → Bool` using `BooleanFunction.walshChar`:
$$H_N(\sigma; J) = \sum_{p \in \mathcal P} \frac{a_p}{N^{(p - 1) / 2}}
  \sum_{e \in \mathcal E_{N, p}} J_e \sigma_e.$$ -/
noncomputable def hamiltonian (M : MixedSpinOrders) (N : ℕ)
    (σ : Fin N → Bool) (J : Interaction M N → ℝ) : ℝ :=
  ∑ p ∈ M.orders, (M.coeff p / (N : ℝ) ^ (((p : ℝ) - 1) / 2)) *
    ∑ e ∈ interactionsOfOrder M N p, J e * walshChar e.1 σ

lemma hamiltonian_def (M : MixedSpinOrders) (N : ℕ)
    (σ : Fin N → Bool) (J : Interaction M N → ℝ) :
    hamiltonian M N σ J =
      ∑ p ∈ M.orders, (M.coeff p / (N : ℝ) ^ (((p : ℝ) - 1) / 2)) *
        ∑ e ∈ interactionsOfOrder M N p, J e * walshChar e.1 σ := by
  unfold hamiltonian; rfl

lemma hamiltonian_eq_sum_univ (M : MixedSpinOrders) (N : ℕ)
    (σ : Fin N → Bool) (J : Interaction M N → ℝ) :
    hamiltonian M N σ J =
      ∑ e : Interaction M N,
        (M.coeff e.1.card * J e / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) *
          walshChar e.1 σ := by
  rw [hamiltonian_def]
  have hrhs : (∑ e : Interaction M N,
        (M.coeff e.1.card * J e / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) *
          walshChar e.1 σ) =
      ∑ p ∈ M.orders, ∑ e ∈ interactionsOfOrder M N p,
        (M.coeff e.1.card * J e / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)) *
          walshChar e.1 σ := by
    rw [univ_interactions_eq_biUnion]
    exact Finset.sum_biUnion (pairwiseDisjoint_interactionsOfOrder M N)
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [(mem_interactionsOfOrder_iff M N p e).mp he]
  ring

/-- Partition function at inverse temperature $\beta$ and homogeneous external field $h$:
$$Z_N(\beta, h; J) = \sum_{\sigma \in \{-1, 1\}^N}
  \exp\!\left(\beta H_N(\sigma; J) + h \sum_{i=1}^N \sigma_i\right).$$ -/
noncomputable def partitionFn (M : MixedSpinOrders) (N : ℕ)
    (β h : ℝ) (J : Interaction M N → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool,
    Real.exp (β * hamiltonian M N σ J + h * ∑ i : Fin N, boolSign (σ i))

lemma partitionFn_def (M : MixedSpinOrders) (N : ℕ)
    (β h : ℝ) (J : Interaction M N → ℝ) :
    partitionFn M N β h J =
      ∑ σ : Fin N → Bool,
        Real.exp (β * hamiltonian M N σ J + h * ∑ i : Fin N, boolSign (σ i)) := by
  unfold partitionFn; rfl

lemma partitionFn_pos (M : MixedSpinOrders) (N : ℕ)
    (β h : ℝ) (J : Interaction M N → ℝ) :
    0 < partitionFn M N β h J := by
  rw [partitionFn_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨fun _ ↦ false, Finset.mem_univ _⟩

end SpinGlassOrders

section EntropyDisorderAndClusterDefs

/-- Binary spin-magnetization entropy function
$$I(x) = \frac{1 + x}{2} \log(1 + x) + \frac{1 - x}{2} \log(1 - x)$$
for $x \in [-1, 1]$ (with $0 \log 0 = 0$). -/
noncomputable def signEntropy (x : ℝ) : ℝ :=
  ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x)

lemma signEntropy_def (x : ℝ) :
    signEntropy x =
      ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) := by rfl

/-- Structure function $\xi(x) = \sum_{p \in \mathcal P} \frac{a_p^2 x^p}{p!}$. -/
noncomputable def structureFun (M : MixedSpinOrders) (x : ℝ) : ℝ :=
  ∑ p ∈ M.orders, (M.coeff p) ^ 2 * x ^ p / (p.factorial : ℝ)

lemma structureFun_def (M : MixedSpinOrders) (x : ℝ) :
    structureFun M x = ∑ p ∈ M.orders, (M.coeff p) ^ 2 * x ^ p / (p.factorial : ℝ) := by rfl

/-- Second-moment inverse-temperature threshold squared:
$$\beta_{\mathrm f}^2 = \inf_{0 < x \le 1} \frac{I(x)}{\xi(x)}.$$ -/
noncomputable def secondMomentThresholdSq (M : MixedSpinOrders) : ℝ :=
  sInf ((fun x : ℝ ↦ signEntropy x / structureFun M x) '' Set.Ioc 0 1)

lemma secondMomentThresholdSq_def (M : MixedSpinOrders) :
    secondMomentThresholdSq M =
      sInf ((fun x : ℝ ↦ signEntropy x / structureFun M x) '' Set.Ioc 0 1) := by rfl

/-- Subcritical inverse-temperature and weak external field regime:
$0 < \beta_0 < \beta_{\mathrm f}$, $\rho_0 > 0$, $0 \le \beta \le \beta_0$, and
$|h| \le \rho_0 N^{-1/4}$. -/
def InWeakFieldRegime (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ) (β h : ℝ) : Prop :=
  0 < β₀ ∧ β₀ ^ 2 < secondMomentThresholdSq M ∧ 0 < ρ₀ ∧
    0 ≤ β ∧ β ≤ β₀ ∧ |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))

@[simp]
lemma inWeakFieldRegime_iff (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) (N : ℕ) (β h : ℝ) :
    InWeakFieldRegime M β₀ ρ₀ N β h ↔
      0 < β₀ ∧ β₀ ^ 2 < secondMomentThresholdSq M ∧ 0 < ρ₀ ∧
        0 ≤ β ∧ β ≤ β₀ ∧ |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  unfold InWeakFieldRegime; rfl

lemma InWeakFieldRegime.beta0_pos {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} {N : ℕ} {β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) : 0 < β₀ := hr.1

lemma InWeakFieldRegime.beta0_sq_lt {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} {N : ℕ} {β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) : β₀ ^ 2 < secondMomentThresholdSq M := hr.2.1

lemma InWeakFieldRegime.rho0_pos {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} {N : ℕ} {β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) : 0 < ρ₀ := hr.2.2.1

lemma InWeakFieldRegime.beta_nonneg {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} {N : ℕ} {β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) : 0 ≤ β := hr.2.2.2.1

lemma InWeakFieldRegime.beta_le {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} {N : ℕ} {β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) : β ≤ β₀ := hr.2.2.2.2.1

lemma InWeakFieldRegime.abs_h_le {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} {N : ℕ} {β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
  hr.2.2.2.2.2

/-- Symmetric, unit-variance probability distribution $\mu$ on $\mathbb R$. -/
structure IsSymmetricUnitVariance (μ : Measure ℝ) : Prop where
  /-- $\mu$ is a probability measure on $\mathbb R$. -/
  isProb : IsProbabilityMeasure μ
  /-- Symmetry about zero: $\mu \circ (-\mathrm{id})^{-1} = \mu$. -/
  symm : μ.map Neg.neg = μ
  /-- Square-integrability of the coordinate under $\mu$. -/
  sq_integrable : Integrable (fun x : ℝ ↦ x ^ 2) μ
  /-- Unit second moment $\mathbb E[J_0^2] = 1$. -/
  second_moment : ∫ x : ℝ, x ^ 2 ∂μ = 1

/-- Independent and identically distributed disorder array $J = (J_e)_{e \in \mathcal E_N}$ with
common symmetric unit-variance law $\mu$ on a probability space $(\Omega, P)$. -/
structure IsIIDDisorder (M : MixedSpinOrders) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℝ) (J : Ω → Interaction M N → ℝ) : Prop where
  /-- $(\Omega, P)$ is a probability space. -/
  isProb : IsProbabilityMeasure P
  /-- Common law $\mu$ satisfies symmetry and unit variance. -/
  law_symm_unit : IsSymmetricUnitVariance μ
  /-- Every entry $J_e$ is measurable. -/
  measurable_entry : ∀ e : Interaction M N, Measurable (fun ω ↦ J ω e)
  /-- Mutual independence of the disorder entries $(J_e)_{e \in \mathcal E_N}$. -/
  indep : iIndepFun (fun e ω ↦ J ω e) P
  /-- Common marginal distribution $\mu$ for each entry $J_e$. -/
  marginal : ∀ e : Interaction M N, P.map (fun ω ↦ J ω e) = μ

/-- Explicit disorder union-bound tail:
$$\tau_N = \sum_{p \in \mathcal P} \binom{N}{p}
  \mathbb P\bigl(|a_p J_0| > c N^{(p - 1) / 2}\bigr).$$ -/
noncomputable def disorderTailProb (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ)
    (c : ℝ) : ℝ :=
  ∑ p ∈ M.orders, (Nat.choose N p : ℝ) *
    (μ { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |M.coeff p * x| }).toReal

lemma disorderTailProb_def (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ) (c : ℝ) :
    disorderTailProb M μ N c =
      ∑ p ∈ M.orders, (Nat.choose N p : ℝ) *
        (μ { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |M.coeff p * x| }).toReal := by rfl

lemma disorderTailProb_nonneg (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ) (c : ℝ) :
    0 ≤ disorderTailProb M μ N c := by
  rw [disorderTailProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg

/-- Scaled interaction coupling $x_e = \frac{\beta a_{|e|} J_e}{N^{(|e| - 1) / 2}}$. -/
noncomputable def scaledCoupling (M : MixedSpinOrders) (N : ℕ) (β : ℝ)
    (J : Interaction M N → ℝ) (e : Interaction M N) : ℝ :=
  β * M.coeff e.1.card * J e / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2)

@[simp]
lemma scaledCoupling_apply (M : MixedSpinOrders) (N : ℕ) (β : ℝ)
    (J : Interaction M N → ℝ) (e : Interaction M N) :
    scaledCoupling M N β J e =
      β * M.coeff e.1.card * J e / (N : ℝ) ^ (((e.1.card : ℝ) - 1) / 2) := by rfl

/-- Hyperbolic-cosine normalization factor $\overline Z_N = \prod_{e \in \mathcal E_N} \cosh x_e$.
-/
noncomputable def baseNormFactor (M : MixedSpinOrders) (N : ℕ) (β : ℝ)
    (J : Interaction M N → ℝ) : ℝ :=
  ∏ e : Interaction M N, Real.cosh (scaledCoupling M N β J e)

lemma baseNormFactor_def (M : MixedSpinOrders) (N : ℕ) (β : ℝ) (J : Interaction M N → ℝ) :
    baseNormFactor M N β J =
      ∏ e : Interaction M N, Real.cosh (scaledCoupling M N β J e) := by rfl

lemma baseNormFactor_pos (M : MixedSpinOrders) (N : ℕ) (β : ℝ) (J : Interaction M N → ℝ) :
    0 < baseNormFactor M N β J := by
  rw [baseNormFactor_def]
  exact Finset.prod_pos fun e _ ↦ Real.cosh_pos _

/-- Normalized partition function $\widehat Z_N = \frac{Z_N}{(2 \cosh h)^N \overline Z_N}$. -/
noncomputable def normPartitionFn (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (J : Interaction M N → ℝ) : ℝ :=
  partitionFn M N β h J / ((2 * Real.cosh h) ^ N * baseNormFactor M N β J)

lemma normPartitionFn_def (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (J : Interaction M N → ℝ) :
    normPartitionFn M N β h J =
      partitionFn M N β h J / ((2 * Real.cosh h) ^ N * baseNormFactor M N β J) := by rfl

lemma normPartitionFn_pos (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (J : Interaction M N → ℝ) :
    0 < normPartitionFn M N β h J := by
  rw [normPartitionFn_def]
  have hch : 0 < 2 * Real.cosh h := mul_pos two_pos (Real.cosh_pos h)
  exact div_pos (partitionFn_pos M N β h J) (mul_pos (pow_pos hch N) (baseNormFactor_pos M N β J))

/-- Hyperbolic-tangent interaction weight $\omega_e = \tanh x_e$. -/
noncomputable def edgeWeight (M : MixedSpinOrders) (N : ℕ) (β : ℝ)
    (J : Interaction M N → ℝ) (e : Interaction M N) : ℝ :=
  Real.tanh (scaledCoupling M N β J e)

@[simp]
lemma edgeWeight_apply (M : MixedSpinOrders) (N : ℕ) (β : ℝ)
    (J : Interaction M N → ℝ) (e : Interaction M N) :
    edgeWeight M N β J e = Real.tanh (scaledCoupling M N β J e) := by rfl

/-- Used vertex set $V(\Gamma) = \bigcup_{e \in \Gamma} e$ of a cluster $\Gamma \subseteq
\mathcal E_N$. -/
def usedVertices {M : MixedSpinOrders} {N : ℕ} (Γ : Finset (Interaction M N)) :
    Finset (Fin N) :=
  Γ.biUnion Subtype.val

lemma usedVertices_def {M : MixedSpinOrders} {N : ℕ} (Γ : Finset (Interaction M N)) :
    usedVertices Γ = Γ.biUnion Subtype.val := by rfl

@[simp]
lemma mem_usedVertices_iff {M : MixedSpinOrders} {N : ℕ} (Γ : Finset (Interaction M N))
    (i : Fin N) : i ∈ usedVertices Γ ↔ ∃ e ∈ Γ, i ∈ e.1 := by
  simp [usedVertices_def]

@[simp]
lemma usedVertices_empty {M : MixedSpinOrders} {N : ℕ} :
    usedVertices (∅ : Finset (Interaction M N)) = ∅ := by rfl

/-- Vertex degree $\deg_\Gamma(i) = |\{e \in \Gamma : i \in e\}|$ in a cluster $\Gamma$. -/
def hyperDegree {M : MixedSpinOrders} {N : ℕ} (Γ : Finset (Interaction M N))
    (i : Fin N) : ℕ :=
  (Γ.filter fun e ↦ i ∈ e.1).card

lemma hyperDegree_def {M : MixedSpinOrders} {N : ℕ} (Γ : Finset (Interaction M N))
    (i : Fin N) : hyperDegree Γ i = (Γ.filter fun e ↦ i ∈ e.1).card := by rfl

@[simp]
lemma hyperDegree_empty {M : MixedSpinOrders} {N : ℕ} (i : Fin N) :
    hyperDegree (∅ : Finset (Interaction M N)) i = 0 := by rfl

lemma hyperDegree_pos_iff {M : MixedSpinOrders} {N : ℕ} (Γ : Finset (Interaction M N))
    (i : Fin N) : 0 < hyperDegree Γ i ↔ i ∈ usedVertices Γ := by
  rw [hyperDegree_def, Finset.card_pos, Finset.filter_nonempty_iff, mem_usedVertices_iff]

/-- Odd-degree boundary $\partial \Gamma = \{i \in [N] : \deg_\Gamma(i) \text{ is odd}\}$. -/
noncomputable def oddVertices {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) : Finset (Fin N) :=
  by classical exact Finset.univ.filter fun i ↦ Odd (hyperDegree Γ i)

@[simp]
lemma mem_oddVertices_iff {M : MixedSpinOrders} {N : ℕ} (Γ : Finset (Interaction M N))
    (i : Fin N) : i ∈ oddVertices Γ ↔ Odd (hyperDegree Γ i) := by
  classical simp [oddVertices]

@[simp]
lemma oddVertices_empty {M : MixedSpinOrders} {N : ℕ} :
    oddVertices (∅ : Finset (Interaction M N)) = ∅ := by
  ext i; simp

/-- Branching vertex set $\mathrm{Br}(\Gamma) = \{i \in [N] : \deg_\Gamma(i) \ge 3\}$. -/
def branchingVertices {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ 3 ≤ hyperDegree Γ i

lemma branchingVertices_def {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) :
    branchingVertices Γ = Finset.univ.filter fun i ↦ 3 ≤ hyperDegree Γ i := by rfl

@[simp]
lemma mem_branchingVertices_iff {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) (i : Fin N) :
    i ∈ branchingVertices Γ ↔ 3 ≤ hyperDegree Γ i := by
  simp [branchingVertices_def]

@[simp]
lemma branchingVertices_empty {M : MixedSpinOrders} {N : ℕ} :
    branchingVertices (∅ : Finset (Interaction M N)) = ∅ := by
  ext i; simp

/-- Cluster edge-weight product $\omega(\Gamma) = \prod_{e \in \Gamma} \omega_e$. -/
def clusterEdgeProd {M : MixedSpinOrders} {N : ℕ} (ω : Interaction M N → ℝ)
    (Γ : Finset (Interaction M N)) : ℝ :=
  ∏ e ∈ Γ, ω e

lemma clusterEdgeProd_def {M : MixedSpinOrders} {N : ℕ} (ω : Interaction M N → ℝ)
    (Γ : Finset (Interaction M N)) : clusterEdgeProd ω Γ = ∏ e ∈ Γ, ω e := by rfl

@[simp]
lemma clusterEdgeProd_empty {M : MixedSpinOrders} {N : ℕ} (ω : Interaction M N → ℝ) :
    clusterEdgeProd ω ∅ = 1 := by rfl

/-- Cluster weight $W_h(\Gamma) = (\tanh h)^{|\partial \Gamma|} \prod_{e \in \Gamma} \omega_e$. -/
noncomputable def clusterWeight {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (Γ : Finset (Interaction M N)) : ℝ :=
  Real.tanh h ^ (oddVertices Γ).card * clusterEdgeProd ω Γ

lemma clusterWeight_def {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (Γ : Finset (Interaction M N)) :
    clusterWeight h ω Γ = Real.tanh h ^ (oddVertices Γ).card * clusterEdgeProd ω Γ := by rfl

@[simp]
lemma clusterWeight_empty {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) : clusterWeight h ω ∅ = 1 := by
  simp [clusterWeight_def]

/-- Local spin average on $S \subseteq [N]$:
$$G(S) = \frac{1}{(2\cosh h)^{|S|}} \sum_{\sigma \in \{-1, 1\}^S}
  e^{h \sum_{i \in S} \sigma_i}
  \prod_{e \in \mathcal E_N,\, e \subseteq S} (1 + \omega_e \sigma_e).$$ -/
noncomputable def localSpinAvg (M : MixedSpinOrders) (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) (S : Finset (Fin N)) : ℝ :=
  (1 / (2 * Real.cosh h) ^ S.card) *
    ∑ σ : S → Bool,
      Real.exp (h * ∑ i : S, boolSign (σ i)) *
        ∏ e ∈ (Finset.univ : Finset (Interaction M N)).filter (fun e ↦ e.1 ⊆ S),
          (1 + ω e * ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ e.1), boolSign (σ i))

lemma localSpinAvg_def (M : MixedSpinOrders) (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) (S : Finset (Fin N)) :
    localSpinAvg M N h ω S =
      (1 / (2 * Real.cosh h) ^ S.card) *
        ∑ σ : S → Bool,
          Real.exp (h * ∑ i : S, boolSign (σ i)) *
            ∏ e ∈ (Finset.univ : Finset (Interaction M N)).filter (fun e ↦ e.1 ⊆ S),
              (1 + ω e * ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ e.1), boolSign (σ i)) := by rfl

/-- Edge second moment $r_{N, p} = \mathbb E\bigl[\tanh^2\bigl(\beta a_p J_0 /
N^{(p - 1) / 2}\bigr)\bigr]$. -/
noncomputable def edgeSecondMoment (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ)
    (β : ℝ) (p : ℕ) : ℝ :=
  ∫ x : ℝ, Real.tanh (β * M.coeff p * x / (N : ℝ) ^ (((p : ℝ) - 1) / 2)) ^ 2 ∂μ

lemma edgeSecondMoment_def (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ) (β : ℝ) (p : ℕ) :
    edgeSecondMoment M μ N β p =
      ∫ x : ℝ, Real.tanh (β * M.coeff p * x / (N : ℝ) ^ (((p : ℝ) - 1) / 2)) ^ 2 ∂μ := by rfl

/-- Comparison inverse temperature $\beta_+ = \frac{\beta_0 + \beta_{\mathrm f}}{2}$. -/
noncomputable def compBeta (M : MixedSpinOrders) (β₀ : ℝ) : ℝ :=
  (β₀ + Real.sqrt (secondMomentThresholdSq M)) / 2

lemma compBeta_def (M : MixedSpinOrders) (β₀ : ℝ) :
    compBeta M β₀ = (β₀ + Real.sqrt (secondMomentThresholdSq M)) / 2 := by rfl

/-- Subcritical temperature ratio $\theta = \beta_0 / \beta_+$. -/
noncomputable def tempRatio (M : MixedSpinOrders) (β₀ : ℝ) : ℝ :=
  β₀ / compBeta M β₀

lemma tempRatio_def (M : MixedSpinOrders) (β₀ : ℝ) :
    tempRatio M β₀ = β₀ / compBeta M β₀ := by rfl

/-- Comparison edge weight $\bar r_{N, p} = \beta_+^2 a_p^2 / N^{p - 1}$. -/
noncomputable def compEdgeMass (M : MixedSpinOrders) (β₀ : ℝ) (N p : ℕ) : ℝ :=
  (compBeta M β₀) ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1)

lemma compEdgeMass_def (M : MixedSpinOrders) (β₀ : ℝ) (N p : ℕ) :
    compEdgeMass M β₀ N p = (compBeta M β₀) ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1) := by rfl

/-- Diagonal remainder constant $\Delta = \sum_{p \in \mathcal P} \frac{a_p^2}{2(p - 2)!}$. -/
noncomputable def diagRemainder (M : MixedSpinOrders) : ℝ :=
  ∑ p ∈ M.orders, (M.coeff p) ^ 2 / (2 * ((p - 2).factorial : ℝ))

lemma diagRemainder_def (M : MixedSpinOrders) :
    diagRemainder M = ∑ p ∈ M.orders, (M.coeff p) ^ 2 / (2 * ((p - 2).factorial : ℝ)) := by rfl

/-- Comparison threshold ratio $\lambda_+ = \beta_+^2 / \beta_{\mathrm f}^2$. -/
noncomputable def thresholdRatio (M : MixedSpinOrders) (β₀ : ℝ) : ℝ :=
  (compBeta M β₀) ^ 2 / secondMomentThresholdSq M

lemma thresholdRatio_def (M : MixedSpinOrders) (β₀ : ℝ) :
    thresholdRatio M β₀ = (compBeta M β₀) ^ 2 / secondMomentThresholdSq M := by rfl

/-- Second-moment total mass constant
$$C_+ = \exp\!\left(\beta_+^2 \Delta + \frac{1 + \lambda_+}{2(1 - \lambda_+)} \rho_0^4\right)
  \frac{3 + \lambda_+}{1 - \lambda_+}.$$ -/
noncomputable def massBoundConst (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  Real.exp ((compBeta M β₀) ^ 2 * diagRemainder M +
      ((1 + thresholdRatio M β₀) / (2 * (1 - thresholdRatio M β₀))) * ρ₀ ^ 4) *
    ((3 + thresholdRatio M β₀) / (1 - thresholdRatio M β₀))

lemma massBoundConst_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    massBoundConst M β₀ ρ₀ =
      Real.exp ((compBeta M β₀) ^ 2 * diagRemainder M +
          ((1 + thresholdRatio M β₀) / (2 * (1 - thresholdRatio M β₀))) * ρ₀ ^ 4) *
        ((3 + thresholdRatio M β₀) / (1 - thresholdRatio M β₀)) := by rfl

/-- Lower-tail negative-moment exponent $s = \theta^{-1/2} - 1$. -/
noncomputable def lowerTailExp (M : MixedSpinOrders) (β₀ : ℝ) : ℝ :=
  (tempRatio M β₀) ^ (-(1 / 2 : ℝ)) - 1

lemma lowerTailExp_def (M : MixedSpinOrders) (β₀ : ℝ) :
    lowerTailExp M β₀ = (tempRatio M β₀) ^ (-(1 / 2 : ℝ)) - 1 := by rfl

/-- Inverse hyperbolic tangent $\mathrm{arctanh}(y) = \frac{1}{2}\log\frac{1 + y}{1 - y}$ on
$(-1, 1)$. -/
noncomputable def realArctanh (y : ℝ) : ℝ :=
  Real.log ((1 + y) / (1 - y)) / 2

lemma realArctanh_def (y : ℝ) : realArctanh y = Real.log ((1 + y) / (1 - y)) / 2 := by rfl

/-- Disorder magnitude cutoff constant $c = \mathrm{arctanh}(\theta / 2) / \beta_0$. -/
noncomputable def lowerTailCutoff (M : MixedSpinOrders) (β₀ : ℝ) : ℝ :=
  realArctanh (tempRatio M β₀ / 2) / β₀

lemma lowerTailCutoff_def (M : MixedSpinOrders) (β₀ : ℝ) :
    lowerTailCutoff M β₀ = realArctanh (tempRatio M β₀ / 2) / β₀ := by rfl

end EntropyDisorderAndClusterDefs

end Papers.arxiv_2610_37630
