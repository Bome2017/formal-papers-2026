module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kąkol, "Normal sequences without
   strongly normal subsequences", arXiv:2609.17432, https://arxiv.org/abs/2609.17432. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Normal and Strongly Normal Sequences in Dual Banach Spaces

Core definitions and basic structural lemmas for normal sequences, summability domains, strongly
normal sequences, subsequence summability domains $D_B(y^*)$, the cardinal property
$\mathsf{P}_\kappa$ on $\ell_1(\kappa)^*$, and the threshold cardinal $\theta$.

## Main declarations

- `Papers.arxiv_2609_17432.IsNormalSequence`: a sequence in the unit sphere of $E^*$ that
  converges to $0$ in the weak$^*$ topology.
- `Papers.arxiv_2609_17432.summabilityDomain`: the linear subspace $D(y^*)$ of vectors $x \in E$
  satisfying $\sum_{n=0}^{\infty} \|y_n^*(x)\| < \infty$.
- `Papers.arxiv_2609_17432.IsStronglyNormalSequence`: a sequence in the unit sphere of $E^*$
  whose summability domain $D(y^*)$ is norm dense in $E$.
- `Papers.arxiv_2609_17432.IsStronglyNormalSequence.isNormalSequence`: every strongly normal
  sequence is normal.
- `Papers.arxiv_2609_17432.subseqSummabilityDomain`: for an infinite subset
  $B \subseteq \mathbb{N}$ enumerated increasingly as $\{b_0 < b_1 < \cdots\}$, the summability
  domain $D_B(y^*)$ of the subsequence $(y_{b_j}^*)$.
- `Papers.arxiv_2609_17432.HasStronglyNormalSubseqProp`: the property $\mathsf{P}_\kappa$ that
  every normal sequence in $\ell_1(\Gamma)^*$ (for $|\Gamma| = \kappa$) admits a strongly normal
  subsequence.
- `Papers.arxiv_2609_17432.thresholdCardinal`: the least infinite cardinal $\theta$ at which
  $\mathsf{P}_\theta$ fails.

## Source correspondence

- `Kakol_normal_sequences_revised.tex` (Section 1, lines 67–77 and
  105–106; Section 2, lines 130–134; Section 3, lines 343–346; `arXiv:2609.17432`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17432

open Cardinal Filter Topology

section CoreDefinitions

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A sequence `y : ℕ → StrongDual 𝕜 E` is **normal** if every `y n` lies on the unit sphere
(`‖y n‖ = 1`) and `(y n)` converges to `0` in the weak$^*$ topology `WeakDual 𝕜 E`. -/
@[expose]
def IsNormalSequence (y : ℕ → StrongDual 𝕜 E) : Prop :=
  (∀ n : ℕ, ‖y n‖ = 1) ∧ Tendsto (fun n ↦ StrongDual.toWeakDual (y n)) atTop (𝓝 0)

/-- Definitional unfolding of `IsNormalSequence`. -/
theorem isNormalSequence_def (y : ℕ → StrongDual 𝕜 E) :
    IsNormalSequence y =
      ((∀ n : ℕ, ‖y n‖ = 1) ∧ Tendsto (fun n ↦ StrongDual.toWeakDual (y n)) atTop (𝓝 0)) :=
  rfl

/-- Pointwise characterization of normal sequences: `(y n)` is normal if and only if each `y n`
has unit norm and `y n x → 0` for every `x : E`. -/
@[simp]
theorem isNormalSequence_iff {y : ℕ → StrongDual 𝕜 E} :
    IsNormalSequence y ↔ (∀ n : ℕ, ‖y n‖ = 1) ∧ ∀ x : E, Tendsto (fun n ↦ y n x) atTop (𝓝 0) := by
  rw [isNormalSequence_def, tendsto_iff_forall_eval_tendsto_topDualPairing]
  rfl

/-- The **summability domain** $D(y^*) = \{x \in E : \sum_{n=0}^{\infty} \|y_n^*(x)\| < \infty\}$
of a sequence `y : ℕ → StrongDual 𝕜 E`, equipped with its canonical `𝕜`-submodule structure. -/
@[expose]
def summabilityDomain (y : ℕ → StrongDual 𝕜 E) : Submodule 𝕜 E where
  carrier := {x : E | Summable (fun n ↦ ‖y n x‖)}
  zero_mem' := by simp
  add_mem' {x z} hx hz := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hx.add hz)
    simpa only [map_add] using norm_add_le (y n x) (y n z)
  smul_mem' c {x} hx := by
    have hsmul : (fun n ↦ ‖y n (c • x)‖) = fun n ↦ ‖c‖ * ‖y n x‖ := by
      ext n
      rw [map_smul, smul_eq_mul, norm_mul]
    rw [Set.mem_ofPred_eq, hsmul]
    exact hx.mul_left ‖c‖

/-- Membership characterization for `summabilityDomain`. -/
@[simp]
theorem mem_summabilityDomain_iff {y : ℕ → StrongDual 𝕜 E} {x : E} :
    x ∈ summabilityDomain y ↔ Summable (fun n ↦ ‖y n x‖) :=
  Iff.rfl

/-- A sequence `y : ℕ → StrongDual 𝕜 E` is **strongly normal** if every `y n` lies on the unit
sphere (`‖y n‖ = 1`) and its summability domain `summabilityDomain y` is norm dense in `E`. -/
@[expose]
def IsStronglyNormalSequence (y : ℕ → StrongDual 𝕜 E) : Prop :=
  (∀ n : ℕ, ‖y n‖ = 1) ∧ Dense (summabilityDomain y : Set E)

/-- Definitional unfolding of `IsStronglyNormalSequence`. -/
theorem isStronglyNormalSequence_def (y : ℕ → StrongDual 𝕜 E) :
    IsStronglyNormalSequence y =
      ((∀ n : ℕ, ‖y n‖ = 1) ∧ Dense (summabilityDomain y : Set E)) :=
  rfl

/-- Characterization of `IsStronglyNormalSequence`. -/
@[simp]
theorem isStronglyNormalSequence_iff {y : ℕ → StrongDual 𝕜 E} :
    IsStronglyNormalSequence y ↔ (∀ n : ℕ, ‖y n‖ = 1) ∧ Dense (summabilityDomain y : Set E) :=
  Iff.rfl

/-- **Strong normality implies normality**: if `y` is strongly normal, then `y` is normal, because
for any `d ∈ summabilityDomain y` and `x : E`, `‖y n x‖ ≤ ‖x - d‖ + ‖y n d‖` and
`‖y n d‖ → 0`. -/
theorem IsStronglyNormalSequence.isNormalSequence {y : ℕ → StrongDual 𝕜 E}
    (hy : IsStronglyNormalSequence y) : IsNormalSequence y := by
  rw [isNormalSequence_iff]
  refine ⟨hy.1, fun x ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, hd_dist, hd_mem⟩ := Metric.dense_iff.mp hy.2 x (ε / 2) (half_pos hε)
  rw [Metric.mem_ball, dist_comm] at hd_dist
  have hsum : Tendsto (fun n ↦ ‖y n d‖) atTop (𝓝 0) :=
    (mem_summabilityDomain_iff.mp hd_mem).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have h1 : ‖y n x‖ ≤ ‖y n (x - d)‖ + ‖y n d‖ := by
    have hsplit : y n x = y n (x - d) + y n d := by
      rw [← map_add, sub_add_cancel]
    rw [hsplit]
    exact norm_add_le _ _
  have h2 : ‖y n (x - d)‖ < ε / 2 := by
    calc
      ‖y n (x - d)‖ ≤ ‖y n‖ * ‖x - d‖ := ContinuousLinearMap.le_opNorm (y n) (x - d)
      _ = 1 * dist x d := by rw [hy.1 n, dist_eq_norm]
      _ < ε / 2 := by linarith
  have h3 : ‖y n d‖ < ε / 2 := by
    have hnd := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnd
  linarith

/-- For an infinite subset $B = \{b_0 < b_1 < \cdots\} \subseteq \mathbb{N}$ (`B.Infinite`),
the **subsequence summability domain** $D_B(y^*)$ is the summability domain of the subsequence
`(y (Nat.nth (· ∈ B.1) j))_{j ∈ ℕ}`. -/
@[expose]
noncomputable def subseqSummabilityDomain (y : ℕ → StrongDual 𝕜 E)
    (B : {B : Set ℕ // B.Infinite}) : Submodule 𝕜 E :=
  summabilityDomain (fun j ↦ y (Nat.nth (· ∈ B.1) j))

/-- Definitional unfolding of `subseqSummabilityDomain`. -/
theorem subseqSummabilityDomain_def (y : ℕ → StrongDual 𝕜 E) (B : {B : Set ℕ // B.Infinite}) :
    subseqSummabilityDomain y B = summabilityDomain (fun j ↦ y (Nat.nth (· ∈ B.1) j)) :=
  rfl

/-- Membership characterization for `subseqSummabilityDomain`. -/
@[simp]
theorem mem_subseqSummabilityDomain_iff {y : ℕ → StrongDual 𝕜 E}
    {B : {B : Set ℕ // B.Infinite}} {x : E} :
    x ∈ subseqSummabilityDomain y B ↔ Summable (fun j ↦ ‖y (Nat.nth (· ∈ B.1) j) x‖) :=
  Iff.rfl

private lemma nth_mem_range_strictMono {φ : ℕ → ℕ} (hφ : StrictMono φ) (j : ℕ) :
    Nat.nth (· ∈ Set.range φ) j = φ j := by
  have hinf : (Set.range φ).Infinite := Set.infinite_range_of_injective hφ.injective
  have hmono : StrictMono (Nat.nth (· ∈ Set.range φ)) := Nat.nth_strictMono hinf
  have hle₁ : ∀ k : ℕ, φ k ≤ Nat.nth (· ∈ Set.range φ) k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨m, hm⟩ : ∃ m, φ m = Nat.nth (· ∈ Set.range φ) 0 := Nat.nth_mem_of_infinite hinf 0
      exact hm ▸ hφ.monotone (Nat.zero_le m)
    | succ k ih =>
      obtain ⟨m, hm⟩ : ∃ m, φ m = Nat.nth (· ∈ Set.range φ) (k + 1) :=
        Nat.nth_mem_of_infinite hinf (k + 1)
      have hlt : φ k < φ m := lt_of_le_of_lt ih (hm ▸ hmono (Nat.lt_succ_self k))
      exact hm ▸ hφ.monotone (Nat.succ_le_of_lt (hφ.lt_iff_lt.mp hlt))
  have hle₂ : ∀ k : ℕ, Nat.nth (· ∈ Set.range φ) k ≤ φ k := by
    intro k
    induction k with
    | zero =>
      rw [Nat.nth_zero]
      exact Nat.sInf_le ⟨0, rfl⟩
    | succ k ih =>
      rw [Nat.nth_eq_sInf]
      refine Nat.sInf_le ⟨⟨k + 1, rfl⟩, fun i hi ↦ ?_⟩
      calc
        Nat.nth (· ∈ Set.range φ) i ≤ Nat.nth (· ∈ Set.range φ) k :=
          hmono.monotone (Nat.lt_succ_iff.mp hi)
        _ ≤ φ k := ih
        _ < φ (k + 1) := hφ (Nat.lt_succ_self k)
  exact le_antisymm (hle₂ j) (hle₁ j)

/-- For any strictly increasing index sequence `φ : ℕ → ℕ`, the summability domain of `y ∘ φ`
equals `subseqSummabilityDomain y ⟨Set.range φ, Set.infinite_range_of_injective hφ.injective⟩`. -/
theorem subseqSummabilityDomain_range_eq (y : ℕ → StrongDual 𝕜 E) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    subseqSummabilityDomain y ⟨Set.range φ, Set.infinite_range_of_injective hφ.injective⟩ =
      summabilityDomain (y ∘ φ) := by
  ext x
  simp only [mem_subseqSummabilityDomain_iff, mem_summabilityDomain_iff, Function.comp_apply,
    nth_mem_range_strictMono hφ]

/-- If `subseqSummabilityDomain y B` fails to be norm dense for every infinite subset
`B ⊆ ℕ`, then no subsequence `y ∘ φ` (`StrictMono φ`) is strongly normal. -/
theorem not_isStronglyNormalSequence_subseq_of_forall_not_dense {y : ℕ → StrongDual 𝕜 E}
    (hB : ∀ B : {B : Set ℕ // B.Infinite}, ¬ Dense (subseqSummabilityDomain y B : Set E))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ IsStronglyNormalSequence (y ∘ φ) := by
  intro hsn
  let B : {B : Set ℕ // B.Infinite} :=
    ⟨Set.range φ, Set.infinite_range_of_injective hφ.injective⟩
  apply hB B
  rw [subseqSummabilityDomain_range_eq y hφ]
  exact hsn.2

/-- **Functional lower-bound distance criterion**: if `x₀ : E` has unit norm (`‖x₀‖ = 1`),
`D : Submodule 𝕜 E` is a submodule, and there is a sequence of bounded linear functionals
`v : ℕ → StrongDual 𝕜 E` with `‖v m‖ ≤ 1` for all `m`, `Tendsto (fun m ↦ ‖v m x₀‖) atTop (𝓝 1)`,
and `Tendsto (fun m ↦ ‖v m x‖) atTop (𝓝 0)` for every `x ∈ D`, then
`Metric.infDist x₀ (D : Set E) = 1`. -/
theorem infDist_eq_one_of_norm_functional_tendsto {x₀ : E} (hx₀ : ‖x₀‖ = 1) (D : Submodule 𝕜 E)
    (v : ℕ → StrongDual 𝕜 E) (hv_norm : ∀ m : ℕ, ‖v m‖ ≤ 1)
    (hv_x₀ : Tendsto (fun m ↦ ‖v m x₀‖) atTop (𝓝 1))
    (hv_D : ∀ x ∈ D, Tendsto (fun m ↦ ‖v m x‖) atTop (𝓝 0)) :
    Metric.infDist x₀ (D : Set E) = 1 := by
  have hne : (D : Set E).Nonempty := ⟨0, D.zero_mem⟩
  refine le_antisymm ?_ ?_
  · calc
      Metric.infDist x₀ (D : Set E) ≤ dist x₀ 0 := Metric.infDist_le_dist_of_mem D.zero_mem
      _ = ‖x₀‖ := dist_zero_right x₀
      _ = 1 := hx₀
  · rw [Metric.le_infDist hne]
    intro x hxD
    have hlim : Tendsto (fun m ↦ ‖v m x₀‖ - ‖v m x‖) atTop (𝓝 (1 - 0)) :=
      hv_x₀.sub (hv_D x hxD)
    rw [sub_zero] at hlim
    refine le_of_tendsto' hlim fun m ↦ ?_
    have h1 : ‖v m x₀‖ ≤ ‖v m (x₀ - x)‖ + ‖v m x‖ := by
      have hsplit : v m x₀ = v m (x₀ - x) + v m x := by
        rw [← map_add, sub_add_cancel]
      rw [hsplit]
      exact norm_add_le _ _
    have h2 : ‖v m (x₀ - x)‖ ≤ dist x₀ x := by
      calc
        ‖v m (x₀ - x)‖ ≤ ‖v m‖ * ‖x₀ - x‖ := ContinuousLinearMap.le_opNorm (v m) (x₀ - x)
        _ ≤ 1 * dist x₀ x := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hv_norm m) (norm_nonneg _)
        _ = dist x₀ x := one_mul _
    linarith

end CoreDefinitions

section CardinalProperties

universe u

/-- **Property $\mathsf{P}_\kappa$**: for a scalar field `𝕜` (`RCLike 𝕜`) and cardinal
`κ : Cardinal.{u}`, every normal sequence in the dual of `ℓ₁(Γ)` (for any type `Γ : Type u`
with `#Γ = κ`) admits a strongly normal subsequence. -/
@[expose]
def HasStronglyNormalSubseqProp (𝕜 : Type*) [RCLike 𝕜] (κ : Cardinal.{u}) : Prop :=
  ∀ (Γ : Type u), #Γ = κ →
    ∀ (y : ℕ → StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1)),
      IsNormalSequence y → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsStronglyNormalSequence (y ∘ φ)

/-- Definitional unfolding of `HasStronglyNormalSubseqProp`. -/
theorem hasStronglyNormalSubseqProp_def (𝕜 : Type*) [RCLike 𝕜] (κ : Cardinal.{u}) :
    HasStronglyNormalSubseqProp.{u} 𝕜 κ =
      (∀ (Γ : Type u), #Γ = κ →
        ∀ (y : ℕ → StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1)),
          IsNormalSequence y → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsStronglyNormalSequence (y ∘ φ)) :=
  rfl

/-- Characterization of `HasStronglyNormalSubseqProp`. -/
@[simp]
theorem hasStronglyNormalSubseqProp_iff {𝕜 : Type*} [RCLike 𝕜] {κ : Cardinal.{u}} :
    HasStronglyNormalSubseqProp.{u} 𝕜 κ ↔
      ∀ (Γ : Type u), #Γ = κ →
        ∀ (y : ℕ → StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1)),
          IsNormalSequence y → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsStronglyNormalSequence (y ∘ φ) :=
  Iff.rfl

/-- The **threshold cardinal** $\theta = \min\{\kappa \ge \aleph_0 : \neg \mathsf{P}_\kappa\}$
measuring the smallest infinite density at which `ℓ₁(κ)^*` admits a normal sequence without a
strongly normal subsequence. -/
@[expose]
noncomputable def thresholdCardinal (𝕜 : Type*) [RCLike 𝕜] : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | Cardinal.aleph0 ≤ κ ∧ ¬ HasStronglyNormalSubseqProp.{0} 𝕜 κ}

/-- Definitional unfolding of `thresholdCardinal`. -/
theorem thresholdCardinal_def (𝕜 : Type*) [RCLike 𝕜] :
    thresholdCardinal 𝕜 =
      sInf {κ : Cardinal.{0} | Cardinal.aleph0 ≤ κ ∧ ¬ HasStronglyNormalSubseqProp.{0} 𝕜 κ} :=
  rfl

end CardinalProperties

end Papers.arxiv_2609_17432

end
