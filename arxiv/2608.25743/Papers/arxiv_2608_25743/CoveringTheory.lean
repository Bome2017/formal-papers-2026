module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2608_25743.Defs

import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Empirical Covering Numbers, Sigmoid Derivative Bounds, and Györfi Covering Theory

This module develops the covering-number and pseudo-dimension prerequisites used in the proof of
Lemma 4 and Lemma 15 of Kohler, Krzyżak, and Molinero Römer
(`arXiv:2608.25743v1`):

- Empirical $L_p$ and $L_1$ distances `empLpDist`, `empL1Dist`, finite covers `IsEmpLpCover`,
  `IsEmpL1Cover`, truncated function classes `truncClass`, and empirical covering numbers
  `empLpCoveringNumber`, `empL1CoveringNumber`, with triangle inequality, rescaling, shift
  invariance, and the $L^\infty$-to-$L_p$ truncation approximation lemma (`ple4eq5`).
- Explicit polynomial representation `sigmoidDerivCoeff` for `iteratedDeriv s Real.sigmoid` and
  the factorial bound `|iteratedDeriv s Real.sigmoid y| ≤ 2^(s - 1) * (s + 1)!`.
- Györfi et al. (2002) Theorem 9.5: finite-dimensional subspaces `V : Submodule ℝ (α → ℝ)` and
  their truncations `truncClass β (V : Set (α → ℝ))` satisfy `HasPseudoDimLe _ (finrank ℝ V)`.
- Györfi et al. (2002) Theorem 9.4: $n$-independent empirical $L_1$ covering bound
  `3 * (3 * Real.exp 1 * B / ε) ^ (2 * D + 2)` via maximal separation packing and Pollard's
  probabilistic counting method with Sauer–Shelah–Perles growth.

## Main declarations

- `Papers.arxiv_2608_25743.empLpDist`, `Papers.arxiv_2608_25743.empL1Dist`,
  `Papers.arxiv_2608_25743.IsEmpLpCover`, `Papers.arxiv_2608_25743.IsEmpL1Cover`,
  `Papers.arxiv_2608_25743.truncClass`, `Papers.arxiv_2608_25743.empLpCoveringNumber`,
  `Papers.arxiv_2608_25743.empL1CoveringNumber`,
  `Papers.arxiv_2608_25743.empLpCoveringNumber_truncClass_le_of_approx`,
  `Papers.arxiv_2608_25743.empL1CoveringNumber_truncClass_le_of_approx`.
- `Papers.arxiv_2608_25743.sigmoidDerivCoeff`,
  `Papers.arxiv_2608_25743.iteratedDeriv_sigmoid_eq_sum`,
  `Papers.arxiv_2608_25743.abs_sigmoidDerivCoeff_le`,
  `Papers.arxiv_2608_25743.abs_iteratedDeriv_sigmoid_le`.
- `Papers.arxiv_2608_25743.hasPseudoDimLe_submodule`,
  `Papers.arxiv_2608_25743.hasPseudoDimLe_truncClass`,
  `Papers.arxiv_2608_25743.hasPseudoDimLe_add_const`,
  `Papers.arxiv_2608_25743.hasPseudoDimLe_truncClass_submodule`.
- `Papers.arxiv_2608_25743.empL1CoveringNumber_le_of_hasPseudoDimLe`,
  `Papers.arxiv_2608_25743.empL1CoveringNumber_truncClass_submodule_le`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 1.7 (lines 868–892): `empLpDist`, `IsEmpLpCover`, `truncClass`, `empLpCoveringNumber`.
- Lemma 4, Step 1 (lines 1938–1990): `sigmoidDerivCoeff`, `iteratedDeriv_sigmoid_eq_sum`,
  `abs_sigmoidDerivCoeff_le`, `abs_iteratedDeriv_sigmoid_le`.
- Lemma 4, Step 4 (, lines 2157–2166):
  `empLpCoveringNumber_truncClass_le_of_approx`.
- Lemma 4, Step 3 (lines 2454–2490) and Lemma 15 (lines 4949–4963): Györfi et al. (2002)
  Theorems 9.5 and 9.4 (`hasPseudoDimLe_truncClass_submodule`,
  `empL1CoveringNumber_le_of_hasPseudoDimLe`, `empL1CoveringNumber_truncClass_submodule_le`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter ProbabilityTheory Real Set
open scoped BigOperators ENNReal Nat NNReal

namespace Papers.arxiv_2608_25743

/-! ### Empirical $L_p$ and $L_1$ Covering Numbers -/

section EmpiricalCovering

/-- Empirical $L_p$ semidistance `((1 / n) ∑_{k=1}^n |f(x_k) - g(x_k)|^p)^{1 / p}` on `x`. -/
noncomputable def empLpDist {α : Type*} {n : ℕ} (p : ℝ) (x : Fin n → α)
    (f g : α → ℝ) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p) ^ (1 / p)

lemma empLpDist_def {α : Type*} {n : ℕ} (p : ℝ) (x : Fin n → α) (f g : α → ℝ) :
    empLpDist p x f g = ((n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p) ^ (1 / p) := rfl

/-- Empirical $L_1$ semidistance `(1 / n) ∑_{k=1}^n |f(x_k) - g(x_k)|` on `x`. -/
noncomputable def empL1Dist {α : Type*} {n : ℕ} (x : Fin n → α) (f g : α → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)|

lemma empL1Dist_def {α : Type*} {n : ℕ} (x : Fin n → α) (f g : α → ℝ) :
    empL1Dist x f g = (n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| := rfl

@[simp, grind =]
lemma empLpDist_one {α : Type*} {n : ℕ} (x : Fin n → α) (f g : α → ℝ) :
    empLpDist 1 x f g = empL1Dist x f g := by
  simp [empLpDist_def, empL1Dist_def]

lemma empLpDist_nonneg {α : Type*} {n : ℕ} (p : ℝ) (x : Fin n → α) (f g : α → ℝ) :
    0 ≤ empLpDist p x f g := by
  rw [empLpDist_def]
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) _

lemma empL1Dist_nonneg {α : Type*} {n : ℕ} (x : Fin n → α) (f g : α → ℝ) :
    0 ≤ empL1Dist x f g := by
  rw [← empLpDist_one]
  exact empLpDist_nonneg 1 x f g

lemma empLpDist_self {α : Type*} {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin n → α) (f : α → ℝ) :
    empLpDist p x f f = 0 := by
  rw [empLpDist_def]
  simp only [sub_self, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero, mul_zero]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

lemma empLpDist_comm {α : Type*} {n : ℕ} (p : ℝ) (x : Fin n → α) (f g : α → ℝ) :
    empLpDist p x f g = empLpDist p x g f := by
  simp only [empLpDist_def, abs_sub_comm]

lemma empL1Dist_comm {α : Type*} {n : ℕ} (x : Fin n → α) (f g : α → ℝ) :
    empL1Dist x f g = empL1Dist x g f := by
  simp only [empL1Dist_def, abs_sub_comm]

lemma empLpDist_smul {α : Type*} {n : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (x : Fin n → α)
    (f g : α → ℝ) :
    empLpDist p x (fun a ↦ c * f a) (fun a ↦ c * g a) = |c| * empLpDist p x f g := by
  rw [empLpDist_def, empLpDist_def]
  have hsum : ∑ i : Fin n, |c * f (x i) - c * g (x i)| ^ p =
      |c| ^ p * ∑ i : Fin n, |f (x i) - g (x i)| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  rw [hsum, mul_left_comm, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))]
  congr 1
  rw [one_div, Real.rpow_rpow_inv (abs_nonneg c) hp.ne']

/-- Triangle inequality for empirical $L_p$ semidistance (`1 ≤ p`) via `PiLp`. -/
theorem empLpDist_triangle {α : Type*} {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x : Fin n → α)
    (f g h : α → ℝ) :
    empLpDist p x f h ≤ empLpDist p x f g + empLpDist p x g h := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.one_le_ofReal.mpr hp
  have hq_pos : 0 < q.toReal := by simpa [q, ENNReal.toReal_ofReal hp_pos.le] using hp_pos
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hpi : ∀ u v : α → ℝ,
      empLpDist p x u v =
        ((n : ℝ)⁻¹) ^ (1 / p) *
          ‖(WithLp.toLp q (fun i : Fin n ↦ u (x i) - v (x i)) :
            PiLp q (fun _ : Fin n ↦ ℝ))‖ := fun u v ↦ by
    rw [empLpDist_def, PiLp.norm_eq_sum hq_pos]
    simp only [Real.norm_eq_abs, hq_real]
    rw [Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hpi f h, hpi f g, hpi g h, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) _)
  have hadd : (WithLp.toLp q (fun i : Fin n ↦ f (x i) - h (x i)) :
        PiLp q (fun _ : Fin n ↦ ℝ)) =
      WithLp.toLp q (fun i : Fin n ↦ f (x i) - g (x i)) +
        WithLp.toLp q (fun i : Fin n ↦ g (x i) - h (x i)) := by
    ext i
    simp [sub_add_sub_cancel]
  rw [hadd]
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  exact norm_add_le _ _

/-- Uniform pointwise error `|f (x i) - g (x i)| ≤ δ` bounds empirical $L_p$ distance by `δ`. -/
theorem empLpDist_le_of_forall_abs_le {α : Type*} {n : ℕ} {p : ℝ} (hp : 0 < p) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : Fin n → α) {f g : α → ℝ} (hfg : ∀ i : Fin n, |f (x i) - g (x i)| ≤ δ) :
    empLpDist p x f g ≤ δ := by
  rw [empLpDist_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul, Real.zero_rpow (one_div_ne_zero hp.ne')]
    exact hδ
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : ∑ i : Fin n, |f (x i) - g (x i)| ^ p ≤ (n : ℝ) * δ ^ p := by
      calc ∑ i : Fin n, |f (x i) - g (x i)| ^ p
          ≤ ∑ _i : Fin n, δ ^ p := Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (abs_nonneg _) (hfg i) hp.le
        _ = (n : ℝ) * δ ^ p := by simp
    have hmul : (n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p ≤ δ ^ p := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, |f (x i) - g (x i)| ^ p
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * δ ^ p) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = δ ^ p := by field_simp [hn_pos.ne']
    have hrhs : (δ ^ p) ^ (1 / p) = δ := by
      rw [one_div]
      exact Real.rpow_rpow_inv hδ hp.ne'
    exact (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) hmul
      (one_div_nonneg.mpr hp.le)).trans_eq hrhs

lemma empL1Dist_le_of_forall_abs_le {α : Type*} {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (x : Fin n → α) {f g : α → ℝ} (hfg : ∀ i : Fin n, |f (x i) - g (x i)| ≤ δ) :
    empL1Dist x f g ≤ δ := by
  rw [← empLpDist_one]
  exact empLpDist_le_of_forall_abs_le zero_lt_one hδ x hfg

/-- Predicate asserting `G` is an empirical $L_p$ `ε`-cover of `ℱ` on sample `x`. -/
def IsEmpLpCover {α : Type*} {n : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin n → α) (G : Finset (α → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∃ g ∈ G, empLpDist p x f g ≤ ε

lemma isEmpLpCover_def {α : Type*} {n : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin n → α) (G : Finset (α → ℝ)) :
    IsEmpLpCover p ε ℱ x G = (∀ f ∈ ℱ, ∃ g ∈ G, empLpDist p x f g ≤ ε) := rfl

/-- Predicate asserting `G` is an empirical $L_1$ `ε`-cover of `ℱ` on sample `x`. -/
def IsEmpL1Cover {α : Type*} {n : ℕ} (ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin n → α) (G : Finset (α → ℝ)) : Prop :=
  IsEmpLpCover 1 ε ℱ x G

lemma isEmpL1Cover_def {α : Type*} {n : ℕ} (ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin n → α) (G : Finset (α → ℝ)) :
    IsEmpL1Cover ε ℱ x G = (∀ f ∈ ℱ, ∃ g ∈ G, empL1Dist x f g ≤ ε) := by
  simp only [IsEmpL1Cover, isEmpLpCover_def, empLpDist_one]

/-- Truncated function class `T_β ℱ = { a ↦ trunc β (f a) | f ∈ ℱ }`. -/
def truncClass {α : Type*} (β : ℝ) (ℱ : Set (α → ℝ)) : Set (α → ℝ) :=
  (fun f a ↦ trunc β (f a)) '' ℱ

lemma truncClass_def {α : Type*} (β : ℝ) (ℱ : Set (α → ℝ)) :
    truncClass β ℱ = (fun f a ↦ trunc β (f a)) '' ℱ := rfl

@[simp, grind =]
lemma mem_truncClass_iff {α : Type*} {β : ℝ} {ℱ : Set (α → ℝ)} {g : α → ℝ} :
    g ∈ truncClass β ℱ ↔ ∃ f ∈ ℱ, (fun a ↦ trunc β (f a)) = g := Iff.rfl

/-- Empirical $L_p$ `ε`-covering number `ν_p(ε, ℱ, x)` as `⨅` of cover cardinalities in `ℕ∞`. -/
noncomputable def empLpCoveringNumber {α : Type*} {n : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin n → α) : ℕ∞ :=
  ⨅ (G : Finset (α → ℝ)) (_ : IsEmpLpCover p ε ℱ x G), (G.card : ℕ∞)

lemma empLpCoveringNumber_def {α : Type*} {n : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin n → α) :
    empLpCoveringNumber p ε ℱ x =
      ⨅ (G : Finset (α → ℝ)) (_ : IsEmpLpCover p ε ℱ x G), (G.card : ℕ∞) := rfl

/-- Empirical $L_1$ `ε`-covering number `ν_1(ε, ℱ, x)` in `ℕ∞`. -/
noncomputable def empL1CoveringNumber {α : Type*} {n : ℕ} (ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin n → α) : ℕ∞ :=
  empLpCoveringNumber 1 ε ℱ x

lemma empL1CoveringNumber_def {α : Type*} {n : ℕ} (ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin n → α) :
    empL1CoveringNumber ε ℱ x = empLpCoveringNumber 1 ε ℱ x := rfl

@[simp]
lemma empLpCoveringNumber_empty {α : Type*} {n : ℕ} (p ε : ℝ) (x : Fin n → α) :
    empLpCoveringNumber p ε (∅ : Set (α → ℝ)) x = 0 := by
  refine le_antisymm ?_ bot_le
  rw [empLpCoveringNumber_def]
  have hcov : IsEmpLpCover p ε (∅ : Set (α → ℝ)) x ∅ := fun _ hf ↦ False.elim hf
  exact (iInf₂_le (∅ : Finset (α → ℝ)) hcov).trans_eq (by simp)

lemma empLpCoveringNumber_le_card {α : Type*} {n : ℕ} {p ε : ℝ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} {G : Finset (α → ℝ)} (hG : IsEmpLpCover p ε ℱ x G) :
    empLpCoveringNumber p ε ℱ x ≤ (G.card : ℕ∞) := by
  rw [empLpCoveringNumber_def]
  exact iInf₂_le G hG

lemma empL1CoveringNumber_le_card {α : Type*} {n : ℕ} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} {G : Finset (α → ℝ)} (hG : IsEmpL1Cover ε ℱ x G) :
    empL1CoveringNumber ε ℱ x ≤ (G.card : ℕ∞) :=
  empLpCoveringNumber_le_card hG

lemma empLpCoveringNumber_ne_top_of_cover {α : Type*} {n : ℕ} {p ε : ℝ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} {G : Finset (α → ℝ)} (hG : IsEmpLpCover p ε ℱ x G) :
    empLpCoveringNumber p ε ℱ x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top G.card) (empLpCoveringNumber_le_card hG)

lemma empLpCoveringNumber_toNat_le_of_card {α : Type*} {n : ℕ} {p ε : ℝ} {ℱ : Set (α → ℝ)}
    {x : Fin n → α} {G : Finset (α → ℝ)} (hG : IsEmpLpCover p ε ℱ x G) :
    (empLpCoveringNumber p ε ℱ x).toNat ≤ G.card :=
  Nat.cast_le.mp ((ENat.natCast_toNat (empLpCoveringNumber_ne_top_of_cover hG)).symm ▸
    empLpCoveringNumber_le_card hG)

/-- Extraction of a minimal-cardinality finite empirical $L_p$ cover when finite. -/
theorem exists_finset_isEmpLpCover_of_ne_top {α : Type*} {n : ℕ} {p ε : ℝ}
    {ℱ : Set (α → ℝ)} {x : Fin n → α} (hfin : empLpCoveringNumber p ε ℱ x ≠ ⊤) :
    ∃ G : Finset (α → ℝ),
      IsEmpLpCover p ε ℱ x G ∧ (G.card : ℕ∞) = empLpCoveringNumber p ε ℱ x := by
  rw [empLpCoveringNumber_def] at hfin ⊢
  have hex : ∃ G : Finset (α → ℝ), IsEmpLpCover p ε ℱ x G := by
    by_contra! hnone
    apply hfin
    simp [hnone]
  obtain ⟨G₀, hG₀⟩ := hex
  let _ : Nonempty {G : Finset (α → ℝ) // IsEmpLpCover p ε ℱ x G} := ⟨⟨G₀, hG₀⟩⟩
  obtain ⟨G, hG⟩ := ENat.exists_eq_iInf
    (fun G : {G : Finset (α → ℝ) // IsEmpLpCover p ε ℱ x G} ↦ (G.1.card : ℕ∞))
  refine ⟨G.1, G.2, ?_⟩
  rw [hG]
  simp_rw [iInf_subtype]

/-- Monotonicity of `empLpCoveringNumber` under `ℱ ⊆ 𝒢`. -/
theorem empLpCoveringNumber_mono_set {α : Type*} {n : ℕ} (p ε : ℝ)
    {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) (x : Fin n → α) :
    empLpCoveringNumber p ε ℱ x ≤ empLpCoveringNumber p ε 𝒢 x := by
  rw [empLpCoveringNumber_def, empLpCoveringNumber_def]
  refine le_iInf₂ fun G hG ↦ ?_
  exact iInf₂_le G fun f hf ↦ hG f (hsub hf)

/-- Antitonicity of `empLpCoveringNumber` in radius `ε`. -/
theorem empLpCoveringNumber_anti {α : Type*} {n : ℕ} (p : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empLpCoveringNumber p ε₂ ℱ x ≤ empLpCoveringNumber p ε₁ ℱ x := by
  rw [empLpCoveringNumber_def, empLpCoveringNumber_def]
  refine le_iInf₂ fun G hG ↦ ?_
  exact iInf₂_le G fun f hf ↦ let ⟨g, hg, hd⟩ := hG f hf; ⟨g, hg, hd.trans hε⟩

/-- Invariance of `empLpCoveringNumber` under uniform vertical shift `f ↦ f + c`. -/
theorem empLpCoveringNumber_add_const {α : Type*} {n : ℕ} (p ε : ℝ) (c : ℝ)
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empLpCoveringNumber p ε ((fun f a ↦ f a + c) '' ℱ) x = empLpCoveringNumber p ε ℱ x := by
  classical
  have hle : ∀ (c' : ℝ) (𝒜 : Set (α → ℝ)),
      empLpCoveringNumber p ε ((fun f a ↦ f a + c') '' 𝒜) x ≤ empLpCoveringNumber p ε 𝒜 x := by
    intro c' 𝒜
    rw [empLpCoveringNumber_def, empLpCoveringNumber_def]
    refine le_iInf₂ fun G hG ↦ ?_
    let G' : Finset (α → ℝ) := G.image fun g a ↦ g a + c'
    refine (iInf₂_le G' ?_).trans (Nat.cast_le.mpr Finset.card_image_le)
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hdist⟩ := hG f hf
    refine ⟨fun a ↦ g a + c', Finset.mem_image_of_mem _ hg, ?_⟩
    simpa [empLpDist_def] using hdist
  refine le_antisymm (hle c ℱ) ?_
  have heq : ℱ = (fun f a ↦ f a + (-c)) '' ((fun f a ↦ f a + c) '' ℱ) := by
    ext f
    simp only [mem_image]
    constructor
    · intro hf
      refine ⟨fun a ↦ f a + c, ⟨f, hf, rfl⟩, ?_⟩
      ext a
      ring
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      convert hg using 1
      ext a
      ring
  conv_lhs => rw [heq]
  exact hle (-c) _

/-- Rescaling `f ↦ c * f` scales empirical covering radius (`c > 0`, `p > 0`). -/
theorem empLpCoveringNumber_smul_image_le {α : Type*} {n : ℕ} {p ε c : ℝ} (hp : 0 < p)
    (hc : 0 < c) (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empLpCoveringNumber p ε ((fun f a ↦ c * f a) '' ℱ) x ≤
      empLpCoveringNumber p (ε / c) ℱ x := by
  classical
  rw [empLpCoveringNumber_def, empLpCoveringNumber_def]
  refine le_iInf₂ fun G hG ↦ ?_
  let G' : Finset (α → ℝ) := G.image fun g a ↦ c * g a
  refine (iInf₂_le G' ?_).trans (Nat.cast_le.mpr Finset.card_image_le)
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg, hdist⟩ := hG f hf
  refine ⟨fun a ↦ c * g a, Finset.mem_image_of_mem _ hg, ?_⟩
  rw [empLpDist_smul hp, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hdist hc.le).trans_eq (mul_div_cancel₀ ε hc.ne')

/-- Rescaling specialization for empirical $L_1$ covering numbers (`c > 0`). -/
theorem empL1CoveringNumber_smul_image_le {α : Type*} {n : ℕ} {ε c : ℝ} (hc : 0 < c)
    (ℱ : Set (α → ℝ)) (x : Fin n → α) :
    empL1CoveringNumber ε ((fun f a ↦ c * f a) '' ℱ) x ≤
      empL1CoveringNumber (ε / c) ℱ x :=
  empLpCoveringNumber_smul_image_le zero_lt_one hc ℱ x

/-- Perturbation bound (`ple4eq5`): uniform `(ε / 2)`-approximation on `x` transfers
`empLpCoveringNumber p (ε / 2) (truncClass β 𝒢) x` to `empLpCoveringNumber p ε (truncClass β ℱ) x`.
-/
theorem empLpCoveringNumber_truncClass_le_of_approx {α : Type*} {n : ℕ} {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 ≤ ε) (β : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (x : Fin n → α)
    (happrox : ∀ f ∈ ℱ, ∃ g ∈ 𝒢, ∀ i : Fin n, |f (x i) - g (x i)| ≤ ε / 2) :
    empLpCoveringNumber p ε (truncClass β ℱ) x ≤
      empLpCoveringNumber p (ε / 2) (truncClass β 𝒢) x := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [empLpCoveringNumber_def, empLpCoveringNumber_def]
  refine le_iInf₂ fun H hH ↦ iInf₂_le H ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg, hfg⟩ := happrox f hf
  obtain ⟨h, hh, hgh⟩ := hH (fun a ↦ trunc β (g a)) ⟨g, hg, rfl⟩
  refine ⟨h, hh, (empLpDist_triangle hp x _ (fun a ↦ trunc β (g a)) h).trans ?_⟩
  have h1 : empLpDist p x (fun a ↦ trunc β (f a)) (fun a ↦ trunc β (g a)) ≤ ε / 2 :=
    empLpDist_le_of_forall_abs_le hp_pos (by linarith) x fun i ↦
      (abs_trunc_sub_trunc_le β (f (x i)) (g (x i))).trans (hfg i)
  linarith

/-- $L_1$ specialization of `empLpCoveringNumber_truncClass_le_of_approx`. -/
theorem empL1CoveringNumber_truncClass_le_of_approx {α : Type*} {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (β : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (x : Fin n → α)
    (happrox : ∀ f ∈ ℱ, ∃ g ∈ 𝒢, ∀ i : Fin n, |f (x i) - g (x i)| ≤ ε / 2) :
    empL1CoveringNumber ε (truncClass β ℱ) x ≤
      empL1CoveringNumber (ε / 2) (truncClass β 𝒢) x :=
  empLpCoveringNumber_truncClass_le_of_approx le_rfl hε β x happrox

end EmpiricalCovering

/-! ### Logistic Sigmoid Higher-Order Derivative Factorial Bound -/

section SigmoidDerivatives

/-- Recursive coefficients `a_{s, l}` in the polynomial expansion
`iteratedDeriv s Real.sigmoid y = ∑ l ∈ Icc 1 (s + 1), a_{s, l} * (Real.sigmoid y) ^ l`. -/
def sigmoidDerivCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, l => if l = 1 then 1 else if l = 2 then -1 else 0
  | s + 2, l =>
    (l : ℝ) * sigmoidDerivCoeff (s + 1) l -
      ((l - 1 : ℕ) : ℝ) * sigmoidDerivCoeff (s + 1) (l - 1)

lemma sigmoidDerivCoeff_zero_right (s : ℕ) : sigmoidDerivCoeff s 0 = 0 := by
  cases s with
  | zero => rfl
  | succ s' =>
    cases s' with
    | zero => rfl
    | succ s'' =>
      simp [sigmoidDerivCoeff]

lemma sigmoidDerivCoeff_eq_zero_of_lt {s l : ℕ} (hs : 1 ≤ s) (hl : s + 1 < l) :
    sigmoidDerivCoeff s l = 0 := by
  induction s generalizing l with
  | zero => omega
  | succ s' ih =>
    cases s' with
    | zero =>
      have hl1 : l ≠ 1 := by omega
      have hl2 : l ≠ 2 := by omega
      simp [sigmoidDerivCoeff, hl1, hl2]
    | succ s'' =>
      rw [sigmoidDerivCoeff]
      have ih1 := ih (by omega) (l := l) (by omega)
      have ih2 := ih (by omega) (l := l - 1) (by omega)
      simp [ih1, ih2]

/-- Exact polynomial formula `iteratedDeriv s Real.sigmoid y = ∑ l ∈ Icc 1 (s + 1), a s l * σ(y)^l`
for `1 ≤ s`. -/
theorem iteratedDeriv_sigmoid_eq_sum {s : ℕ} (hs : 1 ≤ s) (y : ℝ) :
    iteratedDeriv s Real.sigmoid y =
      ∑ l ∈ Finset.Icc 1 (s + 1), sigmoidDerivCoeff s l * (Real.sigmoid y) ^ l := by
  induction s generalizing y with
  | zero => omega
  | succ s' ih =>
    cases s' with
    | zero =>
      rw [iteratedDeriv_one, Real.deriv_sigmoid_apply, Finset.sum_Icc_succ_top (by decide),
        Finset.Icc_self, Finset.sum_singleton]
      simp [sigmoidDerivCoeff]
      ring
    | succ s'' =>
      let m := s'' + 1
      have hm : 1 ≤ m := Nat.succ_pos _
      have ih_fun : iteratedDeriv m Real.sigmoid =
          fun x ↦ ∑ l ∈ Finset.Icc 1 (m + 1), sigmoidDerivCoeff m l * (Real.sigmoid x) ^ l :=
        funext fun x ↦ ih hm x
      rw [iteratedDeriv_succ, ih_fun]
      have hderiv : HasDerivAt
          (fun x ↦ ∑ l ∈ Finset.Icc 1 (m + 1), sigmoidDerivCoeff m l * (Real.sigmoid x) ^ l)
          (∑ l ∈ Finset.Icc 1 (m + 1),
            sigmoidDerivCoeff m l * ((l : ℝ) * (Real.sigmoid y) ^ (l - 1) *
              (Real.sigmoid y * (1 - Real.sigmoid y))))
          y := by
        refine HasDerivAt.fun_sum fun l _ ↦ ?_
        have hpow := ((Real.hasDerivAt_sigmoid y).pow l)
        have hmul := hpow.const_mul (sigmoidDerivCoeff m l)
        convert hmul using 1
      rw [hderiv.deriv]
      have hsplit : ∑ l ∈ Finset.Icc 1 (m + 1),
          sigmoidDerivCoeff m l * ((l : ℝ) * (Real.sigmoid y) ^ (l - 1) *
            (Real.sigmoid y * (1 - Real.sigmoid y))) =
          (∑ l ∈ Finset.Icc 1 (m + 1),
            (l : ℝ) * sigmoidDerivCoeff m l * (Real.sigmoid y) ^ l) -
          (∑ l ∈ Finset.Icc 1 (m + 1),
            (l : ℝ) * sigmoidDerivCoeff m l * (Real.sigmoid y) ^ (l + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hpow_eq : (Real.sigmoid y) ^ (l - 1) * Real.sigmoid y = (Real.sigmoid y) ^ l := by
          rw [← pow_succ, Nat.sub_add_cancel hl1]
        have hpow_succ : (Real.sigmoid y) ^ l * Real.sigmoid y = (Real.sigmoid y) ^ (l + 1) := by
          rw [pow_succ]
        calc sigmoidDerivCoeff m l * ((l : ℝ) * (Real.sigmoid y) ^ (l - 1) *
                (Real.sigmoid y * (1 - Real.sigmoid y)))
            = (l : ℝ) * sigmoidDerivCoeff m l *
                (((Real.sigmoid y) ^ (l - 1) * Real.sigmoid y) * (1 - Real.sigmoid y)) := by ring
          _ = (l : ℝ) * sigmoidDerivCoeff m l *
                ((Real.sigmoid y) ^ l - (Real.sigmoid y) ^ l * Real.sigmoid y) := by
              rw [hpow_eq]; ring
          _ = (l : ℝ) * sigmoidDerivCoeff m l * (Real.sigmoid y) ^ l -
                (l : ℝ) * sigmoidDerivCoeff m l * (Real.sigmoid y) ^ (l + 1) := by
              rw [hpow_succ]; ring
      rw [hsplit]
      have hsum1 : ∑ l ∈ Finset.Icc 1 (m + 1),
            (l : ℝ) * sigmoidDerivCoeff m l * (Real.sigmoid y) ^ l =
          ∑ l ∈ Finset.Icc 1 (m + 2),
            (l : ℝ) * sigmoidDerivCoeff m l * (Real.sigmoid y) ^ l := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
        have hzero : sigmoidDerivCoeff m (m + 2) = 0 :=
          sigmoidDerivCoeff_eq_zero_of_lt hm (by omega)
        simp [hzero]
      have hsum2 : ∑ l ∈ Finset.Icc 1 (m + 1),
            (l : ℝ) * sigmoidDerivCoeff m l * (Real.sigmoid y) ^ (l + 1) =
          ∑ l ∈ Finset.Icc 1 (m + 2),
            ((l - 1 : ℕ) : ℝ) * sigmoidDerivCoeff m (l - 1) * (Real.sigmoid y) ^ l := by
        have hshift : ∑ l ∈ Finset.Icc 1 (m + 1),
              (l : ℝ) * sigmoidDerivCoeff m l * (Real.sigmoid y) ^ (l + 1) =
            ∑ l ∈ Finset.Icc 2 (m + 2),
              ((l - 1 : ℕ) : ℝ) * sigmoidDerivCoeff m (l - 1) * (Real.sigmoid y) ^ l := by
          refine Finset.sum_nbij' (fun l ↦ l + 1) (fun l ↦ l - 1) ?_ ?_ ?_ ?_ ?_
          · intro l hl
            simp only [Finset.mem_Icc] at hl ⊢
            omega
          · intro l hl
            simp only [Finset.mem_Icc] at hl ⊢
            omega
          · intro l _
            omega
          · intro l hl
            simp only [Finset.mem_Icc] at hl
            omega
          · intro l _
            simp
        rw [hshift, show Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) by
          ext l; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp)]
        simp
      rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hrec : sigmoidDerivCoeff (m + 1) l =
          (l : ℝ) * sigmoidDerivCoeff m l -
            ((l - 1 : ℕ) : ℝ) * sigmoidDerivCoeff m (l - 1) := rfl
      rw [hrec, sub_mul]

/-- Coefficient bound `|sigmoidDerivCoeff s l| ≤ 2 ^ (s - 1) * s!` for `1 ≤ s`. -/
theorem abs_sigmoidDerivCoeff_le {s : ℕ} (hs : 1 ≤ s) (l : ℕ) :
    |sigmoidDerivCoeff s l| ≤ (2 : ℝ) ^ (s - 1) * (s ! : ℝ) := by
  induction s generalizing l with
  | zero => omega
  | succ s' ih =>
    cases s' with
    | zero =>
      simp only [sigmoidDerivCoeff, Nat.sub_self, pow_zero]
      split_ifs <;> norm_num
    | succ s'' =>
      let m := s'' + 1
      have hm : 1 ≤ m := Nat.succ_pos _
      change |sigmoidDerivCoeff (m + 1) l| ≤ (2 : ℝ) ^ m * ((m + 1)! : ℝ)
      by_cases hl_gt : m + 2 < l
      · rw [sigmoidDerivCoeff_eq_zero_of_lt (by omega) hl_gt, abs_zero]
        positivity
      · have hl_le : l ≤ m + 2 := le_of_not_gt hl_gt
        rw [sigmoidDerivCoeff]
        have htri : |(l : ℝ) * sigmoidDerivCoeff m l -
              ((l - 1 : ℕ) : ℝ) * sigmoidDerivCoeff m (l - 1)| ≤
            (l : ℝ) * |sigmoidDerivCoeff m l| +
              ((l - 1 : ℕ) : ℝ) * |sigmoidDerivCoeff m (l - 1)| := by
          refine (abs_sub _ _).trans ?_
          simp only [abs_mul, Nat.abs_cast, le_refl]
        refine htri.trans ?_
        have ih_l := ih hm l
        have ih_pred := ih hm (l - 1)
        rcases eq_or_lt_of_le hl_le with rfl | hlt
        · have hzero : sigmoidDerivCoeff m (m + 2) = 0 :=
            sigmoidDerivCoeff_eq_zero_of_lt hm (by omega)
          rw [hzero, abs_zero, mul_zero, zero_add]
          calc ((m + 2 - 1 : ℕ) : ℝ) * |sigmoidDerivCoeff m (m + 2 - 1)|
              ≤ ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) * (m ! : ℝ)) := by
                gcongr
                simp
            _ = (2 : ℝ) ^ (m - 1) * ((m + 1)! : ℝ) := by
                have hfac : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
                  rw [Nat.factorial_succ, Nat.cast_mul]
                rw [hfac]
                ring
            _ ≤ (2 : ℝ) ^ m * ((m + 1)! : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.sub_le m 1))
                  (by positivity)
        · have hl1 : l ≤ m + 1 := Nat.lt_succ_iff.mp hlt
          have hsum_coef : (l : ℝ) + ((l - 1 : ℕ) : ℝ) ≤ 2 * (m + 1 : ℝ) := by
            have h1 : (l : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast hl1
            have h2 : ((l - 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by
              exact_mod_cast (Nat.sub_le l 1).trans hl1
            linarith
          have hcomb : (l : ℝ) * |sigmoidDerivCoeff m l| +
                ((l - 1 : ℕ) : ℝ) * |sigmoidDerivCoeff m (l - 1)| ≤
              ((l : ℝ) + ((l - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (m - 1) * (m ! : ℝ)) := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left ih_l (Nat.cast_nonneg l))
              (mul_le_mul_of_nonneg_left ih_pred (Nat.cast_nonneg (l - 1)))
          refine hcomb.trans ?_
          calc ((l : ℝ) + ((l - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (m - 1) * (m ! : ℝ))
              ≤ (2 * (m + 1 : ℝ)) * ((2 : ℝ) ^ (m - 1) * (m ! : ℝ)) :=
                mul_le_mul_of_nonneg_right hsum_coef (by positivity)
            _ = (2 * (2 : ℝ) ^ (m - 1)) * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ)) := by
                push_cast; ring
            _ = (2 : ℝ) ^ m * ((m + 1)! : ℝ) := by
                rw [← pow_succ', Nat.sub_add_cancel hm, ← Nat.cast_mul, ← Nat.factorial_succ]

/-- Global sigmoid derivative bound `|iteratedDeriv s Real.sigmoid y| ≤ 2 ^ (s - 1) * (s + 1)!`
for every `s : ℕ` and `y : ℝ` (`neurogradprun6.tex` Lemma 4 Step 1). -/
theorem abs_iteratedDeriv_sigmoid_le (s : ℕ) (y : ℝ) :
    |iteratedDeriv s Real.sigmoid y| ≤ (2 : ℝ) ^ (s - 1) * ((s + 1)! : ℝ) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [iteratedDeriv_zero, Nat.zero_sub, pow_zero, zero_add, Nat.factorial_one,
      Nat.cast_one, mul_one]
    rw [abs_of_pos (Real.sigmoid_pos y)]
    exact (Real.sigmoid_lt_one y).le
  · rw [iteratedDeriv_sigmoid_eq_sum hs y]
    calc |∑ l ∈ Finset.Icc 1 (s + 1), sigmoidDerivCoeff s l * (Real.sigmoid y) ^ l|
        ≤ ∑ l ∈ Finset.Icc 1 (s + 1), |sigmoidDerivCoeff s l * (Real.sigmoid y) ^ l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Icc 1 (s + 1), (2 : ℝ) ^ (s - 1) * (s ! : ℝ) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_pow, abs_of_pos (Real.sigmoid_pos y)]
          have hpow : (Real.sigmoid y) ^ l ≤ 1 :=
            pow_le_one₀ (Real.sigmoid_pos y).le (Real.sigmoid_lt_one y).le
          exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans
            (by simpa using abs_sigmoidDerivCoeff_le hs l)
      _ = ((s + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (s - 1) * (s ! : ℝ)) := by
          simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      _ = (2 : ℝ) ^ (s - 1) * ((s + 1)! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring

end SigmoidDerivatives

/-! ### Györfi et al. (2002) Theorem 9.5: Finite-Dimensional Subspaces and Truncation -/

section GyorfiThm95

/-- **Györfi et al. (2002) Theorem 9.5**: a finite-dimensional real subspace of `α → ℝ` has
pseudo-dimension at most its vector space dimension `Module.finrank ℝ V`. -/
theorem hasPseudoDimLe_submodule {α : Type*} (V : Submodule ℝ (α → ℝ)) [Module.Finite ℝ V] :
    HasPseudoDimLe (V : Set (α → ℝ)) (Module.finrank ℝ V) := by
  rw [hasPseudoDimLe_iff]
  set D := Module.finrank ℝ V
  intro x y hshat
  let ev : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (D + 1)) :=
    { toFun := fun f ↦ WithLp.toLp 2 (fun i ↦ f.1 (x i))
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun r f ↦ by ext i; simp }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (D + 1))) := LinearMap.range ev
  have hW_fin : Module.finrank ℝ W ≤ D :=
    (ev.finrank_range_le).trans_eq rfl
  have hsum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = D + 1 := by
    simpa [finrank_euclideanSpace_fin] using W.finrank_add_finrank_orthogonal
  have hperp_pos : 0 < Module.finrank ℝ Wᗮ := by omega
  have hperp_nontriv : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos hperp_pos
  obtain ⟨c_sub, hc_ne⟩ := exists_ne (0 : Wᗮ)
  let c : EuclideanSpace ℝ (Fin (D + 1)) := c_sub.1
  have hc0 : c ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
  have horth : ∀ f ∈ V, ∑ i : Fin (D + 1), f (x i) * c i = 0 := fun f hf ↦ by
    have hmem : ev ⟨f, hf⟩ ∈ W := ⟨⟨f, hf⟩, rfl⟩
    have hinner := c_sub.2 (ev ⟨f, hf⟩) hmem
    simpa [PiLp.inner_apply, ev, c, mul_comm] using hinner
  rw [pseudoShatters_iff] at hshat
  let γ₁ : Fin (D + 1) → Bool := fun i ↦ decide (0 ≤ c i)
  let γ₂ : Fin (D + 1) → Bool := fun i ↦ decide (c i < 0)
  obtain ⟨f₁, hf₁, hiff₁⟩ := hshat γ₁
  obtain ⟨f₂, hf₂, hiff₂⟩ := hshat γ₂
  have hdiff_orth : ∑ i : Fin (D + 1), c i * (f₁ (x i) - f₂ (x i)) = 0 := by
    have hmem : f₁ - f₂ ∈ V := V.sub_mem hf₁ hf₂
    have h0 := horth (f₁ - f₂) hmem
    simpa only [Submodule.coe_sub, Pi.sub_apply, mul_comm (c _)] using h0
  have hterm_nn : ∀ i : Fin (D + 1), 0 ≤ c i * (f₁ (x i) - f₂ (x i)) := fun i ↦ by
    by_cases hci : 0 ≤ c i
    · have h1 : y i < f₁ (x i) := (hiff₁ i).mpr (by simp [γ₁, hci])
      have h2 : ¬ y i < f₂ (x i) := by simpa [γ₂, not_lt.mpr hci] using (hiff₂ i).not
      have hpos : 0 < f₁ (x i) - f₂ (x i) := by linarith
      exact mul_nonneg hci hpos.le
    · have hci' : c i < 0 := lt_of_not_ge hci
      have h1 : ¬ y i < f₁ (x i) := by simpa [γ₁, hci] using (hiff₁ i).not
      have h2 : y i < f₂ (x i) := (hiff₂ i).mpr (by simp [γ₂, hci'])
      have hneg : f₁ (x i) - f₂ (x i) < 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos hci'.le hneg.le
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (D + 1), c i₀ ≠ 0 := by
    by_contra! hall
    exact hc0 (by ext i; exact hall i)
  have hterm_pos : 0 < c i₀ * (f₁ (x i₀) - f₂ (x i₀)) := by
    rcases lt_or_gt_of_ne hi₀ with hci | hci
    · have h1 : ¬ y i₀ < f₁ (x i₀) := by simpa [γ₁, not_le.mpr hci] using (hiff₁ i₀).not
      have h2 : y i₀ < f₂ (x i₀) := (hiff₂ i₀).mpr (by simp [γ₂, hci])
      exact mul_pos_of_neg_of_neg hci (by linarith)
    · have h1 : y i₀ < f₁ (x i₀) := (hiff₁ i₀).mpr (by simp [γ₁, hci.le])
      have h2 : ¬ y i₀ < f₂ (x i₀) := by simpa [γ₂, not_lt.mpr hci.le] using (hiff₂ i₀).not
      exact mul_pos hci (by linarith)
  have hsum_pos : 0 < ∑ i : Fin (D + 1), c i * (f₁ (x i) - f₂ (x i)) :=
    Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  linarith

/-- Truncation `T_β` preserves bounded pseudo-dimension `HasPseudoDimLe`. -/
theorem hasPseudoDimLe_truncClass {α : Type*} {ℱ : Set (α → ℝ)} {D : ℕ} (β : ℝ)
    (h : HasPseudoDimLe ℱ D) :
    HasPseudoDimLe (truncClass β ℱ) D := by
  rw [hasPseudoDimLe_iff] at h ⊢
  intro x y hshat
  rw [pseudoShatters_iff] at hshat
  by_cases hβ : β < 0
  · obtain ⟨_, ⟨f₁, _, rfl⟩, h1⟩ := hshat (fun _ ↦ true)
    obtain ⟨_, ⟨f₂, _, rfl⟩, h2⟩ := hshat (fun _ ↦ false)
    have hlt : y 0 < trunc β (f₁ (x 0)) := (h1 0).mpr rfl
    have hnlt : ¬ y 0 < trunc β (f₂ (x 0)) := by simpa using (h2 0).not
    have htr : ∀ z : ℝ, trunc β z = -β := fun z ↦ by
      rw [trunc_apply, max_eq_left]
      exact (min_le_left β z).trans (by linarith)
    rw [htr] at hlt
    rw [htr] at hnlt
    exact hnlt hlt
  · have hβ0 : 0 ≤ β := le_of_not_gt hβ
    obtain ⟨_, ⟨f₁, hf₁, rfl⟩, h1⟩ := hshat (fun _ ↦ true)
    obtain ⟨_, ⟨f₂, hf₂, rfl⟩, h2⟩ := hshat (fun _ ↦ false)
    have hy_range : ∀ i : Fin (D + 1), -β ≤ y i ∧ y i < β := fun i ↦ by
      have hhi : y i < trunc β (f₁ (x i)) := (h1 i).mpr rfl
      have hlo : ¬ y i < trunc β (f₂ (x i)) := by simpa using (h2 i).not
      have hub : trunc β (f₁ (x i)) ≤ β := (abs_le.mp (abs_trunc_le hβ0 _)).2
      have hlb : -β ≤ trunc β (f₂ (x i)) := (abs_le.mp (abs_trunc_le hβ0 _)).1
      exact ⟨hlb.trans (not_lt.mp hlo), hhi.trans_le hub⟩
    refine h x y (pseudoShatters_iff.mpr fun γ ↦ ?_)
    obtain ⟨_, ⟨f, hf, rfl⟩, hiff⟩ := hshat γ
    refine ⟨f, hf, fun i ↦ ?_⟩
    have htrunc_iff : y i < trunc β (f (x i)) ↔ y i < f (x i) := by
      obtain ⟨hlo, hhi⟩ := hy_range i
      rw [trunc_apply]
      rcases lt_or_ge (f (x i)) (-β) with hz1 | hz1
      · have hmin : min β (f (x i)) = f (x i) := min_eq_right (by linarith)
        rw [hmin, max_eq_left hz1.le]
        exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr hlo),
          fun hlt ↦ absurd hlt (not_lt.mpr (by linarith))⟩
      · rcases le_or_gt (f (x i)) β with hz2 | hz2
        · rw [min_eq_right hz2, max_eq_right hz1]
        · rw [min_eq_left hz2.le, max_eq_right (by linarith)]
          exact ⟨fun _ ↦ hhi.trans hz2, fun _ ↦ hhi⟩
    exact htrunc_iff.symm.trans (hiff i)

/-- Uniform vertical shifts `f ↦ f + c` preserve bounded pseudo-dimension. -/
theorem hasPseudoDimLe_add_const {α : Type*} {ℱ : Set (α → ℝ)} {D : ℕ} (c : ℝ)
    (h : HasPseudoDimLe ℱ D) :
    HasPseudoDimLe ((fun f a ↦ f a + c) '' ℱ) D := by
  rw [hasPseudoDimLe_iff] at h ⊢
  intro x y hshat
  refine h x (fun i ↦ y i - c) (pseudoShatters_iff.mpr fun γ ↦ ?_)
  obtain ⟨_, ⟨f, hf, rfl⟩, hiff⟩ := pseudoShatters_iff.mp hshat γ
  refine ⟨f, hf, fun i ↦ ?_⟩
  simpa [sub_lt_iff_lt_add] using hiff i

/-- Combined Györfi Theorem 9.5 for truncated finite-dimensional subspaces. -/
theorem hasPseudoDimLe_truncClass_submodule {α : Type*} (V : Submodule ℝ (α → ℝ))
    [Module.Finite ℝ V] (β : ℝ) :
    HasPseudoDimLe (truncClass β (V : Set (α → ℝ))) (Module.finrank ℝ V) :=
  hasPseudoDimLe_truncClass β (hasPseudoDimLe_submodule V)

end GyorfiThm95

/-! ### Györfi et al. (2002) Theorem 9.4: $n$-Independent Empirical $L_1$ Covering Bound -/

section GyorfiThm94

private lemma exists_finset_separated_cover_l1 {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) {B ε : ℝ} (hε : 0 < ε)
    (hbdd : ∀ f ∈ ℱ, ∀ a, 0 ≤ f a ∧ f a ≤ B) (x : Fin n → α) :
    ∃ S : Finset (α → ℝ),
      (S : Set (α → ℝ)) ⊆ ℱ ∧
      IsEmpL1Cover ε ℱ x S ∧
      ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ε < empL1Dist x f g := by
  classical
  have hB : 0 ≤ B := let ⟨f, hf⟩ := hℱ; (hbdd f hf (x ⟨0, hn⟩)).1.trans
    (hbdd f hf (x ⟨0, hn⟩)).2
  let E := PiLp 1 (fun _ : Fin n ↦ ℝ)
  let Φ : (α → ℝ) → E := fun f ↦ WithLp.toLp 1 (fun i ↦ f (x i))
  let A : Set E := Φ '' ℱ
  let δ : ℝ≥0 := ⟨(n : ℝ) * ε, by positivity⟩
  have hdist : ∀ f g : α → ℝ, dist (Φ f) (Φ g) = (n : ℝ) * empL1Dist x f g := fun f g ↦ by
    rw [dist_eq_norm, PiLp.norm_eq_of_L1, empL1Dist_def]
    have hsum :
        (∑ i : Fin n, ‖(Φ f - Φ g).ofLp i‖) = ∑ i : Fin n, |f (x i) - g (x i)| :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs]
        rfl
    rw [hsum]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  let K : ℕ := ⌈2 * B / ε⌉₊ + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let gridPt : (Fin n → Fin K) → E :=
    fun idx ↦ WithLp.toLp 1 (fun i ↦ ((idx i : ℕ) : ℝ) * (ε / 2))
  let Cgrid : Finset E := Finset.univ.image gridPt
  have hcov : Metric.IsCover (δ / 2) A (Cgrid : Set E) := by
    rintro _ ⟨f, hf, rfl⟩
    let idx : Fin n → Fin K := fun i ↦
      ⟨min (⌊f (x i) / (ε / 2)⌋₊) (K - 1), by omega⟩
    refine ⟨gridPt idx, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ idx)), ?_⟩
    have hcoord : ∀ i : Fin n, ‖Φ f i - gridPt idx i‖ ≤ ε / 2 := fun i ↦ by
      dsimp only [Φ, gridPt]
      rw [Real.norm_eq_abs]
      have h0 : 0 ≤ f (x i) := (hbdd f hf (x i)).1
      have hB' : f (x i) ≤ B := (hbdd f hf (x i)).2
      have hε2 : 0 < ε / 2 := by positivity
      let m : ℕ := ⌊f (x i) / (ε / 2)⌋₊
      have hm_le : m ≤ K - 1 := by
        have h1 : f (x i) / (ε / 2) ≤ 2 * B / ε := by
          rw [div_div_eq_mul_div, mul_comm _ 2]
          exact div_le_div_of_nonneg_right (by linarith) hε.le
        have h2 : m ≤ ⌈2 * B / ε⌉₊ :=
          (Nat.floor_le_ceil _).trans (Nat.ceil_mono h1)
        omega
      have hm_eq : (idx i : ℕ) = m := min_eq_left hm_le
      rw [hm_eq]
      have hfl1 : (m : ℝ) * (ε / 2) ≤ f (x i) := (le_div_iff₀ hε2).mp (Nat.floor_le (by positivity))
      have hfl2 : f (x i) < ((m : ℝ) + 1) * (ε / 2) := (div_lt_iff₀ hε2).mp (Nat.lt_floor_add_one _)
      rw [abs_of_nonneg (sub_nonneg.mpr hfl1)]
      linarith
    have hle_dist : dist (Φ f) (gridPt idx) ≤ (n : ℝ) * ε / 2 := by
      rw [dist_eq_norm, PiLp.norm_eq_of_L1]
      have hsum_eq :
          (∑ i : Fin n, ‖(Φ f - gridPt idx).ofLp i‖) = ∑ i : Fin n, ‖Φ f i - gridPt idx i‖ :=
        Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hsum_eq]
      calc ∑ i : Fin n, ‖Φ f i - gridPt idx i‖
          ≤ ∑ _i : Fin n, (ε / 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) * ε / 2 := by simp [mul_div_assoc]
    change edist (Φ f) (gridPt idx) ≤ ((δ / 2 : ℝ≥0) : ℝ≥0∞)
    rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    have hδ_coe : ((δ / 2 : ℝ≥0) : ℝ) = (n : ℝ) * ε / 2 := by
      change (δ : ℝ) / (2 : ℝ) = (n : ℝ) * ε / 2
      rfl
    exact hle_dist.trans_eq hδ_coe.symm
  have hpack_ne : Metric.packingNumber δ A ≠ ⊤ := by
    have hle := (Metric.packingNumber_two_mul_le_externalCoveringNumber (δ / 2) A).trans
      hcov.externalCoveringNumber_le_encard
    rw [show 2 * (δ / 2) = δ by ring] at hle
    exact ne_top_of_le_ne_top (by simp [Set.encard_coe_eq_coe_finsetCard]) hle
  let Mset : Set E := Metric.maximalSeparatedSet δ A
  have hM_sub : Mset ⊆ A := Metric.maximalSeparatedSet_subset
  have hM_cov : Metric.IsCover δ A Mset := Metric.isCover_maximalSeparatedSet hpack_ne
  have hM_sep : Metric.IsSeparated δ Mset := Metric.isSeparated_maximalSeparatedSet
  have hM_fin : Mset.Finite := Set.encard_ne_top_iff.mp
    (by rw [Metric.encard_maximalSeparatedSet hpack_ne]; exact hpack_ne)
  let Mfin : Finset E := hM_fin.toFinset
  have hpick : ∀ u ∈ Mfin, ∃ f ∈ ℱ, Φ f = u := fun u hu ↦
    hM_sub (hM_fin.mem_toFinset.mp hu)
  choose pick hpick_mem hpick_eq using fun u : Mfin ↦ hpick u.1 u.2
  let S : Finset (α → ℝ) := Mfin.attach.image fun u ↦ pick u
  refine ⟨S, ?_, ?_, ?_⟩
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_image] at hf
    obtain ⟨u, _, rfl⟩ := hf
    exact hpick_mem u
  · rw [isEmpL1Cover_def]
    intro f hf
    obtain ⟨u, huM, hdist_u⟩ := hM_cov (⟨f, hf, rfl⟩ : Φ f ∈ A)
    have hu_fin : u ∈ Mfin := hM_fin.mem_toFinset.mpr huM
    refine ⟨pick ⟨u, hu_fin⟩, Finset.mem_image_of_mem _ (Finset.mem_attach Mfin ⟨u, hu_fin⟩), ?_⟩
    have hle_dist : dist (Φ f) (Φ (pick ⟨u, hu_fin⟩)) ≤ (n : ℝ) * ε := by
      rw [hpick_eq ⟨u, hu_fin⟩, dist_edist]
      have h1 : edist (Φ f) u ≤ (δ : ℝ≥0∞) := hdist_u
      have h2 := ENNReal.toReal_mono ENNReal.coe_ne_top h1
      rw [ENNReal.coe_toReal] at h2
      exact h2
    rw [hdist] at hle_dist
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact le_of_mul_le_mul_left hle_dist hn_pos
  · intro f hf g hg hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hg
    have huv : (u : E) ≠ v := fun h ↦ by
      apply hne
      have : u = v := Subtype.ext h
      subst this
      rfl
    have hgt_ed : (δ : ℝ≥0∞) < edist (u : E) v :=
      hM_sep (hM_fin.mem_toFinset.mp u.2) (hM_fin.mem_toFinset.mp v.2) huv
    have hgt_dist : (n : ℝ) * ε < dist (Φ (pick u)) (Φ (pick v)) := by
      rw [← hpick_eq u, ← hpick_eq v, edist_dist] at hgt_ed
      by_contra! hle
      have hle_ed : ENNReal.ofReal (dist (Φ (pick u)) (Φ (pick v))) ≤ (δ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
        exact hle
      exact hgt_ed.not_ge hle_ed
    rw [hdist] at hgt_dist
    exact lt_of_mul_lt_mul_left hgt_dist (Nat.cast_nonneg n)

private lemma card_grid_sep_fiber_gt {a b B : ℝ} {M : ℕ} (hB : 0 < B) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ B) (hM : 1 ≤ M) :
    (M : ℝ) * (b - a) / B - 1 <
      ((Finset.univ.filter fun j : Fin M ↦
        a ≤ (j : ℝ) / M * B ∧ (j : ℝ) / M * B < b).card : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let L : ℝ := (M : ℝ) * a / B
  let R : ℝ := (M : ℝ) * b / B
  have hL0 : 0 ≤ L := by positivity
  have hLR : L ≤ R := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hM_pos.le) hB.le
  have hRM : R ≤ M := by
    rw [div_le_iff₀ hB]
    exact mul_le_mul_of_nonneg_left hb hM_pos.le
  have hceil_le : ⌈L⌉₊ ≤ ⌈R⌉₊ := Nat.ceil_mono hLR
  have hceil_M : ⌈R⌉₊ ≤ M := Nat.ceil_le.mpr hRM
  have hbij : (Finset.univ.filter fun j : Fin M ↦
        a ≤ (j : ℝ) / M * B ∧ (j : ℝ) / M * B < b).card =
      (Finset.Ico ⌈L⌉₊ ⌈R⌉₊).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hj ⊢
      constructor
      · rw [Nat.ceil_le]
        dsimp [L]
        rw [div_le_iff₀ hB]
        have hj1 : a * (M : ℝ) ≤ (j : ℝ) * B := by
          have h := mul_le_mul_of_nonneg_right hj.1 hM_pos.le
          refine h.trans_eq ?_
          field_simp [hM_pos.ne']
        linarith
      · rw [Nat.lt_ceil]
        dsimp [R]
        rw [lt_div_iff₀ hB]
        have hj2 : (j : ℝ) * B < b * (M : ℝ) := by
          have h := mul_lt_mul_of_pos_right hj.2 hM_pos
          refine h.trans_eq' ?_
          field_simp [hM_pos.ne']
        linarith
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have hkM : k < M := lt_of_lt_of_le hk.2 hceil_M
      refine ⟨⟨k, hkM⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hLk : L ≤ k := Nat.ceil_le.mp hk.1
      have hkR : (k : ℝ) < R := Nat.lt_ceil.mp hk.2
      constructor
      · have hLk' : (M : ℝ) * a ≤ (k : ℝ) * B := (div_le_iff₀ hB).mp hLk
        rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos]
        linarith
      · have hkR' : (k : ℝ) * B < (M : ℝ) * b := (lt_div_iff₀ hB).mp hkR
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
        linarith
  rw [hbij, Nat.card_Ico, Nat.cast_sub hceil_le]
  have hR_le : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hL_lt : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0
  have hsub_eq : R - L = (M : ℝ) * (b - a) / B := by dsimp [L, R]; ring
  linarith

private lemma log_three_lt_six_fifths : Real.log 3 < 6 / 5 := by
  have hpow : (3 : ℝ) ^ 5 < (Real.exp 1) ^ 6 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (3 : ℝ) ^ 5 = 243 := by norm_num
    have h27 : (243 : ℝ) < (2.7 : ℝ) ^ 6 := by norm_num
    exact h3.symm ▸ h27.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

private lemma exp_ratio_pow_lt_three_mul {D : ℕ} (hD : 1 ≤ D) {u : ℝ} (hu : 1 ≤ u) :
    let t := 3 * Real.exp 1 * u
    let N := ⌊(26 / 5 : ℝ) * (D + 1) * u * Real.log t⌋₊
    D ≤ N ∧ (Real.exp 1 * (N : ℝ) / (D : ℝ)) ^ D < 3 * t ^ (2 * D + 2) := by
  intro t N
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ht_ge : 3 * Real.exp 1 ≤ t := by
    dsimp [t]
    nlinarith [Real.exp_pos 1]
  have ht_pos : 0 < t := by positivity
  have hlogt_gt2 : 2 < Real.log t := by
    have h2 : (Real.exp 1) ^ 2 < 3 * Real.exp 1 := by
      rw [sq]
      nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
    have hlt : (Real.exp 1) ^ 2 < t := h2.trans_le ht_ge
    simpa [Real.log_pow, Real.log_exp] using Real.log_lt_log (by positivity) hlt
  have hD_le_N : D ≤ N := by
    have h1 : (D : ℝ) ≤ (26 / 5 : ℝ) * ((D : ℝ) + 1) * u * Real.log t := by
      have hD1 : (0 : ℝ) ≤ (D : ℝ) + 1 := by positivity
      have hfac : (1 : ℝ) ≤ (26 / 5 : ℝ) * u * Real.log t := by nlinarith
      calc (D : ℝ) ≤ (D : ℝ) + 1 := by linarith
        _ = ((D : ℝ) + 1) * 1 := by ring
        _ ≤ ((D : ℝ) + 1) * ((26 / 5 : ℝ) * u * Real.log t) := mul_le_mul_of_nonneg_left hfac hD1
        _ = (26 / 5 : ℝ) * ((D : ℝ) + 1) * u * Real.log t := by ring
    exact Nat.le_floor h1
  have hlogt_le : Real.log t ≤ 6 / 5 + t / (3 * Real.exp 1) := by
    have hdiv : 0 < t / (3 * Real.exp 1) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div ht_pos.ne' (by positivity), Real.log_mul three_ne_zero (Real.exp_pos 1).ne',
      Real.log_exp] at h1
    linarith [log_three_lt_six_fifths]
  have hcoeff : (52 / 15 : ℝ) * Real.log t ≤ t := by
    have ht_ge27 : (8.1 : ℝ) ≤ t := by linarith
    have h1 : (52 / 15 : ℝ) * Real.log t ≤ (52 / 15 : ℝ) * (6 / 5) +
        (52 / (45 * Real.exp 1)) * t := by
      have h := mul_le_mul_of_nonneg_left hlogt_le (by norm_num : (0 : ℝ) ≤ 52 / 15)
      refine h.trans_eq ?_
      field_simp [(Real.exp_pos 1).ne']
      ring
    have h2 : (52 / 15 : ℝ) * (6 / 5) ≤ (104 / 202.5) * t := by
      have : (104 / 25 : ℝ) ≤ (104 / 202.5) * (8.1 : ℝ) := by norm_num
      nlinarith
    have h3 : (52 / (45 * Real.exp 1)) * t ≤ (52 / 121.5) * t := by
      refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hbase : Real.exp 1 * (N : ℝ) / (D : ℝ) ≤ t ^ 2 := by
    have hN_le : (N : ℝ) ≤ (26 / 5 : ℝ) * ((D : ℝ) + 1) * u * Real.log t :=
      Nat.floor_le (by positivity)
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hD_ratio : ((D : ℝ) + 1) / (D : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hD_pos]
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
      linarith
    calc Real.exp 1 * (N : ℝ) / (D : ℝ)
        ≤ Real.exp 1 * ((26 / 5 : ℝ) * ((D : ℝ) + 1) * u * Real.log t) / (D : ℝ) := by
          gcongr
      _ = (26 / 15 : ℝ) * (((D : ℝ) + 1) / (D : ℝ)) * (3 * Real.exp 1 * u) * Real.log t := by
          field_simp [hD_pos.ne']
          ring
      _ ≤ (26 / 15 : ℝ) * 2 * t * Real.log t := by
          dsimp [t]
          gcongr
      _ = t * ((52 / 15 : ℝ) * Real.log t) := by ring
      _ ≤ t * t := mul_le_mul_of_nonneg_left hcoeff ht_pos.le
      _ = t ^ 2 := (sq t).symm
  have hpow_le : (Real.exp 1 * (N : ℝ) / (D : ℝ)) ^ D ≤ t ^ (2 * D) := by
    calc (Real.exp 1 * (N : ℝ) / (D : ℝ)) ^ D
        ≤ (t ^ 2) ^ D := pow_le_pow_left₀ (by positivity) hbase D
      _ = t ^ (2 * D) := (pow_mul t 2 D).symm
  have ht_gt1 : 1 < t := by linarith
  have hstrict : t ^ (2 * D) < 3 * t ^ (2 * D + 2) := by
    have hpow_lt : t ^ (2 * D) ≤ t ^ (2 * D + 2) :=
      pow_le_pow_right₀ ht_gt1.le (by omega)
    have hpos : 0 < t ^ (2 * D + 2) := pow_pos ht_pos _
    linarith
  exact ⟨hD_le_N, hpow_le.trans_lt hstrict⟩

/-- **Györfi et al. (2002) Theorem 9.4** ($n$-independent empirical $L_1$ covering bound):
if `ℱ` has pseudo-dimension at most `D`, takes values in `[0, B]`, and `0 < ε ≤ B`, then
`empL1CoveringNumber ε ℱ x ≤ 3 * (3 * Real.exp 1 * B / ε) ^ (2 * D + 2)`. -/
theorem empL1CoveringNumber_le_of_hasPseudoDimLe {α : Type*} {n D : ℕ} {ℱ : Set (α → ℝ)}
    {B ε : ℝ} (hε : 0 < ε) (hεB : ε ≤ B) (hpdim : HasPseudoDimLe ℱ D)
    (hbdd : ∀ f ∈ ℱ, ∀ a, 0 ≤ f a ∧ f a ≤ B) (x : Fin n → α) :
    empL1CoveringNumber ε ℱ x ≠ ⊤ ∧
      ((empL1CoveringNumber ε ℱ x).toNat : ℝ) ≤ 3 * (3 * Real.exp 1 * B / ε) ^ (2 * D + 2) := by
  classical
  have hB : 0 < B := hε.trans_le hεB
  have hu : 1 ≤ B / ε := (one_le_div hε).mpr hεB
  have h3t : 1 ≤ 3 * Real.exp 1 * B / ε := by
    have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul : 1 ≤ 3 * Real.exp 1 * (B / ε) := by nlinarith
    simpa [mul_div_assoc] using hmul
  have hrhs_ge : (1 : ℝ) ≤ 3 * (3 * Real.exp 1 * B / ε) ^ (2 * D + 2) := by
    have hpow : (1 : ℝ) ≤ (3 * Real.exp 1 * B / ε) ^ (2 * D + 2) := one_le_pow₀ h3t
    linarith
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · refine ⟨by simp [empL1CoveringNumber_def], ?_⟩
    simp only [empL1CoveringNumber_def, empLpCoveringNumber_empty, ENat.toNat_zero, Nat.cast_zero]
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨f₀, hf₀⟩ := hℱ
    have hcov : IsEmpL1Cover ε ℱ Fin.elim0 {f₀} := by
      rw [isEmpL1Cover_def]
      intro f _
      exact ⟨f₀, Finset.mem_singleton_self _, by simp [empL1Dist_def, hε.le]⟩
    refine ⟨empLpCoveringNumber_ne_top_of_cover hcov, ?_⟩
    have hle1 : (empL1CoveringNumber ε ℱ Fin.elim0).toNat ≤ 1 := by
      rw [empL1CoveringNumber_def]
      simpa using empLpCoveringNumber_toNat_le_of_card hcov
    exact (by exact_mod_cast hle1 : ((empL1CoveringNumber ε ℱ Fin.elim0).toNat : ℝ) ≤ 1).trans
      hrhs_ge
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · obtain ⟨f₀, hf₀⟩ := hℱ
    have hconst : ∀ f ∈ ℱ, ∀ i : Fin n, f (x i) = f₀ (x i) := fun f hf i ↦ by
      by_contra hne
      rw [hasPseudoDimLe_iff] at hpdim
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine hpdim ![x i] ![((f (x i) + f₀ (x i)) / 2)] (pseudoShatters_iff.mpr fun γ ↦ ?_)
        cases hγ : γ 0
        · exact ⟨f, hf, fun j ↦ by fin_cases j; simp [hγ]; linarith⟩
        · exact ⟨f₀, hf₀, fun j ↦ by fin_cases j; simp [hγ]; linarith⟩
      · refine hpdim ![x i] ![((f₀ (x i) + f (x i)) / 2)] (pseudoShatters_iff.mpr fun γ ↦ ?_)
        cases hγ : γ 0
        · exact ⟨f₀, hf₀, fun j ↦ by fin_cases j; simp [hγ]; linarith⟩
        · exact ⟨f, hf, fun j ↦ by fin_cases j; simp [hγ]; linarith⟩
    have hcov : IsEmpL1Cover ε ℱ x {f₀} := by
      rw [isEmpL1Cover_def]
      intro f hf
      exact ⟨f₀, Finset.mem_singleton_self _, empL1Dist_le_of_forall_abs_le hε.le x fun i ↦ by
        rw [hconst f hf i, sub_self, abs_zero]; exact hε.le⟩
    refine ⟨empLpCoveringNumber_ne_top_of_cover hcov, ?_⟩
    have hle1 : (empL1CoveringNumber ε ℱ x).toNat ≤ 1 := by
      rw [empL1CoveringNumber_def]
      simpa using empLpCoveringNumber_toNat_le_of_card hcov
    exact (by exact_mod_cast hle1 : ((empL1CoveringNumber ε ℱ x).toNat : ℝ) ≤ 1).trans hrhs_ge
  obtain ⟨S, hS_sub, hS_cov, hS_sep⟩ :=
    exists_finset_separated_cover_l1 hn hℱ hε hbdd x
  refine ⟨empLpCoveringNumber_ne_top_of_cover hS_cov, ?_⟩
  set u : ℝ := B / ε
  set t : ℝ := 3 * Real.exp 1 * u
  have ht_eq : t = 3 * Real.exp 1 * B / ε := by dsimp [t, u]; ring
  rw [← ht_eq]
  set K₀ : ℕ := ⌊3 * t ^ (2 * D + 2)⌋₊ + 1
  suffices hlt_K0 : S.card < K₀ by
    have hcard_le : (S.card : ℝ) ≤ 3 * t ^ (2 * D + 2) := by
      have h1 : S.card ≤ ⌊3 * t ^ (2 * D + 2)⌋₊ := Nat.lt_succ_iff.mp hlt_K0
      exact (by exact_mod_cast h1 : (S.card : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have htoNat : ((empL1CoveringNumber ε ℱ x).toNat : ℝ) ≤ S.card := by
      exact_mod_cast empLpCoveringNumber_toNat_le_of_card hS_cov
    exact htoNat.trans hcard_le
  by_contra! hge_K0
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hge_K0
  let M : ℕ := ⌈26 * u⌉₊
  have hM_ge : 26 * u ≤ M := Nat.le_ceil _
  have hM_pos : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by linarith)
  let N : ℕ := ⌊(26 / 5 : ℝ) * (D + 1) * u * Real.log t⌋₊
  have ⟨hD_le_N, hexp_lt_K0⟩ := exp_ratio_pow_lt_three_mul hD hu
  let y : Fin M → ℝ := fun j ↦ (j : ℝ) / M * B
  let good : (α → ℝ) → (α → ℝ) → Finset (Fin n × Fin M) := fun f g ↦
    Finset.univ.filter fun p ↦ (y p.2 < f (x p.1)) ≠ (y p.2 < g (x p.1))
  have hgood_prob : ∀ f ∈ S₀, ∀ g ∈ S₀, f ≠ g →
      25 / (26 * u) < ((good f g).card : ℝ) / ((n * M : ℕ) : ℝ) := fun f hf g hg hne ↦ by
    have hsep := hS_sep f (hS₀_sub hf) g (hS₀_sub hg) hne
    have hsum_gt : (M : ℝ) * ((n : ℝ) * empL1Dist x f g) / B - n < ((good f g).card : ℝ) := by
      have hcard_eq : (good f g).card = ∑ i : Fin n,
          (Finset.univ.filter fun j : Fin M ↦
            min (f (x i)) (g (x i)) ≤ y j ∧ y j < max (f (x i)) (g (x i))).card := by
        have hiff : ∀ p : Fin n × Fin M,
            ((y p.2 < f (x p.1)) ≠ (y p.2 < g (x p.1))) ↔
              min (f (x p.1)) (g (x p.1)) ≤ y p.2 ∧ y p.2 < max (f (x p.1)) (g (x p.1)) := by
          intro p
          rcases le_total (f (x p.1)) (g (x p.1)) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
            constructor
            · intro hneq
              by_cases h1 : y p.2 < f (x p.1)
              · exact False.elim
                  (hneq (eq_iff_iff.mpr ⟨fun _ ↦ h1.trans_le hle, fun _ ↦ h1⟩))
              · have h2 : y p.2 < g (x p.1) := by
                  by_contra hn2
                  exact hneq (eq_iff_iff.mpr
                    ⟨fun a ↦ False.elim (h1 a), fun a ↦ False.elim (hn2 a)⟩)
                exact ⟨not_lt.mp h1, h2⟩
            · rintro ⟨h1, h2⟩ heq
              have : y p.2 < f (x p.1) := heq ▸ h2
              linarith
          · rw [min_eq_right hle, max_eq_left hle]
            constructor
            · intro hneq
              by_cases h2 : y p.2 < g (x p.1)
              · exact False.elim
                  (hneq (eq_iff_iff.mpr ⟨fun _ ↦ h2, fun _ ↦ h2.trans_le hle⟩))
              · have h1 : y p.2 < f (x p.1) := by
                  by_contra hn1
                  exact hneq (eq_iff_iff.mpr
                    ⟨fun a ↦ False.elim (hn1 a), fun a ↦ False.elim (h2 a)⟩)
                exact ⟨not_lt.mp h2, h1⟩
            · rintro ⟨h1, h2⟩ heq
              have : y p.2 < g (x p.1) := heq ▸ h2
              linarith
        have hsum1 : (good f g).card =
            ∑ p : Fin n × Fin M,
              if min (f (x p.1)) (g (x p.1)) ≤ y p.2 ∧ y p.2 < max (f (x p.1)) (g (x p.1))
              then 1 else 0 := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp [hiff p]
        rw [hsum1, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
      rw [hcard_eq, Nat.cast_sum]
      have hfib : ∀ i : Fin n,
          (M : ℝ) * |f (x i) - g (x i)| / B - 1 <
            ((Finset.univ.filter fun j : Fin M ↦
              min (f (x i)) (g (x i)) ≤ y j ∧ y j < max (f (x i)) (g (x i))).card : ℝ) := by
        intro i
        have hf_rng := hbdd f (hS_sub (hS₀_sub hf)) (x i)
        have hg_rng := hbdd g (hS_sub (hS₀_sub hg)) (x i)
        have ha : 0 ≤ min (f (x i)) (g (x i)) := le_min hf_rng.1 hg_rng.1
        have hb : max (f (x i)) (g (x i)) ≤ B := max_le hf_rng.2 hg_rng.2
        have hdiff : max (f (x i)) (g (x i)) - min (f (x i)) (g (x i)) = |f (x i) - g (x i)| := by
          rcases le_total (f (x i)) (g (x i)) with hle | hle
          · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
            ring
          · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        simpa [y, hdiff] using card_grid_sep_fiber_gt hB ha min_le_max hb hM_pos
      have hsum_lt : ∑ i : Fin n, ((M : ℝ) * |f (x i) - g (x i)| / B - 1) <
          ∑ i : Fin n, ((Finset.univ.filter fun j : Fin M ↦
            min (f (x i)) (g (x i)) ≤ y j ∧ y j < max (f (x i)) (g (x i))).card : ℝ) :=
        Finset.sum_lt_sum (fun i _ ↦ (hfib i).le) ⟨⟨0, hn⟩, Finset.mem_univ _, hfib ⟨0, hn⟩⟩
      refine hsum_lt.trans_le' (le_of_eq ?_)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, ← Finset.mul_sum, empL1Dist_def]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne, hB.ne']
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hstep1 : (M : ℝ) * ((n : ℝ) * ε) / B - n < ((good f g).card : ℝ) := by
      have : (M : ℝ) * ((n : ℝ) * ε) / B - n < (M : ℝ) * ((n : ℝ) * empL1Dist x f g) / B - n := by
        gcongr
      exact this.trans hsum_gt
    have hdiv : ((n : ℝ) * (M : ℝ) * (ε / B) - n) / ((n : ℝ) * (M : ℝ)) <
        ((good f g).card : ℝ) / ((n * M : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < (n : ℝ) * (M : ℝ) := mul_pos hn_pos hM_pos_r
      rw [Nat.cast_mul]
      refine div_lt_div_of_pos_right ?_ hden
      linarith [show (n : ℝ) * (M : ℝ) * (ε / B) = (M : ℝ) * ((n : ℝ) * ε) / B by ring]
    have hleft : 25 / (26 * u) ≤ ((n : ℝ) * (M : ℝ) * (ε / B) - n) / ((n : ℝ) * (M : ℝ)) := by
      have hden : (n : ℝ) * (M : ℝ) ≠ 0 := by positivity
      have heq1 : ((n : ℝ) * (M : ℝ) * (ε / B) - n) / ((n : ℝ) * (M : ℝ)) =
          1 / u - 1 / (M : ℝ) := by
        dsimp [u]
        field_simp [hden, hB.ne', hε.ne']
      rw [heq1]
      have hM_inv : 1 / (M : ℝ) ≤ 1 / (26 * u) :=
        one_div_le_one_div_of_le (by positivity) hM_ge
      linarith [show 1 / u - 1 / (26 * u) = 25 / (26 * u) by ring]
    exact hleft.trans_lt hdiv
  let Ω := Fin N → Fin n × Fin M
  let badZ : (α → ℝ) → (α → ℝ) → Finset Ω := fun f g ↦
    Finset.univ.filter fun z : Ω ↦ ∀ k : Fin N, z k ∉ good f g
  have hbad_card : ∀ f ∈ S₀, ∀ g ∈ S₀, f ≠ g →
      ((badZ f g).card : ℝ) < (Fintype.card Ω : ℝ) * Real.exp (-(N : ℝ) * (25 / (26 * u))) := by
    intro f hf g hg hne
    let Acompl : Finset (Fin n × Fin M) := Finset.univ \ good f g
    have hbij_z : (badZ f g).card = Acompl.card ^ N := by
      have hset : badZ f g = Fintype.piFinset (fun _ : Fin N ↦ Acompl) := by
        rw [Finset.ext_iff]
        intro z
        change z ∈ Finset.univ.filter
            (fun z : Fin N → Fin n × Fin M ↦ ∀ k : Fin N, z k ∉ good f g) ↔
          z ∈ Fintype.piFinset (fun _ : Fin N ↦ Acompl)
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and, Acompl, Finset.mem_sdiff]
      rw [hset, Fintype.card_piFinset]
      simp
    have hAcompl : (Acompl.card : ℝ) = (n * M : ℕ) - (good f g).card := by
      have hsub : good f g ⊆ Finset.univ := Finset.subset_univ _
      have hle_nm : (good f g).card ≤ n * M := by
        simpa [Fintype.card_prod] using Finset.card_le_univ (good f g)
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_sub hle_nm, Nat.cast_mul]
    have hprob := hgood_prob f hf g hg hne
    have hp_lt : 1 - ((good f g).card : ℝ) / ((n * M : ℕ) : ℝ) < 1 - 25 / (26 * u) := by linarith
    have h0_le : 0 ≤ 1 - ((good f g).card : ℝ) / ((n * M : ℕ) : ℝ) := by
      have hle : ((good f g).card : ℝ) ≤ ((n * M : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (good f g)).trans_eq (by simp)
      have hnm : (0 : ℝ) < ((n * M : ℕ) : ℝ) := by positivity
      linarith [(div_le_one hnm).mpr hle]
    have hexp1 : 1 - 25 / (26 * u) ≤ Real.exp (-(25 / (26 * u))) := by
      linarith [Real.add_one_le_exp (-(25 / (26 * u)))]
    have hpow_lt : (1 - ((good f g).card : ℝ) / ((n * M : ℕ) : ℝ)) ^ N <
        (Real.exp (-(25 / (26 * u)))) ^ N := by
      have hN_pos : 0 < N := lt_of_lt_of_le hD hD_le_N
      exact (pow_lt_pow_left₀ hp_lt h0_le hN_pos.ne').trans_le
        (pow_le_pow_left₀ (by linarith) hexp1 N)
    have hFcard : (Fintype.card Ω : ℝ) = (((n * M : ℕ) : ℝ)) ^ N := by
      simp [Ω, Fintype.card_pi, Fintype.card_prod]
    have hbad_div : ((badZ f g).card : ℝ) / (Fintype.card Ω : ℝ) =
        (1 - ((good f g).card : ℝ) / ((n * M : ℕ) : ℝ)) ^ N := by
      rw [hbij_z, Nat.cast_pow, hAcompl, hFcard, ← div_pow]
      congr 1
      have hnm : ((n * M : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hnm]
    have hΩ_ne : Nonempty Ω := ⟨fun _ ↦ (⟨0, hn⟩, ⟨0, hM_pos⟩)⟩
    have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    rw [← div_lt_iff₀' hΩ_pos, hbad_div]
    refine hpow_lt.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  let allBad : Finset Ω := S₀.offDiag.biUnion fun p ↦ badZ p.1 p.2
  have hallBad_lt : allBad.card < Fintype.card Ω := by
    suffices hreal : (allBad.card : ℝ) < (Fintype.card Ω : ℝ) by exact_mod_cast hreal
    have hunion : (allBad.card : ℝ) ≤ ∑ p ∈ S₀.offDiag, ((badZ p.1 p.2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hK_le : (S₀.offDiag.card : ℝ) ≤ (K₀ : ℝ) ^ 2 := by
      rw [Finset.offDiag_card, hS₀_card, sq]
      exact_mod_cast Nat.sub_le (K₀ * K₀) K₀
    have hK₀_le : (K₀ : ℝ) ≤ 4 * t ^ (2 * D + 2) := by
      have hfloor : (⌊3 * t ^ (2 * D + 2)⌋₊ : ℝ) ≤ 3 * t ^ (2 * D + 2) :=
        Nat.floor_le (by positivity)
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have ht_ge1 : (1 : ℝ) ≤ t := by
        dsimp [t]
        nlinarith
      have hpow_ge1 : (1 : ℝ) ≤ t ^ (2 * D + 2) := one_le_pow₀ ht_ge1
      dsimp [K₀]
      push_cast
      linarith
    have hN_gt : 5 * ((D : ℝ) + 1) * Real.log t - 1 < (N : ℝ) * (25 / (26 * u)) := by
      have hfl := Nat.lt_floor_add_one ((26 / 5 : ℝ) * (D + 1) * u * Real.log t)
      have h1 : (26 / 5 : ℝ) * (D + 1) * u * Real.log t - 1 < (N : ℝ) := by
        dsimp [N]; linarith
      have h2 : 5 * ((D : ℝ) + 1) * Real.log t - 25 / (26 * u) <
          (N : ℝ) * (25 / (26 * u)) := by
        have hpos : 0 < 25 / (26 * u) := by positivity
        have hu0 : u ≠ 0 := by positivity
        have hmul := mul_lt_mul_of_pos_right h1 hpos
        refine hmul.trans_eq' ?_
        field_simp [hu0]
        ring
      have hu25 : 25 / (26 * u) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hexp_bound : Real.exp (-(N : ℝ) * (25 / (26 * u))) <
        Real.exp 1 * t ^ (-(5 * ((D : ℝ) + 1))) := by
      have hneg : -(N : ℝ) * (25 / (26 * u)) < 1 - 5 * ((D : ℝ) + 1) * Real.log t := by linarith
      have ht_pos : 0 < t := by positivity
      calc Real.exp (-(N : ℝ) * (25 / (26 * u)))
          < Real.exp (1 - 5 * ((D : ℝ) + 1) * Real.log t) := Real.exp_lt_exp.mpr hneg
        _ = Real.exp 1 * Real.exp (-(5 * ((D : ℝ) + 1)) * Real.log t) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp 1 * t ^ (-(5 * ((D : ℝ) + 1))) := by
            congr 1
            rw [Real.rpow_def_of_pos ht_pos, mul_comm]
    have hK₀_nonempty : S₀.offDiag.Nonempty := by
      have h2 : 2 ≤ K₀ := by
        dsimp [K₀]
        have h1 : 1 ≤ 3 * t ^ (2 * D + 2) := by
          have : 1 ≤ t := by
            dsimp [t]
            have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            nlinarith
          nlinarith [one_le_pow₀ this (n := 2 * D + 2)]
        have h1_nat : 1 ≤ ⌊3 * t ^ (2 * D + 2)⌋₊ := Nat.le_floor (by simpa using h1)
        omega
      rw [← Finset.card_pos, Finset.offDiag_card, hS₀_card]
      exact Nat.sub_pos_of_lt (by nlinarith)
    have hsum_lt : ∑ p ∈ S₀.offDiag, ((badZ p.1 p.2).card : ℝ) <
        (S₀.offDiag.card : ℝ) * ((Fintype.card Ω : ℝ) * Real.exp (-(N : ℝ) * (25 / (26 * u)))) := by
      have hmem : ∀ p ∈ S₀.offDiag,
          ((badZ p.1 p.2).card : ℝ) <
            (Fintype.card Ω : ℝ) * Real.exp (-(N : ℝ) * (25 / (26 * u))) := by
        intro p hp
        rw [Finset.mem_offDiag] at hp
        exact hbad_card p.1 hp.1 p.2 hp.2.1 hp.2.2
      rcases hK₀_nonempty with ⟨p₀, hp₀⟩
      calc ∑ p ∈ S₀.offDiag, ((badZ p.1 p.2).card : ℝ)
          < ∑ _p ∈ S₀.offDiag,
              ((Fintype.card Ω : ℝ) * Real.exp (-(N : ℝ) * (25 / (26 * u)))) :=
            Finset.sum_lt_sum (fun p hp ↦ (hmem p hp).le) ⟨p₀, hp₀, hmem p₀ hp₀⟩
        _ = (S₀.offDiag.card : ℝ) *
              ((Fintype.card Ω : ℝ) * Real.exp (-(N : ℝ) * (25 / (26 * u)))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
    have hprod_lt : (K₀ : ℝ) ^ 2 * Real.exp (-(N : ℝ) * (25 / (26 * u))) ≤ 1 := by
      have ht_pos : 0 < t := by positivity
      have ht_ge : 3 * Real.exp 1 ≤ t := by
        dsimp [t]; nlinarith [Real.exp_pos 1]
      have hKsq : (K₀ : ℝ) ^ 2 ≤ 16 * t ^ (4 * D + 4) := by
        calc (K₀ : ℝ) ^ 2 ≤ (4 * t ^ (2 * D + 2)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hK₀_le 2
          _ = 16 * t ^ (4 * D + 4) := by rw [mul_pow, ← pow_mul]; ring
      have hpow_rpow : (16 * t ^ (4 * D + 4)) * (Real.exp 1 * t ^ (-(5 * ((D : ℝ) + 1)))) =
          16 * Real.exp 1 * t ^ (-((D : ℝ) + 1)) := by
        rw [← Real.rpow_natCast t (4 * D + 4)]
        push_cast
        have heq : t ^ ((4 : ℝ) * D + 4) * t ^ (-(5 * ((D : ℝ) + 1))) = t ^ (-((D : ℝ) + 1)) := by
          rw [← Real.rpow_add ht_pos]
          congr 1
          ring
        calc 16 * t ^ ((4 : ℝ) * D + 4) * (Real.exp 1 * t ^ (-(5 * ((D : ℝ) + 1))))
            = 16 * Real.exp 1 * (t ^ ((4 : ℝ) * D + 4) * t ^ (-(5 * ((D : ℝ) + 1)))) := by ring
          _ = 16 * Real.exp 1 * t ^ (-((D : ℝ) + 1)) := by rw [heq]
      have ht_ge1 : 1 ≤ t := by
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      have hD2 : (-( (D : ℝ) + 1)) ≤ -2 := by
        have : (1 : ℝ) ≤ D := by exact_mod_cast hD
        linarith
      have hrpow_le : t ^ (-((D : ℝ) + 1)) ≤ t ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge1 hD2
      have ht2_le : t ^ (-2 : ℝ) ≤ (3 * Real.exp 1) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ht_ge (by norm_num))
      have hfin_num : 16 * Real.exp 1 * (3 * Real.exp 1) ^ (-2 : ℝ) ≤ 1 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hden : (0 : ℝ) < (3 * Real.exp 1) ^ 2 := by positivity
        rw [mul_inv_le_iff₀ hden]
        nlinarith
      calc (K₀ : ℝ) ^ 2 * Real.exp (-(N : ℝ) * (25 / (26 * u)))
          ≤ (16 * t ^ (4 * D + 4)) * (Real.exp 1 * t ^ (-(5 * ((D : ℝ) + 1)))) :=
            mul_le_mul hKsq hexp_bound.le (Real.exp_pos _).le (by positivity)
        _ = 16 * Real.exp 1 * t ^ (-((D : ℝ) + 1)) := hpow_rpow
        _ ≤ 16 * Real.exp 1 * (3 * Real.exp 1) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left (hrpow_le.trans ht2_le) (by positivity)
        _ ≤ 1 := hfin_num
    have hΩ_nonneg : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
    calc (allBad.card : ℝ)
        ≤ ∑ p ∈ S₀.offDiag, ((badZ p.1 p.2).card : ℝ) := hunion
      _ < (S₀.offDiag.card : ℝ) * ((Fintype.card Ω : ℝ) * Real.exp (-(N : ℝ) * (25 / (26 * u)))) :=
          hsum_lt
      _ ≤ (K₀ : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) * Real.exp (-(N : ℝ) * (25 / (26 * u)))) := by
          gcongr
      _ = (Fintype.card Ω : ℝ) * ((K₀ : ℝ) ^ 2 * Real.exp (-(N : ℝ) * (25 / (26 * u)))) := by ring
      _ ≤ (Fintype.card Ω : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_lt hΩ_nonneg
      _ = (Fintype.card Ω : ℝ) := mul_one _
  have hex_good : ∃ z : Ω, z ∉ allBad := by
    by_contra! hall
    have hsub : Finset.univ ⊆ allBad := fun z _ ↦ hall z
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    exact (lt_of_le_of_lt hle hallBad_lt).false
  obtain ⟨z, hz⟩ := hex_good
  have hz_sep : ∀ f ∈ S₀, ∀ g ∈ S₀, f ≠ g → ∃ k : Fin N, z k ∈ good f g := by
    intro f hf g hg hne
    by_contra! hbad
    apply hz
    exact Finset.mem_biUnion.mpr ⟨(f, g), Finset.mem_offDiag.mpr ⟨hf, hg, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  let pts : Fin N → α × ℝ := fun k ↦ (x (z k).1, y (z k).2)
  let traceOf : (α → ℝ) → Finset (Fin N) :=
    fun f ↦ Finset.univ.filter fun k ↦ y (z k).2 < f (x (z k).1)
  have hinj : Set.InjOn traceOf (S₀ : Set (α → ℝ)) := by
    intro f hf g hg heq
    by_contra hne
    obtain ⟨k, hk⟩ := hz_sep f hf g hg hne
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hk
    have hmem : (k ∈ traceOf f) ↔ (k ∈ traceOf g) := by rw [heq]
    simp only [traceOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hk (eq_iff_iff.mpr hmem)
  have htrace_sub : S₀.image traceOf ⊆ tupleTrace (subgraphClass ℱ) pts := by
    intro s hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    refine mem_tupleTrace_iff.mpr
      ⟨subgraphSet f, subgraphSet_mem_subgraphClass (hS_sub (hS₀_sub hf)),
        fun k ↦ by simp [traceOf, pts]⟩
  have hK0_le_trace : K₀ ≤ (tupleTrace (subgraphClass ℱ) pts).card := by
    rw [← hS₀_card, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card htrace_sub
  have hsauer : ((tupleTrace (subgraphClass ℱ) pts).card : ℝ) ≤
      (Real.exp 1 * (N : ℝ) / (D : ℝ)) ^ D := by
    have h1 := hpdim.card_tupleTrace_le_sum_choose pts
    simp only [Fintype.card_fin] at h1
    exact (by exact_mod_cast h1 : ((tupleTrace (subgraphClass ℱ) pts).card : ℝ) ≤ _).trans
      (sum_choose_le_exp_mul_div_pow hD hD_le_N)
  have hK0_gt : 3 * (3 * Real.exp 1 * u) ^ (2 * D + 2) < (K₀ : ℝ) := by
    dsimp [K₀, t]
    push_cast
    exact Nat.lt_floor_add_one _
  have hcontra : (K₀ : ℝ) < (K₀ : ℝ) :=
    (by exact_mod_cast hK0_le_trace : (K₀ : ℝ) ≤ _).trans_lt
      (hsauer.trans_lt (hexp_lt_K0.trans hK0_gt))
  exact lt_irrefl _ hcontra

/-- Combined Györfi et al. (2002) Theorems 9.4 and 9.5 for `truncClass β (V : Set (α → ℝ))` at
radius `ε / 2` (`0 < β`, `0 < ε ≤ 4 * β`), yielding `3 * (12 * Real.exp 1 * β / ε) ^ (2D + 2)`. -/
theorem empL1CoveringNumber_truncClass_submodule_le {α : Type*} {n : ℕ}
    (V : Submodule ℝ (α → ℝ)) [Module.Finite ℝ V] {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hεβ : ε ≤ 4 * β) (x : Fin n → α) :
    empL1CoveringNumber (ε / 2) (truncClass β (V : Set (α → ℝ))) x ≠ ⊤ ∧
      ((empL1CoveringNumber (ε / 2) (truncClass β (V : Set (α → ℝ))) x).toNat : ℝ) ≤
        3 * (12 * Real.exp 1 * β / ε) ^ (2 * Module.finrank ℝ V + 2) := by
  let ℱ := truncClass β (V : Set (α → ℝ))
  let ℱ' := (fun f a ↦ f a + β) '' ℱ
  have hpdim : HasPseudoDimLe ℱ' (Module.finrank ℝ V) :=
    hasPseudoDimLe_add_const β (hasPseudoDimLe_truncClass_submodule V β)
  have hbdd : ∀ f ∈ ℱ', ∀ a, 0 ≤ f a ∧ f a ≤ 2 * β := by
    rintro _ ⟨_, ⟨g, _, rfl⟩, rfl⟩ a
    have htr := abs_le.mp (abs_trunc_le hβ.le (g a))
    exact ⟨by linarith, by linarith⟩
  have hcov := empL1CoveringNumber_le_of_hasPseudoDimLe (ε := ε / 2) (B := 2 * β)
    (by positivity) (by linarith) hpdim hbdd x
  have heq : empL1CoveringNumber (ε / 2) ℱ x = empL1CoveringNumber (ε / 2) ℱ' x :=
    (empLpCoveringNumber_add_const 1 (ε / 2) β ℱ x).symm
  rw [← heq] at hcov
  refine ⟨hcov.1, hcov.2.trans_eq ?_⟩
  congr 2
  field_simp [hε.ne']
  ring

end GyorfiThm94

end Papers.arxiv_2608_25743
