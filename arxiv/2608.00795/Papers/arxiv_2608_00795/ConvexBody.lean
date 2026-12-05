module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.Defs
public import Papers.arxiv_2608_00795.FullSteiner
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Convex Segment-Count Body, Continuous Relaxation, and Threshold Bodies

This module formalizes the convex-geometric part of Section 3.3 of Woo and Shin (*Exact
Algorithms for Minimum Steiner Point Trees with Bounded Edge Length*, `arXiv:2608.00795`):

* **Euclidean geometry & pullback outer radius bound**: `euclidNorm`, `euclidBall`, `frobNorm`,
  and the full-column-rank pullback bound `‖t - t₀‖₂ ≤ 2 R₀ ‖(AᵀA)⁻¹Aᵀ‖_F` (`main.tex:471–480`).
* **Continuous segment-count body `countBody P H` (`C_H`, `eqcountbody`)**: convexity, closedness,
  upward closure, and **Lemma 10** (`lemcountbodyequivalence`:
  `μ_H = min {1ᵀ q | q ∈ C_H ∩ ℤ_≥0^E}`).
* **Continuous relaxation `lambda P H` (`λ_H`) and Lemma 11 (`lemshortobjectivewindow`)**:
  equivalence with the compact program `0 ≤ q_e ≤ Δ_B / R`, attainment, and the sharp window
  `⌈λ_H⌉ ≤ μ_H ≤ ⌈λ_H⌉ + |E(H)| - 1 = ⌈λ_H⌉ + 2n - 4`.
* **Threshold body `thresholdBody P H M` (`K_{H, M}`)**: compactness, convexity, integer
  feasibility equivalence `μ_H ≤ M ↔ K_{H, M} ∩ ℤ^E ≠ ∅`, inner/outer Euclidean balls
  `B₂(q⁰, ρ) ⊆ K_{H, M} ⊆ B₂(q⁰, 2M + 1)`, and coordinatewise witness rounding (`main.tex:494–499`).

Compact basic closed semialgebraic lifts (`BasicClosedSemialgSet`) and `TauCeti.IsSemialgebraic`
membership proofs are placed in `Papers.arxiv_2608_00795.SemialgLift`.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

/-! ## Euclidean Norm, Balls, Frobenius Norm, and Pullback Radius Bounds -/

/-- Standard Euclidean norm `‖x‖₂ = √(∑_i x_i^2)` on `ι → ℝ`. -/
noncomputable def euclidNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (x i) ^ 2)

/-- Bridge between `euclidNorm` and Mathlib's `PiLp 2` norm. -/
theorem euclidNorm_eq_piLp_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x = ‖WithLp.toLp 2 x‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [euclidNorm, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

/-- Square of `euclidNorm`. -/
theorem euclidNorm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (euclidNorm x) ^ 2 = ∑ i : ι, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `euclidNorm 0 = 0`. -/
@[simp]
theorem euclidNorm_zero {ι : Type*} [Fintype ι] : euclidNorm (0 : ι → ℝ) = 0 := by
  simp [euclidNorm]

/-- `euclidNorm x = 0 ↔ x = 0`. -/
theorem euclidNorm_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm_eq_piLp_norm, norm_eq_zero]
  constructor
  · intro h; ext i; exact congrArg (fun v : PiLp 2 (fun _ : ι ↦ ℝ) ↦ v i) h
  · rintro rfl; rfl

/-- Symmetry under negation. -/
theorem euclidNorm_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : euclidNorm (-x) = euclidNorm x := by
  simp [euclidNorm]

/-- Symmetry of Euclidean distance. -/
theorem euclidNorm_sub_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    euclidNorm (x - y) = euclidNorm (y - x) := by
  rw [← euclidNorm_neg, neg_sub]

/-- Scalar homogeneity of `euclidNorm`. -/
theorem euclidNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm_eq_piLp_norm, euclidNorm_eq_piLp_norm]
  have h : WithLp.toLp 2 (c • x) = c • WithLp.toLp 2 x := rfl
  rw [h, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `euclidNorm`. -/
theorem euclidNorm_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  rw [euclidNorm_eq_piLp_norm, euclidNorm_eq_piLp_norm, euclidNorm_eq_piLp_norm]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Triangle inequality for `euclidNorm` differences. -/
theorem euclidNorm_sub_le {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    euclidNorm (x - z) ≤ euclidNorm (x - y) + euclidNorm (y - z) := by
  have h : x - z = (x - y) + (y - z) := by ext i; simp
  rw [h]
  exact euclidNorm_add_le _ _

/-- Each coordinate's absolute value is bounded by `euclidNorm`. -/
theorem abs_apply_le_euclidNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ euclidNorm x := by
  rw [euclidNorm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ (x j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- `euclidNorm` is bounded above by the `L_1` norm `∑ |x_i|`. -/
theorem euclidNorm_le_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x ≤ ∑ i : ι, |x i| := by
  rw [euclidNorm, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsq : ∑ i : ι, (x i) ^ 2 = ∑ i : ι, |x i| ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ (sq_abs (x i)).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)

/-- Cauchy–Schwarz bound `∑ |x_i| ≤ √|ι| * euclidNorm x`. -/
theorem sum_abs_le_sqrt_card_mul_euclidNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i : ι, |x i| ≤ Real.sqrt (Fintype.card ι) * euclidNorm x := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ))
    (fun i ↦ |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hnn : 0 ≤ ∑ i : ι, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnn, euclidNorm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

/-- Continuity of `euclidNorm`. -/
@[fun_prop]
theorem continuous_euclidNorm {ι : Type*} [Fintype ι] :
    Continuous (euclidNorm (ι := ι)) :=
  Continuous.sqrt (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2)

/-- Closed Euclidean ball `B₂(c, r) = {x | ‖x - c‖₂ ≤ r}` (`main.tex` line 158). -/
def euclidBall {ι : Type*} [Fintype ι] (c : ι → ℝ) (r : ℝ) : Set (ι → ℝ) :=
  {x | euclidNorm (x - c) ≤ r}

/-- Membership in `euclidBall`. -/
theorem mem_euclidBall_iff {ι : Type*} [Fintype ι] {c : ι → ℝ} {r : ℝ} {x : ι → ℝ} :
    x ∈ euclidBall c r ↔ euclidNorm (x - c) ≤ r := by
  rfl

/-- `euclidBall c r` is closed. -/
theorem isClosed_euclidBall {ι : Type*} [Fintype ι] (c : ι → ℝ) (r : ℝ) :
    IsClosed (euclidBall c r) :=
  isClosed_le (continuous_euclidNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- `euclidBall c r` is compact. -/
theorem isCompact_euclidBall {ι : Type*} [Fintype ι] (c : ι → ℝ) (r : ℝ) :
    IsCompact (euclidBall c r) := by
  have hbox : IsCompact (Set.pi Set.univ fun i : ι ↦ Set.Icc (c i - max r 0) (c i + max r 0)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_euclidBall c r) fun x hx i _ ↦ ?_
  have habs : |x i - c i| ≤ max r 0 :=
    ((abs_apply_le_euclidNorm (x - c) i).trans hx).trans (le_max_left r 0)
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

/-- `euclidBall c r` is convex. -/
theorem convex_euclidBall {ι : Type*} [Fintype ι] (c : ι → ℝ) (r : ℝ) :
    Convex ℝ (euclidBall c r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_euclidBall_iff] at hx hy ⊢
  have hsplit : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : c i = (a + b) * c i := by rw [hab, one_mul]
    linarith
  rw [hsplit]
  calc euclidNorm (a • (x - c) + b • (y - c))
      ≤ euclidNorm (a • (x - c)) + euclidNorm (b • (y - c)) := euclidNorm_add_le _ _
    _ = |a| * euclidNorm (x - c) + |b| * euclidNorm (y - c) := by
        rw [euclidNorm_smul, euclidNorm_smul]
    _ = a * euclidNorm (x - c) + b * euclidNorm (y - c) := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Frobenius norm `‖A‖_F = √(∑_{i, j} A_{ij}^2)` of a real matrix. -/
noncomputable def frobNorm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2)

/-- Nonnegativity of `frobNorm`. -/
theorem frobNorm_nonneg {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Square of `frobNorm`. -/
theorem frobNorm_sq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    (frobNorm A) ^ 2 = ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Submultiplicative bound `‖A x‖₂ ≤ ‖A‖_F ‖x‖₂`. -/
theorem euclidNorm_mulVec_le_frobNorm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (x : Fin k → ℝ) :
    euclidNorm (A.mulVec x) ≤ frobNorm A * euclidNorm x := by
  have hrow : ∀ i : Fin m,
      ((A.mulVec x) i) ^ 2 ≤ (∑ j : Fin k, (A i j) ^ 2) * (∑ j : Fin k, (x j) ^ 2) := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun j ↦ A i j) x
  have hsum : (euclidNorm (A.mulVec x)) ^ 2 ≤ (frobNorm A * euclidNorm x) ^ 2 := by
    rw [euclidNorm_sq, mul_pow, frobNorm_sq, euclidNorm_sq]
    calc ∑ i : Fin m, ((A.mulVec x) i) ^ 2
        ≤ ∑ i : Fin m, (∑ j : Fin k, (A i j) ^ 2) * (∑ j : Fin k, (x j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2) * (∑ j : Fin k, (x j) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
  nlinarith [euclidNorm_nonneg (A.mulVec x), mul_nonneg (frobNorm_nonneg A) (euclidNorm_nonneg x)]

/-- Pullback outer-radius bound (`main.tex:471–480`): if `D ⊆ B₂(a₀, R₀)` and `B` is a left
inverse of `A` (`B * A = 1`), then any two points `t, t₀` with `A t + b, A t₀ + b ∈ D` satisfy
`‖t - t₀‖₂ ≤ 2 R₀ ‖B‖_F`. -/
theorem pullback_outer_radius_bound {m k : ℕ} {D : Set (Fin m → ℝ)} {a₀ : Fin m → ℝ} {R₀ : ℝ}
    (hD : D ⊆ euclidBall a₀ R₀) (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    (hBA : B * A = 1) (b : Fin m → ℝ) {t₀ t : Fin k → ℝ}
    (ht₀ : A.mulVec t₀ + b ∈ D) (ht : A.mulVec t + b ∈ D) :
    euclidNorm (t - t₀) ≤ 2 * R₀ * frobNorm B := by
  have h1 : euclidNorm ((A.mulVec t + b) - a₀) ≤ R₀ := hD ht
  have h2 : euclidNorm ((A.mulVec t₀ + b) - a₀) ≤ R₀ := hD ht₀
  have hdiff : euclidNorm (A.mulVec (t - t₀)) ≤ 2 * R₀ := by
    have heq : A.mulVec (t - t₀) = ((A.mulVec t + b) - a₀) - ((A.mulVec t₀ + b) - a₀) := by
      rw [Matrix.mulVec_sub]; ext i; simp
    rw [heq]
    have htri := euclidNorm_sub_le ((A.mulVec t + b) - a₀) 0 ((A.mulVec t₀ + b) - a₀)
    simp only [sub_zero, zero_sub, euclidNorm_neg] at htri
    linarith
  have hrec : t - t₀ = B.mulVec (A.mulVec (t - t₀)) := by
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  rw [hrec]
  calc euclidNorm (B.mulVec (A.mulVec (t - t₀)))
      ≤ frobNorm B * euclidNorm (A.mulVec (t - t₀)) := euclidNorm_mulVec_le_frobNorm B _
    _ ≤ frobNorm B * (2 * R₀) := mul_le_mul_of_nonneg_left hdiff (frobNorm_nonneg B)
    _ = 2 * R₀ * frobNorm B := by ring

/-- Exact Moore–Penrose pullback outer-radius bound (`main.tex` equation lines 477–480):
when `Aᵀ A` is invertible, `‖t - t₀‖₂ ≤ 2 R₀ ‖(Aᵀ A)⁻¹ Aᵀ‖_F`. -/
theorem pullback_outer_radius_bound_pinv {m k : ℕ} {D : Set (Fin m → ℝ)} {a₀ : Fin m → ℝ} {R₀ : ℝ}
    (hD : D ⊆ euclidBall a₀ R₀) (A : Matrix (Fin m) (Fin k) ℝ)
    (hunit : IsUnit (A.transpose * A).det) (b : Fin m → ℝ) {t₀ t : Fin k → ℝ}
    (ht₀ : A.mulVec t₀ + b ∈ D) (ht : A.mulVec t + b ∈ D) :
    euclidNorm (t - t₀) ≤ 2 * R₀ * frobNorm ((A.transpose * A)⁻¹ * A.transpose) := by
  refine pullback_outer_radius_bound hD A ((A.transpose * A)⁻¹ * A.transpose) ?_ b ht₀ ht
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

/-! ## Continuous Segment-Count Body `C_H` and Lemma 10 (`lemcountbodyequivalence`) -/

/-- Edge-level existential polynomial formula `ℬ_p(X_u(x) - X_v(x), t)` lifted to `Sym2`. -/
def edgeBallFormula {n : ℕ} (P : TerminalInstance n) (x : Fin (n - 2) → (Fin 2 → ℝ))
    (e : Sym2 (Fin n ⊕ Fin (n - 2))) (t : ℝ) : Prop :=
  Sym2.lift ⟨fun u v ↦ ballFormula P.metric
      (FullSteinerTopology.vertexPos P x u - FullSteinerTopology.vertexPos P x v) t,
    fun u v ↦ propext (by
      dsimp only
      rw [ballFormula_iff_lpNorm_le, ballFormula_iff_lpNorm_le, lpNorm_sub_comm])⟩ e

/-- Characterization of `edgeBallFormula` in terms of `edgeLength`. -/
theorem edgeBallFormula_iff {n : ℕ} (P : TerminalInstance n) (x : Fin (n - 2) → (Fin 2 → ℝ))
    (e : Sym2 (Fin n ⊕ Fin (n - 2))) (t : ℝ) :
    edgeBallFormula P x e t ↔ 0 ≤ t ∧ FullSteinerTopology.edgeLength P x e ≤ t := by
  induction e using Sym2.ind with
  | _ u v =>
    change ballFormula P.metric
      (FullSteinerTopology.vertexPos P x u - FullSteinerTopology.vertexPos P x v) t ↔ _
    rw [ballFormula_iff_lpNorm_le, FullSteinerTopology.edgeLength_mk]

/-- The continuous segment-count set `C_H ⊆ ℝ^{E(H)}` (`main.tex` equation `eqcountbody`,
lines 330–338). -/
def countBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    Set (H.edgeFinset → ℝ) :=
  {q | (∀ e, 0 ≤ q e) ∧
    ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧
      ∀ e : H.edgeFinset, edgeBallFormula P x e.val (P.R * q e)}

/-- Norm characterization of membership in `countBody P H`. -/
theorem mem_countBody_iff {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    {q : H.edgeFinset → ℝ} :
    q ∈ countBody P H ↔
      (∀ e, 0 ≤ q e) ∧
      ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧
        ∀ e : H.edgeFinset, FullSteinerTopology.edgeLength P x e.val ≤ P.R * q e := by
  simp only [countBody, Set.mem_ofPred_eq, edgeBallFormula_iff]
  constructor
  · rintro ⟨hq, x, hx, hbd⟩
    exact ⟨hq, x, hx, fun e ↦ (hbd e).2⟩
  · rintro ⟨hq, x, hx, hbd⟩
    exact ⟨hq, x, hx, fun e ↦ ⟨mul_nonneg P.R_pos.le (hq e), hbd e⟩⟩

/-- `countBody P H` is convex (`main.tex:339–346`). -/
theorem convex_countBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    Convex ℝ (countBody P H) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rw [mem_countBody_iff] at hq₁ hq₂ ⊢
  rcases hq₁ with ⟨hnn₁, x₁, hx₁, hbd₁⟩
  rcases hq₂ with ⟨hnn₂, x₂, hx₂, hbd₂⟩
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hnn₁ e)) (mul_nonneg hb (hnn₂ e)),
    fun s ↦ a • x₁ s + b • x₂ s, fun s ↦ P.convex_boundingBox (hx₁ s) (hx₂ s) ha hb hab, ?_⟩
  intro e
  have hpos : ∀ w : Fin n ⊕ Fin (n - 2),
      FullSteinerTopology.vertexPos P (fun s ↦ a • x₁ s + b • x₂ s) w =
        a • FullSteinerTopology.vertexPos P x₁ w + b • FullSteinerTopology.vertexPos P x₂ w := by
    intro w
    cases w with
    | inl i =>
      simp only [FullSteinerTopology.vertexPos_inl]
      ext c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc P.pos i c = (a + b) * P.pos i c := by rw [hab, one_mul]
        _ = a * P.pos i c + b * P.pos i c := by ring
    | inr s => simp
  rcases e with ⟨ed, hed⟩
  induction ed using Sym2.ind with
  | _ u v =>
    simp only [FullSteinerTopology.edgeLength_mk, hpos, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : (a • FullSteinerTopology.vertexPos P x₁ u +
        b • FullSteinerTopology.vertexPos P x₂ u) -
      (a • FullSteinerTopology.vertexPos P x₁ v +
        b • FullSteinerTopology.vertexPos P x₂ v) =
      a • (FullSteinerTopology.vertexPos P x₁ u - FullSteinerTopology.vertexPos P x₁ v) +
      b • (FullSteinerTopology.vertexPos P x₂ u - FullSteinerTopology.vertexPos P x₂ v) := by
      ext c; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have h1 := hbd₁ ⟨s(u, v), hed⟩
    have h2 := hbd₂ ⟨s(u, v), hed⟩
    simp only [FullSteinerTopology.edgeLength_mk] at h1 h2
    calc lpNorm P.metric (a • (FullSteinerTopology.vertexPos P x₁ u -
            FullSteinerTopology.vertexPos P x₁ v) +
          b • (FullSteinerTopology.vertexPos P x₂ u -
            FullSteinerTopology.vertexPos P x₂ v))
        ≤ lpNorm P.metric (a • (FullSteinerTopology.vertexPos P x₁ u -
            FullSteinerTopology.vertexPos P x₁ v)) +
          lpNorm P.metric (b • (FullSteinerTopology.vertexPos P x₂ u -
            FullSteinerTopology.vertexPos P x₂ v)) := lpNorm_add_le _ _ _
      _ = |a| * lpNorm P.metric (FullSteinerTopology.vertexPos P x₁ u -
            FullSteinerTopology.vertexPos P x₁ v) +
          |b| * lpNorm P.metric (FullSteinerTopology.vertexPos P x₂ u -
            FullSteinerTopology.vertexPos P x₂ v) := by rw [lpNorm_smul, lpNorm_smul]
      _ = a * lpNorm P.metric (FullSteinerTopology.vertexPos P x₁ u -
            FullSteinerTopology.vertexPos P x₁ v) +
          b * lpNorm P.metric (FullSteinerTopology.vertexPos P x₂ u -
            FullSteinerTopology.vertexPos P x₂ v) := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (P.R * q₁ ⟨s(u, v), hed⟩) + b * (P.R * q₂ ⟨s(u, v), hed⟩) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = P.R * (a * q₁ ⟨s(u, v), hed⟩ + b * q₂ ⟨s(u, v), hed⟩) := by ring

/-- `countBody P H` is closed (`main.tex` line 346). -/
theorem isClosed_countBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    IsClosed (countBody P H) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u q hu hlim
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin (n - 2) ↦ P.boundingBox) :=
    isCompact_univ_pi fun _ ↦ P.isCompact_boundingBox
  have hex : ∀ m, ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧
      ∀ e : H.edgeFinset, FullSteinerTopology.edgeLength P x e.val ≤ P.R * u m e :=
    fun m ↦ ((mem_countBody_iff P H).mp (hu m)).2
  choose x hx hbd using hex
  have hx_mem : ∀ m, x m ∈ Set.pi Set.univ fun _ : Fin (n - 2) ↦ P.boundingBox :=
    fun m s _ ↦ hx m s
  obtain ⟨x₀, hx₀, φ, hφ_mono, hx_lim⟩ := hcomp.tendsto_subseq hx_mem
  rw [mem_countBody_iff]
  refine ⟨fun e ↦ ?_, x₀, fun s ↦ hx₀ s trivial, fun e ↦ ?_⟩
  · exact ge_of_tendsto ((continuous_apply e).continuousAt.tendsto.comp hlim)
      (Filter.Eventually.of_forall fun m ↦ ((mem_countBody_iff P H).mp (hu m)).1 e)
  · have hlhs : Filter.Tendsto (fun m ↦ FullSteinerTopology.edgeLength P (x (φ m)) e.val)
        Filter.atTop (nhds (FullSteinerTopology.edgeLength P x₀ e.val)) :=
      (FullSteinerTopology.continuous_edgeLength P e.val).continuousAt.tendsto.comp hx_lim
    have hrhs : Filter.Tendsto (fun m ↦ P.R * u (φ m) e) Filter.atTop (nhds (P.R * q e)) :=
      (continuous_const.mul (continuous_apply e)).continuousAt.tendsto.comp
        (hlim.comp hφ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun m ↦ hbd (φ m) e)

/-- Upward closure of `countBody P H` under coordinatewise order (`main.tex` line 361). -/
theorem countBody_upward_closed {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    {q q' : H.edgeFinset → ℝ} (hq : q ∈ countBody P H) (hle : ∀ e, q e ≤ q' e) :
    q' ∈ countBody P H := by
  rw [mem_countBody_iff] at hq ⊢
  rcases hq with ⟨hnn, x, hx, hbd⟩
  refine ⟨fun e ↦ (hnn e).trans (hle e), x, hx, fun e ↦ ?_⟩
  exact (hbd e).trans (mul_le_mul_of_nonneg_left (hle e) P.R_pos.le)

/-- `countBody P H` is nonempty. -/
theorem countBody_nonempty {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    (countBody P H).Nonempty := by
  obtain ⟨p₀, hp₀⟩ := P.boundingBox_nonempty
  refine ⟨fun e ↦ FullSteinerTopology.edgeLength P (fun _ ↦ p₀) e.val / P.R, ?_⟩
  rw [mem_countBody_iff]
  refine ⟨fun e ↦ div_nonneg (FullSteinerTopology.edgeLength_nonneg P _ _) P.R_pos.le,
    fun _ ↦ p₀, fun _ ↦ hp₀, fun e ↦ ?_⟩
  rw [mul_div_cancel₀ _ P.R_pos.ne']

/-- **Lemma 10 (`lemcountbodyequivalence`)**: For every full Steiner topology `H`,
`μ_H = min {1ᵀ q | q ∈ C_H ∩ ℤ_≥0^E}` (`main.tex:348–359`). -/
theorem mu_eq_min_int_countBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    (∀ q : H.edgeFinset → ℕ, (fun e ↦ (q e : ℝ)) ∈ countBody P H →
      FullSteinerTopology.mu P H ≤ ∑ e, q e) ∧
    (∃ q : H.edgeFinset → ℕ, (fun e ↦ (q e : ℝ)) ∈ countBody P H ∧
      ∑ e, q e = FullSteinerTopology.mu P H) ∧
    FullSteinerTopology.mu P H =
      sInf {m : ℕ | ∃ q : H.edgeFinset → ℕ,
        (fun e ↦ (q e : ℝ)) ∈ countBody P H ∧ ∑ e, q e = m} := by
  have hle : ∀ q : H.edgeFinset → ℕ, (fun e ↦ (q e : ℝ)) ∈ countBody P H →
      FullSteinerTopology.mu P H ≤ ∑ e, q e := by
    intro q hq
    rcases (mem_countBody_iff P H).mp hq with ⟨_, x, _, hbd⟩
    have h1 := FullSteinerTopology.mu_le_topoObj P H x
    rw [FullSteinerTopology.topoObj_eq, ← Finset.sum_attach H.edgeFinset] at h1
    refine h1.trans (Finset.sum_le_sum fun e _ ↦ ?_)
    rw [FullSteinerTopology.edgeSegCount_eq]
    have hle' : FullSteinerTopology.edgeLength P x e.val / P.R ≤ (q e : ℝ) :=
      (div_le_iff₀ P.R_pos).mpr (by linarith [hbd e])
    exact Nat.ceil_le.mpr hle'
  have hex : ∃ q : H.edgeFinset → ℕ, (fun e ↦ (q e : ℝ)) ∈ countBody P H ∧
      ∑ e, q e = FullSteinerTopology.mu P H := by
    obtain ⟨x, hx, hmu⟩ := FullSteinerTopology.exists_mu_minimizer P H
    refine ⟨fun e ↦ FullSteinerTopology.edgeSegCount P x e.val, ?_, ?_⟩
    · rw [mem_countBody_iff]
      refine ⟨fun _ ↦ Nat.cast_nonneg _, x, hx, fun e ↦ ?_⟩
      dsimp only
      rw [FullSteinerTopology.edgeSegCount_eq]
      have hceil := Nat.le_ceil (FullSteinerTopology.edgeLength P x e.val / P.R)
      linarith [(div_le_iff₀ P.R_pos).mp hceil]
    · rw [← hmu, FullSteinerTopology.topoObj_eq, ← Finset.sum_attach H.edgeFinset]
      rfl
  refine ⟨hle, hex, ?_⟩
  apply le_antisymm
  · obtain ⟨q₀, hq₀, hsum₀⟩ := hex
    refine le_csInf ⟨FullSteinerTopology.mu P H, q₀, hq₀, hsum₀⟩ ?_
    rintro m ⟨q, hq, rfl⟩
    exact hle q hq
  · obtain ⟨q₀, hq₀, hsum₀⟩ := hex
    exact Nat.sInf_le ⟨q₀, hq₀, hsum₀⟩

/-! ## Continuous Relaxation `λ_H` and Lemma 11 (`lemshortobjectivewindow`) -/

/-- Compact slice of `countBody P H` bounded by `0 ≤ q_e ≤ Δ_B / R`
(`main.tex` equation `eqcompactcontinuouscountrelaxation`, lines 368–377). -/
def compactCountBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    Set (H.edgeFinset → ℝ) :=
  {q ∈ countBody P H | ∀ e, q e ≤ P.boundingBoxDiam / P.R}

/-- Membership in `compactCountBody`. -/
theorem mem_compactCountBody_iff {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    {q : H.edgeFinset → ℝ} :
    q ∈ compactCountBody P H ↔ q ∈ countBody P H ∧ ∀ e, q e ≤ P.boundingBoxDiam / P.R := by
  rfl

/-- `compactCountBody P H` is compact. -/
theorem isCompact_compactCountBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    IsCompact (compactCountBody P H) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : H.edgeFinset ↦
      Set.Icc (0 : ℝ) (P.boundingBoxDiam / P.R)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcl : IsClosed (compactCountBody P H) := by
    have heq : compactCountBody P H =
        countBody P H ∩ ⋂ e : H.edgeFinset, {q | q e ≤ P.boundingBoxDiam / P.R} := by
      ext q; simp [compactCountBody]
    rw [heq]
    exact (isClosed_countBody P H).inter
      (isClosed_iInter fun e ↦ isClosed_le (continuous_apply e) continuous_const)
  refine hbox.of_isClosed_subset hcl fun q hq e _ ↦ ?_
  exact ⟨((mem_countBody_iff P H).mp hq.1).1 e, hq.2 e⟩

/-- `compactCountBody P H` is nonempty. -/
theorem compactCountBody_nonempty {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    (compactCountBody P H).Nonempty := by
  obtain ⟨p₀, hp₀⟩ := P.boundingBox_nonempty
  refine ⟨fun e ↦ FullSteinerTopology.edgeLength P (fun _ ↦ p₀) e.val / P.R, ?_, ?_⟩
  · rw [mem_countBody_iff]
    refine ⟨fun e ↦ div_nonneg (FullSteinerTopology.edgeLength_nonneg P _ _) P.R_pos.le,
      fun _ ↦ p₀, fun _ ↦ hp₀, fun e ↦ ?_⟩
    rw [mul_div_cancel₀ _ P.R_pos.ne']
  · intro e
    refine div_le_div_of_nonneg_right ?_ P.R_pos.le
    rcases e with ⟨ed, _⟩
    induction ed using Sym2.ind with
    | _ u v =>
      rw [FullSteinerTopology.edgeLength_mk]
      have hmem : ∀ w, FullSteinerTopology.vertexPos P (fun _ ↦ p₀) w ∈ P.boundingBox := fun w ↦ by
        cases w with
        | inl i => simp [P.pos_mem_boundingBox i]
        | inr s => simp [hp₀]
      exact P.lpNorm_sub_le_boundingBoxDiam (hmem u) (hmem v)

/-- Continuous relaxation optimum `λ_H = min {1ᵀ q | q ∈ C_H}`
(`main.tex` equation `eqcontinuouscountrelaxation`, lines 362–366). -/
noncomputable def lambda {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) : ℝ :=
  sInf {v : ℝ | ∃ q ∈ countBody P H, ∑ e, q e = v}

/-- `λ_H` is attained by a minimizer in the compact slice `compactCountBody P H`, and satisfies
`0 ≤ λ_H ≤ ∑_e q_e` for all `q ∈ C_H` (`main.tex` lines 367–379). -/
theorem exists_lambda_minimizer {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    0 ≤ lambda P H ∧
      (∀ q ∈ countBody P H, lambda P H ≤ ∑ e, q e) ∧
      ∃ q ∈ compactCountBody P H, ∑ e, q e = lambda P H := by
  have hbdd : BddBelow {v : ℝ | ∃ q ∈ countBody P H, ∑ e, q e = v} := by
    refine ⟨0, ?_⟩
    rintro v ⟨q, hq, rfl⟩
    exact Finset.sum_nonneg fun e _ ↦ ((mem_countBody_iff P H).mp hq).1 e
  have hle : ∀ q ∈ countBody P H, lambda P H ≤ ∑ e, q e :=
    fun q hq ↦ csInf_le hbdd ⟨q, hq, rfl⟩
  have hcont : ContinuousOn (fun q : H.edgeFinset → ℝ ↦ ∑ e, q e) (compactCountBody P H) :=
    (continuous_finsetSum _ fun e _ ↦ continuous_apply e).continuousOn
  obtain ⟨q₀, hq₀, hmin⟩ :=
    (isCompact_compactCountBody P H).exists_isMinOn (compactCountBody_nonempty P H) hcont
  have hmin_all : ∀ q ∈ countBody P H, ∑ e, q₀ e ≤ ∑ e, q e := by
    intro q hq
    rcases (mem_countBody_iff P H).mp hq with ⟨_, x, hx, hbd⟩
    let q' : H.edgeFinset → ℝ := fun e ↦ FullSteinerTopology.edgeLength P x e.val / P.R
    have hq'_mem : q' ∈ compactCountBody P H := by
      refine ⟨(mem_countBody_iff P H).mpr ⟨fun e ↦ div_nonneg
          (FullSteinerTopology.edgeLength_nonneg P x e.val) P.R_pos.le,
        x, hx, fun e ↦ by simp only [q']; rw [mul_div_cancel₀ _ P.R_pos.ne']⟩, fun e ↦ ?_⟩
      refine div_le_div_of_nonneg_right ?_ P.R_pos.le
      rcases e with ⟨ed, _⟩
      induction ed using Sym2.ind with
      | _ u v =>
        rw [FullSteinerTopology.edgeLength_mk]
        have hmem : ∀ w, FullSteinerTopology.vertexPos P x w ∈ P.boundingBox := fun w ↦ by
          cases w with
          | inl i => simp [P.pos_mem_boundingBox i]
          | inr s => simp [hx s]
        exact P.lpNorm_sub_le_boundingBoxDiam (hmem u) (hmem v)
    calc ∑ e, q₀ e ≤ ∑ e, q' e := hmin hq'_mem
      _ ≤ ∑ e, q e := Finset.sum_le_sum fun e _ ↦ (div_le_iff₀ P.R_pos).mpr (by linarith [hbd e])
  have hlam_eq : lambda P H = ∑ e, q₀ e := by
    apply le_antisymm
    · exact hle q₀ hq₀.1
    · refine le_csInf ⟨∑ e, q₀ e, q₀, hq₀.1, rfl⟩ ?_
      rintro v ⟨q, hq, rfl⟩
      exact hmin_all q hq
  refine ⟨?_, hle, q₀, hq₀, hlam_eq.symm⟩
  rw [hlam_eq]
  exact Finset.sum_nonneg fun e _ ↦ ((mem_countBody_iff P H).mp hq₀.1).1 e

/-- **Lemma 11 (`lemshortobjectivewindow`)**: For every full Steiner topology `H` on `n ≥ 2`
terminals, `⌈λ_H⌉₊ ≤ μ_H ≤ ⌈λ_H⌉₊ + |E(H)| - 1 = ⌈λ_H⌉₊ + 2n - 4` (`main.tex:382–405`). -/
theorem mu_in_short_objective_window {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) :
    ⌈lambda P H⌉₊ ≤ FullSteinerTopology.mu P H ∧
      FullSteinerTopology.mu P H ≤ ⌈lambda P H⌉₊ + H.edgeFinset.card - 1 ∧
      ⌈lambda P H⌉₊ + H.edgeFinset.card - 1 = ⌈lambda P H⌉₊ + (2 * n - 4) := by
  have hcard : H.edgeFinset.card = 2 * n - 3 := H.card_edgeFinset hn
  obtain ⟨hlam_nn, hlam_le, qbar, hqbar, hqbar_sum⟩ := exists_lambda_minimizer P H
  obtain ⟨hmu_le, ⟨qint, hqint, hqint_sum⟩, _⟩ := mu_eq_min_int_countBody P H
  have hlow : ⌈lambda P H⌉₊ ≤ FullSteinerTopology.mu P H := by
    refine Nat.ceil_le.mpr ?_
    have h1 := hlam_le (fun e ↦ (qint e : ℝ)) hqint
    rw [← Nat.cast_sum, hqint_sum] at h1
    exact h1
  have hhigh : FullSteinerTopology.mu P H ≤ ⌈lambda P H⌉₊ + H.edgeFinset.card - 1 := by
    let qceil : H.edgeFinset → ℕ := fun e ↦ ⌈qbar e⌉₊
    have hqceil_mem : (fun e ↦ (qceil e : ℝ)) ∈ countBody P H :=
      countBody_upward_closed P H hqbar.1 fun e ↦ Nat.le_ceil (qbar e)
    have hmu_le_ceil : FullSteinerTopology.mu P H ≤ ∑ e, qceil e := hmu_le qceil hqceil_mem
    have hne : (Finset.univ : Finset H.edgeFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hc : (Finset.univ : Finset H.edgeFinset).card = 0 := by rw [hemp]; simp
      simp only [Finset.card_univ, Fintype.card_coe] at hc
      omega
    have hlt_R : ((∑ e, qceil e : ℕ) : ℝ) < lambda P H + (H.edgeFinset.card : ℝ) := by
      rw [Nat.cast_sum, ← hqbar_sum]
      have hstrict : ∑ e : H.edgeFinset, (qceil e : ℝ) < ∑ e : H.edgeFinset, (qbar e + 1) := by
        refine Finset.sum_lt_sum_of_nonempty hne fun e _ ↦ ?_
        exact Nat.ceil_lt_add_one (((mem_countBody_iff P H).mp hqbar.1).1 e)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one] at hstrict
      exact hstrict
    have hlt_ceil : ((FullSteinerTopology.mu P H : ℕ) : ℝ) <
        ((⌈lambda P H⌉₊ + H.edgeFinset.card : ℕ) : ℝ) := by
      have hceil_lam : lambda P H ≤ (⌈lambda P H⌉₊ : ℝ) := Nat.le_ceil _
      have hmu_cast : ((FullSteinerTopology.mu P H : ℕ) : ℝ) ≤ ((∑ e, qceil e : ℕ) : ℝ) := by
        exact_mod_cast hmu_le_ceil
      rw [Nat.cast_add]
      linarith
    have hlt_nat : FullSteinerTopology.mu P H < ⌈lambda P H⌉₊ + H.edgeFinset.card := by
      exact_mod_cast hlt_ceil
    omega
  exact ⟨hlow, hhigh, by omega⟩

/-! ## Threshold Body `K_{H, M}`: Geometry, Balls, and Integer Feasibility -/

/-- Threshold body `K_{H, M} = C_H ∩ {q | 1ᵀ q ≤ M + 1/2}` (`main.tex` line 409). -/
def thresholdBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) (M : ℕ) :
    Set (H.edgeFinset → ℝ) :=
  {q ∈ countBody P H | ∑ e, q e ≤ (M : ℝ) + 1 / 2}

/-- Membership in `thresholdBody`. -/
theorem mem_thresholdBody_iff {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (M : ℕ) {q : H.edgeFinset → ℝ} :
    q ∈ thresholdBody P H M ↔ q ∈ countBody P H ∧ ∑ e, q e ≤ (M : ℝ) + 1 / 2 := by
  rfl

/-- `thresholdBody P H M` is convex. -/
theorem convex_thresholdBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) (M : ℕ) :
    Convex ℝ (thresholdBody P H M) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨convex_countBody P H hq₁.1 hq₂.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ e, q₁ e + b * ∑ e, q₂ e
      ≤ a * ((M : ℝ) + 1 / 2) + b * ((M : ℝ) + 1 / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁.2 ha) (mul_le_mul_of_nonneg_left hq₂.2 hb)
    _ = (M : ℝ) + 1 / 2 := by rw [← add_mul, hab, one_mul]

/-- `thresholdBody P H M` is compact. -/
theorem isCompact_thresholdBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (M : ℕ) : IsCompact (thresholdBody P H M) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : H.edgeFinset ↦
      Set.Icc (0 : ℝ) ((M : ℝ) + 1 / 2)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcl : IsClosed (thresholdBody P H M) :=
    (isClosed_countBody P H).inter
      (isClosed_le (continuous_finsetSum _ fun e _ ↦ continuous_apply e) continuous_const)
  refine hbox.of_isClosed_subset hcl fun q hq e _ ↦ ?_
  have hnn := ((mem_countBody_iff P H).mp hq.1).1
  refine ⟨hnn e, ?_⟩
  exact (Finset.single_le_sum (fun e' _ ↦ hnn e') (Finset.mem_univ e)).trans hq.2

/-- Integer feasibility equivalence `μ_H ≤ M ↔ K_{H, M} ∩ ℤ^E ≠ ∅` (`main.tex` lines 411–413). -/
theorem mu_le_iff_thresholdBody_int_nonempty {n : ℕ} (P : TerminalInstance n)
    (H : FullSteinerTopology n) (M : ℕ) :
    FullSteinerTopology.mu P H ≤ M ↔
      ∃ q : H.edgeFinset → ℤ, (fun e ↦ (q e : ℝ)) ∈ thresholdBody P H M := by
  obtain ⟨hmu_le, ⟨qopt, hqopt, hqopt_sum⟩, _⟩ := mu_eq_min_int_countBody P H
  constructor
  · intro hle
    refine ⟨fun e ↦ (qopt e : ℤ), ?_, ?_⟩
    · simpa using hqopt
    · have hsum : (∑ e, ((qopt e : ℤ) : ℝ)) = (FullSteinerTopology.mu P H : ℝ) := by
        simp only [Int.cast_natCast, ← Nat.cast_sum, hqopt_sum]
      rw [hsum]
      have : (FullSteinerTopology.mu P H : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
      linarith
  · rintro ⟨q, hqC, hqSum⟩
    have hnn : ∀ e, 0 ≤ q e := fun e ↦ by
      have : (0 : ℝ) ≤ (q e : ℝ) := ((mem_countBody_iff P H).mp hqC).1 e
      exact_mod_cast this
    let qN : H.edgeFinset → ℕ := fun e ↦ (q e).toNat
    have hcast : ∀ e, (qN e : ℝ) = (q e : ℝ) := fun e ↦ by
      simp only [qN]
      have : ((q e).toNat : ℤ) = q e := Int.toNat_of_nonneg (hnn e)
      exact_mod_cast this
    have hqN_mem : (fun e ↦ (qN e : ℝ)) ∈ countBody P H := by
      convert hqC using 1; ext e; exact hcast e
    have h1 := hmu_le qN hqN_mem
    have h2 : ((∑ e, qN e : ℕ) : ℝ) ≤ (M : ℝ) + 1 / 2 := by
      rw [Nat.cast_sum]
      simpa only [hcast] using hqSum
    have hlt : ((∑ e, qN e : ℕ) : ℝ) < ((M + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have hnat : ∑ e, qN e < M + 1 := by exact_mod_cast hlt
    omega

/-- Full-dimensional inner and outer Euclidean balls for `K_{H, M}` (`main.tex:415–450`):
for `n ≥ 2`, `M ≥ ⌈λ_H⌉₊`, and continuous optimum `q̄`, letting `d = |E(H)| = 2n - 3`,
`γ = M + 1/2 - λ_H ≥ 1/2`, `q⁰ = q̄ + (γ / (4d)) 1`, and `ρ = γ / (4d) > 0`, we have
`B₂(q⁰, ρ) ⊆ K_{H, M} ⊆ B₂(q⁰, 2M + 1)`. -/
theorem thresholdBody_inner_outer_balls {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) {M : ℕ} (hM : ⌈lambda P H⌉₊ ≤ M)
    {qbar : H.edgeFinset → ℝ} (hqbar : qbar ∈ countBody P H) (hsum : ∑ e, qbar e = lambda P H) :
    let d : ℝ := (H.edgeFinset.card : ℝ)
    let γ : ℝ := (M : ℝ) + 1 / 2 - lambda P H
    let ρ : ℝ := γ / (4 * d)
    let q0 : H.edgeFinset → ℝ := fun e ↦ qbar e + ρ
    1 / 2 ≤ γ ∧ 0 < ρ ∧
      euclidBall q0 ρ ⊆ thresholdBody P H M ∧
      thresholdBody P H M ⊆ euclidBall q0 (2 * (M : ℝ) + 1) := by
  intro d γ ρ q0
  have hd_nat : H.edgeFinset.card = 2 * n - 3 := H.card_edgeFinset hn
  have hd_ge1 : (1 : ℝ) ≤ d := by
    have h1 : 1 ≤ H.edgeFinset.card := by omega
    dsimp only [d]; exact_mod_cast h1
  have hd_pos : 0 < d := by linarith
  have hlam_le_M : lambda P H ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hM)
  have hγ : 1 / 2 ≤ γ := by dsimp only [γ]; linarith
  have hρ_pos : 0 < ρ := div_pos (by linarith) (by positivity)
  have hq0_sum : ∑ e, q0 e = lambda P H + γ / 4 := by
    simp only [q0, Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, ρ]
    field_simp [hd_pos.ne']
    ring
  refine ⟨hγ, hρ_pos, ?_, ?_⟩
  · intro q hq
    rw [mem_euclidBall_iff] at hq
    have hge_qbar : ∀ e, qbar e ≤ q e := fun e ↦ by
      have habs : |q e - q0 e| ≤ ρ := (abs_apply_le_euclidNorm (q - q0) e).trans hq
      rw [abs_le] at habs
      dsimp only [q0] at habs
      linarith
    refine ⟨countBody_upward_closed P H hqbar hge_qbar, ?_⟩
    have hdiff_sum : ∑ e, (q e - q0 e) ≤ Real.sqrt d * ρ := by
      calc ∑ e, (q e - q0 e)
          ≤ ∑ e, |q e - q0 e| := Finset.sum_le_sum fun e _ ↦ le_abs_self _
        _ ≤ Real.sqrt (Fintype.card H.edgeFinset) * euclidNorm (q - q0) :=
            sum_abs_le_sqrt_card_mul_euclidNorm (q - q0)
        _ = Real.sqrt d * euclidNorm (q - q0) := by simp [d]
        _ ≤ Real.sqrt d * ρ := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)
    have hsqrt_le : Real.sqrt d ≤ d := by
      have h1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd_ge1
      nlinarith [Real.sq_sqrt hd_pos.le]
    have hsum_le : ∑ e, q e ≤ lambda P H + γ / 4 + Real.sqrt d * ρ := by
      have h1 : ∑ e, q e = ∑ e, q0 e + ∑ e, (q e - q0 e) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by ring
      linarith
    have hterm : Real.sqrt d * ρ ≤ γ / 4 := by
      dsimp only [ρ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    dsimp only [γ] at hsum_le hterm hγ
    linarith
  · intro q hq
    rw [mem_euclidBall_iff]
    have hq_nn := ((mem_countBody_iff P H).mp hq.1).1
    have hq_norm : euclidNorm q ≤ (M : ℝ) + 1 / 2 := by
      calc euclidNorm q ≤ ∑ e, |q e| := euclidNorm_le_sum_abs q
        _ = ∑ e, q e := Finset.sum_congr rfl fun e _ ↦ abs_of_nonneg (hq_nn e)
        _ ≤ (M : ℝ) + 1 / 2 := hq.2
    have hq0_nn : ∀ e, 0 ≤ q0 e := fun e ↦
      add_nonneg (((mem_countBody_iff P H).mp hqbar).1 e) hρ_pos.le
    have hq0_norm : euclidNorm q0 ≤ (M : ℝ) + 1 / 2 := by
      calc euclidNorm q0 ≤ ∑ e, |q0 e| := euclidNorm_le_sum_abs q0
        _ = ∑ e, q0 e := Finset.sum_congr rfl fun e _ ↦ abs_of_nonneg (hq0_nn e)
        _ = lambda P H + γ / 4 := hq0_sum
        _ ≤ (M : ℝ) + 1 / 2 := by dsimp only [γ]; linarith
    have htri := euclidNorm_sub_le q 0 q0
    simp only [sub_zero, zero_sub, euclidNorm_neg] at htri
    linarith

/-- Witness rounding for Lemma 13 (`lemlenstrathreshold`, `main.tex:494–499`): given an integer
vector `q ∈ K_{H, M} ∩ ℤ^E` with branch-coordinate witness `x ∈ B(P)^{S(H)}`, setting
`q*_e = ⌈‖X_u(x) - X_v(x)‖_p / R⌉₊` yields a feasible integer count vector with `q* ≤ q`
coordinatewise and `1ᵀ q* ≤ M`. -/
theorem thresholdBody_witness_rounding {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (M : ℕ) (q : H.edgeFinset → ℤ) (hq : (fun e ↦ (q e : ℝ)) ∈ thresholdBody P H M)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) (hx : ∀ s, x s ∈ P.boundingBox)
    (hbd : ∀ e : H.edgeFinset, FullSteinerTopology.edgeLength P x e.val ≤ P.R * (q e : ℝ)) :
    let qStar : H.edgeFinset → ℕ := fun e ↦ FullSteinerTopology.edgeSegCount P x e.val
    (fun e ↦ (qStar e : ℝ)) ∈ countBody P H ∧
      (∀ e, (qStar e : ℤ) ≤ q e) ∧
      (∑ e, qStar e) ≤ M := by
  intro qStar
  have hnn : ∀ e, 0 ≤ q e := fun e ↦ by
    have : (0 : ℝ) ≤ (q e : ℝ) := ((mem_countBody_iff P H).mp hq.1).1 e
    exact_mod_cast this
  have hle_e : ∀ e, (qStar e : ℤ) ≤ q e := fun e ↦ by
    have h1 : (qStar e : ℕ) ≤ (q e).toNat := by
      simp only [qStar, FullSteinerTopology.edgeSegCount_eq]
      refine Nat.ceil_le.mpr ((div_le_iff₀ P.R_pos).mpr ?_)
      have hcast : ((q e).toNat : ℝ) = (q e : ℝ) := by
        have : ((q e).toNat : ℤ) = q e := Int.toNat_of_nonneg (hnn e)
        exact_mod_cast this
      rw [hcast]
      linarith [hbd e]
    have h2 : ((q e).toNat : ℤ) = q e := Int.toNat_of_nonneg (hnn e)
    omega
  refine ⟨?_, hle_e, ?_⟩
  · rw [mem_countBody_iff]
    refine ⟨fun _ ↦ Nat.cast_nonneg _, x, hx, fun e ↦ ?_⟩
    simp only [qStar, FullSteinerTopology.edgeSegCount_eq]
    have hceil := Nat.le_ceil (FullSteinerTopology.edgeLength P x e.val / P.R)
    linarith [(div_le_iff₀ P.R_pos).mp hceil]
  · have hsum_le : ((∑ e, qStar e : ℕ) : ℝ) ≤ (M : ℝ) + 1 / 2 := by
      calc ((∑ e, qStar e : ℕ) : ℝ)
          = ∑ e, ((qStar e : ℤ) : ℝ) := by simp
        _ ≤ ∑ e, (q e : ℝ) := Finset.sum_le_sum fun e _ ↦ by exact_mod_cast hle_e e
        _ ≤ (M : ℝ) + 1 / 2 := hq.2
    have hlt : ((∑ e, qStar e : ℕ) : ℝ) < ((M + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have hnat : ∑ e, qStar e < M + 1 := by exact_mod_cast hlt
    omega

end Papers.arxiv_2608_00795
