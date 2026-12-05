module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions, Macroscopic Blocks, and Dominant Breakpoint Uniqueness

Core definitions for pathwise quasi-maximum-likelihood (QML) breakpoint estimation under standard
Lean axioms, following Section 2 and Subsection 4.1 of Hubeyb Gurdogan and Georg Menz, *A Sharp
Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation* (`arXiv:2609.12271`).

## Main declarations

- `IsStraddlingWindow`, `linearSignal`, `signalRange`, `mul_transpose_mulVec`,
  `starProjection_signalRange_eq`, `compressedMoment_ne_iff_sub_ne_zero`,
  `compressedMoment_eq_iff_sub_eq_zero`, `empSecondMoment_linearSignal`
- `macroBlock`, `empSecondMoment`, `sampleSecondMoment_union`, `sampleSecondMoment_union_right`,
  `spectralNorm_sampleSecondMoment_sub_union_le`, `spectralNorm_sampleSecondMoment_union_sub_left`,
  `empSecondMoment_union`, `empSecondMoment_union_right`
- `InLeftRegime`, `InRightRegime`, `IsBreakAnchored`, `IsRegimeCut`, `SameRegimePairs`,
  `CrossRegimePairs`, `spectralCeiling`, `spectralFloor`, `withinSeparation`,
  `betweenSeparation`, `IsDominantBreakpoint`, `unique_dominantBreakpoint`
- `qmlObj`, `fullGrid`, `trimmedGrid`, `exists_isMinOn_qmlObj_fullGrid`,
  `exists_isMinOn_qmlObj_trimmedGrid`, `popLeftTarget`, `popRightTarget`, `popQmlObj`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`ass:generating_data`, `def:signal_separation_space`, `rem:data_driven_signal_space`,
`def_singal_and_noise`, `def:pathwise_breakpoint`, `lem:unique_breakpoint`,
`def:qml_objective_function`, `def:population_targets`, `lem:block_additivity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_12271

/-! ### 1. Straddling Window & Signal Separation Space -/

/-- Observed sample `x n t` extracted from a latent two-sided sequence `z` by straddling the origin
at sample fraction `θ`. -/
def IsStraddlingWindow (p : ℕ) (θ : ℝ) (z : ℤ → Fin p → ℝ)
    (x : ∀ n : ℕ, Fin n → Fin p → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n), x n t = z (((t : ℕ) : ℤ) + 1 - (Nat.floor (θ * (n : ℝ)) : ℤ))

theorem isStraddlingWindow_def (p : ℕ) (θ : ℝ) (z : ℤ → Fin p → ℝ)
    (x : ∀ n : ℕ, Fin n → Fin p → ℝ) : IsStraddlingWindow p θ z x ↔
      ∀ (n : ℕ) (t : Fin n), x n t = z (((t : ℕ) : ℤ) + 1 - (Nat.floor (θ * (n : ℝ)) : ℤ)) :=
  Iff.rfl

theorem isStraddlingWindow_apply {p : ℕ} {θ : ℝ} {z : ℤ → Fin p → ℝ}
    {x : ∀ n : ℕ, Fin n → Fin p → ℝ} (hx : IsStraddlingWindow p θ z x) (n : ℕ) (t : Fin n) :
    x n t = z (((t : ℕ) : ℤ) + 1 - (Nat.floor (θ * (n : ℝ)) : ℤ)) := hx n t

/-- Pre-break sample indices under `IsStraddlingWindow` come from nonpositive latent indices. -/
theorem isStraddlingWindow_eq_of_lt {p : ℕ} {θ : ℝ} {z : ℤ → Fin p → ℝ}
    {x : ∀ n : ℕ, Fin n → Fin p → ℝ} (hx : IsStraddlingWindow p θ z x) {n : ℕ} {t : Fin n}
    (ht : (t : ℕ) < Nat.floor (θ * (n : ℝ))) : ∃ s ≤ (0 : ℤ), x n t = z s :=
  ⟨_, by omega, hx n t⟩

/-- Post-break sample indices under `IsStraddlingWindow` come from positive latent indices. -/
theorem isStraddlingWindow_eq_of_ge {p : ℕ} {θ : ℝ} {z : ℤ → Fin p → ℝ}
    {x : ∀ n : ℕ, Fin n → Fin p → ℝ} (hx : IsStraddlingWindow p θ z x) {n : ℕ} {t : Fin n}
    (ht : Nat.floor (θ * (n : ℝ)) ≤ (t : ℕ)) : ∃ s ≥ (1 : ℤ), x n t = z s :=
  ⟨_, by omega, hx n t⟩

/-- Linear signal coordinate series `y t = Uᵀ *ᵥ x t`. -/
def linearSignal {p q n : ℕ} (U : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin n → Fin p → ℝ) (t : Fin n) : Fin q → ℝ := Uᵀ *ᵥ x t

theorem linearSignal_def {p q n : ℕ} (U : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin n → Fin p → ℝ) (t : Fin n) : linearSignal U x t = Uᵀ *ᵥ x t := by rfl

@[simp, grind =] theorem linearSignal_apply {p q n : ℕ} (U : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin n → Fin p → ℝ) (t : Fin n) : linearSignal U x t = Uᵀ *ᵥ x t := by rfl

/-- The identity matrix yields the full observation series `y t = x t` as signal series. -/
theorem linearSignal_id {p n : ℕ} (x : Fin n → Fin p → ℝ) (t : Fin n) :
    linearSignal (1 : Matrix (Fin p) (Fin p) ℝ) x t = x t := by simp

/-- Signal separation subspace `LinearMap.range U.toEuclideanLin ⊆ EuclideanSpace ℝ (Fin p)`. -/
def signalRange {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p)) := LinearMap.range U.toEuclideanLin

theorem signalRange_def {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) :
    signalRange U = LinearMap.range U.toEuclideanLin := by rfl

@[simp, grind =] theorem mem_signalRange_iff {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    v ∈ signalRange U ↔ ∃ w : EuclideanSpace ℝ (Fin q), U.toEuclideanLin w = v := Iff.rfl

/-- Associativity of `(U * Uᵀ) *ᵥ v = U *ᵥ (Uᵀ *ᵥ v)`. -/
theorem mul_transpose_mulVec {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) (v : Fin p → ℝ) :
    (U * Uᵀ) *ᵥ v = U *ᵥ (Uᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec]

/-- For orthonormal columns, projecting onto `signalRange U` and taking `Uᵀ` coordinates agrees
with `Uᵀ *ᵥ v`. -/
theorem transpose_mulVec_proj_eq {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (v : Fin p → ℝ) : Uᵀ *ᵥ ((U * Uᵀ) *ᵥ v) = Uᵀ *ᵥ v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]

/-- Orthogonal projection onto `signalRange U` has coordinate vector `Uᵀ *ᵥ v.ofLp` in basis `U`. -/
theorem starProjection_signalRange_eq {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (v : EuclideanSpace ℝ (Fin p)) :
    (signalRange U).starProjection v = WithLp.toLp 2 (U *ᵥ (Uᵀ *ᵥ v.ofLp)) := by
  rw [signalRange_def, ← hU.toEuclideanLin_mul_transpose_eq_starProjection]
  ext i; simp [Matrix.mulVec_mulVec]

/-- Two regime second moments have distinct compressions along `U` if and only if
`Uᵀ * (Σ₁ - Σ₂) * U ≠ 0`. -/
theorem compressedMoment_ne_iff_sub_ne_zero {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ)
    (Sigma₁ Sigma₂ : Matrix (Fin p) (Fin p) ℝ) :
    Uᵀ * Sigma₁ * U ≠ Uᵀ * Sigma₂ * U ↔ Uᵀ * (Sigma₁ - Sigma₂) * U ≠ 0 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_ne_zero]

/-- Two regime second moments have identical compressions along `U` if and only if
`Uᵀ * (Σ₁ - Σ₂) * U = 0`. -/
theorem compressedMoment_eq_iff_sub_eq_zero {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ)
    (Sigma₁ Sigma₂ : Matrix (Fin p) (Fin p) ℝ) :
    Uᵀ * Sigma₁ * U = Uᵀ * Sigma₂ * U ↔ Uᵀ * (Sigma₁ - Sigma₂) * U = 0 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero]

/-- Congruence of `TauCeti.sampleSecondMoment` under linear coordinate extraction `v ↦ Uᵀ *ᵥ v`. -/
theorem sampleSecondMoment_transpose_mulVec {ι : Type*} [Fintype ι] {p q : ℕ}
    (U : Matrix (Fin p) (Fin q) ℝ) (v : ι → Fin p → ℝ) :
    TauCeti.sampleSecondMoment (fun i ↦ Uᵀ *ᵥ v i) = Uᵀ * TauCeti.sampleSecondMoment v * U := by
  have h1 : ∀ w : Fin p → ℝ,
      Matrix.vecMulVec (Uᵀ *ᵥ w) (Uᵀ *ᵥ w) = Uᵀ * Matrix.vecMulVec w w * U := fun w ↦ by
    ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum, star_trivial, h1]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]

/-! ### 2. Macroscopic Blocks, Empirical Moments, and Block Additivity -/

/-- Macroscopic index block `{t : Fin n | ⌊a * n⌋ ≤ t < ⌊b * n⌋}` corresponding to
`{⌊a n⌋ + 1, ..., ⌊b n⌋}` in 1-based time indexing. -/
def macroBlock (n : ℕ) (a b : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun t : Fin n ↦
    Nat.floor (a * (n : ℝ)) ≤ (t : ℕ) ∧ (t : ℕ) < Nat.floor (b * (n : ℝ))

theorem macroBlock_def (n : ℕ) (a b : ℝ) : macroBlock n a b = Finset.univ.filter fun t : Fin n ↦
    Nat.floor (a * (n : ℝ)) ≤ (t : ℕ) ∧ (t : ℕ) < Nat.floor (b * (n : ℝ)) := by rfl

@[simp, grind =] theorem mem_macroBlock_iff (n : ℕ) (a b : ℝ) (t : Fin n) :
    t ∈ macroBlock n a b ↔
      Nat.floor (a * (n : ℝ)) ≤ (t : ℕ) ∧ (t : ℕ) < Nat.floor (b * (n : ℝ)) := by
  simp [macroBlock_def]

@[simp] theorem macroBlock_0_1 (n : ℕ) : macroBlock n 0 1 = Finset.univ := by ext t; simp [t.2]

/-- Cardinality of `macroBlock n a b` when `b ≤ 1`. -/
theorem card_macroBlock {n : ℕ} {a b : ℝ} (hb : b ≤ 1) :
    (macroBlock n a b).card = Nat.floor (b * (n : ℝ)) - Nat.floor (a * (n : ℝ)) := by
  have hbn : Nat.floor (b * (n : ℝ)) ≤ n := (Nat.floor_mono (by
    simpa only [one_mul] using mul_le_of_le_one_left (Nat.cast_nonneg n) hb)).trans_eq
    (Nat.floor_natCast n)
  let e : {t : Fin n // t ∈ macroBlock n a b} ≃
      {k : ℕ // k ∈ Finset.Ico (Nat.floor (a * (n : ℝ))) (Nat.floor (b * (n : ℝ)))} :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨t.1, Finset.mem_Ico.mpr ((mem_macroBlock_iff n a b t).mp ht)⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2.trans_le hbn⟩,
        (mem_macroBlock_iff n a b _).mpr (Finset.mem_Ico.mp hk)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Nat.card_Ico]

/-- Ordered macroscopic blocks `macroBlock n a b` and `macroBlock n c d` with `b ≤ c` are
disjoint. -/
theorem macroBlock_disjoint (n : ℕ) {a b c d : ℝ} (hbc : b ≤ c) :
    Disjoint (macroBlock n a b) (macroBlock n c d) := by
  rw [Finset.disjoint_left]; intro t ht₁ ht₂
  have h1 := ((mem_macroBlock_iff n a b t).mp ht₁).2
  have h2 := ((mem_macroBlock_iff n c d t).mp ht₂).1
  have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg n)); omega

/-- Adjacent macroscopic blocks `macroBlock n a b` and `macroBlock n b c` partition
`macroBlock n a c`. -/
theorem macroBlock_union (n : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    macroBlock n a b ∪ macroBlock n b c = macroBlock n a c := by
  ext t; simp only [Finset.mem_union, mem_macroBlock_iff]
  have h1 := Nat.floor_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))
  have h2 := Nat.floor_mono (mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg n)); omega

/-- For `0 ≤ a < b ≤ 1`, `macroBlock n a b` is nonempty for all sufficiently large `n`. -/
theorem macroBlock_nonempty_eventually {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop, (macroBlock n a b).Nonempty := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (b - a))
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdiff : 1 < (b - a) * (n : ℝ) :=
    (div_lt_iff₀' (sub_pos.mpr hab)).mp (hN.trans ((Nat.cast_lt (α := ℝ)).mpr (by omega : N < n)))
  have hfl : Nat.floor (a * (n : ℝ)) < Nat.floor (b * (n : ℝ)) := by
    by_contra! hle
    have h1 := (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_nonneg ha hn_pos.le))
    linarith [Nat.lt_floor_add_one (b * (n : ℝ))]
  have hlt_n := hfl.trans_le <| (Nat.floor_mono (by
    simpa only [one_mul] using mul_le_of_le_one_left hn_pos.le hb)).trans_eq (Nat.floor_natCast n)
  exact ⟨⟨Nat.floor (a * (n : ℝ)), hlt_n⟩, (mem_macroBlock_iff n a b _).mpr ⟨le_rfl, hfl⟩⟩

/-- Scaled floor fraction `⌊a * n⌋ / n` converges to `a` for `0 ≤ a`. -/
theorem tendsto_floor_mul_div {a : ℝ} (ha : 0 ≤ a) : Filter.Tendsto
    (fun n : ℕ ↦ (Nat.floor (a * (n : ℝ)) : ℝ) / (n : ℝ)) Filter.atTop (nhds a) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_; obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hinv : (n : ℝ)⁻¹ < ε :=
    inv_lt_of_inv_lt₀ hε (hN.trans ((Nat.cast_lt (α := ℝ)).mpr (by omega : N < n)))
  have h1 := Nat.floor_le (mul_nonneg ha hn_pos.le); have h2 := Nat.lt_floor_add_one (a * (n : ℝ))
  rw [Real.dist_eq, abs_lt]; constructor
  · have h3 := div_lt_div_of_pos_right
      (by linarith : a * (n : ℝ) - 1 < Nat.floor (a * (n : ℝ))) hn_pos
    have h4 : (a * (n : ℝ) - 1) / (n : ℝ) = a - (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    linarith
  · have h3 := div_le_div_of_nonneg_right h1 hn_pos.le
    rw [mul_div_cancel_right₀ _ hn_pos.ne'] at h3; linarith

/-- Asymptotic relative length `|macroBlock n a b| / n → b - a` for `0 ≤ a ≤ b ≤ 1`. -/
theorem tendsto_card_macroBlock_div {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n a b).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (b - a)) := by
  have hsub : ∀ n : ℕ, ((macroBlock n a b).card : ℝ) / (n : ℝ) =
      (Nat.floor (b * (n : ℝ)) : ℝ) / (n : ℝ) -
        (Nat.floor (a * (n : ℝ)) : ℝ) / (n : ℝ) := fun n ↦ by
    rw [card_macroBlock hb, Nat.cast_sub (Nat.floor_mono
      (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))), sub_div]
  simp_rw [hsub]; exact (tendsto_floor_mul_div (ha.trans hab)).sub (tendsto_floor_mul_div ha)

/-- Explicit sum representation of `TauCeti.sampleSecondMoment` over a finite set `S`. -/
theorem sampleSecondMoment_finset_eq {α : Type*} {q : ℕ} (z : α → Fin q → ℝ) (S : Finset α) :
    TauCeti.sampleSecondMoment (fun t : S ↦ z t.1) =
      (S.card : ℝ)⁻¹ • ∑ t ∈ S, Matrix.vecMulVec (z t) (z t) := by
  rw [TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_coe]
  simp only [star_trivial]
  exact congrArg ((S.card : ℝ)⁻¹ • ·)
    (Finset.sum_coe_sort S (fun t ↦ Matrix.vecMulVec (z t) (z t)))

/-- Equality of finite index sets induces equality of `TauCeti.sampleSecondMoment`. -/
theorem sampleSecondMoment_finset_congr {α : Type*} {q : ℕ} (z : α → Fin q → ℝ)
    {S T : Finset α} (h : S = T) :
    TauCeti.sampleSecondMoment (fun t : S ↦ z t.1) =
      TauCeti.sampleSecondMoment (fun t : T ↦ z t.1) := by subst h; rfl

/-- Block additivity of empirical second moments on disjoint nonempty index sets `I` and `J`. -/
theorem sampleSecondMoment_union {α : Type*} [DecidableEq α] {q : ℕ} (z : α → Fin q → ℝ)
    {I J : Finset α} (hdisj : Disjoint I J) (hI : I.Nonempty) (hJ : J.Nonempty) :
    TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ z t.1) =
      ((I.card : ℝ) / ((I.card : ℝ) + J.card)) • TauCeti.sampleSecondMoment (fun t : I ↦ z t.1) +
        ((J.card : ℝ) / ((I.card : ℝ) + J.card)) •
          TauCeti.sampleSecondMoment (fun t : J ↦ z t.1) := by
  have hI_pos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hJ_pos : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hsum : ∀ {S : Finset α}, (0 : ℝ) < S.card → ∑ t ∈ S, Matrix.vecMulVec (z t) (z t) =
      (S.card : ℝ) • TauCeti.sampleSecondMoment (fun t : S ↦ z t.1) := fun {S} hS ↦ by
    rw [sampleSecondMoment_finset_eq, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
  rw [sampleSecondMoment_finset_eq, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
    Finset.sum_union hdisj, hsum hI_pos, hsum hJ_pos, smul_add, smul_smul, smul_smul,
    inv_mul_eq_div, inv_mul_eq_div]

/-- Solved form of block additivity expressing `Σ̂_J` in terms of `Σ̂_{I ∪ J}` and `Σ̂_I`. -/
theorem sampleSecondMoment_union_right {α : Type*} [DecidableEq α] {q : ℕ} (z : α → Fin q → ℝ)
    {I J : Finset α} (hdisj : Disjoint I J) (hI : I.Nonempty) (hJ : J.Nonempty) :
    TauCeti.sampleSecondMoment (fun t : J ↦ z t.1) =
      (((I.card : ℝ) + J.card) / J.card) •
          TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ z t.1) -
        ((I.card : ℝ) / J.card) • TauCeti.sampleSecondMoment (fun t : I ↦ z t.1) := by
  have hJ_pos : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hIJ_pos : (0 : ℝ) < (I.card : ℝ) + J.card := add_pos (by exact_mod_cast hI.card_pos) hJ_pos
  have hsmul := congrArg ((((I.card : ℝ) + J.card) / J.card) • ·)
    (sampleSecondMoment_union z hdisj hI hJ)
  simp only [smul_add, smul_smul] at hsmul
  rw [show (((I.card : ℝ) + J.card) / J.card) * ((I.card : ℝ) / ((I.card : ℝ) + J.card)) =
      (I.card : ℝ) / J.card by field_simp [hIJ_pos.ne', hJ_pos.ne'],
    show (((I.card : ℝ) + J.card) / J.card) * ((J.card : ℝ) / ((I.card : ℝ) + J.card)) =
      1 by field_simp [hIJ_pos.ne', hJ_pos.ne'], one_smul] at hsmul
  exact eq_sub_of_add_eq' hsmul.symm

/-- Spectral norm bound for `Σ̂_J - Σ̂_{I ∪ J}` on disjoint nonempty sets `I` and `J`. -/
theorem spectralNorm_sampleSecondMoment_sub_union_le {α : Type*} [DecidableEq α] {q : ℕ}
    (z : α → Fin q → ℝ) {I J : Finset α} (hdisj : Disjoint I J) (hI : I.Nonempty)
    (hJ : J.Nonempty) : Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun t : J ↦ z t.1) -
        TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ z t.1)) ≤ ((I.card : ℝ) / J.card) *
      (Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ z t.1)) +
        Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun t : I ↦ z t.1))) := by
  have hJ_pos : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hdiff : TauCeti.sampleSecondMoment (fun t : J ↦ z t.1) -
        TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ z t.1) = ((I.card : ℝ) / J.card) •
      (TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ z t.1) -
        TauCeti.sampleSecondMoment (fun t : I ↦ z t.1)) := by
    rw [sampleSecondMoment_union_right z hdisj hI hJ,
      show (((I.card : ℝ) + J.card) / J.card) = (I.card : ℝ) / J.card + 1 by
        field_simp [hJ_pos.ne'], add_smul, one_smul]; module
  rw [hdiff, Matrix.spectralNorm_smul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hJ_pos.le)]
  exact mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _)
    (div_nonneg (Nat.cast_nonneg _) hJ_pos.le)

/-- Spectral norm bound between `Σ̂_{I ∪ J}` and the left subblock `Σ̂_I`. -/
theorem spectralNorm_sampleSecondMoment_union_sub_left {α : Type*} [DecidableEq α] {q : ℕ}
    (z : α → Fin q → ℝ) {I J : Finset α} (hdisj : Disjoint I J) (hI : I.Nonempty)
    (hJ : J.Nonempty) : Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ z t.1) -
        TauCeti.sampleSecondMoment (fun t : I ↦ z t.1)) ≤ ((J.card : ℝ) / (I ∪ J).card) *
      (Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun t : J ↦ z t.1)) +
        Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun t : I ↦ z t.1))) := by
  have hIJ_pos : (0 : ℝ) < (I.card : ℝ) + J.card :=
    add_pos (by exact_mod_cast hI.card_pos) (by exact_mod_cast hJ.card_pos)
  have hc : (I.card : ℝ) / ((I.card : ℝ) + J.card) - 1 =
      -((J.card : ℝ) / ((I.card : ℝ) + J.card)) := by field_simp [hIJ_pos.ne']; ring
  have hdiff : TauCeti.sampleSecondMoment (fun t : ↥(I ∪ J) ↦ z t.1) -
        TauCeti.sampleSecondMoment (fun t : I ↦ z t.1) = ((J.card : ℝ) / (I ∪ J).card) •
      (TauCeti.sampleSecondMoment (fun t : J ↦ z t.1) -
        TauCeti.sampleSecondMoment (fun t : I ↦ z t.1)) := by
    rw [sampleSecondMoment_union z hdisj hI hJ, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    calc _ = ((I.card : ℝ) / ((I.card : ℝ) + J.card) - 1) •
              TauCeti.sampleSecondMoment (fun t : I ↦ z t.1) + ((J.card : ℝ) /
              ((I.card : ℝ) + J.card)) • TauCeti.sampleSecondMoment (fun t : J ↦ z t.1) := by module
      _ = _ := by rw [hc]; module
  rw [hdiff, Matrix.spectralNorm_smul,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

section EmpMomentSection
variable {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)

/-- Empirical signal second-moment matrix `Σ̂_{a:b}` on `macroBlock n a b`. -/
def empSecondMoment (n : ℕ) (a b : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  TauCeti.sampleSecondMoment (fun t : macroBlock n a b ↦ y n t.1)

theorem empSecondMoment_def (n : ℕ) (a b : ℝ) : empSecondMoment y n a b =
    TauCeti.sampleSecondMoment (fun t : macroBlock n a b ↦ y n t.1) := by rfl

/-- Explicit normalized outer-product sum formula for `empSecondMoment y n a b`. -/
theorem empSecondMoment_eq_inv_card_smul_sum (n : ℕ) (a b : ℝ) : empSecondMoment y n a b =
    ((macroBlock n a b).card : ℝ)⁻¹ • ∑ t ∈ macroBlock n a b, Matrix.vecMulVec (y n t) (y n t) :=
  (empSecondMoment_def y n a b).trans (sampleSecondMoment_finset_eq (y n) (macroBlock n a b))

/-- On `(0, 1)`, `empSecondMoment y n 0 1` coincides with the full-sample second moment. -/
theorem empSecondMoment_0_1_eq_sampleSecondMoment (n : ℕ) :
    empSecondMoment y n 0 1 = TauCeti.sampleSecondMoment (y n) := by
  rw [empSecondMoment_eq_inv_card_smul_sum, TauCeti.sampleSecondMoment_def,
    TauCeti.finiteMean_eq_inv_smul_sum, macroBlock_0_1, Finset.card_univ, Fintype.card_fin]
  simp only [star_trivial]

/-- Every empirical block second-moment matrix is symmetric/Hermitian. -/
theorem isHermitian_empSecondMoment (n : ℕ) (a b : ℝ) : (empSecondMoment y n a b).IsHermitian :=
  TauCeti.isHermitian_sampleSecondMoment _

/-- Every empirical block second-moment matrix is positive semidefinite. -/
theorem posSemidef_empSecondMoment (n : ℕ) (a b : ℝ) : (empSecondMoment y n a b).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment _

/-- With strictly positive ridge `ε > 0`, `empSecondMoment y n a b + ε • 1` is positive definite. -/
theorem empSecondMoment_add_ridge_posDef (n : ℕ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (empSecondMoment y n a b + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_empSecondMoment y n a b) (Matrix.PosDef.one.smul hε)

/-- Congruence of `empSecondMoment` under linear coordinate projection `linearSignal U`. -/
theorem empSecondMoment_linearSignal {p : ℕ} (U : Matrix (Fin p) (Fin q) ℝ)
    (x : ∀ n : ℕ, Fin n → Fin p → ℝ) (n : ℕ) (a b : ℝ) :
    empSecondMoment (fun k ↦ linearSignal U (x k)) n a b = Uᵀ * empSecondMoment x n a b * U := by
  simpa only [empSecondMoment_def, linearSignal_apply] using
    sampleSecondMoment_transpose_mulVec U (fun t : macroBlock n a b ↦ x n t.1)

/-- Convex decomposition of `empSecondMoment y n a c` across adjacent nonempty blocks `(a, b)` and
`(b, c)`. -/
theorem empSecondMoment_union (n : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hL : (macroBlock n a b).Nonempty) (hR : (macroBlock n b c).Nonempty) :
    empSecondMoment y n a c =
      (((macroBlock n a b).card : ℝ) /
          (((macroBlock n a b).card : ℝ) + (macroBlock n b c).card)) •
          empSecondMoment y n a b +
        (((macroBlock n b c).card : ℝ) /
          (((macroBlock n a b).card : ℝ) + (macroBlock n b c).card)) •
          empSecondMoment y n b c := by
  simp only [empSecondMoment_def,
    ← sampleSecondMoment_finset_congr (y n) (macroBlock_union n hab hbc)]
  exact sampleSecondMoment_union (y n) (macroBlock_disjoint n le_rfl) hL hR

/-- Solved block identity expressing `empSecondMoment y n b c` from `(a, c)` and `(a, b)`. -/
theorem empSecondMoment_union_right (n : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hL : (macroBlock n a b).Nonempty) (hR : (macroBlock n b c).Nonempty) :
    empSecondMoment y n b c =
      ((((macroBlock n a b).card : ℝ) + (macroBlock n b c).card) / (macroBlock n b c).card) •
          empSecondMoment y n a c -
        (((macroBlock n a b).card : ℝ) / (macroBlock n b c).card) •
          empSecondMoment y n a b := by
  simp only [empSecondMoment_def,
    ← sampleSecondMoment_finset_congr (y n) (macroBlock_union n hab hbc)]
  exact sampleSecondMoment_union_right (y n) (macroBlock_disjoint n le_rfl) hL hR

end EmpMomentSection

/-! ### 3. Regime Families, Separation Quantities, and Dominant Breakpoint Uniqueness -/

/-- Predicate that macroscopic interval `(a, b)` lies inside the left regime `[0, θ]`. -/
def InLeftRegime (θ a b : ℝ) : Prop := 0 ≤ a ∧ a < b ∧ b ≤ θ

/-- Predicate that macroscopic interval `(a, b)` lies inside the right regime `[θ, 1]`. -/
def InRightRegime (θ a b : ℝ) : Prop := θ ≤ a ∧ a < b ∧ b ≤ 1

/-- Break-anchored macroscopic interval family `I_θ^br`. -/
def IsBreakAnchored (θ a b : ℝ) : Prop :=
  (0 ≤ a ∧ a < θ ∧ b = θ) ∨ (a = θ ∧ θ < b ∧ b ≤ 1)

/-- Regime-cut macroscopic interval family `I_θ^cut`. -/
def IsRegimeCut (θ a b : ℝ) : Prop :=
  IsBreakAnchored θ a b ∨ (a = 0 ∧ 0 < b ∧ b < θ) ∨ (θ < a ∧ a < 1 ∧ b = 1)

/-- Predicate that `(a₁, b₁)` and `(a₂, b₂)` lie in the same regime relative to `θ`. -/
def SameRegimePairs (θ a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  (InLeftRegime θ a₁ b₁ ∧ InLeftRegime θ a₂ b₂) ∨
    (InRightRegime θ a₁ b₁ ∧ InRightRegime θ a₂ b₂)

/-- Predicate that `(a₁, b₁)` lies in `[0, θ]` and `(a₂, b₂)` lies in `[θ, 1]`. -/
def CrossRegimePairs (θ a₁ b₁ a₂ b₂ : ℝ) : Prop :=
  InLeftRegime θ a₁ b₁ ∧ InRightRegime θ a₂ b₂

theorem inLeftRegime_def (θ a b : ℝ) : InLeftRegime θ a b ↔ 0 ≤ a ∧ a < b ∧ b ≤ θ := Iff.rfl
theorem inRightRegime_def (θ a b : ℝ) : InRightRegime θ a b ↔ θ ≤ a ∧ a < b ∧ b ≤ 1 := Iff.rfl
theorem isBreakAnchored_def (θ a b : ℝ) :
    IsBreakAnchored θ a b ↔ (0 ≤ a ∧ a < θ ∧ b = θ) ∨ (a = θ ∧ θ < b ∧ b ≤ 1) := Iff.rfl
theorem isRegimeCut_def (θ a b : ℝ) : IsRegimeCut θ a b ↔
    IsBreakAnchored θ a b ∨ (a = 0 ∧ 0 < b ∧ b < θ) ∨ (θ < a ∧ a < 1 ∧ b = 1) := Iff.rfl
theorem sameRegimePairs_def (θ a₁ b₁ a₂ b₂ : ℝ) : SameRegimePairs θ a₁ b₁ a₂ b₂ ↔
    (InLeftRegime θ a₁ b₁ ∧ InLeftRegime θ a₂ b₂) ∨
      (InRightRegime θ a₁ b₁ ∧ InRightRegime θ a₂ b₂) := Iff.rfl
theorem crossRegimePairs_def (θ a₁ b₁ a₂ b₂ : ℝ) :
    CrossRegimePairs θ a₁ b₁ a₂ b₂ ↔ InLeftRegime θ a₁ b₁ ∧ InRightRegime θ a₂ b₂ := Iff.rfl

@[simp, grind =] theorem inLeftRegime_iff {θ a b : ℝ} :
    InLeftRegime θ a b ↔ 0 ≤ a ∧ a < b ∧ b ≤ θ := Iff.rfl
@[simp, grind =] theorem inRightRegime_iff {θ a b : ℝ} :
    InRightRegime θ a b ↔ θ ≤ a ∧ a < b ∧ b ≤ 1 := Iff.rfl
@[simp, grind =] theorem isBreakAnchored_iff {θ a b : ℝ} :
    IsBreakAnchored θ a b ↔ (0 ≤ a ∧ a < θ ∧ b = θ) ∨ (a = θ ∧ θ < b ∧ b ≤ 1) := Iff.rfl
@[simp, grind =] theorem isRegimeCut_iff {θ a b : ℝ} : IsRegimeCut θ a b ↔
    IsBreakAnchored θ a b ∨ (a = 0 ∧ 0 < b ∧ b < θ) ∨ (θ < a ∧ a < 1 ∧ b = 1) := Iff.rfl
@[simp, grind =] theorem sameRegimePairs_iff {θ a₁ b₁ a₂ b₂ : ℝ} :
    SameRegimePairs θ a₁ b₁ a₂ b₂ ↔ (InLeftRegime θ a₁ b₁ ∧ InLeftRegime θ a₂ b₂) ∨
      (InRightRegime θ a₁ b₁ ∧ InRightRegime θ a₂ b₂) := Iff.rfl
@[simp, grind =] theorem crossRegimePairs_iff {θ a₁ b₁ a₂ b₂ : ℝ} :
    CrossRegimePairs θ a₁ b₁ a₂ b₂ ↔ InLeftRegime θ a₁ b₁ ∧ InRightRegime θ a₂ b₂ := Iff.rfl

/-- Every index in a left-regime macroscopic block satisfies `(t : ℕ) < ⌊θ * n⌋`. -/
theorem lt_floor_of_mem_macroBlock_of_inLeftRegime {θ a b : ℝ} (h : InLeftRegime θ a b)
    {n : ℕ} {t : Fin n} (ht : t ∈ macroBlock n a b) : (t : ℕ) < Nat.floor (θ * (n : ℝ)) :=
  ((mem_macroBlock_iff n a b t).mp ht).2.trans_le
    (Nat.floor_mono (mul_le_mul_of_nonneg_right h.2.2 (Nat.cast_nonneg n)))

/-- Every index in a right-regime macroscopic block satisfies `⌊θ * n⌋ ≤ (t : ℕ)`. -/
theorem floor_le_of_mem_macroBlock_of_inRightRegime {θ a b : ℝ} (h : InRightRegime θ a b)
    {n : ℕ} {t : Fin n} (ht : t ∈ macroBlock n a b) : Nat.floor (θ * (n : ℝ)) ≤ (t : ℕ) :=
  (Nat.floor_mono (mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg n))).trans
    ((mem_macroBlock_iff n a b t).mp ht).1

theorem isBreakAnchored_zero_left {θ : ℝ} (hθ : 0 < θ) : IsBreakAnchored θ 0 θ :=
  Or.inl ⟨le_rfl, hθ, rfl⟩
theorem isBreakAnchored_right_one {θ : ℝ} (hθ : θ < 1) : IsBreakAnchored θ θ 1 :=
  Or.inr ⟨rfl, hθ, le_rfl⟩
theorem IsBreakAnchored.isRegimeCut {θ a b : ℝ} (h : IsBreakAnchored θ a b) :
    IsRegimeCut θ a b := Or.inl h
theorem IsBreakAnchored.inLeft_or_inRight {θ a b : ℝ} (h : IsBreakAnchored θ a b) :
    InLeftRegime θ a b ∨ InRightRegime θ a b := by
  rcases h with ⟨ha, haθ, rfl⟩ | ⟨rfl, hθb, hb⟩
  · exact Or.inl ⟨ha, haθ, le_rfl⟩
  · exact Or.inr ⟨le_rfl, hθb, hb⟩
theorem IsRegimeCut.inLeft_or_inRight {θ a b : ℝ} (h : IsRegimeCut θ a b) :
    InLeftRegime θ a b ∨ InRightRegime θ a b := by
  rcases h with hbr | ⟨rfl, hb0, hbθ⟩ | ⟨hθa, ha1, rfl⟩
  · exact hbr.inLeft_or_inRight
  · exact Or.inl ⟨le_rfl, hb0, hbθ.le⟩
  · exact Or.inr ⟨hθa.le, ha1, le_rfl⟩
theorem sameRegimePairs_self_left {θ : ℝ} (hθ : 0 < θ) : SameRegimePairs θ 0 θ 0 θ :=
  Or.inl ⟨⟨le_rfl, hθ, le_rfl⟩, ⟨le_rfl, hθ, le_rfl⟩⟩
theorem crossRegimePairs_endpoints {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    CrossRegimePairs θ 0 θ θ 1 := ⟨⟨le_rfl, hθ.1, le_rfl⟩, ⟨le_rfl, hθ.2, le_rfl⟩⟩

section SeparationSection
variable {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)

/-- Break-anchored asymptotic spectral ceiling `M` in `EReal`. -/
def spectralCeiling (θ : ℝ) : EReal := sSup {r : EReal | ∃ a b : ℝ, IsBreakAnchored θ a b ∧
    r = Filter.limsup (fun n ↦ (Matrix.spectralNorm (empSecondMoment y n a b) : EReal))
      Filter.atTop}

/-- Regime-cut asymptotic minimum-eigenvalue floor `m` in `EReal`. -/
def spectralFloor [NeZero q] (θ : ℝ) : EReal := sInf {r : EReal | ∃ a b : ℝ, IsRegimeCut θ a b ∧
    r = Filter.liminf (fun n ↦ ((isHermitian_empSecondMoment y n a b).minEigenvalue : EReal))
      Filter.atTop}

section FrobeniusSep
open scoped Matrix.Norms.Frobenius

/-- Asymptotic within-regime Frobenius fluctuation `Δ_within(θ)` in `EReal`. -/
def withinSeparation (θ : ℝ) : EReal := sSup {r : EReal | ∃ a₁ b₁ a₂ b₂ : ℝ,
    SameRegimePairs θ a₁ b₁ a₂ b₂ ∧ r = Filter.limsup (fun n ↦
      (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop}

/-- Asymptotic between-regime Frobenius contrast `Δ_between(θ)` in `EReal`. -/
def betweenSeparation (θ : ℝ) : EReal := sInf {r : EReal | ∃ a₁ b₁ a₂ b₂ : ℝ,
    CrossRegimePairs θ a₁ b₁ a₂ b₂ ∧ r = Filter.liminf (fun n ↦
      (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop}

theorem withinSeparation_def (θ : ℝ) : withinSeparation y θ = sSup {r : EReal |
    ∃ a₁ b₁ a₂ b₂ : ℝ, SameRegimePairs θ a₁ b₁ a₂ b₂ ∧ r = Filter.limsup (fun n ↦
      (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop} := by rfl

theorem betweenSeparation_def (θ : ℝ) : betweenSeparation y θ = sInf {r : EReal |
    ∃ a₁ b₁ a₂ b₂ : ℝ, CrossRegimePairs θ a₁ b₁ a₂ b₂ ∧ r = Filter.liminf (fun n ↦
      (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop} := by rfl

theorem withinSeparation_ge {θ a₁ b₁ a₂ b₂ : ℝ} (h : SameRegimePairs θ a₁ b₁ a₂ b₂) :
    Filter.limsup (fun n ↦ (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal))
      Filter.atTop ≤ withinSeparation y θ := by
  rw [withinSeparation_def]; refine le_sSup ⟨a₁, b₁, a₂, b₂, h, rfl⟩

theorem withinSeparation_le {θ : ℝ} {c : EReal}
    (hc : ∀ a₁ b₁ a₂ b₂ : ℝ, SameRegimePairs θ a₁ b₁ a₂ b₂ → Filter.limsup (fun n ↦
      (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop ≤ c) :
    withinSeparation y θ ≤ c := by
  rw [withinSeparation_def]; exact sSup_le fun _ ⟨a₁, b₁, a₂, b₂, h, heq⟩ ↦ heq ▸ hc a₁ b₁ a₂ b₂ h

theorem betweenSeparation_le {θ a₁ b₁ a₂ b₂ : ℝ} (h : CrossRegimePairs θ a₁ b₁ a₂ b₂) :
    betweenSeparation y θ ≤ Filter.liminf (fun n ↦
      (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop := by
  rw [betweenSeparation_def]; refine sInf_le ⟨a₁, b₁, a₂, b₂, h, rfl⟩

theorem betweenSeparation_ge {θ : ℝ} {c : EReal}
    (hc : ∀ a₁ b₁ a₂ b₂ : ℝ, CrossRegimePairs θ a₁ b₁ a₂ b₂ → c ≤ Filter.liminf (fun n ↦
      (‖empSecondMoment y n a₁ b₁ - empSecondMoment y n a₂ b₂‖ : EReal)) Filter.atTop) :
    c ≤ betweenSeparation y θ := by
  rw [betweenSeparation_def]; exact le_sInf fun _ ⟨a₁, b₁, a₂, b₂, h, heq⟩ ↦ heq ▸ hc a₁ b₁ a₂ b₂ h

end FrobeniusSep

theorem spectralCeiling_def (θ : ℝ) : spectralCeiling y θ = sSup {r : EReal |
    ∃ a b : ℝ, IsBreakAnchored θ a b ∧ r = Filter.limsup (fun n ↦
      (Matrix.spectralNorm (empSecondMoment y n a b) : EReal)) Filter.atTop} := by rfl

theorem spectralCeiling_ge {θ a b : ℝ} (h : IsBreakAnchored θ a b) : Filter.limsup (fun n ↦
      (Matrix.spectralNorm (empSecondMoment y n a b) : EReal)) Filter.atTop ≤
      spectralCeiling y θ := by
  rw [spectralCeiling_def]; refine le_sSup ⟨a, b, h, rfl⟩

theorem spectralCeiling_le {θ : ℝ} {c : EReal} (hc : ∀ a b : ℝ, IsBreakAnchored θ a b →
    Filter.limsup (fun n ↦ (Matrix.spectralNorm (empSecondMoment y n a b) : EReal))
      Filter.atTop ≤ c) : spectralCeiling y θ ≤ c := by
  rw [spectralCeiling_def]; exact sSup_le fun _ ⟨a, b, h, heq⟩ ↦ heq ▸ hc a b h

theorem spectralFloor_def [NeZero q] (θ : ℝ) : spectralFloor y θ = sInf {r : EReal |
    ∃ a b : ℝ, IsRegimeCut θ a b ∧ r = Filter.liminf (fun n ↦
      ((isHermitian_empSecondMoment y n a b).minEigenvalue : EReal)) Filter.atTop} := by rfl

theorem spectralFloor_le [NeZero q] {θ a b : ℝ} (h : IsRegimeCut θ a b) : spectralFloor y θ ≤
    Filter.liminf (fun n ↦ ((isHermitian_empSecondMoment y n a b).minEigenvalue : EReal))
      Filter.atTop := by rw [spectralFloor_def]; refine sInf_le ⟨a, b, h, rfl⟩

theorem spectralFloor_ge [NeZero q] {θ : ℝ} {c : EReal} (hc : ∀ a b : ℝ, IsRegimeCut θ a b →
    c ≤ Filter.liminf (fun n ↦ ((isHermitian_empSecondMoment y n a b).minEigenvalue : EReal))
      Filter.atTop) : c ≤ spectralFloor y θ := by
  rw [spectralFloor_def]; exact le_sInf fun _ ⟨a, b, h, heq⟩ ↦ heq ▸ hc a b h

/-- Nonnegativity of `Filter.liminf` in `EReal` for nonnegative real sequences. -/
theorem liminf_coe_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (0 : EReal) ≤ Filter.liminf (fun n ↦ (f n : EReal)) Filter.atTop :=
  (Filter.liminf_const (0 : EReal) (f := Filter.atTop)).symm.trans_le
    (Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (hf n)))

theorem spectralCeiling_nonneg {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) : 0 ≤ spectralCeiling y θ :=
  (liminf_coe_nonneg fun _ ↦ Matrix.spectralNorm_nonneg _).trans
    (le_trans Filter.liminf_le_limsup (spectralCeiling_ge y (isBreakAnchored_zero_left hθ.1)))

theorem spectralFloor_nonneg [NeZero q] (θ : ℝ) : 0 ≤ spectralFloor y θ :=
  spectralFloor_ge y fun _ _ _ ↦ liminf_coe_nonneg fun n ↦
    (isHermitian_empSecondMoment y n _ _).posSemidef_iff_minEigenvalue_nonneg.mp
      (posSemidef_empSecondMoment y n _ _)

theorem withinSeparation_nonneg {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) : 0 ≤ withinSeparation y θ := by
  open scoped Matrix.Norms.Frobenius in
  exact (liminf_coe_nonneg fun _ ↦ norm_nonneg _).trans
    (le_trans Filter.liminf_le_limsup (withinSeparation_ge y (sameRegimePairs_self_left hθ.1)))

theorem betweenSeparation_nonneg (θ : ℝ) : 0 ≤ betweenSeparation y θ := by
  open scoped Matrix.Norms.Frobenius in
  exact betweenSeparation_ge y fun _ _ _ _ _ ↦ liminf_coe_nonneg fun _ ↦ norm_nonneg _

theorem spectralFloor_le_spectralCeiling [NeZero q] {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    spectralFloor y θ ≤ spectralCeiling y θ := by
  have hle : ∀ n : ℕ, ((isHermitian_empSecondMoment y n 0 θ).minEigenvalue : EReal) ≤
      (Matrix.spectralNorm (empSecondMoment y n 0 θ) : EReal) := fun n ↦ by
    open scoped Matrix.Norms.L2Operator in
    rw [EReal.coe_le_coe_iff, Matrix.spectralNorm_eq_l2OpNorm,
      (posSemidef_empSecondMoment y n 0 θ).l2_opNorm_eq_maxEigenvalue]
    exact (isHermitian_empSecondMoment y n 0 θ).minEigenvalue_le_maxEigenvalue
  exact (spectralFloor_le y (isBreakAnchored_zero_left hθ.1).isRegimeCut).trans <|
    (le_trans Filter.liminf_le_limsup (Filter.limsup_le_limsup
      (Filter.Eventually.of_forall hle))).trans
      (spectralCeiling_ge y (isBreakAnchored_zero_left hθ.1))

theorem spectralFloor_lt_top [NeZero q] {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : spectralCeiling y θ < ⊤) : spectralFloor y θ < ⊤ :=
  lt_of_le_of_lt (spectralFloor_le_spectralCeiling y hθ) hM

/-- A candidate split `θ` is a dominant breakpoint if `Δ_within(θ) < Δ_between(θ)`. -/
def IsDominantBreakpoint (θ : ℝ) : Prop := withinSeparation y θ < betweenSeparation y θ

theorem isDominantBreakpoint_def (θ : ℝ) :
    IsDominantBreakpoint y θ ↔ withinSeparation y θ < betweenSeparation y θ := Iff.rfl

@[simp, grind =] theorem isDominantBreakpoint_iff (θ : ℝ) :
    IsDominantBreakpoint y θ ↔ withinSeparation y θ < betweenSeparation y θ := Iff.rfl

private lemma between_le_within_of_lt {ν₁ ν₂ : ℝ} (h0 : 0 < ν₁) (h12 : ν₁ < ν₂) (h2 : ν₂ < 1) :
    betweenSeparation y ν₁ ≤ withinSeparation y ν₂ ∧
      betweenSeparation y ν₂ ≤ withinSeparation y ν₁ :=
  ⟨(betweenSeparation_le y ⟨⟨le_rfl, h0, le_rfl⟩, ⟨le_rfl, h12, h2.le⟩⟩).trans
    (le_trans Filter.liminf_le_limsup
      (withinSeparation_ge y (Or.inl ⟨⟨le_rfl, h0, h12.le⟩, ⟨h0.le, h12, le_rfl⟩⟩))),
   (betweenSeparation_le y ⟨⟨h0.le, h12, le_rfl⟩, ⟨le_rfl, h2, le_rfl⟩⟩).trans
    (le_trans Filter.liminf_le_limsup
      (withinSeparation_ge y (Or.inr ⟨⟨le_rfl, h12, h2.le⟩, ⟨h12.le, h2, le_rfl⟩⟩)))⟩

/-- A signal time series admits at most one dominant breakpoint in `(0, 1)`. -/
theorem unique_dominantBreakpoint {ν₁ ν₂ : ℝ} (hν₁ : ν₁ ∈ Set.Ioo 0 1) (hν₂ : ν₂ ∈ Set.Ioo 0 1)
    (hd₁ : IsDominantBreakpoint y ν₁) (hd₂ : IsDominantBreakpoint y ν₂) : ν₁ = ν₂ := by
  rcases lt_trichotomy ν₁ ν₂ with hlt | rfl | hgt
  · obtain ⟨hL, hR⟩ := between_le_within_of_lt y hν₁.1 hlt hν₂.2
    exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hd₁ hL) (le_trans hd₂.le hR)) (lt_irrefl _)
  · rfl
  · obtain ⟨hL, hR⟩ := between_le_within_of_lt y hν₂.1 hgt hν₁.2
    exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hd₂ hL) (le_trans hd₁.le hR)) (lt_irrefl _)

end SeparationSection

/-! ### 4. Regularized QML Objective, Candidate Grids, and Population Targets -/

/-- Ridge-regularized QML objective `J_n(ν)` on empirical second-moment blocks. -/
def qmlObj {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ) (ε : ℝ) (n : ℕ) (ν : ℝ) : ℝ :=
  ν * Real.log (empSecondMoment y n 0 ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det +
    (1 - ν) * Real.log (empSecondMoment y n ν 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det

theorem qmlObj_def {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ) (ε : ℝ) (n : ℕ) (ν : ℝ) :
    qmlObj y ε n ν =
      ν * Real.log (empSecondMoment y n 0 ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det +
        (1 - ν) *
          Real.log (empSecondMoment y n ν 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det := by rfl

/-- Untrimmed discrete candidate breakpoint grid `{k / n : 1 ≤ k ≤ n - 1}`. -/
def fullGrid (n : ℕ) : Set ℝ :=
  {ν : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ν = (k : ℝ) / (n : ℝ)}

/-- Trimmed discrete candidate breakpoint grid `fullGrid n ∩ [δ, 1 - δ]`. -/
def trimmedGrid (n : ℕ) (δ : ℝ) : Set ℝ := fullGrid n ∩ Set.Icc δ (1 - δ)

theorem fullGrid_def (n : ℕ) :
    fullGrid n = {ν : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ν = (k : ℝ) / (n : ℝ)} := by rfl

theorem trimmedGrid_def (n : ℕ) (δ : ℝ) :
    trimmedGrid n δ = fullGrid n ∩ Set.Icc δ (1 - δ) := by rfl

/-- Every element of `fullGrid n` lies strictly inside `(0, 1)`. -/
theorem fullGrid_subset_Ioo (n : ℕ) : fullGrid n ⊆ Set.Ioo 0 1 := by
  rintro ν ⟨k, hk1, hk2, rfl⟩
  have hn : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact ⟨div_pos (by exact_mod_cast hk1) hn_pos,
    (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k < n))⟩

/-- Finiteness of `fullGrid n`. -/
theorem fullGrid_finite (n : ℕ) : (fullGrid n).Finite := by
  refine ((Finset.Icc 1 (n - 1)).finite_toSet.image (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))).subset ?_
  rintro ν ⟨k, hk1, hk2, rfl⟩; exact ⟨k, by simp [hk1, hk2], rfl⟩

/-- Existence of an untrimmed QML breakpoint minimizer on `fullGrid n` for `2 ≤ n`. -/
theorem exists_isMinOn_qmlObj_fullGrid {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)
    (ε : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ ν ∈ fullGrid n, IsMinOn (qmlObj y ε n) (fullGrid n) ν := by
  have hfin := fullGrid_finite n
  have h1 : 1 / (n : ℝ) ∈ fullGrid n := ⟨1, le_rfl, by omega, by simp⟩
  obtain ⟨ν, hν, hmin⟩ :=
    hfin.toFinset.exists_min_image (qmlObj y ε n) ⟨_, hfin.mem_toFinset.mpr h1⟩
  exact ⟨ν, hfin.mem_toFinset.mp hν, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)⟩

/-- Eventual nonemptiness of `trimmedGrid n δ` for `δ < 1 / 2`. -/
theorem trimmedGrid_nonempty_eventually {δ : ℝ} (hδ : δ < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, (trimmedGrid n δ).Nonempty := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / 2 - δ)⁻¹
  refine Filter.eventually_atTop.mpr ⟨N + 2, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hinv : (n : ℝ)⁻¹ < 1 / 2 - δ :=
    inv_lt_of_inv_lt₀ (sub_pos.mpr hδ) (hN.trans ((Nat.cast_lt (α := ℝ)).mpr (by omega : N < n)))
  let k := n / 2
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have : ((2 * k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
    push_cast at this; linarith
  have hk_ge : (n : ℝ) / 2 - 1 ≤ (k : ℝ) := by
    have : (n : ℝ) < ((2 * k + 2 : ℕ) : ℝ) :=
      by exact_mod_cast (by dsimp [k]; omega : n < 2 * k + 2)
    push_cast at this; linarith
  refine ⟨(k : ℝ) / (n : ℝ), ⟨k, by dsimp [k]; omega, by dsimp [k]; omega, rfl⟩, ?_, ?_⟩
  · have hdiv : 1 / 2 - (n : ℝ)⁻¹ ≤ (k : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have : (1 / 2 - (n : ℝ)⁻¹) * (n : ℝ) = (n : ℝ) / 2 - 1 := by field_simp [hn_pos.ne']
      linarith
    linarith
  · have hhalf : (k : ℝ) / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith

/-- Eventual existence of a trimmed QML breakpoint minimizer on `trimmedGrid n δ`. -/
theorem exists_isMinOn_qmlObj_trimmedGrid {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)
    (ε θ δ : ℝ) (hδ₁ : δ < θ) (hδ₂ : δ < 1 - θ) : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ ν ∈ trimmedGrid n δ, IsMinOn (qmlObj y ε n) (trimmedGrid n δ) ν := by
  filter_upwards [trimmedGrid_nonempty_eventually (by linarith : δ < 1 / 2)] with n hne
  have hfin : (trimmedGrid n δ).Finite :=
    (fullGrid_finite n).subset (by rw [trimmedGrid_def]; exact Set.inter_subset_left)
  obtain ⟨ν, hν, hmin⟩ := hfin.toFinset.exists_min_image (qmlObj y ε n)
    (let ⟨x, hx⟩ := hne; ⟨x, hfin.mem_toFinset.mpr hx⟩)
  exact ⟨ν, hfin.mem_toFinset.mp hν, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)⟩

/-- Population left segment target `Σ_{0:ν}` under regimewise SLLN. -/
def popLeftTarget {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) (θ ν : ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  if ν ≤ θ then SigmaLe else (θ / ν) • SigmaLe + ((ν - θ) / ν) • SigmaGt

/-- Population right segment target `Σ_{ν:1}` under regimewise SLLN. -/
def popRightTarget {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) (θ ν : ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  if ν < θ then ((θ - ν) / (1 - ν)) • SigmaLe + ((1 - θ) / (1 - ν)) • SigmaGt else SigmaGt

/-- Limiting QML objective `J_∞(ν)` continuously extended to `[0, 1]`. -/
def popQmlObj {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) (θ ε ν : ℝ) : ℝ :=
  if ν ≤ 0 ∨ 1 ≤ ν then
    Real.log (θ • SigmaLe + (1 - θ) • SigmaGt + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det
  else
    ν * Real.log (popLeftTarget SigmaLe SigmaGt θ ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det +
      (1 - ν) *
        Real.log (popRightTarget SigmaLe SigmaGt θ ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det

theorem popLeftTarget_def {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) (θ ν : ℝ) :
    popLeftTarget SigmaLe SigmaGt θ ν =
      if ν ≤ θ then SigmaLe else (θ / ν) • SigmaLe + ((ν - θ) / ν) • SigmaGt := by rfl

theorem popRightTarget_def {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) (θ ν : ℝ) :
    popRightTarget SigmaLe SigmaGt θ ν = if ν < θ then
      ((θ - ν) / (1 - ν)) • SigmaLe + ((1 - θ) / (1 - ν)) • SigmaGt else SigmaGt := by rfl

theorem popQmlObj_def {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) (θ ε ν : ℝ) :
    popQmlObj SigmaLe SigmaGt θ ε ν = if ν ≤ 0 ∨ 1 ≤ ν then
      Real.log (θ • SigmaLe + (1 - θ) • SigmaGt + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det else
      ν * Real.log (popLeftTarget SigmaLe SigmaGt θ ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det +
        (1 - ν) * Real.log (popRightTarget SigmaLe SigmaGt θ ν +
          ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det := by rfl

@[simp] theorem popQmlObj_zero {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) (θ ε : ℝ) :
    popQmlObj SigmaLe SigmaGt θ ε 0 =
      Real.log (θ • SigmaLe + (1 - θ) • SigmaGt + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det := by
  simp [popQmlObj_def]
@[simp] theorem popQmlObj_one {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ) (θ ε : ℝ) :
    popQmlObj SigmaLe SigmaGt θ ε 1 =
      Real.log (θ • SigmaLe + (1 - θ) • SigmaGt + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det := by
  simp [popQmlObj_def]

/-- Evaluation of `popQmlObj` at the true breakpoint `θ ∈ (0, 1)`. -/
theorem popQmlObj_theta {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (ε : ℝ) : popQmlObj SigmaLe SigmaGt θ ε θ =
      θ * Real.log (SigmaLe + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det +
        (1 - θ) * Real.log (SigmaGt + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det := by
  have hnot : ¬ (θ ≤ 0 ∨ 1 ≤ θ) := by push Not; exact ⟨hθ.1, hθ.2⟩
  simp [popQmlObj_def, hnot, popLeftTarget_def, popRightTarget_def]

end Papers.arxiv_2609_12271
