module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Overman, "Planning Against Learning
   in Rank-1 Games", arXiv:2608.18067, https://arxiv.org/abs/2608.18067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Bimatrix.Basic
public import CslibFrontier.GameTheory.PredictionMarket.LMSR
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Model and Rank-One Decomposition

Formalizes Sections 2 and 3 of William Overman, *"Planning Against Learning in Rank-1 Games"*
(`arXiv:2608.18067`), including:

- Continuous-time optimizer–learner dynamics against Replicator Dynamics (exponential-weights
  representation `eq:state`, `eq:rd`), cumulative reward `R_cont` (`eq:rcont`), and optimal
  values `R*_cont` (`eq:rstar`) and constant-strategy optimum (`main.tex:135-195`).
- Rank of a bimatrix game `rank(A + B)` and rank-one factorization `A + B = u vᵀ`
  (`main.tex:178-184`).
- Scaled log-partition potential `Φ_η(h)` (`eq:phi`) and softmax `softmax_η(h)`, bridged directly
  to `Cslib.GameTheory.PredictionMarket.lmsrCost` and `lmsrPrice`.
- **Proposition `prop:decomposition`** (`main.tex:199-223`): the exact rank-one decomposition
  for every measurable admissible optimizer strategy, proved via absolute continuity and the
  Lebesgue differentiation theorem.
- Invariance under row/column reindexing, payoff shifts, and time rescaling
  (`subsec:normalization`).
-/

public section

open Finset Matrix MeasureTheory Set
open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

namespace Papers.arxiv_2608_18067

section CoreDefs

variable {ι κ : Type*}

/-- An admissible continuous-time optimizer strategy on `[0, T]` (`main.tex:143-146`):
a measurable map `x : ℝ → (ι → ℝ)` taking mixed-strategy values in `Δ_ι` on `[0, T]`. -/
def IsAdmissibleStrategy [Fintype ι] (T : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  Measurable x ∧ ∀ t ∈ Icc (0 : ℝ) T, IsMixedStrategy (x t)

/-- A constant optimizer strategy playing `w : ι → ℝ` at all times. -/
def constStrategy (w : ι → ℝ) : ℝ → ι → ℝ := fun _ ↦ w

/-- Cumulative play `z_x(t) = ∫_0^t x(s) ds` (`eq:state`, `main.tex:149`). -/
noncomputable def cumPlay (x : ℝ → ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  ∫ s in (0 : ℝ)..t, x s i

/-- Learner's historical-payoff state `h_x(t) = h⁰ + Bᵀ z_x(t)` (`eq:state`, `main.tex:151`). -/
noncomputable def learnerState [Fintype ι] (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (x : ℝ → ι → ℝ) (t : ℝ) : κ → ℝ :=
  h₀ + Bᵀ *ᵥ cumPlay x t

/-- Scaled log-partition function `Φ_η(h) = (1 / η) log (∑_j exp (η h_j))` (`eq:phi`,
`main.tex:188`). -/
noncomputable def logPartition [Fintype κ] (η : ℝ) (h : κ → ℝ) : ℝ :=
  η⁻¹ * Real.log (∑ j : κ, Real.exp (η * h j))

/-- Softmax map `softmax_η(h)_j = exp (η h_j) / ∑_k exp (η h_k)` (`eq:rd`, `main.tex:156-159`). -/
noncomputable def softmax [Fintype κ] (η : ℝ) (h : κ → ℝ) (j : κ) : ℝ :=
  Real.exp (η * h j) / ∑ k : κ, Real.exp (η * h k)

/-- Learner strategy `y_x(t) = softmax_η(h_x(t))` under Replicator Dynamics (`eq:rd`). -/
noncomputable def learnerStrategy [Fintype ι] [Fintype κ] (η : ℝ) (B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) (x : ℝ → ι → ℝ) (t : ℝ) : κ → ℝ :=
  softmax η (learnerState B h₀ x t)

/-- Optimizer's cumulative continuous-time reward `R_cont(x, h⁰, T, A, B)` (`eq:rcont`,
`main.tex:166-168`). -/
noncomputable def contReward [Fintype ι] [Fintype κ] (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) (x : ℝ → ι → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)

/-- Optimal continuous-time value `R*_cont(h⁰, T, A, B)` (`eq:rstar`, `main.tex:172-174`). -/
noncomputable def optContValue [Fintype ι] [Fintype κ] (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : ℝ → ι → ℝ, IsAdmissibleStrategy T x ∧ r = contReward η h₀ T A B x}

/-- Optimal continuous-time value over constant optimizer strategies (`main.tex:317, 349, 572`). -/
noncomputable def optConstValue [Fintype ι] [Fintype κ] (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w : ι → ℝ, IsMixedStrategy w ∧ r = contReward η h₀ T A B (constStrategy w)}

/-- The rank of a bimatrix game `(A, B)` is `rank (A + B)` (`main.tex:178-184`). -/
noncomputable def gameRank [Fintype κ] (A B : Matrix ι κ ℝ) : ℕ :=
  (A + B).rank

/-- A rank-one factorization `A + B = u vᵀ` (`main.tex:178-184`). -/
def IsRankOneFactorization (A B : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : Prop :=
  A + B = Matrix.vecMulVec u v

/-- Cumulative-play domain `𝒟_T = {z ∈ ℝ₊^ι : ∑_i z_i ≤ T}` (`main.tex:227-228`). -/
def domD [Fintype ι] (T : ℝ) : Set (ι → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ T}

/-- Scaled probability simplex `T Δ_ι = {q ∈ ℝ₊^ι : ∑_i q_i = T}` (`main.tex:794, 886`). -/
def scaledSimplex [Fintype ι] (T : ℝ) : Set (ι → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = T}

/-- Learner mixed strategy as a function of cumulative play `y(z) = softmax_η(h⁰ + Bᵀ z)`
(`eq:gdef`, `main.tex:232`). -/
noncomputable def stateStrategy [Fintype ι] [Fintype κ] (η : ℝ) (B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) (z : ι → ℝ) : κ → ℝ :=
  softmax η (h₀ + Bᵀ *ᵥ z)

/-- Scalar rank-one observable `g(z) = vᵀ y(z)` (`eq:gdef`, `main.tex:234`). -/
noncomputable def rankOneField [Fintype ι] [Fintype κ] (η : ℝ) (B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) (v : κ → ℝ) (z : ι → ℝ) : ℝ :=
  v ⬝ᵥ stateStrategy η B h₀ z

end CoreDefs

section BasicAPI

variable {ι κ : Type*}

/-- Characterization of admissible strategies. -/
theorem isAdmissibleStrategy_iff [Fintype ι] {T : ℝ} {x : ℝ → ι → ℝ} :
    IsAdmissibleStrategy T x ↔ Measurable x ∧ ∀ t ∈ Icc (0 : ℝ) T, IsMixedStrategy (x t) :=
  Iff.rfl

/-- Measurability projection of an admissible strategy. -/
theorem IsAdmissibleStrategy.measurable [Fintype ι] {T : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) : Measurable x :=
  hx.1

/-- Mixed-strategy projection of an admissible strategy on `[0, T]`. -/
theorem IsAdmissibleStrategy.isMixedStrategy [Fintype ι] {T : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : IsMixedStrategy (x t) :=
  hx.2 t ht

/-- Equation lemma for `contReward`. -/
theorem contReward_eq [Fintype ι] [Fintype κ] (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) (x : ℝ → ι → ℝ) :
    contReward η h₀ T A B x =
      ∫ t in (0 : ℝ)..T, (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t) := by
  rw [contReward]

/-- Constant strategy evaluation. -/
@[simp]
theorem constStrategy_apply (w : ι → ℝ) (t : ℝ) : constStrategy w t = w := by
  rw [constStrategy]

/-- Any mixed strategy defines an admissible constant strategy. -/
theorem isAdmissibleStrategy_constStrategy [Fintype ι] {T : ℝ} {w : ι → ℝ}
    (hw : IsMixedStrategy w) : IsAdmissibleStrategy T (constStrategy w) :=
  ⟨measurable_const, fun _ _ ↦ hw⟩

/-- Membership characterization for `domD T`. -/
theorem mem_domD_iff [Fintype ι] {T : ℝ} {z : ι → ℝ} :
    z ∈ domD T ↔ (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ T :=
  Iff.rfl

/-- Membership characterization for `scaledSimplex T`. -/
theorem mem_scaledSimplex_iff [Fintype ι] {T : ℝ} {q : ι → ℝ} :
    q ∈ scaledSimplex T ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = T :=
  Iff.rfl

/-- Every point of `scaledSimplex T` lies in `domD T`. -/
theorem scaledSimplex_subset_domD [Fintype ι] (T : ℝ) : scaledSimplex (ι := ι) T ⊆ domD T :=
  fun _ hq ↦ ⟨hq.1, hq.2.le⟩

/-- `0 ∈ domD T` whenever `0 ≤ T`. -/
theorem zero_mem_domD [Fintype ι] {T : ℝ} (hT : 0 ≤ T) : (0 : ι → ℝ) ∈ domD T :=
  ⟨fun _ ↦ le_refl 0, by simpa using hT⟩

/-- `domD T` is convex. -/
theorem convex_domD [Fintype ι] (T : ℝ) : Convex ℝ (domD (ι := ι) T) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ i, x i + b * ∑ i, y i ≤ a * T + b * T :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = T := by rw [← add_mul, hab, one_mul]

/-- `scaledSimplex T` is convex. -/
theorem convex_scaledSimplex [Fintype ι] (T : ℝ) : Convex ℝ (scaledSimplex (ι := ι) T) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, ← add_mul, hab, one_mul]

/-- Helper: finite sums of continuous real-valued functions are continuous. -/
private theorem continuous_sum_fn {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have h1 : Continuous (f b) := hf b (Finset.mem_insert_self b s)
    have h2 : Continuous (fun a ↦ ∑ c ∈ s, f c a) :=
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have h12 : Continuous (fun a ↦ f b a + ∑ c ∈ s, f c a) := h1.add h2
    simpa [Finset.sum_insert hbs] using h12

/-- `scaledSimplex T` is compact. -/
theorem isCompact_scaledSimplex [Fintype ι] (T : ℝ) :
    IsCompact (scaledSimplex (ι := ι) T) := by
  have hclosed : IsClosed (scaledSimplex (ι := ι) T) := by
    have h1 : IsClosed {q : ι → ℝ | ∀ i, 0 ≤ q i} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {q : ι → ℝ | ∑ i, q i = T} :=
      isClosed_eq (continuous_sum_fn _ _ fun i _ ↦ continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : scaledSimplex (ι := ι) T ⊆ Set.pi Set.univ (fun _ : ι ↦ Icc (0 : ℝ) T) := by
    intro q hq i _
    exact ⟨hq.1 i, hq.2 ▸ Finset.single_le_sum (fun j _ ↦ hq.1 j) (Finset.mem_univ i)⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- `scaledSimplex T` is nonempty when `ι` is nonempty and `0 ≤ T`. -/
theorem nonempty_scaledSimplex [Fintype ι] [Nonempty ι] {T : ℝ} (hT : 0 ≤ T) :
    (scaledSimplex (ι := ι) T).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨Pi.single i₀ T, fun i ↦ ?_, ?_⟩
  · by_cases hi : i = i₀ <;> simp [hi, hT]
  · simp

/-- `domD T` is compact. -/
theorem isCompact_domD [Fintype ι] (T : ℝ) :
    IsCompact (domD (ι := ι) T) := by
  have hclosed : IsClosed (domD (ι := ι) T) := by
    have h1 : IsClosed {z : ι → ℝ | ∀ i, 0 ≤ z i} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {z : ι → ℝ | ∑ i, z i ≤ T} :=
      isClosed_le (continuous_sum_fn _ _ fun i _ ↦ continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : domD (ι := ι) T ⊆ Set.pi Set.univ (fun _ : ι ↦ Icc (0 : ℝ) T) := by
    intro z hz i _
    exact ⟨hz.1 i, (Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)).trans hz.2⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Scaling a mixed strategy by `T ≥ 0` yields a point in `scaledSimplex T`. -/
theorem smul_mem_scaledSimplex [Fintype ι] {T : ℝ} (hT : 0 ≤ T) {w : ι → ℝ}
    (hw : IsMixedStrategy w) : T • w ∈ scaledSimplex T :=
  ⟨fun i ↦ mul_nonneg hT (hw.nonneg i), by
    simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw.sum_eq_one]⟩

/-- Dividing a point in `scaledSimplex T` by `T > 0` yields a mixed strategy. -/
theorem inv_smul_isMixedStrategy [Fintype ι] {T : ℝ} (hT : 0 < T) {q : ι → ℝ}
    (hq : q ∈ scaledSimplex T) : IsMixedStrategy (T⁻¹ • q) :=
  isMixedStrategy_iff.2 ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hT.le) (hq.1 i), by
    simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq.2, hT.ne']⟩

/-- Equation lemma for `gameRank`. -/
theorem gameRank_eq [Fintype κ] (A B : Matrix ι κ ℝ) : gameRank A B = (A + B).rank := by
  rw [gameRank]

/-- Characterization of `IsRankOneFactorization`. -/
theorem isRankOneFactorization_iff {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} :
    IsRankOneFactorization A B u v ↔ A + B = Matrix.vecMulVec u v :=
  Iff.rfl

/-- A rank-one factorization gives `gameRank A B ≤ 1`. -/
theorem gameRank_le_one_of_factorization [Fintype κ] {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsRankOneFactorization A B u v) : gameRank A B ≤ 1 := by
  rw [gameRank_eq, h]
  exact Matrix.rank_vecMulVec_le u v

/-- A rank-one factorization with nonzero factors gives `gameRank A B = 1`. -/
theorem gameRank_eq_one_of_factorization [Fintype κ] {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsRankOneFactorization A B u v) (hu : u ≠ 0) (hv : v ≠ 0) : gameRank A B = 1 := by
  have hle := gameRank_le_one_of_factorization h
  have hne : A + B ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    have hij : (A + B) i j = 0 := congrFun (congrFun h0 i) j
    rw [h, Matrix.vecMulVec_apply] at hij
    exact mul_ne_zero hi hj hij
  have hpos : 0 < (A + B).rank := by
    rw [Matrix.rank]
    have hrne : LinearMap.range (A + B).mulVecLin ≠ ⊥ := by
      intro hbot
      apply hne
      ext i j
      classical
      have h0 : (A + B).mulVecLin (Pi.single j 1) = 0 := by
        rw [← Submodule.mem_bot (R := ℝ), ← hbot]
        exact ⟨Pi.single j 1, rfl⟩
      have := congrFun h0 i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this
    have hfin : Module.Finite ℝ (LinearMap.range (A + B).mulVecLin) :=
      Module.Finite.range (A + B).mulVecLin
    exact Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hrne)
  exact le_antisymm hle hpos

/-- Existence of a rank-one factorization is equivalent to `gameRank A B ≤ 1`. -/
theorem gameRank_le_one_iff [Fintype κ] (A B : Matrix ι κ ℝ) :
    gameRank A B ≤ 1 ↔ ∃ u v, IsRankOneFactorization A B u v := by
  constructor
  · intro h
    rw [gameRank_eq, Matrix.rank] at h
    set R := LinearMap.range (A + B).mulVecLin
    by_cases h0 : Module.finrank ℝ R = 0
    · refine ⟨0, 0, ?_⟩
      have hfin : Module.Finite ℝ R := Module.Finite.range (A + B).mulVecLin
      have hbot : R = ⊥ := Submodule.finrank_eq_zero.1 h0
      ext i j
      classical
      have hj : (A + B).mulVecLin (Pi.single j 1) = 0 := by
        rw [← Submodule.mem_bot (R := ℝ), ← hbot]
        exact ⟨Pi.single j 1, rfl⟩
      have := congrFun hj i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, Matrix.vecMulVec_apply] using this
    · have h1 : Module.finrank ℝ R = 1 := by omega
      obtain ⟨⟨u, huR⟩, hu_span⟩ := finrank_eq_one_iff'.1 h1
      have hcol : ∀ j : κ, ∃ c : ℝ, (A + B).col j = c • u := by
        intro j
        classical
        have hj : (A + B).col j ∈ R := by
          refine ⟨Pi.single j 1, ?_⟩
          ext i
          simp [Matrix.mulVec_single, Matrix.col_apply]
        obtain ⟨c, hc⟩ := hu_span.2 ⟨(A + B).col j, hj⟩
        exact ⟨c, congrArg Subtype.val hc.symm⟩
      choose v hv using hcol
      refine ⟨u, v, ?_⟩
      ext i j
      have := congrFun (hv j) i
      simpa [Matrix.col_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        using this
  · rintro ⟨u, v, huv⟩
    exact gameRank_le_one_of_factorization huv

/-- `gameRank A B = 1` iff `A + B = u vᵀ` for nonzero `u` and `v`. -/
theorem gameRank_eq_one_iff [Fintype κ] (A B : Matrix ι κ ℝ) :
    gameRank A B = 1 ↔ ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ IsRankOneFactorization A B u v := by
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := (gameRank_le_one_iff A B).1 h.le
    refine ⟨u, v, ?_, ?_, huv⟩
    · intro hu
      rw [gameRank_eq, huv, hu] at h
      have h0 : Matrix.vecMulVec (0 : ι → ℝ) v = 0 := by ext i j; simp [Matrix.vecMulVec_apply]
      rw [h0, Matrix.rank_zero] at h
      exact absurd h (by decide)
    · intro hv
      rw [gameRank_eq, huv, hv] at h
      have h0 : Matrix.vecMulVec u (0 : κ → ℝ) = 0 := by ext i j; simp [Matrix.vecMulVec_apply]
      rw [h0, Matrix.rank_zero] at h
      exact absurd h (by decide)
  · rintro ⟨u, v, hu, hv, huv⟩
    exact gameRank_eq_one_of_factorization huv hu hv

end BasicAPI

section LogPartitionSoftmax

variable {κ : Type*} [Fintype κ]

/-- Bridge between `logPartition η` and `Cslib.GameTheory.PredictionMarket.lmsrCost η⁻¹`. -/
theorem logPartition_eq_lmsrCost (η : ℝ) (h : κ → ℝ) :
    logPartition η h = lmsrCost η⁻¹ h := by
  simp only [logPartition, lmsrCost_apply, div_inv_eq_mul, mul_comm]

/-- Bridge between `softmax η` and `Cslib.GameTheory.PredictionMarket.lmsrPrice η⁻¹`. -/
theorem softmax_eq_lmsrPrice (η : ℝ) (h : κ → ℝ) :
    softmax η h = lmsrPrice η⁻¹ h := by
  funext j
  simp only [softmax, lmsrPrice_apply, div_inv_eq_mul, mul_comm]

/-- Pointwise evaluation of `logPartition`. -/
theorem logPartition_eq (η : ℝ) (h : κ → ℝ) :
    logPartition η h = η⁻¹ * Real.log (∑ j : κ, Real.exp (η * h j)) := by
  rw [logPartition]

/-- Pointwise evaluation of `softmax`. -/
theorem softmax_eq (η : ℝ) (h : κ → ℝ) (j : κ) :
    softmax η h j = Real.exp (η * h j) / ∑ k : κ, Real.exp (η * h k) := by
  rw [softmax]

/-- At `0`, `logPartition η 0 = η⁻¹ * log |κ|`. -/
@[simp]
theorem logPartition_zero (η : ℝ) :
    logPartition η (0 : κ → ℝ) = η⁻¹ * Real.log (Fintype.card κ) := by
  rw [logPartition_eq_lmsrCost, lmsrCost_zero]

/-- At `0`, `softmax η 0` is the uniform distribution on `κ`. -/
@[simp]
theorem softmax_zero (η : ℝ) (j : κ) :
    softmax η (0 : κ → ℝ) j = (Fintype.card κ : ℝ)⁻¹ := by
  rw [softmax_eq_lmsrPrice, lmsrPrice_zero]

/-- Every softmax coordinate is strictly positive when `κ` is nonempty. -/
theorem softmax_pos [Nonempty κ] (η : ℝ) (h : κ → ℝ) (j : κ) : 0 < softmax η h j := by
  rw [softmax_eq_lmsrPrice]
  exact lmsrPrice_pos η⁻¹ h j

/-- Softmax coordinates are nonnegative. -/
theorem softmax_nonneg [Nonempty κ] (η : ℝ) (h : κ → ℝ) (j : κ) : 0 ≤ softmax η h j :=
  (softmax_pos η h j).le

/-- Softmax coordinates sum to `1`. -/
@[simp]
theorem sum_softmax [Nonempty κ] (η : ℝ) (h : κ → ℝ) : ∑ j : κ, softmax η h j = 1 := by
  simp_rw [softmax_eq_lmsrPrice]
  exact sum_lmsrPrice η⁻¹ h

/-- Softmax coordinates are at most `1`. -/
theorem softmax_le_one [Nonempty κ] (η : ℝ) (h : κ → ℝ) (j : κ) : softmax η h j ≤ 1 := by
  calc softmax η h j ≤ ∑ k : κ, softmax η h k :=
        Finset.single_le_sum (fun k _ ↦ softmax_nonneg η h k) (Finset.mem_univ j)
    _ = 1 := sum_softmax η h

/-- `softmax η h` is a mixed strategy on `κ`. -/
theorem isMixedStrategy_softmax [Nonempty κ] (η : ℝ) (h : κ → ℝ) :
    IsMixedStrategy (softmax η h) :=
  isMixedStrategy_iff.2 ⟨softmax_nonneg η h, sum_softmax η h⟩

/-- Translation equivariance of `logPartition`. -/
theorem logPartition_add_const [Nonempty κ] {η : ℝ} (hη : 0 < η) (h : κ → ℝ) (c : ℝ) :
    logPartition η (fun j ↦ h j + c) = logPartition η h + c := by
  rw [logPartition_eq_lmsrCost, logPartition_eq_lmsrCost]
  exact lmsrCost_add_const (inv_pos.2 hη) h c

/-- Translation invariance of `softmax`: adding a constant vector leaves softmax unchanged. -/
@[simp]
theorem softmax_add_const (η : ℝ) (h : κ → ℝ) (c : ℝ) :
    softmax η (fun j ↦ h j + c) = softmax η h := by
  rw [softmax_eq_lmsrPrice, softmax_eq_lmsrPrice]
  exact lmsrPrice_add_const h c

/-- Fréchet derivative of `logPartition η` at `h` is `v ↦ v ⬝ᵥ softmax η h` (`main.tex:193`). -/
theorem hasFDerivAt_logPartition [Nonempty κ] {η : ℝ} (hη : 0 < η) (h : κ → ℝ) :
    HasFDerivAt (logPartition η) (dotCLM (softmax η h)) h := by
  have hf : logPartition (κ := κ) η = lmsrCost η⁻¹ := funext (logPartition_eq_lmsrCost η)
  rw [hf, softmax_eq_lmsrPrice]
  exact hasFDerivAt_lmsrCost (inv_pos.2 hη) h

/-- Global convexity of `logPartition η` for `η > 0`. -/
theorem convexOn_logPartition [Nonempty κ] {η : ℝ} (hη : 0 < η) :
    ConvexOn ℝ (Set.univ : Set (κ → ℝ)) (logPartition η) := by
  have hf : logPartition (κ := κ) η = lmsrCost η⁻¹ := funext (logPartition_eq_lmsrCost η)
  rw [hf]
  exact convexOn_lmsrCost (inv_pos.2 hη)

/-- `logPartition η` is 1-Lipschitz in the supremum norm on `κ → ℝ`. -/
theorem lipschitzWith_logPartition [Nonempty κ] {η : ℝ} (hη : 0 < η) :
    LipschitzWith 1 (logPartition (κ := κ) η) := by
  rw [← lipschitzOnWith_univ]
  refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (f' := fun h ↦ dotCLM (softmax η h))
    (fun h _ ↦ (hasFDerivAt_logPartition hη h).hasFDerivWithinAt) ?_ convex_univ
  intro h _
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [dotCLM_apply, one_mul]
  calc ‖v ⬝ᵥ softmax η h‖
      = |∑ j, v j * softmax η h j| := rfl
    _ ≤ ∑ j, |v j * softmax η h j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖v‖ * softmax η h j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (softmax_nonneg η h j)]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (softmax_nonneg η h j)
    _ = ‖v‖ := by rw [← Finset.mul_sum, sum_softmax η h, mul_one]

/-- Continuity of `softmax η`. -/
@[fun_prop]
theorem continuous_softmax [Nonempty κ] (η : ℝ) : Continuous (softmax (κ := κ) η) := by
  rw [continuous_pi_iff]
  intro j
  have hsum_pos : ∀ h : κ → ℝ, ∑ k : κ, Real.exp (η * h k) ≠ 0 :=
    fun h ↦ (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  refine Continuous.div ?_ ?_ hsum_pos
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))
  · exact continuous_sum_fn _ _ fun k _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply k))

/-- Continuity of `logPartition η`. -/
@[fun_prop]
theorem continuous_logPartition [Nonempty κ] (η : ℝ) : Continuous (logPartition (κ := κ) η) := by
  have hsum_pos : ∀ h : κ → ℝ, ∑ k : κ, Real.exp (η * h k) ≠ 0 :=
    fun h ↦ (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  exact continuous_const.mul (Continuous.log
    (continuous_sum_fn _ _ fun k _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply k)))
    hsum_pos)

/-- Fréchet derivative of a single softmax coordinate `h ↦ softmax η h j`. -/
theorem hasFDerivAt_softmax_coord [Nonempty κ] (η : ℝ) (h : κ → ℝ) (j : κ) :
    HasFDerivAt (fun x : κ → ℝ ↦ softmax η x j)
      (η • (softmax η h j • ContinuousLinearMap.proj (R := ℝ) j -
        softmax η h j • dotCLM (softmax η h))) h := by
  set S : (κ → ℝ) → ℝ := fun x ↦ ∑ k : κ, Real.exp (η * x k)
  have hSpos : 0 < S h := Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hterm (k : κ) : HasFDerivAt (fun x : κ → ℝ ↦ Real.exp (η * x k))
      ((η * Real.exp (η * h k)) • ContinuousLinearMap.proj (R := ℝ) k) h := by
    have hmul : HasFDerivAt (fun x : κ → ℝ ↦ η * x k)
        (η • ContinuousLinearMap.proj (R := ℝ) k) h :=
      (hasFDerivAt_apply k h).const_mul η
    have hexp := (Real.hasDerivAt_exp (η * h k)).comp_hasFDerivAt h hmul
    simpa only [Function.comp_def, smul_smul, mul_comm] using hexp
  have hS : HasFDerivAt S
      (∑ k : κ, (η * Real.exp (η * h k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k) h := by
    simpa only [S, Finset.sum_fn] using HasFDerivAt.fun_sum fun k _ ↦ hterm k
  have hSinv : HasFDerivAt (fun x : κ → ℝ ↦ (S x)⁻¹)
      ((-(S h ^ 2)⁻¹) • ∑ k : κ, (η * Real.exp (η * h k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k) h := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hSpos.ne').comp_hasFDerivAt h hS
  have hdiv : HasFDerivAt (fun x : κ → ℝ ↦ Real.exp (η * x j) * (S x)⁻¹) _ h :=
    (hterm j).mul hSinv
  have hfun : (fun x : κ → ℝ ↦ softmax η x j) =
      (fun x : κ → ℝ ↦ Real.exp (η * x j) * (S x)⁻¹) := by
    funext x; rw [softmax_eq, div_eq_mul_inv]
  rw [hfun]
  refine hdiv.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, dotCLM_apply,
    dotProduct, softmax_eq, sum_apply, smul_eq_mul, S]
  set Z : ℝ := ∑ k : κ, Real.exp (η * h k)
  have hZ : Z ≠ 0 := hSpos.ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  have hterm_eq : ∀ k : κ,
      Real.exp (η * h j) * (-(Z ^ 2)⁻¹ * (η * Real.exp (η * h k) * v k)) =
        -(η * (Real.exp (η * h j) / Z) * (v k * (Real.exp (η * h k) / Z))) := fun k ↦ by
    field_simp [hZ]
  simp_rw [hterm_eq, Finset.sum_neg_distrib, ← Finset.mul_sum]
  field_simp [hZ]
  ring

/-- `softmax η` is `(2 * |η|)`-Lipschitz in the supremum norm on `κ → ℝ`. -/
theorem lipschitzWith_softmax [Nonempty κ] (η : ℝ) :
    LipschitzWith (2 * |η|).toNNReal (softmax (κ := κ) η) := by
  have hcoe : ((2 * |η|).toNNReal : ℝ) = 2 * |η| := Real.coe_toNNReal _ (by positivity)
  rw [lipschitzWith_iff_dist_le_mul, hcoe]
  intro h₁ h₂
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have hlip : LipschitzWith (2 * |η|).toNNReal (fun x : κ → ℝ ↦ softmax η x j) := by
    rw [← lipschitzOnWith_univ]
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x _ ↦ (hasFDerivAt_softmax_coord η x j).hasFDerivWithinAt) ?_ convex_univ
    intro x _
    rw [← NNReal.coe_le_coe, coe_nnNorm, hcoe]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, dotCLM_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_mul]
    have h1 : |softmax η x j * v j - softmax η x j * (v ⬝ᵥ softmax η x)| ≤ 2 * ‖v‖ := by
      have ha : |softmax η x j * v j| ≤ ‖v‖ := by
        rw [abs_mul, abs_of_nonneg (softmax_nonneg η x j)]
        calc softmax η x j * |v j| ≤ 1 * ‖v‖ :=
              mul_le_mul (softmax_le_one η x j) (norm_le_pi_norm v j) (abs_nonneg _) zero_le_one
          _ = ‖v‖ := one_mul _
      have hb : |softmax η x j * (v ⬝ᵥ softmax η x)| ≤ ‖v‖ := by
        rw [abs_mul, abs_of_nonneg (softmax_nonneg η x j)]
        have hdot : |v ⬝ᵥ softmax η x| ≤ ‖v‖ := by
          calc |∑ k, v k * softmax η x k|
              ≤ ∑ k, |v k * softmax η x k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k, ‖v‖ * softmax η x k := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (softmax_nonneg η x k)]
                exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v k) (softmax_nonneg η x k)
            _ = ‖v‖ := by rw [← Finset.mul_sum, sum_softmax η x, mul_one]
        calc softmax η x j * |v ⬝ᵥ softmax η x| ≤ 1 * ‖v‖ :=
              mul_le_mul (softmax_le_one η x j) hdot (abs_nonneg _) zero_le_one
          _ = ‖v‖ := one_mul _
      linarith [abs_sub (softmax η x j * v j) (softmax η x j * (v ⬝ᵥ softmax η x))]
    calc |η| * |softmax η x j * v j - softmax η x j * (v ⬝ᵥ softmax η x)|
        ≤ |η| * (2 * ‖v‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg η)
      _ = 2 * |η| * ‖v‖ := by ring
  simpa only [hcoe] using hlip.dist_le_mul h₁ h₂

end LogPartitionSoftmax

section CumPlayBasic

variable {ι : Type*}

/-- Evaluation of `cumPlay`. -/
theorem cumPlay_apply (x : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    cumPlay x t i = ∫ s in (0 : ℝ)..t, x s i := by
  rw [cumPlay]

/-- Cumulative play vanishes at `t = 0`. -/
@[simp]
theorem cumPlay_zero (x : ℝ → ι → ℝ) : cumPlay x 0 = 0 := by
  funext i
  simp [cumPlay]

/-- Cumulative play of a constant strategy is `t • w`. -/
@[simp]
theorem cumPlay_constStrategy (w : ι → ℝ) (t : ℝ) :
    cumPlay (constStrategy w) t = t • w := by
  funext i
  simp [cumPlay, constStrategy, intervalIntegral.integral_const]

end CumPlayBasic

section StrategyDynamics

variable {ι κ : Type*} [Fintype ι]

/-- Every coordinate of a mixed strategy is at most `1`. -/
theorem isMixedStrategy_le_one {w : ι → ℝ} (hw : IsMixedStrategy w) (i : ι) : w i ≤ 1 := by
  calc w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ ↦ hw.nonneg j) (Finset.mem_univ i)
    _ = 1 := hw.sum_eq_one

/-- Helper: interval integral of a finite sum of integrable functions. -/
private theorem intervalIntegral_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      simpa only [Finset.sum_fn] using
        IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Integrability of each coordinate `x · i` of an admissible strategy on `[a, b] ⊆ [0, T]`. -/
theorem intervalIntegrable_coord_of_subset {T a b : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (i : ι) :
    IntervalIntegrable (fun s ↦ x s i) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
  · exact ((continuous_apply i).measurable.comp hx.1).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hs_mem : s ∈ Icc (0 : ℝ) T :=
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) hs
    have hm := hx.2 s hs_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg i)]
    exact isMixedStrategy_le_one hm i

/-- Integrability of each coordinate `x · i` of an admissible strategy on `[0, T]`. -/
theorem intervalIntegrable_coord {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) (i : ι) :
    IntervalIntegrable (fun s ↦ x s i) volume 0 T :=
  intervalIntegrable_coord_of_subset hx ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ i

/-- Cumulative play coordinates are nonnegative on `[0, T]`. -/
theorem cumPlay_nonneg {T : ℝ} {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (i : ι) : 0 ≤ cumPlay x t i := by
  rw [cumPlay_apply]
  exact intervalIntegral.integral_nonneg ht0 fun s hs ↦
    (hx.2 s ⟨hs.1, hs.2.trans htT⟩).nonneg i

/-- Cumulative play coordinates sum to `t` on `[0, T]`. -/
theorem cumPlay_sum {T : ℝ} {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) : ∑ i : ι, cumPlay x t i = t := by
  simp_rw [cumPlay_apply]
  have hint : ∀ i ∈ (Finset.univ : Finset ι), IntervalIntegrable (fun s ↦ x s i) volume 0 t :=
    fun i _ ↦ intervalIntegrable_coord_of_subset hx ⟨le_refl 0, ht0.trans htT⟩ ⟨ht0, htT⟩ i
  rw [← intervalIntegral_sum Finset.univ (fun i s ↦ x s i) 0 t hint]
  have hcongr : EqOn (fun s ↦ ∑ i : ι, x s i) (fun _ ↦ (1 : ℝ)) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht0] at hs
    exact (hx.2 s ⟨hs.1, hs.2.trans htT⟩).sum_eq_one
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp

/-- Cumulative play stays inside `domD T` on `[0, T]`. -/
theorem cumPlay_mem_domD {T : ℝ} {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) : cumPlay x t ∈ domD T :=
  ⟨cumPlay_nonneg hx ht0 htT, (cumPlay_sum hx ht0 htT).le.trans htT⟩

/-- Terminal cumulative play lies in `scaledSimplex T`. -/
theorem cumPlay_end_mem_scaledSimplex {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) : cumPlay x T ∈ scaledSimplex T :=
  ⟨cumPlay_nonneg hx hT (le_refl T), cumPlay_sum hx hT (le_refl T)⟩

/-- Cumulative play is coordinatewise nondecreasing on `[0, T]`. -/
theorem cumPlay_mono {T : ℝ} {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (i : ι) :
    cumPlay x s i ≤ cumPlay x t i := by
  have h0T : 0 ≤ T := hs.trans (hst.trans ht)
  have h1 := intervalIntegrable_coord_of_subset hx ⟨le_refl 0, h0T⟩ ⟨hs, hst.trans ht⟩ i
  have h2 := intervalIntegrable_coord_of_subset hx ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ i
  have hsplit : cumPlay x t i = cumPlay x s i + ∫ r in s..t, x r i := by
    rw [cumPlay_apply, cumPlay_apply, intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnn : 0 ≤ ∫ r in s..t, x r i :=
    intervalIntegral.integral_nonneg hst fun r hr ↦
      (hx.2 r ⟨hs.trans hr.1, hr.2.trans ht⟩).nonneg i
  linarith

/-- Cumulative play is 1-Lipschitz on `[0, T]` (in the sup norm on `ι → ℝ`). -/
theorem lipschitzOnWith_cumPlay {T : ℝ} {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    LipschitzOnWith 1 (cumPlay x) (Icc (0 : ℝ) T) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq, Real.dist_eq]
  have h1 := intervalIntegrable_coord_of_subset hx ⟨le_refl 0, hs.1.trans hs.2⟩ hs i
  have h2 := intervalIntegrable_coord_of_subset hx hs ht i
  have hdiff : cumPlay x t i - cumPlay x s i = ∫ r in s..t, x r i := by
    have := intervalIntegral.integral_add_adjacent_intervals h1 h2
    simp only [cumPlay_apply]
    linarith
  rw [← abs_neg, neg_sub, hdiff, abs_sub_comm s t]
  have hbound : ∀ r ∈ uIoc s t, ‖x r i‖ ≤ 1 := by
    intro r hr
    have hr_mem : r ∈ Icc (0 : ℝ) T := (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hr
    have hm := hx.2 r hr_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg i)]
    exact isMixedStrategy_le_one hm i
  simpa only [one_mul, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Continuity of `cumPlay x` on `[0, T]`. -/
theorem continuousOn_cumPlay {T : ℝ} {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    ContinuousOn (cumPlay x) (Icc (0 : ℝ) T) :=
  (lipschitzOnWith_cumPlay hx).continuousOn

/-- Almost everywhere on `[0, T]`, `cumPlay x` has derivative `x t`. -/
theorem ae_hasDerivAt_cumPlay {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) :
    ∀ᵐ t, t ∈ uIcc (0 : ℝ) T → HasDerivAt (cumPlay x) (x t) t := by
  have hall : ∀ i : ι, ∀ᵐ t, t ∈ uIcc (0 : ℝ) T → HasDerivAt (fun s ↦ cumPlay x s i) (x t i) t := by
    intro i
    filter_upwards [(intervalIntegrable_coord hT hx i).ae_hasDerivAt_integral] with t ht htmem
    exact ht htmem 0 left_mem_uIcc
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with t ht htmem
  exact hasDerivAt_pi.2 fun i ↦ ht i htmem

/-- Evaluation of `learnerState`. -/
theorem learnerState_eq (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (x : ℝ → ι → ℝ) (t : ℝ) :
    learnerState B h₀ x t = h₀ + Bᵀ *ᵥ cumPlay x t := by
  rw [learnerState]

/-- Learner state at `t = 0` is `h₀`. -/
@[simp]
theorem learnerState_zero (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (x : ℝ → ι → ℝ) :
    learnerState B h₀ x 0 = h₀ := by
  simp [learnerState]

/-- Continuity of `z ↦ h₀ + Bᵀ *ᵥ z`. -/
@[fun_prop]
theorem continuous_affineState (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) :
    Continuous (fun z : ι → ℝ ↦ h₀ + Bᵀ *ᵥ z) := by
  rw [continuous_pi_iff]
  intro j
  refine continuous_const.add ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_sum_fn _ _ fun i _ ↦ continuous_const.mul (continuous_apply i)

variable [Fintype κ]

/-- Learner strategy equals `stateStrategy` composed with `cumPlay`. -/
theorem learnerStrategy_eq_stateStrategy (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (x : ℝ → ι → ℝ) (t : ℝ) :
    learnerStrategy η B h₀ x t = stateStrategy η B h₀ (cumPlay x t) := by
  rw [learnerStrategy, stateStrategy, learnerState]

/-- Evaluation of `stateStrategy`. -/
theorem stateStrategy_eq (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (z : ι → ℝ) :
    stateStrategy η B h₀ z = softmax η (h₀ + Bᵀ *ᵥ z) := by
  rw [stateStrategy]

/-- Evaluation of `rankOneField`. -/
theorem rankOneField_eq (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (v : κ → ℝ) (z : ι → ℝ) :
    rankOneField η B h₀ v z = v ⬝ᵥ stateStrategy η B h₀ z := by
  rw [rankOneField]

/-- Continuity of `stateStrategy`. -/
@[fun_prop]
theorem continuous_stateStrategy [Nonempty κ] (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) :
    Continuous (stateStrategy η B h₀) :=
  (continuous_softmax η).comp (continuous_affineState B h₀)

/-- Continuity of `rankOneField`. -/
@[fun_prop]
theorem continuous_rankOneField [Nonempty κ] (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (v : κ → ℝ) : Continuous (rankOneField η B h₀ v) := by
  have h : rankOneField η B h₀ v = fun z ↦ ∑ j : κ, v j * stateStrategy η B h₀ z j := rfl
  rw [h]
  exact continuous_sum_fn _ _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_stateStrategy η B h₀))

/-- Continuity of `learnerStrategy` on `[0, T]`. -/
theorem continuousOn_learnerStrategy [Nonempty κ] {T : ℝ} (η : ℝ) (B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    ContinuousOn (learnerStrategy η B h₀ x) (Icc (0 : ℝ) T) :=
  (continuous_stateStrategy η B h₀).comp_continuousOn (continuousOn_cumPlay hx)

/-- Lipschitz constant of `z ↦ h₀ + Bᵀ *ᵥ z` in the sup norm. -/
theorem lipschitzWith_affineState (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) :
    LipschitzWith (∑ i : ι, ∑ j : κ, |B i j|).toNNReal
      (fun z : ι → ℝ ↦ h₀ + Bᵀ *ᵥ z) := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : κ, |B i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcoe : ((∑ i : ι, ∑ j : κ, |B i j|).toNNReal : ℝ) = ∑ i : ι, ∑ j : κ, |B i j| :=
    Real.coe_toNNReal _ hnn
  rw [lipschitzWith_iff_dist_le_mul, hcoe]
  intro z₁ z₂
  rw [dist_pi_le_iff (mul_nonneg hnn dist_nonneg)]
  intro j
  simp only [Pi.add_apply, dist_add_left, Real.dist_eq, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  calc |∑ i : ι, B i j * (z₁ i - z₂ i)|
      ≤ ∑ i : ι, |B i j * (z₁ i - z₂ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |B i j| * |z₁ i - z₂ i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : ι, (∑ k : κ, |B i k|) * dist z₁ z₂ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        · exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (B i k)) (Finset.mem_univ j)
        · rw [← Real.dist_eq]; exact dist_le_pi_dist z₁ z₂ i
    _ = (∑ i : ι, ∑ k : κ, |B i k|) * dist z₁ z₂ := by rw [← Finset.sum_mul]

/-- Global Lipschitz bound for `stateStrategy`. -/
theorem lipschitzWith_stateStrategy [Nonempty κ] (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) :
    ∃ L : NNReal, LipschitzWith L (stateStrategy η B h₀) :=
  ⟨_, (lipschitzWith_softmax η).comp (lipschitzWith_affineState B h₀)⟩

/-- Uniform bound on `|x ⬝ᵥ (A *ᵥ y)|` for mixed strategies `x, y`. -/
theorem abs_payoff_le_sum_abs (A : Matrix ι κ ℝ) {x : ι → ℝ} {y : κ → ℝ}
    (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ ∑ i : ι, ∑ j : κ, |A i j| := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc |∑ i : ι, ∑ j : κ, x i * (A i j * y j)|
      ≤ ∑ i : ι, |∑ j : κ, x i * (A i j * y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : κ, |x i * (A i j * y j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : κ, |A i j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hx.nonneg i), abs_of_nonneg (hy.nonneg j)]
        have hxi := isMixedStrategy_le_one hx i
        have hyj := isMixedStrategy_le_one hy j
        calc x i * (|A i j| * y j)
            ≤ 1 * (|A i j| * 1) := mul_le_mul hxi
              (mul_le_mul_of_nonneg_left hyj (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (hy.nonneg j)) zero_le_one
          _ = |A i j| := by ring

/-- Integrability of the instantaneous reward integrand on `[a, b] ⊆ [0, T]`. -/
theorem intervalIntegrable_payoff_of_subset [Nonempty κ] {T a b : ℝ} (η : ℝ)
    (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x)
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun t ↦ (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)) volume a b := by
  set M : ℝ := ∑ i : ι, ∑ j : κ, |A i j|
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ M) intervalIntegrable_const ?_ ?_
  · have hmeas_y : AEStronglyMeasurable (learnerStrategy η B h₀ x)
        (volume.restrict (uIoc a b)) := by
      have hcont : ContinuousOn (learnerStrategy η B h₀ x) (uIcc a b) :=
        (continuousOn_learnerStrategy η B h₀ hx).mono (uIcc_subset_Icc ha hb)
      exact (hcont.aestronglyMeasurable measurableSet_uIcc).mono_measure
        (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    have hmeas_x : AEStronglyMeasurable x (volume.restrict (uIoc a b)) :=
      hx.1.aestronglyMeasurable
    have hcont_bilin : Continuous (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.1 ⬝ᵥ (A *ᵥ p.2)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact continuous_sum_fn _ _ fun i _ ↦ continuous_sum_fn _ _ fun j _ ↦
        ((continuous_apply i).comp continuous_fst).mul
          (continuous_const.mul ((continuous_apply j).comp continuous_snd))
    exact hcont_bilin.comp_aestronglyMeasurable (hmeas_x.prodMk hmeas_y)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht_mem : t ∈ Icc (0 : ℝ) T := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) ht
    rw [Real.norm_eq_abs]
    exact abs_payoff_le_sum_abs A (hx.2 t ht_mem) (isMixedStrategy_softmax η _)

/-- Integrability of the instantaneous reward integrand on `[0, T]`. -/
theorem intervalIntegrable_payoff [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ)
    (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    IntervalIntegrable (fun t ↦ (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)) volume 0 T :=
  intervalIntegrable_payoff_of_subset η A B h₀ hx ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩

/-- Rank-one bilinear identity `x ⬝ᵥ (vecMulVec u v *ᵥ y) = (u ⬝ᵥ x) * (v ⬝ᵥ y)`. -/
theorem dotProduct_vecMulVec_mulVec (u x : ι → ℝ) (v y : κ → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u v *ᵥ y) = (u ⬝ᵥ x) * (v ⬝ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integrability of the rank-one path integrand `(u ⬝ᵥ x t) * (v ⬝ᵥ y_x(t))` on `[0, T]`. -/
theorem intervalIntegrable_rankOne_term [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ)
    (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) :
    IntervalIntegrable (fun t ↦ (u ⬝ᵥ x t) * (v ⬝ᵥ learnerStrategy η B h₀ x t)) volume 0 T := by
  have heq : (fun t ↦ (u ⬝ᵥ x t) * (v ⬝ᵥ learnerStrategy η B h₀ x t)) =
      (fun t ↦ (x t) ⬝ᵥ (Matrix.vecMulVec u v *ᵥ learnerStrategy η B h₀ x t)) := by
    funext t
    exact (dotProduct_vecMulVec_mulVec u (x t) v (learnerStrategy η B h₀ x t)).symm
  rw [heq]
  exact intervalIntegrable_payoff hT η (Matrix.vecMulVec u v) B h₀ hx

/-- **Proposition `prop:decomposition` (Rank-one decomposition)** (`main.tex:199-223`):
for every measurable admissible optimizer strategy `x` in a game with `A + B = u vᵀ`,
`R_cont(x, h⁰, T, A, B) = Φ_η(h⁰) - Φ_η(h_x(T)) + ∫_0^T (uᵀ x(t)) (vᵀ y_x(t)) dt`. -/
theorem rankOne_decomposition [Nonempty κ] {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} (hAB : IsRankOneFactorization A B u v)
    (h₀ : κ → ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    contReward η h₀ T A B x =
      logPartition η h₀ - logPartition η (learnerState B h₀ x T) +
        ∫ t in (0 : ℝ)..T, (u ⬝ᵥ x t) * (v ⬝ᵥ learnerStrategy η B h₀ x t) := by
  -- Step 1: Rewrite `x(t)ᵀ A y(t) = -x(t)ᵀ B y(t) + (uᵀ x(t))(vᵀ y(t))`.
  have hA : A = Matrix.vecMulVec u v - B := eq_sub_of_add_eq hAB
  have hpt (t : ℝ) :
      (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t) =
        -(x t ⬝ᵥ (B *ᵥ learnerStrategy η B h₀ x t)) +
          (u ⬝ᵥ x t) * (v ⬝ᵥ learnerStrategy η B h₀ x t) := by
    rw [hA, Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec]
    ring
  have hBint := intervalIntegrable_payoff hT η B B h₀ hx
  have hRint := intervalIntegrable_rankOne_term hT η B h₀ u v hx
  -- Step 2: `t ↦ Φ_η(h_x(t))` is Lipschitz on `[0, T]`, hence absolutely continuous.
  set f : ℝ → ℝ := fun t ↦ logPartition η (learnerState B h₀ x t)
  set KB : NNReal := (∑ i : ι, ∑ j : κ, |B i j|).toNNReal
  have hlip_h : LipschitzOnWith (KB * 1) (learnerState B h₀ x) (uIcc (0 : ℝ) T) := by
    rw [uIcc_of_le hT]
    exact (lipschitzWith_affineState B h₀).comp_lipschitzOnWith (lipschitzOnWith_cumPlay hx)
  have hlip_f : LipschitzOnWith (1 * (KB * 1)) f (uIcc (0 : ℝ) T) :=
    (lipschitzWith_logPartition hη).comp_lipschitzOnWith hlip_h
  have hac_f : AbsolutelyContinuousOnInterval f 0 T := hlip_f.absolutelyContinuousOnInterval
  -- Step 3: Compute `deriv f t = x(t)ᵀ B y_x(t)` a.e. on `[0, T]` via Lebesgue differentiation.
  have hae_deriv : ∀ᵐ t, t ∈ uIcc (0 : ℝ) T →
      HasDerivAt f (x t ⬝ᵥ (B *ᵥ learnerStrategy η B h₀ x t)) t := by
    filter_upwards [ae_hasDerivAt_cumPlay hT hx] with t ht htmem
    have hstate : HasDerivAt (learnerState B h₀ x) (Bᵀ *ᵥ x t) t := by
      rw [hasDerivAt_pi]
      intro j
      have hcoord : (fun s ↦ learnerState B h₀ x s j) =
          (fun s ↦ h₀ j + ∑ i : ι, B i j * cumPlay x s i) := by
        funext s
        simp [learnerState, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hcoord]
      have hterm (i : ι) : HasDerivAt (fun s ↦ B i j * cumPlay x s i) (B i j * x t i) t :=
        ((hasDerivAt_pi.1 (ht htmem) i).const_mul (B i j))
      have hsum : HasDerivAt (fun s ↦ ∑ i : ι, B i j * cumPlay x s i)
          (∑ i : ι, B i j * x t i) t := by
        simpa only [Finset.sum_fn] using HasDerivAt.fun_sum fun i _ ↦ hterm i
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hsum.const_add (h₀ j)
    have hcomp := (hasFDerivAt_logPartition hη (learnerState B h₀ x t)).comp_hasDerivAt t hstate
    have hdot : (Bᵀ *ᵥ x t) ⬝ᵥ softmax η (learnerState B h₀ x t) =
        x t ⬝ᵥ (B *ᵥ softmax η (learnerState B h₀ x t)) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    simpa only [f, Function.comp_def, dotCLM_apply, learnerStrategy, hdot] using hcomp
  have hint_deriv : ∫ t in (0 : ℝ)..T, x t ⬝ᵥ (B *ᵥ learnerStrategy η B h₀ x t) = f T - f 0 := by
    have hae_eq : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
        deriv f t = x t ⬝ᵥ (B *ᵥ learnerStrategy η B h₀ x t) := by
      filter_upwards [hae_deriv] with t ht htmem
      exact (ht (uIoc_subset_uIcc htmem)).deriv
    rw [← intervalIntegral.integral_congr_ae hae_eq]
    exact hac_f.integral_deriv_eq_sub
  -- Step 4: Combine via linearity of the interval integral.
  have hcont_eq : contReward η h₀ T A B x =
      -(∫ t in (0 : ℝ)..T, x t ⬝ᵥ (B *ᵥ learnerStrategy η B h₀ x t)) +
        ∫ t in (0 : ℝ)..T, (u ⬝ᵥ x t) * (v ⬝ᵥ learnerStrategy η B h₀ x t) := by
    simp only [contReward, hpt]
    have hneg : IntervalIntegrable
        (fun t ↦ -(x t ⬝ᵥ (B *ᵥ learnerStrategy η B h₀ x t))) volume 0 T := hBint.neg
    rw [intervalIntegral.integral_add hneg hRint, intervalIntegral.integral_neg]
  rw [hcont_eq, hint_deriv]
  simp only [f, learnerState_zero]
  ring

/-- Path-integral form of Proposition `prop:decomposition` (`eq:path-form`, `main.tex:239-242`). -/
theorem rankOne_decomposition_field [Nonempty κ] {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} (hAB : IsRankOneFactorization A B u v)
    (h₀ : κ → ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    contReward η h₀ T A B x =
      logPartition η h₀ - logPartition η (h₀ + Bᵀ *ᵥ cumPlay x T) +
        ∫ t in (0 : ℝ)..T, (u ⬝ᵥ x t) * rankOneField η B h₀ v (cumPlay x t) :=
  rankOne_decomposition hη hT hAB h₀ hx

end StrategyDynamics

section ValueAPI

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Uniform bound on `|contReward|` for any admissible strategy. -/
theorem abs_contReward_le [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    |contReward η h₀ T A B x| ≤ (∑ i : ι, ∑ j : κ, |A i j|) * T := by
  rw [contReward]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) T,
      ‖(x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)‖ ≤ ∑ i : ι, ∑ j : κ, |A i j| := by
    intro t ht
    rw [uIoc_of_le hT] at ht
    rw [Real.norm_eq_abs]
    exact abs_payoff_le_sum_abs A (hx.2 t ⟨ht.1.le, ht.2⟩) (isMixedStrategy_softmax η _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] using h

/-- The set of achievable continuous-time rewards is bounded above. -/
theorem bddAbove_contReward [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) :
    BddAbove {r : ℝ | ∃ x : ℝ → ι → ℝ, IsAdmissibleStrategy T x ∧
      r = contReward η h₀ T A B x} := by
  refine ⟨(∑ i : ι, ∑ j : κ, |A i j|) * T, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans (abs_contReward_le hT η h₀ A B hx)

/-- The set of constant-strategy rewards is bounded above. -/
theorem bddAbove_constReward [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) :
    BddAbove {r : ℝ | ∃ w : ι → ℝ, IsMixedStrategy w ∧
      r = contReward η h₀ T A B (constStrategy w)} := by
  refine (bddAbove_contReward hT η h₀ A B).mono ?_
  rintro r ⟨w, hw, rfl⟩
  exact ⟨constStrategy w, isAdmissibleStrategy_constStrategy hw, rfl⟩

/-- Nonemptiness of the set of constant-strategy rewards. -/
theorem nonempty_constReward [Nonempty ι] (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) :
    {r : ℝ | ∃ w : ι → ℝ, IsMixedStrategy w ∧
      r = contReward η h₀ T A B (constStrategy w)}.Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨_, Pi.single i₀ 1, isMixedStrategy_single i₀, rfl⟩

/-- Nonemptiness of the set of admissible-strategy rewards. -/
theorem nonempty_contReward [Nonempty ι] (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) :
    {r : ℝ | ∃ x : ℝ → ι → ℝ, IsAdmissibleStrategy T x ∧
      r = contReward η h₀ T A B x}.Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨_, constStrategy (Pi.single i₀ 1),
    isAdmissibleStrategy_constStrategy (isMixedStrategy_single i₀), rfl⟩

/-- Any admissible strategy earns at most `optContValue`. -/
theorem contReward_le_optContValue [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    contReward η h₀ T A B x ≤ optContValue η h₀ T A B :=
  le_csSup (bddAbove_contReward hT η h₀ A B) ⟨x, hx, rfl⟩

/-- Any constant mixed strategy earns at most `optConstValue`. -/
theorem constReward_le_optConstValue [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) {w : ι → ℝ} (hw : IsMixedStrategy w) :
    contReward η h₀ T A B (constStrategy w) ≤ optConstValue η h₀ T A B :=
  le_csSup (bddAbove_constReward hT η h₀ A B) ⟨w, hw, rfl⟩

/-- Constant-strategy optimum is at most general optimum. -/
theorem optConstValue_le_optContValue [Nonempty ι] [Nonempty κ] {T : ℝ} (hT : 0 ≤ T)
    (η : ℝ) (h₀ : κ → ℝ) (A B : Matrix ι κ ℝ) :
    optConstValue η h₀ T A B ≤ optContValue η h₀ T A B := by
  refine csSup_le_csSup (bddAbove_contReward hT η h₀ A B) (nonempty_constReward η h₀ T A B) ?_
  rintro r ⟨w, hw, rfl⟩
  exact ⟨constStrategy w, isAdmissibleStrategy_constStrategy hw, rfl⟩

/-- Upper-bound characterization of `optContValue`. -/
theorem optContValue_le [Nonempty ι] (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) {c : ℝ}
    (hc : ∀ x : ℝ → ι → ℝ, IsAdmissibleStrategy T x → contReward η h₀ T A B x ≤ c) :
    optContValue η h₀ T A B ≤ c :=
  csSup_le (nonempty_contReward η h₀ T A B) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hc x hx

/-- Upper-bound characterization of `optConstValue`. -/
theorem optConstValue_le [Nonempty ι] (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) {c : ℝ}
    (hc : ∀ w : ι → ℝ, IsMixedStrategy w → contReward η h₀ T A B (constStrategy w) ≤ c) :
    optConstValue η h₀ T A B ≤ c :=
  csSup_le (nonempty_constReward η h₀ T A B) fun _ ⟨w, hw, hr⟩ ↦ hr ▸ hc w hw

/-- For payoff matrices with entries in `[0, 1]`, every admissible strategy earns in `[0, T]`. -/
theorem contReward_bounds_of_unit_entries [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ)
    (h₀ : κ → ℝ) {A B : Matrix ι κ ℝ} (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    0 ≤ contReward η h₀ T A B x ∧ contReward η h₀ T A B x ≤ T := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t) ∧
        (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t) ≤ 1 := by
    intro t ht
    have hxt := hx.2 t ht
    have hyt := isMixedStrategy_softmax η (learnerState B h₀ x t)
    constructor
    · simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hxt.nonneg i)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA0 i j) (hyt.nonneg j))
    · simp only [dotProduct, Matrix.mulVec]
      calc ∑ i, x t i * ∑ j, A i j * learnerStrategy η B h₀ x t j
          ≤ ∑ i, x t i * ∑ j, 1 * learnerStrategy η B h₀ x t j := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hxt.nonneg i)
            exact Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hA1 i j) (hyt.nonneg j)
        _ = ∑ i, x t i * 1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [one_mul, learnerStrategy, hyt.sum_eq_one]
        _ = 1 := by simp only [mul_one, hxt.sum_eq_one]
  refine ⟨?_, ?_⟩
  · rw [contReward]
    exact intervalIntegral.integral_nonneg hT fun t ht ↦ (hpt t ht).1
  · rw [contReward]
    have hle := intervalIntegral.integral_mono_on hT
      (intervalIntegrable_payoff hT η A B h₀ hx) intervalIntegrable_const
      (fun t ht ↦ (hpt t ht).2)
    simpa [intervalIntegral.integral_const] using hle

/-- For payoff matrices with entries in `[0, 1]`, both `optContValue` and `optConstValue`
lie in `[0, T]`. -/
theorem optContValue_bounds_of_unit_entries [Nonempty ι] [Nonempty κ] {T : ℝ} (hT : 0 ≤ T)
    (η : ℝ) (h₀ : κ → ℝ) {A B : Matrix ι κ ℝ} (hA0 : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i j, A i j ≤ 1) :
    (0 ≤ optContValue η h₀ T A B ∧ optContValue η h₀ T A B ≤ T) ∧
      (0 ≤ optConstValue η h₀ T A B ∧ optConstValue η h₀ T A B ≤ T) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hw := isMixedStrategy_single i₀
  have hconst_nn : 0 ≤ optConstValue η h₀ T A B :=
    (contReward_bounds_of_unit_entries hT η h₀ hA0 hA1
      (isAdmissibleStrategy_constStrategy hw)).1.trans
      (constReward_le_optConstValue hT η h₀ A B hw)
  have hcont_nn : 0 ≤ optContValue η h₀ T A B :=
    hconst_nn.trans (optConstValue_le_optContValue hT η h₀ A B)
  have hcont_le : optContValue η h₀ T A B ≤ T :=
    optContValue_le η h₀ T A B fun x hx ↦
      (contReward_bounds_of_unit_entries hT η h₀ hA0 hA1 hx).2
  have hconst_le : optConstValue η h₀ T A B ≤ T :=
    (optConstValue_le_optContValue hT η h₀ A B).trans hcont_le
  exact ⟨⟨hcont_nn, hcont_le⟩, ⟨hconst_nn, hconst_le⟩⟩

end ValueAPI

section ReindexShiftScale

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- Reindexing rows and columns by equivalences preserves `contReward`. -/
theorem contReward_submatrix (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) (x : ℝ → ι → ℝ) :
    contReward η (h₀ ∘ e₂) T (A.submatrix e₁ e₂) (B.submatrix e₁ e₂) (fun t i' ↦ x t (e₁ i')) =
      contReward η h₀ T A B x := by
  simp only [contReward]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hcum : cumPlay (fun s i' ↦ x s (e₁ i')) t = fun i' ↦ cumPlay x t (e₁ i') := rfl
  have hstate : learnerState (B.submatrix e₁ e₂) (h₀ ∘ e₂) (fun s i' ↦ x s (e₁ i')) t =
      fun j' ↦ learnerState B h₀ x t (e₂ j') := by
    funext j'
    simp only [learnerState, hcum, Pi.add_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.submatrix_apply]
    congr 1
    exact Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl
  have hstrat : learnerStrategy η (B.submatrix e₁ e₂) (h₀ ∘ e₂) (fun s i' ↦ x s (e₁ i')) t =
      fun j' ↦ learnerStrategy η B h₀ x t (e₂ j') := by
    funext j'
    simp only [learnerStrategy, hstate, softmax]
    congr 1
    exact Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl
  rw [hstrat]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  refine (Fintype.sum_equiv e₁ _ _ fun i' ↦ ?_)
  congr 1
  exact Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl

/-- Pulling back a mixed strategy along an equivalence preserves `IsMixedStrategy`. -/
theorem isMixedStrategy_comp_equiv (e : ι' ≃ ι) {w : ι → ℝ} (hw : IsMixedStrategy w) :
    IsMixedStrategy (w ∘ e) :=
  isMixedStrategy_iff.2 ⟨fun i' ↦ hw.nonneg (e i'),
    (Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans hw.sum_eq_one⟩

/-- Pulling back an admissible strategy along an equivalence preserves admissibility. -/
theorem isAdmissibleStrategy_comp_equiv (e : ι' ≃ ι) {T : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) :
    IsAdmissibleStrategy T (fun t i' ↦ x t (e i')) := by
  refine ⟨Measurable.of_eval fun i' ↦ (continuous_apply (e i')).measurable.comp hx.1,
    fun t ht ↦ isMixedStrategy_comp_equiv e (hx.2 t ht)⟩

/-- Reindexing rows and columns preserves `optContValue`. -/
theorem optContValue_submatrix (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) :
    optContValue η (h₀ ∘ e₂) T (A.submatrix e₁ e₂) (B.submatrix e₁ e₂) =
      optContValue η h₀ T A B := by
  simp only [optContValue]
  congr 1
  ext r
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨fun t i ↦ x' t (e₁.symm i), isAdmissibleStrategy_comp_equiv e₁.symm hx', ?_⟩
    have h := contReward_submatrix e₁ e₂ η h₀ T A B (fun t i ↦ x' t (e₁.symm i))
    simpa only [Equiv.symm_apply_apply] using h
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun t i' ↦ x t (e₁ i'), isAdmissibleStrategy_comp_equiv e₁ hx,
      (contReward_submatrix e₁ e₂ η h₀ T A B x).symm⟩

/-- Reindexing rows and columns preserves `optConstValue`. -/
theorem optConstValue_submatrix (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (η : ℝ) (h₀ : κ → ℝ) (T : ℝ)
    (A B : Matrix ι κ ℝ) :
    optConstValue η (h₀ ∘ e₂) T (A.submatrix e₁ e₂) (B.submatrix e₁ e₂) =
      optConstValue η h₀ T A B := by
  simp only [optConstValue]
  congr 1
  ext r
  constructor
  · rintro ⟨w', hw', rfl⟩
    refine ⟨w' ∘ e₁.symm, isMixedStrategy_comp_equiv e₁.symm hw', ?_⟩
    have h := contReward_submatrix e₁ e₂ η h₀ T A B (constStrategy (w' ∘ e₁.symm))
    have hfun : (fun (t : ℝ) i' ↦ constStrategy (w' ∘ e₁.symm) t (e₁ i')) = constStrategy w' := by
      funext _ i'; simp [constStrategy]
    rw [hfun] at h
    exact h
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w ∘ e₁, isMixedStrategy_comp_equiv e₁ hw, ?_⟩
    have h := (contReward_submatrix e₁ e₂ η h₀ T A B (constStrategy w)).symm
    have hfun : (fun (t : ℝ) i' ↦ constStrategy w t (e₁ i')) = constStrategy (w ∘ e₁) := by
      funext _ i'; simp [constStrategy]
    rw [hfun] at h
    exact h

/-- Adding a constant matrix `c • J` to `B` leaves `learnerStrategy` unchanged on `[0, T]`
(`main.tex:633`). -/
theorem learnerStrategy_add_const_B {T : ℝ} (η c : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    learnerStrategy η (B + Matrix.of fun _ _ ↦ c) h₀ x t = learnerStrategy η B h₀ x t := by
  simp only [learnerStrategy, learnerState]
  have hshift : h₀ + (B + Matrix.of fun _ _ ↦ c)ᵀ *ᵥ cumPlay x t =
      fun j ↦ (h₀ + Bᵀ *ᵥ cumPlay x t) j + c * t := by
    funext j
    simp only [Pi.add_apply, Matrix.transpose_add, Matrix.add_mulVec, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, ← Finset.mul_sum, cumPlay_sum hx ht0 htT]
    ring
  rw [hshift, softmax_add_const]

/-- Shifting `A` by `c_A • J` and `B` by `c_B • J` shifts `contReward` by `c_A * T`
(`main.tex:633-637`). -/
theorem contReward_add_const [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η cA cB : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) :
    contReward η h₀ T (A + Matrix.of fun _ _ ↦ cA) (B + Matrix.of fun _ _ ↦ cB) x =
      contReward η h₀ T A B x + cA * T := by
  have hpt : EqOn (fun t ↦ (x t) ⬝ᵥ
        ((A + Matrix.of fun _ _ ↦ cA) *ᵥ
          learnerStrategy η (B + Matrix.of fun _ _ ↦ cB) h₀ x t))
      (fun t ↦ (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t) + cA) (uIcc (0 : ℝ) T) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le hT] at ht
    rw [learnerStrategy_add_const_B η cB B h₀ hx ht.1 ht.2, Matrix.add_mulVec, dotProduct_add]
    congr 1
    have hxt := hx.2 t ht
    have hyt := isMixedStrategy_softmax η (learnerState B h₀ x t)
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, ← Finset.mul_sum,
      learnerStrategy, hyt.sum_eq_one, mul_one, ← Finset.sum_mul, hxt.sum_eq_one, one_mul]
  rw [contReward, intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add (intervalIntegrable_payoff hT η A B h₀ hx)
      intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [contReward, sub_zero, smul_eq_mul, mul_comm]

/-- Shifting `A` by `c_A • J` and `B` by `c_B • J` shifts `optContValue` by `c_A * T`. -/
theorem optContValue_add_const [Nonempty ι] [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η cA cB : ℝ)
    (h₀ : κ → ℝ) (A B : Matrix ι κ ℝ) :
    optContValue η h₀ T (A + Matrix.of fun _ _ ↦ cA) (B + Matrix.of fun _ _ ↦ cB) =
      optContValue η h₀ T A B + cA * T := by
  refine le_antisymm ?_ ?_
  · refine optContValue_le _ _ _ _ _ fun x hx ↦ ?_
    rw [contReward_add_const hT η cA cB h₀ A B hx]
    linarith [contReward_le_optContValue hT η h₀ A B hx]
  · have hle : optContValue η h₀ T A B ≤
        optContValue η h₀ T (A + Matrix.of fun _ _ ↦ cA)
          (B + Matrix.of fun _ _ ↦ cB) - cA * T := by
      refine optContValue_le _ _ _ _ _ fun x hx ↦ ?_
      have h := contReward_le_optContValue hT η h₀
        (A + Matrix.of fun _ _ ↦ cA) (B + Matrix.of fun _ _ ↦ cB) hx
      rw [contReward_add_const hT η cA cB h₀ A B hx] at h
      linarith
    linarith

/-- Shifting `A` by `c_A • J` and `B` by `c_B • J` shifts `optConstValue` by `c_A * T`. -/
theorem optConstValue_add_const [Nonempty ι] [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η cA cB : ℝ)
    (h₀ : κ → ℝ) (A B : Matrix ι κ ℝ) :
    optConstValue η h₀ T (A + Matrix.of fun _ _ ↦ cA) (B + Matrix.of fun _ _ ↦ cB) =
      optConstValue η h₀ T A B + cA * T := by
  refine le_antisymm ?_ ?_
  · refine optConstValue_le _ _ _ _ _ fun w hw ↦ ?_
    rw [contReward_add_const hT η cA cB h₀ A B (isAdmissibleStrategy_constStrategy hw)]
    linarith [constReward_le_optConstValue hT η h₀ A B hw]
  · have hle : optConstValue η h₀ T A B ≤
        optConstValue η h₀ T (A + Matrix.of fun _ _ ↦ cA)
          (B + Matrix.of fun _ _ ↦ cB) - cA * T := by
      refine optConstValue_le _ _ _ _ _ fun w hw ↦ ?_
      have h := constReward_le_optConstValue hT η h₀
        (A + Matrix.of fun _ _ ↦ cA) (B + Matrix.of fun _ _ ↦ cB) hw
      rw [contReward_add_const hT η cA cB h₀ A B (isAdmissibleStrategy_constStrategy hw)] at h
      linarith
    linarith

/-- Time-rescaling invariance (`eq:scaling-value`, `main.tex:649-656`): scaling payoffs by `C⁻¹`
and horizon by `C > 0` via `xBar(t) = x(t / C)` leaves `contReward` unchanged. -/
theorem contReward_timeScale {C T : ℝ} (hC : 0 < C) (η : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) (x : ℝ → ι → ℝ) :
    contReward η h₀ (C * T) (C⁻¹ • A) (C⁻¹ • B) (fun t ↦ x (t / C)) =
      contReward η h₀ T A B x := by
  have hcum (t : ℝ) : cumPlay (fun s ↦ x (s / C)) t = C • cumPlay x (t / C) := by
    funext i
    simp only [cumPlay_apply, Pi.smul_apply, smul_eq_mul]
    have hcomp := intervalIntegral.integral_comp_div (f := fun u ↦ x u i) (a := (0 : ℝ)) (b := t)
      hC.ne'
    simpa only [zero_div, smul_eq_mul] using hcomp
  have hstate (t : ℝ) : learnerState (C⁻¹ • B) h₀ (fun s ↦ x (s / C)) t =
      learnerState B h₀ x (t / C) := by
    simp only [learnerState, hcum, Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
  have hstrat (t : ℝ) : learnerStrategy η (C⁻¹ • B) h₀ (fun s ↦ x (s / C)) t =
      learnerStrategy η B h₀ x (t / C) := by
    simp only [learnerStrategy, hstate]
  simp only [contReward, hstrat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_div
    (f := fun u ↦ (x u) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x u)) (a := (0 : ℝ)) (b := C * T) hC.ne'
  rw [hcomp, zero_div, mul_div_cancel_left₀ T hC.ne', smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hC.ne', one_mul]

/-- Time-rescaling invariance for `optContValue` (`eq:scaling-value`, `main.tex:652`). -/
theorem optContValue_timeScale {C T : ℝ} (hC : 0 < C) (η : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) :
    optContValue η h₀ (C * T) (C⁻¹ • A) (C⁻¹ • B) = optContValue η h₀ T A B := by
  simp only [optContValue]
  congr 1
  ext r
  constructor
  · rintro ⟨xBar, hxBar, rfl⟩
    refine ⟨fun u ↦ xBar (C * u), ?_, ?_⟩
    · refine ⟨hxBar.1.comp (measurable_const.mul measurable_id), fun u hu ↦ hxBar.2 (C * u) ?_⟩
      exact ⟨mul_nonneg hC.le hu.1, mul_le_mul_of_nonneg_left hu.2 hC.le⟩
    · have h := contReward_timeScale (T := T) hC η h₀ A B (fun u ↦ xBar (C * u))
      have hfun : (fun t ↦ xBar (C * (t / C))) = xBar := by
        funext t; rw [mul_div_cancel₀ t hC.ne']
      rwa [hfun] at h
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun t ↦ x (t / C), ?_, (contReward_timeScale (T := T) hC η h₀ A B x).symm⟩
    refine ⟨hx.1.comp (measurable_id.div_const C), fun t ht ↦ hx.2 (t / C) ?_⟩
    exact ⟨div_nonneg ht.1 hC.le, (div_le_iff₀ hC).2 (by linarith [ht.2])⟩

/-- Time-rescaling invariance for `optConstValue` (`eq:scaling-value`, `main.tex:652`). -/
theorem optConstValue_timeScale {C T : ℝ} (hC : 0 < C) (η : ℝ) (h₀ : κ → ℝ)
    (A B : Matrix ι κ ℝ) :
    optConstValue η h₀ (C * T) (C⁻¹ • A) (C⁻¹ • B) = optConstValue η h₀ T A B := by
  simp only [optConstValue]
  congr 1
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    have h := contReward_timeScale (T := T) hC η h₀ A B (constStrategy w)
    have hfun : (fun t ↦ constStrategy w (t / C)) = constStrategy w := rfl
    rw [hfun] at h
    exact h
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    have h := (contReward_timeScale (T := T) hC η h₀ A B (constStrategy w)).symm
    have hfun : (fun t ↦ constStrategy w (t / C)) = constStrategy w := rfl
    rw [hfun] at h
    exact h

end ReindexShiftScale

end Papers.arxiv_2608_18067
