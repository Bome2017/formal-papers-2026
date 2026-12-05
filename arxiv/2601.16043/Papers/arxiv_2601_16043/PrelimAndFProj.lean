module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "A Second-Order Dynamical
   System for Solving Generalized Inverse Mixed Variational Inequality problems",
   arXiv:2601.16043, https://arxiv.org/abs/2601.16043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.InverseVariationalInequality
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.Basic
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Preliminaries, Generalized $f$-Projection, and Residual Operator Estimates

Formalization of Sections 1 and 2 of Nam Van Tran, *"A Second-Order Dynamical System for Solving
Generalized Inverse Mixed Variational Inequality problems"* (`arXiv:2601.16043`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Product space `WithLp 2 (H × H)` (`prodL2Inner_apply`, `prodL2Norm_sq`, `prodL2Norm_le`) and
  locally integrable nonnegative schedules (`IsLocallyIntegrableNonneg`).
- Operator regularity (`GameTheory.IsMonotoneOperatorOn`,
  `GameTheory.IsStronglyMonotoneOperatorOn`, `IsPairStronglyMonotoneOn`, `IsLipschitzOn`) and
  bridges to `MonotoneOperator.IsPairStronglyMonotone`, `LipschitzWith`, and `LipschitzOnWith`.
- Proper convex lower-semicontinuous functionals (`IsProperConvexLscOn`), `⊤`-extension
  (`extendToTop`), `VariationalAnalysis.InGamma0` bridge (`inGamma0_extendToTop`), GIMVIP solutions
  (`IsGIMVIPSol`), generalized $f$-projection (`genFProj`), unique argmin characterization
  (`eq_genFProj_iff_isMinOn`), and reduction to `GameTheory.hilbertProjection` for `f = 0`.
- Residual operator `residualOpA`, fixed-point characterization of `IsGIMVIPSol`, Lipschitzness,
  repaired strong monotonicity modulus `aCorr` (with $\beta^2$ instead of $\beta$ and global
  `Set.univ` assumptions), repaired Lemma 2.6 estimates, and Zarantonello unique existence.

## Source correspondence & formalization notes

- Section 2 (`sec.prelim`): Def 2.1–2.3, `\eqref{pt10}`, `genFProj`, Lemma 2.4 (`lm2.1`),
  Proposition 2.5, and repaired Lemma 2.6 (`\eqref{dna}`, `\eqref{pt23}`, `\eqref{pt23n}`,
  `\eqref{pt24}`).
- Formalization notes: Lemma 2.4(i) fails for non-constant `f` (proved here in the constant-`f`
  case); Proposition 2.5 omits `0 < γ` and writes `w*` for `g(w*)` in its proof; Lemma 2.6
  requires closedness of `K`, global (`Set.univ`) operator hypotheses, and `\beta^2` in place of
  `\beta` in `aCorr`.
-/

public section

namespace Papers.arxiv_2601_16043

open MeasureTheory Set
open scoped InnerProductSpace NNReal

section ProductAndLloc

/-- Inner product on the $L^2$ product space `WithLp 2 (H × H)`. -/
theorem prodL2Inner_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y x' y' : H) :
    ⟪WithLp.toLp 2 (x, y), WithLp.toLp 2 (x', y')⟫_ℝ = ⟪x, x'⟫_ℝ + ⟪y, y'⟫_ℝ := rfl

/-- Squared norm on the $L^2$ product space `WithLp 2 (H × H)`. -/
theorem prodL2Norm_sq {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, y))

/-- Triangle bound `‖(x, y)‖ ≤ ‖x‖ + ‖y‖` on `WithLp 2 (H × H)`. -/
theorem prodL2Norm_le {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  have hnonneg : 0 ≤ ‖x‖ + ‖y‖ := add_nonneg (norm_nonneg x) (norm_nonneg y)
  have hsq : ‖WithLp.toLp 2 (x, y)‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [prodL2Norm_sq]; nlinarith [norm_nonneg x, norm_nonneg y]
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, y))]

/-- A function `φ : ℝ → ℝ` is locally integrable and nonnegative on `[0, ∞)`. -/
@[expose] def IsLocallyIntegrableNonneg (φ : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ φ t) ∧ ∀ c > 0, IntegrableOn φ (Set.Icc 0 c)

/-- Definitional unfolding of `IsLocallyIntegrableNonneg`. -/
theorem isLocallyIntegrableNonneg_def (φ : ℝ → ℝ) :
    IsLocallyIntegrableNonneg φ = ((∀ t ≥ 0, 0 ≤ φ t) ∧ ∀ c > 0, IntegrableOn φ (Set.Icc 0 c)) :=
  rfl

/-- Equivalence characterizing `IsLocallyIntegrableNonneg`. -/
@[simp, grind =]
theorem isLocallyIntegrableNonneg_iff {φ : ℝ → ℝ} :
    IsLocallyIntegrableNonneg φ ↔
      (∀ t ≥ 0, 0 ≤ φ t) ∧ ∀ c > 0, IntegrableOn φ (Set.Icc 0 c) := Iff.rfl

/-- Nonnegativity on `[0, ∞)` from `IsLocallyIntegrableNonneg`. -/
theorem IsLocallyIntegrableNonneg.nonneg {φ : ℝ → ℝ} (h : IsLocallyIntegrableNonneg φ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t := h.1 t ht

/-- Local integrability on `[0, c]` (`c > 0`) from `IsLocallyIntegrableNonneg`. -/
theorem IsLocallyIntegrableNonneg.integrableOn {φ : ℝ → ℝ} (h : IsLocallyIntegrableNonneg φ)
    {c : ℝ} (hc : 0 < c) : IntegrableOn φ (Set.Icc 0 c) := h.2 c hc

/-- Integrability on `[a, b]` (`0 ≤ a`) from `IsLocallyIntegrableNonneg`. -/
theorem IsLocallyIntegrableNonneg.integrableOn_Icc {φ : ℝ → ℝ} (h : IsLocallyIntegrableNonneg φ)
    {a b : ℝ} (ha : 0 ≤ a) : IntegrableOn φ (Set.Icc a b) :=
  (h.integrableOn (by positivity : 0 < max b 1)).mono_set
    fun _ ht ↦ ⟨ha.trans ht.1, ht.2.trans (le_max_left b 1)⟩

/-- Interval integrability on `a..b` (`0 ≤ a`, `0 ≤ b`) from `IsLocallyIntegrableNonneg`. -/
theorem IsLocallyIntegrableNonneg.intervalIntegrable {φ : ℝ → ℝ}
    (h : IsLocallyIntegrableNonneg φ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable φ volume a b := by
  rw [intervalIntegrable_iff]
  exact (h.integrableOn (by positivity : 0 < max a b + 1)).mono_set fun _ ht ↦
    ⟨(le_min ha hb).trans ht.1.le, ht.2.trans (by linarith)⟩

end ProductAndLloc

section OperatorRegularity

open PaperLib

/-- `α`-strong coupled monotonicity of `(T, g)` on `K`. -/
@[expose] def IsPairStronglyMonotoneOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (α : ℝ) (T g : H → H) : Prop :=
  ∀ w ∈ K, ∀ v ∈ K, α * ‖w - v‖ ^ 2 ≤ ⟪T w - T v, g w - g v⟫_ℝ

/-- Definitional unfolding of `IsPairStronglyMonotoneOn`. -/
theorem isPairStronglyMonotoneOn_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Set H) (α : ℝ) (T g : H → H) :
    IsPairStronglyMonotoneOn K α T g =
      (∀ w ∈ K, ∀ v ∈ K, α * ‖w - v‖ ^ 2 ≤ ⟪T w - T v, g w - g v⟫_ℝ) := rfl

/-- Equivalence characterizing `IsPairStronglyMonotoneOn`. -/
@[simp, grind =]
theorem isPairStronglyMonotoneOn_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {α : ℝ} {T g : H → H} :
    IsPairStronglyMonotoneOn K α T g ↔
      ∀ w ∈ K, ∀ v ∈ K, α * ‖w - v‖ ^ 2 ≤ ⟪T w - T v, g w - g v⟫_ℝ := Iff.rfl

/-- Bridge from `IsPairStronglyMonotoneOn Set.univ` to `MonotoneOperator.IsPairStronglyMonotone`. -/
theorem isPairStronglyMonotoneOn_univ_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : ℝ} {T g : H → H} :
    IsPairStronglyMonotoneOn Set.univ α T g ↔ MonotoneOperator.IsPairStronglyMonotone α T g := by
  simp [isPairStronglyMonotoneOn_iff, MonotoneOperator.isPairStronglyMonotone_iff]

/-- Reduction of `IsPairStronglyMonotoneOn K α T id` to
`GameTheory.IsStronglyMonotoneOperatorOn`. -/
theorem isPairStronglyMonotoneOn_id_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {α : ℝ} {T : H → H} :
    IsPairStronglyMonotoneOn K α T id ↔ GameTheory.IsStronglyMonotoneOperatorOn K α T := by
  simp [isPairStronglyMonotoneOn_iff, GameTheory.isStronglyMonotoneOperatorOn_iff]

/-- `η`-Lipschitz continuity of `T : H → H` on `K`. -/
@[expose] def IsLipschitzOn {H : Type*} [SeminormedAddCommGroup H] (K : Set H) (η : ℝ)
    (T : H → H) : Prop := ∀ w ∈ K, ∀ v ∈ K, ‖T w - T v‖ ≤ η * ‖w - v‖

/-- Definitional unfolding of `IsLipschitzOn`. -/
theorem isLipschitzOn_def {H : Type*} [SeminormedAddCommGroup H] (K : Set H) (η : ℝ)
    (T : H → H) : IsLipschitzOn K η T = (∀ w ∈ K, ∀ v ∈ K, ‖T w - T v‖ ≤ η * ‖w - v‖) := rfl

/-- Equivalence characterizing `IsLipschitzOn`. -/
@[simp, grind =]
theorem isLipschitzOn_iff {H : Type*} [SeminormedAddCommGroup H] {K : Set H} {η : ℝ}
    {T : H → H} : IsLipschitzOn K η T ↔ ∀ w ∈ K, ∀ v ∈ K, ‖T w - T v‖ ≤ η * ‖w - v‖ := Iff.rfl

/-- Bridge from `IsLipschitzOn Set.univ` (`0 ≤ η`) to `LipschitzWith`. -/
theorem isLipschitzOn_univ_iff_lipschitzWith {H : Type*} [SeminormedAddCommGroup H] {η : ℝ}
    (hη : 0 ≤ η) {T : H → H} :
    IsLipschitzOn Set.univ η T ↔ LipschitzWith η.toNNReal T := by
  rw [isLipschitzOn_iff, lipschitzWith_iff_dist_le_mul]
  simp [Real.coe_toNNReal η hη, dist_eq_norm]

/-- Bridge from `IsLipschitzOn` (`0 ≤ η`) to `LipschitzOnWith`. -/
theorem isLipschitzOn_iff_lipschitzOnWith {H : Type*} [SeminormedAddCommGroup H] {K : Set H}
    {η : ℝ} (hη : 0 ≤ η) {T : H → H} :
    IsLipschitzOn K η T ↔ LipschitzOnWith η.toNNReal T K := by
  rw [isLipschitzOn_iff, lipschitzOnWith_iff_dist_le_mul]
  simp [Real.coe_toNNReal η hη, dist_eq_norm]

end OperatorRegularity

section ProperConvexLscAndGIMVIP

/-- Proper, convex, and lower semicontinuous functional `f : H → EReal` on `K`. -/
@[expose] def IsProperConvexLscOn {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H]
    (K : Set H) (f : H → EReal) : Prop :=
  (∀ v ∈ K, f v ≠ ⊥) ∧ (∃ v₀ ∈ K, f v₀ ≠ ⊤) ∧
    Convex ℝ {q : H × ℝ | q.1 ∈ K ∧ f q.1 ≤ q.2} ∧ LowerSemicontinuousOn f K

/-- Definitional unfolding of `IsProperConvexLscOn`. -/
theorem isProperConvexLscOn_def {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H]
    (K : Set H) (f : H → EReal) :
    IsProperConvexLscOn K f =
      ((∀ v ∈ K, f v ≠ ⊥) ∧ (∃ v₀ ∈ K, f v₀ ≠ ⊤) ∧
        Convex ℝ {q : H × ℝ | q.1 ∈ K ∧ f q.1 ≤ q.2} ∧ LowerSemicontinuousOn f K) := rfl

/-- Equivalence characterizing `IsProperConvexLscOn`. -/
@[simp, grind =]
theorem isProperConvexLscOn_iff {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H]
    {K : Set H} {f : H → EReal} :
    IsProperConvexLscOn K f ↔
      (∀ v ∈ K, f v ≠ ⊥) ∧ (∃ v₀ ∈ K, f v₀ ≠ ⊤) ∧
        Convex ℝ {q : H × ℝ | q.1 ∈ K ∧ f q.1 ≤ q.2} ∧ LowerSemicontinuousOn f K := Iff.rfl

section ProperAccessors

variable {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H] {K : Set H} {f : H → EReal}

/-- Values of `f` on `K` are never `⊥`. -/
theorem IsProperConvexLscOn.ne_bot (hf : IsProperConvexLscOn K f) (v : H) (hv : v ∈ K) :
    f v ≠ ⊥ := hf.1 v hv
/-- Witness of finiteness on `K`. -/
theorem IsProperConvexLscOn.exists_ne_top (hf : IsProperConvexLscOn K f) :
    ∃ v₀ ∈ K, f v₀ ≠ ⊤ := hf.2.1
/-- Nonemptiness of `K`. -/
theorem IsProperConvexLscOn.nonempty (hf : IsProperConvexLscOn K f) : K.Nonempty :=
  let ⟨v₀, hv₀, _⟩ := hf.exists_ne_top; ⟨v₀, hv₀⟩
/-- Convexity of the restricted real epigraph on `K`. -/
theorem IsProperConvexLscOn.convex_epigraph (hf : IsProperConvexLscOn K f) :
    Convex ℝ {q : H × ℝ | q.1 ∈ K ∧ f q.1 ≤ q.2} := hf.2.2.1
/-- Lower semicontinuity of `f` on `K`. -/
theorem IsProperConvexLscOn.lowerSemicontinuousOn (hf : IsProperConvexLscOn K f) :
    LowerSemicontinuousOn f K := hf.2.2.2

/-- A constant real functional is proper, convex, and l.s.c. on any nonempty convex set `K`. -/
theorem isProperConvexLscOn_const (hKne : K.Nonempty) (hKconv : Convex ℝ K) (c : ℝ) :
    IsProperConvexLscOn K (fun _ : H ↦ (c : EReal)) := by
  refine ⟨fun _ _ ↦ EReal.coe_ne_bot c, let ⟨v₀, hv₀⟩ := hKne; ⟨v₀, hv₀, EReal.coe_ne_top c⟩,
    ?_, lowerSemicontinuousOn_const⟩
  convert hKconv.prod (convex_Ici c) using 1
  ext ⟨x, r⟩; simp [EReal.coe_le_coe_iff]

/-- A real-valued convex lower-semicontinuous function on a nonempty set `K` lifts to
`IsProperConvexLscOn`. -/
theorem isProperConvexLscOn_coe_of_convexOn (hKne : K.Nonempty) {g : H → ℝ}
    (hconv : ConvexOn ℝ K g) (hlsc : LowerSemicontinuousOn g K) :
    IsProperConvexLscOn K (fun v ↦ (g v : EReal)) := by
  refine ⟨fun v _ ↦ EReal.coe_ne_bot (g v),
    let ⟨v₀, hv₀⟩ := hKne; ⟨v₀, hv₀, EReal.coe_ne_top (g v₀)⟩, ?_, ?_⟩
  · convert hconv.convex_epigraph using 1
    ext ⟨x, r⟩; simp [EReal.coe_le_coe_iff]
  · exact continuous_coe_real_ereal.comp_lowerSemicontinuousOn hlsc EReal.coe_strictMono.monotone

end ProperAccessors

/-- Extension of `f : H → EReal` to `H` by `⊤` outside `K`. -/
@[expose] noncomputable def extendToTop {H : Type*} (K : Set H) (f : H → EReal) (v : H) : EReal :=
  by classical exact if v ∈ K then f v else ⊤

/-- Definitional unfolding of `extendToTop`. -/
theorem extendToTop_def {H : Type*} (K : Set H) (f : H → EReal) (v : H) :
    extendToTop K f v = (by classical exact if v ∈ K then f v else ⊤) := rfl
/-- Evaluation of `extendToTop` inside `K`. -/
@[simp] theorem extendToTop_of_mem {H : Type*} {K : Set H} {f : H → EReal} {v : H}
    (hv : v ∈ K) : extendToTop K f v = f v := by classical simp [extendToTop_def, hv]
/-- Evaluation of `extendToTop` outside `K`. -/
@[simp] theorem extendToTop_of_notMem {H : Type*} {K : Set H} {f : H → EReal} {v : H}
    (hv : v ∉ K) : extendToTop K f v = ⊤ := by classical simp [extendToTop_def, hv]

/-- Properness of `extendToTop K f` from `IsProperConvexLscOn K f`. -/
theorem isProperPotential_extendToTop {H : Type*} [TopologicalSpace H] [AddCommMonoid H]
    [SMul ℝ H] {K : Set H} {f : H → EReal} (hf : IsProperConvexLscOn K f) :
    VariationalAnalysis.IsProperPotential (extendToTop K f) := by
  refine ⟨fun v ↦ ?_, let ⟨v₀, hv₀, ht⟩ := hf.exists_ne_top; ⟨v₀, by simpa [hv₀] using ht⟩⟩
  by_cases hv : v ∈ K <;> simp [hv, hf.ne_bot]

/-- Epigraphical convexity of `extendToTop K f` from `IsProperConvexLscOn K f`. -/
theorem convex_epigraph_extendToTop {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H]
    {K : Set H} {f : H → EReal} (hf : IsProperConvexLscOn K f) :
    Convex ℝ {q : H × ℝ | extendToTop K f q.1 ≤ q.2} := by
  convert hf.convex_epigraph using 1
  ext ⟨v, r⟩; by_cases hv : v ∈ K <;> simp [hv]

/-- Lower semicontinuity of `extendToTop K f` when `K` is closed and `IsProperConvexLscOn K f`.
-/
theorem lowerSemicontinuous_extendToTop {H : Type*} [TopologicalSpace H] [AddCommMonoid H]
    [SMul ℝ H] {K : Set H} (hKcl : IsClosed K) {f : H → EReal}
    (hf : IsProperConvexLscOn K f) : LowerSemicontinuous (extendToTop K f) := by
  rw [lowerSemicontinuous_iff_isClosed_epigraph]
  have heq : {p : H × EReal | extendToTop K f p.1 ≤ p.2} =
      {p : H × EReal | p.1 ∈ K ∧ f p.1 ≤ p.2} ∪ {p : H × EReal | (⊤ : EReal) ≤ p.2} := by
    ext ⟨v, r⟩; simp only [Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨hv, hr⟩ ↦ by simpa [hv] using hr) (le_trans le_top)⟩
    by_cases hv : v ∈ K
    · exact Or.inl ⟨hv, by simpa [hv] using h⟩
    · exact Or.inr (by simpa [hv] using h)
  rw [heq]
  exact ((lowerSemicontinuousOn_iff_isClosed_epigraph hKcl).mp hf.lowerSemicontinuousOn).union
    (isClosed_Ici.preimage continuous_snd)

/-- Membership of `extendToTop K f` in `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_extendToTop {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H]
    {K : Set H} (hKcl : IsClosed K) {f : H → EReal} (hf : IsProperConvexLscOn K f) :
    VariationalAnalysis.InGamma0 (extendToTop K f) :=
  ⟨isProperPotential_extendToTop hf, lowerSemicontinuous_extendToTop hKcl hf,
    convex_epigraph_extendToTop hf⟩

/-- Solution predicate for `GIMVIP(K, T, g, f)`: `T w ∈ K`, `f (T w) ≠ ⊤`, and
`f (T w) ≤ ⟪g w, y - T w⟫_ℝ + f y` for all `y ∈ K`. -/
@[expose] def IsGIMVIPSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (T g : H → H) (f : H → EReal) (w : H) : Prop :=
  T w ∈ K ∧ f (T w) ≠ ⊤ ∧ ∀ y ∈ K, f (T w) ≤ (⟪g w, y - T w⟫_ℝ : EReal) + f y

/-- Definitional unfolding of `IsGIMVIPSol`. -/
theorem isGIMVIPSol_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (T g : H → H) (f : H → EReal) (w : H) :
    IsGIMVIPSol K T g f w =
      (T w ∈ K ∧ f (T w) ≠ ⊤ ∧ ∀ y ∈ K, f (T w) ≤ (⟪g w, y - T w⟫_ℝ : EReal) + f y) := rfl

/-- Equivalence characterizing `IsGIMVIPSol`. -/
@[simp, grind =]
theorem isGIMVIPSol_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {T g : H → H} {f : H → EReal} {w : H} :
    IsGIMVIPSol K T g f w ↔
      T w ∈ K ∧ f (T w) ≠ ⊤ ∧ ∀ y ∈ K, f (T w) ≤ (⟪g w, y - T w⟫_ℝ : EReal) + f y := Iff.rfl

/-- Real-valued characterization of `IsGIMVIPSol` when `f` avoids `⊥` on `K`. -/
theorem isGIMVIPSol_iff_toReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {T g : H → H} {f : H → EReal} (hbot : ∀ v ∈ K, f v ≠ ⊥) {w : H} :
    IsGIMVIPSol K T g f w ↔ T w ∈ K ∧ f (T w) ≠ ⊤ ∧
      ∀ y ∈ K, f y ≠ ⊤ → 0 ≤ ⟪g w, y - T w⟫_ℝ + (f y).toReal - (f (T w)).toReal := by
  rw [isGIMVIPSol_iff]
  refine and_congr_right fun hwK ↦ and_congr_right fun hw_top ↦ ⟨fun h y hyK hy_top ↦ ?_,
    fun h y hyK ↦ ?_⟩
  · have hle := h y hyK
    rw [← EReal.coe_toReal hw_top (hbot _ hwK), ← EReal.coe_toReal hy_top (hbot y hyK),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle; linarith
  · rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · have hreal := h y hyK hy_top
      rw [← EReal.coe_toReal hw_top (hbot _ hwK), ← EReal.coe_toReal hy_top (hbot y hyK),
        ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- Under properness `IsProperConvexLscOn K f`, the finiteness condition `f (T w) ≠ ⊤` in
`IsGIMVIPSol` is automatic from the variational inequality. -/
theorem isGIMVIPSol_iff_of_proper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {w : H} :
    IsGIMVIPSol K T g f w ↔
      T w ∈ K ∧ ∀ y ∈ K, f (T w) ≤ (⟪g w, y - T w⟫_ℝ : EReal) + f y := by
  rw [isGIMVIPSol_iff]
  refine ⟨fun ⟨hwK, _, hall⟩ ↦ ⟨hwK, hall⟩, fun ⟨hwK, hall⟩ ↦ ⟨hwK, ?_, hall⟩⟩
  obtain ⟨v₀, hv₀, hfv₀⟩ := hf.exists_ne_top
  have hle := hall v₀ hv₀
  rw [← EReal.coe_toReal hfv₀ (hf.ne_bot v₀ hv₀), ← EReal.coe_add] at hle
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

end ProperConvexLscAndGIMVIP

section GeneralizedFProjection

/-- Generalized $f$-projection $P_K^{\gamma f}$ via `VariationalAnalysis.proximalOp`. -/
@[expose] noncomputable def genFProj {H : Type*} [NormedAddCommGroup H] (K : Set H) (f : H → EReal)
    (γ : ℝ) (w : H) : H := VariationalAnalysis.proximalOp (extendToTop K f) γ.toNNReal w

/-- Definitional unfolding of `genFProj`. -/
theorem genFProj_def {H : Type*} [NormedAddCommGroup H] (K : Set H) (f : H → EReal)
    (γ : ℝ) (w : H) :
    genFProj K f γ w = VariationalAnalysis.proximalOp (extendToTop K f) γ.toNNReal w := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real-representative variational characterization of `genFProj`. -/
theorem eq_genFProj_iff_toReal [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) {w p : H} :
    p = genFProj K f γ w ↔ p ∈ K ∧ f p ≠ ⊤ ∧
      ∀ v ∈ K, f v ≠ ⊤ → 0 ≤ ⟪p - w, v - p⟫_ℝ + γ * (f v).toReal - γ * (f p).toReal := by
  have hτ : 0 < γ.toNNReal := Real.toNNReal_pos.mpr hγ
  have hτ_coe : (γ.toNNReal : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  rw [genFProj_def, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_extendToTop hf) (convex_epigraph_extendToTop hf)
    (lowerSemicontinuous_extendToTop hKcl hf) hτ, hτ_coe]
  refine ⟨fun hsub ↦ ?_, fun ⟨hpK, _, hall⟩ ↦ ?_⟩
  · have hp_top : extendToTop K f p ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub
    have hpK : p ∈ K := by
      by_contra hnot; rw [extendToTop_of_notMem hnot] at hp_top; exact hp_top rfl
    refine ⟨hpK, by rwa [extendToTop_of_mem hpK] at hp_top, fun v hvK hfv_top ↦ ?_⟩
    have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub
      (by rwa [extendToTop_of_mem hvK])
    rw [extendToTop_of_mem hpK, extendToTop_of_mem hvK, innerₗ_apply_apply,
      real_inner_smul_right, real_inner_comm] at hle
    have hid : ⟪p - w, v - p⟫_ℝ = -⟪w - p, v - p⟫_ℝ := by rw [← neg_sub w p, inner_neg_left]
    have hmul := mul_le_mul_of_nonneg_left hle hγ.le
    have hinv : γ * (γ⁻¹ * ⟪w - p, v - p⟫_ℝ) = ⟪w - p, v - p⟫_ℝ := by field_simp [hγ.ne']
    linarith
  · refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
      (isProperPotential_extendToTop hf).ne_bot (by rwa [extendToTop_of_mem hpK])).mpr ?_
    intro v hv_top
    have hvK : v ∈ K := by
      by_contra hnot; rw [extendToTop_of_notMem hnot] at hv_top; exact hv_top rfl
    have hfv_top : f v ≠ ⊤ := by rwa [extendToTop_of_mem hvK] at hv_top
    rw [extendToTop_of_mem hpK, extendToTop_of_mem hvK, innerₗ_apply_apply,
      real_inner_smul_right, real_inner_comm]
    have hid : ⟪p - w, v - p⟫_ℝ = -⟪w - p, v - p⟫_ℝ := by rw [← neg_sub w p, inner_neg_left]
    have hmul := mul_le_mul_of_nonneg_left (hall v hvK hfv_top) (inv_nonneg.mpr hγ.le)
    have h1 : γ⁻¹ * (γ * (f v).toReal) = (f v).toReal := by field_simp [hγ.ne']
    have h2 : γ⁻¹ * (γ * (f p).toReal) = (f p).toReal := by field_simp [hγ.ne']
    rw [mul_zero, mul_sub, mul_add, hid, h1, h2] at hmul
    linarith

/-- Variational inequality characterization of `genFProj`. -/
theorem eq_genFProj_iff [CompleteSpace H] {K : Set H} (hKcl : IsClosed K) {f : H → EReal}
    (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) {w p : H} :
    p = genFProj K f γ w ↔ p ∈ K ∧ f p ≠ ⊤ ∧
      ∀ v ∈ K, (γ : EReal) * f p ≤ (⟪p - w, v - p⟫_ℝ : EReal) + (γ : EReal) * f v := by
  rw [eq_genFProj_iff_toReal hKcl hf hγ]
  refine and_congr_right fun hpK ↦ and_congr_right fun hfp_top ↦
    ⟨fun h v hvK ↦ ?_, fun h v hvK hfv_top ↦ ?_⟩
  · rcases eq_or_ne (f v) ⊤ with hfv_top | hfv_top
    · rw [hfv_top, EReal.coe_mul_top_of_pos hγ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · have hreal := h v hvK hfv_top
      rw [← EReal.coe_toReal hfp_top (hf.ne_bot p hpK),
        ← EReal.coe_toReal hfv_top (hf.ne_bot v hvK), ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  · have hle := h v hvK
    rw [← EReal.coe_toReal hfp_top (hf.ne_bot p hpK),
      ← EReal.coe_toReal hfv_top (hf.ne_bot v hvK), ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle; linarith

/-- Reduction of `genFProj` for `f = 0` to `GameTheory.hilbertProjection`. -/
theorem genFProj_zero_eq_hilbertProjection [CompleteSpace H] {K : Set H} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) {γ : ℝ} (hγ : 0 < γ) (w : H) :
    genFProj K (fun _ ↦ (0 : EReal)) γ w =
      GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv w := by
  have h0 : IsProperConvexLscOn K (fun _ : H ↦ (0 : EReal)) := by
    simpa only [EReal.coe_zero] using isProperConvexLscOn_const hKne hKconv 0
  symm; rw [eq_genFProj_iff hKcl h0 hγ]
  refine ⟨GameTheory.hilbertProjection_mem K hKne hKcl.isComplete hKconv w, EReal.coe_ne_top 0,
    fun v hvK ↦ ?_⟩
  have hle := GameTheory.inner_hilbertProjection_le_zero hKne hKcl.isComplete hKconv w hvK
  have hneg : ⟪GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv w - w,
      v - GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv w⟫_ℝ =
      -⟪w - GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv w,
        v - GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv w⟫_ℝ := by
    rw [← neg_sub w _, inner_neg_left]
  simp only [mul_zero, add_zero, EReal.coe_nonneg]; linarith

/-- Membership `genFProj K f γ w ∈ K`. -/
theorem genFProj_mem [CompleteSpace H] {K : Set H} (hKcl : IsClosed K) {f : H → EReal}
    (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) (w : H) : genFProj K f γ w ∈ K :=
  ((eq_genFProj_iff hKcl hf hγ).mp rfl).1
/-- Finiteness `f (genFProj K f γ w) ≠ ⊤`. -/
theorem apply_genFProj_ne_top [CompleteSpace H] {K : Set H} (hKcl : IsClosed K) {f : H → EReal}
    (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) (w : H) :
    f (genFProj K f γ w) ≠ ⊤ := ((eq_genFProj_iff hKcl hf hγ).mp rfl).2.1
/-- Variational inequality satisfied by `genFProj K f γ w`. -/
theorem genFProj_variational_ineq [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) (w : H) {v : H}
    (hv : v ∈ K) : (γ : EReal) * f (genFProj K f γ w) ≤
      (⟪genFProj K f γ w - w, v - genFProj K f γ w⟫_ℝ : EReal) + (γ : EReal) * f v :=
  ((eq_genFProj_iff hKcl hf hγ).mp rfl).2.2 v hv
/-- Real-representative variational inequality satisfied by `genFProj K f γ w`. -/
theorem genFProj_variational_ineq_toReal [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) (w : H) {v : H}
    (hv : v ∈ K) (hfv : f v ≠ ⊤) : 0 ≤ ⟪genFProj K f γ w - w, v - genFProj K f γ w⟫_ℝ +
      γ * (f v).toReal - γ * (f (genFProj K f γ w)).toReal :=
  ((eq_genFProj_iff_toReal hKcl hf hγ).mp rfl).2.2 v hv hfv

/-- Argmin optimality: `genFProj K f γ w` minimizes `γ * f v + ‖w - v‖ ^ 2 / 2` over `K`. -/
theorem genFProj_isMinOn [CompleteSpace H] {K : Set H} (hKcl : IsClosed K) {f : H → EReal}
    (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) (w : H) :
    IsMinOn (fun v : H ↦ (γ : EReal) * f v + ((‖w - v‖ ^ 2 / 2 : ℝ) : EReal)) K
      (genFProj K f γ w) := by
  have hτ : 0 < γ.toNNReal := Real.toNNReal_pos.mpr hγ
  have hτ_coe : (γ.toNNReal : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  have hmem := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent
    (isProperPotential_extendToTop hf) (convex_epigraph_extendToTop hf)
    (lowerSemicontinuous_extendToTop hKcl hf) hτ w
  change genFProj K f γ w ∈ TauCeti.moreauYosidaResolvent (extendToTop K f) γ.toNNReal w at hmem
  intro v hvK
  rcases eq_or_ne (f v) ⊤ with hfv_top | hfv_top
  · simp only [Set.mem_ofPred_eq, hfv_top, EReal.coe_mul_top_of_pos hγ,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
  · set p := genFProj K f γ w
    have hpK := genFProj_mem hKcl hf hγ w; have hfp_top := apply_genFProj_ne_top hKcl hf hγ w
    have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hmem v
    rw [extendToTop_of_mem hpK, extendToTop_of_mem hvK, hτ_coe, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_toReal hfp_top (hf.ne_bot p hpK), ← EReal.coe_toReal hfv_top (hf.ne_bot v hvK),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin hγ.le
    have h1 : γ * (‖w - p‖ ^ 2 / (2 * γ)) = ‖w - p‖ ^ 2 / 2 := by field_simp [hγ.ne']
    have h2 : γ * (‖w - v‖ ^ 2 / (2 * γ)) = ‖w - v‖ ^ 2 / 2 := by field_simp [hγ.ne']
    simp only [Set.mem_ofPred_eq]
    rw [← EReal.coe_toReal hfp_top (hf.ne_bot p hpK), ← EReal.coe_toReal hfv_top (hf.ne_bot v hvK),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Unique argmin characterization `\eqref{pt3}`: `p = P_K^{γ f}(w)` iff `p ∈ K` and `p`
minimizes `γ * f v + ‖w - v‖ ^ 2 / 2` over `K`. -/
theorem eq_genFProj_iff_isMinOn [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) {w p : H} :
    p = genFProj K f γ w ↔
      p ∈ K ∧ IsMinOn (fun v : H ↦ (γ : EReal) * f v + ((‖w - v‖ ^ 2 / 2 : ℝ) : EReal)) K p := by
  refine ⟨fun hp ↦ ⟨hp ▸ genFProj_mem hKcl hf hγ w, hp ▸ genFProj_isMinOn hKcl hf hγ w⟩,
    fun ⟨hpK, hpmin⟩ ↦ ?_⟩
  set q := genFProj K f γ w
  have hqK : q ∈ K := genFProj_mem hKcl hf hγ w
  have hfq_top : f q ≠ ⊤ := apply_genFProj_ne_top hKcl hf hγ w
  have hqmin := genFProj_isMinOn hKcl hf hγ w
  have hpq_le : (γ : EReal) * f p + ((‖w - p‖ ^ 2 / 2 : ℝ) : EReal) ≤
      (γ : EReal) * f q + ((‖w - q‖ ^ 2 / 2 : ℝ) : EReal) := hpmin hqK
  have hqp_le : (γ : EReal) * f q + ((‖w - q‖ ^ 2 / 2 : ℝ) : EReal) ≤
      (γ : EReal) * f p + ((‖w - p‖ ^ 2 / 2 : ℝ) : EReal) := hqmin hpK
  have hfp_top : f p ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_mul_top_of_pos hγ,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hpq_le
    rw [← EReal.coe_toReal hfq_top (hf.ne_bot q hqK), ← EReal.coe_mul, ← EReal.coe_add] at hpq_le
    exact EReal.coe_ne_top _ hpq_le
  rw [← EReal.coe_toReal hfp_top (hf.ne_bot p hpK), ← EReal.coe_toReal hfq_top (hf.ne_bot q hqK),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hpq_le hqp_le
  have hvi := genFProj_variational_ineq_toReal hKcl hf hγ w hpK hfp_top
  have hnorm_id : ‖w - p‖ ^ 2 - ‖w - q‖ ^ 2 = 2 * ⟪q - w, p - q⟫_ℝ + ‖p - q‖ ^ 2 := by
    have hsub : w - p = (w - q) - (p - q) := by abel
    rw [hsub, norm_sub_sq_real]
    have hin : ⟪w - q, p - q⟫_ℝ = -⟪q - w, p - q⟫_ℝ := by
      rw [← neg_sub q w, inner_neg_left]
    linarith
  have hsq_nonpos : ‖p - q‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))))

/-- Firm nonexpansiveness of `genFProj K f γ`. -/
theorem isFirmlyNonexpansive_genFProj [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (genFProj K f γ) :=
  VariationalAnalysis.isFirmlyNonexpansive_proximalOp (isProperPotential_extendToTop hf)
    (convex_epigraph_extendToTop hf) (lowerSemicontinuous_extendToTop hKcl hf)
    (Real.toNNReal_pos.mpr hγ)
/-- Nonexpansiveness (`1`-Lipschitz continuity) of `genFProj K f γ`. -/
theorem lipschitzWith_one_genFProj [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) :
    LipschitzWith 1 (genFProj K f γ) := (isFirmlyNonexpansive_genFProj hKcl hf hγ).lipschitzWith_one
/-- Pointwise nonexpansiveness `‖genFProj K f γ w - genFProj K f γ v‖ ≤ ‖w - v‖`. -/
theorem norm_genFProj_sub_le [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) (w v : H) :
    ‖genFProj K f γ w - genFProj K f γ v‖ ≤ ‖w - v‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_genFProj hKcl hf hγ).dist_le_mul w v

/-- Obtuse-angle inequality for `genFProj` when `f` is constant on `K`. -/
theorem inner_sub_genFProj_nonneg_of_const [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {f : H → EReal} (hf : IsProperConvexLscOn K f) (hconst : ∀ x ∈ K, ∀ y ∈ K, f x = f y)
    {γ : ℝ} (hγ : 0 < γ) (w : H) {v : H} (hv : v ∈ K) :
    0 ≤ ⟪w - genFProj K f γ w, genFProj K f γ w - v⟫_ℝ := by
  have heq : f v = f (genFProj K f γ w) := hconst v hv _ (genFProj_mem hKcl hf hγ w)
  have hvi := genFProj_variational_ineq_toReal hKcl hf hγ w hv
    (heq ▸ apply_genFProj_ne_top hKcl hf hγ w)
  rw [congrArg EReal.toReal heq] at hvi
  have hid : ⟪w - genFProj K f γ w, genFProj K f γ w - v⟫_ℝ =
      ⟪genFProj K f γ w - w, v - genFProj K f γ w⟫_ℝ := by
    rw [← neg_sub (genFProj K f γ w) w, ← neg_sub v (genFProj K f γ w), inner_neg_neg]
  linarith

end GeneralizedFProjection

section ResidualOperatorAndEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Residual operator $A(w) := T(w) - P_K^{\gamma f}(T(w) - \gamma g(w))$. -/
@[expose] noncomputable def residualOpA (K : Set H) (T g : H → H) (f : H → EReal) (γ : ℝ)
    (w : H) : H :=
  T w - genFProj K f γ (T w - γ • g w)
/-- Definitional unfolding of `residualOpA`. -/
theorem residualOpA_def (K : Set H) (T g : H → H) (f : H → EReal) (γ : ℝ) (w : H) :
    residualOpA K T g f γ w = T w - genFProj K f γ (T w - γ • g w) := rfl

/-- Fixed-point characterization of GIMVIP solutions via `genFProj`. -/
theorem isGIMVIPSol_iff_fixedPt_genFProj [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) {w : H} :
    T w = genFProj K f γ (T w - γ • g w) ↔ IsGIMVIPSol K T g f w := by
  rw [eq_genFProj_iff_toReal hKcl hf hγ, isGIMVIPSol_iff_toReal hf.ne_bot]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun y _ ↦
    forall_congr' fun _ ↦ ?_
  rw [show T w - (T w - γ • g w) = γ • g w by abel, real_inner_smul_left,
    show γ * ⟪g w, y - T w⟫_ℝ + γ * (f y).toReal - γ * (f (T w)).toReal =
      γ * (⟪g w, y - T w⟫_ℝ + (f y).toReal - (f (T w)).toReal) by ring,
    mul_nonneg_iff_of_pos_left hγ]

/-- Zero-of-residual characterization `residualOpA K T g f γ w = 0 ↔ IsGIMVIPSol K T g f w`. -/
theorem residualOpA_eq_zero_iff_isGIMVIPSol [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {γ : ℝ} (hγ : 0 < γ) {w : H} :
    residualOpA K T g f γ w = 0 ↔ IsGIMVIPSol K T g f w := by
  rw [residualOpA_def, sub_eq_zero, isGIMVIPSol_iff_fixedPt_genFProj hKcl hf hγ]

/-- Repaired strong monotonicity modulus `a` for `residualOpA` (using `β ^ 2`). -/
@[expose] noncomputable def aCorr (lam α η β γ : ℝ) : ℝ :=
  lam + γ * α - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2
/-- Definitional unfolding of `aCorr`. -/
theorem aCorr_def (lam α η β γ : ℝ) :
    aCorr lam α η β γ = lam + γ * α - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2 := rfl
/-- Repaired constant `a₁ = aCorr / (2η + γβ)^2` for `residualOpA`. -/
@[expose] noncomputable def aOneCorr (lam α η β γ : ℝ) : ℝ :=
  aCorr lam α η β γ / (2 * η + γ * β) ^ 2
/-- Definitional unfolding of `aOneCorr`. -/
theorem aOneCorr_def (lam α η β γ : ℝ) :
    aOneCorr lam α η β γ = aCorr lam α η β γ / (2 * η + γ * β) ^ 2 := rfl
/-- Literal constant `a` from the source paper (with `β` in place of `β ^ 2`). -/
@[expose] noncomputable def aPaper (lam α η β γ : ℝ) : ℝ :=
  lam + γ * α - η ^ 2 / 2 - γ ^ 2 * β / 2 - 1 / 2
/-- Definitional unfolding of `aPaper`. -/
theorem aPaper_def (lam α η β γ : ℝ) :
    aPaper lam α η β γ = lam + γ * α - η ^ 2 / 2 - γ ^ 2 * β / 2 - 1 / 2 := rfl
/-- Literal constant `a₁` from the source paper. -/
@[expose] noncomputable def aOnePaper (lam α η β γ : ℝ) : ℝ :=
  aPaper lam α η β γ / (2 * η + γ * β) ^ 2
/-- Definitional unfolding of `aOnePaper`. -/
theorem aOnePaper_def (lam α η β γ : ℝ) :
    aOnePaper lam α η β γ = aPaper lam α η β γ / (2 * η + γ * β) ^ 2 := rfl

/-- Global Lipschitz bound `‖A w - A v‖ ≤ (2η + γβ) * ‖w - v‖` for `residualOpA`. -/
theorem norm_residualOpA_sub_le [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {η β γ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T) (hg_lip : IsLipschitzOn Set.univ β g) (w v : H) :
    ‖residualOpA K T g f γ w - residualOpA K T g f γ v‖ ≤ (2 * η + γ * β) * ‖w - v‖ := by
  have hP := norm_genFProj_sub_le hKcl hf hγ (T w - γ • g w) (T v - γ • g v)
  have h1 : residualOpA K T g f γ w - residualOpA K T g f γ v =
      (T w - T v) - (genFProj K f γ (T w - γ • g w) - genFProj K f γ (T v - γ • g v)) := by
    simp only [residualOpA_def]; abel
  have h2 : (T w - γ • g w) - (T v - γ • g v) = (T w - T v) - γ • (g w - g v) := by
    rw [smul_sub]; abel
  have hsm : ‖γ • (g w - g v)‖ = γ * ‖g w - g v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
  have hT_wv := hT_lip w (Set.mem_univ w) v (Set.mem_univ v)
  have hg_wv := hg_lip w (Set.mem_univ w) v (Set.mem_univ v)
  calc ‖residualOpA K T g f γ w - residualOpA K T g f γ v‖
      ≤ ‖T w - T v‖ + ‖genFProj K f γ (T w - γ • g w) - genFProj K f γ (T v - γ • g v)‖ :=
        h1 ▸ norm_sub_le _ _
    _ ≤ ‖T w - T v‖ + ‖(T w - γ • g w) - (T v - γ • g v)‖ := by gcongr
    _ ≤ ‖T w - T v‖ + (‖T w - T v‖ + ‖γ • (g w - g v)‖) := by
        rw [h2]; gcongr; exact norm_sub_le _ _
    _ = 2 * ‖T w - T v‖ + γ * ‖g w - g v‖ := by rw [hsm]; ring
    _ ≤ 2 * (η * ‖w - v‖) + γ * (β * ‖w - v‖) := by gcongr
    _ = (2 * η + γ * β) * ‖w - v‖ := by ring

/-- Global `LipschitzWith` bound for `residualOpA` when `0 ≤ η`, `0 ≤ β`, and `0 < γ`. -/
theorem lipschitzWith_residualOpA [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {η β γ : ℝ} (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hT_lip : IsLipschitzOn Set.univ η T)
    (hg_lip : IsLipschitzOn Set.univ β g) :
    LipschitzWith (2 * η + γ * β).toNNReal (residualOpA K T g f γ) := by
  refine LipschitzWith.of_dist_le_mul fun w v ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  exact norm_residualOpA_sub_le hKcl hf hγ hT_lip hg_lip w v

/-- Repaired global strong monotonicity of `residualOpA` with modulus `aCorr lam α η β γ`. -/
theorem isStronglyMonotoneOperator_residualOpA [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {lam α η β γ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g) :
    IsStronglyMonotoneOperator (aCorr lam α η β γ) (residualOpA K T g f γ) := by
  rw [isStronglyMonotoneOperator_iff]; intro w v
  set Pw := genFProj K f γ (T w - γ • g w); set Pv := genFProj K f γ (T v - γ • g v)
  have hinner : ⟪residualOpA K T g f γ w - residualOpA K T g f γ v, w - v⟫_ℝ =
      ⟪T w - T v, w - v⟫_ℝ - ⟪Pw - Pv, w - v⟫_ℝ := by
    rw [show residualOpA K T g f γ w - residualOpA K T g f γ v = (T w - T v) - (Pw - Pv) by
      simp only [residualOpA_def, Pw, Pv]; abel, inner_sub_left]
  have hyoung : ⟪Pw - Pv, w - v⟫_ℝ ≤ (‖w - v‖ ^ 2 + ‖Pw - Pv‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖Pw - Pv‖ - ‖w - v‖), real_inner_le_norm (Pw - Pv) (w - v)]
  have hP_sq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_genFProj_sub_le hKcl hf hγ (T w - γ • g w) (T v - γ • g v)) 2
  have hexp : ‖(T w - γ • g w) - (T v - γ • g v)‖ ^ 2 =
      ‖T w - T v‖ ^ 2 - 2 * γ * ⟪T w - T v, g w - g v⟫_ℝ + γ ^ 2 * ‖g w - g v‖ ^ 2 := by
    rw [show (T w - γ • g w) - (T v - γ • g v) = (T w - T v) - γ • (g w - g v) by
        rw [smul_sub]; abel, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hγ.le, mul_pow]; ring
  have hT_sq : ‖T w - T v‖ ^ 2 ≤ η ^ 2 * ‖w - v‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (hT_lip w (Set.mem_univ w) v (Set.mem_univ v)) 2
  have hg_sq : ‖g w - g v‖ ^ 2 ≤ β ^ 2 * ‖w - v‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (hg_lip w (Set.mem_univ w) v (Set.mem_univ v)) 2
  have hmul_pair := mul_le_mul_of_nonneg_left (hTg w (Set.mem_univ w) v (Set.mem_univ v))
    (by positivity : 0 ≤ 2 * γ)
  have hmul_g := mul_le_mul_of_nonneg_left hg_sq (sq_nonneg γ)
  have hsm := hT_sm w (Set.mem_univ w) v (Set.mem_univ v)
  rw [hinner, aCorr_def]; linarith [hP_sq, hexp]

/-- On a nontrivial Hilbert space, `0 < aCorr lam α η β γ` implies `0 < 2 * η + γ * β` and
`0 < aOneCorr lam α η β γ`. -/
theorem two_mul_add_pos_of_aCorr_pos [Nontrivial H] {T g : H → H} {lam α η β γ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) : 0 < 2 * η + γ * β ∧ 0 < aOneCorr lam α η β γ := by
  obtain ⟨w, v, hwv⟩ := exists_pair_ne H
  have hpos : 0 < ‖w - v‖ := norm_sub_pos_iff.mpr hwv
  have hsq : 0 < ‖w - v‖ ^ 2 := sq_pos_of_pos hpos
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left
    ((norm_nonneg (T w - T v)).trans (hT_lip w (Set.mem_univ w) v (Set.mem_univ v))) hpos
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left
    ((norm_nonneg (g w - g v)).trans (hg_lip w (Set.mem_univ w) v (Set.mem_univ v))) hpos
  have hlam_le : lam ≤ η := by
    have h1 := (hT_sm w (Set.mem_univ w) v (Set.mem_univ v)).trans (real_inner_le_norm _ _)
    have h2 := mul_le_mul_of_nonneg_right (hT_lip w (Set.mem_univ w) v (Set.mem_univ v)) hpos.le
    exact le_of_mul_le_mul_right (h1.trans (by nlinarith)) hsq
  have hα_le : α ≤ η * β := by
    have h1 := (hTg w (Set.mem_univ w) v (Set.mem_univ v)).trans (real_inner_le_norm _ _)
    have h2 := mul_le_mul (hT_lip w (Set.mem_univ w) v (Set.mem_univ v))
      (hg_lip w (Set.mem_univ w) v (Set.mem_univ v)) (norm_nonneg _) (mul_nonneg hη hpos.le)
    exact le_of_mul_le_mul_right (h1.trans (by nlinarith)) hsq
  have hden : 0 < 2 * η + γ * β := by
    by_contra hle; push Not at hle
    have h0 : 2 * η + γ * β = 0 := le_antisymm hle (by positivity)
    have hη0 : η = 0 := by nlinarith [mul_nonneg hγ.le hβ]
    have hβ0 : β = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hγ.ne'
    have hga0 : γ * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le (by simpa [hη0] using hα_le)
    rw [aCorr_def, hη0, hβ0] at ha; linarith
  exact ⟨hden, div_pos ha (sq_pos_of_pos hden)⟩

/-- Cocoercivity-type lower bound `aOneCorr * ‖A w‖ ^ 2 ≤ ⟪w - w*, A w⟫_ℝ` at a GIMVIP
solution `w*`. -/
theorem inner_sub_residualOpA_ge [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {lam α η β γ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) {w_star : H} (hw_star : IsGIMVIPSol K T g f w_star) (w : H) :
    aOneCorr lam α η β γ * ‖residualOpA K T g f γ w‖ ^ 2 ≤
      ⟪w - w_star, residualOpA K T g f γ w⟫_ℝ := by
  have hw0 : residualOpA K T g f γ w_star = 0 :=
    (residualOpA_eq_zero_iff_isGIMVIPSol hKcl hf hγ).mpr hw_star
  by_cases hsub : Subsingleton H
  · rw [Subsingleton.elim w w_star, sub_self, inner_zero_left, hw0, norm_zero]; simp
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨hden, -⟩ := two_mul_add_pos_of_aCorr_pos hγ hT_lip hT_sm hg_lip hTg ha
    have hlip := norm_residualOpA_sub_le hKcl hf hγ hT_lip hg_lip w w_star
    rw [hw0, sub_zero] at hlip
    have hsq : ‖residualOpA K T g f γ w‖ ^ 2 ≤ (2 * η + γ * β) ^ 2 * ‖w - w_star‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have hdiv : ‖residualOpA K T g f γ w‖ ^ 2 / (2 * η + γ * β) ^ 2 ≤ ‖w - w_star‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hden)).mpr (by linarith)
    have hsm := (isStronglyMonotoneOperator_residualOpA hKcl hf hγ hT_lip hT_sm hg_lip hTg)
      w w_star
    rw [hw0, sub_zero, real_inner_comm] at hsm
    calc aOneCorr lam α η β γ * ‖residualOpA K T g f γ w‖ ^ 2
        = aCorr lam α η β γ * (‖residualOpA K T g f γ w‖ ^ 2 / (2 * η + γ * β) ^ 2) := by
            rw [aOneCorr_def]; ring
      _ ≤ aCorr lam α η β γ * ‖w - w_star‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv ha.le
      _ ≤ ⟪w - w_star, residualOpA K T g f γ w⟫_ℝ := hsm

/-- Linear error bound `aCorr * ‖w - w*‖ ≤ ‖A w‖` at a GIMVIP solution `w*`. -/
theorem aCorr_mul_norm_sub_le_norm_residualOpA [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {lam α η β γ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    {w_star : H} (hw_star : IsGIMVIPSol K T g f w_star) (w : H) :
    aCorr lam α η β γ * ‖w - w_star‖ ≤ ‖residualOpA K T g f γ w‖ := by
  have hw0 := (residualOpA_eq_zero_iff_isGIMVIPSol hKcl hf hγ).mpr hw_star
  simpa only [hw0, sub_zero] using (isStronglyMonotoneOperator_residualOpA hKcl hf hγ hT_lip
    hT_sm hg_lip hTg).mul_norm_sub_le w w_star

/-- Negative residual inner-product bound `⟪-A w, w - w*⟫_ℝ ≤ -aCorr * ‖w - w*‖ ^ 2` at a GIMVIP
solution `w*`. -/
theorem inner_neg_residualOpA_le [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {lam α η β γ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    {w_star : H} (hw_star : IsGIMVIPSol K T g f w_star) (w : H) :
    ⟪-residualOpA K T g f γ w, w - w_star⟫_ℝ ≤ -aCorr lam α η β γ * ‖w - w_star‖ ^ 2 := by
  have hw0 := (residualOpA_eq_zero_iff_isGIMVIPSol hKcl hf hγ).mpr hw_star
  have h := (isStronglyMonotoneOperator_residualOpA hKcl hf hγ hT_lip hT_sm hg_lip hTg) w w_star
  rw [hw0, sub_zero] at h; rw [inner_neg_left, neg_mul]; linarith

/-- Unique existence of a GIMVIP solution via Zarantonello bijectivity of `residualOpA` when
`0 < aCorr lam α η β γ`. -/
theorem existsUnique_isGIMVIPSol_of_aCorr_pos [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {lam α η β γ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) : ∃! w : H, IsGIMVIPSol K T g f w := by
  by_cases hsub : Subsingleton H
  · obtain ⟨w₀, _⟩ := hf.nonempty
    refine ⟨w₀, ?_, fun w _ ↦ Subsingleton.elim w w₀⟩
    dsimp only
    rw [isGIMVIPSol_iff]
    refine ⟨by rwa [Subsingleton.elim (T w₀) w₀], ?_, fun y _ ↦ ?_⟩
    · obtain ⟨v₀, hv₀, hfv₀⟩ := hf.exists_ne_top
      rwa [Subsingleton.elim (T w₀) v₀]
    · rw [Subsingleton.elim y (T w₀), sub_self, inner_zero_right, EReal.coe_zero, zero_add]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w, v, hwv⟩ := exists_pair_ne H
    have hpos : 0 < ‖w - v‖ := norm_sub_pos_iff.mpr hwv
    have hη : 0 ≤ η := nonneg_of_mul_nonneg_left
      ((norm_nonneg (T w - T v)).trans (hT_lip w (Set.mem_univ w) v (Set.mem_univ v))) hpos
    have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left
      ((norm_nonneg (g w - g v)).trans (hg_lip w (Set.mem_univ w) v (Set.mem_univ v))) hpos
    have hsm := isStronglyMonotoneOperator_residualOpA hKcl hf hγ hT_lip hT_sm hg_lip hTg
    have hbij := hsm.bijective_of_lipschitzWith ha
      (lipschitzWith_residualOpA hKcl hf hη hβ hγ hT_lip hg_lip)
    obtain ⟨w_star, hw_zero⟩ := hbij.surjective 0
    refine ⟨w_star, (residualOpA_eq_zero_iff_isGIMVIPSol hKcl hf hγ).mp hw_zero, fun w hw ↦ ?_⟩
    exact hbij.injective
      (((residualOpA_eq_zero_iff_isGIMVIPSol hKcl hf hγ).mpr hw).trans hw_zero.symm)

end ResidualOperatorAndEstimates

end Papers.arxiv_2601_16043
