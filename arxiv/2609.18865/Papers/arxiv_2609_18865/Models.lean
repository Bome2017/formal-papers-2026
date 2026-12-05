module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Bell Correlation Models, Synchrony, Local Polytope, and Mixed-State POVMs

Foundational correlation models and coordinate bridges for Minbo Gao, Zhengfeng Ji, and Chenghua
Liu, *"Quantum Behaviors Are Not Semialgebraic"* (`arXiv:2609.18865v1`), stated directly on the
canonical carrier `CStarAlgebra.BipartiteCorrelation` and the canonical Tsirelson correlation sets
`CStarAlgebra.FiniteTensorCorrelations` ($C_q$), `CStarAlgebra.ApproxTensorCorrelations`
($C_{qa}$), and `CStarAlgebra.CommutingOperatorCorrelations` ($C_{qc}$).

## Main declarations

* `Papers.arxiv_2609_18865.Input4`, `Papers.arxiv_2609_18865.Output2`: four-input,
  binary-output Bell scenario index types (`Fin 4` and `Fin 2`).
* `Papers.arxiv_2609_18865.behaviorFlattenEquiv`, `Papers.arxiv_2609_18865.behaviorEuclidEquiv`:
  continuous linear equivalences identifying `CStarAlgebra.BipartiteCorrelation X Y A B` with the
  coordinate space `(X × Y × A × B) → ℝ` and `EuclideanSpace ℝ (X × Y × A × B)` for semialgebraic
  and real-analytic geometry.
* `Papers.arxiv_2609_18865.IsSynchronous`, `Papers.arxiv_2609_18865.SynchronousCorrelations`,
  `Papers.arxiv_2609_18865.IsNonsignaling`, `Papers.arxiv_2609_18865.deterministicBehavior`,
  `Papers.arxiv_2609_18865.LocalCorrelations`, `Papers.arxiv_2609_18865.binaryCorrelator`:
  synchrony, nonsignaling, deterministic/local polytope, and binary correlator matrix.
* `Papers.arxiv_2609_18865.IsFiniteDimPOVM`, `Papers.arxiv_2609_18865.finTrace`,
  `Papers.arxiv_2609_18865.IsDensityOperatorCLM`,
  `Papers.arxiv_2609_18865.povmCorrelationTable`,
  `Papers.arxiv_2609_18865.pureStateDensity`,
  `Papers.arxiv_2609_18865.FixedDimQuantumCorrelations`,
  `Papers.arxiv_2609_18865.MixedPOVMCorrelations`,
  `Papers.arxiv_2609_18865.SharedRandomnessQuantumCorrelations`:
  mixed-state POVM tensor-product behaviors (`Tr[ρ(E_i^a ⊗ G_j^b)]`), fixed-dimension sectors, and
  arbitrary measurable shared-randomness mixtures.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`, Section *Models and notation*: `IsFiniteDimPOVM`,
  `IsDensityOperatorCLM`,
  `povmCorrelationTable`, `MixedPOVMCorrelations`.
*  and : `IsSynchronous`, `LocalCorrelations`,
  `binaryCorrelator`, `FixedDimQuantumCorrelations`, `SharedRandomnessQuantumCorrelations`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open CStarAlgebra Filter MeasureTheory Set

namespace Papers.arxiv_2609_18865

/-! ### Scenario Index Types and Coordinate Bridges -/

/-- Alice's and Bob's four-element input alphabet `{0, 1, 2, 3}` (indexed `1..4` in the paper). -/
abbrev Input4 : Type := Fin 4

/-- Binary output alphabet `{0, 1}`. -/
abbrev Output2 : Type := Fin 2

/-- Flattening a bipartite correlation table `X → Y → A → B → ℝ` to `(X × Y × A × B) → ℝ` as a
continuous real-linear equivalence. -/
def behaviorFlattenEquiv (X Y A B : Type*) :
    BipartiteCorrelation X Y A B ≃L[ℝ] (X × Y × A × B → ℝ) where
  toFun p q := p q.1 q.2.1 q.2.2.1 q.2.2.2
  invFun v x y a b := v (x, y, a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun q ↦
    (continuous_apply q.2.2.2).comp ((continuous_apply q.2.2.1).comp
      ((continuous_apply q.2.1).comp (continuous_apply q.1)))
  continuous_invFun := continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_pi fun a ↦
    continuous_pi fun b ↦ continuous_apply (x, y, a, b)

/-- Entrywise evaluation of `behaviorFlattenEquiv`. -/
@[simp, grind =]
theorem behaviorFlattenEquiv_apply {X Y A B : Type*} (p : BipartiteCorrelation X Y A B)
    (q : X × Y × A × B) :
    behaviorFlattenEquiv X Y A B p q = p q.1 q.2.1 q.2.2.1 q.2.2.2 := by rfl

/-- Entrywise evaluation of `(behaviorFlattenEquiv X Y A B).symm`. -/
@[simp, grind =]
theorem behaviorFlattenEquiv_symm_apply {X Y A B : Type*} (v : X × Y × A × B → ℝ)
    (x : X) (y : Y) (a : A) (b : B) :
    (behaviorFlattenEquiv X Y A B).symm v x y a b = v (x, y, a, b) := by rfl

/-- Identifying `BipartiteCorrelation X Y A B` with the Euclidean normed space
`EuclideanSpace ℝ (X × Y × A × B)` for finite scenarios. -/
def behaviorEuclidEquiv (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    BipartiteCorrelation X Y A B ≃L[ℝ] EuclideanSpace ℝ (X × Y × A × B) :=
  (behaviorFlattenEquiv X Y A B).trans
    (WithLp.linearEquiv 2 ℝ (X × Y × A × B → ℝ)).symm.toContinuousLinearEquiv

/-- Entrywise evaluation of `behaviorEuclidEquiv`. -/
@[simp, grind =]
theorem behaviorEuclidEquiv_apply {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] (p : BipartiteCorrelation X Y A B) (q : X × Y × A × B) :
    behaviorEuclidEquiv X Y A B p q = p q.1 q.2.1 q.2.2.1 q.2.2.2 := by rfl

/-- Entrywise evaluation of `(behaviorEuclidEquiv X Y A B).symm`. -/
@[simp, grind =]
theorem behaviorEuclidEquiv_symm_apply {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] (v : EuclideanSpace ℝ (X × Y × A × B)) (x : X) (y : Y) (a : A) (b : B) :
    (behaviorEuclidEquiv X Y A B).symm v x y a b = v (x, y, a, b) := by rfl

/-! ### Synchrony, Nonsignaling, Classical Local Polytope, and Binary Correlators -/

/-- A square bipartite behavior `p : BipartiteCorrelation X X A A` is *synchronous* if equal
inputs never produce unequal outputs: `p x x a b = 0` whenever `a ≠ b`. -/
def IsSynchronous {X A : Type*} (p : BipartiteCorrelation X X A A) : Prop :=
  ∀ x : X, ∀ a b : A, a ≠ b → p x x a b = 0

/-- Definitional unfolding of `IsSynchronous`. -/
theorem isSynchronous_def {X A : Type*} (p : BipartiteCorrelation X X A A) :
    IsSynchronous p = (∀ x : X, ∀ a b : A, a ≠ b → p x x a b = 0) := by rfl

/-- Characterization of `IsSynchronous`. -/
@[simp, grind =]
theorem isSynchronous_iff {X A : Type*} {p : BipartiteCorrelation X X A A} :
    IsSynchronous p ↔ ∀ x : X, ∀ a b : A, a ≠ b → p x x a b = 0 := by rfl

/-- For binary outputs (`Output2 = Fin 2`), synchrony is equivalent to vanishing of both mixed
diagonal probabilities `p x x 1 0 = 0` and `p x x 0 1 = 0`. -/
theorem isSynchronous_binary_iff {X : Type*} {p : BipartiteCorrelation X X Output2 Output2} :
    IsSynchronous p ↔ ∀ x : X, p x x 1 0 = 0 ∧ p x x 0 1 = 0 := by
  constructor
  · intro hp x
    exact ⟨hp x 1 0 (by decide), hp x 0 1 (by decide)⟩
  · intro hp x a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact (hp x).2
    · exact (hp x).1
    · exact (hab rfl).elim

/-- The synchronous sector `S ∩ {p | IsSynchronous p}` of a correlation set `S`. -/
def SynchronousCorrelations {X A : Type*} (S : Set (BipartiteCorrelation X X A A)) :
    Set (BipartiteCorrelation X X A A) :=
  {p ∈ S | IsSynchronous p}

/-- Definitional unfolding of `SynchronousCorrelations`. -/
theorem synchronousCorrelations_def {X A : Type*} (S : Set (BipartiteCorrelation X X A A)) :
    SynchronousCorrelations S = {p ∈ S | IsSynchronous p} := by rfl

/-- Membership in `SynchronousCorrelations S`. -/
@[simp, grind =]
theorem mem_synchronousCorrelations_iff {X A : Type*}
    {S : Set (BipartiteCorrelation X X A A)} {p : BipartiteCorrelation X X A A} :
    p ∈ SynchronousCorrelations S ↔ p ∈ S ∧ IsSynchronous p := by rfl

/-- A bipartite correlation table is *nonsignaling* (and normalized, nonnegative) if every entry is
nonnegative, outcomes sum to `1` for each input pair, and each party's marginal is independent of
the other party's input. -/
def IsNonsignaling {X Y A B : Type*} [Fintype A] [Fintype B]
    (p : BipartiteCorrelation X Y A B) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧
    (∀ x y, ∑ a : A, ∑ b : B, p x y a b = 1) ∧
    (∀ x y₁ y₂ a, ∑ b : B, p x y₁ a b = ∑ b : B, p x y₂ a b) ∧
    (∀ x₁ x₂ y b, ∑ a : A, p x₁ y a b = ∑ a : A, p x₂ y a b)

/-- Definitional unfolding of `IsNonsignaling`. -/
theorem isNonsignaling_def {X Y A B : Type*} [Fintype A] [Fintype B]
    (p : BipartiteCorrelation X Y A B) :
    IsNonsignaling p =
      ((∀ x y a b, 0 ≤ p x y a b) ∧
      (∀ x y, ∑ a : A, ∑ b : B, p x y a b = 1) ∧
      (∀ x y₁ y₂ a, ∑ b : B, p x y₁ a b = ∑ b : B, p x y₂ a b) ∧
      (∀ x₁ x₂ y b, ∑ a : A, p x₁ y a b = ∑ a : A, p x₂ y a b)) := by rfl

/-- Characterization of `IsNonsignaling`. -/
theorem isNonsignaling_iff {X Y A B : Type*} [Fintype A] [Fintype B]
    {p : BipartiteCorrelation X Y A B} :
    IsNonsignaling p ↔
      (∀ x y a b, 0 ≤ p x y a b) ∧
      (∀ x y, ∑ a : A, ∑ b : B, p x y a b = 1) ∧
      (∀ x y₁ y₂ a, ∑ b : B, p x y₁ a b = ∑ b : B, p x y₂ a b) ∧
      (∀ x₁ x₂ y b, ∑ a : A, p x₁ y a b = ∑ a : A, p x₂ y a b) := by rfl

/-- Deterministic local behavior determined by response functions `f : X → A` and `g : Y → B`. -/
def deterministicBehavior {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : Y → B) : BipartiteCorrelation X Y A B :=
  fun x y a b ↦ if f x = a ∧ g y = b then 1 else 0

/-- Definitional unfolding of `deterministicBehavior`. -/
theorem deterministicBehavior_def {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : Y → B) :
    deterministicBehavior f g = fun x y a b ↦ if f x = a ∧ g y = b then 1 else 0 := by rfl

/-- Evaluation of `deterministicBehavior`. -/
@[simp, grind =]
theorem deterministicBehavior_apply {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : Y → B) (x : X) (y : Y) (a : A) (b : B) :
    deterministicBehavior f g x y a b = if f x = a ∧ g y = b then 1 else 0 := by rfl

/-- The classical Bell-local polytope `LocalCorrelations X Y A B`: the convex hull of all
deterministic local behaviors. -/
def LocalCorrelations (X Y A B : Type*) : Set (BipartiteCorrelation X Y A B) := by
  classical
  exact convexHull ℝ {p | ∃ (f : X → A) (g : Y → B), p = deterministicBehavior f g}

/-- Explicit convex-hull characterization of `LocalCorrelations` for any `[DecidableEq]` instances
on the output alphabets. -/
theorem localCorrelations_eq_convexHull (X Y A B : Type*) [DecidableEq A] [DecidableEq B] :
    LocalCorrelations X Y A B =
      convexHull ℝ {p | ∃ (f : X → A) (g : Y → B), p = deterministicBehavior f g} := by
  unfold LocalCorrelations
  congr 1
  ext p
  constructor <;> rintro ⟨f, g, rfl⟩ <;> refine ⟨f, g, ?_⟩ <;> ext x y a b <;>
    simp [deterministicBehavior_apply]

/-- `LocalCorrelations X Y A B` is convex over `ℝ`. -/
theorem convex_localCorrelations (X Y A B : Type*) : Convex ℝ (LocalCorrelations X Y A B) := by
  classical
  simpa [localCorrelations_eq_convexHull] using convex_convexHull ℝ _

/-- Every deterministic local behavior lies in `LocalCorrelations`. -/
theorem deterministicBehavior_mem_localCorrelations {X Y A B : Type*}
    [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    deterministicBehavior f g ∈ LocalCorrelations X Y A B := by
  rw [localCorrelations_eq_convexHull]
  exact subset_convexHull ℝ _ ⟨f, g, rfl⟩

/-- Every deterministic local behavior lies in `FiniteTensorCorrelations` (dimension `1 × 1`). -/
theorem deterministicBehavior_mem_finiteTensorCorrelations {X Y A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) :
    deterministicBehavior f g ∈ FiniteTensorCorrelations X Y A B := by
  let E : X → A → EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    fun x a ↦ if f x = a then 1 else 0
  let F : Y → B → EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    fun y b ↦ if g y = b then 1 else 0
  let ξ : EuclideanSpace ℂ (Fin 1 × Fin 1) := PiLp.single 2 (0, 0) (1 : ℂ)
  have hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin 1)) E := by
    refine ⟨fun x a ↦ ?_, fun x a₁ a₂ hne ↦ ?_, fun x ↦ ?_⟩
    · dsimp [E]; split_ifs
      · exact ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩
      · exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩
    · dsimp [E]; split_ifs with h1 h2
      · exact (hne (h1.symm.trans h2)).elim
      · simp
      · simp
      · simp
    · dsimp [E]; simp
  have hF : IsCompletePVMSystem (EuclideanSpace ℂ (Fin 1)) F := by
    refine ⟨fun y b ↦ ?_, fun y b₁ b₂ hne ↦ ?_, fun y ↦ ?_⟩
    · dsimp [F]; split_ifs
      · exact ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩
      · exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩
    · dsimp [F]; split_ifs with h1 h2
      · exact (hne (h1.symm.trans h2)).elim
      · simp
      · simp
      · simp
    · dsimp [F]; simp
  refine ⟨1, 1, le_rfl, le_rfl, E, F, ξ, hE, hF, by simp [ξ], ?_⟩
  ext x y a b
  rw [pvmCorrelationTable_apply, deterministicBehavior_apply]
  dsimp only [E, F]
  by_cases ha : f x = a <;> by_cases hb : g y = b
  · simp only [ha, hb, and_self, ↓reduceIte, tensorLeftCLM_one, tensorRightCLM_one, one_mul,
      one_apply_eq_self, inner_self_eq_norm_sq_to_K, show ‖ξ‖ = 1 by simp [ξ]]
    simp
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- Every Bell-local correlation lies in `FiniteTensorCorrelations` ($C_{\mathrm{loc}} \subseteq
C_q$). -/
theorem localCorrelations_subset_finiteTensorCorrelations (X Y A B : Type*)
    [Fintype A] [Fintype B] :
    LocalCorrelations X Y A B ⊆ FiniteTensorCorrelations X Y A B := by
  classical
  rw [localCorrelations_eq_convexHull]
  refine convexHull_min ?_ (convex_finiteTensorCorrelations X Y A B)
  rintro p ⟨f, g, rfl⟩
  exact deterministicBehavior_mem_finiteTensorCorrelations f g

/-- Sign value `(-1)^a ∈ {-1, +1}` of a binary outcome `a : Output2`. -/
def outcomeSign (a : Output2) : ℝ := if a = 0 then 1 else -1

/-- Definitional formula for `outcomeSign`. -/
theorem outcomeSign_def (a : Output2) : outcomeSign a = if a = 0 then 1 else -1 := by rfl

/-- Sign value of binary outcome `0` is `1`. -/
@[simp, grind =] theorem outcomeSign_zero : outcomeSign 0 = 1 := by rfl

/-- Sign value of binary outcome `1` is `-1`. -/
@[simp, grind =] theorem outcomeSign_one : outcomeSign 1 = -1 := by rfl

/-- Binary correlator $C_{ij}(p) = \sum_{a,b \in \{0,1\}} (-1)^{a+b} p(a,b \mid i,j)$. -/
def binaryCorrelator {X Y : Type*} (p : BipartiteCorrelation X Y Output2 Output2)
    (x : X) (y : Y) : ℝ :=
  ∑ a : Output2, ∑ b : Output2, outcomeSign a * outcomeSign b * p x y a b

/-- Definitional formula for `binaryCorrelator`. -/
theorem binaryCorrelator_def {X Y : Type*} (p : BipartiteCorrelation X Y Output2 Output2)
    (x : X) (y : Y) :
    binaryCorrelator p x y =
      ∑ a : Output2, ∑ b : Output2, outcomeSign a * outcomeSign b * p x y a b := by rfl

/-- Explicit 4-term expansion of `binaryCorrelator`. -/
theorem binaryCorrelator_eq {X Y : Type*} (p : BipartiteCorrelation X Y Output2 Output2)
    (x : X) (y : Y) :
    binaryCorrelator p x y = p x y 0 0 - p x y 0 1 - p x y 1 0 + p x y 1 1 := by
  simp only [binaryCorrelator, Fin.sum_univ_two, Fin.isValue, outcomeSign_zero, outcomeSign_one]
  ring

/-! ### Mixed-State POVMs, Fixed-Dimension Sectors, and Shared Randomness -/

/-- A finite-dimensional POVM system `E : X → A → End(ℂ^d)`: positive operators summing to `1`
for every input `x`. -/
def IsFiniteDimPOVM {X A : Type*} [Fintype A] {d : ℕ}
    (E : X → A → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ x a, 0 ≤ E x a) ∧ (∀ x, ∑ a : A, E x a = 1)

/-- Definitional unfolding of `IsFiniteDimPOVM`. -/
theorem isFiniteDimPOVM_def {X A : Type*} [Fintype A] {d : ℕ}
    (E : X → A → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    IsFiniteDimPOVM E = ((∀ x a, 0 ≤ E x a) ∧ (∀ x, ∑ a : A, E x a = 1)) := by rfl

/-- Characterization of `IsFiniteDimPOVM`. -/
@[simp, grind =]
theorem isFiniteDimPOVM_iff {X A : Type*} [Fintype A] {d : ℕ}
    {E : X → A → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)} :
    IsFiniteDimPOVM E ↔ (∀ x a, 0 ≤ E x a) ∧ (∀ x, ∑ a : A, E x a = 1) := by rfl

/-- Hilbert-space trace on `EuclideanSpace ℂ ι` computed in the standard basis. -/
def finTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : ℂ :=
  ∑ i : ι, ⟪PiLp.single 2 i (1 : ℂ), T (PiLp.single 2 i (1 : ℂ))⟫_ℂ

/-- Standard-basis formula for `finTrace`. -/
theorem finTrace_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    finTrace T = ∑ i : ι, ⟪PiLp.single 2 i (1 : ℂ), T (PiLp.single 2 i (1 : ℂ))⟫_ℂ := by rfl

/-- Additivity of `finTrace`. -/
@[simp]
theorem finTrace_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    finTrace (S + T) = finTrace S + finTrace T := by
  simp [finTrace_def, Finset.sum_add_distrib]

/-- Scalar linearity of `finTrace`. -/
@[simp]
theorem finTrace_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ)
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    finTrace (c • T) = c * finTrace T := by
  simp [finTrace_def, Finset.mul_sum]

/-- `finTrace` of the identity operator on `EuclideanSpace ℂ ι` equals `Fintype.card ι`. -/
@[simp]
theorem finTrace_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    finTrace (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) = (Fintype.card ι : ℂ) := by
  simp [finTrace_def]

/-- `finTrace` is invariant under changing to any orthonormal basis `b`. -/
theorem finTrace_eq_sum_orthonormalBasis {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι))
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    finTrace T = ∑ k : κ, ⟪b k, T (b k)⟫_ℂ := by
  let e : ι → EuclideanSpace ℂ ι := fun i ↦ PiLp.single 2 i (1 : ℂ)
  have hb_exp (k : κ) : b k = ∑ i : ι, ⟪e i, b k⟫_ℂ • e i := by
    ext j; simp [e, PiLp.inner_apply, Pi.single_apply]
  have hterm (k : κ) : ⟪b k, T (b k)⟫_ℂ =
      ∑ i : ι, ∑ j : ι, ⟪b k, e i⟫_ℂ * ⟪e j, b k⟫_ℂ * ⟪e i, T (e j)⟫_ℂ := by
    conv_lhs => rw [hb_exp k]
    rw [sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, inner_smul_right, inner_conj_symm]; ring
  symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hsum_j (j : ι) :
      (∑ k : κ, ⟪b k, e i⟫_ℂ * ⟪e j, b k⟫_ℂ * ⟪e i, T (e j)⟫_ℂ) =
        ⟪e j, e i⟫_ℂ * ⟪e i, T (e j)⟫_ℂ := by
    rw [← Finset.sum_mul]; congr 1
    conv_rhs => rw [(b.sum_repr' (e i)).symm]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]
  simp_rw [hsum_j]
  rw [Finset.sum_eq_single i]
  · simp [e]
  · intro j _ hji
    simp [show ⟪e j, e i⟫_ℂ = 0 by simp [e, PiLp.inner_apply, hji]]
  · simp

/-- `finTrace` of a positive operator has nonnegative real part. -/
theorem finTrace_nonneg_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hT : 0 ≤ T) :
    0 ≤ (finTrace T).re := by
  rw [finTrace_def, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
  have hv := (hpos (PiLp.single 2 i (1 : ℂ))).2
  rw [← ContinuousLinearMap.adjoint_inner_left, hT.isSelfAdjoint.adjoint_eq]
  exact hv

/-- A continuous linear operator `ρ` on `EuclideanSpace ℂ ι` is a *density operator* if `0 ≤ ρ`
and `Tr(ρ) = 1`. -/
def IsDensityOperatorCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : Prop :=
  0 ≤ ρ ∧ finTrace ρ = 1

/-- Definitional unfolding of `IsDensityOperatorCLM`. -/
theorem isDensityOperatorCLM_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    IsDensityOperatorCLM ρ = (0 ≤ ρ ∧ finTrace ρ = 1) := by rfl

/-- Characterization of `IsDensityOperatorCLM`. -/
@[simp, grind =]
theorem isDensityOperatorCLM_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} :
    IsDensityOperatorCLM ρ ↔ 0 ≤ ρ ∧ finTrace ρ = 1 := by rfl

/-- Correlation table `p(a, b | x, y) = Re Tr[ρ (E_x^a ⊗ G_y^b)]` of a finite-dimensional
mixed-state POVM strategy (`eq:model`, `supp:eq:tensor-model`). -/
def povmCorrelationTable {X Y A B : Type*} {dA dB : ℕ}
    (ρ : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB))
    (E : X → A → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (G : Y → B → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    BipartiteCorrelation X Y A B :=
  fun x y a b ↦
    (finTrace (ρ * (tensorLeftCLM (dB := dB) (E x a) * tensorRightCLM (dA := dA) (G y b)))).re

/-- Definitional formula for `povmCorrelationTable`. -/
theorem povmCorrelationTable_def {X Y A B : Type*} {dA dB : ℕ}
    (ρ : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB))
    (E : X → A → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (G : Y → B → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    povmCorrelationTable ρ E G = fun x y a b ↦
      (finTrace (ρ * (tensorLeftCLM (dB := dB) (E x a) * tensorRightCLM (dA := dA) (G y b)))).re :=
  by rfl

/-- Entrywise evaluation of `povmCorrelationTable`. -/
@[simp, grind =]
theorem povmCorrelationTable_apply {X Y A B : Type*} {dA dB : ℕ}
    (ρ : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB))
    (E : X → A → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (G : Y → B → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (x : X) (y : Y) (a : A) (b : B) :
    povmCorrelationTable ρ E G x y a b =
      (finTrace (ρ * (tensorLeftCLM (dB := dB) (E x a) * tensorRightCLM (dA := dA) (G y b)))).re :=
  by rfl

/-- Rank-one density operator `|ψ⟩⟨ψ|` associated with a unit vector `ψ`. -/
def pureStateDensity {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  InnerProductSpace.rankOne ℂ ψ ψ

/-- Definitional formula for `pureStateDensity`. -/
theorem pureStateDensity_def {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    pureStateDensity ψ = InnerProductSpace.rankOne ℂ ψ ψ := by rfl

/-- Action of `pureStateDensity ψ` on a vector `v`. -/
@[simp]
theorem pureStateDensity_apply {ι : Type*} [Fintype ι] (ψ v : EuclideanSpace ℂ ι) :
    pureStateDensity ψ v = ⟪ψ, v⟫_ℂ • ψ := by rfl

/-- `finTrace (|ψ⟩⟨ψ| * T) = ⟨ψ, T ψ⟩` for every operator `T`. -/
theorem finTrace_pureStateDensity_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    finTrace (pureStateDensity ψ * T) = ⟪ψ, T ψ⟫_ℂ := by
  let e : ι → EuclideanSpace ℂ ι := fun i ↦ PiLp.single 2 i (1 : ℂ)
  have hterm (i : ι) : ⟪e i, (pureStateDensity ψ * T) (e i)⟫_ℂ =
      ⟪ψ, T (e i)⟫_ℂ * ⟪e i, ψ⟫_ℂ := by
    change ⟪e i, ⟪ψ, T (e i)⟫_ℂ • ψ⟫_ℂ = _
    rw [inner_smul_right]
  have hψ : ψ = ∑ i : ι, ⟪e i, ψ⟫_ℂ • e i := by
    ext j
    have he (i : ι) : ⟪e i, ψ⟫_ℂ = ψ i := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [e]
      · intro k _ hki
        have : e i k = 0 := by simp [e, hki]
        simp [this]
      · simp
    simp only [he, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, e, PiLp.ofLp_single, Pi.single_apply]
    simp
  rw [finTrace_def]
  calc ∑ i : ι, ⟪e i, (pureStateDensity ψ * T) (e i)⟫_ℂ
      = ∑ i : ι, ⟪ψ, T (e i)⟫_ℂ * ⟪e i, ψ⟫_ℂ := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ i : ι, ⟪ψ, ⟪e i, ψ⟫_ℂ • T (e i)⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]
    _ = ⟪ψ, T (∑ i : ι, ⟪e i, ψ⟫_ℂ • e i)⟫_ℂ := by
        rw [map_sum, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
    _ = ⟪ψ, T ψ⟫_ℂ := by rw [← hψ]

/-- A unit vector `ψ` defines a density operator `|ψ⟩⟨ψ|`. -/
theorem isDensityOperatorCLM_pureStateDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsDensityOperatorCLM (pureStateDensity ψ) := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro v
    have h1 : ⟪pureStateDensity ψ v, v⟫_ℂ = ((‖⟪ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [pureStateDensity_apply, inner_smul_left, ← inner_conj_symm ψ v]
      have hcm := RCLike.conj_mul ⟪ψ, v⟫_ℂ
      simpa [Complex.ofReal_pow, mul_comm] using hcm
    rw [h1]
    exact ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re],
      by rw [RCLike.re_to_complex, Complex.ofReal_re]; positivity⟩
  · have h := finTrace_pureStateDensity_mul ψ 1
    rw [mul_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hψ] at h
    simpa using h

/-- Pure-state `povmCorrelationTable` agrees with `pvmCorrelationTable`. -/
theorem povmCorrelationTable_pureStateDensity {X Y A B : Type*} {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB))
    (E : X → A → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (G : Y → B → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    povmCorrelationTable (pureStateDensity ψ) E G =
      pvmCorrelationTable (fun x a ↦ tensorLeftCLM (dB := dB) (E x a))
        (fun y b ↦ tensorRightCLM (dA := dA) (G y b)) ψ := by
  ext x y a b
  rw [povmCorrelationTable_apply, pvmCorrelationTable_apply, finTrace_pureStateDensity_mul]

/-- Correlations realizable by a mixed-state POVM strategy on fixed local dimensions `(dA, dB)`. -/
def FixedDimQuantumCorrelations (X Y A B : Type*) [Fintype A] [Fintype B] (dA dB : ℕ) :
    Set (BipartiteCorrelation X Y A B) :=
  {p | 1 ≤ dA ∧ 1 ≤ dB ∧
    ∃ (ρ : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB))
      (E : X → A → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
      (G : Y → B → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)),
      IsDensityOperatorCLM ρ ∧ IsFiniteDimPOVM E ∧ IsFiniteDimPOVM G ∧
      p = povmCorrelationTable ρ E G}

/-- Definitional formula for `FixedDimQuantumCorrelations`. -/
theorem fixedDimQuantumCorrelations_def (X Y A B : Type*) [Fintype A] [Fintype B] (dA dB : ℕ) :
    FixedDimQuantumCorrelations X Y A B dA dB =
      {p | 1 ≤ dA ∧ 1 ≤ dB ∧
        ∃ (ρ : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB))
          (E : X → A → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
          (G : Y → B → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)),
          IsDensityOperatorCLM ρ ∧ IsFiniteDimPOVM E ∧ IsFiniteDimPOVM G ∧
          p = povmCorrelationTable ρ E G} := by rfl

/-- Membership characterization of `FixedDimQuantumCorrelations`. -/
@[simp]
theorem mem_fixedDimQuantumCorrelations_iff {X Y A B : Type*} [Fintype A] [Fintype B]
    {dA dB : ℕ} {p : BipartiteCorrelation X Y A B} :
    p ∈ FixedDimQuantumCorrelations X Y A B dA dB ↔
      1 ≤ dA ∧ 1 ≤ dB ∧
      ∃ (ρ : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB))
        (E : X → A → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
        (G : Y → B → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)),
        IsDensityOperatorCLM ρ ∧ IsFiniteDimPOVM E ∧ IsFiniteDimPOVM G ∧
        p = povmCorrelationTable ρ E G := by rfl

/-- Correlations realizable by arbitrary finite-dimensional mixed-state POVM strategies
(`eq:model`, `supp:eq:tensor-model`). -/
def MixedPOVMCorrelations (X Y A B : Type*) [Fintype A] [Fintype B] :
    Set (BipartiteCorrelation X Y A B) :=
  ⋃ dA : ℕ, ⋃ dB : ℕ, FixedDimQuantumCorrelations X Y A B dA dB

/-- Definitional formula for `MixedPOVMCorrelations`. -/
theorem mixedPOVMCorrelations_def (X Y A B : Type*) [Fintype A] [Fintype B] :
    MixedPOVMCorrelations X Y A B =
      ⋃ dA : ℕ, ⋃ dB : ℕ, FixedDimQuantumCorrelations X Y A B dA dB := by rfl

/-- Membership characterization of `MixedPOVMCorrelations`. -/
theorem mem_mixedPOVMCorrelations_iff {X Y A B : Type*} [Fintype A] [Fintype B]
    {p : BipartiteCorrelation X Y A B} :
    p ∈ MixedPOVMCorrelations X Y A B ↔
      ∃ dA dB : ℕ, p ∈ FixedDimQuantumCorrelations X Y A B dA dB := by
  simp [MixedPOVMCorrelations]

/-- Correlations realizable with local quantum dimensions at most `(dA, dB)` and arbitrary
measurable shared classical randomness: `p = ∫ r_ω dμ(ω)` for a probability space `(Ω, μ)` where
every branch `r_ω` has local dimensions `(dA_ω, dB_ω)` with `1 ≤ dA_ω ≤ dA` and `1 ≤ dB_ω ≤ dB`. -/
def SharedRandomnessQuantumCorrelations (X Y A B : Type*) [Fintype A] [Fintype B]
    (dA dB : ℕ) : Set (BipartiteCorrelation X Y A B) :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (r : Ω → BipartiteCorrelation X Y A B),
      (∀ x y a b, Integrable (fun ω ↦ r ω x y a b) μ) ∧
      (∀ ω, ∃ dA' dB', dA' ≤ dA ∧ dB' ≤ dB ∧
        r ω ∈ FixedDimQuantumCorrelations X Y A B dA' dB') ∧
      ∀ x y a b, p x y a b = ∫ ω, r ω x y a b ∂μ}

/-- Definitional formula for `SharedRandomnessQuantumCorrelations`. -/
theorem sharedRandomnessQuantumCorrelations_def (X Y A B : Type*) [Fintype A] [Fintype B]
    (dA dB : ℕ) :
    SharedRandomnessQuantumCorrelations X Y A B dA dB =
      {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (r : Ω → BipartiteCorrelation X Y A B),
          (∀ x y a b, Integrable (fun ω ↦ r ω x y a b) μ) ∧
          (∀ ω, ∃ dA' dB', dA' ≤ dA ∧ dB' ≤ dB ∧
            r ω ∈ FixedDimQuantumCorrelations X Y A B dA' dB') ∧
          ∀ x y a b, p x y a b = ∫ ω, r ω x y a b ∂μ} := by rfl

/-- Membership characterization of `SharedRandomnessQuantumCorrelations`. -/
@[simp]
theorem mem_sharedRandomnessQuantumCorrelations_iff {X Y A B : Type*} [Fintype A] [Fintype B]
    {dA dB : ℕ} {p : BipartiteCorrelation X Y A B} :
    p ∈ SharedRandomnessQuantumCorrelations X Y A B dA dB ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (r : Ω → BipartiteCorrelation X Y A B),
        (∀ x y a b, Integrable (fun ω ↦ r ω x y a b) μ) ∧
        (∀ ω, ∃ dA' dB', dA' ≤ dA ∧ dB' ≤ dB ∧
          r ω ∈ FixedDimQuantumCorrelations X Y A B dA' dB') ∧
        ∀ x y a b, p x y a b = ∫ ω, r ω x y a b ∂μ := by rfl

/-- Every fixed-dimension quantum correlation is a shared-randomness quantum correlation of the
same local dimensions (using a point mass on `Unit`). -/
theorem fixedDimQuantumCorrelations_subset_sharedRandomness {X Y A B : Type*}
    [Fintype A] [Fintype B] (dA dB : ℕ) :
    FixedDimQuantumCorrelations X Y A B dA dB ⊆
      SharedRandomnessQuantumCorrelations X Y A B dA dB := by
  intro p hp
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ ↦ p,
    fun _ _ _ _ ↦ integrable_const _, fun _ ↦ ⟨dA, dB, le_rfl, le_rfl, hp⟩,
    fun x y a b ↦ by simp⟩

end Papers.arxiv_2609_18865
