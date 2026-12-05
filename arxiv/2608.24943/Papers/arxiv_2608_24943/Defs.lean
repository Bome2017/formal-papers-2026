module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Brezhnev, "A Note on the Measure of
   Vector and Pythagorean Theorem", arXiv:2608.24943 (v2), https://arxiv.org/abs/2608.24943.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quantitative Vector Measures and Coordinate-Representation Axioms

This module formalizes the foundational definitions and elementary structural lemmas for
quantitative measures of vectors on real vector spaces (`arXiv:2608.24943v2`, `QMP-arXiv.tex`).

## Main declarations

- `QuantitativeMeasure`: nonnegative nonconstant functional `Q : V → ℝ` (Definition 1).
- `alephMap`: four-argument coordinate representation `ℵ(a, b; u, v) = Q (a • u + b • v)`
  (Remark 1).
- `AreParallel`: geometric parallelism `∃ k ≠ 0, v = k • u`.
- `lemma1_semigroup_compatibility`: additive semigroup compatibility on an additive pair
  (Lemma 1).
- `remark2_non_global_additivity`: counterexample showing `Q` is not globally additive on all
  pairs (Remark 2).
- `PreservesFibres` and `lemma2_fibre_factorization`: equivalence between fibre preservation under
  scalar multiplication and existence of a scalar action `Q (c • v) = C c (Q v)` (Lemma 2).
- `HasScalarAction`, `IsCoordinateAdditive`, `IsBInvariantPair`, `IsAdmissibleAlephPair`: the
  coordinate-representation axioms `(3)`, `(4)`, `(4*)` (Definition 2).
- `additivityDefect` and `IsQOrthogonal`: additivity defect `Δ(u, v) = Q (u + v) - Q u - Q v`
  and induced orthogonality `Δ(u, v) = 0`.

## Source correspondence

- `QMP-arXiv.tex`, lines 319–345: Definition 1 (`QuantitativeMeasure`) and Remark 1 (`alephMap`).
- `QMP-arXiv.tex`, lines 408–460: Lemma 1 (`lemma1_semigroup_compatibility`), Remark 2
  (`remark2_non_global_additivity`), and parallelism (`AreParallel`).
- `QMP-arXiv.tex`, lines 501–538: fibre preservation (`PreservesFibres`) and Lemma 2
  (`lemma2_fibre_factorization`).
- `QMP-arXiv.tex`, lines 546–656: `𝔅`-invariance (`IsBInvariantPair`) and Definition 2
  (`IsAdmissibleAlephPair`).
- `QMP-arXiv.tex`, lines 1265–1370: additivity defect (`additivityDefect`) and induced
  orthogonality (`IsQOrthogonal`).
-/

namespace Papers.arxiv_2608_24943

section CoreDefs

universe u

/-- **Definition 1** (`QMP-arXiv.tex:319-324`): A quantitative measure (quantification) of vectors
on a real vector space `V` is a nonconstant map `Q : V → ℝ` taking values in the additive
semigroup `ℝ≥0 = [0, ∞)`. -/
@[ext]
public structure QuantitativeMeasure (V : Type u) [AddCommGroup V] [Module ℝ V] where
  /-- Underlying scalar-valued functional on `V`. -/
  toFun : V → ℝ
  /-- Values lie in the nonnegative additive semigroup `ℝ≥0`. -/
  nonneg : ∀ v : V, 0 ≤ toFun v
  /-- The functional is nonconstant on `V`. -/
  nonconst : ∃ v w : V, toFun v ≠ toFun w

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

public instance instCoeFunQuantitativeMeasure :
    CoeFun (QuantitativeMeasure V) (fun _ ↦ V → ℝ) where
  coe Q := Q.toFun

@[simp]
public theorem coe_mk (f : V → ℝ) (hnonneg : ∀ v, 0 ≤ f v) (hnonconst : ∃ v w, f v ≠ f w) :
    ((⟨f, hnonneg, hnonconst⟩ : QuantitativeMeasure V) : V → ℝ) = f :=
  rfl

/-- **Remark 1** (`QMP-arXiv.tex:334-339`): The four-argument map
`ℵ(a, b; u, v) = Q (a • u + b • v)` realizing `Q` on linear combinations of `(u, v)`. -/
@[expose]
public def alephMap (Q : QuantitativeMeasure V) (a b : ℝ) (u v : V) : ℝ :=
  Q (a • u + b • v)

public theorem alephMap_def (Q : QuantitativeMeasure V) :
    alephMap Q = fun a b u v ↦ Q (a • u + b • v) :=
  rfl

@[simp]
public theorem alephMap_apply (Q : QuantitativeMeasure V) (a b : ℝ) (u v : V) :
    alephMap Q a b u v = Q (a • u + b • v) :=
  rfl

/-- Geometric parallelism (`QMP-arXiv.tex:455-458`): `u ∥ v` means `v = k • u` for some nonzero
scalar `k ∈ ℝ \ {0}`. -/
@[expose]
public def AreParallel (u v : V) : Prop :=
  ∃ k : ℝ, k ≠ 0 ∧ v = k • u

@[simp]
public theorem areParallel_iff (u v : V) :
    AreParallel u v ↔ ∃ k : ℝ, k ≠ 0 ∧ v = k • u :=
  Iff.rfl

omit [Module ℝ V] in
/-- **Lemma 1** (`QMP-arXiv.tex:408-429`): When a binary combination operation `A_plus` in the
additive semigroup `(ℝ≥0, +)` represents vector addition `L (u + v) = A_plus (L u) (L v)` via
semigroup addition `A_plus x y = x + y` at a pair `(u₀, v₀)`, `L` satisfies additivity
`L (u₀ + v₀) = L u₀ + L v₀`. -/
public theorem lemma1_semigroup_compatibility
    (L : V → ℝ) (A_plus : ℝ → ℝ → ℝ) (u₀ v₀ : V)
    (hrep : L (u₀ + v₀) = A_plus (L u₀) (L v₀))
    (hadd : ∀ x y : ℝ, A_plus x y = x + y) :
    L (u₀ + v₀) = L u₀ + L v₀ := by
  rw [hrep, hadd]

/-- **Remark 2** (`QMP-arXiv.tex:432-450`): A quantitative measure `Q` that is additive on an
orthogonal basis is not globally additive on all pairs `(u, v) ∈ V × V`; for instance, on
`ℝ` with `Q x = x ^ 2`, `Q (1 + 1) = 4 ≠ 2 = Q 1 + Q 1`. -/
public theorem remark2_non_global_additivity :
    ∃ Q : QuantitativeMeasure ℝ, ∃ u : ℝ, Q (u + u) ≠ Q u + Q u := by
  refine ⟨⟨fun x ↦ x ^ 2, fun x ↦ by positivity, ⟨0, 1, by norm_num⟩⟩, 1, ?_⟩
  norm_num

/-- Fibre preservation under scalar multiplication (`QMP-arXiv.tex:501-505`, eq. `(5)`):
`Q u = Q v → Q (c • u) = Q (c • v)` for all `c ∈ ℝ` and `u, v ∈ V`. -/
@[expose]
public def PreservesFibres (Q : QuantitativeMeasure V) : Prop :=
  ∀ (c : ℝ) (u v : V), Q u = Q v → Q (c • u) = Q (c • v)

@[simp]
public theorem preservesFibres_iff (Q : QuantitativeMeasure V) :
    PreservesFibres Q ↔ ∀ (c : ℝ) (u v : V), Q u = Q v → Q (c • u) = Q (c • v) :=
  Iff.rfl

/-- Scalar-action factorization (`QMP-arXiv.tex:635-638`, axiom `(3)`):
`Q (c • v) = C c (Q v)` for all `(c, v) ∈ ℝ × V`. -/
@[expose]
public def HasScalarAction (Q : QuantitativeMeasure V) (C : ℝ → ℝ → ℝ) : Prop :=
  ∀ (c : ℝ) (v : V), Q (c • v) = C c (Q v)

@[simp]
public theorem hasScalarAction_iff (Q : QuantitativeMeasure V) (C : ℝ → ℝ → ℝ) :
    HasScalarAction Q C ↔ ∀ (c : ℝ) (v : V), Q (c • v) = C c (Q v) :=
  Iff.rfl

/-- **Lemma 2** (`QMP-arXiv.tex:512-538`): Fibre preservation `PreservesFibres Q` holds if and
only if there exists a family of numerical functions `C : ℝ → ℝ → ℝ` (mapping `ℝ≥0` to `ℝ≥0` on
the range of `Q`) such that `Q (c • v) = C c (Q v)` for all `(c, v) ∈ ℝ × V`. -/
public theorem lemma2_fibre_factorization (Q : QuantitativeMeasure V) :
    PreservesFibres Q ↔ ∃ C : ℝ → ℝ → ℝ, HasScalarAction Q C := by
  classical
  constructor
  · intro hfib
    refine ⟨fun c r ↦ if h : ∃ v : V, Q v = r then Q (c • Classical.choose h) else 0, ?_⟩
    intro c v
    have hex : ∃ w : V, Q w = Q v := ⟨v, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hfib c v (Classical.choose hex) (Classical.choose_spec hex).symm
  · rintro ⟨C, hC⟩ c u v huv
    rw [hC c u, hC c v, huv]

/-- Coordinate additivity along a pair `(u, v)` (`QMP-arXiv.tex:640-644`, axiom `(4)`):
`Q (a • u + b • v) = Q (a • u) + Q (b • v)` for all `a, b ∈ ℝ`. -/
@[expose]
public def IsCoordinateAdditive (Q : QuantitativeMeasure V) (u v : V) : Prop :=
  ∀ a b : ℝ, Q (a • u + b • v) = Q (a • u) + Q (b • v)

@[simp]
public theorem isCoordinateAdditive_iff (Q : QuantitativeMeasure V) (u v : V) :
    IsCoordinateAdditive Q u v ↔ ∀ a b : ℝ, Q (a • u + b • v) = Q (a • u) + Q (b • v) :=
  Iff.rfl

/-- Basis-swap (`𝔅`) invariance along `(u, v)` (`QMP-arXiv.tex:646-649`, axiom `(4*)`):
`Q (a • u + b • v) = Q (a • v + b • u)` for all `a, b ∈ ℝ`. -/
@[expose]
public def IsBInvariantPair (Q : QuantitativeMeasure V) (u v : V) : Prop :=
  ∀ a b : ℝ, Q (a • u + b • v) = Q (a • v + b • u)

@[simp]
public theorem isBInvariantPair_iff (Q : QuantitativeMeasure V) (u v : V) :
    IsBInvariantPair Q u v ↔ ∀ a b : ℝ, Q (a • u + b • v) = Q (a • v + b • u) :=
  Iff.rfl

/-- **Definition 2** (`QMP-arXiv.tex:628-656`, axioms `(3)`, `(4)`, `(4*)`): A pair `(u, v)` in
`V` is an admissible `ℵ`-pair for `Q` if `Q` admits a scalar action `(3)` and satisfies both
coordinate additivity `(4)` and swap symmetry `(4*)` along `(u, v)`. -/
public structure IsAdmissibleAlephPair (Q : QuantitativeMeasure V) (u v : V) : Prop where
  /-- Axiom `(3)`: scalar multiplication acts on `Q`-values via `C c`. -/
  scalar_action : ∃ C : ℝ → ℝ → ℝ, HasScalarAction Q C
  /-- Axiom `(4)`: `Q (a • u + b • v) = Q (a • u) + Q (b • v)`. -/
  coord_additive : IsCoordinateAdditive Q u v
  /-- Axiom `(4*)`: `Q (a • u + b • v) = Q (a • v + b • u)`. -/
  swap_invariant : IsBInvariantPair Q u v

/-- Additivity defect (`QMP-arXiv.tex:1265, 1365`):
`Δ(u, v) = Q (u + v) - Q u - Q v`. -/
@[expose]
public def additivityDefect (Q : QuantitativeMeasure V) (u v : V) : ℝ :=
  Q (u + v) - Q u - Q v

public theorem additivityDefect_def (Q : QuantitativeMeasure V) :
    additivityDefect Q = fun u v ↦ Q (u + v) - Q u - Q v :=
  rfl

@[simp]
public theorem additivityDefect_apply (Q : QuantitativeMeasure V) (u v : V) :
    additivityDefect Q u v = Q (u + v) - Q u - Q v :=
  rfl

/-- Induced `Q`-orthogonality (`QMP-arXiv.tex:1367-1369`): `u ⊥ v` iff `Δ(u, v) = 0`. -/
@[expose]
public def IsQOrthogonal (Q : QuantitativeMeasure V) (u v : V) : Prop :=
  additivityDefect Q u v = 0

@[simp]
public theorem isQOrthogonal_iff (Q : QuantitativeMeasure V) (u v : V) :
    IsQOrthogonal Q u v ↔ Q (u + v) = Q u + Q v := by
  simp only [IsQOrthogonal, additivityDefect_apply]
  constructor <;> intro h <;> linarith

/-- Axiom `(4)` implies `Q 0 = 0`. -/
public theorem map_zero_of_isCoordinateAdditive {Q : QuantitativeMeasure V} {u v : V}
    (hadd : IsCoordinateAdditive Q u v) : Q 0 = 0 := by
  have h0 := hadd 0 0
  simp only [zero_smul, add_zero] at h0
  linarith

/-- Any admissible `ℵ`-pair satisfies `Q 0 = 0`. -/
public theorem map_zero_of_isAdmissibleAlephPair {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) : Q 0 = 0 :=
  map_zero_of_isCoordinateAdditive hadm.coord_additive

/-- Axiom `(4*)` evaluated at `(1, 0)` forces `Q u = Q v` (`QMP-arXiv.tex:868`). -/
public theorem map_fst_eq_snd_of_isBInvariantPair {Q : QuantitativeMeasure V} {u v : V}
    (hswap : IsBInvariantPair Q u v) : Q u = Q v := by
  have h10 := hswap 1 0
  simp only [one_smul, zero_smul, add_zero] at h10
  exact h10

/-- Any admissible `ℵ`-pair satisfies `Q u = Q v`. -/
public theorem map_fst_eq_snd_of_isAdmissibleAlephPair {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) : Q u = Q v :=
  map_fst_eq_snd_of_isBInvariantPair hadm.swap_invariant

/-- If `Q` is not identically zero on `Submodule.span ℝ {u, v}` and `(u, v)` is an admissible
`ℵ`-pair, then `0 < Q u`. -/
public theorem map_pos_of_nontrivial_span {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v)
    (hspan : ∃ w ∈ Submodule.span ℝ ({u, v} : Set V), Q w ≠ 0) :
    0 < Q u := by
  rcases hspan with ⟨w, hw, hQw⟩
  rw [Submodule.mem_span_pair] at hw
  rcases hw with ⟨a, b, rfl⟩
  by_contra hle
  have hQu0 : Q u = 0 := le_antisymm (not_lt.mp hle) (Q.nonneg u)
  have hQv0 : Q v = 0 := by rw [← map_fst_eq_snd_of_isAdmissibleAlephPair hadm, hQu0]
  rcases hadm.scalar_action with ⟨C, hC⟩
  have hC0 : ∀ c : ℝ, C c 0 = 0 := by
    intro c
    have h0 := hC c 0
    rw [smul_zero, map_zero_of_isAdmissibleAlephPair hadm] at h0
    exact h0.symm
  have hQa : Q (a • u) = 0 := by rw [hC a u, hQu0, hC0 a]
  have hQb : Q (b • v) = 0 := by rw [hC b v, hQv0, hC0 b]
  apply hQw
  rw [hadm.coord_additive a b, hQa, hQb, add_zero]

end CoreDefs

end Papers.arxiv_2608_24943
