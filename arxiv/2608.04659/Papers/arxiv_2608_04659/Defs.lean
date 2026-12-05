module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Munaro, "Subdivided expanders and
   counterexamples to the Tree Product Conjecture", arXiv:2608.04659 (v1),
   https://arxiv.org/abs/2608.04659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExpanderRouting.SubdivisionSeparator
public import PaperLib.Combinatorics.SimpleGraph.PolynomialGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper Definitions and Auxiliary Bridges for `arxiv-2608.04659`

Provides the paper-specific definitions and bridges for Andrea Munaro,
*"Subdivided expanders and counterexamples to the Tree Product Conjecture"* (`arXiv:2608.04659v1`):

- `IsSubcubic`: degree at most `3` at every vertex.
- `periodicLevelSet`: periodic distance-level set `L(T, p, ξ) = {v | d_T(ρ, v) % p = ξ}`
  (paper §2).
- `subdivLength`: subdivision path length `k_n = ⌈(n / (log_2 n)^d)^(1 / (d - 1))⌉` (paper §3).
- `subdivOrder`: vertex count `n_s = n + (3n / 2) (k - 1)` of a `k`-subdivided `n`-vertex cubic
  graph (paper §3), together with `card_uniformSubdivision_eq_subdivOrder`.
-/

public section

namespace Papers.arxiv_2608_04659

section Definitions

/-- A finite simple graph `G` is *subcubic* if every vertex has degree at most `3`. -/
@[expose] def IsSubcubic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v ≤ 3

/-- Definitional expansion of `IsSubcubic`. -/
theorem isSubcubic_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsSubcubic G = ∀ v : V, G.degree v ≤ 3 :=
  rfl

/-- Logical characterization of `IsSubcubic`. -/
@[simp]
theorem isSubcubic_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsSubcubic G ↔ ∀ v : V, G.degree v ≤ 3 :=
  Iff.rfl

/-- Every cubic (`3`-regular) finite simple graph is subcubic. -/
theorem isSubcubic_of_isRegularOfDegree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    IsSubcubic G := fun v ↦
  (hreg v).le

/-- The periodic level set `L(T, p, ξ) = {v ∈ V(T) | d_T(ρ, v) ≡ ξ (mod p)}` relative to a
chosen root `ρ` in a graph `T`. -/
@[expose] noncomputable def periodicLevelSet {V : Type*} (T : SimpleGraph V) (ρ : V)
    (p ξ : ℕ) : Set V :=
  {v : V | T.dist ρ v % p = ξ}

/-- Membership characterization for `periodicLevelSet`. -/
@[simp]
theorem mem_periodicLevelSet_iff {V : Type*} {T : SimpleGraph V} {ρ v : V} {p ξ : ℕ} :
    v ∈ periodicLevelSet T ρ p ξ ↔ T.dist ρ v % p = ξ :=
  Iff.rfl

/-- Subdivision path length `k_n = ⌈(n / (log_2 n)^d)^(1 / (d - 1))⌉` from §3 of the paper. -/
@[expose] noncomputable def subdivLength (d : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) ^ (1 / (d - 1)))

/-- Definitional expansion of `subdivLength`. -/
theorem subdivLength_def (d : ℝ) (n : ℕ) :
    subdivLength d n = Nat.ceil (((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ d) ^ (1 / (d - 1))) :=
  rfl

/-- Vertex count formula `n_s = n + (3 * n / 2) * (k - 1)` for a `k`-subdivision of an
`n`-vertex cubic graph. -/
@[expose] def subdivOrder (n k : ℕ) : ℕ :=
  n + (3 * n / 2) * (k - 1)

/-- Definitional expansion of `subdivOrder`. -/
theorem subdivOrder_def (n k : ℕ) :
    subdivOrder n k = n + (3 * n / 2) * (k - 1) :=
  rfl

/-- For any cubic graph `G` on `n = Fintype.card V` vertices, the uniform `k`-subdivision
`G.uniformSubdivision k` has exactly `subdivOrder n k` vertices. -/
theorem card_uniformSubdivision_eq_subdivOrder {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (k : ℕ) :
    Fintype.card (V ⊕ Σ _ : G.edgeFinset, Fin (k - 1)) = subdivOrder (Fintype.card V) k := by
  have hhand := SimpleGraph.two_mul_card_edgeFinset_of_isRegularOfDegree G hreg
  have he : G.edgeFinset.card = 3 * Fintype.card V / 2 := by omega
  rw [SimpleGraph.card_uniformSubdivision, he, subdivOrder_def]

/-- Real cast identity `subdivOrder n k = n + (3 * n / 2) * (k - 1)` for even `n` and `k ≥ 1`. -/
theorem subdivOrder_cast_eq {n k : ℕ} (heven : Even n) (hk : 1 ≤ k) :
    (subdivOrder n k : ℝ) = (n : ℝ) + 3 * (n : ℝ) / 2 * ((k : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := heven
  have hdiv : 3 * (m + m) / 2 = 3 * m := by omega
  rw [subdivOrder_def, hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]
  push_cast
  ring

end Definitions

end Papers.arxiv_2608_04659
