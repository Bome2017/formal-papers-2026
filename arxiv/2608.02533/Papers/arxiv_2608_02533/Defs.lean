module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.MachineLearning.PACLearning.Compression.Basic
public import CslibFrontier.MachineLearning.PACLearning.NatarajanDimension
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Combinatorics.Hypergraph.CompletePartiteCover

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option

/-!
# Core Definitions for "Optimal Unambiguous DNFs and Alon-Saks-Seymour"

Shared mathematical definitions bridging `Mathlib`, `Cslib`, `CslibFrontier`, and `PaperLib`
carriers for the formalization of Chirag Pabbaraju, *Optimal Unambiguous DNFs and
Alon-Saks-Seymour* (`arXiv:2608.02533`).

## Main definitions

* Unambiguous DNFs and certificate complexity: `IsUnambiguousDNF`, `dnfWidth`,
  `unambiguousOneCertComplexity` (`UC₁`), `zeroCertComplexity` (`C₀`), `oneCertComplexity` (`C₁`).
* Partial Boolean functions and certificates: `PartialBoolFun`, `PartialForces`,
  `PartialForcesNot`, `partialCertComplexityAt`, `partialZeroCertComplexity`,
  `partialOneCertComplexity`, `partialCertComplexity`, `notZeroCertComplexityAt`,
  `notOneCertComplexityAt`.
* Intersecting hypergraphs: `FinHypergraph`, `FinHypergraph.IsIntersecting`,
  `FinHypergraph.rank`, `IsMonochromatic`, `FinHypergraph.IsHittingSet`.
* Communication complexity and Clique vs. Independent Set: `liftFun`, `cov0`, `par1`,
  `detCommComplexity`, `commRank`, `coNondetCommComplexity`, `cisFun`.
* Graph biclique partition number: `bicliquePartitionNumber`.
* Multiclass sample compression with side information: `SampleCompressionSchemeWithSideInfo`.
-/

public section

open Finset Cslib Cslib.QueryComplexity Cslib.Logic.PL
open Cslib.Communication Cslib.Communication.Nondeterministic
open Cslib.MachineLearning.PACLearning

namespace Papers.arxiv_2608_02533

/-! ### Unambiguous DNFs and 0/1-certificate complexity -/

section UnambiguousDNF

variable {n : ℕ}

/-- A DNF formula `φ : DNF (Fin n)` is *unambiguous* if on every input `x : BitString n`, at most
one term in the list `φ` evaluates to `true` (indexed by position in `φ`, so repeated terms are
also forbidden from simultaneously evaluating to `true`). -/
@[expose] def IsUnambiguousDNF (φ : DNF (Fin n)) : Prop :=
  ∀ x : BitString n, ∀ i j : Fin φ.length,
    (φ[i]).eval x = true → (φ[j]).eval x = true → i = j

/-- The *term-width* of a DNF formula: the maximum number of literals in any of its terms. -/
@[expose] def dnfWidth (φ : DNF (Fin n)) : ℕ :=
  (φ.map List.length).foldr max 0

/-- Every term of a DNF has length at most its `dnfWidth`. -/
theorem length_le_dnfWidth {φ : DNF (Fin n)} {t : Term (Fin n)} (ht : t ∈ φ) :
    t.length ≤ dnfWidth φ := by
  induction φ with
  | nil => cases ht
  | cons a l ih =>
    simp only [dnfWidth, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- A DNF has term-width at most `w` if and only if every term has at most `w` literals. -/
theorem dnfWidth_le_iff {φ : DNF (Fin n)} {w : ℕ} :
    dnfWidth φ ≤ w ↔ ∀ t ∈ φ, t.length ≤ w := by
  induction φ with
  | nil => simp [dnfWidth]
  | cons a l ih =>
    simp only [dnfWidth, List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ => ih

/-- The DNF of all `1`-inputs as full minterms (each of width `n`) represents `f` unambiguously. -/
theorem exists_unambiguousDNF (f : BooleanFunction n) :
    ∃ φ : DNF (Fin n), IsUnambiguousDNF φ ∧ (∀ x, φ.eval x = f x) ∧ dnfWidth φ ≤ n := by
  classical
  let termOf (a : BitString n) : Term (Fin n) :=
    (List.finRange n).map fun i => (i, a i)
  have hterm_eval (a x : BitString n) : (termOf a).eval x = true ↔ x = a := by
    rw [Term.eval_eq_true_iff]
    constructor
    · intro h
      funext i
      exact h (i, a i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · rintro rfl l hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      rfl
  let ones : List (BitString n) := (Finset.univ.filter fun a : BitString n => f a = true).toList
  have hnodup : ones.Nodup := Finset.nodup_toList _
  let φ : DNF (Fin n) := ones.map termOf
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x i j hi hj
    have hlen : φ.length = ones.length := List.length_map _
    have hi' : (termOf ones[i.val]).eval x = true := by simpa [φ] using hi
    have hj' : (termOf ones[j.val]).eval x = true := by simpa [φ] using hj
    have heq : ones[i.val] = ones[j.val] :=
      ((hterm_eval _ x).mp hi').symm.trans ((hterm_eval _ x).mp hj')
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, htx⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have hxa : x = a := (hterm_eval a x).mp htx
      subst hxa
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
    · intro hfx
      refine ⟨termOf x, List.mem_map.mpr ⟨x, ?_, rfl⟩, (hterm_eval x x).mpr rfl⟩
      exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
  · rw [dnfWidth_le_iff]
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [termOf]

/-- The *unambiguous 1-certificate complexity* `UC₁(f)` of a Boolean function `f : {0,1}ⁿ → {0,1}`:
the minimum term-width of an unambiguous DNF computing `f`. -/
noncomputable def unambiguousOneCertComplexity (f : BooleanFunction n) : ℕ :=
  sInf {w : ℕ | ∃ φ : DNF (Fin n), IsUnambiguousDNF φ ∧ (∀ x, φ.eval x = f x) ∧ dnfWidth φ ≤ w}

/-- Exhibiting an unambiguous DNF of width `≤ w` computing `f` bounds `UC₁(f) ≤ w`. -/
theorem unambiguousOneCertComplexity_le {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hunamb : IsUnambiguousDNF φ) (heval : ∀ x, φ.eval x = f x) {w : ℕ} (hw : dnfWidth φ ≤ w) :
    unambiguousOneCertComplexity f ≤ w :=
  Nat.sInf_le ⟨φ, hunamb, heval, hw⟩

/-- Some unambiguous DNF computing `f` achieves term-width `≤ UC₁(f)`. -/
theorem exists_unambiguousDNF_width_le (f : BooleanFunction n) :
    ∃ φ : DNF (Fin n), IsUnambiguousDNF φ ∧ (∀ x, φ.eval x = f x) ∧
      dnfWidth φ ≤ unambiguousOneCertComplexity f :=
  Nat.sInf_mem (s := {w | ∃ φ : DNF (Fin n), IsUnambiguousDNF φ ∧ (∀ x, φ.eval x = f x) ∧
    dnfWidth φ ≤ w}) ⟨n, exists_unambiguousDNF f⟩

/-- The *0-certificate complexity* `C₀(f)` of a Boolean function `f`: the maximum of `C(f, x)` over
all `0`-inputs `x` (`f x = false`). Returns `0` if `f` has no `0`-inputs. -/
def zeroCertComplexity (f : BooleanFunction n) : ℕ :=
  (Finset.univ.filter fun x : BitString n => f x = false).sup (certificateComplexityAt f)

/-- The *1-certificate complexity* `C₁(f)` of a Boolean function `f`: the maximum of `C(f, x)` over
all `1`-inputs `x` (`f x = true`). Returns `0` if `f` has no `1`-inputs. -/
def oneCertComplexity (f : BooleanFunction n) : ℕ :=
  (Finset.univ.filter fun x : BitString n => f x = true).sup (certificateComplexityAt f)

/-- For any `0`-input `x`, `C(f, x) ≤ C₀(f)`. -/
theorem certificateComplexityAt_le_zeroCertComplexity {f : BooleanFunction n} {x : BitString n}
    (hx : f x = false) : certificateComplexityAt f x ≤ zeroCertComplexity f :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- Upper-bound rule for `zeroCertComplexity`: if `C(f, x) ≤ k` for every `0`-input `x`,
then `C₀(f) ≤ k`. -/
theorem zeroCertComplexity_le {f : BooleanFunction n} {k : ℕ}
    (h : ∀ x : BitString n, f x = false → certificateComplexityAt f x ≤ k) :
    zeroCertComplexity f ≤ k :=
  Finset.sup_le fun x hx => h x (Finset.mem_filter.mp hx).2

/-- For any `1`-input `x`, `C(f, x) ≤ C₁(f)`. -/
theorem certificateComplexityAt_le_oneCertComplexity {f : BooleanFunction n} {x : BitString n}
    (hx : f x = true) : certificateComplexityAt f x ≤ oneCertComplexity f :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- `C₀(f) ≤ C(f)`. -/
theorem zeroCertComplexity_le_certificateComplexity (f : BooleanFunction n) :
    zeroCertComplexity f ≤ certificateComplexity f :=
  Finset.sup_le fun x _ => certificateComplexityAt_le_certificateComplexity f x

/-- `C₁(f) ≤ C(f)`. -/
theorem oneCertComplexity_le_certificateComplexity (f : BooleanFunction n) :
    oneCertComplexity f ≤ certificateComplexity f :=
  Finset.sup_le fun x _ => certificateComplexityAt_le_certificateComplexity f x

/-- `C(f) = max(C₀(f), C₁(f))`. -/
theorem certificateComplexity_eq_max (f : BooleanFunction n) :
    certificateComplexity f = max (zeroCertComplexity f) (oneCertComplexity f) := by
  refine le_antisymm (Finset.sup_le fun x _ => ?_)
    (max_le (zeroCertComplexity_le_certificateComplexity f)
      (oneCertComplexity_le_certificateComplexity f))
  cases hx : f x
  · exact (certificateComplexityAt_le_zeroCertComplexity hx).trans (le_max_left _ _)
  · exact (certificateComplexityAt_le_oneCertComplexity hx).trans (le_max_right _ _)

end UnambiguousDNF

/-! ### Partial Boolean functions and certificates -/

section PartialFunctions

variable {n : ℕ}

/-- A partial Boolean function `f : {0,1}ⁿ → {0,1,*}`, represented with `none` for `*` and
`some false` / `some true` for `0` / `1`. -/
abbrev PartialBoolFun (n : ℕ) : Type := BitString n → Option Bool

/-- A partial assignment `ρ` forces a partial function `f` to take value `some b`. -/
@[expose] def PartialForces (f : PartialBoolFun n) (ρ : PartialAssignment n) (b : Bool) : Prop :=
  ∀ x : BitString n, Agrees ρ x → f x = some b

/-- A partial assignment `ρ` forces a partial function `f` not to take value `some b`
(a `b̄`-certificate: `f x ≠ some b` for all extensions `x` consistent with `ρ`). -/
@[expose] def PartialForcesNot (f : PartialBoolFun n) (ρ : PartialAssignment n) (b : Bool) : Prop :=
  ∀ x : BitString n, Agrees ρ x → f x ≠ some b

/-- The certificate complexity of a partial function `f` at `x` with `f x = some b`: the minimum
size of a partial assignment consistent with `x` forcing `f = some b`. -/
noncomputable def partialCertComplexityAt (f : PartialBoolFun n) (x : BitString n) (b : Bool) : ℕ :=
  sInf {s : ℕ | ∃ ρ : PartialAssignment n, Agrees ρ x ∧ PartialForces f ρ b ∧ size ρ ≤ s}

/-- Upper-bound rule for `partialCertComplexityAt`. -/
theorem partialCertComplexityAt_le {f : PartialBoolFun n} {x : BitString n} {b : Bool}
    {ρ : PartialAssignment n} (hA : Agrees ρ x) (hF : PartialForces f ρ b) :
    partialCertComplexityAt f x b ≤ size ρ :=
  Nat.sInf_le ⟨ρ, hA, hF, le_rfl⟩

/-- When `f x = some b`, `partialCertComplexityAt f x b` is attained by a forcing partial
assignment of size `≤ partialCertComplexityAt f x b`. -/
theorem exists_partialCert_of_eq {f : PartialBoolFun n} {x : BitString n} {b : Bool}
    (hx : f x = some b) :
    ∃ ρ : PartialAssignment n, Agrees ρ x ∧ PartialForces f ρ b ∧
      size ρ ≤ partialCertComplexityAt f x b := by
  have hne : {s : ℕ | ∃ ρ : PartialAssignment n, Agrees ρ x ∧ PartialForces f ρ b ∧
      size ρ ≤ s}.Nonempty := by
    refine ⟨n, ofBitString x, agrees_ofBitString_iff.mpr rfl, fun y hy => ?_, by simp⟩
    rw [agrees_ofBitString_iff.mp hy, hx]
  exact Nat.sInf_mem hne

/-- The `0`-certificate complexity `C₀(f)` of a partial function `f`. -/
noncomputable def partialZeroCertComplexity (f : PartialBoolFun n) : ℕ :=
  (Finset.univ.filter fun x : BitString n => f x = some false).sup
    fun x => partialCertComplexityAt f x false

/-- The `1`-certificate complexity `C₁(f)` of a partial function `f`. -/
noncomputable def partialOneCertComplexity (f : PartialBoolFun n) : ℕ :=
  (Finset.univ.filter fun x : BitString n => f x = some true).sup
    fun x => partialCertComplexityAt f x true

/-- The certificate complexity `C(f) = max(C₀(f), C₁(f))` of a partial function `f`. -/
noncomputable def partialCertComplexity (f : PartialBoolFun n) : ℕ :=
  max (partialZeroCertComplexity f) (partialOneCertComplexity f)

/-- For any `x` with `f x = some false`, `partialCertComplexityAt f x false ≤ C(f)`. -/
theorem partialCertComplexityAt_false_le {f : PartialBoolFun n} {x : BitString n}
    (hx : f x = some false) : partialCertComplexityAt f x false ≤ partialCertComplexity f :=
  (Finset.le_sup (f := fun y => partialCertComplexityAt f y false)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)).trans (le_max_left _ _)

/-- For any `x` with `f x = some true`, `partialCertComplexityAt f x true ≤ C(f)`. -/
theorem partialCertComplexityAt_true_le {f : PartialBoolFun n} {x : BitString n}
    (hx : f x = some true) : partialCertComplexityAt f x true ≤ partialCertComplexity f :=
  (Finset.le_sup (f := fun y => partialCertComplexityAt f y true)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)).trans (le_max_right _ _)

/-- Upper-bound rule for `partialCertComplexity`: if every `0`-input and every `1`-input has
certificate complexity at most `k`, then `C(f) ≤ k`. -/
theorem partialCertComplexity_le {f : PartialBoolFun n} {k : ℕ}
    (h0 : ∀ x : BitString n, f x = some false → partialCertComplexityAt f x false ≤ k)
    (h1 : ∀ x : BitString n, f x = some true → partialCertComplexityAt f x true ≤ k) :
    partialCertComplexity f ≤ k :=
  max_le (Finset.sup_le fun x hx => h0 x (Finset.mem_filter.mp hx).2)
    (Finset.sup_le fun x hx => h1 x (Finset.mem_filter.mp hx).2)

/-- The `0̄`-certificate complexity `C_{0̄}(f, x)` at `x`: minimum size of a partial assignment
consistent with `x` forcing `f ≠ some false`. -/
noncomputable def notZeroCertComplexityAt (f : PartialBoolFun n) (x : BitString n) : ℕ :=
  sInf {s : ℕ | ∃ ρ : PartialAssignment n, Agrees ρ x ∧ PartialForcesNot f ρ false ∧ size ρ ≤ s}

/-- The `1̄`-certificate complexity `C_{1̄}(f, x)` at `x`: minimum size of a partial assignment
consistent with `x` forcing `f ≠ some true`. -/
noncomputable def notOneCertComplexityAt (f : PartialBoolFun n) (x : BitString n) : ℕ :=
  sInf {s : ℕ | ∃ ρ : PartialAssignment n, Agrees ρ x ∧ PartialForcesNot f ρ true ∧ size ρ ≤ s}

/-- Upper-bound rule for `notZeroCertComplexityAt`. -/
theorem notZeroCertComplexityAt_le {f : PartialBoolFun n} {x : BitString n}
    {ρ : PartialAssignment n} (hA : Agrees ρ x) (hF : PartialForcesNot f ρ false) :
    notZeroCertComplexityAt f x ≤ size ρ :=
  Nat.sInf_le ⟨ρ, hA, hF, le_rfl⟩

/-- Upper-bound rule for `notOneCertComplexityAt`. -/
theorem notOneCertComplexityAt_le {f : PartialBoolFun n} {x : BitString n}
    {ρ : PartialAssignment n} (hA : Agrees ρ x) (hF : PartialForcesNot f ρ true) :
    notOneCertComplexityAt f x ≤ size ρ :=
  Nat.sInf_le ⟨ρ, hA, hF, le_rfl⟩

/-- Lower-bound rule for `notZeroCertComplexityAt` when `f x ≠ some false`. -/
theorem le_notZeroCertComplexityAt {f : PartialBoolFun n} {x : BitString n}
    (hx : f x ≠ some false) {k : ℕ}
    (h : ∀ ρ : PartialAssignment n, Agrees ρ x → PartialForcesNot f ρ false → k ≤ size ρ) :
    k ≤ notZeroCertComplexityAt f x := by
  have hne : {s : ℕ | ∃ ρ : PartialAssignment n, Agrees ρ x ∧ PartialForcesNot f ρ false ∧
      size ρ ≤ s}.Nonempty := by
    refine ⟨n, ofBitString x, agrees_ofBitString_iff.mpr rfl, fun y hy => ?_, by simp⟩
    rw [agrees_ofBitString_iff.mp hy]
    exact hx
  exact le_csInf hne fun s ⟨ρ, hA, hF, hs⟩ => (h ρ hA hF).trans hs

/-- Lower-bound rule for `notOneCertComplexityAt` when `f x ≠ some true`. -/
theorem le_notOneCertComplexityAt {f : PartialBoolFun n} {x : BitString n}
    (hx : f x ≠ some true) {k : ℕ}
    (h : ∀ ρ : PartialAssignment n, Agrees ρ x → PartialForcesNot f ρ true → k ≤ size ρ) :
    k ≤ notOneCertComplexityAt f x := by
  have hne : {s : ℕ | ∃ ρ : PartialAssignment n, Agrees ρ x ∧ PartialForcesNot f ρ true ∧
      size ρ ≤ s}.Nonempty := by
    refine ⟨n, ofBitString x, agrees_ofBitString_iff.mpr rfl, fun y hy => ?_, by simp⟩
    rw [agrees_ofBitString_iff.mp hy]
    exact hx
  exact le_csInf hne fun s ⟨ρ, hA, hF, hs⟩ => (h ρ hA hF).trans hs

end PartialFunctions

/-! ### Finite hypergraphs -/

section Hypergraphs

/-- A finite hypergraph `G = (V, E)` on vertex type `V`, specified by its finite family of finite
edges. -/
@[ext]
structure FinHypergraph (V : Type*) where
  /-- The finite family of hyperedges. -/
  edges : Finset (Finset V)

variable {V : Type*}

/-- A hypergraph is *intersecting* if every two edges have nonempty intersection. -/
@[expose] def FinHypergraph.IsIntersecting (G : FinHypergraph V) : Prop :=
  ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges, ∃ v, v ∈ e₁ ∧ v ∈ e₂

/-- The *rank* `r(G)` of a finite hypergraph: the maximum cardinality of its edges. -/
@[expose] def FinHypergraph.rank (G : FinHypergraph V) : ℕ :=
  G.edges.sup Finset.card

/-- A vertex subset `U` is *monochromatic* under a 2-coloring `c : V → Bool` if all vertices in
`U` receive the same color. -/
@[expose] def IsMonochromatic (c : V → Bool) (U : Finset V) : Prop :=
  ∃ b : Bool, ∀ u ∈ U, c u = b

/-- A vertex subset `S` is a *hitting set* (transversal) of `G` if `S` meets every edge of `G`. -/
@[expose] def FinHypergraph.IsHittingSet (G : FinHypergraph V) (S : Finset V) : Prop :=
  ∀ e ∈ G.edges, ∃ v, v ∈ S ∧ v ∈ e

end Hypergraphs

/-! ### Communication complexity, lifting, and Clique vs. Independent Set -/

section Communication

/-- Lifting a Boolean function `f : {0,1}ᵐ → {0,1}` with a gadget `g : {0,1}ᵏ × {0,1}ᵏ → {0,1}`
produces the two-party function `(f ∘ gᵐ) : ({0,1}ᵏ)ᵐ × ({0,1}ᵏ)ᵐ → {0,1}`. -/
@[expose] def liftFun {m k : ℕ} (f : BooleanFunction m)
    (g : BitString k → BitString k → Bool)
    (x y : Fin m → BitString k) : Bool :=
  f fun u => g (x u) (y u)

/-- Evaluation characterization of a gadget-lifted Boolean function. -/
theorem liftFun_apply {m k : ℕ} (f : BooleanFunction m) (g : BitString k → BitString k → Bool)
    (x y : Fin m → BitString k) :
    liftFun f g x y = f fun u => g (x u) (y u) :=
  rfl

/-- The `0`-monochromatic rectangle covering number `Cov₀(h)` of a two-party Boolean function. -/
noncomputable abbrev cov0 {X Y : Type*} (h : X → Y → Bool) : ℕ∞ :=
  coverNumberFun false h Set.univ Set.univ

/-- The `1`-monochromatic rectangle partition number `Par₁(h)` of a two-party Boolean function. -/
noncomputable abbrev par1 {X Y : Type*} (h : X → Y → Bool) : ℕ∞ :=
  partitionCoverNumberFun true h Set.univ Set.univ

/-- The deterministic communication complexity `D(h)` of a two-party Boolean function `h`. -/
noncomputable abbrev detCommComplexity {X Y : Type*} (h : X → Y → Bool) : ℕ∞ :=
  Protocol.ecomplexityFun h

/-- The co-nondeterministic communication complexity `N⁰(h)` of a two-party Boolean function `h`. -/
noncomputable abbrev coNondetCommComplexity {X Y : Type*} (h : X → Y → Bool) : ℕ∞ :=
  Nondeterministic.ecomplexityFun false h Set.univ Set.univ

/-- The real rank `rank(h)` of the Boolean communication matrix of `h`. -/
noncomputable abbrev commRank {X Y : Type*} [Fintype Y] (h : X → Y → Bool) : ℕ :=
  (communicationMatrix ℝ h).rank

/-- The Clique versus Independent Set communication problem `CIS_G`: Alice holds a clique
`K` of `G`, Bob holds an independent set `I` of `G`, and `CIS_G(K, I) = true` iff `K ∩ I ≠ ∅`. -/
@[expose] def cisFun {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (K : {s : Finset V // G.IsClique (s : Set V)})
    (I : {s : Finset V // G.IsIndepSet (s : Set V)}) : Bool :=
  decide (K.val ∩ I.val).Nonempty

/-- `cisFun G K I = true` if and only if the clique `K` and independent set `I` intersect. -/
theorem cisFun_eq_true_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {K : {s : Finset V // G.IsClique (s : Set V)}}
    {I : {s : Finset V // G.IsIndepSet (s : Set V)}} :
    cisFun G K I = true ↔ (K.val ∩ I.val).Nonempty :=
  decide_eq_true_iff

/-- `cisFun G K I = false` if and only if the clique `K` and independent set `I` are disjoint. -/
theorem cisFun_eq_false_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {K : {s : Finset V // G.IsClique (s : Set V)}}
    {I : {s : Finset V // G.IsIndepSet (s : Set V)}} :
    cisFun G K I = false ↔ Disjoint K.val I.val := by
  rw [cisFun, decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty,
    Finset.disjoint_iff_inter_eq_empty]

end Communication

/-! ### Graph biclique partition number -/

section BicliquePartition

/-- The *biclique partition number* `bp(G)` of a finite simple graph `G`: the minimum number of
complete bipartite subgraphs (bicliques) partitioning the edge set of `G`. -/
noncomputable def bicliquePartitionNumber {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ A B : Fin m → Finset V, SimpleGraph.IsBicliquePartition Finset.univ A B G}

/-- Exhibiting a biclique partition of `G` of size `m` bounds `bp(G) ≤ m`. -/
theorem bicliquePartitionNumber_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    {A B : Fin m → Finset V} (h : SimpleGraph.IsBicliquePartition Finset.univ A B G) :
    bicliquePartitionNumber G ≤ m :=
  Nat.sInf_le ⟨A, B, h⟩

/-- Every finite simple graph admits a biclique partition (of size at most `|V|`), using stars
oriented along a linear ordering of vertices. -/
theorem exists_isBicliquePartition {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (m : ℕ) (A B : Fin m → Finset V), SimpleGraph.IsBicliquePartition Finset.univ A B G := by
  classical
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, fun i => {e.symm i},
    fun i => Finset.univ.filter fun w => G.Adj (e.symm i) w ∧ i < e w, ?_⟩
  refine ⟨fun i _ => ?_, fun u v huv => ?_⟩
  · rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro hadj
    exact absurd hadj (G.loopless.irrefl _)
  · split_ifs with hadj
    · have hlt_or : e u < e v ∨ e v < e u := lt_or_gt_of_ne (e.injective.ne huv)
      rcases hlt_or with hlt | hgt
      · have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) =>
            (u ∈ ({e.symm i} : Finset V) ∧
              v ∈ Finset.univ.filter fun w => G.Adj (e.symm i) w ∧ i < e w) ∨
            (v ∈ ({e.symm i} : Finset V) ∧
              u ∈ Finset.univ.filter fun w => G.Adj (e.symm i) w ∧ i < e w)) = {e u} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
          constructor
          · rintro (⟨hu, _, _⟩ | ⟨hv, _, hiu⟩)
            · exact e.symm_apply_eq.mp hu.symm
            · have hi : i = e v := e.symm_apply_eq.mp hv.symm
              rw [hi] at hiu
              exact absurd hlt (lt_asymm hiu)
          · rintro rfl
            exact Or.inl ⟨(e.symm_apply_apply u).symm, by simpa using hadj, hlt⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) =>
            (u ∈ ({e.symm i} : Finset V) ∧
              v ∈ Finset.univ.filter fun w => G.Adj (e.symm i) w ∧ i < e w) ∨
            (v ∈ ({e.symm i} : Finset V) ∧
              u ∈ Finset.univ.filter fun w => G.Adj (e.symm i) w ∧ i < e w)) = {e v} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
          constructor
          · rintro (⟨hu, _, hiv⟩ | ⟨hv, _, _⟩)
            · have hi : i = e u := e.symm_apply_eq.mp hu.symm
              rw [hi] at hiv
              exact absurd hgt (lt_asymm hiv)
            · exact e.symm_apply_eq.mp hv.symm
          · rintro rfl
            exact Or.inr ⟨(e.symm_apply_apply v).symm, by simpa using hadj.symm, hgt⟩
        rw [hfilt, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_and]
      refine ⟨fun hu hadj' _ => hadj (hu ▸ hadj'), fun hv hadj' _ => hadj (hv ▸ hadj').symm⟩

/-- Every finite simple graph attains its biclique partition number. -/
theorem exists_isBicliquePartition_eq {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A B : Fin (bicliquePartitionNumber G) → Finset V,
      SimpleGraph.IsBicliquePartition Finset.univ A B G := by
  obtain ⟨m, A, B, h⟩ := exists_isBicliquePartition G
  exact Nat.sInf_mem (s := {k : ℕ | ∃ A B : Fin k → Finset V,
    SimpleGraph.IsBicliquePartition Finset.univ A B G}) ⟨m, A, B, h⟩

end BicliquePartition

/-! ### Multiclass sample compression with side information -/

section SampleCompression

variable {α β : Type*}

/-- A *sample compression scheme of size `k` with up to `k` bits of side information* for a
concept class `C : ConceptClass α β` (following Pabbaraju, ALT 2024, Definition 6). Every
`Cslib.MachineLearning.PACLearning.SampleCompressionScheme C k` is the special case with empty
side information. -/
structure SampleCompressionSchemeWithSideInfo (C : ConceptClass α β) (k : ℕ) where
  /-- The indices of the kept examples from the sample. -/
  compress : ∀ {m : ℕ}, LabeledSample α β m → List (Fin m)
  /-- The side-information bitstring produced by the compressor. -/
  sideInfo : ∀ {m : ℕ}, LabeledSample α β m → List Bool
  /-- The hypothesis reconstructed from the kept labeled examples and side information. -/
  reconstruct : List (α × β) → List Bool → α → β
  /-- On every realizable sample, at most `k` examples are kept. -/
  length_compress_le : ∀ {m : ℕ} (S : LabeledSample α β m), Realizable C S →
    (compress S).length ≤ k
  /-- On every realizable sample, at most `k` bits of side information are used. -/
  length_sideInfo_le : ∀ {m : ℕ} (S : LabeledSample α β m), Realizable C S →
    (sideInfo S).length ≤ k
  /-- On every realizable sample, the reconstructed hypothesis labels every sample point
  correctly. -/
  reconstruct_correct : ∀ {m : ℕ} (S : LabeledSample α β m), Realizable C S →
    ∀ i : Fin m, reconstruct ((compress S).map S) (sideInfo S) (S i).1 = (S i).2

/-- Every standard `SampleCompressionScheme` (without side information) embeds into
`SampleCompressionSchemeWithSideInfo` with empty side information. -/
def SampleCompressionSchemeWithSideInfo.ofSampleCompressionScheme {C : ConceptClass α β} {k : ℕ}
    (κ : SampleCompressionScheme C k) : SampleCompressionSchemeWithSideInfo C k where
  compress := κ.compress
  sideInfo _ := []
  reconstruct L _ := κ.reconstruct L
  length_compress_le := κ.length_compress_le
  length_sideInfo_le _ _ := Nat.zero_le k
  reconstruct_correct := κ.reconstruct_correct

end SampleCompression

end Papers.arxiv_2608_02533
