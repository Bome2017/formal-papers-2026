module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushka Tonapi and Dana Paquin,
   "On Coprime-Preserving Transformations and Dynamic Coprime Labeling" ("Dynamic Coprime
   Labeling: A Novel Framework for Time-Sensitive Networks"), arXiv:2603.22552 (v1),
   https://arxiv.org/abs/2603.22552v1. Original paper copyright (c) 2026 Anushka Tonapi and Dana
   Paquin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.CoprimeLabeling

/-!
# Core Definitions for Dynamic Coprime Labeling

Core definitions and foundational API for Anushka Tonapi and Dana Paquin, *On Coprime-Preserving
Transformations and Dynamic Coprime Labeling* (`arXiv:2603.22552v1`, `Tonapi.tex`):
coprime-preserving transformations (`IsCoprimePreserving`), power maps (`powerDCLMap`), iterated
labelings (`evolveLabeling`), dynamic coprime labelings (`IsDynamicCoprimeLabeling`),
label-evolution sets (`labelEvolutionSet`), periodic/bounded/unbounded DCLs (`IsPeriodicDCL`,
`IsBoundedDCL`, `IsUnboundedDCL`), and edge-coprimality verification predicates
(`PreservesEdgeCoprimality`, `AdmitsEdgeCoprimeEvolution`).
-/

public section

namespace Papers.arxiv_2603_22552

open SimpleGraph

/-! ### 1. Coprime-Preserving Transformations and Power Maps on `ℕ+` -/

/-- A transformation `g : ℕ+ → ℕ+` is coprime-preserving if `a.Coprime b` implies
`(g a).Coprime (g b)` for all positive integers `a, b : ℕ+` (`Tonapi.tex`, Definition 3.1). -/
def IsCoprimePreserving (g : ℕ+ → ℕ+) : Prop :=
  ∀ ⦃a b : ℕ+⦄, a.Coprime b → (g a).Coprime (g b)

theorem isCoprimePreserving_def (g : ℕ+ → ℕ+) :
    IsCoprimePreserving g = (∀ ⦃a b : ℕ+⦄, a.Coprime b → (g a).Coprime (g b)) := by rfl

@[simp, grind =] theorem isCoprimePreserving_iff {g : ℕ+ → ℕ+} :
    IsCoprimePreserving g ↔ ∀ ⦃a b : ℕ+⦄, a.Coprime b → (g a).Coprime (g b) := Iff.rfl

/-- Applying a coprime-preserving map preserves `PNat.Coprime`. -/
theorem IsCoprimePreserving.coprime {g : ℕ+ → ℕ+} (hg : IsCoprimePreserving g) {a b : ℕ+}
    (hab : a.Coprime b) : (g a).Coprime (g b) := hg hab

/-- Applying a coprime-preserving map preserves `Nat.Coprime` on coerced values in `ℕ`. -/
theorem IsCoprimePreserving.nat_coprime {g : ℕ+ → ℕ+} (hg : IsCoprimePreserving g) {a b : ℕ+}
    (hab : Nat.Coprime (a : ℕ) (b : ℕ)) : Nat.Coprime (g a : ℕ) (g b : ℕ) :=
  PNat.coprime_coe.mpr (hg (PNat.coprime_coe.mp hab))

/-- The identity map on `ℕ+` is coprime-preserving. -/
theorem isCoprimePreserving_id : IsCoprimePreserving id := fun _ _ hab ↦ hab

/-- Coprime-preserving maps are closed under composition. -/
theorem IsCoprimePreserving.comp {g₁ g₂ : ℕ+ → ℕ+} (hg₁ : IsCoprimePreserving g₁)
    (hg₂ : IsCoprimePreserving g₂) : IsCoprimePreserving (g₁ ∘ g₂) :=
  fun _ _ hab ↦ hg₁ (hg₂ hab)

/-- Every iterate `g^[t]` of a coprime-preserving map `g` is coprime-preserving. -/
theorem IsCoprimePreserving.iterate {g : ℕ+ → ℕ+} (hg : IsCoprimePreserving g) (t : ℕ) :
    IsCoprimePreserving (g^[t]) := by
  induction t with
  | zero => exact isCoprimePreserving_id
  | succ t ih => rw [Function.iterate_succ']; exact hg.comp ih

/-- Every coprime-preserving map `g : ℕ+ → ℕ+` fixes `1`, since `1` is coprime to itself. -/
theorem IsCoprimePreserving.map_one {g : ℕ+ → ℕ+} (hg : IsCoprimePreserving g) : g 1 = 1 := by
  have h1 : (1 : ℕ+).Coprime 1 := PNat.coprime_coe.mp (Nat.coprime_one_left 1)
  have hg1 : Nat.Coprime (g 1 : ℕ) (g 1 : ℕ) := PNat.coprime_coe.mpr (hg h1)
  exact PNat.eq ((Nat.gcd_self _).symm.trans hg1.gcd_eq_one)

/-- The `k`-th power transformation `x ↦ x ^ k` on `ℕ+`. -/
@[expose] def powerDCLMap (k : ℕ) (x : ℕ+) : ℕ+ := x ^ k

theorem powerDCLMap_def (k : ℕ) (x : ℕ+) : powerDCLMap k x = x ^ k := rfl

@[simp, grind =] theorem powerDCLMap_apply (k : ℕ) (x : ℕ+) : powerDCLMap k x = x ^ k := rfl

/-- Coercion of `powerDCLMap k x` to `ℕ` equals `(x : ℕ) ^ k`. -/
theorem coe_powerDCLMap (k : ℕ) (x : ℕ+) : (powerDCLMap k x : ℕ) = (x : ℕ) ^ k :=
  PNat.pow_coe x k

/-- Iterating `powerDCLMap k` `t` times raises `x` to the `(k ^ t)`-th power. -/
theorem powerDCLMap_iterate (k t : ℕ) (x : ℕ+) : (powerDCLMap k)^[t] x = x ^ (k ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, powerDCLMap_apply, ← pow_mul, pow_succ]

/-! ### 2. Dynamic Coprime Labelings and Persistence -/

section DynamicLabeling

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- Time-evolution sequence `(f_t)_{t ≥ 0}` generated from an initial vertex map `f₀ : V → ℕ+` by
iterating `g : ℕ+ → ℕ+`: `evolveLabeling g f₀ t = g^[t] ∘ f₀`. -/
@[expose] def evolveLabeling (g : ℕ+ → ℕ+) (f₀ : V → ℕ+) (t : ℕ) : V → ℕ+ := g^[t] ∘ f₀

theorem evolveLabeling_def (g : ℕ+ → ℕ+) (f₀ : V → ℕ+) (t : ℕ) :
    evolveLabeling g f₀ t = g^[t] ∘ f₀ := rfl

@[simp, grind =] theorem evolveLabeling_zero (g : ℕ+ → ℕ+) (f₀ : V → ℕ+) :
    evolveLabeling g f₀ 0 = f₀ := rfl

@[simp, grind =] theorem evolveLabeling_succ (g : ℕ+ → ℕ+) (f₀ : V → ℕ+) (t : ℕ) :
    evolveLabeling g f₀ (t + 1) = g ∘ evolveLabeling g f₀ t := by
  rw [evolveLabeling_def, evolveLabeling_def, Function.iterate_succ']; rfl

theorem evolveLabeling_apply (g : ℕ+ → ℕ+) (f₀ : V → ℕ+) (t : ℕ) (v : V) :
    evolveLabeling g f₀ t v = g^[t] (f₀ v) := rfl

/-- A sequence of vertex maps `f : ℕ → V → ℕ+` is a dynamic coprime labeling (DCL) of `G` with
respect to `g : ℕ+ → ℕ+` if `f 0` is a coprime labeling of `G`, every `f t` is injective,
`f (t + 1) = g ∘ f t` for all `t`, and adjacent vertices carry coprime labels at every time `t`
(`Tonapi.tex`, Definition 3.2). -/
def IsDynamicCoprimeLabeling (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f : ℕ → V → ℕ+) : Prop :=
  G.IsCoprimeLabeling (f 0) ∧
    (∀ t : ℕ, Function.Injective (f t)) ∧
    (∀ t : ℕ, f (t + 1) = g ∘ f t) ∧
    ∀ (t : ℕ) ⦃u v : V⦄, G.Adj u v → (f t u).Coprime (f t v)

theorem isDynamicCoprimeLabeling_def (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f : ℕ → V → ℕ+) :
    IsDynamicCoprimeLabeling G g f =
      (G.IsCoprimeLabeling (f 0) ∧
        (∀ t : ℕ, Function.Injective (f t)) ∧
        (∀ t : ℕ, f (t + 1) = g ∘ f t) ∧
        ∀ (t : ℕ) ⦃u v : V⦄, G.Adj u v → (f t u).Coprime (f t v)) := by rfl

@[simp, grind =] theorem isDynamicCoprimeLabeling_iff {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} :
    IsDynamicCoprimeLabeling G g f ↔
      G.IsCoprimeLabeling (f 0) ∧
        (∀ t : ℕ, Function.Injective (f t)) ∧
        (∀ t : ℕ, f (t + 1) = g ∘ f t) ∧
        ∀ (t : ℕ) ⦃u v : V⦄, G.Adj u v → (f t u).Coprime (f t v) := Iff.rfl

/-- The initial map `f 0` of a dynamic coprime labeling is a static coprime labeling. -/
theorem IsDynamicCoprimeLabeling.isCoprimeLabeling_zero {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) : G.IsCoprimeLabeling (f 0) := hf.1

/-- Every time slice `f t` of a dynamic coprime labeling is injective. -/
theorem IsDynamicCoprimeLabeling.injective {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) (t : ℕ) : Function.Injective (f t) := hf.2.1 t

/-- Step recurrence `f (t + 1) = g ∘ f t` of a dynamic coprime labeling. -/
theorem IsDynamicCoprimeLabeling.step {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) (t : ℕ) : f (t + 1) = g ∘ f t := hf.2.2.1 t

/-- Adjacent vertices carry coprime `ℕ+` labels at every time step `t` of a DCL. -/
theorem IsDynamicCoprimeLabeling.coprime {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) (t : ℕ) ⦃u v : V⦄ (hadj : G.Adj u v) :
    (f t u).Coprime (f t v) := hf.2.2.2 t hadj

/-- Adjacent vertices carry `Nat.Coprime` labels at every time step `t` of a DCL. -/
theorem IsDynamicCoprimeLabeling.nat_coprime {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) (t : ℕ) ⦃u v : V⦄ (hadj : G.Adj u v) :
    Nat.Coprime (f t u : ℕ) (f t v : ℕ) := PNat.coprime_coe.mpr (hf.coprime t hadj)

/-- Every time slice `f t` of a dynamic coprime labeling is a static coprime labeling of `G`. -/
theorem IsDynamicCoprimeLabeling.isCoprimeLabeling {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) (t : ℕ) : G.IsCoprimeLabeling (f t) :=
  isCoprimeLabeling_iff.mpr ⟨hf.injective t, hf.coprime t⟩

/-- Every dynamic coprime labeling `f` coincides with `evolveLabeling g (f 0)`. -/
theorem IsDynamicCoprimeLabeling.eq_evolveLabeling {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) : f = evolveLabeling g (f 0) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [hf.step t, ih, evolveLabeling_succ]

/-- Pointwise closed form `f t v = g^[t] (f 0 v)` for any dynamic coprime labeling. -/
theorem IsDynamicCoprimeLabeling.apply_eq_iterate {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) (t : ℕ) (v : V) : f t v = g^[t] (f 0 v) := by
  simpa only [evolveLabeling_apply] using congrFun (congrFun hf.eq_evolveLabeling t) v

/-- Anti-monotonicity of dynamic coprime labelings along spanning subgraphs `G ≤ G'`. -/
theorem IsDynamicCoprimeLabeling.mono {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} (hle : G ≤ G')
    (hf : IsDynamicCoprimeLabeling G' g f) : IsDynamicCoprimeLabeling G g f :=
  ⟨hf.isCoprimeLabeling_zero.mono hle, hf.injective, hf.step,
    fun t _ _ hadj ↦ hf.coprime t (hle hadj)⟩

/-- Pulling back a dynamic coprime labeling along a graph embedding `e : H ↪g G`. -/
theorem IsDynamicCoprimeLabeling.comp_embedding (e : H ↪g G) {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) :
    IsDynamicCoprimeLabeling H g (fun t ↦ f t ∘ e) :=
  ⟨hf.isCoprimeLabeling_zero.comp_embedding e, fun t ↦ (hf.injective t).comp e.injective,
    fun t ↦ funext fun w ↦ congrFun (hf.step t) (e w),
    fun t _ _ hadj ↦ hf.coprime t (e.map_adj_iff.mpr hadj)⟩

/-- Graph isomorphisms preserve and reflect dynamic coprime labelings under composition. -/
theorem isDynamicCoprimeLabeling_comp_iso_iff (e : H ≃g G) {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} :
    IsDynamicCoprimeLabeling H g (fun t ↦ f t ∘ e) ↔ IsDynamicCoprimeLabeling G g f :=
  ⟨fun hf ↦ by simpa [Function.comp_def] using hf.comp_embedding e.symm.toEmbedding,
    fun hf ↦ hf.comp_embedding e.toEmbedding⟩

/-- Lemma 4.2: coprimality persists under time evolution for
every coprime-preserving map `g`. -/
theorem coprime_of_step_isCoprimePreserving {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hg : IsCoprimePreserving g) (hf₀ : ∀ ⦃u v : V⦄, G.Adj u v → (f 0 u).Coprime (f 0 v))
    (hstep : ∀ t : ℕ, f (t + 1) = g ∘ f t) (t : ℕ) ⦃u v : V⦄ (hadj : G.Adj u v) :
    (f t u).Coprime (f t v) := by
  induction t with
  | zero => exact hf₀ hadj
  | succ t ih => rw [hstep t]; exact hg ih

/-- Specialization of coprimality persistence to `evolveLabeling g f₀`. -/
theorem coprime_evolveLabeling_of_isCoprimePreserving {g : ℕ+ → ℕ+} {f₀ : V → ℕ+}
    (hg : IsCoprimePreserving g) (hf₀ : ∀ ⦃u v : V⦄, G.Adj u v → (f₀ u).Coprime (f₀ v))
    (t : ℕ) ⦃u v : V⦄ (hadj : G.Adj u v) :
    (evolveLabeling g f₀ t u).Coprime (evolveLabeling g f₀ t v) :=
  coprime_of_step_isCoprimePreserving hg hf₀ (evolveLabeling_succ g f₀) t hadj

/-- Evolving a static coprime labeling `f₀` under a coprime-preserving map `g` yields a DCL
whenever every iterate `g^[t] ∘ f₀` remains injective on `V`. -/
theorem isDynamicCoprimeLabeling_evolveLabeling_of_injective_comp
    {g : ℕ+ → ℕ+} {f₀ : V → ℕ+} (hf₀ : G.IsCoprimeLabeling f₀) (hg : IsCoprimePreserving g)
    (hinj : ∀ t : ℕ, Function.Injective (g^[t] ∘ f₀)) :
    IsDynamicCoprimeLabeling G g (evolveLabeling g f₀) :=
  ⟨hf₀, hinj, evolveLabeling_succ g f₀,
    coprime_evolveLabeling_of_isCoprimePreserving hg hf₀.coprime⟩

/-- Evolving a static coprime labeling `f₀` under an injective coprime-preserving map `g` yields a
dynamic coprime labeling. -/
theorem isDynamicCoprimeLabeling_evolveLabeling {g : ℕ+ → ℕ+} {f₀ : V → ℕ+}
    (hf₀ : G.IsCoprimeLabeling f₀) (hg : IsCoprimePreserving g) (hinj : Function.Injective g) :
    IsDynamicCoprimeLabeling G g (evolveLabeling g f₀) :=
  isDynamicCoprimeLabeling_evolveLabeling_of_injective_comp hf₀ hg
    (fun t ↦ (hinj.iterate t).comp hf₀.injective)

/-! ### 3. Label-Evolution Set, Periodicity, Boundedness, and Verification Predicates -/

/-- The label-evolution set `𝓛 = ⋃ t : ℕ, Set.range (f t)` (`Tonapi.tex`, Definitions 3.3, 3.5). -/
def labelEvolutionSet (f : ℕ → V → ℕ+) : Set ℕ+ := ⋃ t : ℕ, Set.range (f t)

theorem labelEvolutionSet_def (f : ℕ → V → ℕ+) :
    labelEvolutionSet f = ⋃ t : ℕ, Set.range (f t) := by rfl

@[simp, grind =] theorem mem_labelEvolutionSet_iff {f : ℕ → V → ℕ+} {x : ℕ+} :
    x ∈ labelEvolutionSet f ↔ ∃ t v, f t v = x := by simp [labelEvolutionSet_def]

theorem range_subset_labelEvolutionSet (f : ℕ → V → ℕ+) (t : ℕ) :
    Set.range (f t) ⊆ labelEvolutionSet f := Set.subset_iUnion (fun s ↦ Set.range (f s)) t

theorem mapsTo_labelEvolutionSet {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hstep : ∀ t : ℕ, f (t + 1) = g ∘ f t) :
    Set.MapsTo g (labelEvolutionSet f) (labelEvolutionSet f) := by
  intro x hx
  obtain ⟨t, v, rfl⟩ := mem_labelEvolutionSet_iff.mp hx
  exact mem_labelEvolutionSet_iff.mpr ⟨t + 1, v, by rw [hstep t, Function.comp_apply]⟩

/-- A DCL `f` is periodic if there exists `T ≥ 1` with `f (t + T) = f t` for all `t`
(`Tonapi.tex`, Definition 3.3). -/
def IsPeriodicDCL (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f : ℕ → V → ℕ+) : Prop :=
  IsDynamicCoprimeLabeling G g f ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, f (t + T) = f t

theorem isPeriodicDCL_def (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f : ℕ → V → ℕ+) :
    IsPeriodicDCL G g f =
      (IsDynamicCoprimeLabeling G g f ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, f (t + T) = f t) := by rfl

@[simp, grind =] theorem isPeriodicDCL_iff {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} :
    IsPeriodicDCL G g f ↔
      IsDynamicCoprimeLabeling G g f ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, f (t + T) = f t := Iff.rfl

theorem IsPeriodicDCL.isDynamicCoprimeLabeling {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsPeriodicDCL G g f) : IsDynamicCoprimeLabeling G g f := hf.1

theorem IsPeriodicDCL.exists_period {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsPeriodicDCL G g f) : ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, f (t + T) = f t := hf.2

/-- A DCL is bounded if its label-evolution set is finite (`Tonapi.tex`, Definition 3.5). -/
def IsBoundedDCL (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f : ℕ → V → ℕ+) : Prop :=
  IsDynamicCoprimeLabeling G g f ∧ (labelEvolutionSet f).Finite

theorem isBoundedDCL_def (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f : ℕ → V → ℕ+) :
    IsBoundedDCL G g f = (IsDynamicCoprimeLabeling G g f ∧ (labelEvolutionSet f).Finite) := by rfl

@[simp, grind =] theorem isBoundedDCL_iff {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} :
    IsBoundedDCL G g f ↔ IsDynamicCoprimeLabeling G g f ∧ (labelEvolutionSet f).Finite := Iff.rfl

theorem IsBoundedDCL.isDynamicCoprimeLabeling {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsBoundedDCL G g f) : IsDynamicCoprimeLabeling G g f := hf.1

theorem IsBoundedDCL.finite_labelEvolutionSet {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsBoundedDCL G g f) : (labelEvolutionSet f).Finite := hf.2

/-- A DCL is unbounded if its label-evolution set is infinite (`Tonapi.tex`, Definition 3.5). -/
def IsUnboundedDCL (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f : ℕ → V → ℕ+) : Prop :=
  IsDynamicCoprimeLabeling G g f ∧ (labelEvolutionSet f).Infinite

theorem isUnboundedDCL_def (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f : ℕ → V → ℕ+) :
    IsUnboundedDCL G g f = (IsDynamicCoprimeLabeling G g f ∧ (labelEvolutionSet f).Infinite) := by
  rfl

@[simp, grind =] theorem isUnboundedDCL_iff {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} :
    IsUnboundedDCL G g f ↔
      IsDynamicCoprimeLabeling G g f ∧ (labelEvolutionSet f).Infinite := Iff.rfl

theorem IsUnboundedDCL.isDynamicCoprimeLabeling {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsUnboundedDCL G g f) : IsDynamicCoprimeLabeling G g f := hf.1

theorem IsUnboundedDCL.infinite_labelEvolutionSet {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsUnboundedDCL G g f) : (labelEvolutionSet f).Infinite := hf.2

theorem isBoundedDCL_or_isUnboundedDCL {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+}
    (hf : IsDynamicCoprimeLabeling G g f) : IsBoundedDCL G g f ∨ IsUnboundedDCL G g f := by
  by_cases hfin : (labelEvolutionSet f).Finite
  · exact Or.inl ⟨hf, hfin⟩
  · exact Or.inr ⟨hf, hfin⟩

/-- Verification predicate (`Tonapi.tex`, Remark 5.2): every edge carries coprime labels under
`evolveLabeling g f₀ t` at every time step `t : ℕ`. -/
def PreservesEdgeCoprimality (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f₀ : V → ℕ+) : Prop :=
  ∀ (t : ℕ) ⦃u v : V⦄, G.Adj u v → (evolveLabeling g f₀ t u).Coprime (evolveLabeling g f₀ t v)

theorem preservesEdgeCoprimality_def (G : SimpleGraph V) (g : ℕ+ → ℕ+) (f₀ : V → ℕ+) :
    PreservesEdgeCoprimality G g f₀ =
      (∀ (t : ℕ) ⦃u v : V⦄, G.Adj u v →
        (evolveLabeling g f₀ t u).Coprime (evolveLabeling g f₀ t v)) := by rfl

@[simp, grind =] theorem preservesEdgeCoprimality_iff {g : ℕ+ → ℕ+} {f₀ : V → ℕ+} :
    PreservesEdgeCoprimality G g f₀ ↔
      ∀ (t : ℕ) ⦃u v : V⦄, G.Adj u v →
        (evolveLabeling g f₀ t u).Coprime (evolveLabeling g f₀ t v) := Iff.rfl

/-- Existence predicate (`Tonapi.tex`, Remark 5.2): `G` admits an initial static coprime labeling
`f₀` whose evolved sequence preserves edge coprimality at all time steps. -/
def AdmitsEdgeCoprimeEvolution (G : SimpleGraph V) (g : ℕ+ → ℕ+) : Prop :=
  ∃ f₀, G.IsCoprimeLabeling f₀ ∧ PreservesEdgeCoprimality G g f₀

theorem admitsEdgeCoprimeEvolution_def (G : SimpleGraph V) (g : ℕ+ → ℕ+) :
    AdmitsEdgeCoprimeEvolution G g =
      ∃ f₀, G.IsCoprimeLabeling f₀ ∧ PreservesEdgeCoprimality G g f₀ := by rfl

@[simp, grind =] theorem admitsEdgeCoprimeEvolution_iff {g : ℕ+ → ℕ+} :
    AdmitsEdgeCoprimeEvolution G g ↔
      ∃ f₀, G.IsCoprimeLabeling f₀ ∧ PreservesEdgeCoprimality G g f₀ := Iff.rfl

end DynamicLabeling

end Papers.arxiv_2603_22552
