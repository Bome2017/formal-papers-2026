module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A White, "Cyclic Sieving Phenomenon
   for Independent sets of graphs", arXiv:2605.03083 (v1), https://arxiv.org/abs/2605.03083.
   Original paper copyright (c) 2026 Jacob A White, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.CyclePower
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cyclic Sieving Phenomenon Foundations, $q$-Binomial Root-of-Unity Evaluations, and Graph Actions

This module establishes under standard Lean axioms the foundational definitions and structural
lemmas for studying the cyclic sieving phenomenon (CSP) on fixed-size independent sets of finite
simple graphs:

1. **Cyclic sieving phenomenon (`ExhibitsCSP`)**: formalizes the cyclic sieving triple $(X, C, f)$
   for a finite cyclic group $C$ acting on a finite type $X$ and a complex polynomial
   $f \in \mathbb{C}[X]$, together with evaluation at $1$, invariance under $C$-equivariant
   bijections, disjoint-union additivity on binary sums and finite sigma types, and pullback along
   injective group homomorphisms.
2. **Graph actions, free actions, and independent sets**: provides helper constructors and orbit-
   cardinality / divisibility lemmas for canonical `SimpleGraph.IsIsometricAction` and
   `IsCancelSMul`, and equips the type of $k$-independent sets `↥(G.indepSetSet k)` with its
   scoped induced group action without vertex-decidability hypotheses.
3. **Root-of-unity limits of $q$-integers and $q$-binomial evaluations**: proves the limit formula
   for $\lim_{q \to \omega} [a]_q / [b]_q$ when $a \equiv b \pmod{n}$ and $d \mid n$, evaluates
   $\binom{n}{k}_q$ at primitive $d$-th roots of unity $\omega$ when $d \mid n$, and deduces the
   cyclic sieving phenomenon for $k$-independent sets of edgeless graphs under free cyclic group
   actions (`[IsCancelSMul C V]`).
4. **Fixed-vertex deletion recursion**: establishes invariant-predicate subtype actions for
   canonical `SimpleGraph.deleteVertex` ($G \setminus x$) and
   `SimpleGraph.deleteClosedNeighborhood` ($G \setminus N[x]$), and proves the equivariant
   vertex-deletion decomposition and recursive CSP theorem for graphs with a $C$-fixed vertex.
5. **Canonical cyclic rotation on `Fin n`**: equips `Fin n` (`[NeZero n]`) with the scoped free
   cyclic rotation action of `Multiplicative (ZMod n)` and proves that it preserves adjacency on
   all distance powers `(SimpleGraph.cycleGraph n).graphPower r`.

## Main declarations

* **Cyclic sieving API**: `Papers.arxiv_2605_03083.ExhibitsCSP`,
  `Papers.arxiv_2605_03083.exhibitsCSP_def`, `Papers.arxiv_2605_03083.exhibitsCSP_iff`,
  `Papers.arxiv_2605_03083.ExhibitsCSP.card_eq_eval_one`,
  `Papers.arxiv_2605_03083.exhibitsCSP_of_isEmpty`,
  `Papers.arxiv_2605_03083.ExhibitsCSP.of_equiv`, `Papers.arxiv_2605_03083.ExhibitsCSP.congr`,
  `Papers.arxiv_2605_03083.ExhibitsCSP.sum`,
  `Papers.arxiv_2605_03083.ExhibitsCSP.sigma_finset`,
  `Papers.arxiv_2605_03083.ExhibitsCSP.comap`.
* **Graph and free group actions**:
  `Papers.arxiv_2605_03083.isIsometricAction_of_adj_smul`,
  `Papers.arxiv_2605_03083.isIsometricAction_comap`,
  `Papers.arxiv_2605_03083.isCancelSMul_comap`,
  `Papers.arxiv_2605_03083.natCard_orbit_zpowers_of_isCancelSMul`,
  `Papers.arxiv_2605_03083.orderOf_dvd_card_of_isCancelSMul`,
  `Papers.arxiv_2605_03083.instMulActionIndepSetSet`,
  `Papers.arxiv_2605_03083.indepSetSetEquivOfIso`,
  `Papers.arxiv_2605_03083.isIsometricAction_of_iso`.
* **Root-of-unity $q$-analogue evaluations and free edgeless CSP**:
  `Papers.arxiv_2605_03083.tendsto_qInt_div_of_modeq`,
  `Papers.arxiv_2605_03083.qBinom_eval_primitiveRoot`,
  `Papers.arxiv_2605_03083.eval_polyQBinom_primitiveRoot`,
  `Papers.arxiv_2605_03083.exhibitsCSP_bot_of_isCancelSMul`.
* **Fixed-vertex deletion recursion**:
  `Papers.arxiv_2605_03083.IsInvariantPred`, `Papers.arxiv_2605_03083.IsFixedVertex`,
  `Papers.arxiv_2605_03083.card_indepSetSet_eq_add_delete`,
  `Papers.arxiv_2605_03083.exhibitsCSP_of_fixed_vertex`.
* **Cyclic rotation on `Fin n`**:
  `Papers.arxiv_2605_03083.instMulActionMultiplicativeZModFin`,
  `Papers.arxiv_2605_03083.smul_fin_val`, `Papers.arxiv_2605_03083.smul_fin_eq_add`,
  `Papers.arxiv_2605_03083.instIsCancelSMulMultiplicativeZModFin`,
  `Papers.arxiv_2605_03083.instIsIsometricActionCycleGraphPower`.

## Source correspondence

Corresponds to `arxiv.tex`:

* Section 1, lines 80–97 (CSP definition, graph automorphisms, induced action on
  $\mathcal{I}_k(G)$, and cyclic rotation on $[0, n - 1]$): `ExhibitsCSP`,
  `instMulActionIndepSetSet`, `instMulActionMultiplicativeZModFin`,
  `instIsIsometricActionCycleGraphPower`.
* Section 1, lines 376–391 (free action and Lemma 3):
  `card_indepSetSet_eq_add_delete`, `exhibitsCSP_of_fixed_vertex`.
* Section 2, lines 464–470 (Lemma 4): `tendsto_qInt_div_of_modeq`,
  `qBinom_eval_primitiveRoot`, `eval_polyQBinom_primitiveRoot`,
  `exhibitsCSP_bot_of_isCancelSMul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_03083

/-! ### 1. Cyclic Sieving Phenomenon (`ExhibitsCSP`) -/

/-- A triple $(X, C, f)$ consisting of a finite type `X`, a finite cyclic group `C` acting on `X`,
and a polynomial `f : Polynomial ℂ` exhibits the cyclic sieving phenomenon if `C` is finite cyclic,
`X` is finite, and for every `g : C` and every primitive `(orderOf g)`-th root of unity `ω : ℂ`,
the number of `g`-fixed points in `X` equals `f.eval ω`. -/
def ExhibitsCSP (X : Type*) (C : Type*) [Group C] [MulAction C X] (f : Polynomial ℂ) : Prop :=
  IsCyclic C ∧ Finite C ∧ Finite X ∧
    ∀ (g : C) (ω : ℂ), IsPrimitiveRoot ω (orderOf g) →
      (Nat.card (MulAction.fixedBy X g) : ℂ) = f.eval ω

/-- Explicit unfolding of `ExhibitsCSP`. -/
lemma exhibitsCSP_def (X : Type*) (C : Type*) [Group C] [MulAction C X] (f : Polynomial ℂ) :
    ExhibitsCSP X C f =
      (IsCyclic C ∧ Finite C ∧ Finite X ∧
        ∀ (g : C) (ω : ℂ), IsPrimitiveRoot ω (orderOf g) →
          (Nat.card (MulAction.fixedBy X g) : ℂ) = f.eval ω) :=
  rfl

/-- Logical characterization of `ExhibitsCSP` when `C` is finite cyclic and `X` is finite. -/
@[simp, grind =]
lemma exhibitsCSP_iff {X : Type*} {C : Type*} [Group C] [IsCyclic C] [Finite C]
    [Finite X] [MulAction C X] {f : Polynomial ℂ} :
    ExhibitsCSP X C f ↔
      ∀ (g : C) (ω : ℂ), IsPrimitiveRoot ω (orderOf g) →
        (Nat.card (MulAction.fixedBy X g) : ℂ) = f.eval ω :=
  ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨‹_›, ‹_›, ‹_›, h⟩⟩

/-- Evaluating a cyclic sieving polynomial at `1` recovers the cardinality of `X` in `ℂ`. -/
theorem ExhibitsCSP.card_eq_eval_one {X C : Type*} [Group C] [MulAction C X]
    {f : Polynomial ℂ} (h : ExhibitsCSP X C f) :
    (Nat.card X : ℂ) = f.eval 1 := by
  have h1 : IsPrimitiveRoot (1 : ℂ) (orderOf (1 : C)) := by
    rw [orderOf_one]
    exact IsPrimitiveRoot.one
  have hfix : Nat.card (MulAction.fixedBy X (1 : C)) = Nat.card X := by
    rw [MulAction.fixedBy_one_eq_univ]
    exact Nat.card_congr (Equiv.Set.univ X)
  simpa [hfix] using h.2.2.2 1 1 h1

/-- Evaluating a cyclic sieving polynomial at `1` on a `Fintype` recovers `Fintype.card X` in
`ℂ`. -/
theorem ExhibitsCSP.fintypeCard_eq_eval_one {X C : Type*} [Group C]
    [Fintype X] [MulAction C X] {f : Polynomial ℂ} (h : ExhibitsCSP X C f) :
    (Fintype.card X : ℂ) = f.eval 1 := by
  simpa [Nat.card_eq_fintype_card] using h.card_eq_eval_one

/-- Every empty type exhibits the cyclic sieving phenomenon with respect to the zero polynomial. -/
theorem exhibitsCSP_of_isEmpty (X C : Type*) [Group C] [IsCyclic C] [Finite C]
    [MulAction C X] [IsEmpty X] : ExhibitsCSP X C 0 :=
  ⟨‹_›, ‹_›, inferInstance, fun _ _ _ ↦ by simp⟩

private def fixedByEquivOfEquiv {X Y C : Type*} [Group C] [MulAction C X] [MulAction C Y]
    (e : X ≃ Y) (he : ∀ (g : C) (x : X), e (g • x) = g • e x) (g : C) :
    MulAction.fixedBy X g ≃ MulAction.fixedBy Y g :=
  e.subtypeEquiv fun x ↦ by
    simp only [MulAction.mem_fixedBy, ← he g x, e.injective.eq_iff]

/-- Equivariant bijections preserve the cyclic sieving phenomenon. -/
theorem ExhibitsCSP.of_equiv {X Y C : Type*} [Group C]
    [MulAction C X] [MulAction C Y] {f : Polynomial ℂ}
    (e : X ≃ Y) (he : ∀ (g : C) (x : X), e (g • x) = g • e x) :
    ExhibitsCSP X C f ↔ ExhibitsCSP Y C f := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, by have _ := h.2.2.1; exact Finite.of_equiv X e, fun g ω hω ↦ ?_⟩,
    fun h ↦ ⟨h.1, h.2.1, by have _ := h.2.2.1; exact Finite.of_equiv Y e.symm, fun g ω hω ↦ ?_⟩⟩
  · rw [← Nat.card_congr (fixedByEquivOfEquiv e he g)]
    exact h.2.2.2 g ω hω
  · rw [Nat.card_congr (fixedByEquivOfEquiv e he g)]
    exact h.2.2.2 g ω hω

/-- Forward transport of `ExhibitsCSP` along a `C`-equivariant bijection. -/
theorem ExhibitsCSP.congr {X Y C : Type*} [Group C]
    [MulAction C X] [MulAction C Y] {f : Polynomial ℂ}
    (h : ExhibitsCSP X C f) (e : X ≃ Y) (he : ∀ (g : C) (x : X), e (g • x) = g • e x) :
    ExhibitsCSP Y C f :=
  (ExhibitsCSP.of_equiv e he).mp h

/-- Congruence of `ExhibitsCSP` under pointwise equality of polynomial evaluations at roots of
unity of orders arising in `C`. -/
theorem ExhibitsCSP.congr_eval {X C : Type*} [Group C]
    [MulAction C X] {f f' : Polynomial ℂ} (h : ExhibitsCSP X C f)
    (hf : ∀ (g : C) (ω : ℂ), IsPrimitiveRoot ω (orderOf g) → f.eval ω = f'.eval ω) :
    ExhibitsCSP X C f' :=
  ⟨h.1, h.2.1, h.2.2.1, fun g ω hω ↦ by
    rw [← hf g ω hω]
    exact h.2.2.2 g ω hω⟩

private def fixedBySumEquiv {X Y C : Type*} [Group C] [MulAction C X] [MulAction C Y] (g : C) :
    MulAction.fixedBy (X ⊕ Y) g ≃ MulAction.fixedBy X g ⊕ MulAction.fixedBy Y g where
  toFun z :=
    match z with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, by simpa [MulAction.mem_fixedBy] using hx⟩
    | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, by simpa [MulAction.mem_fixedBy] using hy⟩
  invFun w :=
    match w with
    | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, by simpa [MulAction.mem_fixedBy] using hx⟩
    | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, by simpa [MulAction.mem_fixedBy] using hy⟩
  left_inv z := by rcases z with ⟨x | y, h⟩ <;> rfl
  right_inv w := by rcases w with ⟨x, h⟩ | ⟨y, h⟩ <;> rfl

/-- Disjoint unions (`X ⊕ Y`) with componentwise group action add cyclic sieving polynomials. -/
theorem ExhibitsCSP.sum {X Y C : Type*} [Group C] [MulAction C X] [MulAction C Y]
    {a b : Polynomial ℂ} (ha : ExhibitsCSP X C a) (hb : ExhibitsCSP Y C b) :
    ExhibitsCSP (X ⊕ Y) C (a + b) := by
  have _ : Finite X := ha.2.2.1
  have _ : Finite Y := hb.2.2.1
  refine ⟨ha.1, ha.2.1, inferInstance, fun g ω hω ↦ ?_⟩
  have hcard :
      Nat.card (MulAction.fixedBy (X ⊕ Y) g) =
        Nat.card (MulAction.fixedBy X g) + Nat.card (MulAction.fixedBy Y g) := by
    classical
    have _ := Fintype.ofFinite (MulAction.fixedBy X g)
    have _ := Fintype.ofFinite (MulAction.fixedBy Y g)
    rw [Nat.card_congr (fixedBySumEquiv g), Nat.card_eq_fintype_card, Fintype.card_sum,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  rw [hcard, Nat.cast_add, Polynomial.eval_add, ha.2.2.2 g ω hω, hb.2.2.2 g ω hω]

private def fixedBySigmaEquiv {ι C : Type*} {Y : ι → Type*} [Group C] [∀ i, MulAction C (Y i)]
    (s : Finset ι) (g : C) :
    MulAction.fixedBy (Σ i : ↥s, Y i.1) g ≃ Σ i : ↥s, MulAction.fixedBy (Y i.1) g where
  toFun z :=
    ⟨z.1.1, ⟨z.1.2, by
      have hz : g • z.1 = z.1 := z.2
      rw [Sigma.smul_mk, Sigma.mk.inj_iff, heq_eq_eq] at hz
      exact hz.2⟩⟩
  invFun w :=
    ⟨⟨w.1, w.2.1⟩, by
      change g • (⟨w.1, w.2.1⟩ : Σ i : ↥s, Y i.1) = ⟨w.1, w.2.1⟩
      rw [Sigma.smul_mk]
      congr 1
      exact w.2.2⟩
  left_inv z := by rcases z with ⟨⟨i, y⟩, h⟩; rfl
  right_inv w := by rcases w with ⟨i, ⟨y, h⟩⟩; rfl

/-- Finite indexed disjoint unions (`Σ i : ↥s, Y i.1`) with fiberwise `C`-action exhibit the cyclic
sieving phenomenon with respect to the sum of the fiber polynomials. -/
theorem ExhibitsCSP.sigma_finset {ι C : Type*} [Group C] [IsCyclic C] [Finite C]
    (s : Finset ι) (Y : ι → Type*) [∀ i, Finite (Y i)] [∀ i, MulAction C (Y i)]
    (f : ι → Polynomial ℂ) (hf : ∀ i ∈ s, ExhibitsCSP (Y i) C (f i)) :
    ExhibitsCSP (Σ i : ↥s, Y i.1) C (∑ i ∈ s, f i) := by
  rw [exhibitsCSP_iff]
  intro g ω hω
  have hcard :
      Nat.card (MulAction.fixedBy (Σ i : ↥s, Y i.1) g) =
        ∑ i ∈ s, Nat.card (MulAction.fixedBy (Y i) g) := by
    classical
    let _ : ∀ i, Fintype (MulAction.fixedBy (Y i) g) :=
      fun i ↦ Fintype.ofFinite (MulAction.fixedBy (Y i) g)
    rw [Nat.card_congr (fixedBySigmaEquiv s g), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
    exact Finset.sum_coe_sort s (fun i ↦ Nat.card (MulAction.fixedBy (Y i) g))
  have heval : (∑ i ∈ s, f i).eval ω = ∑ i ∈ s, (f i).eval ω := by
    have hm := map_sum (Polynomial.evalRingHom ω) f s
    simpa only [Polynomial.coe_evalRingHom] using hm
  rw [hcard, Nat.cast_sum, heval]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).2.2.2 g ω hω

/-- Pullback of `ExhibitsCSP` along an injective group homomorphism `φ : H →* C` compatible with
the group actions on `X`. -/
theorem ExhibitsCSP.comap {X C H : Type*} [Group C] [Group H] [MulAction C X] [MulAction H X]
    {f : Polynomial ℂ} (φ : H →* C) (hφ : Function.Injective φ)
    (hsmul : ∀ (h : H) (x : X), h • x = φ h • x) (hcsp : ExhibitsCSP X C f) :
    ExhibitsCSP X H f := by
  have _ : IsCyclic C := hcsp.1
  have _ : Finite C := hcsp.2.1
  have hfinH : Finite H := Finite.of_injective φ hφ
  have hcycH : IsCyclic H :=
    (MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b hab ↦ hφ (congrArg Subtype.val hab), φ.rangeRestrict_surjective⟩).isCyclic.mpr
      inferInstance
  refine ⟨hcycH, hfinH, hcsp.2.2.1, fun h ω hω ↦ ?_⟩
  have hord : orderOf (φ h) = orderOf h := orderOf_injective φ hφ h
  have hfix : MulAction.fixedBy X h = MulAction.fixedBy X (φ h) := by
    ext x
    simp [MulAction.mem_fixedBy, hsmul h x]
  rw [hfix]
  exact hcsp.2.2.2 (φ h) ω (hord ▸ hω)

/-! ### 2. Group Actions on Simple Graphs, Free Actions & Independent Sets -/

/-- Construct `G.IsIsometricAction C` from forward adjacency preservation; the reverse
implication follows by acting with `g⁻¹`. -/
theorem isIsometricAction_of_adj_smul {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} (h : ∀ (g : C) (u v : V), G.Adj u v → G.Adj (g • u) (g • v)) :
    G.IsIsometricAction C where
  adj_smul_iff g {u v} :=
    ⟨fun hadj ↦ by simpa using h g⁻¹ (g • u) (g • v) hadj, fun hadj ↦ h g u v hadj⟩

/-- Every group action on `V` preserves adjacency of the edgeless graph `⊥ : SimpleGraph V`. -/
scoped instance instIsIsometricActionBot (C V : Type*) [Group C] [MulAction C V] :
    (⊥ : SimpleGraph V).IsIsometricAction C where
  adj_smul_iff _ := Iff.rfl

/-- Pullback of `SimpleGraph.IsIsometricAction` along a group action compatible with a
homomorphism `φ`. -/
theorem isIsometricAction_comap {C H V : Type*} [Group C] [Group H] [MulAction C V]
    [MulAction H V] {G : SimpleGraph V} [G.IsIsometricAction C] (φ : H →* C)
    (hsmul : ∀ (h : H) (v : V), h • v = φ h • v) :
    G.IsIsometricAction H where
  adj_smul_iff h {u v} := by rw [hsmul, hsmul, SimpleGraph.adj_smul (Γ := G) (φ h)]

/-- Construct `IsCancelSMul C X` from triviality of point stabilizers. -/
theorem isCancelSMul_of_smul_eq_self {C X : Type*} [Group C] [MulAction C X]
    (h : ∀ (g : C) (x : X), g • x = x → g = 1) : IsCancelSMul C X :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr h

/-- Pullback of `IsCancelSMul` along an injective homomorphism `φ : H →* C`. -/
theorem isCancelSMul_comap {C H X : Type*} [Group C] [Group H] [MulAction C X] [MulAction H X]
    [IsCancelSMul C X] (φ : H →* C) (hφ : Function.Injective φ)
    (hsmul : ∀ (h : H) (x : X), h • x = φ h • x) : IsCancelSMul H X :=
  isCancelSMul_of_smul_eq_self fun h x hhx ↦ by
    rw [hsmul] at hhx
    exact hφ ((IsCancelSMul.eq_one_of_smul hhx).trans φ.map_one.symm)

/-- Under a free action (`[IsCancelSMul C X]`) of a group `C` on `X`, the `<g>`-orbit of every
`x : X` has cardinality `orderOf g`. -/
theorem natCard_orbit_zpowers_of_isCancelSMul {C X : Type*} [Group C] [MulAction C X]
    [IsCancelSMul C X] (g : C) (x : X) :
    Nat.card (MulAction.orbit (Subgroup.zpowers g) x) = orderOf g := by
  let H := Subgroup.zpowers g
  have hprod := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H x)
  rw [Nat.card_prod, IsCancelSMul.stabilizer_eq_bot x, Subgroup.card_bot, mul_one,
    Nat.card_zpowers] at hprod
  exact hprod

/-- Under a free action (`[IsCancelSMul C X]`) of a group `C` on a finite type `X`, the order of
every `g : C` divides `Fintype.card X`. -/
theorem orderOf_dvd_card_of_isCancelSMul {C X : Type*} [Fintype X] [Group C]
    [MulAction C X] [IsCancelSMul C X] (g : C) :
    orderOf g ∣ Fintype.card X := by
  let H := Subgroup.zpowers g
  have hcard :=
    Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd (G := H) (X := X)
      (fun x ↦ IsCancelSMul.stabilizer_eq_bot x))
  rw [Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_zpowers] at hcard
  exact ⟨Nat.card (Quotient (MulAction.orbitRel H X)), by rw [hcard, mul_comm]⟩

private lemma isNIndepSet_map_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {S : Finset V} (hS : G.IsNIndepSet k S) :
    H.IsNIndepSet k (S.map e.toEquiv.toEmbedding) where
  isIndepSet := by
    intro u' hu' v' hv' hne
    rcases Finset.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hv' with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg e.toEquiv.toEmbedding h)
    change ¬ H.Adj (e u) (e v)
    rw [e.map_adj_iff]
    exact hS.isIndepSet hu hv huv
  card_eq := by rw [Finset.card_map, hS.card_eq]

/-- Induced scalar multiplication of `C` on $k$-independent sets `↥(G.indepSetSet k)`. -/
scoped instance instSMulIndepSetSet {C V : Type*} [Group C] [MulAction C V]
    (G : SimpleGraph V) [G.IsIsometricAction C] (k : ℕ) :
    SMul C ↥(G.indepSetSet k) where
  smul g S := ⟨S.1.map (MulAction.toPerm g).toEmbedding,
    by exact isNIndepSet_map_of_iso (G.mulActionIso g) S.2⟩

/-- Underlying `Finset V` of `g • S` for `S : ↥(G.indepSetSet k)`. -/
@[scoped simp, scoped grind =]
theorem val_smul_indepSetSet {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {k : ℕ} (g : C) (S : ↥(G.indepSetSet k)) :
    ((g • S : ↥(G.indepSetSet k)) : Finset V) =
      (S : Finset V).map (MulAction.toPerm g).toEmbedding :=
  rfl

/-- A group action on `G : SimpleGraph V` induces an action on its $k$-independent sets
`↥(G.indepSetSet k)` via `Finset.map (MulAction.toPerm g).toEmbedding`. -/
scoped instance instMulActionIndepSetSet {C V : Type*} [Group C] [MulAction C V]
    (G : SimpleGraph V) [G.IsIsometricAction C] (k : ℕ) :
    MulAction C ↥(G.indepSetSet k) where
  one_smul S := by
    apply Subtype.ext
    ext v
    simp [val_smul_indepSetSet]
  mul_smul g₁ g₂ S := by
    apply Subtype.ext
    ext v
    simp [val_smul_indepSetSet, mul_smul]

/-- A vertex `v` belongs to `g • S` if and only if `g⁻¹ • v` belongs to `S`. -/
theorem mem_smul_indepSetSet_iff {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {k : ℕ} (g : C) (S : ↥(G.indepSetSet k)) (v : V) :
    v ∈ ((g • S : ↥(G.indepSetSet k)) : Finset V) ↔ g⁻¹ • v ∈ (S : Finset V) := by
  rw [val_smul_indepSetSet, Finset.mem_map_equiv]
  rfl

/-- Multiplying both vertex and set by `g` preserves membership. -/
@[scoped grind =]
theorem smul_mem_smul_indepSetSet_iff {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {k : ℕ} (g : C) (S : ↥(G.indepSetSet k)) (v : V) :
    g • v ∈ ((g • S : ↥(G.indepSetSet k)) : Finset V) ↔ v ∈ (S : Finset V) := by
  rw [mem_smul_indepSetSet_iff, inv_smul_smul]

/-- For a finite vertex type `V`, the type `↥(G.indepSetSet k)` of $k$-independent sets is
finite. -/
scoped instance instFiniteIndepSetSet {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Finite ↥(G.indepSetSet k) :=
  Subtype.finite

/-- When `V` and `G.Adj` are decidable on a `Fintype`, `Nat.card ↥(G.indepSetSet k)` agrees with
`(G.indepSetFinset k).card`. -/
theorem natCard_indepSetSet_eq_card_indepSetFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Nat.card ↥(G.indepSetSet k) = (G.indepSetFinset k).card := by
  let e : ↥(G.indepSetSet k) ≃ ↥(G.indepSetFinset k) :=
    { toFun := fun S ↦ ⟨S.1, G.mem_indepSetFinset_iff.mpr S.2⟩
      invFun := fun S ↦ ⟨S.1, G.mem_indepSetFinset_iff.mp S.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A graph isomorphism `e : G ≃g H` induces a bijection between $k$-independent sets of `G` and
$k$-independent sets of `H`. -/
def indepSetSetEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : ↥(G.indepSetSet k) ≃ ↥(H.indepSetSet k) where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by exact isNIndepSet_map_of_iso e S.2⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by exact isNIndepSet_map_of_iso e.symm T.2⟩
  left_inv S := by
    apply Subtype.ext
    ext v
    simp only [Finset.mem_map_equiv]
    change e.symm (e v) ∈ S.1 ↔ v ∈ S.1
    rw [e.symm_apply_apply]
  right_inv T := by
    apply Subtype.ext
    ext w
    simp only [Finset.mem_map_equiv]
    change e (e.symm w) ∈ T.1 ↔ w ∈ T.1
    rw [e.apply_symm_apply]

/-- Underlying `Finset W` of `indepSetSetEquivOfIso e k S`. -/
@[simp, grind =]
lemma indepSetSetEquivOfIso_apply_val {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (S : ↥(G.indepSetSet k)) :
    ((indepSetSetEquivOfIso e k S : ↥(H.indepSetSet k)) : Finset W) =
      (S : Finset V).map e.toEquiv.toEmbedding :=
  rfl

/-- Pushforward of `SimpleGraph.IsIsometricAction` along a `C`-equivariant graph isomorphism
`e : G ≃g H`. -/
theorem isIsometricAction_of_iso {C V W : Type*} [Group C] [MulAction C V] [MulAction C W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.IsIsometricAction C]
    (e : G ≃g H) (he : ∀ (g : C) (v : V), e (g • v) = g • e v) :
    H.IsIsometricAction C where
  adj_smul_iff g {w₁ w₂} := by
    have hinv : ∀ w : W, g • w = e (g • e.symm w) := fun w ↦ by
      rw [he g (e.symm w), e.apply_symm_apply]
    rw [hinv w₁, hinv w₂, e.map_adj_iff, SimpleGraph.adj_smul, ← e.map_adj_iff,
      e.apply_symm_apply, e.apply_symm_apply]

/-- If `e : G ≃g H` is `C`-equivariant on vertices, `indepSetSetEquivOfIso e k` is `C`-equivariant
on $k$-independent sets. -/
theorem indepSetSetEquivOfIso_smul {C V W : Type*} [Group C] [MulAction C V] [MulAction C W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.IsIsometricAction C]
    (e : G ≃g H) (he : ∀ (g : C) (v : V), e (g • v) = g • e v) (k : ℕ)
    (g : C) (S : ↥(G.indepSetSet k)) :
    let _ : H.IsIsometricAction C := isIsometricAction_of_iso e he
    indepSetSetEquivOfIso e k (g • S) = g • indepSetSetEquivOfIso e k S := by
  let _ : H.IsIsometricAction C := isIsometricAction_of_iso e he
  apply Subtype.ext
  ext w
  simp only [indepSetSetEquivOfIso_apply_val, val_smul_indepSetSet, Finset.mem_map,
    Equiv.coe_toEmbedding, MulAction.toPerm_apply]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, (he g u).symm⟩
  · rintro ⟨w', ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨g • u, ⟨u, hu, rfl⟩, he g u⟩

/-- Equivariant graph isomorphisms preserve `ExhibitsCSP` on $k$-independent sets. -/
theorem exhibitsCSP_indepSetSet_iff_of_iso {C V W : Type*} [Group C]
    [MulAction C V] [MulAction C W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.IsIsometricAction C]
    (e : G ≃g H) (he : ∀ (g : C) (v : V), e (g • v) = g • e v)
    (k : ℕ) (f : Polynomial ℂ) :
    let _ : H.IsIsometricAction C := isIsometricAction_of_iso e he
    ExhibitsCSP ↥(G.indepSetSet k) C f ↔ ExhibitsCSP ↥(H.indepSetSet k) C f :=
  let _ : H.IsIsometricAction C := isIsometricAction_of_iso e he
  ExhibitsCSP.of_equiv (indepSetSetEquivOfIso e k) (indepSetSetEquivOfIso_smul e he k)

/-! ### 3. Root-of-Unity Limits of $q$-Integers, $q$-Binomial Evaluations & Free Edgeless CSP -/

private lemma eventually_qInt_ne_zero_nhdsWithin {m : ℕ} (hm : 0 < m) (ω : ℂ) :
    ∀ᶠ q : ℂ in nhdsWithin ω {ω}ᶜ, QAnalogue.qInt q m ≠ 0 := by
  let P : Polynomial ℂ := QAnalogue.polyQInt ℂ m
  have hP : P ≠ 0 := (QAnalogue.monic_polyQInt ℂ hm).ne_zero
  let S : Set ℂ := {q : ℂ | P.eval q = 0} \ {ω}
  have hSfin : S.Finite := by
    refine P.roots.toFinset.finite_toSet.subset ?_
    intro q hq
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hq.1)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hSfin.isClosed.isOpen_compl.mem_nhds (by simp [S])] with q hqS hqω
  intro hzero
  apply hqS
  exact ⟨by simpa [P, QAnalogue.eval_polyQInt] using hzero, hqω⟩

private lemma dvd_iff_of_modeq {d a b : ℕ} (hab : a ≡ b [MOD d]) : d ∣ a ↔ d ∣ b := by
  rw [Nat.ModEq] at hab
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hab]

private lemma pow_eq_of_modeq_of_isPrimitiveRoot {d a b : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) (hab : a ≡ b [MOD d]) : ω ^ a = ω ^ b := by
  conv_lhs => rw [← Nat.div_add_mod a d]
  conv_rhs => rw [← Nat.div_add_mod b d]
  simp only [pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  rw [Nat.ModEq] at hab
  rw [hab]

private lemma qInt_eq_and_ne_zero_of_modeq_of_not_dvd {d a b : ℕ} {ω : ℂ}
    (hd : 0 < d) (hω : IsPrimitiveRoot ω d) (hab : a ≡ b [MOD d]) (hda : ¬ d ∣ a) :
    QAnalogue.qInt ω a = QAnalogue.qInt ω b ∧ QAnalogue.qInt ω b ≠ 0 := by
  have hd1 : 1 < d := by
    by_contra hle
    have hd_eq : d = 1 := by omega
    exact hda (hd_eq ▸ one_dvd a)
  have hsub : 1 - ω ≠ 0 := sub_ne_zero.mpr (hω.ne_one hd1).symm
  have hdb : ¬ d ∣ b := fun h ↦ hda ((dvd_iff_of_modeq hab).mpr h)
  have hpow_eq : ω ^ a = ω ^ b := pow_eq_of_modeq_of_isPrimitiveRoot hω hab
  have hpow_ne : 1 - ω ^ b ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hdb ((hω.pow_eq_one_iff_dvd b).mp h.symm))
  have hmul_a := QAnalogue.one_sub_mul_qInt ω a
  have hmul_b := QAnalogue.one_sub_mul_qInt ω b
  refine ⟨mul_left_cancel₀ hsub ?_, fun hqb ↦ hpow_ne ?_⟩
  · rw [hmul_a, hmul_b, hpow_eq]
  · rw [← hmul_b, hqb, mul_zero]

/-- If $d \mid n$, $\omega \in \mathbb{C}$ is a primitive $d$-th root of unity, and positive
integers $a, b$ satisfy $a \equiv b \pmod{n}$, then $\lim_{q \to \omega} ([a]_q / [b]_q)$ equals
$(a / d) / (b / d)$ when $d \mid a$ and $1$ when $d \nmid a$. -/
theorem tendsto_qInt_div_of_modeq {n d a b : ℕ} {ω : ℂ}
    (hd : 0 < d) (hdn : d ∣ n) (hω : IsPrimitiveRoot ω d)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≡ b [MOD n]) :
    Filter.Tendsto (fun q : ℂ ↦ QAnalogue.qInt q a / QAnalogue.qInt q b)
      (nhdsWithin ω {ω}ᶜ)
      (nhds (if d ∣ a then ((a / d : ℕ) : ℂ) / ((b / d : ℕ) : ℂ) else 1)) := by
  have hab_d : a ≡ b [MOD d] := hab.of_dvd hdn
  by_cases hda : d ∣ a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hda h]
    have hdb : d ∣ b := (dvd_iff_of_modeq hab_d).mp hda
    have had_pos : 0 < a / d := Nat.div_pos (Nat.le_of_dvd ha hda) hd
    have hbd_pos : 0 < b / d := Nat.div_pos (Nat.le_of_dvd hb hdb) hd
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero had_pos.ne'
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hbd_pos.ne'
    have hbd_ne : ((l.succ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    have hcont_num : Continuous fun q : ℂ ↦ QAnalogue.qInt (q ^ d) m.succ := by
      have : (fun q : ℂ ↦ QAnalogue.qInt (q ^ d) m.succ) =
          fun q : ℂ ↦ (QAnalogue.polyQInt ℂ m.succ).eval (q ^ d) := by
        ext q
        rw [QAnalogue.eval_polyQInt]
      rw [this]
      exact (Polynomial.continuous _).comp (continuous_pow d)
    have hcont_den : Continuous fun q : ℂ ↦ QAnalogue.qInt (q ^ d) l.succ := by
      have : (fun q : ℂ ↦ QAnalogue.qInt (q ^ d) l.succ) =
          fun q : ℂ ↦ (QAnalogue.polyQInt ℂ l.succ).eval (q ^ d) := by
        ext q
        rw [QAnalogue.eval_polyQInt]
      rw [this]
      exact (Polynomial.continuous _).comp (continuous_pow d)
    have hval_num : QAnalogue.qInt (ω ^ d) m.succ = ((m.succ : ℕ) : ℂ) := by
      rw [hω.pow_eq_one, QAnalogue.qInt_one_left]
    have hval_den : QAnalogue.qInt (ω ^ d) l.succ = ((l.succ : ℕ) : ℂ) := by
      rw [hω.pow_eq_one, QAnalogue.qInt_one_left]
    rw [hm, hl]
    have htend_nhds :
        Filter.Tendsto
          (fun q : ℂ ↦ QAnalogue.qInt (q ^ d) m.succ / QAnalogue.qInt (q ^ d) l.succ)
          (nhds ω) (nhds (((m.succ : ℕ) : ℂ) / ((l.succ : ℕ) : ℂ))) := by
      rw [← hval_num, ← hval_den]
      exact (hcont_num.tendsto ω).div (hcont_den.tendsto ω) (hval_den.symm ▸ hbd_ne)
    refine (tendsto_nhdsWithin_of_tendsto_nhds htend_nhds).congr' ?_
    filter_upwards [eventually_qInt_ne_zero_nhdsWithin hd ω] with q hqd
    have ha_eq : QAnalogue.qInt q a = QAnalogue.qInt q d * QAnalogue.qInt (q ^ d) m.succ := by
      rw [← hm]
      conv_lhs => rw [← Nat.mul_div_cancel' hda]
      exact QAnalogue.qInt_mul q d (a / d)
    have hb_eq : QAnalogue.qInt q b = QAnalogue.qInt q d * QAnalogue.qInt (q ^ d) l.succ := by
      rw [← hl]
      conv_lhs => rw [← Nat.mul_div_cancel' hdb]
      exact QAnalogue.qInt_mul q d (b / d)
    rw [ha_eq, hb_eq, mul_div_mul_left _ _ hqd]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hda]
    obtain ⟨heq, hqb_ne⟩ := qInt_eq_and_ne_zero_of_modeq_of_not_dvd hd hω hab_d hda
    have hcont_a : Continuous fun q : ℂ ↦ QAnalogue.qInt q a := by
      simpa only [QAnalogue.eval_polyQInt] using (QAnalogue.polyQInt ℂ a).continuous
    have hcont_b : Continuous fun q : ℂ ↦ QAnalogue.qInt q b := by
      simpa only [QAnalogue.eval_polyQInt] using (QAnalogue.polyQInt ℂ b).continuous
    have htend_nhds :
        Filter.Tendsto (fun q : ℂ ↦ QAnalogue.qInt q a / QAnalogue.qInt q b)
          (nhds ω) (nhds 1) := by
      have h1 : QAnalogue.qInt ω a / QAnalogue.qInt ω b = 1 := by
        rw [heq, div_self hqb_ne]
      rw [← h1]
      exact (hcont_a.tendsto ω).div (hcont_b.tendsto ω) hqb_ne
    exact tendsto_nhdsWithin_of_tendsto_nhds htend_nhds

private lemma qBinom_eval_pred_eq_of_not_dvd {d a b : ℕ} {ω : ℂ}
    (hd : 0 < d) (hω : IsPrimitiveRoot ω d) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≡ b [MOD d]) (hdb : ¬ d ∣ b) :
    QAnalogue.qBinom ω a b = QAnalogue.qBinom ω (a - 1) (b - 1) := by
  have hda : ¬ d ∣ a := fun h ↦ hdb ((dvd_iff_of_modeq hab).mp h)
  obtain ⟨heq, hqb_ne⟩ := qInt_eq_and_ne_zero_of_modeq_of_not_dvd hd hω hab hda
  have habs := QAnalogue.qBinom_succ_mul_qInt ω (a - 1) (b - 1)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, heq] at habs
  exact mul_right_cancel₀ hqb_ne (habs.trans (mul_comm _ _))

private lemma qBinom_eval_pred_shift {d : ℕ} {ω : ℂ}
    (hd : 0 < d) (hω : IsPrimitiveRoot ω d) (m l : ℕ) :
    ∀ t : ℕ, t ≤ d - 1 →
      QAnalogue.qBinom ω (d * (m + 1) - 1) (d * (l + 1) - 1) =
        QAnalogue.qBinom ω (d * (m + 1) - 1 - t) (d * (l + 1) - 1 - t)
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := qBinom_eval_pred_shift hd hω m l t (by omega)
    rw [ih]
    set a := d * (m + 1) - 1 - t
    set b := d * (l + 1) - 1 - t
    have hdm : d * (m + 1) = d * m + d := by ring
    have hdl : d * (l + 1) = d * l + d := by ring
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have ha_mod : a % d = d - 1 - t := by
      have ha_eq : a = d * m + (d - 1 - t) := by omega
      rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hb_mod : b % d = d - 1 - t := by
      have hb_eq : b = d * l + (d - 1 - t) := by omega
      rw [hb_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hab : a ≡ b [MOD d] := by
      rw [Nat.ModEq, ha_mod, hb_mod]
    have hdb : ¬ d ∣ b := by
      rw [Nat.dvd_iff_mod_eq_zero, hb_mod]
      omega
    have hstep := qBinom_eval_pred_eq_of_not_dvd hd hω ha_pos hb_pos hab hdb
    have ha_sub : a - 1 = d * (m + 1) - 1 - (t + 1) := by omega
    have hb_sub : b - 1 = d * (l + 1) - 1 - (t + 1) := by omega
    rwa [ha_sub, hb_sub] at hstep

private lemma qBinom_eval_mul_primitiveRoot {d : ℕ} {ω : ℂ}
    (hd : 0 < d) (hω : IsPrimitiveRoot ω d) (m l : ℕ) :
    QAnalogue.qBinom ω (d * m) (d * l) = (Nat.choose m l : ℂ) := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    cases m with
    | zero =>
      have hpos : 0 < d * (l + 1) := Nat.mul_pos hd (Nat.succ_pos l)
      rw [Nat.mul_zero, QAnalogue.qBinom_eq_zero_of_lt ω hpos, Nat.choose_zero_succ,
        Nat.cast_zero]
    | succ m =>
      set n := d * (m + 1)
      set k := d * (l + 1)
      have hn_pos : 0 < n := Nat.mul_pos hd (Nat.succ_pos m)
      have hk_pos : 0 < k := Nat.mul_pos hd (Nat.succ_pos l)
      have hshift :
          QAnalogue.qBinom ω (n - 1) (k - 1) = QAnalogue.qBinom ω (d * m) (d * l) := by
        have h := qBinom_eval_pred_shift hd hω m l (d - 1) le_rfl
        have hn_sub : n - 1 - (d - 1) = d * m := by
          have : n = d * m + d := Nat.mul_succ d m
          omega
        have hk_sub : k - 1 - (d - 1) = d * l := by
          have : k = d * l + d := Nat.mul_succ d l
          omega
        simpa [n, k, hn_sub, hk_sub] using h
      have hnk_mod : n ≡ k [MOD d] := by
        simp [n, k, Nat.ModEq]
      have htend_div :=
        tendsto_qInt_div_of_modeq hd dvd_rfl hω hn_pos hk_pos hnk_mod
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right d (m + 1)) h,
        Nat.mul_div_cancel_left (m + 1) hd, Nat.mul_div_cancel_left (l + 1) hd] at htend_div
      have htend_prev :
          Filter.Tendsto (fun q : ℂ ↦ QAnalogue.qBinom q (n - 1) (k - 1))
            (nhdsWithin ω {ω}ᶜ) (nhds (QAnalogue.qBinom ω (n - 1) (k - 1))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have hcont : Continuous fun q : ℂ ↦ QAnalogue.qBinom q (n - 1) (k - 1) := by
          simpa only [QAnalogue.eval_polyQBinom] using
            (QAnalogue.polyQBinom ℂ (n - 1) (k - 1)).continuous
        exact hcont.tendsto ω
      have htend_rhs := htend_div.mul htend_prev
      have htend_lhs :
          Filter.Tendsto (fun q : ℂ ↦ QAnalogue.qBinom q n k)
            (nhdsWithin ω {ω}ᶜ) (nhds (QAnalogue.qBinom ω n k)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have hcont : Continuous fun q : ℂ ↦ QAnalogue.qBinom q n k := by
          simpa only [QAnalogue.eval_polyQBinom] using (QAnalogue.polyQBinom ℂ n k).continuous
        exact hcont.tendsto ω
      have heq_ev :
          (fun q : ℂ ↦ (QAnalogue.qInt q n / QAnalogue.qInt q k) *
              QAnalogue.qBinom q (n - 1) (k - 1)) =ᶠ[nhdsWithin ω {ω}ᶜ]
            fun q : ℂ ↦ QAnalogue.qBinom q n k := by
        filter_upwards [eventually_qInt_ne_zero_nhdsWithin hk_pos ω] with q hqk
        have habs := QAnalogue.qBinom_succ_mul_qInt q (n - 1) (k - 1)
        rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hk_pos] at habs
        rw [div_mul_eq_mul_div, ← habs, mul_div_cancel_right₀ _ hqk]
      have hlim_eq := tendsto_nhds_unique htend_lhs (htend_rhs.congr' heq_ev)
      rw [hshift, ih m] at hlim_eq
      have hl_ne : ((l + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
      have hchoose :
          ((m + 1 : ℕ) : ℂ) * (Nat.choose m l : ℂ) =
            (Nat.choose (m + 1) (l + 1) : ℂ) * ((l + 1 : ℕ) : ℂ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m l
      rw [hlim_eq, div_mul_eq_mul_div, hchoose, mul_div_cancel_right₀ _ hl_ne]

/-- At a primitive $d$-th root of unity $\omega \in \mathbb{C}$ with $d > 0$ and $d \mid n$, the
Gaussian $q$-binomial coefficient $\binom{n}{k}_\omega$ evaluates to $\binom{n / d}{k / d}$ if
$d \mid k$ and to $0$ otherwise. -/
theorem qBinom_eval_primitiveRoot {n d : ℕ} (k : ℕ) {ω : ℂ}
    (hd : 0 < d) (hdn : d ∣ n) (hω : IsPrimitiveRoot ω d) :
    QAnalogue.qBinom ω n k = if d ∣ k then (Nat.choose (n / d) (k / d) : ℂ) else 0 := by
  by_cases hdk : d ∣ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h]
    obtain ⟨m, rfl⟩ := hdn
    obtain ⟨l, rfl⟩ := hdk
    rw [Nat.mul_div_cancel_left m hd, Nat.mul_div_cancel_left l hd]
    exact qBinom_eval_mul_primitiveRoot hd hω m l
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdk]
    rcases eq_or_ne k 0 with rfl | hk0
    · exact absurd (dvd_zero d) hdk
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact QAnalogue.qBinom_zero_left_succ ω k'
    have hd1 : 1 < d := by
      by_contra hle
      have hd_eq : d = 1 := by omega
      exact hdk (hd_eq ▸ one_dvd k)
    have hsub : 1 - ω ≠ 0 := sub_ne_zero.mpr (hω.ne_one hd1).symm
    have hqn_zero : QAnalogue.qInt ω n = 0 := by
      have hmul := QAnalogue.one_sub_mul_qInt ω n
      rw [(hω.pow_eq_one_iff_dvd n).mpr hdn, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hsub
    have hqk_ne : QAnalogue.qInt ω k ≠ 0 := by
      intro hqk
      have hmul := QAnalogue.one_sub_mul_qInt ω k
      rw [hqk, mul_zero] at hmul
      exact hdk ((hω.pow_eq_one_iff_dvd k).mp (sub_eq_zero.mp hmul.symm).symm)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have habs := QAnalogue.qBinom_succ_mul_qInt ω n' k'
    rw [hqn_zero, zero_mul] at habs
    exact (mul_eq_zero.mp habs).resolve_right hqk_ne

/-- Polynomial evaluation form of `qBinom_eval_primitiveRoot` for `QAnalogue.polyQBinom ℂ n k`. -/
theorem eval_polyQBinom_primitiveRoot {n d : ℕ} (k : ℕ) {ω : ℂ}
    (hd : 0 < d) (hdn : d ∣ n) (hω : IsPrimitiveRoot ω d) :
    (QAnalogue.polyQBinom ℂ n k).eval ω =
      if d ∣ k then (Nat.choose (n / d) (k / d) : ℂ) else 0 := by
  rw [QAnalogue.eval_polyQBinom, qBinom_eval_primitiveRoot k hd hdn hω]

/-- Under a free action (`[IsCancelSMul C V]`) of a finite group `C` on a finite type `V`, the
number of `g`-fixed $k$-independent sets of the edgeless graph `⊥ : SimpleGraph V` is
$\binom{|V| / d}{k / d}$ when $d := \mathrm{orderOf}(g)$ divides $k$, and $0$ otherwise. -/
theorem natCard_fixedBy_bot_indepSetSet_of_isCancelSMul {V : Type*} [Fintype V]
    (C : Type*) [Group C] [Finite C] [MulAction C V] [IsCancelSMul C V] (k : ℕ) (g : C) :
    Nat.card (MulAction.fixedBy ↥((⊥ : SimpleGraph V).indepSetSet k) g) =
      if orderOf g ∣ k then Nat.choose (Fintype.card V / orderOf g) (k / orderOf g) else 0 := by
  classical
  set d := orderOf g
  have hd_pos : 0 < d := orderOf_pos g
  let H : Subgroup C := Subgroup.zpowers g
  let Ω := MulAction.orbitRel.Quotient H V
  let π : V → Ω := Quotient.mk''
  let fiber : Ω → Finset V := fun q ↦ Finset.univ.filter fun v ↦ π v = q
  have hfiber_disj : ∀ U : Finset Ω, Set.PairwiseDisjoint (U : Set Ω) fiber := by
    intro U q₁ _ q₂ _ hne
    change Disjoint (fiber q₁) (fiber q₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  have hfiber_card : ∀ q : Ω, (fiber q).card = d := by
    intro q
    let x := Quotient.out q
    have hx : π x = q := Quotient.out_eq' q
    have _ : Fintype H := Fintype.ofFinite H
    have hbij : (fiber q).card = Fintype.card H := by
      symm
      refine Finset.card_bij (fun h _ ↦ (h : C) • x) ?_ ?_ ?_
      · intro h _
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, ← hx]
        exact Quotient.sound' ⟨h, rfl⟩
      · intro h₁ _ h₂ _ heq
        have hmul : ((h₁⁻¹ * h₂ : H) : C) • x = x := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← heq, inv_smul_smul]
        have h1 : (h₁⁻¹ * h₂ : H) = 1 := Subtype.ext (IsCancelSMul.eq_one_of_smul hmul)
        exact inv_mul_eq_one.mp h1
      · intro v hv
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, ← hx] at hv
        rcases Quotient.exact' hv with ⟨h, rfl⟩
        exact ⟨h, Finset.mem_univ h, rfl⟩
    rw [hbij, ← Nat.card_eq_fintype_card, Nat.card_zpowers]
  have huniv_eq : (Finset.univ : Finset V) = Finset.univ.biUnion fiber := by
    ext v
    simp [fiber]
  have hV_card : Fintype.card V = Fintype.card Ω * d := by
    have hc := congrArg Finset.card huniv_eq
    rw [Finset.card_univ, Finset.card_biUnion (hfiber_disj Finset.univ)] at hc
    simpa [hfiber_card, Finset.card_univ] using hc
  have hdiv_V : Fintype.card V / d = Fintype.card Ω := by
    rw [hV_card, Nat.mul_div_cancel _ hd_pos]
  have hsat :
      ∀ S : ↥((⊥ : SimpleGraph V).indepSetSet k),
        g • S = S → S.1 = (S.1.image π).biUnion fiber := by
    intro S hS
    have hstab : H ≤ MulAction.stabilizer C S :=
      Subgroup.zpowers_le.mpr hS
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, fiber, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hv
      exact ⟨π v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, hvw⟩
      rcases Quotient.exact' hvw with ⟨h, rfl⟩
      have hhS : (h : C) • S = S := hstab h.2
      have hmem : (h : C) • w ∈ ((h : C) • S).1 :=
        (smul_mem_smul_indepSetSet_iff (h : C) S w).mpr hw
      rwa [hhS] at hmem
  by_cases hdk : d ∣ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h, hdiv_V]
    rw [Nat.card_eq_fintype_card,
      ← Finset.card_univ (α := MulAction.fixedBy ↥((⊥ : SimpleGraph V).indepSetSet k) g),
      ← Finset.card_univ (α := Ω), ← Finset.card_powersetCard]
    symm
    refine Finset.card_bij
      (fun T hT ↦
        ⟨⟨T.biUnion fiber,
            ⟨fun _ _ _ _ _ h ↦ h, by
              rw [Finset.card_biUnion (hfiber_disj T)]
              have hTc : T.card = k / d := (Finset.mem_powersetCard.mp hT).2
              simpa [hfiber_card, hTc] using Nat.div_mul_cancel hdk⟩⟩,
          by
            apply Subtype.ext
            ext v
            simp only [mem_smul_indepSetSet_iff, Finset.mem_biUnion,
              fiber, Finset.mem_filter, Finset.mem_univ, true_and]
            have hginv : π (g⁻¹ • v) = π v :=
              Quotient.sound' ⟨⟨g⁻¹, Subgroup.inv_mem _ (Subgroup.mem_zpowers g)⟩, rfl⟩
            simp [hginv]⟩)
      (fun T _ ↦ Finset.mem_univ _)
      (fun T₁ _ T₂ _ heq ↦ by
        have hset : T₁.biUnion fiber = T₂.biUnion fiber := congrArg (fun z ↦ z.1.1) heq
        ext q
        have hq : π (Quotient.out q) = q := Quotient.out_eq' q
        have hout : Quotient.out q ∈ T₁.biUnion fiber ↔ Quotient.out q ∈ T₂.biUnion fiber := by
          rw [hset]
        simpa [fiber, hq] using hout)
      (fun z _ ↦ by
        rcases z with ⟨S, hS⟩
        have hS_eq := hsat S hS
        let T := S.1.image π
        have hT_card : T.card * d = k := by
          have hc := congrArg Finset.card hS_eq
          rw [S.2.card_eq, Finset.card_biUnion (hfiber_disj T)] at hc
          simpa [hfiber_card] using hc.symm
        have hT_mem : T ∈ (Finset.univ : Finset Ω).powersetCard (k / d) := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ T, ?_⟩
          rw [← hT_card, Nat.mul_div_cancel _ hd_pos]
        refine ⟨T, hT_mem, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        exact hS_eq.symm)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdk]
    suffices IsEmpty (MulAction.fixedBy ↥((⊥ : SimpleGraph V).indepSetSet k) g) by simp
    refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
    have hS_eq := hsat S hS
    have hc := congrArg Finset.card hS_eq
    rw [S.2.card_eq, Finset.card_biUnion (hfiber_disj (S.1.image π))] at hc
    have hdvd : d ∣ k := ⟨(S.1.image π).card, by simpa [hfiber_card, mul_comm] using hc⟩
    exact hdk hdvd

/-- If a finite cyclic group `C` acts freely (`[IsCancelSMul C V]`) on a finite vertex type `V`,
then the $k$-independent sets of the edgeless graph `⊥ : SimpleGraph V` exhibit the cyclic sieving
phenomenon with respect to the Gaussian $q$-binomial polynomial $\binom{|V|}{k}_X$. -/
theorem exhibitsCSP_bot_of_isCancelSMul {V : Type*} [Fintype V] (C : Type*)
    [Group C] [IsCyclic C] [Finite C] [MulAction C V] [IsCancelSMul C V] (k : ℕ) :
    ExhibitsCSP ↥((⊥ : SimpleGraph V).indepSetSet k) C
      (QAnalogue.polyQBinom ℂ (Fintype.card V) k) := by
  rw [exhibitsCSP_iff]
  intro g ω hω
  rw [natCard_fixedBy_bot_indepSetSet_of_isCancelSMul C k g,
    eval_polyQBinom_primitiveRoot k (orderOf_pos g)
      (orderOf_dvd_card_of_isCancelSMul g) hω]
  split_ifs <;> simp

/-! ### 4. Vertex and Closed-Neighborhood Deletion Recursion -/

/-- A predicate `P : V → Prop` is `C`-invariant if it is closed under scalar multiplication by
every `g : C`. -/
class IsInvariantPred (C : Type*) {V : Type*} [SMul C V] (P : V → Prop) : Prop where
  /-- Scalar multiplication preserves `P`. -/
  smul_mem (g : C) {v : V} : P v → P (g • v)

/-- Subtype `SMul` induced by a `C`-invariant predicate `P : V → Prop`. -/
scoped instance instSMulSubtypeInvariant {C V : Type*} [SMul C V]
    (P : V → Prop) [IsInvariantPred C P] : SMul C {v : V // P v} where
  smul g v := ⟨g • v.1, by exact IsInvariantPred.smul_mem g v.2⟩

/-- Coercion of `g • v` on an invariant subtype. -/
@[scoped simp, scoped grind =]
lemma val_smul_subtypeInvariant {C V : Type*} [SMul C V]
    (P : V → Prop) [IsInvariantPred C P] (g : C) (v : {v : V // P v}) :
    ((g • v : {v : V // P v}) : V) = g • v.1 :=
  rfl

/-- Subtype `MulAction` induced by a `C`-invariant predicate `P : V → Prop`. -/
scoped instance instMulActionSubtypeInvariant {C V : Type*} [Group C] [MulAction C V]
    (P : V → Prop) [IsInvariantPred C P] : MulAction C {v : V // P v} where
  one_smul v := Subtype.ext (one_smul C v.1)
  mul_smul g₁ g₂ v := Subtype.ext (mul_smul g₁ g₂ v.1)

/-- Restricting a free action to an invariant subtype yields a free action (`IsCancelSMul`). -/
scoped instance instIsCancelSMulSubtypeInvariant {C V : Type*} [Group C] [MulAction C V]
    (P : V → Prop) [IsInvariantPred C P] [IsCancelSMul C V] :
    IsCancelSMul C {v : V // P v} :=
  isCancelSMul_of_smul_eq_self fun _ _ hgv ↦
    IsCancelSMul.eq_one_of_smul (congrArg Subtype.val hgv)

/-- Comapping a graph with an isometric `C`-action along `Function.Embedding.subtype P` for a
`C`-invariant predicate `P` yields a graph with an isometric `C`-action. -/
scoped instance instIsIsometricActionComapSubtype {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] (P : V → Prop) [IsInvariantPred C P] :
    (G.comap (Function.Embedding.subtype P)).IsIsometricAction C where
  adj_smul_iff g {u v} := SimpleGraph.adj_smul (Γ := G) g u.1 v.1

/-- Typeclass asserting that a vertex `x : V` is fixed by every element of `C`. -/
class IsFixedVertex (C : Type*) {V : Type*} [SMul C V] (x : V) : Prop where
  /-- Every `g : C` fixes `x`. -/
  smul_eq (g : C) : g • x = x

/-- The extra point `none : Option α` is fixed by every `Option` action. -/
scoped instance instIsFixedVertexOptionNone (C α : Type*) [SMul C α] :
    IsFixedVertex C (none : Option α) where
  smul_eq _ := rfl

private lemma smul_ne_of_isFixedVertex {C V : Type*} [Group C] [MulAction C V] {x : V}
    [IsFixedVertex C x] (g : C) {v : V} (hv : v ≠ x) : g • v ≠ x := by
  intro heq
  apply hv
  calc
    v = g⁻¹ • (g • v) := (inv_smul_smul g v).symm
    _ = g⁻¹ • x := by rw [heq]
    _ = x := IsFixedVertex.smul_eq g⁻¹

/-- If `x : V` is fixed by `C`, then `fun v ↦ v ≠ x` is `C`-invariant. -/
scoped instance instIsInvariantPredNe {C V : Type*} [Group C] [MulAction C V] (x : V)
    [IsFixedVertex C x] : IsInvariantPred C (fun v : V ↦ v ≠ x) where
  smul_mem g {_} hv := smul_ne_of_isFixedVertex g hv

/-- If `x : V` is fixed by an isometric graph action of `C` on `G`, then
`fun v ↦ v ∉ G.closedNeighborSet x` is `C`-invariant. -/
scoped instance instIsInvariantPredNotMemClosedNeighborSet {C V : Type*} [Group C] [MulAction C V]
    (G : SimpleGraph V) [G.IsIsometricAction C] (x : V) [IsFixedVertex C x] :
    IsInvariantPred C (fun v : V ↦ v ∉ G.closedNeighborSet x) where
  smul_mem g {_} hv hmem := by
    apply hv
    rw [SimpleGraph.mem_closedNeighborSet] at hmem ⊢
    rcases hmem with heq | hadj
    · left
      calc
        _ = g⁻¹ • (g • _) := (inv_smul_smul g _).symm
        _ = g⁻¹ • x := by rw [heq]
        _ = x := IsFixedVertex.smul_eq g⁻¹
    · right
      have hx : g • x = x := IsFixedVertex.smul_eq g
      rwa [← hx, SimpleGraph.adj_smul] at hadj

/-- When `x` is fixed by `C`, `G.deleteVertex x` inherits `IsIsometricAction C`. -/
scoped instance instIsIsometricActionDeleteVertex {C V : Type*} [Group C] [MulAction C V]
    (G : SimpleGraph V) [G.IsIsometricAction C] (x : V) [IsFixedVertex C x] :
    (G.deleteVertex x).IsIsometricAction C where
  adj_smul_iff g {u v} := SimpleGraph.adj_smul (Γ := G) g u.1 v.1

/-- When `x` is fixed by `C`, `G.deleteClosedNeighborhood x` inherits `IsIsometricAction C`. -/
scoped instance instIsIsometricActionDeleteClosedNeighborhood {C V : Type*} [Group C]
    [MulAction C V] (G : SimpleGraph V) [G.IsIsometricAction C] (x : V) [IsFixedVertex C x] :
    (G.deleteClosedNeighborhood x).IsIsometricAction C where
  adj_smul_iff g {u v} := SimpleGraph.adj_smul (Γ := G) g u.1 v.1

/-- Explicit `MulAction` constructor on `{v : V // v ≠ x}` from `(hx : ∀ g : C, g • x = x)`. -/
@[instance_reducible]
def mulActionDeleteVertex {C V : Type*} [Group C] [MulAction C V] {x : V}
    (hx : ∀ g : C, g • x = x) : MulAction C {v : V // v ≠ x} :=
  let _ : IsFixedVertex C x := ⟨hx⟩
  inferInstance

/-- Explicit `MulAction` constructor on `{v : V // v ∉ G.closedNeighborSet x}` from
`(hx : ∀ g : C, g • x = x)`. -/
@[instance_reducible]
def mulActionDeleteClosedNeighborhood {C V : Type*} [Group C] [MulAction C V]
    (G : SimpleGraph V) [G.IsIsometricAction C] {x : V} (hx : ∀ g : C, g • x = x) :
    MulAction C {v : V // v ∉ G.closedNeighborSet x} :=
  let _ : IsFixedVertex C x := ⟨hx⟩
  inferInstance

/-- Canonical map sending a $k$-independent set of `G.deleteVertex x` (left summand) or a
$(k - 1)$-independent set of `G.deleteClosedNeighborhood x` extended by `x` (right summand) to a
$k$-independent set of `G`. -/
def indepSetSetFromDeleteSum {V : Type*} (G : SimpleGraph V) (x : V) {k : ℕ} (hk : 0 < k) :
    ↥((G.deleteVertex x).indepSetSet k) ⊕ ↥((G.deleteClosedNeighborhood x).indepSetSet (k - 1)) →
      ↥(G.indepSetSet k)
  | Sum.inl A =>
    ⟨A.1.map (Function.Embedding.subtype fun v ↦ v ≠ x),
      by
        refine ⟨fun u hu v hv hne ↦ ?_, by rw [Finset.card_map, A.2.card_eq]⟩
        rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
        rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
        exact A.2.isIndepSet hu' hv' (fun h ↦ hne (congrArg Subtype.val h))⟩
  | Sum.inr B =>
    ⟨Finset.cons x (B.1.map (Function.Embedding.subtype fun v ↦ v ∉ G.closedNeighborSet x))
        (by
          intro hxS'
          rcases Finset.mem_map.mp hxS' with ⟨u, _, hux⟩
          have hux' : (u : V) = x := hux
          exact u.2 (by rw [hux']; exact G.self_mem_closedNeighborSet x)),
      by
        refine ⟨fun u hu v hv hne ↦ ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_cons] at hu hv
          rcases hu with rfl | hu'
          · rcases hv with rfl | hv'
            · exact absurd rfl hne
            · rcases Finset.mem_map.mp hv' with ⟨v₀, _, rfl⟩
              exact fun hadj ↦ v₀.2 ((G.mem_closedNeighborSet u v₀.1).mpr (Or.inr hadj))
          · rcases hv with rfl | hv'
            · rcases Finset.mem_map.mp hu' with ⟨u₀, _, rfl⟩
              exact fun hadj ↦ u₀.2 ((G.mem_closedNeighborSet v u₀.1).mpr (Or.inr hadj.symm))
            · rcases Finset.mem_map.mp hu' with ⟨u₀, hu₀, rfl⟩
              rcases Finset.mem_map.mp hv' with ⟨v₀, hv₀, rfl⟩
              exact B.2.isIndepSet hu₀ hv₀ (fun h ↦ hne (congrArg Subtype.val h))
        · rw [Finset.card_cons, Finset.card_map, B.2.card_eq, Nat.sub_add_cancel hk]⟩

private lemma bijective_indepSetSetFromDeleteSum {V : Type*} (G : SimpleGraph V) (x : V) {k : ℕ}
    (hk : 0 < k) : Function.Bijective (indepSetSetFromDeleteSum G x hk) := by
  constructor
  · intro z₁ z₂ heq
    have hfin : (indepSetSetFromDeleteSum G x hk z₁).1 = (indepSetSetFromDeleteSum G x hk z₂).1 :=
      congrArg Subtype.val heq
    rcases z₁ with A₁ | B₁ <;> rcases z₂ with A₂ | B₂
    · congr 1
      apply Subtype.ext
      exact Finset.map_injective _ hfin
    · exfalso
      have hx_mem : x ∈ (indepSetSetFromDeleteSum G x hk (Sum.inr B₂)).1 := by
        simp [indepSetSetFromDeleteSum]
      rw [← hfin] at hx_mem
      rcases Finset.mem_map.mp hx_mem with ⟨u, _, hux⟩
      exact u.2 hux
    · exfalso
      have hx_mem : x ∈ (indepSetSetFromDeleteSum G x hk (Sum.inr B₁)).1 := by
        simp [indepSetSetFromDeleteSum]
      rw [hfin] at hx_mem
      rcases Finset.mem_map.mp hx_mem with ⟨u, _, hux⟩
      exact u.2 hux
    · congr 1
      apply Subtype.ext
      ext u
      have hmem : u.1 ∈ (indepSetSetFromDeleteSum G x hk (Sum.inr B₁)).1 ↔
          u.1 ∈ (indepSetSetFromDeleteSum G x hk (Sum.inr B₂)).1 := by rw [hfin]
      have hux : u.1 ≠ x := fun heq ↦ u.2 (by rw [heq]; exact G.self_mem_closedNeighborSet x)
      simpa only [indepSetSetFromDeleteSum, Finset.mem_cons, hux, false_or, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
        u.2, not_false_eq_true, exists_const, Subtype.coe_eta] using hmem
  · intro S
    classical
    by_cases hxS : x ∈ S.1
    · let B₀ : Finset {v : V // v ∉ G.closedNeighborSet x} :=
        (S.1.erase x).subtype fun v ↦ v ∉ G.closedNeighborSet x
      have hmap : B₀.map (Function.Embedding.subtype _) = S.1.erase x := by
        rw [Finset.subtype_map, Finset.filter_true_of_mem]
        intro v hv hmem
        obtain ⟨hne, hvS⟩ := Finset.mem_erase.mp hv
        rcases (G.mem_closedNeighborSet x v).mp hmem with rfl | hadj
        · exact hne rfl
        · exact S.2.isIndepSet hxS hvS hne.symm hadj
      have hB₀ : (G.deleteClosedNeighborhood x).IsNIndepSet (k - 1) B₀ := by
        refine ⟨fun u hu v hv hne ↦ ?_, ?_⟩
        · have huS : u.1 ∈ S.1 := Finset.mem_of_mem_erase (Finset.mem_subtype.mp hu)
          have hvS : v.1 ∈ S.1 := Finset.mem_of_mem_erase (Finset.mem_subtype.mp hv)
          exact S.2.isIndepSet huS hvS (fun h ↦ hne (Subtype.ext h))
        · rw [← Finset.card_map (Function.Embedding.subtype _), hmap,
            Finset.card_erase_of_mem hxS, S.2.card_eq]
      refine ⟨Sum.inr ⟨B₀, hB₀⟩, ?_⟩
      apply Subtype.ext
      ext v
      simp only [indepSetSetFromDeleteSum, Finset.mem_cons, hmap, Finset.mem_erase]
      by_cases hvx : v = x
      · subst hvx
        simp [hxS]
      · simp [hvx]
    · let A₀ : Finset {v : V // v ≠ x} := S.1.subtype fun v ↦ v ≠ x
      have hmap : A₀.map (Function.Embedding.subtype _) = S.1 := by
        rw [Finset.subtype_map, Finset.filter_true_of_mem]
        intro v hv heq
        exact hxS (heq ▸ hv)
      have hA₀ : (G.deleteVertex x).IsNIndepSet k A₀ := by
        refine ⟨fun u hu v hv hne ↦ ?_, ?_⟩
        · exact S.2.isIndepSet (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv)
            (fun h ↦ hne (Subtype.ext h))
        · rw [← Finset.card_map (Function.Embedding.subtype _), hmap, S.2.card_eq]
      refine ⟨Sum.inl ⟨A₀, hA₀⟩, ?_⟩
      apply Subtype.ext
      ext v
      simp [indepSetSetFromDeleteSum, hmap]

/-- Canonical decomposition of $k$-independent sets ($k > 0$) of `G` according to whether a vertex
`x : V` is excluded (`G.deleteVertex x`) or included (`G.deleteClosedNeighborhood x`). -/
noncomputable def indepSetSetDeleteEquiv {V : Type*} (G : SimpleGraph V) (x : V) {k : ℕ}
    (hk : 0 < k) :
    ↥(G.indepSetSet k) ≃
      ↥((G.deleteVertex x).indepSetSet k) ⊕
        ↥((G.deleteClosedNeighborhood x).indepSetSet (k - 1)) :=
  (Equiv.ofBijective (indepSetSetFromDeleteSum G x hk)
    (by exact bijective_indepSetSetFromDeleteSum G x hk)).symm

private lemma indepSetSetFromDeleteSum_smul {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] (x : V) [IsFixedVertex C x]
    {k : ℕ} (hk : 0 < k) (g : C)
    (z : ↥((G.deleteVertex x).indepSetSet k) ⊕
      ↥((G.deleteClosedNeighborhood x).indepSetSet (k - 1))) :
    indepSetSetFromDeleteSum G x hk (g • z) = g • indepSetSetFromDeleteSum G x hk z := by
  have hxg : g • x = x := IsFixedVertex.smul_eq g
  rcases z with A | B
  · apply Subtype.ext
    ext v
    simp only [Sum.smul_inl, indepSetSetFromDeleteSum, val_smul_indepSetSet, Finset.mem_map,
      Function.Embedding.coe_subtype, Equiv.coe_toEmbedding, MulAction.toPerm_apply]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨g • u, ⟨u, hu, rfl⟩, rfl⟩
  · apply Subtype.ext
    ext v
    simp only [Sum.smul_inr, indepSetSetFromDeleteSum, val_smul_indepSetSet, Finset.mem_cons,
      Finset.mem_map, Function.Embedding.coe_subtype, Equiv.coe_toEmbedding,
      MulAction.toPerm_apply]
    constructor
    · rintro (hvx | ⟨w, ⟨u, hu, rfl⟩, rfl⟩)
      · exact ⟨x, Or.inl rfl, hxg.trans hvx.symm⟩
      · exact ⟨u.1, Or.inr ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨w, hwx | ⟨u, hu, rfl⟩, rfl⟩
      · rw [hwx, hxg]
        exact Or.inl rfl
      · exact Or.inr ⟨g • u, ⟨u, hu, rfl⟩, rfl⟩

/-- Equivariance of `indepSetSetDeleteEquiv` when `x` is fixed by `C`. -/
theorem indepSetSetDeleteEquiv_smul {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] (x : V) [IsFixedVertex C x]
    {k : ℕ} (hk : 0 < k) (g : C) (S : ↥(G.indepSetSet k)) :
    indepSetSetDeleteEquiv G x hk (g • S) = g • indepSetSetDeleteEquiv G x hk S := by
  have hinv : ∀ T : ↥(G.indepSetSet k),
      indepSetSetFromDeleteSum G x hk (indepSetSetDeleteEquiv G x hk T) = T :=
    fun T ↦ (Equiv.ofBijective (indepSetSetFromDeleteSum G x hk)
      (bijective_indepSetSetFromDeleteSum G x hk)).apply_symm_apply T
  apply (bijective_indepSetSetFromDeleteSum G x hk).1
  rw [indepSetSetFromDeleteSum_smul x hk g, hinv, hinv]

/-- Deletion recursion for the number of $k$-independent sets ($k > 0$) of a finite graph `G` at a
vertex `x`: $|\mathcal{I}_k(G)| = |\mathcal{I}_k(G \setminus x)| +
|\mathcal{I}_{k - 1}(G \setminus N[x])|$. -/
theorem card_indepSetSet_eq_add_delete {V : Type*} [Finite V] (G : SimpleGraph V) (x : V)
    {k : ℕ} (hk : 0 < k) :
    Nat.card ↥(G.indepSetSet k) =
      Nat.card ↥((G.deleteVertex x).indepSetSet k) +
        Nat.card ↥((G.deleteClosedNeighborhood x).indepSetSet (k - 1)) := by
  classical
  have _ := Fintype.ofFinite ↥((G.deleteVertex x).indepSetSet k)
  have _ := Fintype.ofFinite ↥((G.deleteClosedNeighborhood x).indepSetSet (k - 1))
  rw [Nat.card_congr (indepSetSetDeleteEquiv G x hk), Nat.card_eq_fintype_card, Fintype.card_sum,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]

/-- Typeclass-driven fixed-vertex recursion for `ExhibitsCSP`: if `x` is a `C`-fixed vertex of `G`
and $k > 0$, cyclic sieving on `G.deleteVertex x` with polynomial `a` and on
`G.deleteClosedNeighborhood x` at size $k - 1$ with polynomial `b` imply cyclic sieving on `G` at
size $k$ with polynomial `a + b`. -/
theorem exhibitsCSP_of_isFixedVertex {V C : Type*} [Group C]
    [MulAction C V] {G : SimpleGraph V} [G.IsIsometricAction C]
    (x : V) [IsFixedVertex C x] {k : ℕ} (hk : 0 < k) {a b : Polynomial ℂ}
    (ha : ExhibitsCSP ↥((G.deleteVertex x).indepSetSet k) C a)
    (hb : ExhibitsCSP ↥((G.deleteClosedNeighborhood x).indepSetSet (k - 1)) C b) :
    ExhibitsCSP ↥(G.indepSetSet k) C (a + b) :=
  (ExhibitsCSP.of_equiv (indepSetSetDeleteEquiv G x hk)
    (indepSetSetDeleteEquiv_smul x hk)).mpr (ha.sum hb)

/-- Fixed-vertex recursion for `ExhibitsCSP`: given a finite cyclic group `C` acting on a finite
graph `G` with a fixed vertex `x` (`∀ g : C, g • x = x`) and a positive integer `k`, if the
$k$-independent sets of `G.deleteVertex x` exhibit the CSP with polynomial `a` and the
$(k - 1)$-independent sets of `G.deleteClosedNeighborhood x` exhibit the CSP with polynomial `b`,
then the $k$-independent sets of `G` exhibit the CSP with polynomial `a + b`. -/
theorem exhibitsCSP_of_fixed_vertex {V C : Type*} [Group C]
    [MulAction C V] {G : SimpleGraph V} [G.IsIsometricAction C]
    {x : V} (hx : ∀ g : C, g • x = x) {k : ℕ} (hk : 0 < k) {a b : Polynomial ℂ}
    (ha :
      let _ : IsFixedVertex C x := ⟨hx⟩
      ExhibitsCSP ↥((G.deleteVertex x).indepSetSet k) C a)
    (hb :
      let _ : IsFixedVertex C x := ⟨hx⟩
      ExhibitsCSP ↥((G.deleteClosedNeighborhood x).indepSetSet (k - 1)) C b) :
    ExhibitsCSP ↥(G.indepSetSet k) C (a + b) := by
  let _ : IsFixedVertex C x := ⟨hx⟩
  exact exhibitsCSP_of_isFixedVertex x hk ha hb

/-! ### 5. Canonical Cyclic Rotation Action on `Fin n` (`Multiplicative (ZMod n)`) -/

/-- Canonical cyclic rotation scalar multiplication of `Multiplicative (ZMod n)` on `Fin n` for
`[NeZero n]`. -/
scoped instance instSMulMultiplicativeZModFin (n : ℕ) [NeZero n] :
    SMul (Multiplicative (ZMod n)) (Fin n) where
  smul g i := i + ⟨(Multiplicative.toAdd g).val, ZMod.val_lt (Multiplicative.toAdd g)⟩

/-- Explicit formula for cyclic rotation on `Fin n` as right addition. -/
theorem smul_fin_eq_add {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) (i : Fin n) :
    g • i = i + ⟨(Multiplicative.toAdd g).val, ZMod.val_lt (Multiplicative.toAdd g)⟩ :=
  rfl

/-- Underlying natural-number residue of `g • i` on `Fin n`. -/
@[scoped simp, scoped grind =]
theorem smul_fin_val {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) (i : Fin n) :
    ((g • i : Fin n) : ℕ) = (i.val + (Multiplicative.toAdd g).val) % n :=
  Fin.val_add i ⟨(Multiplicative.toAdd g).val, ZMod.val_lt (Multiplicative.toAdd g)⟩

/-- Canonical cyclic rotation action of `Multiplicative (ZMod n)` on `Fin n` for `[NeZero n]`,
defined by `g • i = i + ⟨(Multiplicative.toAdd g).val, ZMod.val_lt (Multiplicative.toAdd g)⟩`. -/
scoped instance instMulActionMultiplicativeZModFin (n : ℕ) [NeZero n] :
    MulAction (Multiplicative (ZMod n)) (Fin n) where
  one_smul i := by
    apply Fin.ext
    rw [smul_fin_val, toAdd_one, ZMod.val_zero, add_zero, Nat.mod_eq_of_lt i.isLt]
  mul_smul g₁ g₂ i := by
    apply Fin.ext
    have hadd :
        (Multiplicative.toAdd (g₁ * g₂)).val =
          ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % n := by
      let a₁ := Multiplicative.toAdd g₁
      let a₂ := Multiplicative.toAdd g₂
      change (a₁ + a₂).val = (a₁.val + a₂.val) % n
      conv_lhs => rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, ← Nat.cast_add]
      exact ZMod.val_natCast n (a₁.val + a₂.val)
    rw [smul_fin_val, smul_fin_val, smul_fin_val, hadd, Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    omega

/-- Cyclic rotation of `Multiplicative (ZMod n)` on `Fin n` (`[NeZero n]`) is a free action. -/
scoped instance instIsCancelSMulMultiplicativeZModFin (n : ℕ) [NeZero n] :
    IsCancelSMul (Multiplicative (ZMod n)) (Fin n) :=
  isCancelSMul_of_smul_eq_self fun g i hgi ↦ by
    rw [smul_fin_eq_add] at hgi
    let c : Fin n := ⟨(Multiplicative.toAdd g).val, ZMod.val_lt (Multiplicative.toAdd g)⟩
    have hc : c = (i + c) - i := (add_sub_cancel_left i c).symm
    rw [hgi, sub_self] at hc
    have hval : (Multiplicative.toAdd g).val = 0 := congrArg Fin.val hc
    have hzero : Multiplicative.toAdd g = 0 := (ZMod.val_eq_zero _).mp hval
    exact Multiplicative.toAdd.injective hzero

/-- Cyclic rotation of `Multiplicative (ZMod n)` preserves adjacency in every distance power
`(SimpleGraph.cycleGraph n).graphPower r`. -/
scoped instance instIsIsometricActionCycleGraphPower (n : ℕ) [NeZero n] (r : ℕ) :
    ((SimpleGraph.cycleGraph n).graphPower r).IsIsometricAction (Multiplicative (ZMod n)) where
  adj_smul_iff g {u v} := by
    simp only [smul_fin_eq_add, SimpleGraph.cycleGraph_graphPower_adj_iff, ne_eq, add_left_inj,
      SimpleGraph.cycleDist_add_right]

/-- Cyclic rotation of `Multiplicative (ZMod n)` preserves adjacency in `SimpleGraph.cycleGraph n`.
-/
scoped instance instIsIsometricActionCycleGraph (n : ℕ) [NeZero n] :
    (SimpleGraph.cycleGraph n).IsIsometricAction (Multiplicative (ZMod n)) where
  adj_smul_iff g {u v} := by
    rw [← SimpleGraph.graphPower_one (SimpleGraph.cycleGraph n)]
    exact SimpleGraph.adj_smul (Γ := (SimpleGraph.cycleGraph n).graphPower 1) g u v

/-- Canonical specialization: for `[NeZero n]`, the $k$-independent sets of the edgeless graph on
`Fin n` under cyclic rotation by `Multiplicative (ZMod n)` exhibit the cyclic sieving phenomenon
with respect to `QAnalogue.polyQBinom ℂ n k`. -/
theorem exhibitsCSP_fin_bot (n : ℕ) [NeZero n] (k : ℕ) :
    ExhibitsCSP ↥((⊥ : SimpleGraph (Fin n)).indepSetSet k) (Multiplicative (ZMod n))
      (QAnalogue.polyQBinom ℂ n k) := by
  simpa [Fintype.card_fin] using
    exhibitsCSP_bot_of_isCancelSMul (V := Fin n) (Multiplicative (ZMod n)) k

end Papers.arxiv_2605_03083
