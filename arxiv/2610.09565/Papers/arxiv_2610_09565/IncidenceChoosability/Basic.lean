module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Biadjacency
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Multigraph Incidence Choosability: Definitions and Basic Machinery

This module defines incidences of multigraphs `Graph α β`, the incidence adjacency relation
`IncidenceAdj` and simple incidence graph `incidenceGraph`, incidence list colorings
`IsIncidenceListColoring`, incidence `k`-choosability `IsIncidenceChoosable`, and the extended
and natural-number incidence choice numbers `incidenceChoiceNumberENat` and
`incidenceChoiceNumber`.

It also provides universe-polymorphic list elimination on multigraphs with finitely many
incidences (`IsIncidenceChoosable.exists_isIncidenceListColoring`) together with internal greedy
partial-coloring and incidence-graph degree bounds used to prove Kang--Park's theorem.

## Main declarations

* `Papers.arxiv_2610_09565.Incidence`: incidence pair `(v, e)` with `H.Inc e v`.
* `Papers.arxiv_2610_09565.IncidenceAdj`, `Papers.arxiv_2610_09565.incidenceGraph`: adjacency
  on `Incidence H` and the resulting `SimpleGraph (Incidence H)`.
* `Papers.arxiv_2610_09565.IsIncidenceListColoring`,
  `Papers.arxiv_2610_09565.IsIncidenceChoosable`,
  `Papers.arxiv_2610_09565.IsIncidenceChoosable.exists_isIncidenceListColoring`: incidence list
  colorings, `k`-choosability, and list-type elimination.
* `Papers.arxiv_2610_09565.incidenceChoiceNumberENat`,
  `Papers.arxiv_2610_09565.incidenceChoiceNumber`: `ℕ∞`- and `ℕ`-valued incidence choice
  numbers `\mathrm{ch}_i(H)`.

## Source correspondence

Source file: `sections/cubic.tex` (lines 186--210):

* Lines 186--190: `Incidence`, `IncidenceAdj`, `incidenceGraph`.
* Lines 190--210: `IsIncidenceListColoring`, `IsIncidenceChoosable`,
  `incidenceChoiceNumberENat`, `incidenceChoiceNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_09565

open Set
open scoped Graph

/-! ### Multigraph Incidences and the Incidence Graph -/

section Incidence

variable {α β : Type*} {H : Graph α β}

/-- An incidence of a multigraph `H` is a pair `(vertex, edge)` such that `H.Inc edge vertex`. -/
@[ext]
structure Incidence (H : Graph α β) where
  /-- The vertex of the incidence. -/
  vertex : α
  /-- The edge identity of the incidence. -/
  edge : β
  /-- Proof that `edge` is incident to `vertex` in `H`. -/
  inc : H.Inc edge vertex

/-- The vertex of an incidence belongs to `V(H)`. -/
theorem Incidence.vertex_mem (p : Incidence H) : p.vertex ∈ V(H) :=
  p.inc.vertex_mem

/-- The edge of an incidence belongs to `E(H)`. -/
theorem Incidence.edge_mem (p : Incidence H) : p.edge ∈ E(H) :=
  p.inc.edge_mem

/-- On a loopless multigraph, every incidence determines a nonloop edge at its vertex. -/
theorem Incidence.isNonloopAt [H.Loopless] (p : Incidence H) : H.IsNonloopAt p.edge p.vertex :=
  p.inc.isNonloopAt

/-- The opposite endpoint of the edge of an incidence `p`. -/
@[expose]
noncomputable def Incidence.other (p : Incidence H) : α :=
  p.inc.other

/-- Unfolding characterization of `Incidence.other`. -/
theorem Incidence.other_def (p : Incidence H) : p.other = p.inc.other := rfl

/-- The edge of `p` links `p.vertex` and `p.other`. -/
theorem Incidence.isLink_other (p : Incidence H) : H.IsLink p.edge p.vertex p.other :=
  p.inc.isLink_other

/-- On a loopless multigraph, the two endpoints of `p.edge` are distinct. -/
theorem Incidence.ne_other [H.Loopless] (p : Incidence H) : p.vertex ≠ p.other :=
  p.isLink_other.ne

/-- A multigraph with finitely many actual edges has finitely many incidences. -/
instance instFiniteIncidence [Finite E(H)] : Finite (Incidence H) := by
  classical
  let fstEnd : E(H) → α := fun e ↦ (H.exists_isLink_of_mem_edgeSet e.2).choose
  let sndEnd : E(H) → α := fun e ↦ (H.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose
  have hlink : ∀ e : E(H), H.IsLink e.1 (fstEnd e) (sndEnd e) := fun e ↦
    (H.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
  let f : Incidence H → E(H) × Bool := fun p ↦
    (⟨p.edge, p.edge_mem⟩, decide (p.vertex = fstEnd ⟨p.edge, p.edge_mem⟩))
  refine Finite.of_injective f ?_
  intro p q hpq
  simp only [f, Prod.mk.injEq] at hpq
  obtain ⟨he, hdec⟩ := hpq
  have he' : p.edge = q.edge := congrArg Subtype.val he
  let e : E(H) := ⟨p.edge, p.edge_mem⟩
  have hpe : (⟨p.edge, p.edge_mem⟩ : E(H)) = e := rfl
  have hqe : (⟨q.edge, q.edge_mem⟩ : E(H)) = e := Subtype.ext he'.symm
  rw [hpe, hqe] at hdec
  have hp_or := p.inc.eq_or_eq_of_isLink (hlink e)
  have hlink_p : H.IsLink p.edge (fstEnd e) (sndEnd e) := hlink e
  have hq_or := q.inc.eq_or_eq_of_isLink (he' ▸ hlink_p)
  ext1
  · by_cases hp1 : p.vertex = fstEnd e
    · have hq1 : q.vertex = fstEnd e := by simpa [hp1] using hdec.symm
      exact hp1.trans hq1.symm
    · have hq1 : q.vertex ≠ fstEnd e := by simpa [hp1] using hdec.symm
      exact (hp_or.resolve_left hp1).trans (hq_or.resolve_left hq1).symm
  · exact he'

/-- Two incidences `(u, e)` and `(v, f)` of `H` are adjacent if they are distinct and either
`u = v`, `e = f`, `e` links `u` and `v`, or `f` links `u` and `v`. -/
@[expose]
def IncidenceAdj (H : Graph α β) (p q : Incidence H) : Prop :=
  p ≠ q ∧ (p.vertex = q.vertex ∨ p.edge = q.edge ∨
    H.IsLink p.edge p.vertex q.vertex ∨ H.IsLink q.edge p.vertex q.vertex)

/-- Unfolding characterization of `IncidenceAdj`. -/
theorem incidenceAdj_def (H : Graph α β) (p q : Incidence H) :
    IncidenceAdj H p q ↔ p ≠ q ∧ (p.vertex = q.vertex ∨ p.edge = q.edge ∨
      H.IsLink p.edge p.vertex q.vertex ∨ H.IsLink q.edge p.vertex q.vertex) :=
  Iff.rfl

/-- Adjacent incidences are distinct. -/
theorem IncidenceAdj.ne {p q : Incidence H} (h : IncidenceAdj H p q) : p ≠ q :=
  h.1

/-- Incidence adjacency is symmetric. -/
@[symm]
theorem IncidenceAdj.symm {p q : Incidence H} (h : IncidenceAdj H p q) : IncidenceAdj H q p := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with hv | he | hpe | hqe
  · exact Or.inl hv.symm
  · exact Or.inr (Or.inl he.symm)
  · exact Or.inr (Or.inr (Or.inr hpe.symm))
  · exact Or.inr (Or.inr (Or.inl hqe.symm))

/-- Commutativity of `IncidenceAdj`. -/
theorem incidenceAdj_comm (H : Graph α β) (p q : Incidence H) :
    IncidenceAdj H p q ↔ IncidenceAdj H q p :=
  ⟨IncidenceAdj.symm, IncidenceAdj.symm⟩

/-- The simple incidence graph of a multigraph `H`, with vertex type `Incidence H` and
adjacency `IncidenceAdj H`. -/
@[expose]
def incidenceGraph (H : Graph α β) : SimpleGraph (Incidence H) where
  Adj := IncidenceAdj H
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Characterization of adjacency in `incidenceGraph H`. -/
@[simp, grind =]
theorem incidenceGraph_adj (H : Graph α β) (p q : Incidence H) :
    (incidenceGraph H).Adj p q ↔ IncidenceAdj H p q :=
  Iff.rfl

end Incidence

/-! ### Incidence List Colorings, Choosability, and Choice Number -/

section Choosability

variable {α β γ : Type*} {H : Graph α β}

/-- An incidence `L`-coloring of `H` assigns to each incidence `p` a color `φ p ∈ L p` such that
adjacent incidences receive distinct colors. -/
@[expose]
def IsIncidenceListColoring (H : Graph α β) (L : Incidence H → Set γ)
    (φ : Incidence H → γ) : Prop :=
  (∀ p : Incidence H, φ p ∈ L p) ∧ ∀ ⦃p q : Incidence H⦄, IncidenceAdj H p q → φ p ≠ φ q

/-- Unfolding characterization of `IsIncidenceListColoring`. -/
theorem isIncidenceListColoring_def (H : Graph α β) (L : Incidence H → Set γ)
    (φ : Incidence H → γ) :
    IsIncidenceListColoring H L φ ↔
      (∀ p : Incidence H, φ p ∈ L p) ∧
        ∀ ⦃p q : Incidence H⦄, IncidenceAdj H p q → φ p ≠ φ q :=
  Iff.rfl

/-- An incidence `L`-coloring takes values inside `L`. -/
theorem IsIncidenceListColoring.mem {L : Incidence H → Set γ} {φ : Incidence H → γ}
    (hφ : IsIncidenceListColoring H L φ) (p : Incidence H) : φ p ∈ L p :=
  hφ.1 p

/-- An incidence `L`-coloring assigns distinct colors to adjacent incidences. -/
theorem IsIncidenceListColoring.ne_of_adj {L : Incidence H → Set γ} {φ : Incidence H → γ}
    (hφ : IsIncidenceListColoring H L φ) {p q : Incidence H} (hpq : IncidenceAdj H p q) :
    φ p ≠ φ q :=
  hφ.2 hpq

/-- A multigraph `H` is incidence `k`-choosable if every list assignment
`L : Incidence H → Finset ℕ` with lists of size at least `k` admits a proper `L`-coloring. -/
@[expose]
def IsIncidenceChoosable (H : Graph α β) (k : ℕ) : Prop :=
  ∀ L : Incidence H → Finset ℕ, (∀ p, k ≤ (L p).card) →
    ∃ φ : Incidence H → ℕ, (∀ p, φ p ∈ L p) ∧ ∀ ⦃p q⦄, IncidenceAdj H p q → φ p ≠ φ q

/-- Unfolding characterization of `IsIncidenceChoosable`. -/
theorem isIncidenceChoosable_def (H : Graph α β) (k : ℕ) :
    IsIncidenceChoosable H k ↔
      ∀ L : Incidence H → Finset ℕ, (∀ p, k ≤ (L p).card) →
        ∃ φ : Incidence H → ℕ, (∀ p, φ p ∈ L p) ∧ ∀ ⦃p q⦄, IncidenceAdj H p q → φ p ≠ φ q :=
  Iff.rfl

/-- Equivalence between `IsIncidenceChoosable` and `IsIncidenceListColoring` for `Finset ℕ`
assignments. -/
theorem isIncidenceChoosable_iff_isIncidenceListColoring (H : Graph α β) (k : ℕ) :
    IsIncidenceChoosable H k ↔
      ∀ L : Incidence H → Finset ℕ, (∀ p, k ≤ (L p).card) →
        ∃ φ : Incidence H → ℕ, IsIncidenceListColoring H (fun p ↦ (L p : Set ℕ)) φ :=
  Iff.rfl

/-- Monotonicity of incidence choosability in `k`: every `k`-choosable multigraph is `m`-choosable
for `k ≤ m`. -/
theorem IsIncidenceChoosable.mono {k m : ℕ} (hkm : k ≤ m) (hk : IsIncidenceChoosable H k) :
    IsIncidenceChoosable H m :=
  fun L hL ↦ hk L fun p ↦ hkm.trans (hL p)

private theorem exists_finset_subset_card_eq {s : Set γ} {k : ℕ} (hk : (k : ℕ∞) ≤ s.encard) :
    ∃ t : Finset γ, (t : Set γ) ⊆ s ∧ t.card = k := by
  classical
  rcases s.finite_or_infinite with hfin | hinf
  · have hkn : k ≤ s.ncard := by rwa [← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq]
    obtain ⟨u, hus, huc⟩ := Set.exists_subset_card_eq hkn
    have hufin : u.Finite := hfin.subset hus
    refine ⟨hufin.toFinset, by simpa using hus, ?_⟩
    rw [← Set.ncard_coe_finset, hufin.coe_toFinset, huc]
  · obtain ⟨u, hus, hufin, huc⟩ := hinf.exists_subset_ncard_eq k
    refine ⟨hufin.toFinset, by simpa using hus, ?_⟩
    rw [← Set.ncard_coe_finset, hufin.coe_toFinset, huc]

/-- Universe-polymorphic list elimination: on a multigraph with finitely many incidences,
`IsIncidenceChoosable H k` yields a proper `L`-coloring for every list assignment `L` taking sets
of extended cardinality at least `k` in an arbitrary color type `γ`. -/
theorem IsIncidenceChoosable.exists_isIncidenceListColoring [Finite (Incidence H)] {k : ℕ}
    (hcho : IsIncidenceChoosable H k) (L : Incidence H → Set γ)
    (hL : ∀ p : Incidence H, (k : ℕ∞) ≤ (L p).encard) :
    ∃ φ : Incidence H → γ, IsIncidenceListColoring H L φ := by
  classical
  cases nonempty_fintype (Incidence H)
  have hsub : ∀ p : Incidence H, ∃ t : Finset γ, (t : Set γ) ⊆ L p ∧ t.card = k :=
    fun p ↦ exists_finset_subset_card_eq (hL p)
  let F : Incidence H → Finset γ := fun p ↦ (hsub p).choose
  have hFL : ∀ p, (F p : Set γ) ⊆ L p := fun p ↦ (hsub p).choose_spec.1
  have hFc : ∀ p, (F p).card = k := fun p ↦ (hsub p).choose_spec.2
  let U : Finset γ := Finset.univ.biUnion F
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let encode : γ → ℕ := fun c ↦ if hc : c ∈ U then (e ⟨c, hc⟩ : ℕ) else 0
  have henc_inj : ∀ ⦃a b : γ⦄, a ∈ U → b ∈ U → encode a = encode b → a = b := by
    intro a b ha hb hab
    have hab' : (if hc : a ∈ U then (e ⟨a, hc⟩ : ℕ) else 0) =
        (if hc : b ∈ U then (e ⟨b, hc⟩ : ℕ) else 0) := hab
    simp only [ha, hb, ↓reduceDIte] at hab'
    exact congrArg Subtype.val (e.injective (Fin.ext hab'))
  let Lnat : Incidence H → Finset ℕ := fun p ↦ (F p).image encode
  have hLnat : ∀ p, k ≤ (Lnat p).card := by
    intro p
    rw [← hFc p, Finset.card_image_iff.mpr]
    intro a ha b hb hab
    exact henc_inj (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, ha⟩)
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hb⟩) hab
  obtain ⟨φnat, hφnat_mem, hφnat_adj⟩ := hcho Lnat hLnat
  have hpick : ∀ p, ∃ c ∈ F p, encode c = φnat p := fun p ↦ Finset.mem_image.mp (hφnat_mem p)
  let φ : Incidence H → γ := fun p ↦ (hpick p).choose
  refine ⟨φ, fun p ↦ hFL p (hpick p).choose_spec.1, fun p q hpq hEq ↦ ?_⟩
  have h1 : encode (φ p) = φnat p := (hpick p).choose_spec.2
  have h2 : encode (φ q) = φnat q := (hpick q).choose_spec.2
  exact hφnat_adj hpq (h1.symm.trans ((congrArg encode hEq).trans h2))

/-- On a multigraph with finitely many incidences, `IsIncidenceChoosable H k` is equivalent to
list colorability for all `Set ℕ`-valued list assignments with `(k : ℕ∞) ≤ (L p).encard`. -/
theorem isIncidenceChoosable_iff_forall_set_nat [Finite (Incidence H)] (k : ℕ) :
    IsIncidenceChoosable H k ↔
      ∀ L : Incidence H → Set ℕ, (∀ p : Incidence H, (k : ℕ∞) ≤ (L p).encard) →
        ∃ φ : Incidence H → ℕ, IsIncidenceListColoring H L φ := by
  refine ⟨fun h L hL ↦ h.exists_isIncidenceListColoring L hL, fun h L hL ↦ ?_⟩
  have hL' : ∀ p : Incidence H, (k : ℕ∞) ≤ ((L p : Set ℕ)).encard := fun p ↦ by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (hL p)
  obtain ⟨φ, hφ⟩ := h (fun p ↦ (L p : Set ℕ)) hL'
  exact ⟨φ, fun p ↦ hφ.1 p, hφ.2⟩

/-- The extended (`ℕ∞`-valued) incidence choice number of `H`, defined as the infimum of all
`k : ℕ` for which `H` is incidence `k`-choosable. -/
@[expose]
noncomputable def incidenceChoiceNumberENat (H : Graph α β) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (IsIncidenceChoosable H), (k : ℕ∞)

/-- The natural-number incidence choice number `\mathrm{ch}_i(H)` of `H`. -/
@[expose]
noncomputable def incidenceChoiceNumber (H : Graph α β) : ℕ :=
  (incidenceChoiceNumberENat H).toNat

/-- Unfolding characterization of `incidenceChoiceNumberENat`. -/
theorem incidenceChoiceNumberENat_def (H : Graph α β) :
    incidenceChoiceNumberENat H = ⨅ k ∈ Set.ofPred (IsIncidenceChoosable H), (k : ℕ∞) :=
  rfl

/-- Unfolding characterization of `incidenceChoiceNumber`. -/
theorem incidenceChoiceNumber_def (H : Graph α β) :
    incidenceChoiceNumber H = (incidenceChoiceNumberENat H).toNat :=
  rfl

/-- If `H` is incidence `k`-choosable, then `incidenceChoiceNumberENat H ≤ k`. -/
theorem IsIncidenceChoosable.incidenceChoiceNumberENat_le {k : ℕ}
    (hk : IsIncidenceChoosable H k) : incidenceChoiceNumberENat H ≤ k :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) (Set.mem_ofPred_eq.mpr hk)

/-- If `H` is incidence `k`-choosable, then `incidenceChoiceNumber H ≤ k`. -/
theorem IsIncidenceChoosable.incidenceChoiceNumber_le {k : ℕ}
    (hk : IsIncidenceChoosable H k) : incidenceChoiceNumber H ≤ k :=
  ENat.toNat_le_of_le_natCast hk.incidenceChoiceNumberENat_le

/-- Lower bound characterization of `incidenceChoiceNumberENat`. -/
theorem le_incidenceChoiceNumberENat_iff (n : ℕ) :
    (n : ℕ∞) ≤ incidenceChoiceNumberENat H ↔ ∀ k, IsIncidenceChoosable H k → n ≤ k := by
  simp [incidenceChoiceNumberENat]

/-- Finiteness characterization of `incidenceChoiceNumberENat`. -/
theorem incidenceChoiceNumberENat_ne_top_iff_exists :
    incidenceChoiceNumberENat H ≠ ⊤ ↔ ∃ k, IsIncidenceChoosable H k := by
  simp [incidenceChoiceNumberENat]

/-- When `H` is incidence `k`-choosable for some `k`, `incidenceChoiceNumberENat H` equals the
cast of `sInf {k | IsIncidenceChoosable H k}`. -/
theorem IsIncidenceChoosable.incidenceChoiceNumberENat_eq_sInf {k : ℕ}
    (hk : IsIncidenceChoosable H k) :
    incidenceChoiceNumberENat H = (sInf {m : ℕ | IsIncidenceChoosable H m} : ℕ) := by
  rw [ENat.natCast_sInf ⟨k, hk⟩, incidenceChoiceNumberENat]

/-- Upper bound equivalence for `incidenceChoiceNumberENat`. -/
theorem incidenceChoiceNumberENat_le_iff {k : ℕ} :
    incidenceChoiceNumberENat H ≤ k ↔ IsIncidenceChoosable H k := by
  refine ⟨fun h ↦ ?_, IsIncidenceChoosable.incidenceChoiceNumberENat_le⟩
  have hne : incidenceChoiceNumberENat H ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ := incidenceChoiceNumberENat_ne_top_iff_exists.mp hne
  rw [hm.incidenceChoiceNumberENat_eq_sInf, Nat.cast_le] at h
  have hmin := Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | IsIncidenceChoosable H n}.Nonempty)
  rw [Set.mem_ofPred_eq] at hmin
  exact hmin.mono h

/-- Exact characterization of `incidenceChoiceNumberENat H = k + 1`. -/
theorem incidenceChoiceNumberENat_eq_succ_iff {k : ℕ} :
    incidenceChoiceNumberENat H = k + 1 ↔
      IsIncidenceChoosable H (k + 1) ∧ ¬ IsIncidenceChoosable H k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    incidenceChoiceNumberENat_le_iff, ← Nat.cast_add_one, incidenceChoiceNumberENat_le_iff]

end Choosability

/-! ### Internal List-Coloring and Degree Helpers -/

namespace Internal

/-- Partial proper `L`-coloring of a `SimpleGraph I` restricted to a vertex finset `S`. -/
@[expose]
def IsPartialColoring {I : Type*} (G : SimpleGraph I)
    (L : I → Finset ℕ) (S : Finset I) (φ : I → ℕ) : Prop :=
  (∀ x ∈ S, φ x ∈ L x) ∧ ∀ ⦃x y : I⦄, x ∈ S → y ∈ S → G.Adj x y → φ x ≠ φ y

lemma card_sdiff_ge {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card - t.card ≤ (s \ t).card := by
  have := Finset.card_le_card_sdiff_add_card (s := s) (t := t); omega

private lemma exists_mem_sdiff_of_card_lt {s t : Finset ℕ} (h : t.card < s.card) :
    ∃ x ∈ s, x ∉ t := by
  have := card_sdiff_ge s t
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (s \ t).card)
  exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩

lemma exists_mem_sdiff_singleton (s : Finset ℕ) (h : 1 < s.card) (a : ℕ) :
    ∃ x ∈ s, x ≠ a := by
  obtain ⟨x, hx, hxa⟩ := exists_mem_sdiff_of_card_lt (t := {a}) (by simpa using h)
  exact ⟨x, hx, by simpa using hxa⟩

lemma exists_mem_sdiff_pair (s : Finset ℕ) (h : 2 < s.card) (a b : ℕ) :
    ∃ x ∈ s, x ≠ a ∧ x ≠ b := by
  have ht : ({a, b} : Finset ℕ).card < s.card := lt_of_le_of_lt Finset.card_le_two h
  obtain ⟨x, hx, hxt⟩ := exists_mem_sdiff_of_card_lt ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxt
  exact ⟨x, hx, hxt.1, hxt.2⟩

lemma exists_mem_sdiff_triple (s : Finset ℕ) (h : 3 < s.card) (a b c : ℕ) :
    ∃ x ∈ s, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  have h3 : ({a, b, c} : Finset ℕ).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  obtain ⟨x, hx, hxt⟩ := exists_mem_sdiff_of_card_lt (lt_of_le_of_lt h3 h)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxt
  exact ⟨x, hx, hxt.1, hxt.2.1, hxt.2.2⟩

lemma exists_mem_sdiff_quad (s : Finset ℕ) (h : 4 < s.card) (a b c d : ℕ) :
    ∃ x ∈ s, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  have h3 : ({b, c, d} : Finset ℕ).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have h4 : ({a, b, c, d} : Finset ℕ).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h3 1)
  obtain ⟨x, hx, hxt⟩ := exists_mem_sdiff_of_card_lt (lt_of_le_of_lt h4 h)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxt
  exact ⟨x, hx, hxt.1, hxt.2.1, hxt.2.2.1, hxt.2.2.2⟩

lemma greedy_four_avoid {A B C D : Finset ℕ} (x : ℕ)
    (hA : 1 < A.card) (hB : 2 < B.card) (hC : 3 < C.card) (hD : 4 < D.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, [x, a, b, c, d].Nodup := by
  obtain ⟨a, ha, _⟩ := exists_mem_sdiff_singleton A hA x
  obtain ⟨b, hb, _, _⟩ := exists_mem_sdiff_pair B hB x a
  obtain ⟨c, hc, _, _, _⟩ := exists_mem_sdiff_triple C hC x a b
  obtain ⟨d, hd, _, _, _, _⟩ := exists_mem_sdiff_quad D hD x a b c
  refine ⟨a, ha, b, hb, c, hc, d, hd, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]; tauto

private lemma exists_extend_partial_of_lt {I : Type*} [DecidableEq I] {G : SimpleGraph I}
    [Fintype I] [DecidableRel G.Adj] {L : I → Finset ℕ} {S : Finset I} {φ : I → ℕ}
    (hφ : IsPartialColoring G L S φ) (z : I) (hz : z ∉ S)
    (hlt : (G.neighborFinset z ∩ S).card < (L z).card) :
    ∃ ψ : I → ℕ, IsPartialColoring G L (insert z S) ψ ∧ ∀ x ∈ S, ψ x = φ x := by
  classical
  let used : Finset ℕ := (G.neighborFinset z ∩ S).image φ
  obtain ⟨c, hcL, hcU⟩ := exists_mem_sdiff_of_card_lt ((Finset.card_image_le).trans_lt hlt)
  refine ⟨Function.update φ z c, ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxz | hxS
    · simpa [hxz] using hcL
    · have hne : x ≠ z := fun h ↦ hz (h ▸ hxS)
      simpa [hne] using hφ.1 x hxS
  · intro x y hx hy hadj
    rcases Finset.mem_insert.mp hx with hxz | hxS <;>
      rcases Finset.mem_insert.mp hy with hyz | hyS
    · exact absurd (hxz ▸ hyz ▸ hadj) G.irrefl
    · have hne : y ≠ z := fun h ↦ hz (h ▸ hyS)
      rw [hxz, Function.update_self, Function.update_of_ne hne]
      exact fun hceq ↦ hcU (Finset.mem_image.mpr
        ⟨y, Finset.mem_inter.mpr ⟨by simpa using (hxz ▸ hadj), hyS⟩, hceq.symm⟩)
    · have hne : x ≠ z := fun h ↦ hz (h ▸ hxS)
      rw [hyz, Function.update_of_ne hne, Function.update_self]
      exact fun hceq ↦ hcU (Finset.mem_image.mpr
        ⟨x, Finset.mem_inter.mpr ⟨by simpa using (hyz ▸ hadj).symm, hxS⟩, hceq⟩)
    · have hxn : x ≠ z := fun h ↦ hz (h ▸ hxS)
      have hyn : y ≠ z := fun h ↦ hz (h ▸ hyS)
      rw [Function.update_of_ne hxn, Function.update_of_ne hyn]
      exact hφ.2 hxS hyS hadj
  · have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
    rw [Function.update_of_ne hxz]

lemma card_neighborFinset_inter_le_sub {I : Type*} [DecidableEq I] {G : SimpleGraph I}
    [Fintype I] [DecidableRel G.Adj] (z : I) {S U : Finset I}
    (hUG : U ⊆ G.neighborFinset z) (hdisj : Disjoint U S) :
    (G.neighborFinset z ∩ S).card ≤ G.degree z - U.card := by
  have hcardU := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨hUG, hdisj⟩)
  have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset z) S
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hsplit
  omega

lemma exists_extend_partial_of_avoiding {I : Type*} [DecidableEq I] {G : SimpleGraph I}
    [Fintype I] [DecidableRel G.Adj] {L : I → Finset ℕ} {S U : Finset I} {φ : I → ℕ}
    (hφ : IsPartialColoring G L S φ) (z : I) (hz : z ∉ S)
    (hUG : U ⊆ G.neighborFinset z) (hdisj : Disjoint U S)
    (hlt : G.degree z - U.card < (L z).card) :
    ∃ ψ : I → ℕ, IsPartialColoring G L (insert z S) ψ ∧ ∀ x ∈ S, ψ x = φ x :=
  exists_extend_partial_of_lt hφ z hz ((card_neighborFinset_inter_le_sub z hUG hdisj).trans_lt hlt)

private lemma exists_extend_partial_of_deg_le_five {I : Type*} [DecidableEq I]
    {G : SimpleGraph I} [Fintype I] [DecidableRel G.Adj] {L : I → Finset ℕ} {S : Finset I}
    {φ : I → ℕ} (hφ : IsPartialColoring G L S φ) (z : I) (hz : z ∉ S)
    (hdeg : G.degree z ≤ 5) (hL : 6 ≤ (L z).card) :
    ∃ ψ : I → ℕ, IsPartialColoring G L (insert z S) ψ ∧ ∀ x ∈ S, ψ x = φ x := by
  refine exists_extend_partial_of_lt hφ z hz ?_
  have hle := Finset.card_le_card (@Finset.inter_subset_left _ _ (G.neighborFinset z) S)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

lemma extend_partial_all_of_deg_le_five {I : Type*} [DecidableEq I] {G : SimpleGraph I}
    [Fintype I] [DecidableRel G.Adj] {L : I → Finset ℕ} (S₀ : Finset I)
    (hL : ∀ z, 6 ≤ (L z).card) (hdeg5 : ∀ z ∉ S₀, G.degree z ≤ 5) :
    ∀ k : ℕ, ∀ S : Finset I, ∀ φ : I → ℕ, S₀ ⊆ S → (Finset.univ \ S).card = k →
      IsPartialColoring G L S φ → ∃ ψ : I → ℕ, IsPartialColoring G L Finset.univ ψ := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S φ hS₀ hk hφ
    by_cases hk0 : k = 0
    · subst hk0
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact ⟨φ, fun x _ ↦ hφ.1 x (hk (Finset.mem_univ x)),
        fun x y _ _ hadj ↦ hφ.2 (hk (Finset.mem_univ x)) (hk (Finset.mem_univ y)) hadj⟩
    · have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hne
      rw [Finset.mem_sdiff] at hz
      have hz₀ : z ∉ S₀ := fun h ↦ hz.2 (hS₀ h)
      obtain ⟨φ', hφ', _⟩ := exists_extend_partial_of_deg_le_five hφ z hz.2 (hdeg5 z hz₀) (hL z)
      have hcard' : (Finset.univ \ insert z S).card < k := by
        have heq : Finset.univ \ insert z S = (Finset.univ \ S) \ {z} := by
          ext r; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto
        rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          (Finset.mem_sdiff.mpr hz)), Finset.card_singleton, hk]
        omega
      exact ih _ hcard' (insert z S) φ' (hS₀.trans (Finset.subset_insert z S)) rfl hφ'

lemma exists_extend_partial_avoiding {I : Type*} [DecidableEq I] {G : SimpleGraph I}
    [Fintype I] [DecidableRel G.Adj] {L : I → Finset ℕ} {S P : Finset I} {φ : I → ℕ}
    (hφ : IsPartialColoring G L S φ) (z : I) (hz : z ∉ S)
    (hlt : ((G.neighborFinset z ∩ S) \ P).card < (L z \ P.image φ).card) :
    ∃ ψ : I → ℕ, IsPartialColoring G L (insert z S) ψ ∧ ∀ x ∈ S, ψ x = φ x := by
  classical
  let bad : Finset ℕ := ((G.neighborFinset z ∩ S) \ P).image φ
  obtain ⟨c, hc1, hc2⟩ := exists_mem_sdiff_of_card_lt ((Finset.card_image_le).trans_lt hlt)
  rw [Finset.mem_sdiff] at hc1
  refine ⟨Function.update φ z c, ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxz | hxS
    · simpa [hxz] using hc1.1
    · have hne : x ≠ z := fun h ↦ hz (h ▸ hxS)
      simpa [hne] using hφ.1 x hxS
  · intro x y hx hy hadj
    rcases Finset.mem_insert.mp hx with hxz | hxS <;>
      rcases Finset.mem_insert.mp hy with hyz | hyS
    · exact absurd (hxz ▸ hyz ▸ hadj) G.irrefl
    · have hne : y ≠ z := fun h ↦ hz (h ▸ hyS)
      rw [hxz, Function.update_self, Function.update_of_ne hne]
      intro hceq
      by_cases hyP : y ∈ P
      · exact hc1.2 (Finset.mem_image.mpr ⟨y, hyP, hceq.symm⟩)
      · exact hc2 (Finset.mem_image.mpr
          ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨by simpa using (hxz ▸ hadj), hyS⟩, hyP⟩,
            hceq.symm⟩)
    · have hne : x ≠ z := fun h ↦ hz (h ▸ hxS)
      rw [hyz, Function.update_of_ne hne, Function.update_self]
      intro hceq
      by_cases hxP : x ∈ P
      · exact hc1.2 (Finset.mem_image.mpr ⟨x, hxP, hceq⟩)
      · exact hc2 (Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
            ⟨by simpa using (hyz ▸ hadj).symm, hxS⟩, hxP⟩, hceq⟩)
    · have hxn : x ≠ z := fun h ↦ hz (h ▸ hxS)
      have hyn : y ≠ z := fun h ↦ hz (h ▸ hyS)
      rw [Function.update_of_ne hxn, Function.update_of_ne hyn]
      exact hφ.2 hxS hyS hadj
  · have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
    rw [Function.update_of_ne hxz]

lemma deleteEdges_degree_le {α β : Type*} (H : Graph α β) [H.Loopless] [Finite E(H)]
    (F : Set β) (v : α) : (H.deleteEdges F).degree v ≤ H.degree v := by
  have hloop : (H.deleteEdges F).Loopless := Graph.Loopless.anti Graph.deleteEdges_le
  rw [(H.deleteEdges F).degree_eq_incidenceCount, Graph.incidenceCount_deleteEdges,
    H.degree_eq_incidenceCount, Graph.incidenceCount_def]
  exact Set.ncard_le_ncard Set.sdiff_subset (H.finite_incidenceSet v)

lemma partialColoring_of_deleteEdges {α β : Type*} {H : Graph α β}
    (F : Set β) (L : Incidence H → Finset ℕ) (S₀ : Finset (Incidence H))
    (hS₀ : ∀ p : Incidence H, p ∈ S₀ ↔ p.edge ∉ F)
    (hIH : IsIncidenceChoosable (H.deleteEdges F) 6)
    (hL : ∀ p : Incidence H, 6 ≤ (L p).card) :
    ∃ φ : Incidence H → ℕ, IsPartialColoring (incidenceGraph H) L S₀ φ := by
  classical
  let lift : Incidence (H.deleteEdges F) → Incidence H := fun p ↦
    ⟨p.vertex, p.edge, (Graph.deleteEdges_inc.mp p.inc).1⟩
  obtain ⟨φ', hφ'_mem, hφ'_adj⟩ := hIH (fun p ↦ L (lift p)) (fun p ↦ hL (lift p))
  let φ : Incidence H → ℕ := fun p ↦
    if h : p.edge ∈ F then 0
    else φ' ⟨p.vertex, p.edge, Graph.deleteEdges_inc.mpr ⟨p.inc, h⟩⟩
  refine ⟨φ, fun x hx ↦ ?_, fun x y hx hy hadj ↦ ?_⟩
  · have hxn : x.edge ∉ F := (hS₀ x).mp hx
    simp only [φ, hxn, ↓reduceDIte]
    exact hφ'_mem ⟨x.vertex, x.edge, Graph.deleteEdges_inc.mpr ⟨x.inc, hxn⟩⟩
  · have hxn : x.edge ∉ F := (hS₀ x).mp hx
    have hyn : y.edge ∉ F := (hS₀ y).mp hy
    simp only [φ, hxn, hyn, ↓reduceDIte]
    apply hφ'_adj
    rw [incidenceGraph_adj, incidenceAdj_def] at hadj
    refine ⟨fun heq ↦ hadj.1 (Incidence.ext
      (congrArg (Incidence.vertex (H := H.deleteEdges F)) heq)
      (congrArg (Incidence.edge (H := H.deleteEdges F)) heq)), ?_⟩
    rcases hadj.2 with hv | he | hlink1 | hlink2
    · exact Or.inl hv
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl (by simp [Graph.deleteEdges_isLink, hlink1, hxn])))
    · exact Or.inr (Or.inr (Or.inr (by simp [Graph.deleteEdges_isLink, hlink2, hyn])))

lemma degree_incidenceGraph_le {α β : Type*} {H : Graph α β} (p : Incidence H) [H.Loopless]
    [Finite E(H)] [Fintype (Incidence H)] [DecidableRel (incidenceGraph H).Adj] :
    (incidenceGraph H).degree p ≤
      2 * H.degree p.vertex + H.degree p.other - 1 - H.edgeMultiplicity p.vertex p.other := by
  classical
  let u := p.vertex; let e := p.edge; let v := p.other
  have huv : H.IsLink e u v := p.isLink_other
  let A₁ := Finset.univ.filter (fun q : Incidence H ↦ q.vertex = u ∧ q.edge ≠ e)
  let A₂ := Finset.univ.filter (fun q : Incidence H ↦ q.vertex = v)
  let A₃ := Finset.univ.filter (fun q : Incidence H ↦ q.vertex ≠ u ∧ q.vertex ≠ v ∧ H.Inc q.edge u)
  have hcov : (incidenceGraph H).neighborFinset p ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro q hq
    rw [SimpleGraph.mem_neighborFinset, incidenceGraph_adj, incidenceAdj_def] at hq
    rcases hq with ⟨hpq, hqu | hqe | hlink_p | hlink_q⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hqu.symm, fun heq ↦ hpq (Incidence.ext hqu heq.symm)⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (q.inc.eq_or_eq_of_isLink (hqe ▸ huv)).resolve_left
          (fun hqu ↦ hpq (Incidence.ext hqu.symm hqe))⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (huv.right_unique hlink_p).symm⟩))
    · by_cases hqu : q.vertex = u
      · exact absurd (hqu ▸ hlink_q : H.IsLoopAt q.edge q.vertex) (H.not_isLoopAt q.edge q.vertex)
      · by_cases hqv : q.vertex = v
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hqu, hqv, hlink_q.inc_left⟩)
  have hA₁ : A₁.card ≤ H.degree u - 1 := by
    have hfin : (H.incidenceSet u \ {e}).Finite := (H.finite_incidenceSet u).sdiff
    have hcard : A₁.card ≤ hfin.toFinset.card :=
      Finset.card_le_card_of_injOn Incidence.edge (fun q hq ↦ by
        simp only [A₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact (Set.Finite.mem_toFinset hfin).mpr ⟨hq.1 ▸ q.inc, hq.2⟩)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          simp only [A₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          exact Incidence.ext (hq₁.1.trans hq₂.1.symm) heq)
    rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset,
      Set.ncard_sdiff_singleton_of_mem ((Graph.mem_incidenceSet u e).mpr p.inc),
      ← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount] at hcard
    exact hcard
  have hA₂ : A₂.card ≤ H.degree v := by
    have hfin : (H.incidenceSet v).Finite := H.finite_incidenceSet v
    have hcard : A₂.card ≤ hfin.toFinset.card :=
      Finset.card_le_card_of_injOn Incidence.edge (fun q hq ↦ by
        simp only [A₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact (Set.Finite.mem_toFinset hfin).mpr (hq ▸ q.inc))
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          simp only [A₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          exact Incidence.ext (hq₁.trans hq₂.symm) heq)
    rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset,
      ← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount] at hcard
    exact hcard
  have hA₃ : A₃.card ≤ H.degree u - H.edgeMultiplicity u v := by
    have hfin : (H.incidenceSet u \ H.linkEdgeSet u v).Finite := (H.finite_incidenceSet u).sdiff
    have hcard : A₃.card ≤ hfin.toFinset.card :=
      Finset.card_le_card_of_injOn Incidence.edge (fun q hq ↦ by
        simp only [A₃, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine (Set.Finite.mem_toFinset hfin).mpr ⟨hq.2.2, fun hlink ↦ ?_⟩
        rw [Graph.mem_linkEdgeSet_iff] at hlink
        rcases q.inc.eq_or_eq_of_isLink hlink with h | h; exacts [hq.1 h, hq.2.1 h])
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          simp only [A₃, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          obtain ⟨w, hw⟩ := hq₁.2.2
          exact Incidence.ext ((q₁.inc.eq_of_isLink_of_ne_left hw hq₁.1).trans
            (q₂.inc.eq_of_isLink_of_ne_left (heq ▸ hw) hq₂.1).symm) heq)
    rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset,
      Set.ncard_sdiff (Graph.linkEdgeSet_subset_incidenceSet_left H u v)
        ((H.finite_incidenceSet u).subset (Graph.linkEdgeSet_subset_incidenceSet_left H u v)),
      ← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount,
      ← Graph.edgeMultiplicity_def] at hcard
    exact hcard
  have h1 : 1 ≤ H.degree u := by
    have hpos : 0 < (H.incidenceSet u).ncard :=
      (Set.ncard_pos (H.finite_incidenceSet u)).mpr ⟨e, p.inc⟩
    rw [H.degree_eq_incidenceCount, Graph.incidenceCount_def]; omega
  have hm : H.edgeMultiplicity u v ≤ H.degree u := by
    rw [Graph.edgeMultiplicity_def, H.degree_eq_incidenceCount, Graph.incidenceCount_def]
    exact Set.ncard_le_ncard (Graph.linkEdgeSet_subset_incidenceSet_left H u v)
      (H.finite_incidenceSet u)
  have hdeg : (incidenceGraph H).degree p ≤ A₁.card + A₂.card + A₃.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change (incidenceGraph H).degree p ≤ 2 * H.degree u + H.degree v - 1 - H.edgeMultiplicity u v
  omega

end Internal

end Papers.arxiv_2610_09565
