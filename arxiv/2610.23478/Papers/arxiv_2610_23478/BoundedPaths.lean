module

public import Papers.arxiv_2610_23478.PathComponents

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Bounded-Path Varieties `D_N` and Finite Subvariety Lattices (§6.3)

This module formalizes the second half of Section 6.3 (`lem:path-DN-finite-lattice`) of
`arXiv:2610.23478` under standard Lean axioms:

1. **Bounded component types**: in any finite nontrivial subdirectly irreducible member `S` of
   `varietyDN N`, `(pathA, pathEdge)` is acyclic with directed paths of at most `N` edges, and
   every `sameComponent` block outside the common subsemiring `commonPart` belongs to one of at
   most `4 * N + 2` explicit types `ComponentType N`, each of cardinality at most `3 * N + 3`.
2. **Binary-code Rees quotient reduction**: if a component type occurs `r ≥ 3` times in `S`,
   deleting one copy gives a proper subsemiring `S_red` such that `S` is isomorphic to a Rees
   ideal quotient of a subsemiring of `Fin r → S_red`, placing `S` in `variety S_red`.
3. **Uniform bound on critical algebras and finite subvariety lattice**: every critical finite
   ai-semiring is subdirectly irreducible, every critical finite member of `varietyDN N` has
   cardinality at most `3 + 2 * (4 * N + 2) * (3 * N + 3)`, `varietyDN N` has finitely many
   subvarieties, and `varietyDN N` is hereditarily finitely based.
-/

public section

universe u

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Step 1: Acyclicity, Common Part, and Bounded Component Types -/

section BoundedComponentTypes

private lemma reflTransGen_transGen {α : Type*} {E : α → α → Prop} {a b c : α}
    (h1 : Relation.ReflTransGen E a b) (h2 : Relation.TransGen E b c) :
    Relation.TransGen E a c := by
  induction h1 generalizing c with | refl => exact h2 | tail _ hwb ih => exact ih (.head hwb h2)

private lemma transGen_first_step {α : Type*} {E : α → α → Prop} {x y : α}
    (h : Relation.TransGen E x y) : ∃ z : α, E x z ∧ Relation.ReflTransGen E z y := by
  induction h with
  | single hxy => exact ⟨_, hxy, .refl⟩
  | tail _ hyw ih => exact let ⟨z, hxz, hzy⟩ := ih; ⟨z, hxz, .tail hzy hyw⟩

private lemma exists_walk_of_transGen_self {α : Type*} {E : α → α → Prop} {a : α}
    (ha : Relation.TransGen E a a) (m : ℕ) :
    ∃ w : Fin (m + 1) → α, ∀ i : Fin m, E (w i.castSucc) (w i.succ) := by
  classical
  let Loop := {u : α // Relation.TransGen E u u}
  have hnext (u : Loop) : ∃ z : Loop, E u.1 z.1 :=
    let ⟨z, huz, hzu⟩ := transGen_first_step u.2
    ⟨⟨z, reflTransGen_transGen hzu (.single huz)⟩, huz⟩
  let next : Loop → Loop := fun u ↦ (hnext u).choose
  refine ⟨fun j ↦ (next^[j.1] ⟨a, ha⟩).1, fun i ↦ ?_⟩
  change E (next^[i.1] ⟨a, ha⟩).1 (next^[i.1 + 1] ⟨a, ha⟩).1
  rw [Function.iterate_succ_apply']; exact (hnext (next^[i.1] ⟨a, ha⟩)).choose_spec

/-- In any subdirectly irreducible member of `D_N`, `(pathA, pathEdge)` admits no directed walk
of `N + 1` edges. -/
theorem no_pathEdge_walk_of_phiNEq {S : Type u} [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S) {N : ℕ}
    (hN : SatisfiesEquation S (phiNEq N).2.1 (phiNEq N).2.2)
    (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) :
    ¬ ∃ w : Fin (N + 2) → S,
      ∀ i : Fin (N + 1), pathEdge S hF hsi htri (w i.castSucc) (w i.succ) :=
  fun ⟨w, hw⟩ ↦ (satisfies_phiNEq_iff hF hsi N).mp hN ⟨w, pathMiddle S hF hsi htri, hw⟩

/-- In any subdirectly irreducible member of `D_N`, `(pathA, pathEdge)` is acyclic. -/
theorem not_pathEdge_transGen_self_of_phiNEq {S : Type u} [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S) {N : ℕ}
    (hN : SatisfiesEquation S (phiNEq N).2.1 (phiNEq N).2.2)
    (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (a : S) :
    ¬ Relation.TransGen (pathEdge S hF hsi htri) a a := fun ha ↦
  no_pathEdge_walk_of_phiNEq hF hsi hN htri (exists_walk_of_transGen_self ha (N + 1))

/-- The common subsemiring `K` (`{∞, ω, e}` when a nonabsorbing triple exists, `{∞, ω}`
otherwise). -/
def commonPart (S : Type u) [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S) : Set S :=
  {x : S | x = pathInfty S hF hsi ∨ x = pathOmega S hF hsi ∨
    ∃ htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi, x = pathMiddle S hF hsi htri}

theorem commonPart_def (S : Type u) [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S) :
    commonPart S hF hsi = {x : S | x = pathInfty S hF hsi ∨ x = pathOmega S hF hsi ∨
      ∃ h : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi, x = pathMiddle S hF hsi h} := by rfl

@[simp] theorem mem_commonPart_iff {S : Type u} [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S) {x : S} :
    x ∈ commonPart S hF hsi ↔ x = pathInfty S hF hsi ∨ x = pathOmega S hF hsi ∨
      ∃ htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi, x = pathMiddle S hF hsi htri := by rfl

theorem not_mem_commonPart_iff {S : Type u} [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S) {x : S} :
    x ∉ commonPart S hF hsi ↔ x ≠ pathInfty S hF hsi ∧ x ≠ pathOmega S hF hsi ∧
      ∀ htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi, x ≠ pathMiddle S hF hsi htri := by
  simp [commonPart, not_or]

section CommonPartLemmas

variable {S : Type u} [AddIdempSemiring S]
  (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
  (hsi : IsSubdirectlyIrreducible addIdempSemiring S)

theorem pathInfty_mem_commonPart : pathInfty S hF hsi ∈ commonPart S hF hsi := by simp
theorem pathOmega_mem_commonPart : pathOmega S hF hsi ∈ commonPart S hF hsi := by simp

theorem pathMiddle_mem_commonPart (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) :
    pathMiddle S hF hsi htri ∈ commonPart S hF hsi :=
  (mem_commonPart_iff hF hsi).mpr (.inr (.inr ⟨htri, rfl⟩))

/-- The common part `K` has at most `3` elements. -/
theorem natCard_commonPart_le : Nat.card (commonPart S hF hsi) ≤ 3 := by
  classical
  let f : Fin 3 → commonPart S hF hsi
    | ⟨0, _⟩ => ⟨pathInfty S hF hsi, pathInfty_mem_commonPart hF hsi⟩
    | ⟨1, _⟩ => ⟨pathOmega S hF hsi, pathOmega_mem_commonPart hF hsi⟩
    | ⟨_ + 2, _⟩ => if h : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi then
        ⟨pathMiddle S hF hsi h, pathMiddle_mem_commonPart hF hsi h⟩
      else ⟨pathInfty S hF hsi, pathInfty_mem_commonPart hF hsi⟩
  refine (Nat.card_le_card_of_surjective f fun ⟨x, hx⟩ ↦ ?_).trans_eq (Nat.card_fin 3)
  rcases (mem_commonPart_iff hF hsi).mp hx with rfl | rfl | ⟨htri, rfl⟩
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, by dsimp only [f]; simp only [htri, ↓reduceDIte]⟩]

theorem mul_eq_pathInfty_of_mem_commonPart {x y : S}
    (hx : x ∈ commonPart S hF hsi) (hy : y ∈ commonPart S hF hsi) :
    x * y = pathInfty S hF hsi := by
  rcases (mem_commonPart_iff hF hsi).mp hx with rfl | rfl | ⟨htri, rfl⟩
  · exact pathInfty_mul hF hsi y
  · exact pathOmega_mul hF hsi y
  · rcases (mem_commonPart_iff hF hsi).mp hy with rfl | rfl | ⟨_, rfl⟩
    exacts [mul_pathInfty hF hsi _, mul_pathOmega hF hsi _, (pathMiddle_props hF hsi htri).2.2.1]

private lemma not_mem_commonPart_of_part {u : S}
    (hu : u ∈ pathA S hF hsi ∨ u ∈ pathB S hF hsi ∨ u ∈ pathC S hF hsi ∨ u ∈ pathR S hF hsi) :
    u ∉ commonPart S hF hsi := by
  have hd := pathPartition_disjoint hF hsi; rw [not_mem_commonPart_iff]
  rcases hu with hA | hB | hC | hR
  exacts [⟨fun h ↦ hd.1.1 (h ▸ hA), fun h ↦ hd.2.1.1 (h ▸ hA),
      fun htri h ↦ (hd.2.2.1 htri).1 (h ▸ hA)⟩,
    ⟨fun h ↦ hd.1.2.1 (h ▸ hB), fun h ↦ hd.2.1.2.1 (h ▸ hB),
      fun htri h ↦ (hd.2.2.1 htri).2.1 (h ▸ hB)⟩,
    ⟨fun h ↦ hd.1.2.2 (h ▸ hC), fun h ↦ hd.2.1.2.2 (h ▸ hC),
      fun htri h ↦ (hd.2.2.1 htri).2.2 (h ▸ hC)⟩,
    ⟨hR.1, hR.2.1, fun htri ↦ ((mem_pathR_iff hF hsi htri).mp hR).2.2.1⟩]

theorem not_mem_commonPart_of_compStep {x y : S} (h : CompStep S hF hsi x y) :
    x ∉ commonPart S hF hsi ∧ y ∉ commonPart S hF hsi := by
  have np {u : S} := not_mem_commonPart_of_part hF hsi (u := u)
  rcases h with ⟨_, hed⟩ | ⟨htri, b, hvb, rfl⟩ | ⟨htri, a, hav, rfl⟩ | ⟨hx, hy, _⟩
  exacts [⟨np (.inl (pathEdge_mem_left hF hsi hed)), np (.inl (pathEdge_mem_right hF hsi hed))⟩,
    ⟨np (.inr (.inl ((mem_pathB_iff hF hsi htri).mpr ⟨_, rfl, b, hvb⟩))),
      np (.inl (pathEdge_mem_left hF hsi hvb))⟩,
    ⟨np (.inr (.inr (.inl ((mem_pathC_iff hF hsi htri).mpr ⟨_, rfl, a, hav⟩)))),
      np (.inl (pathEdge_mem_right hF hsi hav))⟩,
    ⟨hx.elim (fun h ↦ np (.inr (.inr (.inr h)))) (fun h ↦ np (.inl h)),
      hy.elim (fun h ↦ np (.inr (.inr (.inr h)))) (fun h ↦ np (.inl h))⟩]

theorem sameComponent_eq_or_not_mem_commonPart {x y : S} (h : sameComponent S hF hsi x y) :
    x = y ∨ (x ∉ commonPart S hF hsi ∧ y ∉ commonPart S hF hsi) := by
  induction h with
  | rel _ _ hstep => exact .inr (not_mem_commonPart_of_compStep hF hsi hstep)
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.elim (fun h ↦ .inl h.symm) (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩)
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨hx, hy⟩; · exact ih2
    rcases ih2 with rfl | ⟨_, hz⟩; exacts [.inr ⟨hx, hy⟩, .inr ⟨hx, hz⟩]

theorem not_mem_commonPart_of_sameComponent {x y : S}
    (hx : x ∉ commonPart S hF hsi) (h : sameComponent S hF hsi x y) :
    y ∉ commonPart S hF hsi :=
  (sameComponent_eq_or_not_mem_commonPart hF hsi h).elim (fun heq ↦ heq ▸ hx) And.right

theorem mul_mem_commonPart_or_sameComponent (x y : S) :
    x * y ∈ commonPart S hF hsi ∨ sameComponent S hF hsi (x * y) x ∨
      sameComponent S hF hsi (x * y) y := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnotK, hnotX, hnotY⟩
  obtain ⟨hinf, hom, _⟩ := (not_mem_commonPart_iff hF hsi).mp hnotK
  by_cases htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi
  · rcases nonterminal_mul_classification hF hsi htri hinf hom with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · obtain ⟨b, hb⟩ := (mul_pathMiddle_ne_infty_iff hF hsi htri x).mp hinf
      exact hnotX (.rel _ _ (.inr (.inl ⟨htri, b, hb, rfl⟩)))
    · obtain ⟨a, ha⟩ := (pathMiddle_mul_ne_infty_iff hF hsi htri y).mp hinf
      exact hnotY (.rel _ _ (.inr (.inr (.inl ⟨htri, a, ha, rfl⟩))))
  · exact hom (mul_eq_pathOmega_of_not_triple hF hsi htri hinf)

/-- Deleting one component outside `commonPart` yields a subsemiring `S_red` of `S`. -/
def subsemiringWithoutComponent {x₀ : S} (hx₀ : x₀ ∉ commonPart S hF hsi) :
    addIdempSemiring.Substructure S where
  carrier := {z : S | ¬ sameComponent S hF hsi x₀ z}
  fun_mem {_} f z hz := by
    cases f with
    | add =>
      change ¬ sameComponent S hF hsi x₀ (z 0 + z 1)
      by_cases heq : z 0 = z 1
      · rw [heq, add_self]; exact hz 1
      · rw [add_eq_pathInfty_of_ne hF hsi heq]
        exact fun hc ↦ not_mem_commonPart_of_sameComponent hF hsi hx₀ hc
          (pathInfty_mem_commonPart hF hsi)
    | mul =>
      change ¬ sameComponent S hF hsi x₀ (z 0 * z 1)
      rcases mul_mem_commonPart_or_sameComponent hF hsi (z 0) (z 1) with hK | h0 | h1
      exacts [fun hc ↦ not_mem_commonPart_of_sameComponent hF hsi hx₀ hc hK,
        fun hc ↦ hz 0 (sameComponent_trans hF hsi hc h0),
        fun hc ↦ hz 1 (sameComponent_trans hF hsi hc h1)]

@[simp] theorem mem_subsemiringWithoutComponent_iff {x₀ : S}
    (hx₀ : x₀ ∉ commonPart S hF hsi) {z : S} :
    z ∈ subsemiringWithoutComponent hF hsi hx₀ ↔ ¬ sameComponent S hF hsi x₀ z := by rfl

theorem subsemiringWithoutComponent_ne_top {x₀ : S} (hx₀ : x₀ ∉ commonPart S hF hsi) :
    subsemiringWithoutComponent hF hsi hx₀ ≠ ⊤ := fun htop ↦ by
  have hx : x₀ ∈ (⊤ : addIdempSemiring.Substructure S) := trivial
  rw [← htop, mem_subsemiringWithoutComponent_iff] at hx
  exact hx (sameComponent_refl hF hsi x₀)

/-- A single component together with `commonPart` forms a subsemiring of `S`. -/
def componentSubsemiring (x₀ : S) : addIdempSemiring.Substructure S where
  carrier := {z : S | sameComponent S hF hsi x₀ z ∨ z ∈ commonPart S hF hsi}
  fun_mem {_} f z hz := by
    cases f with
    | add =>
      change sameComponent S hF hsi x₀ (z 0 + z 1) ∨ (z 0 + z 1) ∈ commonPart S hF hsi
      by_cases heq : z 0 = z 1
      · rw [heq, add_self]; exact hz 1
      · rw [add_eq_pathInfty_of_ne hF hsi heq]; exact .inr (pathInfty_mem_commonPart hF hsi)
    | mul =>
      change sameComponent S hF hsi x₀ (z 0 * z 1) ∨ (z 0 * z 1) ∈ commonPart S hF hsi
      have step {w : S} (hw : sameComponent S hF hsi x₀ w ∨ w ∈ commonPart S hF hsi)
          (hsc : sameComponent S hF hsi (z 0 * z 1) w) :
          sameComponent S hF hsi x₀ (z 0 * z 1) ∨ (z 0 * z 1) ∈ commonPart S hF hsi :=
        hw.elim (fun h ↦ .inl (sameComponent_trans hF hsi h (sameComponent_symm hF hsi hsc)))
          fun h ↦ .inr ((sameComponent_eq_or_not_mem_commonPart hF hsi hsc).elim
            (fun heq ↦ heq.symm ▸ h) fun ⟨_, hc⟩ ↦ (hc h).elim)
      rcases mul_mem_commonPart_or_sameComponent hF hsi (z 0) (z 1) with hK | h0 | h1
      exacts [.inr hK, step (hz 0) h0, step (hz 1) h1]

@[simp] theorem mem_componentSubsemiring_iff (x₀ : S) {z : S} :
    z ∈ componentSubsemiring hF hsi x₀ ↔
      sameComponent S hF hsi x₀ z ∨ z ∈ commonPart S hF hsi := by rfl

end CommonPartLemmas

/-- Explicit finite catalog of the `4 * N + 2` possible component types outside `commonPart` in
a finite subdirectly irreducible member of `varietyDN N`. -/
inductive ComponentType (N : ℕ) : Type
  /-- Directed `A`-path of `edgesMinusOne + 1` edges (`1 ≤ j ≤ N`) with optional attached
  incoming and outgoing `R`-leaves. -/
  | aPath (edgesMinusOne : Fin N) (hasInLeaf hasOutLeaf : Bool)
  /-- Non-leaf `R`-path of `1` edge (`2` vertices). -/ | rPathOne
  /-- Non-leaf `R`-path of `2` edges (`3` vertices). -/ | rPathTwo
  deriving DecidableEq

/-- Canonical equivalence identifying `ComponentType N` with `(Fin N × Bool × Bool) ⊕ Bool`. -/
def componentTypeEquiv (N : ℕ) : ComponentType N ≃ (Fin N × Bool × Bool) ⊕ Bool where
  toFun | .aPath j b1 b2 => .inl (j, b1, b2) | .rPathOne => .inr false | .rPathTwo => .inr true
  invFun | .inl (j, b1, b2) => .aPath j b1 b2 | .inr false => .rPathOne | .inr true => .rPathTwo
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨j, b1, b2⟩ | (_ | _) <;> rfl

instance instFintypeComponentType (N : ℕ) : Fintype (ComponentType N) :=
  Fintype.ofEquiv _ (componentTypeEquiv N).symm

/-- There are `4 * N + 2` component types in `ComponentType N`. -/
theorem card_componentType (N : ℕ) : Fintype.card (ComponentType N) = 4 * N + 2 := by
  rw [Fintype.card_congr (componentTypeEquiv N)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

/-- Canonical finite index set parameterizing the elements outside `commonPart` in a component of
type `τ`. -/
@[expose] def ComponentType.Carrier {N : ℕ} : ComponentType N → Type
  | .aPath j bIn bOut => Fin (j.1 + 2) ⊕ Fin (j.1 + 1) ⊕ Fin (j.1 + 1) ⊕
      Fin (if bIn then 1 else 0) ⊕ Fin (if bOut then 1 else 0)
  | .rPathOne => Fin 2 | .rPathTwo => Fin 3

instance instFintypeComponentCarrier {N : ℕ} (τ : ComponentType N) : Fintype τ.Carrier := by
  cases τ <;> dsimp only [ComponentType.Carrier] <;> infer_instance

instance instDecidableEqComponentCarrier {N : ℕ} (τ : ComponentType N) :
    DecidableEq τ.Carrier := by cases τ <;> dsimp only [ComponentType.Carrier] <;> infer_instance

instance instNonemptyComponentCarrier {N : ℕ} (τ : ComponentType N) : Nonempty τ.Carrier := by
  cases τ with
  | aPath _ _ _ => exact ⟨.inl 0⟩
  | rPathOne => exact ⟨(0 : Fin 2)⟩ | rPathTwo => exact ⟨(0 : Fin 3)⟩

/-- Every component type `τ : ComponentType N` has at most `3 * N + 3` elements outside
`commonPart`. -/
theorem card_componentCarrier_le {N : ℕ} (τ : ComponentType N) :
    Fintype.card τ.Carrier ≤ 3 * N + 3 := by
  cases τ with
  | aPath j bIn bOut =>
    dsimp only [ComponentType.Carrier]; have := j.isLt
    cases bIn <;> cases bOut <;>
      simp only [Fintype.card_sum, Fintype.card_fin, Bool.false_eq_true, ↓reduceIte] <;> omega
  | rPathOne | rPathTwo => dsimp only [ComponentType.Carrier]; simp only [Fintype.card_fin]; omega

/-- Boolean table specifying which pairs `(u, v)` inside a component of type `τ` multiply to `ω`
(all other pairs outside `commonPart` multiply to `∞`). -/
@[expose] def ComponentType.isOmegaMul {N : ℕ} :
    (τ : ComponentType N) → τ.Carrier → τ.Carrier → Bool
  | .aPath j _ _, u, v => match u, v with
    | .inr (.inl k), .inl i => decide (i.1 = k.1 + 1)
    | .inl i, .inr (.inr (.inl k)) => decide (i.1 = k.1)
    | .inr (.inr (.inr (.inl _))), .inl i => decide (i.1 = 0)
    | .inl i, .inr (.inr (.inr (.inr _))) => decide (i.1 = j.1 + 1)
    | _, _ => false
  | .rPathOne, u, v => decide (u.1 = 0 ∧ v.1 = 1)
  | .rPathTwo, u, v => decide ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2))

/-- Partial map specifying `u * e` inside a component of type `τ` (`none` means `∞`). -/
@[expose] def ComponentType.mulMiddleIdx {N : ℕ} :
    (τ : ComponentType N) → τ.Carrier → Option τ.Carrier
  | .aPath j _ _, .inl i => if h : i.1 < j.1 + 1 then some (.inr (.inl ⟨i.1, h⟩)) else none
  | .aPath _ _ _, _ | .rPathOne, _ | .rPathTwo, _ => none

/-- Partial map specifying `e * u` inside a component of type `τ` (`none` means `∞`). -/
@[expose] def ComponentType.middleMulIdx {N : ℕ} :
    (τ : ComponentType N) → τ.Carrier → Option τ.Carrier
  | .aPath _ _ _, .inl i =>
      if h : 0 < i.1 then some (.inr (.inr (.inl ⟨i.1 - 1, by omega⟩))) else none
  | .aPath _ _ _, _ | .rPathOne, _ | .rPathTwo, _ => none

/-- Canonical parameterization of a component `C` outside `commonPart` by `τ : ComponentType N`
recording its multiplication table with itself and with `commonPart`. -/
structure IsComponentParam (S : Type u) [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S)
    {N : ℕ} (C : Set S) (τ : ComponentType N) (emb : τ.Carrier → S) : Prop where
  /-- The parameterization is injective. -/ injective : Function.Injective emb
  /-- The image of `emb` is `C`. -/ range_eq : Set.range emb = C
  /-- `C` is disjoint from `commonPart`. -/ disjoint_common : Disjoint C (commonPart S hF hsi)
  /-- Binary products within `C` are determined by `τ.isOmegaMul`. -/
  mul_carrier : ∀ u v : τ.Carrier,
    emb u * emb v = if τ.isOmegaMul u v then pathOmega S hF hsi else pathInfty S hF hsi
  /-- Right multiplication by `e` is determined by `τ.mulMiddleIdx`. -/
  mul_middle : ∀ (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (u : τ.Carrier),
    emb u * pathMiddle S hF hsi htri =
      match τ.mulMiddleIdx u with | some v => emb v | none => pathInfty S hF hsi
  /-- Left multiplication by `e` is determined by `τ.middleMulIdx`. -/
  middle_mul : ∀ (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (u : τ.Carrier),
    pathMiddle S hF hsi htri * emb u =
      match τ.middleMulIdx u with | some v => emb v | none => pathInfty S hF hsi

section ComponentParamTransfer

variable {S : Type u} [AddIdempSemiring S]
  (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
  (hsi : IsSubdirectlyIrreducible addIdempSemiring S)

/-- Map transferring `C₁ ∪ commonPart` onto `C₂ ∪ commonPart` for two components of the same
type `τ`, acting identically outside `C₁` (and in particular on `commonPart`). -/
noncomputable def transferComponent {N : ℕ} {C₁ : Set S} {τ : ComponentType N}
    {emb₁ : τ.Carrier → S} (emb₂ : τ.Carrier → S)
    (hp₁ : IsComponentParam S hF hsi C₁ τ emb₁) (x : S) : S := by
  classical
  exact if hx : x ∈ C₁ then emb₂ (Set.mem_range.mp (hp₁.range_eq ▸ hx)).choose else x

theorem transferComponent_emb {N : ℕ} {C₁ : Set S} {τ : ComponentType N}
    {emb₁ : τ.Carrier → S} (emb₂ : τ.Carrier → S)
    (hp₁ : IsComponentParam S hF hsi C₁ τ emb₁) (u : τ.Carrier) :
    transferComponent hF hsi emb₂ hp₁ (emb₁ u) = emb₂ u := by
  classical
  have hx : emb₁ u ∈ C₁ := hp₁.range_eq ▸ ⟨u, rfl⟩
  exact (dite_eq_left_iff.mpr fun h ↦ (h hx).elim).trans
    (congrArg emb₂ (hp₁.injective (Set.mem_range.mp (hp₁.range_eq ▸ hx)).choose_spec))

theorem transferComponent_of_notMem {N : ℕ} {C₁ : Set S} {τ : ComponentType N}
    {emb₁ : τ.Carrier → S} (emb₂ : τ.Carrier → S)
    (hp₁ : IsComponentParam S hF hsi C₁ τ emb₁) {x : S} (hx : x ∉ C₁) :
    transferComponent hF hsi emb₂ hp₁ x = x := by
  classical exact dite_eq_right_iff.mpr fun h ↦ (hx h).elim

theorem transferComponent_mem_commonPart {N : ℕ} {C₁ : Set S} {τ : ComponentType N}
    {emb₁ : τ.Carrier → S} (emb₂ : τ.Carrier → S)
    (hp₁ : IsComponentParam S hF hsi C₁ τ emb₁) {k : S} (hk : k ∈ commonPart S hF hsi) :
    transferComponent hF hsi emb₂ hp₁ k = k :=
  transferComponent_of_notMem hF hsi emb₂ hp₁ (Set.disjoint_right.mp hp₁.disjoint_common hk)

/-- `transferComponent` is injective on `C₁ ∪ commonPart` and preserves `+` and `*` across
`C₁ ∪ commonPart`. -/
theorem transferComponent_preserves_ops {N : ℕ} {C₁ C₂ : Set S} {τ : ComponentType N}
    {emb₁ emb₂ : τ.Carrier → S} (hp₁ : IsComponentParam S hF hsi C₁ τ emb₁)
    (hp₂ : IsComponentParam S hF hsi C₂ τ emb₂) :
    Set.InjOn (transferComponent hF hsi emb₂ hp₁) (C₁ ∪ commonPart S hF hsi) ∧
    (∀ x ∈ C₁ ∪ commonPart S hF hsi,
      transferComponent hF hsi emb₂ hp₁ x ∈ C₂ ∪ commonPart S hF hsi) ∧
    (∀ x ∈ C₁ ∪ commonPart S hF hsi, ∀ y ∈ C₁ ∪ commonPart S hF hsi,
      transferComponent hF hsi emb₂ hp₁ (x + y) =
        transferComponent hF hsi emb₂ hp₁ x + transferComponent hF hsi emb₂ hp₁ y) ∧
    (∀ x ∈ C₁ ∪ commonPart S hF hsi, ∀ y ∈ C₁ ∪ commonPart S hF hsi,
      transferComponent hF hsi emb₂ hp₁ (x * y) =
        transferComponent hF hsi emb₂ hp₁ x * transferComponent hF hsi emb₂ hp₁ y) := by
  have hd₂ := Set.disjoint_left.mp hp₂.disjoint_common
  have hK {k : S} (hk : k ∈ commonPart S hF hsi) :=
    transferComponent_mem_commonPart hF hsi emb₂ hp₁ hk
  have hinj : Set.InjOn (transferComponent hF hsi emb₂ hp₁) (C₁ ∪ commonPart S hF hsi) := by
    rintro x (hxC | hxK) y (hyC | hyK) hxy
    · obtain ⟨u, rfl⟩ := hp₁.range_eq ▸ hxC; obtain ⟨v, rfl⟩ := hp₁.range_eq ▸ hyC
      rw [transferComponent_emb, transferComponent_emb] at hxy
      exact congrArg emb₁ (hp₂.injective hxy)
    · obtain ⟨u, rfl⟩ := hp₁.range_eq ▸ hxC; rw [transferComponent_emb, hK hyK] at hxy
      exact (hd₂ (hp₂.range_eq ▸ ⟨u, rfl⟩) (hxy ▸ hyK)).elim
    · obtain ⟨v, rfl⟩ := hp₁.range_eq ▸ hyC; rw [hK hxK, transferComponent_emb] at hxy
      exact (hd₂ (hp₂.range_eq ▸ ⟨v, rfl⟩) (hxy.symm ▸ hxK)).elim
    · rwa [hK hxK, hK hyK] at hxy
  refine ⟨hinj, ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rintro x (hxC | hxK)
    · obtain ⟨u, rfl⟩ := hp₁.range_eq ▸ hxC
      rw [transferComponent_emb]; exact .inl (hp₂.range_eq ▸ ⟨u, rfl⟩)
    · rw [hK hxK]; exact .inr hxK
  · by_cases heq : x = y
    · rw [heq, add_self, add_self]
    · rw [add_eq_pathInfty_of_ne hF hsi heq,
        add_eq_pathInfty_of_ne hF hsi (fun h ↦ heq (hinj hx hy h)),
        hK (pathInfty_mem_commonPart hF hsi)]
  · have hinfK := pathInfty_mem_commonPart hF hsi; have homK := pathOmega_mem_commonPart hF hsi
    rcases hx with hxC | hxK <;> rcases hy with hyC | hyK
    · obtain ⟨u, rfl⟩ := hp₁.range_eq ▸ hxC; obtain ⟨v, rfl⟩ := hp₁.range_eq ▸ hyC
      rw [transferComponent_emb, transferComponent_emb, hp₁.mul_carrier, hp₂.mul_carrier]
      cases τ.isOmegaMul u v <;> simp [hK, hinfK, homK]
    · obtain ⟨u, rfl⟩ := hp₁.range_eq ▸ hxC; rw [transferComponent_emb, hK hyK]
      rcases (mem_commonPart_iff hF hsi).mp hyK with rfl | rfl | ⟨htri, rfl⟩
      · rw [mul_pathInfty hF hsi, mul_pathInfty hF hsi, hK hinfK]
      · rw [mul_pathOmega hF hsi, mul_pathOmega hF hsi, hK hinfK]
      · rw [hp₁.mul_middle htri u, hp₂.mul_middle htri u]
        cases τ.mulMiddleIdx u <;> [exact hK hinfK; exact transferComponent_emb hF hsi emb₂ hp₁ _]
    · obtain ⟨v, rfl⟩ := hp₁.range_eq ▸ hyC; rw [hK hxK, transferComponent_emb]
      rcases (mem_commonPart_iff hF hsi).mp hxK with rfl | rfl | ⟨htri, rfl⟩
      · rw [pathInfty_mul hF hsi, pathInfty_mul hF hsi, hK hinfK]
      · rw [pathOmega_mul hF hsi, pathOmega_mul hF hsi, hK hinfK]
      · rw [hp₁.middle_mul htri v, hp₂.middle_mul htri v]
        cases τ.middleMulIdx v <;> [exact hK hinfK; exact transferComponent_emb hF hsi emb₂ hp₁ _]
    · rw [hK hxK, hK hyK, mul_eq_pathInfty_of_mem_commonPart hF hsi hxK hyK, hK hinfK]

private lemma shortPath_isComponentParam (N : ℕ) {C : Set S}
    (hd : Disjoint C (commonPart S hF hsi)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {p : Fin (k + 1) → S} (hinj : Function.Injective p) (hrange : Set.range p = C)
    (hedges : ∀ i : Fin k, resEdge S hF hsi (p i.castSucc) (p i.succ))
    (hterm : ∀ y : S, ¬ resEdge S hF hsi (p ⟨k, Nat.lt_succ_self k⟩) y)
    (hmul : ∀ u v : Fin (k + 1), p u * p v = pathInfty S hF hsi ∨ resEdge S hF hsi (p u) (p v))
    (hmid : ∀ (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (u : Fin (k + 1)),
      p u * pathMiddle S hF hsi htri = pathInfty S hF hsi ∧
        pathMiddle S hF hsi htri * p u = pathInfty S hF hsi) :
    ∃ (τ : ComponentType N) (emb : τ.Carrier → S), IsComponentParam S hF hsi C τ emb := by
  have hp_mul (u v : Fin (k + 1)) :
      p u * p v = if v.1 = u.1 + 1 then pathOmega S hF hsi else pathInfty S hF hsi := by
    by_cases hv : v.1 = u.1 + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim]
      let i : Fin k := ⟨u.1, by have := v.isLt; omega⟩
      have hi_ed : p i.castSucc * p i.succ = pathOmega S hF hsi := hedges i
      simpa only [show i.castSucc = u from Fin.ext rfl,
        show i.succ = v from Fin.ext hv.symm] using hi_ed
    · rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim]
      refine (hmul u v).resolve_right fun hres ↦ ?_
      by_cases hu : u.1 < k
      · exact hv (congrArg Fin.val (hinj (resEdge_right_unique hF hsi hres (hedges ⟨u.1, hu⟩))))
      · exact hterm (p v)
          ((show u = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext (by dsimp; have := u.isLt; omega)) ▸
            hres)
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · refine ⟨.rPathOne, p, hinj, hrange, hd, fun u v ↦ ?_,
      fun htri u ↦ (hmid htri u).1, fun htri u ↦ (hmid htri u).2⟩
    dsimp only [ComponentType.Carrier] at u v; rw [hp_mul]; dsimp only [ComponentType.isOmegaMul]
    have hiff : (v.1 = u.1 + 1) ↔ decide (u.1 = 0 ∧ v.1 = 1) = true := by
      rw [decide_eq_true_iff]; have := u.isLt; have := v.isLt; omega
    simp only [hiff]; congr
  · refine ⟨.rPathTwo, p, hinj, hrange, hd, fun u v ↦ ?_,
      fun htri u ↦ (hmid htri u).1, fun htri u ↦ (hmid htri u).2⟩
    dsimp only [ComponentType.Carrier] at u v; rw [hp_mul]; dsimp only [ComponentType.isOmegaMul]
    have hiff : (v.1 = u.1 + 1) ↔ decide ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2)) = true := by
      rw [decide_eq_true_iff]; have := u.isLt; have := v.isLt; omega
    simp only [hiff]; congr

private lemma eqvGen_invariant_local {α : Type*} {R : α → α → Prop} {P : α → Prop}
    (hR : ∀ x y, R x y → (P x ↔ P y)) {x y : α} (h : Relation.EqvGen R x y) : P x ↔ P y := by
  induction h with
  | rel _ _ hr => exact hR _ _ hr
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma aPath_isComponentParam [Finite S] {N : ℕ}
    (hN : SatisfiesEquation S (phiNEq N).2.1 (phiNEq N).2.2)
    (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) {a₀ : S} (ha₀ : a₀ ∈ pathA S hF hsi) :
    ∃ (τ : ComponentType N) (emb : τ.Carrier → S),
      IsComponentParam S hF hsi {y : S | sameComponent S hF hsi a₀ y} τ emb := by
  classical
  obtain ⟨m, p, hm1, hp_inj, hp_range, hp_edges, hp_init, hp_term, _, _⟩ :=
    pathA_acyclic_component_is_path hF hsi htri ha₀
      {x : S | Relation.EqvGen (pathEdge S hF hsi htri) a₀ x} rfl
      (fun x _ ↦ not_pathEdge_transGen_self_of_phiNEq hF hsi hN htri x)
  have hmN : m ≤ N := by_contra fun hgt ↦ no_pathEdge_walk_of_phiNEq hF hsi hN htri
    ⟨fun i ↦ p ⟨i.1, by omega⟩, fun i ↦ hp_edges ⟨i.1, by omega⟩⟩
  let j : Fin N := ⟨m - 1, by omega⟩
  have hjm : j.1 + 1 = m := by dsimp [j]; omega
  let q : Fin (j.1 + 2) → S := fun i ↦ p ⟨i.1, by omega⟩
  have hq_inj : Function.Injective q := fun _ _ h ↦
    Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (hp_inj h))
  have hq_range : Set.range q = {x : S | Relation.EqvGen (pathEdge S hF hsi htri) a₀ x} := by
    rw [← hp_range]; exact Set.Subset.antisymm
      (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩)
      (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩)
  have hq_edges (k : Fin (j.1 + 1)) : pathEdge S hF hsi htri (q k.castSucc) (q k.succ) :=
    hp_edges ⟨k.1, by omega⟩
  have hq_init : ∀ x : S, ¬ pathEdge S hF hsi htri x (q 0) := hp_init
  have hq_term (y : S) : ¬ pathEdge S hF hsi htri (q ⟨j.1 + 1, Nat.lt_succ_self _⟩) y :=
    fun hy ↦ hp_term y (by convert hy using 2; exact Fin.ext hjm.symm)
  have hq_memA (i : Fin (j.1 + 2)) : q i ∈ pathA S hF hsi := by
    by_cases hi : i.1 < j.1 + 1
    · exact pathEdge_mem_left hF hsi (hq_edges ⟨i.1, hi⟩)
    · let kLast : Fin (j.1 + 1) := ⟨j.1, Nat.lt_succ_self _⟩
      exact (Fin.ext (by have := i.isLt; dsimp [kLast]; omega) : i = kLast.succ) ▸
        pathEdge_mem_right hF hsi (hq_edges kLast)
  let pIn : Prop := ∃ r ∈ pathR S hF hsi, resEdge S hF hsi r (q 0)
  let pOut : Prop := ∃ r ∈ pathR S hF hsi, resEdge S hF hsi (q ⟨j.1 + 1, Nat.lt_succ_self _⟩) r
  let bIn : Bool := decide pIn; let bOut : Bool := decide pOut
  let τ : ComponentType N := .aPath j bIn bOut; let e := pathMiddle S hF hsi htri
  have hbIn_true (l : Fin (if bIn then 1 else 0)) : bIn = true :=
    by_contra fun h ↦ Fin.elim0 (by simpa [h] using l)
  have hbOut_true (l : Fin (if bOut then 1 else 0)) : bOut = true :=
    by_contra fun h ↦ Fin.elim0 (by simpa [h] using l)
  let rIn (hb : bIn = true) : S := (of_decide_eq_true hb : pIn).choose
  have hrIn_spec (hb : bIn = true) : rIn hb ∈ pathR S hF hsi ∧ resEdge S hF hsi (rIn hb) (q 0) :=
    (of_decide_eq_true hb : pIn).choose_spec
  let rOut (hb : bOut = true) : S := (of_decide_eq_true hb : pOut).choose
  have hrOut_spec (hb : bOut = true) :
      rOut hb ∈ pathR S hF hsi ∧ resEdge S hF hsi (q ⟨j.1 + 1, Nat.lt_succ_self _⟩) (rOut hb) :=
    (of_decide_eq_true hb : pOut).choose_spec
  have inR (l : Fin (if bIn then 1 else 0)) := hrIn_spec (hbIn_true l)
  have outR (l : Fin (if bOut then 1 else 0)) := hrOut_spec (hbOut_true l)
  let emb : τ.Carrier → S
    | .inl i => q i | .inr (.inl k) => q k.castSucc * e | .inr (.inr (.inl k)) => e * q k.succ
    | .inr (.inr (.inr (.inl l))) => rIn (hbIn_true l)
    | .inr (.inr (.inr (.inr l))) => rOut (hbOut_true l)
  have hemb_part (u : τ.Carrier) :
      (∃ i, u = .inl i ∧ emb u ∈ pathA S hF hsi) ∨
      (∃ k, u = .inr (.inl k) ∧ emb u ∈ pathB S hF hsi) ∨
      (∃ k, u = .inr (.inr (.inl k)) ∧ emb u ∈ pathC S hF hsi) ∨
      ((∃ l, u = .inr (.inr (.inr (.inl l)))) ∨ (∃ l, u = .inr (.inr (.inr (.inr l))))) ∧
        emb u ∈ pathR S hF hsi := by
    rcases u with i | k | k | l | l
    exacts [.inl ⟨i, rfl, hq_memA i⟩,
      .inr (.inl ⟨k, rfl, (mem_pathB_iff hF hsi htri).mpr ⟨_, rfl, _, hq_edges k⟩⟩),
      .inr (.inr (.inl ⟨k, rfl, (mem_pathC_iff hF hsi htri).mpr ⟨_, rfl, _, hq_edges k⟩⟩)),
      .inr (.inr (.inr ⟨.inl ⟨l, rfl⟩, (inR l).1⟩)),
      .inr (.inr (.inr ⟨.inr ⟨l, rfl⟩, (outR l).1⟩))]
  have hdis := pathPartition_disjoint hF hsi; have dBC := Set.disjoint_left.mp hdis.2.2.2.2.2
  have dAB := Set.disjoint_left.mp hdis.2.2.2.1; have dAC := Set.disjoint_left.mp hdis.2.2.2.2.1
  have mnot {z : S} (hz : z ∈ pathR S hF hsi) := ((mem_pathR_iff hF hsi htri).mp hz).2.2.2
  have memB (k : Fin (j.1 + 1)) : q k.castSucc * e ∈ pathB S hF hsi :=
    (mem_pathB_iff hF hsi htri).mpr ⟨_, rfl, _, hq_edges k⟩
  have memC (k : Fin (j.1 + 1)) : e * q k.succ ∈ pathC S hF hsi :=
    (mem_pathC_iff hF hsi htri).mpr ⟨_, rfl, _, hq_edges k⟩
  have hemb_inj : Function.Injective emb := fun u v huv ↦ by
    rcases u with i₁ | k₁ | k₁ | l₁ | l₁ <;> rcases v with i₂ | k₂ | k₂ | l₂ | l₂ <;>
      dsimp only [emb] at huv
    exacts [congrArg Sum.inl (hq_inj huv), (dAB (hq_memA i₁) (huv ▸ memB k₂)).elim,
      (dAC (hq_memA i₁) (huv ▸ memC k₂)).elim, ((mnot (inR l₂).1).1 (huv ▸ hq_memA i₁)).elim,
      ((mnot (outR l₂).1).1 (huv ▸ hq_memA i₁)).elim,
      (dAB (hq_memA i₂) (huv.symm ▸ memB k₁)).elim,
      congrArg (Sum.inr ∘ Sum.inl) (Fin.castSucc_injective _ (hq_inj (mul_pathMiddle_inj hF hsi
        huv ((mul_pathMiddle_ne_infty_iff hF hsi htri _).mpr ⟨_, hq_edges k₁⟩)))),
      (dBC (memB k₁) (huv ▸ memC k₂)).elim, ((mnot (inR l₂).1).2.1 (huv ▸ memB k₁)).elim,
      ((mnot (outR l₂).1).2.1 (huv ▸ memB k₁)).elim, (dAC (hq_memA i₂) (huv.symm ▸ memC k₁)).elim,
      (dBC (memB k₂) (huv.symm ▸ memC k₁)).elim,
      congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.succ_injective _ (hq_inj (pathMiddle_mul_inj
        hF hsi huv ((pathMiddle_mul_ne_infty_iff hF hsi htri _).mpr ⟨_, hq_edges k₁⟩)))),
      ((mnot (inR l₂).1).2.2 (huv ▸ memC k₁)).elim, ((mnot (outR l₂).1).2.2 (huv ▸ memC k₁)).elim,
      ((mnot (inR l₁).1).1 (huv.symm ▸ hq_memA i₂)).elim,
      ((mnot (inR l₁).1).2.1 (huv.symm ▸ memB k₂)).elim,
      ((mnot (inR l₁).1).2.2 (huv.symm ▸ memC k₂)).elim,
      congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by
        have h1 := l₁.isLt; have h2 := l₂.isLt; simp only [hbIn_true l₁, ↓reduceIte] at h1 h2
        omega)),
      ((incoming_leaf_props hF hsi htri (inR l₁).1 (hq_memA 0) (inR l₁).2).2.1 _
        (huv.symm ▸ (outR l₂).2)).elim,
      ((mnot (outR l₁).1).1 (huv.symm ▸ hq_memA i₂)).elim,
      ((mnot (outR l₁).1).2.1 (huv.symm ▸ memB k₂)).elim,
      ((mnot (outR l₁).1).2.2 (huv.symm ▸ memC k₂)).elim,
      ((incoming_leaf_props hF hsi htri (inR l₂).1 (hq_memA 0) (inR l₂).2).2.1 _
        (huv ▸ (outR l₁).2)).elim,
      congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by
        have h1 := l₁.isLt; have h2 := l₂.isLt; simp only [hbOut_true l₁, ↓reduceIte] at h1 h2
        omega))]
  let C := {y : S | sameComponent S hF hsi a₀ y}
  have hq_memC (i : Fin (j.1 + 2)) : q i ∈ C :=
    (sameComponent_pathA_iff hF hsi htri ha₀ (hq_memA i)).mpr
      (by change q i ∈ {x : S | Relation.EqvGen _ a₀ x}; rw [← hq_range]; exact ⟨i, rfl⟩)
  have hrange_A {z : S} (hz : z ∈ pathA S hF hsi) : z ∈ Set.range emb ↔ z ∈ Set.range q := by
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨.inl i, hi⟩⟩
    rcases hemb_part u with ⟨i, rfl, _⟩ | ⟨_, _, hB⟩ | ⟨_, _, hC⟩ | ⟨_, hR⟩
    exacts [⟨i, hu⟩, (dAB hz (hu ▸ hB)).elim, (dAC hz (hu ▸ hC)).elim,
      ((mnot hR).1 (hu ▸ hz)).elim]
  have hrange : Set.range emb = C := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩; rcases u with i | k | k | l | l
      exacts [hq_memC i, sameComponent_trans hF hsi (hq_memC k.castSucc)
          (sameComponent_symm hF hsi (.rel _ _ (.inr (.inl ⟨htri, _, hq_edges k, rfl⟩)))),
        sameComponent_trans hF hsi (hq_memC k.succ)
          (sameComponent_symm hF hsi (.rel _ _ (.inr (.inr (.inl ⟨htri, _, hq_edges k, rfl⟩))))),
        sameComponent_trans hF hsi (hq_memC 0) (sameComponent_symm hF hsi
          (.rel _ _ (.inr (.inr (.inr ⟨.inl (inR l).1, .inr (hq_memA 0), (inR l).2⟩))))),
        sameComponent_trans hF hsi (hq_memC ⟨j.1 + 1, Nat.lt_succ_self _⟩)
          (.rel _ _ (.inr (.inr (.inr ⟨.inr (hq_memA _), .inl (outR l).1, (outR l).2⟩))))]
    · intro y hy
      have ha₀_mem : a₀ ∈ Set.range emb :=
        (hrange_A ha₀).mpr (by rw [hq_range]; exact Relation.EqvGen.refl a₀)
      refine (eqvGen_invariant_local (P := (· ∈ Set.range emb)) (fun u v huv ↦ ?_) hy).mp ha₀_mem
      rcases huv with ⟨_, hed⟩ | ⟨_, b', hvb, rfl⟩ | ⟨_, a', hav, rfl⟩ | ⟨hu, hv, hres⟩
      · rw [hrange_A (pathEdge_mem_left hF hsi hed), hrange_A (pathEdge_mem_right hF hsi hed),
          hq_range]
        exact ⟨fun h ↦ .trans _ _ _ h (.rel _ _ hed),
          fun h ↦ .trans _ _ _ h (.symm _ _ (.rel _ _ hed))⟩
      · refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hv_mem ↦ ?_⟩
        · have huB : v * e ∈ pathB S hF hsi := (mem_pathB_iff hF hsi htri).mpr ⟨v, rfl, b', hvb⟩
          rcases hemb_part w with ⟨_, _, hA⟩ | ⟨k, rfl, _⟩ | ⟨_, _, hC⟩ | ⟨_, hR⟩
          exacts [(dAB hA (hw.symm ▸ huB)).elim, ⟨.inl k.castSucc, (mul_pathMiddle_inj hF hsi
              hw.symm ((mul_pathMiddle_ne_infty_iff hF hsi htri _).mpr ⟨b', hvb⟩)).symm⟩,
            (dBC huB (hw.symm ▸ hC)).elim, ((mnot hR).2.1 (hw.symm ▸ huB)).elim]
        · obtain ⟨i, rfl⟩ := (hrange_A (pathEdge_mem_left hF hsi hvb)).mp hv_mem
          have hi : i.1 < j.1 + 1 := by_contra fun hnot ↦ hq_term b'
            ((show i = ⟨j.1 + 1, Nat.lt_succ_self _⟩ from
              Fin.ext (by dsimp; have := i.isLt; omega)) ▸ hvb)
          exact ⟨.inr (.inl ⟨i.1, hi⟩), rfl⟩
      · refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hv_mem ↦ ?_⟩
        · have huC : e * v ∈ pathC S hF hsi := (mem_pathC_iff hF hsi htri).mpr ⟨v, rfl, a', hav⟩
          rcases hemb_part w with ⟨_, _, hA⟩ | ⟨_, _, hB⟩ | ⟨k, rfl, _⟩ | ⟨_, hR⟩
          exacts [(dAC hA (hw.symm ▸ huC)).elim, (dBC (hw.symm ▸ hB) huC).elim,
            ⟨.inl k.succ, (pathMiddle_mul_inj hF hsi hw.symm
              ((pathMiddle_mul_ne_infty_iff hF hsi htri _).mpr ⟨a', hav⟩)).symm⟩,
            ((mnot hR).2.2 (hw.symm ▸ huC)).elim]
        · obtain ⟨i, rfl⟩ := (hrange_A (pathEdge_mem_right hF hsi hav)).mp hv_mem
          have hi : 0 < i.1 := by_contra fun hnot ↦ hq_init a'
            ((show i = 0 from Fin.ext (by dsimp; omega)) ▸ hav)
          let k : Fin (j.1 + 1) := ⟨i.1 - 1, by have := i.isLt; omega⟩
          exact ⟨.inr (.inr (.inl k)), congrArg (e * q ·) (Fin.ext (by dsimp [k]; omega))⟩
      · have hrange_R {z : S} (hzR : z ∈ pathR S hF hsi) {w : τ.Carrier} (hw : emb w = z) :
            (∃ l, w = .inr (.inr (.inr (.inl l))) ∧ rIn (hbIn_true l) = z) ∨
            (∃ l, w = .inr (.inr (.inr (.inr l))) ∧ rOut (hbOut_true l) = z) := by
          rcases hemb_part w with ⟨_, _, hA⟩ | ⟨_, _, hB⟩ | ⟨_, _, hC⟩ | ⟨⟨l, rfl⟩ | ⟨l, rfl⟩, _⟩
          exacts [((mnot hzR).1 (hw ▸ hA)).elim, ((mnot hzR).2.1 (hw ▸ hB)).elim,
            ((mnot hzR).2.2 (hw ▸ hC)).elim, .inl ⟨l, rfl, hw⟩, .inr ⟨l, rfl, hw⟩]
        rcases hu with huR | huA <;> rcases hv with hvR | hvA
        · have hnoR {z : S} (hzR : z ∈ pathR S hF hsi)
              (hze : resEdge S hF hsi z v ∨ resEdge S hF hsi u z) : z ∉ Set.range emb := by
            rintro ⟨w, hw⟩; rcases hrange_R hzR hw with ⟨l, _, hzw⟩ | ⟨l, _, hzw⟩
            · have ilp := incoming_leaf_props hF hsi htri (inR l).1 (hq_memA 0) (inR l).2
              exact hze.elim (fun h ↦ (mnot hvR).1 (ilp.2.2 v (hzw ▸ h) ▸ hq_memA 0))
                (fun h ↦ ilp.2.1 u (hzw ▸ h))
            · have olp := outgoing_leaf_props hF hsi htri (hq_memA _) (outR l).1 (outR l).2
              exact hze.elim (fun h ↦ olp.2.1 v (hzw ▸ h))
                (fun h ↦ (mnot huR).1 (olp.2.2 u (hzw ▸ h) ▸ hq_memA _))
          exact ⟨fun h ↦ (hnoR huR (.inl hres) h).elim, fun h ↦ (hnoR hvR (.inr hres) h).elim⟩
        · refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hv_mem ↦ ?_⟩
          · rcases hrange_R huR hw with ⟨l, _, hzw⟩ | ⟨l, _, hzw⟩
            exacts [⟨.inl 0, ((incoming_leaf_props hF hsi htri (inR l).1 (hq_memA 0)
                (inR l).2).2.2 v (hzw ▸ hres)).symm⟩,
              ((outgoing_leaf_props hF hsi htri (hq_memA _) (outR l).1 (outR l).2).2.1 v
                (hzw ▸ hres)).elim]
          · obtain ⟨i, rfl⟩ := (hrange_A hvA).mp hv_mem
            have ilp := incoming_leaf_props hF hsi htri huR hvA hres
            have hi0 : i = 0 := by_contra fun hne ↦ by
              have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
              let k : Fin (j.1 + 1) := ⟨i.1 - 1, by have := i.isLt; omega⟩
              exact ilp.1 _ ((Fin.ext (by dsimp [k]; omega) : k.succ = i) ▸ hq_edges k)
            subst hi0; have hb : bIn = true := decide_eq_true ⟨u, huR, hres⟩
            exact ⟨.inr (.inr (.inr (.inl ⟨0, by simp [hb]⟩))),
              resEdge_left_unique hF hsi (hrIn_spec hb).2 hres⟩
        · refine ⟨fun hu_mem ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
          · obtain ⟨i, rfl⟩ := (hrange_A huA).mp hu_mem
            have olp := outgoing_leaf_props hF hsi htri huA hvR hres
            have hilast : i = ⟨j.1 + 1, Nat.lt_succ_self _⟩ := by_contra fun hne ↦ by
              have hlt : i.1 < j.1 + 1 := by
                have := i.isLt; have : i.1 ≠ j.1 + 1 := fun hv_eq ↦ hne (Fin.ext hv_eq); omega
              exact olp.1 (q (⟨i.1, hlt⟩ : Fin (j.1 + 1)).succ) (hq_edges ⟨i.1, hlt⟩)
            subst hilast; have hb : bOut = true := decide_eq_true ⟨v, hvR, hres⟩
            exact ⟨.inr (.inr (.inr (.inr ⟨0, by simp [hb]⟩))),
              resEdge_right_unique hF hsi (hrOut_spec hb).2 hres⟩
          · rcases hrange_R hvR hw with ⟨l, _, hzw⟩ | ⟨l, _, hzw⟩
            exacts [((incoming_leaf_props hF hsi htri (inR l).1 (hq_memA 0) (inR l).2).2.1 u
                (hzw ▸ hres)).elim,
              ⟨.inl ⟨j.1 + 1, Nat.lt_succ_self _⟩, ((outgoing_leaf_props hF hsi htri (hq_memA _)
                (outR l).1 (outR l).2).2.2 u (hzw ▸ hres)).symm⟩]
        · have hres_eq : u * v = pathOmega S hF hsi := hres
          rw [mem_pathA_mul_mem_pathA_eq_infty hF hsi huA hvA] at hres_eq
          exact (pathOmega_ne_pathInfty hF hsi hres_eq.symm).elim
  have hdis_C : Disjoint C (commonPart S hF hsi) := Set.disjoint_left.mpr fun _ hz ↦
    not_mem_commonPart_of_sameComponent hF hsi (not_mem_commonPart_of_part hF hsi (.inl ha₀)) hz
  have hemb_ne_e (u : τ.Carrier) : emb u ≠ e := fun heq ↦
    Set.disjoint_left.mp hdis_C (by rw [← hrange]; exact ⟨u, rfl⟩)
      (by rw [heq]; exact pathMiddle_mem_commonPart hF hsi htri)
  refine ⟨τ, emb, hemb_inj, hrange, hdis_C, fun u v ↦ ?_, fun htri' u ↦ ?_, fun htri' u ↦ ?_⟩
  · have hor := mul_eq_pathInfty_or_pathOmega_of_ne_middle hF hsi htri (hemb_ne_e u) (hemb_ne_e v)
    suffices hiff : emb u * emb v = pathOmega S hF hsi ↔ τ.isOmegaMul u v = true by
      cases hbool : τ.isOmegaMul u v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hor.resolve_right (by rw [hiff, hbool]; decide)
      · simp only [↓reduceIte]; exact hiff.mpr hbool
    have hnw := pathOmega_ne_pathInfty hF hsi
    rcases v with i₂ | k₂ | k₂ | l₂ | l₂
    · rcases u with i₁ | k₁ | k₁ | l₁ | l₁
      · simp [emb, τ, ComponentType.isOmegaMul,
          mem_pathA_mul_mem_pathA_eq_infty hF hsi (hq_memA i₁) (hq_memA i₂), hnw.symm]
      · dsimp only [emb, τ, ComponentType.isOmegaMul]; rw [decide_eq_true_iff]
        exact ⟨fun hw ↦ congrArg Fin.val
            (hq_inj (pathEdge_right_unique hF hsi htri hw (hq_edges k₁))),
          fun hik ↦ (show i₂ = k₁.succ from Fin.ext hik) ▸ hq_edges k₁⟩
      · simp [emb, τ, ComponentType.isOmegaMul, mem_pathC_mul_eq_pathInfty hF hsi (memC k₁),
          hnw.symm]
      · dsimp only [emb, τ, ComponentType.isOmegaMul]; rw [decide_eq_true_iff]
        exact ⟨fun hw ↦ congrArg Fin.val (hq_inj (resEdge_right_unique hF hsi hw (inR l₁).2)),
          fun hi ↦ (show i₂ = 0 from Fin.ext hi) ▸ (inR l₁).2⟩
      · simp only [emb, τ, ComponentType.isOmegaMul, Bool.false_eq_true, iff_false]
        exact (outgoing_leaf_props hF hsi htri (hq_memA _) (outR l₁).1 (outR l₁).2).2.1 _
    · rcases u with _ | _ | _ | _ | _ <;> simp [emb, τ, ComponentType.isOmegaMul,
        mul_mem_pathB_eq_pathInfty hF hsi _ (memB k₂), hnw.symm]
    · rcases u with i₁ | k₁ | k₁ | l₁ | l₁
      · dsimp only [emb, τ, ComponentType.isOmegaMul]; rw [← mul_assoc, decide_eq_true_iff]
        exact ⟨fun hw ↦ congrArg Fin.val
            (hq_inj (pathEdge_left_unique hF hsi htri hw (hq_edges k₂))),
          fun hik ↦ (show i₁ = k₂.castSucc from Fin.ext hik) ▸ hq_edges k₂⟩
      · simp [emb, τ, ComponentType.isOmegaMul, mem_pathB_mul_eq_pathInfty_of_notMem_pathA hF hsi
          (memB k₁) (fun hA ↦ dAC hA (memC k₂)), hnw.symm]
      · simp [emb, τ, ComponentType.isOmegaMul, mem_pathC_mul_eq_pathInfty hF hsi (memC k₁),
          hnw.symm]
      · simp [emb, τ, ComponentType.isOmegaMul, mul_mem_pathC_eq_pathInfty_of_notMem_pathA hF hsi
          (mnot (inR l₁).1).1 (memC k₂), hnw.symm]
      · simp [emb, τ, ComponentType.isOmegaMul, mul_mem_pathC_eq_pathInfty_of_notMem_pathA hF hsi
          (mnot (outR l₁).1).1 (memC k₂), hnw.symm]
    · have hno := (incoming_leaf_props hF hsi htri (inR l₂).1 (hq_memA 0) (inR l₂).2).2.1
      rcases u with _ | _ | _ | _ | _ <;>
        simp only [emb, τ, ComponentType.isOmegaMul, Bool.false_eq_true, iff_false] <;>
        exact hno _
    · rcases u with i₁ | k₁ | k₁ | l₁ | l₁
      · dsimp only [emb, τ, ComponentType.isOmegaMul]; rw [decide_eq_true_iff]
        exact ⟨fun hw ↦ congrArg Fin.val (hq_inj (resEdge_left_unique hF hsi hw (outR l₂).2)),
          fun hi ↦ (show i₁ = ⟨j.1 + 1, Nat.lt_succ_self _⟩ from Fin.ext hi) ▸ (outR l₂).2⟩
      · simp [emb, τ, ComponentType.isOmegaMul, mem_pathB_mul_eq_pathInfty_of_notMem_pathA hF hsi
          (memB k₁) (mnot (outR l₂).1).1, hnw.symm]
      · simp [emb, τ, ComponentType.isOmegaMul, mem_pathC_mul_eq_pathInfty hF hsi (memC k₁),
          hnw.symm]
      · simp only [emb, τ, ComponentType.isOmegaMul, Bool.false_eq_true, iff_false]
        exact fun hw ↦ (mnot (outR l₂).1).1
          ((incoming_leaf_props hF hsi htri (inR l₁).1 (hq_memA 0) (inR l₁).2).2.2 _ hw ▸
            hq_memA 0)
      · simp only [emb, τ, ComponentType.isOmegaMul, Bool.false_eq_true, iff_false]
        exact not_resEdge_self hF hsi _
  · change emb u * e = _; rcases u with i | k | k | l | l
    · by_cases hi : i.1 < j.1 + 1
      · simp only [τ, ComponentType.mulMiddleIdx, hi, ↓reduceDIte, emb]; rfl
      · simp only [τ, ComponentType.mulMiddleIdx, hi, ↓reduceDIte, emb]
        rw [show i = ⟨j.1 + 1, Nat.lt_succ_self _⟩ from Fin.ext (by dsimp; have := i.isLt; omega)]
        by_contra hne; obtain ⟨b, hb⟩ := (mul_pathMiddle_ne_infty_iff hF hsi htri _).mp hne
        exact hq_term b hb
    · dsimp only [emb, τ, ComponentType.mulMiddleIdx]
      rw [mul_assoc, (pathMiddle_props hF hsi htri).2.2.1, mul_pathInfty hF hsi]
    · exact mem_pathC_mul_eq_pathInfty hF hsi (memC k) e
    · exact (pathMiddle_mul_mem_pathR hF hsi htri (inR l).1).2
    · exact (pathMiddle_mul_mem_pathR hF hsi htri (outR l).1).2
  · change e * emb u = _; rcases u with i | k | k | l | l
    · by_cases hi : 0 < i.1
      · simp only [τ, ComponentType.middleMulIdx, hi, ↓reduceDIte, emb]
        let k : Fin (j.1 + 1) := ⟨i.1 - 1, by have := i.isLt; omega⟩
        exact congrArg (e * q ·) (Fin.ext (by dsimp [k]; omega) : i = k.succ)
      · simp only [τ, ComponentType.middleMulIdx, hi, ↓reduceDIte, emb]
        rw [show i = 0 from Fin.ext (by dsimp; omega)]; by_contra hne
        obtain ⟨a, ha⟩ := (pathMiddle_mul_ne_infty_iff hF hsi htri _).mp hne
        exact hq_init a ha
    · exact mul_mem_pathB_eq_pathInfty hF hsi e (memB k)
    · dsimp only [emb, τ, ComponentType.middleMulIdx]
      rw [← mul_assoc, (pathMiddle_props hF hsi htri).2.2.1, pathInfty_mul hF hsi]
    · exact (pathMiddle_mul_mem_pathR hF hsi htri (inR l).1).1
    · exact (pathMiddle_mul_mem_pathR hF hsi htri (outR l).1).1

/-- **Step 1 of `lem:path-DN-finite-lattice`**: in any finite subdirectly irreducible member of
`varietyDN N`, every `sameComponent` block outside `commonPart` admits a canonical
parameterization by one of the `4 * N + 2` types in `ComponentType N`. -/
theorem exists_componentParam_of_phiNEq [Finite S] {N : ℕ}
    (hN : SatisfiesEquation S (phiNEq N).2.1 (phiNEq N).2.2)
    {x₀ : S} (hx₀ : x₀ ∉ commonPart S hF hsi) :
    ∃ (τ : ComponentType N) (emb : τ.Carrier → S),
      IsComponentParam S hF hsi {y : S | sameComponent S hF hsi x₀ y} τ emb := by
  have hd : Disjoint {y : S | sameComponent S hF hsi x₀ y} (commonPart S hF hsi) :=
    Set.disjoint_left.mpr fun _ hz ↦ not_mem_commonPart_of_sameComponent hF hsi hx₀ hz
  obtain ⟨hx_inf, hx_om, hx_mid⟩ := (not_mem_commonPart_iff hF hsi).mp hx₀
  by_cases htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi
  · by_cases hexA : ∃ a₀ : S, sameComponent S hF hsi x₀ a₀ ∧ a₀ ∈ pathA S hF hsi
    · obtain ⟨a₀, ha₀C, ha₀A⟩ := hexA
      have hC_eq : {y : S | sameComponent S hF hsi x₀ y} =
          {y : S | sameComponent S hF hsi a₀ y} := Set.ext fun y ↦
        ⟨sameComponent_trans hF hsi (sameComponent_symm hF hsi ha₀C),
         sameComponent_trans hF hsi ha₀C⟩
      exact hC_eq ▸ aPath_isComponentParam hF hsi hN htri ha₀A
    · push Not at hexA
      have hxR : x₀ ∈ pathR S hF hsi := by
        rcases partition_of_triple hF hsi htri x₀ with rfl | rfl | rfl | hA | hB | hCs | hR
        exacts [(hx_inf rfl).elim, (hx_om rfl).elim, (hx_mid htri rfl).elim,
          (hexA x₀ (sameComponent_refl hF hsi x₀) hA).elim,
          let ⟨a, ha, b, hab⟩ := (mem_pathB_iff hF hsi htri).mp hB
          (hexA a (ha ▸ .rel _ _ (.inr (.inl ⟨htri, b, hab, rfl⟩)))
            (pathEdge_mem_left hF hsi hab)).elim,
          let ⟨b, hb, a, hab⟩ := (mem_pathC_iff hF hsi htri).mp hCs
          (hexA b (hb ▸ .rel _ _ (.inr (.inr (.inl ⟨htri, a, hab, rfl⟩))))
            (pathEdge_mem_right hF hsi hab)).elim, hR]
      have hxNL : IsNonLeafPathR S hF hsi x₀ := ⟨hxR, fun a ha ↦
        ⟨fun hra ↦ hexA a (.rel _ _ (.inr (.inr (.inr ⟨.inl hxR, .inr ha, hra⟩)))) ha,
         fun har ↦ hexA a (.symm _ _ (.rel _ _
           (.inr (.inr (.inr ⟨.inr ha, .inl hxR, har⟩))))) ha⟩⟩
      obtain ⟨k, p, hk1, hk2, hinj, hrange_res, hedges, _, hterm⟩ :=
        nonleaf_pathR_component_is_short_path hF hsi htri hxNL
      have hstep_nl {u v : S} (huv : CompStep S hF hsi u v) :
          (IsNonLeafPathR S hF hsi u → IsNonLeafPathR S hF hsi v ∧
            Relation.EqvGen (resEdge S hF hsi) u v) ∧
          (IsNonLeafPathR S hF hsi v → IsNonLeafPathR S hF hsi u ∧
            Relation.EqvGen (resEdge S hF hsi) u v) := by
        have mnot {z : S} (hz : z ∈ pathR S hF hsi) := ((mem_pathR_iff hF hsi htri).mp hz).2.2.2
        rcases huv with ⟨_, hed⟩ | ⟨_, b', hvb, rfl⟩ | ⟨_, a', hav, rfl⟩ | ⟨_, _, hres⟩
        exacts [⟨fun h ↦ ((mnot h.1).1 (pathEdge_mem_left hF hsi hed)).elim,
            fun h ↦ ((mnot h.1).1 (pathEdge_mem_right hF hsi hed)).elim⟩,
          ⟨fun h ↦ ((mnot h.1).2.1 ((mem_pathB_iff hF hsi htri).mpr ⟨_, rfl, _, hvb⟩)).elim,
            fun h ↦ ((mnot h.1).1 (pathEdge_mem_left hF hsi hvb)).elim⟩,
          ⟨fun h ↦ ((mnot h.1).2.2 ((mem_pathC_iff hF hsi htri).mpr ⟨_, rfl, _, hav⟩)).elim,
            fun h ↦ ((mnot h.1).1 (pathEdge_mem_right hF hsi hav)).elim⟩,
          ⟨fun h ↦ ⟨(isNonLeafPathR_closed hF hsi htri h).1 hres, .rel _ _ hres⟩,
            fun h ↦ ⟨(isNonLeafPathR_closed hF hsi htri h).2 hres, .rel _ _ hres⟩⟩]
      have hC_eq : {x : S | Relation.EqvGen (resEdge S hF hsi) x₀ x} =
          {y : S | sameComponent S hF hsi x₀ y} := Set.Subset.antisymm
        (fun _ hy ↦ (eqvGen_invariant_local (P := fun z ↦ IsNonLeafPathR S hF hsi z ∧
            sameComponent S hF hsi x₀ z) (fun u v huv ↦
              ⟨fun ⟨hu, hsc⟩ ↦ ⟨(isNonLeafPathR_closed hF hsi htri hu).1 huv,
                sameComponent_trans hF hsi hsc (.rel _ _ (.inr (.inr (.inr ⟨.inl hu.1,
                  .inl ((isNonLeafPathR_closed hF hsi htri hu).1 huv).1, huv⟩))))⟩,
               fun ⟨hv, hsc⟩ ↦ ⟨(isNonLeafPathR_closed hF hsi htri hv).2 huv,
                sameComponent_trans hF hsi hsc (.symm _ _ (.rel _ _ (.inr (.inr (.inr
                  ⟨.inl ((isNonLeafPathR_closed hF hsi htri hv).2 huv).1, .inl hv.1, huv⟩)))))⟩⟩)
            hy).mp ⟨hxNL, sameComponent_refl hF hsi x₀⟩ |>.2)
        (fun _ hy ↦ (eqvGen_invariant_local (P := fun z ↦ IsNonLeafPathR S hF hsi z ∧
            Relation.EqvGen (resEdge S hF hsi) x₀ z) (fun u v huv ↦
              ⟨fun ⟨hu, heqv⟩ ↦ ⟨((hstep_nl huv).1 hu).1,
                .trans _ _ _ heqv ((hstep_nl huv).1 hu).2⟩,
               fun ⟨hv, heqv⟩ ↦ ⟨((hstep_nl huv).2 hv).1,
                .trans _ _ _ heqv (.symm _ _ ((hstep_nl huv).2 hv).2)⟩⟩)
            hy).mp ⟨hxNL, .refl x₀⟩ |>.2)
      have hpR (u : Fin (k + 1)) : p u ∈ pathR S hF hsi :=
        ((eqvGen_invariant_local (P := IsNonLeafPathR S hF hsi) (fun a b hab ↦
          ⟨fun ha ↦ (isNonLeafPathR_closed hF hsi htri ha).1 hab,
           fun hb ↦ (isNonLeafPathR_closed hF hsi htri hb).2 hab⟩)
          (show p u ∈ {x : S | Relation.EqvGen (resEdge S hF hsi) x₀ x} from
            hrange_res ▸ ⟨u, rfl⟩)).mp hxNL).1
      exact shortPath_isComponentParam hF hsi N hd hk1 hk2 hinj (hrange_res.trans hC_eq) hedges
        hterm (fun u v ↦ mul_eq_pathInfty_or_pathOmega_of_ne_middle hF hsi htri
          ((mem_pathR_iff hF hsi htri).mp (hpR u)).2.2.1
          ((mem_pathR_iff hF hsi htri).mp (hpR v)).2.2.1)
        (fun htri' u ↦ ⟨(pathMiddle_mul_mem_pathR hF hsi htri' (hpR u)).2,
          (pathMiddle_mul_mem_pathR hF hsi htri' (hpR u)).1⟩)
  · obtain ⟨k, p, hk1, hk2, hinj, hrange_res, hedges, _, hterm⟩ :=
      not_triple_component_is_short_path hF hsi htri hx_inf hx_om
    have hres_not_om {a b : S} (h : resEdge S hF hsi a b) :
        (a ≠ pathInfty S hF hsi ∧ a ≠ pathOmega S hF hsi) ∧
        (b ≠ pathInfty S hF hsi ∧ b ≠ pathOmega S hF hsi) := by
      have hnw := pathOmega_ne_pathInfty hF hsi; have hm : a * b = pathOmega S hF hsi := h
      exact ⟨⟨fun ha ↦ hnw (by rw [ha, pathInfty_mul hF hsi] at hm; exact hm.symm),
        fun ha ↦ hnw (by rw [ha, pathOmega_mul hF hsi] at hm; exact hm.symm)⟩,
       ⟨fun hb ↦ hnw (by rw [hb, mul_pathInfty hF hsi] at hm; exact hm.symm),
        fun hb ↦ hnw (by rw [hb, mul_pathOmega hF hsi] at hm; exact hm.symm)⟩⟩
    have hC_eq : {x : S | Relation.EqvGen (resEdge S hF hsi) x₀ x} =
        {y : S | sameComponent S hF hsi x₀ y} := Set.Subset.antisymm
      (fun _ hy ↦ (eqvGen_invariant_local (P := sameComponent S hF hsi x₀) (fun u v huv ↦ by
        obtain ⟨hu, hv⟩ := hres_not_om huv
        have hst : sameComponent S hF hsi u v := .rel _ _ (.inr (.inr (.inr
          ⟨.inl ((mem_pathR_iff_of_not_triple hF hsi htri).mpr hu),
           .inl ((mem_pathR_iff_of_not_triple hF hsi htri).mpr hv), huv⟩)))
        exact ⟨fun h ↦ sameComponent_trans hF hsi h hst,
          fun h ↦ sameComponent_trans hF hsi h (sameComponent_symm hF hsi hst)⟩)
        hy).mp (sameComponent_refl hF hsi x₀))
      (fun _ hy ↦ (eqvGen_invariant_local (P := Relation.EqvGen (resEdge S hF hsi) x₀)
        (fun u v huv ↦ by
          rcases huv with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, _, hres⟩
          exacts [(htri ht).elim, (htri ht).elim, (htri ht).elim,
            ⟨fun h ↦ .trans _ _ _ h (.rel _ _ hres),
             fun h ↦ .trans _ _ _ h (.symm _ _ (.rel _ _ hres))⟩]) hy).mp (.refl x₀))
    exact shortPath_isComponentParam hF hsi N hd hk1 hk2 hinj (hrange_res.trans hC_eq) hedges
      hterm (fun _ _ ↦ or_iff_not_imp_left.mpr (mul_eq_pathOmega_of_not_triple hF hsi htri))
      (fun ht _ ↦ (htri ht).elim)

end ComponentParamTransfer

end BoundedComponentTypes

/-! ### Steps 2 & 3: Binary-Code Rees Quotient Reduction for Repeated Components -/

section RepeatedComponentReduction

variable {S : Type u} [AddIdempSemiring S]
  (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
  (hsi : IsSubdirectlyIrreducible addIdempSemiring S)

private lemma mul_eq_pathInfty_of_not_sameComponent_commonPart {x y : S}
    (hx : x ∉ commonPart S hF hsi) (hy : y ∉ commonPart S hF hsi)
    (hnot : ¬ sameComponent S hF hsi x y) : x * y = pathInfty S hF hsi := by
  obtain ⟨hx1, hx2, hx3⟩ := (not_mem_commonPart_iff hF hsi).mp hx
  obtain ⟨hy1, hy2, hy3⟩ := (not_mem_commonPart_iff hF hsi).mp hy
  exact mul_eq_pathInfty_of_not_sameComponent hF hsi hx1 hx2 hx3 hy1 hy2 hy3 hnot

/-- **Steps 2 & 3 of `lem:path-DN-finite-lattice`**: if a component type `τ : ComponentType N`
occurs `r ≥ 3` times in a subdirectly irreducible `F`-semiring `S`, then `S` is isomorphic to a
Rees ideal quotient of a subsemiring of a finite power of the proper subsemiring `S_red` obtained
by deleting the third copy, hence `bundled S ∈ variety S_red`. -/
theorem repeatedComponent_mem_variety_subsemiringWithoutComponent
    {N r : ℕ} (hr : 3 ≤ r) {τ : ComponentType N} {rep : Fin r → S}
    (hrep_notK : ∀ i : Fin r, rep i ∉ commonPart S hF hsi)
    (hrep_sep : ∀ {i j : Fin r}, i ≠ j → ¬ sameComponent S hF hsi (rep i) (rep j))
    {emb : Fin r → τ.Carrier → S}
    (hp : ∀ i : Fin r,
      IsComponentParam S hF hsi {y : S | sameComponent S hF hsi (rep i) y} τ (emb i)) :
    bundled S ∈
      AddIdempSemiring.variety
        (subsemiringWithoutComponent hF hsi (hrep_notK ⟨2, by omega⟩)) := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩; let i₁ : Fin r := ⟨1, by omega⟩
  let i₂ : Fin r := ⟨2, by omega⟩
  let K := commonPart S hF hsi; let inf := pathInfty S hF hsi
  let C : Fin r → Set S := fun i ↦ {y : S | sameComponent S hF hsi (rep i) y}
  let D (x₀ : S) : Set S := {y : S | sameComponent S hF hsi x₀ y} ∪ K
  let S_red := subsemiringWithoutComponent hF hsi (hrep_notK i₂)
  let sel (i t : Fin r) : Fin r := if t = i then i₁ else i₀
  have hsel_ne_two (i t : Fin r) : sel i t ≠ i₂ := by
    dsimp only [sel]; split_ifs <;> intro h <;> have := congrArg Fin.val h <;>
      dsimp [i₀, i₁, i₂] at this <;> omega
  have hC_uniq {i j : Fin r} {s : S} (hi : s ∈ C i) (hj : s ∈ C j) : i = j :=
    by_contra fun h ↦ hrep_sep h (sameComponent_trans hF hsi hi (sameComponent_symm hF hsi hj))
  have hC_notK {i : Fin r} {s : S} (hs : s ∈ C i) : s ∉ K :=
    Set.disjoint_left.mp (hp i).disjoint_common hs
  let φ (t : Fin r) (s : S) : S :=
    if hs : ∃ i : Fin r, s ∈ C i then
      transferComponent hF hsi (emb (sel hs.choose t)) (hp hs.choose) s
    else s
  have hφ_C {i : Fin r} (t : Fin r) {s : S} (hs : s ∈ C i) :
      φ t s = transferComponent hF hsi (emb (sel i t)) (hp i) s := by
    dsimp only [φ]; split_ifs with hex
    · obtain rfl : hex.choose = i := hC_uniq hex.choose_spec hs; rfl
    · exact (hex ⟨i, hs⟩).elim
  have hφ_notC (t : Fin r) {s : S} (hs : ¬ ∃ k : Fin r, s ∈ C k) : φ t s = s := by
    dsimp only [φ]; simp only [hs, ↓reduceDIte]
  have hφ_K (t : Fin r) {s : S} (hs : s ∈ K) : φ t s = s :=
    hφ_notC t fun ⟨_, hk⟩ ↦ hC_notK hk hs
  have hφ_mem_C {i : Fin r} (t : Fin r) {s : S} (hs : s ∈ C i) : φ t s ∈ C (sel i t) := by
    obtain ⟨u, rfl⟩ : s ∈ Set.range (emb i) := by rw [(hp i).range_eq]; exact hs
    rw [hφ_C t hs, transferComponent_emb]
    change emb (sel i t) u ∈ {y | sameComponent S hF hsi (rep (sel i t)) y}
    rw [← (hp (sel i t)).range_eq]; exact ⟨u, rfl⟩
  have hφ_notK (t : Fin r) {s : S} (hs : s ∉ K) : φ t s ∉ K := by
    by_cases hc : ∃ k : Fin r, s ∈ C k
    · obtain ⟨k, hk⟩ := hc; exact hC_notK (hφ_mem_C t hk)
    · rwa [hφ_notC t hc]
  have hφ_S_red (t : Fin r) (s : S) : φ t s ∈ S_red := by
    rw [mem_subsemiringWithoutComponent_iff]
    by_cases hs : ∃ k : Fin r, s ∈ C k
    · obtain ⟨k, hk⟩ := hs; exact fun hc ↦ hsel_ne_two k t (hC_uniq (hφ_mem_C t hk) hc)
    · rw [hφ_notC t hs]; exact fun hc ↦ hs ⟨i₂, hc⟩
  have hφ_eq_infty_iff (t : Fin r) (s : S) : φ t s = inf ↔ s = inf := by
    refine ⟨fun h ↦ by_contra fun hne ↦ ?_, ?_⟩
    · by_cases hs : ∃ k : Fin r, s ∈ C k
      · obtain ⟨k, hk⟩ := hs; exact hC_notK (hφ_mem_C t hk) (h ▸ pathInfty_mem_commonPart hF hsi)
      · exact hne ((hφ_notC t hs).symm.trans h)
    · rintro rfl; exact hφ_K t (pathInfty_mem_commonPart hF hsi)
  have hφ_comp_ops {x₀ : S} (hx₀ : x₀ ∉ K) (t : Fin r) :
      Set.InjOn (φ t) (D x₀) ∧
      (∀ x ∈ D x₀, ∀ y ∈ D x₀, φ t (x + y) = φ t x + φ t y) ∧
      (∀ x ∈ D x₀, ∀ y ∈ D x₀, φ t (x * y) = φ t x * φ t y) := by
    by_cases hxC : ∃ i : Fin r, x₀ ∈ C i
    · obtain ⟨i, hi⟩ := hxC
      have hD_eq : D x₀ = C i ∪ K := congrArg (· ∪ K) <| Set.ext fun y ↦
        ⟨sameComponent_trans hF hsi hi,
         sameComponent_trans hF hsi (sameComponent_symm hF hsi hi)⟩
      rw [hD_eq]
      have heq_tr {z : S} (hz : z ∈ C i ∪ K) :
          φ t z = transferComponent hF hsi (emb (sel i t)) (hp i) z :=
        hz.elim (hφ_C t) fun hK ↦
          (hφ_K t hK).trans (transferComponent_mem_commonPart hF hsi _ (hp i) hK).symm
      have htr := transferComponent_preserves_ops hF hsi (hp i) (hp (sel i t))
      refine ⟨fun x hx y hy hxy ↦ htr.1 hx hy ((heq_tr hx).symm.trans (hxy.trans (heq_tr hy))),
        fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
      · have hm : x + y ∈ C i ∪ K := (componentSubsemiring hF hsi (rep i)).fun_mem
          addIdempAddFunc ![x, y] fun l ↦ by fin_cases l <;> [exact hx; exact hy]
        rw [heq_tr hm, heq_tr hx, heq_tr hy, htr.2.2.1 x hx y hy]
      · have hm : x * y ∈ C i ∪ K := (componentSubsemiring hF hsi (rep i)).fun_mem
          addIdempMulFunc ![x, y] fun l ↦ by fin_cases l <;> [exact hx; exact hy]
        rw [heq_tr hm, heq_tr hx, heq_tr hy, htr.2.2.2 x hx y hy]
    · have hnotC {z : S} (hz : z ∈ D x₀) : ¬ ∃ k : Fin r, z ∈ C k := fun ⟨k, hk⟩ ↦ hz.elim
        (fun hxz ↦ hxC ⟨k, sameComponent_trans hF hsi hk (sameComponent_symm hF hsi hxz)⟩)
        (hC_notK hk)
      refine ⟨fun x hx y hy hxy ↦ by rwa [hφ_notC t (hnotC hx), hφ_notC t (hnotC hy)] at hxy,
        fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
      · have hm : x + y ∈ D x₀ := (componentSubsemiring hF hsi x₀).fun_mem
          addIdempAddFunc ![x, y] fun l ↦ by fin_cases l <;> [exact hx; exact hy]
        rw [hφ_notC t (hnotC hm), hφ_notC t (hnotC hx), hφ_notC t (hnotC hy)]
      · have hm : x * y ∈ D x₀ := (componentSubsemiring hF hsi x₀).fun_mem
          addIdempMulFunc ![x, y] fun l ↦ by fin_cases l <;> [exact hx; exact hy]
        rw [hφ_notC t (hnotC hm), hφ_notC t (hnotC hx), hφ_notC t (hnotC hy)]
  have hφ_sep_diff {s₁ s₂ : S} (hs₁ : s₁ ∉ K) (hs₂ : s₂ ∉ K)
      (hnot : ¬ sameComponent S hF hsi s₁ s₂) :
      ∃ t : Fin r, φ t s₁ ∉ K ∧ φ t s₂ ∉ K ∧ ¬ sameComponent S hF hsi (φ t s₁) (φ t s₂) := by
    by_cases hc₁ : ∃ i : Fin r, s₁ ∈ C i <;> by_cases hc₂ : ∃ j : Fin r, s₂ ∈ C j
    · obtain ⟨i, hi⟩ := hc₁; obtain ⟨j, hj⟩ := hc₂
      have hij : i ≠ j := fun heq ↦ hnot
        (sameComponent_trans hF hsi (sameComponent_symm hF hsi hi) (heq ▸ hj))
      refine ⟨i, hφ_notK i hs₁, hφ_notK i hs₂, fun hsc ↦ ?_⟩
      have hm1 : φ i s₁ ∈ C i₁ := by simpa [sel] using hφ_mem_C i hi
      have hm2 : φ i s₂ ∈ C i₀ := by simpa [sel, hij] using hφ_mem_C i hj
      exact absurd (congrArg Fin.val (hC_uniq (sameComponent_trans hF hsi hm1 hsc) hm2))
        (by dsimp [i₀, i₁]; omega)
    · obtain ⟨i, hi⟩ := hc₁
      refine ⟨i₀, hφ_notK i₀ hs₁, hφ_notK i₀ hs₂, fun hsc ↦ hc₂ ⟨sel i i₀, ?_⟩⟩
      rw [hφ_notC i₀ hc₂] at hsc; exact sameComponent_trans hF hsi (hφ_mem_C i₀ hi) hsc
    · obtain ⟨j, hj⟩ := hc₂
      refine ⟨i₀, hφ_notK i₀ hs₁, hφ_notK i₀ hs₂, fun hsc ↦ hc₁ ⟨sel j i₀, ?_⟩⟩
      rw [hφ_notC i₀ hc₁] at hsc
      exact sameComponent_trans hF hsi (hφ_mem_C i₀ hj) (sameComponent_symm hF hsi hsc)
    · refine ⟨i₀, hφ_notK i₀ hs₁, hφ_notK i₀ hs₂, ?_⟩; rwa [hφ_notC i₀ hc₁, hφ_notC i₀ hc₂]
  have hpair (s₁ s₂ : S) :
      (∃ x₀ ∉ K, s₁ ∈ D x₀ ∧ s₂ ∈ D x₀) ∨
        (s₁ ∉ K ∧ s₂ ∉ K ∧ ¬ sameComponent S hF hsi s₁ s₂) := by
    by_cases h1 : s₁ ∈ K <;> by_cases h2 : s₂ ∈ K
    · exact .inl ⟨rep i₀, hrep_notK i₀, .inr h1, .inr h2⟩
    · exact .inl ⟨s₂, h2, .inr h1, .inl (sameComponent_refl hF hsi s₂)⟩
    · exact .inl ⟨s₁, h1, .inl (sameComponent_refl hF hsi s₁), .inr h2⟩
    · exact (em (sameComponent S hF hsi s₁ s₂)).elim
        (fun hsc ↦ .inl ⟨s₁, h1, .inl (sameComponent_refl hF hsi s₁), .inl hsc⟩)
        (fun hsc ↦ .inr ⟨h1, h2, hsc⟩)
  let ι (s : S) : ULift.{u} (Fin r) → S_red := fun t ↦ ⟨φ t.down s, hφ_S_red t.down s⟩
  have hι_inj : Function.Injective ι := fun s₁ s₂ heq ↦ by
    have hcoord (t : Fin r) : φ t s₁ = φ t s₂ := congrArg Subtype.val (congrFun heq ⟨t⟩)
    rcases hpair s₁ s₂ with ⟨x₀, hx₀, hs₁, hs₂⟩ | ⟨hs₁, hs₂, hnot⟩
    · exact (hφ_comp_ops hx₀ i₀).1 hs₁ hs₂ (hcoord i₀)
    · obtain ⟨t, _, _, hnot'⟩ := hφ_sep_diff hs₁ hs₂ hnot
      exact (hnot' (hcoord t ▸ sameComponent_refl hF hsi _)).elim
  have hι_add (s₁ s₂ : S) :
      (s₁ + s₂ ≠ inf → ι s₁ + ι s₂ = ι (s₁ + s₂)) ∧
      (s₁ + s₂ = inf → ∃ t : Fin r, ((ι s₁ + ι s₂) ⟨t⟩).1 = inf) := by
    rcases hpair s₁ s₂ with ⟨x₀, hx₀, hs₁, hs₂⟩ | ⟨hs₁, hs₂, hnot⟩
    · refine ⟨fun _ ↦ funext fun _ ↦ Subtype.ext ((hφ_comp_ops hx₀ _).2.1 s₁ hs₁ s₂ hs₂).symm,
        fun hinf ↦ ⟨i₀, ?_⟩⟩
      change φ i₀ s₁ + φ i₀ s₂ = _
      rw [← (hφ_comp_ops hx₀ i₀).2.1 s₁ hs₁ s₂ hs₂, hinf,
        hφ_K i₀ (pathInfty_mem_commonPart hF hsi)]
    · obtain ⟨t, _, _, hnot'⟩ := hφ_sep_diff hs₁ hs₂ hnot
      exact ⟨fun h ↦ (h (add_eq_pathInfty_of_ne hF hsi
          fun he ↦ hnot (he ▸ sameComponent_refl hF hsi s₁))).elim,
        fun _ ↦ ⟨t, add_eq_pathInfty_of_ne hF hsi
          fun he : φ t s₁ = φ t s₂ ↦ hnot' (he ▸ sameComponent_refl hF hsi _)⟩⟩
  have hι_mul (s₁ s₂ : S) :
      (s₁ * s₂ ≠ inf → ι s₁ * ι s₂ = ι (s₁ * s₂)) ∧
      (s₁ * s₂ = inf → ∃ t : Fin r, ((ι s₁ * ι s₂) ⟨t⟩).1 = inf) := by
    rcases hpair s₁ s₂ with ⟨x₀, hx₀, hs₁, hs₂⟩ | ⟨hs₁, hs₂, hnot⟩
    · refine ⟨fun _ ↦ funext fun _ ↦ Subtype.ext ((hφ_comp_ops hx₀ _).2.2 s₁ hs₁ s₂ hs₂).symm,
        fun hinf ↦ ⟨i₀, ?_⟩⟩
      change φ i₀ s₁ * φ i₀ s₂ = _
      rw [← (hφ_comp_ops hx₀ i₀).2.2 s₁ hs₁ s₂ hs₂, hinf,
        hφ_K i₀ (pathInfty_mem_commonPart hF hsi)]
    · obtain ⟨t, h1', h2', hnot'⟩ := hφ_sep_diff hs₁ hs₂ hnot
      exact ⟨fun h ↦
          (h (mul_eq_pathInfty_of_not_sameComponent_commonPart hF hsi hs₁ hs₂ hnot)).elim,
        fun _ ↦ ⟨t, mul_eq_pathInfty_of_not_sameComponent_commonPart hF hsi h1' h2' hnot'⟩⟩
  let SubC : addIdempSemiring.Substructure (ULift.{u} (Fin r) → S_red) :=
    Substructure.closure addIdempSemiring (Set.range ι)
  let _ : AddIdempSemiring SubC :=
    { add := fun x y ↦ ⟨x.1 + y.1, SubC.fun_mem addIdempAddFunc ![x.1, y.1]
        fun l ↦ by fin_cases l <;> [exact x.2; exact y.2]⟩
      add_assoc := fun x y z ↦ Subtype.ext (add_assoc x.1 y.1 z.1)
      add_comm := fun x y ↦ Subtype.ext (add_comm x.1 y.1)
      add_self := fun x ↦ Subtype.ext (add_self x.1)
      mul := fun x y ↦ ⟨x.1 * y.1, SubC.fun_mem addIdempMulFunc ![x.1, y.1]
        fun l ↦ by fin_cases l <;> [exact x.2; exact y.2]⟩
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
      left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.1 y.1 z.1)
      right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.1 y.1 z.1) }
  let ιC (s : S) : SubC := ⟨ι s, Substructure.subset_closure ⟨s, rfl⟩⟩
  let I : Set SubC := {v : SubC | ∃ t : Fin r, (v.1 ⟨t⟩).1 = inf}
  have hιC_mem_I_iff (s : S) : ιC s ∈ I ↔ s = inf :=
    ⟨fun ⟨t, ht⟩ ↦ (hφ_eq_infty_iff t s).mp ht, fun hs ↦ ⟨i₀, (hφ_eq_infty_iff i₀ s).mpr hs⟩⟩
  have hI_filter : IsIdealFilter I :=
    { nonempty := ⟨ιC inf, (hιC_mem_I_iff _).mpr rfl⟩
      mul_mem_left := fun a _ ⟨t, ht⟩ ↦ ⟨t, by
        change (a.1 ⟨t⟩).1 * _ = _; rw [ht, mul_pathInfty hF hsi]⟩
      mul_mem_right := fun _ ⟨t, ht⟩ b ↦ ⟨t, by
        change _ * (b.1 ⟨t⟩).1 = _; rw [ht, pathInfty_mul hF hsi]⟩
      add_mem_right := fun _ ⟨t, ht⟩ b ↦ ⟨t, by
        change _ + (b.1 ⟨t⟩).1 = _; rw [ht, pathInfty_add hF hsi]⟩ }
  let Good : addIdempSemiring.Substructure (ULift.{u} (Fin r) → S_red) :=
    { carrier := {w | (∃ t : Fin r, (w ⟨t⟩).1 = inf) ∨ ∃ s : S, s ≠ inf ∧ w = ι s}
      fun_mem := fun {n} f z hz ↦ by
        cases f with
        | add =>
          change (∃ t : Fin r, ((z 0 + z 1) ⟨t⟩).1 = inf) ∨ ∃ s : S, s ≠ inf ∧ z 0 + z 1 = ι s
          rcases hz 0 with ⟨t, ht⟩ | ⟨s₁, _, hs₁⟩
          · exact .inl ⟨t, by change (z 0 ⟨t⟩).1 + (z 1 ⟨t⟩).1 = _; rw [ht, pathInfty_add hF hsi]⟩
          · rcases hz 1 with ⟨t, ht⟩ | ⟨s₂, _, hs₂⟩
            · exact .inl ⟨t, by change _ + (z 1 ⟨t⟩).1 = _; rw [ht, add_pathInfty hF hsi]⟩
            · rw [hs₁, hs₂]; exact (em (s₁ + s₂ = inf)).elim
                (fun h ↦ .inl ((hι_add s₁ s₂).2 h))
                (fun h ↦ .inr ⟨s₁ + s₂, h, (hι_add s₁ s₂).1 h⟩)
        | mul =>
          change (∃ t : Fin r, ((z 0 * z 1) ⟨t⟩).1 = inf) ∨ ∃ s : S, s ≠ inf ∧ z 0 * z 1 = ι s
          rcases hz 0 with ⟨t, ht⟩ | ⟨s₁, _, hs₁⟩
          · exact .inl ⟨t, by change (z 0 ⟨t⟩).1 * (z 1 ⟨t⟩).1 = _; rw [ht, pathInfty_mul hF hsi]⟩
          · rcases hz 1 with ⟨t, ht⟩ | ⟨s₂, _, hs₂⟩
            · exact .inl ⟨t, by change _ * (z 1 ⟨t⟩).1 = _; rw [ht, mul_pathInfty hF hsi]⟩
            · rw [hs₁, hs₂]; exact (em (s₁ * s₂ = inf)).elim
                (fun h ↦ .inl ((hι_mul s₁ s₂).2 h))
                (fun h ↦ .inr ⟨s₁ * s₂, h, (hι_mul s₁ s₂).1 h⟩) }
  have hSubC_le : SubC ≤ Good := Substructure.closure_le.mpr fun _ ⟨s, hs⟩ ↦ by
    subst hs; exact (em (s = inf)).elim
      (fun h ↦ .inl ⟨i₀, (hφ_eq_infty_iff i₀ s).mpr h⟩) (fun h ↦ .inr ⟨s, h, rfl⟩)
  let c := idealCongruence hI_filter
  let Q : Type u := IdealQuotient hI_filter
  let qmkHom := @Congruence.quotMk _ _ toStructure c
  let qmk : SubC → Q := qmkHom
  have hqmk_eq (x y : SubC) : qmk x = qmk y ↔ x = y ∨ (x ∈ I ∧ y ∈ I) :=
    idealQuotMk_eq_iff hI_filter
  have hqmk_surj : Function.Surjective qmk := @Congruence.quotMk_surjective _ _ toStructure c
  let π (s : S) : Q := qmk (ιC s)
  have hπ_bij : Function.Bijective π :=
    ⟨fun s₁ s₂ h ↦ ((hqmk_eq _ _).mp h).elim (fun heq ↦ hι_inj (congrArg Subtype.val heq))
      fun ⟨h1, h2⟩ ↦ ((hιC_mem_I_iff s₁).mp h1).trans ((hιC_mem_I_iff s₂).mp h2).symm,
     fun q ↦ let ⟨v, hv⟩ := hqmk_surj q; hv ▸ (hSubC_le v.2).elim
      (fun hvI ↦ ⟨inf, (hqmk_eq _ _).mpr (.inr ⟨(hιC_mem_I_iff _).mpr rfl, hvI⟩)⟩)
      fun ⟨s, _, hs⟩ ↦ ⟨s, congrArg qmk (Subtype.ext hs.symm)⟩⟩
  let _ : AddIdempSemiring Q := instAddIdempSemiringIdealQuotient hI_filter
  have hQ_str : toStructure (S := Q) = @Congruence.instStructureQuotient _ _ toStructure c :=
    toStructure_idealQuotient_eq hI_filter
  have hqmk_op (f : addIdempSemiring.Functions 2) (x y : SubC) :
      qmk ((toStructure (S := SubC)).funMap f ![x, y]) =
        (toStructure (S := Q)).funMap f (qmk ∘ ![x, y]) := by
    have h1 := @Hom.map_fun' _ _ _ toStructure _ qmkHom 2 f ![x, y]
    have h2 : (@Congruence.instStructureQuotient _ _ toStructure c).funMap f (qmk ∘ ![x, y]) =
        (toStructure (S := Q)).funMap f (qmk ∘ ![x, y]) := by rw [hQ_str]
    exact h1.trans h2
  have hqmk_add (x y : SubC) : qmk (x + y) = qmk x + qmk y := hqmk_op addIdempAddFunc x y
  have hqmk_mul (x y : SubC) : qmk (x * y) = qmk x * qmk y := hqmk_op addIdempMulFunc x y
  have hπ_add (s₁ s₂ : S) : π (s₁ + s₂) = π s₁ + π s₂ := by
    dsimp only [π]; rw [← hqmk_add]
    exact (em (s₁ + s₂ = inf)).elim
      (fun h ↦ (hqmk_eq _ _).mpr (.inr ⟨(hιC_mem_I_iff _).mpr h, (hι_add s₁ s₂).2 h⟩))
      fun h ↦ congrArg qmk (Subtype.ext ((hι_add s₁ s₂).1 h).symm)
  have hπ_mul (s₁ s₂ : S) : π (s₁ * s₂) = π s₁ * π s₂ := by
    dsimp only [π]; rw [← hqmk_mul]
    exact (em (s₁ * s₂ = inf)).elim
      (fun h ↦ (hqmk_eq _ _).mpr (.inr ⟨(hιC_mem_I_iff _).mpr h, (hι_mul s₁ s₂).2 h⟩))
      fun h ↦ congrArg qmk (Subtype.ext ((hι_mul s₁ s₂).1 h).symm)
  let bijπ := _root_.Equiv.ofBijective π hπ_bij
  let eSQ := mkEquiv (S := S) (T := Q) bijπ hπ_add hπ_mul
  let qToS := @Language.Equiv.toHom _ Q S toStructure toStructure
    (@Language.Equiv.symm _ S Q toStructure toStructure eSQ)
  have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_variety S_red)
  have hP_var :
      Bundled.of (c := addIdempSemiring.Structure) (∀ _ : ULift.{u} (Fin r), bundled S_red) ∈
        AddIdempSemiring.variety S_red :=
    hcl.2.2 (pi_mem_classP fun _ ↦ subset_classHSP _ (Set.mem_singleton _))
  have hSubC_var : bundled SubC ∈ AddIdempSemiring.variety S_red :=
    hcl.2.1 ⟨Bundled.of (c := addIdempSemiring.Structure)
        (∀ _ : ULift.{u} (Fin r), bundled S_red), hP_var,
      ⟨{ toFun := Subtype.val, inj' := Subtype.val_injective,
         map_fun' := fun {_} f _ ↦ by cases f <;> rfl,
         map_rel' := fun {_} r _ ↦ Empty.elim r }⟩⟩
  exact hcl.1 ⟨bundled Q, hcl.1 ⟨bundled SubC, hSubC_var,
    mkHom (S := SubC) (T := Q) qmk (hqmk_op addIdempAddFunc) (hqmk_op addIdempMulFunc),
    hqmk_surj⟩, qToS, bijπ.symm.surjective⟩

end RepeatedComponentReduction

/-! ### Steps 4 & 5: Critical Algebras, Uniform Bound, and Finite Subvariety Lattice -/

section CriticalAlgebrasAndFiniteLattice

/-- The class of proper subsemirings and proper homomorphic images of an ai-semiring `S`. -/
def properSubsemiringsAndQuotients (S : Type u) [AddIdempSemiring S] :
    Set (Bundled.{u} addIdempSemiring.Structure) :=
  {B : Bundled.{u} addIdempSemiring.Structure |
    (∃ e : B ↪[addIdempSemiring] S, ¬ Function.Surjective e) ∨
      (∃ f : S →[addIdempSemiring] B, Function.Surjective f ∧ ¬ Function.Injective f)}

theorem properSubsemiringsAndQuotients_def (S : Type u) [AddIdempSemiring S] :
    properSubsemiringsAndQuotients S =
      {B : Bundled.{u} addIdempSemiring.Structure |
        (∃ e : B ↪[addIdempSemiring] S, ¬ Function.Surjective e) ∨
          (∃ f : S →[addIdempSemiring] B, Function.Surjective f ∧ ¬ Function.Injective f)} := by
  rfl

@[simp] theorem mem_properSubsemiringsAndQuotients_iff (S : Type u) [AddIdempSemiring S]
    {B : Bundled.{u} addIdempSemiring.Structure} :
    B ∈ properSubsemiringsAndQuotients S ↔
      (∃ e : B ↪[addIdempSemiring] S, ¬ Function.Surjective e) ∨
        (∃ f : S →[addIdempSemiring] B, Function.Surjective f ∧ ¬ Function.Injective f) := by rfl

/-- A finite ai-semiring `S` is *critical* if it does not belong to the variety generated by its
proper subsemirings and proper homomorphic images. -/
def IsCriticalFiniteSemiring (S : Type u) [AddIdempSemiring S] : Prop :=
  Finite S ∧ bundled S ∉ classHSP.{0, 0, u} (properSubsemiringsAndQuotients S)

theorem isCriticalFiniteSemiring_def (S : Type u) [AddIdempSemiring S] :
    IsCriticalFiniteSemiring S =
      (Finite S ∧ bundled S ∉ classHSP.{0, 0, u} (properSubsemiringsAndQuotients S)) := by rfl

theorem isCriticalFiniteSemiring_iff {S : Type u} [AddIdempSemiring S] :
    IsCriticalFiniteSemiring S ↔
      Finite S ∧ bundled S ∉ classHSP.{0, 0, u} (properSubsemiringsAndQuotients S) := by rfl

/-- Every critical finite ai-semiring is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_of_isCriticalFiniteSemiring
    {S : Type u} [AddIdempSemiring S] (hcrit : IsCriticalFiniteSemiring S) :
    IsSubdirectlyIrreducible addIdempSemiring S := by
  by_contra hnot
  have hfac (i : BirkhoffIdx addIdempSemiring S) :
      Bundled.of (c := addIdempSemiring.Structure) i.1.Quotient ∈
        properSubsemiringsAndQuotients S := by
    have hne_bot : i.1 ≠ ⊥ := fun hb ↦ hnot (isSubdirectlyIrreducible_iff.mpr (hb ▸ i.2))
    exact .inr ⟨i.1.quotMk, i.1.quotMk_surjective, fun hinj ↦ hne_bot <| Congruence.ext fun x y ↦
      ⟨fun hxy ↦ Congruence.bot_rel.mpr (hinj (i.1.quotMk_eq_iff.mpr hxy)),
       fun hxy ↦ Congruence.bot_rel.mp hxy ▸ i.1.refl x⟩⟩
  exact hcrit.2 (subset_classH _ ⟨_, pi_mem_classP hfac,
    ⟨birkhoffSubdirectEmbedding addIdempSemiring S⟩⟩)

private lemma finite_and_natCard_lt_of_mem_properSubsemiringsAndQuotients
    {S : Type u} [AddIdempSemiring S] [Finite S] {B : Bundled.{u} addIdempSemiring.Structure}
    (hB : B ∈ properSubsemiringsAndQuotients S) : Finite B ∧ Nat.card B < Nat.card S := by
  let _ := Fintype.ofFinite S
  rcases hB with ⟨e, hns⟩ | ⟨f, hsurj, hni⟩
  · have hfin : Finite B := Finite.of_injective e e.injective; let _ := Fintype.ofFinite B
    refine ⟨hfin, ?_⟩; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact lt_of_le_of_ne (Fintype.card_le_of_injective e e.injective) fun heq ↦
      hns ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, heq⟩).2
  · have hfin : Finite B := Finite.of_surjective f hsurj; let _ := Fintype.ofFinite B
    refine ⟨hfin, ?_⟩; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact lt_of_le_of_ne (Fintype.card_le_of_surjective f hsurj) fun heq ↦
      hni ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, heq.symm⟩).1

/-- **Step 4 of `lem:path-DN-finite-lattice`**: every critical finite member of `varietyDN N` has
cardinality at most `3 + 2 * (4 * N + 2) * (3 * N + 3)`. -/
theorem natCard_le_of_isCriticalFiniteSemiring_varietyDN {N : ℕ}
    {S : Type} [AddIdempSemiring S] [Finite S]
    (hS : bundled S ∈ varietyDN N) (hcrit : IsCriticalFiniteSemiring S) :
    Nat.card S ≤ 3 + 2 * (4 * N + 2) * (3 * N + 3) := by
  classical
  have hsi := isSubdirectlyIrreducible_of_isCriticalFiniteSemiring hcrit
  have hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2 :=
    satisfies_fRelAxioms_of_mem_varietyF (varietyDN_subset_varietyF N hS)
  have hN : SatisfiesEquation S (phiNEq N).2.1 (phiNEq N).2.2 :=
    satisfies_phiNEq_of_mem_varietyDN hS
  let Out := {x : S // x ∉ commonPart S hF hsi}
  let setoidOut : Setoid Out :=
    ⟨fun a b ↦ sameComponent S hF hsi a.1 b.1, fun a ↦ sameComponent_refl hF hsi a.1,
     fun h ↦ sameComponent_symm hF hsi h, fun h1 h2 ↦ sameComponent_trans hF hsi h1 h2⟩
  let Blk := Quotient setoidOut; let _ := Fintype.ofFinite Blk
  let repB (b : Blk) : Out := b.out
  have hparam (b : Blk) := exists_componentParam_of_phiNEq hF hsi hN (repB b).2
  let τOf (b : Blk) : ComponentType N := (hparam b).choose
  let embOf (b : Blk) : (τOf b).Carrier → S := (hparam b).choose_spec.choose
  have hpB (b : Blk) : IsComponentParam S hF hsi
      {y : S | sameComponent S hF hsi (repB b).1 y} (τOf b) (embOf b) :=
    (hparam b).choose_spec.choose_spec
  have hfib_le (τ : ComponentType N) : Fintype.card {b : Blk // τOf b = τ} ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ Fintype.card {b : Blk // τOf b = τ} := by omega
    let e3 (i : Fin 3) : {b : Blk // τOf b = τ} := (Fintype.equivFin _).symm (Fin.castLE h3 i)
    have he3_inj : Function.Injective e3 :=
      (Fintype.equivFin _).symm.injective.comp (Fin.castLE_injective h3)
    have hsep {i j : Fin 3} (hij : i ≠ j) :
        ¬ sameComponent S hF hsi (repB (e3 i).1).1 (repB (e3 j).1).1 := fun hsc ↦
      hij (he3_inj (Subtype.ext (by
        rw [← Quotient.out_eq (e3 i).1, ← Quotient.out_eq (e3 j).1]; exact Quotient.sound hsc)))
    have hp3 (i : Fin 3) : ∃ emb_i : τ.Carrier → S,
        IsComponentParam S hF hsi
          {y : S | sameComponent S hF hsi (repB (e3 i).1).1 y} τ emb_i :=
      ⟨fun u ↦ embOf (e3 i).1 ((e3 i).2.symm ▸ u), by rcases e3 i with ⟨b, rfl⟩; exact hpB b⟩
    have hmem := repeatedComponent_mem_variety_subsemiringWithoutComponent hF hsi
      (le_refl 3) (fun i ↦ (repB (e3 i).1).2) hsep (fun i ↦ (hp3 i).choose_spec)
    let S_red := subsemiringWithoutComponent hF hsi (repB (e3 ⟨2, by omega⟩).1).2
    have hproper : bundled S_red ∈ properSubsemiringsAndQuotients S := by
      rw [bundled_substructure_eq]
      refine .inl ⟨S_red.subtype, fun hsurj ↦
        subsemiringWithoutComponent_ne_top hF hsi (repB (e3 ⟨2, by omega⟩).1).2 ?_⟩
      rw [SetLike.ext'_iff]; exact Set.eq_univ_of_forall fun x ↦
        let ⟨y, hy⟩ := hsurj x; hy ▸ y.2
    exact hcrit.2 (classHSP_mono (Set.singleton_subset_iff.mpr hproper) hmem)
  let Cover := commonPart S hF hsi ⊕ Σ τ : ComponentType N, {b : Blk // τOf b = τ} × τ.Carrier
  let cov : Cover → S | .inl k => k.1 | .inr ⟨_, b, u⟩ => embOf b.1 (b.2.symm ▸ u)
  have hcov : Function.Surjective cov := fun x ↦ by
    by_cases hx : x ∈ commonPart S hF hsi
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · let b : Blk := Quotient.mk setoidOut ⟨x, hx⟩
      have hsc : sameComponent S hF hsi (repB b).1 x := @Quotient.mk_out Out setoidOut ⟨x, hx⟩
      obtain ⟨u, hu⟩ : x ∈ Set.range (embOf b) := by rw [(hpB b).range_eq]; exact hsc
      exact ⟨.inr ⟨τOf b, ⟨b, rfl⟩, u⟩, hu⟩
  let _ := Fintype.ofFinite (commonPart S hF hsi)
  calc Nat.card S ≤ Nat.card Cover := Nat.card_le_card_of_surjective cov hcov
    _ = Nat.card (commonPart S hF hsi) +
        ∑ τ : ComponentType N, Fintype.card {b : Blk // τOf b = τ} * Fintype.card τ.Carrier := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum]
      simp only [Fintype.card_sigma, Fintype.card_prod]
    _ ≤ 3 + ∑ _ : ComponentType N, 2 * (3 * N + 3) :=
      Nat.add_le_add (natCard_commonPart_le hF hsi)
        (Finset.sum_le_sum fun τ _ ↦ Nat.mul_le_mul (hfib_le τ) (card_componentCarrier_le τ))
    _ = 3 + 2 * (4 * N + 2) * (3 * N + 3) := by
      rw [Finset.sum_const, Finset.card_univ, card_componentType, smul_eq_mul]; ring

private abbrev ModelTable (B : ℕ) : Type :=
  Σ m : Fin (B + 1), (Fin m.1 → Fin m.1 → Fin m.1) × (Fin m.1 → Fin m.1 → Fin m.1)

@[instance_reducible]
private def modelTableStructure {B : ℕ} (t : ModelTable B) :
    addIdempSemiring.Structure (Fin t.1.1) where
  funMap {_} f xs := by cases f; exacts [t.2.1 (xs 0) (xs 1), t.2.2 (xs 0) (xs 1)]
  RelMap {_} r _ := Empty.elim r

private def modelTableBundled {B : ℕ} (t : ModelTable B) :
    Bundled.{0} addIdempSemiring.Structure := ⟨Fin t.1.1, modelTableStructure t⟩

private lemma exists_modelTable_equiv {B : ℕ} (A : Bundled.{0} addIdempSemiring.Structure)
    [Finite A] (hcard : Nat.card A ≤ B) :
    ∃ t : ModelTable B, Nonempty (modelTableBundled t ≃[addIdempSemiring] A) := by
  let m : Fin (B + 1) := ⟨Nat.card A, Nat.lt_succ_of_le hcard⟩
  let e : Fin m.1 ≃ A := (Finite.equivFin A).symm
  let t : ModelTable B :=
    ⟨m, fun i j ↦ e.symm (A.str.funMap addIdempAddFunc ![e i, e j]),
        fun i j ↦ e.symm (A.str.funMap addIdempMulFunc ![e i, e j])⟩
  refine ⟨t, ⟨{ toEquiv := e, map_rel' := fun {_} r _ ↦ Empty.elim r, map_fun' := ?_ }⟩⟩
  intro _ f xs; cases f <;> exact (e.apply_symm_apply _).trans
    (congrArg _ (by funext i; fin_cases i <;> rfl))

private lemma bundled_ofMemAiSemiringClass {A : Bundled.{0} addIdempSemiring.Structure}
    (hA : A ∈ aiSemiringClass.{0}) : @bundled A (ofMemAiSemiringClass hA) = A := by
  rcases A with ⟨α, str⟩
  exact congrArg (fun s ↦ (⟨α, s⟩ : Bundled.{0} addIdempSemiring.Structure))
    (toStructure_ofMemAiSemiringClass hA)

private lemma eq_classHSP_critical_of_subvariety_varietyDN {N : ℕ}
    {X : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hX : IsEquationalVariety X) (hXDN : X ⊆ varietyDN N) :
    X = classHSP.{0, 0, 0} {A ∈ X | ∃ (hA : A ∈ aiSemiringClass.{0}),
      @IsCriticalFiniteSemiring A (ofMemAiSemiringClass hA)} := by
  let Crit := {A ∈ X | ∃ (hA : A ∈ aiSemiringClass.{0}),
    @IsCriticalFiniteSemiring A (ofMemAiSemiringClass hA)}
  have hclX := isEquationalVariety_iff_closed.mp hX
  refine Set.Subset.antisymm ?_
    ((classHSP_mono (K₁ := Crit) fun _ h ↦ h.1).trans_eq
      (isEquationalVariety_iff_eq_classHSP.mp hX).symm)
  have hfin_mem (n : ℕ) :
      ∀ A ∈ X, ∀ (_ : Finite A), Nat.card A = n → A ∈ classHSP.{0, 0, 0} Crit := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hAX hAfin hcard
      have hAai := varietyF_subset_aiSemiringClass (varietyDN_subset_varietyF N (hXDN hAX))
      let instA : AddIdempSemiring A := ofMemAiSemiringClass hAai
      have hbund : @bundled A instA = A := bundled_ofMemAiSemiringClass hAai
      by_cases hcrit : @IsCriticalFiniteSemiring A instA
      · exact subset_classHSP Crit ⟨hAX, hAai, hcrit⟩
      · have hnot : @bundled A instA ∈
            classHSP.{0, 0, 0} (@properSubsemiringsAndQuotients A instA) := by
          by_contra hmem; exact hcrit ⟨hAfin, hmem⟩
        have hsub : @properSubsemiringsAndQuotients A instA ⊆ classHSP.{0, 0, 0} Crit :=
          fun B hB ↦ by
            obtain ⟨hBfin, hBlt⟩ :=
              @finite_and_natCard_lt_of_mem_properSubsemiringsAndQuotients A instA hAfin B hB
            have hBX : B ∈ X := by
              rw [← hbund] at hAX; rcases hB with ⟨e, _⟩ | ⟨f, hsurj, _⟩
              exacts [hclX.2.1 ⟨@bundled A instA, hAX, ⟨e⟩⟩,
                hclX.1 ⟨@bundled A instA, hAX, f, hsurj⟩]
            exact ih (Nat.card B) (hcard ▸ hBlt) B hBX hBfin rfl
        exact hbund ▸ ((classHSP_idem Crit) ▸ classHSP_mono hsub hnot)
  exact subset_of_forall_finite_si_mem hX (isEquationalVariety_classHSP Crit)
    ((isLocallyFiniteClass_varietyDN N).mono hXDN) fun T hTX hTfin _ ↦ hfin_mem _ T hTX hTfin rfl

/-- **Proposition `lem:path-DN-finite-lattice` (Part 1)**: for every `N`, `varietyDN N` has only
finitely many subvarieties. -/
theorem finite_subvarieties_varietyDN (N : ℕ) :
    {X : Set (Bundled.{0} addIdempSemiring.Structure) |
      IsEquationalVariety X ∧ X ⊆ varietyDN N}.Finite := by
  let B := 3 + 2 * (4 * N + 2) * (3 * N + 3)
  let enc (X : {X : Set (Bundled.{0} addIdempSemiring.Structure) |
      IsEquationalVariety X ∧ X ⊆ varietyDN N}) : Set (ModelTable B) :=
    {t | modelTableBundled t ∈ X.1}
  refine Finite.of_injective enc fun ⟨X₁, hX₁, hX₁DN⟩ ⟨X₂, hX₂, hX₂DN⟩ heq ↦ ?_
  suffices hle : ∀ {Y₁ Y₂ : Set (Bundled.{0} addIdempSemiring.Structure)},
      IsEquationalVariety Y₁ → Y₁ ⊆ varietyDN N → IsEquationalVariety Y₂ →
      (∀ t : ModelTable B, modelTableBundled t ∈ Y₁ → modelTableBundled t ∈ Y₂) → Y₁ ⊆ Y₂ from
    Subtype.ext (Set.Subset.antisymm
      (hle hX₁ hX₁DN hX₂ fun t ht ↦ Set.ext_iff.mp heq t |>.mp ht)
      (hle hX₂ hX₂DN hX₁ fun t ht ↦ Set.ext_iff.mp heq t |>.mpr ht))
  intro Y₁ Y₂ hY₁ hY₁DN hY₂ htab
  rw [eq_classHSP_critical_of_subvariety_varietyDN hY₁ hY₁DN]
  refine (classHSP_mono ?_).trans_eq (isEquationalVariety_iff_eq_classHSP.mp hY₂).symm
  rintro A ⟨hAY₁, hAai, hcrit⟩
  let instA : AddIdempSemiring A := ofMemAiSemiringClass hAai
  have hAfin : Finite A := hcrit.1
  have hbund : @bundled A instA = A := bundled_ofMemAiSemiringClass hAai
  have hcard : Nat.card A ≤ B :=
    @natCard_le_of_isCriticalFiniteSemiring_varietyDN N A instA hAfin
      (hbund.symm ▸ hY₁DN hAY₁) hcrit
  obtain ⟨t, ⟨e⟩⟩ := @exists_modelTable_equiv B A hAfin hcard
  have htY₁ : modelTableBundled t ∈ Y₁ :=
    (isEquationalVariety_iff_eq_classHSP.mp hY₁).symm ▸
      (mem_classHSP_congr e).mpr ((isEquationalVariety_iff_eq_classHSP.mp hY₁) ▸ hAY₁)
  exact (isEquationalVariety_iff_eq_classHSP.mp hY₂).symm ▸
    (mem_classHSP_congr e).mp ((isEquationalVariety_iff_eq_classHSP.mp hY₂) ▸ htab t htY₁)

/-- **Proposition `lem:path-DN-finite-lattice` (Part 2)**: for every `N`, every subvariety of
`varietyDN N` is finitely based. -/
theorem isHereditarilyFinitelyBased_varietyDN (N : ℕ) :
    IsHereditarilyFinitelyBasedClass (varietyDN N) :=
  FirstOrder.Language.isFinitelyBasedClass_of_finite_subvarieties
    (isFinitelyBasedClass_varietyDN N) (finite_subvarieties_varietyDN N)

/-- **Proposition `lem:path-DN-finite-lattice` (combined)**: for every `N`, `varietyDN N` has
finitely many subvarieties and is hereditarily finitely based. -/
theorem varietyDN_finite_subvarieties_and_hereditarilyFinitelyBased (N : ℕ) :
    {X : Set (Bundled.{0} addIdempSemiring.Structure) |
      IsEquationalVariety X ∧ X ⊆ varietyDN N}.Finite ∧
      IsHereditarilyFinitelyBasedClass (varietyDN N) :=
  ⟨finite_subvarieties_varietyDN N, isHereditarilyFinitelyBased_varietyDN N⟩

end CriticalAlgebrasAndFiniteLattice

end Papers.arxiv_2610_23478

