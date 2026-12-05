module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Botur, Ivan Chajda, Helmut Länger,
   "Orthogonal adjointness in posets with $0$", arXiv:2608.29732,
   https://arxiv.org/abs/2608.29732. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2608_29732.Basic
public import Papers.arxiv_2608_29732.Constructions
public import Papers.arxiv_2608_29732.Examples
public import Papers.arxiv_2608_29732.Pseudocomplemented

/-!
# Non-Transitivity, Non-Chain Witnesses, and Source Discrepancy Counterexamples

Counterexamples establishing non-transitivity of orthogonal adjointness, a non-chain Boolean
lattice witness for the order-automorphism uniqueness theorem, and formal counterexamples
documenting minor statement and table discrepancies in the source preprint, proven under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29732.not_transitive_orthogonallyAdjointMap`,
  `Papers.arxiv_2608_29732.not_transitive_orthogonallyAdjoint`:
  orthogonal adjointness is neither transitive on mappings nor on set-valued operators.
- `Papers.arxiv_2608_29732.forall_isPComplClosed_boolProd`,
  `Papers.arxiv_2608_29732.unique_orthogonallyAdjointMap_boolProd_swap`:
  non-chain witness on `Bool × Bool` for `unique_orthogonallyAdjointMap_of_orderIso`.
- `Papers.arxiv_2608_29732.ex2OpF_not_exists_singleton_orthCompl`,
  `Papers.arxiv_2608_29732.zeroOp_bool_not_existsUnique`:
  counterexamples distinguishing operator adjoints (`PosetOp P`) from single-valued mapping
  adjoints (`P → P`).
- `Papers.arxiv_2608_29732.bounded_lemma_omitted_adjoint_counterexample`:
  counterexample on `Bool` when the `OrthogonallyAdjoint` hypothesis is omitted on bounded posets.
- `Papers.arxiv_2608_29732.ex3PrintedF`,
  `Papers.arxiv_2608_29732.ex3PrintedF_not_isOrthClosed_preimage_one`,
  `Papers.arxiv_2608_29732.ex3PrintedF_not_orthogonallyAdjoint_preimage`:
  disproof of the printed value `f(1) = 0` on `Fig1Poset`.
- `Papers.arxiv_2608_29732.lem2_uniqueness_counterexample_fin3`:
  counterexample on `Fin 3` showing that uniqueness of a single-valued orthogonal adjoint requires
  the competing mapping to also satisfy double-pseudocomplement comparability.

## Source correspondence

`Bot_Cha_Lae_Orthogonal_adjointness.tex` (`arXiv:2608.29732`):

- Line 211 (non-transitivity remark): `not_transitive_orthogonallyAdjointMap`,
  `not_transitive_orthogonallyAdjoint`.
- Lines 559–571 (`\label{th2}` witness): `forall_isPComplClosed_boolProd`,
  `unique_orthogonallyAdjointMap_boolProd_swap`.

## Formalization notes

1. Lines 156–162: `ex2OpF_not_exists_singleton_orthCompl` and `zeroOp_bool_not_existsUnique` show
   that quantifying over $g \in Op(P)$ while testing $f^{-1}(x^\perp) = y^\perp$ for $y \in P$
   diverges from the mapping version $g \in M(P)$ announced at line 133.
2. Lines 358–365: `bounded_lemma_omitted_adjoint_counterexample` shows all three assertions fail on
   `Bool` if `OrthogonallyAdjoint f g` is omitted.
3. Lines 498–520: `ex3PrintedF_not_isOrthClosed_preimage_one` and
   `ex3PrintedF_not_orthogonallyAdjoint_preimage` show that the printed entry $f(1) = 0$ violates
   $\perp$-closure of $f^{-1}(1^\perp)$ and orthogonal adjointness.
4. Lines 541–551: `lem2_uniqueness_counterexample_fin3` shows on `Fin 3` that a
   second mapping $g_2 \in M(P)$ not satisfying $g_2(b) \le a \leftrightarrow g_2(b) \le a^{**}$
   can also be orthogonally adjoint to $f$.
-/

public section

namespace Papers.arxiv_2608_29732

open PaperLib.Order Order Set

/-! ### Non-transitivity of orthogonal adjointness -/

/-- Orthogonal adjointness of single-valued mappings is not transitive: on `Fig4Poset`, there exist
mappings `f, g` with `OrthogonallyAdjointMap f g` and `OrthogonallyAdjointMap g f` while
`¬ OrthogonallyAdjointMap f f`. -/
theorem not_transitive_orthogonallyAdjointMap :
    ∃ f g : Fig4Poset → Fig4Poset,
      OrthogonallyAdjointMap f g ∧ OrthogonallyAdjointMap g f ∧ ¬ OrthogonallyAdjointMap f f := by
  let f : Fig4Poset → Fig4Poset := fun | .a => .b | _ => .zero
  let g : Fig4Poset → Fig4Poset := fun | .b => .a | _ => .zero
  have hfg : OrthogonallyAdjointMap f g := by
    rw [orthogonallyAdjointMap_iff]
    intro x y
    rw [Fig4Poset.disjoint_iff, Fig4Poset.disjoint_iff]
    cases x <;> cases y <;> decide
  refine ⟨f, g, hfg, hfg.symm, fun hff ↦ ?_⟩
  have hba := ((orthogonallyAdjointMap_iff f f).mp hff .a .b).mpr (by simp [f, ← Fig4Poset.bot_eq])
  cases disjoint_self.mp hba

/-- Orthogonal adjointness of set-valued operators is not transitive on `Fig4Poset`. -/
theorem not_transitive_orthogonallyAdjoint :
    ¬ ∀ f g h : PosetOp Fig4Poset,
      OrthogonallyAdjoint f g → OrthogonallyAdjoint g h → OrthogonallyAdjoint f h := fun htrans ↦
  let ⟨f, g, hfg, hgf, hnf⟩ := not_transitive_orthogonallyAdjointMap
  hnf (htrans (singletonOp f) (singletonOp g) (singletonOp f) hfg hgf)

/-! ### Non-chain Boolean witness for the order-automorphism uniqueness theorem -/

private lemma posetPCompl_boolProd (x : Bool × Bool) : posetPCompl x = xᶜ :=
  (eq_posetPCompl_iff.mpr fun _ ↦ le_compl_iff_disjoint_right).symm

/-- Every element of the four-element Boolean lattice `Bool × Bool` is `posetPCompl`-closed. -/
theorem forall_isPComplClosed_boolProd : ∀ x : Bool × Bool, IsPComplClosed x := fun x ↦ by
  rw [isPComplClosed_iff, posetPCompl_boolProd, posetPCompl_boolProd, compl_compl]

/-- On the non-chain Boolean lattice `Bool × Bool`, coordinate swap `OrderIso.prodComm` is a
non-identity order-automorphism satisfying both hypotheses of
`unique_orthogonallyAdjointMap_of_orderIso` with `Prod.swap` as its unique orthogonally adjoint
mapping. -/
theorem unique_orthogonallyAdjointMap_boolProd_swap :
    let e : Bool × Bool ≃o Bool × Bool := OrderIso.prodComm
    e ≠ OrderIso.refl (Bool × Bool) ∧ ¬ (∀ x y : Bool × Bool, x ≤ y ∨ y ≤ x) ∧
      OrthogonallyAdjointMap e Prod.swap ∧
      ∀ g' : Bool × Bool → Bool × Bool, OrthogonallyAdjointMap e g' → g' = Prod.swap := by
  intro e
  obtain ⟨h1, h2⟩ := isPComplClosed_implies_orderIso_hyps forall_isPComplClosed_boolProd e
  obtain ⟨hadj, huniq⟩ := unique_orthogonallyAdjointMap_of_orderIso e h1 h2
  have hf : (fun x : Bool × Bool ↦ posetPCompl (e.symm (posetPCompl x))) = Prod.swap := by
    funext ⟨x, y⟩; rw [posetPCompl_boolProd, posetPCompl_boolProd]; cases x <;> cases y <;> rfl
  refine ⟨fun heq ↦ by have hpt := DFunLike.congr_fun heq (true, false); simp [e] at hpt,
    fun hlin ↦ by rcases hlin (true, false) (false, true) with h | h <;> exact absurd h (by decide),
    hf ▸ hadj, hf ▸ huniq⟩

/-! ### Source discrepancy counterexamples -/

/-- The operator `ex2OpF` on `Fig1Poset` admits an orthogonally adjoint operator in
`PosetOp Fig1Poset`, yet `opPreimage ex2OpF (orthCompl {.d}) = {.zero, .a, .d}` is not of the form
`orthCompl {y}` for any singleton `{y}` in `Fig1Poset`. -/
theorem ex2OpF_not_exists_singleton_orthCompl :
    (∃ g : PosetOp Fig1Poset, OrthogonallyAdjoint ex2OpF g) ∧
      opPreimage ex2OpF (orthCompl ({.d} : Set Fig1Poset)) = {.zero, .a, .d} ∧
      ¬ ∃ y : Fig1Poset, opPreimage ex2OpF (orthCompl ({.d} : Set Fig1Poset)) = orthCompl {y} := by
  have hpre : opPreimage ex2OpF (orthCompl ({.d} : Set Fig1Poset)) = {.zero, .a, .d} := by
    ext x
    rw [mem_opPreimage_iff, ex2OpF_def, fig1_orthCompl_table.2.2.2.2.1]
    cases x <;> simp [Set.insert_subset_iff]
  refine ⟨⟨ex2OpG, orthogonallyAdjoint_ex2Op⟩, hpre, fun ⟨y, hy⟩ ↦ ?_⟩
  rw [hpre] at hy
  have ht := fig1_orthCompl_table
  cases y <;> simp only [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1] at hy
  all_goals first
    | exact absurd (Set.ext_iff.mp hy .one)
        (by simp only [mem_insert_iff, mem_singleton_iff, mem_univ]; decide)
    | exact absurd (Set.ext_iff.mp hy .a) (by simp only [mem_insert_iff, mem_singleton_iff]; decide)
    | exact absurd (Set.ext_iff.mp hy .c) (by simp only [mem_insert_iff, mem_singleton_iff]; decide)
    | exact absurd (Set.ext_iff.mp hy .b) (by simp only [mem_insert_iff, mem_singleton_iff]; decide)

/-- On `Bool`, `zeroOp Bool` satisfies singleton-preimage uniqueness for every `x : Bool`, yet does
not admit a unique orthogonally adjoint set-valued operator in `PosetOp Bool`. -/
theorem zeroOp_bool_not_existsUnique :
    (∀ x : Bool, ∃! y : Bool, opPreimage (zeroOp Bool) (orthCompl {x}) = orthCompl {y}) ∧
      ¬ ∃! g : PosetOp Bool, OrthogonallyAdjoint (zeroOp Bool) g := by
  have hcf : orthCompl ({false} : Set Bool) = Set.univ := by
    rw [show ({false} : Set Bool) = {⊥} from rfl, orthCompl_singleton_bot]
  have hct : orthCompl ({true} : Set Bool) = {false} := by
    rw [show ({true} : Set Bool) = {⊤} from rfl, orthCompl_singleton_top]; rfl
  have hpm : ∀ z x : Bool, z ∈ opPreimage (zeroOp Bool) (orthCompl {x}) := fun z x ↦ by
    rw [mem_opPreimage_iff, zeroOp_apply, singleton_subset_iff]
    cases x with | false => rw [hcf]; exact mem_univ _ | true => rw [hct]; rfl
  refine ⟨fun x ↦ ⟨false, ?_, fun y hy ↦ ?_⟩, not_existsUnique_orthogonallyAdjoint (zeroOp Bool)⟩
  · dsimp only; rw [hcf, eq_univ_iff_forall]; exact fun z ↦ hpm z x
  · cases y with | false => rfl | true => have hf := hpm true x; rw [hy, hct] at hf; cases hf

/-- On the bounded poset `Bool`, the non-adjoint operators `f x := {!x}` and `g _ := {true}`
falsify all three bottom-inclusion assertions when `OrthogonallyAdjoint f g` is omitted. -/
theorem bounded_lemma_omitted_adjoint_counterexample :
    let f : PosetOp Bool := fun x ↦ {!x}
    let g : PosetOp Bool := fun _ ↦ {true}
    ¬ (f ⊥ ⊆ {⊥} ∧ g ⊥ ⊆ {⊥}) ∧
      ¬ (∀ a : Bool, f a ⊆ {⊥} ↔ g ⊤ ⊆ orthCompl {a}) ∧
      ¬ (∀ a b : Bool, a ≤ b → f b ⊆ {⊥} → f a ⊆ {⊥}) := by
  intro f g
  refine ⟨fun ⟨hf0, _⟩ ↦ ?_, fun hiff ↦ ?_, fun hanti ↦ ?_⟩
  · exact absurd (@hf0 true (by simp [f])) (by simp)
  · have htrue : g ⊤ ⊆ orthCompl ({⊥} : Set Bool) := by
      rw [orthCompl_singleton_bot]; exact subset_univ _
    exact absurd (((hiff ⊥).mpr htrue) (a := true) (by simp [f])) (by simp)
  · have hm : true ∈ ({⊥} : Set Bool) := hanti ⊥ ⊤ bot_le (by simp [f]) (by simp [f])
    simp at hm

/-- Mapping `f` on `Fig1Poset` with `f one = zero` instead of `f one = one`. -/
def ex3PrintedF : Fig1Poset → Fig1Poset
  | .zero | .one => .zero | .a | .d => .a | .b | .e => .b | .c => .c

theorem ex3PrintedF_def : ex3PrintedF = fun
    | .zero | .one => .zero | .a | .d => .a | .b | .e => .b | .c => .c := by
  funext x; cases x <;> rfl

/-- For `ex3PrintedF`, the preimage `ex3PrintedF ⁻¹' orthCompl {.one}` equals `{.zero, .one}`,
whose double orthogonal complement is `Set.univ`, so the preimage is not `⊥`-closed. -/
theorem ex3PrintedF_not_isOrthClosed_preimage_one :
    ex3PrintedF ⁻¹' orthCompl ({.one} : Set Fig1Poset) = {.zero, .one} ∧
      orthCompl (orthCompl ({.zero, .one} : Set Fig1Poset)) = Set.univ ∧
      ¬ IsOrthClosed (ex3PrintedF ⁻¹' orthCompl ({.one} : Set Fig1Poset)) := by
  have hpre : ex3PrintedF ⁻¹' orthCompl ({.one} : Set Fig1Poset) = {.zero, .one} := by
    rw [fig1_orthCompl_table.2.2.2.2.2.2.1]; ext x; cases x <;> simp [ex3PrintedF]
  have hc1 : orthCompl ({.zero, .one} : Set Fig1Poset) = {.zero} := by
    rw [show ({.zero, .one} : Set Fig1Poset) = insert ⊥ {.one} from rfl, orthCompl_insert_bot]
    exact fig1_orthCompl_table.2.2.2.2.2.2.1
  have hc2 : orthCompl (orthCompl ({.zero, .one} : Set Fig1Poset)) = Set.univ := by
    rw [hc1]; exact fig1_orthCompl_table.1
  refine ⟨hpre, hc2, fun hclosed ↦ ?_⟩
  rw [isOrthClosed_def, hpre, hc2] at hclosed
  have hmem : Fig1Poset.a ∈ ({.zero, .one} : Set Fig1Poset) := hclosed ▸ mem_univ _
  simp at hmem

/-- For `ex3PrintedF`, the operator `x ↦ orthCompl (ex3PrintedF ⁻¹' orthCompl {x})` is not
orthogonally adjoint to `singletonOp ex3PrintedF`. -/
theorem ex3PrintedF_not_orthogonallyAdjoint_preimage :
    ¬ OrthogonallyAdjoint (singletonOp ex3PrintedF)
      (fun x ↦ orthCompl (ex3PrintedF ⁻¹' orthCompl {x})) := by
  intro hadj
  rw [orthogonallyAdjoint_def] at hadj
  have hmem : Fig1Poset.one ∈ ex3PrintedF ⁻¹' orthCompl ({.a} : Set Fig1Poset) := by
    simp [ex3PrintedF, ← Fig1Poset.bot_eq]
  have hsub : orthCompl (ex3PrintedF ⁻¹' orthCompl ({.a} : Set Fig1Poset)) ⊆ {.zero} := fun u hu ↦
    fig1_orthCompl_table.2.2.2.2.2.2.1 ▸ orthCompl_anti (singleton_subset_iff.mpr hmem) hu
  have hL := (hadj .a .a).mpr ((setOrth_bot_right ({.a} : Set Fig1Poset)).mono_right hsub)
  simp only [singletonOp_apply, ex3PrintedF, setOrth_singleton_iff] at hL
  cases disjoint_self.mp hL

private lemma fin3_forall (P : Fin 3 → Prop) : (∀ x : Fin 3, P x) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩,
   fun ⟨h0, h1, h2⟩ ⟨n, hn⟩ ↦ match n, hn with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2⟩

private lemma fin3_le_iff_val (x y : Fin 3) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

private lemma fin3_disjoint_iff (x y : Fin 3) : Disjoint x y ↔ x = 0 ∨ y = 0 :=
  ⟨fun h ↦ (le_total x y).imp (fun hxy ↦ le_antisymm (h le_rfl hxy) bot_le)
    (fun hyx ↦ le_antisymm (h hyx le_rfl) bot_le),
   by rintro (rfl | rfl); exacts [disjoint_bot_left, disjoint_bot_right]⟩

/-- On the pseudocomplemented chain `Fin 3`, `f x := min x 1` admits two distinct orthogonally
adjoint mappings `g₁ x := min x 1` (which satisfies `g₁ b ≤ a ↔ g₁ b ≤ a**` for all `a, b`) and
`g₂ x := if x = 0 then 0 else 2` (which does not). -/
theorem lem2_uniqueness_counterexample_fin3 :
    let f : Fin 3 → Fin 3 := fun x ↦ min x 1
    let g₁ : Fin 3 → Fin 3 := fun x ↦ min x 1
    let g₂ : Fin 3 → Fin 3 := fun x ↦ if x = 0 then 0 else 2
    OrthogonallyAdjointMap f g₁ ∧
      (∀ a b : Fin 3, g₁ b ≤ a ↔ g₁ b ≤ posetPCompl (posetPCompl a)) ∧
      OrthogonallyAdjointMap f g₂ ∧
      ¬ (∀ a b : Fin 3, g₂ b ≤ a ↔ g₂ b ≤ posetPCompl (posetPCompl a)) ∧ g₁ ≠ g₂ := by
  intro f g₁ g₂
  have h0 : posetPCompl (0 : Fin 3) = 2 := posetPCompl_bot
  have h1 : posetPCompl (1 : Fin 3) = 0 := fin3_posetPCompl_one
  have h2 : posetPCompl (2 : Fin 3) = 0 := posetPCompl_top
  refine ⟨by rw [orthogonallyAdjointMap_iff]; simp only [fin3_disjoint_iff, fin3_forall]; decide,
    by simp only [fin3_forall, g₁, h0, h1, h2, fin3_le_iff_val]; decide,
    by rw [orthogonallyAdjointMap_iff]; simp only [fin3_disjoint_iff, fin3_forall]; decide,
    fun hr ↦ absurd ((fin3_le_iff_val _ _).mp ((hr 1 1).mpr (by simp [g₂, h1, h0]))) (by decide),
    fun heq ↦ absurd (congrFun heq 1) (by decide)⟩

end Papers.arxiv_2608_29732
