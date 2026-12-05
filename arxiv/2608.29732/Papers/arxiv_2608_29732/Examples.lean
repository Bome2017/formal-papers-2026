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

public import Papers.arxiv_2608_29732.Basic
public import Papers.arxiv_2608_29732.Constructions
public import Papers.arxiv_2608_29732.MorphismsAndExtensions
public import Papers.arxiv_2608_29732.Pseudocomplemented

/-!
# Finite Poset Examples and Dedekind–MacNeille Non-Extendability

Concrete finite poset examples illustrating piecewise orthogonal adjoint constructions,
pseudocomplemented posets, preimage-based orthogonal adjoints, non-monotone $\perp$-morphisms,
and failure of orthogonal adjoint extensions to the Dedekind–MacNeille completion, proven under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29732.Fig1Poset`, `Papers.arxiv_2608_29732.fig1_orthCompl_table`,
  `Papers.arxiv_2608_29732.ex2MapF`, `Papers.arxiv_2608_29732.ex2MapG`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_ex2Map`,
  `Papers.arxiv_2608_29732.ex2OpF`, `Papers.arxiv_2608_29732.ex2OpG`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_ex2Op`,
  `Papers.arxiv_2608_29732.ex2Map_conditions`, `Papers.arxiv_2608_29732.ex2Op_conditions`,
  `Papers.arxiv_2608_29732.ex3F`, `Papers.arxiv_2608_29732.ex3F_preimage_table`,
  `Papers.arxiv_2608_29732.isOrthClosed_ex3F_preimage`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_ex3F_preimage`.
- `Papers.arxiv_2608_29732.Fig2Poset`, `Papers.arxiv_2608_29732.fig2_posetPCompl_table`,
  `Papers.arxiv_2608_29732.isPComplClosed_fig2_c`,
  `Papers.arxiv_2608_29732.isPComplClosed_fig2_h`,
  `Papers.arxiv_2608_29732.ex1F`, `Papers.arxiv_2608_29732.ex1G`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_ex1`.
- `Papers.arxiv_2608_29732.Fig3Poset`, `Papers.arxiv_2608_29732.exFig3F`,
  `Papers.arxiv_2608_29732.isOrthMorphism_exFig3F`,
  `Papers.arxiv_2608_29732.not_monotone_exFig3F`,
  `Papers.arxiv_2608_29732.not_forall_le_exFig3F`.
- `Papers.arxiv_2608_29732.Fig4Poset`, `Papers.arxiv_2608_29732.exFig4F`,
  `Papers.arxiv_2608_29732.monotone_exFig4F`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_exFig4F`,
  `Papers.arxiv_2608_29732.dedekindCut_fig4_eq_cases`,
  `Papers.arxiv_2608_29732.not_exists_orthogonallyAdjointMap_extension_fig4`.

## Source correspondence

`Bot_Cha_Lae_Orthogonal_adjointness.tex` (`arXiv:2608.29732`):

- Lines 233–299 (`\label{ex2}` and Figure 1): `Fig1Poset`, `fig1_orthCompl_table`, `ex2MapF`,
  `ex2MapG`, `orthogonallyAdjointMap_ex2Map`, `ex2OpF`, `ex2OpG`, `orthogonallyAdjoint_ex2Op`.
- Lines 330–332: `ex2Map_conditions`, `ex2Op_conditions`.
- Lines 405–464 (`\label{ex1}` and Figure 2): `Fig2Poset`, `fig2_posetPCompl_table`,
  `isPComplClosed_fig2_c`, `isPComplClosed_fig2_h`, `ex1F`, `ex1G`, `orthogonallyAdjointMap_ex1`.
- Lines 498–520: `ex3F`, `ex3F_preimage_table`, `isOrthClosed_ex3F_preimage`,
  `orthogonallyAdjoint_ex3F_preimage`.
- Lines 591–634 (Figure 3): `Fig3Poset`, `exFig3F`, `isOrthMorphism_exFig3F`,
  `not_monotone_exFig3F`, `not_forall_le_exFig3F`.
- Lines 651–721 (Figures 4–5): `Fig4Poset`, `exFig4F`, `monotone_exFig4F`,
  `orthogonallyAdjointMap_exFig4F`, `dedekindCut_fig4_eq_cases`,
  `not_exists_orthogonallyAdjointMap_extension_fig4`.

## Formalization notes

1. In Example `\label{ex1}` (table at line 450), the last entry prints $1^* = 1$, whereas in
   Figure 2 the top element $1$ is disjoint only from $0$, so $1^* = 0$
   (`fig2_posetPCompl_table`).
2. In Example `\label{ex3}` (table at line 504), the last entry prints $f(1) = 0$, whereas the
   preimage table at lines 510–517 requires $f(1) = 1$ (`ex3F`); see `Counterexamples.lean` for
   disproofs of the printed value $f(1) = 0$.
-/

public section

namespace Papers.arxiv_2608_29732

open PaperLib.Order Order Set

private lemma disjoint_iff_forall_eq_bot {P : Type*} [PartialOrder P] [OrderBot P] (x y : P) :
    Disjoint x y ↔ ∀ z : P, z ≤ x → z ≤ y → z = ⊥ := by
  simp only [Disjoint, le_bot_iff]

/-! ### Seven-element bounded poset (Figure 1) -/

/-- Seven-element bounded poset with chains `zero < a < d < one`, `zero < b < e < one`, and
`zero < c < one`. -/
inductive Fig1Poset
  | zero | a | b | c | d | e | one
  deriving DecidableEq

namespace Fig1Poset

/-- Finite enumeration of `Fig1Poset`. -/
instance instFintype : Fintype Fig1Poset :=
  ⟨⟨([.zero, .a, .b, .c, .d, .e, .one] : List Fig1Poset), by simp⟩, by rintro ⟨⟩ <;> simp⟩

/-- Boolean decision relation defining the partial order on `Fig1Poset`. -/
def leRel : Fig1Poset → Fig1Poset → Bool
  | .zero, _ | _, .one | .a, .a | .a, .d | .b, .b | .b, .e | .c, .c | .d, .d | .e, .e => true
  | _, _ => false

/-- Partial order structure on `Fig1Poset`. -/
instance instPartialOrder : PartialOrder Fig1Poset where
  le x y := leRel x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> first | exact absurd hxy (by decide) |
      (cases z <;> first | rfl | exact absurd hyz (by decide))
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> first
      | rfl | exact absurd hxy (by decide) | exact absurd hyx (by decide)

/-- Decidability of `≤` on `Fig1Poset`. -/
instance instDecidableRelLE : DecidableRel (· ≤ · : Fig1Poset → Fig1Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

/-- Bounded order structure on `Fig1Poset` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder Fig1Poset where
  bot := .zero
  bot_le x := by cases x <;> rfl
  top := .one
  le_top x := by cases x <;> rfl

@[simp] theorem bot_eq : (⊥ : Fig1Poset) = .zero := by rfl

@[simp] theorem top_eq : (⊤ : Fig1Poset) = .one := by rfl

end Fig1Poset

private lemma fig1_forall_iff (P : Fig1Poset → Prop) :
    (∀ z : Fig1Poset, P z) ↔ P .zero ∧ P .a ∧ P .b ∧ P .c ∧ P .d ∧ P .e ∧ P .one :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _, h _, h _, h _⟩,
   fun ⟨h0, ha, hb, hc, hd, he, h1⟩ z ↦ by cases z <;> assumption⟩

private def fig1Disj (x y : Fig1Poset) : Bool :=
  !([Fig1Poset.a, .b, .c, .d, .e, .one].any fun z ↦ Fig1Poset.leRel z x && Fig1Poset.leRel z y)

private lemma fig1_disjoint_iff (x y : Fig1Poset) : Disjoint x y ↔ fig1Disj x y = true := by
  rw [disjoint_iff_forall_eq_bot, Fig1Poset.bot_eq, fig1_forall_iff]
  cases x <;> cases y <;> decide

private lemma fig1_oc_eq {S T : Set Fig1Poset}
    (h : ∀ u : Fig1Poset, (∀ y : Fig1Poset, y ∈ S → fig1Disj u y = true) ↔ u ∈ T) :
    orthCompl S = T :=
  Set.ext fun u ↦ by simpa only [mem_orthCompl_iff, fig1_disjoint_iff] using h u

private lemma fig1_oc_one {x : Fig1Poset} {T : Set Fig1Poset}
    (h : ∀ u : Fig1Poset, fig1Disj u x = true ↔ u ∈ T) : orthCompl ({x} : Set Fig1Poset) = T :=
  fig1_oc_eq fun u ↦ by simpa only [mem_singleton_iff, forall_eq] using h u

private lemma fig1_oc_two {x y : Fig1Poset} {T : Set Fig1Poset}
    (h : ∀ u : Fig1Poset, (fig1Disj u x = true ∧ fig1Disj u y = true) ↔ u ∈ T) :
    orthCompl ({x, y} : Set Fig1Poset) = T :=
  fig1_oc_eq fun u ↦ by
    simpa only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] using h u

/-- Complete table of single and double orthogonal complements of singletons in `Fig1Poset`. -/
theorem fig1_orthCompl_table :
    orthCompl ({.zero} : Set Fig1Poset) = Set.univ ∧
    orthCompl ({.a} : Set Fig1Poset) = {.zero, .b, .c, .e} ∧
    orthCompl ({.b} : Set Fig1Poset) = {.zero, .a, .c, .d} ∧
    orthCompl ({.c} : Set Fig1Poset) = {.zero, .a, .b, .d, .e} ∧
    orthCompl ({.d} : Set Fig1Poset) = {.zero, .b, .c, .e} ∧
    orthCompl ({.e} : Set Fig1Poset) = {.zero, .a, .c, .d} ∧
    orthCompl ({.one} : Set Fig1Poset) = {.zero} ∧
    orthCompl (orthCompl ({.zero} : Set Fig1Poset)) = {.zero} ∧
    orthCompl (orthCompl ({.a} : Set Fig1Poset)) = {.zero, .a, .d} ∧
    orthCompl (orthCompl ({.b} : Set Fig1Poset)) = {.zero, .b, .e} ∧
    orthCompl (orthCompl ({.c} : Set Fig1Poset)) = {.zero, .c} ∧
    orthCompl (orthCompl ({.d} : Set Fig1Poset)) = {.zero, .a, .d} ∧
    orthCompl (orthCompl ({.e} : Set Fig1Poset)) = {.zero, .b, .e} ∧
    orthCompl (orthCompl ({.one} : Set Fig1Poset)) = Set.univ := by
  have h0 : orthCompl ({.zero} : Set Fig1Poset) = Set.univ :=
    fig1_oc_one fun u ↦ by cases u <;> simp only [mem_univ] <;> decide
  have ha : orthCompl ({.a} : Set Fig1Poset) = {.zero, .b, .c, .e} :=
    fig1_oc_one fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have hb : orthCompl ({.b} : Set Fig1Poset) = {.zero, .a, .c, .d} :=
    fig1_oc_one fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have hc : orthCompl ({.c} : Set Fig1Poset) = {.zero, .a, .b, .d, .e} :=
    fig1_oc_one fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have hd : orthCompl ({.d} : Set Fig1Poset) = {.zero, .b, .c, .e} :=
    fig1_oc_one fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have he : orthCompl ({.e} : Set Fig1Poset) = {.zero, .a, .c, .d} :=
    fig1_oc_one fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have h1 : orthCompl ({.one} : Set Fig1Poset) = {.zero} :=
    fig1_oc_one fun u ↦ by cases u <;> simp only [mem_singleton_iff] <;> decide
  have hda : orthCompl ({.zero, .b, .c, .e} : Set Fig1Poset) = {.zero, .a, .d} :=
    fig1_oc_eq fun u ↦ by
      cases u <;> simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] <;>
        decide
  have hdb : orthCompl ({.zero, .a, .c, .d} : Set Fig1Poset) = {.zero, .b, .e} :=
    fig1_oc_eq fun u ↦ by
      cases u <;> simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] <;>
        decide
  refine ⟨h0, ha, hb, hc, hd, he, h1, ?_, ha.symm ▸ hda, hb.symm ▸ hdb, ?_, hd.symm ▸ hda,
    he.symm ▸ hdb, h1.symm ▸ h0⟩
  · rw [h0]
    exact fig1_oc_eq fun u ↦ by
      cases u <;> simp only [mem_univ, forall_true_left, fig1_forall_iff, mem_singleton_iff] <;>
        decide
  · rw [hc]
    exact fig1_oc_eq fun u ↦ by
      cases u <;> simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] <;>
        decide

/-- Piecewise single-valued mapping `f` on `Fig1Poset` associated with `A = {zero}` and
`B = {zero, b, c, e}`. -/
def ex2MapF : Fig1Poset → Fig1Poset
  | .zero => .zero | .a | .e | .one => .a | .b | .c | .d => .d

theorem ex2MapF_def :
    ex2MapF = fun | .zero => .zero | .a | .e | .one => .a | .b | .c | .d => .d := by
  funext x; cases x <;> rfl

/-- Piecewise single-valued mapping `g` on `Fig1Poset` associated with `A = {zero}` and
`B = {zero, b, c, e}`. -/
def ex2MapG : Fig1Poset → Fig1Poset
  | .zero | .b | .c | .e => .zero | .a | .d | .one => .one

theorem ex2MapG_def :
    ex2MapG = fun | .zero | .b | .c | .e => .zero | .a | .d | .one => .one := by
  funext x; cases x <;> rfl

private lemma ex2Map_piecewise_hyps :
    (∀ x ∈ ({.zero} : Set Fig1Poset), singletonOp ex2MapF x = {⊥}) ∧
    (∀ x ∉ ({.zero} : Set Fig1Poset), orthCompl (singletonOp ex2MapF x) = {.zero, .b, .c, .e}) ∧
    (∀ y ∈ ({.zero, .b, .c, .e} : Set Fig1Poset), singletonOp ex2MapG y = {⊥}) ∧
    (∀ y ∉ ({.zero, .b, .c, .e} : Set Fig1Poset), orthCompl (singletonOp ex2MapG y) = {.zero}) := by
  have ht := fig1_orthCompl_table
  refine ⟨by rintro x hx; rw [mem_singleton_iff.mp hx]; simp [ex2MapF], ?_,
    by rintro y (rfl | rfl | rfl | rfl) <;> simp [ex2MapG], ?_⟩
  · intro x hx; cases x <;> simp only [mem_singleton_iff] at hx
    all_goals first | exact (hx (by decide)).elim | simpa [ex2MapF] using ht.2.1 |
      simpa [ex2MapF] using ht.2.2.2.2.1
  · intro y hy; cases y <;> simp only [mem_insert_iff, mem_singleton_iff] at hy
    all_goals first | exact (hy (by decide)).elim | simpa [ex2MapG] using ht.2.2.2.2.2.2.1

/-- `ex2MapF` and `ex2MapG` form an orthogonally adjoint mapping pair on `Fig1Poset`. -/
theorem orthogonallyAdjointMap_ex2Map : OrthogonallyAdjointMap ex2MapF ex2MapG :=
  orthogonallyAdjoint_of_piecewise ex2Map_piecewise_hyps.1 ex2Map_piecewise_hyps.2.1
    ex2Map_piecewise_hyps.2.2.1 ex2Map_piecewise_hyps.2.2.2

/-- Piecewise set-valued operator `f` on `Fig1Poset` associated with `A = {zero, a, d}` and
`B = {zero, b, e}`. -/
def ex2OpF : PosetOp Fig1Poset
  | .zero | .a | .d => {.zero} | .b | .one => {.c, .d} | .c | .e => {.a, .c}

theorem ex2OpF_def : ex2OpF = fun
    | .zero | .a | .d => {.zero} | .b | .one => {.c, .d} | .c | .e => {.a, .c} := by
  funext x; cases x <;> rfl

/-- Piecewise set-valued operator `g` on `Fig1Poset` associated with `A = {zero, a, d}` and
`B = {zero, b, e}`. -/
def ex2OpG : PosetOp Fig1Poset
  | .zero | .b | .e => {.zero} | .a => {.b, .c} | .c => {.c, .e} | .d | .one => {.b, .c, .e}

theorem ex2OpG_def : ex2OpG = fun
    | .zero | .b | .e => {.zero}
    | .a => {.b, .c}
    | .c => {.c, .e}
    | .d | .one => {.b, .c, .e} := by
  funext x; cases x <;> rfl

private lemma ex2Op_piecewise_hyps :
    (∀ x ∈ ({.zero, .a, .d} : Set Fig1Poset), ex2OpF x = {⊥}) ∧
    (∀ x ∉ ({.zero, .a, .d} : Set Fig1Poset), orthCompl (ex2OpF x) = {.zero, .b, .e}) ∧
    (∀ y ∈ ({.zero, .b, .e} : Set Fig1Poset), ex2OpG y = {⊥}) ∧
    (∀ y ∉ ({.zero, .b, .e} : Set Fig1Poset), orthCompl (ex2OpG y) = {.zero, .a, .d}) := by
  have hcd : orthCompl ({.c, .d} : Set Fig1Poset) = {.zero, .b, .e} :=
    fig1_oc_two fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have hac : orthCompl ({.a, .c} : Set Fig1Poset) = {.zero, .b, .e} :=
    fig1_oc_two fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have hbc : orthCompl ({.b, .c} : Set Fig1Poset) = {.zero, .a, .d} :=
    fig1_oc_two fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have hce : orthCompl ({.c, .e} : Set Fig1Poset) = {.zero, .a, .d} :=
    fig1_oc_two fun u ↦ by cases u <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
  have hbce : orthCompl ({.b, .c, .e} : Set Fig1Poset) = {.zero, .a, .d} :=
    fig1_oc_eq fun u ↦ by
      cases u <;> simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] <;>
        decide
  refine ⟨by rintro x (rfl | rfl | rfl) <;> rfl, ?_, by rintro y (rfl | rfl | rfl) <;> rfl, ?_⟩
  · intro x hx; cases x <;> simp only [mem_insert_iff, mem_singleton_iff] at hx
    all_goals first | exact (hx (by decide)).elim | exact hcd | exact hac
  · intro y hy; cases y <;> simp only [mem_insert_iff, mem_singleton_iff] at hy
    all_goals first | exact (hy (by decide)).elim | exact hbc | exact hce | exact hbce

/-- `ex2OpF` and `ex2OpG` form an orthogonally adjoint operator pair on `Fig1Poset`. -/
theorem orthogonallyAdjoint_ex2Op : OrthogonallyAdjoint ex2OpF ex2OpG :=
  orthogonallyAdjoint_of_piecewise ex2Op_piecewise_hyps.1 ex2Op_piecewise_hyps.2.1
    ex2Op_piecewise_hyps.2.2.1 ex2Op_piecewise_hyps.2.2.2

private lemma fig1_ne_univ_of_one_notMem {S : Set Fig1Poset} (h : Fig1Poset.one ∉ S) :
    S ≠ Set.univ := fun heq ↦ h (heq ▸ mem_univ _)

/-- The singleton operators of `ex2MapF` and `ex2MapG` are nonzero and satisfy the mutual
orthogonality equivalences outside `{⊥}`. -/
theorem ex2Map_conditions :
    singletonOp ex2MapF ≠ zeroOp Fig1Poset ∧ singletonOp ex2MapG ≠ zeroOp Fig1Poset ∧
      (∀ x : Fig1Poset, singletonOp ex2MapF x ≠ {⊥} →
        ∀ y : Fig1Poset, SetOrth (singletonOp ex2MapF x) {y} ↔ singletonOp ex2MapG y = {⊥}) ∧
      (∀ y : Fig1Poset, singletonOp ex2MapG y ≠ {⊥} →
        ∀ x : Fig1Poset, SetOrth {x} (singletonOp ex2MapG y) ↔ singletonOp ex2MapF x = {⊥}) :=
  let hp := ex2Map_piecewise_hyps
  let h := piecewise_satisfies_conditions_of_ne_univ (fig1_ne_univ_of_one_notMem (by simp))
    (fig1_ne_univ_of_one_notMem (by simp)) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `ex2OpF` and `ex2OpG` are nonzero and satisfy the mutual orthogonality equivalences outside
`{⊥}`. -/
theorem ex2Op_conditions :
    ex2OpF ≠ zeroOp Fig1Poset ∧ ex2OpG ≠ zeroOp Fig1Poset ∧
      (∀ x : Fig1Poset, ex2OpF x ≠ {⊥} →
        ∀ y : Fig1Poset, SetOrth (ex2OpF x) {y} ↔ ex2OpG y = {⊥}) ∧
      (∀ y : Fig1Poset, ex2OpG y ≠ {⊥} →
        ∀ x : Fig1Poset, SetOrth {x} (ex2OpG y) ↔ ex2OpF x = {⊥}) :=
  let hp := ex2Op_piecewise_hyps
  let h := piecewise_satisfies_conditions_of_ne_univ (fig1_ne_univ_of_one_notMem (by simp))
    (fig1_ne_univ_of_one_notMem (by simp)) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Mapping `f` on `Fig1Poset` sending `zero ↦ zero`, `a, d ↦ a`, `b, e ↦ b`, `c ↦ c`, and
`one ↦ one`, whose preimages of singleton orthogonal complements are all `⊥`-closed. -/
def ex3F : Fig1Poset → Fig1Poset
  | .zero => .zero | .a | .d => .a | .b | .e => .b | .c => .c | .one => .one

theorem ex3F_def : ex3F = fun
    | .zero => .zero | .a | .d => .a | .b | .e => .b | .c => .c | .one => .one := by
  funext x; cases x <;> rfl

/-- Complete verification of the preimage and orthogonal-complement identities for `ex3F` on
`Fig1Poset`. -/
theorem ex3F_preimage_table (x : Fig1Poset) :
    ex3F ⁻¹' orthCompl {x} = orthCompl {x} ∧
    orthCompl (ex3F ⁻¹' orthCompl {x}) = orthCompl (orthCompl {x}) ∧
    orthCompl (orthCompl (ex3F ⁻¹' orthCompl {x})) = orthCompl {x} := by
  have ht := fig1_orthCompl_table
  have h : ex3F ⁻¹' orthCompl {x} = orthCompl {x} := by
    cases x <;> simp only [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.1] <;> ext y <;> cases y <;> simp [ex3F]
  exact ⟨h, by rw [h], by rw [h, orthCompl_orthCompl_orthCompl]⟩

/-- Every preimage `ex3F ⁻¹' orthCompl {x}` is `⊥`-closed in `Fig1Poset`. -/
theorem isOrthClosed_ex3F_preimage (x : Fig1Poset) : IsOrthClosed (ex3F ⁻¹' orthCompl {x}) :=
  (isOrthClosed_def _).mpr ((ex3F_preimage_table x).2.2.trans (ex3F_preimage_table x).1.symm)

/-- `singletonOp ex3F` and `x ↦ orthCompl (ex3F ⁻¹' orthCompl {x})` are orthogonally adjoint on
`Fig1Poset`. -/
theorem orthogonallyAdjoint_ex3F_preimage :
    OrthogonallyAdjoint (singletonOp ex3F) (fun x ↦ orthCompl (ex3F ⁻¹' orthCompl {x})) :=
  orthogonallyAdjoint_orthCompl_preimage ex3F isOrthClosed_ex3F_preimage

/-! ### Eight-element pseudocomplemented bounded poset (Figure 2) -/

/-- Eight-element pseudocomplemented bounded poset with atoms `a, b` and coatoms `c, d, e, h`
satisfying `a < c, d, e` and `b < d, e, h`. -/
inductive Fig2Poset
  | zero | a | b | c | d | e | h | one
  deriving DecidableEq

namespace Fig2Poset

/-- Finite enumeration of `Fig2Poset`. -/
instance instFintype : Fintype Fig2Poset :=
  ⟨⟨([.zero, .a, .b, .c, .d, .e, .h, .one] : List Fig2Poset), by simp⟩, by rintro ⟨⟩ <;> simp⟩

/-- Boolean decision relation defining the partial order on `Fig2Poset`. -/
def leRel : Fig2Poset → Fig2Poset → Bool
  | .zero, _ | _, .one | .a, .a | .a, .c | .a, .d | .a, .e => true
  | .b, .b | .b, .d | .b, .e | .b, .h | .c, .c | .d, .d | .e, .e | .h, .h => true
  | _, _ => false

/-- Partial order structure on `Fig2Poset`. -/
instance instPartialOrder : PartialOrder Fig2Poset where
  le x y := leRel x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> first | exact absurd hxy (by decide) |
      (cases z <;> first | rfl | exact absurd hyz (by decide))
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> first
      | rfl | exact absurd hxy (by decide) | exact absurd hyx (by decide)

/-- Decidability of `≤` on `Fig2Poset`. -/
instance instDecidableRelLE : DecidableRel (· ≤ · : Fig2Poset → Fig2Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

/-- Bounded order structure on `Fig2Poset` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder Fig2Poset where
  bot := .zero
  bot_le x := by cases x <;> rfl
  top := .one
  le_top x := by cases x <;> rfl

@[simp] theorem bot_eq : (⊥ : Fig2Poset) = .zero := by rfl

@[simp] theorem top_eq : (⊤ : Fig2Poset) = .one := by rfl

private lemma forall_iff (P : Fig2Poset → Prop) :
    (∀ z : Fig2Poset, P z) ↔ P .zero ∧ P .a ∧ P .b ∧ P .c ∧ P .d ∧ P .e ∧ P .h ∧ P .one :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩,
   fun ⟨h0, ha, hb, hc, hd, he, hh, h1⟩ z ↦ by cases z <;> assumption⟩

/-- Explicit pseudocomplement function on `Fig2Poset`. -/
def pcomplVal : Fig2Poset → Fig2Poset
  | .zero => .one | .a | .c => .h | .b | .h => .c | .d | .e | .one => .zero

/-- `Fig2Poset` is a pseudocomplemented poset. -/
instance instHasPosetPCompl : HasPosetPCompl Fig2Poset where
  exists_posetPCompl x := ⟨pcomplVal x, fun y ↦ by
    rw [disjoint_iff_forall_eq_bot, bot_eq, forall_iff]; cases x <;> cases y <;> decide⟩

end Fig2Poset

private lemma fig2_posetPCompl_eq (x : Fig2Poset) : posetPCompl x = Fig2Poset.pcomplVal x :=
  (eq_posetPCompl_iff.mpr fun y ↦ by
    rw [disjoint_iff_forall_eq_bot, Fig2Poset.bot_eq, Fig2Poset.forall_iff]
    cases x <;> cases y <;> decide).symm

/-- Exact values of `Order.posetPCompl` on all eight elements of `Fig2Poset`, including
`posetPCompl .one = .zero` (`≠ .one`). -/
theorem fig2_posetPCompl_table :
    posetPCompl (.zero : Fig2Poset) = .one ∧ posetPCompl (.a : Fig2Poset) = .h ∧
    posetPCompl (.b : Fig2Poset) = .c ∧ posetPCompl (.c : Fig2Poset) = .h ∧
    posetPCompl (.d : Fig2Poset) = .zero ∧ posetPCompl (.e : Fig2Poset) = .zero ∧
    posetPCompl (.h : Fig2Poset) = .c ∧ posetPCompl (.one : Fig2Poset) = .zero ∧
    posetPCompl (.one : Fig2Poset) ≠ .one := by
  simp only [fig2_posetPCompl_eq, Fig2Poset.pcomplVal, and_self, ne_eq, reduceCtorEq,
    not_false_eq_true]

/-- The element `c` of `Fig2Poset` is `posetPCompl`-closed. -/
theorem isPComplClosed_fig2_c : IsPComplClosed (.c : Fig2Poset) := by
  rw [isPComplClosed_iff, fig2_posetPCompl_eq, fig2_posetPCompl_eq]; rfl

/-- The element `h` of `Fig2Poset` is `posetPCompl`-closed. -/
theorem isPComplClosed_fig2_h : IsPComplClosed (.h : Fig2Poset) := by
  rw [isPComplClosed_iff, fig2_posetPCompl_eq, fig2_posetPCompl_eq]; rfl

/-- Piecewise mapping `f` on `Fig2Poset` associated with thresholds `α = c` and `β = h`. -/
def ex1F : Fig2Poset → Fig2Poset
  | .zero | .a | .c => .zero | .b | .d | .h => .a | .e | .one => .c

theorem ex1F_def :
    ex1F = fun | .zero | .a | .c => .zero | .b | .d | .h => .a | .e | .one => .c := by
  funext x; cases x <;> rfl

/-- Piecewise mapping `g` on `Fig2Poset` associated with thresholds `α = c` and `β = h`. -/
def ex1G : Fig2Poset → Fig2Poset
  | .zero | .b | .h => .zero | .a | .c => .h | .d | .e | .one => .b

theorem ex1G_def :
    ex1G = fun | .zero | .b | .h => .zero | .a | .c => .h | .d | .e | .one => .b := by
  funext x; cases x <;> rfl

/-- `ex1F` and `ex1G` are orthogonally adjoint on `Fig2Poset`. -/
theorem orthogonallyAdjointMap_ex1 : OrthogonallyAdjointMap ex1F ex1G :=
  orthogonallyAdjointMap_of_piecewise_pcompl (α := .c) (β := .h)
    (fun x hx ↦ by cases x <;> first | rfl | exact absurd hx (by decide))
    (fun x hx ↦ by rw [fig2_posetPCompl_eq]; cases x <;> first | rfl | exact absurd hx (by decide))
    (fun y hy ↦ by cases y <;> first | rfl | exact absurd hy (by decide))
    (fun y hy ↦ by rw [fig2_posetPCompl_eq]; cases y <;> first | rfl | exact absurd hy (by decide))

/-! ### Seven-element tree poset and non-monotone `⊥`-morphism (Figure 3) -/

/-- Seven-element poset with bottom `zero`, atoms `a, b`, and maximal elements `c, d` above `a`
and `e, g` above `b`. -/
inductive Fig3Poset
  | zero | a | b | c | d | e | g
  deriving DecidableEq

namespace Fig3Poset

/-- Finite enumeration of `Fig3Poset`. -/
instance instFintype : Fintype Fig3Poset :=
  ⟨⟨([.zero, .a, .b, .c, .d, .e, .g] : List Fig3Poset), by simp⟩, by rintro ⟨⟩ <;> simp⟩

/-- Boolean decision relation defining the partial order on `Fig3Poset`. -/
def leRel : Fig3Poset → Fig3Poset → Bool
  | .zero, _ | .a, .a | .a, .c | .a, .d | .b, .b | .b, .e | .b, .g => true
  | .c, .c | .d, .d | .e, .e | .g, .g => true
  | _, _ => false

/-- Partial order structure on `Fig3Poset`. -/
instance instPartialOrder : PartialOrder Fig3Poset where
  le x y := leRel x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> first | exact absurd hxy (by decide) |
      (cases z <;> first | rfl | exact absurd hyz (by decide))
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> first
      | rfl | exact absurd hxy (by decide) | exact absurd hyx (by decide)

/-- Decidability of `≤` on `Fig3Poset`. -/
instance instDecidableRelLE : DecidableRel (· ≤ · : Fig3Poset → Fig3Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

/-- Bottom-element structure on `Fig3Poset`. -/
instance instOrderBot : OrderBot Fig3Poset where
  bot := .zero
  bot_le x := by cases x <;> rfl

@[simp] theorem bot_eq : (⊥ : Fig3Poset) = .zero := by rfl

end Fig3Poset

private lemma fig3_forall_iff (P : Fig3Poset → Prop) :
    (∀ z : Fig3Poset, P z) ↔ P .zero ∧ P .a ∧ P .b ∧ P .c ∧ P .d ∧ P .e ∧ P .g :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _, h _, h _, h _⟩,
   fun ⟨h0, ha, hb, hc, hd, he, hg⟩ z ↦ by cases z <;> assumption⟩

private def fig3Disj (x y : Fig3Poset) : Bool :=
  !([Fig3Poset.a, .b, .c, .d, .e, .g].any fun z ↦ Fig3Poset.leRel z x && Fig3Poset.leRel z y)

private lemma fig3_disjoint_iff (x y : Fig3Poset) : Disjoint x y ↔ fig3Disj x y = true := by
  rw [disjoint_iff_forall_eq_bot, Fig3Poset.bot_eq, fig3_forall_iff]
  cases x <;> cases y <;> decide

/-- Explicit `⊥`-morphism on `Fig3Poset` that is neither monotone nor inflationary/deflationary. -/
def exFig3F : Fig3Poset → Fig3Poset
  | .zero => .zero | .a => .d | .b => .e | .c | .d => .a | .e | .g => .b

theorem exFig3F_def : exFig3F = fun
    | .zero => .zero | .a => .d | .b => .e | .c | .d => .a | .e | .g => .b := by
  funext x; cases x <;> rfl

/-- `exFig3F` is a `⊥`-morphism on `Fig3Poset`. -/
theorem isOrthMorphism_exFig3F : IsOrthMorphism exFig3F := by
  rw [isOrthMorphism_iff]
  intro x y hxy
  rw [fig3_disjoint_iff] at hxy ⊢
  cases x <;> cases y <;> first | exact absurd hxy (by decide) | decide

/-- `exFig3F` is not monotone because `a ≤ c` whereas `exFig3F a = d ≰ a = exFig3F c`. -/
theorem not_monotone_exFig3F : ¬ Monotone exFig3F := fun hmono ↦
  absurd (hmono (by decide : Fig3Poset.a ≤ .c)) (by decide)

/-- `exFig3F` does not satisfy `∀ x, exFig3F x ≤ x` because `exFig3F a = d ≰ a`. -/
theorem not_forall_le_exFig3F : ¬ ∀ x : Fig3Poset, exFig3F x ≤ x := fun hle ↦
  absurd (hle .a) (by decide)

/-! ### Four-element three-atom poset and Dedekind–MacNeille non-extendability (Figures 4–5) -/

/-- Four-element poset with bottom `zero` and three pairwise incomparable atoms `a, b, c`. -/
inductive Fig4Poset
  | zero | a | b | c
  deriving DecidableEq

namespace Fig4Poset

/-- Finite enumeration of `Fig4Poset`. -/
instance instFintype : Fintype Fig4Poset :=
  ⟨⟨([.zero, .a, .b, .c] : List Fig4Poset), by simp⟩, by rintro ⟨⟩ <;> simp⟩

/-- Boolean decision relation defining the partial order on `Fig4Poset`. -/
def leRel : Fig4Poset → Fig4Poset → Bool
  | .zero, _ | .a, .a | .b, .b | .c, .c => true
  | _, _ => false

/-- Partial order structure on `Fig4Poset`. -/
instance instPartialOrder : PartialOrder Fig4Poset where
  le x y := leRel x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> first | exact absurd hxy (by decide) |
      (cases z <;> first | rfl | exact absurd hyz (by decide))
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> first
      | rfl | exact absurd hxy (by decide) | exact absurd hyx (by decide)

/-- Decidability of `≤` on `Fig4Poset`. -/
instance instDecidableRelLE : DecidableRel (· ≤ · : Fig4Poset → Fig4Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

/-- Bottom-element structure on `Fig4Poset`. -/
instance instOrderBot : OrderBot Fig4Poset where
  bot := .zero
  bot_le x := by cases x <;> rfl

@[simp] theorem bot_eq : (⊥ : Fig4Poset) = .zero := by rfl

end Fig4Poset

private lemma fig4_forall_iff (P : Fig4Poset → Prop) :
    (∀ z : Fig4Poset, P z) ↔ P .zero ∧ P .a ∧ P .b ∧ P .c :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h0, ha, hb, hc⟩ z ↦ by cases z <;> assumption⟩

private lemma fig4_exists_iff (P : Fig4Poset → Prop) :
    (∃ z : Fig4Poset, P z) ↔ P .zero ∨ P .a ∨ P .b ∨ P .c :=
  ⟨fun ⟨z, hz⟩ ↦ by cases z <;> simp [hz], by rintro (h | h | h | h) <;> exact ⟨_, h⟩⟩

/-- Two elements of `Fig4Poset` are disjoint if and only if at least one is `zero` or they are
distinct atoms. -/
theorem Fig4Poset.disjoint_iff (x y : Fig4Poset) :
    Disjoint x y ↔ x = .zero ∨ y = .zero ∨ x ≠ y := by
  rw [disjoint_iff_forall_eq_bot, Fig4Poset.bot_eq, fig4_forall_iff]
  cases x <;> cases y <;> decide

/-- Monotone self-adjoint projection `f` on `Fig4Poset` annihilating `a` and fixing `b` and `c`. -/
def exFig4F : Fig4Poset → Fig4Poset
  | .zero | .a => .zero | .b => .b | .c => .c

theorem exFig4F_def : exFig4F = fun | .zero | .a => .zero | .b => .b | .c => .c := by
  funext x; cases x <;> rfl

/-- `exFig4F` is monotone on `Fig4Poset`. -/
theorem monotone_exFig4F : Monotone exFig4F := fun x y hxy ↦ by
  cases x <;> cases y <;> first | rfl | exact absurd hxy (by decide)

/-- `exFig4F` is orthogonally adjoint to itself on `Fig4Poset`. -/
theorem orthogonallyAdjointMap_exFig4F : OrthogonallyAdjointMap exFig4F exFig4F := by
  rw [orthogonallyAdjointMap_iff]
  intro x y
  rw [disjoint_iff_forall_eq_bot, disjoint_iff_forall_eq_bot, Fig4Poset.bot_eq,
    fig4_forall_iff, fig4_forall_iff]
  cases x <;> cases y <;> decide

private lemma fig4_dedekindCut_top_of_pair {A : DedekindCut Fig4Poset} {x y : Fig4Poset}
    (hx : x ∈ A.left) (hy : y ∈ A.left) (hxy : ¬ ∃ u : Fig4Poset, x ≤ u ∧ y ≤ u) : A = ⊤ :=
  top_unique <| (DedekindCut.biSup_left_principal (⊤ : DedekindCut Fig4Poset)) ▸
    iSup₂_le fun _ _ ↦ DedekindCut.principal_le_iff.mpr <| A.lowerBounds_right ▸ fun u hu ↦
      (hxy ⟨u, (A.upperBounds_left ▸ hu) hx, (A.upperBounds_left ▸ hu) hy⟩).elim

private lemma fig4_cut_eq_principal {A : DedekindCut Fig4Poset} {x : Fig4Poset}
    (h0 : Fig4Poset.zero ∈ A.left ↔ .zero ≤ x) (ha : Fig4Poset.a ∈ A.left ↔ .a ≤ x)
    (hb : Fig4Poset.b ∈ A.left ↔ .b ≤ x) (hc : Fig4Poset.c ∈ A.left ↔ .c ≤ x) :
    A = DedekindCut.principal x :=
  DedekindCut.ext <| Set.ext fun z ↦ by
    rw [DedekindCut.left_principal, mem_Iic]; cases z <;> assumption

/-- Every element of the Dedekind–MacNeille completion `DedekindCut Fig4Poset` is `⊥`, a principal
atom cut, or `⊤` (forming the five-element modular lattice $M_3$). -/
theorem dedekindCut_fig4_eq_cases (A : DedekindCut Fig4Poset) :
    A = ⊥ ∨ A = DedekindCut.principal .a ∨ A = DedekindCut.principal .b ∨
      A = DedekindCut.principal .c ∨ A = ⊤ := by
  have h0 : Fig4Poset.zero ∈ A.left := A.lowerBounds_right ▸ fun _ _ ↦ bot_le
  have hno : ∀ {x y : Fig4Poset}, x ≠ .zero → y ≠ .zero → x ≠ y →
      ¬ ∃ u : Fig4Poset, x ≤ u ∧ y ≤ u := by
    intro x y hx hy hne; rw [fig4_exists_iff]
    cases x <;> cases y <;> simp at hx hy hne <;> decide
  by_cases ha : Fig4Poset.a ∈ A.left <;> by_cases hb : Fig4Poset.b ∈ A.left <;>
    by_cases hc : Fig4Poset.c ∈ A.left
  · exact Or.inr (Or.inr (Or.inr (Or.inr (fig4_dedekindCut_top_of_pair ha hb
      (hno (by decide) (by decide) (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (fig4_dedekindCut_top_of_pair ha hb
      (hno (by decide) (by decide) (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (fig4_dedekindCut_top_of_pair ha hc
      (hno (by decide) (by decide) (by decide))))))
  · exact Or.inr (Or.inl (fig4_cut_eq_principal (iff_of_true h0 rfl) (iff_of_true ha rfl)
      (iff_of_false hb (by decide)) (iff_of_false hc (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (fig4_dedekindCut_top_of_pair hb hc
      (hno (by decide) (by decide) (by decide))))))
  · exact Or.inr (Or.inr (Or.inl (fig4_cut_eq_principal (iff_of_true h0 rfl)
      (iff_of_false ha (by decide)) (iff_of_true hb rfl) (iff_of_false hc (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (fig4_cut_eq_principal (iff_of_true h0 rfl)
      (iff_of_false ha (by decide)) (iff_of_false hb (by decide)) (iff_of_true hc rfl)))))
  · exact Or.inl ((fig4_cut_eq_principal (iff_of_true h0 rfl) (iff_of_false ha (by decide))
      (iff_of_false hb (by decide)) (iff_of_false hc (by decide))).trans DedekindCut.principal_bot)

/-- No pair of mappings `g, h` on `DedekindCut Fig4Poset` extending `exFig4F` along
`DedekindCut.principal` can be orthogonally adjoint. -/
theorem not_exists_orthogonallyAdjointMap_extension_fig4 :
    ¬ ∃ g h : DedekindCut Fig4Poset → DedekindCut Fig4Poset,
      (∀ x : Fig4Poset, g (DedekindCut.principal x) = DedekindCut.principal (exFig4F x)) ∧
      (∀ x : Fig4Poset, h (DedekindCut.principal x) = DedekindCut.principal (exFig4F x)) ∧
      OrthogonallyAdjointMap g h := by
  rintro ⟨g, h, -, hh, hadj⟩
  rw [orthogonallyAdjointMap_iff] at hadj
  have ha : Disjoint (g ⊤) (DedekindCut.principal .a) := by
    rw [hadj ⊤ (DedekindCut.principal .a), hh .a, exFig4F, ← Fig4Poset.bot_eq,
      DedekindCut.principal_bot]
    exact disjoint_bot_right
  have hnd : ∀ x : Fig4Poset, x ≠ .zero → x ≠ .a →
      ¬ Disjoint (g ⊤) (DedekindCut.principal x) := fun x hx0 hxa hdx ↦ by
    have hfx : exFig4F x = x := by
      cases x with | zero => exact (hx0 rfl).elim | a => exact (hxa rfl).elim | b | c => rfl
    have htopx : Disjoint (⊤ : DedekindCut Fig4Poset) (DedekindCut.principal x) := by
      simpa only [hh x, hfx] using (hadj ⊤ (DedekindCut.principal x)).mp hdx
    exact hx0 (DedekindCut.principal_inj.mp
      ((disjoint_top.mp htopx.symm).trans DedekindCut.principal_bot.symm))
  have hpd : ∀ x y : Fig4Poset, x ≠ y →
      Disjoint (DedekindCut.principal x) (DedekindCut.principal y) := fun x y hne ↦ by
    rw [disjoint_principal_dedekindCut_iff, disjoint_iff_forall_eq_bot, Fig4Poset.bot_eq,
      fig4_forall_iff]
    cases x <;> cases y <;> first | exact (hne rfl).elim | decide
  rcases dedekindCut_fig4_eq_cases (g ⊤) with hg | hg | hg | hg | hg
  · exact hnd .b (by decide) (by decide) (hg ▸ disjoint_bot_left)
  · exact hnd .b (by decide) (by decide) (hg ▸ hpd .a .b (by decide))
  · exact hnd .c (by decide) (by decide) (hg ▸ hpd .b .c (by decide))
  · exact hnd .b (by decide) (by decide) (hg ▸ hpd .c .b (by decide))
  · have hbot : DedekindCut.principal (Fig4Poset.a) = ⊥ := disjoint_top.mp (hg ▸ ha).symm
    rw [← DedekindCut.principal_bot, DedekindCut.principal_inj] at hbot; cases hbot

end Papers.arxiv_2608_29732
