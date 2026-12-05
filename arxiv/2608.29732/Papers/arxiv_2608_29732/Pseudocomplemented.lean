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

public import PaperLib.Order.Heyting.SemiHeyting.PseudocomplementedPoset
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2608_29732.Basic

/-!
# Orthogonal Adjointness in Pseudocomplemented Posets and Order-Automorphisms

Formalization of orthogonal adjointness in pseudocomplemented posets, piecewise constructions
indexed by `posetPCompl`-closed elements, properties of double pseudocomplementation,
meet-semilattice and order automorphisms, preimage-based orthogonal adjoints, and uniqueness under
order-automorphism hypotheses, proven under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29732.orthCompl_singleton_eq_Iic_posetPCompl`,
  `Papers.arxiv_2608_29732.orthCompl_Iic_eq_Iic_posetPCompl`,
  `Papers.arxiv_2608_29732.orthCompl_orthCompl_singleton_eq_Iic`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_iff_subset_Iic_posetPCompl`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_iff_le_posetPCompl`:
  bridge between orthogonal complements and `Order.posetPCompl`.
- `Papers.arxiv_2608_29732.piecewisePComplMap`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_of_piecewise_pcompl`,
  `Papers.arxiv_2608_29732.posetPCompl_piecewisePComplMap_of_not_le`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_piecewisePComplMap`:
  piecewise construction of orthogonally adjoint mappings from `*-closed` elements.
- `Papers.arxiv_2608_29732.orthogonallyAdjoint_le_posetPCompl_iff`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_le_posetPCompl_tfae`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_doublePosetPCompl`:
  four-way equivalence for `Order.posetPCompl` bounds and self-adjointness of double
  pseudocomplementation.
- `Papers.arxiv_2608_29732.orthogonallyAdjointMap_of_map_inf_equiv`,
  `Papers.arxiv_2608_29732.orthogonallyAdjointMap_orderIso_symm`:
  orthogonal adjointness of meet-semilattice and order automorphisms with their inverses.
- `Papers.arxiv_2608_29732.orthogonallyAdjoint_orthCompl_preimage`:
  explicit construction of an orthogonally adjoint operator via `orthCompl` of preimages.
- `Papers.arxiv_2608_29732.isLeast_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`,
  `Papers.arxiv_2608_29732.le_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`,
  `Papers.arxiv_2608_29732.unique_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`:
  least-element characterization and uniqueness under double-pseudocomplement comparability.
- `Papers.arxiv_2608_29732.forall_isPComplClosed_of_orderIso_hyp`,
  `Papers.arxiv_2608_29732.unique_orthogonallyAdjointMap_of_orderIso`,
  `Papers.arxiv_2608_29732.isPComplClosed_implies_orderIso_hyps`:
  explicit description and uniqueness of the orthogonal adjoint of an order-automorphism.

## Source correspondence

`Bot_Cha_Lae_Orthogonal_adjointness.tex` (`arXiv:2608.29732`),
lines 375–572:

- Lines 375–387: `orthCompl_singleton_eq_Iic_posetPCompl`, `orthCompl_Iic_eq_Iic_posetPCompl`,
  `orthCompl_orthCompl_singleton_eq_Iic`, `orthogonallyAdjoint_iff_subset_Iic_posetPCompl`,
  `orthogonallyAdjointMap_iff_le_posetPCompl`.
- Lines 389–403: `piecewisePComplMap`,
  `orthogonallyAdjointMap_of_piecewise_pcompl`, `posetPCompl_piecewisePComplMap_of_not_le`,
  `orthogonallyAdjointMap_piecewisePComplMap`.
- Lines 466–485: `orthogonallyAdjoint_le_posetPCompl_iff`,
  `orthogonallyAdjoint_le_posetPCompl_tfae`, `orthogonallyAdjointMap_doublePosetPCompl`.
- Lines 487–496: `orthogonallyAdjointMap_of_map_inf_equiv`,
  `orthogonallyAdjointMap_orderIso_symm`.
- Lines 522–539: `orthogonallyAdjoint_orthCompl_preimage`.
- Lines 541–551: `isLeast_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`,
  `unique_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`.
- Lines 553–571: `forall_isPComplClosed_of_orderIso_hyp`,
  `unique_orthogonallyAdjointMap_of_orderIso`, `isPComplClosed_implies_orderIso_hyps`.

## Formalization notes

In Lemma `\label{lem2}` (lines 541–551), uniqueness of `g` holds among mappings `g'` satisfying
both orthogonal adjointness to `f` and `∀ a b, g' b ≤ a ↔ g' b ≤ a^{**}`
(`unique_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`); without that comparability
condition on `g'`, only `g y ≤ g' y` holds in general
(`le_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`). In Theorem `\label{th2}`
(lines 559–571), the comparability hypothesis on `g` forces every element to be `*-closed`
(`forall_isPComplClosed_of_orderIso_hyp`), yielding unconditional uniqueness over all mappings
orthogonally adjoint to `f` (`unique_orthogonallyAdjointMap_of_orderIso`).
-/

public section

namespace Papers.arxiv_2608_29732

open PaperLib.Order Order Set

/-! ### Pseudocomplemented poset orthogonality bridge -/

section PseudocomplementedBridge

variable {P : Type*} [PartialOrder P] [OrderBot P] [HasPosetPCompl P]

/-- In a pseudocomplemented poset, the orthogonal complement of `{a}` is the principal order
ideal generated by `Order.posetPCompl a`. -/
theorem orthCompl_singleton_eq_Iic_posetPCompl (a : P) :
    orthCompl ({a} : Set P) = Iic (posetPCompl a) := by
  ext x
  simp [le_posetPCompl_iff]

/-- In a pseudocomplemented poset, `Order.posetPCompl a` is the greatest element of
`orthCompl {a}`. -/
theorem isGreatest_orthCompl_singleton (a : P) :
    IsGreatest (orthCompl ({a} : Set P)) (posetPCompl a) := by
  rw [orthCompl_singleton_eq_Iic_posetPCompl]
  exact isGreatest_Iic

/-- In a pseudocomplemented poset, the orthogonal complement of `Set.Iic a` equals
`Set.Iic (Order.posetPCompl a)`. -/
theorem orthCompl_Iic_eq_Iic_posetPCompl (a : P) :
    orthCompl (Iic a) = Iic (posetPCompl a) := by
  ext x
  simp only [mem_orthCompl_iff, mem_Iic, le_posetPCompl_iff]
  exact ⟨fun h ↦ h a le_rfl, fun h y hy ↦ h.mono_right hy⟩

/-- In a pseudocomplemented poset, the double orthogonal complement of `{a}` is the principal
order ideal generated by `Order.posetPCompl (Order.posetPCompl a)`. -/
theorem orthCompl_orthCompl_singleton_eq_Iic (a : P) :
    orthCompl (orthCompl ({a} : Set P)) = Iic (posetPCompl (posetPCompl a)) := by
  rw [orthCompl_singleton_eq_Iic_posetPCompl, orthCompl_Iic_eq_Iic_posetPCompl]

/-- Operators `f` and `g` on a pseudocomplemented poset are orthogonally adjoint iff
`f x ⊆ Set.Iic (Order.posetPCompl y) ↔ g y ⊆ Set.Iic (Order.posetPCompl x)` for all `x, y`. -/
theorem orthogonallyAdjoint_iff_subset_Iic_posetPCompl (f g : PosetOp P) :
    OrthogonallyAdjoint f g ↔
      ∀ x y : P, f x ⊆ Iic (posetPCompl y) ↔ g y ⊆ Iic (posetPCompl x) := by
  simp only [orthogonallyAdjoint_iff_subset_orthCompl, orthCompl_singleton_eq_Iic_posetPCompl]

/-- Mappings `f` and `g` on a pseudocomplemented poset are orthogonally adjoint iff
`f x ≤ Order.posetPCompl y ↔ g y ≤ Order.posetPCompl x` for all `x, y`. -/
theorem orthogonallyAdjointMap_iff_le_posetPCompl (f g : P → P) :
    OrthogonallyAdjointMap f g ↔
      ∀ x y : P, f x ≤ posetPCompl y ↔ g y ≤ posetPCompl x := by
  have h := orthogonallyAdjoint_iff_subset_Iic_posetPCompl (singletonOp f) (singletonOp g)
  simp only [singletonOp_apply, singleton_subset_iff, mem_Iic] at h
  exact h

end PseudocomplementedBridge

/-! ### Piecewise construction of orthogonally adjoint mappings -/

section PiecewiseConstruction

variable {P : Type*} [PartialOrder P] [OrderBot P] [HasPosetPCompl P]

/-- Canonical piecewise mapping in a pseudocomplemented poset sending elements `≤ α` to `⊥` and
elements `¬ a ≤ α` to `Order.posetPCompl β`. -/
noncomputable def piecewisePComplMap (α β : P) : P → P :=
  fun a ↦ by classical exact if a ≤ α then ⊥ else posetPCompl β

/-- Definitional characterization of `piecewisePComplMap`. -/
theorem piecewisePComplMap_def (α β : P) :
    piecewisePComplMap α β =
      fun a ↦ by classical exact if a ≤ α then ⊥ else posetPCompl β := by
  rfl

@[simp, grind =] lemma piecewisePComplMap_of_le {α β a : P} (ha : a ≤ α) :
    piecewisePComplMap α β a = ⊥ := by
  classical
  rw [piecewisePComplMap_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ha h

@[simp, grind =] lemma piecewisePComplMap_of_not_le {α β a : P} (ha : ¬ a ≤ α) :
    piecewisePComplMap α β a = posetPCompl β := by
  classical
  rw [piecewisePComplMap_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ha

private lemma disjoint_of_piecewise_pcompl {α β : P} {f : P → P}
    (hf_le : ∀ a ≤ α, f a = ⊥) (hf_not_le : ∀ a : P, ¬ a ≤ α → posetPCompl (f a) = β)
    (a b : P) : Disjoint (f a) b ↔ a ≤ α ∨ b ≤ β := by
  by_cases ha : a ≤ α
  · simp [hf_le a ha, ha]
  · rw [disjoint_comm, ← le_posetPCompl_iff, hf_not_le a ha]
    simp [ha]

/-- Any two mappings `f, g : P → P` defined piecewise with respect to `α` and `β` by sending
elements below the threshold to `⊥` and other elements to preimages of the opposite threshold
under `Order.posetPCompl` are orthogonally adjoint. -/
theorem orthogonallyAdjointMap_of_piecewise_pcompl {α β : P} {f g : P → P}
    (hf_le : ∀ a ≤ α, f a = ⊥) (hf_not_le : ∀ a : P, ¬ a ≤ α → posetPCompl (f a) = β)
    (hg_le : ∀ b ≤ β, g b = ⊥) (hg_not_le : ∀ b : P, ¬ b ≤ β → posetPCompl (g b) = α) :
    OrthogonallyAdjointMap f g := by
  rw [orthogonallyAdjointMap_iff]
  intro a b
  calc
    Disjoint (f a) b ↔ a ≤ α ∨ b ≤ β :=
      disjoint_of_piecewise_pcompl hf_le hf_not_le a b
    _ ↔ b ≤ β ∨ a ≤ α := or_comm
    _ ↔ Disjoint (g b) a := (disjoint_of_piecewise_pcompl hg_le hg_not_le b a).symm
    _ ↔ Disjoint a (g b) := disjoint_comm

/-- When `β` is `posetPCompl`-closed, the off-threshold value of `piecewisePComplMap α β` has
pseudocomplement `β`. -/
theorem posetPCompl_piecewisePComplMap_of_not_le {α β : P} (hβ : IsPComplClosed β)
    {a : P} (ha : ¬ a ≤ α) : posetPCompl (piecewisePComplMap α β a) = β := by
  rw [piecewisePComplMap_of_not_le ha, (isPComplClosed_iff).mp hβ]

/-- For `posetPCompl`-closed elements `α` and `β`, `piecewisePComplMap α β` and
`piecewisePComplMap β α` are orthogonally adjoint. -/
theorem orthogonallyAdjointMap_piecewisePComplMap {α β : P}
    (hα : IsPComplClosed α) (hβ : IsPComplClosed β) :
    OrthogonallyAdjointMap (piecewisePComplMap α β) (piecewisePComplMap β α) :=
  orthogonallyAdjointMap_of_piecewise_pcompl
    (fun _ ha ↦ piecewisePComplMap_of_le ha)
    (fun _ ha ↦ posetPCompl_piecewisePComplMap_of_not_le hβ ha)
    (fun _ hb ↦ piecewisePComplMap_of_le hb)
    (fun _ hb ↦ posetPCompl_piecewisePComplMap_of_not_le hα hb)

end PiecewiseConstruction

/-! ### Double pseudocomplementation and four-way equivalence -/

section DoublePseudocomplement

variable {P : Type*} [PartialOrder P] [OrderBot P] [HasPosetPCompl P]

/-- For orthogonally adjoint operators `f, g : PosetOp P` and `a : P`, the inclusions
`f a ⊆ Iic (a*)`, `f (a**) ⊆ Iic (a*)`, `g a ⊆ Iic (a*)`, and `g (a**) ⊆ Iic (a*)` are
mutually equivalent. -/
theorem orthogonallyAdjoint_le_posetPCompl_iff {f g : PosetOp P}
    (hadj : OrthogonallyAdjoint f g) (a : P) :
    (f a ⊆ Iic (posetPCompl a) ↔
      f (posetPCompl (posetPCompl a)) ⊆ Iic (posetPCompl a)) ∧
    (f (posetPCompl (posetPCompl a)) ⊆ Iic (posetPCompl a) ↔
      g a ⊆ Iic (posetPCompl a)) ∧
    (g a ⊆ Iic (posetPCompl a) ↔
      g (posetPCompl (posetPCompl a)) ⊆ Iic (posetPCompl a)) := by
  have h := (orthogonallyAdjoint_iff_subset_Iic_posetPCompl f g).mp hadj
  have h23 :
      f (posetPCompl (posetPCompl a)) ⊆ Iic (posetPCompl a) ↔
        g a ⊆ Iic (posetPCompl a) := by
    rw [h (posetPCompl (posetPCompl a)) a, posetPCompl_pcompl_pcompl]
  have h31 : g a ⊆ Iic (posetPCompl a) ↔ f a ⊆ Iic (posetPCompl a) := (h a a).symm
  have h14 :
      f a ⊆ Iic (posetPCompl a) ↔
        g (posetPCompl (posetPCompl a)) ⊆ Iic (posetPCompl a) := by
    calc
      f a ⊆ Iic (posetPCompl a)
        ↔ f a ⊆ Iic (posetPCompl (posetPCompl (posetPCompl a))) := by
          rw [posetPCompl_pcompl_pcompl]
      _ ↔ g (posetPCompl (posetPCompl a)) ⊆ Iic (posetPCompl a) :=
          h a (posetPCompl (posetPCompl a))
  refine ⟨?_, h23, ?_⟩
  · exact h31.symm.trans h23.symm
  · exact h31.trans h14

/-- `List.TFAE` formulation of the four-way equivalence for orthogonally adjoint operators at
`a` and `a**`. -/
theorem orthogonallyAdjoint_le_posetPCompl_tfae {f g : PosetOp P}
    (hadj : OrthogonallyAdjoint f g) (a : P) :
    List.TFAE
      [f a ⊆ Iic (posetPCompl a),
       f (posetPCompl (posetPCompl a)) ⊆ Iic (posetPCompl a),
       g a ⊆ Iic (posetPCompl a),
       g (posetPCompl (posetPCompl a)) ⊆ Iic (posetPCompl a)] := by
  obtain ⟨h12, h23, h34⟩ := orthogonallyAdjoint_le_posetPCompl_iff hadj a
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Double pseudocomplementation `x ↦ Order.posetPCompl (Order.posetPCompl x)` is orthogonally
adjoint to itself as a mapping on `P`. -/
theorem orthogonallyAdjointMap_doublePosetPCompl :
    OrthogonallyAdjointMap
      (fun x : P ↦ posetPCompl (posetPCompl x))
      (fun x : P ↦ posetPCompl (posetPCompl x)) := by
  rw [orthogonallyAdjointMap_iff_le_posetPCompl]
  intro x y
  have h := (orthogonallyAdjoint_iff_subset_orthCompl _ _).mp
    (orthogonallyAdjoint_doubleOrthCompl (P := P)) x y
  rw [orthCompl_orthCompl_singleton_eq_Iic, orthCompl_orthCompl_singleton_eq_Iic,
    orthCompl_singleton_eq_Iic_posetPCompl, orthCompl_singleton_eq_Iic_posetPCompl,
    Iic_subset_Iic, Iic_subset_Iic] at h
  exact h

end DoublePseudocomplement

/-! ### Automorphisms of meet-semilattices and posets with 0 -/

section Automorphisms

/-- Every meet-semilattice automorphism of a meet-semilattice with `⊥` is orthogonally adjoint
to its inverse. -/
theorem orthogonallyAdjointMap_of_map_inf_equiv {P : Type*} [SemilatticeInf P] [OrderBot P]
    (f : P ≃ P) (hf : ∀ x y : P, f (x ⊓ y) = f x ⊓ f y) :
    OrthogonallyAdjointMap f f.symm := by
  have hmono : ∀ u v : P, u ≤ v → f u ≤ f v := fun u v huv ↦ by
    have hinf : f u ⊓ f v = f u := by rw [← hf u v, inf_eq_left.mpr huv]
    exact inf_eq_left.mp hinf
  have hfbot : f ⊥ = ⊥ :=
    le_bot_iff.mp ((hmono ⊥ (f.symm ⊥) bot_le).trans_eq (f.apply_symm_apply ⊥))
  have hsymm_bot : f.symm ⊥ = ⊥ := by
    calc
      f.symm ⊥ = f.symm (f ⊥) := by rw [hfbot]
      _ = ⊥ := f.symm_apply_apply ⊥
  have hsymm_inf : ∀ x y : P, f.symm (x ⊓ y) = f.symm x ⊓ f.symm y := fun x y ↦
    f.injective (by simp [hf])
  rw [orthogonallyAdjointMap_iff]
  intro a b
  calc
    Disjoint (f a) b ↔ f a ⊓ b = ⊥ := disjoint_iff
    _ ↔ f.symm (f a ⊓ b) = f.symm ⊥ := f.symm.apply_eq_iff_eq.symm
    _ ↔ f.symm (f a) ⊓ f.symm b = ⊥ := by rw [hsymm_inf, hsymm_bot]
    _ ↔ a ⊓ f.symm b = ⊥ := by rw [f.symm_apply_apply]
    _ ↔ Disjoint a (f.symm b) := disjoint_iff.symm

private lemma map_bot_of_orderIso_self {P : Type*} [PartialOrder P] [OrderBot P] (e : P ≃o P) :
    e ⊥ = ⊥ :=
  le_bot_iff.mp ((e.monotone (bot_le : ⊥ ≤ e.symm ⊥)).trans_eq (e.apply_symm_apply ⊥))

/-- Every order automorphism of a poset with `⊥` is orthogonally adjoint to its inverse. -/
theorem orthogonallyAdjointMap_orderIso_symm {P : Type*} [PartialOrder P] [OrderBot P]
    (e : P ≃o P) : OrthogonallyAdjointMap e e.symm := by
  rw [orthogonallyAdjointMap_iff]
  intro a b
  constructor
  · intro h z hza hzb
    have hle : e z ≤ ⊥ :=
      h (e.monotone hza) ((e.monotone hzb).trans_eq (e.apply_symm_apply b))
    rw [← map_bot_of_orderIso_self e, e.le_iff_le] at hle
    exact hle
  · intro h w hwa hwb
    have hle : e.symm w ≤ ⊥ :=
      h (e.symm_apply_le.mpr hwa) (e.symm.monotone hwb)
    rw [← e.apply_symm_apply w, ← map_bot_of_orderIso_self e, e.le_iff_le]
    exact hle

end Automorphisms

/-! ### Explicit preimage adjoints -/

section PreimageAdjoint

/-- If `f ⁻¹' orthCompl {x}` is `⊥`-closed for every `x : P`, then the operator
`x ↦ orthCompl (f ⁻¹' orthCompl {x})` is orthogonally adjoint to `singletonOp f`. -/
theorem orthogonallyAdjoint_orthCompl_preimage {P : Type*} [PartialOrder P] [OrderBot P]
    (f : P → P) (hclosed : ∀ x : P, IsOrthClosed (f ⁻¹' orthCompl {x})) :
    OrthogonallyAdjoint (singletonOp f) (fun x ↦ orthCompl (f ⁻¹' orthCompl {x})) := by
  rw [orthogonallyAdjoint_iff_subset_orthCompl]
  intro a b
  calc
    singletonOp f a ⊆ orthCompl {b}
      ↔ a ∈ f ⁻¹' orthCompl {b} := by simp
    _ ↔ a ∈ orthCompl (orthCompl (f ⁻¹' orthCompl {b})) := by
        rw [(isOrthClosed_iff _).mp (hclosed b)]
    _ ↔ {a} ⊆ orthCompl (orthCompl (f ⁻¹' orthCompl {b})) := by simp
    _ ↔ orthCompl (f ⁻¹' orthCompl {b}) ⊆ orthCompl {a} := subset_orthCompl_comm

end PreimageAdjoint

/-! ### Uniqueness under double-pseudocomplement comparability -/

section Uniqueness

variable {P : Type*} [PartialOrder P] [OrderBot P] [HasPosetPCompl P]

private lemma le_iff_op_posetPCompl_subset {f : PosetOp P} {g : P → P}
    (hadj : OrthogonallyAdjoint f (singletonOp g))
    (hreg : ∀ a b : P, g b ≤ a ↔ g b ≤ posetPCompl (posetPCompl a)) (a b : P) :
    g b ≤ a ↔ f (posetPCompl a) ⊆ Iic (posetPCompl b) := by
  calc
    g b ≤ a ↔ g b ≤ posetPCompl (posetPCompl a) := hreg a b
    _ ↔ singletonOp g b ⊆ Iic (posetPCompl (posetPCompl a)) := by simp
    _ ↔ f (posetPCompl a) ⊆ Iic (posetPCompl b) :=
        ((orthogonallyAdjoint_iff_subset_Iic_posetPCompl f (singletonOp g)).mp hadj
          (posetPCompl a) b).symm

/-- If `f : PosetOp P` and `g : P → P` are orthogonally adjoint and `g` satisfies
`g b ≤ a ↔ g b ≤ a**` for all `a, b`, then `g y` is the least element of
`{x | f (x*) ⊆ Iic (y*)}` for every `y : P`. -/
theorem isLeast_orthogonallyAdjointMap_of_equiv_doublePosetPCompl {f : PosetOp P} {g : P → P}
    (hadj : OrthogonallyAdjoint f (singletonOp g))
    (hreg : ∀ a b : P, g b ≤ a ↔ g b ≤ posetPCompl (posetPCompl a)) :
    ∀ y : P, IsLeast {x : P | f (posetPCompl x) ⊆ Iic (posetPCompl y)} (g y) := by
  intro y
  refine ⟨?_, ?_⟩
  · exact (le_iff_op_posetPCompl_subset hadj hreg (g y) y).mp le_rfl
  · intro x hx
    exact (le_iff_op_posetPCompl_subset hadj hreg x y).mpr hx

/-- Under the hypotheses of `isLeast_orthogonallyAdjointMap_of_equiv_doublePosetPCompl`, `g y`
lies below `g' y` for any mapping `g'` orthogonally adjoint to `f`. -/
theorem le_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl {f : PosetOp P} {g g' : P → P}
    (hadj : OrthogonallyAdjoint f (singletonOp g))
    (hreg : ∀ a b : P, g b ≤ a ↔ g b ≤ posetPCompl (posetPCompl a))
    (hadj' : OrthogonallyAdjoint f (singletonOp g')) :
    ∀ y : P, g y ≤ g' y := by
  intro y
  have hleast := isLeast_orthogonallyAdjointMap_of_equiv_doublePosetPCompl hadj hreg y
  refine hleast.2 ?_
  have hadj'' :=
    ((orthogonallyAdjoint_iff_subset_Iic_posetPCompl f (singletonOp g')).mp hadj'
      (posetPCompl (g' y)) y).mpr
  refine hadj'' ?_
  simp

/-- If both `g` and `g'` are orthogonally adjoint to `f` and satisfy `h b ≤ a ↔ h b ≤ a**` for
all `a, b`, then `g' = g`. -/
theorem unique_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl {f : PosetOp P}
    {g g' : P → P}
    (hadj : OrthogonallyAdjoint f (singletonOp g))
    (hreg : ∀ a b : P, g b ≤ a ↔ g b ≤ posetPCompl (posetPCompl a))
    (hadj' : OrthogonallyAdjoint f (singletonOp g'))
    (hreg' : ∀ a b : P, g' b ≤ a ↔ g' b ≤ posetPCompl (posetPCompl a)) :
    g' = g := by
  funext y
  exact le_antisymm
    (le_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl hadj' hreg' hadj y)
    (le_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl hadj hreg hadj' y)

end Uniqueness

/-! ### Explicit orthogonal adjoint of an order-automorphism -/

section OrderAutomorphismAdjoint

variable {P : Type*} [PartialOrder P] [OrderBot P] [HasPosetPCompl P]

/-- The second hypothesis for an order-automorphism `f` in a pseudocomplemented poset forces
every element of `P` to be `posetPCompl`-closed. -/
theorem forall_isPComplClosed_of_orderIso_hyp (f : P ≃o P)
    (h2 : ∀ a b : P,
      posetPCompl (f.symm (posetPCompl b)) ≤ a ↔
        posetPCompl (f.symm (posetPCompl b)) ≤ posetPCompl (posetPCompl a)) :
    ∀ a : P, IsPComplClosed a := by
  intro a
  have hval : posetPCompl (f.symm (posetPCompl (f a))) = posetPCompl (posetPCompl a) := by
    rw [map_posetPCompl_of_orderIso f.symm, f.symm_apply_apply]
  have hle : posetPCompl (posetPCompl a) ≤ a := by
    have h := (h2 a (f a)).mpr
    rw [hval] at h
    exact h le_rfl
  exact (isPComplClosed_iff).mpr (hle.antisymm (le_posetPCompl_posetPCompl a))

/-- For an order-automorphism `f` of a pseudocomplemented poset satisfying the two closure
hypotheses, `g x := Order.posetPCompl (f.symm (Order.posetPCompl x))` is the unique mapping
orthogonally adjoint to `f`. -/
theorem unique_orthogonallyAdjointMap_of_orderIso (f : P ≃o P)
    (h1 : ∀ a b : P,
      posetPCompl (f.symm (posetPCompl b)) ≤ posetPCompl a → a ≤ f.symm (posetPCompl b))
    (h2 : ∀ a b : P,
      posetPCompl (f.symm (posetPCompl b)) ≤ a ↔
        posetPCompl (f.symm (posetPCompl b)) ≤ posetPCompl (posetPCompl a)) :
    OrthogonallyAdjointMap f (fun x ↦ posetPCompl (f.symm (posetPCompl x))) ∧
      ∀ g' : P → P, OrthogonallyAdjointMap f g' →
        g' = fun x ↦ posetPCompl (f.symm (posetPCompl x)) := by
  let g : P → P := fun x ↦ posetPCompl (f.symm (posetPCompl x))
  have hadj : OrthogonallyAdjointMap f g := by
    rw [orthogonallyAdjointMap_iff_le_posetPCompl]
    intro a b
    calc
      f a ≤ posetPCompl b
        ↔ f a ≤ f (f.symm (posetPCompl b)) := by rw [f.apply_symm_apply]
      _ ↔ a ≤ f.symm (posetPCompl b) := f.le_iff_le
      _ ↔ posetPCompl (f.symm (posetPCompl b)) ≤ posetPCompl a :=
          ⟨fun h ↦ posetPCompl_anti h, h1 a b⟩
      _ ↔ g b ≤ posetPCompl a := Iff.rfl
  refine ⟨hadj, fun g' hg' ↦ ?_⟩
  have hclosed : ∀ x : P, IsPComplClosed x := forall_isPComplClosed_of_orderIso_hyp f h2
  have hreg' : ∀ a b : P, g' b ≤ a ↔ g' b ≤ posetPCompl (posetPCompl a) := by
    intro a b
    rw [(isPComplClosed_iff).mp (hclosed a)]
  exact unique_of_orthogonallyAdjointMap_of_equiv_doublePosetPCompl hadj h2 hg' hreg'

/-- If every element of a pseudocomplemented poset is `posetPCompl`-closed, then both
hypotheses of `unique_orthogonallyAdjointMap_of_orderIso` hold automatically for every
order-automorphism `f`. -/
theorem isPComplClosed_implies_orderIso_hyps (hclosed : ∀ x : P, IsPComplClosed x)
    (f : P ≃o P) :
    (∀ a b : P,
      posetPCompl (f.symm (posetPCompl b)) ≤ posetPCompl a → a ≤ f.symm (posetPCompl b)) ∧
    (∀ a b : P,
      posetPCompl (f.symm (posetPCompl b)) ≤ a ↔
        posetPCompl (f.symm (posetPCompl b)) ≤ posetPCompl (posetPCompl a)) := by
  refine ⟨fun a b h ↦ ?_, fun a b ↦ ?_⟩
  · have h' := posetPCompl_anti h
    rwa [(isPComplClosed_iff).mp (hclosed a),
      (isPComplClosed_iff).mp (hclosed (f.symm (posetPCompl b)))] at h'
  · rw [(isPComplClosed_iff).mp (hclosed a)]

end OrderAutomorphismAdjoint

end Papers.arxiv_2608_29732
