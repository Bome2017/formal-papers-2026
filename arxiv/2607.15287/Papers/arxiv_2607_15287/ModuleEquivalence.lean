module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant, Neda Moradi,
   Mehrdad Nasernejad, "Linear representation of groups associated to graphs", arXiv:2607.15287,
   https://arxiv.org/abs/2607.15287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15287.CanonicalDecomposition
public import Mathlib.Data.List.TFAE
public import Mathlib.RepresentationTheory.Intertwining

import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.TFAE

/-!
# Equivalence of representations, Frobenius multiplicity congruence, and character rigidity

Formalizes Section 6 (Remark 6.1, Proposition 6.2, Theorem 6.3, and Theorem 6.4) and Section 7
(Theorem 7.1 and its ordinary-graph corollary) of
*Linear representation of groups associated to graphs* (`arXiv:2607.15287`).

## Main declarations

- `remark61Graph`, `remark61Auto`, `remark61Auto_edgeEquiv_ne_id`:
  the path $L_2$ as a simple $2$-graph with an automorphism that is not a $2$-automorphism
  (Remark 6.1).
- `mGraphIsoOfGraphIso`, `mGraphIsoOfGraphIso_comm`, `graphIso_iff_exists_mGraphIso`:
  equivalence between graph isomorphism and existence of `m`-isomorphic `m`-graph copies
  (Proposition 6.2).
- `evalChar_dualChar_orthogonality`, `xi_mul_xi`, `xiIdem`, `finsum_xiIdem_eq_one`,
  `existsUnique_linearEquiv_xiIdeal`, `simpleModule_linearEquiv_iff_character_eq`:
  character orthogonality, central orthogonal idempotents, and completeness of the simple system
  $\{(\xi_u)\}_{u \in \mathbb{E}}$ over $\overline{\mathbb{F}}_p$ for odd prime $p$.
- `frobenius_multiplicity_modEq`:
  congruence modulo $p$ of multiplicities in splitting decompositions with equal characters
  (Theorem 6.3).
- `isotypicSubmodule`, `mCanonicalMultiplicity_eq_of_linearEquiv`, `mGraphEquivModules_tfae`:
  3-way equivalence between `m`-isomorphism of simple `m`-graphs, $R_m$-module isomorphism of
  $\mathbb{V}(\Gamma_m)$, and representation equivalence of $\rho_{\Gamma_m}$ (Theorem 6.4).
- `mGraphIso_iff_mGraphChar_eq`, `graphIso_iff_exists_copyToMGraph_char_eq`:
  character rigidity for simple `m`-graphs when $p > \max(|V|, |V'|)$ (Theorem 7.1, proved without
  requiring connectedness) and the corresponding ordinary-graph corollary.

## Source correspondence

- Section 6.1, Remark 6.1 and Proposition 6.2 (`\label{m-grahsIso}`, L566–607).
- Section 6.3–6.5, Theorem 6.3, and Theorem 6.4
  (`\label{graphEquivModules}`, L612–712).
- Section 7, Theorem 7.1 (L749–770).

## Formalization Notes

None in this module. (The diagram at L602 writes $(\mathrm{Id}, \psi^{\#})$ on the right vertical
arrow where the direction from $\Gamma'_m$ to $\Gamma'$ is $(\mathrm{Id}, (\psi^{\#})^{-1})$;
`mGraphIsoOfGraphIso_comm` states the mathematically commuting diagram.)
-/

public section

namespace Papers.arxiv_2607_15287

open scoped MonoidAlgebra Graph

/-! ### Remark 6.1: an isomorphism need not be an $m$-isomorphism -/

section Remark61

/-- The path graph $L_2$ on `Fin 3` with edges `0 = {0, 1}` and `1 = {1, 2}` (Remark 6.1). -/
def remark61Graph : Graph (Fin 3) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink i x y :=
    (i = 0 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
    (i = 1 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
  isLink_symm i _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink i x y z w h₁ h₂ := by
    rcases h₁ with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases h₂ with ⟨h0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp_all
  edge_mem_iff_exists_isLink i := by
    fin_cases i
    · exact ⟨fun _ ↦ ⟨0, 1, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩, fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ ⟨1, 2, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩, fun _ ↦ trivial⟩

/-- `remark61Graph` is a $2$-graph. -/
theorem isMGraph_remark61Graph : IsMGraph remark61Graph :=
  (isMGraph_def remark61Graph).mpr rfl

/-- `remark61Graph` is a simple graph. -/
theorem simple_remark61Graph : remark61Graph.Simple where
  not_isLoopAt i x h := by
    rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)
  eq_of_isLink i j x y hi hj := by
    rcases hi with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases hj with ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      simp_all

/-- The nontrivial reflection automorphism of $L_2$ swapping vertices `0 ↔ 2`, fixing `1`,
and swapping edges `0 ↔ 1` (Remark 6.1). -/
def remark61Auto : remark61Graph.Iso remark61Graph where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨2 - x.1, trivial⟩
      invFun := fun x ↦ ⟨2 - x.1, trivial⟩
      left_inv := fun ⟨x, _⟩ ↦
        Subtype.ext (by change (2 : Fin 3) - (2 - x) = x; fin_cases x <;> decide)
      right_inv := fun ⟨x, _⟩ ↦
        Subtype.ext (by change (2 : Fin 3) - (2 - x) = x; fin_cases x <;> decide) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨1 - e.1, trivial⟩
      invFun := fun e ↦ ⟨1 - e.1, trivial⟩
      left_inv := fun ⟨e, _⟩ ↦
        Subtype.ext (by change (1 : Fin 2) - (1 - e) = e; fin_cases e <;> decide)
      right_inv := fun ⟨e, _⟩ ↦
        Subtype.ext (by change (1 : Fin 2) - (1 - e) = e; fin_cases e <;> decide) }
  map_isLink_iff := fun ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
    change remark61Graph.IsLink (1 - e) (2 - x) (2 - y) ↔ remark61Graph.IsLink e x y
    fin_cases e <;> fin_cases x <;> fin_cases y <;> simp [remark61Graph, Graph.IsLoopAt]

/-- `remark61Auto` is not a $2$-automorphism: its edge map does not fix edge `0`. -/
theorem remark61Auto_edgeEquiv_ne_id :
    (remark61Auto.edgeEquiv
      ⟨0, ((isMGraph_def remark61Graph).mp isMGraph_remark61Graph) ▸ Set.mem_univ 0⟩ :
        Fin 2) ≠ 0 := by
  change (1 : Fin 2) - 0 ≠ 0
  decide

end Remark61

/-! ### Proposition 6.2: graph isomorphism via $m$-isomorphic copies -/

section Prop62

/-- Explicit $m$-isomorphism between $m$-graph copies induced by a graph isomorphism
`Φ : G.Iso G'` and an edge labeling `φ : E(G) ≃ Fin m` (Proposition 6.2). -/
def mGraphIsoOfGraphIso {α β α' β' : Type*} {m : ℕ} {G : Graph α β} {G' : Graph α' β'}
    (Φ : G.Iso G') (φ : E(G) ≃ Fin m) :
    MGraphIso (copyToMGraph G φ) (copyToMGraph G' (Φ.edgeEquiv.symm.trans φ)) where
  vertexEquiv :=
    { toFun := fun x ↦
        ⟨(Φ.vertexEquiv ⟨x.1, (vertexSet_copyToMGraph G φ).subset x.2⟩).1,
          (vertexSet_copyToMGraph G' (Φ.edgeEquiv.symm.trans φ)).symm.subset
            (Φ.vertexEquiv ⟨x.1, (vertexSet_copyToMGraph G φ).subset x.2⟩).2⟩
      invFun := fun y ↦
        ⟨(Φ.vertexEquiv.symm ⟨y.1,
            (vertexSet_copyToMGraph G' (Φ.edgeEquiv.symm.trans φ)).subset y.2⟩).1,
          (vertexSet_copyToMGraph G φ).symm.subset
            (Φ.vertexEquiv.symm ⟨y.1,
              (vertexSet_copyToMGraph G' (Φ.edgeEquiv.symm.trans φ)).subset y.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change (Φ.vertexEquiv.symm (Φ.vertexEquiv
          ⟨x.1, (vertexSet_copyToMGraph G φ).subset x.2⟩)).1 = x.1
        simp
      right_inv := fun y ↦ Subtype.ext <| by
        change (Φ.vertexEquiv (Φ.vertexEquiv.symm
          ⟨y.1, (vertexSet_copyToMGraph G' (Φ.edgeEquiv.symm.trans φ)).subset y.2⟩)).1 = y.1
        simp }
  map_isLink_iff i x y := by
    rw [copyToMGraph_isLink, copyToMGraph_isLink]
    exact (Φ.map_isLink_iff (φ.symm i)
      ⟨x.1, (vertexSet_copyToMGraph G φ).subset x.2⟩
      ⟨y.1, (vertexSet_copyToMGraph G φ).subset y.2⟩).symm

/-- Commutativity of the vertex and edge maps in the diagram of Proposition 6.2 (L600–605):
the `m`-isomorphism `mGraphIsoOfGraphIso Φ φ` conjugates `Φ` via the edge labelings `φ` and
`ψ = Φ.edgeEquiv.symm.trans φ`. -/
theorem mGraphIsoOfGraphIso_comm {α β α' β' : Type*} {m : ℕ} {G : Graph α β} {G' : Graph α' β'}
    (Φ : G.Iso G') (φ : E(G) ≃ Fin m) :
    (∀ x : V(copyToMGraph G φ),
      ((mGraphIsoOfGraphIso Φ φ).vertexEquiv x : α') =
        (Φ.vertexEquiv ⟨x.1, (vertexSet_copyToMGraph G φ).subset x.2⟩ : α')) ∧
    (∀ i : Fin m,
      (Φ.edgeEquiv (φ.symm i) : β') = ((Φ.edgeEquiv.symm.trans φ).symm i : β')) := by
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Proposition 6.2**: Given a finite-edge graph `G` with $|E(G)| = m$, `G` is isomorphic to
`G'` iff there exist `m`-graph copies of `G` and `G'` that are `m`-isomorphic. (Either side
automatically implies $|E(G')| = m$.) -/
theorem graphIso_iff_exists_mGraphIso {α β α' β' : Type*} {m : ℕ}
    (G : Graph α β) (G' : Graph α' β') [Finite E(G)] (hE : Nat.card E(G) = m) :
    Nonempty (G.Iso G') ↔
      ∃ (φ : E(G) ≃ Fin m) (ψ : E(G') ≃ Fin m),
        Nonempty (MGraphIso (copyToMGraph G φ) (copyToMGraph G' ψ)) := by
  constructor
  · rintro ⟨Φ⟩
    have : Fintype E(G) := Fintype.ofFinite E(G)
    let φ : E(G) ≃ Fin m := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hE])
    exact ⟨φ, Φ.edgeEquiv.symm.trans φ, ⟨mGraphIsoOfGraphIso Φ φ⟩⟩
  · rintro ⟨φ, ψ, ⟨Ψ⟩⟩
    exact ⟨(copyToMGraphIso G φ).trans
      ((Ψ.toGraphIso (isMGraph_copyToMGraph G φ) (isMGraph_copyToMGraph G' ψ)).trans
        (copyToMGraphIso G' ψ).symm)⟩

end Prop62

/-! ### Character orthogonality, central idempotents, simple system, and Theorem 6.3 -/

section OrthogonalityAndSimpleSystem

variable {p : ℕ} [Fact p.Prime]

/-- For an odd prime $p$ and finite $E$, $|\mathbb{E}| \neq 0$ in $\overline{\mathbb{F}}_p$. -/
theorem natCard_edgeGroup_ne_zero_algBar (hp : p ≠ 2) (E : Type*) [Finite E] :
    (Nat.card (EdgeGroup E) : AlgBar p) ≠ 0 := by
  rw [natCard_edgeGroup, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_ne_zero _ (two_ne_zero_algBar hp)

/-- Sum of a single dual character over $\mathbb{E}$ in $\overline{\mathbb{F}}_p$. -/
theorem finsum_evalChar_dualChar (hp : p ≠ 2) {E : Type*} [Finite E] (w : EdgeGroup E)
    [Decidable (w = 1)] :
    ∑ᶠ a : EdgeGroup E, evalChar p (dualChar w) a =
      if w = 1 then (Nat.card (EdgeGroup E) : AlgBar p) else 0 := by
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hw
  · subst hw
    simp [dualChar_one, evalChar_def, Nat.card_eq_fintype_card]
  · have hex : ∃ b : EdgeGroup E, evalChar p (dualChar w) b ≠ 1 := by
      by_contra hall
      push Not at hall
      have h1 : evalChar p (dualChar w) = evalChar p (dualChar (1 : EdgeGroup E)) := by
        ext a
        rw [hall a, dualChar_one, evalChar_def]
        simp
      exact hw (dualChar_injective (evalChar_injective hp h1))
    rcases hex with ⟨b, hb⟩
    have hb_neg : evalChar p (dualChar w) b = -1 :=
      (evalChar_eq_one_or_neg_one p (dualChar w) b).resolve_left hb
    set S : AlgBar p := ∑ a : EdgeGroup E, evalChar p (dualChar w) a
    have hshift : S = -S := by
      calc
        S = ∑ a : EdgeGroup E, evalChar p (dualChar w) (b * a) :=
            (Equiv.sum_comp (Equiv.mulLeft b) (fun a ↦ evalChar p (dualChar w) a)).symm
        _ = ∑ a : EdgeGroup E, evalChar p (dualChar w) b * evalChar p (dualChar w) a :=
            Finset.sum_congr rfl fun a _ ↦ evalChar_mul p (dualChar w) b a
        _ = evalChar p (dualChar w) b * S := (Finset.mul_sum _ _ _).symm
        _ = -S := by rw [hb_neg, neg_one_mul]
    have h2S : (2 : AlgBar p) * S = 0 := by
      calc
        (2 : AlgBar p) * S = S + S := two_mul S
        _ = (-S) + S := by nth_rw 1 [hshift]
        _ = 0 := neg_add_cancel S
    exact (mul_eq_zero.mp h2S).resolve_left (two_ne_zero_algBar hp)

/-- Character orthogonality for dual characters of $\mathbb{E}$ over $\overline{\mathbb{F}}_p$. -/
theorem evalChar_dualChar_orthogonality (hp : p ≠ 2) {E : Type*} [Finite E]
    (u v : EdgeGroup E) [Decidable (u = v)] :
    ∑ᶠ a : EdgeGroup E, evalChar p (dualChar u) a * evalChar p (dualChar v) a =
      if u = v then (Nat.card (EdgeGroup E) : AlgBar p) else 0 := by
  classical
  have hmul : ∀ a : EdgeGroup E,
      evalChar p (dualChar u) a * evalChar p (dualChar v) a =
        evalChar p (dualChar (u * v)) a := fun a ↦ by
    rw [dualChar_mul, evalChar_def, evalChar_def, evalChar_def]
    simp
  simp_rw [hmul]
  rw [finsum_evalChar_dualChar hp (u * v)]
  have huv : u * v = 1 ↔ u = v := by
    constructor
    · intro h
      calc
        u = u * (v * v) := by rw [edgeGroup_mul_self, mul_one]
        _ = (u * v) * v := (mul_assoc u v v).symm
        _ = v := by rw [h, one_mul]
    · rintro rfl
      exact edgeGroup_mul_self u
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (huv.mp h1) h2
  · exact absurd (huv.mpr h2) h1
  · rfl

/-- Multiplicative orthogonality of the generators $\xi_u \in R$:
$\xi_u \xi_v = \delta_{u,v} |\mathbb{E}| \xi_u$. -/
theorem xi_mul_xi (hp : p ≠ 2) {E : Type*} [Finite E] (u v : EdgeGroup E) [Decidable (u = v)] :
    xi p u * xi p v =
      if u = v then (Nat.card (EdgeGroup E) : AlgBar p) • xi p u else 0 := by
  rw [ring_mul_xi]
  simp_rw [xi_apply]
  rw [evalChar_dualChar_orthogonality hp u v]
  split_ifs with h
  · subst h; rfl
  · simp

end OrthogonalityAndSimpleSystem

section XiIdemDefs

/-- The central orthogonal idempotent $e_u = |\mathbb{E}|^{-1} \xi_u \in R$. -/
noncomputable def xiIdem (p : ℕ) [Fact p.Prime] {E : Type*} [Finite E]
    (u : EdgeGroup E) : GroupAlgebra p E :=
  (Nat.card (EdgeGroup E) : AlgBar p)⁻¹ • xi p u

lemma xiIdem_def (p : ℕ) [Fact p.Prime] {E : Type*} [Finite E] (u : EdgeGroup E) :
    xiIdem p u = (Nat.card (EdgeGroup E) : AlgBar p)⁻¹ • xi p u := by
  rfl

@[simp]
lemma xiIdem_apply (p : ℕ) [Fact p.Prime] {E : Type*} [Finite E] (u a : EdgeGroup E) :
    (xiIdem p u).coeff a = (Nat.card (EdgeGroup E) : AlgBar p)⁻¹ * evalChar p (dualChar u) a := by
  rw [xiIdem_def]
  simp [MonoidAlgebra.coeff_smul]

end XiIdemDefs

section OrthogonalityAndSimpleSystemCont

variable {p : ℕ} [Fact p.Prime]

/-- The elements `xiIdem p u` form a family of orthogonal idempotents. -/
theorem xiIdem_mul_xiIdem (hp : p ≠ 2) {E : Type*} [Finite E] (u v : EdgeGroup E)
    [Decidable (u = v)] :
    xiIdem p u * xiIdem p v = if u = v then xiIdem p u else 0 := by
  have hne : (Nat.card (EdgeGroup E) : AlgBar p) ≠ 0 := natCard_edgeGroup_ne_zero_algBar hp E
  rw [xiIdem_def, xiIdem_def, smul_mul_smul_comm, xi_mul_xi hp u v]
  split_ifs with h
  · subst h
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, ← xiIdem_def]
  · simp

/-- The orthogonal idempotents `xiIdem p u` partition the identity $1 \in R$. -/
theorem finsum_xiIdem_eq_one (hp : p ≠ 2) {E : Type*} [Finite E] :
    ∑ᶠ u : EdgeGroup E, xiIdem p u = (1 : GroupAlgebra p E) := by
  classical
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  have hne : (Nat.card (EdgeGroup E) : AlgBar p) ≠ 0 := natCard_edgeGroup_ne_zero_algBar hp E
  rw [finsum_eq_sum_of_fintype]
  apply MonoidAlgebra.ext
  ext a
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [xiIdem_apply]
  rw [← Finset.mul_sum]
  have hsymm : ∀ u : EdgeGroup E, evalChar p (dualChar u) a = evalChar p (dualChar a) u :=
    fun u ↦ by rw [evalChar_def, evalChar_def, dualChar_symm]
  simp_rw [hsymm]
  rw [← finsum_eq_sum_of_fintype, finsum_evalChar_dualChar hp a]
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  split_ifs with ha
  · subst ha
    rw [inv_mul_cancel₀ hne, Finsupp.single_eq_same]
  · rw [mul_zero, Finsupp.single_eq_of_ne ha]

/-- **Completeness of the simple system** (Section 6.5): for an odd prime $p$, every simple
$R$-module is isomorphic to $(\xi_u)$ for a unique $u \in \mathbb{E}$. -/
theorem existsUnique_linearEquiv_xiIdeal (hp : p ≠ 2) {E : Type*} [Finite E]
    (W : Type*) [AddCommGroup W] [Module (GroupAlgebra p E) W]
    [IsSimpleModule (GroupAlgebra p E) W] :
    ∃! u : EdgeGroup E, Nonempty (W ≃ₗ[GroupAlgebra p E] xiIdeal p u) := by
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  have : Nontrivial W := IsSimpleModule.nontrivial (R := GroupAlgebra p E) (M := W)
  rcases exists_ne (0 : W) with ⟨w, hw⟩
  have hsum : (∑ u : EdgeGroup E, xiIdem p u • w) = w := by
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, finsum_xiIdem_eq_one hp, one_smul]
  have hex : ∃ u : EdgeGroup E, xiIdem p u • w ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero (fun u _ ↦ hall u)] at hsum
    exact hw hsum.symm
  rcases hex with ⟨u, hu⟩
  have hxiw : xi p u • w ≠ 0 := by
    intro h0
    apply hu
    rw [xiIdem_def]
    have hsmul : ((Nat.card (EdgeGroup E) : AlgBar p)⁻¹ • xi p u) • w =
        (algebraMap (AlgBar p) (GroupAlgebra p E) (Nat.card (EdgeGroup E) : AlgBar p)⁻¹ *
          xi p u) • w := by
      rw [Algebra.smul_def]
    rw [hsmul, mul_smul, h0, smul_zero]
  let f : xiIdeal p u →ₗ[GroupAlgebra p E] W :=
    (LinearMap.toSpanSingleton (GroupAlgebra p E) W w).comp (xiIdeal p u).subtype
  have hf : f ≠ 0 := by
    intro h0
    have hval := congrArg (fun g : xiIdeal p u →ₗ[GroupAlgebra p E] W ↦
      g ⟨xi p u, xi_mem_xiIdeal p u⟩) h0
    exact hxiw (by simpa [f] using hval)
  have : IsSimpleModule (GroupAlgebra p E) (xiIdeal p u) := isSimpleModule_xiIdeal p u
  have hbij : Function.Bijective f := LinearMap.bijective_of_ne_zero hf
  refine ⟨u, ⟨(LinearEquiv.ofBijective f hbij).symm⟩, fun v ⟨ev⟩ ↦ ?_⟩
  exact (xiIdeal_linearEquiv_iff hp v u).mp ⟨ev.symm.trans (LinearEquiv.ofBijective f hbij).symm⟩

/-- An $R$-module isomorphism between modules with compatible $\overline{\mathbb{F}}_p$-scalar
towers induces an equivalence of the associated group representations. -/
noncomputable def repEquivOfModuleEquiv {E M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (AlgBar p) M] [Module (AlgBar p) N]
    [Module (GroupAlgebra p E) M] [Module (GroupAlgebra p E) N]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) M]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) N]
    (e : M ≃ₗ[GroupAlgebra p E] N) :
    (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) M).Equiv
      (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) N) :=
  Representation.Equiv.mk (e.restrictScalars (AlgBar p)) fun a ↦ by
    ext m
    change e (MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a • m) =
      MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a • e m
    exact e.map_smul _ m

/-- Isomorphic $R$-modules have identical characters. -/
theorem character_ofModule'_eq_of_linearEquiv {E M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (AlgBar p) M] [Module (AlgBar p) N]
    [Module (GroupAlgebra p E) M] [Module (GroupAlgebra p E) N]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) M]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) N]
    (e : M ≃ₗ[GroupAlgebra p E] N) :
    (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) M).character =
      (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) N).character :=
  Representation.char_iso (repEquivOfModuleEquiv e)

private lemma of_smul_xiIdeal {E : Type*} [Finite E] (u a : EdgeGroup E) (z : xiIdeal p u) :
    MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a • z = evalChar p (dualChar u) a • z := by
  rcases (mem_xiIdeal_iff p).mp z.2 with ⟨c, hc⟩
  apply Subtype.ext
  change MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a * z.1 = evalChar p (dualChar u) a • z.1
  rw [MonoidAlgebra.of_apply, hc, mul_smul_comm, single_mul_xi, smul_comm]

private noncomputable def xiIdealEquivAlgBar {E : Type*} [Finite E] (u : EdgeGroup E) :
    xiIdeal p u ≃ₗ[AlgBar p] AlgBar p where
  toFun z := z.1.coeff 1
  invFun c := ⟨c • xi p u, (mem_xiIdeal_iff p).mpr ⟨c, rfl⟩⟩
  map_add' z₁ z₂ :=
    congrArg (fun f : EdgeGroup E →₀ AlgBar p ↦ f 1) (MonoidAlgebra.coeff_add z₁.1 z₂.1)
  map_smul' c z := by
    change (c • z.1).coeff 1 = c * z.1.coeff 1
    simp [MonoidAlgebra.coeff_smul]
  left_inv z := Subtype.ext <| by
    rcases (mem_xiIdeal_iff p).mp z.2 with ⟨c, hc⟩
    change (z.1.coeff 1) • xi p u = z.1
    rw [hc]; simp
  right_inv c := by change (c • xi p u).coeff 1 = c; simp

private lemma character_ofModule'_xiIdeal {E : Type*} [Finite E] (u a : EdgeGroup E) :
    (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) (xiIdeal p u)).character a =
      evalChar p (dualChar u) a := by
  have : Module.Finite (AlgBar p) (xiIdeal p u) :=
    Module.Finite.equiv (xiIdealEquivAlgBar (p := p) u).symm
  have hmap : Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) (xiIdeal p u) a =
      evalChar p (dualChar u) a • LinearMap.id := by
    apply LinearMap.ext
    intro z
    exact of_smul_xiIdeal u a z
  rw [Representation.character, hmap, map_smul, LinearMap.trace_id, finrank_xiIdeal]
  simp

/-- For an odd prime $p$, two simple $R$-modules are isomorphic iff their characters coincide
(Section 6.5). -/
theorem simpleModule_linearEquiv_iff_character_eq (hp : p ≠ 2) {E : Type*} [Finite E]
    (W₁ W₂ : Type*) [AddCommGroup W₁] [AddCommGroup W₂]
    [Module (AlgBar p) W₁] [Module (AlgBar p) W₂]
    [Module (GroupAlgebra p E) W₁] [Module (GroupAlgebra p E) W₂]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) W₁]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) W₂]
    [IsSimpleModule (GroupAlgebra p E) W₁] [IsSimpleModule (GroupAlgebra p E) W₂] :
    Nonempty (W₁ ≃ₗ[GroupAlgebra p E] W₂) ↔
      (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) W₁).character =
        (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) W₂).character := by
  constructor
  · rintro ⟨e⟩
    exact character_ofModule'_eq_of_linearEquiv e
  · intro hchar
    rcases (existsUnique_linearEquiv_xiIdeal (E := E) hp W₁).exists with ⟨u₁, ⟨e₁⟩⟩
    rcases (existsUnique_linearEquiv_xiIdeal (E := E) hp W₂).exists with ⟨u₂, ⟨e₂⟩⟩
    have hc1 := character_ofModule'_eq_of_linearEquiv e₁
    have hc2 := character_ofModule'_eq_of_linearEquiv e₂
    have heval : evalChar p (dualChar u₁) = evalChar p (dualChar u₂) := by
      ext a
      have h1 := congrFun hc1 a
      have h2 := congrFun hc2 a
      have h12 := congrFun hchar a
      rw [character_ofModule'_xiIdeal] at h1 h2
      rw [← h1, h12, h2]
    have hu : u₁ = u₂ := dualChar_injective (evalChar_injective hp heval)
    subst hu
    exact ⟨e₁.trans e₂.symm⟩

private lemma character_directSum_fin_simple {E A : Type*} [Finite E] [Finite A]
    (W : A → Type*) [∀ α, AddCommGroup (W α)] [∀ α, Module (AlgBar p) (W α)]
    [∀ α, Module (GroupAlgebra p E) (W α)]
    [∀ α, IsScalarTower (AlgBar p) (GroupAlgebra p E) (W α)]
    (u : A → EdgeGroup E) (e : ∀ α, W α ≃ₗ[GroupAlgebra p E] xiIdeal p (u α))
    (m : A → ℕ) (a : EdgeGroup E) :
    (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E)
      (DirectSum A fun α ↦ Fin (m α) → W α)).character a =
      ∑ᶠ α : A, (m α : AlgBar p) * evalChar p (dualChar (u α)) a := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let M := DirectSum A fun α ↦ Fin (m α) → W α
  let ι := Σ α : A, Fin (m α)
  let eW : ∀ α : A, W α ≃ₗ[AlgBar p] AlgBar p := fun α ↦
    ((e α).restrictScalars (AlgBar p)).trans (xiIdealEquivAlgBar (p := p) (u α))
  have heW_act : ∀ (α : A) (w : W α),
      eW α (MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a • w) =
        evalChar p (dualChar (u α)) a * eW α w := fun α w ↦ by
    have hsm : e α (MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a • w) =
        evalChar p (dualChar (u α)) a • e α w := by
      rw [(e α).map_smul]
      exact of_smul_xiIdeal (u α) a (e α w)
    change (e α (MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a • w)).1.coeff 1 =
      evalChar p (dualChar (u α)) a * (e α w).1.coeff 1
    rw [hsm]
    change (evalChar p (dualChar (u α)) a • (e α w).1).coeff 1 = _
    simp [MonoidAlgebra.coeff_smul]
  let eM1 : M ≃ₗ[AlgBar p] (∀ α : A, Fin (m α) → W α) :=
    DirectSum.linearEquivFunOnFintype (AlgBar p) A (fun α ↦ Fin (m α) → W α)
  let eM2 : (∀ α : A, Fin (m α) → W α) ≃ₗ[AlgBar p] (∀ α : A, Fin (m α) → AlgBar p) :=
    LinearEquiv.piCongrRight fun α ↦ LinearEquiv.piCongrRight fun _ ↦ eW α
  let eM3 : (∀ α : A, Fin (m α) → AlgBar p) ≃ₗ[AlgBar p] (ι → AlgBar p) :=
    { toFun := fun f s ↦ f s.1 s.2
      invFun := fun g α i ↦ g ⟨α, i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eM : M ≃ₗ[AlgBar p] (ι →₀ AlgBar p) :=
    eM1.trans (eM2.trans (eM3.trans (Finsupp.linearEquivFunOnFinite (AlgBar p) (AlgBar p) ι).symm))
  have hact : ∀ (v : M) (r : ι),
      eM (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) M a v) r =
        evalChar p (dualChar (u r.1)) a * eM v r := fun v r ↦ by
    change eW r.1 ((MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a • v) r.1 r.2) =
      evalChar p (dualChar (u r.1)) a * eW r.1 (v r.1 r.2)
    rw [DFinsupp.smul_apply, Pi.smul_apply, heW_act]
  have hconj : ∀ s : ι,
      eM.conj (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) M a)
        (Finsupp.single s (1 : AlgBar p)) =
        evalChar p (dualChar (u s.1)) a • Finsupp.single s (1 : AlgBar p) := by
    intro s
    ext t
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, Finsupp.smul_apply, smul_eq_mul,
      hact, LinearEquiv.apply_symm_apply, Finsupp.single_apply]
    split_ifs with hst
    · subst hst; simp
    · simp
  rw [Representation.character, ← LinearMap.trace_conj' _ eM,
    LinearMap.trace_eq_matrix_trace (AlgBar p) Finsupp.basisSingleOne, Matrix.trace,
    finsum_eq_sum_of_fintype]
  have hdiag : ∀ s : ι,
      LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        (eM.conj (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) M a)) s s =
        evalChar p (dualChar (u s.1)) a := fun s ↦ by
    simp [LinearMap.toMatrix_apply, Finsupp.basisSingleOne, hconj]
  calc
    ∑ s : ι, Matrix.diag
        (LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
          (eM.conj (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) M a))) s
      = ∑ s : ι, evalChar p (dualChar (u s.1)) a :=
        Finset.sum_congr rfl fun s _ ↦ hdiag s
    _ = ∑ α : A, ∑ _ : Fin (m α), evalChar p (dualChar (u α)) a :=
        Fintype.sum_sigma _
    _ = ∑ α : A, (m α : AlgBar p) * evalChar p (dualChar (u α)) a :=
        Finset.sum_congr rfl fun α _ ↦ by simp

/-- **Theorem 6.3**: If `(W α)_{α ∈ A}` is a finite family of pairwise
non-isomorphic simple $R$-modules and the splitting decompositions
$\bigoplus_{\alpha} m_\alpha W_\alpha$ and $\bigoplus_{\alpha} m'_\alpha W_\alpha$ have the
same character, then $m_\alpha \equiv m'_\alpha \pmod p$ for all $\alpha \in A$. -/
theorem frobenius_multiplicity_modEq (hp : p ≠ 2) {E A : Type*} [Finite E] [Finite A]
    (W : A → Type*) [∀ α, AddCommGroup (W α)] [∀ α, Module (AlgBar p) (W α)]
    [∀ α, Module (GroupAlgebra p E) (W α)]
    [∀ α, IsScalarTower (AlgBar p) (GroupAlgebra p E) (W α)]
    [∀ α, IsSimpleModule (GroupAlgebra p E) (W α)]
    (hnoniso : ∀ α β, Nonempty (W α ≃ₗ[GroupAlgebra p E] W β) → α = β)
    (m m' : A → ℕ)
    (hchar :
      (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E)
        (DirectSum A fun α ↦ Fin (m α) → W α)).character =
      (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E)
        (DirectSum A fun α ↦ Fin (m' α) → W α)).character)
    (α₀ : A) :
    m α₀ ≡ m' α₀ [MOD p] := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  let u : A → EdgeGroup E :=
    fun α ↦ Classical.choose (existsUnique_linearEquiv_xiIdeal (E := E) hp (W α)).exists
  let e : ∀ α, W α ≃ₗ[GroupAlgebra p E] xiIdeal p (u α) :=
    fun α ↦ Classical.choice
      (Classical.choose_spec (existsUnique_linearEquiv_xiIdeal (E := E) hp (W α)).exists)
  have hu_inj : Function.Injective u := fun α β h ↦
    hnoniso α β ⟨(e α).trans ((LinearEquiv.ofEq _ _ (congrArg (xiIdeal p) h)).trans (e β).symm)⟩
  have hsum : ∀ n : A → ℕ,
      ∑ a : EdgeGroup E,
        (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E)
          (DirectSum A fun α ↦ Fin (n α) → W α)).character a *
          evalChar p (dualChar (u α₀)) a =
        (n α₀ : AlgBar p) * (Nat.card (EdgeGroup E) : AlgBar p) := fun n ↦ by
    simp_rw [character_directSum_fin_simple W u e n, finsum_eq_sum_of_fintype, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ α : A,
        ∑ a : EdgeGroup E,
          (n α : AlgBar p) * evalChar p (dualChar (u α)) a * evalChar p (dualChar (u α₀)) a =
          if α = α₀ then (n α : AlgBar p) * (Nat.card (EdgeGroup E) : AlgBar p) else 0 :=
      fun α ↦ by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype,
          evalChar_dualChar_orthogonality hp (u α) (u α₀)]
        by_cases hα : α = α₀ <;> simp [hα, hu_inj.eq_iff]
    rw [Finset.sum_congr rfl fun α _ ↦ hinner α]
    simp
  have heq : (m α₀ : AlgBar p) * (Nat.card (EdgeGroup E) : AlgBar p) =
      (m' α₀ : AlgBar p) * (Nat.card (EdgeGroup E) : AlgBar p) := by
    rw [← hsum m, ← hsum m', hchar]
  have hcast : (m α₀ : AlgBar p) = (m' α₀ : AlgBar p) :=
    mul_right_cancel₀ (natCard_edgeGroup_ne_zero_algBar hp E) heq
  exact natCast_eq_iff_modEq_algBar.mp hcast

end OrthogonalityAndSimpleSystemCont

section IsotypicSubmodule

/-- The $u$-isotypic $\overline{\mathbb{F}}_p$-subspace of an $R$-module $M$: vectors on which
every group element $a \in \mathbb{E}$ acts by $\chi_u(a)$. -/
def isotypicSubmodule (p : ℕ) [Fact p.Prime] {E : Type*} (u : EdgeGroup E)
    (M : Type*) [AddCommGroup M] [Module (AlgBar p) M] [Module (GroupAlgebra p E) M]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) M] : Submodule (AlgBar p) M where
  carrier := {v : M | ∀ a : EdgeGroup E,
    MonoidAlgebra.single a (1 : AlgBar p) • v = evalChar p (dualChar u) a • v}
  add_mem' hx hy a := by rw [smul_add, smul_add, hx a, hy a]
  zero_mem' a := by simp
  smul_mem' c x hx a := by
    rw [← algebraMap_smul (GroupAlgebra p E) c x, smul_comm, algebraMap_smul, hx a,
      algebraMap_smul, smul_comm]

@[simp]
lemma mem_isotypicSubmodule_iff (p : ℕ) [Fact p.Prime] {E : Type*} (u : EdgeGroup E)
    {M : Type*} [AddCommGroup M] [Module (AlgBar p) M] [Module (GroupAlgebra p E) M]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) M] {v : M} :
    v ∈ isotypicSubmodule p u M ↔
      ∀ a : EdgeGroup E,
        MonoidAlgebra.single a (1 : AlgBar p) • v = evalChar p (dualChar u) a • v := by
  rfl

end IsotypicSubmodule

section OrthogonalityAndSimpleSystemIsotypic

variable {p : ℕ} [Fact p.Prime]

/-- An $R$-module isomorphism preserves the dimension of each $u$-isotypic subspace. -/
theorem finrank_isotypicSubmodule_eq_of_linearEquiv {E M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module (AlgBar p) M] [Module (AlgBar p) N]
    [Module (GroupAlgebra p E) M] [Module (GroupAlgebra p E) N]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) M]
    [IsScalarTower (AlgBar p) (GroupAlgebra p E) N]
    (u : EdgeGroup E) (e : M ≃ₗ[GroupAlgebra p E] N) :
    Module.finrank (AlgBar p) (isotypicSubmodule p u M) =
      Module.finrank (AlgBar p) (isotypicSubmodule p u N) := by
  have hmap : ∀ v : M, v ∈ isotypicSubmodule p u M → e v ∈ isotypicSubmodule p u N :=
    fun v hv a ↦ by
      rw [← e.map_smul, hv a, ← algebraMap_smul (GroupAlgebra p E), e.map_smul, algebraMap_smul]
  have hinv : ∀ w : N, w ∈ isotypicSubmodule p u N → e.symm w ∈ isotypicSubmodule p u M :=
    fun w hw a ↦ by
      rw [← e.symm.map_smul, hw a, ← algebraMap_smul (GroupAlgebra p E), e.symm.map_smul,
        algebraMap_smul]
  let eIso : isotypicSubmodule p u M ≃ₗ[AlgBar p] isotypicSubmodule p u N :=
    { toFun := fun v ↦ ⟨e v.1, hmap v.1 v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, hinv w.1 w.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
      map_smul' := fun c v ↦ Subtype.ext ((e.restrictScalars (AlgBar p)).map_smul c v.1)
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  exact eIso.finrank_eq

private lemma asModuleEquiv_of_smul {E V : Type*} [AddCommGroup V] [Module (AlgBar p) V]
    (ρ : Representation (AlgBar p) (EdgeGroup E) V) (a : EdgeGroup E) (v : ρ.asModule) :
    ρ.asModuleEquiv (MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a • v) =
      ρ a (ρ.asModuleEquiv v) := by
  conv_lhs => rw [← ρ.asModuleEquiv.symm_apply_apply v]
  rw [← Representation.asModuleEquiv_symm_map_rho, LinearEquiv.apply_symm_apply]

/-- For an odd prime $p$ and an $m$-graph `G`, the dimension of the $u$-isotypic subspace of
$\mathbb{V}(\Gamma_m)$ equals the canonical multiplicity $m_u$. -/
theorem finrank_isotypicSubmodule_mGraphModule (hp : p ≠ 2) {α : Type*} {m : ℕ}
    (G : Graph α (Fin m)) [Finite V(G)] (u : EdgeGroup (Fin m)) :
    Module.finrank (AlgBar p) (isotypicSubmodule p u (MGraphModule p G)) =
      mCanonicalMultiplicity G u := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have : Fintype {x : V(G) // mGamma G x = u} := Fintype.ofFinite _
  have hmem : ∀ v : MGraphModule p G,
      v ∈ isotypicSubmodule p u (MGraphModule p G) ↔
        ∀ x : V(G), mGamma G x ≠ u → (mGraphRep p G).asModuleEquiv v x = 0 := by
    intro v
    rw [mem_isotypicSubmodule_iff]
    have hact : ∀ (a : EdgeGroup (Fin m)) (x : V(G)),
        (mGraphRep p G).asModuleEquiv (MonoidAlgebra.single a (1 : AlgBar p) • v) x =
          evalChar p (dualChar (mGamma G x)) a * (mGraphRep p G).asModuleEquiv v x := fun a x ↦ by
      rw [← MonoidAlgebra.of_apply, asModuleEquiv_of_smul, mGraphRep_apply_apply]
    constructor
    · intro hv x hx
      by_contra hvx
      have heq : evalChar p (dualChar (mGamma G x)) = evalChar p (dualChar u) := by
        ext a
        have ha := congrArg (fun w : MGraphModule p G ↦ (mGraphRep p G).asModuleEquiv w x) (hv a)
        rw [hact, map_smul, Finsupp.smul_apply, smul_eq_mul] at ha
        exact mul_right_cancel₀ hvx ha
      exact hx (dualChar_injective (evalChar_injective hp heq))
    · intro hv a
      apply (mGraphRep p G).asModuleEquiv.injective
      ext x
      rw [hact, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hx : mGamma G x = u
      · rw [hx]
      · rw [hv x hx, mul_zero, mul_zero]
  let eFib : isotypicSubmodule p u (MGraphModule p G) ≃ₗ[AlgBar p]
      ({x : V(G) // mGamma G x = u} →₀ AlgBar p) :=
    { toFun := fun v ↦
        Finsupp.equivFunOnFinite.symm fun x ↦ (mGraphRep p G).asModuleEquiv v.1 x.1
      invFun := fun f ↦
        ⟨(mGraphRep p G).asModuleEquiv.symm
          (Finsupp.equivFunOnFinite.symm fun x ↦ if hx : mGamma G x = u then f ⟨x, hx⟩ else 0),
          (hmem _).mpr fun x hx ↦ by
            rw [LinearEquiv.apply_symm_apply]
            simp [hx]⟩
      map_add' := fun v₁ v₂ ↦ by ext x; simp
      map_smul' := fun c v ↦ by ext x; simp
      left_inv := fun v ↦ Subtype.ext <| (mGraphRep p G).asModuleEquiv.injective <| by
        ext x
        rw [LinearEquiv.apply_symm_apply]
        change (if hx : mGamma G x = u then (mGraphRep p G).asModuleEquiv v.1 x else 0) = _
        split_ifs with hx
        · rfl
        · exact ((hmem v.1).mp v.2 x hx).symm
      right_inv := fun f ↦ by
        ext ⟨x, hx⟩
        change (mGraphRep p G).asModuleEquiv ((mGraphRep p G).asModuleEquiv.symm
          (Finsupp.equivFunOnFinite.symm fun y ↦ if hy : mGamma G y = u then f ⟨y, hy⟩ else 0)) x =
          f ⟨x, hx⟩
        rw [LinearEquiv.apply_symm_apply]
        simp [hx] }
  rw [eFib.finrank_eq, Module.finrank_finsupp_self, mCanonicalMultiplicity_eq_natCard,
    Nat.card_eq_fintype_card]

/-- Exact multiplicity invariance under $R_m$-module isomorphism (for any odd prime $p$, with no
bound on $p$). -/
theorem mCanonicalMultiplicity_eq_of_linearEquiv (hp : p ≠ 2) {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [Finite V(G)] [Finite V(G')]
    (h : Nonempty (MGraphModule p G ≃ₗ[GroupAlgebra p (Fin m)] MGraphModule p G'))
    (u : EdgeGroup (Fin m)) :
    mCanonicalMultiplicity G u = mCanonicalMultiplicity G' u := by
  rcases h with ⟨e⟩
  rw [← finrank_isotypicSubmodule_mGraphModule hp G u,
    ← finrank_isotypicSubmodule_mGraphModule hp G' u]
  exact finrank_isotypicSubmodule_eq_of_linearEquiv u e

end OrthogonalityAndSimpleSystemIsotypic

/-! ### Theorem 6.4: equivalence of $m$-isomorphism, $R_m$-modules, and representations -/

section Theorem64

variable {p : ℕ} [Fact p.Prime]

/-- Equivalence of representations is equivalent to isomorphism of their associated group-algebra
modules (Section 6.3). -/
theorem repEquiv_iff_asModule_linearEquiv {E V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (AlgBar p) V] [Module (AlgBar p) W]
    (ρ : Representation (AlgBar p) (EdgeGroup E) V)
    (σ : Representation (AlgBar p) (EdgeGroup E) W) :
    Nonempty (ρ.Equiv σ) ↔ Nonempty (ρ.asModule ≃ₗ[GroupAlgebra p E] σ.asModule) := by
  constructor
  · rintro ⟨φ⟩
    let f : ρ.asModule →ₗ[GroupAlgebra p E] σ.asModule :=
      Representation.IntertwiningMap.equivLinearMapAsModule ρ σ φ.toIntertwiningMap
    let g : σ.asModule →ₗ[GroupAlgebra p E] ρ.asModule :=
      Representation.IntertwiningMap.equivLinearMapAsModule σ ρ φ.symm.toIntertwiningMap
    refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩
    · ext v
      change σ.asModuleEquiv.symm (φ (ρ.asModuleEquiv (ρ.asModuleEquiv.symm
        (φ.symm (σ.asModuleEquiv v))))) = v
      simp
    · ext v
      change ρ.asModuleEquiv.symm (φ.symm (σ.asModuleEquiv (σ.asModuleEquiv.symm
        (φ (ρ.asModuleEquiv v))))) = v
      simp
  · rintro ⟨e⟩
    let eV : V ≃ₗ[AlgBar p] W :=
      ρ.asModuleEquiv.symm.trans ((e.restrictScalars (AlgBar p)).trans σ.asModuleEquiv)
    refine ⟨Representation.Equiv.mk eV fun a ↦ ?_⟩
    ext v
    change σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ a v))) =
      σ a (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm v)))
    rw [Representation.asModuleEquiv_symm_map_rho, e.map_smul, asModuleEquiv_of_smul]

/-- An $m$-isomorphism induces an equivalence of the associated $\mathbb{E}_m$-representations. -/
noncomputable def mGraphRepEquivOfMGraphIso {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} (Φ : MGraphIso G G') :
    (mGraphRep p G).Equiv (mGraphRep p G') := by
  have hγ : ∀ x : V(G), mGamma G' (Φ.vertexEquiv x) = mGamma G x := fun x ↦ by
    refine edgeGroup_ext_support ?_
    ext i
    rw [mem_edgeSupport_mGamma_iff, mem_edgeSupport_mGamma_iff, Φ.map_inc_iff]
  let eV : VertexSpace p G ≃ₗ[AlgBar p] VertexSpace p G' :=
    Finsupp.domLCongr Φ.vertexEquiv
  refine Representation.Equiv.mk eV fun a ↦ ?_
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext
  intro c
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
    mGraphRep_apply_single, map_smul, eV, Finsupp.domLCongr_single, hγ x]

/-- An $m$-isomorphism induces an $R_m$-module isomorphism
$\mathbb{V}(\Gamma_m) \simeq \mathbb{V}(\Gamma'_m)$. -/
theorem mGraphModule_linearEquiv_of_mGraphIso {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} (Φ : MGraphIso G G') :
    Nonempty (MGraphModule p G ≃ₗ[GroupAlgebra p (Fin m)] MGraphModule p G') :=
  (repEquiv_iff_asModule_linearEquiv (mGraphRep p G) (mGraphRep p G')).mp
    ⟨mGraphRepEquivOfMGraphIso Φ⟩

private def mGraphIsoOfVertexEquivMGamma {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [G.Loopless] [G'.Loopless]
    (φ : V(G) ≃ V(G')) (hγ : ∀ x : V(G), mGamma G' (φ x) = mGamma G x) :
    MGraphIso G G' where
  vertexEquiv := φ
  map_isLink_iff i x y := by
    have hinc : ∀ z : V(G), G.Inc i z.1 ↔ G'.Inc i (φ z).1 := fun z ↦ by
      rw [← mem_edgeSupport_mGamma_iff, ← mem_edgeSupport_mGamma_iff, hγ z]
    constructor
    · intro h
      have hne : (φ x).1 ≠ (φ y).1 := fun heq ↦
        h.ne (congrArg Subtype.val (φ.injective (Subtype.ext heq)))
      have hx' : G'.Inc i (φ x).1 := (hinc x).mp h.inc_left
      have hy' : G'.Inc i (φ y).1 := (hinc y).mp h.inc_right
      exact (hy'.eq_or_eq_of_isLink hx'.isLink_other).elim
        (fun heq ↦ absurd heq.symm hne) (· ▸ hx'.isLink_other)
    · intro h
      have hne : x.1 ≠ y.1 := fun heq ↦
        h.ne (congrArg Subtype.val (congrArg φ (Subtype.ext heq)))
      have hx : G.Inc i x.1 := (hinc x).mpr h.inc_left
      have hy : G.Inc i y.1 := (hinc y).mpr h.inc_right
      exact (hy.eq_or_eq_of_isLink hx.isLink_other).elim
        (fun heq ↦ absurd heq.symm hne) (· ▸ hx.isLink_other)

/-- Equal canonical multiplicities imply equal numbers of isolated vertices. -/
theorem isolatedVertices_card_eq_of_mCanonicalMultiplicity_eq {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} (hG : IsMGraph G) (hG' : IsMGraph G')
    [Finite V(G)] [Finite V(G')]
    (hm : ∀ u : EdgeGroup (Fin m), mCanonicalMultiplicity G u = mCanonicalMultiplicity G' u) :
    Nat.card (isolatedVertices G) = Nat.card (isolatedVertices G') := by
  rw [← mCanonicalMultiplicity_one hG, ← mCanonicalMultiplicity_one hG', hm 1]

/-- Equal canonical multiplicities imply identical isolated-edge index sets. -/
theorem isolatedEdges_iff_of_mCanonicalMultiplicity_eq {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [G.Simple] [G'.Simple]
    (hG : IsMGraph G) (hG' : IsMGraph G') [Finite V(G)] [Finite V(G')]
    (hm : ∀ u : EdgeGroup (Fin m), mCanonicalMultiplicity G u = mCanonicalMultiplicity G' u)
    (i : Fin m) :
    (⟨i, ((isMGraph_def G).mp hG) ▸ Set.mem_univ i⟩ : E(G)) ∈ isolatedEdges G ↔
      (⟨i, ((isMGraph_def G').mp hG') ▸ Set.mem_univ i⟩ : E(G')) ∈ isolatedEdges G' := by
  have h1 : mCanonicalMultiplicity G (edgeGen i) = 2 ↔
      ∃ e ∈ isolatedEdges G, edgeGen i = edgeGen e.1 :=
    mCanonicalMultiplicity_eq_two_iff hG (edgeGen_ne_one i)
  have h2 : mCanonicalMultiplicity G' (edgeGen i) = 2 ↔
      ∃ e ∈ isolatedEdges G', edgeGen i = edgeGen e.1 :=
    mCanonicalMultiplicity_eq_two_iff hG' (edgeGen_ne_one i)
  constructor
  · intro hi
    have hm2 : mCanonicalMultiplicity G' (edgeGen i) = 2 := by
      rw [← hm (edgeGen i), h1]
      exact ⟨⟨i, ((isMGraph_def G).mp hG) ▸ Set.mem_univ i⟩, hi, rfl⟩
    rcases h2.mp hm2 with ⟨e', he', hei⟩
    have heq : e' = ⟨i, ((isMGraph_def G').mp hG') ▸ Set.mem_univ i⟩ :=
      Subtype.ext (edgeGen_injective hei).symm
    exact heq ▸ he'
  · intro hi
    have hm2 : mCanonicalMultiplicity G (edgeGen i) = 2 := by
      rw [hm (edgeGen i), h2]
      exact ⟨⟨i, ((isMGraph_def G').mp hG') ▸ Set.mem_univ i⟩, hi, rfl⟩
    rcases h1.mp hm2 with ⟨e, he, hei⟩
    have heq : e = ⟨i, ((isMGraph_def G).mp hG) ▸ Set.mem_univ i⟩ :=
      Subtype.ext (edgeGen_injective hei).symm
    exact heq ▸ he

private lemma mGamma_eq_one_of_mem_isolatedVertices {α : Type*} {m : ℕ}
    {H : Graph α (Fin m)} (hH : IsMGraph H) {x : V(H)} (hx : x ∈ isolatedVertices H) :
    mGamma H x = 1 := by
  rw [← edgeGroupCongr_gamma_eq_mGamma hH x, gamma_eq_one_of_mem_isolatedVertices H hx, map_one]

private lemma mGamma_eq_edgeGen_of_mem_isolatedEdges {α : Type*} {m : ℕ}
    {H : Graph α (Fin m)} [H.Loopless] (hH : IsMGraph H) {e : E(H)} (he : e ∈ isolatedEdges H)
    {x : V(H)} (hinc : H.Inc e.1 x.1) : mGamma H x = edgeGen e.1 := by
  rw [← edgeGroupCongr_gamma_eq_mGamma hH x, gamma_eq_edgeGen_of_mem_isolatedEdges H he hinc,
    edgeGroupCongr_apply_edgeGen, mEdgeSetEquiv_apply]

private lemma mIsolatedEdge_unique_of_inc {α : Type*} {m : ℕ}
    {H : Graph α (Fin m)} [H.Loopless] (hH : IsMGraph H) {e₁ e₂ : E(H)}
    (he₁ : e₁ ∈ isolatedEdges H) {x : V(H)} (h₁ : H.Inc e₁.1 x.1) (h₂ : H.Inc e₂.1 x.1) :
    e₁ = e₂ := by
  have h1 := mGamma_eq_edgeGen_of_mem_isolatedEdges hH he₁ h₁
  have hmem : e₂.1 ∈ edgeSupport (mGamma H x) := (mem_edgeSupport_mGamma_iff H x e₂.1).mpr h₂
  rw [h1, edgeSupport_edgeGen, Finset.mem_singleton] at hmem
  exact Subtype.ext hmem.symm

private lemma setElem_heq_of_eq {α β : Type*} {P : α → Set β}
    {a₁ a₂ : α} (ha : a₁ = a₂) {x₁ : P a₁} {x₂ : P a₂}
    (hx : x₁.1 = x₂.1) : HEq x₁ x₂ := by
  subst ha
  exact heq_of_eq (Subtype.ext hx)

private noncomputable def splitIsolatedEdgeEndpoints {α : Type*} {m : ℕ}
    {H : Graph α (Fin m)} [H.Loopless] (hH : IsMGraph H) :
    isolatedEdgeEndpoints H ≃ Σ e : isolatedEdges H, {x : V(H) | H.Inc e.1.1 x.1} where
  toFun x :=
    have hx : ∃ e ∈ isolatedEdges H, H.Inc e.1 x.1.1 :=
      (mem_isolatedEdgeEndpoints_iff H x.1).mp x.2
    let e : isolatedEdges H := ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
    ⟨e, ⟨x.1, (Classical.choose_spec hx).2⟩⟩
  invFun p := ⟨p.2.1, (mem_isolatedEdgeEndpoints_iff H p.2.1).mpr ⟨p.1.1, p.1.2, p.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨e, x⟩ ↦ by
    dsimp only
    have hx : ∃ e' ∈ isolatedEdges H, H.Inc e'.1 x.1.1 := ⟨e.1, e.2, x.2⟩
    have hspec := Classical.choose_spec hx
    have he : (⟨Classical.choose hx, hspec.1⟩ : isolatedEdges H) = e :=
      Subtype.ext (mIsolatedEdge_unique_of_inc hH hspec.1 hspec.2 x.2)
    exact Sigma.ext he (setElem_heq_of_eq (P := fun e' : isolatedEdges H ↦
      {y : V(H) | H.Inc e'.1.1 y.1}) he rfl)

private noncomputable def splitThreeStrata {α : Type*} {m : ℕ} (H : Graph α (Fin m)) :
    V(H) ≃ isolatedVertices H ⊕ isolatedEdgeEndpoints H ⊕ nonIsolatedVertices H := by
  classical
  exact
    { toFun := fun x ↦
        if hx1 : x ∈ isolatedVertices H then Sum.inl ⟨x, hx1⟩
        else if hx2 : x ∈ isolatedEdgeEndpoints H then Sum.inr (Sum.inl ⟨x, hx2⟩)
        else Sum.inr (Sum.inr ⟨x, (mem_nonIsolatedVertices_iff H x).mpr ⟨hx1, hx2⟩⟩)
      invFun := fun s ↦ match s with
        | Sum.inl x => x.1 | Sum.inr (Sum.inl x) => x.1 | Sum.inr (Sum.inr x) => x.1
      left_inv := fun x ↦ by
        by_cases hx1 : x ∈ isolatedVertices H
        · simp [hx1]
        · by_cases hx2 : x ∈ isolatedEdgeEndpoints H <;> simp [hx1, hx2]
      right_inv := fun s ↦ by
        rcases s with x | x | x
        · simp [x.2]
        · simp [Set.disjoint_right.mp (disjoint_isolatedVertices_isolatedEdgeEndpoints H) x.2, x.2]
        · have hx := (mem_nonIsolatedVertices_iff H x.1).mp x.2
          simp [hx.1, hx.2] }

private lemma mGamma_injOn_nonIsolatedVertices {α : Type*} {m : ℕ}
    {H : Graph α (Fin m)} [H.Simple] (hH : IsMGraph H) {x y : V(H)}
    (hx : x ∈ nonIsolatedVertices H) (hy : y ∈ nonIsolatedVertices H)
    (hxy : mGamma H x = mGamma H y) : x = y := by
  apply gamma_injOn_nonIsolatedVertices H hx hy
  apply (edgeGroupCongr (mEdgeSetEquiv hH)).injective
  rw [edgeGroupCongr_gamma_eq_mGamma hH, edgeGroupCongr_gamma_eq_mGamma hH, hxy]

/-- Equal canonical multiplicities yield an `m`-isomorphism of simple `m`-graphs, matching the
three canonical strata: isolated vertices, isolated-edge endpoints, and non-isolated vertices
(Theorem 6.4, `ii → i`). -/
theorem mGraphIso_of_mCanonicalMultiplicity_eq {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [G.Simple] [G'.Simple]
    (hG : IsMGraph G) (hG' : IsMGraph G') [Finite V(G)] [Finite V(G')]
    (hm : ∀ u : EdgeGroup (Fin m), mCanonicalMultiplicity G u = mCanonicalMultiplicity G' u) :
    Nonempty (MGraphIso G G') := by
  classical
  -- Stratum 1: isolated vertices
  have : Fintype (isolatedVertices G) := Fintype.ofFinite _
  have : Fintype (isolatedVertices G') := Fintype.ofFinite _
  have hcardIso : Fintype.card (isolatedVertices G) = Fintype.card (isolatedVertices G') := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact isolatedVertices_card_eq_of_mCanonicalMultiplicity_eq hG hG' hm
  let e1 : isolatedVertices G ≃ isolatedVertices G' := Fintype.equivOfCardEq hcardIso
  -- Stratum 2: isolated-edge endpoints
  let eIsoEdge : isolatedEdges G ≃ isolatedEdges G' :=
    { toFun := fun e ↦
        ⟨⟨e.1.1, ((isMGraph_def G').mp hG') ▸ Set.mem_univ e.1.1⟩,
          (isolatedEdges_iff_of_mCanonicalMultiplicity_eq hG hG' hm e.1.1).mp e.2⟩
      invFun := fun e' ↦
        ⟨⟨e'.1.1, ((isMGraph_def G).mp hG) ▸ Set.mem_univ e'.1.1⟩,
          (isolatedEdges_iff_of_mCanonicalMultiplicity_eq hG hG' hm e'.1.1).mpr e'.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let pairEquiv : ∀ e : isolatedEdges G,
      {x : V(G) | G.Inc e.1.1 x.1} ≃ {y : V(G') | G'.Inc (eIsoEdge e).1.1 y.1} := fun e ↦ by
    have : Fintype {x : V(G) | G.Inc e.1.1 x.1} := Fintype.ofFinite _
    have : Fintype {y : V(G') | G'.Inc (eIsoEdge e).1.1 y.1} := Fintype.ofFinite _
    exact Fintype.equivOfCardEq <| by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        isolatedEdge_two_endpoints G e.1, isolatedEdge_two_endpoints G']
  let e2 : isolatedEdgeEndpoints G ≃ isolatedEdgeEndpoints G' :=
    (splitIsolatedEdgeEndpoints hG).trans
      ((Equiv.sigmaCongr eIsoEdge pairEquiv).trans (splitIsolatedEdgeEndpoints hG').symm)
  have he2_γ : ∀ x : isolatedEdgeEndpoints G, mGamma G' (e2 x).1 = mGamma G x.1 := fun x ↦ by
    have hx : ∃ e ∈ isolatedEdges G, G.Inc e.1 x.1.1 :=
      (mem_isolatedEdgeEndpoints_iff G x.1).mp x.2
    set e : isolatedEdges G := ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
    have hxinc : G.Inc e.1.1 x.1.1 := (Classical.choose_spec hx).2
    have hgx : mGamma G x.1 = edgeGen e.1.1 :=
      mGamma_eq_edgeGen_of_mem_isolatedEdges hG e.2 hxinc
    have hgy : mGamma G' (e2 x).1 = edgeGen (eIsoEdge e).1.1 :=
      mGamma_eq_edgeGen_of_mem_isolatedEdges hG' (eIsoEdge e).2 (pairEquiv e ⟨x.1, hxinc⟩).2
    rw [hgx, hgy]
    rfl
  -- Stratum 3: non-isolated vertices (unique match via m_u = 1)
  have hnonIso_ex : ∀ x : nonIsolatedVertices G,
      ∃ y : nonIsolatedVertices G', mGamma G' y.1 = mGamma G x.1 := fun x ↦ by
    have hne : mGamma G x.1 ≠ 1 := by
      rw [← edgeGroupCongr_gamma_eq_mGamma hG x.1]
      intro h
      exact gamma_ne_one_of_mem_nonIsolatedVertices G x.2
        ((edgeGroupCongr (mEdgeSetEquiv hG)).injective (by simpa using h))
    have hm1 : mCanonicalMultiplicity G' (mGamma G x.1) = 1 := by
      rw [← hm, mCanonicalMultiplicity_mGamma_of_mem_nonIsolatedVertices hG x.2]
    rcases (mCanonicalMultiplicity_eq_one_iff hG' hne).mp hm1 with ⟨y, hy, hgy⟩
    exact ⟨⟨y, hy⟩, hgy.symm⟩
  have hnonIso_ex' : ∀ y : nonIsolatedVertices G',
      ∃ x : nonIsolatedVertices G, mGamma G x.1 = mGamma G' y.1 := fun y ↦ by
    have hne : mGamma G' y.1 ≠ 1 := by
      rw [← edgeGroupCongr_gamma_eq_mGamma hG' y.1]
      intro h
      exact gamma_ne_one_of_mem_nonIsolatedVertices G' y.2
        ((edgeGroupCongr (mEdgeSetEquiv hG')).injective (by simpa using h))
    have hm1 : mCanonicalMultiplicity G (mGamma G' y.1) = 1 := by
      rw [hm, mCanonicalMultiplicity_mGamma_of_mem_nonIsolatedVertices hG' y.2]
    rcases (mCanonicalMultiplicity_eq_one_iff hG hne).mp hm1 with ⟨x, hx, hgx⟩
    exact ⟨⟨x, hx⟩, hgx.symm⟩
  let e3 : nonIsolatedVertices G ≃ nonIsolatedVertices G' :=
    { toFun := fun x ↦ Classical.choose (hnonIso_ex x)
      invFun := fun y ↦ Classical.choose (hnonIso_ex' y)
      left_inv := fun x ↦ Subtype.ext <|
        mGamma_injOn_nonIsolatedVertices hG (Classical.choose (hnonIso_ex' _)).2 x.2 <|
          (Classical.choose_spec (hnonIso_ex' _)).trans (Classical.choose_spec (hnonIso_ex x))
      right_inv := fun y ↦ Subtype.ext <|
        mGamma_injOn_nonIsolatedVertices hG' (Classical.choose (hnonIso_ex _)).2 y.2 <|
          (Classical.choose_spec (hnonIso_ex _)).trans (Classical.choose_spec (hnonIso_ex' y)) }
  -- Glue all three strata into φ : V(G) ≃ V(G')
  let φ : V(G) ≃ V(G') :=
    (splitThreeStrata G).trans
      ((Equiv.sumCongr e1 (Equiv.sumCongr e2 e3)).trans (splitThreeStrata G').symm)
  refine ⟨mGraphIsoOfVertexEquivMGamma φ fun x ↦ ?_⟩
  by_cases hx1 : x ∈ isolatedVertices G
  · have hφ : φ x = (e1 ⟨x, hx1⟩).1 := by simp [φ, splitThreeStrata, hx1]
    rw [hφ, mGamma_eq_one_of_mem_isolatedVertices hG hx1,
      mGamma_eq_one_of_mem_isolatedVertices hG' (e1 ⟨x, hx1⟩).2]
  · by_cases hx2 : x ∈ isolatedEdgeEndpoints G
    · have hφ : φ x = (e2 ⟨x, hx2⟩).1 := by simp [φ, splitThreeStrata, hx1, hx2]
      rw [hφ]
      exact he2_γ ⟨x, hx2⟩
    · have hφ : φ x = (e3 ⟨x, (mem_nonIsolatedVertices_iff G x).mpr ⟨hx1, hx2⟩⟩).1 := by
        simp [φ, splitThreeStrata, hx1, hx2]
      rw [hφ]
      exact Classical.choose_spec (hnonIso_ex ⟨x, (mem_nonIsolatedVertices_iff G x).mpr ⟨hx1, hx2⟩⟩)

/-- **Theorem 6.4 (`i ↔ ii`)**: For an odd prime $p$, two simple finite-vertex $m$-graphs are
$m$-isomorphic iff their associated $R_m$-modules are isomorphic. -/
theorem mGraphIso_iff_mGraphModule_linearEquiv (hp : p ≠ 2) {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [G.Simple] [G'.Simple]
    (hG : IsMGraph G) (hG' : IsMGraph G') [Finite V(G)] [Finite V(G')] :
    Nonempty (MGraphIso G G') ↔
      Nonempty (MGraphModule p G ≃ₗ[GroupAlgebra p (Fin m)] MGraphModule p G') :=
  ⟨fun ⟨Φ⟩ ↦ mGraphModule_linearEquiv_of_mGraphIso Φ,
   fun h ↦ mGraphIso_of_mCanonicalMultiplicity_eq hG hG'
     (mCanonicalMultiplicity_eq_of_linearEquiv hp h)⟩

/-- **Theorem 6.4 (`ii ↔ iii`)**: Isomorphism of the $R_m$-modules $\mathbb{V}(\Gamma_m)$ and
$\mathbb{V}(\Gamma'_m)$ is equivalent to equivalence of the representations $\rho_{\Gamma_m}$
and $\rho_{\Gamma'_m}$. -/
theorem mGraphModule_linearEquiv_iff_mGraphRep_equiv {α α' : Type*} {m : ℕ}
    (G : Graph α (Fin m)) (G' : Graph α' (Fin m)) :
    Nonempty (MGraphModule p G ≃ₗ[GroupAlgebra p (Fin m)] MGraphModule p G') ↔
      Nonempty ((mGraphRep p G).Equiv (mGraphRep p G')) :=
  (repEquiv_iff_asModule_linearEquiv (mGraphRep p G) (mGraphRep p G')).symm

/-- **Theorem 6.4 (`i ↔ iii`)**: For an odd prime $p$, two simple finite-vertex $m$-graphs are
$m$-isomorphic iff their associated representations are equivalent. -/
theorem mGraphIso_iff_mGraphRep_equiv (hp : p ≠ 2) {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [G.Simple] [G'.Simple]
    (hG : IsMGraph G) (hG' : IsMGraph G') [Finite V(G)] [Finite V(G')] :
    Nonempty (MGraphIso G G') ↔ Nonempty ((mGraphRep p G).Equiv (mGraphRep p G')) :=
  (mGraphIso_iff_mGraphModule_linearEquiv hp hG hG').trans
    (mGraphModule_linearEquiv_iff_mGraphRep_equiv G G')

/-- **Theorem 6.4**: For an odd prime $p$ and two simple
finite-vertex $m$-graphs $\Gamma_m, \Gamma'_m$, the following are equivalent:
(i) $\Gamma_m$ and $\Gamma'_m$ are $m$-isomorphic;
(ii) $\mathbb{V}(\Gamma_m)$ and $\mathbb{V}(\Gamma'_m)$ are isomorphic $R_m$-modules;
(iii) $\rho_{\Gamma_m}$ and $\rho_{\Gamma'_m}$ are equivalent representations. -/
theorem mGraphEquivModules_tfae (hp : p ≠ 2) {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [G.Simple] [G'.Simple]
    (hG : IsMGraph G) (hG' : IsMGraph G') [Finite V(G)] [Finite V(G')] :
    List.TFAE
      [ Nonempty (MGraphIso G G'),
        Nonempty (MGraphModule p G ≃ₗ[GroupAlgebra p (Fin m)] MGraphModule p G'),
        Nonempty ((mGraphRep p G).Equiv (mGraphRep p G')) ] := by
  tfae_have 1 ↔ 2 := mGraphIso_iff_mGraphModule_linearEquiv hp hG hG'
  tfae_have 2 ↔ 3 := mGraphModule_linearEquiv_iff_mGraphRep_equiv G G'
  tfae_finish

end Theorem64

/-! ### Section 7, Theorem 7.1: character rigidity for $m$-graphs -/

section Theorem71

variable {p : ℕ} [Fact p.Prime]

private lemma character_ofModule'_asModule_eq {E V : Type*} [AddCommGroup V]
    [Module (AlgBar p) V] (ρ : Representation (AlgBar p) (EdgeGroup E) V) :
    (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) ρ.asModule).character =
      ρ.character := by
  refine Representation.char_iso (Representation.Equiv.mk ρ.asModuleEquiv fun a ↦ ?_)
  ext v
  exact asModuleEquiv_of_smul ρ a v

/-- Equal $m$-graph characters imply congruence modulo $p$ of all canonical multiplicities,
deduced directly from Theorem 6.3 (`frobenius_multiplicity_modEq`). -/
theorem mCanonicalMultiplicity_modEq_of_char_eq (hp : p ≠ 2) {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [Finite V(G)] [Finite V(G')]
    (hchar : mGraphChar p G = mGraphChar p G') (u : EdgeGroup (Fin m)) :
    mCanonicalMultiplicity G u ≡ mCanonicalMultiplicity G' u [MOD p] := by
  have : Finite (EdgeGroup (Fin m)) := finite_edgeGroup (Fin m)
  have : ∀ w : EdgeGroup (Fin m), IsSimpleModule (GroupAlgebra p (Fin m)) (xiIdeal p w) :=
    fun w ↦ isSimpleModule_xiIdeal p w
  have hnoniso : ∀ u₁ u₂ : EdgeGroup (Fin m),
      Nonempty (xiIdeal p u₁ ≃ₗ[GroupAlgebra p (Fin m)] xiIdeal p u₂) → u₁ = u₂ :=
    fun u₁ u₂ h ↦ (xiIdeal_linearEquiv_iff hp u₁ u₂).mp h
  have hcharDS :
      (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup (Fin m))
        (DirectSum (EdgeGroup (Fin m)) fun w ↦
          Fin (mCanonicalMultiplicity G w) → xiIdeal p w)).character =
      (Representation.ofModule' (k := AlgBar p) (G := EdgeGroup (Fin m))
        (DirectSum (EdgeGroup (Fin m)) fun w ↦
          Fin (mCanonicalMultiplicity G' w) → xiIdeal p w)).character := by
    rw [← character_ofModule'_eq_of_linearEquiv (mGraphModuleEquivIsotypicDirectSum p G),
      ← character_ofModule'_eq_of_linearEquiv (mGraphModuleEquivIsotypicDirectSum p G'),
      character_ofModule'_asModule_eq, character_ofModule'_asModule_eq]
    funext a
    rw [← mGraphChar_def, ← mGraphChar_def, hchar]
  exact frobenius_multiplicity_modEq hp (fun w : EdgeGroup (Fin m) ↦ xiIdeal p w) hnoniso
    (mCanonicalMultiplicity G) (mCanonicalMultiplicity G') hcharDS u

/-- **Theorem 7.1**: Let $p$ be an odd prime and let $\Gamma_m, \Gamma'_m$ be two simple
finite-vertex $m$-graphs with $\max(|V(\Gamma_m)|, |V(\Gamma'_m)|) < p$. Then $\Gamma_m$ and
$\Gamma'_m$ are $m$-isomorphic iff their characters coincide: $\chi_{\Gamma_m} = \chi_{\Gamma'_m}$.
(This holds without assuming connectedness, strictly strengthening the paper's stated
hypotheses.) -/
theorem mGraphIso_iff_mGraphChar_eq (hp : p ≠ 2) {α α' : Type*} {m : ℕ}
    {G : Graph α (Fin m)} {G' : Graph α' (Fin m)} [G.Simple] [G'.Simple]
    (hG : IsMGraph G) (hG' : IsMGraph G') [Finite V(G)] [Finite V(G')]
    (hpV : max (Nat.card V(G)) (Nat.card V(G')) < p) :
    Nonempty (MGraphIso G G') ↔ mGraphChar p G = mGraphChar p G' := by
  constructor
  · rintro ⟨Φ⟩
    funext a
    rw [mGraphChar_def, mGraphChar_def]
    exact congrFun (Representation.char_iso (mGraphRepEquivOfMGraphIso (p := p) Φ)) a
  · intro hchar
    refine mGraphIso_of_mCanonicalMultiplicity_eq hG hG' fun u ↦ ?_
    have hmod : mCanonicalMultiplicity G u ≡ mCanonicalMultiplicity G' u [MOD p] :=
      mCanonicalMultiplicity_modEq_of_char_eq hp hchar u
    have hlt1 : mCanonicalMultiplicity G u < p :=
      lt_of_le_of_lt (mCanonicalMultiplicity_le_card_vertexSet G u)
        (lt_of_le_of_lt (le_max_left _ _) hpV)
    have hlt2 : mCanonicalMultiplicity G' u < p :=
      lt_of_le_of_lt (mCanonicalMultiplicity_le_card_vertexSet G' u)
        (lt_of_le_of_lt (le_max_right _ _) hpV)
    exact Nat.ModEq.eq_of_lt_of_lt hmod hlt1 hlt2

/-- **Ordinary-graph character rigidity corollary** (combining Proposition 6.2 and Theorem 7.1):
for an odd prime $p > \max(|V(G)|, |V(G')|)$, two simple finite-vertex graphs $G, G'$ with
$|E(G)| = m$ are isomorphic iff they admit $m$-graph copies with equal characters. -/
theorem graphIso_iff_exists_copyToMGraph_char_eq (hp : p ≠ 2) {α β α' β' : Type*} {m : ℕ}
    (G : Graph α β) (G' : Graph α' β') [G.Simple] [G'.Simple]
    [Finite V(G)] [Finite V(G')] [Finite E(G)] (hE : Nat.card E(G) = m)
    (hpV : max (Nat.card V(G)) (Nat.card V(G')) < p) :
    Nonempty (G.Iso G') ↔
      ∃ (φ : E(G) ≃ Fin m) (ψ : E(G') ≃ Fin m),
        mGraphChar p (copyToMGraph G φ) = mGraphChar p (copyToMGraph G' ψ) := by
  rw [graphIso_iff_exists_mGraphIso G G' hE]
  refine exists_congr fun φ ↦ exists_congr fun ψ ↦ ?_
  have : (copyToMGraph G φ).Simple := simple_copyToMGraph G φ
  have : (copyToMGraph G' ψ).Simple := simple_copyToMGraph G' ψ
  have : Finite V(copyToMGraph G φ) := by rw [vertexSet_copyToMGraph]; infer_instance
  have : Finite V(copyToMGraph G' ψ) := by rw [vertexSet_copyToMGraph]; infer_instance
  have hpV' : max (Nat.card V(copyToMGraph G φ)) (Nat.card V(copyToMGraph G' ψ)) < p := by
    simpa [vertexSet_copyToMGraph] using hpV
  exact mGraphIso_iff_mGraphChar_eq hp
    (isMGraph_copyToMGraph G φ) (isMGraph_copyToMGraph G' ψ) hpV'

end Theorem71

end Papers.arxiv_2607_15287
