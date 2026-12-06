module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Godard and Lucas Reis,
   "Graphs from quadratic forms and vector spaces over finite fields", arXiv:2605.21866 (v1),
   https://arxiv.org/abs/2605.21866v1. Original paper copyright (c) 2026 Jean Godard and Lucas Reis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2605_21866.CharacterSums
public import Papers.arxiv_2605_21866.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Structure, Connected Components, and Clique Numbers of $\Gamma(Q_\pm, V)$

For a field extension $E / F$ and an $F$-subspace $V \subseteq E$, this module establishes the
connected-component decompositions, maximal-clique classifications, connectedness criteria, and
exact and asymptotic clique-number formulas for the sum-of-squares graph $\Gamma(Q_+, V)$
(`graphPlus V`) and the difference-of-squares graph $\Gamma(Q_-, V)$ (`graphMinus V`) from Jean
Godard and Lucas Reis, *Graphs from quadratic forms and vector spaces over finite fields*
(`arXiv:2605.21866v1`, Section 3 and Section 4.2):

1. **Structure of $\Gamma(Q_+, V)$**:
   - `squaresInSubmodule V = {v : E | v ∈ V ∧ IsSquare v}` ($S_V$) and
     `plusCoreClique V = {u : E | u ^ 2 ∈ V}` ($C_V = \{u \in E : u^2 \in S_V\}$), bridged to
     `sqPreimage 0 V` and `sqPreimageCard 0 V`.
   - Triangle containment (`subset_plusCoreClique_of_isClique_three`): in odd characteristic, every
     clique of $\Gamma(Q_+, V)$ of cardinality at least $3$ lies inside `plusCoreClique V` and
     forces `squaresInSubmodule V ≠ {0}`.
   - Trivial-squares regime (`squaresInSubmodule V = {0}`): triangle-freeness
     (`cliqueFree_three_graphPlus_of_squares_eq_zero`), general clique-number formula
     `if IsSquare (-1 : E) then 2 else 1` (`cliqueNum_graphPlus_of_squares_eq_zero_general`), and
     the exact value $\omega(Q_+, V) = 2$ whenever $V \neq \bot$
     (`cliqueNum_graphPlus_of_squares_eq_zero`).
   - Core-component and maximal-clique structure: `plusCoreClique V` is the connected component of
     $0$ (`connectedComponentMk_zero_supp_graphPlus`) and is always a maximal clique
     (`isMaximalClique_plusCoreClique`, of size $\ge 3$ when $S_V \neq \{0\}$ in odd
     characteristic). Every other maximal clique $M \neq C_V$ in odd characteristic satisfies
     $1 \le M.\mathrm{ncard} \le 2$ (`ncard_maximal_isClique_graphPlus_of_ne`), with size $2$
     guaranteed whenever $\sqrt{\#E} < \#V$
     (`ncard_maximal_isClique_graphPlus_eq_two_of_sqrt_lt_card`), and $\Gamma(Q_+, V)$ is
     disconnected for every proper subspace $V \neq \top$ (`not_connected_graphPlus`).
   - Explicit finite-field counterexample (`prop_QPlus_isolated_maximal_clique_counterexample`) over
     $E = \mathbb{F}_3[t] / (t^3 - t + 1) \cong \mathbb{F}_{27}$ and $V = \mathbb{F}_3 \cdot 1$
     exhibiting $S_V \neq \{0\}$ together with an isolated vertex forming a maximal clique of size
     $1$ outside $C_V$.
2. **Structure of $\Gamma(Q_-, V)$**:
   - Square-coset fibers `minusFiber V y = {u : E | u ^ 2 - y ^ 2 ∈ V}` ($A_y$), bridged to
     `sqPreimage (y ^ 2) V`.
   - Equivalence of reachability and fiber membership (`graphMinus_reachable_iff`), component
     support identification (`connectedComponentMk_supp_graphMinus`), characterization of maximal
     cliques as the fibers $A_y$ (`isMaximalClique_minusFiber`,
     `exists_eq_minusFiber_of_isMaximalClique`), disconnectedness for $V \neq \top$ in odd
     characteristic (`not_connected_graphMinus`), and connected-component counting bounds and
     exactness criteria (`minusFiber_eq_iff`, `card_connectedComponent_graphMinus_le`,
     `card_connectedComponent_graphMinus_eq_div_iff`,
     `card_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card`).
3. **Exact clique-number formulas and square-root deviation bounds**:
   - Exact formulas for $\omega(Q_+, V)$ (`cliqueNum_graphPlus_eq_general`,
     `cliqueNum_graphPlus_eq`, and odd-degree specialization `cliqueNum_graphPlus_eq_card_of_odd`),
     exact supremum formula for $\omega(Q_-, V)$ (`cliqueNum_graphMinus_eq_sup`, and odd-degree
     lower bound `card_le_cliqueNum_graphMinus_of_odd`), and the uniform $\sqrt{\#E}$ deviation
     bounds `|cliqueNum - #V| ≤ √#E` for both graphs (`abs_cliqueNum_graphPlus_sub_card_le_sqrt`,
     `abs_cliqueNum_graphMinus_sub_card_le_sqrt`).

## Main declarations

* `QuadraticSubspaceGraph.squaresInSubmodule`, `QuadraticSubspaceGraph.plusCoreClique`,
  `QuadraticSubspaceGraph.coe_sqPreimage_zero_eq_plusCoreClique`,
  `QuadraticSubspaceGraph.ncard_plusCoreClique_eq_sqPreimageCard`,
  `QuadraticSubspaceGraph.squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one`
* `QuadraticSubspaceGraph.subset_plusCoreClique_of_isClique_three`,
  `QuadraticSubspaceGraph.cliqueFree_three_graphPlus_of_squares_eq_zero`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_of_squares_eq_zero_general`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_of_squares_eq_zero`
* `QuadraticSubspaceGraph.connectedComponentMk_zero_supp_graphPlus`,
  `QuadraticSubspaceGraph.isMaximalClique_plusCoreClique`,
  `QuadraticSubspaceGraph.three_le_ncard_plusCoreClique_of_squares_ne_zero`,
  `QuadraticSubspaceGraph.ncard_maximal_isClique_graphPlus_of_ne`,
  `QuadraticSubspaceGraph.ncard_maximal_isClique_graphPlus_eq_two_of_sqrt_lt_card`,
  `QuadraticSubspaceGraph.not_connected_graphPlus`,
  `QuadraticSubspaceGraph.prop_QPlus_isolated_maximal_clique_counterexample`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_bot_counterexample_f27`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_bot_odd_counterexample_f125`
* `QuadraticSubspaceGraph.minusFiber`,
  `QuadraticSubspaceGraph.coe_sqPreimage_sq_eq_minusFiber`,
  `QuadraticSubspaceGraph.ncard_minusFiber_eq_sqPreimageCard`,
  `QuadraticSubspaceGraph.graphMinus_reachable_iff`,
  `QuadraticSubspaceGraph.connectedComponentMk_supp_graphMinus`,
  `QuadraticSubspaceGraph.isMaximalClique_minusFiber`,
  `QuadraticSubspaceGraph.exists_eq_minusFiber_of_isMaximalClique`,
  `QuadraticSubspaceGraph.not_connected_graphMinus`,
  `QuadraticSubspaceGraph.minusFiber_eq_iff`,
  `QuadraticSubspaceGraph.natCard_connectedComponent_graphMinus_le`,
  `QuadraticSubspaceGraph.card_connectedComponent_graphMinus_le`,
  `QuadraticSubspaceGraph.natCard_connectedComponent_graphMinus_eq_div_iff`,
  `QuadraticSubspaceGraph.card_connectedComponent_graphMinus_eq_div_iff`,
  `QuadraticSubspaceGraph.natCard_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card`,
  `QuadraticSubspaceGraph.card_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card`
* `QuadraticSubspaceGraph.cliqueNum_graphPlus_eq_general`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_eq`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_eq_card_of_odd`,
  `QuadraticSubspaceGraph.cliqueNum_graphMinus_eq_sup`,
  `QuadraticSubspaceGraph.card_le_cliqueNum_graphMinus_of_odd`,
  `QuadraticSubspaceGraph.abs_cliqueNum_graphPlus_sub_card_le_sqrt`,
  `QuadraticSubspaceGraph.abs_cliqueNum_graphMinus_sub_card_le_sqrt`

## Source correspondence

* `godard-reis.tex` (`arXiv:2605.21866v1`):
  * Proposition 3.1 (`lines 258–269`):
    `QuadraticSubspaceGraph.squaresInSubmodule`, `QuadraticSubspaceGraph.plusCoreClique`,
    `QuadraticSubspaceGraph.subset_plusCoreClique_of_isClique_three`,
    `QuadraticSubspaceGraph.cliqueFree_three_graphPlus_of_squares_eq_zero`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_of_squares_eq_zero_general`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_of_squares_eq_zero`,
    `QuadraticSubspaceGraph.connectedComponentMk_zero_supp_graphPlus`,
    `QuadraticSubspaceGraph.isMaximalClique_plusCoreClique`,
    `QuadraticSubspaceGraph.three_le_ncard_plusCoreClique_of_squares_ne_zero`,
    `QuadraticSubspaceGraph.ncard_maximal_isClique_graphPlus_of_ne`,
    `QuadraticSubspaceGraph.ncard_maximal_isClique_graphPlus_eq_two_of_sqrt_lt_card`,
    `QuadraticSubspaceGraph.not_connected_graphPlus`,
    `QuadraticSubspaceGraph.prop_QPlus_isolated_maximal_clique_counterexample`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_bot_counterexample_f27`.
  * Lemma 3.2 (`lines 278–290`): `QuadraticSubspaceGraph.minusFiber`,
    `QuadraticSubspaceGraph.graphMinus_reachable_iff`,
    `QuadraticSubspaceGraph.connectedComponentMk_supp_graphMinus`,
    `QuadraticSubspaceGraph.isMaximalClique_minusFiber`,
    `QuadraticSubspaceGraph.exists_eq_minusFiber_of_isMaximalClique`,
    `QuadraticSubspaceGraph.not_connected_graphMinus`.
  * Remark 3.3 (`lines 292–294`):
    `QuadraticSubspaceGraph.minusFiber_eq_iff`,
    `QuadraticSubspaceGraph.natCard_connectedComponent_graphMinus_le`,
    `QuadraticSubspaceGraph.card_connectedComponent_graphMinus_le`,
    `QuadraticSubspaceGraph.natCard_connectedComponent_graphMinus_eq_div_iff`,
    `QuadraticSubspaceGraph.card_connectedComponent_graphMinus_eq_div_iff`,
    `QuadraticSubspaceGraph.natCard_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card`,
    `QuadraticSubspaceGraph.card_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card`.
  * Theorem 1.3(i)–(iii) and Eq. (1) (`lines 123–141` and Section 4.2 `lines 315–330`):
    `QuadraticSubspaceGraph.not_connected_graphPlus`,
    `QuadraticSubspaceGraph.not_connected_graphMinus`,
    `QuadraticSubspaceGraph.natCard_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card`,
    `QuadraticSubspaceGraph.card_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_eq_general`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_eq`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_eq_card_of_odd`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_bot_counterexample_f27`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_bot_odd_counterexample_f125`,
    `QuadraticSubspaceGraph.cliqueNum_graphMinus_eq_sup`,
    `QuadraticSubspaceGraph.card_le_cliqueNum_graphMinus_of_odd`,
    `QuadraticSubspaceGraph.abs_cliqueNum_graphPlus_sub_card_le_sqrt`,
    `QuadraticSubspaceGraph.abs_cliqueNum_graphMinus_sub_card_le_sqrt`.
-/

public section

namespace Papers.arxiv_2605_21866

namespace QuadraticSubspaceGraph

/-! ### 1. Structure of $\Gamma(Q_+, V)$ -/

section PlusDefs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The set $S_V = \{v \in E : v \in V \wedge \mathrm{IsSquare}\,v\}$ of squares of $E$ belonging to
an $F$-subspace $V \subseteq E$. -/
def squaresInSubmodule (V : Submodule F E) : Set E :=
  {v : E | v ∈ V ∧ IsSquare v}

theorem squaresInSubmodule_def (V : Submodule F E) :
    squaresInSubmodule V = {v : E | v ∈ V ∧ IsSquare v} := by
  unfold squaresInSubmodule; rfl

@[simp, grind =]
theorem mem_squaresInSubmodule_iff {V : Submodule F E} {v : E} :
    v ∈ squaresInSubmodule V ↔ v ∈ V ∧ IsSquare v := by
  unfold squaresInSubmodule; rfl

/-- The core clique $C_V = \{u \in E : u^2 \in V\}$ of vertices whose square lies in $V$. -/
def plusCoreClique (V : Submodule F E) : Set E :=
  {u : E | u ^ 2 ∈ V}

theorem plusCoreClique_def (V : Submodule F E) :
    plusCoreClique V = {u : E | u ^ 2 ∈ V} := by
  unfold plusCoreClique; rfl

@[simp, grind =]
theorem mem_plusCoreClique_iff {V : Submodule F E} {u : E} :
    u ∈ plusCoreClique V ↔ u ^ 2 ∈ V := by
  unfold plusCoreClique; rfl

/-- An element $u \in E$ belongs to `plusCoreClique V` if and only if $u^2$ belongs to
`squaresInSubmodule V`. -/
theorem mem_plusCoreClique_iff_sq_mem_squaresInSubmodule {V : Submodule F E} {u : E} :
    u ∈ plusCoreClique V ↔ u ^ 2 ∈ squaresInSubmodule V := by
  rw [mem_plusCoreClique_iff, mem_squaresInSubmodule_iff]
  exact ⟨fun hu ↦ ⟨hu, u, sq u⟩, fun h ↦ h.1⟩

/-- Zero belongs to `squaresInSubmodule V` for every subspace `V`. -/
theorem zero_mem_squaresInSubmodule (V : Submodule F E) :
    (0 : E) ∈ squaresInSubmodule V :=
  mem_squaresInSubmodule_iff.mpr ⟨V.zero_mem, IsSquare.zero⟩

/-- Zero belongs to `plusCoreClique V` for every subspace `V`. -/
theorem zero_mem_plusCoreClique (V : Submodule F E) :
    (0 : E) ∈ plusCoreClique V := by
  simp [V.zero_mem]

end PlusDefs

section PlusPreimageBridge

variable {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]

@[simp]
theorem coe_sqPreimage_zero_eq_plusCoreClique (V : Submodule F E) :
    (sqPreimage 0 V : Set E) = plusCoreClique V := by
  ext u
  simp

/-- Over a finite field $E$, the `Set.ncard` of `plusCoreClique V` equals `sqPreimageCard 0 V`. -/
theorem ncard_plusCoreClique_eq_sqPreimageCard (V : Submodule F E) :
    (plusCoreClique V).ncard = sqPreimageCard 0 V := by
  rw [← coe_sqPreimage_zero_eq_plusCoreClique, Set.ncard_coe_finset, sqPreimageCard_def]

/-- In odd characteristic, $0$ is the sole square of $E$ in $V$ (`squaresInSubmodule V = {0}`) if
and only if `sqPreimageCard 0 V = 1`. -/
theorem squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one
    (hchar : ringChar E ≠ 2) (V : Submodule F E) :
    squaresInSubmodule V = {0} ↔ sqPreimageCard 0 V = 1 := by
  rw [sqPreimageCard_zero_eq_one_iff hchar]
  refine ⟨fun h v hv hsq ↦ ?_, fun h ↦ ?_⟩
  · have hmem : v ∈ squaresInSubmodule V := mem_squaresInSubmodule_iff.mpr ⟨hv, hsq⟩
    rwa [h, Set.mem_singleton_iff] at hmem
  · ext v
    simp only [mem_squaresInSubmodule_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hv, hsq⟩ ↦ h v hv hsq, fun hv0 ↦ hv0 ▸ zero_mem_squaresInSubmodule V⟩

end PlusPreimageBridge

section PlusStructure

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma mem_subspace_of_two_mul_mem (hchar : ringChar E ≠ 2) {V : Submodule F E} {x : E}
    (h2x : 2 * x ∈ V) : x ∈ V := by
  have h2E : (2 : E) ≠ 0 := Ring.two_ne_zero hchar
  have h2F : (2 : F) ≠ 0 := fun h0 ↦ h2E <| by
    have := congrArg (algebraMap F E) h0
    rwa [map_ofNat, map_zero] at this
  have hsmul : (2 : F)⁻¹ • (2 * x) ∈ V := V.smul_mem (2 : F)⁻¹ h2x
  rw [Algebra.smul_def, map_inv₀, map_ofNat, inv_mul_cancel_left₀ h2E] at hsmul
  exact hsmul

private lemma sq_mem_of_three_clique (hchar : ringChar E ≠ 2) {V : Submodule F E} {x y z : E}
    (hxy : (graphPlus V).Adj x y) (hxz : (graphPlus V).Adj x z) (hyz : (graphPlus V).Adj y z) :
    x ^ 2 ∈ V := by
  have hxyV := ((graphPlus_adj V x y).mp hxy).2
  have hxzV := ((graphPlus_adj V x z).mp hxz).2
  have hyzV := ((graphPlus_adj V y z).mp hyz).2
  refine mem_subspace_of_two_mul_mem hchar ?_
  have heq : 2 * x ^ 2 = (x ^ 2 + y ^ 2) + (x ^ 2 + z ^ 2) - (y ^ 2 + z ^ 2) := by ring
  rw [heq]
  exact V.sub_mem (V.add_mem hxyV hxzV) hyzV

/-- In odd characteristic, every clique $S$ of $\Gamma(Q_+, V)$ of cardinality $S.\mathrm{ncard} \ge
3$ is contained in `plusCoreClique V`, and forces `squaresInSubmodule V ≠ {0}`. -/
theorem subset_plusCoreClique_of_isClique_three (hchar : ringChar E ≠ 2) {V : Submodule F E}
    {S : Set E} (hS : (graphPlus V).IsClique S) (hcard : 3 ≤ S.ncard) :
    S ⊆ plusCoreClique V ∧ squaresInSubmodule V ≠ {0} := by
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have hsub : S ⊆ plusCoreClique V := by
    intro x hx
    rw [mem_plusCoreClique_iff]
    have hfin_diff : (S \ {x}).Finite := hfin.sdiff
    have hcard_diff : 1 < (S \ {x}).ncard := by
      have _ : Finite S := hfin.to_subtype
      have hdiff := Set.ncard_sdiff_singleton_of_mem hx
      omega
    obtain ⟨y, z, hy, hz, hyz⟩ := (Set.one_lt_ncard_iff hfin_diff).mp hcard_diff
    obtain ⟨hyS, hyx⟩ := Set.mem_sdiff_singleton.mp hy
    obtain ⟨hzS, hzx⟩ := Set.mem_sdiff_singleton.mp hz
    exact sq_mem_of_three_clique hchar (hS hx hyS (Ne.symm hyx)) (hS hx hzS (Ne.symm hzx))
      (hS hyS hzS hyz)
  refine ⟨hsub, fun hzero ↦ ?_⟩
  obtain ⟨u, w, hu, hw, huw⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega : 1 < S.ncard)
  have hu0 : u = 0 := by
    have hmem : u ^ 2 ∈ squaresInSubmodule V :=
      (mem_plusCoreClique_iff_sq_mem_squaresInSubmodule).mp (hsub hu)
    rw [hzero, Set.mem_singleton_iff] at hmem
    exact sq_eq_zero_iff.mp hmem
  have hw0 : w = 0 := by
    have hmem : w ^ 2 ∈ squaresInSubmodule V :=
      (mem_plusCoreClique_iff_sq_mem_squaresInSubmodule).mp (hsub hw)
    rw [hzero, Set.mem_singleton_iff] at hmem
    exact sq_eq_zero_iff.mp hmem
  exact huw (hu0.trans hw0.symm)

/-- In odd characteristic, if $0$ is the sole square in $V$ (`squaresInSubmodule V = {0}`), then
$\Gamma(Q_+, V)$ is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_graphPlus_of_squares_eq_zero (hchar : ringChar E ≠ 2)
    {V : Submodule F E} (hsq : squaresInSubmodule V = {0}) :
    (graphPlus V).CliqueFree 3 := by
  intro t ht
  have hcard : 3 ≤ (t : Set E).ncard := by
    rw [Set.ncard_coe_finset, ht.card_eq]
  exact (subset_plusCoreClique_of_isClique_three hchar ht.isClique hcard).2 hsq

/-- For every $F$-subspace $V \subseteq E$, the connected component of $0$ in $\Gamma(Q_+, V)$ has
support equal to `plusCoreClique V`. -/
theorem connectedComponentMk_zero_supp_graphPlus (V : Submodule F E) :
    ((graphPlus V).connectedComponentMk 0).supp = plusCoreClique V := by
  ext x
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun hr ↦ ?_, fun hx ↦ ?_⟩
  · have hclosed : ∀ ⦃a b : E⦄, (graphPlus V).Reachable a b →
        a ∈ plusCoreClique V → b ∈ plusCoreClique V := by
      intro a b hab
      obtain ⟨w⟩ := hab
      induction w with
      | nil => exact id
      | @cons u v z hadj _ ih =>
        intro hu
        apply ih
        have huvV := ((graphPlus_adj V u v).mp hadj).2
        rw [mem_plusCoreClique_iff] at hu ⊢
        have hv : v ^ 2 = (u ^ 2 + v ^ 2) - u ^ 2 := by ring
        rw [hv]
        exact V.sub_mem huvV hu
    exact hclosed hr.symm (zero_mem_plusCoreClique V)
  · by_cases hx0 : x = 0
    · subst hx0; exact SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ((graphPlus_adj V x 0).mpr ⟨hx0, ?_⟩)
      simpa using mem_plusCoreClique_iff.mp hx

/-- For every $F$-subspace $V \subseteq E$, `plusCoreClique V` is a maximal clique of
$\Gamma(Q_+, V)$. -/
theorem isMaximalClique_plusCoreClique (V : Submodule F E) :
    Maximal (graphPlus V).IsClique (plusCoreClique V) := by
  refine ⟨fun x hx y hy hxy ↦ (graphPlus_adj V x y).mpr
    ⟨hxy, V.add_mem (mem_plusCoreClique_iff.mp hx) (mem_plusCoreClique_iff.mp hy)⟩, ?_⟩
  intro t ht hsub x hx
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem_plusCoreClique V
  · have h0t : (0 : E) ∈ t := hsub (zero_mem_plusCoreClique V)
    have hadj := ((graphPlus_adj V x 0).mp (ht hx h0t hx0)).2
    simpa [mem_plusCoreClique_iff] using hadj

/-- In odd characteristic, if `squaresInSubmodule V ≠ {0}`, then `plusCoreClique V` contains at
least $3$ vertices ($3 \le (\mathrm{plusCoreClique}\,V).\mathrm{ncard}$). -/
theorem three_le_ncard_plusCoreClique_of_squares_ne_zero [Finite E] (hchar : ringChar E ≠ 2)
    {V : Submodule F E} (hsq : squaresInSubmodule V ≠ {0}) :
    3 ≤ (plusCoreClique V).ncard := by
  classical
  have hex : ∃ v ∈ squaresInSubmodule V, v ≠ 0 := by
    by_contra! hall
    apply hsq
    ext v
    simp only [Set.mem_singleton_iff]
    exact ⟨hall v, fun hv ↦ hv ▸ zero_mem_squaresInSubmodule V⟩
  obtain ⟨v, hv_mem, hv0⟩ := hex
  obtain ⟨hvV, u, rfl⟩ := mem_squaresInSubmodule_iff.mp hv_mem
  have hu0 : u ≠ 0 := fun h ↦ hv0 (by simp [h])
  have hnu : -u ≠ u := fun h ↦ hu0 <| by
    have h2u : (2 : E) * u = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2u).resolve_left (Ring.two_ne_zero hchar)
  have h0nu : (0 : E) ≠ -u := by simp [hu0]
  have hsub : (({0, u, -u} : Finset E) : Set E) ⊆ plusCoreClique V := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact zero_mem_plusCoreClique V
    · rw [mem_plusCoreClique_iff, sq]; exact hvV
    · rw [mem_plusCoreClique_iff, neg_sq, sq]; exact hvV
  have hcard3 : ({0, u, -u} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hu0.symm, h0nu]),
      Finset.card_insert_of_notMem (by simp [hnu.symm]), Finset.card_singleton]
  calc
    3 = (({0, u, -u} : Finset E) : Set E).ncard := by rw [Set.ncard_coe_finset, hcard3]
    _ ≤ (plusCoreClique V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Sharp characterization of all non-core maximal cliques of $\Gamma(Q_+, V)$ in odd
characteristic: for every maximal clique $M \neq \mathrm{plusCoreClique}\,V$, $M$ is finite with
$1 \le M.\mathrm{ncard} \le 2$, and $M.\mathrm{ncard} = 2$ if and only if $M$ contains an adjacent
pair of vertices. -/
theorem ncard_maximal_isClique_graphPlus_of_ne (hchar : ringChar E ≠ 2) {V : Submodule F E}
    {M : Set E} (hM : Maximal (graphPlus V).IsClique M) (hne : M ≠ plusCoreClique V) :
    (1 ≤ M.ncard ∧ M.ncard ≤ 2) ∧
      (M.ncard = 2 ↔ ∃ u ∈ M, ∃ v ∈ M, (graphPlus V).Adj u v) := by
  have hnot_sub : ¬ M ⊆ plusCoreClique V := fun hsub ↦
    hne (hM.eq_of_subset (isMaximalClique_plusCoreClique V).prop hsub)
  have hM_nonempty : M.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnot_sub (hemp ▸ Set.empty_subset _)
  have hfin_and_le : M.Finite ∧ M.ncard ≤ 2 := by
    obtain ⟨x, hx⟩ := hM_nonempty
    by_cases hsub1 : M ⊆ {x}
    · have hfin : M.Finite := (Set.finite_singleton x).subset hsub1
      exact ⟨hfin, (Set.ncard_le_ncard hsub1 (Set.finite_singleton x)).trans (by simp)⟩
    · obtain ⟨y, hyM, hyx⟩ := Set.not_subset.mp hsub1
      have hxy_ne : x ≠ y := Ne.symm (Set.mem_singleton_iff.not.mp hyx)
      have hsub2 : M ⊆ {x, y} := by
        intro z hzM
        by_contra hzyx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzyx
        obtain ⟨hzx, hzy⟩ := hzyx
        have hxz_ne : x ≠ z := Ne.symm hzx
        have hyz_ne : y ≠ z := Ne.symm hzy
        have h3 : (({x, y, z} : Set E)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hxy_ne, hxz_ne]),
            Set.ncard_insert_of_notMem (by simp [hyz_ne]), Set.ncard_singleton]
        have hcl3 : (graphPlus V).IsClique ({x, y, z} : Set E) := by
          refine hM.prop.subset fun w hw ↦ ?_
          rcases hw with rfl | rfl | rfl <;> assumption
        have hsub3 := (subset_plusCoreClique_of_isClique_three hchar hcl3 h3.ge).1
        have hall : M ⊆ plusCoreClique V := by
          intro w hwM
          by_cases hwx : w = x
          · exact hwx ▸ hsub3 (by simp)
          · have hadj : (graphPlus V).Adj w x := hM.prop hwM hx hwx
            have hxC : x ∈ plusCoreClique V := hsub3 (by simp)
            have hwV : w ^ 2 = (w ^ 2 + x ^ 2) - x ^ 2 := by ring
            rw [mem_plusCoreClique_iff, hwV]
            exact V.sub_mem ((graphPlus_adj V w x).mp hadj).2 (mem_plusCoreClique_iff.mp hxC)
        exact hnot_sub hall
      have hfin2 : ({x, y} : Set E).Finite := (Set.finite_singleton y).insert x
      exact ⟨hfin2.subset hsub2,
        (Set.ncard_le_ncard hsub2 hfin2).trans (Set.ncard_insert_le x {y} |>.trans (by simp))⟩
  obtain ⟨hfin, hle2⟩ := hfin_and_le
  have hge1 : 1 ≤ M.ncard := (Set.ncard_pos hfin).mpr hM_nonempty
  refine ⟨⟨hge1, hle2⟩, ⟨fun h2 ↦ ?_, fun ⟨u, hu, v, hv, hadj⟩ ↦ ?_⟩⟩
  · obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp h2
    exact ⟨u, by simp, v, by simp, hM.prop (by simp) (by simp) huv⟩
  · have hpair : ({u, v} : Set E) ⊆ M := by
      intro w hw
      rcases hw with rfl | rfl <;> assumption
    have hge2 : 2 ≤ M.ncard := by
      have hc2 : ({u, v} : Set E).ncard = 2 := Set.ncard_pair hadj.ne
      exact hc2 ▸ Set.ncard_le_ncard hpair hfin
    omega

end PlusStructure

section PlusFiniteCliqueAndDisconnect

private lemma isSquare_neg_one_of_even_finrank {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] (hchar : ringChar E ≠ 2) (heven : Even (Module.finrank F E)) :
    IsSquare (-1 : E) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  have hcharF : ringChar F ≠ 2 := by rwa [Algebra.ringChar_eq F E]
  have hq_odd : Odd (Fintype.card F) :=
    Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hcharF)
  obtain ⟨m, hm⟩ := hq_odd
  obtain ⟨k, hk⟩ := heven
  have hq2_mod : ((2 * m + 1) ^ 2) % 4 = 1 := by
    have hexp : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
    omega
  have hcardE : Fintype.card E = ((2 * m + 1) ^ 2) ^ k := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hm, hk, ← two_mul, pow_mul]
  have hcardE_mod4 : Fintype.card E % 4 = 1 := by
    rw [hcardE, Nat.pow_mod, hq2_mod, one_pow]
    rfl
  have heven_div : Even (Fintype.card E / 2) := by
    obtain ⟨t, ht⟩ : ∃ t, Fintype.card E = 4 * t + 1 :=
      ⟨Fintype.card E / 4, by have := Nat.div_add_mod (Fintype.card E) 4; omega⟩
    refine ⟨t, ?_⟩
    omega
  rw [FiniteField.isSquare_iff hchar (neg_ne_zero.mpr one_ne_zero)]
  exact heven_div.neg_one_pow

/-- General clique-number formula for $\Gamma(Q_+, V)$ over any finite field extension $E / F$ of
odd characteristic when $0$ is the sole square in $V$ (`squaresInSubmodule V = {0}`): the clique
number is $2$ if $-1$ is a square in $E$, and $1$ otherwise. -/
theorem cliqueNum_graphPlus_of_squares_eq_zero_general {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] (hchar : ringChar E ≠ 2) {V : Submodule F E}
    (hsq : squaresInSubmodule V = {0}) :
    (graphPlus V).cliqueNum = by classical exact if IsSquare (-1 : E) then 2 else 1 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hcf3 := cliqueFree_three_graphPlus_of_squares_eq_zero hchar hsq
  have hle2 : (graphPlus V).cliqueNum ≤ 2 := by
    obtain ⟨S, hS⟩ := (graphPlus V).exists_isNClique_cliqueNum
    by_contra! hgt
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (s := S) (n := 3)
      (by rw [hS.card_eq]; omega)
    exact hcf3 T ⟨hS.isClique.subset hTS, hTcard⟩
  split_ifs with hneg1
  · obtain ⟨i, hi_eq⟩ := hneg1
    have hi_sq : i ^ 2 = -1 := by rw [sq, ← hi_eq]
    have h1i_ne : (1 : E) ≠ i := by
      rintro rfl
      have h20 : (2 : E) = 0 := by linear_combination hi_sq
      exact Ring.two_ne_zero hchar h20
    have hadj : (graphPlus V).Adj 1 i := by
      rw [graphPlus_adj]
      refine ⟨h1i_ne, ?_⟩
      rw [one_pow, hi_sq, add_neg_cancel]
      exact V.zero_mem
    have hcl2 : (graphPlus V).IsClique (({1, i} : Finset E) : Set E) := by
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ ↦ hadj
    have hge2 : 2 ≤ (graphPlus V).cliqueNum := by
      have hcard2 : ({1, i} : Finset E).card = 2 := Finset.card_pair h1i_ne
      exact hcard2 ▸ hcl2.card_le_cliqueNum
    omega
  · have hge1 : 1 ≤ (graphPlus V).cliqueNum :=
      Nat.pos_of_ne_zero (graphPlus V).cliqueNum_ne_zero_of_finite
    refine le_antisymm ?_ hge1
    by_contra! hgt1
    obtain ⟨S, hS⟩ := (graphPlus V).exists_isNClique_cliqueNum
    have hScard2 : S.card = 2 := by rw [hS.card_eq]; omega
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hScard2
    have hadj := ((graphPlus_adj V x y).mp (hS.isClique (by simp) (by simp) hxy)).2
    by_cases hy0 : y = 0
    · subst hy0
      rw [zero_pow two_ne_zero, add_zero] at hadj
      have hmem : x ^ 2 ∈ squaresInSubmodule V := mem_squaresInSubmodule_iff.mpr ⟨hadj, x, sq x⟩
      rw [hsq, Set.mem_singleton_iff] at hmem
      exact hxy (sq_eq_zero_iff.mp hmem)
    · by_cases hsum0 : x ^ 2 + y ^ 2 = 0
      · have hratio : (x * y⁻¹) ^ 2 = -1 := by
          rw [mul_pow, inv_pow, eq_neg_iff_add_eq_zero]
          have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
          calc
            x ^ 2 * (y ^ 2)⁻¹ + 1 = (x ^ 2 + y ^ 2) * (y ^ 2)⁻¹ := by
              rw [add_mul, mul_inv_cancel₀ hy2]
            _ = 0 := by rw [hsum0, zero_mul]
        exact hneg1 ⟨x * y⁻¹, (sq _).symm.trans hratio |>.symm⟩
      · let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
        let _ : Fintype F := Fintype.ofFinite F
        have hn_not_odd : ¬ Odd (Module.finrank F E) := by
          intro hodd
          have hc1 :=
            (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mp hsq
          rw [sqPreimageCard_zero_eq_card_of_odd hchar hodd V] at hc1
          have hV_nontriv : Nontrivial V :=
            Submodule.nontrivial_iff_ne_bot.mpr fun hbot ↦
              hsum0 ((Submodule.mem_bot F).mp (hbot ▸ hadj))
          have hgt := Fintype.one_lt_card (α := V)
          omega
        exact hneg1 (isSquare_neg_one_of_even_finrank hchar (Nat.not_odd_iff_even.mp hn_not_odd))

/-- Over a finite field extension $E / F$ of odd characteristic, if $V \neq \bot$ and
`squaresInSubmodule V = {0}`, then $\omega(Q_+, V) = 2$. -/
theorem cliqueNum_graphPlus_of_squares_eq_zero {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] (hchar : ringChar E ≠ 2) {V : Submodule F E}
    (hV0 : V ≠ ⊥) (hsq : squaresInSubmodule V = {0}) :
    (graphPlus V).cliqueNum = 2 := by
  let _ : Fintype E := Fintype.ofFinite E
  have hn_not_odd : ¬ Odd (Module.finrank F E) := by
    intro hodd
    have hc1 := (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mp hsq
    rw [sqPreimageCard_zero_eq_card_of_odd hchar hodd V] at hc1
    have hV_nontriv : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV0
    have hgt := Fintype.one_lt_card (α := V)
    omega
  have hneg1 : IsSquare (-1 : E) :=
    isSquare_neg_one_of_even_finrank hchar (Nat.not_odd_iff_even.mp hn_not_odd)
  rw [cliqueNum_graphPlus_of_squares_eq_zero_general hchar hsq]
  simp [hneg1]

/-- In odd characteristic, when $\sqrt{\#E} < \#V$, every maximal clique $M \neq
\mathrm{plusCoreClique}\,V$ of $\Gamma(Q_+, V)$ has cardinality $2$. -/
theorem ncard_maximal_isClique_graphPlus_eq_two_of_sqrt_lt_card {F E : Type*} [Field F]
    [Field E] [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) {V : Submodule F E}
    (hcard : Real.sqrt (Fintype.card E) < (Fintype.card V : ℝ)) {M : Set E}
    (hM : Maximal (graphPlus V).IsClique M) (hne : M ≠ plusCoreClique V) :
    M.ncard = 2 := by
  have hcharM := ncard_maximal_isClique_graphPlus_of_ne hchar hM hne
  rw [hcharM.2]
  have hnot_sub : ¬ M ⊆ plusCoreClique V := fun hsub ↦
    hne (hM.eq_of_subset (isMaximalClique_plusCoreClique V).prop hsub)
  obtain ⟨x, hxM, hxC⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨v, hvV, -, y, hy_eq⟩ :=
    exists_ne_zero_isSquare_translate_of_sqrt_lt_card hchar hcard (-(x ^ 2))
  have hy_sq : x ^ 2 + y ^ 2 = v := by
    have hy2 : -(x ^ 2) + v = y ^ 2 := by linear_combination hy_eq
    linear_combination -hy2
  have hxy_ne : x ≠ y := by
    rintro rfl
    have h2x2 : 2 * x ^ 2 ∈ V := by
      have heq : 2 * x ^ 2 = x ^ 2 + x ^ 2 := two_mul (x ^ 2)
      rw [heq, hy_sq]
      exact hvV
    exact hxC (mem_plusCoreClique_iff.mpr (mem_subspace_of_two_mul_mem hchar h2x2))
  have hadj_xy : (graphPlus V).Adj x y := (graphPlus_adj V x y).mpr ⟨hxy_ne, hy_sq ▸ hvV⟩
  by_cases hyM : y ∈ M
  · exact ⟨x, hxM, y, hyM, hadj_xy⟩
  · by_cases hsub1 : M ⊆ {x}
    · exfalso
      have hcl_ins : (graphPlus V).IsClique (insert y M) := by
        rw [SimpleGraph.isClique_insert]
        refine ⟨hM.prop, fun b hb _ ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp (hsub1 hb)]
        exact hadj_xy.symm
      exact hyM (hM.mem_of_prop_insert hcl_ins)
    · obtain ⟨z, hzM, hzx⟩ := Set.not_subset.mp hsub1
      have hzx_ne : x ≠ z := Ne.symm (Set.mem_singleton_iff.not.mp hzx)
      exact ⟨x, hxM, z, hzM, hM.prop hxM hzM hzx_ne⟩

private lemma two_mul_card_subspace_lt_card_of_ne_top {F E : Type*} [Field F] [Field E]
    [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) {V : Submodule F E} (hV : V ≠ ⊤) :
    2 * Fintype.card V < Fintype.card E := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hcharF : ringChar F ≠ 2 := by rwa [Algebra.ringChar_eq F E]
  have hq_ge3 : 3 ≤ Fintype.card F := by
    have hq_odd : Odd (Fintype.card F) :=
      Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hcharF)
    have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
    obtain ⟨m, hm⟩ := hq_odd
    omega
  have hlt_finrank : Module.finrank F V < Module.finrank F E := V.finrank_lt hV
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : Fintype.card F ^ (Module.finrank F V + 1) ≤ Fintype.card E := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E)]
    exact Nat.pow_le_pow_right (by omega) hlt_finrank
  rw [pow_succ, ← Module.card_eq_pow_finrank (K := F) (V := V)] at hpow
  nlinarith

/-- For every proper $F$-subspace $V \neq \top$ of a finite field extension $E / F$ of odd
characteristic, the graph $\Gamma(Q_+, V)$ is disconnected. -/
theorem not_connected_graphPlus {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    (hchar : ringChar E ≠ 2) {V : Submodule F E} (hV : V ≠ ⊤) :
    ¬ (graphPlus V).Connected := by
  let _ : Fintype E := Fintype.ofFinite E
  intro hconn
  have hlt := two_mul_card_subspace_lt_card_of_ne_top hchar hV
  have hle : sqPreimageCard 0 V ≤ 2 * Fintype.card V := sqPreimageCard_le_two_mul_card 0 V
  have hsupp_univ : ((graphPlus V).connectedComponentMk 0).supp = Set.univ := by
    ext x
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true,
      SimpleGraph.ConnectedComponent.eq]
    exact hconn x 0
  have hncard_eq : (plusCoreClique V).ncard = Fintype.card E := by
    rw [← connectedComponentMk_zero_supp_graphPlus V, hsupp_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  rw [ncard_plusCoreClique_eq_sqPreimageCard] at hncard_eq
  omega

end PlusFiniteCliqueAndDisconnect

/-! ### 2. Explicit Isolated-Vertex Counterexample Over $\mathbb{F}_{27} / \mathbb{F}_3$ -/

section CounterexampleF27

private noncomputable def counterexamplePoly : Polynomial (ZMod 3) :=
  Polynomial.X ^ 3 - Polynomial.X + 1

private lemma natDegree_counterexamplePoly : counterexamplePoly.natDegree = 3 := by
  dsimp only [counterexamplePoly]
  compute_degree!

private lemma monic_counterexamplePoly : counterexamplePoly.Monic := by
  dsimp only [counterexamplePoly]
  monicity!

private lemma irreducible_counterexamplePoly : Irreducible counterexamplePoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_counterexamplePoly]
    decide
  · intro c
    rw [Polynomial.IsRoot.def]
    dsimp only [counterexamplePoly]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    revert c
    decide

private local instance fact_irreducible_counterexamplePoly :
    Fact (Irreducible counterexamplePoly) :=
  ⟨irreducible_counterexamplePoly⟩

private lemma charP_adjoinRoot_counterexamplePoly :
    CharP (AdjoinRoot counterexamplePoly) 3 :=
  charP_of_injective_algebraMap
    (algebraMap (ZMod 3) (AdjoinRoot counterexamplePoly)).injective 3

private lemma ringChar_adjoinRoot_counterexamplePoly :
    ringChar (AdjoinRoot counterexamplePoly) ≠ 2 := by
  rw [@ringChar.eq (AdjoinRoot counterexamplePoly) _ 3 charP_adjoinRoot_counterexamplePoly]
  decide

private lemma finrank_adjoinRoot_counterexamplePoly :
    Module.finrank (ZMod 3) (AdjoinRoot counterexamplePoly) = 3 := by
  let pb := AdjoinRoot.powerBasis irreducible_counterexamplePoly.ne_zero
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_counterexamplePoly]

private lemma card_adjoinRoot_counterexamplePoly :
    Nat.card (AdjoinRoot counterexamplePoly) = 27 := by
  let _ : Module.Finite (ZMod 3) (AdjoinRoot counterexamplePoly) :=
    monic_counterexamplePoly.finite_adjoinRoot
  let _ : Finite (AdjoinRoot counterexamplePoly) := Module.finite_of_finite (ZMod 3)
  let _ : Fintype (AdjoinRoot counterexamplePoly) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 3) (V := AdjoinRoot counterexamplePoly),
    finrank_adjoinRoot_counterexamplePoly, ZMod.card 3]
  norm_num

private lemma isolated_counterexample_vertex :
    let E := AdjoinRoot counterexamplePoly
    let V : Submodule (ZMod 3) E := Submodule.span (ZMod 3) {(1 : E)}
    let x : E := 1 + (AdjoinRoot.root counterexamplePoly) ^ 2
    ∀ y : E, ¬ (graphPlus V).Adj x y := by
  intro E V x y hadj
  let _ : Module.Finite (ZMod 3) E := monic_counterexamplePoly.finite_adjoinRoot
  let _ : Finite E := Module.finite_of_finite (ZMod 3)
  let _ : Fintype E := Fintype.ofFinite E
  have hchar3 := charP_adjoinRoot_counterexamplePoly
  have hchar := ringChar_adjoinRoot_counterexamplePoly
  have hcardE : Fintype.card E = 27 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_adjoinRoot_counterexamplePoly
  let t : E := AdjoinRoot.root counterexamplePoly
  have ht_rel : t ^ 3 - t + 1 = 0 := by
    have hr : Polynomial.aeval t counterexamplePoly = 0 :=
      (AdjoinRoot.aeval_eq counterexamplePoly).trans AdjoinRoot.mk_self
    have haeval : Polynomial.aeval t counterexamplePoly =
        Polynomial.aeval t (Polynomial.X ^ 3 - Polynomial.X + 1 : Polynomial (ZMod 3)) :=
      congrArg (Polynomial.aeval t) (rfl : counterexamplePoly = _)
    rw [haeval, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X] at hr
    exact hr
  have ht3 : t ^ 3 = t - 1 := by linear_combination ht_rel
  have h3_zero : (3 : E) = 0 := by
    simpa using (@CharP.cast_eq_zero E _ 3 hchar3)
  have hfrobenius3 : ∀ a b : E, (a + b) ^ 3 = a ^ 3 + b ^ 3 := fun a b ↦ by
    calc
      (a + b) ^ 3 = a ^ 3 + b ^ 3 + (3 : E) * (a ^ 2 * b + a * b ^ 2) := by ring
      _ = a ^ 3 + b ^ 3 := by rw [h3_zero, zero_mul, add_zero]
  have hfrobenius3_sub : ∀ a b : E, (a - b) ^ 3 = a ^ 3 - b ^ 3 := fun a b ↦ by
    rw [sub_eq_add_neg, hfrobenius3, Odd.neg_pow ⟨1, by ring⟩, ← sub_eq_add_neg]
  have hx_sq : x ^ 2 = 1 - t := by
    have ht4 : t ^ 4 = t ^ 2 - t := by
      calc
        t ^ 4 = t * t ^ 3 := by ring
        _ = t * (t - 1) := by rw [ht3]
        _ = t ^ 2 - t := by ring
    calc
      x ^ 2 = (1 + t ^ 2) ^ 2 := rfl
      _ = 1 + 2 * t ^ 2 + t ^ 4 := by ring
      _ = 1 + 2 * t ^ 2 + (t ^ 2 - t) := by rw [ht4]
      _ = 1 - t + (3 : E) * t ^ 2 := by ring
      _ = 1 - t := by rw [h3_zero, zero_mul, add_zero]
  have hfermat_zmod3 : ∀ z : ZMod 3, z ^ 3 = z := by decide
  obtain ⟨_, hxyV⟩ := (graphPlus_adj V x y).mp hadj
  rw [Submodule.mem_span_singleton] at hxyV
  obtain ⟨r, hr⟩ := hxyV
  rw [Algebra.smul_def, mul_one] at hr
  set u : E := y ^ 2
  set c : ZMod 3 := r - 1
  have hu_form : u = t + algebraMap (ZMod 3) E c := by
    have h1 : x ^ 2 + u = algebraMap (ZMod 3) E r := hr.symm
    rw [hx_sq] at h1
    have hc_map : algebraMap (ZMod 3) E c = algebraMap (ZMod 3) E r - 1 := by
      simp [c]
    linear_combination h1 - hc_map
  have hc3 : (algebraMap (ZMod 3) E c) ^ 3 = algebraMap (ZMod 3) E c := by
    rw [← map_pow, hfermat_zmod3 c]
  have hu3 : u ^ 3 = u - 1 := by
    calc
      u ^ 3 = (t + algebraMap (ZMod 3) E c) ^ 3 := by rw [hu_form]
      _ = t ^ 3 + (algebraMap (ZMod 3) E c) ^ 3 := hfrobenius3 t _
      _ = (t - 1) + algebraMap (ZMod 3) E c := by rw [ht3, hc3]
      _ = (t + algebraMap (ZMod 3) E c) - 1 := by ring
      _ = u - 1 := by rw [← hu_form]
  have hu9 : u ^ 9 = u + 1 := by
    have hneg2 : (-2 : E) = 1 := by linear_combination -h3_zero
    calc
      u ^ 9 = (u ^ 3) ^ 3 := by ring
      _ = (u - 1) ^ 3 := by rw [hu3]
      _ = u ^ 3 - 1 ^ 3 := hfrobenius3_sub u 1
      _ = (u - 1) - 1 := by rw [hu3, one_pow]
      _ = u + (-2 : E) := by ring
      _ = u + 1 := by rw [hneg2]
  have hu13 : u ^ 13 = -1 := by
    calc
      u ^ 13 = u * u ^ 3 * u ^ 9 := by ring
      _ = u * (u - 1) * (u + 1) := by rw [hu3, hu9]
      _ = u ^ 3 - u := by ring
      _ = (u - 1) - u := by rw [hu3]
      _ = -1 := by ring
  by_cases hy0 : y = 0
  · have hu0 : u = 0 := by simp [u, hy0]
    rw [hu0, zero_pow (by decide)] at hu13
    exact one_ne_zero (neg_eq_zero.mp hu13.symm)
  · have hy26 : u ^ 13 = 1 := by
      calc
        u ^ 13 = (y ^ 2) ^ 13 := rfl
        _ = y ^ 26 := by ring
        _ = y ^ (Fintype.card E - 1) := by rw [hcardE]
        _ = 1 := FiniteField.pow_card_sub_one_eq_one y hy0
    have hneg1_eq_1 : (-1 : E) = 1 := hu13.symm.trans hy26
    exact Ring.neg_one_ne_one_of_char_ne_two hchar hneg1_eq_1

/-- Explicit finite-field counterexample over $F = \mathbb{Z}/3\mathbb{Z}$ and
$E = \mathrm{AdjoinRoot}(X^3 - X + 1) \cong \mathbb{F}_{27}$ showing that when
`squaresInSubmodule V ≠ {0}` (with $V = \mathbb{F}_3 \cdot 1$, $V \neq \bot$, $V \neq \top$, and
$[E : F] = 3 \ge 2$), the vertex $x = 1 + t^2$ is isolated in $\Gamma(Q_+, V)$, so $\{x\}$ is a
maximal clique of size $1$ distinct from `plusCoreClique V`. -/
theorem prop_QPlus_isolated_maximal_clique_counterexample :
    ∃ (p : Polynomial (ZMod 3)) (_ : Fact (Irreducible p)),
      let E := AdjoinRoot p
      let V : Submodule (ZMod 3) E := Submodule.span (ZMod 3) {(1 : E)}
      let x : E := 1 + (AdjoinRoot.root p) ^ 2
      ringChar E ≠ 2 ∧
        Module.finrank (ZMod 3) E = 3 ∧
        2 ≤ Module.finrank (ZMod 3) E ∧
        V ≠ ⊥ ∧
        V ≠ ⊤ ∧
        squaresInSubmodule V ≠ {0} ∧
        (plusCoreClique V).ncard = 3 ∧
        Maximal (graphPlus V).IsClique ({x} : Set E) ∧
        ({x} : Set E) ≠ plusCoreClique V ∧
        ({x} : Set E).ncard = 1 := by
  classical
  refine ⟨counterexamplePoly, fact_irreducible_counterexamplePoly, ?_⟩
  let E := AdjoinRoot counterexamplePoly
  let pb := AdjoinRoot.powerBasis irreducible_counterexamplePoly.ne_zero
  let _ : Module.Finite (ZMod 3) E := monic_counterexamplePoly.finite_adjoinRoot
  let _ : Finite E := Module.finite_of_finite (ZMod 3)
  let _ : Fintype E := Fintype.ofFinite E
  let V : Submodule (ZMod 3) E := Submodule.span (ZMod 3) {(1 : E)}
  let t : E := AdjoinRoot.root counterexamplePoly
  let x : E := 1 + t ^ 2
  have hchar := ringChar_adjoinRoot_counterexamplePoly
  have hfinrank := finrank_adjoinRoot_counterexamplePoly
  have h1V : (1 : E) ∈ V := Submodule.subset_span (Set.mem_singleton 1)
  have hV_bot : V ≠ ⊥ := fun hbot ↦ one_ne_zero ((Submodule.mem_bot (ZMod 3)).mp (hbot ▸ h1V))
  have ht_not_V : t ∉ V := by
    intro htV
    rw [Submodule.mem_span_singleton] at htV
    obtain ⟨c, hc⟩ := htV
    have hpb_dim : pb.dim = 3 := by
      rw [AdjoinRoot.powerBasis_dim, natDegree_counterexamplePoly]
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    let i1 : Fin pb.dim := ⟨1, by omega⟩
    have hpb0 : pb.basis i0 = 1 := by simp [i0, pb]
    have hpb1 : pb.basis i1 = t := by simp [i1, pb, t]
    have heq_b : c • pb.basis i0 = pb.basis i1 := by
      rw [hpb0, hpb1]
      exact hc
    have hrepr := congrArg (fun z : E ↦ pb.basis.repr z i1) heq_b
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi01.symm] at hrepr
    exact one_ne_zero hrepr.symm
  have hV_top : V ≠ ⊤ := fun htop ↦ ht_not_V (htop ▸ Submodule.mem_top)
  have hsq_ne : squaresInSubmodule V ≠ {0} := by
    intro h0
    have h1_mem : (1 : E) ∈ squaresInSubmodule V :=
      mem_squaresInSubmodule_iff.mpr ⟨h1V, IsSquare.one⟩
    rw [h0, Set.mem_singleton_iff] at h1_mem
    exact one_ne_zero h1_mem
  have hcardV : Fintype.card V = 3 := by
    have hfinV : Module.finrank (ZMod 3) V = 1 := finrank_span_singleton one_ne_zero
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := V), hfinV, pow_one, ZMod.card 3]
  have hfinrank_odd : Odd (Module.finrank (ZMod 3) E) := by
    rw [hfinrank]
    exact ⟨1, by ring⟩
  have hncard_core : (plusCoreClique V).ncard = 3 := by
    rw [ncard_plusCoreClique_eq_sqPreimageCard,
      sqPreimageCard_zero_eq_card_of_odd hchar hfinrank_odd V, hcardV]
  have hmax : Maximal (graphPlus V).IsClique ({x} : Set E) := by
    refine ⟨SimpleGraph.isClique_singleton x, fun S hS hsub z hzS ↦ ?_⟩
    rw [Set.mem_singleton_iff]
    by_contra hzx
    exact isolated_counterexample_vertex z (hS (hsub (Set.mem_singleton x)) hzS (Ne.symm hzx))
  have hne_core : ({x} : Set E) ≠ plusCoreClique V := by
    intro heq
    have hcard_eq := congrArg Set.ncard heq
    rw [Set.ncard_singleton, hncard_core] at hcard_eq
    omega
  refine ⟨hchar, hfinrank, ?_, hV_bot, hV_top, hsq_ne, hncard_core, hmax, hne_core,
    Set.ncard_singleton x⟩
  rw [hfinrank]
  decide

/-- Explicit finite-field counterexample over $F = \mathbb{Z}/3\mathbb{Z}$ and
$E = \mathrm{AdjoinRoot}(X^3 - X + 1) \cong \mathbb{F}_{27}$ showing necessity of $V \neq \bot$
in Proposition 3.1 (`cliqueNum_graphPlus_of_squares_eq_zero`) and Theorem 1.3(ii)
(`cliqueNum_graphPlus_eq`, `thm_main`): at $V = \bot$, $S_V = \{0\}$ and $N(0, V) = 1$, yet $-1$
is not a square in $\mathbb{F}_{27}$, so $\omega(Q_+, \bot) = 1 \neq 2$. -/
theorem cliqueNum_graphPlus_bot_counterexample_f27 :
    ∃ (p : Polynomial (ZMod 3)) (_ : Fact (Irreducible p)),
      let E := AdjoinRoot p
      let V : Submodule (ZMod 3) E := ⊥
      ringChar E ≠ 2 ∧
        Module.finrank (ZMod 3) E = 3 ∧
        2 ≤ Module.finrank (ZMod 3) E ∧
        V ≠ ⊤ ∧
        squaresInSubmodule V = {0} ∧
        (plusCoreClique V).ncard = 1 ∧
        (∀ [Fintype E], sqPreimageCard 0 V = 1) ∧
        (graphPlus V).cliqueNum = 1 := by
  classical
  refine ⟨counterexamplePoly, fact_irreducible_counterexamplePoly, ?_⟩
  let E := AdjoinRoot counterexamplePoly
  let _ : Module.Finite (ZMod 3) E := monic_counterexamplePoly.finite_adjoinRoot
  let _ : Finite E := Module.finite_of_finite (ZMod 3)
  let _ : Fintype E := Fintype.ofFinite E
  let V : Submodule (ZMod 3) E := ⊥
  have hchar := ringChar_adjoinRoot_counterexamplePoly
  have hfinrank := finrank_adjoinRoot_counterexamplePoly
  have hcardE : Fintype.card E = 27 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_adjoinRoot_counterexamplePoly
  have hV_top : V ≠ ⊤ := fun htop ↦
    one_ne_zero ((Submodule.mem_bot (ZMod 3)).mp (htop ▸ Submodule.mem_top))
  have hsq : squaresInSubmodule V = {0} :=
    Set.ext fun _ ↦ ⟨fun hv ↦ (mem_squaresInSubmodule_iff.mp hv).1,
      fun hv ↦ mem_squaresInSubmodule_iff.mpr ⟨hv, hv ▸ IsSquare.zero⟩⟩
  have hcore_ncard : (plusCoreClique V).ncard = 1 := by
    rw [ncard_plusCoreClique_eq_sqPreimageCard]
    exact (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mp hsq
  have hsq_card : ∀ [Fintype E], sqPreimageCard 0 V = 1 := fun [Fintype E] ↦
    (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mp hsq
  have hnot_sq : ¬ IsSquare (-1 : E) := by
    rw [FiniteField.isSquare_iff hchar (neg_ne_zero.mpr one_ne_zero), hcardE]
    have h13 : (-1 : E) ^ (27 / 2) = -1 := by
      have hdiv : 27 / 2 = 13 := by decide
      rw [hdiv]
      exact (Odd.neg_one_pow ⟨6, by ring⟩)
    rw [h13]
    exact Ring.neg_one_ne_one_of_char_ne_two hchar
  have hclique : (graphPlus V).cliqueNum = 1 := by
    rw [cliqueNum_graphPlus_of_squares_eq_zero_general hchar hsq]
    simp [hnot_sq]
  refine ⟨hchar, hfinrank, by omega, hV_top, hsq, hcore_ncard, hsq_card, hclique⟩

/-- Explicit odd-degree counterexample over $F = \mathbb{Z}/5\mathbb{Z}$ and
$E = \mathrm{GaloisField}\,5\,3 \cong \mathbb{F}_{125}$ showing necessity of $V \neq \bot$ in the
odd-$n$ specialization of Theorem 1.3(ii) (`cliqueNum_graphPlus_eq_card_of_odd`, `thm_main`):
at $V = \bot$, $[E : F] = 3$ is odd and $-1 = 2^2$ is a square in $E$, so
$\omega(Q_+, \bot) = 2 \neq 1 = \#\bot$. -/
theorem cliqueNum_graphPlus_bot_odd_counterexample_f125 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let E := GaloisField 5 3
    let V : Submodule (ZMod 5) E := ⊥
    ringChar E ≠ 2 ∧
      Module.finrank (ZMod 5) E = 3 ∧
      Odd (Module.finrank (ZMod 5) E) ∧
      V ≠ ⊤ ∧
      Nat.card V = 1 ∧
      squaresInSubmodule V = {0} ∧
      (plusCoreClique V).ncard = 1 ∧
      (graphPlus V).cliqueNum = 2 ∧
      (graphPlus V).cliqueNum ≠ Nat.card V := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let E := GaloisField 5 3
  let V : Submodule (ZMod 5) E := ⊥
  let _ : Fintype E := Fintype.ofFinite E
  have hchar : ringChar E ≠ 2 := by
    rw [ringChar.eq E 5]
    decide
  have hfinrank : Module.finrank (ZMod 5) E = 3 := GaloisField.finrank 5 (by decide)
  have hodd : Odd (Module.finrank (ZMod 5) E) := by
    rw [hfinrank]
    exact ⟨1, by ring⟩
  have hV_top : V ≠ ⊤ := fun htop ↦
    one_ne_zero ((Submodule.mem_bot (ZMod 5)).mp (htop ▸ Submodule.mem_top))
  have hsq : squaresInSubmodule V = {0} :=
    Set.ext fun _ ↦ ⟨fun hv ↦ (mem_squaresInSubmodule_iff.mp hv).1,
      fun hv ↦ mem_squaresInSubmodule_iff.mpr ⟨hv, hv ▸ IsSquare.zero⟩⟩
  have hsq_card : sqPreimageCard 0 V = 1 :=
    (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mp hsq
  have hcore_ncard : (plusCoreClique V).ncard = 1 := by
    rw [ncard_plusCoreClique_eq_sqPreimageCard, hsq_card]
  have hsq_neg1 : IsSquare (-1 : E) := by
    refine ⟨(2 : E), ?_⟩
    have h4 : ((2 : ZMod 5) * 2 : ZMod 5) = -1 := by decide
    have := congrArg (algebraMap (ZMod 5) E) h4
    simpa only [map_mul, map_ofNat, map_neg, map_one] using this.symm
  have hclique : (graphPlus V).cliqueNum = 2 := by
    rw [cliqueNum_graphPlus_of_squares_eq_zero_general hchar hsq]
    simp [hsq_neg1]
  have hnatCard : Nat.card V = 1 := Nat.card_unique
  refine ⟨hchar, hfinrank, hodd, hV_top, hnatCard, hsq, hcore_ncard, hclique, ?_⟩
  rw [hclique, hnatCard]
  decide

end CounterexampleF27

/-! ### 3. Structure of $\Gamma(Q_-, V)$ -/

section MinusDefs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The square-coset fiber $A_y = \{u \in E : u^2 - y^2 \in V\}$ of $y \in E$ associated to an
$F$-subspace $V \subseteq E$. -/
def minusFiber (V : Submodule F E) (y : E) : Set E :=
  {u : E | u ^ 2 - y ^ 2 ∈ V}

theorem minusFiber_def (V : Submodule F E) (y : E) :
    minusFiber V y = {u : E | u ^ 2 - y ^ 2 ∈ V} := by
  unfold minusFiber; rfl

@[simp, grind =]
theorem mem_minusFiber_iff {V : Submodule F E} {y u : E} :
    u ∈ minusFiber V y ↔ u ^ 2 - y ^ 2 ∈ V := by
  unfold minusFiber; rfl

/-- Every element `y : E` belongs to its own fiber `minusFiber V y`. -/
theorem self_mem_minusFiber (V : Submodule F E) (y : E) :
    y ∈ minusFiber V y := by
  simp [V.zero_mem]

end MinusDefs

section MinusPreimageBridge

variable {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]

@[simp]
theorem coe_sqPreimage_sq_eq_minusFiber (V : Submodule F E) (y : E) :
    (sqPreimage (y ^ 2) V : Set E) = minusFiber V y := by
  ext u
  simp

/-- Over a finite field $E$, the `Set.ncard` of `minusFiber V y` equals
`sqPreimageCard (y ^ 2) V`. -/
theorem ncard_minusFiber_eq_sqPreimageCard (V : Submodule F E) (y : E) :
    (minusFiber V y).ncard = sqPreimageCard (y ^ 2) V := by
  rw [← coe_sqPreimage_sq_eq_minusFiber, Set.ncard_coe_finset, sqPreimageCard_def]

end MinusPreimageBridge

section MinusStructure

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Two vertices $y, u \in E$ lie in the same connected component of $\Gamma(Q_-, V)$ if and only
if $u \in \mathrm{minusFiber}\,V\,y$ ($u^2 - y^2 \in V$). -/
theorem graphMinus_reachable_iff (V : Submodule F E) (y u : E) :
    (graphMinus V).Reachable y u ↔ u ∈ minusFiber V y := by
  refine ⟨fun hr ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨w⟩ := hr
    induction w with
    | nil => simp [V.zero_mem]
    | @cons a b c hadj _ ih =>
      have hab : b ^ 2 - a ^ 2 ∈ V := by
        simpa [neg_sub] using V.neg_mem ((graphMinus_adj V a b).mp hadj).2
      rw [mem_minusFiber_iff] at ih ⊢
      have hdecomp : c ^ 2 - a ^ 2 = (c ^ 2 - b ^ 2) + (b ^ 2 - a ^ 2) := by ring
      rw [hdecomp]
      exact V.add_mem ih hab
  · by_cases huy : y = u
    · subst huy; exact SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ((graphMinus_adj V y u).mpr ⟨huy, ?_⟩)
      simpa [neg_sub] using V.neg_mem (mem_minusFiber_iff.mp hu)

/-- The connected component of $y \in E$ in $\Gamma(Q_-, V)$ has support equal to
`minusFiber V y`. -/
theorem connectedComponentMk_supp_graphMinus (V : Submodule F E) (y : E) :
    ((graphMinus V).connectedComponentMk y).supp = minusFiber V y := by
  ext u
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.reachable_comm, graphMinus_reachable_iff]

/-- Two fibers `minusFiber V y` and `minusFiber V z` coincide if and only if
$y^2 - z^2 \in V$. -/
theorem minusFiber_eq_iff (V : Submodule F E) (y z : E) :
    minusFiber V y = minusFiber V z ↔ y ^ 2 - z ^ 2 ∈ V := by
  refine ⟨fun h ↦ ?_, fun hyz ↦ ?_⟩
  · have hy : y ∈ minusFiber V z := h ▸ self_mem_minusFiber V y
    exact mem_minusFiber_iff.mp hy
  · ext u
    simp only [mem_minusFiber_iff]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · have heq : u ^ 2 - z ^ 2 = (u ^ 2 - y ^ 2) + (y ^ 2 - z ^ 2) := by ring
      rw [heq]
      exact V.add_mem hu hyz
    · have heq : u ^ 2 - y ^ 2 = (u ^ 2 - z ^ 2) - (y ^ 2 - z ^ 2) := by ring
      rw [heq]
      exact V.sub_mem hu hyz

/-- Every fiber `minusFiber V y` is a maximal clique of $\Gamma(Q_-, V)$. -/
theorem isMaximalClique_minusFiber (V : Submodule F E) (y : E) :
    Maximal (graphMinus V).IsClique (minusFiber V y) := by
  refine ⟨fun a ha b hb hab ↦ (graphMinus_adj V a b).mpr ⟨hab, ?_⟩, ?_⟩
  · have heq : a ^ 2 - b ^ 2 = (a ^ 2 - y ^ 2) - (b ^ 2 - y ^ 2) := by ring
    rw [heq]
    exact V.sub_mem (mem_minusFiber_iff.mp ha) (mem_minusFiber_iff.mp hb)
  · intro t ht hsub u hu
    by_cases huy : u = y
    · subst huy; exact self_mem_minusFiber V u
    · have hyt : y ∈ t := hsub (self_mem_minusFiber V y)
      exact mem_minusFiber_iff.mpr ((graphMinus_adj V u y).mp (ht hu hyt huy)).2

/-- Every maximal clique $M$ of $\Gamma(Q_-, V)$ equals `minusFiber V y` for some $y \in E$. -/
theorem exists_eq_minusFiber_of_isMaximalClique {V : Submodule F E} {M : Set E}
    (hM : Maximal (graphMinus V).IsClique M) :
    ∃ y : E, M = minusFiber V y := by
  by_cases hne : M.Nonempty
  · obtain ⟨y, hy⟩ := hne
    refine ⟨y, hM.eq_of_subset (isMaximalClique_minusFiber V y).prop fun u hu ↦ ?_⟩
    by_cases huy : u = y
    · subst huy; exact self_mem_minusFiber V u
    · exact mem_minusFiber_iff.mpr ((graphMinus_adj V u y).mp (hM.prop hu hy huy)).2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exfalso
    have h0 : (0 : E) ∈ M := hM.mem_of_prop_insert (by simp [hne])
    rw [hne] at h0
    exact h0

end MinusStructure

section MinusFiniteAndComponents

/-- For every proper $F$-subspace $V \neq \top$ of a finite field extension $E / F$ of odd
characteristic, the graph $\Gamma(Q_-, V)$ is disconnected. -/
theorem not_connected_graphMinus {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    (hchar : ringChar E ≠ 2) {V : Submodule F E} (hV : V ≠ ⊤) :
    ¬ (graphMinus V).Connected := by
  let _ : Fintype E := Fintype.ofFinite E
  intro hconn
  have hlt := two_mul_card_subspace_lt_card_of_ne_top hchar hV
  have hle : sqPreimageCard ((0 : E) ^ 2) V ≤ 2 * Fintype.card V :=
    sqPreimageCard_le_two_mul_card ((0 : E) ^ 2) V
  have hsupp_univ : ((graphMinus V).connectedComponentMk 0).supp = Set.univ := by
    ext x
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true,
      SimpleGraph.ConnectedComponent.eq]
    exact hconn x 0
  have hncard_eq : (minusFiber V 0).ncard = Fintype.card E := by
    rw [← connectedComponentMk_supp_graphMinus V 0, hsupp_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  rw [ncard_minusFiber_eq_sqPreimageCard] at hncard_eq
  omega

private def componentToQuotientMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    (V : Submodule F E) :
    (graphMinus V).ConnectedComponent → (E ⧸ V) :=
  SimpleGraph.ConnectedComponent.lift (fun y : E ↦ Submodule.Quotient.mk (y ^ 2)) fun x y p _ ↦ by
    rw [Submodule.Quotient.eq]
    exact mem_minusFiber_iff.mp ((graphMinus_reachable_iff V y x).mp p.reachable.symm)

private lemma componentToQuotientMap_injective {F E : Type*} [Field F] [Field E] [Algebra F E]
    (V : Submodule F E) :
    Function.Injective (componentToQuotientMap V) := by
  intro c₁ c₂
  refine c₁.ind fun x ↦ c₂.ind fun y hxy ↦ ?_
  change Submodule.Quotient.mk (p := V) (x ^ 2) = Submodule.Quotient.mk (p := V) (y ^ 2) at hxy
  rw [Submodule.Quotient.eq] at hxy
  rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm, graphMinus_reachable_iff,
    mem_minusFiber_iff]
  exact hxy

private lemma card_quotient_submodule_eq_div {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (V : Submodule F E) [Fintype (E ⧸ V)] :
    Fintype.card (E ⧸ V) = Fintype.card E / Fintype.card V := by
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup V.toAddSubgroup
  have hE : Nat.card E = Fintype.card E := Nat.card_eq_fintype_card
  have hV : Nat.card V.toAddSubgroup = Fintype.card V := Nat.card_eq_fintype_card (α := V)
  have hQ : Nat.card (E ⧸ V.toAddSubgroup) = Fintype.card (E ⧸ V) :=
    Nat.card_eq_fintype_card (α := E ⧸ V)
  rw [hE, hV, hQ] at hlag
  exact eq_comm.mp (Nat.div_eq_of_eq_mul_left Fintype.card_pos hlag)

/-- `Nat.card` form of the connected-component upper bound for $\Gamma(Q_-, V)$ without a `Fintype`
binder on `(graphMinus V).ConnectedComponent`. -/
theorem natCard_connectedComponent_graphMinus_le {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (V : Submodule F E) :
    Nat.card (graphMinus V).ConnectedComponent ≤ Fintype.card E / Fintype.card V := by
  classical
  let _ : Fintype (graphMinus V).ConnectedComponent :=
    Fintype.ofFinite (graphMinus V).ConnectedComponent
  let _ : Fintype (E ⧸ V) := Fintype.ofFinite (E ⧸ V)
  rw [Nat.card_eq_fintype_card, ← card_quotient_submodule_eq_div V]
  exact Fintype.card_le_of_injective (componentToQuotientMap V) (componentToQuotientMap_injective V)

/-- The number of connected components of $\Gamma(Q_-, V)$ is at most `#E / #V`. -/
theorem card_connectedComponent_graphMinus_le {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (V : Submodule F E) [Fintype (graphMinus V).ConnectedComponent] :
    Fintype.card (graphMinus V).ConnectedComponent ≤ Fintype.card E / Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_connectedComponent_graphMinus_le V

/-- `Nat.card` form of the exact connected-component count criterion for $\Gamma(Q_-, V)$ without a
`Fintype` binder on `(graphMinus V).ConnectedComponent`. -/
theorem natCard_connectedComponent_graphMinus_eq_div_iff {F E : Type*} [Field F] [Field E]
    [Fintype E] [Algebra F E] (V : Submodule F E) :
    Nat.card (graphMinus V).ConnectedComponent = Fintype.card E / Fintype.card V ↔
      ∀ c : E, ∃ y : E, y ^ 2 - c ∈ V := by
  classical
  let _ : Fintype (graphMinus V).ConnectedComponent :=
    Fintype.ofFinite (graphMinus V).ConnectedComponent
  let _ : Fintype (E ⧸ V) := Fintype.ofFinite (E ⧸ V)
  rw [Nat.card_eq_fintype_card, ← card_quotient_submodule_eq_div V]
  have hinj := componentToQuotientMap_injective V
  refine ⟨fun hcard c ↦ ?_, fun hsurj ↦ ?_⟩
  · have hbij : Function.Bijective (componentToQuotientMap V) :=
      (Fintype.bijective_iff_injective_and_card (componentToQuotientMap V)).mpr ⟨hinj, hcard⟩
    obtain ⟨comp, hcomp⟩ := hbij.2 (Submodule.Quotient.mk c)
    revert hcomp
    refine comp.ind fun y hy ↦ ⟨y, ?_⟩
    change Submodule.Quotient.mk (p := V) (y ^ 2) = Submodule.Quotient.mk (p := V) c at hy
    exact (Submodule.Quotient.eq V).mp hy
  · refine Fintype.card_of_bijective ⟨hinj, fun q ↦ ?_⟩
    refine Quotient.inductionOn' q fun c ↦ ?_
    obtain ⟨y, hy⟩ := hsurj c
    refine ⟨(graphMinus V).connectedComponentMk y, ?_⟩
    exact (Submodule.Quotient.eq V).mpr hy

/-- The number of connected components of $\Gamma(Q_-, V)$ equals `#E / #V` if and only if every
affine coset $c + V$ contains a square of $E$ (`∀ c : E, ∃ y : E, y ^ 2 - c ∈ V`). -/
theorem card_connectedComponent_graphMinus_eq_div_iff {F E : Type*} [Field F] [Field E]
    [Fintype E] [Algebra F E] (V : Submodule F E) [Fintype (graphMinus V).ConnectedComponent] :
    Fintype.card (graphMinus V).ConnectedComponent = Fintype.card E / Fintype.card V ↔
      ∀ c : E, ∃ y : E, y ^ 2 - c ∈ V := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_connectedComponent_graphMinus_eq_div_iff V

/-- `Nat.card` form of the connected-component count of $\Gamma(Q_-, V)$ when $\sqrt{\#E} < \#V$,
without a `Fintype` binder on `(graphMinus V).ConnectedComponent`. -/
theorem natCard_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card {F E : Type*} [Field F]
    [Field E] [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) {V : Submodule F E}
    (hcard : Real.sqrt (Fintype.card E) < (Fintype.card V : ℝ)) :
    Nat.card (graphMinus V).ConnectedComponent = Fintype.card E / Fintype.card V := by
  rw [natCard_connectedComponent_graphMinus_eq_div_iff]
  intro c
  obtain ⟨v, hvV, -, y, hy_eq⟩ := exists_ne_zero_isSquare_translate_of_sqrt_lt_card hchar hcard c
  refine ⟨y, ?_⟩
  have hsub : y ^ 2 - c = v := by linear_combination -hy_eq
  rwa [hsub]

/-- In odd characteristic, when $\sqrt{\#E} < \#V$, $\Gamma(Q_-, V)$ has `#E / #V` connected
components. -/
theorem card_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card {F E : Type*} [Field F]
    [Field E] [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) {V : Submodule F E}
    [Fintype (graphMinus V).ConnectedComponent]
    (hcard : Real.sqrt (Fintype.card E) < (Fintype.card V : ℝ)) :
    Fintype.card (graphMinus V).ConnectedComponent = Fintype.card E / Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card hchar hcard

end MinusFiniteAndComponents

/-! ### 4. Exact Clique-Number Formulas and Square-Root Deviation Bounds -/

section MainCliqueTheorems

/-- Unconditional exact formula for $\omega(Q_+, V)$ over any finite field extension $E / F$ of odd
characteristic: if `sqPreimageCard 0 V = 1`, then $\omega(Q_+, V) = 2$ when $-1$ is a square in $E$
and $1$ otherwise; otherwise $\omega(Q_+, V) = \mathrm{sqPreimageCard}\,0\,V$. -/
theorem cliqueNum_graphPlus_eq_general {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (hchar : ringChar E ≠ 2) (V : Submodule F E) :
    (graphPlus V).cliqueNum =
      by classical exact
        if sqPreimageCard 0 V = 1 then (if IsSquare (-1 : E) then 2 else 1)
        else sqPreimageCard 0 V := by
  classical
  split_ifs with hc1 hneg1
  · have hsq0 := (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mpr hc1
    rw [cliqueNum_graphPlus_of_squares_eq_zero_general hchar hsq0]
    simp [hneg1]
  · have hsq0 := (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mpr hc1
    rw [cliqueNum_graphPlus_of_squares_eq_zero_general hchar hsq0]
    simp [hneg1]
  · have hsq_ne : squaresInSubmodule V ≠ {0} :=
      mt (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mp hc1
    have hge3 : 3 ≤ sqPreimageCard 0 V := by
      rw [← ncard_plusCoreClique_eq_sqPreimageCard]
      exact three_le_ncard_plusCoreClique_of_squares_ne_zero hchar hsq_ne
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := (graphPlus V).exists_isNClique_cliqueNum
      by_cases hS3 : 3 ≤ S.card
      · have hncard3 : 3 ≤ (S : Set E).ncard := by rw [Set.ncard_coe_finset]; exact hS3
        have hsub : (S : Set E) ⊆ (sqPreimage 0 V : Set E) := by
          rw [coe_sqPreimage_zero_eq_plusCoreClique]
          exact (subset_plusCoreClique_of_isClique_three hchar hS.isClique hncard3).1
        rw [← hS.card_eq, sqPreimageCard_def]
        exact Finset.card_le_card (Finset.coe_subset.mp hsub)
      · rw [← hS.card_eq]
        omega
    · rw [sqPreimageCard_def]
      have hcl : (graphPlus V).IsClique (sqPreimage 0 V : Set E) := by
        rw [coe_sqPreimage_zero_eq_plusCoreClique]
        exact (isMaximalClique_plusCoreClique V).prop
      exact hcl.card_le_cliqueNum

/-- Exact formula for $\omega(Q_+, V)$ over a finite field extension $E / F$ of odd characteristic
for every nonzero $F$-subspace $V \neq \bot$:
`(graphPlus V).cliqueNum = if sqPreimageCard 0 V = 1 then 2 else sqPreimageCard 0 V`. -/
theorem cliqueNum_graphPlus_eq {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]
    (hchar : ringChar E ≠ 2) {V : Submodule F E} (hV_bot : V ≠ ⊥) :
    (graphPlus V).cliqueNum = if sqPreimageCard 0 V = 1 then 2 else sqPreimageCard 0 V := by
  split_ifs with hc1
  · exact cliqueNum_graphPlus_of_squares_eq_zero hchar hV_bot
      ((squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mpr hc1)
  · rw [cliqueNum_graphPlus_eq_general hchar V]
    simp [hc1]

/-- In an odd-degree extension $E / F$ of finite fields of odd characteristic, for every nonzero
$F$-subspace $V \neq \bot$, the clique number of $\Gamma(Q_+, V)$ equals `Fintype.card V`. -/
theorem cliqueNum_graphPlus_eq_card_of_odd {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (hchar : ringChar E ≠ 2) (hodd : Odd (Module.finrank F E))
    {V : Submodule F E} (hV_bot : V ≠ ⊥) :
    (graphPlus V).cliqueNum = Fintype.card V := by
  have hsq_eq := sqPreimageCard_zero_eq_card_of_odd hchar hodd V
  have hV_nontriv : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV_bot
  have hV_gt1 : 1 < Fintype.card V := Fintype.one_lt_card
  have hc_ne1 : Fintype.card V ≠ 1 := by omega
  rw [cliqueNum_graphPlus_eq_general hchar V, hsq_eq]
  simp [hc_ne1]

/-- For every $F$-subspace $V \subseteq E$ of a finite field $E$, the clique number of
$\Gamma(Q_-, V)$ equals $\max_{u \in E} N(u^2, V)$. -/
theorem cliqueNum_graphMinus_eq_sup {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]
    (V : Submodule F E) :
    (graphMinus V).cliqueNum =
      Finset.univ.sup' Finset.univ_nonempty (fun u : E ↦ sqPreimageCard (u ^ 2) V) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (graphMinus V).exists_isNClique_cliqueNum
    rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · rw [← hS.card_eq, Finset.card_empty]
      exact Nat.zero_le _
    · have hsub : S ⊆ sqPreimage (y ^ 2) V := by
        rw [← Finset.coe_subset, coe_sqPreimage_sq_eq_minusFiber]
        intro u hu
        by_cases huy : u = y
        · subst huy; exact self_mem_minusFiber V u
        · exact mem_minusFiber_iff.mpr ((graphMinus_adj V u y).mp (hS.isClique hu hy huy)).2
      calc
        (graphMinus V).cliqueNum = S.card := hS.card_eq.symm
        _ ≤ sqPreimageCard (y ^ 2) V := by
            rw [sqPreimageCard_def]
            exact Finset.card_le_card hsub
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun u : E ↦ sqPreimageCard (u ^ 2) V) :=
            Finset.le_sup' (fun u : E ↦ sqPreimageCard (u ^ 2) V) (Finset.mem_univ y)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
    rw [sqPreimageCard_def]
    have hcl : (graphMinus V).IsClique (sqPreimage (y ^ 2) V : Set E) := by
      rw [coe_sqPreimage_sq_eq_minusFiber]
      exact (isMaximalClique_minusFiber V y).prop
    exact hcl.card_le_cliqueNum

/-- In an odd-degree extension $E / F$ of finite fields of odd characteristic, for every
$F$-subspace $V \subseteq E$, $N(0, V) = \#V \le \omega(Q_-, V)$. -/
theorem card_le_cliqueNum_graphMinus_of_odd {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (hchar : ringChar E ≠ 2) (hodd : Odd (Module.finrank F E))
    (V : Submodule F E) :
    sqPreimageCard 0 V = Fintype.card V ∧ Fintype.card V ≤ (graphMinus V).cliqueNum := by
  have h0 : sqPreimageCard 0 V = Fintype.card V :=
    sqPreimageCard_zero_eq_card_of_odd hchar hodd V
  refine ⟨h0, ?_⟩
  rw [cliqueNum_graphMinus_eq_sup V, ← h0]
  have hle := Finset.le_sup' (fun u : E ↦ sqPreimageCard (u ^ 2) V) (Finset.mem_univ (0 : E))
  rwa [zero_pow two_ne_zero] at hle

/-- Uniform square-root deviation bound for $\Gamma(Q_+, V)$: over a finite field extension $E / F$
of odd characteristic, for every $F$-subspace $V \subseteq E$,
`|((graphPlus V).cliqueNum : ℝ) - (Fintype.card V : ℝ)| ≤ √(Fintype.card E)`. -/
theorem abs_cliqueNum_graphPlus_sub_card_le_sqrt {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (hchar : ringChar E ≠ 2) (V : Submodule F E) :
    |((graphPlus V).cliqueNum : ℝ) - (Fintype.card V : ℝ)| ≤ Real.sqrt (Fintype.card E) := by
  classical
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hcharF : ringChar F ≠ 2 := by rwa [Algebra.ringChar_eq F E]
  have hE_ge3 : (3 : ℝ) ≤ (Fintype.card E : ℝ) := by
    have hq_odd : Odd (Fintype.card F) :=
      Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hcharF)
    have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hq_ge3 : 3 ≤ Fintype.card F := by obtain ⟨m, hm⟩ := hq_odd; omega
    have hn_ne0 : Module.finrank F E ≠ 0 := (Module.finrank_pos (R := F) (M := E)).ne'
    have hE3 : 3 ≤ Fintype.card E := by
      rw [Module.card_eq_pow_finrank (K := F) (V := E)]
      exact hq_ge3.trans (Nat.le_self_pow hn_ne0 _)
    exact_mod_cast hE3
  have hV_pos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
  have hsqrt_gt1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card E) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]
    linarith
  rw [cliqueNum_graphPlus_eq_general hchar V]
  split_ifs with hc1 hneg1
  · have hV_le_sqrt : (Fintype.card V : ℝ) ≤ Real.sqrt (Fintype.card E) := by
      by_contra! hlt
      obtain ⟨v, hvV, hv0, hsq⟩ :=
        exists_ne_zero_isSquare_translate_of_sqrt_lt_card hchar hlt 0
      rw [zero_add] at hv0 hsq
      have hsq0 := (squaresInSubmodule_eq_singleton_zero_iff_sqPreimageCard_eq_one hchar V).mpr hc1
      have hmem : v ∈ squaresInSubmodule V := mem_squaresInSubmodule_iff.mpr ⟨hvV, hsq⟩
      rw [hsq0, Set.mem_singleton_iff] at hmem
      exact hv0 hmem
    rw [Nat.cast_ofNat, abs_le]
    constructor <;> linarith
  · have hbound := abs_sqPreimageCard_sub_card_le_sqrt hchar 0 V
    rwa [hc1] at hbound
  · exact abs_sqPreimageCard_sub_card_le_sqrt hchar 0 V

/-- Uniform square-root deviation bound for $\Gamma(Q_-, V)$: over a finite field extension $E / F$
of odd characteristic, for every $F$-subspace $V \subseteq E$,
`|((graphMinus V).cliqueNum : ℝ) - (Fintype.card V : ℝ)| ≤ √(Fintype.card E)`. -/
theorem abs_cliqueNum_graphMinus_sub_card_le_sqrt {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] (hchar : ringChar E ≠ 2) (V : Submodule F E) :
    |((graphMinus V).cliqueNum : ℝ) - (Fintype.card V : ℝ)| ≤ Real.sqrt (Fintype.card E) := by
  rw [cliqueNum_graphMinus_eq_sup V]
  obtain ⟨u, -, hu_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u : E ↦ sqPreimageCard (u ^ 2) V)
  rw [hu_eq]
  exact abs_sqPreimageCard_sub_card_le_sqrt hchar (u ^ 2) V

end MainCliqueTheorems

end QuadraticSubspaceGraph

end Papers.arxiv_2605_21866
