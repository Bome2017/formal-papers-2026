module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhouxiang Huang,
"Countable Compactness and Free Abelian Topological Groups", arXiv:2610.12131 (v1),
https://arxiv.org/abs/2610.12131. Original paper copyright (c) 2026 Zhouxiang Huang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Topology.Algebra.Group.FreeAbelianFiltration
public import PaperLib.Topology.Compactness.Metacompact

import PaperLib.Topology.Compactness.Pseudocompact
import Papers.arxiv_2610_12131.UltrafilterLimits

/-!
# Topological Free Abelian Bases and $A$- / $M$-Invariance of Countable Compactness

This module completes the formalization of Zhouxiang Huang, *Countable Compactness and Free Abelian
Topological Groups* (`arXiv:2610.12131v1`,
`countably_compact.tex`, lines 74--178 and 407--675), proving that
countable compactness is preserved under topological group isomorphisms of free abelian topological
groups ($A$-equivalence) and Markov free topological groups ($M$-equivalence) over Tychonoff
spaces, answering Open Problem 7.10.1 of Arhangel'skiĭ and Tkachenko.

1. **Topological free Abelian bases and algebraic coordinate homomorphisms**: a subset
   $K \subseteq G$ of an additive topological group $G$ is a *topological free Abelian basis*
   (`TopologicalSpace.IsTopologicalFreeAbelianBasis`) if the continuous homomorphism $A(K) \to G$
   induced by the inclusion $K \hookrightarrow G$ is a topological group isomorphism. We establish
   the homeomorphism characterization, canonical basis property of $\mathrm{of}(X) \subseteq A(X)$
   for completely regular $X$, invariance under topological group isomorphisms, and the algebraic
   coordinate homomorphisms $\lambda_c : G \to \mathbb{Z}$
   (`TopologicalSpace.IsTopologicalFreeAbelianBasis.coord`) together with their vanishing on
   $\langle B \rangle$ whenever $B \subseteq K$ and $c \notin B$.
2. **Transfer of countable compactness across compact topological free Abelian bases**: if $G$ is a
   Hausdorff topological abelian group with compact topological free Abelian bases $K, C \subseteq
   G$, subsets $X \subseteq K$ and $B \subseteq C$ generate the same algebraic subgroup
   $\langle X \rangle = \langle B \rangle$, and $X$ is countably compact, then $B$ is countably
   compact (`TopologicalSpace.isCountablyCompact_of_closure_eq_of_isTopologicalFreeAbelianBasis`),
   proved via bounded word-length subsequence extraction, $\omega^*$-limits, Baire partition
   stabilization of integer coordinate sums, and density of $\Gamma(x_{i_0}, X)$ in $\omega^*$.
3. **Stone--Čech extension of topological isomorphisms between pseudocompact spaces**: every
   topological isomorphism $h : A(Y) \simeq_{\mathrm{t}+} A(X)$ between free abelian topological
   groups over pseudocompact spaces lifts uniquely to a topological isomorphism
   $\tilde{h} : A(\beta Y) \simeq_{\mathrm{t}+} A(\beta X)$ intertwining the canonical maps from
   $A(Y)$ and $A(X)$ (`FreeAbelianTopologicalGroup.stoneCechLiftEquiv`,
   `FreeAbelianTopologicalGroup.existsUnique_stoneCech_equiv_comp_map`, and the Tychonoff subgroup
   identification form `FreeAbelianTopologicalGroup.exists_stoneCech_equiv_restrict_range`).
4. **$A$-invariance and $M$-invariance of countable compactness**: for Tychonoff spaces $X$ and $Y$,
   $A(X) \simeq_{\mathrm{t}+} A(Y)$ implies that $X$ is countably compact if and only if $Y$ is
   countably compact (`FreeAbelianTopologicalGroup.countablyCompactSpace_iff_of_equiv`,
   `TopologicalSpace.AbelianEquivalent.countablyCompactSpace_iff`), and consequently
   $F(X) \simeq_{\mathrm{t}*} F(Y)$ implies the same equivalence
   (`MarkovFreeTopologicalGroup.countablyCompactSpace_iff_of_equiv`,
   `TopologicalSpace.MarkovEquivalent.countablyCompactSpace_iff`,
   `TopologicalSpace.countablyCompactSpace_abelian_and_markov_invariant`).
5. **Non-compact intended-domain non-vacuity witness**: on $\Omega_0 = [0, \omega_1)$
   (`TopologicalSpace.FirstUncountableOrdinal`), a twisted topological group automorphism of
   $A(\Omega_0)$ lifts to $A(\beta\Omega_0)$ to exhibit distinct compact topological free Abelian
   bases $K \neq C$ and distinct non-compact countably compact subspaces $X' \subseteq K$ and
   $B \subseteq C$ with $\langle X' \rangle = \langle B \rangle$
   (`FreeAbelianTopologicalGroup.exists_noncompact_twisted_topologicalFreeAbelianBasis`).

## Main declarations

- `TopologicalSpace.IsTopologicalFreeAbelianBasis`,
  `TopologicalSpace.isTopologicalFreeAbelianBasis_iff_isHomeomorph`,
  `TopologicalSpace.IsTopologicalFreeAbelianBasis.equiv`,
  `TopologicalSpace.IsTopologicalFreeAbelianBasis.image_equiv`,
  `TopologicalSpace.IsTopologicalFreeAbelianBasis.coord`,
  `TopologicalSpace.IsTopologicalFreeAbelianBasis.coord_eq_zero_of_mem_closure`,
  `FreeAbelianTopologicalGroup.isTopologicalFreeAbelianBasis_range_of`: topological free Abelian
  bases and algebraic coordinate homomorphisms.
- `TopologicalSpace.isCountablyCompact_of_closure_eq_of_isTopologicalFreeAbelianBasis`: countable
  compactness transfer across compact topological free Abelian bases generating the same subgroup.
- `FreeAbelianTopologicalGroup.stoneCechMap`, `FreeAbelianTopologicalGroup.stoneCechLiftHom`,
  `FreeAbelianTopologicalGroup.stoneCechLiftEquiv`,
  `FreeAbelianTopologicalGroup.existsUnique_stoneCech_equiv_comp_map`,
  `FreeAbelianTopologicalGroup.stoneCechRangeEquiv`,
  `FreeAbelianTopologicalGroup.exists_stoneCech_equiv_restrict_range`: Stone--Čech lifting of
  homomorphisms and topological isomorphisms on pseudocompact spaces.
- `FreeAbelianTopologicalGroup.countablyCompactSpace_iff_of_equiv`,
  `MarkovFreeTopologicalGroup.countablyCompactSpace_iff_of_equiv`,
  `TopologicalSpace.AbelianEquivalent.countablyCompactSpace_iff`,
  `TopologicalSpace.MarkovEquivalent.countablyCompactSpace_iff`,
  `TopologicalSpace.countablyCompactSpace_abelian_and_markov_invariant`: $A$-invariance and
  $M$-invariance of countable compactness for Tychonoff spaces.
- `FreeAbelianTopologicalGroup.exists_noncompact_twisted_topologicalFreeAbelianBasis`: joint
  non-compact intended-domain witness on $\Omega_0 = [0, \omega_1)$.

## Source correspondence

- `countably_compact.tex` (`arXiv:2610.12131v1`):
  -  (lines 144--162) and compactness of $A_n(K)$ (lines 164--166): provided by
    `MarkovFreeTopologicalGroup.abelianizeCongr`,
    `TopologicalSpace.MarkovEquivalent.abelianEquivalent`,
    `FreeAbelianTopologicalGroup.isPseudocompact_iff_of_equiv`,
    `TopologicalSpace.AbelianEquivalent.isPseudocompact_iff`,
    `FreeAbelianTopologicalGroup.exists_subset_wordLengthBall_of_isPseudocompact`,
    `FreeAbelianTopologicalGroup.isEmbedding_map_stoneCechUnit`, and
    `FreeAbelianTopologicalGroup.isCompact_wordLengthBall` in
    `PaperLib.Topology.Algebra.Group.FreeAbelianFiltration`.
  -  (lines 168--178, 476--482, 550--555):
    `TopologicalSpace.IsTopologicalFreeAbelianBasis`,
    `TopologicalSpace.isTopologicalFreeAbelianBasis_iff_isHomeomorph`,
    `TopologicalSpace.IsTopologicalFreeAbelianBasis.equiv`,
    `TopologicalSpace.IsTopologicalFreeAbelianBasis.image_equiv`,
    `TopologicalSpace.IsTopologicalFreeAbelianBasis.coord`,
    `TopologicalSpace.IsTopologicalFreeAbelianBasis.coord_self`,
    `TopologicalSpace.IsTopologicalFreeAbelianBasis.coord_eq_zero_of_ne`,
    `TopologicalSpace.IsTopologicalFreeAbelianBasis.coord_eq_zero_of_mem_closure`,
    `FreeAbelianTopologicalGroup.isTopologicalFreeAbelianBasis_range_of`,
    `FreeAbelianTopologicalGroup.isTopologicalFreeAbelianBasis_image_range_of`.
  -  (lines 407--568):
    `TopologicalSpace.isCountablyCompact_of_closure_eq_of_isTopologicalFreeAbelianBasis`.
  -  (lines 570--629):
    `FreeAbelianTopologicalGroup.stoneCechLiftHom`,
    `FreeAbelianTopologicalGroup.stoneCechLiftEquiv`,
    `FreeAbelianTopologicalGroup.existsUnique_stoneCech_hom_comp_map`,
    `FreeAbelianTopologicalGroup.existsUnique_stoneCech_equiv_comp_map`,
    `FreeAbelianTopologicalGroup.stoneCechRangeEquiv`,
    `FreeAbelianTopologicalGroup.exists_stoneCech_equiv_restrict_range`.
  -  (lines 631--662):
    `FreeAbelianTopologicalGroup.countablyCompactSpace_iff_of_equiv`,
    `TopologicalSpace.AbelianEquivalent.countablyCompactSpace_iff`.
  -  (lines 663--673):
    `MarkovFreeTopologicalGroup.countablyCompactSpace_iff_of_equiv`,
    `TopologicalSpace.MarkovEquivalent.countablyCompactSpace_iff`.
  -  (lines 114--124):
    `TopologicalSpace.countablyCompactSpace_abelian_and_markov_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology

universe u v

/-! ### 1. Topological free Abelian bases and coordinate homomorphisms -/

namespace TopologicalSpace

section TopologicalFreeAbelianBasis

variable {G : Type u} [AddCommGroup G] [TopologicalSpace G]

/-- A subset $K$ of an additive group $G$ equipped with a topology is a *topological free Abelian
basis* of $G$ if there exists a topological group isomorphism `FreeAbelianTopologicalGroup ↥K ≃ₜ+ G`
sending each canonical generator `of k` to `(k : G)`. -/
def IsTopologicalFreeAbelianBasis (K : Set G) : Prop :=
  ∃ e : FreeAbelianTopologicalGroup ↥K ≃ₜ+ G,
    ∀ k : ↥K, e (FreeAbelianTopologicalGroup.of k) = (k : G)

/-- Definitional unfolding of `IsTopologicalFreeAbelianBasis`. -/
theorem isTopologicalFreeAbelianBasis_def (K : Set G) :
    IsTopologicalFreeAbelianBasis K =
      (∃ e : FreeAbelianTopologicalGroup ↥K ≃ₜ+ G,
        ∀ k : ↥K, e (FreeAbelianTopologicalGroup.of k) = (k : G)) := rfl

/-- The canonical topological group isomorphism `FreeAbelianTopologicalGroup ↥K ≃ₜ+ G` associated to
a topological free Abelian basis `K ⊆ G`. -/
noncomputable def IsTopologicalFreeAbelianBasis.equiv {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) : FreeAbelianTopologicalGroup ↥K ≃ₜ+ G :=
  hK.choose

@[simp, grind =]
theorem IsTopologicalFreeAbelianBasis.equiv_of {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (k : ↥K) :
    hK.equiv (FreeAbelianTopologicalGroup.of k) = (k : G) :=
  hK.choose_spec k

@[simp, grind =]
theorem IsTopologicalFreeAbelianBasis.equiv_symm_coe {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (k : ↥K) :
    hK.equiv.symm (k : G) = FreeAbelianTopologicalGroup.of k :=
  hK.equiv.injective (by simp)

/-- Every topological free Abelian basis `K ⊆ G` algebraically generates `G`. -/
theorem IsTopologicalFreeAbelianBasis.closure_eq_top {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) : AddSubgroup.closure K = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have hmem : hK.equiv.symm g ∈
      AddSubgroup.closure (Set.range (FreeAbelianTopologicalGroup.of : ↥K → _)) := by
    rw [FreeAbelianTopologicalGroup.closure_range_of]; trivial
  have himg := AddSubgroup.mem_map_of_mem hK.equiv.toAddMonoidHom hmem
  rw [AddMonoidHom.map_closure] at himg
  have hsub : (hK.equiv.toAddMonoidHom : FreeAbelianTopologicalGroup ↥K → G) ''
      Set.range FreeAbelianTopologicalGroup.of ⊆ K := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change hK.equiv (FreeAbelianTopologicalGroup.of k) ∈ K
    rw [hK.equiv_of]; exact k.2
  have hg : hK.equiv (hK.equiv.symm g) ∈ AddSubgroup.closure K :=
    AddSubgroup.closure_mono hsub himg
  simpa using hg

/-- Topological group isomorphisms transport topological free Abelian bases to topological free
Abelian bases. -/
theorem IsTopologicalFreeAbelianBasis.image_equiv {H : Type v} [AddCommGroup H]
    [TopologicalSpace H] {K : Set G} (hK : IsTopologicalFreeAbelianBasis K) (e : G ≃ₜ+ H) :
    IsTopologicalFreeAbelianBasis (e '' K) := by
  let eSub : ↥K ≃ₜ ↥(e '' K) := e.toHomeomorph.image K
  refine ⟨((FreeAbelianTopologicalGroup.congr eSub.symm).trans hK.equiv).trans e, fun y ↦ ?_⟩
  rcases y with ⟨_, k, hk, rfl⟩
  have hsymm : eSub.symm ⟨e k, k, hk, rfl⟩ = ⟨k, hk⟩ :=
    eSub.injective (by rw [eSub.apply_symm_apply]; rfl)
  simp [ContinuousAddEquiv.trans_apply, hsymm]

/-- For a topological free Abelian basis `K ⊆ G` and a basis element `c : ↥K`, `hK.coord c` is the
algebraic coordinate homomorphism $G \to \mathbb{Z}$ taking the value $1$ at $c$ and $0$ on
$K \setminus \{c\}$. -/
noncomputable def IsTopologicalFreeAbelianBasis.coord {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (c : ↥K) : G →+ ℤ :=
  (FreeAbelianGroup.coeff c).comp
    (FreeAbelianTopologicalGroup.toFreeAbelianGroup.toAddMonoidHom.comp
      hK.equiv.symm.toAddMonoidHom)

/-- Definitional unfolding of `IsTopologicalFreeAbelianBasis.coord`. -/
theorem IsTopologicalFreeAbelianBasis.coord_def {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (c : ↥K) :
    hK.coord c =
      (FreeAbelianGroup.coeff c).comp
        (FreeAbelianTopologicalGroup.toFreeAbelianGroup.toAddMonoidHom.comp
          hK.equiv.symm.toAddMonoidHom) := rfl

/-- The coordinate homomorphism `hK.coord c` evaluates to `1` at the basis element `c` itself. -/
@[simp, grind =]
theorem IsTopologicalFreeAbelianBasis.coord_self {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (c : ↥K) :
    hK.coord c (c : G) = 1 := by
  change FreeAbelianGroup.coeff c
    (FreeAbelianTopologicalGroup.toFreeAbelianGroup (hK.equiv.symm (c : G))) = 1
  rw [hK.equiv_symm_coe, FreeAbelianTopologicalGroup.toFreeAbelianGroup_of,
    FreeAbelianGroup.coeff_of_self]

/-- The coordinate homomorphism `hK.coord c` vanishes at every basis element `d : ↥K` distinct from
`c`. -/
theorem IsTopologicalFreeAbelianBasis.coord_eq_zero_of_ne {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) {c d : ↥K} (h : d ≠ c) :
    hK.coord c (d : G) = 0 := by
  change FreeAbelianGroup.coeff c
    (FreeAbelianTopologicalGroup.toFreeAbelianGroup (hK.equiv.symm (d : G))) = 0
  rw [hK.equiv_symm_coe, FreeAbelianTopologicalGroup.toFreeAbelianGroup_of,
    FreeAbelianGroup.coeff_of_of_ne (Ne.symm h)]

/-- Ambient-element form of `IsTopologicalFreeAbelianBasis.coord_eq_zero_of_ne` for `g ∈ K` with
`g ≠ c`. -/
theorem IsTopologicalFreeAbelianBasis.coord_eq_zero_of_mem_of_ne {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) {c : ↥K} {g : G} (hg : g ∈ K) (hne : g ≠ (c : G)) :
    hK.coord c g = 0 :=
  hK.coord_eq_zero_of_ne (d := ⟨g, hg⟩) fun h ↦ hne (congrArg Subtype.val h)

/-- If $B \subseteq K$ and $c \in K \setminus B$, then the coordinate homomorphism `hK.coord c`
vanishes identically on the algebraic subgroup $\langle B \rangle$ generated by $B$. -/
theorem IsTopologicalFreeAbelianBasis.coord_eq_zero_of_mem_closure {K B : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (hBK : B ⊆ K) {c : ↥K} (hcB : (c : G) ∉ B) {x : G}
    (hx : x ∈ AddSubgroup.closure B) : hK.coord c x = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem d hd => exact hK.coord_eq_zero_of_mem_of_ne (hBK hd) fun heq ↦ hcB (heq ▸ hd)
  | zero => exact map_zero (hK.coord c)
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | neg _ _ ih => rw [map_neg, ih, neg_zero]

section IsTopologicalAddGroup

variable [IsTopologicalAddGroup G]

/-- In a topological abelian group $G$, `K ⊆ G` is a topological free Abelian basis if and only if
the canonical continuous homomorphism
`FreeAbelianTopologicalGroup.lift ⟨Subtype.val, continuous_subtype_val⟩` is a homeomorphism. -/
@[simp, grind =]
theorem isTopologicalFreeAbelianBasis_iff_isHomeomorph {K : Set G} :
    IsTopologicalFreeAbelianBasis K ↔
      IsHomeomorph
        (FreeAbelianTopologicalGroup.lift ⟨(Subtype.val : ↥K → G), continuous_subtype_val⟩) := by
  let φ : FreeAbelianTopologicalGroup ↥K →ₜ+ G :=
    FreeAbelianTopologicalGroup.lift ⟨(Subtype.val : ↥K → G), continuous_subtype_val⟩
  constructor
  · rintro ⟨e, he⟩
    have hEq : ContinuousAddMonoidHom.toContinuousAddMonoidHom e = φ :=
      FreeAbelianTopologicalGroup.lift_unique _ _ he
    rw [show (φ : FreeAbelianTopologicalGroup ↥K → G) = e from
      funext fun w ↦ (DFunLike.congr_fun hEq w).symm]
    exact e.toHomeomorph.isHomeomorph
  · intro h
    refine ⟨ContinuousAddEquiv.mk' h.homeomorph φ.map_add, fun k ↦ ?_⟩
    exact FreeAbelianTopologicalGroup.lift_of _ k

/-- As a continuous additive homomorphism, `hK.equiv` coincides with
`FreeAbelianTopologicalGroup.lift ⟨Subtype.val, continuous_subtype_val⟩`. -/
theorem IsTopologicalFreeAbelianBasis.equiv_eq_lift {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) :
    ContinuousAddMonoidHom.toContinuousAddMonoidHom hK.equiv =
      FreeAbelianTopologicalGroup.lift ⟨(Subtype.val : ↥K → G), continuous_subtype_val⟩ :=
  FreeAbelianTopologicalGroup.lift_unique _ _ hK.equiv_of

/-- Pointwise evaluation of `hK.equiv` via `FreeAbelianTopologicalGroup.lift`. -/
theorem IsTopologicalFreeAbelianBasis.equiv_apply_eq_lift {K : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (w : FreeAbelianTopologicalGroup ↥K) :
    hK.equiv w =
      FreeAbelianTopologicalGroup.lift ⟨(Subtype.val : ↥K → G), continuous_subtype_val⟩ w :=
  DFunLike.congr_fun hK.equiv_eq_lift w

end IsTopologicalAddGroup

end TopologicalFreeAbelianBasis

end TopologicalSpace

namespace FreeAbelianTopologicalGroup

/-- For every completely regular space $X$, the canonical image
`Set.range (of : X → FreeAbelianTopologicalGroup X)` is a topological free Abelian basis of
`FreeAbelianTopologicalGroup X`. -/
theorem isTopologicalFreeAbelianBasis_range_of {X : Type u} [TopologicalSpace X]
    [CompletelyRegularSpace X] :
    TopologicalSpace.IsTopologicalFreeAbelianBasis
      (Set.range (of : X → FreeAbelianTopologicalGroup X)) := by
  let eX : X ≃ₜ ↥(Set.range (of : X → FreeAbelianTopologicalGroup X)) :=
    (isEmbedding_of (X := X)).toHomeomorph
  refine ⟨congr eX.symm, fun k ↦ ?_⟩
  rcases k with ⟨_, x, rfl⟩
  have hsymm : eX.symm ⟨of x, x, rfl⟩ = x := eX.injective (by rw [eX.apply_symm_apply]; rfl)
  simp [hsymm]

/-- The image of `Set.range of` under any topological group isomorphism out of
`FreeAbelianTopologicalGroup X` (with $X$ completely regular) is a topological free Abelian
basis. -/
theorem isTopologicalFreeAbelianBasis_image_range_of {X : Type u} {G : Type v}
    [TopologicalSpace X] [CompletelyRegularSpace X] [AddCommGroup G] [TopologicalSpace G]
    (e : FreeAbelianTopologicalGroup X ≃ₜ+ G) :
    TopologicalSpace.IsTopologicalFreeAbelianBasis
      (e '' Set.range (of : X → FreeAbelianTopologicalGroup X)) :=
  (isTopologicalFreeAbelianBasis_range_of (X := X)).image_equiv e

end FreeAbelianTopologicalGroup

/-! ### 2. Countable compactness transfer across compact topological free Abelian bases -/

namespace TopologicalSpace

section CompactBasisTransfer

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ S := by
  let step : {k : ℕ // k ∈ S} → {k : ℕ // k ∈ S} := fun prev ↦
    let hne := (hS.sdiff (Set.finite_Iic prev.1)).nonempty
    ⟨hne.some, hne.some_mem.1⟩
  let seq : ℕ → {k : ℕ // k ∈ S} := Nat.rec ⟨hS.nonempty.some, hS.nonempty.some_mem⟩
    fun _ prev ↦ step prev
  refine ⟨fun n ↦ (seq n).1, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ (seq n).2⟩
  exact not_le.mp ((hS.sdiff (Set.finite_Iic (seq n).1)).nonempty.some_mem).2

private lemma sigma_fin_fun_eq {N r₁ r₀ : ℕ} {hr₁ : r₁ < N + 1} {hr₀ : r₀ < N + 1}
    {α : Type*} {f₁ : Fin r₁ → α} {f₀ : Fin r₀ → α}
    (h : (⟨⟨r₁, hr₁⟩, f₁⟩ : Σ r : Fin (N + 1), (Fin r.1 → α)) = ⟨⟨r₀, hr₀⟩, f₀⟩) :
    ∃ hr : r₁ = r₀, ∀ i : Fin r₀, f₁ (Fin.cast hr.symm i) = f₀ i := by
  have hr : r₁ = r₀ := congrArg (fun s ↦ s.1.1) h
  subst hr
  have hf : f₁ = f₀ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact ⟨rfl, fun i ↦ congrFun hf i⟩

variable {G : Type u} [AddCommGroup G] [TopologicalSpace G]

private lemma reduced_repr_of_basis {K X : Set G} (hK : IsTopologicalFreeAbelianBasis K)
    (hXK : X ⊆ K) {g : G} (hgX : g ∈ AddSubgroup.closure X) {N : ℕ}
    (hlen : FreeAbelianTopologicalGroup.wordLength (hK.equiv.symm g) ≤ N) :
    ∃ (r : ℕ) (q : Fin r → ℤ) (x : Fin r → ↥K),
      r ≤ N ∧ (∀ i, q i ≠ 0) ∧ (∀ i, (q i).natAbs ≤ N) ∧ (∀ i, (x i : G) ∈ X) ∧
        g = ∑ i : Fin r, q i • (x i : G) := by
  classical
  let w : FreeAbelianTopologicalGroup ↥K := hK.equiv.symm g
  let a : FreeAbelianGroup ↥K := FreeAbelianTopologicalGroup.toFreeAbelianGroup w
  let S : Finset ↥K := a.support
  let r : ℕ := Fintype.card ↥S
  let e : Fin r ≃ ↥S := (Fintype.equivFin ↥S).symm
  have hr : r ≤ N := (Fintype.card_coe S).trans_le <|
    (FreeAbelianTopologicalGroup.card_support_le_wordLength w).trans hlen
  let x : Fin r → ↥K := fun i ↦ (e i).1
  let q : Fin r → ℤ := fun i ↦ FreeAbelianGroup.coeff (x i) a
  refine ⟨r, q, x, hr, fun i ↦ (FreeAbelianGroup.mem_support_iff (x i) a).mp (e i).2,
    fun i ↦ (FreeAbelianTopologicalGroup.natAbs_coeff_le_wordLength (x i) w).trans hlen, ?_, ?_⟩
  · intro i
    by_contra hxnot
    exact (FreeAbelianGroup.mem_support_iff (x i) a).mp (e i).2
      (hK.coord_eq_zero_of_mem_closure hXK hxnot hgX)
  · have ha_sum : a = ∑ i : Fin r, q i • FreeAbelianGroup.of (x i) := by
      conv_lhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of a, ← Finset.sum_attach S]
      exact (Equiv.sum_comp e fun s : ↥S ↦
        FreeAbelianGroup.coeff s.1 a • FreeAbelianGroup.of s.1).symm
    have hw_sum : w = ∑ i : Fin r, q i • FreeAbelianTopologicalGroup.of (x i) := by
      have hsymm := congrArg FreeAbelianTopologicalGroup.toFreeAbelianGroup.symm ha_sum
      rw [show FreeAbelianTopologicalGroup.toFreeAbelianGroup.symm a = w from
        FreeAbelianTopologicalGroup.toFreeAbelianGroup.symm_apply_apply w] at hsymm
      simpa only [map_sum, map_zsmul, FreeAbelianTopologicalGroup.toFreeAbelianGroup_symm_of]
        using hsymm
    calc g = hK.equiv w := (hK.equiv.apply_symm_apply g).symm
      _ = ∑ i : Fin r, q i • (x i : G) := by
        rw [hw_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, hK.equiv_of]

section T2

variable [T2Space G]

private lemma exists_subseq_sum_of_compact_basis {K X P : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (hK_comp : IsCompact K) (hXK : X ⊆ K)
    (hP_comp : IsCompact P) {u : ℕ → G} (huP : ∀ n, u n ∈ P)
    (huX : ∀ n, u n ∈ AddSubgroup.closure X) :
    ∃ (φ : ℕ → ℕ) (r : ℕ) (q : Fin r → ℤ) (x : Fin r → ℕ → ↥K),
      StrictMono φ ∧ (∀ i, q i ≠ 0) ∧ (∀ i n, (x i n : G) ∈ X) ∧
        ∀ n, u (φ n) = ∑ i : Fin r, q i • (x i n : G) := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨N, hN⟩ := FreeAbelianTopologicalGroup.exists_subset_wordLengthBall_of_isCompact
    (hP_comp.image hK.equiv.symm.continuous)
  have hlen : ∀ n, FreeAbelianTopologicalGroup.wordLength (hK.equiv.symm (u n)) ≤ N := fun n ↦
    FreeAbelianTopologicalGroup.mem_wordLengthBall_iff.mp (hN ⟨u n, huP n, rfl⟩)
  choose r q x hr hq_ne hq_abs hx_mem hu_eq using
    fun n ↦ reduced_repr_of_basis hK hXK (huX n) (hlen n)
  let Code := Σ m : Fin (N + 1), (Fin m.1 → ↥(Set.Icc (-(N : ℤ)) (N : ℤ)))
  have hIcc : ∀ (n : ℕ) (i : Fin (r n)), q n i ∈ Set.Icc (-(N : ℤ)) (N : ℤ) := fun n i ↦ by
    have habs := hq_abs n i; exact ⟨by omega, by omega⟩
  let code : ℕ → Code := fun n ↦
    ⟨⟨r n, Nat.lt_succ_of_le (hr n)⟩, fun i ↦ ⟨q n i, hIcc n i⟩⟩
  obtain ⟨⟨⟨r₀, hr₀⟩, q₀⟩, hfib⟩ := Finite.exists_infinite_fiber code
  obtain ⟨φ, hφ_mono, hφ_mem⟩ :=
    exists_strictMono_mem_of_infinite (Set.infinite_coe_iff.mp hfib)
  choose hr_eq hq_eq using fun n ↦ sigma_fin_fun_eq (hφ_mem n)
  let q' : Fin r₀ → ℤ := fun i ↦ (q₀ i).1
  let x' : Fin r₀ → ℕ → ↥K := fun i n ↦ x (φ n) (Fin.cast (hr_eq n).symm i)
  refine ⟨φ, r₀, q', x', hφ_mono, fun i ↦ ?_, fun i n ↦ hx_mem (φ n) _, fun n ↦ ?_⟩
  · have h0 : q (φ 0) (Fin.cast (hr_eq 0).symm i) = q' i := congrArg Subtype.val (hq_eq 0 i)
    rw [← h0]; exact hq_ne (φ 0) _
  · rw [hu_eq (φ n)]
    refine (Equiv.sum_comp (Fin.castOrderIso (hr_eq n).symm).toEquiv
      (fun j ↦ q (φ n) j • (x (φ n) j : G))).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hqi : q (φ n) (Fin.cast (hr_eq n).symm i) = q' i := congrArg Subtype.val (hq_eq n i)
    change q (φ n) (Fin.cast (hr_eq n).symm i) • (x' i n : G) = q' i • (x' i n : G)
    rw [hqi]

private lemma exists_common_subseq_sum_of_compact_basis {C B P : Set G}
    (hC : IsTopologicalFreeAbelianBasis C) (hC_comp : IsCompact C) (hBC : B ⊆ C)
    (hP_comp : IsCompact P) :
    ∀ {r : ℕ} {u : Fin r → ℕ → G},
      (∀ i n, u i n ∈ P) → (∀ i n, u i n ∈ AddSubgroup.closure B) →
      ∃ (ψ : ℕ → ℕ) (m : Fin r → ℕ) (s : ∀ i, Fin (m i) → ℤ) (c : ∀ i, Fin (m i) → ℕ → ↥C),
        StrictMono ψ ∧ (∀ i j, s i j ≠ 0) ∧ (∀ i j n, (c i j n : G) ∈ B) ∧
          ∀ i n, u i (ψ n) = ∑ j : Fin (m i), s i j • (c i j n : G)
  | 0, _, _, _ =>
    ⟨id, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, strictMono_id,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | r + 1, u, huP, huB => by
    obtain ⟨ψ₁, m₁, s₁, c₁, hψ₁, hs₁_ne, hc₁_B, hu₁_eq⟩ :=
      exists_common_subseq_sum_of_compact_basis hC hC_comp hBC hP_comp
        (u := fun i : Fin r ↦ u i.succ)
        (fun i n ↦ huP i.succ n) (fun i n ↦ huB i.succ n)
    obtain ⟨ψ₂, m₀, s₀, c₀, hψ₂, hs₀_ne, hc₀_B, hu₀_eq⟩ :=
      exists_subseq_sum_of_compact_basis hC hC_comp hBC hP_comp
        (u := fun n ↦ u 0 (ψ₁ n)) (fun n ↦ huP 0 (ψ₁ n)) (fun n ↦ huB 0 (ψ₁ n))
    exact ⟨ψ₁ ∘ ψ₂, Fin.cases m₀ m₁, Fin.cases s₀ s₁,
      Fin.cases c₀ (fun i j n ↦ c₁ i j (ψ₂ n)), hψ₁.comp hψ₂, Fin.cases hs₀_ne hs₁_ne,
      Fin.cases hc₀_B (fun i j n ↦ hc₁_B i j (ψ₂ n)),
      Fin.cases (fun n ↦ hu₀_eq n) (fun i n ↦ hu₁_eq i (ψ₂ n))⟩

section TopologicalAddGroup

variable [IsTopologicalAddGroup G]

/-- Let $G$ be a Hausdorff topological abelian group, and let $K, C \subseteq G$ be compact
topological free Abelian bases of $G$. If $X \subseteq K$ and $B \subseteq C$ generate the same
algebraic subgroup $\langle X \rangle = \langle B \rangle$ of $G$ and $X$ is countably compact, then
$B$ is countably compact. -/
theorem isCountablyCompact_of_closure_eq_of_isTopologicalFreeAbelianBasis {K C X B : Set G}
    (hK : IsTopologicalFreeAbelianBasis K) (hC : IsTopologicalFreeAbelianBasis C)
    (hK_comp : IsCompact K) (hC_comp : IsCompact C) (hXK : X ⊆ K) (hBC : B ⊆ C)
    (hgen : AddSubgroup.closure X = AddSubgroup.closure B) (hX : IsCountablyCompact X) :
    IsCountablyCompact B := by
  classical
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC_comp
  refine isCountablyCompact_iff_infinite_subset_has_accPt.mpr fun D hDB hD_inf ↦ ?_
  let emb : ℕ ↪ ↥D := Set.Infinite.natEmbedding D hD_inf
  let b₀ : ℕ → G := fun n ↦ (emb n).1
  have hb₀_inj : Injective b₀ := Subtype.val_injective.comp emb.injective
  have hb₀_D : ∀ n, b₀ n ∈ D := fun n ↦ (emb n).2
  have hb₀_C : ∀ n, b₀ n ∈ C := fun n ↦ hBC (hDB (hb₀_D n))
  have hb₀_clX : ∀ n, b₀ n ∈ AddSubgroup.closure X := fun n ↦
    hgen ▸ AddSubgroup.subset_closure (hDB (hb₀_D n))
  obtain ⟨φ₁, r, q, x₁, hφ₁, -, hx₁_X, hb₀_sum⟩ :=
    exists_subseq_sum_of_compact_basis hK hK_comp hXK hC_comp hb₀_C hb₀_clX
  have hx₁_K : ∀ i n, (x₁ i n : G) ∈ K := fun i n ↦ hXK (hx₁_X i n)
  have hx₁_clB : ∀ i n, (x₁ i n : G) ∈ AddSubgroup.closure B := fun i n ↦
    hgen.symm ▸ AddSubgroup.subset_closure (hx₁_X i n)
  obtain ⟨φ₂, m, s, c, hφ₂, -, -, hx₁_sum⟩ :=
    exists_common_subseq_sum_of_compact_basis hC hC_comp hBC hK_comp hx₁_K hx₁_clB
  let b : ℕ → ↥C := fun n ↦ ⟨b₀ (φ₁ (φ₂ n)), hb₀_C (φ₁ (φ₂ n))⟩
  let x : Fin r → ℕ → ↥K := fun i n ↦ x₁ i (φ₂ n)
  have hb_inj : Injective b := fun n₁ n₂ h ↦
    (hφ₁.comp hφ₂).injective (hb₀_inj (congrArg (Subtype.val : ↥C → G) h))
  have hb_D : ∀ n, (b n : G) ∈ D := fun n ↦ hb₀_D (φ₁ (φ₂ n))
  have hx_X : ∀ i n, (x i n : G) ∈ X := fun i n ↦ hx₁_X i (φ₂ n)
  have hb_eq : ∀ n, (b n : G) = ∑ i : Fin r, q i • (x i n : G) := fun n ↦ hb₀_sum (φ₂ n)
  let bp : ↥omegaStar → ↥C := omegaStarLim b
  let xp : Fin r → ↥omegaStar → ↥K := fun i ↦ omegaStarLim (x i)
  let cp : ∀ i : Fin r, Fin (m i) → ↥omegaStar → ↥C := fun i j ↦ omegaStarLim (c i j)
  have hlim_b : ∀ p : ↥omegaStar, (bp p : G) = ∑ i : Fin r, q i • (xp i p : G) :=
    coe_omegaStarLim_eq_sum_zsmul hC_comp hK_comp hb_eq
  have hlim_x : ∀ (i : Fin r) (p : ↥omegaStar),
      (xp i p : G) = ∑ j : Fin (m i), s i j • (cp i j p : G) :=
    fun i ↦ coe_omegaStarLim_eq_sum_zsmul hK_comp hC_comp (hx₁_sum i)
  let a : Fin r → ↥omegaStar → ℤ := fun i p ↦ hC.coord (bp p) (xp i p : G)
  have ha_eq : ∀ (i : Fin r) (p : ↥omegaStar),
      a i p = ∑ j : Fin (m i), if cp i j p = bp p then s i j else 0 := fun i p ↦ by
    change hC.coord (bp p) (xp i p : G) = _
    rw [hlim_x i p, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, smul_eq_mul]
    split_ifs with hcp
    · rw [hcp, hC.coord_self, mul_one]
    · rw [hC.coord_eq_zero_of_ne hcp, mul_zero]
  have hdiag : ∀ p : ↥omegaStar, ∑ i : Fin r, q i * a i p = 1 := fun p ↦ by
    have h1 : hC.coord (bp p) (bp p : G) = 1 := hC.coord_self (bp p)
    rw [hlim_b p, map_sum] at h1
    simpa only [map_zsmul, smul_eq_mul] using h1
  let J := Σ i : Fin r, Fin (m i)
  let E : J → Set ↥omegaStar := fun idx ↦ {p : ↥omegaStar | cp idx.1 idx.2 p = bp p}
  obtain ⟨I, U, hUo, ⟨p₀, hp₀U⟩, hU_sub⟩ :=
    exists_isOpen_nonempty_subset_bairePartitionPiece (E := E) fun _ ↦ isClosed_omegaStarLim_eq
  have ha_const : ∀ (i : Fin r) {p : ↥omegaStar}, p ∈ U →
      a i p = ∑ j : Fin (m i), if (⟨i, j⟩ : J) ∈ I then s i j else 0 := fun i {p} hp ↦ by
    rw [ha_eq i p]
    exact Finset.sum_congr rfl fun j _ ↦
      if_congr (mem_bairePartitionPiece_iff.mp (hU_sub hp) ⟨i, j⟩) rfl rfl
  have hex_i₀ : ∃ i₀ : Fin r,
      (∑ j : Fin (m i₀), if (⟨i₀, j⟩ : J) ∈ I then s i₀ j else 0) ≠ 0 := by
    by_contra! hall
    have h0 : ∑ i : Fin r, q i * a i p₀ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [ha_const i hp₀U, hall i, mul_zero]
    exact one_ne_zero ((hdiag p₀).symm.trans h0)
  obtain ⟨i₀, hi₀_ne⟩ := hex_i₀
  obtain ⟨p, hpU, hxp_X⟩ :=
    exists_mem_coe_omegaStarLim_mem_of_isCountablyCompact hK_comp hXK hX (hx_X i₀) hUo ⟨p₀, hp₀U⟩
  have ha_ne : a i₀ p ≠ 0 := by rwa [ha_const i₀ hpU]
  have hxp_clB : (xp i₀ p : G) ∈ AddSubgroup.closure B :=
    hgen.symm ▸ AddSubgroup.subset_closure hxp_X
  have hbp_B : (bp p : G) ∈ B := by
    by_contra hnotB
    exact ha_ne (hC.coord_eq_zero_of_mem_closure hBC hnotB hxp_clB)
  exact ⟨(bp p : G), hbp_B, accPt_coe_omegaStarLim_of_injective hC_comp hb_inj hb_D p⟩

end TopologicalAddGroup

end T2

end CompactBasisTransfer

end TopologicalSpace

/-! ### 3. Stone--Čech lifting of homomorphisms and isomorphisms on pseudocompact spaces -/

namespace FreeAbelianTopologicalGroup

section StoneCechLift

/-- Canonical continuous homomorphism `A(X) →ₜ+ A(βX)` induced by `stoneCechUnit`. -/
def stoneCechMap (X : Type u) [TopologicalSpace X] :
    FreeAbelianTopologicalGroup X →ₜ+ FreeAbelianTopologicalGroup (StoneCech X) :=
  map ⟨(stoneCechUnit : X → StoneCech X), continuous_stoneCechUnit⟩

/-- Definitional unfolding of `stoneCechMap`. -/
theorem stoneCechMap_def (X : Type u) [TopologicalSpace X] :
    stoneCechMap X = map ⟨(stoneCechUnit : X → StoneCech X), continuous_stoneCechUnit⟩ := rfl

@[simp, grind =]
theorem stoneCechMap_of {X : Type u} [TopologicalSpace X] (x : X) :
    stoneCechMap X (of x) = of (stoneCechUnit x) :=
  map_of _ x

/-- Uniqueness of continuous homomorphisms `A(βY) →ₜ+ A(βX)` extending a given homomorphism on
`Set.range stoneCechUnit`. -/
theorem stoneCech_hom_ext {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {ψ₁ ψ₂ :
      FreeAbelianTopologicalGroup (StoneCech Y) →ₜ+ FreeAbelianTopologicalGroup (StoneCech X)}
    (h : ψ₁.comp (stoneCechMap Y) = ψ₂.comp (stoneCechMap Y)) : ψ₁ = ψ₂ := by
  have heq : (ψ₁ ∘ of : StoneCech Y → _) = ψ₂ ∘ of :=
    Continuous.ext_on denseRange_stoneCechUnit (ψ₁.continuous.comp continuous_of)
      (ψ₂.continuous.comp continuous_of) fun _ ⟨y, hy⟩ ↦ by
        subst hy; simpa using DFunLike.congr_fun h (of y)
  exact hom_ext fun z ↦ congrFun heq z

/-- Existence and uniqueness of the Stone--Čech lift of a continuous homomorphism
`φ : A(Y) →ₜ+ A(X)` when $Y$ is pseudocompact. -/
theorem existsUnique_stoneCech_hom_comp_map {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.IsPseudocompact Y]
    (φ : FreeAbelianTopologicalGroup Y →ₜ+ FreeAbelianTopologicalGroup X) :
    ∃! ψ : FreeAbelianTopologicalGroup (StoneCech Y) →ₜ+ FreeAbelianTopologicalGroup (StoneCech X),
      ψ.comp (stoneCechMap Y) = (stoneCechMap X).comp φ := by
  let f₀ : Y → FreeAbelianTopologicalGroup (StoneCech X) := fun y ↦ stoneCechMap X (φ (of y))
  have hf₀ : Continuous f₀ := (stoneCechMap X).continuous.comp (φ.continuous.comp continuous_of)
  have : TopologicalSpace.IsPseudocompact (Set.range f₀) :=
    TopologicalSpace.IsPseudocompact.range hf₀
  obtain ⟨n, hn⟩ := exists_subset_wordLengthBall_of_isPseudocompact (P := Set.range f₀)
  let B : Set (FreeAbelianTopologicalGroup (StoneCech X)) := wordLengthBall (StoneCech X) n
  have : CompactSpace ↥B := isCompact_iff_compactSpace.mp (isCompact_wordLengthBall n)
  let g₀ : Y → ↥B := fun y ↦ ⟨f₀ y, hn ⟨y, rfl⟩⟩
  have hg₀ : Continuous g₀ := hf₀.subtype_mk _
  let ψ₀ :
      FreeAbelianTopologicalGroup (StoneCech Y) →ₜ+ FreeAbelianTopologicalGroup (StoneCech X) :=
    lift ⟨Subtype.val ∘ stoneCechExtend hg₀,
      continuous_subtype_val.comp (continuous_stoneCechExtend hg₀)⟩
  have hψ₀ : ψ₀.comp (stoneCechMap Y) = (stoneCechMap X).comp φ := hom_ext fun y ↦ by
    change ψ₀ (stoneCechMap Y (of y)) = stoneCechMap X (φ (of y))
    rw [stoneCechMap_of, lift_of]
    change (stoneCechExtend hg₀ (stoneCechUnit y)).1 = f₀ y
    rw [stoneCechExtend_stoneCechUnit]
  exact ⟨ψ₀, hψ₀, fun _ hψ ↦ stoneCech_hom_ext (hψ.trans hψ₀.symm)⟩

/-- When $Y$ is pseudocompact, every continuous homomorphism
`φ : FreeAbelianTopologicalGroup Y →ₜ+ FreeAbelianTopologicalGroup X` extends uniquely across
`stoneCechMap` to a continuous homomorphism
`FreeAbelianTopologicalGroup (StoneCech Y) →ₜ+ FreeAbelianTopologicalGroup (StoneCech X)`. -/
noncomputable def stoneCechLiftHom {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.IsPseudocompact Y]
    (φ : FreeAbelianTopologicalGroup Y →ₜ+ FreeAbelianTopologicalGroup X) :
    FreeAbelianTopologicalGroup (StoneCech Y) →ₜ+ FreeAbelianTopologicalGroup (StoneCech X) :=
  (existsUnique_stoneCech_hom_comp_map φ).choose

/-- `stoneCechLiftHom φ` intertwines `stoneCechMap Y` and `stoneCechMap X`. -/
theorem stoneCechLiftHom_comp_stoneCechMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.IsPseudocompact Y]
    (φ : FreeAbelianTopologicalGroup Y →ₜ+ FreeAbelianTopologicalGroup X) :
    (stoneCechLiftHom φ).comp (stoneCechMap Y) = (stoneCechMap X).comp φ :=
  (existsUnique_stoneCech_hom_comp_map φ).choose_spec.1

@[simp, grind =]
theorem stoneCechLiftHom_stoneCechMap_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.IsPseudocompact Y]
    (φ : FreeAbelianTopologicalGroup Y →ₜ+ FreeAbelianTopologicalGroup X)
    (w : FreeAbelianTopologicalGroup Y) :
    stoneCechLiftHom φ (stoneCechMap Y w) = stoneCechMap X (φ w) :=
  DFunLike.congr_fun (stoneCechLiftHom_comp_stoneCechMap φ) w

@[simp, grind =]
theorem stoneCechLiftHom_of_stoneCechUnit {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.IsPseudocompact Y]
    (φ : FreeAbelianTopologicalGroup Y →ₜ+ FreeAbelianTopologicalGroup X) (y : Y) :
    stoneCechLiftHom φ (of (stoneCechUnit y)) = stoneCechMap X (φ (of y)) := by
  rw [← stoneCechMap_of, stoneCechLiftHom_stoneCechMap_apply]

/-- When $X$ and $Y$ are pseudocompact spaces, every topological group isomorphism
`h : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X` lifts to a topological group
isomorphism `stoneCechLiftEquiv h : FreeAbelianTopologicalGroup (StoneCech Y) ≃ₜ+
FreeAbelianTopologicalGroup (StoneCech X)` intertwining `stoneCechMap`. -/
noncomputable def stoneCechLiftEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.IsPseudocompact X] [TopologicalSpace.IsPseudocompact Y]
    (h : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X) :
    FreeAbelianTopologicalGroup (StoneCech Y) ≃ₜ+ FreeAbelianTopologicalGroup (StoneCech X) where
  toFun := stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h)
  invFun := stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h.symm)
  left_inv w := DFunLike.congr_fun
    (stoneCech_hom_ext
      (ψ₁ := (stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h.symm)).comp
        (stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h)))
      (ψ₂ := ContinuousAddMonoidHom.id _) (hom_ext fun y ↦ by simp)) w
  right_inv w := DFunLike.congr_fun
    (stoneCech_hom_ext
      (ψ₁ := (stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h)).comp
        (stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h.symm)))
      (ψ₂ := ContinuousAddMonoidHom.id _) (hom_ext fun x ↦ by simp)) w
  map_add' := (stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h)).map_add
  continuous_toFun :=
    (stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h)).continuous
  continuous_invFun :=
    (stoneCechLiftHom (ContinuousAddMonoidHom.toContinuousAddMonoidHom h.symm)).continuous

@[simp, grind =]
theorem stoneCechLiftEquiv_stoneCechMap_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.IsPseudocompact X] [TopologicalSpace.IsPseudocompact Y]
    (h : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X)
    (w : FreeAbelianTopologicalGroup Y) :
    stoneCechLiftEquiv h (stoneCechMap Y w) = stoneCechMap X (h w) :=
  stoneCechLiftHom_stoneCechMap_apply (ContinuousAddMonoidHom.toContinuousAddMonoidHom h) w

@[simp, grind =]
theorem stoneCechLiftEquiv_of_stoneCechUnit {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.IsPseudocompact X] [TopologicalSpace.IsPseudocompact Y]
    (h : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X) (y : Y) :
    stoneCechLiftEquiv h (of (stoneCechUnit y)) = stoneCechMap X (h (of y)) :=
  stoneCechLiftHom_of_stoneCechUnit (ContinuousAddMonoidHom.toContinuousAddMonoidHom h) y

@[simp]
theorem stoneCechLiftEquiv_symm {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.IsPseudocompact X] [TopologicalSpace.IsPseudocompact Y]
    (h : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X) :
    (stoneCechLiftEquiv h).symm = stoneCechLiftEquiv h.symm :=
  ContinuousAddEquiv.ext fun _ ↦ rfl

/-- Existence and uniqueness of the topological group isomorphism
`hTilde : A(βY) ≃ₜ+ A(βX)` extending `h : A(Y) ≃ₜ+ A(X)` for pseudocompact spaces $X$ and $Y$. -/
theorem existsUnique_stoneCech_equiv_comp_map {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.IsPseudocompact X] [TopologicalSpace.IsPseudocompact Y]
    (h : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X) :
    ∃! hTilde :
      FreeAbelianTopologicalGroup (StoneCech Y) ≃ₜ+ FreeAbelianTopologicalGroup (StoneCech X),
        ∀ w : FreeAbelianTopologicalGroup Y,
          hTilde (stoneCechMap Y w) = stoneCechMap X (h w) := by
  refine ⟨stoneCechLiftEquiv h, stoneCechLiftEquiv_stoneCechMap_apply h, fun hTilde hh ↦ ?_⟩
  have heq : ContinuousAddMonoidHom.toContinuousAddMonoidHom hTilde =
      ContinuousAddMonoidHom.toContinuousAddMonoidHom (stoneCechLiftEquiv h) :=
    stoneCech_hom_ext (hom_ext fun y ↦ (hh (of y)).trans
      (stoneCechLiftEquiv_stoneCechMap_apply h (of y)).symm)
  exact ContinuousAddEquiv.ext fun z ↦ DFunLike.congr_fun heq z

/-- For a pseudocompact Tychonoff space $X$, `stoneCechRangeEquiv X` is the canonical topological
group isomorphism identifying `FreeAbelianTopologicalGroup X` with the topological subgroup
`(stoneCechMap X : FreeAbelianTopologicalGroup X →+ _).range` of
`FreeAbelianTopologicalGroup (StoneCech X)`. -/
noncomputable def stoneCechRangeEquiv (X : Type u) [TopologicalSpace X] [T35Space X]
    [TopologicalSpace.IsPseudocompact X] :
    FreeAbelianTopologicalGroup X ≃ₜ+
      (stoneCechMap X :
        FreeAbelianTopologicalGroup X →+ FreeAbelianTopologicalGroup (StoneCech X)).range :=
  ContinuousAddEquiv.mk' (isEmbedding_map_stoneCechUnit (X := X)).toHomeomorph
    fun a b ↦ Subtype.ext (map_add (stoneCechMap X) a b)

@[simp, grind =]
theorem coe_stoneCechRangeEquiv_apply {X : Type u} [TopologicalSpace X] [T35Space X]
    [TopologicalSpace.IsPseudocompact X] (w : FreeAbelianTopologicalGroup X) :
    (stoneCechRangeEquiv X w : FreeAbelianTopologicalGroup (StoneCech X)) = stoneCechMap X w := rfl

/-- Subgroup-identification form of Stone--Čech lifting for pseudocompact Tychonoff spaces $X$ and
$Y$: under the canonical topological subgroup identifications `stoneCechRangeEquiv X` and
`stoneCechRangeEquiv Y`, every topological isomorphism `h : A(Y) ≃ₜ+ A(X)` extends to a topological
isomorphism `hTilde : A(βY) ≃ₜ+ A(βX)` restricting on `(stoneCechMap Y : A(Y) →+ A(βY)).range` to
`h`. -/
theorem exists_stoneCech_equiv_restrict_range {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    [TopologicalSpace.IsPseudocompact X] [TopologicalSpace.IsPseudocompact Y]
    (h : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X) :
    ∃ hTilde :
      FreeAbelianTopologicalGroup (StoneCech Y) ≃ₜ+ FreeAbelianTopologicalGroup (StoneCech X),
        ∀ u : (stoneCechMap Y :
          FreeAbelianTopologicalGroup Y →+ FreeAbelianTopologicalGroup (StoneCech Y)).range,
          hTilde u.1 = (stoneCechRangeEquiv X (h ((stoneCechRangeEquiv Y).symm u))).1 := by
  refine ⟨stoneCechLiftEquiv h, fun u ↦ ?_⟩
  have hu : u.1 = stoneCechMap Y ((stoneCechRangeEquiv Y).symm u) := by
    change u.1 = (stoneCechRangeEquiv Y ((stoneCechRangeEquiv Y).symm u)).1
    rw [(stoneCechRangeEquiv Y).apply_symm_apply]
  conv_lhs => rw [hu]
  exact stoneCechLiftEquiv_stoneCechMap_apply h _

end StoneCechLift

/-! ### 4. $A$-invariance and $M$-invariance of countable compactness -/

section CountableCompactInvariance

private lemma closure_range_comp_of_eq_range {S : Type u} {G : Type v} [TopologicalSpace S]
    [AddCommGroup G] (φ : FreeAbelianTopologicalGroup S →+ G) :
    AddSubgroup.closure (Set.range fun s : S ↦ φ (of s)) = φ.range := by
  have himg : (Set.range fun s : S ↦ φ (of s)) =
      φ '' Set.range (of : S → FreeAbelianTopologicalGroup S) := by ext; simp
  rw [himg, ← AddMonoidHom.map_closure, closure_range_of]
  ext g; simp [AddSubgroup.mem_map]

private lemma closure_range_stoneCechLiftEquiv_eq {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.IsPseudocompact X] [TopologicalSpace.IsPseudocompact Y]
    (e : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X) :
    AddSubgroup.closure
        (Set.range fun x : X ↦ (of (stoneCechUnit x) :
          FreeAbelianTopologicalGroup (StoneCech X))) =
      AddSubgroup.closure
        (Set.range fun y : Y ↦ stoneCechLiftEquiv e (of (stoneCechUnit y))) := by
  have hclX : AddSubgroup.closure
      (Set.range fun x : X ↦ (of (stoneCechUnit x) :
        FreeAbelianTopologicalGroup (StoneCech X))) =
        (stoneCechMap X).toAddMonoidHom.range :=
    closure_range_comp_of_eq_range (stoneCechMap X).toAddMonoidHom
  have hB_eq : (Set.range fun y : Y ↦ stoneCechLiftEquiv e (of (stoneCechUnit y))) =
      Set.range fun y : Y ↦
        ((stoneCechMap X).toAddMonoidHom.comp e.toAddMonoidHom) (of y) := by
    ext g; refine exists_congr fun y ↦ ?_
    dsimp only; rw [stoneCechLiftEquiv_of_stoneCechUnit e y]; rfl
  rw [hclX, hB_eq, closure_range_comp_of_eq_range]
  ext g; simp only [AddMonoidHom.mem_range, AddMonoidHom.comp_apply]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨e u, hu⟩⟩
  change stoneCechMap X (e (e.symm w)) = g
  rwa [e.apply_symm_apply]

private lemma countablyCompactSpace_of_equiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (e : FreeAbelianTopologicalGroup Y ≃ₜ+ FreeAbelianTopologicalGroup X)
    [CountablyCompactSpace X] : CountablyCompactSpace Y := by
  have : TopologicalSpace.IsPseudocompact Y :=
    (isPseudocompact_iff_of_equiv e.symm).mp inferInstance
  let G := FreeAbelianTopologicalGroup (StoneCech X)
  let hTilde : FreeAbelianTopologicalGroup (StoneCech Y) ≃ₜ+ G := stoneCechLiftEquiv e
  let K : Set G := Set.range (of : StoneCech X → G)
  let C : Set G :=
    hTilde '' Set.range (of : StoneCech Y → FreeAbelianTopologicalGroup (StoneCech Y))
  let X' : Set G := Set.range fun x : X ↦ of (stoneCechUnit x)
  let jY : Y → G := fun y ↦ hTilde (of (stoneCechUnit y))
  let B : Set G := Set.range jY
  have hX'K : X' ⊆ K := by rintro _ ⟨x, rfl⟩; exact ⟨stoneCechUnit x, rfl⟩
  have hBC : B ⊆ C := by
    rintro _ ⟨y, rfl⟩; exact ⟨of (stoneCechUnit y), ⟨stoneCechUnit y, rfl⟩, rfl⟩
  have hjY_eq : ∀ y : Y, jY y = stoneCechMap X (e (of y)) :=
    stoneCechLiftEquiv_of_stoneCechUnit e
  have hX'_cc : IsCountablyCompact X' := by
    rw [show X' = (fun x : X ↦ of (stoneCechUnit x)) '' Set.univ from (Set.image_univ).symm]
    exact CountablyCompactSpace.isCountablyCompact_univ.image
      (continuous_of.comp continuous_stoneCechUnit)
  have hB_cc : IsCountablyCompact B :=
    TopologicalSpace.isCountablyCompact_of_closure_eq_of_isTopologicalFreeAbelianBasis
      isTopologicalFreeAbelianBasis_range_of (isTopologicalFreeAbelianBasis_image_range_of hTilde)
      (isCompact_range continuous_of) ((isCompact_range continuous_of).image hTilde.continuous)
      hX'K hBC (closure_range_stoneCechLiftEquiv_eq e) hX'_cc
  have hjY_emb : IsEmbedding jY := by
    rw [show jY = stoneCechMap X ∘ e ∘ of from funext hjY_eq]
    exact (isEmbedding_map_stoneCechUnit (X := X)).comp
      (e.toHomeomorph.isEmbedding.comp (isEmbedding_of (X := Y)))
  rw [← isCountablyCompact_univ_iff, hjY_emb.isCountablyCompact_iff, Set.image_univ]
  exact hB_cc

/-- For Tychonoff spaces $X$ and $Y$, if `FreeAbelianTopologicalGroup X` and
`FreeAbelianTopologicalGroup Y` are topologically isomorphic, then $X$ is countably compact if and
only if $Y$ is countably compact. -/
theorem countablyCompactSpace_iff_of_equiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (h : FreeAbelianTopologicalGroup X ≃ₜ+ FreeAbelianTopologicalGroup Y) :
    CountablyCompactSpace X ↔ CountablyCompactSpace Y :=
  ⟨fun _ ↦ countablyCompactSpace_of_equiv h.symm, fun _ ↦ countablyCompactSpace_of_equiv h⟩

end CountableCompactInvariance

end FreeAbelianTopologicalGroup

namespace MarkovFreeTopologicalGroup

/-- For Tychonoff spaces $X$ and $Y$, if `MarkovFreeTopologicalGroup X` and
`MarkovFreeTopologicalGroup Y` are topologically isomorphic, then $X$ is countably compact if and
only if $Y$ is countably compact. -/
theorem countablyCompactSpace_iff_of_equiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (h : MarkovFreeTopologicalGroup X ≃ₜ* MarkovFreeTopologicalGroup Y) :
    CountablyCompactSpace X ↔ CountablyCompactSpace Y :=
  FreeAbelianTopologicalGroup.countablyCompactSpace_iff_of_equiv (abelianizeCongr h)

end MarkovFreeTopologicalGroup

namespace TopologicalSpace

/-- Countable compactness is an $A$-invariant among Tychonoff spaces: $A$-equivalent Tychonoff
spaces are simultaneously countably compact or non-countably compact. -/
theorem AbelianEquivalent.countablyCompactSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (h : AbelianEquivalent X Y) :
    CountablyCompactSpace X ↔ CountablyCompactSpace Y :=
  let ⟨e⟩ := h; FreeAbelianTopologicalGroup.countablyCompactSpace_iff_of_equiv e

/-- Countable compactness is an $M$-invariant among Tychonoff spaces: $M$-equivalent Tychonoff
spaces are simultaneously countably compact or non-countably compact. -/
theorem MarkovEquivalent.countablyCompactSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y]
    (h : MarkovEquivalent X Y) :
    CountablyCompactSpace X ↔ CountablyCompactSpace Y :=
  h.abelianEquivalent.countablyCompactSpace_iff

/-- Combined $A$-invariance and $M$-invariance of countable compactness for Tychonoff spaces $X$
and $Y$. -/
theorem countablyCompactSpace_abelian_and_markov_invariant {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y] :
    (AbelianEquivalent X Y → (CountablyCompactSpace X ↔ CountablyCompactSpace Y)) ∧
      (MarkovEquivalent X Y → (CountablyCompactSpace X ↔ CountablyCompactSpace Y)) :=
  ⟨AbelianEquivalent.countablyCompactSpace_iff, MarkovEquivalent.countablyCompactSpace_iff⟩

end TopologicalSpace

/-! ### 5. Non-compact intended-domain non-vacuity witness on $\Omega_0 = [0, \omega_1)$ -/

namespace FreeAbelianTopologicalGroup

section NonVacuityWitness

private lemma zero_lt_aleph_one_ord_aux :
    (0 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1

private lemma succ_zero_lt_aleph_one_ord_aux :
    Order.succ (0 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt zero_lt_aleph_one_ord_aux

private lemma isClopen_singleton_zero_firstUncountableOrdinal :
    IsClopen ({⟨0, zero_lt_aleph_one_ord_aux⟩} : Set TopologicalSpace.FirstUncountableOrdinal) := by
  let z₀ : TopologicalSpace.FirstUncountableOrdinal := ⟨0, zero_lt_aleph_one_ord_aux⟩
  let z₁ : TopologicalSpace.FirstUncountableOrdinal :=
    ⟨Order.succ 0, succ_zero_lt_aleph_one_ord_aux⟩
  have : T2Space TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.t2Space_firstUncountableOrdinal
  refine ⟨isClosed_singleton, ?_⟩
  have hEq : ({z₀} : Set TopologicalSpace.FirstUncountableOrdinal) = Set.Iio z₁ := by
    ext x; simp only [Set.mem_singleton_iff, Set.mem_Iio]
    exact ⟨by rintro rfl; exact Order.lt_succ (0 : Ordinal.{0}), fun hx ↦
      Subtype.ext (nonpos_iff_eq_zero.mp (Order.lt_succ_iff.mp hx))⟩
  rw [hEq]; exact isOpen_Iio

private lemma continuous_if_singleton_clopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} (hcl : IsClopen ({x₀} : Set X)) [DecidablePred (· = x₀)]
    {y₀ : Y} {g : X → Y} (hg : Continuous g) :
    Continuous (fun x ↦ if x = x₀ then y₀ else g x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x = x₀
  · subst hx
    refine (continuousAt_const : ContinuousAt (fun _ : X ↦ y₀) x).congr ?_
    filter_upwards [hcl.2.mem_nhds rfl] with y hy; simp [Set.mem_singleton_iff.mp hy]
  · refine hg.continuousAt.congr ?_
    filter_upwards [hcl.1.isOpen_compl.mem_nhds hx] with y hy
    have hne : y ≠ x₀ := hy; simp [hne]

private noncomputable def twistedOmegaOneEquiv :
    FreeAbelianTopologicalGroup TopologicalSpace.FirstUncountableOrdinal ≃ₜ+
      FreeAbelianTopologicalGroup TopologicalSpace.FirstUncountableOrdinal := by
  classical
  let Ω := TopologicalSpace.FirstUncountableOrdinal
  let z₀ : Ω := ⟨0, zero_lt_aleph_one_ord_aux⟩
  have hcl : IsClopen ({z₀} : Set Ω) := isClopen_singleton_zero_firstUncountableOrdinal
  let fFwd : Ω → FreeAbelianTopologicalGroup Ω :=
    fun x ↦ if x = z₀ then of z₀ else of x + (2 : ℤ) • of z₀
  let fInv : Ω → FreeAbelianTopologicalGroup Ω :=
    fun x ↦ if x = z₀ then of z₀ else of x - (2 : ℤ) • of z₀
  let φFwd := lift ⟨fFwd, continuous_if_singleton_clopen hcl (continuous_of.add continuous_const)⟩
  let φInv := lift ⟨fInv, continuous_if_singleton_clopen hcl (continuous_of.sub continuous_const)⟩
  refine
    { toFun := φFwd
      invFun := φInv
      left_inv := fun w ↦ DFunLike.congr_fun
        (hom_ext (φ := φInv.comp φFwd) (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
          by_cases hx : x = z₀ <;> simp [φFwd, φInv, fFwd, fInv, hx, sub_add_cancel]) w
      right_inv := fun w ↦ DFunLike.congr_fun
        (hom_ext (φ := φFwd.comp φInv) (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
          by_cases hx : x = z₀ <;> simp [φFwd, φInv, fFwd, fInv, hx, add_sub_cancel_right]) w
      map_add' := φFwd.map_add
      continuous_toFun := φFwd.continuous
      continuous_invFun := φInv.continuous }

/-- Joint non-compact intended-domain non-vacuity witness on
`Ω := TopologicalSpace.FirstUncountableOrdinal`: inside
`G := FreeAbelianTopologicalGroup (StoneCech Ω)`, there exist two distinct compact topological free
Abelian bases $K \neq C$ and two distinct countably compact, non-compact subsets $X' \subseteq K$
and $B \subseteq C$ generating the same algebraic subgroup $\langle X' \rangle = \langle B \rangle$.
-/
theorem exists_noncompact_twisted_topologicalFreeAbelianBasis :
    let Ω := TopologicalSpace.FirstUncountableOrdinal
    let G := FreeAbelianTopologicalGroup (StoneCech Ω)
    ∃ K C X' B : Set G,
      TopologicalSpace.IsTopologicalFreeAbelianBasis K ∧
      TopologicalSpace.IsTopologicalFreeAbelianBasis C ∧
      IsCompact K ∧ IsCompact C ∧ K ≠ C ∧
      X' ⊆ K ∧ B ⊆ C ∧ X' ≠ B ∧
      AddSubgroup.closure X' = AddSubgroup.closure B ∧
      IsCountablyCompact X' ∧ IsCountablyCompact B ∧
      ¬ IsCompact X' ∧ ¬ IsCompact B := by
  classical
  dsimp only
  let Ω := TopologicalSpace.FirstUncountableOrdinal
  have : T4Space Ω := TopologicalSpace.t4Space_firstUncountableOrdinal
  have : CountablyCompactSpace Ω := TopologicalSpace.countablyCompactSpace_firstUncountableOrdinal
  let G := FreeAbelianTopologicalGroup (StoneCech Ω)
  let e := twistedOmegaOneEquiv
  let hTilde : G ≃ₜ+ G := stoneCechLiftEquiv e
  let K : Set G := Set.range (of : StoneCech Ω → G)
  let C : Set G := hTilde '' K
  let jX : Ω → G := fun x ↦ of (stoneCechUnit x)
  let jB : Ω → G := fun x ↦ hTilde (of (stoneCechUnit x))
  let X' : Set G := Set.range jX
  let B : Set G := Set.range jB
  have hK_basis : TopologicalSpace.IsTopologicalFreeAbelianBasis K :=
    isTopologicalFreeAbelianBasis_range_of
  have hC_basis : TopologicalSpace.IsTopologicalFreeAbelianBasis C :=
    isTopologicalFreeAbelianBasis_image_range_of hTilde
  have hK_comp : IsCompact K := isCompact_range continuous_of
  have hC_comp : IsCompact C := hK_comp.image hTilde.continuous
  have hX'K : X' ⊆ K := by rintro _ ⟨x, rfl⟩; exact ⟨stoneCechUnit x, rfl⟩
  have hBC : B ⊆ C := by
    rintro _ ⟨x, rfl⟩; exact ⟨of (stoneCechUnit x), ⟨stoneCechUnit x, rfl⟩, rfl⟩
  have hjB_eq : ∀ x : Ω, jB x = stoneCechMap Ω (e (of x)) :=
    stoneCechLiftEquiv_of_stoneCechUnit e
  have hgen : AddSubgroup.closure X' = AddSubgroup.closure B :=
    closure_range_stoneCechLiftEquiv_eq e
  have hX'_cc : IsCountablyCompact X' := by
    rw [show X' = jX '' Set.univ from (Set.image_univ).symm]
    exact CountablyCompactSpace.isCountablyCompact_univ.image
      (continuous_of.comp continuous_stoneCechUnit)
  have hB_cc : IsCountablyCompact B :=
    TopologicalSpace.isCountablyCompact_of_closure_eq_of_isTopologicalFreeAbelianBasis
      hK_basis hC_basis hK_comp hC_comp hX'K hBC hgen hX'_cc
  have hjX_emb : IsEmbedding jX :=
    (isEmbedding_of (X := StoneCech Ω)).comp isEmbedding_stoneCechUnit
  have hjB_emb : IsEmbedding jB := hTilde.toHomeomorph.isEmbedding.comp hjX_emb
  have hnot_comp_X' : ¬ IsCompact X' := fun hcomp ↦ by
    rw [show X' = jX '' Set.univ from (Set.image_univ).symm,
      ← hjX_emb.isCompact_iff, isCompact_univ_iff] at hcomp
    exact TopologicalSpace.not_compactSpace_firstUncountableOrdinal hcomp
  have hnot_comp_B : ¬ IsCompact B := fun hcomp ↦ by
    rw [show B = jB '' Set.univ from (Set.image_univ).symm,
      ← hjB_emb.isCompact_iff, isCompact_univ_iff] at hcomp
    exact TopologicalSpace.not_compactSpace_firstUncountableOrdinal hcomp
  let z₀ : Ω := ⟨0, zero_lt_aleph_one_ord_aux⟩
  let z₁ : Ω := ⟨Order.succ 0, succ_zero_lt_aleph_one_ord_aux⟩
  have hz₁_ne : z₁ ≠ z₀ := fun h ↦
    (Order.lt_succ (0 : Ordinal.{0})).ne' (congrArg Subtype.val h)
  have he_z₁ : e (of z₁) = of z₁ + (2 : ℤ) • of z₀ := by
    change lift _ (of z₁) = _
    rw [lift_of]
    change (if z₁ = z₀ then of z₀ else of z₁ + (2 : ℤ) • of z₀) = _
    simp [hz₁_ne]
  have hjB_notK : jB z₁ ∉ K := by
    rintro ⟨q, hq⟩
    let augHom : G →+ ℤ :=
      (FreeAbelianGroup.lift fun _ : StoneCech Ω ↦ (1 : ℤ)).comp
        toFreeAbelianGroup.toAddMonoidHom
    have haug_of : ∀ z : StoneCech Ω, augHom (of z) = 1 := fun z ↦
      FreeAbelianGroup.lift_apply_of _ z
    have h1 : augHom (jB z₁) = 1 := by rw [← hq, haug_of]
    have h3 : augHom (jB z₁) = 3 := by
      rw [hjB_eq z₁, he_z₁, map_add, map_zsmul, stoneCechMap_of, stoneCechMap_of,
        map_add, map_zsmul, haug_of, haug_of]
      norm_num
    omega
  exact ⟨K, C, X', B, hK_basis, hC_basis, hK_comp, hC_comp,
    fun hEq ↦ hjB_notK (hEq ▸ hBC ⟨z₁, rfl⟩), hX'K, hBC,
    fun hEq ↦ hjB_notK (hX'K (hEq ▸ ⟨z₁, rfl⟩)),
    hgen, hX'_cc, hB_cc, hnot_comp_X', hnot_comp_B⟩

end NonVacuityWitness

end FreeAbelianTopologicalGroup
