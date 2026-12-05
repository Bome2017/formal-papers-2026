module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David V. Feldman, Alexander Wilce, "A Note
   on Compactness and Clique Size", arXiv:2608.13320, https://arxiv.org/abs/2608.13320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_13320.Defs
import PaperLib.Topology.Compactness.Pseudocompact

/-!
# Metric Packing, Entourage Discreteness, Non-$T_1$ Counterexamples, Open Questions, and Dichotomy

This module formalizes the metric and uniform-space clique bounds, off-diagonal vs. product
closedness comparison, non-$T_1$ limit-point-compact counterexample, open questions, and ZFC
product dichotomy from David V. Feldman and Alexander Wilce, *A Note on Compactness and Clique
Size* (`arXiv:2608.13320`), under standard Lean axioms.

On a compact metric space $X$, any nonempty closed orthogonality relation $R$ attains a strictly
positive minimum distance $\varepsilon > 0$, making all $R$-cliques $\varepsilon$-separated with
pairwise disjoint open $\varepsilon / 2$-balls. More generally, on a totally bounded uniform space
$X$, any entourage $E \in \mathcal{U}(X)$ admits a finite uniform bound on the cardinality of all
$E$-discrete subsets; on a compact uniform space, closed orthogonalities are precisely complements
of open symmetric entourages, recovering bounded cliques via entourage discreteness. We also give
sharpness witnesses on $[0, 1]$ and $\mathbb{N} \times \{0, 1\}_{\mathrm{ind}}$, formulate the five
universe-polymorphic open questions, and prove the unconditional dichotomy (under standard Lean
axioms) via the
Novák--Terasaka theorem.

## Main declarations

- `Papers.arxiv_2608_13320.exists_pos_le_dist_of_isClosedOrthogonality_nonempty`,
  `Papers.arxiv_2608_13320.IsEntourageDiscrete`,
  `Papers.arxiv_2608_13320.exists_encard_le_of_totallyBounded_entourage`,
  `Papers.arxiv_2608_13320.isClosedOrthogonality_iff_isOpen_compl_symm_mem_uniformity`,
  `Papers.arxiv_2608_13320.IsClosedOrthogonality.hasBoundedCliques_of_uniformSpace_compactSpace`:
  metric $\varepsilon / 2$-ball packing and uniform-space entourage discreteness bounds.
- `Papers.arxiv_2608_13320.not_hasFiniteCliques_offDiag_unitInterval`,
  `Papers.arxiv_2608_13320.not_isClosed_offDiag_unitInterval`,
  `Papers.arxiv_2608_13320.natProdIndiscreteBoolFibreRel`,
  `Papers.arxiv_2608_13320.exists_limitPointCompactSpace_not_finiteCliqueSpace`:
  off-diagonal vs. product closedness on $[0, 1]$ and non-$T_1$ limit-point-compact witness.
- `Papers.arxiv_2608_13320.CountablyCompactUnboundedCliquesQuestion`,
  `Papers.arxiv_2608_13320.HausdorffCountablyCompactUnboundedCliquesQuestion`,
  `Papers.arxiv_2608_13320.FiniteCliqueImpliesOmegaLimitPointQuestion`,
  `Papers.arxiv_2608_13320.OmegaLimitPointUnboundedCliquesQuestion`,
  `Papers.arxiv_2608_13320.FiniteOpenChromaticStrictQuestion`,
  `Papers.arxiv_2608_13320.not_finiteCliqueSpace_prod_of_not_countablyCompactSpace`:
  open questions and ZFC product dichotomy.

## Source correspondence

- Section 1, lines 85–90 & Footnote 2:
  `exists_pos_le_dist_of_isClosedOrthogonality_nonempty`, `IsEntourageDiscrete`,
  `IsRelClique.isEntourageDiscrete_compl`, `exists_encard_le_of_totallyBounded_entourage`,
  `IsClosedOrthogonality.compl_mem_uniformity`,
  `isClosedOrthogonality_iff_isOpen_compl_symm_mem_uniformity`,
  `IsClosedOrthogonality.hasBoundedCliques_of_uniformSpace_compactSpace`.
- Section 1, Remark 1(ii) (`\label{lemmaremarks}`, lines 98–104):
  `isOrthogonalityRel_offDiag_univ`, `isClosed_preimage_offDiag_univ`,
  `not_hasFiniteCliques_offDiag_unitInterval`, `not_isClosed_offDiag_unitInterval`,
  `offDiag_unitInterval_closed_in_offDiag_not_hasFiniteCliques`.
- Section 1, Question 1 (`\label{mainq}`, lines 160–162):
  `CountablyCompactUnboundedCliquesQuestion`, `HausdorffCountablyCompactUnboundedCliquesQuestion`.
- Section 1, Remark 2 (`\label{nonT1}`, lines 165–169):
  `natProdIndiscreteBoolFibreRel`, `isClosedOrthogonality_natProdIndiscreteBoolFibreRel`,
  `not_hasFiniteCliques_natProdIndiscreteBoolFibreRel`,
  `not_finiteCliqueSpace_nat_prod_indiscreteBool`,
  `exists_limitPointCompactSpace_not_finiteCliqueSpace`,
  `FiniteCliqueImpliesOmegaLimitPointQuestion`, `OmegaLimitPointUnboundedCliquesQuestion`.
- Section 1, Remark 3 (`\label{dichotomy}`, lines 171–173):
  `countablyCompactUnboundedCliquesQuestion_or_forall_boundedCliqueSpace_iff`,
  `not_finiteCliqueSpace_prod_of_not_countablyCompactSpace`,
  `exists_t35Space_not_boundedCliqueSpace_or_exists_not_finiteCliqueSpace_prod`.
- Section 5, Question 2 (lines 355–357): `FiniteOpenChromaticStrictQuestion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13320

universe u

open Filter Function Set Topology TopologicalSpace
open scoped Uniformity SetRel

/-! ### 1. Metric $\varepsilon / 2$-ball packing and uniform-space entourage discreteness -/

section MetricAndUniform

/-- On a compact metric space $X$, any nonempty closed orthogonality relation $R$ attains a
strictly positive minimum distance $\varepsilon > 0$ on $R$, making open $\varepsilon / 2$-balls
centered at points of any $R$-clique pairwise disjoint. -/
theorem exists_pos_le_dist_of_isClosedOrthogonality_nonempty {X : Type*} [MetricSpace X]
    [CompactSpace X] {R : Set (X × X)} (hR : IsClosedOrthogonality R) (hne : R.Nonempty) :
    ∃ ε > 0, (∃ p ∈ R, dist p.1 p.2 = ε) ∧ (∀ ⦃x y : X⦄, (x, y) ∈ R → ε ≤ dist x y) ∧
      ∀ A : Set X, IsRelClique R A →
        A.Pairwise fun x y ↦ Disjoint (Metric.ball x (ε / 2)) (Metric.ball y (ε / 2)) := by
  obtain ⟨p₀, hp₀R, hp₀min⟩ :=
    hR.isClosed.isCompact.exists_isMinOn hne continuous_dist.continuousOn
  refine ⟨dist p₀.1 p₀.2, dist_pos.mpr (hR.ne_of_mem hp₀R), ⟨p₀, hp₀R, rfl⟩,
    fun x y hxy ↦ isMinOn_iff.mp hp₀min (x, y) hxy, fun A hA x hx y hy hxy ↦ ?_⟩
  have hle : dist p₀.1 p₀.2 ≤ dist x y :=
    isMinOn_iff.mp hp₀min (x, y) (isRelClique_iff.mp hA hx hy hxy)
  refine disjoint_left.mpr fun z hzx hzy ↦ ?_
  have hxz : dist z x < dist p₀.1 p₀.2 / 2 := Metric.mem_ball.mp hzx
  have hyz : dist z y < dist p₀.1 p₀.2 / 2 := Metric.mem_ball.mp hzy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri; linarith

/-- A subset $A \subseteq X$ is *$E$-discrete* for a binary relation $E \subseteq X \times X$ if
$(A \times A) \cap E \subseteq \Delta_X$, i.e., distinct points of $A$ are never $E$-related. -/
def IsEntourageDiscrete {X : Type*} (E : Set (X × X)) (A : Set X) : Prop :=
  (A ×ˢ A) ∩ E ⊆ diagonal X
lemma isEntourageDiscrete_def {X : Type*} (E : Set (X × X)) (A : Set X) :
    IsEntourageDiscrete E A = ((A ×ˢ A) ∩ E ⊆ diagonal X) := by rfl
@[simp, grind =] theorem isEntourageDiscrete_iff {X : Type*} {E : Set (X × X)} {A : Set X} :
    IsEntourageDiscrete E A ↔ (A ×ˢ A) ∩ E ⊆ diagonal X := by rfl
/-- Pointwise characterization of $E$-discreteness: $E$-related points of $A$ must coincide. -/
theorem isEntourageDiscrete_iff_forall {X : Type*} {E : Set (X × X)} {A : Set X} :
    IsEntourageDiscrete E A ↔ ∀ ⦃x y : X⦄, x ∈ A → y ∈ A → (x, y) ∈ E → x = y := by
  rw [isEntourageDiscrete_iff]
  exact ⟨fun h x y hx hy hxy ↦ h ⟨⟨hx, hy⟩, hxy⟩, fun h ⟨_, _⟩ ⟨⟨hx, hy⟩, hxy⟩ ↦ h hx hy hxy⟩
/-- Every $R$-clique is $R^c$-discrete. -/
theorem IsRelClique.isEntourageDiscrete_compl {X : Type*} {R : Set (X × X)} {A : Set X}
    (hA : IsRelClique R A) : IsEntourageDiscrete Rᶜ A := by
  refine isEntourageDiscrete_iff_forall.mpr fun x y hx hy hnotR ↦ ?_
  by_contra hne; exact hnotR (isRelClique_iff.mp hA hx hy hne)
/-- A subset $A \subseteq X$ is a clique of $E^c$ if and only if $A$ is $E$-discrete. -/
theorem isRelClique_compl_iff_isEntourageDiscrete {X : Type*} {E : Set (X × X)} {A : Set X} :
    IsRelClique Eᶜ A ↔ IsEntourageDiscrete E A := by
  rw [isRelClique_iff, isEntourageDiscrete_iff_forall]
  exact ⟨fun h x y hx hy hxy ↦ by_contra fun hne ↦ h hx hy hne hxy,
    fun h x hx y hy hne hxy ↦ hne (h hx hy hxy)⟩

/-- In a totally bounded uniform space $X$, every entourage $E \in \mathcal{U}(X)$ admits a finite
uniform bound on the extended cardinality of all $E$-discrete subsets $A \subseteq X$, proved via a
symmetric entourage $D$ with $D \circ D \subseteq E$ and a finite $D$-cover of $X$. -/
theorem exists_encard_le_of_totallyBounded_entourage {X : Type*} [UniformSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {E : Set (X × X)} (hE : E ∈ 𝓤 X) :
    ∃ n : ℕ, ∀ A : Set X, IsEntourageDiscrete E A → A.encard ≤ n := by
  obtain ⟨D, hD, hDsymm, hDcomp⟩ := comp_symm_of_uniformity hE
  obtain ⟨F, -, hFfin, hFcov⟩ := totallyBounded_iff_subset.mp htb D hD
  let s : Finset X := hFfin.toFinset
  refine ⟨s.card, fun A hA ↦ ?_⟩
  have hsub : ∀ a : X, (A ∩ {x : X | (a, x) ∈ D}).Subsingleton := by
    rintro a x ⟨hxA, hax⟩ y ⟨hyA, hay⟩
    exact isEntourageDiscrete_iff_forall.mp hA hxA hyA (hDcomp ⟨a, hDsymm hax, hay⟩)
  have hex : ∀ x : A, ∃ a : s, (a.1, x.1) ∈ D := fun x ↦ by
    obtain ⟨a, haF, hxa⟩ := mem_iUnion₂.mp (hFcov (mem_univ x.1))
    exact ⟨⟨a, hFfin.mem_toFinset.mpr haF⟩, hDsymm hxa⟩
  choose f hf using hex
  have hfinj : Injective f := fun x y hxy ↦ Subtype.ext <|
    hsub (f x).1 ⟨x.2, hf x⟩ ⟨y.2, hxy ▸ hf y⟩
  calc A.encard = ENat.card A := (ENat.card_coe_set_eq A).symm
    _ ≤ ENat.card s := ENat.card_le_card_of_injective hfinj
    _ = (s.card : ℕ∞) := by simp

/-- On a compact uniform space $X$, the complement $R^c$ of any closed orthogonality relation $R$
is an entourage in $\mathcal{U}(X)$. -/
theorem IsClosedOrthogonality.compl_mem_uniformity {X : Type*} [UniformSpace X] [CompactSpace X]
    {R : Set (X × X)} (hR : IsClosedOrthogonality R) : Rᶜ ∈ 𝓤 X := by
  rw [← nhdsSet_diagonal_eq_uniformity]
  refine hR.isClosed.isOpen_compl.mem_nhdsSet.mpr ?_
  rintro ⟨x, y⟩ (rfl : x = y); exact hR.irrefl x
/-- On a compact uniform space $X$, a binary relation $R \subseteq X \times X$ is a closed
orthogonality iff its complement $R^c$ is an open symmetric entourage in $\mathcal{U}(X)$. -/
theorem isClosedOrthogonality_iff_isOpen_compl_symm_mem_uniformity {X : Type*} [UniformSpace X]
    [CompactSpace X] {R : Set (X × X)} :
    IsClosedOrthogonality R ↔
      IsOpen Rᶜ ∧ (∀ ⦃x y : X⦄, (x, y) ∈ Rᶜ → (y, x) ∈ Rᶜ) ∧ Rᶜ ∈ 𝓤 X := by
  refine ⟨fun hR ↦ ⟨hR.isClosed.isOpen_compl, fun x y hxy hyx ↦ hxy (hR.symm hyx),
      hR.compl_mem_uniformity⟩, ?_⟩
  rintro ⟨hopen, hsymm, hmem⟩
  refine isClosedOrthogonality_iff.mpr ⟨compl_compl R ▸ hopen.isClosed_compl,
    isOrthogonalityRel_iff.mpr ⟨fun x ↦ refl_mem_uniformity hmem, fun x y hxy ↦ ?_⟩⟩
  by_contra hyx; exact hsymm hyx hxy
/-- Dual entourage formulation: on a compact uniform space $X$, a subset $E \subseteq X \times X$
is an open symmetric entourage if and only if $E^c$ is a closed orthogonality relation. -/
theorem isOpen_symm_mem_uniformity_iff_isClosedOrthogonality_compl {X : Type*} [UniformSpace X]
    [CompactSpace X] {E : Set (X × X)} :
    (IsOpen E ∧ (∀ ⦃x y : X⦄, (x, y) ∈ E → (y, x) ∈ E) ∧ E ∈ 𝓤 X) ↔
      IsClosedOrthogonality Eᶜ := by
  rw [isClosedOrthogonality_iff_isOpen_compl_symm_mem_uniformity, compl_compl]
/-- Uniform-space proof that every closed orthogonality relation on a compact uniform space has
bounded cliques, via entourage discreteness for $R^c \in \mathcal{U}(X)$ and total boundedness. -/
theorem IsClosedOrthogonality.hasBoundedCliques_of_uniformSpace_compactSpace {X : Type*}
    [UniformSpace X] [CompactSpace X] {R : Set (X × X)} (hR : IsClosedOrthogonality R) :
    HasBoundedCliques R := by
  obtain ⟨n, hn⟩ := exists_encard_le_of_totallyBounded_entourage
    isCompact_univ.totallyBounded hR.compl_mem_uniformity
  exact hasBoundedCliques_iff.mpr ⟨n, fun A hA ↦ hn A hA.isEntourageDiscrete_compl⟩

end MetricAndUniform

/-! ### 2. Off-diagonal closedness in $X^2 \setminus \Delta_X$ vs. product closedness in $X^2$ -/

section OffDiagonalComparison

/-- On any type $X$, the full off-diagonal `(Set.univ : Set X).offDiag` is an orthogonality
relation. -/
theorem isOrthogonalityRel_offDiag_univ (X : Type*) :
    IsOrthogonalityRel (Set.univ : Set X).offDiag :=
  isOrthogonalityRel_iff.mpr
    ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl, fun _ _ ⟨hx, hy, hne⟩ ↦ ⟨hy, hx, hne.symm⟩⟩
/-- On any topological space $X$, the trace of `(Set.univ : Set X).offDiag` on the subspace
$X^2 \setminus \Delta_X = (\mathrm{univ} : \mathrm{Set}\ X).\mathrm{offDiag}$ is closed. -/
theorem isClosed_preimage_offDiag_univ (X : Type*) [TopologicalSpace X] :
    IsClosed ((↑) ⁻¹' (Set.univ : Set X).offDiag : Set (Set.univ : Set X).offDiag) := by
  convert isClosed_univ using 1
  ext p; exact iff_of_true p.2 trivial
/-- On the compact metric space $[0, 1]$, the off-diagonal relation `(Set.univ : Set I).offDiag`
does not have finite cliques because `Set.univ` is an infinite clique. -/
theorem not_hasFiniteCliques_offDiag_unitInterval :
    ¬ HasFiniteCliques (Set.univ : Set unitInterval).offDiag := by
  intro hfin
  let g : ℕ → unitInterval := fun n ↦
    ⟨((n : ℝ) + 1)⁻¹, inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith)⟩
  have hginj : Injective g := fun m n h ↦ by
    have hval : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := congrArg Subtype.val h
    exact Nat.cast_injective (add_right_cancel (inv_inj.mp hval))
  have hinf : (Set.univ : Set unitInterval).Infinite :=
    (Set.infinite_range_of_injective hginj).mono (subset_univ _)
  exact hinf (hasFiniteCliques_iff.mp hfin Set.univ (isRelClique_iff_offDiag_subset.mpr Subset.rfl))
/-- On $[0, 1]$, `(Set.univ : Set unitInterval).offDiag` is not closed in $[0, 1] \times [0, 1]$,
even though it is closed in $[0, 1]^2 \setminus \Delta_{[0, 1]}$. -/
theorem not_isClosed_offDiag_unitInterval :
    ¬ IsClosed (Set.univ : Set unitInterval).offDiag := by
  intro hcl
  have hR : IsClosedOrthogonality (Set.univ : Set unitInterval).offDiag :=
    isClosedOrthogonality_iff.mpr ⟨hcl, isOrthogonalityRel_offDiag_univ unitInterval⟩
  exact not_hasFiniteCliques_offDiag_unitInterval
    hR.hasBoundedCliques_of_compactSpace.hasFiniteCliques
/-- Summary showing that closedness in $X^2 \setminus \Delta_X$ does not imply finite or bounded
cliques even on the compact metric space $[0, 1]$. -/
theorem offDiag_unitInterval_closed_in_offDiag_not_hasFiniteCliques :
    IsOrthogonalityRel (Set.univ : Set unitInterval).offDiag ∧
      IsClosed ((↑) ⁻¹' (Set.univ : Set unitInterval).offDiag :
        Set (Set.univ : Set unitInterval).offDiag) ∧
      ¬ IsClosed (Set.univ : Set unitInterval).offDiag ∧
      ¬ HasFiniteCliques (Set.univ : Set unitInterval).offDiag ∧
      ¬ HasBoundedCliques (Set.univ : Set unitInterval).offDiag :=
  ⟨isOrthogonalityRel_offDiag_univ unitInterval, isClosed_preimage_offDiag_univ unitInterval,
    not_isClosed_offDiag_unitInterval, not_hasFiniteCliques_offDiag_unitInterval,
    fun hb ↦ not_hasFiniteCliques_offDiag_unitInterval hb.hasFiniteCliques⟩

end OffDiagonalComparison

/-! ### 3. Non-$T_1$ limit-point-compact counterexample on $\mathbb{N} \times \{0, 1\}$ -/

section NonT1Counterexample

/-- Distinct-fibre relation on `ℕ × WithTopology Bool ⊤`, relating two points precisely when they
lie in distinct fibres over discrete $\mathbb{N}$. -/
def natProdIndiscreteBoolFibreRel :
    Set ((ℕ × WithTopology Bool ⊤) × (ℕ × WithTopology Bool ⊤)) := {p | p.1.1 ≠ p.2.1}
lemma natProdIndiscreteBoolFibreRel_def :
    natProdIndiscreteBoolFibreRel = {p | p.1.1 ≠ p.2.1} := by rfl
@[simp, grind =] theorem mem_natProdIndiscreteBoolFibreRel_iff
    {p : (ℕ × WithTopology Bool ⊤) × (ℕ × WithTopology Bool ⊤)} :
    p ∈ natProdIndiscreteBoolFibreRel ↔ p.1.1 ≠ p.2.1 := by rfl
/-- The distinct-fibre relation on `ℕ × WithTopology Bool ⊤` is a closed orthogonality relation. -/
theorem isClosedOrthogonality_natProdIndiscreteBoolFibreRel :
    IsClosedOrthogonality natProdIndiscreteBoolFibreRel := by
  have hnat : IsClosedOrthogonality ({q : ℕ × ℕ | q.1 ≠ q.2}) :=
    isClosedOrthogonality_iff.mpr
      ⟨isClosed_discrete _, isOrthogonalityRel_iff.mpr ⟨fun _ h ↦ h rfl, fun _ _ h ↦ h.symm⟩⟩
  exact hnat.preimage_prodMap continuous_fst
/-- The distinct-fibre relation on `ℕ × WithTopology Bool ⊤` admits an infinite clique given by a
horizontal section `n ↦ (n, false)`, hence fails `HasFiniteCliques`. -/
theorem not_hasFiniteCliques_natProdIndiscreteBoolFibreRel :
    ¬ HasFiniteCliques natProdIndiscreteBoolFibreRel := by
  intro hfin
  let sec : ℕ → ℕ × WithTopology Bool ⊤ := fun n ↦ (n, WithTopology.toTopology ⊤ false)
  have hinj : Injective sec := fun m n h ↦ congrArg Prod.fst h
  have hclique : IsRelClique natProdIndiscreteBoolFibreRel (range sec) := by
    refine isRelClique_iff.mpr ?_
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    exact mem_natProdIndiscreteBoolFibreRel_iff.mpr fun hmn ↦ hne (congrArg sec hmn)
  exact (Set.infinite_range_of_injective hinj) (hasFiniteCliques_iff.mp hfin (range sec) hclique)
/-- The non-$T_1$ limit-point-compact space `ℕ × WithTopology Bool ⊤` fails `FiniteCliqueSpace`. -/
theorem not_finiteCliqueSpace_nat_prod_indiscreteBool :
    ¬ FiniteCliqueSpace (ℕ × WithTopology Bool ⊤) := fun h ↦
  not_hasFiniteCliques_natProdIndiscreteBoolFibreRel
    (finiteCliqueSpace_iff.mp h isClosedOrthogonality_natProdIndiscreteBoolFibreRel)
/-- There exists a limit-point-compact topological space that fails `FiniteCliqueSpace` (witnessed
by discrete $\mathbb{N}$ crossed with the two-point indiscrete space). -/
theorem exists_limitPointCompactSpace_not_finiteCliqueSpace :
    ∃ (X : Type) (tX : TopologicalSpace X),
      @LimitPointCompactSpace X tX ∧ ¬ @FiniteCliqueSpace X tX :=
  ⟨ℕ × WithTopology Bool ⊤, inferInstance,
    limitPointCompactSpace_nat_prod_indiscreteBool, not_finiteCliqueSpace_nat_prod_indiscreteBool⟩

end NonT1Counterexample

/-! ### 4. Open questions on bounded cliques, $\omega$-limit points, and open chromatic number -/

section OpenQuestions

/-- Main open question ($T_1$ formulation): does there exist a countably compact $T_1$ space in
universe `u` carrying a closed orthogonality relation with finite but unbounded cliques? -/
def CountablyCompactUnboundedCliquesQuestion : Prop :=
  ∃ (X : Type u) (tX : TopologicalSpace X),
    @T1Space X tX ∧ @CountablyCompactSpace X tX ∧
      ∃ R : Set (X × X), @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R
lemma countablyCompactUnboundedCliquesQuestion_def :
    CountablyCompactUnboundedCliquesQuestion.{u} =
      ∃ (X : Type u) (tX : TopologicalSpace X), @T1Space X tX ∧ @CountablyCompactSpace X tX ∧
        ∃ R : Set (X × X),
          @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R := by rfl
@[simp, grind =] theorem countablyCompactUnboundedCliquesQuestion_iff :
    CountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X), @T1Space X tX ∧ @CountablyCompactSpace X tX ∧
        ∃ R : Set (X × X),
          @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R := by rfl
/-- Equivalent space-class formulation of `CountablyCompactUnboundedCliquesQuestion`: since every
countably compact space has finite cliques, it asks for a countably compact $T_1$ space failing
`BoundedCliqueSpace`. -/
theorem countablyCompactUnboundedCliquesQuestion_iff_not_boundedCliqueSpace :
    CountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X),
        @T1Space X tX ∧ @CountablyCompactSpace X tX ∧ ¬ @BoundedCliqueSpace X tX := by
  rw [countablyCompactUnboundedCliquesQuestion_iff]
  refine ⟨fun ⟨X, tX, hT1, hcc, R, hR, _, hnb⟩ ↦ ?_, fun ⟨X, tX, hT1, hcc, hnb⟩ ↦ ?_⟩
  · let _ : TopologicalSpace X := tX
    exact ⟨X, tX, hT1, hcc, fun hb ↦ hnb (boundedCliqueSpace_iff.mp hb hR)⟩
  · let _ : TopologicalSpace X := tX
    have : CountablyCompactSpace X := hcc
    have hfc : FiniteCliqueSpace X := inferInstance
    rw [boundedCliqueSpace_iff] at hnb; push Not at hnb
    obtain ⟨R, hR, hRnb⟩ := hnb
    exact ⟨X, tX, hT1, hcc, R, hR, finiteCliqueSpace_iff.mp hfc hR, hRnb⟩

/-- Hausdorff formulation of the main open question: does there exist a countably compact Hausdorff
space in universe `u` carrying a closed orthogonality relation with finite but unbounded cliques? -/
def HausdorffCountablyCompactUnboundedCliquesQuestion : Prop :=
  ∃ (X : Type u) (tX : TopologicalSpace X),
    @T2Space X tX ∧ @CountablyCompactSpace X tX ∧
      ∃ R : Set (X × X), @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R
lemma hausdorffCountablyCompactUnboundedCliquesQuestion_def :
    HausdorffCountablyCompactUnboundedCliquesQuestion.{u} =
      ∃ (X : Type u) (tX : TopologicalSpace X), @T2Space X tX ∧ @CountablyCompactSpace X tX ∧
        ∃ R : Set (X × X),
          @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R := by rfl
@[simp, grind =] theorem hausdorffCountablyCompactUnboundedCliquesQuestion_iff :
    HausdorffCountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X), @T2Space X tX ∧ @CountablyCompactSpace X tX ∧
        ∃ R : Set (X × X),
          @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R := by rfl
/-- Equivalent space-class formulation of `HausdorffCountablyCompactUnboundedCliquesQuestion`. -/
theorem hausdorffCountablyCompactUnboundedCliquesQuestion_iff_not_boundedCliqueSpace :
    HausdorffCountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X),
        @T2Space X tX ∧ @CountablyCompactSpace X tX ∧ ¬ @BoundedCliqueSpace X tX := by
  rw [hausdorffCountablyCompactUnboundedCliquesQuestion_iff]
  refine ⟨fun ⟨X, tX, hT2, hcc, R, hR, _, hnb⟩ ↦ ?_, fun ⟨X, tX, hT2, hcc, hnb⟩ ↦ ?_⟩
  · let _ : TopologicalSpace X := tX
    exact ⟨X, tX, hT2, hcc, fun hb ↦ hnb (boundedCliqueSpace_iff.mp hb hR)⟩
  · let _ : TopologicalSpace X := tX
    have : CountablyCompactSpace X := hcc
    have hfc : FiniteCliqueSpace X := inferInstance
    rw [boundedCliqueSpace_iff] at hnb; push Not at hnb
    obtain ⟨R, hR, hRnb⟩ := hnb
    exact ⟨X, tX, hT2, hcc, R, hR, finiteCliqueSpace_iff.mp hfc hR, hRnb⟩
/-- A positive answer to the Hausdorff formulation implies a positive answer to the $T_1$
formulation. -/
theorem HausdorffCountablyCompactUnboundedCliquesQuestion.countablyCompactUnboundedCliquesQuestion
    (h : HausdorffCountablyCompactUnboundedCliquesQuestion.{u}) :
    CountablyCompactUnboundedCliquesQuestion.{u} := by
  obtain ⟨X, tX, hT2, hcc, R, hR, hfin, hnb⟩ :=
    hausdorffCountablyCompactUnboundedCliquesQuestion_iff.mp h
  let _ : TopologicalSpace X := tX
  have : T2Space X := hT2
  exact countablyCompactUnboundedCliquesQuestion_iff.mpr
    ⟨X, tX, inferInstance, hcc, R, hR, hfin, hnb⟩

/-- Non-$T_1$ necessity question: in an arbitrary (not necessarily $T_1$) topological space, is
$\omega$-limit point compactness necessary for `FiniteCliqueSpace`? -/
def FiniteCliqueImpliesOmegaLimitPointQuestion : Prop :=
  ∀ (X : Type u) (tX : TopologicalSpace X),
    @FiniteCliqueSpace X tX → @OmegaLimitPointCompactSpace X tX
lemma finiteCliqueImpliesOmegaLimitPointQuestion_def :
    FiniteCliqueImpliesOmegaLimitPointQuestion.{u} =
      ∀ (X : Type u) (tX : TopologicalSpace X),
        @FiniteCliqueSpace X tX → @OmegaLimitPointCompactSpace X tX := by rfl
@[simp, grind =] theorem finiteCliqueImpliesOmegaLimitPointQuestion_iff :
    FiniteCliqueImpliesOmegaLimitPointQuestion.{u} ↔
      ∀ (X : Type u) (tX : TopologicalSpace X),
        @FiniteCliqueSpace X tX → @OmegaLimitPointCompactSpace X tX := by rfl
/-- Under `FiniteCliqueImpliesOmegaLimitPointQuestion`, `FiniteCliqueSpace` and
`OmegaLimitPointCompactSpace` are equivalent for every topological space in universe `u`. -/
theorem FiniteCliqueImpliesOmegaLimitPointQuestion.finiteCliqueSpace_iff
    (h : FiniteCliqueImpliesOmegaLimitPointQuestion.{u}) (X : Type u) [TopologicalSpace X] :
    FiniteCliqueSpace X ↔ OmegaLimitPointCompactSpace X :=
  ⟨fun hfc ↦ finiteCliqueImpliesOmegaLimitPointQuestion_iff.mp h X inferInstance hfc,
    fun _ ↦ finiteCliqueSpace_of_omegaLimitPointCompactSpace⟩

/-- Non-$T_1$ unbounded-clique question: does there exist an $\omega$-limit point compact space in
universe `u` hosting a closed orthogonality (equivalently, closed irreflexive relation) with
cliques of arbitrary finite size? -/
def OmegaLimitPointUnboundedCliquesQuestion : Prop :=
  ∃ (X : Type u) (tX : TopologicalSpace X),
    @OmegaLimitPointCompactSpace X tX ∧
      ∃ R : Set (X × X), @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R
lemma omegaLimitPointUnboundedCliquesQuestion_def :
    OmegaLimitPointUnboundedCliquesQuestion.{u} =
      ∃ (X : Type u) (tX : TopologicalSpace X), @OmegaLimitPointCompactSpace X tX ∧
        ∃ R : Set (X × X),
          @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R := by rfl
@[simp, grind =] theorem omegaLimitPointUnboundedCliquesQuestion_iff :
    OmegaLimitPointUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X), @OmegaLimitPointCompactSpace X tX ∧
        ∃ R : Set (X × X),
          @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R := by rfl
/-- Equivalence of `OmegaLimitPointUnboundedCliquesQuestion` with the directed closed-irreflexive
relation formulation via symmetrization. -/
theorem omegaLimitPointUnboundedCliquesQuestion_iff_exists_isClosed_irrefl :
    OmegaLimitPointUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X), @OmegaLimitPointCompactSpace X tX ∧
        ∃ R : Set (X × X), @IsClosed (X × X) (@instTopologicalSpaceProd X X tX tX) R ∧
          (∀ x : X, (x, x) ∉ R) ∧ ¬ HasBoundedCliques (symmetrizeRel R) := by
  rw [omegaLimitPointUnboundedCliquesQuestion_iff]
  refine ⟨fun ⟨X, tX, hom, R, hR, _, hnb⟩ ↦ ?_, fun ⟨X, tX, hom, R, hcl, hirr, hnb⟩ ↦ ?_⟩
  · let _ : TopologicalSpace X := tX
    refine ⟨X, tX, hom, R, hR.isClosed, hR.irrefl, ?_⟩
    rwa [hR.isOrthogonalityRel.symmetrizeRel_eq]
  · let _ : TopologicalSpace X := tX
    have : OmegaLimitPointCompactSpace X := hom
    have hfc : FiniteCliqueSpace X := finiteCliqueSpace_of_omegaLimitPointCompactSpace
    have hR : IsClosedOrthogonality (symmetrizeRel R) :=
      isClosedOrthogonality_symmetrizeRel hcl hirr
    exact ⟨X, tX, hom, symmetrizeRel R, hR, finiteCliqueSpace_iff.mp hfc hR, hnb⟩
/-- A positive answer to `CountablyCompactUnboundedCliquesQuestion` implies a positive answer to
the non-$T_1$ `OmegaLimitPointUnboundedCliquesQuestion`. -/
theorem CountablyCompactUnboundedCliquesQuestion.omegaLimitPointUnboundedCliquesQuestion
    (h : CountablyCompactUnboundedCliquesQuestion.{u}) :
    OmegaLimitPointUnboundedCliquesQuestion.{u} := by
  obtain ⟨X, tX, -, hcc, R, hR, hfin, hnb⟩ :=
    countablyCompactUnboundedCliquesQuestion_iff.mp h
  let _ : TopologicalSpace X := tX
  have : CountablyCompactSpace X := hcc
  exact omegaLimitPointUnboundedCliquesQuestion_iff.mpr
    ⟨X, tX, omegaLimitPointCompactSpace_of_countablyCompactSpace, R, hR, hfin, hnb⟩

/-- Open chromatic strictness question: is the implication
`FiniteOpenChromaticSpace X → BoundedCliqueSpace X` strict? -/
def FiniteOpenChromaticStrictQuestion : Prop :=
  ∃ (X : Type u) (tX : TopologicalSpace X),
    @BoundedCliqueSpace X tX ∧ ¬ @FiniteOpenChromaticSpace X tX
lemma finiteOpenChromaticStrictQuestion_def :
    FiniteOpenChromaticStrictQuestion.{u} =
      ∃ (X : Type u) (tX : TopologicalSpace X),
        @BoundedCliqueSpace X tX ∧ ¬ @FiniteOpenChromaticSpace X tX := by rfl
@[simp, grind =] theorem finiteOpenChromaticStrictQuestion_iff :
    FiniteOpenChromaticStrictQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X),
        @BoundedCliqueSpace X tX ∧ ¬ @FiniteOpenChromaticSpace X tX := by rfl
/-- Relation-level characterization of `FiniteOpenChromaticStrictQuestion` via
$\chi_{\mathrm{op}}(R) = \top$. -/
theorem finiteOpenChromaticStrictQuestion_iff_exists_openChromaticNumber_eq_top :
    FiniteOpenChromaticStrictQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X), @BoundedCliqueSpace X tX ∧
        ∃ R : Set (X × X), @IsClosedOrthogonality X tX R ∧ @openChromaticNumber X tX R = ⊤ := by
  rw [finiteOpenChromaticStrictQuestion_iff]
  refine ⟨fun ⟨X, tX, hb, hnf⟩ ↦ ?_, fun ⟨X, tX, hb, R, hR, htop⟩ ↦ ?_⟩
  · let _ : TopologicalSpace X := tX
    rw [finiteOpenChromaticSpace_iff] at hnf; push Not at hnf
    obtain ⟨R, hR, htop⟩ := hnf
    exact ⟨X, tX, hb, R, hR, top_unique htop⟩
  · let _ : TopologicalSpace X := tX
    exact ⟨X, tX, hb, fun hf ↦ (lt_irrefl (⊤ : ℕ∞)) (htop ▸ finiteOpenChromaticSpace_iff.mp hf hR)⟩

end OpenQuestions

/-! ### 5. Dichotomy between unbounded cliques and finite productivity of `BoundedCliqueSpace` -/

section Dichotomy

/-- Exact equivalence between the negation of `CountablyCompactUnboundedCliquesQuestion.{u}` and
the coincidence of `BoundedCliqueSpace` with `CountablyCompactSpace` on all $T_1$ spaces. -/
theorem not_countablyCompactUnboundedCliquesQuestion_iff_forall_boundedCliqueSpace_iff :
    ¬ CountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∀ (X : Type u) (tX : TopologicalSpace X),
        @T1Space X tX → (@BoundedCliqueSpace X tX ↔ @CountablyCompactSpace X tX) := by
  rw [countablyCompactUnboundedCliquesQuestion_iff_not_boundedCliqueSpace]; push Not
  refine ⟨fun h X tX hT1 ↦ ?_, fun h X tX hT1 hcc ↦ (h X tX hT1).mpr hcc⟩
  let _ : TopologicalSpace X := tX
  have : T1Space X := hT1
  exact ⟨fun hb ↦
      have : BoundedCliqueSpace X := hb
      finiteCliqueSpace_iff_countablyCompactSpace.mp inferInstance,
    h X tX hT1⟩
/-- Dichotomy for $T_1$ spaces: either `CountablyCompactUnboundedCliquesQuestion.{u}` has a
positive answer, or `BoundedCliqueSpace` coincides with `CountablyCompactSpace` for all $T_1$
spaces in universe `u`. -/
theorem countablyCompactUnboundedCliquesQuestion_or_forall_boundedCliqueSpace_iff :
    CountablyCompactUnboundedCliquesQuestion.{u} ∨
      ∀ (X : Type u) (tX : TopologicalSpace X),
        @T1Space X tX → (@BoundedCliqueSpace X tX ↔ @CountablyCompactSpace X tX) := by
  by_cases hq : CountablyCompactUnboundedCliquesQuestion.{u}
  · exact Or.inl hq
  · exact Or.inr
      (not_countablyCompactUnboundedCliquesQuestion_iff_forall_boundedCliqueSpace_iff.mp hq)
/-- If $X$ and $Y$ are $T_1$ spaces whose product $X \times Y$ is not countably compact, then
$X \times Y$ fails `FiniteCliqueSpace` (and hence also fails `BoundedCliqueSpace`). -/
theorem not_finiteCliqueSpace_prod_of_not_countablyCompactSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
    (hprod : ¬ CountablyCompactSpace (X × Y)) : ¬ FiniteCliqueSpace (X × Y) := fun hfc ↦
  hprod (finiteCliqueSpace_iff_countablyCompactSpace.mp hfc)
/-- Unconditional dichotomy (under standard Lean axioms) via the Novák--Terasaka theorem: either
  there exists a nonempty
Tychonoff countably compact space without `BoundedCliqueSpace` (answering the main open question
positively), or there exist two nonempty Tychonoff spaces with `BoundedCliqueSpace` whose product
fails even `FiniteCliqueSpace` (so `BoundedCliqueSpace` is not finitely productive under standard
Lean axioms). -/
theorem exists_t35Space_not_boundedCliqueSpace_or_exists_not_finiteCliqueSpace_prod :
    (∃ (X : Type) (tX : TopologicalSpace X),
      @T35Space X tX ∧ Nonempty X ∧ @CountablyCompactSpace X tX ∧ ¬ @BoundedCliqueSpace X tX) ∨
    (∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
      @T35Space X tX ∧ @T35Space Y tY ∧ Nonempty X ∧ Nonempty Y ∧
      @BoundedCliqueSpace X tX ∧ @BoundedCliqueSpace Y tY ∧
      ¬ @FiniteCliqueSpace (X × Y) (@instTopologicalSpaceProd X Y tX tY)) := by
  obtain ⟨X, Y, tX, tY, hT35X, hT35Y, hneX, hneY, hccX, hccY, hnotPseudo⟩ :=
    exists_countablyCompactSpace_not_isPseudocompact_prod
  let _ : TopologicalSpace X := tX
  let _ : TopologicalSpace Y := tY
  have : T35Space X := hT35X
  have : T35Space Y := hT35Y
  by_cases hbX : BoundedCliqueSpace X
  · by_cases hbY : BoundedCliqueSpace Y
    · refine Or.inr ⟨X, Y, tX, tY, hT35X, hT35Y, hneX, hneY, hbX, hbY, ?_⟩
      apply not_finiteCliqueSpace_prod_of_not_countablyCompactSpace
      intro hccProd
      have : CountablyCompactSpace (X × Y) := hccProd
      exact hnotPseudo inferInstance
    · exact Or.inl ⟨Y, tY, hT35Y, hneY, hccY, hbY⟩
  · exact Or.inl ⟨X, tX, hT35X, hneX, hccX, hbX⟩

end Dichotomy

/-! ### 6. Intended-domain non-vacuity benchmarks on `[0, 1]` -/

section Benchmarks

/-- Concrete instantiation of the metric minimum-distance and $\varepsilon / 2$-ball packing
theorem on `unitIntervalFarOrthogonality` over $[0, 1]$. -/
theorem exists_pos_le_dist_unitIntervalFarOrthogonality :
    ∃ ε > 0, (∃ p ∈ unitIntervalFarOrthogonality.rel, dist p.1 p.2 = ε) ∧
      (∀ ⦃x y : unitInterval⦄, (x, y) ∈ unitIntervalFarOrthogonality.rel → ε ≤ dist x y) ∧
      ∀ A : Set unitInterval, IsRelClique unitIntervalFarOrthogonality.rel A →
        A.Pairwise fun x y ↦ Disjoint (Metric.ball x (ε / 2)) (Metric.ball y (ε / 2)) :=
  exists_pos_le_dist_of_isClosedOrthogonality_nonempty
    unitIntervalFarOrthogonality.isClosedOrthogonality nonempty_unitIntervalFarOrthogonality
/-- Concrete instantiation of the totally bounded uniform-space entourage discreteness bound on
`unitIntervalFarOrthogonality.relᶜ` over $[0, 1]$. -/
theorem exists_encard_le_entourageDiscrete_unitIntervalFarOrthogonality :
    ∃ n : ℕ, ∀ A : Set unitInterval,
      IsEntourageDiscrete unitIntervalFarOrthogonality.relᶜ A → A.encard ≤ n :=
  exists_encard_le_of_totallyBounded_entourage isCompact_univ.totallyBounded
    unitIntervalFarOrthogonality.isClosedOrthogonality.compl_mem_uniformity

end Benchmarks

end Papers.arxiv_2608_13320

end
