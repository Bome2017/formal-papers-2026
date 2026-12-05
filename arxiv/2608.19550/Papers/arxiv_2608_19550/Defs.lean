module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Weak Arcs, Weak Caps, Balanced Quasi-Arcs, and Coordinate Support Strata

Foundational projective-geometric definitions and structural results for weak arcs, weak caps,
simplex edges, balanced quasi-arcs, general lines and hyperplanes, and Hamming-weight support
strata in $\mathrm{PG}(n, F)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.PG`, `Papers.arxiv_2608_19550.fundamentalPoint`: standard
  projective space $\mathrm{PG}(n, F) = \mathbb{P}_F(F^{n+1})$ and its standard fundamental points
  $P_i = [e_i]$, together with injectivity, projective independence
  (`independent_fundamentalPoint`), and spanning (`span_range_fundamentalPoint`).
* `Papers.arxiv_2608_19550.IsProjectiveLine`, `Papers.arxiv_2608_19550.IsHyperplane`,
  `Papers.arxiv_2608_19550.IsGeneralLine`, `Papers.arxiv_2608_19550.IsGeneralHyperplane`:
  projective lines, hyperplanes, and general lines/hyperplanes avoiding a family of fundamental
  points, with linear-equivalence invariance (`Projectivization.mapEquiv`,
  `Projectivization.Subspace.map`, `Projectivization.Subspace.comap`).
* `Papers.arxiv_2608_19550.coordHyperplane`: coordinate hyperplanes $\sum_i a_i X_i = 0$ in
  $\mathrm{PG}(n, F)$, characterization of general hyperplanes via nowhere-zero coefficient tuples
  (`isGeneralHyperplane_fundamentalPoint_iff`), projective uniqueness up to unit scaling
  (`coordHyperplane_eq_coordHyperplane_iff`), and the exact count $(q - 1)^n$ over a finite field
  (`ncard_generalHyperplanes`).
* `Papers.arxiv_2608_19550.IsWeakArc`, `Papers.arxiv_2608_19550.IsWeakCap`,
  `Papers.arxiv_2608_19550.simplexEdges`, `Papers.arxiv_2608_19550.edgeInterior`,
  `Papers.arxiv_2608_19550.IsBalancedQuasiArc`: weak arcs, weak caps, fundamental simplex edges
  and open edge interiors, and balanced quasi-arcs of parameter $a$, together with monotonicity,
  fundamental-point union invariance, planar weak-cap/weak-arc equivalence
  (`isWeakCap_iff_isWeakArc_pg_two`), arc-implies-weak-arc (`isWeakArc_of_inGeneralPosition`),
  a concrete planar weak arc in $\mathrm{PG}(2, \mathbb{F}_3)$ not in general position
  (`exists_isWeakArc_not_inGeneralPosition`), pairwise disjointness and $(q - 1)$-cardinality of
  edge interiors, and the exact cardinality $m + \binom{m}{2} a$ of balanced quasi-arcs
  (`IsBalancedQuasiArc.finite_and_ncard`).
* `Papers.arxiv_2608_19550.pointSupport`, `Papers.arxiv_2608_19550.supportSize`,
  `Papers.arxiv_2608_19550.supportStratum`: coordinate support $J(Q)$, support size
  $j(Q) = |J(Q)|$, characterizations of $j(Q) = 1$ (fundamental points) and $j(Q) = 2$ (open
  simplex edge interiors), and Hamming strata $\Omega_j$ of exact size
  $\binom{n+1}{j}(q - 1)^{j - 1}$ (`card_supportStratum`), specialized to $\mathrm{PG}(3, F)$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):

* Section 1.2 (Weak arcs, Definition 1, general hyperplanes, arcs vs. weak arcs, balanced
  quasi-arcs) and Section 1.3 (weak caps): `IsWeakArc`, `IsWeakCap`, `IsGeneralHyperplane`,
  `IsGeneralLine`, `simplexEdges`, `edgeInterior`, `IsBalancedQuasiArc`,
  `isWeakArc_of_inGeneralPosition`, `exists_isWeakArc_not_inGeneralPosition`,
  `IsBalancedQuasiArc.finite_and_ncard`.
* Section 2.1.1 (: fundamental points, general hyperplane count $(q - 1)^n$,
  point support $J(Q)$ and support size $j(Q)$): `PG`, `fundamentalPoint`, `coordHyperplane`,
  `isGeneralHyperplane_fundamentalPoint_iff`, `ncard_generalHyperplanes`, `pointSupport`,
  `supportSize`, `supportSize_eq_one_iff`, `supportSize_eq_two_iff`.
* Section 2.3 (: spatial weak caps vs. planar weak arcs):
  `IsWeakCap`, `isWeakCap_iff_isWeakArc_pg_two`, `isWeakCap_iff_forall_three`.
* Section 4.3 (: Hamming strata $\Omega_j$ and their
  cardinalities in $\mathrm{PG}(3, q)$): `supportStratum`, `card_supportStratum`,
  `card_supportStratum_three_one`, `card_supportStratum_three_two`,
  `card_supportStratum_three_three`, `card_supportStratum_three_four`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### Standard Projective Space and the Fundamental Simplex -/

section FundamentalSimplex

/-- Standard $n$-dimensional projective space $\mathrm{PG}(n, F) = \mathbb{P}_F(F^{n+1})$ over a
field $F$. -/
abbrev PG (n : ℕ) (F : Type*) [Field F] : Type _ :=
  Projectivization F (Fin (n + 1) → F)

/-- The $i$-th standard basis vector `Pi.single i 1` in $F^{n+1}$ is nonzero. -/
theorem pi_single_one_ne_zero {n : ℕ} {F : Type*} [Field F] (i : Fin (n + 1)) :
    (Pi.single i (1 : F) : Fin (n + 1) → F) ≠ 0 :=
  fun h ↦ one_ne_zero (α := F)
    (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congr_fun h i)

/-- The $i$-th standard fundamental point $P_i = [e_i]$ in $\mathrm{PG}(n, F)$, represented by the
standard basis vector `Pi.single i 1`. -/
@[expose] def fundamentalPoint (n : ℕ) (F : Type*) [Field F] (i : Fin (n + 1)) : PG n F :=
  Projectivization.mk F (Pi.single i (1 : F)) (pi_single_one_ne_zero i)

/-- Explicit unfolding of `fundamentalPoint` in homogeneous coordinates. -/
theorem fundamentalPoint_def (n : ℕ) (F : Type*) [Field F] (i : Fin (n + 1)) :
    fundamentalPoint n F i =
      Projectivization.mk F (Pi.single i (1 : F) : Fin (n + 1) → F)
        (pi_single_one_ne_zero i) := rfl

/-- The $j$-th coordinate of any chosen representative `(fundamentalPoint n F i).rep` vanishes if
and only if $j \neq i$. -/
theorem rep_fundamentalPoint_apply_eq_zero_iff {n : ℕ} {F : Type*} [Field F]
    (i j : Fin (n + 1)) :
    (fundamentalPoint n F i).rep j = 0 ↔ j ≠ i := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F
    (Pi.single i (1 : F) : Fin (n + 1) → F) (pi_single_one_ne_zero i)
  have hj : (fundamentalPoint n F i).rep j = (c : F) * (Pi.single i (1 : F) : Fin (n + 1) → F) j :=
    by simpa [fundamentalPoint_def, Units.smul_def] using (congr_fun hc j).symm
  rw [hj, mul_eq_zero, or_iff_right c.ne_zero, Pi.single_apply, ite_eq_right_iff]
  exact ⟨fun h hji ↦ one_ne_zero (h hji), fun hne hji ↦ (hne hji).elim⟩

@[simp]
theorem rep_fundamentalPoint_self_ne_zero {n : ℕ} {F : Type*} [Field F] (i : Fin (n + 1)) :
    (fundamentalPoint n F i).rep i ≠ 0 := by
  rw [ne_eq, rep_fundamentalPoint_apply_eq_zero_iff, not_not]

/-- The assignment $i \mapsto P_i$ of fundamental points in $\mathrm{PG}(n, F)$ is injective. -/
theorem injective_fundamentalPoint (n : ℕ) (F : Type*) [Field F] :
    Function.Injective (fundamentalPoint n F) := fun i j hij ↦ by
  have hi : (fundamentalPoint n F j).rep i ≠ 0 := hij ▸ rep_fundamentalPoint_self_ne_zero i
  exact of_not_not ((rep_fundamentalPoint_apply_eq_zero_iff j i).not.mp hi)

@[simp, grind =]
theorem fundamentalPoint_inj {n : ℕ} {F : Type*} [Field F] {i j : Fin (n + 1)} :
    fundamentalPoint n F i = fundamentalPoint n F j ↔ i = j :=
  (injective_fundamentalPoint n F).eq_iff

private lemma linearIndependent_pi_single_one (n : ℕ) (F : Type*) [Field F] :
    LinearIndependent F (fun i : Fin (n + 1) ↦ (Pi.single i (1 : F) : Fin (n + 1) → F)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  simpa [Pi.single_apply, hi] using congr_fun hc i

/-- The fundamental points $P_0, \ldots, P_n$ in $\mathrm{PG}(n, F)$ are projectively
independent. -/
theorem independent_fundamentalPoint (n : ℕ) (F : Type*) [Field F] :
    Projectivization.Independent (fundamentalPoint n F) :=
  Projectivization.Independent.mk
    (fun i : Fin (n + 1) ↦ (Pi.single i (1 : F) : Fin (n + 1) → F))
    pi_single_one_ne_zero (linearIndependent_pi_single_one n F)

/-- The fundamental points $P_0, \ldots, P_n$ in $\mathrm{PG}(n, F)$ lie in $m$-general position
for every $m \in \mathbb{N}$. -/
theorem inGeneralPosition_fundamentalPoint (n m : ℕ) (F : Type*) [Field F] :
    Projectivization.InGeneralPosition m (fundamentalPoint n F) :=
  fun _ _ ↦ (independent_fundamentalPoint n F).comp_injective Subtype.val_injective

/-- The fundamental points $P_0, \ldots, P_n$ projectively span $\mathrm{PG}(n, F)$. -/
theorem span_range_fundamentalPoint (n : ℕ) (F : Type*) [Field F] :
    Projectivization.Subspace.span (Set.range (fundamentalPoint n F)) = ⊤ := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_span, Projectivization.Subspace.submodule.map_top,
    eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin (n + 1), v i • (Pi.single i (1 : F) : Fin (n + 1) → F) := by
    ext j; simp [Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (fundamentalPoint n F i) ?_
  refine Submodule.mem_iSup_of_mem (Set.mem_range_self i) ?_
  exact Submodule.smul_mem _ (v i) (Submodule.mem_span_singleton_self _)

end FundamentalSimplex

/-! ### Projective Lines, Hyperplanes, General Lines, and General Hyperplanes -/

section LinesAndHyperplanes

variable {F V W ι : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- A projective subspace $L \subseteq \mathbb{P}_F(V)$ is a projective line when its underlying
vector subspace has dimension $2$. -/
@[expose] def IsProjectiveLine (L : Projectivization.Subspace F V) : Prop :=
  Module.finrank F L.submodule = 2

/-- Explicit unfolding of `IsProjectiveLine`. -/
theorem isProjectiveLine_def (L : Projectivization.Subspace F V) :
    IsProjectiveLine L = (Module.finrank F L.submodule = 2) := rfl

@[grind =]
theorem isProjectiveLine_iff {L : Projectivization.Subspace F V} :
    IsProjectiveLine L ↔ Module.finrank F L.submodule = 2 := Iff.rfl

@[simp, grind =]
theorem isProjectiveLine_joinLine_iff {p q : Projectivization F V} :
    IsProjectiveLine (Projectivization.joinLine p q) ↔ p ≠ q :=
  Projectivization.finrank_submodule_joinLine_eq_two_iff

/-- A projective subspace $H \subseteq \mathbb{P}_F(V)$ is a hyperplane when
$\dim_F(H) + 1 = \dim_F(V)$. -/
@[expose] def IsHyperplane (H : Projectivization.Subspace F V) : Prop :=
  Module.finrank F H.submodule + 1 = Module.finrank F V

/-- Explicit unfolding of `IsHyperplane`. -/
theorem isHyperplane_def (H : Projectivization.Subspace F V) :
    IsHyperplane H = (Module.finrank F H.submodule + 1 = Module.finrank F V) := rfl

@[grind =]
theorem isHyperplane_iff {H : Projectivization.Subspace F V} :
    IsHyperplane H ↔ Module.finrank F H.submodule + 1 = Module.finrank F V := Iff.rfl

/-- A projective line $L$ is general with respect to $P : \iota \to \mathbb{P}_F(V)$ if it avoids
all points $P_i$. -/
@[expose]
def IsGeneralLine (P : ι → Projectivization F V) (L : Projectivization.Subspace F V) : Prop :=
  IsProjectiveLine L ∧ ∀ i, P i ∉ L

/-- Explicit unfolding of `IsGeneralLine`. -/
theorem isGeneralLine_def (P : ι → Projectivization F V) (L : Projectivization.Subspace F V) :
    IsGeneralLine P L = (IsProjectiveLine L ∧ ∀ i, P i ∉ L) := rfl

@[grind =]
theorem isGeneralLine_iff {P : ι → Projectivization F V} {L : Projectivization.Subspace F V} :
    IsGeneralLine P L ↔ IsProjectiveLine L ∧ ∀ i, P i ∉ L := Iff.rfl

/-- A hyperplane $H$ is general with respect to $P : \iota \to \mathbb{P}_F(V)$ if it avoids all
points $P_i$. -/
@[expose] def IsGeneralHyperplane (P : ι → Projectivization F V)
    (H : Projectivization.Subspace F V) : Prop :=
  IsHyperplane H ∧ ∀ i, P i ∉ H

/-- Explicit unfolding of `IsGeneralHyperplane`. -/
theorem isGeneralHyperplane_def (P : ι → Projectivization F V)
    (H : Projectivization.Subspace F V) :
    IsGeneralHyperplane P H = (IsHyperplane H ∧ ∀ i, P i ∉ H) := rfl

@[grind =]
theorem isGeneralHyperplane_iff {P : ι → Projectivization F V}
    {H : Projectivization.Subspace F V} :
    IsGeneralHyperplane P H ↔ IsHyperplane H ∧ ∀ i, P i ∉ H := Iff.rfl

@[simp]
theorem comap_eq_map_symm (e : V ≃ₗ[F] W) (N : Projectivization.Subspace F W) :
    Projectivization.Subspace.comap e.toLinearMap e.injective N =
      Projectivization.Subspace.map e.symm.toLinearMap e.symm.injective N := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_comap, Projectivization.Subspace.submodule_map]
  ext v
  exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, fun ⟨w, hw, hwv⟩ ↦ hwv ▸ by simpa using hw⟩

@[simp, grind =]
theorem isProjectiveLine_map_iff (e : V ≃ₗ[F] W) {L : Projectivization.Subspace F V} :
    IsProjectiveLine (Projectivization.Subspace.map e.toLinearMap e.injective L) ↔
      IsProjectiveLine L := by
  rw [isProjectiveLine_iff, isProjectiveLine_iff, Projectivization.Subspace.submodule_map,
    LinearEquiv.finrank_map_eq]

@[grind =]
theorem isProjectiveLine_comap_iff (e : V ≃ₗ[F] W) {L : Projectivization.Subspace F W} :
    IsProjectiveLine (Projectivization.Subspace.comap e.toLinearMap e.injective L) ↔
      IsProjectiveLine L := by
  rw [comap_eq_map_symm, isProjectiveLine_map_iff]

@[simp, grind =]
theorem isHyperplane_map_iff (e : V ≃ₗ[F] W) {H : Projectivization.Subspace F V} :
    IsHyperplane (Projectivization.Subspace.map e.toLinearMap e.injective H) ↔ IsHyperplane H := by
  rw [isHyperplane_iff, isHyperplane_iff, Projectivization.Subspace.submodule_map,
    LinearEquiv.finrank_map_eq, e.finrank_eq]

@[grind =]
theorem isHyperplane_comap_iff (e : V ≃ₗ[F] W) {H : Projectivization.Subspace F W} :
    IsHyperplane (Projectivization.Subspace.comap e.toLinearMap e.injective H) ↔
      IsHyperplane H := by
  rw [comap_eq_map_symm, isHyperplane_map_iff]

@[simp, grind =]
theorem isGeneralLine_map_iff (e : V ≃ₗ[F] W) {P : ι → Projectivization F V}
    {L : Projectivization.Subspace F V} :
    IsGeneralLine (Projectivization.mapEquiv e ∘ P)
      (Projectivization.Subspace.map e.toLinearMap e.injective L) ↔ IsGeneralLine P L := by
  rw [isGeneralLine_iff, isGeneralLine_iff, isProjectiveLine_map_iff]
  refine and_congr_right' (forall_congr' fun i ↦ not_congr ?_)
  change Projectivization.mapEquiv e (P i) ∈
    (Projectivization.Subspace.map e.toLinearMap e.injective L : Set _) ↔ P i ∈ L
  rw [Projectivization.Subspace.coe_map, Projectivization.mapEquiv_apply]
  exact (Projectivization.map_injective e.toLinearMap e.injective).mem_set_image

@[grind =]
theorem isGeneralLine_comap_iff (e : V ≃ₗ[F] W) {P : ι → Projectivization F V}
    {L : Projectivization.Subspace F W} :
    IsGeneralLine P (Projectivization.Subspace.comap e.toLinearMap e.injective L) ↔
      IsGeneralLine (Projectivization.mapEquiv e ∘ P) L := by
  rw [isGeneralLine_iff, isGeneralLine_iff, isProjectiveLine_comap_iff]
  refine and_congr_right' (forall_congr' fun i ↦ not_congr ?_)
  rw [Projectivization.Subspace.mem_comap_iff, Function.comp_apply, Projectivization.mapEquiv_apply]

@[simp, grind =]
theorem isGeneralHyperplane_map_iff (e : V ≃ₗ[F] W) {P : ι → Projectivization F V}
    {H : Projectivization.Subspace F V} :
    IsGeneralHyperplane (Projectivization.mapEquiv e ∘ P)
      (Projectivization.Subspace.map e.toLinearMap e.injective H) ↔ IsGeneralHyperplane P H := by
  rw [isGeneralHyperplane_iff, isGeneralHyperplane_iff, isHyperplane_map_iff]
  refine and_congr_right' (forall_congr' fun i ↦ not_congr ?_)
  change Projectivization.mapEquiv e (P i) ∈
    (Projectivization.Subspace.map e.toLinearMap e.injective H : Set _) ↔ P i ∈ H
  rw [Projectivization.Subspace.coe_map, Projectivization.mapEquiv_apply]
  exact (Projectivization.map_injective e.toLinearMap e.injective).mem_set_image

@[grind =]
theorem isGeneralHyperplane_comap_iff (e : V ≃ₗ[F] W) {P : ι → Projectivization F V}
    {H : Projectivization.Subspace F W} :
    IsGeneralHyperplane P (Projectivization.Subspace.comap e.toLinearMap e.injective H) ↔
      IsGeneralHyperplane (Projectivization.mapEquiv e ∘ P) H := by
  rw [isGeneralHyperplane_iff, isGeneralHyperplane_iff, isHyperplane_comap_iff]
  refine and_congr_right' (forall_congr' fun i ↦ not_congr ?_)
  rw [Projectivization.Subspace.mem_comap_iff, Function.comp_apply, Projectivization.mapEquiv_apply]

end LinesAndHyperplanes

/-! ### Coordinate Hyperplanes in $\mathrm{PG}(n, F)$ -/

section CoordHyperplanes

variable {n : ℕ} {F : Type*} [Field F]

/-- The linear functional $x \mapsto \sum_{i=0}^n a_i x_i$ on $F^{n+1}$ associated with a
coefficient tuple $a : \mathrm{Fin}(n + 1) \to F$. -/
@[expose] def coordLinearForm (a : Fin (n + 1) → F) : Module.Dual F (Fin (n + 1) → F) where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem coordLinearForm_apply (a x : Fin (n + 1) → F) :
    coordLinearForm a x = ∑ i, a i * x i := rfl

theorem coordLinearForm_single_one (a : Fin (n + 1) → F) (i : Fin (n + 1)) :
    coordLinearForm a (Pi.single i (1 : F)) = a i := by
  simp [coordLinearForm_apply, Pi.single_apply]

private lemma coordLinearForm_eq_zero_iff {a : Fin (n + 1) → F} :
    coordLinearForm a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; exact LinearMap.ext fun _ ↦ by simp⟩
  rw [← coordLinearForm_single_one a i, h]
  rfl

/-- The projective subspace in $\mathrm{PG}(n, F)$ cut out by the homogeneous linear equation
$\sum_{i=0}^n a_i X_i = 0$ (a hyperplane whenever $a \neq 0$). -/
@[expose] def coordHyperplane (a : Fin (n + 1) → F) :
    Projectivization.Subspace F (Fin (n + 1) → F) :=
  (LinearMap.ker (coordLinearForm a)).projectivization

/-- Explicit unfolding of `coordHyperplane` as the projectivized kernel of `coordLinearForm`. -/
theorem coordHyperplane_def (a : Fin (n + 1) → F) :
    coordHyperplane a = (LinearMap.ker (coordLinearForm a)).projectivization := rfl

@[simp, grind =]
theorem submodule_coordHyperplane (a : Fin (n + 1) → F) :
    (coordHyperplane a).submodule = LinearMap.ker (coordLinearForm a) :=
  Projectivization.Subspace.submodule.apply_symm_apply _

/-- Homogeneous-coordinate criterion for membership in `coordHyperplane a`. -/
@[simp, grind =]
theorem mem_coordHyperplane_mk_iff {a v : Fin (n + 1) → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ coordHyperplane a ↔ ∑ i, a i * v i = 0 := by
  rw [coordHyperplane_def, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
    coordLinearForm_apply]

/-- Representative-coordinate criterion for membership in `coordHyperplane a`. -/
theorem mem_coordHyperplane_iff {a : Fin (n + 1) → F} {Q : PG n F} :
    Q ∈ coordHyperplane a ↔ ∑ i, a i * Q.rep i = 0 := by
  conv_lhs => rw [← Q.mk_rep]
  exact mem_coordHyperplane_mk_iff Q.rep_ne_zero

/-- The fundamental point $P_i$ lies on `coordHyperplane a` if and only if $a_i = 0$. -/
@[simp, grind =]
theorem fundamentalPoint_mem_coordHyperplane_iff {a : Fin (n + 1) → F} (i : Fin (n + 1)) :
    fundamentalPoint n F i ∈ coordHyperplane a ↔ a i = 0 := by
  rw [fundamentalPoint_def, mem_coordHyperplane_mk_iff]; simp [Pi.single_apply]

/-- `coordHyperplane a` is a hyperplane in $\mathrm{PG}(n, F)$ if and only if $a \neq 0$. -/
@[simp, grind =]
theorem isHyperplane_coordHyperplane_iff {a : Fin (n + 1) → F} :
    IsHyperplane (coordHyperplane a) ↔ a ≠ 0 := by
  rw [isHyperplane_iff, submodule_coordHyperplane]
  have hrn := LinearMap.finrank_range_add_finrank_ker (coordLinearForm a)
  refine ⟨fun h ha ↦ ?_, fun ha ↦ ?_⟩
  · subst ha
    have hker : LinearMap.ker (coordLinearForm (0 : Fin (n + 1) → F)) = ⊤ := by ext x; simp
    rw [hker, finrank_top] at h; omega
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hsurj : Function.Surjective (coordLinearForm a) := fun c ↦
      ⟨(c * (a i)⁻¹) • Pi.single i (1 : F), by
        rw [map_smul, coordLinearForm_single_one, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hi,
          mul_one]⟩
    have hfr : Module.finrank F (LinearMap.range (coordLinearForm a)) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    omega

/-- Any nonzero coefficient tuple $a : \mathrm{Fin}(n + 1) \to F$ defines a hyperplane
`coordHyperplane a` in $\mathrm{PG}(n, F)$. -/
theorem IsHyperplane.coordHyperplane {a : Fin (n + 1) → F} (ha : a ≠ 0) :
    IsHyperplane (coordHyperplane a) :=
  isHyperplane_coordHyperplane_iff.mpr ha

/-- Every hyperplane $H$ in $\mathrm{PG}(n, F)$ is of the form `coordHyperplane a` for a nonzero
coefficient tuple $a : \mathrm{Fin}(n + 1) \to F$. -/
theorem exists_coordHyperplane_of_isHyperplane
    {H : Projectivization.Subspace F (Fin (n + 1) → F)} (hH : IsHyperplane H) :
    ∃ a : Fin (n + 1) → F, a ≠ 0 ∧ H = coordHyperplane a := by
  have hdual := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator H
  rw [isHyperplane_iff] at hH
  have hda1 : Module.finrank F H.dualAnnihilator.submodule = 1 := by omega
  rw [Projectivization.Subspace.submodule_dualAnnihilator] at hda1
  obtain ⟨⟨φ, hφ_mem⟩, hφ0, _⟩ := finrank_eq_one_iff'.mp hda1
  have hφ_ne : φ ≠ 0 := Subtype.coe_injective.ne hφ0
  let a : Fin (n + 1) → F := fun i ↦ φ (Pi.single i (1 : F))
  have hφ_eq : φ = coordLinearForm a := LinearMap.ext fun x ↦ by
    have hx : x = ∑ i : Fin (n + 1), x i • (Pi.single i (1 : F) : Fin (n + 1) → F) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum, coordLinearForm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have ha : a ≠ 0 := fun ha0 ↦ hφ_ne (by rw [hφ_eq, ha0]; exact coordLinearForm_eq_zero_iff.mpr rfl)
  refine ⟨a, ha, Projectivization.Subspace.submodule.injective ?_⟩
  rw [submodule_coordHyperplane, ← hφ_eq]
  refine Submodule.eq_of_le_of_finrank_eq
    (fun v hv ↦ LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator φ).mp hφ_mem v hv)) ?_
  have hca := isHyperplane_coordHyperplane_iff.mpr ha
  rw [isHyperplane_iff, submodule_coordHyperplane, ← hφ_eq] at hca
  omega

/-- Two coordinate subspaces `coordHyperplane a` and `coordHyperplane b` in $\mathrm{PG}(n, F)$
coincide if and only if $b$ is an $F^\times$-scalar multiple of $a$. -/
theorem coordHyperplane_eq_coordHyperplane_iff {a b : Fin (n + 1) → F} :
    coordHyperplane a = coordHyperplane b ↔ ∃ c : Fˣ, c • a = b := by
  refine ⟨fun hab ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hker : LinearMap.ker (coordLinearForm a) = LinearMap.ker (coordLinearForm b) := by
      simpa only [submodule_coordHyperplane] using
        congr_arg Projectivization.Subspace.submodule hab
    by_cases ha : a = 0
    · subst ha
      have htop : LinearMap.ker (coordLinearForm b) = ⊤ := by rw [← hker]; ext x; simp
      rw [coordLinearForm_eq_zero_iff.mp (LinearMap.ker_eq_top.mp htop)]
      exact ⟨1, one_smul Fˣ 0⟩
    · have hb : b ≠ 0 := fun hb0 ↦ coordLinearForm_eq_zero_iff.not.mpr ha <|
        LinearMap.ker_eq_top.mp (by rw [hker, hb0]; ext x; simp)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      let c : F := b i * (a i)⁻¹
      have hba : c • a = b := funext fun j ↦ by
        let y : Fin (n + 1) → F := Pi.single j (1 : F) - (a j * (a i)⁻¹) • Pi.single i (1 : F)
        have hy : y ∈ LinearMap.ker (coordLinearForm a) := by
          rw [LinearMap.mem_ker, map_sub, map_smul, coordLinearForm_single_one,
            coordLinearForm_single_one, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hi, mul_one,
            sub_self]
        have hyb : coordLinearForm b y = 0 := LinearMap.mem_ker.mp (hker ▸ hy)
        rw [map_sub, map_smul, coordLinearForm_single_one, coordLinearForm_single_one,
          smul_eq_mul, sub_eq_zero] at hyb
        simp only [Pi.smul_apply, smul_eq_mul, c]
        rw [hyb]
        ring
      have hc0 : c ≠ 0 := fun hc0 ↦ hb (by rw [hc0, zero_smul] at hba; exact hba.symm)
      exact ⟨Units.mk0 c hc0, hba⟩
  · subst hc
    apply Projectivization.Subspace.submodule.injective
    ext x
    simp only [submodule_coordHyperplane, LinearMap.mem_ker, coordLinearForm_apply, Pi.smul_apply,
      Units.smul_def, smul_eq_mul]
    have hmul : ∑ i, ((c : F) * a i) * x i = (c : F) * ∑ i, a i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, mul_eq_zero, or_iff_right c.ne_zero]

/-- A subspace $H$ of $\mathrm{PG}(n, F)$ is a general hyperplane with respect to the standard
fundamental points if and only if $H = \mathrm{coordHyperplane}(a)$ for a tuple
$a : \mathrm{Fin}(n + 1) \to F^\times$ of nonzero coefficients. -/
theorem isGeneralHyperplane_fundamentalPoint_iff
    (H : Projectivization.Subspace F (Fin (n + 1) → F)) :
    IsGeneralHyperplane (fundamentalPoint n F) H ↔
      ∃ a : Fin (n + 1) → Fˣ, H = coordHyperplane (fun i ↦ (a i : F)) := by
  refine ⟨fun ⟨hH, havoid⟩ ↦ ?_, fun ⟨a, haH⟩ ↦ ?_⟩
  · obtain ⟨b, _, rfl⟩ := exists_coordHyperplane_of_isHyperplane hH
    have hb_ne : ∀ i, b i ≠ 0 := fun i ↦
      (fundamentalPoint_mem_coordHyperplane_iff i).not.mp (havoid i)
    refine ⟨fun i ↦ Units.mk0 (b i) (hb_ne i), congr_arg coordHyperplane (funext fun i ↦ ?_)⟩
    simp
  · subst haH
    refine ⟨isHyperplane_coordHyperplane_iff.mpr fun h0 ↦ (a 0).ne_zero (congr_fun h0 0),
      fun i ↦ ?_⟩
    rw [fundamentalPoint_mem_coordHyperplane_iff]
    exact (a i).ne_zero

/-- Over a finite field $F$ of order $q$, the number of general hyperplanes in $\mathrm{PG}(n, F)$
with respect to the standard fundamental points equals $(q - 1)^n$. -/
theorem ncard_generalHyperplanes (n : ℕ) [Fintype F] :
    Set.ncard {H : Projectivization.Subspace F (Fin (n + 1) → F) |
      IsGeneralHyperplane (fundamentalPoint n F) H} = (Fintype.card F - 1) ^ n := by
  classical
  let f : (Fin n → Fˣ) →
      {H : Projectivization.Subspace F (Fin (n + 1) → F) |
        IsGeneralHyperplane (fundamentalPoint n F) H} :=
    fun u ↦ ⟨coordHyperplane (Fin.cons 1 (fun j ↦ (u j : F))),
      (isGeneralHyperplane_fundamentalPoint_iff _).mpr
        ⟨Fin.cons 1 u, congr_arg coordHyperplane (by ext i; cases i using Fin.cases <;> rfl)⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun u v huv ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := coordHyperplane_eq_coordHyperplane_iff.mp (congr_arg Subtype.val huv)
      have hc0 : (c : F) = 1 := by simpa [Units.smul_def] using congr_fun hc 0
      ext j
      simpa [Units.smul_def, hc0] using congr_fun hc j.succ
    · obtain ⟨a, rfl⟩ := (isGeneralHyperplane_fundamentalPoint_iff H).mp hH
      refine ⟨fun j ↦ (a 0)⁻¹ * a j.succ, Subtype.ext ?_⟩
      refine coordHyperplane_eq_coordHyperplane_iff.mpr ⟨a 0, funext fun i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => simp [Units.smul_def]
      | succ j =>
        simp only [Pi.smul_apply, Fin.cons_succ, Units.smul_def, smul_eq_mul, Units.val_mul,
          Units.val_inv_eq_inv_val]
        rw [← mul_assoc, mul_inv_cancel₀ (a 0).ne_zero, one_mul]
  change Nat.card {H : Projectivization.Subspace F (Fin (n + 1) → F) |
    IsGeneralHyperplane (fundamentalPoint n F) H} = (Fintype.card F - 1) ^ n
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_units]

end CoordHyperplanes

/-! ### Weak Arcs, Arcs, Weak Caps, Simplex Edges, and Balanced Quasi-Arcs -/

section WeakArcsAndQuasiArcs

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Given points $P : \iota \to \mathbb{P}_F(V)$ (`[Fintype ι]`), a subset $S$ is a weak arc with
respect to $P$ if every general hyperplane $H$ avoiding all $P_i$ meets $S$ in finitely many
points, at most $|\iota| - 1$. -/
@[expose]
def IsWeakArc [Fintype ι] (P : ι → Projectivization F V) (S : Set (Projectivization F V)) : Prop :=
  ∀ H : Projectivization.Subspace F V, IsGeneralHyperplane P H →
    ((H : Set (Projectivization F V)) ∩ S).Finite ∧
      Set.ncard ((H : Set (Projectivization F V)) ∩ S) ≤ Fintype.card ι - 1

/-- Explicit unfolding of `IsWeakArc`. -/
theorem isWeakArc_def [Fintype ι] (P : ι → Projectivization F V)
    (S : Set (Projectivization F V)) :
    IsWeakArc P S =
      (∀ H : Projectivization.Subspace F V, IsGeneralHyperplane P H →
        ((H : Set (Projectivization F V)) ∩ S).Finite ∧
          Set.ncard ((H : Set (Projectivization F V)) ∩ S) ≤ Fintype.card ι - 1) := rfl

@[grind =]
theorem isWeakArc_iff [Fintype ι] {P : ι → Projectivization F V}
    {S : Set (Projectivization F V)} :
    IsWeakArc P S ↔
      ∀ H : Projectivization.Subspace F V, IsGeneralHyperplane P H →
        ((H : Set (Projectivization F V)) ∩ S).Finite ∧
          Set.ncard ((H : Set (Projectivization F V)) ∩ S) ≤ Fintype.card ι - 1 := Iff.rfl

@[simp]
theorem isWeakArc_empty [Fintype ι] (P : ι → Projectivization F V) : IsWeakArc P ∅ :=
  fun _ _ ↦ by simp

/-- Given points $P : \iota \to \mathbb{P}_F(V)$, a subset $S$ is a weak cap with respect to $P$ if
every general line $L$ avoiding all $P_i$ meets $S$ in finitely many points, at most $2$. -/
@[expose] def IsWeakCap (P : ι → Projectivization F V) (S : Set (Projectivization F V)) : Prop :=
  ∀ L : Projectivization.Subspace F V, IsGeneralLine P L →
    ((L : Set (Projectivization F V)) ∩ S).Finite ∧
      Set.ncard ((L : Set (Projectivization F V)) ∩ S) ≤ 2

/-- Explicit unfolding of `IsWeakCap`. -/
theorem isWeakCap_def (P : ι → Projectivization F V) (S : Set (Projectivization F V)) :
    IsWeakCap P S = (∀ L : Projectivization.Subspace F V, IsGeneralLine P L →
      ((L : Set (Projectivization F V)) ∩ S).Finite ∧
        Set.ncard ((L : Set (Projectivization F V)) ∩ S) ≤ 2) := rfl

@[grind =]
theorem isWeakCap_iff {P : ι → Projectivization F V} {S : Set (Projectivization F V)} :
    IsWeakCap P S ↔ ∀ L : Projectivization.Subspace F V, IsGeneralLine P L →
      ((L : Set (Projectivization F V)) ∩ S).Finite ∧
        Set.ncard ((L : Set (Projectivization F V)) ∩ S) ≤ 2 := Iff.rfl

@[simp]
theorem isWeakCap_empty (P : ι → Projectivization F V) : IsWeakCap P ∅ :=
  fun _ _ ↦ by simp

/-- The union of all simplex edge lines $P_i \vee P_j$ ($i \neq j$) spanned by pairs of
distinct-indexed points of $P : \iota \to \mathbb{P}_F(V)$. -/
@[expose] def simplexEdges (P : ι → Projectivization F V) : Set (Projectivization F V) :=
  ⋃ (i : ι) (j : ι) (_ : i ≠ j),
    (Projectivization.joinLine (P i) (P j) : Set (Projectivization F V))

/-- Explicit unfolding of `simplexEdges`. -/
theorem simplexEdges_def (P : ι → Projectivization F V) :
    simplexEdges P =
      ⋃ (i : ι) (j : ι) (_ : i ≠ j),
        (Projectivization.joinLine (P i) (P j) : Set (Projectivization F V)) := rfl

@[grind =]
theorem mem_simplexEdges_iff {P : ι → Projectivization F V} {x : Projectivization F V} :
    x ∈ simplexEdges P ↔ ∃ i j, i ≠ j ∧ x ∈ Projectivization.joinLine (P i) (P j) := by
  simp [simplexEdges_def]

/-- The open simplex edge interior $(P_i \vee P_j) \setminus \{P_i, P_j\}$ between $P_i$ and
$P_j$. -/
@[expose] def edgeInterior (P : ι → Projectivization F V) (i j : ι) : Set (Projectivization F V) :=
  (Projectivization.joinLine (P i) (P j) : Set (Projectivization F V)) \ {P i, P j}

/-- Explicit unfolding of `edgeInterior`. -/
theorem edgeInterior_def (P : ι → Projectivization F V) (i j : ι) :
    edgeInterior P i j =
      (Projectivization.joinLine (P i) (P j) : Set (Projectivization F V)) \ {P i, P j} := rfl

@[grind =]
theorem mem_edgeInterior_iff {P : ι → Projectivization F V} {i j : ι}
    {x : Projectivization F V} :
    x ∈ edgeInterior P i j ↔
      x ∈ Projectivization.joinLine (P i) (P j) ∧ x ≠ P i ∧ x ≠ P j := by
  rw [edgeInterior_def, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  rfl

/-- `edgeInterior P i j` is symmetric in $i$ and $j$. -/
theorem edgeInterior_comm (P : ι → Projectivization F V) (i j : ι) :
    edgeInterior P i j = edgeInterior P j i := by
  rw [edgeInterior_def, edgeInterior_def, Projectivization.joinLine_comm, Set.pair_comm]

@[simp]
theorem edgeInterior_self (P : ι → Projectivization F V) (i : ι) :
    edgeInterior P i i = ∅ := by
  ext x
  simp only [mem_edgeInterior_iff, Projectivization.joinLine_self, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hx hne _
  have hmem : x.rep ∈ (P i).submodule := by
    rw [← Projectivization.Subspace.submodule_span_singleton]
    exact (Projectivization.Subspace.mem_submodule_iff _ x.rep_ne_zero).mpr (by rwa [x.mk_rep])
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact hne (by rw [← x.mk_rep, ← (P i).mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨c, hc⟩)

/-- A subset $S \subseteq \mathbb{P}_F(V)$ is a balanced quasi-arc of parameter $a$ with respect to
$P : \iota \to \mathbb{P}_F(V)$ if it is a weak arc containing every $P_i$, supported on
`simplexEdges P`, and meeting every open edge interior `edgeInterior P i j` ($i \neq j$) in
finitely many points, exactly $a$ of them. -/
@[expose] def IsBalancedQuasiArc [Fintype ι] (P : ι → Projectivization F V) (a : ℕ)
    (S : Set (Projectivization F V)) : Prop :=
  IsWeakArc P S ∧ (∀ i, P i ∈ S) ∧ S ⊆ simplexEdges P ∧
    ∀ i j, i ≠ j → (S ∩ edgeInterior P i j).Finite ∧ Set.ncard (S ∩ edgeInterior P i j) = a

/-- Explicit unfolding of `IsBalancedQuasiArc`. -/
theorem isBalancedQuasiArc_def [Fintype ι] (P : ι → Projectivization F V) (a : ℕ)
    (S : Set (Projectivization F V)) :
    IsBalancedQuasiArc P a S = (IsWeakArc P S ∧ (∀ i, P i ∈ S) ∧ S ⊆ simplexEdges P ∧
      ∀ i j, i ≠ j →
        (S ∩ edgeInterior P i j).Finite ∧ Set.ncard (S ∩ edgeInterior P i j) = a) := rfl

@[grind =]
theorem isBalancedQuasiArc_iff [Fintype ι] {P : ι → Projectivization F V} {a : ℕ}
    {S : Set (Projectivization F V)} :
    IsBalancedQuasiArc P a S ↔ IsWeakArc P S ∧ (∀ i, P i ∈ S) ∧ S ⊆ simplexEdges P ∧
      ∀ i j, i ≠ j →
        (S ∩ edgeInterior P i j).Finite ∧ Set.ncard (S ∩ edgeInterior P i j) = a := Iff.rfl

/-- Subset monotonicity of `IsWeakArc` when the ambient point set is finite. -/
theorem IsWeakArc.mono_of_finite [Fintype ι] {P : ι → Projectivization F V}
    {S₁ S₂ : Set (Projectivization F V)} (h : S₁ ⊆ S₂) (hfin : S₂.Finite)
    (hS₂ : IsWeakArc P S₂) : IsWeakArc P S₁ := fun H hH ↦
  ⟨(hS₂ H hH).1.subset (Set.inter_subset_inter_right _ h), (Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ h) (hfin.inter_of_right _)).trans (hS₂ H hH).2⟩

/-- Subset monotonicity of `IsWeakArc` in finite-dimensional projective space over a finite
field. -/
theorem IsWeakArc.mono [Finite F] [FiniteDimensional F V] [Fintype ι]
    {P : ι → Projectivization F V} {S₁ S₂ : Set (Projectivization F V)}
    (h : S₁ ⊆ S₂) (hS₂ : IsWeakArc P S₂) : IsWeakArc P S₁ := by
  have : Finite V := Module.finite_of_finite F
  exact hS₂.mono_of_finite h (Set.toFinite S₂)

/-- Subset monotonicity of `IsWeakCap` when the ambient point set is finite. -/
theorem IsWeakCap.mono_of_finite {P : ι → Projectivization F V}
    {S₁ S₂ : Set (Projectivization F V)} (h : S₁ ⊆ S₂) (hfin : S₂.Finite)
    (hS₂ : IsWeakCap P S₂) : IsWeakCap P S₁ := fun L hL ↦
  ⟨(hS₂ L hL).1.subset (Set.inter_subset_inter_right _ h), (Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ h) (hfin.inter_of_right _)).trans (hS₂ L hL).2⟩

/-- Subset monotonicity of `IsWeakCap` in finite-dimensional projective space over a finite
field. -/
theorem IsWeakCap.mono [Finite F] [FiniteDimensional F V] {P : ι → Projectivization F V}
    {S₁ S₂ : Set (Projectivization F V)} (h : S₁ ⊆ S₂) (hS₂ : IsWeakCap P S₂) : IsWeakCap P S₁ := by
  have : Finite V := Module.finite_of_finite F
  exact hS₂.mono_of_finite h (Set.toFinite S₂)

/-- Adjoining `Set.range P` preserves and reflects `IsWeakArc`, since general hyperplanes avoid
`Set.range P`. -/
@[simp, grind =]
theorem isWeakArc_union_range_iff [Fintype ι] {P : ι → Projectivization F V}
    {S : Set (Projectivization F V)} :
    IsWeakArc P (S ∪ Set.range P) ↔ IsWeakArc P S := by
  refine forall_congr' fun H ↦ imp_congr_right fun hH ↦ ?_
  have hinter : (H : Set (Projectivization F V)) ∩ (S ∪ Set.range P) =
      (H : Set (Projectivization F V)) ∩ S := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_range, SetLike.mem_coe]
    exact ⟨fun ⟨hxH, hx⟩ ↦ ⟨hxH, hx.resolve_right fun ⟨i, hi⟩ ↦ hH.2 i (hi ▸ hxH)⟩,
      fun ⟨hxH, hxS⟩ ↦ ⟨hxH, Or.inl hxS⟩⟩
  rw [hinter]

/-- Adjoining `Set.range P` preserves and reflects `IsWeakCap`, since general lines avoid
`Set.range P`. -/
@[simp, grind =]
theorem isWeakCap_union_range_iff {P : ι → Projectivization F V}
    {S : Set (Projectivization F V)} :
    IsWeakCap P (S ∪ Set.range P) ↔ IsWeakCap P S := by
  refine forall_congr' fun L ↦ imp_congr_right fun hL ↦ ?_
  have hinter : (L : Set (Projectivization F V)) ∩ (S ∪ Set.range P) =
      (L : Set (Projectivization F V)) ∩ S := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_range, SetLike.mem_coe]
    exact ⟨fun ⟨hxL, hx⟩ ↦ ⟨hxL, hx.resolve_right fun ⟨i, hi⟩ ↦ hL.2 i (hi ▸ hxL)⟩,
      fun ⟨hxL, hxS⟩ ↦ ⟨hxL, Or.inl hxS⟩⟩
  rw [hinter]

/-- `Finset` cardinality characterization of `IsWeakArc` on `(S : Set (Projectivization F V))`. -/
theorem isWeakArc_coe_finset_iff [Fintype ι] {P : ι → Projectivization F V}
    {S : Finset (Projectivization F V)} :
    IsWeakArc P (S : Set (Projectivization F V)) ↔
      ∀ H : Projectivization.Subspace F V, IsGeneralHyperplane P H →
        ∀ T : Finset (Projectivization F V),
          T ⊆ S → (∀ x ∈ T, x ∈ H) → T.card ≤ Fintype.card ι - 1 := by
  classical
  refine ⟨fun h H hH T hTS hTH ↦ ?_, fun h H hH ↦ ?_⟩
  · have hsub : (T : Set (Projectivization F V)) ⊆ (H : Set _) ∩ S := fun x hx ↦
      ⟨hTH x (Finset.mem_coe.mp hx), Finset.mem_coe.mpr (hTS (Finset.mem_coe.mp hx))⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (S.finite_toSet.inter_of_right _)).trans (h H hH).2
  · let T : Finset (Projectivization F V) := S.filter (· ∈ H)
    have hT_eq : (T : Set (Projectivization F V)) = (H : Set _) ∩ S := by ext x; simp [T, and_comm]
    refine ⟨S.finite_toSet.inter_of_right _, ?_⟩
    rw [← hT_eq, Set.ncard_coe_finset]
    exact h H hH T (Finset.filter_subset _ S) fun x hx ↦ (Finset.mem_filter.mp hx).2

/-- `Finset` cardinality characterization of `IsWeakCap` on `(S : Set (Projectivization F V))`. -/
theorem isWeakCap_coe_finset_iff {P : ι → Projectivization F V}
    {S : Finset (Projectivization F V)} :
    IsWeakCap P (S : Set (Projectivization F V)) ↔
      ∀ L : Projectivization.Subspace F V, IsGeneralLine P L →
        ∀ T : Finset (Projectivization F V),
          T ⊆ S → (∀ x ∈ T, x ∈ L) → T.card ≤ 2 := by
  classical
  refine ⟨fun h L hL T hTS hTL ↦ ?_, fun h L hL ↦ ?_⟩
  · have hsub : (T : Set (Projectivization F V)) ⊆ (L : Set _) ∩ S := fun x hx ↦
      ⟨hTL x (Finset.mem_coe.mp hx), Finset.mem_coe.mpr (hTS (Finset.mem_coe.mp hx))⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (S.finite_toSet.inter_of_right _)).trans (h L hL).2
  · let T : Finset (Projectivization F V) := S.filter (· ∈ L)
    have hT_eq : (T : Set (Projectivization F V)) = (L : Set _) ∩ S := by ext x; simp [T, and_comm]
    refine ⟨S.finite_toSet.inter_of_right _, ?_⟩
    rw [← hT_eq, Set.ncard_coe_finset]
    exact h L hL T (Finset.filter_subset _ S) fun x hx ↦ (Finset.mem_filter.mp hx).2

/-- `Finset` characterization of `IsBalancedQuasiArc` on `(S : Set (Projectivization F V))`. -/
theorem isBalancedQuasiArc_coe_finset_iff [Fintype ι] {P : ι → Projectivization F V} {a : ℕ}
    {S : Finset (Projectivization F V)} :
    IsBalancedQuasiArc P a (S : Set (Projectivization F V)) ↔
      IsWeakArc P (S : Set (Projectivization F V)) ∧ (∀ i, P i ∈ S) ∧
        (∀ x ∈ S, x ∈ simplexEdges P) ∧
        ∀ i j, i ≠ j →
          Set.ncard ((S : Set (Projectivization F V)) ∩ edgeInterior P i j) = a := by
  rw [isBalancedQuasiArc_iff]; simp [Set.subset_def, S.finite_toSet.inter_of_left]

/-- Three-point incidence characterization of `IsWeakCap` for any finite point set $S$: no general
line contains three pairwise distinct points of $S$. -/
theorem isWeakCap_iff_forall_three_of_finite {P : ι → Projectivization F V}
    {S : Set (Projectivization F V)} (hS : S.Finite) :
    IsWeakCap P S ↔
      ∀ L : Projectivization.Subspace F V, IsGeneralLine P L →
        ∀ ⦃x y z : Projectivization F V⦄,
          x ∈ S → y ∈ S → z ∈ S → x ∈ L → y ∈ L → z ∈ L →
            x ≠ y → x ≠ z → y ≠ z → False := by
  classical
  refine ⟨fun h L hL x y z hxS hyS hzS hxL hyL hzL hxy hxz hyz ↦ ?_, fun h ↦ ?_⟩
  · have hfin := (isWeakCap_coe_finset_iff (P := P) (S := hS.toFinset)).mp
      (by rwa [hS.coe_toFinset])
    let T : Finset (Projectivization F V) := {x, y, z}
    have hcard : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hle := hfin L hL T (fun w hw ↦ by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact hS.mem_toFinset.mpr (by assumption)) (fun w hw ↦ by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption)
    omega
  · rw [← hS.coe_toFinset, isWeakCap_coe_finset_iff]
    intro L hL T hTS hTL
    by_contra hgt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (by omega : 2 < T.card)
    exact h L hL (hS.mem_toFinset.mp (hTS hx)) (hS.mem_toFinset.mp (hTS hy))
      (hS.mem_toFinset.mp (hTS hz)) (hTL x hx) (hTL y hy) (hTL z hz) hxy hxz hyz

/-- Three-point incidence characterization of `IsWeakCap` in finite-dimensional projective space
over a finite field. -/
theorem isWeakCap_iff_forall_three [Finite F] [FiniteDimensional F V]
    {P : ι → Projectivization F V} {S : Set (Projectivization F V)} :
    IsWeakCap P S ↔
      ∀ L : Projectivization.Subspace F V, IsGeneralLine P L →
        ∀ ⦃x y z : Projectivization F V⦄,
          x ∈ S → y ∈ S → z ∈ S → x ∈ L → y ∈ L → z ∈ L →
            x ≠ y → x ≠ z → y ≠ z → False := by
  have : Finite V := Module.finite_of_finite F
  exact isWeakCap_iff_forall_three_of_finite (Set.toFinite S)

/-- In $\mathrm{PG}(2, F)$, projective lines and hyperplanes coincide. -/
theorem isProjectiveLine_iff_isHyperplane_pg_two
    {L : Projectivization.Subspace F (Fin 3 → F)} :
    IsProjectiveLine L ↔ IsHyperplane L := by
  rw [isProjectiveLine_iff, isHyperplane_iff, Module.finrank_fin_fun]; omega

/-- In the projective plane $\mathrm{PG}(2, F)$, weak caps and weak arcs with respect to the
fundamental triangle coincide. -/
theorem isWeakCap_iff_isWeakArc_pg_two (S : Set (PG 2 F)) :
    IsWeakCap (fundamentalPoint 2 F) S ↔ IsWeakArc (fundamentalPoint 2 F) S := by
  rw [isWeakCap_iff, isWeakArc_iff, Fintype.card_fin]
  refine forall_congr' fun L ↦ imp_congr ?_ Iff.rfl
  rw [isGeneralLine_iff, isGeneralHyperplane_iff, isProjectiveLine_iff_isHyperplane_pg_two]

/-- Every projective arc in $\mathbb{P}_F(V)$ (point set in $m$-general position where
$\dim_F(V) = m \ge 2$) is a weak arc with respect to any $m$-tuple $P : \iota \to \mathbb{P}_F(V)$.
-/
theorem isWeakArc_of_inGeneralPosition [Fintype ι] (P : ι → Projectivization F V)
    {S : Set (Projectivization F V)} (hdim : Module.finrank F V = Fintype.card ι)
    (hcard : 2 ≤ Fintype.card ι)
    (hgp : Projectivization.InGeneralPosition (Fintype.card ι)
      (Subtype.val : S → Projectivization F V)) :
    IsWeakArc P S := by
  classical
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  intro H hH
  have hH_dim : Module.finrank F H.submodule = Fintype.card ι - 1 := by
    have h1 := hH.1; rw [isHyperplane_iff, hdim] at h1; omega
  have hno_finset : ∀ T : Finset (Projectivization F V),
      (T : Set (Projectivization F V)) ⊆ (H : Set _) ∩ S → T.card ≤ Fintype.card ι - 1 := by
    intro T hT
    by_contra hgt
    obtain ⟨T₀, hT₀T, hT₀_card⟩ := Finset.exists_subset_card_eq (by omega : Fintype.card ι ≤ T.card)
    have hT₀ : (T₀ : Set (Projectivization F V)) ⊆ (H : Set _) ∩ S :=
      (Finset.coe_subset.mpr hT₀T).trans hT
    let toS : T₀ → S := fun x ↦ ⟨x.1, (hT₀ x.2).2⟩
    have htoS_inj : Function.Injective toS :=
      fun x y hxy ↦ Subtype.ext (congr_arg (Subtype.val : S → Projectivization F V) hxy)
    let U : Finset S := Finset.univ.map ⟨toS, htoS_inj⟩
    have hU_card : U.card = Fintype.card ι := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, hT₀_card]
    have hliV : LinearIndependent F (fun u : U ↦ (u.1 : S).1.rep) :=
      Projectivization.independent_iff.mp (hgp U (le_of_eq hU_card))
    have hmemH : ∀ u : U, (u.1 : S).1.rep ∈ H.submodule := fun u ↦ by
      obtain ⟨x, _, hxu⟩ := Finset.mem_map.mp u.2
      have hux : (u.1 : S).1 = x.1 :=
        congr_arg (Subtype.val : S → Projectivization F V) hxu.symm
      rw [hux]
      exact (Projectivization.Subspace.mem_submodule_iff H x.1.rep_ne_zero).mpr
        (by rw [x.1.mk_rep]; exact (hT₀ x.2).1)
    have hliH : LinearIndependent F (fun u : U ↦ (⟨(u.1 : S).1.rep, hmemH u⟩ : H.submodule)) :=
      LinearIndependent.of_comp H.submodule.subtype hliV
    have hle_dim := hliH.fintype_card_le_finrank
    rw [Fintype.card_coe, hU_card, hH_dim] at hle_dim
    omega
  have hfin : ((H : Set (Projectivization F V)) ∩ S).Finite := by
    by_contra hinf
    obtain ⟨T, hT, hT_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Fintype.card ι)
    have hle := hno_finset T hT
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact hno_finset hfin.toFinset (by rw [hfin.coe_toFinset])

/-- Concrete planar witness in $\mathrm{PG}(2, \mathbb{F}_3)$ showing that a weak arc need not be
an arc: the three fundamental points together with $[1 : 1 : 0]$ on the side $P_0 P_1$ form a weak
arc of size $4$ that is not in $3$-general position. -/
theorem exists_isWeakArc_not_inGeneralPosition :
    ∃ S : Set (PG 2 (ZMod 3)),
      Set.ncard S = 4 ∧
      IsWeakArc (fundamentalPoint 2 (ZMod 3)) S ∧
      ¬ Projectivization.InGeneralPosition 3 (Subtype.val : S → PG 2 (ZMod 3)) := by
  classical
  let vQ : Fin 3 → ZMod 3 := ![1, 1, 0]
  have hvQ : vQ ≠ 0 :=
    fun h ↦ one_ne_zero (α := ZMod 3) (by simpa [vQ] using congr_fun h (0 : Fin 3))
  let Q : PG 2 (ZMod 3) := Projectivization.mk (ZMod 3) vQ hvQ
  let P := fundamentalPoint 2 (ZMod 3)
  have hQ_not_range : Q ∉ Set.range P := by
    rintro ⟨i, hi⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3)
      (Pi.single i (1 : ZMod 3) : Fin 3 → ZMod 3) vQ (pi_single_one_ne_zero i) hvQ).mp hi
    fin_cases i
    · have h1 : c = 0 := by simpa [vQ] using congr_fun hc 1
      have h0 := congr_fun hc 0
      rw [h1] at h0; simp [vQ] at h0
    · have h0 : c = 0 := by simpa [vQ] using congr_fun hc 0
      have h1 := congr_fun hc 1
      rw [h0] at h1; simp [vQ] at h1
    · have h2 := congr_fun hc 2
      simp [vQ] at h2
  let S : Set (PG 2 (ZMod 3)) := {Q} ∪ Set.range P
  have hcardS : Set.ncard S = 4 := by
    rw [Set.ncard_union_eq (Set.disjoint_singleton_left.mpr hQ_not_range), Set.ncard_singleton,
      Set.ncard_range_of_injective (injective_fundamentalPoint 2 (ZMod 3)), Nat.card_fin]
  have hwa : IsWeakArc P S := by
    rw [isWeakArc_union_range_iff]
    intro H _
    have hle := Set.ncard_le_ncard (s := (H : Set (PG 2 (ZMod 3))) ∩ {Q})
      Set.inter_subset_right (Set.finite_singleton Q)
    rw [Set.ncard_singleton] at hle
    exact ⟨(Set.finite_singleton Q).inter_of_right _,
      by simpa using hle.trans (by decide : 1 ≤ 2)⟩
  refine ⟨S, hcardS, hwa, fun hgp ↦ ?_⟩
  let x₀ : S := ⟨P 0, Or.inr ⟨0, rfl⟩⟩
  let x₁ : S := ⟨P 1, Or.inr ⟨1, rfl⟩⟩
  let x₂ : S := ⟨Q, Or.inl rfl⟩
  let s : Finset S := {x₀, x₁, x₂}
  have hs_le : s.card ≤ 3 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hind : Projectivization.Independent (fun u : s ↦ (u.1 : PG 2 (ZMod 3))) := hgp s hs_le
  let g : Fin 3 → s := ![⟨x₀, by simp [s]⟩, ⟨x₁, by simp [s]⟩, ⟨x₂, by simp [s]⟩]
  have hx01 : x₀ ≠ x₁ := fun h ↦
    absurd ((fundamentalPoint_inj (n := 2) (F := ZMod 3)).mp (congr_arg Subtype.val h)) (by decide)
  have hx02 : x₀ ≠ x₂ := fun h ↦ hQ_not_range ⟨0, congr_arg Subtype.val h⟩
  have hx12 : x₁ ≠ x₂ := fun h ↦ hQ_not_range ⟨1, congr_arg Subtype.val h⟩
  have hg : Function.Injective g := fun a b hab ↦ by
    have hv := congr_arg Subtype.val hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (hx01 hv).elim | exact (hx01 hv.symm).elim |
        exact (hx02 hv).elim | exact (hx02 hv.symm).elim |
        exact (hx12 hv).elim | exact (hx12 hv.symm).elim
  have hli := Projectivization.independent_iff.mp (hind.comp_injective hg)
  obtain ⟨c₀, hc₀⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3)
    (Pi.single (0 : Fin 3) (1 : ZMod 3) : Fin 3 → ZMod 3) (pi_single_one_ne_zero 0)
  obtain ⟨c₁, hc₁⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3)
    (Pi.single (1 : Fin 3) (1 : ZMod 3) : Fin 3 → ZMod 3) (pi_single_one_ne_zero 1)
  obtain ⟨c₂, hc₂⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3) vQ hvQ
  let coeff : Fin 3 → ZMod 3 := ![(c₀⁻¹ : (ZMod 3)ˣ), (c₁⁻¹ : (ZMod 3)ˣ), -(c₂⁻¹ : (ZMod 3)ˣ)]
  have hsum : ∑ k : Fin 3, coeff k • ((fun m : s ↦ (m.1 : PG 2 (ZMod 3)).rep) (g k)) = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [g, coeff, x₀, x₁, x₂, P, fundamentalPoint_def, Q]
    rw [← hc₀, ← hc₁, ← hc₂, neg_smul]
    change c₀⁻¹ • c₀ • Pi.single (0 : Fin 3) (1 : ZMod 3) +
      c₁⁻¹ • c₁ • Pi.single (1 : Fin 3) (1 : ZMod 3) + -(c₂⁻¹ • c₂ • vQ) = 0
    rw [inv_smul_smul, inv_smul_smul, inv_smul_smul]
    ext j; fin_cases j <;> simp [vQ]
  rw [linearIndependent_iff'] at hli
  exact (c₀⁻¹).ne_zero (hli Finset.univ coeff hsum 0 (Finset.mem_univ 0))

/-! ### Edge Interior Geometry and Cardinality of Balanced Quasi-Arcs -/

private lemma add_smul_rep_ne_zero_of_ne {p q : Projectivization F V} (hpq : p ≠ q) (c : Fˣ) :
    p.rep + (c : F) • q.rep ≠ 0 := fun h0 ↦ by
  have hli :=
    (LinearIndependent.pair_iff).mp (Projectivization.linearIndependent_pair_iff_ne.mpr hpq)
  exact one_ne_zero (hli 1 (c : F) (by simpa using h0)).1

private lemma exists_smul_rep_of_mem_edgeInterior {P : ι → Projectivization F V} {i j : ι}
    {x : Projectivization F V} (hx : x ∈ edgeInterior P i j) :
    ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ x.rep = a • (P i).rep + b • (P j).rep := by
  rcases mem_edgeInterior_iff.mp hx with ⟨hxL, hxi, hxj⟩
  have hmem : x.rep ∈ (P i).submodule ⊔ (P j).submodule := by
    rw [← Projectivization.submodule_joinLine]
    exact (Projectivization.Subspace.mem_submodule_iff _ x.rep_ne_zero).mpr (by rwa [x.mk_rep])
  rw [Projectivization.submodule_eq (P i), Projectivization.submodule_eq (P j),
    Submodule.mem_sup] at hmem
  obtain ⟨_, hu, _, hv, huv⟩ := hmem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have ha : a ≠ 0 := by
    rintro rfl; rw [zero_smul, zero_add] at huv
    exact hxj (by rw [← x.mk_rep, ← (P j).mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨b, huv⟩)
  have hb : b ≠ 0 := by
    rintro rfl; rw [zero_smul, add_zero] at huv
    exact hxi (by rw [← x.mk_rep, ← (P i).mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨a, huv⟩)
  exact ⟨a, b, ha, hb, huv.symm⟩

private noncomputable def edgeInteriorEquivUnits {P : ι → Projectivization F V} {i j : ι}
    (hpq : P i ≠ P j) : Fˣ ≃ edgeInterior P i j := by
  have hli := (LinearIndependent.pair_iff).mp
    (Projectivization.linearIndependent_pair_iff_ne.mpr hpq)
  let f : Fˣ → edgeInterior P i j := fun c ↦
    ⟨Projectivization.mk F ((P i).rep + (c : F) • (P j).rep) (add_smul_rep_ne_zero_of_ne hpq c),
      mem_edgeInterior_iff.mpr ⟨by
        rw [← Projectivization.Subspace.mem_submodule_iff _ (add_smul_rep_ne_zero_of_ne hpq c),
          Projectivization.submodule_joinLine, Projectivization.submodule_eq,
          Projectivization.submodule_eq]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
          (Submodule.smul_mem _ (c : F) (Submodule.mem_span_singleton_self _)),
      fun heq ↦ by
        conv_rhs at heq => rw [← (P i).mk_rep]
        obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
        have hrel : (1 - t) • (P i).rep + (c : F) • (P j).rep = 0 := by
          rw [sub_smul, one_smul, ht]; abel
        exact c.ne_zero (hli (1 - t) (c : F) hrel).2,
      fun heq ↦ by
        conv_rhs at heq => rw [← (P j).mk_rep]
        obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
        have hrel : (1 : F) • (P i).rep + ((c : F) - t) • (P j).rep = 0 := by
          rw [one_smul, sub_smul, ht]; abel
        exact one_ne_zero (hli 1 ((c : F) - t) hrel).1⟩⟩
  refine Equiv.ofBijective f ⟨fun c₁ c₂ hc ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp (congr_arg Subtype.val hc)
    have hrel : (t - 1) • (P i).rep + (t * (c₂ : F) - (c₁ : F)) • (P j).rep = 0 := by
      calc (t - 1) • (P i).rep + (t * (c₂ : F) - (c₁ : F)) • (P j).rep
        _ = (t • (P i).rep + t • (c₂ : F) • (P j).rep) - ((P i).rep + (c₁ : F) • (P j).rep) := by
          rw [sub_smul, sub_smul, one_smul, mul_smul]; abel
        _ = 0 := by rw [← smul_add, ht, sub_self]
    have hpair := hli (t - 1) (t * (c₂ : F) - (c₁ : F)) hrel
    have ht1 : t = 1 := sub_eq_zero.mp hpair.1
    ext
    simpa [ht1] using (sub_eq_zero.mp hpair.2).symm
  · obtain ⟨a, b, ha, hb, hxrep⟩ := exists_smul_rep_of_mem_edgeInterior hx
    let c : Fˣ := Units.mk0 (a⁻¹ * b) (mul_ne_zero (inv_ne_zero ha) hb)
    refine ⟨c, Subtype.ext ?_⟩
    change Projectivization.mk F ((P i).rep + (c : F) • (P j).rep) _ = x
    conv_rhs => rw [← x.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨a⁻¹, ?_⟩
    rw [hxrep, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rfl

private lemma independent_injective {P : ι → Projectivization F V}
    (hP : Projectivization.Independent P) : Function.Injective P :=
  Projectivization.inGeneralPosition_two_iff_injective.mp
    (fun _ _ ↦ hP.comp_injective Subtype.val_injective)

private lemma false_of_mem_sum_rep {P : ι → Projectivization F V}
    (hP : Projectivization.Independent P) {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    {a b c d : F} (ha : a ≠ 0)
    (heq : a • (P i).rep + b • (P j).rep = c • (P k).rep + d • (P l).rep) : False := by
  classical
  have hli := Projectivization.independent_iff.mp hP
  let s : Finset ι := {i, j, k, l}
  let g : ι → F := fun m ↦
    (if m = i then a else 0) + (if m = j then b else 0) -
      (if m = k then c else 0) - (if m = l then d else 0)
  have hsum : ∑ m ∈ s, g m • (P m).rep = 0 := by
    have hi_s : i ∈ s := by simp [s]
    have hj_s : j ∈ s := by simp [s]
    have hk_s : k ∈ s := by simp [s]
    have hl_s : l ∈ s := by simp [s]
    simp only [g, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_smul,
      zero_smul, Finset.sum_ite_eq', hi_s, hj_s, hk_s, hl_s, ↓reduceIte]
    rw [sub_sub, heq, sub_self]
  rw [linearIndependent_iff'] at hli
  have hgi := hli s g hsum i (by simp [s])
  simp only [g, ↓reduceIte, hij, hik, hil, add_zero, sub_zero] at hgi
  exact ha hgi

/-- Under projective independence of $P$, every open edge interior `edgeInterior P i j` is
disjoint from `Set.range P`. -/
theorem disjoint_edgeInterior_range {P : ι → Projectivization F V}
    (hP : Projectivization.Independent P) {i j : ι} :
    Disjoint (edgeInterior P i j) (Set.range P) := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [Set.disjoint_left]
    rintro x hx ⟨k, rfl⟩
    obtain ⟨a, b, _, _, hrep⟩ := exists_smul_rep_of_mem_edgeInterior hx
    rcases mem_edgeInterior_iff.mp hx with ⟨_, hxi, hxj⟩
    have hki : k ≠ i := fun h ↦ hxi (congr_arg P h)
    have hkj : k ≠ j := fun h ↦ hxj (congr_arg P h)
    have heq : (1 : F) • (P k).rep + (0 : F) • (P i).rep = a • (P i).rep + b • (P j).rep := by
      rw [one_smul, zero_smul, add_zero]; exact hrep
    exact false_of_mem_sum_rep hP hki hki hkj one_ne_zero heq

/-- Under projective independence of $P$, distinct unordered edges $\{i, j\} \neq \{k, l\}$
($i \neq j$, $k \neq l$) have disjoint open edge interiors. -/
theorem disjoint_edgeInterior_of_ne {P : ι → Projectivization F V}
    (hP : Projectivization.Independent P) {i j k l : ι}
    (hij : i ≠ j) (hkl : k ≠ l) (hne : ({i, j} : Set ι) ≠ {k, l}) :
    Disjoint (edgeInterior P i j) (edgeInterior P k l) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨a, b, ha, hb, hrep₁⟩ := exists_smul_rep_of_mem_edgeInterior hx₁
  obtain ⟨c, d, _, _, hrep₂⟩ := exists_smul_rep_of_mem_edgeInterior hx₂
  have heq := hrep₁.symm.trans hrep₂
  have hnot_both : ¬ ((i = k ∨ i = l) ∧ (j = k ∨ j = l)) := by
    rintro ⟨hikl, hjkl⟩; apply hne; ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hikl with rfl | rfl <;> rcases hjkl with rfl | rfl <;>
      first | exact (hij rfl).elim | tauto
  by_cases hi : i = k ∨ i = l
  · have hj : ¬ (j = k ∨ j = l) := fun h ↦ hnot_both ⟨hi, h⟩
    push Not at hj
    exact false_of_mem_sum_rep hP hij.symm hj.1 hj.2 hb (by rw [add_comm, heq])
  · push Not at hi
    exact false_of_mem_sum_rep hP hij hi.1 hi.2 ha heq

/-- Over a finite field $F$, every open edge interior between distinct points of a projectively
independent family has exact cardinality $|F| - 1$. -/
theorem ncard_edgeInterior [Fintype F] {P : ι → Projectivization F V}
    (hP : Projectivization.Independent P) {i j : ι} (hij : i ≠ j) :
    Set.ncard (edgeInterior P i j) = Fintype.card F - 1 := by
  classical
  have hpq : P i ≠ P j := (independent_injective hP).ne hij
  change Nat.card (edgeInterior P i j) = Fintype.card F - 1
  rw [← Nat.card_congr (edgeInteriorEquivUnits hpq), Nat.card_eq_fintype_card, Fintype.card_units]

private lemma finite_edgeInterior [Finite F] {P : ι → Projectivization F V}
    (hP : Projectivization.Independent P) (i j : ι) :
    (edgeInterior P i j).Finite := by
  by_cases hij : i = j
  · subst hij; simp
  · exact Set.finite_coe_iff.mp
      (Finite.of_equiv Fˣ (edgeInteriorEquivUnits ((independent_injective hP).ne hij)))

private lemma finite_simplexEdges [Finite F] [Finite ι] {P : ι → Projectivization F V}
    (hP : Projectivization.Independent P) :
    (simplexEdges P).Finite := by
  classical
  rw [simplexEdges_def]
  refine Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ Set.finite_iUnion fun _ ↦ ?_
  have hsub : (Projectivization.joinLine (P i) (P j) : Set (Projectivization F V)) ⊆
      edgeInterior P i j ∪ {P i, P j} := fun x hx ↦
    if hx_pair : x ∈ ({P i, P j} : Set (Projectivization F V)) then Or.inr hx_pair
    else Or.inl ⟨hx, hx_pair⟩
  exact ((finite_edgeInterior hP i j).union (by simp)).subset hsub

/-- Cardinality of any finite balanced quasi-arc of parameter $a$ with respect to a projectively
independent family $P : \iota \to \mathbb{P}_F(V)$: $|S| = |\iota| + \binom{|\iota|}{2} a$. -/
theorem IsBalancedQuasiArc.ncard_of_finite [Fintype ι] {P : ι → Projectivization F V} {a : ℕ}
    {S : Set (Projectivization F V)} (hP : Projectivization.Independent P) (hS : S.Finite)
    (hB : IsBalancedQuasiArc P a S) :
    Set.ncard S = Fintype.card ι + (Fintype.card ι).choose 2 * a := by
  classical
  rcases hB with ⟨_, hmemP, hsubE, hbal⟩
  let E : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard 2
  let piece : Finset ι → Set (Projectivization F V) := fun e ↦
    S ∩ ⋃ i ∈ e, ⋃ j ∈ e, ⋃ (_ : i ≠ j), edgeInterior P i j
  have hpiece_eq : ∀ {i j : ι} (hij : i ≠ j), piece {i, j} = S ∩ edgeInterior P i j := by
    intro i j hij; ext x
    simp only [piece, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton]
    refine and_congr_right fun _ ↦ ⟨?_, fun hx ↦ ⟨i, Or.inl rfl, j, Or.inr rfl, hij, hx⟩⟩
    rintro ⟨u, rfl | rfl, v, rfl | rfl, huv, hx⟩
    · exact (huv rfl).elim
    · exact hx
    · rwa [edgeInterior_comm] at hx
    · exact (huv rfl).elim
  have hdecomp : S = Set.range P ∪ ⋃ e ∈ E, piece e := by
    ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion]
    refine ⟨fun hxS ↦ ?_, ?_⟩
    · obtain ⟨i, j, hij, hxij⟩ := mem_simplexEdges_iff.mp (hsubE hxS)
      by_cases hxi : x = P i
      · exact Or.inl ⟨i, hxi.symm⟩
      · by_cases hxj : x = P j
        · exact Or.inl ⟨j, hxj.symm⟩
        · refine Or.inr ⟨{i, j}, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_pair hij⟩, ?_⟩
          rw [hpiece_eq hij]; exact ⟨hxS, mem_edgeInterior_iff.mpr ⟨hxij, hxi, hxj⟩⟩
    · rintro (⟨i, rfl⟩ | ⟨_, _, hx⟩)
      · exact hmemP i
      · exact hx.1
  have hdisj_range : Disjoint (Set.range P) (⋃ e ∈ E, piece e) := by
    rw [Set.disjoint_right]
    rintro x hx ⟨k, rfl⟩
    simp only [Set.mem_iUnion, piece, Set.mem_inter_iff] at hx
    obtain ⟨_, _, ⟨_, ⟨i, _, j, _, _, hxij⟩⟩⟩ := hx
    exact Set.disjoint_left.mp (disjoint_edgeInterior_range hP) hxij ⟨k, rfl⟩
  have hfin_union : (⋃ e ∈ E, piece e).Finite :=
    hS.subset (by rw [hdecomp]; exact Set.subset_union_right)
  rw [hdecomp, Set.ncard_union_eq hdisj_range (Set.finite_range P) hfin_union,
    Set.ncard_range_of_injective (independent_injective hP), Nat.card_eq_fintype_card]
  congr 1
  have hpw : (E : Set (Finset ι)).PairwiseDisjoint piece := by
    intro e₁ he₁ e₂ he₂ he12
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he₁).2
    obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he₂).2
    change Disjoint (piece {i, j}) (piece {k, l})
    rw [hpiece_eq hij, hpiece_eq hkl]
    have hne_set : ({i, j} : Set ι) ≠ {k, l} := fun hset ↦
      he12 (Finset.coe_injective (by simpa using hset))
    exact (disjoint_edgeInterior_of_ne hP hij hkl hne_set).inter_left' S |>.inter_right' S
  have hncard_biUnion : ∀ (T : Finset (Finset ι)),
      (T : Set (Finset ι)).PairwiseDisjoint piece →
      Set.ncard (⋃ e ∈ T, piece e) = ∑ e ∈ T, Set.ncard (piece e) := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp
    | insert e s hes ih =>
      intro hpwT
      have hpws : (s : Set (Finset ι)).PairwiseDisjoint piece :=
        hpwT.subset (Finset.coe_subset.mpr (Finset.subset_insert e s))
      have hdisj_es : Disjoint (piece e) (⋃ e' ∈ s, piece e') := by
        rw [Set.disjoint_iff_forall_ne]
        rintro x hxe _ hx_u rfl
        simp only [Set.mem_iUnion] at hx_u
        obtain ⟨e', he's, hxe'⟩ := hx_u
        exact Set.disjoint_left.mp (hpwT (Finset.mem_insert_self e s)
          (Finset.mem_insert_of_mem he's) (fun h ↦ hes (h ▸ he's))) hxe hxe'
      rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_es
          (hS.subset Set.inter_subset_left)
          (s.finite_toSet.biUnion fun _ _ ↦ hS.subset Set.inter_subset_left),
        Finset.sum_insert hes, ih hpws]
  rw [hncard_biUnion E hpw]
  have hterm : ∀ e ∈ E, Set.ncard (piece e) = a := fun e he ↦ by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    rw [hpiece_eq hij]; exact (hbal i j hij).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  simp only [E, Finset.card_powersetCard, Finset.card_univ]

/-- Over a finite field $F$, any balanced quasi-arc $S$ of parameter $a$ with respect to a
projectively independent family $P : \iota \to \mathbb{P}_F(V)$ is finite of exact cardinality
$|\iota| + \binom{|\iota|}{2} a$. -/
theorem IsBalancedQuasiArc.finite_and_ncard [Finite F] [Fintype ι]
    {P : ι → Projectivization F V} {a : ℕ} {S : Set (Projectivization F V)}
    (hP : Projectivization.Independent P) (hB : IsBalancedQuasiArc P a S) :
    S.Finite ∧ Set.ncard S = Fintype.card ι + (Fintype.card ι).choose 2 * a := by
  have hfin : S.Finite := (finite_simplexEdges hP).subset hB.2.2.1
  exact ⟨hfin, hB.ncard_of_finite hP hfin⟩

/-- Over a finite field $F$, the cardinality of a balanced quasi-arc $S$ of parameter $a$ with
respect to a projectively independent family $P : \iota \to \mathbb{P}_F(V)$ equals
$|\iota| + \binom{|\iota|}{2} a$. -/
theorem IsBalancedQuasiArc.ncard [Finite F] [Fintype ι]
    {P : ι → Projectivization F V} {a : ℕ} {S : Set (Projectivization F V)}
    (hP : Projectivization.Independent P) (hB : IsBalancedQuasiArc P a S) :
    Set.ncard S = Fintype.card ι + (Fintype.card ι).choose 2 * a :=
  (hB.finite_and_ncard hP).2

end WeakArcsAndQuasiArcs

/-! ### Point Support $J(Q)$, Support Size $j(Q)$, and Hamming Strata $\Omega_j$ -/

section PointSupportAndStrata

/-- The coordinate support $J(Q) \subseteq \mathrm{Fin}(n + 1)$ of $Q \in \mathrm{PG}(n, F)$,
consisting of all coordinate indices $i$ where $Q$'s homogeneous coordinates are nonzero. -/
noncomputable def pointSupport {n : ℕ} {F : Type*} [Field F] (Q : PG n F) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun i ↦ Q.rep i ≠ 0)

@[simp, grind =]
theorem mem_pointSupport_iff {n : ℕ} {F : Type*} [Field F] {Q : PG n F} {i : Fin (n + 1)} :
    i ∈ pointSupport Q ↔ Q.rep i ≠ 0 := by
  unfold pointSupport; simp

/-- Homogeneous-coordinate criterion for membership in `pointSupport (Projectivization.mk F v hv)`:
$i \in J([v])$ if and only if $v_i \neq 0$. -/
@[grind =]
theorem mem_pointSupport_mk_iff {n : ℕ} {F : Type*} [Field F] {v : Fin (n + 1) → F} (hv : v ≠ 0)
    (i : Fin (n + 1)) :
    i ∈ pointSupport (Projectivization.mk F v hv) ↔ v i ≠ 0 := by
  rw [mem_pointSupport_iff]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have hi : (Projectivization.mk F v hv).rep i = (c : F) * v i := by
    simpa [Units.smul_def] using (congr_fun hc i).symm
  rw [hi, ne_eq, mul_eq_zero, not_or]
  exact and_iff_right c.ne_zero

/-- Restricting the homogeneous linear equation $\sum_i a_i Q_i = 0$ of `coordHyperplane a` to
the coordinate support `pointSupport Q`. -/
theorem mem_coordHyperplane_iff_sum_pointSupport {n : ℕ} {F : Type*} [Field F]
    {a : Fin (n + 1) → F} {Q : PG n F} :
    Q ∈ coordHyperplane a ↔ ∑ i ∈ pointSupport Q, a i * Q.rep i = 0 := by
  rw [mem_coordHyperplane_iff]
  have hsum : ∑ i ∈ pointSupport Q, a i * Q.rep i = ∑ i : Fin (n + 1), a i * Q.rep i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [mem_pointSupport_iff, not_not] at hi; rw [hi, mul_zero]
  rw [hsum]

/-- Every point $Q \in \mathrm{PG}(n, F)$ has nonempty coordinate support $J(Q)$. -/
theorem pointSupport_nonempty {n : ℕ} {F : Type*} [Field F] (Q : PG n F) :
    (pointSupport Q).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp Q.rep_ne_zero
  exact ⟨i, mem_pointSupport_iff.mpr hi⟩

@[simp, grind =]
theorem pointSupport_fundamentalPoint (n : ℕ) (F : Type*) [Field F] (i : Fin (n + 1)) :
    pointSupport (fundamentalPoint n F i) = {i} := by
  ext j
  rw [fundamentalPoint_def, mem_pointSupport_mk_iff, Finset.mem_singleton]
  simp [Pi.single_apply]

/-- The support size $j(Q) = |J(Q)| \in \{1, \ldots, n + 1\}$ of $Q \in \mathrm{PG}(n, F)$. -/
noncomputable def supportSize {n : ℕ} {F : Type*} [Field F] (Q : PG n F) : ℕ :=
  (pointSupport Q).card

/-- Explicit unfolding of `supportSize` as `(pointSupport Q).card`. -/
theorem supportSize_def {n : ℕ} {F : Type*} [Field F] (Q : PG n F) :
    supportSize Q = (pointSupport Q).card := by rfl

@[simp, grind =]
theorem supportSize_fundamentalPoint (n : ℕ) (F : Type*) [Field F] (i : Fin (n + 1)) :
    supportSize (fundamentalPoint n F i) = 1 := by
  rw [supportSize_def, pointSupport_fundamentalPoint, Finset.card_singleton]

/-- Every point $Q \in \mathrm{PG}(n, F)$ satisfies $1 \le j(Q)$. -/
theorem one_le_supportSize {n : ℕ} {F : Type*} [Field F] (Q : PG n F) :
    1 ≤ supportSize Q :=
  Finset.one_le_card.mpr (pointSupport_nonempty Q)

/-- Every point $Q \in \mathrm{PG}(n, F)$ satisfies $j(Q) \le n + 1$. -/
theorem supportSize_le {n : ℕ} {F : Type*} [Field F] (Q : PG n F) :
    supportSize Q ≤ n + 1 := by
  simpa [supportSize_def] using (pointSupport Q).card_le_univ

/-- A point $Q \in \mathrm{PG}(n, F)$ has support size $j(Q) = 1$ if and only if $Q$ is one of the
standard fundamental points $P_i$. -/
theorem supportSize_eq_one_iff {n : ℕ} {F : Type*} [Field F] {Q : PG n F} :
    supportSize Q = 1 ↔ Q ∈ Set.range (fundamentalPoint n F) := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hQi : Q.rep i ≠ 0 := mem_pointSupport_iff.mp (hi ▸ Finset.mem_singleton_self i)
    refine ⟨i, ?_⟩
    rw [fundamentalPoint_def, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨(Q.rep i)⁻¹, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [inv_mul_cancel₀ hQi]
    · have hj0 : Q.rep j = 0 := by
        by_contra hne
        exact hji (Finset.mem_singleton.mp (hi ▸ mem_pointSupport_iff.mpr hne))
      simp [Pi.single_eq_of_ne hji, hj0]
  · rintro ⟨i, rfl⟩
    exact supportSize_fundamentalPoint n F i

/-- A point $Q \in \mathrm{PG}(n, F)$ has support size $j(Q) = 2$ if and only if $Q$ lies in the
open simplex edge interior `edgeInterior (fundamentalPoint n F) i j` for some $i \neq j$. -/
theorem supportSize_eq_two_iff {n : ℕ} {F : Type*} [Field F] {Q : PG n F} :
    supportSize Q = 2 ↔
      ∃ i j : Fin (n + 1), i ≠ j ∧ Q ∈ edgeInterior (fundamentalPoint n F) i j := by
  refine ⟨fun h2 ↦ ?_, ?_⟩
  · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
    refine ⟨i, j, hij, mem_edgeInterior_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · have hrep_eq : Q.rep = Q.rep i • (Pi.single i (1 : F) : Fin (n + 1) → F) +
          Q.rep j • (Pi.single j (1 : F) : Fin (n + 1) → F) := funext fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [Pi.single_eq_of_ne hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Pi.single_eq_of_ne hij.symm]
          · have hk_not : k ∉ pointSupport Q := by
              rw [hij_eq, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hki, hkj⟩
            rw [mem_pointSupport_iff, not_not] at hk_not
            simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, hk_not]
      rw [← Q.mk_rep, ← Projectivization.Subspace.mem_submodule_iff _ Q.rep_ne_zero,
        Projectivization.submodule_joinLine, fundamentalPoint_def, fundamentalPoint_def,
        Projectivization.submodule_mk, Projectivization.submodule_mk, hrep_eq]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · intro hQi
      have h := congr_arg supportSize hQi; rw [h2, supportSize_fundamentalPoint] at h; omega
    · intro hQj
      have h := congr_arg supportSize hQj; rw [h2, supportSize_fundamentalPoint] at h; omega
  · rintro ⟨i, j, hij, hQ⟩
    obtain ⟨a, b, ha, hb, hrep⟩ := exists_smul_rep_of_mem_edgeInterior hQ
    obtain ⟨cᵢ, hcᵢ⟩ := Projectivization.exists_smul_eq_mk_rep F
      (Pi.single i (1 : F) : Fin (n + 1) → F) (pi_single_one_ne_zero i)
    obtain ⟨cⱼ, hcⱼ⟩ := Projectivization.exists_smul_eq_mk_rep F
      (Pi.single j (1 : F) : Fin (n + 1) → F) (pi_single_one_ne_zero j)
    have hsupp : pointSupport Q = {i, j} := by
      ext k
      rw [mem_pointSupport_iff, hrep, Finset.mem_insert, Finset.mem_singleton]
      change a * (fundamentalPoint n F i).rep k + b * (fundamentalPoint n F j).rep k ≠ 0 ↔
        k = i ∨ k = j
      rw [fundamentalPoint_def, fundamentalPoint_def, ← hcᵢ, ← hcⱼ]
      by_cases hki : k = i
      · subst hki; simp [Pi.single_eq_of_ne hij, Units.smul_def, ha, cᵢ.ne_zero]
      · by_cases hkj : k = j
        · subst hkj; simp [Pi.single_eq_of_ne hij.symm, Units.smul_def, hb, cⱼ.ne_zero]
        · simp [hki, hkj]
    rw [supportSize_def, hsupp, Finset.card_pair hij]

/-- The $j$-th Hamming support stratum $\Omega_j = \{Q \in \mathrm{PG}(n, F) : j(Q) = j\}$ over a
finite field $F$. -/
noncomputable def supportStratum (n : ℕ) (F : Type*) [Field F] [Fintype F] (j : ℕ) :
    Finset (PG n F) :=
  (Set.toFinite {Q : PG n F | supportSize Q = j}).toFinset

@[simp, grind =]
theorem mem_supportStratum_iff {n : ℕ} {F : Type*} [Field F] [Fintype F] {j : ℕ}
    {Q : PG n F} :
    Q ∈ supportStratum n F j ↔ supportSize Q = j := by
  simp [supportStratum]

@[simp]
theorem supportStratum_zero (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    supportStratum n F 0 = ∅ := by
  ext Q
  simp only [mem_supportStratum_iff, Finset.notMem_empty, iff_false]
  have h1 := one_le_supportSize Q
  omega

private noncomputable def supportFiberEquiv {n : ℕ} {F : Type*} [Field F]
    {I : Finset (Fin (n + 1))} (hI : I.Nonempty) :
    ((I.erase (I.min' hI)) → Fˣ) ≃ {Q : PG n F // pointSupport Q = I} := by
  let i₀ := I.min' hI
  have hi₀ : i₀ ∈ I := Finset.min'_mem I hI
  let I' := I.erase i₀
  let vec : (I' → Fˣ) → (Fin (n + 1) → F) := fun u k ↦
    if k = i₀ then 1 else if hk : k ∈ I' then (u ⟨k, hk⟩ : F) else 0
  have hvec_ne : ∀ u : I' → Fˣ, vec u ≠ 0 :=
    fun u h0 ↦ one_ne_zero (α := F) (by simpa [vec] using congr_fun h0 i₀)
  let fwd : (I' → Fˣ) → {Q : PG n F // pointSupport Q = I} := fun u ↦
    ⟨Projectivization.mk F (vec u) (hvec_ne u), by
      ext k; rw [mem_pointSupport_mk_iff]
      by_cases hk0 : k = i₀
      · subst hk0; simpa [vec] using hi₀
      · by_cases hkI : k ∈ I
        · have hkI' : k ∈ I' := Finset.mem_erase.mpr ⟨hk0, hkI⟩
          simp [vec, hk0, hkI', hkI, (u ⟨k, hkI'⟩).ne_zero]
        · have hkI' : k ∉ I' := fun h ↦ hkI (Finset.erase_subset i₀ I h)
          simp [vec, hk0, hkI', hkI]⟩
  refine Equiv.ofBijective fwd ⟨fun u₁ u₂ hu ↦ ?_, fun ⟨Q, hQ⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp (congr_arg Subtype.val hu)
    have hc1 : c = 1 := by simpa [vec] using congr_fun hc i₀
    ext ⟨k, hk⟩
    have hk0 : k ≠ i₀ := (Finset.mem_erase.mp hk).1
    have hkI' : k ∈ I' := hk
    have hck := congr_fun hc k
    simp only [Pi.smul_apply, hc1, one_smul, vec, hk0, ↓reduceIte, hkI', ↓reduceDIte] at hck
    exact hck.symm
  · have hQi₀ : Q.rep i₀ ≠ 0 := mem_pointSupport_iff.mp (hQ ▸ hi₀)
    let u : I' → Fˣ := fun x ↦ Units.mk0 (Q.rep x.1 / Q.rep i₀)
      (div_ne_zero (mem_pointSupport_iff.mp (hQ ▸ Finset.erase_subset i₀ I x.2)) hQi₀)
    refine ⟨u, Subtype.ext ?_⟩
    change Projectivization.mk F (vec u) (hvec_ne u) = Q
    conv_rhs => rw [← Q.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(Q.rep i₀)⁻¹, funext fun k ↦ ?_⟩
    by_cases hk0 : k = i₀
    · subst hk0; simp [vec, inv_mul_cancel₀ hQi₀]
    · by_cases hkI : k ∈ I
      · have hkI' : k ∈ I' := Finset.mem_erase.mpr ⟨hk0, hkI⟩
        simp [vec, hk0, hkI', u, div_eq_inv_mul]
      · have hkI' : k ∉ I' := fun h ↦ hkI (Finset.erase_subset i₀ I h)
        have hQk0 : Q.rep k = 0 := by
          by_contra hne; exact hkI (hQ ▸ mem_pointSupport_iff.mpr hne)
        simp [vec, hk0, hkI', hQk0]

/-- Over a finite field $F$ of order $q$, for every $j \ge 1$ the Hamming support stratum
$\Omega_j = \mathrm{supportStratum}(n, F, j)$ has exact cardinality
$\binom{n+1}{j} (q - 1)^{j - 1}$. -/
theorem card_supportStratum (n : ℕ) (F : Type*) [Field F] [Fintype F] {j : ℕ} (hj : 1 ≤ j) :
    (supportStratum n F j).card = (n + 1).choose j * (Fintype.card F - 1) ^ (j - 1) := by
  classical
  let Pj := (Finset.univ : Finset (Fin (n + 1))).powersetCard j
  let fiber : Finset (Fin (n + 1)) → Finset (PG n F) := fun I ↦
    (Set.toFinite {Q : PG n F | pointSupport Q = I}).toFinset
  have hbiUnion : supportStratum n F j = Pj.biUnion fiber := by
    ext Q; simp only [mem_supportStratum_iff, Finset.mem_biUnion, Pj, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, fiber, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨pointSupport Q, h, rfl⟩, by rintro ⟨I, hI, rfl⟩; exact hI⟩
  have hdisj : (Pj : Set (Finset (Fin (n + 1)))).PairwiseDisjoint fiber := by
    intro I₁ _ I₂ _ hne; change Disjoint (fiber I₁) (fiber I₂); rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂; simp only [fiber, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hQ₁ hQ₂
    exact hne (hQ₁.symm.trans hQ₂)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hcard_fiber : ∀ I ∈ Pj, (fiber I).card = (Fintype.card F - 1) ^ (j - 1) := fun I hI ↦ by
    have hI_card : I.card = j := (Finset.mem_powersetCard.mp hI).2
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hcoe : (fiber I).card = Nat.card {Q : PG n F // pointSupport Q = I} := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; rfl
    rw [hcoe, ← Nat.card_congr (supportFiberEquiv hI_ne), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_units, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.min'_mem I hI_ne), hI_card]
  rw [Finset.sum_congr rfl hcard_fiber, Finset.sum_const, smul_eq_mul]
  simp only [Pj, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- In $\mathrm{PG}(3, F)$, the first Hamming stratum $\Omega_1$ has cardinality $4$. -/
theorem card_supportStratum_three_one (F : Type*) [Field F] [Fintype F] :
    (supportStratum 3 F 1).card = 4 := by
  simpa using card_supportStratum 3 F (j := 1) (by decide)

/-- In $\mathrm{PG}(3, F)$ over a finite field of order $q$, the second Hamming stratum $\Omega_2$
has cardinality $6(q - 1)$. -/
theorem card_supportStratum_three_two (F : Type*) [Field F] [Fintype F] :
    (supportStratum 3 F 2).card = 6 * (Fintype.card F - 1) := by
  rw [card_supportStratum 3 F (j := 2) (by decide)]; simp [Nat.choose]

/-- In $\mathrm{PG}(3, F)$ over a finite field of order $q$, the third Hamming stratum $\Omega_3$
has cardinality $4(q - 1)^2$. -/
theorem card_supportStratum_three_three (F : Type*) [Field F] [Fintype F] :
    (supportStratum 3 F 3).card = 4 * (Fintype.card F - 1) ^ 2 := by
  rw [card_supportStratum 3 F (j := 3) (by decide)]; simp [Nat.choose]

/-- In $\mathrm{PG}(3, F)$ over a finite field of order $q$, the fourth Hamming stratum $\Omega_4$
has cardinality $(q - 1)^3$. -/
theorem card_supportStratum_three_four (F : Type*) [Field F] [Fintype F] :
    (supportStratum 3 F 4).card = (Fintype.card F - 1) ^ 3 := by
  rw [card_supportStratum 3 F (j := 4) (by decide)]; simp

end PointSupportAndStrata

end Papers.arxiv_2608_19550
