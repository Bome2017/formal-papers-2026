module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Harlander, Maizie Quatrone, "Circuit
   Decomposition for Triangulations of Surfaces", arXiv:2609.02701v1,
   https://arxiv.org/abs/2609.02701v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02701.Defs
public import Papers.arxiv_2609_02701.HomotopyAngle
public import Papers.arxiv_2609_02701.Labelings
public import Papers.arxiv_2609_02701.DoubleCover
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Reduced

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Order.Prod.Lex.Basic

/-!
# Section 4, Cohomological Obstruction, and Main Circuit-Decomposition Theorems

Formalization of Section 4 (Lemma 4, Theorem 5, and the singular cohomology obstruction
$\theta(S) \in H^1(|S|; \mathbb{Z}_3)$ via the universal coefficient theorem) together with the
circuit-decomposition statements of Theorem 6 and Theorem 1 from Jens Harlander and Maizie
Quatrone, *Circuit Decompositions for Triangulations of Surfaces* (`arXiv:2609.02701`), under
standard Lean axioms:

- Bridge `isWeakEdgeLabeling_iff_isWeakSurfaceLabeling` unifying the weak labeling predicates of
  Section 3 and Section 5 on closed surface triangulations.
- **Lemma 4** (`IsPathLabeling.closedWalkAngleMod3_eq_zero`): every labelable closed edge path has
  zero angle sum modulo $3$, together with the repaired characterization via local strip labelings
  `IsStripLabeling` (`exists_isStripLabeling_iff_closedWalkAngleMod3_eq_zero`).
- **Theorem 5** (`thetaHom_eq_one_iff_exists_isSurfaceLabeling`,
  `thetaHom_eq_one_iff_exists_twoCircuitDecomposition`): vanishing of $\theta$ on $\pi_1(S, v_0)$
  characterizes both surface labelability and $2$-circuit decomposability on $3$-divisible
  oriented closed surface triangulations.
- **Simplicial $H_1$ and Singular Cohomology Class $\theta(S) \in H^1(|S|; \mathbb{Z}_3)$**
  (`thetaSimplicialH1Hom`, `thetaCohomologyClass`,
  `thetaCohomologyClass_eq_zero_iff_exists_twoCircuitDecomposition`): explicit $1$-cocycle on the
  ordered simplicial chain complex, induced homomorphism on simplicial $H_1$, and transport to
  singular cohomology $H^1(|K|; \mathbb{Z}_3)$ via
  `TauCeti.orderedSimplicialHomologyIsoSingularHomology` and the bijective Kronecker map.
- **Theorem 6** (`exists_twoCircuitDecomposition_iff_orientableDoubleCover`) and **Theorem 1**
  (`orientedModel`, `exists_twoCircuitDecomposition_iff_theta_bar_eq_zero`,
  `exists_twoCircuitDecomposition_iff_thetaCohomologyClass_bar_eq_zero`): a $3$-divisible closed
  surface triangulation admits a $2$-circuit decomposition iff $\theta(\bar S) = 0$.

## Source correspondence

- Bridge between Section 3 and Section 5 weak labelings:
  `isWeakEdgeLabeling_iff_isWeakSurfaceLabeling`.
- Lemma 4 (`main.tex`, lines 249--265):
  `IsPathLabeling.closedWalkAngleMod3_eq_zero`, `IsStripLabeling`,
  `exists_isStripLabeling_iff_closedWalkAngleMod3_eq_zero`.
- Theorem 5 (`main.tex`, lines 267--269):
  `thetaHom_eq_one_iff_exists_isSurfaceLabeling`,
  `thetaHom_eq_one_iff_exists_twoCircuitDecomposition`.
- Simplicial $H_1$ and singular cohomology class $\theta(S) \in H^1(|S|; \mathbb{Z}_3)$
  (`main.tex`, lines 74, 139--140, 246):
  `thetaSimplicialH1Hom`, `thetaSimplicialH1Hom_eq_zero_iff_thetaHom_eq_one`,
  `thetaCohomologyClass`, `thetaCohomologyClass_eq_zero_iff_thetaHom_eq_one`,
  `thetaCohomologyClass_eq_zero_iff_exists_twoCircuitDecomposition`.
- Theorem 6 (`main.tex`, lines 302--304):
  `exists_twoCircuitDecomposition_iff_orientableDoubleCover`.
- Theorem 1 (`main.tex`, lines 74--77, 332):
  `orientedModel`, `exists_twoCircuitDecomposition_iff_theta_bar_eq_zero`,
  `exists_twoCircuitDecomposition_iff_thetaCohomologyClass_bar_eq_zero`.

## Formalization notes

- In Lemma 4 (`main.tex`, lines 249--265), the forward direction
  (`IsPathLabeling` $\Rightarrow \theta(p) \equiv 0 \pmod 3$) holds unconditionally, whereas the
  literal converse can fail when the closed neighborhood $N(p)$ contains a non-contractible loop
  with nonzero $\theta$-value; the repaired equivalence holds for local strip labelings
  `IsStripLabeling` along $p$ (`exists_isStripLabeling_iff_closedWalkAngleMod3_eq_zero`), and
  Theorem 5 is proved directly by parallel transport along spanning walks.
-/

public section

namespace Papers.arxiv_2609_02701

open AbstractSimplicialComplex PreAbstractSimplicialComplex SimpleGraph CategoryTheory Limits

/-! ### 1. Bridge Between Weak Labeling Predicates -/

section WeakLabelingBridge

variable {ι : Type*}

/-- On a closed surface triangulation, `IsWeakEdgeLabeling` (Section 5) and `IsWeakSurfaceLabeling`
(Section 3) are equivalent. -/
theorem isWeakEdgeLabeling_iff_isWeakSurfaceLabeling {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {lam : Sym2 ι → ZMod 3} :
    IsWeakEdgeLabeling K lam ↔ IsWeakSurfaceLabeling K lam := by
  rw [isWeakEdgeLabeling_iff, isWeakSurfaceLabeling_iff]
  refine ⟨fun ⟨hval, hloc⟩ ↦ ⟨fun e he ↦ ?_, fun v m hm c hc ↦ ?_⟩,
    fun ⟨hval, hloc⟩ ↦ ⟨fun u v huv ↦ hval s(u, v) (isEdge_sym2_iff.mpr huv),
      fun v m c hinj hverts hadj ↦ ?_⟩⟩
  · obtain ⟨u, v, rfl, huv⟩ := isEdge_iff.mp he
    exact hval u v huv
  · obtain ⟨hinj, hverts, hadj⟩ := isLinkCycleEnum_iff.mp hc
    exact hloc v m c hinj hverts hadj
  · have hcyc := isInteriorVertex_iff.mp (hK.isInteriorVertex v)
    have hcard : m = (K.vertexLink v).vertices.ncard := by
      rw [hverts, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hm : 3 ≤ m := hcard ▸ hcyc.three_le_ncard_vertices
    exact hloc v hm c (isLinkCycleEnum_iff.mpr ⟨hinj, hverts, hadj⟩)

end WeakLabelingBridge

/-! ### 2. Lemma 4: Path Labelings and Strip Labelings -/

section Lemma4

variable {ι : Type*}

private lemma natCast_mod_three_eq {m : ℕ} (h3 : 3 ∣ m) (k : ℕ) :
    ((k % m : ℕ) : ZMod 3) = (k : ZMod 3) :=
  let ⟨q, hq⟩ := h3
  (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr (hq ▸ Nat.mod_mul_right_mod k 3 q)

private lemma orientedEdgeAngleMod3_eq_sub_of_isOrientedLinkEnum {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {u v w : ι}
    (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w)
    {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι} (hc : IsOrientedLinkEnum K o v hm c)
    {i j : Fin m} (hi : c i = u) (hj : c j = w) :
    orientedEdgeAngleMod3 K o u v w = (j.val : ZMod 3) - (i.val : ZMod 3) := by
  have h3 : 3 ∣ m := hc.isLinkCycleEnum.three_dvd hK hdiv
  have hm3 : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).mpr h3
  rw [orientedEdgeAngleMod3_def, orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho huv hvw hc hi hj,
    natCast_mod_three_eq h3, Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add, hm3, add_zero]

private lemma orientedEdgeAngleMod3_eq_sub_of_starLabeling {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {u v w : ι}
    (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w) {g : Sym2 ι → ZMod 3}
    (hg : ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsOrientedLinkEnum K o v hm c →
      ∃ a : ZMod 3, ∀ j : Fin m, g s(v, c j) = a + (j.val : ZMod 3)) :
    orientedEdgeAngleMod3 K o u v w = g s(v, w) - g s(u, v) := by
  obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
  have hm := (isInteriorVertex_iff.mp (hK.isInteriorVertex v)).three_le_ncard_vertices
  obtain ⟨a, ha⟩ := hg hm c hc
  obtain ⟨i, hi⟩ : u ∈ Set.range c :=
    (isOrientedLinkEnum_iff.mp hc).2.1 ▸ mem_vertices_vertexLink_iff.mpr huv.symm
  obtain ⟨j, hj⟩ : w ∈ Set.range c :=
    (isOrientedLinkEnum_iff.mp hc).2.1 ▸ mem_vertices_vertexLink_iff.mpr hvw
  rw [orientedEdgeAngleMod3_eq_sub_of_isOrientedLinkEnum hK hdiv ho huv hvw hc hi hj,
    ← hi, ← hj, Sym2.eq_swap (a := c i) (b := v), ha i, ha j]
  ring

private lemma closedWalk_getVert_mod_eq {G : SimpleGraph ι} {v₀ : ι}
    (p : G.Walk v₀ v₀) (i : Fin p.length) :
    p.getVert ((i.val + 1) % p.length) = p.getVert (i.val + 1) := by
  by_cases hlt : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i.val + 1 = p.length := by omega
    rw [heq, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

private lemma closedWalk_adj_next {G : SimpleGraph ι} {v₀ : ι}
    (p : G.Walk v₀ v₀) (i : Fin p.length) :
    G.Adj (p.getVert (i.val + 1)) (p.getVert ((i.val + 1) % p.length + 1)) := by
  rw [← closedWalk_getVert_mod_eq p i]
  exact p.adj_getVert_succ (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))

private lemma sum_fin_cycNext_sub {n : ℕ} (hn : 0 < n) (g : Fin n → ZMod 3) :
    (∑ i : Fin n, (g (cycNext hn i) - g i)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hbij : Function.Bijective (cycNext hn) :=
    ⟨fun a b h ↦ by simpa [cycPrev_cycNext] using congrArg (cycPrev hn) h,
     fun b ↦ ⟨cycPrev hn b, cycNext_cycPrev hn b⟩⟩
  rw [Fintype.sum_bijective (cycNext hn) hbij _ _ (fun _ ↦ rfl), sub_self]

/-- A **strip labeling** along a closed edge path `p` assigns to each step `i : Fin p.length` a
local star labeling `f i` at vertex `p.getVert i.val` such that consecutive stars agree on the
shared edge `s(p.getVert i.val, p.getVert (i.val + 1))` of `p`. -/
def IsStripLabeling (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) {v₀ : ι}
    (p : K.oneSkeleton.Walk v₀ v₀) (f : Fin p.length → Sym2 ι → ZMod 3) : Prop :=
  (∀ i : Fin p.length,
    ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsOrientedLinkEnum K o (p.getVert i.val) hm c →
      ∃ a : ZMod 3, ∀ j : Fin m, f i s(p.getVert i.val, c j) = a + (j.val : ZMod 3)) ∧
  ∀ i : Fin p.length,
    f i s(p.getVert i.val, p.getVert (i.val + 1)) =
      f ⟨(i.val + 1) % p.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
        s(p.getVert i.val, p.getVert (i.val + 1))

theorem isStripLabeling_def (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) {v₀ : ι}
    (p : K.oneSkeleton.Walk v₀ v₀) (f : Fin p.length → Sym2 ι → ZMod 3) :
    IsStripLabeling K o p f ↔
      (∀ i : Fin p.length,
        ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsOrientedLinkEnum K o (p.getVert i.val) hm c →
          ∃ a : ZMod 3, ∀ j : Fin m, f i s(p.getVert i.val, c j) = a + (j.val : ZMod 3)) ∧
      ∀ i : Fin p.length,
        f i s(p.getVert i.val, p.getVert (i.val + 1)) =
          f ⟨(i.val + 1) % p.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
            s(p.getVert i.val, p.getVert (i.val + 1)) := by
  rfl

@[simp, grind =]
theorem isStripLabeling_iff {K : AbstractSimplicialComplex ι} {o : ι → ι → ι → Bool} {v₀ : ι}
    {p : K.oneSkeleton.Walk v₀ v₀} {f : Fin p.length → Sym2 ι → ZMod 3} :
    IsStripLabeling K o p f ↔
      (∀ i : Fin p.length,
        ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsOrientedLinkEnum K o (p.getVert i.val) hm c →
          ∃ a : ZMod 3, ∀ j : Fin m, f i s(p.getVert i.val, c j) = a + (j.val : ZMod 3)) ∧
      ∀ i : Fin p.length,
        f i s(p.getVert i.val, p.getVert (i.val + 1)) =
          f ⟨(i.val + 1) % p.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
            s(p.getVert i.val, p.getVert (i.val + 1)) := by
  rfl

private noncomputable def localStarLabeling (K : AbstractSimplicialComplex ι)
    (o : ι → ι → ι → Bool) (v w : ι) (val : ZMod 3) (e : Sym2 ι) : ZMod 3 := by
  classical
  exact if h : ∃ x : ι, e = s(v, x) ∧ K.oneSkeleton.Adj v x then
    val + orientedEdgeAngleMod3 K o w v h.choose
  else 0

private lemma localStarLabeling_apply (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    {v w x : ι} (hvx : K.oneSkeleton.Adj v x) (val : ZMod 3) :
    localStarLabeling K o v w val s(v, x) = val + orientedEdgeAngleMod3 K o w v x := by
  classical
  have hex : ∃ y : ι, s(v, x) = s(v, y) ∧ K.oneSkeleton.Adj v y := ⟨x, rfl, hvx⟩
  simp only [localStarLabeling, hex, ↓reduceDIte]
  have hch : hex.choose = x := by
    rcases Sym2.eq_iff.mp hex.choose_spec.1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h.symm
    · exact absurd h hex.choose_spec.2.ne
  rw [hch]

/-- **Repaired Lemma 4** (`main.tex`, lines 249--265):
A closed edge path `p` in a $3$-divisible oriented closed surface triangulation admits a local
strip labeling along `p` if and only if $\theta(p) \equiv 0 \pmod 3$. -/
theorem exists_isStripLabeling_iff_closedWalkAngleMod3_eq_zero {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    (p : K.oneSkeleton.Walk v₀ v₀) :
    (∃ f : Fin p.length → Sym2 ι → ZMod 3, IsStripLabeling K o p f) ↔
      closedWalkAngleMod3 K o p = 0 := by
  rcases Nat.eq_zero_or_pos p.length with hlen0 | hpos
  · have hno : ∀ i : Fin p.length, False := fun i ↦ by have := i.isLt; omega
    constructor
    · intro _
      rw [closedWalkAngleMod3_def]
      exact Finset.sum_eq_zero fun i _ ↦ (hno i).elim
    · intro _
      exact ⟨fun i ↦ (hno i).elim, fun i ↦ (hno i).elim, fun i ↦ (hno i).elim⟩
  · constructor
    · rintro ⟨f, hstar, hcompat⟩
      rw [closedWalkAngleMod3_def]
      let g : Fin p.length → ZMod 3 := fun i ↦ f i s(p.getVert i.val, p.getVert (i.val + 1))
      have hterm : ∀ i : Fin p.length,
          orientedEdgeAngleMod3 K o (p.getVert i.val) (p.getVert (i.val + 1))
            (p.getVert ((i.val + 1) % p.length + 1)) = g (cycNext hpos i) - g i := by
        intro i
        let j : Fin p.length := cycNext hpos i
        have hj_eq : j = ⟨(i.val + 1) % p.length, Nat.mod_lt _ hpos⟩ :=
          Fin.ext (cycNext_val hpos i)
        have hjval : j.val = (i.val + 1) % p.length := cycNext_val hpos i
        have hjv : p.getVert j.val = p.getVert (i.val + 1) :=
          hjval.symm ▸ closedWalk_getVert_mod_eq p i
        have h1 := orientedEdgeAngleMod3_eq_sub_of_starLabeling hK hdiv ho
          (p.adj_getVert_succ i.isLt) (closedWalk_adj_next p i) (g := f j)
          (fun hm c hc ↦ hjv ▸ hstar j hm c (hjv.symm ▸ hc))
        rw [h1, hj_eq, ← hcompat i, ← hj_eq]
        dsimp only [g]
        congr 1
        rw [hjv, hjval]
      simp_rw [hterm]
      exact sum_fin_cycNext_sub hpos g
    · intro h0
      let stepAngle (t : ℕ) : ZMod 3 :=
        orientedEdgeAngleMod3 K o (p.getVert t) (p.getVert (t + 1))
          (p.getVert ((t + 1) % p.length + 1))
      let L : Fin p.length → ZMod 3 := fun i ↦ ∑ t ∈ Finset.range i.val, stepAngle t
      have hL_next : ∀ i : Fin p.length, L (cycNext hpos i) = L i + stepAngle i.val := by
        intro i
        by_cases hlt : i.val + 1 < p.length
        · have hval : (cycNext hpos i).val = i.val + 1 := by
            simp only [cycNext_val, Nat.mod_eq_of_lt hlt]
          simp only [L, hval, Finset.sum_range_succ]
        · have heq : i.val + 1 = p.length := by omega
          have hval : (cycNext hpos i).val = 0 := by
            simp only [cycNext_val, heq, Nat.mod_self]
          simp only [L, hval, Finset.range_zero, Finset.sum_empty]
          have hsum : (∑ t ∈ Finset.range i.val, stepAngle t) + stepAngle i.val =
              closedWalkAngleMod3 K o p := by
            rw [← Finset.sum_range_succ, heq, closedWalkAngleMod3_def,
              Fin.sum_univ_eq_sum_range stepAngle p.length]
          rw [hsum, h0]
      let f : Fin p.length → Sym2 ι → ZMod 3 := fun i ↦
        localStarLabeling K o (p.getVert i.val) (p.getVert (i.val + 1)) (L i)
      refine ⟨f, fun i m hm c hc ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨k₀, hk₀⟩ : p.getVert (i.val + 1) ∈ Set.range c :=
          (isOrientedLinkEnum_iff.mp hc).2.1 ▸
            mem_vertices_vertexLink_iff.mpr (p.adj_getVert_succ i.isLt)
        refine ⟨L i - (k₀.val : ZMod 3), fun j ↦ ?_⟩
        dsimp only [f]
        rw [localStarLabeling_apply K o (hc.isLinkCycleEnum.adj_vert j),
          orientedEdgeAngleMod3_eq_sub_of_isOrientedLinkEnum hK hdiv ho
            (p.adj_getVert_succ i.isLt).symm (hc.isLinkCycleEnum.adj_vert j) hc hk₀ rfl]
        ring
      · let j : Fin p.length := cycNext hpos i
        have hj_eq : j = ⟨(i.val + 1) % p.length, Nat.mod_lt _ hpos⟩ :=
          Fin.ext (cycNext_val hpos i)
        have hjval : j.val = (i.val + 1) % p.length := cycNext_val hpos i
        have hjv : p.getVert j.val = p.getVert (i.val + 1) :=
          hjval.symm ▸ closedWalk_getVert_mod_eq p i
        have hadj_i : K.oneSkeleton.Adj (p.getVert i.val) (p.getVert (i.val + 1)) :=
          p.adj_getVert_succ i.isLt
        have hadj_j : K.oneSkeleton.Adj (p.getVert j.val) (p.getVert (j.val + 1)) :=
          p.adj_getVert_succ j.isLt
        have hLHS : f i s(p.getVert i.val, p.getVert (i.val + 1)) = L i := by
          dsimp only [f]
          rw [localStarLabeling_apply K o hadj_i, orientedEdgeAngleMod3_self hK ho hadj_i.symm,
            add_zero]
        have hRHS : f j s(p.getVert i.val, p.getVert (i.val + 1)) =
            L j + orientedEdgeAngleMod3 K o (p.getVert (j.val + 1)) (p.getVert j.val)
              (p.getVert i.val) := by
          dsimp only [f]
          rw [← hjv, Sym2.eq_swap, localStarLabeling_apply K o (hjv ▸ hadj_i.symm)]
        have hcancel : orientedEdgeAngleMod3 K o (p.getVert i.val) (p.getVert j.val)
              (p.getVert (j.val + 1)) +
            orientedEdgeAngleMod3 K o (p.getVert (j.val + 1)) (p.getVert j.val)
              (p.getVert i.val) = 0 := by
          rw [orientedEdgeAngleMod3_add hK hdiv ho (hjv ▸ hadj_i) hadj_j (hjv ▸ hadj_i.symm),
            orientedEdgeAngleMod3_self hK ho (hjv ▸ hadj_i)]
        rw [← hj_eq, hLHS, hRHS, hL_next i]
        have hstep : stepAngle i.val = orientedEdgeAngleMod3 K o (p.getVert i.val)
            (p.getVert j.val) (p.getVert (j.val + 1)) := by
          simp only [stepAngle, j, cycNext_val]
          rw [closedWalk_getVert_mod_eq p i]
        rw [hstep]
        linear_combination -hcancel

/-- **Lemma 4 (forward direction)** (`main.tex`, lines 249--261):
If a closed edge path `p` admits a path labeling `lam`, then its interior angle sum modulo $3$
vanishes. -/
theorem IsPathLabeling.closedWalkAngleMod3_eq_zero {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    {p : K.oneSkeleton.Walk v₀ v₀} {lam : Sym2 ι → ZMod 3}
    (hlam : IsPathLabeling K o p lam) :
    closedWalkAngleMod3 K o p = 0 :=
  (exists_isStripLabeling_iff_closedWalkAngleMod3_eq_zero hK hdiv ho p).mp
    ⟨fun _ ↦ lam, fun _ _ hm c hc ↦
      (isPathLabeling_iff.mp hlam) _ (p.getVert_mem_support _) hm c hc, fun _ ↦ rfl⟩

end Lemma4

/-! ### 3. Theorem 5: Vanishing of $\theta$ Characterizes Labelings and Decompositions -/

section Theorem5

variable {ι : Type*}

private noncomputable def openWalkAngleMod3 (K : AbstractSimplicialComplex ι)
    (o : ι → ι → ι → Bool) : ∀ {a b : ι}, K.oneSkeleton.Walk a b → ZMod 3
  | _, _, .nil => 0
  | _, _, .cons _ .nil => 0
  | u, _, @Walk.cons _ _ _ v _ _ (@Walk.cons _ _ _ w _ hvw q) =>
      orientedEdgeAngleMod3 K o u v w + openWalkAngleMod3 K o (.cons hvw q)

private lemma openWalkAngleMod3_append (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) :
    ∀ {u v t : ι} (w₁ : K.oneSkeleton.Walk u v) (w₂ : K.oneSkeleton.Walk v t),
      0 < w₁.length → 0 < w₂.length →
      openWalkAngleMod3 K o (w₁.append w₂) = openWalkAngleMod3 K o w₁ +
        orientedEdgeAngleMod3 K o (w₁.getVert (w₁.length - 1)) v (w₂.getVert 1) +
        openWalkAngleMod3 K o w₂
  | _, _, _, .nil, _, h₁, _ => by simp at h₁
  | _, _, _, .cons _ .nil, w₂, _, h₂ => by
    cases w₂ with | nil => simp at h₂ | cons _ _ => simp [openWalkAngleMod3]
  | u, v, _, @Walk.cons _ _ _ z₁ _ h₁ (@Walk.cons _ _ _ z₂ _ h₁' q₁), w₂, _, h₂ => by
    let q' : K.oneSkeleton.Walk z₁ v := .cons h₁' q₁
    have hq' : 0 < q'.length := by simp [q']
    change orientedEdgeAngleMod3 K o u z₁ z₂ + openWalkAngleMod3 K o (q'.append w₂) =
      (orientedEdgeAngleMod3 K o u z₁ z₂ + openWalkAngleMod3 K o q') +
      orientedEdgeAngleMod3 K o ((Walk.cons h₁ q').getVert ((Walk.cons h₁ q').length - 1)) v
        (w₂.getVert 1) + openWalkAngleMod3 K o w₂
    rw [openWalkAngleMod3_append K o q' w₂ hq' h₂]
    have hlast : (Walk.cons h₁ q').getVert ((Walk.cons h₁ q').length - 1) =
        q'.getVert (q'.length - 1) := by
      simp only [Walk.length_cons, Nat.add_sub_cancel]; exact q'.getVert_cons h₁ (by omega)
    rw [hlast]; ring

private lemma openWalkAngleMod3_eq_sum_fin (K : AbstractSimplicialComplex ι)
    (o : ι → ι → ι → Bool) :
    ∀ {a b t : ι} (hab : K.oneSkeleton.Adj a b) (q : K.oneSkeleton.Walk b t),
      openWalkAngleMod3 K o (.cons hab q) = ∑ i : Fin q.length,
        orientedEdgeAngleMod3 K o ((Walk.cons hab q).getVert i.val)
          ((Walk.cons hab q).getVert (i.val + 1)) ((Walk.cons hab q).getVert (i.val + 2))
  | _, _, _, _, .nil => (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
  | a, b, _, hab, @Walk.cons _ _ _ c _ hbc q' => by
    rw [Walk.length_cons, Fin.sum_univ_succ]
    simp only [openWalkAngleMod3, Fin.val_zero, Fin.val_succ]
    have h0 : (Walk.cons hab (Walk.cons hbc q')).getVert 0 = a := rfl
    have h1 : (Walk.cons hab (Walk.cons hbc q')).getVert 1 = b := rfl
    have h2 : (Walk.cons hab (Walk.cons hbc q')).getVert 2 = c := by
      simp [Walk.getVert_cons_succ, Walk.getVert_zero]
    rw [h0, h1, h2, openWalkAngleMod3_eq_sum_fin K o hbc q']; congr 1

private lemma closedWalkAngleMod3_eq_open_add (K : AbstractSimplicialComplex ι)
    (o : ι → ι → ι → Bool) {u : ι} (p : K.oneSkeleton.Walk u u) (hp : 0 < p.length) :
    closedWalkAngleMod3 K o p = openWalkAngleMod3 K o p +
      orientedEdgeAngleMod3 K o (p.getVert (p.length - 1)) u (p.getVert 1) := by
  rcases p with _ | ⟨hab, q⟩; · simp at hp
  rw [closedWalkAngleMod3_def]
  let w : K.oneSkeleton.Walk u u := .cons hab q
  change (∑ i : Fin (q.length + 1), orientedEdgeAngleMod3 K o (w.getVert i.val)
      (w.getVert (i.val + 1)) (w.getVert ((i.val + 1) % (q.length + 1) + 1))) =
    openWalkAngleMod3 K o w + orientedEdgeAngleMod3 K o (w.getVert q.length) u (w.getVert 1)
  rw [Fin.sum_univ_castSucc, openWalkAngleMod3_eq_sum_fin K o hab q]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_castSucc, Nat.mod_eq_of_lt (by omega : i.val + 1 < q.length + 1)]
  · simp only [Fin.val_last, Nat.mod_self, zero_add]
    rw [show w.getVert (q.length + 1) = u from w.getVert_length]

private lemma orientedEdgeAngleMod3_symm_neg {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {a b c : ι}
    (hab : K.oneSkeleton.Adj a b) (hbc : K.oneSkeleton.Adj b c) :
    orientedEdgeAngleMod3 K o c b a = -orientedEdgeAngleMod3 K o a b c := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [orientedEdgeAngleMod3_add hK hdiv ho hbc.symm hab.symm hbc,
    orientedEdgeAngleMod3_self hK ho hbc.symm]

private lemma openWalkAngleMod3_reverse {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) :
    ∀ {a b : ι} (w : K.oneSkeleton.Walk a b),
      openWalkAngleMod3 K o w.reverse = -openWalkAngleMod3 K o w
  | _, _, .nil => by simp [openWalkAngleMod3]
  | _, _, .cons _ .nil => by simp [openWalkAngleMod3]
  | u, b, @Walk.cons _ _ _ v _ huv (@Walk.cons _ _ _ w _ hvw q) => by
    let q' : K.oneSkeleton.Walk v b := .cons hvw q
    have hq' : 0 < q'.length := by simp [q']
    have hr : (Walk.cons huv q').reverse = q'.reverse.append (.cons huv.symm .nil) := by
      simp [Walk.reverse_cons]
    have hlast : q'.reverse.getVert (q'.reverse.length - 1) = w := by
      rw [Walk.length_reverse, Walk.getVert_reverse]
      have hlen : q'.length - (q'.length - 1) = 1 := by omega
      rw [hlen]; simp [q']
    rw [hr, openWalkAngleMod3_append K o q'.reverse (.cons huv.symm .nil)
      (by simp [q']) (by simp), openWalkAngleMod3_reverse hK hdiv ho q', hlast]
    simp only [openWalkAngleMod3, Walk.getVert_cons_succ, Walk.getVert_zero, add_zero]
    rw [orientedEdgeAngleMod3_symm_neg hK hdiv ho huv hvw]
    ring

private lemma closedWalkAngleMod3_eq_zero_of_all_at {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    (hall : ∀ p : K.oneSkeleton.Walk v₀ v₀, closedWalkAngleMod3 K o p = 0)
    {u : ι} (q : K.oneSkeleton.Walk u u) : closedWalkAngleMod3 K o q = 0 := by
  obtain ⟨r⟩ := hK.isSurfaceTriangulation.oneSkeleton_connected v₀ u
  have h1 := hall (r.append (q.append r.reverse))
  have h2 : closedWalkAngleMod3 K o (r.reverse.append r) = 0 := by
    rw [closedWalkAngleMod3_of_relHomotopic hK hdiv ho (Walk.RelHomotopic.reverse_append_self r),
      closedWalkAngleMod3_nil]
  rw [closedWalkAngleMod3_append_comm K o r (q.append r.reverse), ← Walk.append_assoc,
    closedWalkAngleMod3_append_comm K o q (r.reverse.append r),
    closedWalkAngleMod3_append hK hdiv ho (r.reverse.append r) q, h2, zero_add] at h1
  exact h1

private lemma getVert_one_append_pos {G : SimpleGraph ι} {u v t : ι} (w₁ : G.Walk u v)
    (w₂ : G.Walk v t) (h₁ : 0 < w₁.length) : (w₁.append w₂).getVert 1 = w₁.getVert 1 := by
  cases w₁ with | nil => simp at h₁ | cons _ _ => simp

private lemma getVert_pred_append_pos {G : SimpleGraph ι} :
    ∀ {u v t : ι} (w₁ : G.Walk u v) (w₂ : G.Walk v t), 0 < w₂.length →
      (w₁.append w₂).getVert ((w₁.append w₂).length - 1) = w₂.getVert (w₂.length - 1)
  | _, _, _, .nil, _, _ => by simp
  | _, _, _, .cons h q, w₂, h₂ => by
    have hlen : 0 < (q.append w₂).length := by simp; omega
    simp only [Walk.cons_append, Walk.length_cons, Nat.add_sub_cancel]
    rw [(q.append w₂).getVert_cons h (by omega)]
    exact getVert_pred_append_pos q w₂ h₂

private lemma getVert_pred_cons_append_edge {G : SimpleGraph ι} {u₀ v₀ x y : ι}
    (hu₀v₀ : G.Adj u₀ v₀) (w : G.Walk v₀ x) (hxy : G.Adj x y) :
    (Walk.cons hu₀v₀ (w.append (.cons hxy .nil))).getVert
      ((Walk.cons hu₀v₀ (w.append (.cons hxy .nil))).length - 1) = x := by
  rw [Walk.length_cons, Nat.add_sub_cancel,
    (w.append (.cons hxy .nil)).getVert_cons hu₀v₀ (by simp),
    getVert_pred_append_pos w (.cons hxy .nil) (by simp)]
  simp

/-- **Theorem 5 (surface-labeling form)** (`main.tex`,
lines 267--269): On a $3$-divisible oriented closed surface triangulation `(K, o)` with basepoint
`v₀`, the angle homomorphism `thetaHom` is trivial if and only if `(K, o)` admits a surface
labeling. -/
theorem thetaHom_eq_one_iff_exists_isSurfaceLabeling {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    thetaHom hK hdiv ho v₀ = 1 ↔ ∃ lam : Sym2 ι → ZMod 3, IsSurfaceLabeling K o lam := by
  classical
  constructor
  · intro hθ
    have hall : ∀ p : K.oneSkeleton.Walk v₀ v₀, closedWalkAngleMod3 K o p = 0 :=
      (thetaHom_eq_one_iff hK hdiv ho).mp hθ
    obtain ⟨c₀, hc₀⟩ := exists_isOrientedLinkEnum hK ho v₀
    have hm₀ : 0 < (K.vertexLink v₀).vertices.ncard := by
      have := (isInteriorVertex_iff.mp (hK.isInteriorVertex v₀)).three_le_ncard_vertices; omega
    let u₀ : ι := c₀ ⟨0, hm₀⟩
    have hu₀v₀ : K.oneSkeleton.Adj u₀ v₀ := (hc₀.isLinkCycleEnum.adj_vert ⟨0, hm₀⟩).symm
    let transport : ∀ {x y : ι}, K.oneSkeleton.Walk v₀ x → K.oneSkeleton.Adj x y → ZMod 3 :=
      fun w hxy ↦ openWalkAngleMod3 K o (.cons hu₀v₀ (w.append (.cons hxy .nil)))
    have hpath_indep : ∀ {x y : ι} (w₁ w₂ : K.oneSkeleton.Walk v₀ x) (hxy : K.oneSkeleton.Adj x y),
        transport w₁ hxy = transport w₂ hxy := by
      intro x y w₁ w₂ hxy
      let A₁ : K.oneSkeleton.Walk u₀ y := .cons hu₀v₀ (w₁.append (.cons hxy .nil))
      let A₂ : K.oneSkeleton.Walk u₀ y := .cons hu₀v₀ (w₂.append (.cons hxy .nil))
      have hA₁_pos : 0 < A₁.length := by simp [A₁]
      have hA₂_pos : 0 < A₂.length := by simp [A₂]
      have hA₁_one : A₁.getVert 1 = v₀ := by simp [A₁]
      have hA₁_last : A₁.getVert (A₁.length - 1) = x :=
        getVert_pred_cons_append_edge hu₀v₀ w₁ hxy
      have hA₂r_one : A₂.reverse.getVert 1 = x := by
        rw [Walk.getVert_reverse]
        exact getVert_pred_cons_append_edge hu₀v₀ w₂ hxy
      have hA₂r_last : A₂.reverse.getVert (A₂.reverse.length - 1) = v₀ := by
        rw [Walk.length_reverse, Walk.getVert_reverse]
        have hlen : A₂.length - (A₂.length - 1) = 1 := by omega
        rw [hlen]; simp [A₂]
      have h0 := closedWalkAngleMod3_eq_zero_of_all_at hK hdiv ho hall (A₁.append A₂.reverse)
      rw [closedWalkAngleMod3_eq_open_add K o (A₁.append A₂.reverse) (by simp [A₁]),
        openWalkAngleMod3_append K o A₁ A₂.reverse hA₁_pos
          (by simpa [Walk.length_reverse] using hA₂_pos),
        getVert_one_append_pos A₁ A₂.reverse hA₁_pos,
        getVert_pred_append_pos A₁ A₂.reverse (by simpa [Walk.length_reverse] using hA₂_pos),
        hA₁_one, hA₁_last, hA₂r_one, hA₂r_last, openWalkAngleMod3_reverse hK hdiv ho A₂,
        orientedEdgeAngleMod3_self hK ho hxy, orientedEdgeAngleMod3_self hK ho hu₀v₀.symm] at h0
      exact sub_eq_zero.mp (by linear_combination h0)
    have hsymm : ∀ {x y : ι} (w : K.oneSkeleton.Walk v₀ x) (hxy : K.oneSkeleton.Adj x y),
        transport (w.append (.cons hxy .nil)) hxy.symm = transport w hxy := by
      intro x y w hxy
      let A : K.oneSkeleton.Walk u₀ y := .cons hu₀v₀ (w.append (.cons hxy .nil))
      have heq : Walk.cons hu₀v₀ ((w.append (.cons hxy .nil)).append (.cons hxy.symm .nil)) =
          A.append (.cons hxy.symm .nil) := by simp [A]
      have hlast : A.getVert (A.length - 1) = x := getVert_pred_cons_append_edge hu₀v₀ w hxy
      change openWalkAngleMod3 K o
          (Walk.cons hu₀v₀ ((w.append (.cons hxy .nil)).append (.cons hxy.symm .nil))) =
        openWalkAngleMod3 K o A
      rw [heq, openWalkAngleMod3_append K o A (.cons hxy.symm .nil) (by simp [A]) (by simp),
        hlast]
      simp only [openWalkAngleMod3, Walk.getVert_cons_succ, Walk.getVert_zero,
        orientedEdgeAngleMod3_self hK ho hxy, add_zero]
    have hstep : ∀ {x y z : ι} (w : K.oneSkeleton.Walk v₀ x) (hxy : K.oneSkeleton.Adj x y)
        (hxz : K.oneSkeleton.Adj x z),
        transport w hxz = transport w hxy + orientedEdgeAngleMod3 K o y x z := by
      intro x y z w hxy hxz
      let A : K.oneSkeleton.Walk u₀ x := .cons hu₀v₀ w
      have hA_pos : 0 < A.length := by simp [A]
      have hA_adj : K.oneSkeleton.Adj (A.getVert (A.length - 1)) x := by
        have hlen : A.length - 1 < A.length := by omega
        have := A.adj_getVert_succ hlen
        rwa [Nat.sub_add_cancel (by omega), Walk.getVert_length] at this
      have heq : ∀ {t : ι} (hxt : K.oneSkeleton.Adj x t),
          transport w hxt = openWalkAngleMod3 K o A +
            orientedEdgeAngleMod3 K o (A.getVert (A.length - 1)) x t := fun hxt ↦ by
        change openWalkAngleMod3 K o (A.append (.cons hxt .nil)) = _
        rw [openWalkAngleMod3_append K o A (.cons hxt .nil) hA_pos (by simp)]
        simp [openWalkAngleMod3]
      rw [heq hxz, heq hxy, add_assoc,
        orientedEdgeAngleMod3_add hK hdiv ho hA_adj hxy hxz]
    let pickWalk (x : ι) : K.oneSkeleton.Walk v₀ x :=
      (hK.isSurfaceTriangulation.oneSkeleton_connected v₀ x).some
    let lamRaw (x y : ι) : ZMod 3 :=
      if h : K.oneSkeleton.Adj x y then transport (pickWalk x) h else 0
    have hlamRaw_symm : ∀ x y : ι, lamRaw x y = lamRaw y x := fun x y ↦ by
      by_cases hxy : K.oneSkeleton.Adj x y
      · simp only [lamRaw, hxy, hxy.symm, ↓reduceDIte]
        rw [← hsymm (pickWalk x) hxy, hpath_indep]
      · have hyx : ¬ K.oneSkeleton.Adj y x := fun h ↦ hxy h.symm
        simp only [lamRaw, hxy, hyx, ↓reduceDIte]
    let lam : Sym2 ι → ZMod 3 := Sym2.lift ⟨lamRaw, hlamRaw_symm⟩
    refine ⟨lam, isSurfaceLabeling_iff.mpr fun v m hm c hc ↦ ?_⟩
    have hm0 : 0 < m := by omega
    refine ⟨lam s(v, c ⟨0, hm0⟩), fun i ↦ ?_⟩
    have hv0 : K.oneSkeleton.Adj v (c ⟨0, hm0⟩) := hc.isLinkCycleEnum.adj_vert ⟨0, hm0⟩
    have hvi : K.oneSkeleton.Adj v (c i) := hc.isLinkCycleEnum.adj_vert i
    change lamRaw v (c i) = lamRaw v (c ⟨0, hm0⟩) + (i.val : ZMod 3)
    simp only [lamRaw, hv0, hvi, ↓reduceDIte]
    rw [hstep (pickWalk v) hv0 hvi,
      orientedEdgeAngleMod3_eq_sub_of_isOrientedLinkEnum hK hdiv ho hv0.symm hvi hc rfl rfl]
    simp
  · rintro ⟨lam, hlam⟩
    exact (thetaHom_eq_one_iff hK hdiv ho).mpr fun p ↦
      IsPathLabeling.closedWalkAngleMod3_eq_zero hK hdiv ho (lam := lam)
        (isPathLabeling_iff.mpr fun x _ _ hm c hc ↦ (isSurfaceLabeling_iff.mp hlam) x hm c hc)

/-- **Theorem 5** (`main.tex`, lines 267--269):
A $3$-divisible oriented closed surface triangulation `(K, o)` admits a $2$-circuit decomposition
if and only if its angle homomorphism `thetaHom` is trivial. -/
theorem thetaHom_eq_one_iff_exists_twoCircuitDecomposition {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    thetaHom hK hdiv ho v₀ = 1 ↔ ∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C := by
  rw [thetaHom_eq_one_iff_exists_isSurfaceLabeling hK hdiv ho v₀,
    exists_twoCircuitDecomposition_iff_exists_isWeakSurfaceLabeling hK hdiv]
  exact ⟨fun ⟨lam, hlam⟩ ↦ ⟨toWeakLabeling lam, hlam.toWeakLabeling hK hdiv ho⟩,
    fun ⟨lam', hlam'⟩ ↦ let ⟨lam, hlam, _, _⟩ := hlam'.exists_isSurfaceLabeling hK hdiv ho
      ⟨lam, hlam⟩⟩

end Theorem5

/-! ### 4. Simplicial $H_1$ and Singular Cohomology Class $\theta(S) \in H^1(|S|; \mathbb{Z}_3)$ -/

section SimplicialAndSingularCohomology

open TauCeti

section SimplicialH1

variable {ι : Type} [LinearOrder ι]

private noncomputable def spanningWalk {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v₀ u : ι) : K.oneSkeleton.Walk v₀ u :=
  if h : u = v₀ then h ▸ .nil
  else (hK.isSurfaceTriangulation.oneSkeleton_connected v₀ u).some

private lemma spanningWalk_self {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v₀ : ι) :
    spanningWalk hK v₀ v₀ = .nil := by
  simp [spanningWalk]

private lemma adj_of_realizationCell_one {K : AbstractSimplicialComplex ι}
    (e : K.RealizationCell 1) :
    K.oneSkeleton.Adj (e.vertexEmbedding 0) (e.vertexEmbedding 1) := by
  refine AbstractSimplicialComplex.oneSkeleton_adj.mpr
    ⟨e.vertexEmbedding.injective.ne (by decide), ?_⟩
  have heq : ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Finset ι) = e.1.1 := by
    rw [← e.image_vertexEmbedding]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
      fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi.symm, Or.inr hi.symm]⟩
  rw [heq]; exact e.1.2

private noncomputable def edgeLoop {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (v₀ : ι) {u v : ι} (huv : K.oneSkeleton.Adj u v) :
    K.oneSkeleton.Walk v₀ v₀ :=
  (spanningWalk hK v₀ u).append (.cons huv (spanningWalk hK v₀ v).reverse)

private lemma closedWalkAngleMod3_edgeLoop_symm {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) {u v : ι}
    (huv : K.oneSkeleton.Adj u v) :
    closedWalkAngleMod3 K o (edgeLoop hK v₀ huv.symm) =
      -closedWalkAngleMod3 K o (edgeLoop hK v₀ huv) := by
  have hrev : (edgeLoop hK v₀ huv).reverse = edgeLoop hK v₀ huv.symm := by
    simp only [edgeLoop, Walk.reverse_append, Walk.reverse_cons, Walk.reverse_reverse]
    rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
  rw [← hrev, closedWalkAngleMod3_reverse hK hdiv ho]

/-- The $1$-cocycle on ordered simplicial $1$-chains sending an ordered $1$-cell `[u < v]` to the
interior angle sum modulo $3$ of the fundamental loop `w u ++ [u, v] ++ (w v).reverse`. -/
noncomputable def thetaOrderedCocycle {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (o : ι → ι → ι → Bool) (v₀ : ι) :
    OrderedSimplicialChain K ℤ 1 →ₗ[ℤ] ZMod 3 :=
  Finsupp.linearCombination ℤ fun e : K.RealizationCell 1 ↦
    closedWalkAngleMod3 K o (edgeLoop hK v₀ (adj_of_realizationCell_one e))

private lemma thetaOrderedCocycle_single_one {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (o : ι → ι → ι → Bool) (v₀ : ι)
    (e : K.RealizationCell 1) :
    thetaOrderedCocycle hK o v₀ (Finsupp.single e 1) =
      closedWalkAngleMod3 K o (edgeLoop hK v₀ (adj_of_realizationCell_one e)) := by
  simp [thetaOrderedCocycle]

private lemma thetaOrderedCocycle_boundaryCell {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι)
    (c : K.RealizationCell 2) :
    thetaOrderedCocycle hK o v₀ (OrderedSimplicialChain.boundaryCell ℤ c) = 0 := by
  rw [OrderedSimplicialChain.boundaryCell_def, map_sum, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, Even.neg_pow (by decide : Even 2), one_pow, map_neg,
    thetaOrderedCocycle_single_one]
  let a := c.vertexEmbedding 0
  let b := c.vertexEmbedding 1
  let d := c.vertexEmbedding 2
  have hf00 : (c.face 0).vertexEmbedding 0 = b := by
    rw [congrFun (c.vertexEmbedding_face 0) 0]; rfl
  have hf01 : (c.face 0).vertexEmbedding 1 = d := by
    rw [congrFun (c.vertexEmbedding_face 0) 1]; rfl
  have hf10 : (c.face 1).vertexEmbedding 0 = a := by
    rw [congrFun (c.vertexEmbedding_face 1) 0]; rfl
  have hf11 : (c.face 1).vertexEmbedding 1 = d := by
    rw [congrFun (c.vertexEmbedding_face 1) 1]; rfl
  have hf20 : (c.face 2).vertexEmbedding 0 = a := by
    rw [congrFun (c.vertexEmbedding_face 2) 0]; rfl
  have hf21 : (c.face 2).vertexEmbedding 1 = b := by
    rw [congrFun (c.vertexEmbedding_face 2) 1]; rfl
  have hab : K.oneSkeleton.Adj a b := hf20 ▸ hf21 ▸ adj_of_realizationCell_one (c.face 2)
  have hbd : K.oneSkeleton.Adj b d := hf00 ▸ hf01 ▸ adj_of_realizationCell_one (c.face 0)
  have had : K.oneSkeleton.Adj a d := hf10 ▸ hf11 ▸ adj_of_realizationCell_one (c.face 1)
  have hcast : ∀ {u₁ v₁ u₂ v₂ : ι} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (h₁ : K.oneSkeleton.Adj u₁ v₁) (h₂ : K.oneSkeleton.Adj u₂ v₂),
      closedWalkAngleMod3 K o (edgeLoop hK v₀ h₁) =
        closedWalkAngleMod3 K o (edgeLoop hK v₀ h₂) := by
    rintro u₁ v₁ _ _ rfl rfl _ _; rfl
  rw [hcast hf00 hf01 _ hbd, hcast hf10 hf11 _ had, hcast hf20 hf21 _ hab,
    ← closedWalkAngleMod3_edgeLoop_symm hK hdiv ho v₀ had]
  have hsum : closedWalkAngleMod3 K o (edgeLoop hK v₀ hbd) +
      closedWalkAngleMod3 K o (edgeLoop hK v₀ had.symm) +
      closedWalkAngleMod3 K o (edgeLoop hK v₀ hab) =
      closedWalkAngleMod3 K o ((edgeLoop hK v₀ hab).append
        ((edgeLoop hK v₀ hbd).append (edgeLoop hK v₀ had.symm))) := by
    rw [closedWalkAngleMod3_append hK hdiv ho, closedWalkAngleMod3_append hK hdiv ho]
    ring
  rw [hsum]
  let triWalk : K.oneSkeleton.Walk a a := .cons hab (.cons hbd (.cons had.symm .nil))
  have htri_mem : ∃ σ ∈ K, (σ : Set ι) = {a, b, d} := by
    refine ⟨c.1.1, c.1.2, ?_⟩
    rw [← c.image_vertexEmbedding]
    ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, a, b, d],
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have hcell : triangleCell K triWalk := .mk hab hbd had.symm htri_mem
  have hhom : ((edgeLoop hK v₀ hab).append
      ((edgeLoop hK v₀ hbd).append (edgeLoop hK v₀ had.symm))).RelHomotopic
        (triangleCell K) .nil := by
    rw [← RelHomotopyClass.mk_eq_mk_iff]
    let wa := RelHomotopyClass.mk (C := triangleCell K) (spanningWalk hK v₀ a)
    let wb := RelHomotopyClass.mk (C := triangleCell K) (spanningWalk hK v₀ b)
    let wd := RelHomotopyClass.mk (C := triangleCell K) (spanningWalk hK v₀ d)
    let eab := RelHomotopyClass.mk (C := triangleCell K) (.cons hab .nil)
    let ebd := RelHomotopyClass.mk (C := triangleCell K) (.cons hbd .nil)
    let eda := RelHomotopyClass.mk (C := triangleCell K) (.cons had.symm .nil)
    have hl : ∀ {u v : ι} (huv : K.oneSkeleton.Adj u v),
        RelHomotopyClass.mk (C := triangleCell K) (edgeLoop hK v₀ huv) =
          (RelHomotopyClass.mk (spanningWalk hK v₀ u)).comp
            ((RelHomotopyClass.mk (.cons huv .nil)).comp
              (RelHomotopyClass.mk (spanningWalk hK v₀ v)).inv) := fun huv ↦ by
      rw [RelHomotopyClass.inv_mk, RelHomotopyClass.comp_mk, RelHomotopyClass.comp_mk]; rfl
    rw [← RelHomotopyClass.comp_mk, ← RelHomotopyClass.comp_mk, hl hab, hl hbd, hl had.symm]
    calc (wa.comp (eab.comp wb.inv)).comp
            ((wb.comp (ebd.comp wd.inv)).comp (wd.comp (eda.comp wa.inv)))
        = wa.comp (eab.comp ((wb.inv.comp wb).comp
            (ebd.comp ((wd.inv.comp wd).comp (eda.comp wa.inv))))) := by
            simp only [RelHomotopyClass.comp_assoc]
      _ = wa.comp ((eab.comp (ebd.comp eda)).comp wa.inv) := by
            simp only [RelHomotopyClass.inv_comp, RelHomotopyClass.id_comp,
              RelHomotopyClass.comp_assoc]
      _ = RelHomotopyClass.mk ((spanningWalk hK v₀ a).append
            (triWalk.append (spanningWalk hK v₀ a).reverse)) := by
            rw [RelHomotopyClass.inv_mk, RelHomotopyClass.comp_mk, RelHomotopyClass.comp_mk,
              RelHomotopyClass.comp_mk, RelHomotopyClass.comp_mk]; rfl
      _ = RelHomotopyClass.mk .nil :=
            RelHomotopyClass.mk_eq_mk_iff.mpr
              (Walk.relHomotopic_nil_of_conj_cell (spanningWalk hK v₀ a) hcell)
  rw [closedWalkAngleMod3_of_relHomotopic hK hdiv ho hhom, closedWalkAngleMod3_nil]

private lemma thetaOrderedCocycle_comp_boundary {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    (thetaOrderedCocycle hK o v₀).comp (OrderedSimplicialChain.boundary (K := K) ℤ 1) = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  change (thetaOrderedCocycle hK o v₀)
      (OrderedSimplicialChain.boundary (K := K) ℤ 1 (Finsupp.single c 1)) = 0
  rw [OrderedSimplicialChain.boundary_single_one,
    thetaOrderedCocycle_boundaryCell hK hdiv ho v₀ c]

private noncomputable def thetaOrderedCocycleHom {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (o : ι → ι → ι → Bool) (v₀ : ι) :
    (orderedSimplicialChainComplex K ℤ).X 1 ⟶ ModuleCat.of ℤ (ZMod 3) :=
  eqToHom (orderedSimplicialChainComplex_X (K := K) ℤ 1) ≫
    ModuleCat.ofHom (thetaOrderedCocycle hK o v₀)

private lemma d_comp_thetaOrderedCocycleHom {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    (orderedSimplicialChainComplex K ℤ).d 2 1 ≫ thetaOrderedCocycleHom hK o v₀ = 0 := by
  rw [orderedSimplicialChainComplex_d (K := K) ℤ 1, thetaOrderedCocycleHom, Category.assoc,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← ModuleCat.ofHom_comp,
    thetaOrderedCocycle_comp_boundary hK hdiv ho v₀]
  rfl

/-- The $\mathbb{Z}$-linear homomorphism on ordered simplicial first homology
$\theta \colon H_1^{\mathrm{simp}}(K; \mathbb{Z}) \to \mathbb{Z}/3\mathbb{Z}$ induced by
`thetaOrderedCocycle`. -/
noncomputable def thetaSimplicialH1Hom {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    (orderedSimplicialChainComplex K ℤ).homology 1 ⟶ ModuleCat.of ℤ (ZMod 3) :=
  (orderedSimplicialChainComplex K ℤ).homologyι 1 ≫
    (orderedSimplicialChainComplex K ℤ).descOpcycles (thetaOrderedCocycleHom hK o v₀) 2
      (by simp) (d_comp_thetaOrderedCocycleHom hK hdiv ho v₀)

private def mkEdgeCell {K : AbstractSimplicialComplex ι} {u v : ι}
    (hlt : u < v) (huv : K.oneSkeleton.Adj u v) : K.RealizationCell 1 :=
  ⟨⟨{u, v}, (AbstractSimplicialComplex.oneSkeleton_adj.mp huv).2⟩, by
    rw [Finset.card_pair hlt.ne]⟩

private lemma mkEdgeCell_vertex0 {K : AbstractSimplicialComplex ι} {u v : ι}
    (hlt : u < v) (huv : K.oneSkeleton.Adj u v) :
    (mkEdgeCell hlt huv).vertexEmbedding 0 = u := by
  have h01 := (mkEdgeCell hlt huv).strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have hm0 : (mkEdgeCell hlt huv).vertexEmbedding 0 ∈ ({u, v} : Finset ι) :=
    (mkEdgeCell hlt huv).vertexEmbedding_mem 0
  have hm1 : (mkEdgeCell hlt huv).vertexEmbedding 1 ∈ ({u, v} : Finset ι) :=
    (mkEdgeCell hlt huv).vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · exact h0
  · exact h0
  · rw [h0, h1] at h01; exact absurd h01 (not_lt.mpr hlt.le)
  · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl v)

private lemma mkEdgeCell_vertex1 {K : AbstractSimplicialComplex ι} {u v : ι}
    (hlt : u < v) (huv : K.oneSkeleton.Adj u v) :
    (mkEdgeCell hlt huv).vertexEmbedding 1 = v := by
  have h01 := (mkEdgeCell hlt huv).strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  rw [mkEdgeCell_vertex0 hlt huv] at h01
  have hm1 : (mkEdgeCell hlt huv).vertexEmbedding 1 ∈ ({u, v} : Finset ι) :=
    (mkEdgeCell hlt huv).vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
  rcases hm1 with h1 | h1
  · rw [h1] at h01; exact absurd h01 (lt_irrefl u)
  · exact h1

private noncomputable def orientedEdgeChain {K : AbstractSimplicialComplex ι} {u v : ι}
    (huv : K.oneSkeleton.Adj u v) : OrderedSimplicialChain K ℤ 1 :=
  if h : u < v then Finsupp.single (mkEdgeCell h huv) 1
  else -Finsupp.single (mkEdgeCell (lt_of_le_of_ne (not_lt.mp h) huv.ne.symm) huv.symm) 1

private lemma boundary_orientedEdgeChain {K : AbstractSimplicialComplex ι} {u v : ι}
    (huv : K.oneSkeleton.Adj u v) :
    OrderedSimplicialChain.boundary (K := K) ℤ 0 (orientedEdgeChain huv) =
      Finsupp.single (RealizationCell.vertex K v) 1 -
        Finsupp.single (RealizationCell.vertex K u) 1 := by
  have hbd_lt : ∀ {a b : ι} (hlt : a < b) (hab : K.oneSkeleton.Adj a b),
      OrderedSimplicialChain.boundary (K := K) ℤ 0 (Finsupp.single (mkEdgeCell hlt hab) 1) =
        Finsupp.single (RealizationCell.vertex K b) 1 -
          Finsupp.single (RealizationCell.vertex K a) 1 := by
    intro a b hlt hab
    rw [OrderedSimplicialChain.boundary_single_one, OrderedSimplicialChain.boundaryCell_def,
      Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      ← sub_eq_add_neg]
    have hf0 : (mkEdgeCell hlt hab).face 0 = RealizationCell.vertex K b := by
      apply RealizationCell.ext
      rw [RealizationCell.face_val, RealizationCell.vertex_val, mkEdgeCell_vertex0 hlt hab]
      change ({a, b} : Finset ι).erase a = {b}
      rw [Finset.erase_insert (by simp [hlt.ne])]
    have hf1 : (mkEdgeCell hlt hab).face 1 = RealizationCell.vertex K a := by
      apply RealizationCell.ext
      rw [RealizationCell.face_val, RealizationCell.vertex_val, mkEdgeCell_vertex1 hlt hab]
      change ({a, b} : Finset ι).erase b = {a}
      rw [Finset.pair_comm, Finset.erase_insert (by simp [hlt.ne.symm])]
    rw [hf0, hf1]
  by_cases h : u < v
  · simp only [orientedEdgeChain, h, ↓reduceDIte]
    exact hbd_lt h huv
  · simp only [orientedEdgeChain, h, ↓reduceDIte, map_neg]
    rw [hbd_lt (lt_of_le_of_ne (not_lt.mp h) huv.ne.symm) huv.symm, neg_sub]

private lemma thetaOrderedCocycle_orientedEdgeChain {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) {u v : ι}
    (huv : K.oneSkeleton.Adj u v) :
    thetaOrderedCocycle hK o v₀ (orientedEdgeChain huv) =
      closedWalkAngleMod3 K o (edgeLoop hK v₀ huv) := by
  have hcast : ∀ {u₁ v₁ u₂ v₂ : ι} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (h₁ : K.oneSkeleton.Adj u₁ v₁) (h₂ : K.oneSkeleton.Adj u₂ v₂),
      closedWalkAngleMod3 K o (edgeLoop hK v₀ h₁) =
        closedWalkAngleMod3 K o (edgeLoop hK v₀ h₂) := by
    rintro u₁ v₁ _ _ rfl rfl _ _; rfl
  by_cases h : u < v
  · simp only [orientedEdgeChain, h, ↓reduceDIte, thetaOrderedCocycle_single_one]
    exact hcast (mkEdgeCell_vertex0 h huv) (mkEdgeCell_vertex1 h huv) _ huv
  · have hlt : v < u := lt_of_le_of_ne (not_lt.mp h) huv.ne.symm
    simp only [orientedEdgeChain, h, ↓reduceDIte, map_neg, thetaOrderedCocycle_single_one]
    rw [hcast (mkEdgeCell_vertex0 hlt huv.symm) (mkEdgeCell_vertex1 hlt huv.symm) _ huv.symm,
      closedWalkAngleMod3_edgeLoop_symm hK hdiv ho v₀ huv, neg_neg]

private noncomputable def walkChain {K : AbstractSimplicialComplex ι} :
    ∀ {a b : ι}, K.oneSkeleton.Walk a b → OrderedSimplicialChain K ℤ 1
  | _, _, .nil => 0
  | _, _, .cons huv q => orientedEdgeChain huv + walkChain q

private lemma boundary_walkChain {K : AbstractSimplicialComplex ι} :
    ∀ {a b : ι} (p : K.oneSkeleton.Walk a b),
      OrderedSimplicialChain.boundary (K := K) ℤ 0 (walkChain p) =
        Finsupp.single (RealizationCell.vertex K b) 1 -
          Finsupp.single (RealizationCell.vertex K a) 1
  | _, _, .nil => by simp [walkChain]
  | _, _, .cons huv q => by
    simp only [walkChain, map_add, boundary_orientedEdgeChain huv, boundary_walkChain q]
    abel

private lemma thetaOrderedCocycle_walkChain {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    ∀ {a b : ι} (p : K.oneSkeleton.Walk a b),
      thetaOrderedCocycle hK o v₀ (walkChain p) =
        closedWalkAngleMod3 K o
          ((spanningWalk hK v₀ a).append (p.append (spanningWalk hK v₀ b).reverse))
  | a, _, .nil => by
    simp only [walkChain, map_zero, Walk.nil_append]
    rw [closedWalkAngleMod3_of_relHomotopic hK hdiv ho
      (Walk.RelHomotopic.self_append_reverse (spanningWalk hK v₀ a)), closedWalkAngleMod3_nil]
  | u, b, @Walk.cons _ _ _ v _ huv q => by
    simp only [walkChain, map_add, thetaOrderedCocycle_orientedEdgeChain hK hdiv ho v₀ huv,
      thetaOrderedCocycle_walkChain hK hdiv ho v₀ q]
    rw [← closedWalkAngleMod3_append hK hdiv ho]
    refine closedWalkAngleMod3_of_relHomotopic hK hdiv ho ?_
    rw [← RelHomotopyClass.mk_eq_mk_iff]
    let wu := RelHomotopyClass.mk (C := triangleCell K) (spanningWalk hK v₀ u)
    let wv := RelHomotopyClass.mk (C := triangleCell K) (spanningWalk hK v₀ v)
    let wb := RelHomotopyClass.mk (C := triangleCell K) (spanningWalk hK v₀ b)
    let euv := RelHomotopyClass.mk (C := triangleCell K) (.cons huv .nil)
    let qcls := RelHomotopyClass.mk (C := triangleCell K) q
    change RelHomotopyClass.mk (((spanningWalk hK v₀ u).append
        (.cons huv (spanningWalk hK v₀ v).reverse)).append
        ((spanningWalk hK v₀ v).append (q.append (spanningWalk hK v₀ b).reverse))) =
      RelHomotopyClass.mk ((spanningWalk hK v₀ u).append
        ((Walk.cons huv q).append (spanningWalk hK v₀ b).reverse))
    have hL : RelHomotopyClass.mk (C := triangleCell K)
        (((spanningWalk hK v₀ u).append (.cons huv (spanningWalk hK v₀ v).reverse)).append
          ((spanningWalk hK v₀ v).append (q.append (spanningWalk hK v₀ b).reverse))) =
        (wu.comp (euv.comp wv.inv)).comp (wv.comp (qcls.comp wb.inv)) := by
      simp only [wu, wv, wb, euv, qcls, RelHomotopyClass.inv_mk, RelHomotopyClass.comp_mk]; rfl
    have hR : RelHomotopyClass.mk (C := triangleCell K)
        ((spanningWalk hK v₀ u).append
          ((Walk.cons huv q).append (spanningWalk hK v₀ b).reverse)) =
        wu.comp ((euv.comp qcls).comp wb.inv) := by
      simp only [wu, wb, euv, qcls, RelHomotopyClass.inv_mk, RelHomotopyClass.comp_mk]; rfl
    rw [hL, hR]
    calc (wu.comp (euv.comp wv.inv)).comp (wv.comp (qcls.comp wb.inv))
        = wu.comp (euv.comp ((wv.inv.comp wv).comp (qcls.comp wb.inv))) := by
            simp only [RelHomotopyClass.comp_assoc]
      _ = wu.comp ((euv.comp qcls).comp wb.inv) := by
            simp only [RelHomotopyClass.inv_comp, RelHomotopyClass.id_comp,
              RelHomotopyClass.comp_assoc]

/-- `thetaSimplicialH1Hom` vanishes on simplicial $H_1(K; \mathbb{Z})$ if and only if `thetaHom` is
trivial on $\pi_1(K, v_0)$. -/
theorem thetaSimplicialH1Hom_eq_zero_iff_thetaHom_eq_one {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    thetaSimplicialH1Hom hK hdiv ho v₀ = 0 ↔ thetaHom hK hdiv ho v₀ = 1 := by
  let C := orderedSimplicialChainComplex K ℤ
  constructor
  · intro h0
    refine (thetaHom_eq_one_iff hK hdiv ho).mpr fun p ↦ ?_
    have hbd : OrderedSimplicialChain.boundary (K := K) ℤ 0 (walkChain p) = 0 := by
      rw [boundary_walkChain p, sub_self]
    let z : C.X 1 := (eqToHom (orderedSimplicialChainComplex_X (K := K) ℤ 1).symm) (walkChain p)
    let m : ModuleCat.of ℤ ℤ ⟶ C.X 1 := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (C.X 1) z)
    have hm1 : m (1 : ℤ) = z := by
      simp only [m, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
      exact @MulAction.one_smul ℤ (C.X 1) _ (C.X 1).isModule.toMulAction z
    have hmd : m ≫ C.d 1 0 = 0 := by
      ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
      change (C.d 1 0) (m 1) = 0
      rw [hm1, orderedSimplicialChainComplex_d (K := K) ℤ 0]
      dsimp only [z]
      rw [← ModuleCat.comp_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ModuleCat.comp_apply]
      have hbd' : (ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) ℤ 0))
          (walkChain p) = 0 := hbd
      rw [hbd', map_zero]
    have heval : C.liftCycles m 0 (by simp) hmd ≫ C.homologyπ 1 ≫
        thetaSimplicialH1Hom hK hdiv ho v₀ = m ≫ thetaOrderedCocycleHom hK o v₀ := by
      dsimp only [thetaSimplicialH1Hom, C]
      calc (orderedSimplicialChainComplex K ℤ).liftCycles m 0 (by simp) hmd ≫
              (orderedSimplicialChainComplex K ℤ).homologyπ 1 ≫
                (orderedSimplicialChainComplex K ℤ).homologyι 1 ≫
                  (orderedSimplicialChainComplex K ℤ).descOpcycles
                    (thetaOrderedCocycleHom hK o v₀) 2 (by simp)
                    (d_comp_thetaOrderedCocycleHom hK hdiv ho v₀)
          = (orderedSimplicialChainComplex K ℤ).liftCycles m 0 (by simp) hmd ≫
              ((orderedSimplicialChainComplex K ℤ).homologyπ 1 ≫
                (orderedSimplicialChainComplex K ℤ).homologyι 1) ≫
                  (orderedSimplicialChainComplex K ℤ).descOpcycles
                    (thetaOrderedCocycleHom hK o v₀) 2 (by simp)
                    (d_comp_thetaOrderedCocycleHom hK hdiv ho v₀) := by
              simp only [Category.assoc]
        _ = (orderedSimplicialChainComplex K ℤ).liftCycles m 0 (by simp) hmd ≫
              ((orderedSimplicialChainComplex K ℤ).iCycles 1 ≫
                (orderedSimplicialChainComplex K ℤ).pOpcycles 1) ≫
                  (orderedSimplicialChainComplex K ℤ).descOpcycles
                    (thetaOrderedCocycleHom hK o v₀) 2 (by simp)
                    (d_comp_thetaOrderedCocycleHom hK hdiv ho v₀) := by
              rw [show (orderedSimplicialChainComplex K ℤ).homologyπ 1 ≫
                  (orderedSimplicialChainComplex K ℤ).homologyι 1 =
                  (orderedSimplicialChainComplex K ℤ).iCycles 1 ≫
                    (orderedSimplicialChainComplex K ℤ).pOpcycles 1 from
                ((orderedSimplicialChainComplex K ℤ).sc 1).homology_π_ι]
        _ = m ≫ thetaOrderedCocycleHom hK o v₀ := by
              rw [Category.assoc, HomologicalComplex.p_descOpcycles, ← Category.assoc,
                HomologicalComplex.liftCycles_i]
    have h1 : (m ≫ thetaOrderedCocycleHom hK o v₀) (1 : ℤ) = 0 := by
      rw [← heval, h0, comp_zero, comp_zero]; rfl
    have h2 : (m ≫ thetaOrderedCocycleHom hK o v₀) (1 : ℤ) =
        thetaOrderedCocycle hK o v₀ (walkChain p) := by
      rw [ModuleCat.comp_apply, hm1, thetaOrderedCocycleHom]
      dsimp only [z]
      rw [← ModuleCat.comp_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl
    rw [h2, thetaOrderedCocycle_walkChain hK hdiv ho v₀ p, spanningWalk_self hK v₀,
      Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at h1
    exact h1
  · intro hθ
    have hall : ∀ p : K.oneSkeleton.Walk v₀ v₀, closedWalkAngleMod3 K o p = 0 :=
      (thetaHom_eq_one_iff hK hdiv ho).mp hθ
    have hcoc : thetaOrderedCocycle hK o v₀ = 0 := by
      refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
      change thetaOrderedCocycle hK o v₀ (Finsupp.single e 1) = 0
      rw [thetaOrderedCocycle_single_one, hall]
    have hhom : thetaOrderedCocycleHom hK o v₀ = 0 := by
      rw [thetaOrderedCocycleHom, hcoc]; rfl
    have hdesc : C.descOpcycles (thetaOrderedCocycleHom hK o v₀) 2 (by simp)
        (d_comp_thetaOrderedCocycleHom hK hdiv ho v₀) = 0 := by
      rw [← cancel_epi (C.pOpcycles 1), HomologicalComplex.p_descOpcycles, hhom, comp_zero]
    rw [thetaSimplicialH1Hom, hdesc, comp_zero]

end SimplicialH1

section SingularCohomology

variable {ι : Type} [LinearOrder ι]

private lemma singularKronecker_one_bijective (X : TopCat.{0}) :
    Function.Bijective
      (X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ (ZMod 3)) ℤ 1) := by
  have hbij := X.singularKronecker_bijective_of_projective_homology_lt
    (R := ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ (ZMod 3)) 1 fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      have hfree : Module.Free ℤ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
            (ModuleCat.of ℤ ℤ)).obj X) :=
        ModuleCat.free_singularHomology_zero (ModuleCat.of ℤ ℤ)
      exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  have h : ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)),
      Function.Bijective (@TopCat.singularKronecker _ _ _ _
        (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ (ZMod 3)) X ℤ _ L 1) := by
    intro L
    have hL : L = ModuleCat.instLinear := by
      cases L; cases (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ))
      congr 1; funext A B; exact Subsingleton.elim _ _
    subst hL
    exact hbij
  exact h _

/-- The Kronecker isomorphism $H^1(|K|; \mathbb{Z}_3) \simeq \mathrm{Hom}_{\mathbb{Z}}
(H_1(|K|; \mathbb{Z}), \mathbb{Z}_3)$ from the universal coefficient theorem. -/
noncomputable def singularKroneckerEquivOne (X : TopCat.{0}) :
    X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod 3)) 1 ≃ₗ[ℤ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj X ⟶ ModuleCat.of ℤ (ZMod 3)) :=
  LinearEquiv.ofBijective _ (singularKronecker_one_bijective X)

/-- The $\mathbb{Z}$-linear map on singular first homology $H_1(|K|; \mathbb{Z}) \to
\mathbb{Z}/3\mathbb{Z}$ obtained by transporting `thetaSimplicialH1Hom` along the simplicial-to-
singular homology isomorphism `TauCeti.orderedSimplicialHomologyIsoSingularHomology`. -/
noncomputable def thetaSingularH1Hom {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of K.Realization) ⟶ ModuleCat.of ℤ (ZMod 3) :=
  (orderedSimplicialHomologyIsoSingularHomology K ℤ 1).inv ≫
    thetaSimplicialH1Hom hK hdiv ho v₀

/-- The singular cohomology obstruction class $\theta(S) \in H^1(|S|; \mathbb{Z}_3)$ defined via
the universal coefficient theorem isomorphism `singularKroneckerEquivOne`. -/
noncomputable def thetaCohomologyClass {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    (TopCat.of K.Realization).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (ZMod 3)) 1 :=
  (singularKroneckerEquivOne (TopCat.of K.Realization)).symm
    (thetaSingularH1Hom hK hdiv ho v₀)

@[simp]
theorem singularKronecker_thetaCohomologyClass {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    (TopCat.of K.Realization).singularKronecker (R := ModuleCat.of ℤ ℤ)
      (M := ModuleCat.of ℤ (ZMod 3)) ℤ 1 (thetaCohomologyClass hK hdiv ho v₀) =
      thetaSingularH1Hom hK hdiv ho v₀ :=
  (singularKroneckerEquivOne (TopCat.of K.Realization)).apply_symm_apply _

/-- The singular cohomology class $\theta(S) \in H^1(|S|; \mathbb{Z}_3)$ vanishes if and only if
the fundamental-group angle homomorphism `thetaHom` is trivial. -/
theorem thetaCohomologyClass_eq_zero_iff_thetaHom_eq_one {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    thetaCohomologyClass hK hdiv ho v₀ = 0 ↔ thetaHom hK hdiv ho v₀ = 1 := by
  rw [thetaCohomologyClass, LinearEquiv.map_eq_zero_iff, thetaSingularH1Hom,
    ← thetaSimplicialH1Hom_eq_zero_iff_thetaHom_eq_one hK hdiv ho v₀]
  exact ⟨fun h ↦ by
      have := congrArg ((orderedSimplicialHomologyIsoSingularHomology K ℤ 1).hom ≫ ·) h
      simpa using this,
    fun h ↦ by rw [h, comp_zero]⟩

/-- **Theorem 5 (cohomological form)** (`main.tex`,
lines 246, 267--269): On a $3$-divisible oriented closed surface triangulation `(K, o)`, the
singular cohomology obstruction $\theta(S) \in H^1(|S|; \mathbb{Z}_3)$ vanishes if and only if `K`
admits a $2$-circuit decomposition. -/
theorem thetaCohomologyClass_eq_zero_iff_exists_twoCircuitDecomposition
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    thetaCohomologyClass hK hdiv ho v₀ = 0 ↔
      ∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C :=
  (thetaCohomologyClass_eq_zero_iff_thetaHom_eq_one hK hdiv ho v₀).trans
    (thetaHom_eq_one_iff_exists_twoCircuitDecomposition hK hdiv ho v₀)

end SingularCohomology

end SimplicialAndSingularCohomology

/-! ### 5. Theorem 6 (Double Cover) and Theorem 1 (General Surfaces) -/

section Theorem6AndTheorem1

section Theorem6

variable {ι : Type*}

/-- **Theorem 6** (`main.tex`, lines 302--304):
A non-orientable $3$-divisible closed surface triangulation `K` admits a $2$-circuit decomposition
if and only if its orientable double cover `orientableDoubleCover K` admits a $2$-circuit
decomposition. -/
theorem exists_twoCircuitDecomposition_iff_orientableDoubleCover
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hnon : ¬ K.IsCombinatoriallyOrientable) (hdiv : IsDivisibleInDim K 3 2) :
    (∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C) ↔
      ∃ C : Set (CyclicVertexSeq (ι × Bool)),
        IsKCircuitDecomposition (orientableDoubleCover K) 2 C := by
  have hL := isClosedSurfaceTriangulation_orientableDoubleCover hK hnon
  have hdivL := (isDivisibleInDim_orientableDoubleCover_iff hK).mpr hdiv
  rw [exists_twoCircuitDecomposition_iff_exists_isWeakSurfaceLabeling hK hdiv,
    exists_twoCircuitDecomposition_iff_exists_isWeakSurfaceLabeling hL hdivL]
  calc (∃ lam, IsWeakSurfaceLabeling K lam)
      ↔ ∃ lam, IsWeakEdgeLabeling K lam :=
        exists_congr fun _ ↦ (isWeakEdgeLabeling_iff_isWeakSurfaceLabeling hK).symm
    _ ↔ ∃ lam, IsWeakEdgeLabeling (orientableDoubleCover K) lam :=
        exists_isWeakEdgeLabeling_iff_orientableDoubleCover hK hnon hdiv
    _ ↔ ∃ lam, IsWeakSurfaceLabeling (orientableDoubleCover K) lam :=
        exists_congr fun _ ↦ isWeakEdgeLabeling_iff_isWeakSurfaceLabeling hL

end Theorem6

section Theorem1

variable {ι : Type*}

/-- Vertex type of the canonical orientable model $\bar K$: `ι` when `K` is combinatorially
orientable, and `ι × Bool` when `K` is non-orientable. -/
noncomputable abbrev orientedModelVertex (K : AbstractSimplicialComplex ι) : Type _ :=
  match Classical.propDecidable K.IsCombinatoriallyOrientable with
  | isTrue _ => ι
  | isFalse _ => ι × Bool

private def orientedModelOfDec (K : AbstractSimplicialComplex ι) :
    ∀ d : Decidable K.IsCombinatoriallyOrientable,
      AbstractSimplicialComplex (match d with | isTrue _ => ι | isFalse _ => ι × Bool)
  | isTrue _ => K
  | isFalse _ => orientableDoubleCover K

/-- Canonical orientable model $\bar K$ of a closed surface triangulation `K`: `K` itself when `K`
is combinatorially orientable, and `orientableDoubleCover K` otherwise. -/
noncomputable def orientedModel (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (orientedModelVertex K) :=
  orientedModelOfDec K (Classical.propDecidable K.IsCombinatoriallyOrientable)

private noncomputable def orientedModelOrientOfDec (K : AbstractSimplicialComplex ι) :
    ∀ d : Decidable K.IsCombinatoriallyOrientable,
      let V := match d with | isTrue _ => ι | isFalse _ => ι × Bool
      V → V → V → Bool
  | isTrue h => ((isCombinatoriallyOrientable_iff_exists_isCombOrientation K).mp h).choose
  | isFalse _ => doubleCoverOrient K

/-- Canonical combinatorial orientation on `orientedModel K`. -/
noncomputable def orientedModelOrient (K : AbstractSimplicialComplex ι) :
    orientedModelVertex K → orientedModelVertex K → orientedModelVertex K → Bool :=
  orientedModelOrientOfDec K (Classical.propDecidable K.IsCombinatoriallyOrientable)

private noncomputable def orientedModelBasepointOfDec {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    ∀ d : Decidable K.IsCombinatoriallyOrientable,
      match d with | isTrue _ => ι | isFalse _ => ι × Bool
  | isTrue _ => hK.isSurfaceTriangulation.nonempty.some
  | isFalse _ => (hK.isSurfaceTriangulation.nonempty.some, false)

/-- Canonical basepoint in `orientedModelVertex K` for a closed surface triangulation `K`. -/
noncomputable def orientedModelBasepoint {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) : orientedModelVertex K :=
  orientedModelBasepointOfDec hK (Classical.propDecidable K.IsCombinatoriallyOrientable)

private theorem isClosedSurfaceTriangulation_orientedModelOfDec {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    ∀ d : Decidable K.IsCombinatoriallyOrientable,
      (orientedModelOfDec K d).IsClosedSurfaceTriangulation
  | isTrue _ => hK
  | isFalse hnon => isClosedSurfaceTriangulation_orientableDoubleCover hK hnon

/-- `orientedModel K` is a closed surface triangulation. -/
theorem isClosedSurfaceTriangulation_orientedModel {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    (orientedModel K).IsClosedSurfaceTriangulation :=
  isClosedSurfaceTriangulation_orientedModelOfDec hK
    (Classical.propDecidable K.IsCombinatoriallyOrientable)

private theorem isDivisibleInDim_orientedModelOfDec {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2) :
    ∀ d : Decidable K.IsCombinatoriallyOrientable,
      IsDivisibleInDim (orientedModelOfDec K d) 3 2
  | isTrue _ => hdiv
  | isFalse _ => (isDivisibleInDim_orientableDoubleCover_iff hK).mpr hdiv

/-- `orientedModel K` inherits $3$-divisibility in dimension $2$ from `K`. -/
theorem isDivisibleInDim_orientedModel {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2) :
    IsDivisibleInDim (orientedModel K) 3 2 :=
  isDivisibleInDim_orientedModelOfDec hK hdiv
    (Classical.propDecidable K.IsCombinatoriallyOrientable)

private theorem isCombOrientation_orientedModelOrientOfDec {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    ∀ d : Decidable K.IsCombinatoriallyOrientable,
      IsCombOrientation (orientedModelOfDec K d) (orientedModelOrientOfDec K d)
  | isTrue h => ((isCombinatoriallyOrientable_iff_exists_isCombOrientation K).mp h).choose_spec
  | isFalse _ => isCombOrientation_doubleCoverOrient hK

/-- `orientedModelOrient K` is a combinatorial orientation on `orientedModel K`. -/
theorem isCombOrientation_orientedModelOrient {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) :
    IsCombOrientation (orientedModel K) (orientedModelOrient K) :=
  isCombOrientation_orientedModelOrientOfDec hK
    (Classical.propDecidable K.IsCombinatoriallyOrientable)

@[instance_reducible]
private def orientedModelLinearOrderOfDec [LinearOrder ι] (K : AbstractSimplicialComplex ι) :
    ∀ d : Decidable K.IsCombinatoriallyOrientable,
      LinearOrder (match d with | isTrue _ => ι | isFalse _ => ι × Bool)
  | isTrue _ => inferInstance
  | isFalse _ => LinearOrder.lift' (toLex : ι × Bool → ι ×ₗ Bool) toLex.injective

/-- Linear order on `orientedModelVertex K` induced by a linear order on `ι` (using the
lexicographic order on `ι × Bool` in the non-orientable case). -/
@[instance_reducible]
noncomputable def orientedModelLinearOrder [LinearOrder ι] (K : AbstractSimplicialComplex ι) :
    LinearOrder (orientedModelVertex K) :=
  orientedModelLinearOrderOfDec K (Classical.propDecidable K.IsCombinatoriallyOrientable)

private theorem exists_twoCircuitDecomposition_iff_theta_bar_ofDec
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) :
    ∀ d : Decidable K.IsCombinatoriallyOrientable,
      (∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C) ↔
        thetaHom (isClosedSurfaceTriangulation_orientedModelOfDec hK d)
          (isDivisibleInDim_orientedModelOfDec hK hdiv d)
          (isCombOrientation_orientedModelOrientOfDec hK d)
          (orientedModelBasepointOfDec hK d) = 1
  | isTrue hori =>
    (thetaHom_eq_one_iff_exists_twoCircuitDecomposition hK hdiv
      ((isCombinatoriallyOrientable_iff_exists_isCombOrientation K).mp hori).choose_spec
      hK.isSurfaceTriangulation.nonempty.some).symm
  | isFalse hnon =>
    (exists_twoCircuitDecomposition_iff_orientableDoubleCover hK hnon hdiv).trans
      (thetaHom_eq_one_iff_exists_twoCircuitDecomposition
        (isClosedSurfaceTriangulation_orientableDoubleCover hK hnon)
        ((isDivisibleInDim_orientableDoubleCover_iff hK).mpr hdiv)
        (isCombOrientation_doubleCoverOrient hK)
        (hK.isSurfaceTriangulation.nonempty.some, false)).symm

/-- **Theorem 1 ($\pi_1$ angle-homomorphism form)** (`main.tex`,
lines 74--77, 332): A $3$-divisible closed surface triangulation `K` (orientable or non-orientable)
admits a $2$-circuit decomposition if and only if the angle homomorphism `thetaHom` on its
orientable model `orientedModel K` is trivial. -/
theorem exists_twoCircuitDecomposition_iff_theta_bar_eq_zero {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2) :
    (∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C) ↔
      thetaHom (isClosedSurfaceTriangulation_orientedModel hK)
        (isDivisibleInDim_orientedModel hK hdiv)
        (isCombOrientation_orientedModelOrient hK)
        (orientedModelBasepoint hK) = 1 :=
  exists_twoCircuitDecomposition_iff_theta_bar_ofDec hK hdiv
    (Classical.propDecidable K.IsCombinatoriallyOrientable)

/-- **Theorem 1 (singular cohomology form)** (`main.tex`,
lines 74--77, 332): A $3$-divisible closed surface triangulation `K` (orientable or non-orientable)
admits a $2$-circuit decomposition if and only if the singular cohomology obstruction
$\theta(\bar S) \in H^1(|\bar S|; \mathbb{Z}_3)$ on its orientable model vanishes. -/
theorem exists_twoCircuitDecomposition_iff_thetaCohomologyClass_bar_eq_zero
    {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2) :
    (∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C) ↔
      let _ : LinearOrder (orientedModelVertex K) := orientedModelLinearOrder K
      thetaCohomologyClass (isClosedSurfaceTriangulation_orientedModel hK)
        (isDivisibleInDim_orientedModel hK hdiv)
        (isCombOrientation_orientedModelOrient hK)
        (orientedModelBasepoint hK) = 0 := by
  let _ : LinearOrder (orientedModelVertex K) := orientedModelLinearOrder K
  exact (exists_twoCircuitDecomposition_iff_theta_bar_eq_zero hK hdiv).trans
    (thetaCohomologyClass_eq_zero_iff_thetaHom_eq_one
      (isClosedSurfaceTriangulation_orientedModel hK)
      (isDivisibleInDim_orientedModel hK hdiv)
      (isCombOrientation_orientedModelOrient hK)
      (orientedModelBasepoint hK)).symm

end Theorem1

end Theorem6AndTheorem1

end Papers.arxiv_2609_02701
