module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.DesignApps
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

import Mathlib.Tactic.FinCases

/-!
# Complete Graph, Coin-Flip, and Petersen Graph Payoff Examples

Formalizes the concrete Section 5.3 instantiations (`\label{Sec:Design_DFT_example}`,
lines 893–958) of Matthew A. Herman and Stephen Doro, *Statistics of a multi-factor function from
its Fourier transform* (`arXiv:2605.02248`), under standard Lean axioms:

1. **Complete graph $K_n$ closed forms (lines 941–956)**: unconditional polynomial formulas for
   `variance`, `centralMoment 3`, and `centralMoment 4` on `SimpleGraph.completeGraph (Fin n)`
   over $\mathbb{R}$ for all $n : \mathbb{N}$ (plus $d^2 = 1$ and $a = 0$ specializations).
2. **Concrete $n = 4$ and $n = 14$ coin flips (lines 896–937)**: explicit Fourier/primal vectors
   for $n = 4$, exact rational moments, and skewness/kurtosis bounds for $n = 4, 14$ matching
   Figures `Fig:BinaryDist_n4and14` and `Fig:BinaryDist_n4and14_a10cents`.
3. **Petersen graph remark (line 939)**: bridge `SimpleGraph.petersenGraph` to `petersenFin10`
   and compute its degree-$3$ regularity, edge/wedge counts, triangle- and $C_4$-freeness, and
   variance, third central moment, and fourth central moment invariants.

## Main declarations

* `Papers.arxiv_2605_02248.variance_graphPayoffFn_completeGraph`,
  `Papers.arxiv_2605_02248.centralMoment_three_graphPayoffFn_completeGraph`,
  `Papers.arxiv_2605_02248.centralMoment_four_graphPayoffFn_completeGraph`
* `Papers.arxiv_2605_02248.moments_fin4_a0`, `Papers.arxiv_2605_02248.moments_fin14_a0`,
  `Papers.arxiv_2605_02248.moments_fin4_a10`, `Papers.arxiv_2605_02248.moments_fin14_a10`
* `Papers.arxiv_2605_02248.petersenFin10`,
  `Papers.arxiv_2605_02248.variance_graphPayoffFn_petersen`,
  `Papers.arxiv_2605_02248.centralMoment_three_graphPayoffFn_petersen`,
  `Papers.arxiv_2605_02248.centralMoment_four_graphPayoffFn_petersen`

## Source correspondence (`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`)

* Section 5.3 (`\label{Sec:Design_DFT_example}`, lines 893–958):
  `forwardDFT_graphPayoffFn_fin4_a0`, `graphPayoffFn_fin4_a0_vec`, `moments_fin4_a0`,
  `moments_fin14_a0`, `forwardDFT_graphPayoffFn_fin4_a10`, `graphPayoffFn_fin4_a10_vec`,
  `moments_fin4_a10`, `moments_fin14_a10`, `petersenFin10_isRegularOfDegree`,
  `petersenFin10_triangleFree`, `petersenFin10_c4Free`, `variance_graphPayoffFn_petersen_unit`,
  `centralMoment_three_graphPayoffFn_petersen_unit`,
  `centralMoment_four_graphPayoffFn_petersen_unit`, `variance_graphPayoffFn_completeGraph`,
  `centralMoment_three_graphPayoffFn_completeGraph`,
  `centralMoment_four_graphPayoffFn_completeGraph`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2605_02248

open scoped BigOperators

private lemma image_orderEmbOfFin {α : Type*} [LinearOrder α] [DecidableEq α] {k : ℕ}
    (A : Finset α) (hk : A.card = k) : Finset.univ.image (⇑(A.orderEmbOfFin hk)) = A := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin A hk]; rfl

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma adj_of_pair_eq {n : ℕ} {G : SimpleGraph (Fin n)} {u v a b : Fin n}
    (hadj : G.Adj a b) (hs : ({u, v} : Finset (Fin n)) = {a, b}) : G.Adj u v := by
  have hc : ({u, v} : Finset (Fin n)).card = 2 := hs ▸ Finset.card_pair (G.ne_of_adj hadj)
  have huv : u ≠ v := fun h ↦ by simp [h] at hc
  have hu : u ∈ ({a, b} : Finset (Fin n)) := hs ▸ by simp
  have hv : v ∈ ({a, b} : Finset (Fin n)) := hs ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact absurd rfl huv | exact hadj | exact hadj.symm

private lemma pair_eq_of_mem_erase {α : Type*} [DecidableEq α] {P : Finset α} {x y : α}
    (h2 : P.card = 2) (hx : x ∈ P) (hy : y ∈ P.erase x) : {x, y} = P :=
  Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨hx, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hy)⟩)
    (by rw [h2, Finset.card_pair (Finset.mem_erase.mp hy).1.symm])

/-! ### Complete Graph $K_n$ Moment Polynomials (Lines 941–956) -/

section CompleteGraphMoments

theorem card_graphOrderedEdges_completeGraph (n : ℕ) :
    (graphOrderedEdges n (SimpleGraph.completeGraph (Fin n))).card = Nat.choose n 2 := by
  rw [← card_graphEdgeSets_eq_card_graphOrderedEdges, show
    graphEdgeSets n (SimpleGraph.completeGraph (Fin n)) = Finset.univ.powersetCard 2 by
      ext P; simp only [mem_graphEdgeSets, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦
        let ⟨u, v, huv, hp⟩ := Finset.card_eq_two.mp h; ⟨h, u, v, huv, hp⟩⟩,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_graphTriangles_completeGraph (n : ℕ) :
    (graphTriangles n (SimpleGraph.completeGraph (Fin n))).card = Nat.choose n 3 := by
  rw [show graphTriangles n (SimpleGraph.completeGraph (Fin n)) = Finset.univ.powersetCard 3 by
    ext T; simp [mem_graphTriangles, Finset.mem_powersetCard, SimpleGraph.completeGraph],
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_graphWedges_completeGraph (n : ℕ) :
    (graphWedges n (SimpleGraph.completeGraph (Fin n))).card = n * Nat.choose (n - 1) 2 := by
  rw [card_graphWedges_eq_sum_choose]
  have hdeg : ∀ w : Fin n, (SimpleGraph.completeGraph (Fin n)).degree w = n - 1 := fun w ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      show (SimpleGraph.completeGraph (Fin n)).neighborFinset w = Finset.univ.erase w by
        ext u; simp [ne_comm],
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
  simp_rw [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private def c4TemplateFin4 : Finset (Finset (Finset (Fin 4))) :=
  (((Finset.univ : Finset (Fin 4)).powersetCard 2).powersetCard 4).filter fun D ↦
    (D.biUnion id).card = 4 ∧ ∀ i : Fin 4, (D.filter fun P ↦ i ∈ P).card = 2

private lemma c4TemplateFin4_card : c4TemplateFin4.card = 3 := by decide

theorem card_graphFourCycles_completeGraph (n : ℕ) :
    (graphFourCycles n (SimpleGraph.completeGraph (Fin n))).card = 3 * Nat.choose n 4 := by
  let U4 := (Finset.univ : Finset (Fin n)).powersetCard 4
  rw [Finset.card_eq_sum_card_fiberwise (f := fun C ↦ C.biUnion id) (t := U4) fun C hC ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ((mem_graphFourCycles C).mp hC).2.2.1⟩]
  have hfib : ∀ U ∈ U4, ((graphFourCycles n (SimpleGraph.completeGraph (Fin n))).filter
      fun C ↦ C.biUnion id = U).card = 3 := fun U hU ↦ by
    have hUc : U.card = 4 := (Finset.mem_powersetCard.mp hU).2
    let e : Fin 4 ↪o Fin n := U.orderEmbOfFin hUc
    have hU_eq : Finset.univ.image e = U := image_orderEmbOfFin U hUc
    have hdeg_img : ∀ D : Finset (Finset (Fin 4)), ∀ i : Fin 4,
        ((D.image (Finset.image e)).filter fun Q ↦ e i ∈ Q).card =
          (D.filter fun P ↦ i ∈ P).card := fun D i ↦ by
      rw [Finset.filter_image,
        Finset.card_image_of_injective _ (Finset.image_injective e.injective)]
      congr 1; ext P; simp [e.injective.eq_iff]
    rw [← c4TemplateFin4_card]; symm
    refine Finset.card_bij (fun D _ ↦ D.image (Finset.image e)) ?_
      (fun _ _ _ _ h ↦ Finset.image_injective (Finset.image_injective e.injective) h) ?_
    · intro D hD
      have hDf := Finset.mem_filter.mp hD; have hDp := Finset.mem_powersetCard.mp hDf.1
      have hbi : (D.image (Finset.image e)).biUnion id = U := by
        rw [← hU_eq, ← Finset.eq_univ_of_card _ hDf.2.1]; ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
        exact ⟨fun ⟨_, ⟨P, hP, rfl⟩, hx⟩ ↦
            let ⟨i, hi, he⟩ := Finset.mem_image.mp hx; ⟨i, ⟨P, hP, hi⟩, he⟩,
          fun ⟨i, ⟨P, hP, hi⟩, he⟩ ↦ ⟨P.image e, ⟨P, hP, rfl⟩, he ▸ Finset.mem_image_of_mem e hi⟩⟩
      have hCsub : D.image (Finset.image e) ⊆
          graphEdgeSets n (SimpleGraph.completeGraph (Fin n)) := fun Q hQ ↦ by
        rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
        rcases Finset.card_eq_two.mp
          (Finset.mem_powersetCard.mp (hDp.1 hP)).2 with ⟨i, j, hij, rfl⟩
        exact (mem_graphEdgeSets _).mpr ⟨by rw [Finset.card_image_of_injective _ e.injective,
          Finset.card_pair hij], e i, e j, fun h ↦ hij (e.injective h), by simp⟩
      have hdeg : ∀ u ∈ (D.image (Finset.image e)).biUnion id,
          ((D.image (Finset.image e)).filter fun Q ↦ u ∈ Q).card = 2 := fun u hu ↦ by
        rw [hbi, ← hU_eq] at hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        rw [hdeg_img D i, hDf.2.2 i]
      exact Finset.mem_filter.mpr ⟨(mem_graphFourCycles _).mpr ⟨hCsub,
        by rw [Finset.card_image_of_injective _ (Finset.image_injective e.injective), hDp.2],
        by rw [hbi, hUc], hdeg⟩, hbi⟩
    · intro C hC
      have hCf := Finset.mem_filter.mp hC; have hC4 := (mem_graphFourCycles C).mp hCf.1
      let D := ((Finset.univ : Finset (Fin 4)).powersetCard 2).filter fun P ↦ P.image e ∈ C
      have hD_img : D.image (Finset.image e) = C := by
        ext Q; simp only [D, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨_, hP, h⟩ ↦ h ▸ hP.2, fun hQ ↦ ?_⟩
        rcases Finset.card_eq_two.mp ((mem_graphEdgeSets Q).mp (hC4.1 hQ)).1 with ⟨x, y, hxy, rfl⟩
        have hmem : ∀ z ∈ ({x, y} : Finset (Fin n)), z ∈ Finset.univ.image e := fun z hz ↦
          hU_eq ▸ hCf.2 ▸ Finset.mem_biUnion.mpr ⟨{x, y}, hQ, hz⟩
        rcases Finset.mem_image.mp (hmem x (by simp)) with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp (hmem y (by simp)) with ⟨j, _, rfl⟩
        have himg : ({i, j} : Finset (Fin 4)).image e = {e i, e j} := by simp
        exact ⟨{i, j}, ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair fun h ↦ hxy (congrArg e h)⟩, himg ▸ hQ⟩, himg⟩
      have hD_card : D.card = 4 := by
        have hc := congr_arg Finset.card hD_img
        rwa [Finset.card_image_of_injective _ (Finset.image_injective e.injective), hC4.2.1] at hc
      have hD_deg : ∀ i : Fin 4, (D.filter fun P ↦ i ∈ P).card = 2 := fun i ↦ by
        rw [← hdeg_img D i, hD_img, hC4.2.2.2 (e i)
          (hCf.2 ▸ hU_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      have hD_bi : D.biUnion id = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
        let ⟨P, hP⟩ := Finset.card_pos.mp
          (by rw [hD_deg i]; decide : 0 < (D.filter fun P ↦ i ∈ P).card)
        Finset.mem_biUnion.mpr ⟨P, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩
      exact ⟨D, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hD_card⟩,
        by rw [hD_bi, Finset.card_univ, Fintype.card_fin], hD_deg⟩, hD_img⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma choose_two_cast_real (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]; push_cast; ring

private lemma choose_three_cast_real (n : ℕ) :
    (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, choose_two_cast_real, ih]; push_cast; ring

private lemma choose_four_cast_real (n : ℕ) :
    (Nat.choose n 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, choose_three_cast_real, ih]; push_cast; ring

private lemma mul_choose_pred_two_cast_real (n : ℕ) :
    ((n * Nat.choose (n - 1) 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
  rcases n with _ | n; · simp
  · rw [Nat.add_sub_cancel, Nat.cast_mul, choose_two_cast_real]; push_cast; ring

/-- Unconditional $K_n$ variance formula (line 943):
$\sigma^2 = n d^2 + n(n - 1) a^2 / 2$ for all $n : \mathbb{N}$ and $d, a : \mathbb{R}$. -/
theorem variance_graphPayoffFn_completeGraph (n : ℕ) (d a : ℝ) :
    variance (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d a) =
      (n : ℝ) * d ^ 2 + (n : ℝ) * ((n : ℝ) - 1) * a ^ 2 / 2 := by
  rw [variance_graphPayoffFn, card_graphOrderedEdges_completeGraph, choose_two_cast_real]; ring

theorem variance_graphPayoffFn_completeGraph_unit (n : ℕ) {d : ℝ} (hd : d ^ 2 = 1) (a : ℝ) :
    variance (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d a) =
      (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * a ^ 2 / 2 := by
  rw [variance_graphPayoffFn_completeGraph, hd, mul_one]

/-- Unconditional $K_n$ third central moment formula (line 948):
$\mu_3 = -3 n(n - 1) d^2 a - n(n - 1)(n - 2) a^3$ for all $n : \mathbb{N}$. -/
theorem centralMoment_three_graphPayoffFn_completeGraph (n : ℕ) (d a : ℝ) :
    centralMoment 3 (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d a) =
      ((-3 * (n : ℝ) * ((n : ℝ) - 1) * d ^ 2 * a -
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a ^ 3 : ℝ) : ℂ) := by
  rw [centralMoment_three_graphPayoffFn, card_graphOrderedEdges_completeGraph,
    card_graphTriangles_completeGraph, choose_two_cast_real, choose_three_cast_real]
  congr 1; ring

theorem centralMoment_three_graphPayoffFn_completeGraph_unit (n : ℕ) {d : ℝ} (hd : d ^ 2 = 1)
    (a : ℝ) :
    centralMoment 3 (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d a) =
      ((-3 * (n : ℝ) * ((n : ℝ) - 1) * a -
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a ^ 3 : ℝ) : ℂ) := by
  rw [centralMoment_three_graphPayoffFn_completeGraph, hd, mul_one]

/-- Unconditional $K_n$ fourth central moment formula (line 953):
$\mu_4 = n(3n - 2) d^4 + 3n(5n^2 - 13n + 8) d^2 a^2 + n(15n^3 - 78n^2 + 131n - 68) a^4 / 4$
for all $n : \mathbb{N}$. -/
theorem centralMoment_four_graphPayoffFn_completeGraph (n : ℕ) (d a : ℝ) :
    centralMoment 4 (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d a) =
      (((n : ℝ) * (3 * (n : ℝ) - 2) * d ^ 4 +
        3 * (n : ℝ) * (5 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 8) * d ^ 2 * a ^ 2 +
        (n : ℝ) * (15 * (n : ℝ) ^ 3 - 78 * (n : ℝ) ^ 2 + 131 * (n : ℝ) - 68) * a ^ 4 / 4 : ℝ) :
        ℂ) := by
  rw [centralMoment_four_graphPayoffFn, card_graphOrderedEdges_completeGraph,
    card_graphWedges_completeGraph, card_graphFourCycles_completeGraph]
  congr 1; rw [choose_two_cast_real, mul_choose_pred_two_cast_real, Nat.cast_mul,
    choose_four_cast_real]; push_cast; ring

theorem centralMoment_four_graphPayoffFn_completeGraph_unit (n : ℕ) {d : ℝ} (hd : d ^ 2 = 1)
    (a : ℝ) :
    centralMoment 4 (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d a) =
      (((n : ℝ) * (3 * (n : ℝ) - 2) +
        3 * (n : ℝ) * (5 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 8) * a ^ 2 +
        (n : ℝ) * (15 * (n : ℝ) ^ 3 - 78 * (n : ℝ) ^ 2 + 131 * (n : ℝ) - 68) * a ^ 4 / 4 : ℝ) :
        ℂ) := by
  have hd4 : d ^ 4 = 1 := by rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, hd, one_pow]
  rw [centralMoment_four_graphPayoffFn_completeGraph, hd, hd4]; congr 1; ring

theorem moments_completeGraph_a_zero (n : ℕ) {d : ℝ} (hd : d ^ 2 = 1) :
    variance (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d 0) = (n : ℝ) ∧
      centralMoment 3 (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d 0) = 0 ∧
      centralMoment 4 (graphPayoffFn n (SimpleGraph.completeGraph (Fin n)) d 0) =
        (((n : ℝ) * (3 * (n : ℝ) - 2) : ℝ) : ℂ) :=
  ⟨by rw [variance_graphPayoffFn_completeGraph_unit n hd 0]; ring,
    by rw [centralMoment_three_graphPayoffFn_completeGraph_unit n hd 0]; simp,
    by rw [centralMoment_four_graphPayoffFn_completeGraph_unit n hd 0]; simp⟩

end CompleteGraphMoments

/-! ### Concrete $n = 4$ and $n = 14$ Coin-Flip Examples (Lines 896–937) -/

section ConcreteCoins

private lemma graphPayoffSpectrum_complete4_val (a : ℝ) (i : BooleanCube 4) :
    graphPayoffSpectrum 4 (SimpleGraph.completeGraph (Fin 4)) (-1) a i =
      match interactionDeg i with | 1 => (-1 : ℂ) | 2 => (-a : ℂ) | _ => 0 := by
  rcases h : interactionDeg i with _ | _ | _ | _
  · rw [(interactionDeg_eq_zero_iff i).mp h, graphPayoffSpectrum_zero]; rfl
  · rw [graphPayoffSpectrum_eq_d _ (-1) a h]; norm_num
  · rcases Finset.card_eq_two.mp (by rw [← interactionDeg_def, h]) with ⟨u, v, huv, hl⟩
    exact graphPayoffSpectrum_eq_neg_a (SimpleGraph.completeGraph (Fin 4)) (-1) a huv hl
  · rw [graphPayoffSpectrum_eq_zero_of_two_lt_deg _ (-1) a (by omega)]; rfl

private lemma graphPayoffFn_complete4_val (a : ℝ) (i : BooleanCube 4) :
    graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) a i =
      match interactionDeg i with
      | 0 => -4 - 6 * (a : ℂ) | 1 => -2 | 2 => 2 * (a : ℂ) | 3 => 2 | _ => 4 - 6 * (a : ℂ) := by
  have he4 : graphOrderedEdges 4 (SimpleGraph.completeGraph (Fin 4)) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    ext ⟨u, v⟩
    simp only [mem_graphOrderedEdges, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases u <;> fin_cases v <;> decide
  rw [graphPayoffFn_apply, he4, Fin.sum_univ_four]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, interactionDeg_eq_sum_val, Fin.sum_univ_four]
  rcases zmod2_eq_zero_or_one' (i 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one' (i 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one' (i 2) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one' (i 3) with h3 | h3 <;>
    simp only [h0, h1, h2, h3, ZMod.val_zero, ZMod.val_one,
      eq_false (by decide : (0 : ZMod 2) ≠ 1), eq_false (by decide : (1 : ZMod 2) ≠ 0),
      ite_true, ite_false] <;> norm_num <;> ring

private lemma fin4_lsb_deg :
    (fun k : Fin 16 ↦ interactionDeg ((lsbBinaryEquiv 4).symm k)) =
      ![0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4] := by
  let tbl : Fin 16 → BooleanCube 4 := ![
    ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0],
    ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![1, 1, 0, 1],
    ![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]]
  have htbl : ∀ k : Fin 16, (lsbBinaryEquiv 4).symm k = tbl k := fun k ↦ by
    rw [Equiv.symm_apply_eq]; refine Fin.ext ?_
    rw [lsbBinaryEquiv_val, Fin.sum_univ_four]; fin_cases k <;> decide
  funext k; rw [htbl k, interactionDeg_eq_sum_val, Fin.sum_univ_four]; fin_cases k <;> decide

/-- Fourier transform vector for $n = 4$ coin flips ($d = -1, a = 0$) in `lsbBinaryEquiv`
order (line 898). -/
theorem forwardDFT_graphPayoffFn_fin4_a0 :
    (fun k : Fin 16 ↦
      forwardDFT (graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) 0)
        ((lsbBinaryEquiv 4).symm k)) =
      ![0, -1, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0] := by
  funext k; rw [forwardDFT_graphPayoffFn, graphPayoffSpectrum_complete4_val,
    congr_fun fin4_lsb_deg k]; fin_cases k <;> norm_num

/-- Primal payoff vector for $n = 4$ coin flips ($d = -1, a = 0$) in `lsbBinaryEquiv` order
(line 903). -/
theorem graphPayoffFn_fin4_a0_vec :
    (fun k : Fin 16 ↦
      graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) 0 ((lsbBinaryEquiv 4).symm k)) =
      ![-4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4] := by
  funext k; rw [graphPayoffFn_complete4_val, congr_fun fin4_lsb_deg k]; fin_cases k <;> norm_num

private lemma kurtosis_of_sq {n : ℕ} {f : BooleanCube n → ℂ} (v m4 : ℝ)
    (hv : variance f = v) (h4 : centralMoment 4 f = (m4 : ℂ)) :
    kurtosis f = ((m4 / v ^ 2 : ℝ) : ℂ) := by
  have h4eq : ((stdDev f : ℂ) ^ 4) = ((variance f : ℂ) ^ 2) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow,
      show stdDev f ^ 4 = (stdDev f ^ 2) ^ 2 by ring, stdDev_sq]
  rw [kurtosis_def, h4eq, h4, hv]; push_cast; rfl

/-- Moments, skewness ($\gamma = 0$), and kurtosis ($\kappa = 5/2 = 2.5$) for $n = 4$ fair coin
flips without side bets ($a = 0$, line 905). -/
theorem moments_fin4_a0 :
    let f := graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) 0
    variance f = 4 ∧ centralMoment 3 f = 0 ∧ centralMoment 4 f = 40 ∧
      skewness f = 0 ∧ kurtosis f = 5 / 2 := by
  dsimp only; let f := graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) 0
  rcases moments_completeGraph_a_zero 4 (by norm_num : ((-1 : ℝ) ^ 2) = 1) with ⟨hv, h3, h4⟩
  have hv4 : variance f = 4 := by rw [hv]; norm_num
  have h40 : centralMoment 4 f = 40 := by rw [h4]; norm_num
  exact ⟨hv4, h3, h40, by rw [skewness_def, h3, zero_div],
    by rw [kurtosis_of_sq 4 40 hv4 h40]; norm_num⟩

/-- Moments, skewness ($\gamma = 0$), and kurtosis ($\kappa = 20/7 \approx 2.86$) for $n = 14$
fair coin flips without side bets ($a = 0$, line 905). -/
theorem moments_fin14_a0 :
    let f := graphPayoffFn 14 (SimpleGraph.completeGraph (Fin 14)) (-1) 0
    variance f = 14 ∧ centralMoment 3 f = 0 ∧ centralMoment 4 f = 560 ∧
      skewness f = 0 ∧ kurtosis f = 20 / 7 ∧ |(kurtosis f).re - 286 / 100| < 1 / 200 := by
  dsimp only; let f := graphPayoffFn 14 (SimpleGraph.completeGraph (Fin 14)) (-1) 0
  rcases moments_completeGraph_a_zero 14 (by norm_num : ((-1 : ℝ) ^ 2) = 1) with ⟨hv, h3, h4⟩
  have hv14 : variance f = 14 := by rw [hv]; norm_num
  have h560 : centralMoment 4 f = 560 := by rw [h4]; norm_num
  have hkurt : kurtosis f = 20 / 7 := by rw [kurtosis_of_sq 14 560 hv14 h560]; norm_num
  exact ⟨hv14, h3, h560, by rw [skewness_def, h3, zero_div], hkurt, by rw [hkurt]; norm_num⟩

/-- Fourier transform vector for $n = 4$ coin flips with $10$-cent side bets ($d = -1, a = 1/10$)
in `lsbBinaryEquiv` order (line 920). -/
theorem forwardDFT_graphPayoffFn_fin4_a10 :
    (fun k : Fin 16 ↦
      forwardDFT (graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) (1 / 10))
        ((lsbBinaryEquiv 4).symm k)) =
      ![0, -1, -1, -1 / 10, -1, -1 / 10, -1 / 10, 0,
        -1, -1 / 10, -1 / 10, 0, -1 / 10, 0, 0, 0] := by
  funext k; rw [forwardDFT_graphPayoffFn, graphPayoffSpectrum_complete4_val,
    congr_fun fin4_lsb_deg k]; fin_cases k <;> norm_num

/-- Primal payoff vector for $n = 4$ coin flips with $10$-cent side bets ($d = -1, a = 1/10$)
in `lsbBinaryEquiv` order (line 924). -/
theorem graphPayoffFn_fin4_a10_vec :
    (fun k : Fin 16 ↦
      graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) (1 / 10)
        ((lsbBinaryEquiv 4).symm k)) =
      ![-46 / 10, -2, -2, 2 / 10, -2, 2 / 10, 2 / 10, 2,
        -2, 2 / 10, 2 / 10, 2, 2 / 10, 2, 2, 34 / 10] := by
  funext k; rw [graphPayoffFn_complete4_val, congr_fun fin4_lsb_deg k]; fin_cases k <;> norm_num

private lemma skewness_neg_bound {n : ℕ} {f : BooleanCube n → ℂ} {c v lo hi tgt : ℝ}
    (hlo_pos : 0 < lo) (hhi_pos : 0 < hi) (hv : variance f = v)
    (h3 : centralMoment 3 f = ((-c : ℝ) : ℂ)) (hsq_lo : lo ^ 2 < v) (hsq_hi : v < hi ^ 2)
    (hc_pos : 0 < c) (h1 : tgt - 1 / 200 < -c / lo ^ 3) (h2 : -c / hi ^ 3 < tgt + 1 / 200) :
    |(skewness f).re - tgt| < 1 / 200 := by
  have hσ_lo : lo < stdDev f := by rw [stdDev_def, hv]; exact Real.lt_sqrt_of_sq_lt hsq_lo
  have hσ_hi : stdDev f < hi := by rw [stdDev_def, hv]; exact (Real.sqrt_lt' hhi_pos).mpr hsq_hi
  rw [show (skewness f).re = -c / stdDev f ^ 3 by
    rw [skewness_def, h3, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re],
    abs_lt, neg_div]
  simp only [neg_div] at h1 h2
  have := div_lt_div_of_pos_left hc_pos (pow_pos hlo_pos 3)
    (pow_lt_pow_left₀ hσ_lo hlo_pos.le (by decide))
  have := div_lt_div_of_pos_left hc_pos (pow_pos (hlo_pos.trans hσ_lo) 3)
    (pow_lt_pow_left₀ hσ_hi (stdDev_nonneg f) (by decide))
  exact ⟨by linarith, by linarith⟩

/-- Moments, skewness ($\gamma \approx -0.44$), and kurtosis ($\kappa \approx 2.69$) for $n = 4$
coin flips with $a = 1/10$ (line 926). -/
theorem moments_fin4_a10 :
    let f := graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) (1 / 10)
    variance f = 203 / 50 ∧ centralMoment 3 f = (-453 / 125 : ℂ) ∧
      centralMoment 4 f = (55421 / 1250 : ℂ) ∧
      |(skewness f).re - (-44 / 100)| < 1 / 200 ∧
      |(kurtosis f).re - 269 / 100| < 1 / 200 := by
  dsimp only; let f := graphPayoffFn 4 (SimpleGraph.completeGraph (Fin 4)) (-1) (1 / 10)
  have hv : variance f = 203 / 50 := by
    rw [variance_graphPayoffFn_completeGraph_unit 4 (by norm_num) (1 / 10)]; norm_num
  have h3 : centralMoment 3 f = (-453 / 125 : ℂ) := by
    rw [centralMoment_three_graphPayoffFn_completeGraph_unit 4 (by norm_num) (1 / 10)]; norm_num
  have h4 : centralMoment 4 f = (55421 / 1250 : ℂ) := by
    rw [centralMoment_four_graphPayoffFn_completeGraph_unit 4 (by norm_num) (1 / 10)]; norm_num
  exact ⟨hv, h3, h4, skewness_neg_bound (lo := 2014 / 1000) (hi := 2015 / 1000) (c := 453 / 125)
      (tgt := -44 / 100) (by norm_num) (by norm_num) hv (by rw [h3]; norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by rw [kurtosis_of_sq (203 / 50) (55421 / 1250) hv (by rw [h4]; norm_num)]; norm_num⟩

/-- Moments, skewness ($\gamma \approx -0.99$), and kurtosis ($\kappa \approx 4.09$) for
$n = 14$ coin flips with $a = 1/10$ (line 926). -/
theorem moments_fin14_a10 :
    let f := graphPayoffFn 14 (SimpleGraph.completeGraph (Fin 14)) (-1) (1 / 10)
    variance f = 1491 / 100 ∧ centralMoment 3 f = (-7098 / 125 : ℂ) ∧
      centralMoment 4 f = (9081933 / 10000 : ℂ) ∧
      |(skewness f).re - (-99 / 100)| < 1 / 200 ∧
      |(kurtosis f).re - 409 / 100| < 1 / 200 := by
  dsimp only; let f := graphPayoffFn 14 (SimpleGraph.completeGraph (Fin 14)) (-1) (1 / 10)
  have hv : variance f = 1491 / 100 := by
    rw [variance_graphPayoffFn_completeGraph_unit 14 (by norm_num) (1 / 10)]; norm_num
  have h3 : centralMoment 3 f = (-7098 / 125 : ℂ) := by
    rw [centralMoment_three_graphPayoffFn_completeGraph_unit 14 (by norm_num) (1 / 10)]; norm_num
  have h4 : centralMoment 4 f = (9081933 / 10000 : ℂ) := by
    rw [centralMoment_four_graphPayoffFn_completeGraph_unit 14 (by norm_num) (1 / 10)]; norm_num
  exact ⟨hv, h3, h4, skewness_neg_bound (lo := 3861 / 1000) (hi := 3862 / 1000) (c := 7098 / 125)
      (tgt := -99 / 100) (by norm_num) (by norm_num) hv (by rw [h3]; norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by rw [kurtosis_of_sq (1491 / 100) (9081933 / 10000) hv (by rw [h4]; norm_num)]; norm_num⟩

end ConcreteCoins

/-! ### Petersen Graph Bridge and Moment Invariants (Line 939) -/

section PetersenMoments

private def boolFinTwoEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical vertex bijection `Fin 5 × Bool ≃ Fin 10` for `SimpleGraph.petersenGraph`. -/
def petersenFin10Equiv : Fin 5 × Bool ≃ Fin 10 :=
  ((Equiv.refl (Fin 5)).prodCongr boolFinTwoEquiv).trans
    (finProdFinEquiv.trans (finCongr (by decide : 5 * 2 = 10)))

/-- The Petersen graph realized on `Fin 10` by transporting `SimpleGraph.petersenGraph` along
`petersenFin10Equiv`. -/
def petersenFin10 : SimpleGraph (Fin 10) :=
  SimpleGraph.comap petersenFin10Equiv.symm SimpleGraph.petersenGraph

theorem petersenFin10_def :
    petersenFin10 = SimpleGraph.comap petersenFin10Equiv.symm SimpleGraph.petersenGraph := by rfl

theorem petersenFin10_adj (u v : Fin 10) :
    petersenFin10.Adj u v ↔
      SimpleGraph.petersenGraph.Adj (petersenFin10Equiv.symm u) (petersenFin10Equiv.symm v) := by
  rw [petersenFin10_def, SimpleGraph.comap_adj]

/-- Decidable adjacency instance for `petersenFin10`. -/
instance instDecidableRelPetersenFin10Adj : DecidableRel petersenFin10.Adj := fun u v ↦
  decidable_of_iff _ (petersenFin10_adj u v).symm

theorem petersenFin10_isRegularOfDegree : petersenFin10.IsRegularOfDegree 3 := fun u ↦ by
  have hcard : (petersenFin10.neighborFinset u).card =
      (SimpleGraph.petersenGraph.neighborFinset (petersenFin10Equiv.symm u)).card :=
    Finset.card_bij (fun v _ ↦ petersenFin10Equiv.symm v)
      (fun v hv ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((petersenFin10_adj u v).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)))
      (fun _ _ _ _ h ↦ petersenFin10Equiv.symm.injective h)
      (fun x hx ↦ ⟨petersenFin10Equiv x, by
        rw [SimpleGraph.mem_neighborFinset, petersenFin10_adj,
          petersenFin10Equiv.symm_apply_apply]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp hx,
        petersenFin10Equiv.symm_apply_apply x⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard,
    SimpleGraph.card_neighborFinset_eq_degree]
  exact SimpleGraph.isRegularOfDegree_petersenGraph (petersenFin10Equiv.symm u)

theorem petersenFin10_edge_card : (graphOrderedEdges 10 petersenFin10).card = 15 := by
  have h := two_mul_card_graphOrderedEdges petersenFin10
  have hsum : ∑ v : Fin 10, petersenFin10.degree v = 30 := by
    rw [Finset.sum_congr rfl fun v _ ↦ petersenFin10_isRegularOfDegree v]; decide
  omega

theorem petersenFin10_wedge_card : (graphWedges 10 petersenFin10).card = 30 := by
  rw [card_graphWedges_eq_sum_choose,
    Finset.sum_congr rfl fun w _ ↦ by rw [petersenFin10_isRegularOfDegree w]]; decide

private lemma petersenGraph_triangle_false :
    ∀ x y z : Fin 5 × Bool, SimpleGraph.petersenGraph.Adj x y →
      SimpleGraph.petersenGraph.Adj x z → ¬ SimpleGraph.petersenGraph.Adj y z := by decide

private lemma petersenGraph_common_le_one :
    ∀ x y : Fin 5 × Bool, x ≠ y →
      ((Finset.univ : Finset (Fin 5 × Bool)).filter fun z ↦
        SimpleGraph.petersenGraph.Adj x z ∧ SimpleGraph.petersenGraph.Adj y z).card ≤ 1 := by
  decide

theorem petersenFin10_triangleFree : graphTriangles 10 petersenFin10 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro T hT; have hT' := (mem_graphTriangles T).mp hT
  rcases Finset.card_eq_three.mp hT'.1 with ⟨u, v, w, huv, huw, hvw, rfl⟩
  exact petersenGraph_triangle_false _ _ _
    ((petersenFin10_adj _ _).mp (hT'.2 u (by simp) v (by simp) huv))
    ((petersenFin10_adj _ _).mp (hT'.2 u (by simp) w (by simp) huw))
    ((petersenFin10_adj _ _).mp (hT'.2 v (by simp) w (by simp) hvw))

theorem petersenFin10_c4Free : graphFourCycles 10 petersenFin10 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro C hC
  have hC' := (mem_graphFourCycles C).mp hC; let U := C.biUnion id
  let M : Fin 10 → Finset (Fin 10) := fun x ↦ (C.filter fun P ↦ x ∈ P).biUnion fun P ↦ P.erase x
  have hmk : ∀ {x y : Fin 10} {P : Finset (Fin 10)}, P ∈ C.filter (fun Q ↦ x ∈ Q) →
      y ∈ P.erase x → {x, y} = P := fun {x y P} hP hy ↦ pair_eq_of_mem_erase
    ((mem_graphEdgeSets P).mp (hC'.1 (Finset.mem_filter.mp hP).1)).1
    (Finset.mem_filter.mp hP).2 hy
  have hM_card : ∀ x ∈ U, (M x).card = 2 := fun x hx ↦ by
    dsimp only [M]; rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun P hP ↦ by
          have hPf := Finset.mem_filter.mp hP
          rw [Finset.card_erase_of_mem hPf.2, ((mem_graphEdgeSets P).mp (hC'.1 hPf.1)).1],
        Finset.sum_const, hC'.2.2.2 x hx, smul_eq_mul]
    · intro P₁ h₁ P₂ h₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro y hy₁ hy₂; exact hne ((hmk h₁ hy₁).symm.trans (hmk h₂ hy₂))
  have hM_sub : ∀ x, M x ⊆ U.erase x := fun x y hy ↦ by
    rcases Finset.mem_biUnion.mp hy with ⟨P, hP, hyP⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyP).1,
      Finset.mem_biUnion.mpr ⟨P, (Finset.mem_filter.mp hP).1, Finset.mem_of_mem_erase hyP⟩⟩
  have hM_adj : ∀ x y, y ∈ M x → petersenFin10.Adj x y := fun x y hy ↦ by
    rcases Finset.mem_biUnion.mp hy with ⟨P, hP, hyP⟩
    rcases ((mem_graphEdgeSets P).mp (hC'.1 (Finset.mem_filter.mp hP).1)).2 with ⟨a, b, ha, hl⟩
    exact adj_of_pair_eq ha ((hmk hP hyP).trans hl)
  rcases Finset.card_pos.mp (by rw [hC'.2.2.1]; decide : 0 < U.card) with ⟨u, hu⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (hM_sub u),
    Finset.card_erase_of_mem hu, hC'.2.2.1, hM_card u hu]; decide :
    0 < (U.erase u \ M u).card) with ⟨w, hw⟩
  rcases Finset.mem_sdiff.mp hw with ⟨hw', hwn⟩
  rcases Finset.mem_erase.mp hw' with ⟨hwu, hwU⟩
  have huw : u ∉ M w := fun hm ↦ hwn (by
    rcases Finset.mem_biUnion.mp hm with ⟨P, hP, huP⟩; have hPf := Finset.mem_filter.mp hP
    exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hPf.1, Finset.mem_of_mem_erase huP⟩,
      Finset.mem_erase.mpr ⟨hwu, hPf.2⟩⟩)
  have hpair : ((U.erase u).erase w).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwu, hwU⟩),
      Finset.card_erase_of_mem hu, hC'.2.2.1]
  have heq_u : M u = (U.erase u).erase w := Finset.eq_of_subset_of_card_le
    (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ hwn (h ▸ hv), hM_sub u hv⟩)
    (by rw [hM_card u hu, hpair])
  have heq_w : M w = (U.erase u).erase w := Finset.eq_of_subset_of_card_le
    (fun v hv ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hM_sub w hv)).1,
      Finset.mem_erase.mpr ⟨fun h ↦ huw (h ▸ hv), Finset.mem_of_mem_erase (hM_sub w hv)⟩⟩)
    (by rw [hM_card w hwU, hpair])
  have hle := petersenGraph_common_le_one (petersenFin10Equiv.symm u) (petersenFin10Equiv.symm w)
    (fun h ↦ hwu (petersenFin10Equiv.symm.injective h).symm)
  have hge2 : 2 ≤ ((Finset.univ : Finset (Fin 5 × Bool)).filter fun z ↦
      SimpleGraph.petersenGraph.Adj (petersenFin10Equiv.symm u) z ∧
        SimpleGraph.petersenGraph.Adj (petersenFin10Equiv.symm w) z).card := by
    rw [← hM_card u hu]; exact Finset.card_le_card_of_injOn (fun v ↦ petersenFin10Equiv.symm v)
      (fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (petersenFin10_adj _ _).mp (hM_adj u v hv),
        (petersenFin10_adj _ _).mp (hM_adj w v (heq_w ▸ heq_u ▸ hv))⟩))
      (fun _ _ _ _ h ↦ petersenFin10Equiv.symm.injective h)
  omega

/-- Variance for `graphPayoffFn 10 petersenFin10 d a` (line 939). -/
theorem variance_graphPayoffFn_petersen (d a : ℝ) :
    variance (graphPayoffFn 10 petersenFin10 d a) = 10 * d ^ 2 + 15 * a ^ 2 := by
  rw [variance_graphPayoffFn, petersenFin10_edge_card]; norm_num

theorem variance_graphPayoffFn_petersen_unit {d : ℝ} (hd : d ^ 2 = 1) (a : ℝ) :
    variance (graphPayoffFn 10 petersenFin10 d a) = 10 + 15 * a ^ 2 := by
  rw [variance_graphPayoffFn_petersen, hd, mul_one]

/-- Third central moment for `graphPayoffFn 10 petersenFin10 d a` (line 939):
$\mu_3 = -90 d^2 a$ (zero triangles). -/
theorem centralMoment_three_graphPayoffFn_petersen (d a : ℝ) :
    centralMoment 3 (graphPayoffFn 10 petersenFin10 d a) = ((-90 * d ^ 2 * a : ℝ) : ℂ) := by
  rw [centralMoment_three_graphPayoffFn_of_triangleFree petersenFin10 petersenFin10_triangleFree,
    petersenFin10_edge_card]; congr 1; norm_num

theorem centralMoment_three_graphPayoffFn_petersen_unit {d : ℝ} (hd : d ^ 2 = 1) (a : ℝ) :
    centralMoment 3 (graphPayoffFn 10 petersenFin10 d a) = ((-90 * a : ℝ) : ℂ) := by
  rw [centralMoment_three_graphPayoffFn_petersen, hd]; congr 1; ring

/-- Fourth central moment for `graphPayoffFn 10 petersenFin10 d a` (line 939):
$\mu_4 = 280 d^4 + 1620 d^2 a^2 + 645 a^4$ ($30$ wedges, zero $4$-cycles). -/
theorem centralMoment_four_graphPayoffFn_petersen (d a : ℝ) :
    centralMoment 4 (graphPayoffFn 10 petersenFin10 d a) =
      ((280 * d ^ 4 + 1620 * d ^ 2 * a ^ 2 + 645 * a ^ 4 : ℝ) : ℂ) := by
  rw [centralMoment_four_graphPayoffFn, petersenFin10_edge_card, petersenFin10_wedge_card,
    petersenFin10_c4Free, Finset.card_empty]; congr 1; norm_num; ring

theorem centralMoment_four_graphPayoffFn_petersen_unit {d : ℝ} (hd : d ^ 2 = 1) (a : ℝ) :
    centralMoment 4 (graphPayoffFn 10 petersenFin10 d a) =
      ((280 + 1620 * a ^ 2 + 645 * a ^ 4 : ℝ) : ℂ) := by
  rw [centralMoment_four_graphPayoffFn_petersen, hd,
    show d ^ 4 = 1 by rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, hd, one_pow]]; congr 1; ring

end PetersenMoments

end Papers.arxiv_2605_02248
