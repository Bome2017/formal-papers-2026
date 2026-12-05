module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew I. Jones, Zachary Winkeler,
   "Counting Strict Gridlock on Graphs", arXiv:2603.18289, https://arxiv.org/abs/2603.18289v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18289.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Locally-Optimal Partitions, Polynomiality, Properties, and Minimal Realization

This module formalizes the partition formula for locally-optimal $k$-colorings, the resulting
polynomiality of the LO- and SG-counts, the complete-graph computation, the degree, leading
coefficient, and constant term properties of the LO-polynomial, the upper bound
$\deg(\LO_k(G)) \le \lfloor n / 3 \rfloor$ for connected graphs, and its realization by a family
of graphs on $3d$ vertices.

## Main declarations

* `Papers.arxiv_2603_18289.loCountNV_eq_sum_descFactorial`,
  `Papers.arxiv_2603_18289.loCount_eq_sum_descFactorial`: partition summation formulas in
  terms of descending factorials.
* `Papers.arxiv_2603_18289.loPoly_eval_natCast`,
  `Papers.arxiv_2603_18289.loPolyNV_eval_natCast`,
  `Papers.arxiv_2603_18289.lo_is_polynomial`,
  `Papers.arxiv_2603_18289.eq_loPoly_of_eval_eq`: polynomiality and uniqueness of `loPoly`.
* `Papers.arxiv_2603_18289.sgPoly`, `Papers.arxiv_2603_18289.sgCount_add_eq_loCount`,
  `Papers.arxiv_2603_18289.sgPoly_eval_natCast`: the strict-gridlock polynomial
  `loPoly G - X`.
* `Papers.arxiv_2603_18289.loCount_completeGraph`,
  `Papers.arxiv_2603_18289.loPoly_completeGraph`,
  `Papers.arxiv_2603_18289.sgPoly_completeGraph`: computations for complete graphs $K_n$
  ($n \ge 2$).
* `Papers.arxiv_2603_18289.loPoly_coeff_zero`,
  `Papers.arxiv_2603_18289.loPoly_natDegree_eq_sup_parts`,
  `Papers.arxiv_2603_18289.loPoly_natDegree_eq_max_colors`,
  `Papers.arxiv_2603_18289.loPoly_leadingCoeff_eq_card`: degree, leading coefficient, and
  constant term of `loPoly`.
* `Papers.arxiv_2603_18289.card_colorClass_ge_three`,
  `Papers.arxiv_2603_18289.loPoly_natDegree_le_div_three`,
  `Papers.arxiv_2603_18289.minimalGraph`,
  `Papers.arxiv_2603_18289.minimalGraph_connected`,
  `Papers.arxiv_2603_18289.loPoly_minimalGraph_natDegree`: the $\lfloor n / 3 \rfloor$ degree
  bound and its $3d$-vertex realization.

## Source correspondence

Corresponds to Section 2 (`main.tex:117-170`) and Section 3.3 (`main.tex:471-500`) of
`arXiv:2603.18289v1`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_18289

open SimpleGraph Finset Polynomial

public section

section PartitionFormula

private def fiberPartition {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (c : V → α) : Finpartition (Finset.univ : Finset V) :=
  let _ : DecidableRel (Setoid.ker c).r := fun a b ↦ inferInstanceAs (Decidable (c a = c b))
  Finpartition.ofSetoid (Setoid.ker c)

private lemma mem_fiberPartition_part {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (c : V → α) (v w : V) :
    w ∈ (fiberPartition c).part v ↔ c v = c w := by
  let _ : DecidableRel (Setoid.ker c).r := fun a b ↦ inferInstanceAs (Decidable (c a = c b))
  exact Finpartition.mem_part_ofSetoid_iff_rel

private lemma card_inter_fiberPartition_part {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) (v u : V) :
    ((G.neighborFinset v) ∩ (fiberPartition c).part u).card = colorCount G c v (c u) := by
  rw [colorCount_def]
  congr 1; ext w; simp [mem_fiberPartition_part, eq_comm]

private lemma isLocallyOptimal_fiberPartition_iff {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) :
    IsLocallyOptimal G c ↔ IsLocallyOptimalPartition G (fiberPartition c) := by
  rw [isLocallyOptimal_iff, isLocallyOptimalPartition_iff]
  constructor
  · intro hc v
    refine ⟨by rw [card_inter_fiberPartition_part]; exact (hc v).1, fun P hP hPne ↦ ?_⟩
    obtain ⟨u, hu⟩ := (fiberPartition c).nonempty_of_mem_parts hP
    have hPu : (fiberPartition c).part u = P := (fiberPartition c).part_eq_of_mem hP hu
    have hcu : c u ≠ c v := fun hEq ↦ hPne <| by
      rw [← hPu]
      exact ((fiberPartition c).mem_part_iff_part_eq_part
        (mem_univ u) (mem_univ v)).mp ((mem_fiberPartition_part c v u).mpr hEq.symm)
    rw [← hPu, card_inter_fiberPartition_part, card_inter_fiberPartition_part]
    exact (hc v).2 (c u) hcu
  · intro hπ v
    refine ⟨by rw [← card_inter_fiberPartition_part G c v v]; exact (hπ v).1, fun γ hγ ↦ ?_⟩
    by_cases hmem : ∃ u : V, c u = γ
    · obtain ⟨u, rfl⟩ := hmem
      have hP : (fiberPartition c).part u ∈ (fiberPartition c).parts :=
        (fiberPartition c).part_mem.mpr (mem_univ u)
      have hPne : (fiberPartition c).part u ≠ (fiberPartition c).part v := fun hEq ↦ hγ <|
        ((mem_fiberPartition_part c v u).mp
          (((fiberPartition c).mem_part_iff_part_eq_part
            (mem_univ u) (mem_univ v)).mpr hEq)).symm
      rw [← card_inter_fiberPartition_part G c v u, ← card_inter_fiberPartition_part G c v v]
      exact (hπ v).2 ((fiberPartition c).part u) hP hPne
    · push Not at hmem
      have hzero : colorCount G c v γ = 0 := by
        rw [colorCount_def, filter_false_of_mem (fun w _ ↦ hmem w), card_empty]
      rw [hzero, ← card_inter_fiberPartition_part G c v v]
      exact (hπ v).1

private lemma isLocallyOptimalNV_fiberPartition_iff {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (G : NVGraph V) [DecidableRel G.voting.Adj] (c : V → α) :
    IsLocallyOptimalNV G c ↔ IsLocallyOptimalPartitionNV G (fiberPartition c) := by
  rw [isLocallyOptimalNV_iff, isLocallyOptimalPartitionNV_iff, isLocallyOptimal_fiberPartition_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
  rw [← (fiberPartition c).mem_part_iff_part_eq_part (mem_univ u) (mem_univ v),
    mem_fiberPartition_part, eq_comm]

private lemma fiberPartition_comp_part_eq {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (π : Finpartition (Finset.univ : Finset V)) (f : π.parts ↪ α) :
    fiberPartition (fun v ↦ f ⟨π.part v, π.part_mem.mpr (mem_univ v)⟩) = π := by
  let c : V → α := fun v ↦ f ⟨π.part v, π.part_mem.mpr (mem_univ v)⟩
  have hpart : ∀ a : V, (fiberPartition c).part a = π.part a := fun a ↦ by
    ext b; rw [mem_fiberPartition_part]
    change f ⟨π.part a, _⟩ = f ⟨π.part b, _⟩ ↔ b ∈ π.part a
    rw [f.injective.eq_iff, Subtype.mk_eq_mk, eq_comm,
      π.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]
  ext P; constructor
  · intro hP
    obtain ⟨a, ha⟩ := (fiberPartition c).nonempty_of_mem_parts hP
    rw [← (fiberPartition c).part_eq_of_mem hP ha, hpart a]
    exact π.part_mem.mpr (mem_univ a)
  · intro hP
    obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hP
    rw [← π.part_eq_of_mem hP ha, ← hpart a]
    exact (fiberPartition c).part_mem.mpr (mem_univ a)

private lemma card_fiberPartition_parts {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (c : V → α) :
    (fiberPartition c).parts.card = (Finset.univ.image c).card := by
  symm
  refine Finset.card_bij (fun γ _ ↦ Finset.univ.filter fun w ↦ c w = γ) ?_ ?_ ?_
  · intro γ hγ
    obtain ⟨a, -, rfl⟩ := mem_image.mp hγ
    have hpart : (Finset.univ.filter fun w ↦ c w = c a) = (fiberPartition c).part a := by
      ext w; simp [mem_fiberPartition_part, eq_comm]
    rw [hpart]; exact (fiberPartition c).part_mem.mpr (mem_univ a)
  · intro γ₁ hγ₁ _ _ hEq
    obtain ⟨a, -, rfl⟩ := mem_image.mp hγ₁
    have ha : a ∈ Finset.univ.filter fun w ↦ c w = c a := by simp
    rw [hEq] at ha; simpa using ha
  · intro P hP
    obtain ⟨a, ha⟩ := (fiberPartition c).nonempty_of_mem_parts hP
    refine ⟨c a, mem_image_of_mem c (mem_univ a), ?_⟩
    rw [← (fiberPartition c).part_eq_of_mem hP ha]
    ext w; simp [mem_fiberPartition_part, eq_comm]

private noncomputable def fiberEquivEmbedding {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ)
    (π : Finpartition (Finset.univ : Finset V)) (hπ : π ∈ loPartitionsNV G) :
    {c : V → Fin k // c ∈ loSetNV G k ∧ fiberPartition c = π} ≃ (π.parts ↪ Fin k) where
  toFun c :=
    { toFun := fun P ↦ c.1 (Classical.choose (π.nonempty_of_mem_parts P.2))
      inj' := fun P Q hPQ ↦ by
        set u := Classical.choose (π.nonempty_of_mem_parts P.2)
        set w := Classical.choose (π.nonempty_of_mem_parts Q.2)
        have huP : u ∈ P.1 := Classical.choose_spec (π.nonempty_of_mem_parts P.2)
        have hwQ : w ∈ Q.1 := Classical.choose_spec (π.nonempty_of_mem_parts Q.2)
        have hwP : w ∈ P.1 := by
          have hPu : P.1 = (fiberPartition c.1).part u := by
            rw [c.2.2]; exact (π.part_eq_of_mem P.2 huP).symm
          rw [hPu, mem_fiberPartition_part]; exact hPQ
        exact Subtype.ext (π.eq_of_mem_parts P.2 Q.2 hwP hwQ) }
  invFun f :=
    ⟨fun v ↦ f ⟨π.part v, π.part_mem.mpr (mem_univ v)⟩, by
      have hfib := fiberPartition_comp_part_eq π f
      exact ⟨by rw [mem_loSetNV, isLocallyOptimalNV_fiberPartition_iff, hfib];
                 exact mem_loPartitionsNV.mp hπ, hfib⟩⟩
  left_inv c := by
    ext v; dsimp only
    set u := Classical.choose (π.nonempty_of_mem_parts (π.part_mem.mpr (mem_univ v)))
    have huP : u ∈ π.part v := Classical.choose_spec _
    have hEq : (fiberPartition c.1).part v = π.part v := by rw [c.2.2]
    rw [← hEq, mem_fiberPartition_part] at huP
    exact congrArg Fin.val huP.symm
  right_inv f := by
    ext P; dsimp only
    set u := Classical.choose (π.nonempty_of_mem_parts P.2)
    have hpu : π.part u = P.1 :=
      π.part_eq_of_mem P.2 (Classical.choose_spec (π.nonempty_of_mem_parts P.2))
    have hsub : (⟨π.part u, π.part_mem.mpr (mem_univ u)⟩ : π.parts) = P := Subtype.ext hpu
    exact congrArg Fin.val (congrArg f hsub)

/-- Every locally-optimal `k`-coloring of an `NVGraph` factors uniquely through its fiber
locally-optimal partition and an injection from the parts to `Fin k`. -/
theorem loCountNV_eq_sum_descFactorial {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    loCountNV G k = ∑ π ∈ loPartitionsNV G, k.descFactorial π.parts.card := by
  classical
  rw [loCountNV_def, Finset.card_eq_sum_card_fiberwise
    (f := fiberPartition) (s := loSetNV G k) (t := loPartitionsNV G)]
  · refine Finset.sum_congr rfl fun π hπ ↦ ?_
    have heq : ((loSetNV G k).filter fun c ↦ fiberPartition c = π).card =
        Fintype.card {c : V → Fin k // c ∈ loSetNV G k ∧ fiberPartition c = π} := by
      rw [Fintype.card_of_subtype ((loSetNV G k).filter fun c ↦ fiberPartition c = π)]
      intro c; simp
    rw [heq, Fintype.card_congr (fiberEquivEmbedding G k π hπ), Fintype.card_embedding_eq,
      Fintype.card_coe, Fintype.card_fin]
  · intro c hc
    rw [mem_coe, mem_loPartitionsNV, ← isLocallyOptimalNV_fiberPartition_iff]
    exact mem_loSetNV.mp (mem_coe.mp hc)

/-- Partition formula (`thm:partition`): `loCount G k = ∑ π ∈ loPartitions G, k^{\underline{|π|}}`.
-/
theorem loCount_eq_sum_descFactorial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    loCount G k = ∑ π ∈ loPartitions G, k.descFactorial π.parts.card := by
  rw [← loCountNV_ofSimpleGraph, ← loPartitionsNV_ofSimpleGraph]
  exact loCountNV_eq_sum_descFactorial (NVGraph.ofSimpleGraph G) k

end PartitionFormula

section Polynomiality

/-- Evaluation of `loPolyNV G` at any natural number `k : ℕ` equals `loCountNV G k`. -/
theorem loPolyNV_eval_natCast {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    (loPolyNV G).eval (k : ℤ) = (loCountNV G k : ℤ) := by
  rw [loPolyNV_def, Polynomial.eval_finsetSum, loCountNV_eq_sum_descFactorial, Nat.cast_sum]
  exact Finset.sum_congr rfl fun π _ ↦ descPochhammer_eval_eq_descFactorial ℤ k π.parts.card

/-- Evaluation of `loPoly G` at any natural number `k : ℕ` equals `loCount G k` (`thm:polynomial`).
-/
theorem loPoly_eval_natCast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (loPoly G).eval (k : ℤ) = (loCount G k : ℤ) := by
  rw [← loPolyNV_ofSimpleGraph, ← loCountNV_ofSimpleGraph]
  exact loPolyNV_eval_natCast (NVGraph.ofSimpleGraph G) k

/-- There exists a polynomial in `ℤ[X]` whose evaluation at `k : ℕ` is `loCount G k`
(`thm:polynomial`). -/
theorem lo_is_polynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Polynomial ℤ, ∀ k : ℕ, P.eval (k : ℤ) = (loCount G k : ℤ) :=
  ⟨loPoly G, loPoly_eval_natCast G⟩

/-- Uniqueness of `loPolyNV G` among polynomials matching `loCountNV G k` for all `k : ℕ`. -/
theorem eq_loPolyNV_of_eval_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {P : Polynomial ℤ}
    (h : ∀ k : ℕ, P.eval (k : ℤ) = (loCountNV G k : ℤ)) :
    P = loPolyNV G := by
  refine Polynomial.eq_of_infinite_eval_eq P (loPolyNV G) ?_
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨k, rfl⟩
  exact (h k).trans (loPolyNV_eval_natCast G k).symm

/-- Uniqueness of `loPoly G` among polynomials matching `loCount G k` for all `k : ℕ`. -/
theorem eq_loPoly_of_eval_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : Polynomial ℤ}
    (h : ∀ k : ℕ, P.eval (k : ℤ) = (loCount G k : ℤ)) :
    P = loPoly G := by
  rw [← loPolyNV_ofSimpleGraph]
  exact eq_loPolyNV_of_eval_eq (NVGraph.ofSimpleGraph G) fun k ↦ by
    simpa [loCountNV_ofSimpleGraph] using h k

end Polynomiality

section SGPolynomial

/-- The strict-gridlock polynomial of `G` in `ℤ[X]`, defined by `loPoly G - X`. -/
noncomputable def sgPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℤ :=
  loPoly G - Polynomial.X

/-- Definitional expansion of `sgPoly`. -/
lemma sgPoly_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sgPoly G = loPoly G - Polynomial.X := by
  unfold sgPoly; rfl

/-- When `V` is nonempty and `G` has no isolated vertices, locally-optimal `k`-colorings
partition into strict gridlocks and the `k` consensus colorings. -/
theorem sgCount_add_eq_loCount {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (k : ℕ) :
    sgCount G k + k = loCount G k := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := loSet G k)
    (p := fun c : V → Fin k ↦ ∃ u v : V, c u ≠ c v)
  have hsg : (loSet G k).filter (fun c : V → Fin k ↦ ∃ u v : V, c u ≠ c v) = sgSet G k := by
    ext c; simp [isStrictGridlock_iff]
  have hcons : (loSet G k).filter (fun c : V → Fin k ↦ ¬ ∃ u v : V, c u ≠ c v) =
      Finset.univ.image (fun a : Fin k ↦ fun _ : V ↦ a) := by
    ext c
    simp only [mem_filter, mem_loSet, not_exists, not_not, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, hc⟩; obtain ⟨v₀⟩ := ‹Nonempty V›
      exact ⟨c v₀, funext fun v ↦ hc v₀ v⟩
    · rintro ⟨a, rfl⟩; exact ⟨isLocallyOptimal_const hdeg a, fun _ _ ↦ rfl⟩
  have hinj : Function.Injective (fun a : Fin k ↦ fun _ : V ↦ a) := fun _ _ h ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›; exact congrFun h v₀
  rw [hsg, hcons, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    at hsplit
  simpa [sgCount_def, loCount_def] using hsplit

/-- Evaluation of `sgPoly G` at `k : ℕ` equals `sgCount G k` when `V` is nonempty and `G` has
no isolated vertices. -/
theorem sgPoly_eval_natCast {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (k : ℕ) :
    (sgPoly G).eval (k : ℤ) = (sgCount G k : ℤ) := by
  rw [sgPoly_def, Polynomial.eval_sub, Polynomial.eval_X, loPoly_eval_natCast]
  have h := congrArg (Nat.cast (R := ℤ)) (sgCount_add_eq_loCount hdeg k)
  push_cast at h; omega

end SGPolynomial

section CompleteGraph

/-- Every locally-optimal coloring of a complete graph is a consensus coloring (`thm:complete`).
-/
theorem isConsensusColoring_of_isLocallyOptimal_completeGraph {V α : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq α] {c : V → α} (hc : IsLocallyOptimal (completeGraph V) c) :
    IsConsensusColoring (completeGraph V) c := by
  rw [isConsensusColoring_iff]
  refine ⟨hc, ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨u, v, huv⟩ := hnot
  let active : Finset α := Finset.univ.image c
  let cnt : α → ℕ := fun γ ↦ (Finset.univ.filter fun w : V ↦ c w = γ).card
  obtain ⟨γ₁, hγ₁_mem, hγ₁_min⟩ := Finset.exists_min_image active cnt
    ⟨c u, mem_image_of_mem c (mem_univ u)⟩
  obtain ⟨γ₂, hγ₂_mem, hγ₂_ne⟩ : ∃ γ₂ ∈ active, γ₂ ≠ γ₁ := by
    by_cases h1 : c u = γ₁
    · exact ⟨c v, mem_image_of_mem c (mem_univ v), fun h2 ↦ huv (h1.trans h2.symm)⟩
    · exact ⟨c u, mem_image_of_mem c (mem_univ u), h1⟩
  have hle : cnt γ₁ ≤ cnt γ₂ := hγ₁_min γ₂ hγ₂_mem
  obtain ⟨w, -, hcw⟩ := mem_image.mp hγ₁_mem
  have hcw_pos : 1 ≤ cnt γ₁ := Finset.card_pos.mpr ⟨w, by simp [hcw]⟩
  have hcnt1 : colorCount (completeGraph V) c w (c w) = cnt γ₁ - 1 := by
    rw [colorCount_def, hcw]
    have hset : ((completeGraph V).neighborFinset w).filter (fun x ↦ c x = γ₁) =
        (Finset.univ.filter fun x ↦ c x = γ₁).erase w := by
      ext x; simp only [mem_filter, mem_neighborFinset, mem_erase, completeGraph_eq_top,
        top_adj, mem_univ, true_and, ne_comm]
    rw [hset, Finset.card_erase_of_mem (by simp [hcw])]
  have hcnt2 : colorCount (completeGraph V) c w γ₂ = cnt γ₂ := by
    rw [colorCount_def]; congr 1; ext x
    simp only [mem_filter, mem_neighborFinset, completeGraph_eq_top, top_adj, mem_univ,
      true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rintro rfl; exact hγ₂_ne (h.symm.trans hcw), h⟩⟩
  have hlt := (isLocallyOptimal_iff _ c |>.mp hc w).2 γ₂ (by rw [hcw]; exact hγ₂_ne)
  rw [hcnt1, hcnt2] at hlt; omega

/-- For `n ≥ 2`, `loCount (completeGraph (Fin n)) k = k` (`thm:complete`). -/
theorem loCount_completeGraph {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    loCount (completeGraph (Fin n)) k = k := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg : ∀ v : Fin n, 0 < (completeGraph (Fin n)).degree v := fun v ↦ by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact (connected_top : (completeGraph (Fin n)).Connected).preconnected
      |>.degree_pos_of_nontrivial v
  have hsg : sgCount (completeGraph (Fin n)) k = 0 := by
    rw [sgCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [mem_sgSet, isStrictGridlock_iff] at hc
    obtain ⟨u, v, huv⟩ := hc.2
    exact huv (((isConsensusColoring_iff _ _).mp
      (isConsensusColoring_of_isLocallyOptimal_completeGraph hc.1)).2 u v)
  have h := sgCount_add_eq_loCount hdeg k; omega

/-- For `n ≥ 2`, `loPoly (completeGraph (Fin n)) = X` (`thm:complete`). -/
theorem loPoly_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    loPoly (completeGraph (Fin n)) = Polynomial.X :=
  (eq_loPoly_of_eval_eq (completeGraph (Fin n)) fun k ↦ by
    rw [Polynomial.eval_X, loCount_completeGraph hn k]).symm

/-- For `n ≥ 2`, `sgPoly (completeGraph (Fin n)) = 0` (`thm:complete`). -/
theorem sgPoly_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    sgPoly (completeGraph (Fin n)) = 0 := by
  rw [sgPoly_def, loPoly_completeGraph hn, sub_self]

end CompleteGraph

section Properties

/-- The constant term of `loPolyNV G` is `0` when `V` is nonempty. -/
theorem loPolyNV_coeff_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] :
    (loPolyNV G).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, loPolyNV_def, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  have hne : π.parts.Nonempty := π.parts_nonempty Finset.univ_nonempty.ne_empty
  exact descPochhammer_ne_zero_eval_zero ℤ hne.card_pos.ne'

/-- Constant term of `loPoly G` is `0` when `V` is nonempty (`thm:properties` (c)). -/
theorem loPoly_coeff_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (loPoly G).coeff 0 = 0 := by
  rw [← loPolyNV_ofSimpleGraph]; exact loPolyNV_coeff_zero (NVGraph.ofSimpleGraph G)

private lemma loPoly_coeff_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : ∀ π ∈ loPartitions G, π.parts.card ≤ d) :
    (loPoly G).coeff d = (((loPartitions G).filter fun π ↦ π.parts.card = d).card : ℤ) := by
  conv_lhs => arg 1; rw [loPoly_def]
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ π ∈ loPartitions G,
      (descPochhammer ℤ π.parts.card).coeff d = if π.parts.card = d then (1 : ℤ) else 0 := by
    intro π hπ
    split_ifs with hpd
    · have hlc := (monic_descPochhammer ℤ π.parts.card).leadingCoeff
      rw [Polynomial.leadingCoeff, descPochhammer_natDegree] at hlc
      nth_rw 2 [hpd] at hlc; exact hlc
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [descPochhammer_natDegree]; exact lt_of_le_of_ne (hd π hπ) hpd
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

/-- The degree of `loPoly G` equals the maximum number of parts in a locally-optimal partition
(`thm:properties` (a)). -/
theorem loPoly_natDegree_eq_sup_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (loPoly G).natDegree = (loPartitions G).sup (·.parts.card) := by
  by_cases hne : (loPartitions G).Nonempty
  · set d := (loPartitions G).sup (·.parts.card)
    have hle : (loPoly G).natDegree ≤ d := by
      rw [loPoly_def]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun π hπ ↦ ?_
      rw [descPochhammer_natDegree]
      exact Finset.le_sup (f := fun p ↦ p.parts.card) hπ
    have hcoeff := loPoly_coeff_eq_card_filter G (d := d) fun π hπ ↦
      Finset.le_sup (f := fun p ↦ p.parts.card) hπ
    obtain ⟨π₀, hπ₀, hπ₀d⟩ := Finset.exists_mem_eq_sup (loPartitions G) hne (·.parts.card)
    have hfilt_pos : 0 < ((loPartitions G).filter fun π ↦ π.parts.card = d).card :=
      Finset.card_pos.mpr ⟨π₀, mem_filter.mpr ⟨hπ₀, hπ₀d.symm⟩⟩
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle <| by
      rw [hcoeff]; exact Int.natCast_ne_zero.mpr hfilt_pos.ne'
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [loPoly_def, hne, Finset.sum_empty, Polynomial.natDegree_zero, Finset.sup_empty]
    rfl

/-- The degree of `loPoly G` equals the maximum number of distinct colors in any locally-optimal
coloring of `G` (`thm:properties` (a)). -/
theorem loPoly_natDegree_eq_max_colors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (loPoly G).natDegree =
      ((loSet G (Fintype.card V)).image fun c ↦ (Finset.univ.image c).card).sup id := by
  classical
  rw [loPoly_natDegree_eq_sup_parts G]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun π hπ ↦ ?_
    let e : π.parts ↪ Fin (Fintype.card V) :=
      (π.parts.equivFin.toEmbedding).trans (Fin.castLEEmb (by simpa using π.card_parts_le_card))
    let c : V → Fin (Fintype.card V) := fun v ↦ e ⟨π.part v, π.part_mem.mpr (mem_univ v)⟩
    have hfib : fiberPartition c = π := fiberPartition_comp_part_eq π e
    have hc_mem : c ∈ loSet G (Fintype.card V) := by
      rw [mem_loSet, isLocallyOptimal_fiberPartition_iff, hfib]; exact mem_loPartitions.mp hπ
    have hcard_c : (Finset.univ.image c).card = π.parts.card := by
      rw [← card_fiberPartition_parts c, hfib]
    rw [← hcard_c]; exact Finset.le_sup (f := id) (mem_image_of_mem _ hc_mem)
  · refine Finset.sup_le fun m hm ↦ ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hm
    have hπ : fiberPartition c ∈ loPartitions G := by
      rw [mem_loPartitions, ← isLocallyOptimal_fiberPartition_iff]; exact mem_loSet.mp hc
    rw [id, ← card_fiberPartition_parts c]
    exact Finset.le_sup (f := fun p ↦ p.parts.card) hπ

/-- The leading coefficient of `loPoly G` equals the number of locally-optimal partitions of `G`
having the maximum number of parts (`thm:properties` (b)). -/
theorem loPoly_leadingCoeff_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (loPoly G).leadingCoeff =
      (((loPartitions G).filter fun π ↦ π.parts.card = (loPoly G).natDegree).card : ℤ) := by
  rw [Polynomial.leadingCoeff]
  refine loPoly_coeff_eq_card_filter G fun π hπ ↦ ?_
  rw [loPoly_natDegree_eq_sup_parts G]
  exact Finset.le_sup (f := fun p ↦ p.parts.card) hπ

end Properties

section MinimalBoundAndRealization

private lemma exists_adj_mem_notMem {V : Type*} {G : SimpleGraph V} {S : Finset V} {u z : V}
    (p : G.Walk u z) (hu : u ∈ S) (hz : z ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact absurd hu hz
  | @cons a b _ hab _ ih =>
    by_cases hb : b ∈ S
    · exact ih hb hz
    · exact ⟨a, hu, b, hb, hab⟩

/-- In a connected graph on at least `3` vertices, every color class of a locally-optimal
coloring has size at least `3` (`thm:minimal`). -/
theorem card_colorClass_ge_three {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {c : V → α} (hc : IsLocallyOptimal G c) (v : V) :
    3 ≤ (Finset.univ.filter fun w ↦ c w = c v).card := by
  classical
  set S : Finset V := Finset.univ.filter fun w ↦ c w = c v
  have hvS : v ∈ S := by simp [S]
  by_contra hlt; push Not at hlt
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
  have hcases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨u, huS⟩ := Finset.card_eq_one.mp h1
    have huv : S = {v} := by
      have : v ∈ ({u} : Finset V) := huS ▸ hvS
      rw [mem_singleton] at this; rw [huS, this]
    have hcc_pos := ((isLocallyOptimal_iff G c).mp hc v).1
    rw [colorCount_def] at hcc_pos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcc_pos
    simp only [mem_filter, mem_neighborFinset] at hw
    have hwS : w ∈ S := by simp [S, hw.2]
    rw [huv, mem_singleton] at hwS; exact hw.1.ne hwS.symm
  · obtain ⟨z, hzS⟩ : ∃ z : V, z ∉ S := by
      by_contra h; push Not at h
      have hle : Fintype.card V ≤ S.card := by
        rw [← Finset.card_univ]; exact Finset.card_le_card fun z _ ↦ h z
      omega
    obtain ⟨p⟩ := hconn v z
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_adj_mem_notMem p hvS hzS
    have hcx : c x = c v := (mem_filter.mp hxS).2
    have hcy : c y ≠ c x := fun hEq ↦ hyS (by simp [S, hEq, hcx])
    have hcc_le : colorCount G c x (c x) ≤ 1 := by
      rw [colorCount_def]
      have hsub : ((G.neighborFinset x).filter fun w ↦ c w = c x) ⊆ S.erase x := fun w hw ↦ by
        simp only [mem_filter, mem_neighborFinset] at hw
        exact mem_erase.mpr ⟨hw.1.ne.symm, mem_filter.mpr ⟨mem_univ w, hw.2.trans hcx⟩⟩
      exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_erase_of_mem hxS, h2])
    have hcy_ge : 1 ≤ colorCount G c x (c y) := by
      rw [colorCount_def]
      exact Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, rfl⟩⟩
    have hlt' := (isLocallyOptimal_iff G c |>.mp hc x).2 (c y) hcy
    omega

/-- If `G` is connected on `n ≥ 3` vertices, then `(loPoly G).natDegree ≤ n / 3` (`thm:minimal`).
-/
theorem loPoly_natDegree_le_div_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    (loPoly G).natDegree ≤ Fintype.card V / 3 := by
  rw [loPoly_natDegree_eq_max_colors G]
  refine Finset.sup_le fun m hm ↦ ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hm
  have hc_lo : IsLocallyOptimal G c := mem_loSet.mp hc
  rw [id, Nat.le_div_iff_mul_le (by omega)]
  have hsum : Fintype.card V =
      ∑ γ ∈ Finset.univ.image c, (Finset.univ.filter fun w : V ↦ c w = γ).card := by
    calc
      Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ = ∑ γ ∈ Finset.univ.image c, (Finset.univ.filter fun w : V ↦ c w = γ).card :=
        Finset.card_eq_sum_card_fiberwise fun w _ ↦ mem_coe.mpr (mem_image_of_mem c (mem_univ w))
  have hbound : (Finset.univ.image c).card * 3 ≤
      ∑ γ ∈ Finset.univ.image c, (Finset.univ.filter fun w : V ↦ c w = γ).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    obtain ⟨v, -, rfl⟩ := mem_image.mp hγ
    exact card_colorClass_ge_three hconn hcard hc_lo v
  omega

/-- The edge-minimal connected graph on `3d` vertices (`Fin d × Fin 3`) whose LO-polynomial has
degree `d` (`fig:minimal`). Spine vertices `(i, 0)` form a path for `0 ≤ i < d`, and each
spine vertex `(i, 0)` is adjacent to two leaves `(i, 1)` and `(i, 2)`. -/
def minimalGraph (d : ℕ) : SimpleGraph (Fin d × Fin 3) where
  Adj x y :=
    (x.2 = 0 ∧ y.2 = 0 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)) ∨
    (x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 ≠ 0) ∨ (y.2 = 0 ∧ x.2 ≠ 0)))
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨hx, hy, h1 | h1⟩ | ⟨h1, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact Or.inl ⟨hy, hx, Or.inr h1⟩
    · exact Or.inl ⟨hy, hx, Or.inl h1⟩
    · exact Or.inr ⟨h1.symm, Or.inr ⟨hx, hy⟩⟩
    · exact Or.inr ⟨h1.symm, Or.inl ⟨hy, hx⟩⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, _, h1 | h1⟩ | ⟨_, ⟨hx, hx'⟩ | ⟨hx, hx'⟩⟩ <;> omega⟩

/-- Adjacency characterization for `minimalGraph`. -/
@[simp]
lemma minimalGraph_adj (d : ℕ) (x y : Fin d × Fin 3) :
    (minimalGraph d).Adj x y ↔
      (x.2 = 0 ∧ y.2 = 0 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)) ∨
      (x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 ≠ 0) ∨ (y.2 = 0 ∧ x.2 ≠ 0))) := by
  unfold minimalGraph; rfl

instance instDecidableRelMinimalGraphAdj (d : ℕ) :
    DecidableRel (minimalGraph d).Adj :=
  fun x y ↦ decidable_of_iff _ (minimalGraph_adj d x y).symm

/-- For `d ≥ 1`, `minimalGraph d` is connected. -/
theorem minimalGraph_connected {d : ℕ} (hd : 1 ≤ d) :
    (minimalGraph d).Connected := by
  refine connected_iff_exists_forall_reachable _ |>.mpr ⟨(⟨0, hd⟩, 0), ?_⟩
  have hspine : ∀ (n : ℕ) (hn : n < d),
      (minimalGraph d).Reachable (⟨0, hd⟩, 0) (⟨n, hn⟩, 0) := fun n ↦ by
    induction n with
    | zero => intro _; exact Reachable.rfl
    | succ n ih =>
      intro hn
      have hadj : (minimalGraph d).Adj (⟨n, by omega⟩, 0) (⟨n + 1, hn⟩, 0) := by
        rw [minimalGraph_adj]; exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
      exact (ih (by omega)).trans hadj.reachable
  rintro ⟨⟨i, hi⟩, j⟩
  by_cases hj : j = 0
  · subst hj; exact hspine i hi
  · have hadj : (minimalGraph d).Adj (⟨i, hi⟩, 0) (⟨i, hi⟩, j) := by
      rw [minimalGraph_adj]; exact Or.inr ⟨rfl, Or.inl ⟨rfl, hj⟩⟩
    exact (hspine i hi).trans hadj.reachable

private lemma minimalGraph_prod_isLocallyOptimal (d : ℕ) :
    IsLocallyOptimal (minimalGraph d) (Prod.fst : Fin d × Fin 3 → Fin d) := by
  rw [isLocallyOptimal_iff]
  rintro ⟨i, j⟩
  by_cases hj : j = 0
  · subst hj
    have hself : 2 ≤ colorCount (minimalGraph d) Prod.fst (i, 0) i := by
      rw [colorCount_def]
      have hsub : ({(i, 1), (i, 2)} : Finset (Fin d × Fin 3)) ⊆
          ((minimalGraph d).neighborFinset (i, 0)).filter fun w ↦ w.1 = i := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [minimalGraph_adj, mem_neighborFinset]
      have hpair : ({(i, 1), (i, 2)} : Finset (Fin d × Fin 3)).card = 2 :=
        Finset.card_pair fun h ↦ by have := congrArg Prod.snd h; norm_num at this
      exact hpair.symm.le.trans (Finset.card_le_card hsub)
    have hpos : 0 < colorCount (minimalGraph d) Prod.fst (i, 0) ((i, 0).1) := by
      change 0 < colorCount (minimalGraph d) Prod.fst (i, 0) i; omega
    refine ⟨hpos, fun γ hγ ↦ ?_⟩
    have hother : colorCount (minimalGraph d) Prod.fst (i, 0) γ ≤ 1 := by
      rw [colorCount_def]
      have hsub : (((minimalGraph d).neighborFinset (i, 0)).filter fun w ↦ w.1 = γ) ⊆
          {(γ, 0)} := by
        intro w hw
        simp only [mem_filter, mem_neighborFinset, minimalGraph_adj] at hw
        rcases hw.1 with ⟨_, hw2, _⟩ | ⟨hiw, _⟩
        · exact mem_singleton.mpr (Prod.ext hw.2 hw2)
        · exact absurd (hw.2.symm.trans hiw.symm) hγ
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    change colorCount (minimalGraph d) Prod.fst (i, 0) γ <
      colorCount (minimalGraph d) Prod.fst (i, 0) i
    omega
  · have hleaf : ((minimalGraph d).neighborFinset (i, j)).filter (fun w ↦ w.1 = i) =
        {(i, 0)} := by
      ext w
      simp only [mem_filter, mem_neighborFinset, minimalGraph_adj, mem_singleton]
      constructor
      · rintro ⟨h1 | h2, _⟩
        · exact absurd h1.1 hj
        · rcases h2.2 with ⟨h0, _⟩ | ⟨hw0, _⟩
          · exact absurd h0 hj
          · exact Prod.ext h2.1.symm hw0
      · rintro rfl; exact ⟨Or.inr ⟨rfl, Or.inr ⟨rfl, hj⟩⟩, rfl⟩
    have hpos : 0 < colorCount (minimalGraph d) Prod.fst (i, j) ((i, j).1) := by
      rw [colorCount_def]
      change 0 < (((minimalGraph d).neighborFinset (i, j)).filter fun w ↦ w.1 = i).card
      rw [hleaf, Finset.card_singleton]; omega
    refine ⟨hpos, fun γ hγ ↦ ?_⟩
    have hzero : colorCount (minimalGraph d) Prod.fst (i, j) γ = 0 := by
      rw [colorCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [mem_filter, mem_neighborFinset, minimalGraph_adj] at hw
      rcases hw.1 with h1 | h2
      · exact hj h1.1
      · exact hγ (hw.2.symm.trans h2.1.symm)
    rw [hzero]; exact hpos

/-- For `d ≥ 1`, `(loPoly (minimalGraph d)).natDegree = d`, realizing the `⌊n / 3⌋` upper bound.
-/
theorem loPoly_minimalGraph_natDegree {d : ℕ} (hd : 1 ≤ d) :
    (loPoly (minimalGraph d)).natDegree = d := by
  have hconn := minimalGraph_connected hd
  have hcard3 : 3 ≤ Fintype.card (Fin d × Fin 3) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  have hle : (loPoly (minimalGraph d)).natDegree ≤ d := by
    have h := loPoly_natDegree_le_div_three hconn hcard3
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans_eq (Nat.mul_div_cancel d (by omega))
  have hge : d ≤ (loPoly (minimalGraph d)).natDegree := by
    let emb : Fin d ↪ Fin (Fintype.card (Fin d × Fin 3)) :=
      Fin.castLEEmb (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    have hmem : (emb ∘ Prod.fst) ∈ loSet (minimalGraph d) (Fintype.card (Fin d × Fin 3)) :=
      mem_loSet.mpr (isLocallyOptimal_postcomp_inj emb.injective
        (minimalGraph_prod_isLocallyOptimal d))
    have himg : (Finset.univ.image (emb ∘ Prod.fst : Fin d × Fin 3 → _)).card = d := by
      have himg_eq :
          Finset.univ.image (emb ∘ Prod.fst : Fin d × Fin 3 → _) = Finset.univ.image emb := by
        ext γ; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩, fun ⟨i, hi⟩ ↦ ⟨(i, 0), hi⟩⟩
      rw [himg_eq, Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
        Fintype.card_fin]
    rw [loPoly_natDegree_eq_max_colors]
    calc
      d = (Finset.univ.image (emb ∘ Prod.fst : Fin d × Fin 3 → _)).card := himg.symm
      _ ≤ ((loSet (minimalGraph d) (Fintype.card (Fin d × Fin 3))).image
            fun c ↦ (Finset.univ.image c).card).sup id :=
        Finset.le_sup (f := id) (mem_image_of_mem _ hmem)
  omega

end MinimalBoundAndRealization

end

end Papers.arxiv_2603_18289
