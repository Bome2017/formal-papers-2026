module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Ulyanov, "Graph Puzzles II.1:
   Counterexamples to Jain's Second Unit Vector Flows Conjecture", arXiv:2603.23328 (v1),
   https://arxiv.org/abs/2603.23328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2603_23328.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Icosidodecahedron, Petersen Graph Quotient, and Nowhere-Zero 5-Flow

This module formalizes Section 2 (*Icosidodecahedron, Petersen graph and $nz5$-flow*) of Nikolay
Ulyanov, *Graph Puzzles II.1: Counterexamples to Jain's Second Unit Vector Flows Conjecture*
(`arXiv:2603.23328` / `arXiv:2603.23328v1`), under standard Lean axioms.

## Main declarations

- **Icosidodecahedron coordinates and cardinality**:
  - `Papers.arxiv_2603_23328.zPhiHalfEval`, `Papers.arxiv_2603_23328.icosRepIntCoord`,
    `Papers.arxiv_2603_23328.icosRep`, `Papers.arxiv_2603_23328.icosPointIntCoord`,
    `Papers.arxiv_2603_23328.icosPoint`, and `Papers.arxiv_2603_23328.icosidodecahedronSet`:
    the 15 antipodal representatives and 30 vertices of the unit icosidodecahedron
    $\mathcal{ICOS} \subseteq S^2$, proved equal to all even coordinate permutations of
    $(0, 0, \pm 1)$ and $(\pm (\varphi - 1) / 2, \pm 1 / 2, \pm \varphi / 2)$
    (`icosidodecahedronSet_eq_evenPerm`), with injectivity `icosPoint_injective` and cardinality
    `ncard_icosidodecahedronSet`.
  - `Papers.arxiv_2603_23328.icosExampleTriple1` and
    `Papers.arxiv_2603_23328.icosExampleTriple2`: verification of the two explicit zero-sum
    triples displayed in Section 2.
- **Classification of all 20 great-circle triples and Petersen graph quotient**:
  - `Papers.arxiv_2603_23328.icosUnorderedTriples`,
    `Papers.arxiv_2603_23328.mem_icosUnorderedTriples_iff`,
    `Papers.arxiv_2603_23328.card_icosUnorderedTriples`,
    `Papers.arxiv_2603_23328.card_icosUnorderedTriples_containing`,
    `Papers.arxiv_2603_23328.icosSphereTriples_ncard`, and
    `Papers.arxiv_2603_23328.icosSphereTriples_containing_ncard`: complete classification of all
    20 unordered equidistant great-circle triples in $\mathcal{ICOS}$ and proof that each of the 30
    points belongs to exactly 2 triples.
  - `Papers.arxiv_2603_23328.icosTripleGraph` and
    `Papers.arxiv_2603_23328.icosQuotientGraphIsoPetersen`: the 10-vertex antipodal triple-pair
    incidence graph and its explicit graph isomorphism with `SimpleGraph.petersenGraph`.
- **Non-existence of nowhere-zero $4$-flows and explicit nowhere-zero $5$-flows**:
  - `Papers.arxiv_2603_23328.not_exists_intFourFlow_petersenGraph` and
    `Papers.arxiv_2603_23328.not_exists_isSphereNowhereZeroKFlowOn_icosidodecahedronSet_four`:
    non-existence of a nowhere-zero $4$-flow on the Petersen graph and on $\mathcal{ICOS}$.
  - `Papers.arxiv_2603_23328.exists_intFiveFlow_petersenGraph` and
    `Papers.arxiv_2603_23328.exists_isSphereNowhereZeroKFlowOn_icosidodecahedronSet_five`:
    explicit nowhere-zero $5$-flows on `SimpleGraph.petersenGraph` and on $\mathcal{ICOS}$.

## Source correspondence

- Section 2 (*Icosidodecahedron, Petersen graph and $nz5$-flow*, `gp2-1.tex` lines 171--202):
  `icosRep`, `icosPoint`, `icosidodecahedronSet`, `icosidodecahedronSet_eq_evenPerm`,
  `ncard_icosidodecahedronSet`, `icosExampleTriple1`, `icosExampleTriple2`, `icosUnorderedTriples`,
  `mem_icosUnorderedTriples_iff`, `card_icosUnorderedTriples`,
  `card_icosUnorderedTriples_containing`, `icosSphereTriples_ncard`,
  `icosSphereTriples_containing_ncard`, `icosTripleGraph`, `icosQuotientGraphIsoPetersen`,
  `not_exists_intFourFlow_petersenGraph`,
  `not_exists_isSphereNowhereZeroKFlowOn_icosidodecahedronSet_four`,
  `exists_intFiveFlow_petersenGraph`,
  `exists_isSphereNowhereZeroKFlowOn_icosidodecahedronSet_five`.

## Formalization Notes

None in Section 2.
-/

public section

open scoped RealInnerProductSpace Graph Sym2

namespace Papers.arxiv_2603_23328

/-! ### 1. Icosidodecahedron Coordinates and Exact Half-Integer $\mathbb{Z}[\varphi]$ -/

/-- Exact half-integer golden-ratio linear combination $(a + b \varphi) / 2 \in \mathbb{R}$ for
$(a, b) \in \mathbb{Z} \times \mathbb{Z}$. -/
noncomputable def zPhiHalfEval (c : ℤ × ℤ) : ℝ :=
  ((c.1 : ℝ) + (c.2 : ℝ) * Real.goldenRatio) / 2

private lemma zPhiHalfEval_zero : zPhiHalfEval (0, 0) = 0 := by simp [zPhiHalfEval]

private lemma zPhiHalfEval_neg (c : ℤ × ℤ) : zPhiHalfEval (-c) = -zPhiHalfEval c := by
  simp only [zPhiHalfEval, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

private lemma zPhiHalfEval_add (c₁ c₂ : ℤ × ℤ) :
    zPhiHalfEval (c₁ + c₂) = zPhiHalfEval c₁ + zPhiHalfEval c₂ := by
  simp only [zPhiHalfEval, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

private lemma zPhiHalfEval_eq_zero_iff {c : ℤ × ℤ} : zPhiHalfEval c = 0 ↔ c = (0, 0) := by
  rcases c with ⟨a, b⟩
  constructor
  · intro h
    simp only [zPhiHalfEval] at h
    have hlin : (a : ℝ) + (b : ℝ) * Real.goldenRatio = 0 := by linarith
    by_cases hb : b = 0
    · subst hb
      have ha0 : (a : ℝ) = 0 := by simpa using hlin
      exact Prod.ext (Int.cast_eq_zero.mp ha0) rfl
    · exfalso
      have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have hrat : ((-(a : ℚ) / (b : ℚ) : ℚ) : ℝ) = Real.goldenRatio := by
        push_cast; rw [div_eq_iff hbR]; linarith
      exact Real.goldenRatio_irrational ⟨-(a : ℚ) / (b : ℚ), hrat⟩
  · intro h; rw [h]; exact zPhiHalfEval_zero

private lemma zPhiHalfEval_injective : Function.Injective zPhiHalfEval := by
  intro c₁ c₂ h
  rcases c₁ with ⟨a₁, b₁⟩
  rcases c₂ with ⟨a₂, b₂⟩
  have hsub : zPhiHalfEval ((a₁ - a₂, b₁ - b₂)) = 0 := by
    have h1 : zPhiHalfEval ((a₁ - a₂, b₁ - b₂)) =
        zPhiHalfEval (a₁, b₁) - zPhiHalfEval (a₂, b₂) := by
      simp only [zPhiHalfEval, Int.cast_sub]; ring
    rw [h1, h, sub_self]
  have heq := zPhiHalfEval_eq_zero_iff.mp hsub
  injection heq with ha hb
  exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)

/-- Integer pairs `(a, b)` encoding `(a + b φ) / 2` for the 15 canonical antipodal representatives
of the unit icosidodecahedron:
- `0..2`: $(-1, 0, 0)$, $(0, -1, 0)$, $(0, 0, -1)$;
- `3..6`: $((1 - \varphi)/2, \pm 1/2, \pm \varphi/2)$;
- `7..10`: $(\pm 1/2, \pm \varphi/2, (1 - \varphi)/2)$;
- `11..14`: $(\pm \varphi/2, (1 - \varphi)/2, \pm 1/2)$. -/
def icosRepIntCoord : Fin 15 → Fin 3 → ℤ × ℤ
  | 0 => ![(-2, 0), (0, 0), (0, 0)]
  | 1 => ![(0, 0), (-2, 0), (0, 0)]
  | 2 => ![(0, 0), (0, 0), (-2, 0)]
  | 3 => ![(1, -1), (-1, 0), (0, -1)]
  | 4 => ![(1, -1), (-1, 0), (0, 1)]
  | 5 => ![(1, -1), (1, 0), (0, -1)]
  | 6 => ![(1, -1), (1, 0), (0, 1)]
  | 7 => ![(-1, 0), (0, -1), (1, -1)]
  | 8 => ![(-1, 0), (0, 1), (1, -1)]
  | 9 => ![(1, 0), (0, -1), (1, -1)]
  | 10 => ![(1, 0), (0, 1), (1, -1)]
  | 11 => ![(0, -1), (1, -1), (-1, 0)]
  | 12 => ![(0, 1), (1, -1), (-1, 0)]
  | 13 => ![(0, -1), (1, -1), (1, 0)]
  | 14 => ![(0, 1), (1, -1), (1, 0)]

private lemma icosRep_sq_sum_eq_one (i : Fin 15) :
    zPhiHalfEval (icosRepIntCoord i 0) ^ 2 + zPhiHalfEval (icosRepIntCoord i 1) ^ 2 +
      zPhiHalfEval (icosRepIntCoord i 2) ^ 2 = 1 := by
  have hphi : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  fin_cases i <;> simp only [icosRepIntCoord, zPhiHalfEval, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    push_cast <;> linarith [hphi]

/-- The 15 canonical antipodal representative vertices on `Sphere2` of the unit
icosidodecahedron. -/
noncomputable def icosRep (i : Fin 15) : Sphere2 :=
  mkSphere2 (zPhiHalfEval (icosRepIntCoord i 0)) (zPhiHalfEval (icosRepIntCoord i 1))
    (zPhiHalfEval (icosRepIntCoord i 2)) (icosRep_sq_sum_eq_one i)

/-- Signed integer-pair coordinate table for all 30 vertices `(i, b) : Fin 15 × Bool`, where
`false` denotes `icosRep i` and `true` denotes `-icosRep i`. -/
def icosPointIntCoord (p : Fin 15 × Bool) (d : Fin 3) : ℤ × ℤ :=
  if p.2 then -icosRepIntCoord p.1 d else icosRepIntCoord p.1 d

/-- Full 30-element parametrization of the vertices of the unit icosidodecahedron on `Sphere2`,
mapping `(i, false) ↦ icosRep i` and `(i, true) ↦ -icosRep i`. -/
noncomputable def icosPoint (p : Fin 15 × Bool) : Sphere2 :=
  if p.2 then -icosRep p.1 else icosRep p.1

@[simp]
theorem icosPoint_false (i : Fin 15) : icosPoint (i, false) = icosRep i := by
  rfl

@[simp]
theorem icosPoint_true (i : Fin 15) : icosPoint (i, true) = -icosRep i := by
  rfl

@[simp]
theorem icosPoint_not (p : Fin 15 × Bool) : icosPoint (p.1, !p.2) = -icosPoint p := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [icosPoint]

private lemma icosPoint_ofLp_eq_zPhiHalfEval (p : Fin 15 × Bool) (d : Fin 3) :
    (icosPoint p : EuclideanSpace ℝ (Fin 3)).ofLp d = zPhiHalfEval (icosPointIntCoord p d) := by
  rcases p with ⟨i, b⟩
  cases b <;> fin_cases d <;> simp [icosPoint, icosRep, icosPointIntCoord, zPhiHalfEval_neg]

private lemma icosPoint_eq_iff_intCoord (p₁ p₂ : Fin 15 × Bool) :
    icosPoint p₁ = icosPoint p₂ ↔ ∀ d : Fin 3, icosPointIntCoord p₁ d = icosPointIntCoord p₂ d := by
  refine ⟨fun h d ↦ zPhiHalfEval_injective ?_, fun h ↦ Subtype.ext ?_⟩
  · rw [← icosPoint_ofLp_eq_zPhiHalfEval, ← icosPoint_ofLp_eq_zPhiHalfEval, h]
  · ext d; rw [icosPoint_ofLp_eq_zPhiHalfEval, icosPoint_ofLp_eq_zPhiHalfEval, h d]

/-- All 30 signed icosidodecahedron points `icosPoint : Fin 15 × Bool → Sphere2` are pairwise
distinct. -/
theorem icosPoint_injective : Function.Injective icosPoint := by
  intro p₁ p₂ h
  rw [icosPoint_eq_iff_intCoord] at h
  rcases p₁ with ⟨i₁, b₁⟩
  fin_cases i₁ <;> cases b₁ <;> revert p₂ h <;> decide

/-- The 30-point vertex set $\mathcal{ICOS} \subseteq S^2$ of the unit icosidodecahedron. -/
noncomputable def icosidodecahedronSet : Set Sphere2 := Set.range icosPoint

theorem icosidodecahedronSet_def : icosidodecahedronSet = Set.range icosPoint := by
  rfl

/-- Antipodal closure of `icosidodecahedronSet`. -/
theorem neg_mem_icosidodecahedronSet {x : Sphere2} (hx : x ∈ icosidodecahedronSet) :
    -x ∈ icosidodecahedronSet := by
  rcases hx with ⟨⟨i, b⟩, rfl⟩
  exact ⟨(i, !b), icosPoint_not (i, b)⟩

/-- The unit icosidodecahedron $\mathcal{ICOS}$ has cardinality `30`. -/
theorem ncard_icosidodecahedronSet : icosidodecahedronSet.ncard = 30 := by
  rw [icosidodecahedronSet, Set.ncard_range_of_injective icosPoint_injective,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

private def evenPermFin3 : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 2

private lemma sign_eq_one_iff_exists_evenPermFin3 (σ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign σ = 1 ↔ ∃ k : Fin 3, σ = evenPermFin3 k := by
  revert σ; decide

private def evenPermGenIntCoord : (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool × Bool) → Fin 3 → ℤ × ℤ
  | .inl (k, s) =>
    let base : Fin 3 → ℤ × ℤ := ![(0, 0), (0, 0), if s then (-2, 0) else (2, 0)]
    fun d ↦ base ((evenPermFin3 k).symm d)
  | .inr (k, s₁, s₂, s₃) =>
    let base : Fin 3 → ℤ × ℤ :=
      ![if s₁ then (1, -1) else (-1, 1),
        if s₂ then (-1, 0) else (1, 0),
        if s₃ then (0, -1) else (0, 1)]
    fun d ↦ base ((evenPermFin3 k).symm d)

private lemma icosPointIntCoord_range_eq_evenPermGen :
    (∀ p : Fin 15 × Bool, ∃ g, ∀ d : Fin 3, icosPointIntCoord p d = evenPermGenIntCoord g d) ∧
      (∀ g, ∃ p : Fin 15 × Bool, ∀ d : Fin 3, evenPermGenIntCoord g d = icosPointIntCoord p d) := by
  constructor
  · rintro ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  · rintro (⟨k, s⟩ | ⟨k, s₁, s₂, s₃⟩)
    · fin_cases k <;> cases s <;> decide
    · fin_cases k <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> decide

private lemma zPhiHalfEval_evenPermGen_inl (k : Fin 3) (s : Bool) (d : Fin 3) :
    zPhiHalfEval (evenPermGenIntCoord (.inl (k, s)) (evenPermFin3 k d)) =
      (![0, 0, if s then (-1 : ℝ) else 1] : Fin 3 → ℝ) d := by
  simp only [evenPermGenIntCoord, Equiv.symm_apply_apply]
  fin_cases d <;> cases s <;> simp [zPhiHalfEval]

private lemma zPhiHalfEval_evenPermGen_inr (k : Fin 3) (s₁ s₂ s₃ : Bool) (d : Fin 3) :
    zPhiHalfEval (evenPermGenIntCoord (.inr (k, s₁, s₂, s₃)) (evenPermFin3 k d)) =
      (![(if s₁ then -1 else 1) * ((Real.goldenRatio - 1) / 2),
        (if s₂ then -1 else 1) * (1 / 2),
        (if s₃ then -1 else 1) * (Real.goldenRatio / 2)] : Fin 3 → ℝ) d := by
  simp only [evenPermGenIntCoord, Equiv.symm_apply_apply]
  fin_cases d <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> simp [zPhiHalfEval] <;> ring

/-- `icosidodecahedronSet` coincides with the set of all even coordinate permutations
(`Equiv.Perm.sign σ = 1`) of $(0, 0, \pm 1)$ and
$(\pm (\varphi - 1) / 2, \pm 1 / 2, \pm \varphi / 2)$ on `Sphere2`. -/
theorem icosidodecahedronSet_eq_evenPerm :
    icosidodecahedronSet =
      {x : Sphere2 | ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 ∧
        ((∃ s : Bool, (fun d ↦ (x : EuclideanSpace ℝ (Fin 3)).ofLp (σ d)) =
            ![0, 0, if s then -1 else 1]) ∨
          (∃ s₁ s₂ s₃ : Bool, (fun d ↦ (x : EuclideanSpace ℝ (Fin 3)).ofLp (σ d)) =
            ![(if s₁ then -1 else 1) * ((Real.goldenRatio - 1) / 2),
              (if s₂ then -1 else 1) * (1 / 2),
              (if s₃ then -1 else 1) * (Real.goldenRatio / 2)]))} := by
  ext x
  simp only [icosidodecahedronSet, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨g, hg⟩ := icosPointIntCoord_range_eq_evenPermGen.1 p
    rcases g with ⟨k, s⟩ | ⟨k, s₁, s₂, s₃⟩
    · refine ⟨evenPermFin3 k, (sign_eq_one_iff_exists_evenPermFin3 _).mpr ⟨k, rfl⟩,
        Or.inl ⟨s, funext fun d ↦ ?_⟩⟩
      rw [icosPoint_ofLp_eq_zPhiHalfEval, hg, zPhiHalfEval_evenPermGen_inl]
    · refine ⟨evenPermFin3 k, (sign_eq_one_iff_exists_evenPermFin3 _).mpr ⟨k, rfl⟩,
        Or.inr ⟨s₁, s₂, s₃, funext fun d ↦ ?_⟩⟩
      rw [icosPoint_ofLp_eq_zPhiHalfEval, hg, zPhiHalfEval_evenPermGen_inr]
  · rintro ⟨σ, hsign, ⟨s, hs⟩ | ⟨s₁, s₂, s₃, hs⟩⟩
    · obtain ⟨k, rfl⟩ := (sign_eq_one_iff_exists_evenPermFin3 σ).mp hsign
      obtain ⟨p, hp⟩ := icosPointIntCoord_range_eq_evenPermGen.2 (.inl (k, s))
      refine ⟨p, Subtype.ext ?_⟩
      ext d
      have hd := congrFun hs ((evenPermFin3 k).symm d)
      simp only [Equiv.apply_symm_apply] at hd
      rw [icosPoint_ofLp_eq_zPhiHalfEval, ← hp d, hd]
      simpa using zPhiHalfEval_evenPermGen_inl k s ((evenPermFin3 k).symm d)
    · obtain ⟨k, rfl⟩ := (sign_eq_one_iff_exists_evenPermFin3 σ).mp hsign
      obtain ⟨p, hp⟩ := icosPointIntCoord_range_eq_evenPermGen.2 (.inr (k, s₁, s₂, s₃))
      refine ⟨p, Subtype.ext ?_⟩
      ext d
      have hd := congrFun hs ((evenPermFin3 k).symm d)
      simp only [Equiv.apply_symm_apply] at hd
      rw [icosPoint_ofLp_eq_zPhiHalfEval, ← hp d, hd]
      simpa using zPhiHalfEval_evenPermGen_inr k s₁ s₂ s₃ ((evenPermFin3 k).symm d)

/-! ### 2. Classification of the 20 Great-Circle Triples and Petersen Quotient Graph -/

/-- Exact decidable predicate on index triples `(p₁, p₂, p₃)` in `Fin 15 × Bool` expressing
`icosPoint p₁ + icosPoint p₂ + icosPoint p₃ = 0`. -/
def isIcosIndexTriple (p₁ p₂ p₃ : Fin 15 × Bool) : Prop :=
  ∀ d : Fin 3, icosPointIntCoord p₁ d + icosPointIntCoord p₂ d + icosPointIntCoord p₃ d = (0, 0)

/-- Decidability of `isIcosIndexTriple`. -/
instance instDecidableIsIcosIndexTriple (p₁ p₂ p₃ : Fin 15 × Bool) :
    Decidable (isIcosIndexTriple p₁ p₂ p₃) :=
  inferInstanceAs (Decidable (∀ d : Fin 3,
    icosPointIntCoord p₁ d + icosPointIntCoord p₂ d + icosPointIntCoord p₃ d = (0, 0)))

private lemma isEquidistantGreatCircleTriple_icosPoint_iff (p₁ p₂ p₃ : Fin 15 × Bool) :
    IsEquidistantGreatCircleTriple (icosPoint p₁) (icosPoint p₂) (icosPoint p₃) ↔
      isIcosIndexTriple p₁ p₂ p₃ := by
  rw [isEquidistantGreatCircleTriple_iff_sum_eq_zero]
  constructor
  · intro h d
    have hd : ((icosPoint p₁ : EuclideanSpace ℝ (Fin 3)) +
        (icosPoint p₂ : EuclideanSpace ℝ (Fin 3)) +
        (icosPoint p₃ : EuclideanSpace ℝ (Fin 3))).ofLp d = 0 := by rw [h]; rfl
    simp only [PiLp.add_apply, icosPoint_ofLp_eq_zPhiHalfEval, ← zPhiHalfEval_add] at hd
    exact zPhiHalfEval_eq_zero_iff.mp hd
  · intro h
    ext d
    simp only [PiLp.add_apply, PiLp.zero_apply, icosPoint_ofLp_eq_zPhiHalfEval, ← zPhiHalfEval_add,
      h d, zPhiHalfEval_zero]

/-- Verification of the first displayed example triple in $\mathcal{ICOS}$:
$(0, 0, 1)$, $(\varphi / 2, (\varphi - 1) / 2, -1 / 2)$, and
$(-\varphi / 2, -(\varphi - 1) / 2, -1 / 2)$ belong to `icosidodecahedronSet` and form an
equidistant great-circle triple. -/
theorem icosExampleTriple1 :
    let a := icosPoint (2, true)
    let b := icosPoint (13, true)
    let c := icosPoint (11, false)
    (a : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 1] ∧
      (b : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2
        ![Real.goldenRatio / 2, (Real.goldenRatio - 1) / 2, -1 / 2] ∧
      (c : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2
        ![-Real.goldenRatio / 2, -(Real.goldenRatio - 1) / 2, -1 / 2] ∧
      a ∈ icosidodecahedronSet ∧ b ∈ icosidodecahedronSet ∧ c ∈ icosidodecahedronSet ∧
      IsEquidistantGreatCircleTriple a b c := by
  refine ⟨?_, ?_, ?_, ⟨(2, true), rfl⟩, ⟨(13, true), rfl⟩, ⟨(11, false), rfl⟩, ?_⟩
  · ext d; rw [icosPoint_ofLp_eq_zPhiHalfEval]
    fin_cases d <;> simp [icosPointIntCoord, icosRepIntCoord, zPhiHalfEval]
  · ext d; rw [icosPoint_ofLp_eq_zPhiHalfEval]
    fin_cases d <;> (dsimp [icosPointIntCoord, icosRepIntCoord, zPhiHalfEval]; push_cast; ring)
  · ext d; rw [icosPoint_ofLp_eq_zPhiHalfEval]
    fin_cases d <;> (dsimp [icosPointIntCoord, icosRepIntCoord, zPhiHalfEval]; push_cast; ring)
  · exact (isEquidistantGreatCircleTriple_icosPoint_iff _ _ _).mpr (by decide)

/-- Verification of the second displayed example triple in $\mathcal{ICOS}$:
$(\varphi / 2, (\varphi - 1) / 2, 1 / 2)$, $(-(\varphi - 1) / 2, 1 / 2, -\varphi / 2)$, and
$(-1 / 2, -\varphi / 2, (\varphi - 1) / 2)$ belong to `icosidodecahedronSet` and form an
equidistant great-circle triple. -/
theorem icosExampleTriple2 :
    let a := icosPoint (11, true)
    let b := icosPoint (5, false)
    let c := icosPoint (10, true)
    (a : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2
        ![Real.goldenRatio / 2, (Real.goldenRatio - 1) / 2, 1 / 2] ∧
      (b : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2
        ![-(Real.goldenRatio - 1) / 2, 1 / 2, -Real.goldenRatio / 2] ∧
      (c : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2
        ![-1 / 2, -Real.goldenRatio / 2, (Real.goldenRatio - 1) / 2] ∧
      a ∈ icosidodecahedronSet ∧ b ∈ icosidodecahedronSet ∧ c ∈ icosidodecahedronSet ∧
      IsEquidistantGreatCircleTriple a b c := by
  refine ⟨?_, ?_, ?_, ⟨(11, true), rfl⟩, ⟨(5, false), rfl⟩, ⟨(10, true), rfl⟩, ?_⟩
  · ext d; rw [icosPoint_ofLp_eq_zPhiHalfEval]
    fin_cases d <;> (dsimp [icosPointIntCoord, icosRepIntCoord, zPhiHalfEval]; push_cast; ring)
  · ext d; rw [icosPoint_ofLp_eq_zPhiHalfEval]
    fin_cases d <;> (dsimp [icosPointIntCoord, icosRepIntCoord, zPhiHalfEval]; push_cast; ring)
  · ext d; rw [icosPoint_ofLp_eq_zPhiHalfEval]
    fin_cases d <;> (dsimp [icosPointIntCoord, icosRepIntCoord, zPhiHalfEval]; push_cast; ring)
  · exact (isEquidistantGreatCircleTriple_icosPoint_iff _ _ _).mpr (by decide)

/-- The 10 oriented signed base triples of `(Fin 15 × Bool)`-indices in $\mathcal{ICOS}$; each
base triple `m` and its antipode `(r, !b)` yield one of the 10 antipodal pairs of great-circle
triples, and every representative `i : Fin 15` occurs once positively (`false`) and once negatively
(`true`) across `m : Fin 10`. -/
def icosOrientedBaseTriple : Fin 10 → (Fin 15 × Bool) × (Fin 15 × Bool) × (Fin 15 × Bool)
  | 0 => ((0, false), (7, true), (9, false))
  | 1 => ((0, true), (8, false), (10, true))
  | 2 => ((1, false), (3, true), (5, false))
  | 3 => ((1, true), (4, false), (6, true))
  | 4 => ((2, false), (11, true), (13, false))
  | 5 => ((2, true), (12, false), (14, true))
  | 6 => ((3, false), (9, true), (14, false))
  | 7 => ((4, true), (8, true), (12, true))
  | 8 => ((5, true), (10, false), (11, false))
  | 9 => ((6, false), (7, false), (13, true))

/-- All 20 unordered 3-element subsets of `Fin 15 × Bool` forming equidistant great-circle triples
in $\mathcal{ICOS}$, indexed by `(m, s) : Fin 10 × Bool`. -/
def icosSignedTripleFinset (ms : Fin 10 × Bool) : Finset (Fin 15 × Bool) :=
  let t := icosOrientedBaseTriple ms.1
  if ms.2 then
    {(t.1.1, !t.1.2), (t.2.1.1, !t.2.1.2), (t.2.2.1, !t.2.2.2)}
  else
    {t.1, t.2.1, t.2.2}

/-- The `Finset` of all 20 unordered equidistant great-circle triples (as 3-element `Finset`s of
indices in `Fin 15 × Bool`) of the unit icosidodecahedron. -/
def icosUnorderedTriples : Finset (Finset (Fin 15 × Bool)) :=
  Finset.univ.image icosSignedTripleFinset

private lemma icosSignedTripleFinset_injective : Function.Injective icosSignedTripleFinset := by
  intro ms₁ ms₂ h
  rcases ms₁ with ⟨m₁, s₁⟩
  fin_cases m₁ <;> cases s₁ <;> revert ms₂ h <;> decide

private lemma icosOrientedBaseTriple_isIcosIndexTriple (m : Fin 10) :
    let t := icosOrientedBaseTriple m
    isIcosIndexTriple t.1 t.2.1 t.2.2 := by
  fin_cases m <;> decide

private lemma icosSignedTripleFinset_sound (ms : Fin 10 × Bool) :
    ∃ p₁ p₂ p₃ : Fin 15 × Bool,
      icosSignedTripleFinset ms = {p₁, p₂, p₃} ∧ isIcosIndexTriple p₁ p₂ p₃ := by
  rcases ms with ⟨m, s⟩
  cases s
  · refine ⟨(icosOrientedBaseTriple m).1, (icosOrientedBaseTriple m).2.1,
      (icosOrientedBaseTriple m).2.2, rfl, ?_⟩
    fin_cases m <;> decide
  · refine ⟨((icosOrientedBaseTriple m).1.1, !(icosOrientedBaseTriple m).1.2),
      ((icosOrientedBaseTriple m).2.1.1, !(icosOrientedBaseTriple m).2.1.2),
      ((icosOrientedBaseTriple m).2.2.1, !(icosOrientedBaseTriple m).2.2.2), rfl, ?_⟩
    fin_cases m <;> decide

private def icosTripleCompletionFalse :
    Fin 15 → Fin 15 × Bool → Option ((Fin 15 × Bool) × (Fin 10 × Bool))
  | 0, (7, true) => some ((9, false), (0, false)) | 0, (8, true) => some ((10, false), (1, true))
  | 0, (9, false) => some ((7, true), (0, false)) | 0, (10, false) => some ((8, true), (1, true))
  | 1, (3, true) => some ((5, false), (2, false)) | 1, (4, true) => some ((6, false), (3, true))
  | 1, (5, false) => some ((3, true), (2, false)) | 1, (6, false) => some ((4, true), (3, true))
  | 2, (11, true) => some ((13, false), (4, false)) | 2, (12, true) => some ((14, false), (5, true))
  | 2, (13, false) => some ((11, true), (4, false)) | 2, (14, false) => some ((12, true), (5, true))
  | 3, (1, true) => some ((5, true), (2, true)) | 3, (5, true) => some ((1, true), (2, true))
  | 3, (9, true) => some ((14, false), (6, false)) | 3, (14, false) => some ((9, true), (6, false))
  | 4, (1, true) => some ((6, true), (3, false)) | 4, (6, true) => some ((1, true), (3, false))
  | 4, (8, false) => some ((12, false), (7, true)) | 4, (12, false) => some ((8, false), (7, true))
  | 5, (1, false) => some ((3, true), (2, false)) | 5, (3, true) => some ((1, false), (2, false))
  | 5, (10, true) => some ((11, true), (8, true)) | 5, (11, true) => some ((10, true), (8, true))
  | 6, (1, false) => some ((4, true), (3, true)) | 6, (4, true) => some ((1, false), (3, true))
  | 6, (7, false) => some ((13, true), (9, false)) | 6, (13, true) => some ((7, false), (9, false))
  | 7, (0, true) => some ((9, true), (0, true)) | 7, (6, false) => some ((13, true), (9, false))
  | 7, (9, true) => some ((0, true), (0, true)) | 7, (13, true) => some ((6, false), (9, false))
  | 8, (0, true) => some ((10, true), (1, false)) | 8, (4, false) => some ((12, false), (7, true))
  | 8, (10, true) => some ((0, true), (1, false)) | 8, (12, false) => some ((4, false), (7, true))
  | 9, (0, false) => some ((7, true), (0, false)) | 9, (3, true) => some ((14, true), (6, true))
  | 9, (7, true) => some ((0, false), (0, false)) | 9, (14, true) => some ((3, true), (6, true))
  | 10, (0, false) => some ((8, true), (1, true)) | 10, (5, true) => some ((11, false), (8, false))
  | 10, (8, true) => some ((0, false), (1, true)) | 10, (11, false) => some ((5, true), (8, false))
  | 11, (2, true) => some ((13, true), (4, true)) | 11, (5, true) => some ((10, false), (8, false))
  | 11, (10, false) => some ((5, true), (8, false)) | 11, (13, true) => some ((2, true), (4, true))
  | 12, (2, true) => some ((14, true), (5, false)) | 12, (4, false) => some ((8, false), (7, true))
  | 12, (8, false) => some ((4, false), (7, true)) | 12, (14, true) => some ((2, true), (5, false))
  | 13, (2, false) => some ((11, true), (4, false)) | 13, (6, true) => some ((7, true), (9, true))
  | 13, (7, true) => some ((6, true), (9, true)) | 13, (11, true) => some ((2, false), (4, false))
  | 14, (2, false) => some ((12, true), (5, true)) | 14, (3, false) => some ((9, true), (6, false))
  | 14, (9, true) => some ((3, false), (6, false)) | 14, (12, true) => some ((2, false), (5, true))
  | _, _ => none

private lemma icosTripleCompletionFalse_spec (i₁ : Fin 15) (p₂ p₃ : Fin 15 × Bool) :
    isIcosIndexTriple (i₁, false) p₂ p₃ →
      ∃ ms : Fin 10 × Bool, icosTripleCompletionFalse i₁ p₂ = some (p₃, ms) ∧
        ({(i₁, false), p₂, p₃} : Finset (Fin 15 × Bool)) = icosSignedTripleFinset ms := by
  fin_cases i₁ <;> revert p₂ p₃ <;> decide

private lemma icosIndexTriple_mem_icosUnorderedTriples (p₁ p₂ p₃ : Fin 15 × Bool)
    (h : isIcosIndexTriple p₁ p₂ p₃) :
    ({p₁, p₂, p₃} : Finset (Fin 15 × Bool)) ∈ icosUnorderedTriples := by
  rcases p₁ with ⟨i₁, b₁⟩
  cases b₁
  · obtain ⟨ms, _, hset⟩ := icosTripleCompletionFalse_spec i₁ p₂ p₃ h
    rw [hset, icosUnorderedTriples]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ ms)
  · have hneg : isIcosIndexTriple (i₁, false) (p₂.1, !p₂.2) (p₃.1, !p₃.2) := by
      have htr : IsEquidistantGreatCircleTriple (-icosPoint (i₁, true)) (-icosPoint p₂)
          (-icosPoint p₃) :=
        ((isEquidistantGreatCircleTriple_icosPoint_iff (i₁, true) p₂ p₃).mpr h).neg
      rw [← icosPoint_not (i₁, true), ← icosPoint_not p₂, ← icosPoint_not p₃] at htr
      exact (isEquidistantGreatCircleTriple_icosPoint_iff (i₁, false) (p₂.1, !p₂.2)
        (p₃.1, !p₃.2)).mp htr
    obtain ⟨⟨m, s⟩, _, hset⟩ :=
      icosTripleCompletionFalse_spec i₁ (p₂.1, !p₂.2) (p₃.1, !p₃.2) hneg
    have hflip : ({(i₁, true), p₂, p₃} : Finset (Fin 15 × Bool)) =
        icosSignedTripleFinset (m, !s) := by
      have himg := congrArg (Finset.image (fun q : Fin 15 × Bool ↦ (q.1, !q.2))) hset
      rcases p₂ with ⟨i₂, b₂⟩; rcases p₃ with ⟨i₃, b₃⟩
      have h1 : Finset.image (fun q : Fin 15 × Bool ↦ (q.1, !q.2))
          ({(i₁, false), (i₂, !b₂), (i₃, !b₃)} : Finset (Fin 15 × Bool)) =
          {(i₁, true), (i₂, b₂), (i₃, b₃)} := by simp [Finset.image_insert]
      have h2 : Finset.image (fun q : Fin 15 × Bool ↦ (q.1, !q.2))
          (icosSignedTripleFinset (m, s)) = icosSignedTripleFinset (m, !s) := by
        fin_cases m <;> cases s <;> decide
      rwa [h1, h2] at himg
    rw [hflip, icosUnorderedTriples]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (m, !s))

/-- Exact characterization of `icosUnorderedTriples`: a subset `T` of `Fin 15 × Bool` belongs to
`icosUnorderedTriples` if and only if `T = {p₁, p₂, p₃}` for three vertices forming an equidistant
great-circle triple in `icosidodecahedronSet`. -/
theorem mem_icosUnorderedTriples_iff (T : Finset (Fin 15 × Bool)) :
    T ∈ icosUnorderedTriples ↔
      ∃ p₁ p₂ p₃ : Fin 15 × Bool, T = {p₁, p₂, p₃} ∧
        IsEquidistantGreatCircleTriple (icosPoint p₁) (icosPoint p₂) (icosPoint p₃) := by
  constructor
  · intro hT
    rcases Finset.mem_image.mp hT with ⟨ms, _, rfl⟩
    obtain ⟨p₁, p₂, p₃, hset, htr⟩ := icosSignedTripleFinset_sound ms
    exact ⟨p₁, p₂, p₃, hset, (isEquidistantGreatCircleTriple_icosPoint_iff p₁ p₂ p₃).mpr htr⟩
  · rintro ⟨p₁, p₂, p₃, rfl, htr⟩
    exact icosIndexTriple_mem_icosUnorderedTriples p₁ p₂ p₃
      ((isEquidistantGreatCircleTriple_icosPoint_iff p₁ p₂ p₃).mp htr)

/-- There are `20` unordered equidistant great-circle triples in $\mathcal{ICOS}$ in total. -/
theorem card_icosUnorderedTriples : icosUnorderedTriples.card = 20 := by
  rw [icosUnorderedTriples, Finset.card_image_of_injective _ icosSignedTripleFinset_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- Each of the 30 vertices of $\mathcal{ICOS}$ belongs to exactly `2` unordered equidistant
great-circle triples. -/
theorem card_icosUnorderedTriples_containing (p : Fin 15 × Bool) :
    (icosUnorderedTriples.filter (fun T ↦ p ∈ T)).card = 2 := by
  rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> decide

/-- Geometric set of all unordered equidistant great-circle triples `{a, b, c}` of points in
`icosidodecahedronSet` on `Sphere2`. -/
def icosSphereTriples : Set (Set Sphere2) :=
  {S : Set Sphere2 | ∃ a ∈ icosidodecahedronSet, ∃ b ∈ icosidodecahedronSet,
    ∃ c ∈ icosidodecahedronSet, IsEquidistantGreatCircleTriple a b c ∧ S = {a, b, c}}

private noncomputable def tripleFinsetToSphereSet (T : Finset (Fin 15 × Bool)) : Set Sphere2 :=
  icosPoint '' (T : Set (Fin 15 × Bool))

private lemma tripleFinsetToSphereSet_inj : Function.Injective tripleFinsetToSphereSet := by
  intro T₁ T₂ h
  exact Finset.coe_inj.mp (Set.image_injective.mpr icosPoint_injective h)

private lemma icosSphereTriples_eq_image :
    icosSphereTriples = tripleFinsetToSphereSet '' (icosUnorderedTriples : Set _) := by
  ext S
  simp only [icosSphereTriples, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
    mem_icosUnorderedTriples_iff]
  constructor
  · rintro ⟨_, ⟨p₁, rfl⟩, _, ⟨p₂, rfl⟩, _, ⟨p₃, rfl⟩, htr, rfl⟩
    refine ⟨{p₁, p₂, p₃}, ⟨p₁, p₂, p₃, rfl, htr⟩, ?_⟩
    simp [tripleFinsetToSphereSet, Set.image_insert_eq]
  · rintro ⟨T, ⟨p₁, p₂, p₃, rfl, htr⟩, rfl⟩
    refine ⟨icosPoint p₁, ⟨p₁, rfl⟩, icosPoint p₂, ⟨p₂, rfl⟩, icosPoint p₃, ⟨p₃, rfl⟩, htr, ?_⟩
    simp [tripleFinsetToSphereSet, Set.image_insert_eq]

/-- Geometric set-cardinality form: there are `20` unordered equidistant great-circle triples in
`icosidodecahedronSet`. -/
theorem icosSphereTriples_ncard : icosSphereTriples.ncard = 20 := by
  rw [icosSphereTriples_eq_image, Set.ncard_image_of_injective _ tripleFinsetToSphereSet_inj,
    Set.ncard_coe_finset, card_icosUnorderedTriples]

/-- Geometric set-cardinality form: every point `x ∈ icosidodecahedronSet` belongs to exactly `2`
unordered equidistant great-circle triples in `icosidodecahedronSet`. -/
theorem icosSphereTriples_containing_ncard {x : Sphere2} (hx : x ∈ icosidodecahedronSet) :
    {S ∈ icosSphereTriples | x ∈ S}.ncard = 2 := by
  rcases hx with ⟨p, rfl⟩
  have heq : {S ∈ icosSphereTriples | icosPoint p ∈ S} =
      tripleFinsetToSphereSet ''
        ((icosUnorderedTriples.filter (fun T ↦ p ∈ T) : Finset _) : Set _) := by
    ext S
    simp only [Set.mem_ofPred_eq, icosSphereTriples_eq_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨T, hT, rfl⟩, hp⟩
      rcases (Set.mem_image _ _ _).mp hp with ⟨q, hqT, hqp⟩
      rw [icosPoint_injective hqp] at hqT
      exact ⟨T, ⟨hT, Finset.mem_coe.mp hqT⟩, rfl⟩
    · rintro ⟨T, ⟨hT, hpT⟩, rfl⟩
      exact ⟨⟨T, hT, rfl⟩, ⟨p, Finset.mem_coe.mpr hpT, rfl⟩⟩
  rw [heq, Set.ncard_image_of_injective _ tripleFinsetToSphereSet_inj, Set.ncard_coe_finset,
    card_icosUnorderedTriples_containing]

/-- Unordered 3-element subset of antipodal representative indices `Fin 15` underlying the `m`-th
great-circle triple-pair (`m : Fin 10`). -/
def icosQuotientTriple (m : Fin 10) : Finset (Fin 15) :=
  let t := icosOrientedBaseTriple m; {t.1.1, t.2.1.1, t.2.2.1}

/-- The antipodal quotient triple-incidence graph on the 10 antipodal triple-pairs `Fin 10`: two
distinct triple-pairs are adjacent iff they share a common antipodal point-pair in `Fin 15`. -/
def icosTripleGraph : SimpleGraph (Fin 10) where
  Adj m₁ m₂ := m₁ ≠ m₂ ∧ (icosQuotientTriple m₁ ∩ icosQuotientTriple m₂).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `icosTripleGraph`. -/
instance instDecidableRelIcosTripleGraphAdj : DecidableRel icosTripleGraph.Adj :=
  fun m₁ m₂ ↦ inferInstanceAs
    (Decidable (m₁ ≠ m₂ ∧ (icosQuotientTriple m₁ ∩ icosQuotientTriple m₂).Nonempty))

private def icosToPetersenFun : Fin 10 → Fin 5 × Bool
  | 0 => (0, false) | 1 => (0, true) | 2 => (1, true) | 3 => (4, true) | 4 => (3, false)
  | 5 => (2, false) | 6 => (1, false) | 7 => (2, true) | 8 => (3, true) | 9 => (4, false)

private def petersenToIcosFun : Fin 5 × Bool → Fin 10
  | (0, false) => 0 | (0, true) => 1 | (1, false) => 6 | (1, true) => 2 | (2, false) => 5
  | (2, true) => 7 | (3, false) => 4 | (3, true) => 8 | (4, false) => 9 | (4, true) => 3

/-- Explicit graph isomorphism `icosTripleGraph ≃g SimpleGraph.petersenGraph` identifying the 10
antipodal great-circle triple-pairs of the icosidodecahedron (joined along shared antipodal point
pairs) with the Petersen graph. -/
def icosQuotientGraphIsoPetersen : icosTripleGraph ≃g SimpleGraph.petersenGraph where
  toFun := icosToPetersenFun
  invFun := petersenToIcosFun
  left_inv m := by fin_cases m <;> rfl
  right_inv v := by rcases v with ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
  map_rel_iff' := by intro m₁ m₂; fin_cases m₁ <;> fin_cases m₂ <;> decide

/-! ### 3. Non-Existence of 4-Flows and Explicit 5-Flows on Petersen and $\mathcal{ICOS}$ -/

private lemma not_exists_icosRep_nz4_solution :
    ¬ ∃ r : Fin 15 → ℤ, (∀ i : Fin 15, r i ≠ 0 ∧ |r i| < 4) ∧
      (∀ m : Fin 10,
        let t := icosOrientedBaseTriple m
        (if t.1.2 then -r t.1.1 else r t.1.1) +
          (if t.2.1.2 then -r t.2.1.1 else r t.2.1.1) +
          (if t.2.2.2 then -r t.2.2.1 else r t.2.2.1) = 0) := by
  rintro ⟨r, hbd, htr⟩
  let f : Fin 15 → ZMod 4 := fun i ↦ (r i : ZMod 4)
  have hf_ne : ∀ i : Fin 15, f i ≠ 0 := fun i h0 ↦ by
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r i) 4).mp h0
    have hnz := (hbd i).1; have hlt := abs_lt.mp (hbd i).2; omega
  have hf_tr : ∀ m : Fin 10,
      let t := icosOrientedBaseTriple m
      (if t.1.2 then -f t.1.1 else f t.1.1) +
        (if t.2.1.2 then -f t.2.1.1 else f t.2.1.1) +
        (if t.2.2.2 then -f t.2.2.1 else f t.2.2.1) = 0 := fun m ↦ by
    have hm := congrArg (Int.cast : ℤ → ZMod 4) (htr m)
    rcases t_eq : icosOrientedBaseTriple m with ⟨⟨i₁, b₁⟩, ⟨i₂, b₂⟩, ⟨i₃, b₃⟩⟩
    rw [t_eq] at hm; cases b₁ <;> cases b₂ <;> cases b₃ <;> simpa [f, t_eq] using hm
  have eq0 : f 9 = f 7 - f 0 := by
    have h := hf_tr 0; dsimp [icosOrientedBaseTriple] at h; linear_combination h
  have eq1 : f 10 = f 8 - f 0 := by
    have h := hf_tr 1; dsimp [icosOrientedBaseTriple] at h; linear_combination -h
  have eq9 : f 13 = f 6 + f 7 := by
    have h := hf_tr 9; dsimp [icosOrientedBaseTriple] at h; linear_combination -h
  have eq6 : f 14 = f 9 - f 3 := by
    have h := hf_tr 6; dsimp [icosOrientedBaseTriple] at h; linear_combination h
  have eq7 : f 12 = -f 4 - f 8 := by
    have h := hf_tr 7; dsimp [icosOrientedBaseTriple] at h; linear_combination -h
  have eq3 : f 1 = f 4 - f 6 := by
    have h := hf_tr 3; dsimp [icosOrientedBaseTriple] at h; linear_combination -h
  have eq2 : f 5 = f 3 - f 1 := by
    have h := hf_tr 2; dsimp [icosOrientedBaseTriple] at h; linear_combination h
  have eq8 : f 11 = f 5 - f 10 := by
    have h := hf_tr 8; dsimp [icosOrientedBaseTriple] at h; linear_combination h
  have eq5 : f 2 = f 12 - f 14 := by
    have h := hf_tr 5; dsimp [icosOrientedBaseTriple] at h; linear_combination -h
  have eq4 : f 2 - f 11 + f 13 = 0 := by
    have h := hf_tr 4; dsimp [icosOrientedBaseTriple] at h; linear_combination h
  have hcheck : ∀ a₀ a₃ a₄ : ZMod 4, a₀ ≠ 0 → a₃ ≠ 0 → a₄ ≠ 0 →
      ¬ ∃ a₆ a₇ a₈ : ZMod 4,
        a₆ ≠ 0 ∧ a₇ ≠ 0 ∧ a₈ ≠ 0 ∧
        (a₇ - a₀) ≠ 0 ∧ (a₈ - a₀) ≠ 0 ∧ (a₆ + a₇) ≠ 0 ∧
        ((a₇ - a₀) - a₃) ≠ 0 ∧ (-a₄ - a₈) ≠ 0 ∧ (a₄ - a₆) ≠ 0 ∧
        (a₃ - (a₄ - a₆)) ≠ 0 ∧ ((a₃ - (a₄ - a₆)) - (a₈ - a₀)) ≠ 0 ∧
        ((-a₄ - a₈) - ((a₇ - a₀) - a₃)) ≠ 0 ∧
        ((-a₄ - a₈) - ((a₇ - a₀) - a₃)) - ((a₃ - (a₄ - a₆)) - (a₈ - a₀)) + (a₆ + a₇) = 0 := by
    intro a₀ a₃ a₄ ha₀ ha₃ ha₄
    fin_cases a₀ <;> fin_cases a₃ <;> fin_cases a₄
    all_goals first | exact absurd rfl ha₀ | exact absurd rfl ha₃ | exact absurd rfl ha₄ | decide
  refine hcheck (f 0) (f 3) (f 4) (hf_ne 0) (hf_ne 3) (hf_ne 4) ⟨f 6, f 7, f 8, hf_ne 6, hf_ne 7,
    hf_ne 8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← eq0]; exact hf_ne 9
  · rw [← eq1]; exact hf_ne 10
  · rw [← eq9]; exact hf_ne 13
  · rw [← eq0, ← eq6]; exact hf_ne 14
  · rw [← eq7]; exact hf_ne 12
  · rw [← eq3]; exact hf_ne 1
  · rw [← eq3, ← eq2]; exact hf_ne 5
  · rw [← eq3, ← eq2, ← eq1, ← eq8]; exact hf_ne 11
  · rw [← eq7, ← eq0, ← eq6, ← eq5]; exact hf_ne 2
  · rw [← eq7, ← eq0, ← eq6, ← eq5, ← eq3, ← eq2, ← eq1, ← eq8, ← eq9]; exact eq4

/-- `icosidodecahedronSet` admits **no** nowhere-zero $4$-flow labeling
(`IsSphereNowhereZeroKFlowOn icosidodecahedronSet 4`). -/
theorem not_exists_isSphereNowhereZeroKFlowOn_icosidodecahedronSet_four :
    ¬ ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlowOn icosidodecahedronSet 4 q := by
  rintro ⟨q, hq⟩
  rw [isSphereNowhereZeroKFlowOn_def] at hq
  rcases hq with ⟨hq_nz, hq_anti, hq_tri⟩
  apply not_exists_icosRep_nz4_solution
  refine ⟨fun i ↦ q (icosRep i), fun i ↦ hq_nz (icosRep i) ⟨(i, false), rfl⟩, fun m ↦ ?_⟩
  have hval : ∀ p : Fin 15 × Bool,
      q (icosPoint p) = if p.2 then -q (icosRep p.1) else q (icosRep p.1) := by
    rintro ⟨i, b⟩; cases b
    · rfl
    · simp only [icosPoint_true, ite_true]
      have ha := hq_anti (icosRep i) ⟨(i, false), rfl⟩ ⟨(i, true), rfl⟩; linarith
  let t := icosOrientedBaseTriple m
  have htr : IsEquidistantGreatCircleTriple (icosPoint t.1) (icosPoint t.2.1) (icosPoint t.2.2) :=
    (isEquidistantGreatCircleTriple_icosPoint_iff t.1 t.2.1 t.2.2).mpr
      (icosOrientedBaseTriple_isIcosIndexTriple m)
  have hsum := hq_tri (icosPoint t.1) ⟨t.1, rfl⟩ (icosPoint t.2.1) ⟨t.2.1, rfl⟩
    (icosPoint t.2.2) ⟨t.2.2, rfl⟩ htr
  simpa only [hval, t] using hsum

private def petersenEdgeRep : Fin 15 → (Fin 5 × Bool) × (Fin 5 × Bool) := fun i ↦
  let mt : Fin 10 := match i with
    | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 3 | 5 => 2 | 6 => 9 | 7 => 9
    | 8 => 1 | 9 => 0 | 10 => 8 | 11 => 8 | 12 => 5 | 13 => 4 | 14 => 6
  let mh : Fin 10 := match i with
    | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 2 | 4 => 7 | 5 => 8 | 6 => 3 | 7 => 0
    | 8 => 7 | 9 => 6 | 10 => 1 | 11 => 4 | 12 => 7 | 13 => 9 | 14 => 5
  (icosToPetersenFun mt, icosToPetersenFun mh)

private lemma petersenEdgeRep_adj (i : Fin 15) :
    SimpleGraph.petersenGraph.Adj (petersenEdgeRep i).1 (petersenEdgeRep i).2 := by
  fin_cases i <;> decide

private lemma petersenInc_iff_orientedBaseTriple (m : Fin 10) (u w : Fin 5 × Bool)
    (hadj : SimpleGraph.petersenGraph.Adj u w) :
    (u = icosToPetersenFun m ∨ w = icosToPetersenFun m) ↔
      let t := icosOrientedBaseTriple m
      s(u, w) = s((petersenEdgeRep t.1.1).1, (petersenEdgeRep t.1.1).2) ∨
        s(u, w) = s((petersenEdgeRep t.2.1.1).1, (petersenEdgeRep t.2.1.1).2) ∨
        s(u, w) = s((petersenEdgeRep t.2.2.1).1, (petersenEdgeRep t.2.2.1).2) := by
  revert u w hadj; fin_cases m <;> decide

/-- The Petersen graph (`SimpleGraph.petersenGraph`, viewed as a multigraph via
`Graph.ofSimpleGraph`) admits **no** nowhere-zero integer $4$-flow. -/
theorem not_exists_intFourFlow_petersenGraph :
    ¬ ∃ (o : (Graph.ofSimpleGraph SimpleGraph.petersenGraph).Orientation)
        (F : E(Graph.ofSimpleGraph SimpleGraph.petersenGraph) → ℤ),
      o.IsIntKFlow 4 F := by
  rintro ⟨o, F, hF⟩
  let G := Graph.ofSimpleGraph SimpleGraph.petersenGraph
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hloopless : G.Loopless := ⟨fun e x hx ↦ by
    have hlink : e = s(x, x) ∧ e ∈ SimpleGraph.petersenGraph.edgeSet := hx
    rw [hlink.1, SimpleGraph.mem_edgeSet] at hlink
    exact SimpleGraph.petersenGraph.loopless.irrefl x hlink.2⟩
  let eOf (i : Fin 15) : E(G) :=
    ⟨s((petersenEdgeRep i).1, (petersenEdgeRep i).2), petersenEdgeRep_adj i⟩
  let r (i : Fin 15) : ℤ := o.outwardVal F ⟨(petersenEdgeRep i).1, trivial⟩ (eOf i)
  apply not_exists_icosRep_nz4_solution
  refine ⟨r, fun i ↦ ?_, fun m ↦ ?_⟩
  · have hl : G.IsLink (eOf i).1 (petersenEdgeRep i).1 (petersenEdgeRep i).2 :=
      ⟨rfl, petersenEdgeRep_adj i⟩
    have hinc : G.Inc (eOf i).1 (petersenEdgeRep i).1 := hl.inc_left
    have hnz : r i ≠ 0 :=
      (o.outwardVal_ne_zero_iff F (v := ⟨(petersenEdgeRep i).1, trivial⟩) hinc).mpr
        (((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def 4 F).mp hF).1).2 (eOf i))
    have habs : |r i| < 4 := by
      have hne : o.tail (eOf i) ≠ o.head (eOf i) := fun h ↦
        hloopless.not_isLoopAt (eOf i).1 _ ((o.tail_eq_head_iff_isLoopAt (eOf i)).mp h)
      rcases hinc.eq_or_eq_of_isLink (o.isLink (eOf i)) with h | h
      · have ht : o.tail (eOf i) = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext h.symm
        have hh : o.head (eOf i) ≠ ⟨(petersenEdgeRep i).1, trivial⟩ :=
          fun hh ↦ hne (ht.trans hh.symm)
        simpa [r, o.outwardVal_eq_of_tail F ht hh] using ((o.isIntKFlow_def 4 F).mp hF).2 (eOf i)
      · have hh : o.head (eOf i) = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext h.symm
        have ht : o.tail (eOf i) ≠ ⟨(petersenEdgeRep i).1, trivial⟩ :=
          fun ht ↦ hne (ht.trans hh.symm)
        simpa [r, o.outwardVal_eq_of_head F ht hh] using ((o.isIntKFlow_def 4 F).mp hF).2 (eOf i)
    exact ⟨hnz, habs⟩
  · let vm : V(G) := ⟨icosToPetersenFun m, trivial⟩
    have hflow := ((o.isNowhereZeroFlow_def F).mp ((o.isIntKFlow_def 4 F).mp hF).1).1
    have hv_sum := (o.isFlow_iff_sum_outwardVal_inc_eq_zero F).mp hflow vm
    have hout_neg : ∀ i : Fin 15,
        o.outwardVal F ⟨(petersenEdgeRep i).2, trivial⟩ (eOf i) = -r i := fun i ↦ by
      have hl : G.IsLink (eOf i).1 (petersenEdgeRep i).1 (petersenEdgeRep i).2 :=
        ⟨rfl, petersenEdgeRep_adj i⟩
      have hne12 : (petersenEdgeRep i).1 ≠ (petersenEdgeRep i).2 := (petersenEdgeRep_adj i).ne
      rcases (o.isLink (eOf i)).eq_and_eq_or_eq_and_eq hl with ⟨ht1, hh2⟩ | ⟨ht2, hh1⟩
      · have ht : o.tail (eOf i) = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext ht1
        have hh : o.head (eOf i) = ⟨(petersenEdgeRep i).2, trivial⟩ := Subtype.ext hh2
        have hvh : o.tail (eOf i) ≠ ⟨(petersenEdgeRep i).2, trivial⟩ := by
          rw [ht]; exact fun h ↦ hne12 (congrArg Subtype.val h)
        have hvt : o.head (eOf i) ≠ ⟨(petersenEdgeRep i).1, trivial⟩ := by
          rw [hh]; exact fun h ↦ hne12 (congrArg Subtype.val h).symm
        rw [o.outwardVal_eq_of_head F hvh hh]; simp [r, o.outwardVal_eq_of_tail F ht hvt]
      · have ht : o.tail (eOf i) = ⟨(petersenEdgeRep i).2, trivial⟩ := Subtype.ext ht2
        have hh : o.head (eOf i) = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext hh1
        have hvh : o.head (eOf i) ≠ ⟨(petersenEdgeRep i).2, trivial⟩ := by
          rw [hh]; exact fun h ↦ hne12 (congrArg Subtype.val h)
        have hvt : o.tail (eOf i) ≠ ⟨(petersenEdgeRep i).1, trivial⟩ := by
          rw [ht]; exact fun h ↦ hne12 (congrArg Subtype.val h).symm
        rw [o.outwardVal_eq_of_tail F ht hvh]; simp [r, o.outwardVal_eq_of_head F hvt hh]
    let t := icosOrientedBaseTriple m
    have hdist : eOf t.1.1 ≠ eOf t.2.1.1 ∧ eOf t.1.1 ≠ eOf t.2.2.1 ∧ eOf t.2.1.1 ≠ eOf t.2.2.1 := by
      have hne_iff : ∀ d₁ d₂ : E(G), d₁ ≠ d₂ ↔ d₁.1 ≠ d₂.1 := fun _ _ ↦ Subtype.ext_iff.not
      simp only [hne_iff, eOf]; fin_cases m <;> decide
    have hset : (by classical exact Finset.univ.filter (fun e : E(G) ↦ G.Inc e.1 vm.1)) =
        ({eOf t.1.1, eOf t.2.1.1, eOf t.2.2.1} : Finset E(G)) := by
      classical
      ext ⟨e, he⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hinc_iff : G.Inc e vm.1 ↔ vm.1 ∈ e := by
        constructor
        · rintro ⟨w, rfl, _⟩; exact Sym2.mem_mk_left vm.1 w
        · intro hmem; exact ⟨Sym2.Mem.other hmem, (Sym2.other_spec hmem).symm, he⟩
      rw [hinc_iff]
      induction e using Sym2.inductionOn with
      | _ u w =>
        have hadj : SimpleGraph.petersenGraph.Adj u w := he
        have hinj : ∀ d₁ d₂ : E(G), d₁ = d₂ ↔ d₁.1 = d₂.1 := fun _ _ ↦ Subtype.ext_iff
        simp only [Sym2.mem_iff, eq_comm (a := vm.1), hinj, eOf]
        exact petersenInc_iff_orientedBaseTriple m u w hadj
    classical
    change ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ G.Inc e.1 vm.1), o.outwardVal F vm e = 0
      at hv_sum
    rw [hset, Finset.sum_insert (by simp [hdist.1, hdist.2.1]),
      Finset.sum_insert (by simp [hdist.2.2]), Finset.sum_singleton, ← add_assoc] at hv_sum
    have hterm_of : ∀ p : Fin 15 × Bool,
        (p.2 = false → icosToPetersenFun m = (petersenEdgeRep p.1).1) →
        (p.2 = true → icosToPetersenFun m = (petersenEdgeRep p.1).2) →
        o.outwardVal F vm (eOf p.1) = if p.2 then -r p.1 else r p.1 := by
      rintro ⟨i, b⟩ hf ht
      cases b
      · have hvm : vm = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext (hf rfl)
        rw [hvm]; rfl
      · have hvm : vm = ⟨(petersenEdgeRep i).2, trivial⟩ := Subtype.ext (ht rfl)
        rw [hvm]; exact hout_neg i
    have hterm1 : o.outwardVal F vm (eOf t.1.1) = if t.1.2 then -r t.1.1 else r t.1.1 :=
      hterm_of t.1 (by fin_cases m <;> decide) (by fin_cases m <;> decide)
    have hterm2 : o.outwardVal F vm (eOf t.2.1.1) = if t.2.1.2 then -r t.2.1.1 else r t.2.1.1 :=
      hterm_of t.2.1 (by fin_cases m <;> decide) (by fin_cases m <;> decide)
    have hterm3 : o.outwardVal F vm (eOf t.2.2.1) = if t.2.2.2 then -r t.2.2.1 else r t.2.2.1 :=
      hterm_of t.2.2 (by fin_cases m <;> decide) (by fin_cases m <;> decide)
    dsimp only; change (if t.1.2 then -r t.1.1 else r t.1.1) +
      (if t.2.1.2 then -r t.2.1.1 else r t.2.1.1) +
      (if t.2.2.2 then -r t.2.2.1 else r t.2.2.1) = 0
    rw [← hterm1, ← hterm2, ← hterm3]; exact hv_sum

/-- Explicit nowhere-zero $5$-flow values in `{-4, -3, -2, -1, 1, 2, 3, 4}` on the 15 antipodal
representatives of the unit icosidodecahedron. -/
def icosNZ5RepVal : Fin 15 → ℤ :=
  ![1, 1, -3, -2, 2, -3, 1, 3, -3, 2, -4, 1, 1, 4, 4]

private lemma petersen_edge_exists_rep (u w : Fin 5 × Bool)
    (hadj : SimpleGraph.petersenGraph.Adj u w) :
    ∃ i : Fin 15, s(u, w) = s((petersenEdgeRep i).1, (petersenEdgeRep i).2) := by
  revert u w hadj; decide

private lemma petersenEdgeRep_sym2_injective :
    Function.Injective (fun i : Fin 15 ↦ s((petersenEdgeRep i).1, (petersenEdgeRep i).2)) := by
  intro i j h; revert i j h; decide

/-- The Petersen graph (`SimpleGraph.petersenGraph`, viewed as a multigraph via
`Graph.ofSimpleGraph`) admits an explicit nowhere-zero integer $5$-flow induced by
`icosNZ5RepVal`. -/
theorem exists_intFiveFlow_petersenGraph :
    ∃ (o : (Graph.ofSimpleGraph SimpleGraph.petersenGraph).Orientation)
      (F : E(Graph.ofSimpleGraph SimpleGraph.petersenGraph) → ℤ),
      o.IsIntKFlow 5 F := by
  classical
  let G := Graph.ofSimpleGraph SimpleGraph.petersenGraph
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let o : G.Orientation := Graph.Orientation.ofEdgeEnds G
  let eOf (i : Fin 15) : E(G) :=
    ⟨s((petersenEdgeRep i).1, (petersenEdgeRep i).2), petersenEdgeRep_adj i⟩
  have heOf_surj : Function.Surjective eOf := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u w =>
      obtain ⟨i, hi⟩ := petersen_edge_exists_rep u w he
      exact ⟨i, Subtype.ext hi.symm⟩
  have heOf_inj : Function.Injective eOf := fun i j h ↦
    petersenEdgeRep_sym2_injective (congrArg Subtype.val h)
  let idxOf (e : E(G)) : Fin 15 := (heOf_surj e).choose
  have hidx_eOf : ∀ i : Fin 15, idxOf (eOf i) = i := fun i ↦
    heOf_inj (heOf_surj (eOf i)).choose_spec
  let sgn (i : Fin 15) : ℤ :=
    if (o.tail (eOf i)).1 = (petersenEdgeRep i).1 then 1 else -1
  let F : E(G) → ℤ := fun e ↦ sgn (idxOf e) * icosNZ5RepVal (idxOf e)
  refine ⟨o, F, (o.isIntKFlow_def 5 F).mpr
    ⟨(o.isNowhereZeroFlow_def F).mpr ⟨?_, fun e ↦ ?_⟩, fun e ↦ ?_⟩⟩
  · rw [o.isFlow_iff_sum_outwardVal_inc_eq_zero]
    intro ⟨v, _⟩
    obtain ⟨m, rfl⟩ : ∃ m : Fin 10, icosToPetersenFun m = v :=
      ⟨petersenToIcosFun v, by rcases v with ⟨k, b⟩; fin_cases k <;> cases b <;> rfl⟩
    let vm : V(G) := ⟨icosToPetersenFun m, trivial⟩
    have hout1 : ∀ i : Fin 15,
        o.outwardVal F ⟨(petersenEdgeRep i).1, trivial⟩ (eOf i) = icosNZ5RepVal i := fun i ↦ by
      have hl : G.IsLink (eOf i).1 (petersenEdgeRep i).1 (petersenEdgeRep i).2 :=
        ⟨rfl, petersenEdgeRep_adj i⟩
      have hne12 : (petersenEdgeRep i).1 ≠ (petersenEdgeRep i).2 := (petersenEdgeRep_adj i).ne
      rcases (o.isLink (eOf i)).eq_and_eq_or_eq_and_eq hl with ⟨ht1, hh2⟩ | ⟨ht2, hh1⟩
      · have ht : o.tail (eOf i) = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext ht1
        have hh : o.head (eOf i) = ⟨(petersenEdgeRep i).2, trivial⟩ := Subtype.ext hh2
        have hvt : o.head (eOf i) ≠ ⟨(petersenEdgeRep i).1, trivial⟩ := by
          rw [hh]; exact fun h ↦ hne12 (congrArg Subtype.val h).symm
        rw [o.outwardVal_eq_of_tail F ht hvt]; simp [F, hidx_eOf, sgn, ht1]
      · have ht : o.tail (eOf i) = ⟨(petersenEdgeRep i).2, trivial⟩ := Subtype.ext ht2
        have hh : o.head (eOf i) = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext hh1
        have hvt : o.tail (eOf i) ≠ ⟨(petersenEdgeRep i).1, trivial⟩ := by
          rw [ht]; exact fun h ↦ hne12 (congrArg Subtype.val h).symm
        rw [o.outwardVal_eq_of_head F hvt hh]
        have hnc : (o.tail (eOf i)).1 ≠ (petersenEdgeRep i).1 := by
          rw [ht2]; exact hne12.symm
        simp [F, hidx_eOf, sgn, hnc]
    have hout2 : ∀ i : Fin 15,
        o.outwardVal F ⟨(petersenEdgeRep i).2, trivial⟩ (eOf i) = -icosNZ5RepVal i := fun i ↦ by
      have hl : G.IsLink (eOf i).1 (petersenEdgeRep i).1 (petersenEdgeRep i).2 :=
        ⟨rfl, petersenEdgeRep_adj i⟩
      have hne12 : (petersenEdgeRep i).1 ≠ (petersenEdgeRep i).2 := (petersenEdgeRep_adj i).ne
      rcases (o.isLink (eOf i)).eq_and_eq_or_eq_and_eq hl with ⟨ht1, hh2⟩ | ⟨ht2, hh1⟩
      · have ht : o.tail (eOf i) = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext ht1
        have hh : o.head (eOf i) = ⟨(petersenEdgeRep i).2, trivial⟩ := Subtype.ext hh2
        have hvh : o.tail (eOf i) ≠ ⟨(petersenEdgeRep i).2, trivial⟩ := by
          rw [ht]; exact fun h ↦ hne12 (congrArg Subtype.val h)
        rw [o.outwardVal_eq_of_head F hvh hh]; simp [F, hidx_eOf, sgn, ht1]
      · have ht : o.tail (eOf i) = ⟨(petersenEdgeRep i).2, trivial⟩ := Subtype.ext ht2
        have hh : o.head (eOf i) = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext hh1
        have hvh : o.head (eOf i) ≠ ⟨(petersenEdgeRep i).2, trivial⟩ := by
          rw [hh]; exact fun h ↦ hne12 (congrArg Subtype.val h)
        rw [o.outwardVal_eq_of_tail F ht hvh]
        have hnc : (o.tail (eOf i)).1 ≠ (petersenEdgeRep i).1 := by
          rw [ht2]; exact hne12.symm
        simp [F, hidx_eOf, sgn, hnc]
    let t := icosOrientedBaseTriple m
    have hdist : eOf t.1.1 ≠ eOf t.2.1.1 ∧ eOf t.1.1 ≠ eOf t.2.2.1 ∧ eOf t.2.1.1 ≠ eOf t.2.2.1 := by
      have hne_iff : ∀ d₁ d₂ : E(G), d₁ ≠ d₂ ↔ d₁.1 ≠ d₂.1 := fun _ _ ↦ Subtype.ext_iff.not
      simp only [hne_iff, eOf]; fin_cases m <;> decide
    have hset : Finset.univ.filter (fun e : E(G) ↦ G.Inc e.1 vm.1) =
        ({eOf t.1.1, eOf t.2.1.1, eOf t.2.2.1} : Finset E(G)) := by
      ext ⟨e, he⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hinc_iff : G.Inc e vm.1 ↔ vm.1 ∈ e := by
        constructor
        · rintro ⟨w, rfl, _⟩; exact Sym2.mem_mk_left vm.1 w
        · intro hmem; exact ⟨Sym2.Mem.other hmem, (Sym2.other_spec hmem).symm, he⟩
      rw [hinc_iff]
      induction e using Sym2.inductionOn with
      | _ u w =>
        have hadj : SimpleGraph.petersenGraph.Adj u w := he
        have hinj : ∀ d₁ d₂ : E(G), d₁ = d₂ ↔ d₁.1 = d₂.1 := fun _ _ ↦ Subtype.ext_iff
        simp only [Sym2.mem_iff, eq_comm (a := vm.1), hinj, eOf]
        exact petersenInc_iff_orientedBaseTriple m u w hadj
    change ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ G.Inc e.1 vm.1), o.outwardVal F vm e = 0
    rw [hset, Finset.sum_insert (by simp [hdist.1, hdist.2.1]),
      Finset.sum_insert (by simp [hdist.2.2]), Finset.sum_singleton, ← add_assoc]
    have hterm_of : ∀ p : Fin 15 × Bool,
        (p.2 = false → icosToPetersenFun m = (petersenEdgeRep p.1).1) →
        (p.2 = true → icosToPetersenFun m = (petersenEdgeRep p.1).2) →
        o.outwardVal F vm (eOf p.1) =
          if p.2 then -icosNZ5RepVal p.1 else icosNZ5RepVal p.1 := by
      rintro ⟨i, b⟩ hf ht
      cases b
      · have hvm : vm = ⟨(petersenEdgeRep i).1, trivial⟩ := Subtype.ext (hf rfl)
        rw [hvm]; exact hout1 i
      · have hvm : vm = ⟨(petersenEdgeRep i).2, trivial⟩ := Subtype.ext (ht rfl)
        rw [hvm]; exact hout2 i
    rw [hterm_of t.1 (by fin_cases m <;> decide) (by fin_cases m <;> decide),
      hterm_of t.2.1 (by fin_cases m <;> decide) (by fin_cases m <;> decide),
      hterm_of t.2.2 (by fin_cases m <;> decide) (by fin_cases m <;> decide)]
    change (if (icosOrientedBaseTriple m).1.2 then -icosNZ5RepVal (icosOrientedBaseTriple m).1.1
        else icosNZ5RepVal (icosOrientedBaseTriple m).1.1) +
      (if (icosOrientedBaseTriple m).2.1.2 then -icosNZ5RepVal (icosOrientedBaseTriple m).2.1.1
        else icosNZ5RepVal (icosOrientedBaseTriple m).2.1.1) +
      (if (icosOrientedBaseTriple m).2.2.2 then -icosNZ5RepVal (icosOrientedBaseTriple m).2.2.1
        else icosNZ5RepVal (icosOrientedBaseTriple m).2.2.1) = 0
    fin_cases m <;> decide
  · have hsgn : sgn (idxOf e) = 1 ∨ sgn (idxOf e) = -1 := by
      dsimp [sgn]; split_ifs <;> simp
    have hnz : icosNZ5RepVal (idxOf e) ≠ 0 := by
      generalize idxOf e = i; fin_cases i <;> decide
    rcases hsgn with h1 | h1 <;> simp [F, h1, hnz]
  · have hsgn : |sgn (idxOf e)| = 1 := by
      dsimp [sgn]; split_ifs <;> norm_num
    have hlt : |icosNZ5RepVal (idxOf e)| < 5 := by
      generalize idxOf e = i; fin_cases i <;> decide
    simpa [F, abs_mul, hsgn] using hlt

/-- Explicit integer labeling `q : Sphere2 → ℤ` extending the antipodal nowhere-zero $5$-flow on
`icosidodecahedronSet` (and defaulting to `1` outside `icosidodecahedronSet`). -/
noncomputable def icosNZ5Labeling (x : Sphere2) : ℤ := by
  classical
  exact if h : ∃ p : Fin 15 × Bool, icosPoint p = x then
    if h.choose.2 then -icosNZ5RepVal h.choose.1 else icosNZ5RepVal h.choose.1
  else 1

private lemma icosNZ5Labeling_icosPoint (p : Fin 15 × Bool) :
    icosNZ5Labeling (icosPoint p) = if p.2 then -icosNZ5RepVal p.1 else icosNZ5RepVal p.1 := by
  classical
  have hex : ∃ q : Fin 15 × Bool, icosPoint q = icosPoint p := ⟨p, rfl⟩
  simp only [icosNZ5Labeling, dite_eq_left hex]
  rw [icosPoint_injective hex.choose_spec]

/-- `icosidodecahedronSet` admits an explicit nowhere-zero $5$-flow labeling
(`IsSphereNowhereZeroKFlowOn icosidodecahedronSet 5`), confirming that the 30-point
icosidodecahedron is a non-counterexample to Jain's second conjecture. -/
theorem exists_isSphereNowhereZeroKFlowOn_icosidodecahedronSet_five :
    ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlowOn icosidodecahedronSet 5 q := by
  refine ⟨icosNZ5Labeling, (isSphereNowhereZeroKFlowOn_def _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    rw [icosNZ5Labeling_icosPoint]
    fin_cases i <;> cases b <;> decide
  · rintro _ ⟨⟨i, b⟩, rfl⟩ _
    have hnot : -icosPoint (i, b) = icosPoint (i, !b) := (icosPoint_not (i, b)).symm
    rw [hnot, icosNZ5Labeling_icosPoint, icosNZ5Labeling_icosPoint]
    cases b <;> simp
  · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ _ ⟨p₃, rfl⟩ htr
    have hmem := icosIndexTriple_mem_icosUnorderedTriples p₁ p₂ p₃
      ((isEquidistantGreatCircleTriple_icosPoint_iff p₁ p₂ p₃).mp htr)
    have hdistinct : p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ :=
      ⟨fun h ↦ htr.ne_ab (congrArg icosPoint h),
       fun h ↦ htr.ne_ac (congrArg icosPoint h),
       fun h ↦ htr.ne_bc (congrArg icosPoint h)⟩
    have hsum_set : (∑ p ∈ ({p₁, p₂, p₃} : Finset (Fin 15 × Bool)),
        (if p.2 then -icosNZ5RepVal p.1 else icosNZ5RepVal p.1)) =
        (if p₁.2 then -icosNZ5RepVal p₁.1 else icosNZ5RepVal p₁.1) +
        (if p₂.2 then -icosNZ5RepVal p₂.1 else icosNZ5RepVal p₂.1) +
        (if p₃.2 then -icosNZ5RepVal p₃.1 else icosNZ5RepVal p₃.1) := by
      rw [Finset.sum_insert (by simp [hdistinct.1, hdistinct.2.1]),
        Finset.sum_insert (by simp [hdistinct.2.2]), Finset.sum_singleton, add_assoc]
    rw [icosNZ5Labeling_icosPoint, icosNZ5Labeling_icosPoint, icosNZ5Labeling_icosPoint, ← hsum_set]
    rcases Finset.mem_image.mp hmem with ⟨⟨m, s⟩, _, hT⟩
    rw [← hT]
    fin_cases m <;> cases s <;> decide

end Papers.arxiv_2603_23328
