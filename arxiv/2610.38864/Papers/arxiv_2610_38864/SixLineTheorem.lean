module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import Papers.arxiv_2610_38864.RigidityMatrix
public import Papers.arxiv_2610_38864.Contagion
public import Papers.arxiv_2610_38864.Constructions.IntegerGrid
public import Papers.arxiv_2610_38864.AllowableSequences.Realizability
public import Papers.arxiv_2610_38864.SixLineSetup

import PaperLib.Geometry.Euclidean.AllEven.Basic
import PaperLib.Geometry.Euclidean.AllEven.Obstructions
import Papers.arxiv_2610_38864.RigidityReduction
import Papers.arxiv_2610_38864.ContagionSeparation
import Papers.arxiv_2610_38864.Constructions.Cyclotomic
import Papers.arxiv_2610_38864.SixLineHeptagon
import Papers.arxiv_2610_38864.SixLineHexagon

/-!
# Singly-Determined Directions, the Six-Line Theorem, and Concluding Implications

Formalization of Sections 7, 8 (main assembly), and 9 of Kalmanovich and Nivasch,
*"All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$"* (`arXiv:2610.38864v1`,
`AE_paper_v4.tex`, lines 831–893, 999–1131), verified under
standard Lean axioms on canonical `EuclideanGeometry` carriers:

* **Section 7 (`sec_singly`, L835–859)**: singly-determined directions force an odd line direction
  (`exists_odd_lineProjectionCount_of_singlyDetermines'`), ruling out all-evenness in $\mathbb{R}^2$
  and line-all-evenness / all-evenness in $\mathbb{R}^3$, and yielding the lower bounds
  $n_S(\ell) \ge 4$ in $\mathbb{R}^2$ and $m_S(\ell) \ge 4$ in $\mathbb{R}^3$.
* **Section 8 (`thm_6lines`, L865–893)**: bridging the regular hexagon polynomial exclusion
  (`not_isLineAllEven_verticalFiberSet_regHexagon`) with `SixLineSetup`,
  `AllowableSequences.Realizability`, and `SixLineHeptagon` to prove
  `isHeightRigid_of_lineProjectionCount_le_six`, together with its $n_A(\ell) \ge 8$ and
  $|A| \ge 10$ corollaries for hypothetical non-height-rigid planar all-even sets.
* **Section 9 (`sec:concluding`, L999–1131)**: the implication chain from monotone contagion ($M$),
  triangle contagion ($C$), direction contagion ($P_k$), rigidity-matrix rank
  $\mathrm{rank}\,R(A) = n - 3$, and arbitrary even line-cover bounds $n_A(\ell) \le 2b$ to both
  `KalmanovichNivaschLineConjecture` and `SeoaneSepulvedaConjecture`, plus joint non-vacuity
  verification on `gridAk k`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Section 7: Singly-Determined Directions and Four-Line / Four-Plane Bounds -/

section SinglyDetermined

/-- **Lemma (`lem_singly`, Section 7)**: if a finite set $S \subset \mathbb{R}^d$ singly
determines some direction $\ell$, then $S$ has an odd line direction. -/
theorem exists_odd_lineProjectionCount_of_singlyDetermines' {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))}
    (h : SinglyDetermines S ℓ) :
    ∃ ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin d)), Odd (lineProjectionCount S ℓ') :=
  exists_odd_lineProjectionCount_of_singlyDetermines h

/-- If $S \subset \mathbb{R}^2$ singly determines some direction, then $S$ is not all-even. -/
theorem not_isAllEven_finTwo_of_singlyDetermines
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : SinglyDetermines S ℓ) : ¬ IsAllEven S :=
  h.not_isAllEven (by omega)

/-- If $S \subset \mathbb{R}^3$ singly determines some direction, then $S$ is not line-all-even. -/
theorem not_isLineAllEven_finThree_of_singlyDetermines
    {S : Finset (EuclideanSpace ℝ (Fin 3))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3))}
    (h : SinglyDetermines S ℓ) : ¬ IsLineAllEven S :=
  h.not_isLineAllEven

/-- If $S \subset \mathbb{R}^3$ singly determines some direction, then $S$ is not all-even. -/
theorem not_isAllEven_finThree_of_singlyDetermines
    {S : Finset (EuclideanSpace ℝ (Fin 3))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3))}
    (h : SinglyDetermines S ℓ) : ¬ IsAllEven S :=
  h.not_isAllEven (by omega)

/-- **Lemma (`lem_2lines`, Section 7)**: every all-even finite set $S \subset \mathbb{R}^2$
satisfies $n_S(\ell) \ge 4$ for every direction $\ell \in \mathbb{P}(\mathbb{R}^2)$. -/
theorem four_le_lineProjectionCount_of_isAllEven_finTwo
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : IsAllEven S)
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) : 4 ≤ lineProjectionCount S ℓ :=
  four_le_lineProjectionCount_of_isAllEven hS ℓ

/-- **Proposition (Section 7)**: every all-even finite set $S \subset \mathbb{R}^3$ satisfies
$m_S(\ell) \ge 4$ for every direction $\ell \in \mathbb{P}(\mathbb{R}^3)$. -/
theorem four_le_planeProjectionCount_of_isAllEven_finThree
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS : IsAllEven S)
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3))) : 4 ≤ planeProjectionCount S ℓ :=
  four_le_planeProjectionCount_of_isAllEven hS ℓ

end SinglyDetermined

/-! ### Regular Hexagon Vertical-Fiber Bridge -/

section HexagonBridge

/-- No nonempty vertical fiber set above the regular hexagon `regHexagonSet` is line-all-even. -/
theorem not_isLineAllEven_verticalFiberSet_regHexagon
    (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ) (hT : ∀ p ∈ regHexagonSet, (T p).Nonempty) :
    ¬ IsLineAllEven (verticalFiberSet regHexagonSet T) := by
  have heq : verticalFiberSet regHexagonSet T =
      (by classical exact (regGon 6).biUnion fun p ↦ (T p).image (liftPoint p)) := by
    ext x
    classical
    simp [mem_verticalFiberSet_iff, regHexagonSet_def, cycSet_def]
  rw [heq]
  exact not_isLineAllEven_biUnion_liftPoint_regGon_six T fun p hp ↦
    hT p (by rwa [regHexagonSet_def])

/-- Affine-invariant form of `not_isLineAllEven_verticalFiberSet_regHexagon`: no nonempty
vertical fiber set over an invertible affine image of `regHexagonSet` is line-all-even. -/
theorem not_isLineAllEven_verticalFiberSet_of_affineEquiv_regHexagon
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P = regHexagonSet.map φ.toEquiv.toEmbedding)
    (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ)
    (hT : ∀ p ∈ P, (T p).Nonempty) :
    ¬ IsLineAllEven (verticalFiberSet P T) := by
  subst hP
  have hmap := isLineAllEven_verticalFiberSet_map_base_affineEquiv φ regHexagonSet
    (fun p ↦ T (φ p))
  simp only [AffineEquiv.apply_symm_apply] at hmap
  rw [hmap]
  exact not_isLineAllEven_verticalFiberSet_regHexagon _ fun p hp ↦
    hT (φ p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)

end HexagonBridge

/-! ### Section 8: The Six-Line Theorem and Eight-Line / Ten-Point Corollaries -/

section SixLineTheoremSection

/-- **Six-line theorem (`thm_6lines`, Section 8)**: every planar all-even set
$A \subset \mathbb{R}^2$ admitting a direction $\ell \in \mathbb{P}(\mathbb{R}^2)$ with at most
$6$ occupied parallel lines ($n_A(\ell) \le 6$) is height-rigid. -/
theorem isHeightRigid_of_lineProjectionCount_le_six
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : IsAllEven A)
    (h6 : ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), lineProjectionCount A ℓ ≤ 6) :
    IsHeightRigid A := by
  by_contra hnot
  obtain ⟨P, T, hcard, hnc, hT, hLAE, hnoSD⟩ :=
    exists_six_verticalFiberSet_of_not_isHeightRigid hA hnot h6
  obtain ⟨φ, hG | hH⟩ := six_noncollinear_no_singlyDetermines_affine_equiv hcard hnc hnoSD
  · have hP_eq : P = heptagonMinus.map φ.symm.toEquiv.toEmbedding := by
      rw [heptagonMinus_def, ← regHeptagonMinusSet_def, ← hG]
      ext x
      simp
    exact not_isLineAllEven_verticalFiberSet_of_affineEquiv_heptagonMinus φ.symm hP_eq T hT hLAE
  · have hP_eq : P = regHexagonSet.map φ.symm.toEquiv.toEmbedding := by
      rw [← hH]
      ext x
      simp
    exact not_isLineAllEven_verticalFiberSet_of_affineEquiv_regHexagon φ.symm hP_eq T hT hLAE

/-- **Eight-line corollary (Section 8)**: if a planar all-even set $A \subset \mathbb{R}^2$ is
not height-rigid, then $n_A(\ell) \ge 8$ for every direction
$\ell \in \mathbb{P}(\mathbb{R}^2)$. -/
theorem eight_le_lineProjectionCount_of_isAllEven_of_not_isHeightRigid
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : IsAllEven A) (hnot : ¬ IsHeightRigid A)
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) : 8 ≤ lineProjectionCount A ℓ := by
  have heven : Even (lineProjectionCount A ℓ) :=
    (isLineAllEven_iff.mp ((isAllEven_finTwo_iff_isLineAllEven A).mp hA)).2 ℓ
  by_contra hlt
  have hle6 : lineProjectionCount A ℓ ≤ 6 := by
    rcases heven with ⟨m, hm⟩
    omega
  exact hnot (isHeightRigid_of_lineProjectionCount_le_six hA ⟨ℓ, hle6⟩)

/-- **Ten-point corollary (Section 8)**: every planar all-even set $A \subset \mathbb{R}^2$ that
is not height-rigid has cardinality at least $10$. -/
theorem ten_le_card_of_isAllEven_of_not_isHeightRigid
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : IsAllEven A) (hnot : ¬ IsHeightRigid A) :
    10 ≤ A.card := by
  classical
  have h4 : 4 ≤ A.card := four_le_card_of_isAllEven hA
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  let ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)
  have h8 : 8 ≤ lineProjectionCount A ℓ :=
    eight_le_lineProjectionCount_of_isAllEven_of_not_isHeightRigid hA hnot ℓ
  have heq : ℓ.submodule.mkQ p = ℓ.submodule.mkQ q :=
    (mkQ_eq_iff_projectivization_mk_eq p q hpq ℓ).mpr rfl
  have himg : ℓ.submodule.mkQ '' (A : Set (EuclideanSpace ℝ (Fin 2))) =
      ℓ.submodule.mkQ '' ((A.erase q : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxq : x = q
      · exact ⟨p, ⟨hpq, hp⟩, hxq ▸ heq⟩
      · exact ⟨x, ⟨hxq, hx⟩, rfl⟩
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hle_sub : lineProjectionCount A ℓ ≤ A.card - 1 := by
    rw [lineProjectionCount_def, himg]
    exact (Set.ncard_image_le (A.erase q).finite_toSet).trans
      ((Set.ncard_coe_finset (A.erase q)).trans_le (by rw [Finset.card_erase_of_mem hq]))
  rcases hA.even_card (by omega) with ⟨m, hm⟩
  omega

end SixLineTheoremSection

/-! ### Section 9: Concluding Implications and Joint Non-Vacuity Witnesses -/

section ConcludingImplications

/-- Restatement of the rigidity reduction: the strong line-all-even conjecture in $\mathbb{R}^3$
holds if and only if every planar all-even set is height-rigid. -/
theorem strongConjecture_iff_allEven_isHeightRigid :
    KalmanovichNivaschLineConjecture ↔
      ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), IsAllEven A → IsHeightRigid A :=
  kalmanovichNivaschLineConjecture_iff_forall_isAllEven_isHeightRigid

/-- If every planar all-even set has a monotonically contagious triangle ($M$), then every planar
all-even set has a contagious triangle ($C$). -/
theorem allEven_monotoneContagious_implies_contagious
    (hM : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      IsAllEven A → HasMonotoneContagiousTriangle A) :
    ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), IsAllEven A → HasContagiousTriangle A :=
  fun A hA ↦ (hM A hA).hasContagiousTriangle

/-- If every planar all-even set has a contagious triangle ($C$), then every planar all-even set
satisfies $3$-direction contagion ($P_3$). -/
theorem allEven_contagious_implies_directionContagion_three
    (hC : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), IsAllEven A → HasContagiousTriangle A) :
    ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), IsAllEven A → HasDirectionContagion A 3 :=
  fun A hA ↦
    (hasContagiousTriangle_iff_hasDirectionContagion_three (noncollinear_of_isAllEven hA)).mp
      (hC A hA)

/-- If for some $k : \mathbb{N}$ every planar all-even set satisfies direction contagion $P_k$,
then both `KalmanovichNivaschLineConjecture` and `SeoaneSepulvedaConjecture` hold. -/
theorem allEven_directionContagion_implies_conjectures {k : ℕ}
    (hPk : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      IsAllEven A → HasDirectionContagion A k) :
    KalmanovichNivaschLineConjecture ∧ SeoaneSepulvedaConjecture := by
  have hstrong : KalmanovichNivaschLineConjecture :=
    kalmanovichNivaschLineConjecture_iff_forall_isAllEven_isHeightRigid.mpr
      fun A hA ↦ isHeightRigid_of_hasDirectionContagion (hPk A hA)
  exact ⟨hstrong, strongConjecture_implies_weakConjecture hstrong⟩

/-- If every planar all-even set has a contagious triangle ($C$), then both
`KalmanovichNivaschLineConjecture` and `SeoaneSepulvedaConjecture` hold. -/
theorem allEven_contagious_implies_conjectures
    (hC : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), IsAllEven A → HasContagiousTriangle A) :
    KalmanovichNivaschLineConjecture ∧ SeoaneSepulvedaConjecture :=
  allEven_directionContagion_implies_conjectures (k := 3)
    (allEven_contagious_implies_directionContagion_three hC)

/-- If every planar all-even set has a monotonically contagious triangle ($M$), then both
`KalmanovichNivaschLineConjecture` and `SeoaneSepulvedaConjecture` hold. -/
theorem allEven_monotoneContagious_implies_conjectures
    (hM : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      IsAllEven A → HasMonotoneContagiousTriangle A) :
    KalmanovichNivaschLineConjecture ∧ SeoaneSepulvedaConjecture :=
  allEven_contagious_implies_conjectures (allEven_monotoneContagious_implies_contagious hM)

/-- Algebraic approach (Section 9): if every non-collinear planar all-even set $A$ of $n$ points
satisfies $\mathrm{rank}\,R(A) = n - 3$, then both `KalmanovichNivaschLineConjecture` and
`SeoaneSepulvedaConjecture` hold. -/
theorem allEven_rank_rigidityMatrix_implies_conjectures
    (hRk : ∀ (n : ℕ) (a : Fin n ↪ R2),
      ¬ Collinear ℝ (ptFinset a : Set R2) →
      IsAllEven (ptFinset a) → (rigidityMatrix a).rank = n - 3) :
    KalmanovichNivaschLineConjecture ∧ SeoaneSepulvedaConjecture := by
  have hstrong : KalmanovichNivaschLineConjecture :=
    kalmanovichNivaschLineConjecture_iff_rank_rigidityMatrix.mpr hRk
  exact ⟨hstrong, strongConjecture_implies_weakConjecture hstrong⟩

/-- Extending the six-line theorem to arbitrary even bounds $2b$ on the minimum occupied
parallel-line count settles both `KalmanovichNivaschLineConjecture` and
`SeoaneSepulvedaConjecture` (since any all-even set $A$ satisfies $n_A(\ell) \le |A|$). -/
theorem allEven_even_lineBound_implies_conjectures
    (hBound : ∀ (b : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))),
      IsAllEven A →
      (∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), lineProjectionCount A ℓ ≤ 2 * b) →
      IsHeightRigid A) :
    KalmanovichNivaschLineConjecture ∧ SeoaneSepulvedaConjecture := by
  have hstrong : KalmanovichNivaschLineConjecture := by
    rw [kalmanovichNivaschLineConjecture_iff_forall_isAllEven_isHeightRigid]
    intro A hA
    obtain ⟨b, hb⟩ := hA.even_card (by omega)
    have hu : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro h0
      have hz := congrArg (· (0 : Fin 2)) h0
      simp at hz
    let ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Projectivization.mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) hu
    refine hBound b A hA ⟨ℓ, ?_⟩
    calc lineProjectionCount A ℓ ≤ A.card := lineProjectionCount_le_card A ℓ
      _ = 2 * b := by omega
  exact ⟨hstrong, strongConjecture_implies_weakConjecture hstrong⟩

/-- The horizontal projection of the infinite family `gridAk k` uses at most $4$ (hence at most
$6$) parallel lines. -/
theorem gridAk_exists_lineProjectionCount_le_six (k : ℕ) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), lineProjectionCount (gridAk k) ℓ ≤ 6 := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hu : u ≠ 0 := by
    intro h0
    have hz := congrArg (· (0 : Fin 2)) h0
    simp [u] at hz
  let ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)) := Projectivization.mk ℝ u hu
  let qMap := ℓ.submodule.mkQ
  have hker : ∀ x y : ℤ, qMap (intPt (x, y)) = qMap (intPt (0, y)) := by
    intro x y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Projectivization.submodule_mk, Submodule.mem_span_singleton]
    refine ⟨(x : ℝ), ?_⟩
    ext i
    fin_cases i
    · simp [u]
    · simp [u]
  let Y : Set (EuclideanSpace ℝ (Fin 2) ⧸ ℓ.submodule) :=
    {qMap (intPt (0, -1)), qMap (intPt (0, 0)), qMap (intPt (0, 1)), qMap (intPt (0, 2))}
  have himg_sub : qMap '' (gridAk k : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Y := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Finset.mem_coe, gridAk_def, mem_intPtSet_iff] at ha
    rcases ha with ⟨r, hr, rfl⟩
    have hr2 : r.2 = -1 ∨ r.2 = 0 ∨ r.2 = 1 ∨ r.2 = 2 := by
      rcases mem_gridAkInt_iff.mp hr with
        ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl <;> simp
    have hq_eq : qMap (intPt r) = qMap (intPt (0, r.2)) := by
      simpa using hker r.1 r.2
    rw [hq_eq]
    rcases hr2 with h | h | h | h <;> simp [Y, h]
  have hY_fin : Y.Finite := by
    simp only [Y]
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  have hY_card : Y.ncard ≤ 4 := by
    dsimp only [Y]
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Set.ncard_singleton _).le
  refine ⟨ℓ, ?_⟩
  rw [lineProjectionCount_def]
  exact (Set.ncard_le_ncard himg_sub hY_fin).trans (hY_card.trans (by omega))

/-- **Joint non-vacuity witness on the infinite family $A_k$ ($k \ge 1$)**: every $A_k$ satisfies
$|A_k| = 10k + 10 \ge 20$, `IsAllEven`, non-collinearity, all contagion properties $M$, $C$,
$P_3$, the six-line hypothesis $\exists \ell,\, n_{A_k}(\ell) \le 6$, and height-rigidity derived
directly via `isHeightRigid_of_lineProjectionCount_le_six`. -/
theorem gridAk_joint_witness {k : ℕ} (hk : 1 ≤ k) :
    (gridAk k).card = 10 * k + 10 ∧
    IsAllEven (gridAk k) ∧
    ¬ Collinear ℝ (gridAk k : Set (EuclideanSpace ℝ (Fin 2))) ∧
    HasMonotoneContagiousTriangle (gridAk k) ∧
    HasContagiousTriangle (gridAk k) ∧
    HasDirectionContagion (gridAk k) 3 ∧
    (∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), lineProjectionCount (gridAk k) ℓ ≤ 6) ∧
    IsHeightRigid (gridAk k) := by
  have hcard := card_gridAk hk
  have hAE := isAllEven_gridAk hk
  have hnc := noncollinear_of_isAllEven hAE
  have hM := hasMonotoneContagiousTriangle_gridAk hk
  have hC := hM.hasContagiousTriangle
  have hP3 := (hasContagiousTriangle_iff_hasDirectionContagion_three hnc).mp hC
  have h6 := gridAk_exists_lineProjectionCount_le_six k
  have hHR := isHeightRigid_of_lineProjectionCount_le_six hAE h6
  exact ⟨hcard, hAE, hnc, hM, hC, hP3, h6, hHR⟩

end ConcludingImplications

end Papers.arxiv_2610_38864
