module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.MixedHessian
public import Papers.arxiv_2609_17082.Prelims

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Framework for Probabilistic Communication Lower Bounds (§1, §5)

This module formalizes the real and complex probabilistic lower-bound frameworks of Section 5 and
Theorems 1.4 & 1.5 of `arXiv:2609.17082` under standard Lean axioms:

* **Real framework (§5.1, Theorem 1.4, Remark 5.7)**:
  * **Claim 5.2 (`claim:containment`, `main.tex:1361-1366`)**: `claim_containment_real`.
  * **Theorem 5.1 (`thm:framework-R`, `main.tex:1344-1353`)**: `framework_real`.
  * **Theorem 5.5 (`thm:framework-R-mixed-hessian`, `main.tex:1426-1436`)**:
    `framework_real_mixed_hessian`.
  * **Theorem 1.4 (`thm:framework-R-threshold`, `main.tex:247-260, 1440-1479`)**:
    `framework_real_threshold`.
  * **Remark 5.7 (`main.tex:1481-1487`)**: `framework_real_strictThreshold`.
* **Complex framework (§5.2, Theorem 1.5)**:
  * **Claim 5.9 (`clm:select-protocol`, `main.tex:1508-1531`)**:
    `exists_protocol_accepts_on_zariskiOpen_and_rejects_outside`.
  * **Claim 5.10 (`clm:reject-path`, `main.tex:1539-1552`)**: `generic_nonzero_path_rejects`.
  * **Claim 5.11 (`claim:F-div-Gk`, `main.tex:1554-1568`)**: `irreducible_dvd_genericPathProd`.
  * **Theorem 5.8 (`thm:framework-C`, `main.tex:1493-1571`)**: `framework_complex`.
  * **Theorem 5.12 (`thm:framework-C-mixed-hessian`, `main.tex:1576-1589`)**:
    `framework_complex_mixed_hessian`.
  * **Theorem 1.5 (`thm:framework-C-hypersurface`, `main.tex:272-284, 1593-1596`)**:
    `framework_complex_hypersurface`.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators Matrix Topology
open Set Filter MvPolynomial

/-! ### Bipartite Transcript Prefixes and Composed Testing Polynomials (§5.1, §5.2) -/

/-- Chronological bipartite polynomial transcript prefix of length `m = r₁ + r₂` recording Alice's
and Bob's message polynomials along a path from the root. -/
structure BipartitePrefix (F : Type*) [CommSemiring F] (n m : ℕ) where
  /-- Number of Alice messages in the prefix. -/
  r₁ : ℕ
  /-- Number of Bob messages in the prefix. -/
  r₂ : ℕ
  /-- Total prefix length identity `r₁ + r₂ = m`. -/
  sum_eq : r₁ + r₂ = m
  /-- Alice's message polynomials. -/
  a : Fin r₁ → MvPolynomial (Fin n) F
  /-- Bob's message polynomials. -/
  b : Fin r₂ → MvPolynomial (Fin n) F
  /-- Chronological index routing into `Fin r₁ ⊕ Fin r₂`. -/
  idx : Fin m → Fin r₁ ⊕ Fin r₂

/-- Empty bipartite prefix at the root (`m = 0`). -/
@[expose] def BipartitePrefix.empty (F : Type*) [CommSemiring F] (n : ℕ) :
    BipartitePrefix F n 0 where
  r₁ := 0
  r₂ := 0
  sum_eq := rfl
  a := Fin.elim0
  b := Fin.elim0
  idx := Fin.elim0

/-- Append one message polynomial from speaker `sp` to a `BipartitePrefix`. -/
@[expose] def BipartitePrefix.snoc {F : Type*} [CommSemiring F] {n m : ℕ}
    (pref : BipartitePrefix F n m) (sp : Party) (msg : MvPolynomial (Fin n) F) :
    BipartitePrefix F n (m + 1) :=
  match sp with
  | .alice =>
    { r₁ := pref.r₁ + 1
      r₂ := pref.r₂
      sum_eq := by have := pref.sum_eq; omega
      a := Fin.snoc pref.a msg
      b := pref.b
      idx := Fin.snoc
        (fun k ↦ match pref.idx k with
          | Sum.inl i => Sum.inl i.castSucc
          | Sum.inr j => Sum.inr j)
        (Sum.inl (Fin.last pref.r₁)) }
  | .bob =>
    { r₁ := pref.r₁
      r₂ := pref.r₂ + 1
      sum_eq := by have := pref.sum_eq; omega
      a := pref.a
      b := Fin.snoc pref.b msg
      idx := Fin.snoc
        (fun k ↦ match pref.idx k with
          | Sum.inl i => Sum.inl i
          | Sum.inr j => Sum.inr j.castSucc)
        (Sum.inr (Fin.last pref.r₂)) }

/-- Bipartite polynomial tuple `Fin m → F[X, Y]` corresponding to `pref`. -/
@[expose] noncomputable def BipartitePrefix.polyTuple {F : Type*} [CommSemiring F] {n m : ℕ}
    (pref : BipartitePrefix F n m) : Fin m → MvPolynomial (Fin n ⊕ Fin n) F :=
  fun k ↦ Sum.elim
    (fun i ↦ MvPolynomial.rename Sum.inl (pref.a i))
    (fun j ↦ MvPolynomial.rename Sum.inr (pref.b j))
    (pref.idx k)

/-- Composed bipartite testing polynomial $g_v(X, Y) = P_v(h_{v,1}(X, Y), \dots, h_{v,m}(X, Y))$. -/
@[expose] noncomputable def BipartitePrefix.composeTest {F : Type*} [CommSemiring F] {n m : ℕ}
    (pref : BipartitePrefix F n m) (test : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  MvPolynomial.aeval pref.polyTuple test

/-- Every composed testing polynomial at prefix length `m` has `polyCommComplexity ≤ m`. -/
theorem BipartitePrefix.polyCommComplexity_composeTest_le {F : Type*} [CommSemiring F] {n m : ℕ}
    (pref : BipartitePrefix F n m) (test : MvPolynomial (Fin m) F) :
    polyCommComplexity (pref.composeTest test) ≤ m :=
  (polyCommComplexity_le_of_repr
    { a := pref.a
      b := pref.b
      P := MvPolynomial.rename pref.idx test
      eq_comp := by
        rw [MvPolynomial.aeval_rename]
        rfl }).trans_eq pref.sum_eq

/-- Evaluation of `pref.composeTest test` at `u` equals evaluation of `test` at the realized
transcript `(k ↦ evalXY (pref.polyTuple k) u)`. -/
theorem BipartitePrefix.evalXY_composeTest {F : Type*} [CommSemiring F] {n m : ℕ}
    (pref : BipartitePrefix F n m) (test : MvPolynomial (Fin m) F)
    (u : (Fin n → F) × (Fin n → F)) :
    evalXY (pref.composeTest test) u =
      MvPolynomial.eval (fun k ↦ evalXY (pref.polyTuple k) u) test := by
  dsimp [composeTest]
  exact evalXY_aeval _ _ _

theorem BipartitePrefix.evalXY_polyTuple_snoc {F : Type*} [CommSemiring F] {n m : ℕ}
    (pref : BipartitePrefix F n m) (sp : Party) (msg : MvPolynomial (Fin n) F)
    (u : (Fin n → F) × (Fin n → F)) :
    (fun k ↦ evalXY ((pref.snoc sp msg).polyTuple k) u) =
      Fin.snoc (fun k ↦ evalXY (pref.polyTuple k) u)
        (match sp with
          | .alice => MvPolynomial.eval u.1 msg
          | .bob => MvPolynomial.eval u.2 msg) := by
  ext k
  rcases Fin.eq_castSucc_or_eq_last k with ⟨k₀, rfl⟩ | rfl
  · cases sp <;>
    · simp only [BipartitePrefix.snoc, BipartitePrefix.polyTuple, Fin.snoc_castSucc]
      rcases hidx : pref.idx k₀ with i | j <;> simp
  · cases sp <;> simp [BipartitePrefix.snoc, BipartitePrefix.polyTuple]

/-- Any ring with an irreducible multivariate polynomial over a field must have at least one
variable (`1 ≤ n`). -/
private theorem one_le_of_irreducible_bipartite {F : Type*} [Field F] {n : ℕ}
    {p : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p) : 1 ≤ n := by
  by_contra hn0
  have h0 : n = 0 := by omega
  subst h0
  let e := MvPolynomial.isEmptyRingEquiv F (Fin 0 ⊕ Fin 0)
  have hu : IsUnit (e p) :=
    IsUnit.mk0 (e p) (fun hz ↦ hp.ne_zero (e.injective (hz.trans (map_zero e).symm)))
  exact hp.not_isUnit (by simpa using hu.map e.symm.toRingHom)

/-- Maximal-power UFD factorization `g = F ^ m * H` with `1 ≤ m` and `¬ (F ∣ H)` when
`Irreducible F` divides `g ≠ 0`. -/
private theorem exists_pow_mul_not_dvd_of_dvd {F : Type*} [Field F] {n : ℕ}
    {p g : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p) (hg0 : g ≠ 0) (hdvd : p ∣ g) :
    ∃ (m : ℕ) (H : MvPolynomial (Fin n ⊕ Fin n) F),
      1 ≤ m ∧ ¬ (p ∣ H) ∧ g = p ^ m * H := by
  classical
  let R := MvPolynomial (Fin n ⊕ Fin n) F
  suffices ∀ k : ℕ, ∀ M : R, M ≠ 0 → (UniqueFactorizationMonoid.factors M).card ≤ k →
      p ∣ M → ∃ (m : ℕ) (H : R), 1 ≤ m ∧ ¬ (p ∣ H) ∧ M = p ^ m * H by
    exact this (UniqueFactorizationMonoid.factors g).card g hg0 le_rfl hdvd
  intro k
  induction k with
  | zero =>
    intro M hM0 hcard hpm
    rw [Nat.le_zero, Multiset.card_eq_zero] at hcard
    have hunit : IsUnit M := by
      have ha := UniqueFactorizationMonoid.factors_prod hM0
      rw [hcard, Multiset.prod_zero] at ha
      rcases ha with ⟨u, hu⟩
      rw [← hu, one_mul]
      exact u.isUnit
    exact absurd (isUnit_of_dvd_unit hpm hunit) hp.not_isUnit
  | succ k ih =>
    intro M hM0 hcard ⟨q, hMq⟩
    have hq0 : q ≠ 0 := fun h0 ↦ hM0 (by rw [hMq, h0, mul_zero])
    by_cases hpq : p ∣ q
    · have hfac := UniqueFactorizationMonoid.factors_mul hp.ne_zero hq0
      rw [← hMq] at hfac
      have hp_card : (UniqueFactorizationMonoid.factors p).card = 1 :=
        UniqueFactorizationMonoid.card_factors_of_irreducible hp
      have hcard_eq : (UniqueFactorizationMonoid.factors M).card =
          1 + (UniqueFactorizationMonoid.factors q).card := by
        have := Multiset.card_eq_card_of_rel hfac
        rwa [Multiset.card_add, hp_card] at this
      obtain ⟨m', H, hm', hpH, hqH⟩ := ih q hq0 (by linarith [hcard, hcard_eq]) hpq
      refine ⟨m' + 1, H, by omega, hpH, ?_⟩
      rw [hMq, hqH, pow_succ, mul_assoc, mul_left_comm p]
    · exact ⟨1, q, le_rfl, hpq, by rw [pow_one, hMq]⟩

private theorem prime_dvd_list_prod {R : Type*} [CommSemiring R] {p : R} (hp : Prime p) :
    ∀ L : List R, p ∣ L.prod → ∃ g ∈ L, p ∣ g
  | [], hdvd => absurd (isUnit_of_dvd_one (by simpa using hdvd)) hp.not_isUnit
  | hd :: tl, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨hd, List.mem_cons_self, h1⟩
    · obtain ⟨g, hgL, hfg⟩ := prime_dvd_list_prod hp tl h2
      exact ⟨g, List.mem_cons_of_mem hd hgL, hfg⟩

/-! ### Section 5.1: Probabilistic Lower Bound Framework Over $\mathbb{R}$ (`main.tex:1335-1487`) -/

/-- List of all nonzero composed testing polynomials occurring at internal nodes of a
`RealProtocolTree`. -/
@[expose] noncomputable def RealProtocolTree.nonzeroTestPolys {n : ℕ} :
    ∀ {m : ℕ}, RealProtocolTree n m → BipartitePrefix ℝ n m →
      List (MvPolynomial (Fin n ⊕ Fin n) ℝ)
  | _, .leaf _, _ => []
  | _, .node sp msg test ltC eqC gtC, pref =>
    let pref' := pref.snoc sp msg
    let g := pref'.composeTest test
    let children := ltC.nonzeroTestPolys pref' ++ eqC.nonzeroTestPolys pref' ++
      gtC.nonzeroTestPolys pref'
    @ite _ (g = 0) (Classical.propDecidable _) children (g :: children)

/-- Product $G_C = \prod_{v : g_v \neq 0} g_v$ of all nonzero testing polynomials of a
deterministic real protocol `C` (`main.tex:1359`). -/
@[expose] noncomputable def RealDetProtocol.testProd {n : ℕ} (C : RealDetProtocol n) :
    MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  (C.nonzeroTestPolys (BipartitePrefix.empty ℝ n)).prod

private theorem mem_nonzeroTestPolys_spec {n : ℕ} :
    ∀ {m : ℕ} (T : RealProtocolTree n m) (pref : BipartitePrefix ℝ n m)
      {g : MvPolynomial (Fin n ⊕ Fin n) ℝ},
      g ∈ T.nonzeroTestPolys pref → g ≠ 0 ∧ polyCommComplexity g ≤ m + T.cost
  | _, .leaf _, _, _, hmem => by simp [RealProtocolTree.nonzeroTestPolys] at hmem
  | m, .node sp msg test ltC eqC gtC, pref, g, hmem => by
    simp only [RealProtocolTree.nonzeroTestPolys] at hmem
    let pref' := pref.snoc sp msg
    let gv := pref'.composeTest test
    have hchildren (h : g ∈ ltC.nonzeroTestPolys pref' ++ eqC.nonzeroTestPolys pref' ++
        gtC.nonzeroTestPolys pref') :
        g ≠ 0 ∧ polyCommComplexity g ≤
          m + (RealProtocolTree.node sp msg test ltC eqC gtC).cost := by
      simp only [List.mem_append] at h
      rcases h with (hlt | heq) | hgt
      · obtain ⟨hne, hle⟩ := mem_nonzeroTestPolys_spec ltC pref' hlt
        exact ⟨hne, hle.trans (by simp [RealProtocolTree.cost_node]; omega)⟩
      · obtain ⟨hne, hle⟩ := mem_nonzeroTestPolys_spec eqC pref' heq
        exact ⟨hne, hle.trans (by simp [RealProtocolTree.cost_node]; omega)⟩
      · obtain ⟨hne, hle⟩ := mem_nonzeroTestPolys_spec gtC pref' hgt
        exact ⟨hne, hle.trans (by simp [RealProtocolTree.cost_node]; omega)⟩
    split_ifs at hmem with hgv0
    · exact hchildren hmem
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · refine ⟨hgv0, (pref'.polyCommComplexity_composeTest_le test).trans ?_⟩
        simp [RealProtocolTree.cost_node]
      · exact hchildren hrest

/-- Local constancy of `RealProtocolTree.evalFrom` near any point `u` at which none of its nonzero
composed testing polynomials vanish (`main.tex:1375-1378`). -/
private theorem eventually_evalFrom_eq_of_nonzero {n : ℕ} :
    ∀ {m : ℕ} (T : RealProtocolTree n m) (pref : BipartitePrefix ℝ n m)
      {u : (Fin n → ℝ) × (Fin n → ℝ)},
      (∀ g ∈ T.nonzeroTestPolys pref, evalXY g u ≠ 0) →
      ∀ᶠ z in 𝓝 u,
        T.evalFrom (fun k ↦ evalXY (pref.polyTuple k) z) z =
          T.evalFrom (fun k ↦ evalXY (pref.polyTuple k) u) u
  | _, .leaf _, _, _, _ => Filter.Eventually.of_forall fun _ ↦ rfl
  | _, .node sp msg test ltC eqC gtC, pref, u, hnz => by
    let pref' := pref.snoc sp msg
    let gv := pref'.composeTest test
    have hstep := fun w ↦ (pref.evalXY_polyTuple_snoc sp msg w).symm
    have htest_val := fun w ↦ (pref'.evalXY_composeTest test w).symm
    by_cases hgv0 : gv = 0
    · have hchild : ∀ g ∈ eqC.nonzeroTestPolys pref', evalXY g u ≠ 0 := by
        intro g hg
        apply hnz g
        simp [RealProtocolTree.nonzeroTestPolys, pref', gv, hgv0, hg]
      filter_upwards [eventually_evalFrom_eq_of_nonzero eqC pref' hchild] with z hz
      rw [RealProtocolTree.evalFrom_node, RealProtocolTree.evalFrom_node]
      dsimp only
      cases sp <;>
      · rw [hstep z, hstep u, htest_val z, htest_val u]
        simp only [gv, hgv0, evalXY_zero, lt_self_iff_false, ↓reduceIte]
        exact hz
    · have hgu_ne : evalXY gv u ≠ 0 := by
        apply hnz gv
        simp [RealProtocolTree.nonzeroTestPolys, pref', gv, hgv0]
      have hcont := continuous_evalXY gv
      rcases lt_or_gt_of_ne hgu_ne with hlt | hgt
      · have hchild : ∀ g ∈ ltC.nonzeroTestPolys pref', evalXY g u ≠ 0 := by
          intro g hg
          apply hnz g
          simp [RealProtocolTree.nonzeroTestPolys, pref', gv, hgv0, hg]
        have hev_lt : ∀ᶠ z in 𝓝 u, evalXY gv z < 0 :=
          (isOpen_lt hcont continuous_const).mem_nhds hlt
        filter_upwards [hev_lt, eventually_evalFrom_eq_of_nonzero ltC pref' hchild] with z hz1 hz2
        rw [RealProtocolTree.evalFrom_node, RealProtocolTree.evalFrom_node]
        dsimp only
        cases sp <;>
        · rw [hstep z, hstep u, htest_val z, htest_val u]
          simp only [show pref'.composeTest test = gv from rfl, hz1, hlt, ↓reduceIte]
          exact hz2
      · have hchild : ∀ g ∈ gtC.nonzeroTestPolys pref', evalXY g u ≠ 0 := by
          intro g hg
          apply hnz g
          simp [RealProtocolTree.nonzeroTestPolys, pref', gv, hgv0, hg]
        have hev_gt : ∀ᶠ z in 𝓝 u, 0 < evalXY gv z :=
          (isOpen_lt continuous_const hcont).mem_nhds hgt
        filter_upwards [hev_gt, eventually_evalFrom_eq_of_nonzero gtC pref' hchild] with z hz1 hz2
        rw [RealProtocolTree.evalFrom_node, RealProtocolTree.evalFrom_node]
        dsimp only
        cases sp <;>
        · rw [hstep z, hstep u, htest_val z, htest_val u]
          simp only [show pref'.composeTest test = gv from rfl, not_lt.mpr hz1.le, ne_of_gt hz1,
            not_lt.mpr hgt.le, ne_of_gt hgt, ↓reduceIte]
          exact hz2

/-- **Claim 5.2 (`claim:containment`, `main.tex:1361-1366`)**: for any bounded-error probabilistic
protocol `P` recognizing $S \subseteq \mathbb{R}^n \times \mathbb{R}^n$, every boundary point
$u \in \partial S$ lies in $V(G_i)$ for some $i \in \{1, \dots, N\}$. -/
theorem claim_containment_real {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {P : RealProbProtocol n} (hP : P.recognizesBoundedError S) :
    euclideanBoundaryXY S ⊆
      ⋃ i : Fin P.numProtocols, zeroSetXY (RealDetProtocol.testProd (P.protocols i)) := by
  intro u hu
  by_contra hnot
  simp only [mem_iUnion, mem_zeroSetXY, not_exists] at hnot
  have hev_i (i : Fin P.numProtocols) :
      ∀ᶠ z in 𝓝 u, (P.protocols i).eval z = (P.protocols i).eval u := by
    have hnz : ∀ g ∈ (P.protocols i).nonzeroTestPolys (BipartitePrefix.empty ℝ n),
        evalXY g u ≠ 0 := by
      intro g hg hgu0
      apply hnot i
      rw [RealDetProtocol.testProd]
      have hdvd : g ∣ ((P.protocols i).nonzeroTestPolys (BipartitePrefix.empty ℝ n)).prod :=
        List.dvd_prod hg
      rcases hdvd with ⟨q, hq⟩
      rw [hq, evalXY_mul, hgu0, zero_mul]
    have hev := eventually_evalFrom_eq_of_nonzero (P.protocols i) (BipartitePrefix.empty ℝ n) hnz
    filter_upwards [hev] with z hz
    rw [(P.protocols i).eval_eq_evalFrom_of_eq _ z, (P.protocols i).eval_eq_evalFrom_of_eq _ u]
    exact hz
  have hev_all : ∀ᶠ z in 𝓝 u, ∀ i : Fin P.numProtocols,
      (P.protocols i).eval z = (P.protocols i).eval u :=
    eventually_all.mpr hev_i
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev_all
  -- Note `euclBallXY u r ⊆ Metric.ball u r`.
  have heucl_sub : euclBallXY u r ⊆ Metric.ball u r := by
    intro v hv
    rw [mem_euclBallXY] at hv
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hs1 : 0 ≤ ∑ k : Fin n, (v.1 k - u.1 k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ l : Fin n, (v.2 l - u.2 l) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨dist_pi_lt_iff hr |>.mpr fun i ↦ ?_, dist_pi_lt_iff hr |>.mpr fun j ↦ ?_⟩
    · have hle : (v.1 i - u.1 i) ^ 2 ≤
          (∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2 :=
        le_add_of_le_of_nonneg
          (Finset.single_le_sum (f := fun k : Fin n ↦ (v.1 k - u.1 k) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) hs2
      have habs : |v.1 i - u.1 i| ≤
          Real.sqrt ((∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
      simpa [Real.dist_eq] using habs.trans_lt hv
    · have hle : (v.2 j - u.2 j) ^ 2 ≤
          (∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2 :=
        le_add_of_nonneg_of_le hs1
          (Finset.single_le_sum (f := fun l : Fin n ↦ (v.2 l - u.2 l) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      have habs : |v.2 j - u.2 j| ≤
          Real.sqrt ((∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
      simpa [Real.dist_eq] using habs.trans_lt hv
  obtain ⟨⟨zIn, hzInB, hzInS⟩, ⟨zOut, hzOutB, hzOutSc⟩⟩ := hu r hr
  have hIn_eq := hball (heucl_sub hzInB)
  have hOut_eq := hball (heucl_sub hzOutB)
  have hprob_in : (2 : ℝ) / 3 ≤
      ∑ i : Fin P.numProtocols, if (P.protocols i).eval u = true then P.weights i else 0 := by
    refine (hP zIn).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [iff_true_right hzInS, hIn_eq i]
  have hprob_out : (2 : ℝ) / 3 ≤
      ∑ i : Fin P.numProtocols, if (P.protocols i).eval u = false then P.weights i else 0 := by
    refine (hP zOut).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hzOut_not : zOut ∉ S := hzOutSc
    simp only [iff_false_right hzOut_not, Bool.not_eq_true, hOut_eq i]
  have hsum1 :
      (∑ i : Fin P.numProtocols, if (P.protocols i).eval u = true then P.weights i else 0) +
        (∑ i : Fin P.numProtocols, if (P.protocols i).eval u = false then P.weights i else 0) =
      1 := by
    rw [← Finset.sum_add_distrib, ← P.sum_weights]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases (P.protocols i).eval u <;> simp
  linarith

/-- Finite-union dimension bound for bipartite polynomial zero sets over $\mathbb{R}$. -/
private theorem semialgebraicDimXY_biUnion_zeroSetXY_le {ι : Type*} (I : Finset ι) {n : ℕ}
    (p : ι → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (q : ι → MvPolynomial (Fin n ⊕ Fin n) ℝ) (d : WithBot ℕ∞)
    (hle : ∀ i ∈ I, semialgebraicDimXY (zeroSetXY (p i) ∩ zeroSetXY (q i)) ≤ d) :
    semialgebraicDimXY (⋃ i ∈ I, (zeroSetXY (p i) ∩ zeroSetXY (q i))) ≤ d := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp
  | insert a I ha ih =>
    have hunion :
        (⋃ i ∈ insert a I, (zeroSetXY (p i) ∩ zeroSetXY (q i))) =
          (zeroSetXY (p a) ∩ zeroSetXY (q a)) ∪
            (⋃ i ∈ I, (zeroSetXY (p i) ∩ zeroSetXY (q i))) := by
      simp
    rw [hunion, semialgebraicDimXY_union (isSemialgebraicXY_zeroSetXY_inter (p a) (q a))]
    exact max_le (hle a (Finset.mem_insert_self a I))
      (ih (fun b hb ↦ hle b (Finset.mem_insert_of_mem hb)))

/-- Shared core of Theorems 5.1 & 5.5: some individual nonzero testing polynomial $g$ in `P` has
`F ∣ g` and `polyCommComplexity g ≤ P.cost`. -/
private theorem exists_dvd_nonzeroTestPoly_real {n : ℕ}
    {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {F : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hF : Irreducible F)
    (hdim : semialgebraicDimXY (euclideanBoundaryXY S ∩ zeroSetXY F) =
      ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    {P : RealProbProtocol n} (hP : P.recognizesBoundedError S) :
    ∃ g : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      g ≠ 0 ∧ F ∣ g ∧ polyCommComplexity g ≤ P.cost := by
  have hn : 1 ≤ n := one_le_of_irreducible_bipartite hF
  -- First show `F` divides `testProd (P.protocols i)` for some `i`.
  have hex_i : ∃ i : Fin P.numProtocols, F ∣ RealDetProtocol.testProd (P.protocols i) := by
    by_contra hall_ndvd
    push Not at hall_ndvd
    have hcont := claim_containment_real hP
    have hsub : euclideanBoundaryXY S ∩ zeroSetXY F ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin P.numProtocols)),
          (zeroSetXY F ∩ zeroSetXY (RealDetProtocol.testProd (P.protocols i))) := by
      intro u ⟨huB, huF⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcont huB)
      exact mem_biUnion (Finset.mem_univ i) ⟨huF, hi⟩
    have hle_dim :
        semialgebraicDimXY (euclideanBoundaryXY S ∩ zeroSetXY F) ≤
          ((2 * n - 2 : ℕ) : WithBot ℕ∞) := by
      refine (semialgebraicDimXY_mono hsub).trans ?_
      exact semialgebraicDimXY_biUnion_zeroSetXY_le Finset.univ
        (fun _ ↦ F) (fun i ↦ RealDetProtocol.testProd (P.protocols i)) _
        (fun i _ ↦ semialgebraicDimXY_zeroSetXY_inter_le hn hF (hall_ndvd i))
    rw [hdim] at hle_dim
    change ((2 * n - 1 : ℕ) : WithBot ℕ∞) ≤ ((2 * n - 2 : ℕ) : WithBot ℕ∞) at hle_dim
    rw [Nat.cast_le] at hle_dim
    omega
  obtain ⟨i₀, hdvd_prod⟩ := hex_i
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  obtain ⟨g, hg_mem, hFg⟩ := prime_dvd_list_prod hF_prime _ hdvd_prod
  obtain ⟨hg0, hg_cost⟩ := mem_nonzeroTestPolys_spec (P.protocols i₀)
    (BipartitePrefix.empty ℝ n) hg_mem
  refine ⟨g, hg0, hFg, hg_cost.trans ?_⟩
  rw [zero_add]
  exact Finset.le_sup (f := fun i : Fin P.numProtocols ↦ (P.protocols i).cost) (Finset.mem_univ i₀)

/-- **Theorem 5.1 (`thm:framework-R`, `main.tex:1344-1353`)**: if $F \in \mathbb{R}[X, Y]$ is
irreducible, $\dim(\partial S \cap V(F)) = 2n - 1$, and $F \nmid R_F$, then
$\mathrm{PCC}_{\mathbb{R}}(S) \ge 2n$. -/
theorem framework_real {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {F : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hF : Irreducible F)
    (hdim : semialgebraicDimXY (euclideanBoundaryXY S ∩ zeroSetXY F) =
      ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    (hRF : ¬ (F ∣ borderedHessianDet F)) :
    (2 * n : ℕ∞) ≤ pccReal S := by
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨g, hg0, hFg, hg_cost⟩ := exists_dvd_nonzeroTestPoly_real hF hdim hP
  obtain ⟨m, H, hm, hFH, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hF hg0 hFg
  have hlb := polyCommComplexity_pow_mul_ge_two_mul_n hF hRF hm hFH
  exact_mod_cast hlb.trans hg_cost

/-- **Theorem 5.5 (`thm:framework-R-mixed-hessian`, `main.tex:1426-1436`)**: if $F \in
\mathbb{R}[X, Y]$ is irreducible, $\dim(\partial S \cap V(F)) = 2n - 1$, and some $r \times r$ minor
of $\mathsf{H}_{X|Y}(F)$ ($1 \le r \le n$) is not divisible by $F$, then
$\mathrm{PCC}_{\mathbb{R}}(S) \ge 2(r - 2)$. -/
theorem framework_real_mixed_hessian {n r : ℕ}
    {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {F : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hF : Irreducible F)
    (hdim : semialgebraicDimXY (euclideanBoundaryXY S ∩ zeroSetXY F) =
      ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    (rowIdx colIdx : Fin r → Fin n)
    (hminor : ¬ (F ∣ ((mixedHessianPoly F).submatrix rowIdx colIdx).det)) :
    (2 * (r - 2) : ℕ∞) ≤ pccReal S := by
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨g, hg0, hFg, hg_cost⟩ := exists_dvd_nonzeroTestPoly_real hF hdim hP
  obtain ⟨m, H, hm, hFH, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hF hg0 hFg
  have hrank := rank_mixedHessianPoly_mul_pow_ge_nat hF rowIdx colIdx hminor hm hFH
  have hlb : 2 * (r - 2) ≤ polyCommComplexity (F ^ m * H) :=
    (Nat.mul_le_mul_left 2 hrank).trans
      (two_mul_rank_mixedHessianPoly_le_polyCommComplexity (F ^ m * H))
  exact_mod_cast hlb.trans hg_cost

/-- Nonvanishing of $R_F(u)$ implies $\nabla F(u) \neq 0$ (`main.tex:1449-1453`). -/
theorem exists_pderiv_ne_zero_of_borderedHessianDet_ne_zero {F_field : Type*}
    [CommRing F_field] {n : ℕ} {p : MvPolynomial (Fin n ⊕ Fin n) F_field}
    {u : (Fin n → F_field) × (Fin n → F_field)}
    (hRp : evalXY (borderedHessianDet p) u ≠ 0) :
    ∃ k : Fin n ⊕ Fin n, evalXY (MvPolynomial.pderiv k p) u ≠ 0 := by
  by_contra hall0
  push Not at hall0
  apply hRp
  rw [evalXY_borderedHessianDet]
  refine Matrix.det_eq_zero_of_column_eq_zero (Sum.inr ()) fun r ↦ ?_
  rcases r with i | w
  · simp only [Matrix.map_apply, borderedHessianMatrix_inl_inr]
    exact hall0 (Sum.inl i)
  · cases w
    simp only [Matrix.map_apply, borderedHessianMatrix_inr_inr, evalXY_zero]

/-- Shared boundary-dimension verification $\dim(\partial S_{\le/<}(F) \cap V(F)) = 2n - 1$ when
$F(u) = 0$ and $\partial_{z_k} F(u) \neq 0$ (`main.tex:1454-1478`). -/
theorem semialgebraicDimXY_boundary_threshold_eq {n : ℕ}
    {F : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hF0 : F ≠ 0)
    {u₀ : (Fin n → ℝ) × (Fin n → ℝ)} (hu₀F : evalXY F u₀ = 0)
    {k₀ : Fin n ⊕ Fin n} (hgrad : evalXY (MvPolynomial.pderiv k₀ F) u₀ ≠ 0) :
    semialgebraicDimXY (euclideanBoundaryXY (thresholdSetXY F) ∩ zeroSetXY F) =
        ((2 * n - 1 : ℕ) : WithBot ℕ∞) ∧
      semialgebraicDimXY (euclideanBoundaryXY (strictThresholdSetXY F) ∩ zeroSetXY F) =
        ((2 * n - 1 : ℕ) : WithBot ℕ∞) := by
  -- Transfer to `Fin (2 * n) → ℝ` via `xyEquivFin2n ℝ n`.
  let eIdx := sumFinEquivFin2n n
  let p : MvPolynomial (Fin (2 * n)) ℝ := MvPolynomial.renameEquiv ℝ eIdx F
  have hp0 : p ≠ 0 := fun h0 ↦ hF0 ((MvPolynomial.renameEquiv ℝ eIdx).injective
    (h0.trans (map_zero _).symm))
  let x₀ : Fin (2 * n) → ℝ := xyEquivFin2n ℝ n u₀
  let i₀ : Fin (2 * n) := eIdx k₀
  have heval_p (w : (Fin n → ℝ) × (Fin n → ℝ)) :
      MvPolynomial.eval (xyEquivFin2n ℝ n w) p = evalXY F w :=
    eval_renameEquiv_sumFinEquivFin2n F w
  have hx₀_zero : x₀ ∈ zeroSet p := by
    rw [mem_zeroSet, heval_p u₀]; exact hu₀F
  have hgrad_p : MvPolynomial.eval x₀ (gradPoly p i₀) ≠ 0 := by
    rw [eval_gradPoly]
    dsimp [p, i₀, x₀, eIdx]
    rw [pderiv_renameEquiv, eval_renameEquiv_sumFinEquivFin2n]
    exact hgrad
  -- Choose open ball `B = Metric.ball x₀ δ` on which `∂_{i₀} p` has constant strict sign.
  have hcont_der : Continuous (fun x : Fin (2 * n) → ℝ ↦ MvPolynomial.eval x (gradPoly p i₀)) :=
    MvPolynomial.continuous_eval (gradPoly p i₀)
  have h2n_pos : 1 ≤ 2 * n := by have := i₀.isLt; omega
  obtain ⟨δ, hδ, hB_sign⟩ :
      ∃ δ : ℝ, 0 < δ ∧
        ((∀ x ∈ Metric.ball x₀ δ, 0 < MvPolynomial.eval x (gradPoly p i₀)) ∨
         (∀ x ∈ Metric.ball x₀ δ, MvPolynomial.eval x (gradPoly p i₀) < 0)) := by
    rcases lt_or_gt_of_ne hgrad_p with hlt | hgt
    · obtain ⟨δ, hδ, hb⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_lt hcont_der continuous_const).mem_nhds hlt)
      exact ⟨δ, hδ, Or.inr hb⟩
    · obtain ⟨δ, hδ, hb⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hcont_der).mem_nhds hgt)
      exact ⟨δ, hδ, Or.inl hb⟩
  let B := Metric.ball x₀ δ
  have hdim_local : TauCeti.semialgebraicDim (zeroSet p ∩ B) =
      ((2 * n - 1 : ℕ) : WithBot ℕ∞) :=
    semialgebraicDim_zeroSet_inter_isOpen_eq hp0 Metric.isOpen_ball hx₀_zero
      (Metric.mem_ball_self hδ) hgrad_p
  -- Directional strict sign-change lemma at any `z ∈ zeroSet p ∩ B`:
  have hopp (z : Fin (2 * n) → ℝ) (hz : z ∈ zeroSet p ∩ B) (r : ℝ) (hr : 0 < r) :
      ∃ zNeg zPos : Fin (2 * n) → ℝ,
        zNeg ∈ Metric.ball z r ∧ zPos ∈ Metric.ball z r ∧
        MvPolynomial.eval zNeg p < 0 ∧ 0 < MvPolynomial.eval zPos p := by
    obtain ⟨δz, hδz, hsubB⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hz.2)
    let t : ℝ := min r δz / 2
    have ht_pos : 0 < t := half_pos (lt_min hr hδz)
    have ht_lt_r : t < r := (half_lt_self (lt_min hr hδz)).trans_le (min_le_left _ _)
    have ht_lt_δz : t < δz := (half_lt_self (lt_min hr hδz)).trans_le (min_le_right _ _)
    let γ (s : ℝ) : Fin (2 * n) → ℝ := Function.update z i₀ (z i₀ + s)
    have hγ_ball_z {s : ℝ} (hs : |s| ≤ t) : γ s ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro j
      by_cases hji : j = i₀
      · subst hji; simp only [γ, Function.update_self, Real.dist_eq, add_sub_cancel_left]; linarith
      · simp [γ, hji, hr]
    have hγ_in_B {s : ℝ} (hs : |s| ≤ t) : γ s ∈ B := by
      apply hsubB
      rw [Metric.mem_ball, dist_pi_lt_iff hδz]
      intro j
      by_cases hji : j = i₀
      · subst hji; simp only [γ, Function.update_self, Real.dist_eq, add_sub_cancel_left]; linarith
      · simp [γ, hji, hδz]
    have hhasDeriv (s : ℝ) :
        HasDerivAt (fun s' ↦ MvPolynomial.eval (γ s') p)
          (MvPolynomial.eval (γ s) (gradPoly p i₀)) s :=
      hasDerivAt_eval_update p z i₀ s
    have hγ0 : MvPolynomial.eval (γ 0) p = 0 := by
      have h0 : γ 0 = z := by ext j; by_cases h : j = i₀ <;> simp [γ, h]
      rw [h0]; exact hz.1
    -- Apply Lagrange MVT on `[0, t]` and `[-t, 0]`.
    have hcont_on_pos : ContinuousOn (fun s ↦ MvPolynomial.eval (γ s) p) (Set.Icc 0 t) :=
      fun s _ ↦ (hhasDeriv s).continuousAt.continuousWithinAt
    have hcont_on_neg : ContinuousOn (fun s ↦ MvPolynomial.eval (γ s) p) (Set.Icc (-t) 0) :=
      fun s _ ↦ (hhasDeriv s).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, h_mvt₁⟩ := exists_hasDerivAt_eq_slope (fun s ↦ MvPolynomial.eval (γ s) p)
      (fun s ↦ MvPolynomial.eval (γ s) (gradPoly p i₀)) ht_pos hcont_on_pos
      (fun s _ ↦ hhasDeriv s)
    obtain ⟨c₂, hc₂, h_mvt₂⟩ := exists_hasDerivAt_eq_slope (fun s ↦ MvPolynomial.eval (γ s) p)
      (fun s ↦ MvPolynomial.eval (γ s) (gradPoly p i₀)) (neg_lt_zero.mpr ht_pos) hcont_on_neg
      (fun s _ ↦ hhasDeriv s)
    rw [hγ0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at h_mvt₁
    rw [hγ0, zero_sub, sub_neg_eq_add, zero_add, eq_div_iff ht_pos.ne'] at h_mvt₂
    have hc₁_B : γ c₁ ∈ B := hγ_in_B (by rw [abs_of_pos hc₁.1]; exact hc₁.2.le)
    have hc₂_B : γ c₂ ∈ B := hγ_in_B (by rw [abs_of_neg hc₂.2]; linarith [hc₂.1])
    rcases hB_sign with hpos_der | hneg_der
    · refine ⟨γ (-t), γ t,
        hγ_ball_z (by simp [abs_of_pos ht_pos]),
        hγ_ball_z (by simp [abs_of_pos ht_pos]), ?_, ?_⟩
      · have hd2 := hpos_der (γ c₂) hc₂_B
        nlinarith
      · have hd1 := hpos_der (γ c₁) hc₁_B
        nlinarith
    · refine ⟨γ t, γ (-t),
        hγ_ball_z (by simp [abs_of_pos ht_pos]),
        hγ_ball_z (by simp [abs_of_pos ht_pos]), ?_, ?_⟩
      · have hd1 := hneg_der (γ c₁) hc₁_B
        nlinarith
      · have hd2 := hneg_der (γ c₂) hc₂_B
        nlinarith
  -- Transfer `zeroSet p ∩ B ⊆ frontier {≤ 0}` and `⊆ frontier {< 0}` back to `ℝ^n × ℝ^n`!
  let hHomeo : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₜ (Fin (2 * n) → ℝ) :=
    { toFun := xyEquivFin2n ℝ n
      invFun := (xyEquivFin2n ℝ n).symm
      left_inv := (xyEquivFin2n ℝ n).left_inv
      right_inv := (xyEquivFin2n ℝ n).right_inv
      continuous_toFun := continuous_pi fun idx ↦ by
        obtain ⟨w, rfl⟩ := (sumFinEquivFin2n n).surjective idx
        rcases w with i | j
        · have hfn : (fun u : (Fin n → ℝ) × (Fin n → ℝ) ↦
              xyEquivFin2n ℝ n u (sumFinEquivFin2n n (Sum.inl i))) = fun u ↦ u.1 i := by
            funext u; simp
          rw [hfn]; exact (continuous_apply (A := fun _ ↦ ℝ) i).comp continuous_fst
        · have hfn : (fun u : (Fin n → ℝ) × (Fin n → ℝ) ↦
              xyEquivFin2n ℝ n u (sumFinEquivFin2n n (Sum.inr j))) = fun u ↦ u.2 j := by
            funext u; simp
          rw [hfn]; exact (continuous_apply (A := fun _ ↦ ℝ) j).comp continuous_snd
      continuous_invFun :=
        (continuous_pi fun i ↦ continuous_apply (A := fun _ ↦ ℝ)
          (sumFinEquivFin2n n (Sum.inl i))).prodMk
        (continuous_pi fun j ↦ continuous_apply (A := fun _ ↦ ℝ)
          (sumFinEquivFin2n n (Sum.inr j))) }
  have hHomeo_coe (w : (Fin n → ℝ) × (Fin n → ℝ)) : hHomeo w = xyEquivFin2n ℝ n w := rfl
  have himg_le : xyEquivFin2n ℝ n '' thresholdSetXY F = {x | MvPolynomial.eval x p ≤ 0} := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨(xyEquivFin2n ℝ n).symm x, ?_, (xyEquivFin2n ℝ n).apply_symm_apply x⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [Set.mem_ofPred, heval_p w]; exact hw
    · change evalXY F _ ≤ 0
      rw [← heval_p ((xyEquivFin2n ℝ n).symm x), (xyEquivFin2n ℝ n).apply_symm_apply]
      exact hx
  have himg_lt : xyEquivFin2n ℝ n '' strictThresholdSetXY F = {x | MvPolynomial.eval x p < 0} := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨(xyEquivFin2n ℝ n).symm x, ?_, (xyEquivFin2n ℝ n).apply_symm_apply x⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [Set.mem_ofPred, heval_p w]; exact hw
    · change evalXY F _ < 0
      rw [← heval_p ((xyEquivFin2n ℝ n).symm x), (xyEquivFin2n ℝ n).apply_symm_apply]
      exact hx
  have himg_zero : xyEquivFin2n ℝ n '' zeroSetXY F = zeroSet p :=
    image_xyEquivFin2n_zeroSetXY F
  have hfront_map (T_set : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
      xyEquivFin2n ℝ n '' (euclideanBoundaryXY T_set ∩ zeroSetXY F) =
        frontier (xyEquivFin2n ℝ n '' T_set) ∩ zeroSet p := by
    have hco : (xyEquivFin2n ℝ n : _ → _) = (hHomeo : _ → _) := funext fun w ↦ (hHomeo_coe w).symm
    rw [euclideanBoundaryXY_eq_frontier, Set.image_inter (xyEquivFin2n ℝ n).injective,
      himg_zero, hco, hHomeo.image_frontier]
  have hsub_le : zeroSet p ∩ B ⊆ frontier {x | MvPolynomial.eval x p ≤ 0} ∩ zeroSet p := by
    intro z hz
    refine ⟨?_, hz.1⟩
    rw [frontier, Set.mem_sdiff, Metric.mem_closure_iff, mem_interior_iff_mem_nhds,
      Metric.mem_nhds_iff]
    refine ⟨fun ε hε ↦ ?_, fun ⟨ε, hε, hball⟩ ↦ ?_⟩
    · obtain ⟨zNeg, _, hzNegB, _, hzNeg, _⟩ := hopp z hz ε hε
      exact ⟨zNeg, hzNeg.le, Metric.mem_ball'.mp hzNegB⟩
    · obtain ⟨_, zPos, _, hzPosB, _, hzPos⟩ := hopp z hz ε hε
      have hle0 : MvPolynomial.eval zPos p ≤ 0 := hball hzPosB
      linarith
  have hsub_lt : zeroSet p ∩ B ⊆ frontier {x | MvPolynomial.eval x p < 0} ∩ zeroSet p := by
    intro z hz
    refine ⟨?_, hz.1⟩
    rw [frontier, Set.mem_sdiff, Metric.mem_closure_iff, mem_interior_iff_mem_nhds,
      Metric.mem_nhds_iff]
    refine ⟨fun ε hε ↦ ?_, fun ⟨ε, hε, hball⟩ ↦ ?_⟩
    · obtain ⟨zNeg, _, hzNegB, _, hzNeg, _⟩ := hopp z hz ε hε
      exact ⟨zNeg, hzNeg, Metric.mem_ball'.mp hzNegB⟩
    · obtain ⟨_, zPos, _, hzPosB, _, hzPos⟩ := hopp z hz ε hε
      have hlt0 : MvPolynomial.eval zPos p < 0 := hball hzPosB
      linarith
  refine ⟨?_, ?_⟩
  · rw [semialgebraicDimXY_eq_of_image_eq (hfront_map _), himg_le]
    refine le_antisymm ?_ (hdim_local ▸ TauCeti.semialgebraicDim_mono hsub_le)
    exact (TauCeti.semialgebraicDim_mono inter_subset_right).trans
      (semialgebraicDim_zeroSet_le h2n_pos hp0)
  · rw [semialgebraicDimXY_eq_of_image_eq (hfront_map _), himg_lt]
    refine le_antisymm ?_ (hdim_local ▸ TauCeti.semialgebraicDim_mono hsub_lt)
    exact (TauCeti.semialgebraicDim_mono inter_subset_right).trans
      (semialgebraicDim_zeroSet_le h2n_pos hp0)

/-- **Theorem 1.4 (`thm:framework-R-threshold`, `main.tex:247-260, 1440-1479`)**: let
$F \in \mathbb{R}[X, Y]$ be irreducible and $S(F) = \{(X, Y) \in \mathbb{R}^n \times \mathbb{R}^n
\mid F(X, Y) \le 0\}$. If there exists $u \in \mathbb{R}^n \times \mathbb{R}^n$ with $F(u) = 0$ and
$R_F(u) \neq 0$, then $\mathrm{PCC}_{\mathbb{R}}(S(F)) \ge 2n$. -/
theorem framework_real_threshold {n : ℕ} {F : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hF : Irreducible F) {u : (Fin n → ℝ) × (Fin n → ℝ)}
    (huF : evalXY F u = 0) (huRF : evalXY (borderedHessianDet F) u ≠ 0) :
    (2 * n : ℕ∞) ≤ pccReal (thresholdSetXY F) := by
  have hRF_ndvd : ¬ (F ∣ borderedHessianDet F) := by
    rintro ⟨q, hq⟩
    apply huRF
    rw [hq, evalXY_mul, huF, zero_mul]
  obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero_of_borderedHessianDet_ne_zero huRF
  have hdim := (semialgebraicDimXY_boundary_threshold_eq hF.ne_zero huF hk₀).1
  exact framework_real hF hdim hRF_ndvd

/-- **Remark 5.7 (`main.tex:1481-1487`)**: strict-threshold counterpart of Theorem 1.4 for
$S_{<0}(F) = \{(X, Y) \in \mathbb{R}^n \times \mathbb{R}^n \mid F(X, Y) < 0\}$. -/
theorem framework_real_strictThreshold {n : ℕ} {F : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hF : Irreducible F) {u : (Fin n → ℝ) × (Fin n → ℝ)}
    (huF : evalXY F u = 0) (huRF : evalXY (borderedHessianDet F) u ≠ 0) :
    (2 * n : ℕ∞) ≤ pccReal (strictThresholdSetXY F) := by
  have hRF_ndvd : ¬ (F ∣ borderedHessianDet F) := by
    rintro ⟨q, hq⟩
    apply huRF
    rw [hq, evalXY_mul, huF, zero_mul]
  obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero_of_borderedHessianDet_ne_zero huRF
  have hdim := (semialgebraicDimXY_boundary_threshold_eq hF.ne_zero huF hk₀).2
  exact framework_real hF hdim hRF_ndvd

/-! ### Section 5.2: Probabilistic Lower Bound Framework Over $\mathbb{C}$ (`main.tex:1489-1596`) -/

/-- Generic all-nonzero-branch leaf value of a `ZeroTestProtocolTree` (following `zeroChild` only
when the composed testing polynomial is identically zero). -/
@[expose] noncomputable def ZeroTestProtocolTree.genericLeafVal {F : Type*} [CommSemiring F]
    {n : ℕ} : ∀ {m : ℕ}, ZeroTestProtocolTree F n m → BipartitePrefix F n m → Bool
  | _, .leaf acc, _ => acc
  | _, .node sp msg test zC nzC, pref =>
    let pref' := pref.snoc sp msg
    @ite _ (pref'.composeTest test = 0) (Classical.propDecidable _)
      (zC.genericLeafVal pref') (nzC.genericLeafVal pref')

/-- List of nonzero composed testing polynomials along the generic path of `T` (`main.tex:1533`). -/
@[expose] noncomputable def ZeroTestProtocolTree.genericPathPolys {F : Type*} [CommSemiring F]
    {n : ℕ} :
    ∀ {m : ℕ}, ZeroTestProtocolTree F n m → BipartitePrefix F n m →
      List (MvPolynomial (Fin n ⊕ Fin n) F)
  | _, .leaf _, _ => []
  | _, .node sp msg test zC nzC, pref =>
    let pref' := pref.snoc sp msg
    let g := pref'.composeTest test
    @ite _ (g = 0) (Classical.propDecidable _)
      (zC.genericPathPolys pref') (g :: nzC.genericPathPolys pref')

/-- Product $G_C = \prod_{i=1}^m T_i$ of nonzero testing polynomials along the generic all-nonzero
path $\pi$ of `C` (`main.tex:1535`). -/
@[expose] noncomputable def ComplexDetProtocol.genericPathProd {n : ℕ} (C : ComplexDetProtocol n) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  (C.genericPathPolys (BipartitePrefix.empty ℂ n)).prod

private theorem genericPathPolys_spec {n : ℕ} :
    ∀ {m : ℕ} (T : ZeroTestProtocolTree ℂ n m) (pref : BipartitePrefix ℂ n m),
      (∀ g ∈ T.genericPathPolys pref, g ≠ 0 ∧ polyCommComplexity g ≤ m + T.cost) ∧
      (T.genericPathPolys pref).prod ≠ 0 ∧
      ∀ u : (Fin n → ℂ) × (Fin n → ℂ),
        evalXY (T.genericPathPolys pref).prod u ≠ 0 →
        T.evalFrom (fun k ↦ evalXY (pref.polyTuple k) u) u = T.genericLeafVal pref
  | _, .leaf acc, _ => by
    simp [ZeroTestProtocolTree.genericPathPolys, ZeroTestProtocolTree.genericLeafVal]
  | m, .node sp msg test zC nzC, pref => by
    let pref' := pref.snoc sp msg
    let gv := pref'.composeTest test
    have hstep (u : (Fin n → ℂ) × (Fin n → ℂ)) :
        Fin.snoc (fun k ↦ evalXY (pref.polyTuple k) u)
          (match sp with
            | .alice => MvPolynomial.eval u.1 msg
            | .bob => MvPolynomial.eval u.2 msg) =
        fun k ↦ evalXY (pref'.polyTuple k) u :=
      (pref.evalXY_polyTuple_snoc sp msg u).symm
    have htest_val (u : (Fin n → ℂ) × (Fin n → ℂ)) :
        MvPolynomial.eval (fun k ↦ evalXY (pref'.polyTuple k) u) test = evalXY gv u :=
      (pref'.evalXY_composeTest test u).symm
    by_cases hgv0 : gv = 0
    · obtain ⟨hmem, hprod_ne, heval⟩ := genericPathPolys_spec zC pref'
      simp only [ZeroTestProtocolTree.genericPathPolys, ZeroTestProtocolTree.genericLeafVal,
        pref', gv, hgv0, ↓reduceIte]
      refine ⟨fun g hg ↦ ?_, hprod_ne, fun u hu ↦ ?_⟩
      · obtain ⟨hg0, hle⟩ := hmem g hg
        exact ⟨hg0, hle.trans (by simp [ZeroTestProtocolTree.cost_node]; omega)⟩
      · rw [ZeroTestProtocolTree.evalFrom_node]
        dsimp only
        cases sp <;>
        · rw [hstep u, htest_val u]
          simp only [gv, hgv0, evalXY_zero, ↓reduceIte]
          exact heval u hu
    · obtain ⟨hmem, hprod_ne, heval⟩ := genericPathPolys_spec nzC pref'
      simp only [ZeroTestProtocolTree.genericPathPolys, ZeroTestProtocolTree.genericLeafVal,
        pref', gv, hgv0, ↓reduceIte, List.prod_cons]
      refine ⟨fun g hg ↦ ?_, mul_ne_zero hgv0 hprod_ne, fun u hu ↦ ?_⟩
      · simp only [List.mem_cons] at hg
        rcases hg with rfl | hrest
        · refine ⟨hgv0, (pref'.polyCommComplexity_composeTest_le test).trans ?_⟩
          simp [ZeroTestProtocolTree.cost_node]
        · obtain ⟨hg0, hle⟩ := hmem g hrest
          exact ⟨hg0, hle.trans (by simp [ZeroTestProtocolTree.cost_node]; omega)⟩
      · rw [evalXY_mul] at hu
        have hgu_ne : evalXY gv u ≠ 0 := left_ne_zero_of_mul hu
        have hrest_ne : evalXY (nzC.genericPathPolys pref').prod u ≠ 0 := right_ne_zero_of_mul hu
        rw [ZeroTestProtocolTree.evalFrom_node]
        dsimp only
        cases sp <;>
        · rw [hstep u, htest_val u]
          simp only [hgu_ne, ↓reduceIte]
          exact heval u hrest_ne

/-- Similarly, generic path of `T` restricted to an irreducible hypersurface $V(F)$: follow
`zeroChild` when $F \mid g_v$, and `nonzeroChild` when $F \nmid g_v$. -/
private noncomputable def hypGenericLeafVal {n : ℕ} (F : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∀ {m : ℕ}, ZeroTestProtocolTree ℂ n m → BipartitePrefix ℂ n m → Bool
  | _, .leaf acc, _ => acc
  | _, .node sp msg test zC nzC, pref =>
    let pref' := pref.snoc sp msg
    @ite _ (F ∣ pref'.composeTest test) (Classical.propDecidable _)
      (hypGenericLeafVal F zC pref') (hypGenericLeafVal F nzC pref')

private noncomputable def hypGenericProd {n : ℕ} (F : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∀ {m : ℕ}, ZeroTestProtocolTree ℂ n m → BipartitePrefix ℂ n m →
      MvPolynomial (Fin n ⊕ Fin n) ℂ
  | _, .leaf _, _ => 1
  | _, .node sp msg test zC nzC, pref =>
    let pref' := pref.snoc sp msg
    let g := pref'.composeTest test
    @ite _ (F ∣ g) (Classical.propDecidable _)
      (hypGenericProd F zC pref') (g * hypGenericProd F nzC pref')

private theorem hypGenericProd_spec {n : ℕ} {F : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hF : Irreducible F) :
    ∀ {m : ℕ} (T : ZeroTestProtocolTree ℂ n m) (pref : BipartitePrefix ℂ n m),
      ¬ (F ∣ hypGenericProd F T pref) ∧
      ∀ u ∈ zeroSetXY F, evalXY (hypGenericProd F T pref) u ≠ 0 →
        T.evalFrom (fun k ↦ evalXY (pref.polyTuple k) u) u = hypGenericLeafVal F T pref
  | _, .leaf _, _ =>
    ⟨fun hd ↦ hF.not_isUnit (isUnit_of_dvd_one hd), fun _ _ _ ↦ rfl⟩
  | _, .node sp msg test zC nzC, pref => by
    have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
    let pref' := pref.snoc sp msg
    let gv := pref'.composeTest test
    have hstep (u : (Fin n → ℂ) × (Fin n → ℂ)) :
        Fin.snoc (fun k ↦ evalXY (pref.polyTuple k) u)
          (match sp with
            | .alice => MvPolynomial.eval u.1 msg
            | .bob => MvPolynomial.eval u.2 msg) =
        fun k ↦ evalXY (pref'.polyTuple k) u :=
      (pref.evalXY_polyTuple_snoc sp msg u).symm
    have htest_val (u : (Fin n → ℂ) × (Fin n → ℂ)) :
        MvPolynomial.eval (fun k ↦ evalXY (pref'.polyTuple k) u) test = evalXY gv u :=
      (pref'.evalXY_composeTest test u).symm
    by_cases hFgv : F ∣ gv
    · obtain ⟨hndvd, heval⟩ := hypGenericProd_spec hF zC pref'
      simp only [hypGenericProd, hypGenericLeafVal, pref', gv, hFgv, ↓reduceIte]
      refine ⟨hndvd, fun u huF hu_nz ↦ ?_⟩
      rcases hFgv with ⟨q, hq⟩
      have hgv_u : evalXY gv u = 0 := by rw [hq, evalXY_mul, show evalXY F u = 0 from huF, zero_mul]
      rw [ZeroTestProtocolTree.evalFrom_node]
      dsimp only
      cases sp <;>
      · rw [hstep u, htest_val u]
        simp only [hgv_u, ↓reduceIte]
        exact heval u huF hu_nz
    · obtain ⟨hndvd, heval⟩ := hypGenericProd_spec hF nzC pref'
      simp only [hypGenericProd, hypGenericLeafVal, pref', gv, hFgv, ↓reduceIte]
      refine ⟨fun hd ↦ (hF_prime.dvd_or_dvd hd).elim hFgv hndvd, fun u huF hu_nz ↦ ?_⟩
      rw [evalXY_mul] at hu_nz
      have hgu_ne : evalXY gv u ≠ 0 := left_ne_zero_of_mul hu_nz
      have hrest_ne : evalXY (hypGenericProd F nzC pref') u ≠ 0 := right_ne_zero_of_mul hu_nz
      rw [ZeroTestProtocolTree.evalFrom_node]
      dsimp only
      cases sp <;>
      · rw [hstep u, htest_val u]
        simp only [hgu_ne, ↓reduceIte]
        exact heval u huF hrest_ne

/-- Dense Zariski-open subsets inside $V(F) \cap S$ and inside $S^c$ for any constructible set $S$
of dimension $2n - 1$ with $V(F) \subseteq \overline{S}$ (`main.tex:1504, 1519`). -/
private theorem exists_zariskiOpen_in_and_out_constructible {n : ℕ}
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsConstructibleSetXY S)
    (hdimS : complexAlgDimXY S = ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    {F : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hF : Irreducible F)
    (hVF_sub : zeroSetXY F ⊆ zariskiClosureXY S) :
    (∃ H_in : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      ¬ (F ∣ H_in) ∧ zeroSetXY F ∩ nonzeroSetXY H_in ⊆ S) ∧
    (∃ H_out : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      H_out ≠ 0 ∧ nonzeroSetXY H_out ⊆ Sᶜ) := by
  let R := MvPolynomial (Fin n ⊕ Fin n) ℂ
  have hn : 1 ≤ n := one_le_of_irreducible_bipartite hF
  let W := xyEquivSum ℂ n '' S
  -- Step 1: `H_out ≠ 0` from `complexAlgDim W = 2n - 1 < 2n`.
  have hex_out : ∃ H_out : R, H_out ≠ 0 ∧ nonzeroSetXY H_out ⊆ Sᶜ := by
    have hI_ne_bot : MvPolynomial.vanishingIdeal ℂ W ≠ ⊥ := by
      intro hbot
      have hdim_eq : complexAlgDimXY S = ((2 * n : ℕ) : WithBot ℕ∞) := by
        rw [complexAlgDimXY_eq_of_vanishingIdeal_eq hbot]
        have h1 : ringKrullDim (R ⧸ (⊥ : Ideal R)) = ringKrullDim R :=
          ringKrullDim_eq_of_ringEquiv (AlgEquiv.quotientBot ℂ R).toRingEquiv
        rw [h1, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field, zero_add]
        have hcard : Nat.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
        rw [hcard]
      rw [hdimS] at hdim_eq
      change ((2 * n - 1 : ℕ) : WithBot ℕ∞) = ((2 * n : ℕ) : WithBot ℕ∞) at hdim_eq
      rw [Nat.cast_inj] at hdim_eq
      omega
    obtain ⟨H_out, hH_mem, hH_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne_bot
    refine ⟨H_out, hH_ne, fun u hu_nz huS ↦ hu_nz ?_⟩
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hH_mem
    simpa using hH_mem (xyEquivSum ℂ n u) (mem_image_of_mem _ huS)
  -- Step 2: `H_in` with `¬ (F ∣ H_in)` and `zeroSetXY F ∩ nonzeroSetXY H_in ⊆ S`.
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  have : (Ideal.span ({F} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hF_prime.ne_zero).mpr hF_prime
  have hvan_VF : MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' zeroSetXY F) =
      Ideal.span {F} := by
    rw [image_xyEquivSum_zeroSetXY_eq_zeroLocus F, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  obtain ⟨m, k, f, g, hW_union⟩ := hS
  let piece (i : Fin m) : Set (Fin n ⊕ Fin n → ℂ) :=
    {z | (∀ j : Fin (k i), MvPolynomial.eval z (f i j) = 0) ∧ MvPolynomial.eval z (g i) ≠ 0}
  change W = ⋃ i : Fin m, piece i at hW_union
  -- Some `piece i₀` has `xyEquivSum '' zeroSetXY F ⊆ zariskiClosure ℂ (piece i₀)`.
  have hex_i0 : ∃ i₀ : Fin m,
      xyEquivSum ℂ n '' zeroSetXY F ⊆ MvPolynomial.zariskiClosure ℂ (piece i₀) := by
    by_contra hall_not
    push Not at hall_not
    have hex_q (i : Fin m) : ∃ q : R, q ∈ MvPolynomial.vanishingIdeal ℂ (piece i) ∧ ¬ (F ∣ q) := by
      by_contra hno
      push Not at hno
      apply hall_not i
      intro z hz
      rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
      intro q hq
      have hFq : F ∣ q := hno q hq
      have hq_mem : q ∈ MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' zeroSetXY F) := by
        rw [hvan_VF, Ideal.mem_span_singleton]; exact hFq
      exact MvPolynomial.mem_vanishingIdeal_iff.mp hq_mem z hz
    choose q hq_van hq_ndvd using hex_q
    let Q : R := ∏ i : Fin m, q i
    have hQ_van_W : Q ∈ MvPolynomial.vanishingIdeal ℂ W := by
      rw [MvPolynomial.mem_vanishingIdeal_iff, hW_union]
      intro z hz
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
      rw [MvPolynomial.aeval_eq_eval, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa [MvPolynomial.aeval_eq_eval] using
        MvPolynomial.mem_vanishingIdeal_iff.mp (hq_van i) z hzi
    have hQ_van_VF : Q ∈ MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' zeroSetXY F) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro z ⟨u, huF, rfl⟩
      have hu_bar : u ∈ zariskiClosureXY S := hVF_sub huF
      obtain ⟨z', hz'_bar, hz'_eq⟩ := hu_bar
      have hz'_eq2 : z' = xyEquivSum ℂ n u :=
        (xyEquivSum ℂ n).symm.injective (hz'_eq.trans ((xyEquivSum ℂ n).symm_apply_apply u).symm)
      rw [← hz'_eq2]
      rw [MvPolynomial.zariskiClosure_apply] at hz'_bar
      exact MvPolynomial.mem_zeroLocus_iff.mp hz'_bar Q hQ_van_W
    rw [hvan_VF, Ideal.mem_span_singleton] at hQ_van_VF
    obtain ⟨i, _, hFi⟩ := (Prime.dvd_finsetProd_iff hF_prime _).mp hQ_van_VF
    exact hq_ndvd i hFi
  obtain ⟨i₀, hi₀_closure⟩ := hex_i0
  have hf_zero_on_VF (j : Fin (k i₀)) (z : Fin n ⊕ Fin n → ℂ)
      (hz : z ∈ xyEquivSum ℂ n '' zeroSetXY F) :
      MvPolynomial.eval z (f i₀ j) = 0 := by
    have hmem_van : f i₀ j ∈ MvPolynomial.vanishingIdeal ℂ (piece i₀) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro w hw
      simpa [MvPolynomial.aeval_eq_eval] using hw.1 j
    have hz_cl := hi₀_closure hz
    rw [MvPolynomial.zariskiClosure_apply] at hz_cl
    simpa [MvPolynomial.aeval_eq_eval] using
      MvPolynomial.mem_zeroLocus_iff.mp hz_cl (f i₀ j) hmem_van
  have hg_ndvd : ¬ (F ∣ g i₀) := by
    intro hFg
    obtain ⟨H_out, hH_out_ne, hH_out_Sc⟩ := hex_out
    have hH_in_van : H_out ∈ MvPolynomial.vanishingIdeal ℂ (piece i₀) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hzW : z ∈ W := by rw [hW_union]; exact mem_iUnion.mpr ⟨i₀, hz⟩
      obtain ⟨u, huS, rfl⟩ := hzW
      by_contra hnz
      have hu_nz : u ∈ nonzeroSetXY H_out := by
        rw [mem_nonzeroSetXY]
        simpa using hnz
      exact hH_out_Sc hu_nz huS
    have hex_Q0 : ∃ (d : ℕ) (Q₀ : R), ¬ (F ∣ Q₀) ∧ H_out = F ^ d * Q₀ := by
      by_cases hFH : F ∣ H_out
      · obtain ⟨d, Q₀, _, hnd, heq⟩ := exists_pow_mul_not_dvd_of_dvd hF hH_out_ne hFH
        exact ⟨d, Q₀, hnd, heq⟩
      · exact ⟨0, H_out, hFH, by simp⟩
    obtain ⟨d, Q₀, hFQ₀, hH_fac⟩ := hex_Q0
    have hQ₀_van : Q₀ ∈ MvPolynomial.vanishingIdeal ℂ (piece i₀) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hHz : MvPolynomial.eval z H_out = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using
          MvPolynomial.mem_vanishingIdeal_iff.mp hH_in_van z hz
      rw [hH_fac, map_mul, map_pow] at hHz
      have hFz_ne : MvPolynomial.eval z F ≠ 0 := by
        intro hFz0
        rcases hFg with ⟨q, hq⟩
        exact hz.2 (by rw [hq, map_mul, hFz0, zero_mul])
      have hQ0z := (mul_eq_zero.mp hHz).resolve_left (pow_ne_zero d hFz_ne)
      simpa [MvPolynomial.aeval_eq_eval] using hQ0z
    have hQ₀_VF : Q₀ ∈ MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' zeroSetXY F) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hz_cl := hi₀_closure hz
      rw [MvPolynomial.zariskiClosure_apply] at hz_cl
      exact MvPolynomial.mem_zeroLocus_iff.mp hz_cl Q₀ hQ₀_van
    rw [hvan_VF, Ideal.mem_span_singleton] at hQ₀_VF
    exact hFQ₀ hQ₀_VF
  refine ⟨⟨g i₀, hg_ndvd, fun u ⟨huF, hug⟩ ↦ ?_⟩, hex_out⟩
  have hzu : xyEquivSum ℂ n u ∈ W := by
    rw [hW_union]
    refine mem_iUnion.mpr ⟨i₀, ⟨fun j ↦ hf_zero_on_VF j _ (mem_image_of_mem _ huF), ?_⟩⟩
    rw [mem_nonzeroSetXY] at hug
    simpa using hug
  obtain ⟨u', hu'S, hu'_eq⟩ := hzu
  rwa [← (xyEquivSum ℂ n).injective hu'_eq]

/-- **Claims 5.9 & 5.10 (`clm:select-protocol` & `clm:reject-path`, `main.tex:1508-1552`)**: for any
probabilistic protocol `P` recognizing a constructible set $S \subseteq \mathbb{C}^n \times
\mathbb{C}^n$ of dimension $2n - 1$ with $V(F) \subseteq \overline{S}$ ($F$ irreducible), there
exists a deterministic protocol $C_k$ in the support of `P` that accepts a dense Zariski-open
subset $V(F) \cap D(G_{k,F})$ of $V(F)$ (`¬ (F ∣ G_{k,F})`) and rejects every input $u \in D(G_k)$
following its generic all-nonzero path. -/
theorem exists_protocol_accepts_on_zariskiOpen_and_rejects_outside {n : ℕ}
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsConstructibleSetXY S)
    (hdimS : complexAlgDimXY S = ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    {F : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hF : Irreducible F)
    (hVF_sub : zeroSetXY F ⊆ zariskiClosureXY S)
    {P : ComplexProbProtocol n} (hP : P.recognizesBoundedError S) :
    ∃ (k : Fin P.numProtocols) (H_acc : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      ¬ (F ∣ H_acc) ∧
      (∀ u ∈ zeroSetXY F ∩ nonzeroSetXY H_acc, (P.protocols k).eval u = true) ∧
      (∀ u ∈ nonzeroSetXY (ComplexDetProtocol.genericPathProd (P.protocols k)),
        (P.protocols k).eval u = false) := by
  classical
  obtain ⟨⟨H_in, hF_Hin, hIn_sub⟩, ⟨H_out, hHout_ne, hOut_sub⟩⟩ :=
    exists_zariskiOpen_in_and_out_constructible hS hdimS hF hVF_sub
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  have : (Ideal.span ({F} : Set (MvPolynomial (Fin n ⊕ Fin n) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime hF_prime.ne_zero).mpr hF_prime
  -- Pick a single generic point `u_in ∈ V(F)` outside `H_in` and all `hypGenericProd F (C_j)`.
  let prodHyp : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    H_in * ∏ j : Fin P.numProtocols,
      hypGenericProd F (P.protocols j) (BipartitePrefix.empty ℂ n)
  have hF_not_dvd_prodHyp : ¬ (F ∣ prodHyp) := by
    intro hd
    rcases hF_prime.dvd_or_dvd hd with h1 | h2
    · exact hF_Hin h1
    · obtain ⟨j, _, hFj⟩ := (Prime.dvd_finsetProd_iff hF_prime _).mp h2
      exact (hypGenericProd_spec hF (P.protocols j) (BipartitePrefix.empty ℂ n)).1 hFj
  obtain ⟨uIn, huIn_F, huIn_nz⟩ :
      ∃ uIn : (Fin n → ℂ) × (Fin n → ℂ), uIn ∈ zeroSetXY F ∧ evalXY prodHyp uIn ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hvan : prodHyp ∈ MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' zeroSetXY F) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro z ⟨u, huF, rfl⟩
      simpa using hall0 u huF
    rw [image_xyEquivSum_zeroSetXY_eq_zeroLocus F,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus, Ideal.mem_span_singleton] at hvan
    exact hF_not_dvd_prodHyp hvan
  -- Pick a single generic point `u_out ∈ ℂ^n × ℂ^n` outside `V(H_out)` and all `V(G_j)`.
  let prodOut : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    H_out * ∏ j : Fin P.numProtocols, ComplexDetProtocol.genericPathProd (P.protocols j)
  have hprodOut_ne : prodOut ≠ 0 := by
    refine mul_ne_zero hHout_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    exact (genericPathPolys_spec (P.protocols j) (BipartitePrefix.empty ℂ n)).2.1
  obtain ⟨uOut, huOut_nz⟩ : ∃ uOut : (Fin n → ℂ) × (Fin n → ℂ), evalXY prodOut uOut ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hprodOut_ne
    rw [MvPolynomial.funext_iff]
    intro z
    simpa using hall0 ((xyEquivSum ℂ n).symm z)
  -- Averaging argument of Claim 5.9: `∑ μ_j A_j ≥ 2/3` and `∑ μ_j B_j ≥ 2/3`.
  have huIn_S : uIn ∈ S := by
    apply hIn_sub
    refine ⟨huIn_F, ?_⟩
    dsimp [prodHyp] at huIn_nz
    rw [evalXY_mul] at huIn_nz
    exact left_ne_zero_of_mul huIn_nz
  have huOut_notS : uOut ∉ S := by
    apply hOut_sub
    dsimp [prodOut] at huOut_nz
    rw [evalXY_mul] at huOut_nz
    exact left_ne_zero_of_mul huOut_nz
  let A_bool (j : Fin P.numProtocols) : Bool :=
    hypGenericLeafVal F (P.protocols j) (BipartitePrefix.empty ℂ n)
  let B_bool (j : Fin P.numProtocols) : Bool :=
    !(ZeroTestProtocolTree.genericLeafVal (P.protocols j) (BipartitePrefix.empty ℂ n))
  have huIn_eval (j : Fin P.numProtocols) : (P.protocols j).eval uIn = A_bool j := by
    dsimp [prodHyp] at huIn_nz
    rw [evalXY_mul, evalXY_prod] at huIn_nz
    have hj_nz : evalXY (hypGenericProd F (P.protocols j) (BipartitePrefix.empty ℂ n)) uIn ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul huIn_nz) j (Finset.mem_univ j)
    have hspec := (hypGenericProd_spec hF (P.protocols j) (BipartitePrefix.empty ℂ n)).2
      uIn huIn_F hj_nz
    rw [(P.protocols j).eval_eq_evalFrom_of_eq _ uIn]
    exact hspec
  have huOut_eval (j : Fin P.numProtocols) : (!(P.protocols j).eval uOut) = B_bool j := by
    dsimp [prodOut] at huOut_nz
    rw [evalXY_mul, evalXY_prod] at huOut_nz
    have hj_nz : evalXY (ComplexDetProtocol.genericPathProd (P.protocols j)) uOut ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul huOut_nz) j (Finset.mem_univ j)
    have hspec := (genericPathPolys_spec (P.protocols j) (BipartitePrefix.empty ℂ n)).2.2
      uOut hj_nz
    have hev : (P.protocols j).eval uOut =
        ZeroTestProtocolTree.genericLeafVal (P.protocols j) (BipartitePrefix.empty ℂ n) := by
      rw [(P.protocols j).eval_eq_evalFrom_of_eq _ uOut]
      exact hspec
    rw [hev]
  have hsumA :
      (2 : ℝ) / 3 ≤ ∑ j : Fin P.numProtocols, if A_bool j = true then P.weights j else 0 := by
    refine (hP uIn).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [iff_true_right huIn_S, huIn_eval j]
  have hsumB' :
      (2 : ℝ) / 3 ≤ ∑ j : Fin P.numProtocols, if B_bool j = true then P.weights j else 0 := by
    refine (hP uOut).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [iff_false_right huOut_notS, Bool.not_eq_true]
    rw [← huOut_eval j]
    cases (P.protocols j).eval uOut <;> simp
  obtain ⟨k, hAk, hBk⟩ : ∃ k : Fin P.numProtocols, A_bool k = true ∧ B_bool k = true := by
    by_contra hnone
    push Not at hnone
    have hle1 :
        (∑ j : Fin P.numProtocols, if A_bool j = true then P.weights j else 0) +
          (∑ j : Fin P.numProtocols, if B_bool j = true then P.weights j else 0) ≤ 1 := by
      rw [← Finset.sum_add_distrib, ← P.sum_weights]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hw := (P.weights_pos j).le
      by_cases hA : A_bool j = true
      · have hB : B_bool j ≠ true := hnone j hA
        simp [hA, hB]
      · by_cases hB : B_bool j = true <;> simp [hA, hB, hw]
    linarith
  refine ⟨k, hypGenericProd F (P.protocols k) (BipartitePrefix.empty ℂ n),
    (hypGenericProd_spec hF (P.protocols k) (BipartitePrefix.empty ℂ n)).1,
    fun u ⟨huF, hu_nz⟩ ↦ ?_, fun u hu_nz ↦ ?_⟩
  · have hspec := (hypGenericProd_spec hF (P.protocols k) (BipartitePrefix.empty ℂ n)).2
      u huF hu_nz
    rw [(P.protocols k).eval_eq_evalFrom_of_eq _ u, hspec]
    exact hAk
  · have hspec := (genericPathPolys_spec (P.protocols k) (BipartitePrefix.empty ℂ n)).2.2 u hu_nz
    have hleaf_false :
        ZeroTestProtocolTree.genericLeafVal (P.protocols k) (BipartitePrefix.empty ℂ n) = false :=
      by simpa [B_bool] using hBk
    rw [(P.protocols k).eval_eq_evalFrom_of_eq _ u, hspec]
    exact hleaf_false

/-- **Claim 5.10 (`clm:reject-path`, standalone form, `main.tex:1539-1552`)**: if a deterministic
protocol `C` rejects at least one point of $D(G_C)$ (in particular when selected by Claim 5.9),
then `C` rejects every input $u \in D(G_C)$. -/
theorem generic_nonzero_path_rejects {n : ℕ} (C : ComplexDetProtocol n)
    {u₀ : (Fin n → ℂ) × (Fin n → ℂ)}
    (hu₀ : u₀ ∈ nonzeroSetXY (ComplexDetProtocol.genericPathProd C))
    (hrej : C.eval u₀ = false) :
    ∀ u ∈ nonzeroSetXY (ComplexDetProtocol.genericPathProd C), C.eval u = false := by
  intro u hu
  have h1 := (genericPathPolys_spec C (BipartitePrefix.empty ℂ n)).2.2 u₀ hu₀
  have h2 := (genericPathPolys_spec C (BipartitePrefix.empty ℂ n)).2.2 u hu
  rw [C.eval_eq_evalFrom_of_eq _ u, h2, ← h1, ← C.eval_eq_evalFrom_of_eq _ u₀, hrej]

/-- **Claim 5.11 (`claim:F-div-Gk`, `main.tex:1554-1568`)**: if $F \in \mathbb{C}[X, Y]$ is
irreducible, `C` accepts on $V(F) \cap D(H_{\mathrm{acc}})$ with $F \nmid H_{\mathrm{acc}}$, and
`C` rejects on $D(G_C)$, then $F \mid G_C$ (moreover, if $F \nmid G_C$, $\{u \in V(F) \mid
C(u) = \mathrm{true}\}$ would have dimension at most $2n - 2$ by Fact 5.3). -/
theorem irreducible_dvd_genericPathProd {n : ℕ}
    {F H_acc : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hF : Irreducible F)
    (hndvd_acc : ¬ (F ∣ H_acc)) (C : ComplexDetProtocol n)
    (hacc : ∀ u ∈ zeroSetXY F ∩ nonzeroSetXY H_acc, C.eval u = true)
    (hrej : ∀ u ∈ nonzeroSetXY (ComplexDetProtocol.genericPathProd C), C.eval u = false) :
    F ∣ ComplexDetProtocol.genericPathProd C := by
  by_contra hndvd_G
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  have : (Ideal.span ({F} : Set (MvPolynomial (Fin n ⊕ Fin n) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime hF_prime.ne_zero).mpr hF_prime
  have hndvd_prod : ¬ (F ∣ H_acc * ComplexDetProtocol.genericPathProd C) :=
    fun hd ↦ (hF_prime.dvd_or_dvd hd).elim hndvd_acc hndvd_G
  obtain ⟨u, huF, hunz⟩ :
      ∃ u : (Fin n → ℂ) × (Fin n → ℂ),
        u ∈ zeroSetXY F ∧ evalXY (H_acc * ComplexDetProtocol.genericPathProd C) u ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hvan : H_acc * ComplexDetProtocol.genericPathProd C ∈
        MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' zeroSetXY F) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro z ⟨u, huF, rfl⟩
      simpa using hall0 u huF
    rw [image_xyEquivSum_zeroSetXY_eq_zeroLocus F,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus, Ideal.mem_span_singleton] at hvan
    exact hndvd_prod hvan
  rw [evalXY_mul] at hunz
  have ht := hacc u ⟨huF, left_ne_zero_of_mul hunz⟩
  have hf := hrej u (right_ne_zero_of_mul hunz)
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- Shared core of Theorems 5.8 & 5.12 over $\mathbb{C}$: some nonzero testing polynomial $g$ along
the generic path of $C_k$ satisfies $F \mid g$ and `polyCommComplexity g ≤ P.cost`. -/
private theorem exists_dvd_genericPathPoly_complex {n : ℕ}
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsConstructibleSetXY S)
    (hdimS : complexAlgDimXY S = ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    {F : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hF : Irreducible F)
    (hVF_sub : zeroSetXY F ⊆ zariskiClosureXY S)
    {P : ComplexProbProtocol n} (hP : P.recognizesBoundedError S) :
    ∃ g : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      g ≠ 0 ∧ F ∣ g ∧ polyCommComplexity g ≤ P.cost := by
  obtain ⟨k, H_acc, hndvd_acc, hacc, hrej⟩ :=
    exists_protocol_accepts_on_zariskiOpen_and_rejects_outside hS hdimS hF hVF_sub hP
  have hdvd_G := irreducible_dvd_genericPathProd hF hndvd_acc (P.protocols k) hacc hrej
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  obtain ⟨g, hg_mem, hFg⟩ := prime_dvd_list_prod hF_prime _ hdvd_G
  obtain ⟨hg0, hg_cost⟩ :=
    (genericPathPolys_spec (P.protocols k) (BipartitePrefix.empty ℂ n)).1 g hg_mem
  refine ⟨g, hg0, hFg, hg_cost.trans ?_⟩
  rw [zero_add]
  exact Finset.le_sup (f := fun i : Fin P.numProtocols ↦ (P.protocols i).cost) (Finset.mem_univ k)

/-- **Theorem 5.8 (`thm:framework-C`, `main.tex:1493-1571`)**: let $S \subseteq \mathbb{C}^n \times
\mathbb{C}^n$ be a constructible set of dimension $2n - 1$, and let $F \in \mathbb{C}[X, Y]$ be
irreducible with $V(F) \subseteq \overline{S}$ and $F \nmid R_F$. Then
$\mathrm{PCC}_{\mathbb{C}}(S) \ge 2n$. -/
theorem framework_complex {n : ℕ} {S : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hS : IsConstructibleSetXY S)
    (hdimS : complexAlgDimXY S = ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    {F : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hF : Irreducible F)
    (hVF_sub : zeroSetXY F ⊆ zariskiClosureXY S)
    (hRF : ¬ (F ∣ borderedHessianDet F)) :
    (2 * n : ℕ∞) ≤ pccComplex S := by
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨g, hg0, hFg, hg_cost⟩ := exists_dvd_genericPathPoly_complex hS hdimS hF hVF_sub hP
  obtain ⟨m, H, hm, hFH, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hF hg0 hFg
  have hlb := polyCommComplexity_pow_mul_ge_two_mul_n hF hRF hm hFH
  exact_mod_cast hlb.trans hg_cost

/-- **Theorem 5.12 (`thm:framework-C-mixed-hessian`, `main.tex:1576-1589`)**: let $S \subseteq
\mathbb{C}^n \times \mathbb{C}^n$ be a constructible set of dimension $2n - 1$, $F \in
\mathbb{C}[X, Y]$ irreducible with $V(F) \subseteq \overline{S}$, and suppose some $r \times r$
minor of $\mathsf{H}_{X|Y}(F)$ ($1 \le r \le n$) is not divisible by $F$. Then
$\mathrm{PCC}_{\mathbb{C}}(S) \ge 2(r - 2)$. -/
theorem framework_complex_mixed_hessian {n r : ℕ}
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsConstructibleSetXY S)
    (hdimS : complexAlgDimXY S = ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    {F : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hF : Irreducible F)
    (hVF_sub : zeroSetXY F ⊆ zariskiClosureXY S)
    (rowIdx colIdx : Fin r → Fin n)
    (hminor : ¬ (F ∣ ((mixedHessianPoly F).submatrix rowIdx colIdx).det)) :
    (2 * (r - 2) : ℕ∞) ≤ pccComplex S := by
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨g, hg0, hFg, hg_cost⟩ := exists_dvd_genericPathPoly_complex hS hdimS hF hVF_sub hP
  obtain ⟨m, H, hm, hFH, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hF hg0 hFg
  have hrank := rank_mixedHessianPoly_mul_pow_ge_nat hF rowIdx colIdx hminor hm hFH
  have hlb : 2 * (r - 2) ≤ polyCommComplexity (F ^ m * H) :=
    (Nat.mul_le_mul_left 2 hrank).trans
      (two_mul_rank_mixedHessianPoly_le_polyCommComplexity (F ^ m * H))
  exact_mod_cast hlb.trans hg_cost

/-- Every hypersurface $V(F) \subseteq \mathbb{C}^n \times \mathbb{C}^n$ is constructible and closed
under `zariskiClosureXY`. -/
theorem isConstructibleSetXY_zeroSetXY {n : ℕ} (F : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    IsConstructibleSetXY (zeroSetXY F) := by
  refine ⟨1, fun _ ↦ 1, fun _ _ ↦ F, fun _ ↦ 1, ?_⟩
  ext z
  simp only [mem_image, mem_zeroSetXY, mem_iUnion, Set.mem_ofPred_eq, map_one, ne_eq,
    one_ne_zero, not_false_eq_true, and_true]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨0, fun _ ↦ by simpa using hu⟩
  · rintro ⟨_, hz⟩
    exact ⟨(xyEquivSum ℂ n).symm z, by simpa using hz 0, (xyEquivSum ℂ n).apply_symm_apply z⟩

theorem subset_zariskiClosureXY {n : ℕ} (S : Set ((Fin n → ℂ) × (Fin n → ℂ))) :
    S ⊆ zariskiClosureXY S := by
  intro u hu
  refine ⟨xyEquivSum ℂ n u,
    (MvPolynomial.zariskiClosure ℂ).le_closure (xyEquivSum ℂ n '' S) (mem_image_of_mem _ hu), ?_⟩
  exact (xyEquivSum ℂ n).symm_apply_apply u

/-- **Theorem 1.5 (`thm:framework-C-hypersurface`, `main.tex:272-284, 1593-1596`)**: let $F \in
\mathbb{C}[X, Y]$ be irreducible. If there exists $u \in \mathbb{C}^n \times \mathbb{C}^n$ with
$F(u) = 0$ and $R_F(u) \neq 0$, then $\mathrm{PCC}_{\mathbb{C}}(V(F)) \ge 2n$. -/
theorem framework_complex_hypersurface {n : ℕ} {F : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hF : Irreducible F) {u : (Fin n → ℂ) × (Fin n → ℂ)}
    (huF : evalXY F u = 0) (huRF : evalXY (borderedHessianDet F) u ≠ 0) :
    (2 * n : ℕ∞) ≤ pccComplex (zeroSetXY F) := by
  have hRF_ndvd : ¬ (F ∣ borderedHessianDet F) := by
    rintro ⟨q, hq⟩
    apply huRF
    rw [hq, evalXY_mul, huF, zero_mul]
  exact framework_complex (isConstructibleSetXY_zeroSetXY F)
    (complexAlgDimXY_zeroSetXY_of_irreducible hF) hF (subset_zariskiClosureXY (zeroSetXY F))
    hRF_ndvd

end Papers.arxiv_2609_17082
