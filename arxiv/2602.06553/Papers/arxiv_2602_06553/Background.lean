module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Bérczi, "Evolving Ranking
   Functions for Canonical Blow-Ups in Positive Characteristic", arXiv:2602.06553 (v1),
   https://arxiv.org/abs/2602.06553v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.PiLex
public import TauCeti.RingTheory.Ideal.Order
public import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Algebraic Background, Hauser's Kangaroo Jump, and Bounded-Delay Termination

Formalizes Sections 1 and 2 of Gergely Bérczi, *Evolving Ranking Functions for Canonical Blow-Ups
in Positive Characteristic* (`arXiv:2602.06553v1`):

* **Nodal cubic blow-up**: `nodalCubic`, `printedIntroCubic`, `planeBlowupXChart`,
  `nodalCubic_singular_at_origin`, `planeBlowupXChart_nodalCubic`,
  `pderiv_zero_nodalProperTransform`, `nodalProperTransform_gradient_ne_zero`,
  `planeBlowupXChart_printedIntroCubic`, `printedIntroCubic_blowup_ne_claimed_real`.
* **Origin order, coefficient ideals, and monomial phase**:
  `markedIdeal_singularLocus_eq_cosupport`, `originPrime`, `comap_pow_maximalIdeal_originPrime`,
  `natCast_le_orderAt_originPrime_iff`, `orderAt_span_singleton_originPrime_eq`, `coeffIdealV0`,
  `boundaryMonomialIdeal`, `stalk_eq_top_iff_orderAt_originPrime_eq_zero`,
  `orderAt_originPrime_eq_zero_of_eq_top`, `stalk_mul_boundaryMonomialIdeal_eq_iff_orderAt_eq_zero`.
* **Hauser's kangaroo in characteristic $2$**: `kangarooF0`, `kangarooF1`, `kangarooF2`,
  `kangarooF3Raw`, `kangarooF3`, `hauser_kangaroo_shade_jump`.
* **ATW invariant and toroidal descent**: `atwInvariant`, `atwInvariant_two_three_zero`,
  `atwInvariant_two_three_one`, `orderAt_span_X0_sq_X1_cube_originPrime`,
  `toroidal_monomial_chart_order_drop`.
* **Bounded-delay termination**: `runningBest`, `IsBoundedDelayDescent`, `IsBoundedDelayBefore`,
  `runningBest_add_lt_iff_exists_strict_step`, `not_isBoundedDelayDescent_of_wellFoundedLT`,
  `exists_terminal_of_isBoundedDelayBefore`, `wellFoundedLT_lex_nat`,
  `exists_terminal_of_lex_nat_boundedDelay`.
-/

public section
universe u v
namespace Papers.arxiv_2602_06553
open MvPolynomial

/-! ### Nodal Plane Curve Blow-Up -/

/-- The nodal plane cubic $y^2 - x^3 - x^2$ in $(x, y) = (X_0, X_1)$. -/
noncomputable def nodalCubic (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2
/-- Definitional unfolding of `nodalCubic`. -/
theorem nodalCubic_def (R : Type*) [CommRing R] : nodalCubic R = X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2 :=
  (rfl)
/-- The plane cubic $y^2 - x^3 + x^2$ with $+x^2$ sign printed in the introductory example. -/
noncomputable def printedIntroCubic (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  X 1 ^ 2 - X 0 ^ 3 + X 0 ^ 2
/-- Definitional unfolding of `printedIntroCubic`. -/
theorem printedIntroCubic_def (R : Type*) [CommRing R] :
    printedIntroCubic R = X 1 ^ 2 - X 0 ^ 3 + X 0 ^ 2 := (rfl)
/-- Affine $x$-chart substitution $(x, y) \mapsto (x, x t)$ on `MvPolynomial (Fin 2) R`. -/
noncomputable def planeBlowupXChart (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R := aeval ![X 0, X 0 * X 1]
/-- Definitional unfolding of `planeBlowupXChart`. -/
theorem planeBlowupXChart_def (R : Type*) [CommRing R] :
    planeBlowupXChart R = aeval ![X 0, X 0 * X 1] := (rfl)
/-- Action of `planeBlowupXChart` on $X_0$. -/
@[simp] theorem planeBlowupXChart_X_zero (R : Type*) [CommRing R] :
    planeBlowupXChart R (X 0) = X 0 := by simp [planeBlowupXChart]
/-- Action of `planeBlowupXChart` on $X_1$. -/
@[simp] theorem planeBlowupXChart_X_one (R : Type*) [CommRing R] :
    planeBlowupXChart R (X 1) = X 0 * X 1 := by simp [planeBlowupXChart]
/-- The nodal cubic vanishes together with both first partial derivatives at $(0, 0)$. -/
theorem nodalCubic_singular_at_origin (R : Type*) [CommRing R] :
    eval 0 (nodalCubic R) = 0 ∧ ∀ i : Fin 2, eval 0 (pderiv i (nodalCubic R)) = 0 := by
  refine ⟨by simp [nodalCubic], fun i ↦ ?_⟩; fin_cases i <;> simp [nodalCubic]
/-- In the $x$-chart $y = x t$, $y^2 - x^3 - x^2$ factors as $x^2 (t^2 - x - 1)$. -/
theorem planeBlowupXChart_nodalCubic (R : Type*) [CommRing R] :
    planeBlowupXChart R (nodalCubic R) = X 0 ^ 2 * (X 1 ^ 2 - X 0 - 1) := by
  simp only [nodalCubic, map_sub, map_pow, planeBlowupXChart_X_zero, planeBlowupXChart_X_one]; ring
/-- The $x$-partial derivative of the proper transform $t^2 - x - 1$ equals $-1$. -/
theorem pderiv_zero_nodalProperTransform (R : Type*) [CommRing R] :
    pderiv (0 : Fin 2) (X 1 ^ 2 - X 0 - 1 : MvPolynomial (Fin 2) R) = -1 := by simp
/-- Over any field, the proper transform $t^2 - x - 1$ has non-vanishing gradient everywhere. -/
theorem nodalProperTransform_gradient_ne_zero {K : Type*} [Field K] (pt : Fin 2 → K) :
    eval pt (pderiv (0 : Fin 2) (X 1 ^ 2 - X 0 - 1 : MvPolynomial (Fin 2) K)) ≠ 0 := by
  rw [pderiv_zero_nodalProperTransform, map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero
/-- Substituting $y = x t$ into $y^2 - x^3 + x^2$ yields $x^2 (t^2 - x + 1)$. -/
theorem planeBlowupXChart_printedIntroCubic (R : Type*) [CommRing R] :
    planeBlowupXChart R (printedIntroCubic R) = X 0 ^ 2 * (X 1 ^ 2 - X 0 + 1) := by
  simp only [printedIntroCubic, map_add, map_sub, map_pow, planeBlowupXChart_X_zero,
    planeBlowupXChart_X_one]; ring
/-- Over $\mathbb{R}$, the blow-up of $y^2 - x^3 + x^2$ differs from $x^2(t^2 - x - 1)$. -/
theorem printedIntroCubic_blowup_ne_claimed_real :
    planeBlowupXChart ℝ (printedIntroCubic ℝ) ≠ X 0 ^ 2 * (X 1 ^ 2 - X 0 - 1) := by
  intro h; have heval := congrArg (eval ![1, 0]) h
  rw [planeBlowupXChart_printedIntroCubic] at heval
  norm_num [eval_mul, eval_add, eval_sub, eval_pow, eval_X] at heval

/-! ### Origin Vanishing Order, Coefficient Ideals, and Monomial Phase -/

/-- Scheme-level cosupport of a marked ideal $(I, b)$ as $\{p \in Y : b \le \mathrm{ord}_p(I)\}$. -/
theorem markedIdeal_singularLocus_eq_cosupport {Y : AlgebraicGeometry.Scheme.{u}}
    (M : AlgebraicGeometry.MarkedIdeal Y) :
    M.singularLocus = {p : Y | (M.mult : ℕ∞) ≤ M.ideal.orderAt p} :=
  Set.ext fun _ ↦ AlgebraicGeometry.MarkedIdeal.mem_singularLocus_iff
/-- Origin prime of $\mathrm{Spec}\,K[X_i : i \in \sigma]$ cut out by `MvPolynomial.idealOfVars`. -/
noncomputable def originPrime (σ K : Type*) [Field K] : PrimeSpectrum (MvPolynomial σ K) :=
  ⟨MvPolynomial.idealOfVars σ K, inferInstance⟩
/-- Definitional unfolding of `originPrime`. -/
theorem originPrime_def (σ K : Type*) [Field K] :
    originPrime σ K = ⟨MvPolynomial.idealOfVars σ K, inferInstance⟩ := (rfl)
/-- Underlying ideal of `originPrime σ K`. -/
@[simp] theorem originPrime_asIdeal (σ K : Type*) [Field K] :
    (originPrime σ K).asIdeal = MvPolynomial.idealOfVars σ K := (rfl)
private lemma mem_pow_idealOfVars_of_mul_notMem {σ K : Type*} [Field K]
    {s : MvPolynomial σ K} (hs : s ∉ MvPolynomial.idealOfVars σ K) :
    ∀ {m : ℕ} {f : MvPolynomial σ K},
      f * s ∈ MvPolynomial.idealOfVars σ K ^ m → f ∈ MvPolynomial.idealOfVars σ K ^ m
  | 0, _, _ => by simp
  | m + 1, f, hfs => by
      have hs0 : constantCoeff s ≠ 0 := by
        rw [Ne, ← RingHom.mem_ker, MvPolynomial.ker_constantCoeff]; exact hs
      have hfm := mem_pow_idealOfVars_of_mul_notMem hs (Ideal.pow_le_pow_right (Nat.le_succ m) hfs)
      rw [MvPolynomial.mem_pow_idealOfVars_iff']; intro e he
      have hmul := (MvPolynomial.mem_pow_idealOfVars_iff' (m + 1) (f * s)).mp hfs e he
      rw [MvPolynomial.coeff_mul_of_mem_pow_idealOfVars f hfm s (Nat.lt_succ_iff.mp he)] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right hs0
/-- Contracting the $m$-th power of the localized maximal ideal at `originPrime` recovers
`MvPolynomial.idealOfVars σ K ^ m`. -/
theorem comap_pow_maximalIdeal_originPrime (σ K : Type*) [Field K] (m : ℕ) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime (originPrime σ K).asIdeal) ^ m).comap
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime (originPrime σ K).asIdeal)) =
      MvPolynomial.idealOfVars σ K ^ m := by
  let P := (originPrime σ K).asIdeal
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), ← Ideal.map_pow]
  refine le_antisymm ?_ Ideal.le_comap_map; intro f hf
  rw [Ideal.mem_comap,
    IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)] at hf
  rcases hf with ⟨⟨⟨g, hg⟩, ⟨s, hs⟩⟩, hsf⟩
  have hfs : f * s = g := FaithfulSMul.algebraMap_injective (MvPolynomial σ K)
    (Localization.AtPrime P) (by simpa only [map_mul] using hsf)
  exact mem_pow_idealOfVars_of_mul_notMem hs (hfs ▸ hg)
/-- Containment characterization of `I.orderAt (originPrime σ K)` via `idealOfVars σ K ^ m`. -/
theorem natCast_le_orderAt_originPrime_ideal_iff {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {m : ℕ} :
    (m : ℕ∞) ≤ I.orderAt (originPrime σ K) ↔ I ≤ MvPolynomial.idealOfVars σ K ^ m := by
  rw [Ideal.natCast_le_orderAt_iff, Ideal.map_le_iff_le_comap, comap_pow_maximalIdeal_originPrime]
/-- Degree characterization of `(Ideal.span {f}).orderAt (originPrime σ K)`. -/
theorem natCast_le_orderAt_originPrime_iff {σ K : Type*} [Field K]
    {f : MvPolynomial σ K} {m : ℕ} :
    (m : ℕ∞) ≤ (Ideal.span {f}).orderAt (originPrime σ K) ↔
      ∀ e : σ →₀ ℕ, e.degree < m → f.coeff e = 0 := by
  rw [natCast_le_orderAt_originPrime_ideal_iff, Ideal.span_singleton_le_iff_mem,
    MvPolynomial.mem_pow_idealOfVars_iff']
/-- Exact order of `(f)` at $0$ from degree-$< m$ vanishing and a degree-$m$ term. -/
theorem orderAt_span_singleton_originPrime_eq {σ K : Type*} [Field K]
    {f : MvPolynomial σ K} {m : ℕ} (hlow : ∀ e : σ →₀ ℕ, e.degree < m → f.coeff e = 0)
    (hhigh : ∃ e : σ →₀ ℕ, e.degree = m ∧ f.coeff e ≠ 0) :
    (Ideal.span {f}).orderAt (originPrime σ K) = m := by
  refine le_antisymm ?_ (natCast_le_orderAt_originPrime_iff.mpr hlow); by_contra! hlt
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (Ideal.span {f}).orderAt (originPrime σ K) := by
    simpa only [Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff] using hlt
  obtain ⟨e, _, hne⟩ := hhigh; exact hne (natCast_le_orderAt_originPrime_iff.mp hle e (by omega))
private lemma orderAt_span_singleton_originPrime_eq_of_mem {σ K : Type*} [Field K]
    {f : MvPolynomial σ K} {m : ℕ} (hmem : f ∈ MvPolynomial.idealOfVars σ K ^ m)
    {e : σ →₀ ℕ} (hdeg : e.degree = m) (hne : f.coeff e ≠ 0) :
    (Ideal.span {f}).orderAt (originPrime σ K) = m :=
  orderAt_span_singleton_originPrime_eq
    ((MvPolynomial.mem_pow_idealOfVars_iff' m f).mp hmem) ⟨e, hdeg, hne⟩
private lemma X_pow_mem_pow_idealOfVars {σ K : Type*} [CommSemiring K] (i : σ) (a m : ℕ)
    (hma : m ≤ a) : (X i ^ a : MvPolynomial σ K) ∈ MvPolynomial.idealOfVars σ K ^ m :=
  Ideal.pow_le_pow_right hma (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) a)
/-- The vanishing order of `(monomial d 1)` at the origin equals `d.degree`. -/
theorem orderAt_span_monomial_one_originPrime {σ K : Type*} [Field K] (d : σ →₀ ℕ) :
    (Ideal.span {MvPolynomial.monomial d (1 : K)}).orderAt (originPrime σ K) = d.degree := by
  refine orderAt_span_singleton_originPrime_eq_of_mem
    ((MvPolynomial.monomial_mem_pow_idealOfVars_iff d.degree d one_ne_zero).mpr le_rfl) rfl ?_
  classical simp
/-- The vanishing order of `(X i ^ k)` at the origin equals `k`. -/
theorem orderAt_span_X_pow_originPrime {σ K : Type*} [Field K] (i : σ) (k : ℕ) :
    (Ideal.span {(X i ^ k : MvPolynomial σ K)}).orderAt (originPrime σ K) = k := by
  rw [X_pow_eq_monomial, orderAt_span_monomial_one_originPrime, Finsupp.degree_single]
/-- Hypersurface coefficient ideal $\mathrm{Coeff}_{V(x_0)}((f), b)$ via `finSuccEquiv`. -/
noncomputable def coeffIdealV0 {n : ℕ} {K : Type*} [Field K]
    (f : MvPolynomial (Fin (n + 1)) K) (b : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((fun j : Fin b ↦ (MvPolynomial.finSuccEquiv K n f).coeff j) '' Set.univ)
/-- Definitional unfolding of `coeffIdealV0`. -/
theorem coeffIdealV0_def {n : ℕ} {K : Type*} [Field K]
    (f : MvPolynomial (Fin (n + 1)) K) (b : ℕ) :
    coeffIdealV0 f b =
      Ideal.span ((fun j : Fin b ↦ (MvPolynomial.finSuccEquiv K n f).coeff j) '' Set.univ) := (rfl)
private lemma coeffIdealV0_two_of_X_sq_add_C {n : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin (n + 1)) K} {q : MvPolynomial (Fin n) K}
    (hf : MvPolynomial.finSuccEquiv K n f = Polynomial.X ^ 2 + Polynomial.C q) :
    coeffIdealV0 f 2 = Ideal.span {q} := by
  rw [coeffIdealV0_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rintro _ ⟨j, -, rfl⟩; fin_cases j <;> simp [hf]
  · exact Ideal.subset_span ⟨0, Set.mem_univ _, by simp [hf]⟩
private lemma orderAt_two_of_X_sq_add_C {n : ℕ} {K : Type*} [Field K]
    {f : MvPolynomial (Fin (n + 1)) K} {q : MvPolynomial (Fin n) K}
    (hmem : f ∈ MvPolynomial.idealOfVars (Fin (n + 1)) K ^ 2)
    (hf : MvPolynomial.finSuccEquiv K n f = Polynomial.X ^ 2 + Polynomial.C q) :
    (Ideal.span {f}).orderAt (originPrime (Fin (n + 1)) K) = 2 := by
  refine orderAt_span_singleton_originPrime_eq_of_mem hmem
    (e := Finsupp.single 0 2) (Finsupp.degree_single (0 : Fin (n + 1)) 2) ?_
  have hcons : ((0 : Fin n →₀ ℕ).cons 2 : Fin (n + 1) →₀ ℕ) = Finsupp.single 0 2 := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  rw [← hcons, ← finSuccEquiv_coeff_coeff, hf]; simp
/-- Boundary monomial ideal $I_V(D) = (\prod_i u_i^{m_i}) \subset K[u_0, \dots, u_{n-1}]$. -/
noncomputable def boundaryMonomialIdeal {n : ℕ} (K : Type*) [CommSemiring K]
    (m : Fin n →₀ ℕ) : Ideal (MvPolynomial (Fin n) K) := Ideal.span {MvPolynomial.monomial m 1}
/-- Definitional unfolding of `boundaryMonomialIdeal`. -/
theorem boundaryMonomialIdeal_def {n : ℕ} (K : Type*) [CommSemiring K] (m : Fin n →₀ ℕ) :
    boundaryMonomialIdeal K m = Ideal.span {MvPolynomial.monomial m 1} := (rfl)
/-- Over a field, `boundaryMonomialIdeal K m` has vanishing order `m.degree` at the origin. -/
@[simp] theorem orderAt_boundaryMonomialIdeal_originPrime {n : ℕ} (K : Type*) [Field K]
    (m : Fin n →₀ ℕ) :
    (boundaryMonomialIdeal K m).orderAt (originPrime (Fin n) K) = m.degree :=
  orderAt_span_monomial_one_originPrime m
/-- Monomial-phase characterization: localized residual ideal at $0$ is $\top$ iff shade is $0$. -/
theorem stalk_eq_top_iff_orderAt_originPrime_eq_zero {n : ℕ} {K : Type*} [Field K]
    (I_res : Ideal (MvPolynomial (Fin n) K)) :
    I_res.map (algebraMap (MvPolynomial (Fin n) K)
        (Localization.AtPrime (originPrime (Fin n) K).asIdeal)) = ⊤ ↔
      I_res.orderAt (originPrime (Fin n) K) = 0 := by
  rw [Ideal.orderAt_def, Ideal.localOrder_eq_zero_iff, eq_comm]
/-- Global unit-ideal specialization: if `I_res = ⊤`, its order at the origin vanishes. -/
theorem orderAt_originPrime_eq_zero_of_eq_top {n : ℕ} {K : Type*} [Field K]
    {I_res : Ideal (MvPolynomial (Fin n) K)} (h : I_res = ⊤) :
    I_res.orderAt (originPrime (Fin n) K) = 0 := by simp [h]
/-- Localized `boundaryMonomialIdeal K m * I_res` equals localized boundary iff shade is $0$. -/
theorem stalk_mul_boundaryMonomialIdeal_eq_iff_orderAt_eq_zero {n : ℕ} {K : Type*} [Field K]
    (m : Fin n →₀ ℕ) (I_res : Ideal (MvPolynomial (Fin n) K)) :
    (boundaryMonomialIdeal K m * I_res).map
        (algebraMap (MvPolynomial (Fin n) K)
          (Localization.AtPrime (originPrime (Fin n) K).asIdeal)) =
      (boundaryMonomialIdeal K m).map
        (algebraMap (MvPolynomial (Fin n) K)
          (Localization.AtPrime (originPrime (Fin n) K).asIdeal)) ↔
      I_res.orderAt (originPrime (Fin n) K) = 0 := by
  let P := (originPrime (Fin n) K).asIdeal; let L := Localization.AtPrime P
  let φ := algebraMap (MvPolynomial (Fin n) K) L
  rw [← stalk_eq_top_iff_orderAt_originPrime_eq_zero, Ideal.map_mul]
  refine ⟨fun hmul ↦ ?_, fun htop ↦ by rw [htop, Ideal.mul_top]⟩
  have hmon_ne : (MvPolynomial.monomial m (1 : K)) ≠ 0 :=
    MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hg_ne : φ (MvPolynomial.monomial m 1) ≠ 0 := fun h0 ↦ hmon_ne
    (FaithfulSMul.algebraMap_injective (MvPolynomial (Fin n) K) L (h0.trans (map_zero φ).symm))
  have hspan : (boundaryMonomialIdeal K m).map φ = Ideal.span {φ (MvPolynomial.monomial m 1)} := by
    rw [boundaryMonomialIdeal_def, Ideal.map_span, Set.image_singleton]
  let g := φ (MvPolynomial.monomial m 1); let J := I_res.map φ
  have hg_mem : g ∈ Ideal.span {g} * J := by
    rw [← hspan, hmul, hspan]; exact Ideal.subset_span rfl
  have hmul_ind {x : L} (hx : x ∈ Ideal.span {g} * J) : ∃ y ∈ J, x = g * y := by
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_)
      (fun x₁ x₂ ⟨y₁, hy₁, hx₁⟩ ⟨y₂, hy₂, hx₂⟩ ↦
        ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by rw [hx₁, hx₂, mul_add]⟩)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact ⟨c * b, J.mul_mem_left c hb, mul_assoc g c b⟩
  obtain ⟨y, hyJ, hgy⟩ := hmul_ind hg_mem
  have h0 : g * (y - 1) = 0 := by linear_combination hgy.symm
  have hy1 : y = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hg_ne)
  exact Ideal.eq_top_of_isUnit_mem J (hy1 ▸ hyJ) isUnit_one

/-! ### Hauser's Kangaroo Example in Characteristic 2 -/

/-- Initial hypersurface $f_0 = x^2 + y^7 + y z^4 \in K[x, y, z]$ on `Fin 3`. -/
noncomputable def kangarooF0 (K : Type*) [CommSemiring K] : MvPolynomial (Fin 3) K :=
  X 0 ^ 2 + X 1 ^ 7 + X 1 * X 2 ^ 4
/-- Definitional unfolding of `kangarooF0`. -/
theorem kangarooF0_def (K : Type*) [CommSemiring K] :
    kangarooF0 K = X 0 ^ 2 + X 1 ^ 7 + X 1 * X 2 ^ 4 := (rfl)
/-- First-blow-up strict transform $f_1 = x^2 + y^3 (y^2 + z^4)$ in the $y$-chart. -/
noncomputable def kangarooF1 (K : Type*) [CommSemiring K] : MvPolynomial (Fin 3) K :=
  X 0 ^ 2 + X 1 ^ 3 * (X 1 ^ 2 + X 2 ^ 4)
/-- Definitional unfolding of `kangarooF1`. -/
theorem kangarooF1_def (K : Type*) [CommSemiring K] :
    kangarooF1 K = X 0 ^ 2 + X 1 ^ 3 * (X 1 ^ 2 + X 2 ^ 4) := (rfl)
/-- Second-blow-up strict transform $f_2 = x^2 + y^3 z^3 (y^2 + z^2)$ at the antelope point. -/
noncomputable def kangarooF2 (K : Type*) [CommSemiring K] : MvPolynomial (Fin 3) K :=
  X 0 ^ 2 + X 1 ^ 3 * X 2 ^ 3 * (X 1 ^ 2 + X 2 ^ 2)
/-- Definitional unfolding of `kangarooF2`. -/
theorem kangarooF2_def (K : Type*) [CommSemiring K] :
    kangarooF2 K = X 0 ^ 2 + X 1 ^ 3 * X 2 ^ 3 * (X 1 ^ 2 + X 2 ^ 2) := (rfl)
/-- Uncentered third-blow-up strict transform $f_3^{\mathrm{raw}} = x^2 + z^6 (y^5 + y^3)$. -/
noncomputable def kangarooF3Raw (K : Type*) [CommSemiring K] : MvPolynomial (Fin 3) K :=
  X 0 ^ 2 + X 2 ^ 6 * (X 1 ^ 5 + X 1 ^ 3)
/-- Definitional unfolding of `kangarooF3Raw`. -/
theorem kangarooF3Raw_def (K : Type*) [CommSemiring K] :
    kangarooF3Raw K = X 0 ^ 2 + X 2 ^ 6 * (X 1 ^ 5 + X 1 ^ 3) := (rfl)
/-- Kangaroo-point equation $f_3 = x^2 + z^6 (y^5 + y^4 + y^3)$ after translation and contact
change. -/
noncomputable def kangarooF3 (K : Type*) [CommSemiring K] : MvPolynomial (Fin 3) K :=
  X 0 ^ 2 + X 2 ^ 6 * (X 1 ^ 5 + X 1 ^ 4 + X 1 ^ 3)
/-- Definitional unfolding of `kangarooF3`. -/
theorem kangarooF3_def (K : Type*) [CommSemiring K] :
    kangarooF3 K = X 0 ^ 2 + X 2 ^ 6 * (X 1 ^ 5 + X 1 ^ 4 + X 1 ^ 3) := (rfl)
private lemma two_eq_zero_mvPoly {σ K : Type*} [CommSemiring K] [CharP K 2] :
    (2 : MvPolynomial σ K) = 0 := by
  have hK : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  rw [← map_ofNat C 2, hK, map_zero]
private lemma X_mul_X_pow_mem_pow_idealOfVars {σ K : Type*} [CommSemiring K] (i j : σ)
    (b m : ℕ) (hm : m ≤ 1 + b) :
    (X i * X j ^ b : MvPolynomial σ K) ∈ MvPolynomial.idealOfVars σ K ^ m := by
  refine Ideal.pow_le_pow_right hm ?_; rw [pow_add, pow_one]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self i))
    (X_pow_mem_pow_idealOfVars j b b le_rfl)
private lemma finSuccEquiv_kangarooF0 (K : Type*) [Field K] :
    MvPolynomial.finSuccEquiv K 2 (kangarooF0 K) =
      Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 7 + X 0 * X 1 ^ 4) := by
  have h1 : (1 : Fin 3) = Fin.succ 0 := rfl; have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
  simp only [kangarooF0, h1, h2, map_add, map_mul, map_pow, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ]
  simp only [← Polynomial.C_pow, ← Polynomial.C_mul, ← Polynomial.C_add, add_assoc]
private lemma finSuccEquiv_kangarooF2 (K : Type*) [Field K] :
    MvPolynomial.finSuccEquiv K 2 (kangarooF2 K) =
      Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 3 * X 1 ^ 3 * (X 0 ^ 2 + X 1 ^ 2)) := by
  have h1 : (1 : Fin 3) = Fin.succ 0 := rfl; have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
  simp only [kangarooF2, h1, h2, map_add, map_mul, map_pow, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ]
private lemma finSuccEquiv_kangarooF3 (K : Type*) [Field K] :
    MvPolynomial.finSuccEquiv K 2 (kangarooF3 K) =
      Polynomial.X ^ 2 + Polynomial.C (X 1 ^ 6 * (X 0 ^ 5 + X 0 ^ 4 + X 0 ^ 3)) := by
  have h1 : (1 : Fin 3) = Fin.succ 0 := rfl; have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
  simp only [kangarooF3, h1, h2, map_add, map_mul, map_pow, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ]
/-- The initial kangaroo polynomial $f_0 = x^2 + y^7 + y z^4$ has vanishing order $2$ at $0$. -/
theorem orderAt_kangarooF0_originPrime (K : Type*) [Field K] :
    (Ideal.span {kangarooF0 K}).orderAt (originPrime (Fin 3) K) = 2 :=
  orderAt_two_of_X_sq_add_C (add_mem (add_mem (X_pow_mem_pow_idealOfVars 0 2 2 le_rfl)
    (X_pow_mem_pow_idealOfVars 1 7 2 (by omega))) (X_mul_X_pow_mem_pow_idealOfVars 1 2 4 2
    (by omega))) (finSuccEquiv_kangarooF0 K)
/-- In characteristic $2$, $\partial_x f_0=0$, $\partial_y f_0=y^6+z^4$, $\partial_z f_0=0$. -/
theorem pderiv_kangarooF0_charTwo (K : Type*) [Field K] [CharP K 2] :
    pderiv (0 : Fin 3) (kangarooF0 K) = 0 ∧
      pderiv (1 : Fin 3) (kangarooF0 K) = X 1 ^ 6 + X 2 ^ 4 ∧
      pderiv (2 : Fin 3) (kangarooF0 K) = 0 := by
  have h2 : (2 : MvPolynomial (Fin 3) K) = 0 := two_eq_zero_mvPoly
  refine ⟨?_, ?_, ?_⟩ <;> simp only [kangarooF0, map_add, pderiv_mul, pderiv_pow, pderiv_X,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte] <;> push_cast
  · linear_combination (X 0 : MvPolynomial (Fin 3) K) * h2
  · linear_combination (3 * X 1 ^ 6 : MvPolynomial (Fin 3) K) * h2
  · linear_combination (2 * X 1 * X 2 ^ 3 : MvPolynomial (Fin 3) K) * h2
/-- In characteristic zero, $\partial_x f_0 = 2 x \ne 0$. -/
theorem pderiv_zero_kangarooF0_charZero (L : Type*) [Field L] [CharZero L] :
    pderiv (0 : Fin 3) (kangarooF0 L) = C 2 * X 0 ∧
      (C 2 * X 0 : MvPolynomial (Fin 3) L) ≠ 0 := by
  refine ⟨?_, fun h0 ↦ two_ne_zero ?_⟩
  · simp only [kangarooF0, map_add, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply,
      Fin.reduceEq, ↓reduceIte, map_ofNat]; push_cast; ring
  · have hev := congrArg (eval ![1, 0, 0]) h0; simp at hev
/-- In characteristic $2$, $\{f_0 = 0, \partial_y f_0 = 0\}$ is contained in $\{x = 0\}$. -/
theorem kangarooF0_cosupport_subset_x_eq_zero {K : Type*} [Field K] [CharP K 2]
    {pt : Fin 3 → K} (hf : eval pt (kangarooF0 K) = 0)
    (hdy : eval pt (pderiv (1 : Fin 3) (kangarooF0 K)) = 0) : pt 0 = 0 := by
  rw [(pderiv_kangarooF0_charTwo K).2.1] at hdy; simp only [eval_add, eval_pow, eval_X] at hdy
  simp only [kangarooF0, eval_add, eval_mul, eval_pow, eval_X] at hf
  exact mul_self_eq_zero.mp (by linear_combination hf - pt 1 * hdy)
/-- Degree-$2$ coefficient ideal $\mathrm{Coeff}_{V(x)}((f_0), 2) = (y^7 + y z^4)$. -/
theorem coeffIdealV0_kangarooF0 (K : Type*) [Field K] :
    coeffIdealV0 (kangarooF0 K) 2 = Ideal.span {X 0 ^ 7 + X 0 * X 1 ^ 4} :=
  coeffIdealV0_two_of_X_sq_add_C (finSuccEquiv_kangarooF0 K)
/-- Vanishing order $\mathrm{ord}_0(\mathrm{Coeff}_{V(x)}((f_0), 2)) = 5$. -/
theorem orderAt_coeffIdealV0_kangarooF0_originPrime (K : Type*) [Field K] :
    (coeffIdealV0 (kangarooF0 K) 2).orderAt (originPrime (Fin 2) K) = 5 := by
  rw [coeffIdealV0_kangarooF0]
  let e : Fin 2 →₀ ℕ := (Finsupp.single (0 : Fin 1) 4).cons 1
  have hdeg : e.degree = 5 := by
    have he : e = Finsupp.single 0 1 + Finsupp.single 1 4 := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
    rw [he, map_add, Finsupp.degree_single, Finsupp.degree_single]
  refine orderAt_span_singleton_originPrime_eq_of_mem (add_mem
    (X_pow_mem_pow_idealOfVars 0 7 5 (by omega)) (X_mul_X_pow_mem_pow_idealOfVars 0 1 4 5 le_rfl))
    hdeg ?_
  have h1 : (1 : Fin 2) = Fin.succ 0 := rfl; rw [← finSuccEquiv_coeff_coeff]
  simp only [h1, map_add, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  simp only [← Polynomial.C_pow]
  have hite : (if (1 : ℕ) = 7 then (1 : MvPolynomial (Fin 1) K) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hite, zero_add, mul_comm,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, X_pow_eq_monomial]; classical simp
/-- First point blow-up in the $y$-chart: total transform of $f_0$ equals $y^2 f_1$. -/
theorem kangaroo_firstBlowup_yChart (K : Type*) [CommSemiring K] :
    aeval ![X 0 * X 1, X 1, X 2 * X 1] (kangarooF0 K) = X 1 ^ 2 * kangarooF1 K := by
  have hv2 : (![X 0 * X 1, X 1, X 2 * X 1] : Fin 3 → MvPolynomial (Fin 3) K) 2 = X 2 * X 1 := rfl
  simp only [kangarooF0, kangarooF1, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, hv2]; ring
/-- In characteristic $2$, $\partial_x f_1=0$, $\partial_y f_1=y^2(y^2+z^4)$, $\partial_z f_1=0$. -/
theorem pderiv_kangarooF1_charTwo (K : Type*) [Field K] [CharP K 2] :
    pderiv (0 : Fin 3) (kangarooF1 K) = 0 ∧
      pderiv (1 : Fin 3) (kangarooF1 K) = X 1 ^ 2 * (X 1 ^ 2 + X 2 ^ 4) ∧
      pderiv (2 : Fin 3) (kangarooF1 K) = 0 := by
  have h2 : (2 : MvPolynomial (Fin 3) K) = 0 := two_eq_zero_mvPoly
  refine ⟨?_, ?_, ?_⟩ <;> simp only [kangarooF1, map_add, pderiv_mul, pderiv_pow, pderiv_X,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte] <;> push_cast
  · linear_combination (X 0 : MvPolynomial (Fin 3) K) * h2
  · linear_combination (2 * X 1 ^ 4 + X 1 ^ 2 * X 2 ^ 4 : MvPolynomial (Fin 3) K) * h2
  · linear_combination (2 * X 1 ^ 3 * X 2 ^ 3 : MvPolynomial (Fin 3) K) * h2
/-- Second point blow-up in the $z$-chart: total transform of $f_1$ equals $z^2 f_2$. -/
theorem kangaroo_secondBlowup_zChart (K : Type*) [CommSemiring K] :
    aeval ![X 0 * X 2, X 1 * X 2, X 2] (kangarooF1 K) = X 2 ^ 2 * kangarooF2 K := by
  have hv2 : (![X 0 * X 2, X 1 * X 2, X 2] : Fin 3 → MvPolynomial (Fin 3) K) 2 = X 2 := rfl
  simp only [kangarooF1, kangarooF2, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, hv2]; ring
/-- Antelope factorization $\mathrm{Coeff}_{V(x)}((f_2), 2) = (y^3 z^3) \cdot (y^2 + z^2)$. -/
theorem coeffIdealV0_kangarooF2 (K : Type*) [Field K] :
    coeffIdealV0 (kangarooF2 K) 2 =
      Ideal.span {(X 0 ^ 3 * X 1 ^ 3 : MvPolynomial (Fin 2) K)} *
        Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K)} := by
  rw [Ideal.span_singleton_mul_span_singleton]
  exact coeffIdealV0_two_of_X_sq_add_C (finSuccEquiv_kangarooF2 K)
/-- Primary order $\mathrm{ord}_0(f_2) = 2$ at the antelope point. -/
theorem orderAt_kangarooF2_originPrime (K : Type*) [Field K] :
    (Ideal.span {kangarooF2 K}).orderAt (originPrime (Fin 3) K) = 2 :=
  orderAt_two_of_X_sq_add_C (add_mem (X_pow_mem_pow_idealOfVars 0 2 2 le_rfl)
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (X_pow_mem_pow_idealOfVars 1 3 2
      (by omega))))) (finSuccEquiv_kangarooF2 K)
/-- Antelope shade $\mathrm{ord}_0(y^2 + z^2) = 2$. -/
theorem orderAt_antelopeResidual_originPrime (K : Type*) [Field K] :
    (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K)}).orderAt
      (originPrime (Fin 2) K) = 2 := by
  refine orderAt_two_of_X_sq_add_C
    (add_mem (X_pow_mem_pow_idealOfVars 0 2 2 le_rfl) (X_pow_mem_pow_idealOfVars 1 2 2 le_rfl))
    (q := X 0 ^ 2) ?_
  have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [h1, map_add, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
/-- Third blow-up in the $z$-chart: total transform of $f_2$ equals $z^2 f_3^{\mathrm{raw}}$. -/
theorem kangaroo_thirdBlowup_zChart (K : Type*) [CommSemiring K] :
    aeval ![X 0 * X 2, X 1 * X 2, X 2] (kangarooF2 K) = X 2 ^ 2 * kangarooF3Raw K := by
  have hv2 : (![X 0 * X 2, X 1 * X 2, X 2] : Fin 3 → MvPolynomial (Fin 3) K) 2 = X 2 := rfl
  simp only [kangarooF2, kangarooF3Raw, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, hv2]; ring
/-- In characteristic $2$, $y \mapsto y + 1$ and $x \mapsto x + y z^3$ map $f_3^{\mathrm{raw}}$ to
$f_3$. -/
theorem kangaroo_translate_and_contactChange_charTwo (K : Type*) [Field K] [CharP K 2] :
    aeval (![X 0 + X 1 * X 2 ^ 3, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) K)
      (aeval (![X 0, X 1 + 1, X 2] : Fin 3 → MvPolynomial (Fin 3) K) (kangarooF3Raw K)) =
      kangarooF3 K := by
  have h2 : (2 : MvPolynomial (Fin 3) K) = 0 := two_eq_zero_mvPoly
  have hu2 : (![X 0, X 1 + 1, X 2] : Fin 3 → MvPolynomial (Fin 3) K) 2 = X 2 := rfl
  have hv2 : (![X 0 + X 1 * X 2 ^ 3, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) K) 2 = X 2 := rfl
  simp only [kangarooF3Raw, kangarooF3, map_add, map_mul, map_pow, map_one, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, hu2, hv2]
  linear_combination (X 0 * X 1 * X 2 ^ 3 +
    X 2 ^ 6 * (2 * X 1 ^ 4 + 5 * X 1 ^ 3 + 7 * X 1 ^ 2 + 4 * X 1 + 1) :
      MvPolynomial (Fin 3) K) * h2
/-- Kangaroo factorization $\mathrm{Coeff}_{V(x)}((f_3), 2) = (z^6) \cdot (y^5 + y^4 + y^3)$. -/
theorem coeffIdealV0_kangarooF3 (K : Type*) [Field K] :
    coeffIdealV0 (kangarooF3 K) 2 =
      Ideal.span {(X 1 ^ 6 : MvPolynomial (Fin 2) K)} *
        Ideal.span {(X 0 ^ 5 + X 0 ^ 4 + X 0 ^ 3 : MvPolynomial (Fin 2) K)} := by
  rw [Ideal.span_singleton_mul_span_singleton]
  exact coeffIdealV0_two_of_X_sq_add_C (finSuccEquiv_kangarooF3 K)
/-- Primary order $\mathrm{ord}_0(f_3) = 2$ at the kangaroo point. -/
theorem orderAt_kangarooF3_originPrime (K : Type*) [Field K] :
    (Ideal.span {kangarooF3 K}).orderAt (originPrime (Fin 3) K) = 2 :=
  orderAt_two_of_X_sq_add_C
    (add_mem (X_pow_mem_pow_idealOfVars 0 2 2 le_rfl)
      (Ideal.mul_mem_right _ _ (X_pow_mem_pow_idealOfVars 2 6 2 (by omega))))
    (finSuccEquiv_kangarooF3 K)
/-- Kangaroo shade $\mathrm{ord}_0(y^5 + y^4 + y^3) = 3$. -/
theorem orderAt_kangarooResidual_originPrime (K : Type*) [Field K] :
    (Ideal.span {(X 0 ^ 5 + X 0 ^ 4 + X 0 ^ 3 : MvPolynomial (Fin 2) K)}).orderAt
      (originPrime (Fin 2) K) = 3 := by
  refine orderAt_span_singleton_originPrime_eq_of_mem
    (add_mem (add_mem (X_pow_mem_pow_idealOfVars 0 5 3 (by omega))
      (X_pow_mem_pow_idealOfVars 0 4 3 (by omega))) (X_pow_mem_pow_idealOfVars 0 3 3 le_rfl))
    (Finsupp.degree_single (0 : Fin 2) 3) ?_
  have hcons : ((0 : Fin 1 →₀ ℕ).cons 3 : Fin 2 →₀ ℕ) = Finsupp.single 0 3 := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  rw [← hcons, ← finSuccEquiv_coeff_coeff]; simp [map_add, map_pow, finSuccEquiv_X_zero]
/-- Hauser's kangaroo jump in characteristic $2$: primary order stays $2$ while shade jumps $2 < 3$.
-/
theorem hauser_kangaroo_shade_jump (K : Type*) [Field K] [CharP K 2] :
    aeval (![X 0 + X 1 * X 2 ^ 3, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) K)
        (aeval (![X 0, X 1 + 1, X 2] : Fin 3 → MvPolynomial (Fin 3) K) (kangarooF3Raw K)) =
        kangarooF3 K ∧
      (Ideal.span {kangarooF2 K}).orderAt (originPrime (Fin 3) K) = 2 ∧
      (Ideal.span {kangarooF3 K}).orderAt (originPrime (Fin 3) K) = 2 ∧
      (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K)}).orderAt
        (originPrime (Fin 2) K) = 2 ∧
      (Ideal.span {(X 0 ^ 5 + X 0 ^ 4 + X 0 ^ 3 : MvPolynomial (Fin 2) K)}).orderAt
        (originPrime (Fin 2) K) = 3 ∧
      (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K)}).orderAt
        (originPrime (Fin 2) K) <
        (Ideal.span {(X 0 ^ 5 + X 0 ^ 4 + X 0 ^ 3 : MvPolynomial (Fin 2) K)}).orderAt
          (originPrime (Fin 2) K) := by
  refine ⟨kangaroo_translate_and_contactChange_charTwo K, orderAt_kangarooF2_originPrime K,
    orderAt_kangarooF3_originPrime K, orderAt_antelopeResidual_originPrime K,
    orderAt_kangarooResidual_originPrime K, ?_⟩
  rw [orderAt_antelopeResidual_originPrime, orderAt_kangarooResidual_originPrime]; decide

/-! ### Abramovich–Temkin–Włodarczyk Invariant and Toroidal Boundary Descent -/

/-- The Abramovich–Temkin–Włodarczyk invariant coordinate $a_i = b_i / \prod_{j < i} b_j!$. -/
def atwInvariant {m : ℕ} (b : Fin m → ℕ) (i : Fin m) : ℚ :=
  (b i : ℚ) / ∏ j ∈ Finset.univ.filter (· < i), (Nat.factorial (b j) : ℚ)
/-- Definitional unfolding of `atwInvariant`. -/
theorem atwInvariant_def {m : ℕ} (b : Fin m → ℕ) (i : Fin m) :
    atwInvariant b i =
      (b i : ℚ) / ∏ j ∈ Finset.univ.filter (· < i), (Nat.factorial (b j) : ℚ) := (rfl)
/-- First ATW coordinate on $(b_1, b_2) = (2, 3)$: $a_1 = 2$. -/
theorem atwInvariant_two_three_zero : atwInvariant ![2, 3] 0 = 2 := by simp [atwInvariant]
/-- Second ATW coordinate on $(b_1, b_2) = (2, 3)$: $a_2 = 3 / 2! = 3 / 2$. -/
theorem atwInvariant_two_three_one : atwInvariant ![2, 3] 1 = 3 / 2 := by
  have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
  rw [atwInvariant_def, hfilt, Finset.prod_singleton]; norm_num [Nat.factorial]
/-- For $I = (x^2, y^3) \subset K[x, y]$, the primary order at the origin is $\min(2, 3) = 2$. -/
theorem orderAt_span_X0_sq_X1_cube_originPrime (K : Type*) [Field K] :
    (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) K), (X 1 ^ 3 : MvPolynomial (Fin 2) K)}).orderAt
      (originPrime (Fin 2) K) = 2 := by
  rw [Ideal.span_insert, Ideal.orderAt_sup, orderAt_span_X_pow_originPrime,
    orderAt_span_X_pow_originPrime]; exact min_eq_left (by decide)
/-- Non-reduced monomial boundary $I_V(D) = (x^2 y^3)$: order $5$ drops to $3$ and $2$ in charts. -/
theorem toroidal_monomial_chart_order_drop (K : Type*) [Field K] :
    (Ideal.span {(X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) K)}).orderAt
        (originPrime (Fin 2) K) = 5 ∧
      aeval (![X 0, X 0 * X 1] : Fin 2 → MvPolynomial (Fin 2) K)
        (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) K) = X 0 ^ 5 * X 1 ^ 3 ∧
      aeval (![X 0 * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K)
        (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) K) = X 1 ^ 5 * X 0 ^ 2 ∧
      (Ideal.span {(X 1 ^ 3 : MvPolynomial (Fin 2) K)}).orderAt (originPrime (Fin 2) K) = 3 ∧
      (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) K)}).orderAt (originPrime (Fin 2) K) = 2 := by
  have hmon : (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) K) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 3) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  refine ⟨?_, ?_, ?_, orderAt_span_X_pow_originPrime 1 3, orderAt_span_X_pow_originPrime 0 2⟩
  · rw [hmon, orderAt_span_monomial_one_originPrime, map_add, Finsupp.degree_single,
      Finsupp.degree_single]; rfl
  · simp only [map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-! ### Bounded-Delay Descent and Well-Founded Termination -/

section BoundedDelay
variable {α : Type u} {Γ : Type v} [LinearOrder Γ]
/-- Running minimum $B_k = \min_{0 \le i \le k} R(s_i)$ along the first $k + 1$ states. -/
def runningBest (R : α → Γ) (traj : ℕ → α) (k : ℕ) : Γ :=
  (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) fun i ↦
    R (traj i)
/-- Definitional unfolding of `runningBest`. -/
theorem runningBest_def (R : α → Γ) (traj : ℕ → α) (k : ℕ) : runningBest R traj k =
    (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) fun i ↦
      R (traj i) := (rfl)
/-- Initial value $B_0 = R(s_0)$. -/
@[simp] theorem runningBest_zero (R : α → Γ) (traj : ℕ → α) :
    runningBest R traj 0 = R (traj 0) := by simp [runningBest]
/-- Lower-bound property $B_k \le R(s_i)$ for $i \le k$. -/
theorem runningBest_le_apply {R : α → Γ} {traj : ℕ → α} {i k : ℕ} (hik : i ≤ k) :
    runningBest R traj k ≤ R (traj i) :=
  Finset.inf'_le (fun j ↦ R (traj j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
/-- Greatest-lower-bound characterization of `runningBest`. -/
theorem le_runningBest_iff {R : α → Γ} {traj : ℕ → α} {k : ℕ} {c : Γ} :
    c ≤ runningBest R traj k ↔ ∀ i ≤ k, c ≤ R (traj i) := by
  simp only [runningBest, Finset.le_inf'_iff, Finset.mem_range, Nat.lt_succ_iff]
/-- Strict upper-bound characterization of `runningBest`. -/
theorem runningBest_lt_iff {R : α → Γ} {traj : ℕ → α} {k : ℕ} {c : Γ} :
    runningBest R traj k < c ↔ ∃ i ≤ k, R (traj i) < c := by
  simp only [runningBest, Finset.inf'_lt_iff, Finset.mem_range, Nat.lt_succ_iff]
/-- Monotonicity: $k \mapsto B_k$ is antitone. -/
theorem runningBest_antitone (R : α → Γ) (traj : ℕ → α) : Antitone (runningBest R traj) :=
  fun _ _ hkl ↦ le_runningBest_iff.mpr fun _ hi ↦ runningBest_le_apply (hi.trans hkl)
/-- Step recurrence $B_{k+1} = \min(B_k, R(s_{k+1}))$. -/
@[simp] theorem runningBest_succ (R : α → Γ) (traj : ℕ → α) (k : ℕ) :
    runningBest R traj (k + 1) = min (runningBest R traj k) (R (traj (k + 1))) := by
  refine le_antisymm (le_min (runningBest_antitone R traj (Nat.le_succ k))
    (runningBest_le_apply le_rfl)) (le_runningBest_iff.mpr fun i hi ↦ ?_)
  rcases Nat.of_le_succ hi with hik | rfl
  · exact (min_le_left _ _).trans (runningBest_le_apply hik)
  · exact min_le_right _ _
/-- Attainment of the running minimum at some step $i \le k$. -/
theorem exists_le_eq_runningBest (R : α → Γ) (traj : ℕ → α) (k : ℕ) :
    ∃ i ≤ k, R (traj i) = runningBest R traj k := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) fun j ↦ R (traj j)
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), heq.symm⟩
/-- Unconditional bounded-delay descent with window $m$: $\forall k,\, B_{k+m} < B_k$. -/
def IsBoundedDelayDescent (R : α → Γ) (traj : ℕ → α) (m : ℕ) : Prop :=
  ∀ k : ℕ, runningBest R traj (k + m) < runningBest R traj k
/-- Definitional unfolding of `IsBoundedDelayDescent`. -/
theorem isBoundedDelayDescent_def (R : α → Γ) (traj : ℕ → α) (m : ℕ) :
    IsBoundedDelayDescent R traj m = ∀ k, runningBest R traj (k + m) < runningBest R traj k := (rfl)
/-- Characterization of `IsBoundedDelayDescent`. -/
@[simp] theorem isBoundedDelayDescent_iff {R : α → Γ} {traj : ℕ → α} {m : ℕ} :
    IsBoundedDelayDescent R traj m ↔ ∀ k, runningBest R traj (k + m) < runningBest R traj k :=
  Iff.rfl
/-- Pre-termination bounded-delay descent with window $m$ relative to `isTerm`. -/
def IsBoundedDelayBefore (isTerm : α → Prop) (R : α → Γ) (traj : ℕ → α) (m : ℕ) : Prop :=
  ∀ k : ℕ, (∀ j ≤ k + m, ¬ isTerm (traj j)) → runningBest R traj (k + m) < runningBest R traj k
/-- Definitional unfolding of `IsBoundedDelayBefore`. -/
theorem isBoundedDelayBefore_def (isTerm : α → Prop) (R : α → Γ) (traj : ℕ → α) (m : ℕ) :
    IsBoundedDelayBefore isTerm R traj m =
      ∀ k, (∀ j ≤ k + m, ¬ isTerm (traj j)) → runningBest R traj (k + m) < runningBest R traj k :=
  (rfl)
/-- Characterization of `IsBoundedDelayBefore`. -/
@[simp] theorem isBoundedDelayBefore_iff {isTerm : α → Prop} {R : α → Γ} {traj : ℕ → α} {m : ℕ} :
    IsBoundedDelayBefore isTerm R traj m ↔
      ∀ k, (∀ j ≤ k + m, ¬ isTerm (traj j)) → runningBest R traj (k + m) < runningBest R traj k :=
  Iff.rfl
/-- Window equivalence: $B_{k+m} < B_k$ iff some $s \in [k+1, k+m]$ satisfies $B_s < B_{s-1}$. -/
theorem runningBest_add_lt_iff_exists_strict_step (R : α → Γ) (traj : ℕ → α) (k m : ℕ) :
    runningBest R traj (k + m) < runningBest R traj k ↔
      ∃ s ∈ Finset.Icc (k + 1) (k + m), runningBest R traj s < runningBest R traj (s - 1) := by
  constructor
  · induction m with
    | zero => simp
    | succ m ih =>
      intro hlt
      by_cases hmid : runningBest R traj (k + m) < runningBest R traj k
      · obtain ⟨s, hs, hstep⟩ := ih hmid
        rw [Finset.mem_Icc] at hs
        exact ⟨s, Finset.mem_Icc.mpr ⟨hs.1, hs.2.trans (Nat.le_succ _)⟩, hstep⟩
      · have heq : runningBest R traj (k + m) = runningBest R traj k :=
          le_antisymm (runningBest_antitone R traj (Nat.le_add_right k m)) (not_lt.mp hmid)
        refine ⟨k + m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
        rw [Nat.add_sub_cancel, Nat.add_assoc, heq]; exact hlt
  · rintro ⟨s, hs, hstep⟩
    rw [Finset.mem_Icc] at hs
    exact (runningBest_antitone R traj hs.2).trans_lt
      (hstep.trans_le (runningBest_antitone R traj (by omega)))
/-- No infinite trajectory satisfies `IsBoundedDelayDescent` when `Γ` is well-founded under `<`. -/
theorem not_isBoundedDelayDescent_of_wellFoundedLT [WellFoundedLT Γ]
    (R : α → Γ) (traj : ℕ → α) (m : ℕ) : ¬ IsBoundedDelayDescent R traj m := fun h ↦
  (wellFounded_iff_isEmpty_descending_chain.mp (inferInstance : WellFoundedLT Γ)).false
    ⟨fun n ↦ runningBest R traj (n * m), fun n ↦ by simpa only [add_mul, one_mul] using h (n * m)⟩
/-- Delayed Lyapunov termination under `IsBoundedDelayBefore` in a well-founded linear order. -/
theorem exists_terminal_of_isBoundedDelayBefore [WellFoundedLT Γ]
    {isTerm : α → Prop} {R : α → Γ} {traj : ℕ → α} {m : ℕ}
    (h : IsBoundedDelayBefore isTerm R traj m) : ∃ τ : ℕ, isTerm (traj τ) := by
  by_contra! hno
  exact not_isBoundedDelayDescent_of_wellFoundedLT R traj m fun k ↦ h k fun j _ ↦ hno j
end BoundedDelay
/-- Finite lexicographic powers $\mathrm{Lex}(\mathrm{Fin}\,d \to \mathbb{N})$ are well-founded. -/
theorem wellFoundedLT_lex_nat (d : ℕ) : WellFoundedLT (Lex (Fin d → ℕ)) := inferInstance
/-- Delayed Lyapunov termination specialized to $\mathrm{Lex}(\mathrm{Fin}\,d \to \mathbb{N})$. -/
theorem exists_terminal_of_lex_nat_boundedDelay {α : Type u} {d : ℕ}
    {isTerm : α → Prop} {R : α → Lex (Fin d → ℕ)} {traj : ℕ → α} {m : ℕ}
    (h : IsBoundedDelayBefore isTerm R traj m) : ∃ τ : ℕ, isTerm (traj τ) :=
  exists_terminal_of_isBoundedDelayBefore h
end Papers.arxiv_2602_06553
