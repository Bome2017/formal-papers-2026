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

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical Blow-Up Simulator and Polynomial Presentation Bridges

This module formalizes Section 3 of Gergely Bérczi,
*Evolving Ranking Functions for Canonical Blow-Ups in Positive Characteristic*
(`arXiv:2602.06553v1`): exponent vectors on `Fin (n + 1) →₀ ℕ`, symbolic monomial tags,
`TaggedHypersurface n`, `boundaryIdeal` and `IsPolynomialPresentation` bridges to `MvPolynomial`,
`ordProxy`, `ordZ`, `excExponent`, `initialExponentSet_nonempty`, deterministic center selection
`selectCenter`, `updateBoundary`, `rewriteExponent`, `simulatorTrajectory`, `IsMonomialPhase`,
and 4D (`n = 3`) coordinate simplification helpers `mkExp4`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_06553

/-! ### 1. Exponent Vectors and Monomial Tags -/

/-- Total degree `|e| = ∑ v, e v` of an exponent vector in ambient dimension `n + 1`. -/
def expDeg {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : ℕ := e.degree

theorem expDeg_def {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : expDeg e = e.degree := by rfl
@[simp] theorem expDeg_zero {n : ℕ} : expDeg (0 : Fin (n + 1) →₀ ℕ) = 0 := by simp [expDeg]

theorem expDeg_eq_sum_univ {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    expDeg e = ∑ v : Fin (n + 1), e v := by rw [expDeg_def, Finsupp.degree_eq_sum]

@[simp] theorem expDeg_single {n : ℕ} (v : Fin (n + 1)) (a : ℕ) :
    expDeg (Finsupp.single v a) = a := by simp [expDeg_eq_sum_univ, Finsupp.single_apply]

theorem apply_le_expDeg {n : ℕ} (e : Fin (n + 1) →₀ ℕ) (v : Fin (n + 1)) : e v ≤ expDeg e := by
  rw [expDeg_eq_sum_univ]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- Bridge between total degree of a monic monomial in `MvPolynomial` and `expDeg`. -/
theorem totalDegree_monomial_one_eq_expDeg {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    (MvPolynomial.monomial e (1 : R)).totalDegree = expDeg e := by
  rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, expDeg_def]; rfl

/-- Boolean check that an exponent vector involves no elimination variable `z = Fin.last n`. -/
def isBaseExponent {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : Bool := e (Fin.last n) == 0

theorem isBaseExponent_def {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    isBaseExponent e = (e (Fin.last n) == 0) := by rfl

@[simp] theorem isBaseExponent_eq_true_iff {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    isBaseExponent e = true ↔ e (Fin.last n) = 0 := by simp [isBaseExponent]

/-- Boolean check that `e` is a positive pure `z`-power (`e_z > 0` and `e_{x_j} = 0` for `j`). -/
def isPureZExponent {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : Bool :=
  decide (0 < e (Fin.last n)) && decide (∀ j : Fin n, e j.castSucc = 0)

theorem isPureZExponent_def {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    isPureZExponent e =
      (decide (0 < e (Fin.last n)) && decide (∀ j : Fin n, e j.castSucc = 0)) := by rfl

@[simp] theorem isPureZExponent_eq_true_iff {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    isPureZExponent e = true ↔ 0 < e (Fin.last n) ∧ ∀ j : Fin n, e j.castSucc = 0 := by
  simp [isPureZExponent]

theorem expDeg_of_isPureZExponent {n : ℕ} {e : Fin (n + 1) →₀ ℕ}
    (h : isPureZExponent e = true) : expDeg e = e (Fin.last n) := by
  rw [isPureZExponent_eq_true_iff] at h; rw [expDeg_eq_sum_univ, Fin.sum_univ_castSucc]; simp [h.2]

/-- Boolean check that `e` is supported on a single base variable (`e_z = 0` and one `e_j > 0`). -/
def isPureBaseExponent {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : Bool :=
  (e (Fin.last n) == 0) && ((Finset.univ.filter fun j : Fin n ↦ 0 < e j.castSucc).card == 1)

theorem isPureBaseExponent_def {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    isPureBaseExponent e = ((e (Fin.last n) == 0) &&
      ((Finset.univ.filter fun j : Fin n ↦ 0 < e j.castSucc).card == 1)) := by rfl

@[simp] theorem isPureBaseExponent_eq_true_iff {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    isPureBaseExponent e = true ↔
      e (Fin.last n) = 0 ∧ (Finset.univ.filter fun j : Fin n ↦ 0 < e j.castSucc).card = 1 := by
  simp [isPureBaseExponent]

/-- Symbolic tag `"pure-z"` for purely inseparable `z`-power terms. -/
def tagPureZ : String := "pure-z"
/-- Symbolic tag `"pure-base"` for pure base-variable powers. -/
def tagPureBase : String := "pure-base"
/-- Symbolic tag `"mixed"` for mixed monomials. -/
def tagMixed : String := "mixed"
/-- Symbolic tag `"oblique"` for oblique benchmark perturbations. -/
def tagOblique : String := "oblique"
/-- Symbolic tag `"heavy-tail"` for high-degree mixed tail terms. -/
def tagHeavyTail : String := "heavy-tail"
/-- Symbolic tag `"monomial"` for monomial-phase control terms. -/
def tagMonomial : String := "monomial"

theorem tagPureZ_def : tagPureZ = "pure-z" := by rfl
theorem tagPureBase_def : tagPureBase = "pure-base" := by rfl
theorem tagMixed_def : tagMixed = "mixed" := by rfl
theorem tagOblique_def : tagOblique = "oblique" := by rfl
theorem tagHeavyTail_def : tagHeavyTail = "heavy-tail" := by rfl
theorem tagMonomial_def : tagMonomial = "monomial" := by rfl

/-- Tag classifier for mixed or oblique benchmark monomials (`"mixed"` or `"oblique"`). -/
def isMixedOrObliqueTag (t : String) : Bool := (t == "mixed") || (t == "oblique")

theorem isMixedOrObliqueTag_def (t : String) :
    isMixedOrObliqueTag t = ((t == "mixed") || (t == "oblique")) := by rfl

@[simp] theorem isMixedOrObliqueTag_eq_true_iff (t : String) :
    isMixedOrObliqueTag t = true ↔ t = "mixed" ∨ t = "oblique" := by simp [isMixedOrObliqueTag]

@[simp] theorem isMixedOrObliqueTag_tagPureZ : isMixedOrObliqueTag tagPureZ = false := by rfl
@[simp] theorem isMixedOrObliqueTag_tagPureBase : isMixedOrObliqueTag tagPureBase = false := by rfl
@[simp] theorem isMixedOrObliqueTag_tagMixed : isMixedOrObliqueTag tagMixed = true := by rfl
@[simp] theorem isMixedOrObliqueTag_tagOblique : isMixedOrObliqueTag tagOblique = true := by rfl
@[simp] theorem isMixedOrObliqueTag_tagHeavyTail :
    isMixedOrObliqueTag tagHeavyTail = false := by rfl
@[simp] theorem isMixedOrObliqueTag_tagMonomial : isMixedOrObliqueTag tagMonomial = false := by rfl

/-- Tag classifier for monomial-phase stopping labels. -/
def isMonomialPhaseTag (t : String) : Bool :=
  (t == "pure-base") || (t == "pure-x") || (t == "pure-y") ||
    (t == "pure-w") || (t == "monomial") || (t == "toroidal")

theorem isMonomialPhaseTag_def (t : String) :
    isMonomialPhaseTag t = ((t == "pure-base") || (t == "pure-x") || (t == "pure-y") ||
      (t == "pure-w") || (t == "monomial") || (t == "toroidal")) := by rfl

@[simp] theorem isMonomialPhaseTag_eq_true_iff (t : String) :
    isMonomialPhaseTag t = true ↔ t = "pure-base" ∨ t = "pure-x" ∨ t = "pure-y" ∨
      t = "pure-w" ∨ t = "monomial" ∨ t = "toroidal" := by simp [isMonomialPhaseTag, or_assoc]

@[simp] theorem isMonomialPhaseTag_tagPureZ : isMonomialPhaseTag tagPureZ = false := by rfl
@[simp] theorem isMonomialPhaseTag_tagPureBase : isMonomialPhaseTag tagPureBase = true := by rfl
@[simp] theorem isMonomialPhaseTag_tagMixed : isMonomialPhaseTag tagMixed = false := by rfl
@[simp] theorem isMonomialPhaseTag_tagOblique : isMonomialPhaseTag tagOblique = false := by rfl
@[simp] theorem isMonomialPhaseTag_tagHeavyTail : isMonomialPhaseTag tagHeavyTail = false := by rfl
@[simp] theorem isMonomialPhaseTag_tagMonomial : isMonomialPhaseTag tagMonomial = true := by rfl

/-- Canonical intrinsic tag assigned to an exponent vector in a polynomial presentation. -/
def canonicalTag {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : String :=
  if isPureZExponent e then tagPureZ else if isPureBaseExponent e then tagPureBase else tagMixed

theorem canonicalTag_def {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    canonicalTag e = if isPureZExponent e then tagPureZ
      else if isPureBaseExponent e then tagPureBase else tagMixed := by rfl

@[simp] theorem canonicalTag_of_isPureZExponent {n : ℕ} {e : Fin (n + 1) →₀ ℕ}
    (h : isPureZExponent e = true) : canonicalTag e = tagPureZ := by simp [canonicalTag, h]

@[simp] theorem canonicalTag_of_isPureBaseExponent {n : ℕ} {e : Fin (n + 1) →₀ ℕ}
    (h : isPureBaseExponent e = true) : canonicalTag e = tagPureBase := by
  have hz : isPureZExponent e = false := by
    rw [Bool.eq_false_iff, Ne, isPureZExponent_eq_true_iff]
    rw [isPureBaseExponent_eq_true_iff] at h; omega
  simp [canonicalTag, hz, h]

/-! ### 2. Tagged Hypersurfaces and Polynomial Presentation Bridges -/

/-- Simulator encoding `(I, ∂)` of a tagged hypersurface in ambient dimension `n + 1` together
with accumulated exceptional boundary multiplicities along coordinate hyperplanes. -/
@[ext]
structure TaggedHypersurface (n : ℕ) where
  /-- Ordered list of `(tag, exponent)` monomials. -/
  monomials : List (String × (Fin (n + 1) →₀ ℕ))
  /-- Exceptional boundary multiplicity along each coordinate hyperplane `v = 0`. -/
  boundary : Fin (n + 1) → ℕ
  deriving DecidableEq

/-- Boundary multiplicity function viewed as a finitely supported exponent vector. -/
def boundaryFinsupp {n : ℕ} (S : TaggedHypersurface n) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm S.boundary

theorem boundaryFinsupp_def {n : ℕ} (S : TaggedHypersurface n) :
    boundaryFinsupp S = Finsupp.equivFunOnFinite.symm S.boundary := by rfl

@[simp] theorem boundaryFinsupp_apply {n : ℕ} (S : TaggedHypersurface n) (v : Fin (n + 1)) :
    boundaryFinsupp S v = S.boundary v := by rfl

/-- Principal exceptional divisor ideal `I_Y(E) = (∏_v v^{∂(v)})` in `MvPolynomial`. -/
def boundaryIdeal (R : Type*) [CommSemiring R] {n : ℕ} (S : TaggedHypersurface n) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  Ideal.span {MvPolynomial.monomial (boundaryFinsupp S) 1}

theorem boundaryIdeal_def (R : Type*) [CommSemiring R] {n : ℕ} (S : TaggedHypersurface n) :
    boundaryIdeal R S = Ideal.span {MvPolynomial.monomial (boundaryFinsupp S) 1} := by rfl

theorem boundaryIdeal_eq_top_of_boundary_eq_zero (R : Type*) [CommSemiring R] {n : ℕ}
    {S : TaggedHypersurface n} (h : S.boundary = 0) : boundaryIdeal R S = ⊤ := by
  have hb : boundaryFinsupp S = 0 := by ext v; simp [h]
  simp [boundaryIdeal, hb]

/-- Predicate asserting that `S` is a duplicate-free initial encoding of the polynomial `f`
with empty exceptional boundary and canonical monomial tags. -/
def IsPolynomialPresentation {R : Type*} [CommSemiring R] {n : ℕ}
    (S : TaggedHypersurface n) (f : MvPolynomial (Fin (n + 1)) R) : Prop :=
  (S.monomials.map Prod.snd).Nodup ∧ (S.monomials.map Prod.snd).toFinset = f.support ∧
    S.boundary = 0 ∧ ∀ p ∈ S.monomials, p.1 = canonicalTag p.2

theorem isPolynomialPresentation_def {R : Type*} [CommSemiring R] {n : ℕ}
    (S : TaggedHypersurface n) (f : MvPolynomial (Fin (n + 1)) R) :
    IsPolynomialPresentation S f =
      ((S.monomials.map Prod.snd).Nodup ∧ (S.monomials.map Prod.snd).toFinset = f.support ∧
        S.boundary = 0 ∧ ∀ p ∈ S.monomials, p.1 = canonicalTag p.2) := by rfl

@[simp] theorem isPolynomialPresentation_iff {R : Type*} [CommSemiring R] {n : ℕ}
    (S : TaggedHypersurface n) (f : MvPolynomial (Fin (n + 1)) R) :
    IsPolynomialPresentation S f ↔
      (S.monomials.map Prod.snd).Nodup ∧ (S.monomials.map Prod.snd).toFinset = f.support ∧
        S.boundary = 0 ∧ ∀ p ∈ S.monomials, p.1 = canonicalTag p.2 := by rfl

/-- Every multivariate polynomial admits a valid `TaggedHypersurface` presentation. -/
theorem exists_isPolynomialPresentation {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    ∃ S : TaggedHypersurface n, IsPolynomialPresentation S f := by
  refine ⟨⟨f.support.toList.map fun e ↦ (canonicalTag e, e), 0⟩, ?_, ?_, rfl, ?_⟩
  · simpa [Function.comp_def] using f.support.nodup_toList
  · simp [Function.comp_def]
  · rintro ⟨t, e⟩ hmem
    rcases List.mem_map.mp hmem with ⟨e', _, hpair⟩; cases hpair; rfl

/-- Worked encoding example from Section 3.1 (`d = 3`, `f = z^p + x^3 y^2 + x^8`,
`∂ = (2, 1, 0)`). -/
def toyExampleHypersurface (p : ℕ) : TaggedHypersurface 2 where
  monomials := [ ("pure-z", Finsupp.equivFunOnFinite.symm ![0, 0, p]),
    ("mixed", Finsupp.equivFunOnFinite.symm ![3, 2, 0]),
    ("pure-x", Finsupp.equivFunOnFinite.symm ![8, 0, 0]) ]
  boundary := ![2, 1, 0]

/-- Worked polynomial `z^p + x^3 y^2 + x^8` in `R[x, y, z]` (`d = 3`). -/
def toyExamplePoly (R : Type*) [CommSemiring R] (p : ℕ) : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 2 ^ p + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 8

/-- In the worked `d = 3` example with `∂ = (2, 1, 0)`, `I_{𝔸^3}(E) = (x^2 y)`. -/
theorem toyExampleHypersurface_boundaryIdeal (R : Type*) [CommSemiring R] (p : ℕ) :
    boundaryIdeal R (toyExampleHypersurface p) =
      Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1} := by
  rw [boundaryIdeal_def]; congr 2
  have hb : boundaryFinsupp (toyExampleHypersurface p) =
      Finsupp.single (0 : Fin 3) 2 + Finsupp.single (1 : Fin 3) 1 := by
    ext v; fin_cases v <;> simp [boundaryFinsupp, toyExampleHypersurface]
  rw [hb, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-! ### 3. Order Proxy, Pure-`z` Order, Exceptional Exponent, and Initial Set -/

/-- Set `ℳ` of exponent vectors occurring in `S`. -/
def exponentSet {n : ℕ} (S : TaggedHypersurface n) : Finset (Fin (n + 1) →₀ ℕ) :=
  (S.monomials.map Prod.snd).toFinset

theorem exponentSet_def {n : ℕ} (S : TaggedHypersurface n) :
    exponentSet S = (S.monomials.map Prod.snd).toFinset := by rfl

@[simp] theorem mem_exponentSet_iff {n : ℕ} {S : TaggedHypersurface n} {e : Fin (n + 1) →₀ ℕ} :
    e ∈ exponentSet S ↔ ∃ t : String, (t, e) ∈ S.monomials := by simp [exponentSet]

@[simp] theorem exponentSet_nonempty_iff {n : ℕ} {S : TaggedHypersurface n} :
    (exponentSet S).Nonempty ↔ S.monomials ≠ [] := by
  cases h : S.monomials with
  | nil => simp [exponentSet, h]
  | cons p _ => exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨p.2, mem_exponentSet_iff.mpr ⟨p.1, by simp [h]⟩⟩⟩

/-- Set `ℳ_base = {e ∈ ℳ : e_z = 0}` of base exponent vectors. -/
def baseExponentSet {n : ℕ} (S : TaggedHypersurface n) : Finset (Fin (n + 1) →₀ ℕ) :=
  (exponentSet S).filter fun e ↦ e (Fin.last n) = 0

theorem baseExponentSet_def {n : ℕ} (S : TaggedHypersurface n) :
    baseExponentSet S = (exponentSet S).filter fun e ↦ e (Fin.last n) = 0 := by rfl

@[simp] theorem mem_baseExponentSet_iff {n : ℕ} {S : TaggedHypersurface n} {e : Fin (n + 1) →₀ ℕ} :
    e ∈ baseExponentSet S ↔ (∃ t : String, (t, e) ∈ S.monomials) ∧ e (Fin.last n) = 0 := by
  simp [baseExponentSet]

/-- Set of pure `z`-power exponent vectors occurring in `S`. -/
def pureZExponentSet {n : ℕ} (S : TaggedHypersurface n) : Finset (Fin (n + 1) →₀ ℕ) :=
  (exponentSet S).filter fun e ↦ isPureZExponent e = true

theorem pureZExponentSet_def {n : ℕ} (S : TaggedHypersurface n) :
    pureZExponentSet S = (exponentSet S).filter fun e ↦ isPureZExponent e = true := by rfl

@[simp] theorem mem_pureZExponentSet_iff {n : ℕ} {S : TaggedHypersurface n}
    {e : Fin (n + 1) →₀ ℕ} : e ∈ pureZExponentSet S ↔
      (∃ t : String, (t, e) ∈ S.monomials) ∧
        0 < e (Fin.last n) ∧ ∀ j : Fin n, e j.castSucc = 0 := by simp [pureZExponentSet]

/-- Order proxy `ord(I) = min_{e ∈ ℳ} |e|` (defaulting to `0` when `ℳ = ∅`). -/
def ordProxy {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  if h : (exponentSet S).Nonempty then (exponentSet S).inf' h expDeg else 0

theorem ordProxy_def {n : ℕ} (S : TaggedHypersurface n) :
    ordProxy S = if h : (exponentSet S).Nonempty then (exponentSet S).inf' h expDeg else 0 := by rfl

theorem ordProxy_le_expDeg {n : ℕ} {S : TaggedHypersurface n} {e : Fin (n + 1) →₀ ℕ}
    (he : e ∈ exponentSet S) : ordProxy S ≤ expDeg e := by
  have hne : (exponentSet S).Nonempty := ⟨e, he⟩
  simp only [ordProxy_def, hne, ↓reduceDIte]; exact Finset.inf'_le expDeg he

/-- Pure-`z` order `ord_z(I) = min {e_z : e ∈ pureZExponentSet S}` (defaulting to `0`). -/
def ordZ {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  if h : (pureZExponentSet S).Nonempty then (pureZExponentSet S).inf' h fun e ↦ e (Fin.last n)
  else 0

theorem ordZ_def {n : ℕ} (S : TaggedHypersurface n) : ordZ S =
    if h : (pureZExponentSet S).Nonempty then (pureZExponentSet S).inf' h fun e ↦ e (Fin.last n)
    else 0 := by rfl

theorem ordZ_le_last {n : ℕ} {S : TaggedHypersurface n} {e : Fin (n + 1) →₀ ℕ}
    (he : e ∈ pureZExponentSet S) : ordZ S ≤ e (Fin.last n) := by
  have hne : (pureZExponentSet S).Nonempty := ⟨e, he⟩
  simp only [ordZ_def, hne, ↓reduceDIte]; exact Finset.inf'_le (fun d ↦ d (Fin.last n)) he

/-- Exceptional exponent `exc(I)`: `ord_z(I)` if a pure `z`-power is present, else `ord(I)`. -/
def excExponent {n : ℕ} (S : TaggedHypersurface n) : ℕ :=
  if (pureZExponentSet S).Nonempty then ordZ S else ordProxy S

theorem excExponent_def {n : ℕ} (S : TaggedHypersurface n) :
    excExponent S = if (pureZExponentSet S).Nonempty then ordZ S else ordProxy S := by rfl

theorem excExponent_eq_of_unique_pureZ {n : ℕ} {S : TaggedHypersurface n}
    {e₀ : Fin (n + 1) →₀ ℕ} (he₀ : e₀ ∈ pureZExponentSet S)
    (hle : ∀ e ∈ pureZExponentSet S, e₀ (Fin.last n) ≤ e (Fin.last n)) :
    excExponent S = e₀ (Fin.last n) := by
  have hne : (pureZExponentSet S).Nonempty := ⟨e₀, he₀⟩
  simp only [excExponent_def, ordZ_def, hne, ↓reduceIte, ↓reduceDIte]
  exact le_antisymm (Finset.inf'_le _ he₀) (Finset.le_inf' hne _ hle)

private theorem foldr_min_le_mem {α : Type*} (f : α → ℕ) :
    ∀ (x : α) (xs : List α) {z : α}, z ∈ x :: xs →
      xs.foldr (fun y acc ↦ min (f y) acc) (f x) ≤ f z
  | _, [], _, hz => by rcases List.mem_singleton.mp hz with rfl; exact le_rfl
  | x, y :: xs, z, hz => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hz with hzx | h1
    · subst z; exact le_trans (Nat.min_le_right _ _) (foldr_min_le_mem f x xs List.mem_cons_self)
    · rcases List.mem_cons.mp h1 with hzy | h2
      · subst z; exact Nat.min_le_left _ _
      · exact le_trans (Nat.min_le_right _ _)
          (foldr_min_le_mem f x xs (List.mem_cons_of_mem _ h2))

private theorem exists_mem_foldr_min {α : Type*} (f : α → ℕ) :
    ∀ (x : α) (xs : List α), ∃ z ∈ x :: xs, f z = xs.foldr (fun y acc ↦ min (f y) acc) (f x)
  | x, [] => ⟨x, List.mem_cons_self, rfl⟩
  | x, y :: xs => by
    obtain ⟨z, hz, hfz⟩ := exists_mem_foldr_min f x xs
    simp only [List.foldr_cons, ← hfz]
    rcases min_cases (f y) (f z) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, hm.symm⟩
    · refine ⟨z, ?_, hm.symm⟩
      rcases List.mem_cons.mp hz with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxs)

private theorem foldr_min_eq_inf'_of_toFinset {α : Type*} [DecidableEq α] (f : α → ℕ)
    (x : α) (xs : List α) {s : Finset α} (hs : (x :: xs).toFinset = s) (hne : s.Nonempty) :
    xs.foldr (fun y acc ↦ min (f y) acc) (f x) = s.inf' hne f := by
  refine le_antisymm (Finset.le_inf' hne f fun z hz ↦ ?_) ?_
  · exact foldr_min_le_mem f x xs (List.mem_toFinset.mp (hs.symm ▸ hz))
  · obtain ⟨z, hz, hfz⟩ := exists_mem_foldr_min f x xs
    exact hfz ▸ Finset.inf'_le f (hs ▸ List.mem_toFinset.mpr hz)

private theorem foldr_min_map_eq {α : Type*} (f : α → ℕ) (x : α) (xs : List α) :
    (xs.map f).foldr min (f x) = xs.foldr (fun y acc ↦ min (f y) acc) (f x) := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih]

theorem ordProxy_eq_foldr {n : ℕ} (S : TaggedHypersurface n) :
    ordProxy S = match S.monomials.map (expDeg ∘ Prod.snd) with
      | [] => 0 | d :: ds => ds.foldr min d := by
  cases h : S.monomials with
  | nil => simp [ordProxy, exponentSet, h]
  | cons p ms =>
    have hfin : (exponentSet S).Nonempty := ⟨p.2, mem_exponentSet_iff.mpr ⟨p.1, by simp [h]⟩⟩
    have hexp : (p.2 :: ms.map Prod.snd).toFinset = exponentSet S := by simp [exponentSet, h]
    simp only [ordProxy_def, hfin, ↓reduceDIte, List.map_cons, Function.comp_apply]
    have hm : ms.map (expDeg ∘ Prod.snd) = (ms.map Prod.snd).map expDeg := by simp [List.map_map]
    rw [hm, foldr_min_map_eq]
    exact (foldr_min_eq_inf'_of_toFinset expDeg p.2 (ms.map Prod.snd) hexp hfin).symm

theorem ordZ_eq_foldr {n : ℕ} (S : TaggedHypersurface n) : ordZ S =
    match (S.monomials.filter fun p ↦ isPureZExponent p.2).map (fun p ↦ p.2 (Fin.last n)) with
    | [] => 0 | d :: ds => ds.foldr min d := by
  set ps := S.monomials.filter fun p ↦ isPureZExponent p.2
  have hfin_eq : (ps.map Prod.snd).toFinset = pureZExponentSet S := by
    ext e; simp [ps, pureZExponentSet, exponentSet]
  cases hps : ps with
  | nil =>
    have hemp : ¬ (pureZExponentSet S).Nonempty := by simp [← hfin_eq, hps]
    simp [ordZ_def, hemp]
  | cons q qs =>
    have hset : (q.2 :: qs.map Prod.snd).toFinset = pureZExponentSet S := by
      simpa [hps] using hfin_eq
    have hne : (pureZExponentSet S).Nonempty :=
      ⟨q.2, hset ▸ List.mem_toFinset.mpr List.mem_cons_self⟩
    simp only [ordZ_def, hne, ↓reduceDIte, List.map_cons]
    have hm : qs.map (fun p : String × (Fin (n + 1) →₀ ℕ) ↦ p.2 (Fin.last n)) =
        (qs.map Prod.snd).map (fun e ↦ e (Fin.last n)) := by simp [List.map_map]
    rw [hm]; symm
    rw [foldr_min_map_eq (fun e : Fin (n + 1) →₀ ℕ ↦ e (Fin.last n)) q.2 (qs.map Prod.snd)]
    exact foldr_min_eq_inf'_of_toFinset (fun e ↦ e (Fin.last n)) q.2 (qs.map Prod.snd) hset hne

theorem excExponent_eq_ite_any {n : ℕ} (S : TaggedHypersurface n) :
    excExponent S =
      if S.monomials.any (fun p ↦ isPureZExponent p.2) then ordZ S else ordProxy S := by
  have hany : S.monomials.any (fun p ↦ isPureZExponent p.2) = true ↔
      (pureZExponentSet S).Nonempty := by
    simp only [List.any_eq_true, Prod.exists, Finset.Nonempty, mem_pureZExponentSet_iff,
      ← isPureZExponent_eq_true_iff]
    exact ⟨fun ⟨t, e, hm, hz⟩ ↦ ⟨e, ⟨t, hm⟩, hz⟩, fun ⟨e, ⟨t, hm⟩, hz⟩ ↦ ⟨t, e, hm, hz⟩⟩
  cases h : S.monomials.any (fun p ↦ isPureZExponent p.2)
  · have hn : ¬ (pureZExponentSet S).Nonempty := fun hp ↦ by rw [← hany, h] at hp; cases hp
    simp [excExponent_def, hn]
  · simp [excExponent_def, hany.mp h]

/-- Initial exponent set `ℳ_min = {e ∈ ℳ : |e| = exc(I)}`. -/
def initialExponentSet {n : ℕ} (S : TaggedHypersurface n) : Finset (Fin (n + 1) →₀ ℕ) :=
  (exponentSet S).filter fun e ↦ expDeg e = excExponent S

theorem initialExponentSet_def {n : ℕ} (S : TaggedHypersurface n) :
    initialExponentSet S = (exponentSet S).filter fun e ↦ expDeg e = excExponent S := by rfl

@[simp] theorem mem_initialExponentSet_iff {n : ℕ} {S : TaggedHypersurface n}
    {e : Fin (n + 1) →₀ ℕ} : e ∈ initialExponentSet S ↔
      (∃ t : String, (t, e) ∈ S.monomials) ∧ expDeg e = excExponent S := by
  simp [initialExponentSet]

/-- For every nonempty tagged hypersurface, the initial exponent set `ℳ_min` is nonempty. -/
theorem initialExponentSet_nonempty {n : ℕ} {S : TaggedHypersurface n}
    (hS : S.monomials ≠ []) : (initialExponentSet S).Nonempty := by
  by_cases hz : (pureZExponentSet S).Nonempty
  · obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hz (fun d ↦ d (Fin.last n))
    refine ⟨e, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, ?_⟩⟩
    rw [expDeg_of_isPureZExponent (Finset.mem_filter.mp he).2]
    simp [excExponent_def, ordZ_def, hz, hmin.symm]
  · have hE : (exponentSet S).Nonempty := exponentSet_nonempty_iff.mpr hS
    obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hE expDeg
    exact ⟨e, Finset.mem_filter.mpr
      ⟨he, by simp [excExponent_def, ordProxy_def, hz, hE, hmin.symm]⟩⟩

/-! ### 4. Canonical Center Selection, Boundary Update, Rewrite, and Trajectory -/

/-- Canonical blow-up center: `V(x_j, z)` (`baseElim j`) or `V(z)` (`elimDivisor`). -/
inductive BlowupCenter (n : ℕ) where
  /-- Codimension-2 coordinate stratum `V(x_j, z)` associated to base coordinate `j`. -/
  | baseElim (j : Fin n)
  /-- Divisor-type normalization fallback `V(z)` when no base monomials occur. -/
  | elimDivisor
  deriving DecidableEq, Repr

/-- Chart coordinate `v` selected by a canonical blow-up center (`x_j` or `z`). -/
def BlowupCenter.chartVar {n : ℕ} : BlowupCenter n → Fin (n + 1)
  | .baseElim j => j.castSucc
  | .elimDivisor => Fin.last n

@[simp] theorem BlowupCenter.chartVar_baseElim {n : ℕ} (j : Fin n) :
    (BlowupCenter.baseElim j).chartVar = j.castSucc := by rfl
@[simp] theorem BlowupCenter.chartVar_elimDivisor {n : ℕ} :
    (BlowupCenter.elimDivisor : BlowupCenter n).chartVar = Fin.last n := by rfl

private theorem exists_find?_of_mem {α : Type*} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l) (hp : p x = true) : ∃ y, l.find? p = some y :=
  Option.ne_none_iff_exists'.mp fun hnone ↦ absurd hp (List.find?_eq_none.mp hnone x hx)

/-- Extracts `(j, e_j)` when `e` is a pure base monomial `x_j^a`, and `none` otherwise. -/
def pureBaseEntry? {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : Option (Fin n × ℕ) :=
  if isPureBaseExponent e then
    ((List.finRange n).find? fun j ↦ decide (0 < e j.castSucc)).map fun j ↦ (j, e j.castSucc)
  else none

theorem pureBaseEntry?_def {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : pureBaseEntry? e =
    if isPureBaseExponent e then
      ((List.finRange n).find? fun j ↦ decide (0 < e j.castSucc)).map fun j ↦ (j, e j.castSucc)
    else none := by rfl

private theorem pureBaseEntry?_eq_some_iff {n : ℕ} {e : Fin (n + 1) →₀ ℕ} {j : Fin n} {a : ℕ} :
    pureBaseEntry? e = some (j, a) ↔
      isPureBaseExponent e = true ∧ 0 < e j.castSucc ∧ e j.castSucc = a := by
  unfold pureBaseEntry?; cases hp : isPureBaseExponent e
  · simp
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp ((isPureBaseExponent_eq_true_iff e).mp hp).2
    have huniq : ∀ k : Fin n, 0 < e k.castSucc ↔ k = j₀ := fun k ↦ by
      simpa using Finset.ext_iff.mp hj₀ k
    obtain ⟨y, hy⟩ := exists_find?_of_mem (List.mem_finRange j₀)
      (p := fun k : Fin n ↦ decide (0 < e k.castSucc)) (decide_eq_true ((huniq j₀).mpr rfl))
    have hypos := List.find?_some hy
    have hyj : y = j₀ := (huniq y).mp (of_decide_eq_true hypos); subst hyj
    simp only [↓reduceIte, hy, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ (huniq y).mpr rfl, h1 ▸ h2⟩,
      fun ⟨hj, ha⟩ ↦ ⟨((huniq j).mp hj).symm, (huniq j).mp hj ▸ ha⟩⟩

/-- Deterministic canonical center selection `C(S)` from Section 3.2. -/
def selectCenter {n : ℕ} (S : TaggedHypersurface n) : BlowupCenter n :=
  match S.monomials.filterMap fun p ↦ pureBaseEntry? p.2 with
  | p0 :: ps =>
    let maxA := (p0 :: ps).foldr (fun p acc ↦ max p.2 acc) 0
    match (p0 :: ps).find? fun p ↦ p.2 == maxA with
    | some (j, _) => .baseElim j | none => .elimDivisor
  | [] =>
    match (S.monomials.map Prod.snd).filter isBaseExponent with
    | b0 :: bs =>
      let minDeg := bs.foldr (fun e acc ↦ min (expDeg e) acc) (expDeg b0)
      match (b0 :: bs).find? fun e ↦ expDeg e == minDeg with
      | some e =>
        let maxCoord := (List.finRange n).foldr (fun k acc ↦ max (e k.castSucc) acc) 0
        match (List.finRange n).find? fun k ↦ e k.castSucc == maxCoord with
        | some j => .baseElim j | none => .elimDivisor
      | none => .elimDivisor
    | [] => .elimDivisor

theorem selectCenter_def {n : ℕ} (S : TaggedHypersurface n) : selectCenter S =
    match S.monomials.filterMap fun p ↦ pureBaseEntry? p.2 with
    | p0 :: ps =>
      let maxA := (p0 :: ps).foldr (fun p acc ↦ max p.2 acc) 0
      match (p0 :: ps).find? fun p ↦ p.2 == maxA with
      | some (j, _) => .baseElim j | none => .elimDivisor
    | [] =>
      match (S.monomials.map Prod.snd).filter isBaseExponent with
      | b0 :: bs =>
        let minDeg := bs.foldr (fun e acc ↦ min (expDeg e) acc) (expDeg b0)
        match (b0 :: bs).find? fun e ↦ expDeg e == minDeg with
        | some e =>
          let maxCoord := (List.finRange n).foldr (fun k acc ↦ max (e k.castSucc) acc) 0
          match (List.finRange n).find? fun k ↦ e k.castSucc == maxCoord with
          | some j => .baseElim j | none => .elimDivisor
        | none => .elimDivisor
      | [] => .elimDivisor := by rfl

private theorem foldr_max_zero_le {α : Type*} (f : α → ℕ) {M : ℕ} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ M) → l.foldr (fun x acc ↦ max (f x) acc) 0 ≤ M
  | [], _ => Nat.zero_le _
  | x :: _, hle => max_le (hle x List.mem_cons_self)
      (foldr_max_zero_le f fun y hy ↦ hle y (List.mem_cons_of_mem _ hy))

private theorem le_foldr_max_zero {α : Type*} (f : α → ℕ) {x₀ : α} :
    ∀ {l : List α}, x₀ ∈ l → f x₀ ≤ l.foldr (fun x acc ↦ max (f x) acc) 0
  | [], hx => nomatch hx
  | _ :: _, hx => by
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact le_trans (le_foldr_max_zero f hxs) (Nat.le_max_right _ _)

private theorem foldr_max_zero_eq {α : Type*} (f : α → ℕ) {l : List α} {x₀ : α}
    (hx₀ : x₀ ∈ l) (hle : ∀ x ∈ l, f x ≤ f x₀) :
    l.foldr (fun x acc ↦ max (f x) acc) 0 = f x₀ :=
  le_antisymm (foldr_max_zero_le f hle) (le_foldr_max_zero f hx₀)

/-- Order-independent center selection when a unique pure base monomial achieves the strictly
largest exponent. -/
theorem selectCenter_of_pureBase {n : ℕ} {S : TaggedHypersurface n}
    {e₀ : Fin (n + 1) →₀ ℕ} {j : Fin n}
    (he₀ : e₀ ∈ exponentSet S) (hpure : isPureBaseExponent e₀ = true) (hj : 0 < e₀ j.castSucc)
    (hmax : ∀ e ∈ exponentSet S, isPureBaseExponent e = true → e ≠ e₀ →
      expDeg e < e₀ j.castSucc) : selectCenter S = .baseElim j := by
  obtain ⟨t₀, ht₀⟩ := mem_exponentSet_iff.mp he₀
  have hmem₀ : (j, e₀ j.castSucc) ∈ S.monomials.filterMap (fun p ↦ pureBaseEntry? p.2) :=
    List.mem_filterMap.mpr ⟨(t₀, e₀), ht₀, pureBaseEntry?_eq_some_iff.mpr ⟨hpure, hj, rfl⟩⟩
  rw [selectCenter_def]
  generalize hpe : (S.monomials.filterMap fun p ↦ pureBaseEntry? p.2) = pe at hmem₀ ⊢
  cases pe with
  | nil => cases hmem₀
  | cons p0 ps =>
    have hbound : ∀ q ∈ p0 :: ps, q.2 ≤ e₀ j.castSucc ∧ (q.2 = e₀ j.castSucc → q.1 = j) := by
      rintro ⟨k, a⟩ hq
      rcases List.mem_filterMap.mp (hpe ▸ hq) with ⟨⟨t, e⟩, hte, hsome⟩
      obtain ⟨hpe_e, hk, rfl⟩ := pureBaseEntry?_eq_some_iff.mp hsome
      by_cases hee : e = e₀
      · subst e
        have hs1 := pureBaseEntry?_eq_some_iff.mpr ⟨hpure, hj, rfl⟩
        have hs2 := pureBaseEntry?_eq_some_iff.mpr ⟨hpure, hk, rfl⟩
        have hjk : j = k := congrArg Prod.fst (Option.some.inj (hs1.symm.trans hs2))
        subst hjk; exact ⟨le_rfl, fun _ ↦ rfl⟩
      · have hlt := lt_of_le_of_lt (apply_le_expDeg e k.castSucc)
          (hmax e (mem_exponentSet_iff.mpr ⟨t, hte⟩) hpe_e hee)
        exact ⟨le_of_lt hlt, fun heq ↦ absurd heq (ne_of_lt hlt)⟩
    have hmaxA : (p0 :: ps).foldr (fun p acc ↦ max p.2 acc) 0 = e₀ j.castSucc :=
      foldr_max_zero_eq Prod.snd hmem₀ fun q hq ↦ (hbound q hq).1
    dsimp only; rw [hmaxA]
    obtain ⟨⟨k, a⟩, hfk⟩ :=
      exists_find?_of_mem hmem₀ (p := fun p ↦ p.2 == e₀ j.castSucc) (by simp)
    rw [hfk]; dsimp only
    exact congrArg BlowupCenter.baseElim
      ((hbound (k, a) (List.mem_of_find?_eq_some hfk)).2 (by simpa using List.find?_some hfk))

/-- Order-independent center selection when no pure base monomials occur, a unique base
monomial `e₀` achieves minimal degree, and `j` is the unique maximal base coordinate of `e₀`. -/
theorem selectCenter_of_unique_min_base {n : ℕ} {S : TaggedHypersurface n}
    {e₀ : Fin (n + 1) →₀ ℕ} {j : Fin n}
    (hnoPure : ∀ e ∈ exponentSet S, isPureBaseExponent e = false) (he₀ : e₀ ∈ baseExponentSet S)
    (hmin : ∀ e ∈ baseExponentSet S, e ≠ e₀ → expDeg e₀ < expDeg e)
    (hj : ∀ k : Fin n, k ≠ j → e₀ k.castSucc < e₀ j.castSucc) : selectCenter S = .baseElim j := by
  have hpe : (S.monomials.filterMap fun p ↦ pureBaseEntry? p.2) = [] :=
    List.filterMap_eq_nil_iff.mpr fun ⟨t, e⟩ hte ↦ by
      simp [pureBaseEntry?, hnoPure e (mem_exponentSet_iff.mpr ⟨t, hte⟩)]
  obtain ⟨⟨t₀, ht₀⟩, hz₀⟩ := mem_baseExponentSet_iff.mp he₀
  have hbe₀ : e₀ ∈ (S.monomials.map Prod.snd).filter isBaseExponent :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem ht₀, (isBaseExponent_eq_true_iff e₀).mpr hz₀⟩
  rw [selectCenter_def, hpe]
  generalize hbe : (S.monomials.map Prod.snd).filter isBaseExponent = be at hbe₀ ⊢
  cases be with
  | nil => cases hbe₀
  | cons b0 bs =>
    have hsub : ∀ e ∈ b0 :: bs, e ∈ baseExponentSet S := fun e he ↦ by
      rcases List.mem_filter.mp (hbe ▸ he) with ⟨hm, hb⟩
      rcases List.mem_map.mp hm with ⟨⟨t, d⟩, htd, rfl⟩
      exact mem_baseExponentSet_iff.mpr ⟨⟨t, htd⟩, (isBaseExponent_eq_true_iff d).mp hb⟩
    have hmin_eq : bs.foldr (fun e acc ↦ min (expDeg e) acc) (expDeg b0) = expDeg e₀ := by
      have hne : (b0 :: bs).toFinset.Nonempty := ⟨b0, List.mem_toFinset.mpr List.mem_cons_self⟩
      rw [foldr_min_eq_inf'_of_toFinset expDeg b0 bs rfl hne]
      refine le_antisymm (Finset.inf'_le expDeg (List.mem_toFinset.mpr hbe₀))
        (Finset.le_inf' _ _ fun e he ↦ ?_)
      by_cases hee : e = e₀
      · subst e; exact le_rfl
      · exact le_of_lt (hmin e (hsub e (List.mem_toFinset.mp he)) hee)
    dsimp only; rw [hmin_eq]
    obtain ⟨d, hd⟩ := exists_find?_of_mem hbe₀ (p := fun e ↦ expDeg e == expDeg e₀) (by simp)
    have hde : d = e₀ := by
      by_contra hne
      exact ne_of_gt (hmin d (hsub d (List.mem_of_find?_eq_some hd)) hne)
        (by simpa using List.find?_some hd)
    subst d; rw [hd]
    have hmaxC : (List.finRange n).foldr (fun k acc ↦ max (e₀ k.castSucc) acc) 0 =
        e₀ j.castSucc :=
      foldr_max_zero_eq (fun k : Fin n ↦ e₀ k.castSucc) (List.mem_finRange j) fun k _ ↦ by
        by_cases hkj : k = j
        · subst k; exact le_rfl
        · exact le_of_lt (hj k hkj)
    dsimp only; rw [hmaxC]
    obtain ⟨k, hk⟩ := exists_find?_of_mem (List.mem_finRange j)
      (p := fun k : Fin n ↦ e₀ k.castSucc == e₀ j.castSucc) (by simp)
    have hkj : k = j := by
      by_contra hne
      exact ne_of_lt (hj k hne) (by simpa using List.find?_some hk)
    subst k; rw [hk]

/-- When no base monomials occur, `selectCenter` selects the divisor fallback `V(z)`. -/
theorem selectCenter_eq_elimDivisor_of_baseExponentSet_empty {n : ℕ}
    {S : TaggedHypersurface n} (h : baseExponentSet S = ∅) : selectCenter S = .elimDivisor := by
  have hnoBase : ∀ p ∈ S.monomials, p.2 (Fin.last n) ≠ 0 := fun ⟨t, e⟩ hte hz ↦
    Finset.notMem_empty e (h ▸ mem_baseExponentSet_iff.mpr ⟨⟨t, hte⟩, hz⟩)
  have hpe : (S.monomials.filterMap fun p ↦ pureBaseEntry? p.2) = [] :=
    List.filterMap_eq_nil_iff.mpr fun ⟨t, e⟩ hte ↦ by
      have hpf : isPureBaseExponent e = false := Bool.eq_false_iff.mpr fun hp ↦
        hnoBase (t, e) hte ((isPureBaseExponent_eq_true_iff e).mp hp).1
      simp [pureBaseEntry?, hpf]
  have hbe : (S.monomials.map Prod.snd).filter isBaseExponent = [] :=
    List.filter_eq_nil_iff.mpr fun e he ↦ by
      rcases List.mem_map.mp he with ⟨p, hp, rfl⟩; simp [isBaseExponent_eq_true_iff, hnoBase p hp]
  rw [selectCenter_def, hpe, hbe]

/-- Exceptional boundary multiplicity update rule for a blow-up step with center `c`. -/
def updateBoundary {n : ℕ} (bnd : Fin (n + 1) → ℕ) (c : BlowupCenter n) (exc : ℕ) :
    Fin (n + 1) → ℕ :=
  fun u ↦ (if u = c.chartVar ∨ u = Fin.last n then bnd u else 0) +
    (if u = c.chartVar then exc else 0)

theorem updateBoundary_def {n : ℕ} (bnd : Fin (n + 1) → ℕ) (c : BlowupCenter n)
    (exc : ℕ) (u : Fin (n + 1)) : updateBoundary bnd c exc u =
      (if u = c.chartVar ∨ u = Fin.last n then bnd u else 0) +
        (if u = c.chartVar then exc else 0) := by rfl

@[simp] theorem updateBoundary_baseElim_self {n : ℕ} (bnd : Fin (n + 1) → ℕ) (j : Fin n)
    (exc : ℕ) : updateBoundary bnd (.baseElim j) exc j.castSucc = bnd j.castSucc + exc := by
  simp [updateBoundary]

@[simp] theorem updateBoundary_baseElim_last {n : ℕ} (bnd : Fin (n + 1) → ℕ) (j : Fin n)
    (exc : ℕ) : updateBoundary bnd (.baseElim j) exc (Fin.last n) = bnd (Fin.last n) := by
  simp [updateBoundary, (Fin.castSucc_ne_last j).symm]

theorem updateBoundary_baseElim_other {n : ℕ} (bnd : Fin (n + 1) → ℕ) (j : Fin n) (exc : ℕ)
    {u : Fin (n + 1)} (hu1 : u ≠ j.castSucc) (hu2 : u ≠ Fin.last n) :
    updateBoundary bnd (.baseElim j) exc u = 0 := by simp [updateBoundary, hu1, hu2]

@[simp] theorem updateBoundary_elimDivisor_last {n : ℕ} (bnd : Fin (n + 1) → ℕ) (exc : ℕ) :
    updateBoundary bnd .elimDivisor exc (Fin.last n) = bnd (Fin.last n) + exc := by
  simp [updateBoundary]

theorem updateBoundary_elimDivisor_ne {n : ℕ} (bnd : Fin (n + 1) → ℕ) (exc : ℕ)
    {u : Fin (n + 1)} (hu : u ≠ Fin.last n) :
    updateBoundary bnd .elimDivisor exc u = 0 := by simp [updateBoundary, hu]

/-- Deterministic chart exponent rewrite in chart variable `v` with exceptional factor `exc`. -/
def rewriteExponent {n : ℕ} (v : Fin (n + 1)) (exc : ℕ) (e : Fin (n + 1) →₀ ℕ) :
    Fin (n + 1) →₀ ℕ :=
  let e1 := if 0 < e (Fin.last n) then e.update v (e v + e (Fin.last n)) else e
  e1.update v (e1 v - exc)

theorem rewriteExponent_def {n : ℕ} (v : Fin (n + 1)) (exc : ℕ) (e : Fin (n + 1) →₀ ℕ) :
    rewriteExponent v exc e =
      (let e1 := if 0 < e (Fin.last n) then e.update v (e v + e (Fin.last n)) else e
       e1.update v (e1 v - exc)) := by rfl

@[simp] theorem rewriteExponent_apply_self {n : ℕ} (v : Fin (n + 1)) (exc : ℕ)
    (e : Fin (n + 1) →₀ ℕ) : rewriteExponent v exc e v = e v + e (Fin.last n) - exc := by
  rw [rewriteExponent_def]; split_ifs with hz
  · simp
  · simp [Nat.eq_zero_of_not_pos hz]

@[simp] theorem rewriteExponent_apply_ne {n : ℕ} (v : Fin (n + 1)) (exc : ℕ)
    (e : Fin (n + 1) →₀ ℕ) {u : Fin (n + 1)} (hu : u ≠ v) :
    rewriteExponent v exc e u = e u := by
  rw [rewriteExponent_def]; split_ifs <;> simp [Finsupp.update_apply, hu]

/-- A pure leading `z^p` term with `exc = p` is preserved unchanged in every chart `v`. -/
@[simp] theorem rewriteExponent_single_last {n : ℕ} (v : Fin (n + 1)) (p : ℕ) :
    rewriteExponent v p (Finsupp.single (Fin.last n) p) = Finsupp.single (Fin.last n) p := by
  ext u; by_cases huv : u = v
  · subst huv; by_cases hv : u = Fin.last n <;> simp [hv]
  · simp [huv]

/-- Monomial list rewrite: transforms each exponent vector in chart `v`, preserves tags,
and discards unit (`0`-exponent) monomials. -/
def rewriteMonomials {n : ℕ} (v : Fin (n + 1)) (exc : ℕ)
    (ms : List (String × (Fin (n + 1) →₀ ℕ))) : List (String × (Fin (n + 1) →₀ ℕ)) :=
  ms.filterMap fun (t, e) ↦
    let e' := rewriteExponent v exc e
    if e' = 0 then none else some (t, e')

theorem rewriteMonomials_def {n : ℕ} (v : Fin (n + 1)) (exc : ℕ)
    (ms : List (String × (Fin (n + 1) →₀ ℕ))) : rewriteMonomials v exc ms =
      ms.filterMap fun (t, e) ↦
        let e' := rewriteExponent v exc e
        if e' = 0 then none else some (t, e') := by rfl

@[simp] theorem rewriteMonomials_nil {n : ℕ} (v : Fin (n + 1)) (exc : ℕ) :
    rewriteMonomials v exc [] = [] := by rfl

@[simp] theorem rewriteMonomials_cons {n : ℕ} (v : Fin (n + 1)) (exc : ℕ)
    (t : String) (e : Fin (n + 1) →₀ ℕ) (ms : List (String × (Fin (n + 1) →₀ ℕ))) :
    rewriteMonomials v exc ((t, e) :: ms) =
      if rewriteExponent v exc e = 0 then rewriteMonomials v exc ms
      else (t, rewriteExponent v exc e) :: rewriteMonomials v exc ms := by
  simp only [rewriteMonomials, List.filterMap_cons]; split_ifs <;> rfl

/-- Single canonical deterministic blow-up step `S ↦ S'`. -/
def simulatorStep {n : ℕ} (S : TaggedHypersurface n) : TaggedHypersurface n :=
  let exc := excExponent S
  let c := selectCenter S
  ⟨rewriteMonomials c.chartVar exc S.monomials, updateBoundary S.boundary c exc⟩

theorem simulatorStep_def {n : ℕ} (S : TaggedHypersurface n) : simulatorStep S =
    ⟨rewriteMonomials (selectCenter S).chartVar (excExponent S) S.monomials,
      updateBoundary S.boundary (selectCenter S) (excExponent S)⟩ := by rfl

theorem exponentSet_simulatorStep {n : ℕ} (S : TaggedHypersurface n) :
    exponentSet (simulatorStep S) =
      ((exponentSet S).image
        (rewriteExponent (selectCenter S).chartVar (excExponent S))).erase 0 := by
  ext e'
  simp only [mem_exponentSet_iff, simulatorStep_def, rewriteMonomials_def, List.mem_filterMap,
    Prod.exists, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨t, t₀, e, hm, hopt⟩
    split_ifs at hopt with h0; cases hopt; exact ⟨h0, e, ⟨t, hm⟩, rfl⟩
  · rintro ⟨hne, e, ⟨t₀, hm⟩, rfl⟩; exact ⟨t₀, t₀, e, hm, by simp [hne]⟩

/-- `k`-fold canonical blow-up trajectory starting at `S`. -/
def simulatorTrajectory {n : ℕ} (S : TaggedHypersurface n) : ℕ → TaggedHypersurface n
  | 0 => S
  | k + 1 => simulatorStep (simulatorTrajectory S k)

@[simp] theorem simulatorTrajectory_zero {n : ℕ} (S : TaggedHypersurface n) :
    simulatorTrajectory S 0 = S := by rfl
@[simp] theorem simulatorTrajectory_succ {n : ℕ} (S : TaggedHypersurface n) (k : ℕ) :
    simulatorTrajectory S (k + 1) = simulatorStep (simulatorTrajectory S k) := by rfl

theorem simulatorTrajectory_eq_iterate {n : ℕ} (S : TaggedHypersurface n) (k : ℕ) :
    simulatorTrajectory S k = simulatorStep^[k] S := by
  induction k with
  | zero => rfl
  | succ k ih => rw [simulatorTrajectory_succ, ih, Function.iterate_succ_apply']

/-- Boolean check for the monomial-phase stopping regime (`e_z = 0` and monomial-phase tags). -/
def isMonomialPhaseBool {n : ℕ} (S : TaggedHypersurface n) : Bool :=
  (S.monomials.all fun (_, e) ↦ e (Fin.last n) == 0) &&
    (S.monomials.all fun (t, _) ↦ isMonomialPhaseTag t)

theorem isMonomialPhaseBool_def {n : ℕ} (S : TaggedHypersurface n) : isMonomialPhaseBool S =
    ((S.monomials.all fun (_, e) ↦ e (Fin.last n) == 0) &&
      (S.monomials.all fun (t, _) ↦ isMonomialPhaseTag t)) := by rfl

/-- Propositional monomial-phase stopping condition. -/
def IsMonomialPhase {n : ℕ} (S : TaggedHypersurface n) : Prop := isMonomialPhaseBool S = true

theorem isMonomialPhase_def {n : ℕ} (S : TaggedHypersurface n) :
    IsMonomialPhase S = (isMonomialPhaseBool S = true) := by rfl

@[simp] theorem isMonomialPhase_iff {n : ℕ} (S : TaggedHypersurface n) :
    IsMonomialPhase S ↔ (∀ p ∈ S.monomials, p.2 (Fin.last n) = 0) ∧
      (∀ p ∈ S.monomials, p.1 = "pure-base" ∨ p.1 = "pure-x" ∨ p.1 = "pure-y" ∨
        p.1 = "pure-w" ∨ p.1 = "monomial" ∨ p.1 = "toroidal") := by
  simp [IsMonomialPhase, isMonomialPhaseBool]

/-! ### 5. Four-Dimensional (`n = 3`, `(x, y, w, z)`) Exponent Helpers -/

/-- Exponent constructor `(ex, ey, ew, ez)` in ambient dimension `4` (`n = 3`). -/
def mkExp4 (ex ey ew ez : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![ex, ey, ew, ez]

theorem mkExp4_def (ex ey ew ez : ℕ) :
    mkExp4 ex ey ew ez = Finsupp.equivFunOnFinite.symm ![ex, ey, ew, ez] := by rfl

@[simp] theorem mkExp4_zero_idx (ex ey ew ez : ℕ) : mkExp4 ex ey ew ez 0 = ex := by rfl
@[simp] theorem mkExp4_one_idx (ex ey ew ez : ℕ) : mkExp4 ex ey ew ez 1 = ey := by rfl
@[simp] theorem mkExp4_two_idx (ex ey ew ez : ℕ) : mkExp4 ex ey ew ez 2 = ew := by rfl
@[simp] theorem mkExp4_three_idx (ex ey ew ez : ℕ) : mkExp4 ex ey ew ez 3 = ez := by rfl
@[simp] theorem mkExp4_last (ex ey ew ez : ℕ) : mkExp4 ex ey ew ez (Fin.last 3) = ez := by rfl

@[simp] theorem mkExp4_eq_zero_iff (ex ey ew ez : ℕ) :
    mkExp4 ex ey ew ez = 0 ↔ ex = 0 ∧ ey = 0 ∧ ew = 0 ∧ ez = 0 := by
  refine ⟨fun h ↦ ⟨by simpa using Finsupp.ext_iff.mp h 0, by simpa using Finsupp.ext_iff.mp h 1,
    by simpa using Finsupp.ext_iff.mp h 2, by simpa using Finsupp.ext_iff.mp h 3⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; ext v; fin_cases v <;> rfl

@[simp] theorem mkExp4_inj (a1 b1 c1 d1 a2 b2 c2 d2 : ℕ) :
    mkExp4 a1 b1 c1 d1 = mkExp4 a2 b2 c2 d2 ↔ a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 := by
  refine ⟨fun h ↦ ⟨by simpa using Finsupp.ext_iff.mp h 0, by simpa using Finsupp.ext_iff.mp h 1,
    by simpa using Finsupp.ext_iff.mp h 2, by simpa using Finsupp.ext_iff.mp h 3⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

@[simp] theorem expDeg_mkExp4 (ex ey ew ez : ℕ) :
    expDeg (mkExp4 ex ey ew ez) = ex + ey + ew + ez := by
  rw [expDeg_eq_sum_univ, Fin.sum_univ_four]; simp [Nat.add_assoc]

@[simp] theorem isBaseExponent_mkExp4 (ex ey ew ez : ℕ) :
    isBaseExponent (mkExp4 ex ey ew ez) = (ez == 0) := by rfl

@[simp] theorem isPureZExponent_mkExp4 (ex ey ew ez : ℕ) :
    isPureZExponent (mkExp4 ex ey ew ez) =
      (decide (0 < ez) && (ex == 0) && (ey == 0) && (ew == 0)) := by
  rw [Bool.eq_iff_iff]; simp [Fin.forall_fin_succ, Bool.and_assoc]

@[simp] theorem isPureBaseExponent_mkExp4 (ex ey ew ez : ℕ) :
    isPureBaseExponent (mkExp4 ex ey ew ez) = ((ez == 0) &&
      ((decide (0 < ex) && (ey == 0) && (ew == 0)) ||
        ((ex == 0) && decide (0 < ey) && (ew == 0)) ||
        ((ex == 0) && (ey == 0) && decide (0 < ew)))) := by
  rw [Bool.eq_iff_iff]
  simp only [isPureBaseExponent_eq_true_iff, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  refine and_congr_right fun _ ↦ ?_
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  by_cases hx : 0 < ex <;> by_cases hy : 0 < ey <;> by_cases hw : 0 < ew <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hx, hy, hw] <;> omega

@[simp] theorem pureBaseEntry?_mkExp4 (ex ey ew ez : ℕ) :
    pureBaseEntry? (mkExp4 ex ey ew ez) =
      if ez = 0 then
        if 0 < ex ∧ ey = 0 ∧ ew = 0 then some (0, ex)
        else if ex = 0 ∧ 0 < ey ∧ ew = 0 then some (1, ey)
        else if ex = 0 ∧ ey = 0 ∧ 0 < ew then some (2, ew)
        else none
      else none := by
  have hr : List.finRange 3 = [0, 1, 2] := by decide
  rw [pureBaseEntry?_def, isPureBaseExponent_mkExp4, hr]
  by_cases hz : ez = 0 <;> by_cases hx : 0 < ex <;> by_cases hy : 0 < ey <;>
    by_cases hw : 0 < ew <;> simp [hz, hx, hy, hw, Nat.pos_iff_ne_zero.mp]

@[simp] theorem rewriteExponent_zero_mkExp4 (exc ex ey ew ez : ℕ) :
    rewriteExponent 0 exc (mkExp4 ex ey ew ez) = mkExp4 (ex + ez - exc) ey ew ez := by
  ext v; fin_cases v <;> simp

@[simp] theorem rewriteExponent_one_mkExp4 (exc ex ey ew ez : ℕ) :
    rewriteExponent 1 exc (mkExp4 ex ey ew ez) = mkExp4 ex (ey + ez - exc) ew ez := by
  ext v; fin_cases v <;> simp

@[simp] theorem rewriteExponent_two_mkExp4 (exc ex ey ew ez : ℕ) :
    rewriteExponent 2 exc (mkExp4 ex ey ew ez) = mkExp4 ex ey (ew + ez - exc) ez := by
  ext v; fin_cases v <;> simp

@[simp] theorem rewriteExponent_three_mkExp4 (exc ex ey ew ez : ℕ) :
    rewriteExponent 3 exc (mkExp4 ex ey ew ez) = mkExp4 ex ey ew (ez + ez - exc) := by
  ext v; fin_cases v <;> simp

@[simp] theorem rewriteExponent_last_mkExp4 (exc ex ey ew ez : ℕ) :
    rewriteExponent (Fin.last 3) exc (mkExp4 ex ey ew ez) = mkExp4 ex ey ew (ez + ez - exc) :=
  rewriteExponent_three_mkExp4 exc ex ey ew ez

end Papers.arxiv_2602_06553
