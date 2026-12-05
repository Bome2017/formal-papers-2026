module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2602_19469.CirculantWalk
public import TauCeti.Probability.Distributions.Multinomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Multivariate Krawtchouk Polynomials on $\mathbb{Z}_q^d$

Formalizes coordinate count vectors, the uniform multinomial distribution, multivariate Krawtchouk
generating functions and polynomials, scale constants, orthogonality, fiber character sums, and
Krawtchouk duality from Section 2 (`genfn:00`, lines 305–318) and Subsection 4.6 (`MVKdual:00`,
lines 1748–1750) of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `counts`, `sum_counts`, `card_fiber_counts`, `uniformMultinomialProb`,
  `uniformMultinomialProb_eq_multinomialMeasure_real`: coordinate count vectors on
  $\mathbb{Z}_q^d$ and the uniform multinomial distribution
  $\mathfrak{p}(m; d) = \binom{d}{m} q^{-d}$.
- `extendZero`, `restrictNonzero`: bijection between count vectors $m \in \mathcal{P}_{d,q}$ and
  nonzero-entry count vectors $l : \{k \in \mathbb{Z}_q \mid k \neq 0\} \to \mathbb{N}$ with
  $|l| \le d$.
- `krawtchoukGenFun`, `mvKrawtchouk`, `mvKrawtchoukScale`, `mvKrawtchouk_single_zero`,
  `mvKrawtchouk_orthog`: generating function $G(m; w, q, d)$, multivariate Krawtchouk polynomials
  $Q_l(m; (\theta_k))$, scale constants $h_l$, and orthogonality on the uniform multinomial
  distribution.
- `sum_fiber_counts_rootOfUnityPow_restrict`, `mvKrawtchouk_duality`: character sum over count
  fibers and Krawtchouk duality (`MVKdual:00`).

## Source correspondence

- `GaussianCircle21SPARevision.tex` lines 305–318 (`\label{genfn:00}` at lines 306–309 and
  scale constants $h_l^{-1}$ at lines 313–318; v1 label `h:00` is absent in v2) and lines
  1746–1750 (`\label{MVKdual:00}` at lines 1748–1750).
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators

public section

/-! ### 1. Coordinate Count Vectors and Uniform Multinomial Distribution -/

/-- The count vector $m = (m_j)_{j \in \mathbb{Z}_q}$ recording how many coordinates of
$x \in \mathbb{Z}_q^d$ equal $j$. -/
def counts {q d : ℕ} (x : Fin d → ZMod q) : ZMod q → ℕ :=
  fun j ↦ (Finset.univ.filter fun k : Fin d ↦ x k = j).card

theorem counts_def {q d : ℕ} (x : Fin d → ZMod q) :
    counts x = fun j ↦ (Finset.univ.filter fun k : Fin d ↦ x k = j).card := (rfl)

@[simp]
lemma counts_apply {q d : ℕ} (x : Fin d → ZMod q) (j : ZMod q) :
    counts x j = (Finset.univ.filter fun k : Fin d ↦ x k = j).card :=
  congrFun (counts_def x) j

lemma sum_counts {q d : ℕ} [NeZero q] (x : Fin d → ZMod q) :
    ∑ j : ZMod q, counts x j = d := by
  have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ)
    (t := (Finset.univ : Finset (ZMod q))) (fun _ _ ↦ Finset.mem_univ _)
  simpa [counts_def] using h.symm

lemma counts_mem_piAntidiag {q d : ℕ} [NeZero q] (x : Fin d → ZMod q) :
    counts x ∈ Finset.piAntidiag Finset.univ d :=
  Finset.mem_piAntidiag.mpr ⟨sum_counts x, fun _ _ ↦ Finset.mem_univ _⟩

lemma mem_piAntidiag_univ_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) (d : ℕ) :
    f ∈ Finset.piAntidiag Finset.univ d ↔ ∑ i : ι, f i = d := by
  rw [Finset.mem_piAntidiag]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ Finset.mem_univ _⟩⟩

lemma counts_comp_equiv {q d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ZMod q) :
    counts (x ∘ σ) = counts x := by
  ext j
  simp only [counts_apply, Function.comp_apply]
  refine Finset.card_bij (fun k _ ↦ σ k)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hk).2⟩, σ.apply_symm_apply k⟩)

private lemma prod_X_pow_eq_monomial {σ R : Type*} [Fintype σ] [CommSemiring R]
    (l : σ → ℕ) :
    (∏ i : σ, (MvPolynomial.X i : MvPolynomial σ R) ^ (l i)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm l) 1 := by
  classical
  simp_rw [MvPolynomial.X_pow_eq_monomial]
  rw [← MvPolynomial.monomial_sum_one]
  refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : R)) ?_
  ext i
  have hcoe : (∑ j : σ, Finsupp.single j (l j)) i =
      ∑ j : σ, (Finsupp.single j (l j)) i := by
    induction (Finset.univ : Finset σ) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hcoe, Finset.sum_eq_single i (fun j _ hji ↦ Finsupp.single_eq_of_ne hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same]
  rfl

private lemma rename_prod_X_pow_eq_monomial {σ₁ σ₂ R : Type*} [Fintype σ₁] [CommSemiring R]
    (f : σ₁ → σ₂) (l : σ₁ → ℕ) :
    (∏ i : σ₁, (MvPolynomial.X (f i) : MvPolynomial σ₂ R) ^ (l i)) =
      MvPolynomial.monomial ((Finsupp.equivFunOnFinite.symm l).mapDomain f) 1 := by
  have h := congrArg (MvPolynomial.rename f) (prod_X_pow_eq_monomial (R := R) l)
  simpa [map_prod, MvPolynomial.rename_X, MvPolynomial.rename_monomial] using h

private lemma prod_fiber_counts {q d : ℕ} [NeZero q] {M : Type*} [CommMonoid M]
    (x : Fin d → ZMod q) (f : ZMod q → M) :
    (∏ k : Fin d, f (x k)) = ∏ j : ZMod q, f j ^ (counts x j) := by
  have hfib : (Finset.univ : Finset (Fin d)) =
      Finset.univ.biUnion (fun j : ZMod q ↦ Finset.univ.filter fun k : Fin d ↦ x k = j) := by
    ext k; simp
  conv_lhs => rw [hfib]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
      Finset.prod_const, counts_apply]
  · intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦
      hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)

private lemma prod_X_apply_eq_monomial {q d : ℕ} [NeZero q] (x : Fin d → ZMod q) :
    (∏ k : Fin d, (MvPolynomial.X (x k) : MvPolynomial (ZMod q) ℕ)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (counts x)) 1 := by
  rw [prod_fiber_counts x (fun j ↦ (MvPolynomial.X j : MvPolynomial (ZMod q) ℕ)),
    prod_X_pow_eq_monomial]

private lemma finsupp_symm_eq_iff {σ α : Type*} [Finite σ] [Zero α] (a b : σ → α) :
    Finsupp.equivFunOnFinite.symm a = Finsupp.equivFunOnFinite.symm b ↔ a = b :=
  Finsupp.equivFunOnFinite.symm.injective.eq_iff

/-- The number of vectors $x \in \mathbb{Z}_q^d$ with $\mathrm{counts}(x) = m$ equals the
multinomial coefficient $\binom{d}{m}$ whenever $\sum_{j \in \mathbb{Z}_q} m_j = d$. -/
theorem card_fiber_counts {q d : ℕ} [NeZero q] {m : ZMod q → ℕ}
    (hm : ∑ j : ZMod q, m j = d) :
    (Finset.univ.filter fun x : Fin d → ZMod q ↦ counts x = m).card =
      Nat.multinomial Finset.univ m := by
  have hpoly :
      ∑ m' ∈ Finset.piAntidiag Finset.univ d,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m')
          ((Finset.univ.filter fun x : Fin d → ZMod q ↦ counts x = m').card) =
      ∑ m' ∈ Finset.piAntidiag Finset.univ d,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m')
          (Nat.multinomial Finset.univ m') := by
    calc _ = ∑ m' ∈ Finset.piAntidiag Finset.univ d,
            ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m'),
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (counts x)) (1 : ℕ) := by
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
            Finset.sum_const, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      _ = ∑ x : Fin d → ZMod q,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (counts x)) 1 :=
          Finset.sum_fiberwise_of_maps_to (fun x _ ↦ counts_mem_piAntidiag x) _
      _ = (∑ j : ZMod q, (MvPolynomial.X j : MvPolynomial (ZMod q) ℕ)) ^ d := by
          simp_rw [← prod_X_apply_eq_monomial]
          rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := by
          rw [Finset.sum_pow_eq_sum_piAntidiag]
          exact Finset.sum_congr rfl fun m' _ ↦ by
            rw [prod_X_pow_eq_monomial, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial,
              mul_one, Nat.cast_id]
  have hcoeff := congrArg (fun p : MvPolynomial (ZMod q) ℕ ↦
    p.coeff (Finsupp.equivFunOnFinite.symm m)) hpoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, finsupp_symm_eq_iff] at hcoeff
  have hm_mem : m ∈ Finset.piAntidiag Finset.univ d := (mem_piAntidiag_univ_iff m d).mpr hm
  rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun h ↦ absurd hm_mem h),
    Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun h ↦ absurd hm_mem h)] at hcoeff
  simpa using hcoeff

/-- The uniform probability simplex on $\mathbb{Z}_q$ with cell weights $1/q$. -/
noncomputable def uniformStdSimplexZMod (q : ℕ) [NeZero q] :
    Convexity.StdSimplex NNReal (ZMod q) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ : ZMod q ↦ (q : NNReal)⁻¹)
  nonneg := fun _ ↦ by positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [ZMod.card, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : NNReal) ≠ 0)]

/-- The uniform multinomial probability $\mathfrak{p}(m; d) = \binom{d}{m} q^{-d}$ on count
vectors $m : \mathbb{Z}_q \to \mathbb{N}$
(Proposition `qexpansion`, `GaussianCircle21SPARevision.tex:301-303`). -/
noncomputable def uniformMultinomialProb (q d : ℕ) [NeZero q] (m : ZMod q → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ m : ℝ) / (q : ℝ) ^ d

theorem uniformMultinomialProb_def (q d : ℕ) [NeZero q] (m : ZMod q → ℕ) :
    uniformMultinomialProb q d m = (Nat.multinomial Finset.univ m : ℝ) / (q : ℝ) ^ d := (rfl)

lemma uniformMultinomialProb_nonneg (q d : ℕ) [NeZero q] (m : ZMod q → ℕ) :
    0 ≤ uniformMultinomialProb q d m := by
  rw [uniformMultinomialProb_def]; positivity

lemma uniformMultinomialProb_pos {q d : ℕ} [NeZero q] (m : ZMod q → ℕ) :
    0 < uniformMultinomialProb q d m := by
  rw [uniformMultinomialProb_def]
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm : (0 : ℝ) < (Nat.multinomial Finset.univ m : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  positivity

lemma sum_uniformMultinomialProb {q d : ℕ} [NeZero q] :
    ∑ m ∈ Finset.piAntidiag Finset.univ d, uniformMultinomialProb q d m = 1 := by
  rw [Finset.sum_congr rfl fun m _ ↦ uniformMultinomialProb_def q d m, ← Finset.sum_div]
  have hsum : (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d,
      (Nat.multinomial Finset.univ m : ℝ)) = (q : ℝ) ^ d := by
    simpa [ZMod.card] using (Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (ZMod q))
      (fun _ : ZMod q ↦ (1 : ℝ)) d).symm
  rw [hsum, div_self (pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q)))]

/-- Connection between `uniformMultinomialProb` and `TauCeti.Probability.multinomialMeasure`. -/
theorem uniformMultinomialProb_eq_multinomialMeasure_real {q d : ℕ} [NeZero q]
    {m : ZMod q → ℕ} (hm : ∑ j : ZMod q, m j = d) :
    uniformMultinomialProb q d m =
      (TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).real {m} := by
  rw [TauCeti.Probability.multinomialMeasure_real_singleton,
    ite_eq_left_iff.mpr fun h ↦ absurd hm h, uniformMultinomialProb_def]
  have hspec : (Nat.multinomial Finset.univ m : ℝ) *
      (∏ j : ZMod q, ((m j).factorial : ℝ)) = (d.factorial : ℝ) := by
    have h := Nat.multinomial_spec (s := Finset.univ) (f := m)
    rw [hm, mul_comm] at h; exact_mod_cast h
  have hprod_ne : (∏ j : ZMod q, ((m j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmn : (Nat.multinomial Finset.univ m : ℝ) =
      (d.factorial : ℝ) / ∏ j : ZMod q, ((m j).factorial : ℝ) :=
    eq_div_of_mul_eq hprod_ne hspec
  have hw : (∏ j : ZMod q, ((uniformStdSimplexZMod q).weights j : ℝ) ^ m j) =
      ((q : ℝ) ^ d)⁻¹ := by
    have h1 : ∀ j : ZMod q, ((uniformStdSimplexZMod q).weights j : ℝ) ^ m j =
        ((q : ℝ)⁻¹) ^ m j := fun _ ↦ by simp [uniformStdSimplexZMod]
    simp_rw [h1, Finset.prod_pow_eq_pow_sum, hm, inv_pow]
  rw [hmn, hw, div_eq_mul_inv]

/-! ### 2. Generating Function, Multivariate Krawtchouk Polynomials, and Orthogonality -/

/-- Extension $l^+ = (d - |l|, l_1, \ldots, l_{q-1})$ of a nonzero-index count vector $l$ to
$\mathbb{Z}_q$ (`GaussianCircle21SPARevision.tex:1746`). -/
def extendZero {q : ℕ} [NeZero q] (d : ℕ) (l : {k : ZMod q // k ≠ 0} → ℕ) : ZMod q → ℕ :=
  fun j ↦ if hj : j = 0 then d - ∑ k : {k : ZMod q // k ≠ 0}, l k else l ⟨j, hj⟩

theorem extendZero_def {q : ℕ} [NeZero q] (d : ℕ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    extendZero d l =
      fun j ↦ if hj : j = 0 then d - ∑ k : {k : ZMod q // k ≠ 0}, l k else l ⟨j, hj⟩ := (rfl)

@[simp]
lemma extendZero_zero {q : ℕ} [NeZero q] (d : ℕ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    extendZero d l 0 = d - ∑ k : {k : ZMod q // k ≠ 0}, l k := by
  simp [extendZero_def]

@[simp]
lemma extendZero_of_ne_zero {q : ℕ} [NeZero q] (d : ℕ) (l : {k : ZMod q // k ≠ 0} → ℕ)
    {j : ZMod q} (hj : j ≠ 0) :
    extendZero d l j = l ⟨j, hj⟩ := by
  simp [extendZero_def, hj]

/-- Restriction $m^- = (m_1, \ldots, m_{q-1})$ of a count vector $m : \mathbb{Z}_q \to \mathbb{N}$
to nonzero indices (`GaussianCircle21SPARevision.tex:1747`). -/
def restrictNonzero {q : ℕ} (m : ZMod q → ℕ) : {k : ZMod q // k ≠ 0} → ℕ :=
  fun k ↦ m k.1

theorem restrictNonzero_def {q : ℕ} (m : ZMod q → ℕ) :
    restrictNonzero m = fun k ↦ m k.1 := (rfl)

@[simp]
lemma restrictNonzero_apply {q : ℕ} (m : ZMod q → ℕ) (k : {k : ZMod q // k ≠ 0}) :
    restrictNonzero m k = m k.1 :=
  congrFun (restrictNonzero_def m) k

@[simp]
lemma restrictNonzero_extendZero {q : ℕ} [NeZero q] (d : ℕ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    restrictNonzero (extendZero d l) = l := by
  ext k; rw [restrictNonzero_apply, extendZero_of_ne_zero d l k.2]

lemma sum_zmod_ne_zero {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) :
    ∑ j : ZMod q, f j = f 0 + ∑ k : {k : ZMod q // k ≠ 0}, f k.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  congr 1
  refine Finset.sum_bij
    (fun (j : ZMod q) hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {k : ZMod q // k ≠ 0}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma prod_zmod_ne_zero {q : ℕ} [NeZero q] {M : Type*} [CommMonoid M]
    (f : ZMod q → M) :
    ∏ j : ZMod q, f j = f 0 * ∏ k : {k : ZMod q // k ≠ 0}, f k.1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  congr 1
  refine Finset.prod_bij
    (fun (j : ZMod q) hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {k : ZMod q // k ≠ 0}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

lemma sum_extendZero {q d : ℕ} [NeZero q] {l : {k : ZMod q // k ≠ 0} → ℕ}
    (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    ∑ j : ZMod q, extendZero d l j = d := by
  rw [sum_zmod_ne_zero, extendZero_zero]
  have hsub : ∑ k : {k : ZMod q // k ≠ 0}, extendZero d l k.1 = ∑ k, l k :=
    Finset.sum_congr rfl fun k _ ↦ extendZero_of_ne_zero d l k.2
  rw [hsub]; omega

lemma extendZero_mem_piAntidiag {q d : ℕ} [NeZero q] {l : {k : ZMod q // k ≠ 0} → ℕ}
    (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    extendZero d l ∈ Finset.piAntidiag Finset.univ d :=
  Finset.mem_piAntidiag.mpr ⟨sum_extendZero hl, fun _ _ ↦ Finset.mem_univ _⟩

lemma sum_restrictNonzero_le {q d : ℕ} [NeZero q] {m : ZMod q → ℕ}
    (hm : ∑ j : ZMod q, m j = d) :
    ∑ k : {k : ZMod q // k ≠ 0}, restrictNonzero m k ≤ d := by
  have h := sum_zmod_ne_zero m
  rw [hm] at h; simp only [restrictNonzero_apply]; omega

lemma extendZero_restrictNonzero {q d : ℕ} [NeZero q] {m : ZMod q → ℕ}
    (hm : ∑ j : ZMod q, m j = d) :
    extendZero d (restrictNonzero m) = m := by
  ext j
  by_cases hj : j = 0
  · subst hj; rw [extendZero_zero]
    have h := sum_zmod_ne_zero m
    rw [hm] at h; simp only [restrictNonzero_apply]; omega
  · rw [extendZero_of_ne_zero d (restrictNonzero m) hj, restrictNonzero_apply]

/-- The generating function $G(m; w, q, d) = \prod_{j=0}^{q-1} \left(1 + \sum_{k=1}^{q-1}
w_k \theta_k^j\right)^{m_j}$ of the multivariate Krawtchouk polynomials
(`\label{genfn:00}`, `GaussianCircle21SPARevision.tex:306-309`). -/
noncomputable def krawtchoukGenFun (q : ℕ) [NeZero q] (m : ZMod q → ℕ) :
    MvPolynomial {k : ZMod q // k ≠ 0} ℂ :=
  ∏ j : ZMod q,
    (1 + ∑ k : {k : ZMod q // k ≠ 0},
      MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * j))) ^ (m j)

theorem krawtchoukGenFun_def (q : ℕ) [NeZero q] (m : ZMod q → ℕ) :
    krawtchoukGenFun q m =
      ∏ j : ZMod q,
        (1 + ∑ k : {k : ZMod q // k ≠ 0},
          MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * j))) ^ (m j) := (rfl)

private lemma rename_krawtchoukGenFun {q : ℕ} [NeZero q] {σ₂ : Type*}
    (f : {k : ZMod q // k ≠ 0} → σ₂) (m : ZMod q → ℕ) :
    MvPolynomial.rename f (krawtchoukGenFun q m) =
      ∏ j : ZMod q, (1 + ∑ k : {k : ZMod q // k ≠ 0},
        MvPolynomial.X (f k) * MvPolynomial.C (rootOfUnityPow q (k.1 * j))) ^ (m j) := by
  rw [krawtchoukGenFun_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp [map_pow, map_add, map_sum, MvPolynomial.rename_X]

/-- The multivariate Krawtchouk polynomial $Q_l(m; (\theta_k))$, defined as the coefficient of
$\prod_{k \neq 0} w_k^{l_k}$ in `krawtchoukGenFun q m`
(`GaussianCircle21SPARevision.tex:304-309`). -/
noncomputable def mvKrawtchouk (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (m : ZMod q → ℕ) : ℂ :=
  (krawtchoukGenFun q m).coeff (Finsupp.equivFunOnFinite.symm l)

theorem mvKrawtchouk_def (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (m : ZMod q → ℕ) :
    mvKrawtchouk q l m =
      (krawtchoukGenFun q m).coeff (Finsupp.equivFunOnFinite.symm l) := (rfl)

/-- The Krawtchouk orthogonality scale constant
$h_l = \left(\frac{d!}{(d - |l|)! \prod_{k \neq 0} l_k!}\right)^{-1}$
(`GaussianCircle21SPARevision.tex:313-316`). -/
noncomputable def mvKrawtchoukScale (q d : ℕ) [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) : ℝ :=
  ((d.factorial : ℝ) /
    (((d - ∑ k : {k : ZMod q // k ≠ 0}, l k).factorial : ℝ) *
      ∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)))⁻¹

theorem mvKrawtchoukScale_def (q d : ℕ) [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) :
    mvKrawtchoukScale q d l =
      ((d.factorial : ℝ) /
        (((d - ∑ k : {k : ZMod q // k ≠ 0}, l k).factorial : ℝ) *
          ∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)))⁻¹ := (rfl)

lemma mvKrawtchoukScale_pos (q d : ℕ) [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) :
    0 < mvKrawtchoukScale q d l := by
  rw [mvKrawtchoukScale_def]
  have hd : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hsub : (0 : ℝ) < ((d - ∑ k, l k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod : (0 : ℝ) < ∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ) :=
    Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

lemma mvKrawtchoukScale_ne_zero (q d : ℕ) [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) :
    mvKrawtchoukScale q d l ≠ 0 :=
  ne_of_gt (mvKrawtchoukScale_pos q d l)

@[simp]
lemma mvKrawtchoukScale_zero (q d : ℕ) [NeZero q] :
    mvKrawtchoukScale q d 0 = 1 := by
  rw [mvKrawtchoukScale_def]
  simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d) : (d.factorial : ℝ) ≠ 0)]

lemma mvKrawtchoukScale_inv_eq_multinomial {q d : ℕ} [NeZero q]
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    (mvKrawtchoukScale q d l)⁻¹ = (Nat.multinomial Finset.univ (extendZero d l) : ℝ) := by
  rw [mvKrawtchoukScale_def, inv_inv]
  have hspec : (Nat.multinomial Finset.univ (extendZero d l) : ℝ) *
      (∏ j : ZMod q, ((extendZero d l j).factorial : ℝ)) = (d.factorial : ℝ) := by
    have h := Nat.multinomial_spec (s := Finset.univ) (f := extendZero d l)
    rw [sum_extendZero hl, mul_comm] at h; exact_mod_cast h
  have hprod : (∏ j : ZMod q, ((extendZero d l j).factorial : ℝ)) =
      ((d - ∑ k : {k : ZMod q // k ≠ 0}, l k).factorial : ℝ) *
        ∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ) := by
    rw [prod_zmod_ne_zero, extendZero_zero]
    refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [extendZero_of_ne_zero d l k.2]
  have hprod_ne : (((d - ∑ k, l k).factorial : ℝ) *
      ∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) ≠ 0 := by
    rw [← hprod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hprod] at hspec
  exact (eq_div_of_mul_eq hprod_ne hspec).symm

private lemma multinomial_extendZero_eq_scale_inv {q d : ℕ} [NeZero q]
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    (Nat.multinomial Finset.univ (extendZero d l) : ℂ) = (mvKrawtchoukScale q d l : ℂ)⁻¹ := by
  exact_mod_cast (mvKrawtchoukScale_inv_eq_multinomial hl).symm

private lemma multinomial_eq_scale_inv_restrict {q d : ℕ} [NeZero q]
    {m : ZMod q → ℕ} (hm : ∑ j : ZMod q, m j = d) :
    (Nat.multinomial Finset.univ m : ℂ) =
      (mvKrawtchoukScale q d (restrictNonzero m) : ℂ)⁻¹ := by
  have h := multinomial_extendZero_eq_scale_inv (sum_restrictNonzero_le hm)
  rwa [extendZero_restrictNonzero hm] at h

@[simp]
lemma mvKrawtchouk_zero_left {q : ℕ} [NeZero q] (m : ZMod q → ℕ) :
    mvKrawtchouk q 0 m = 1 := by
  rw [mvKrawtchouk_def, krawtchoukGenFun_def]
  have h0 : (Finsupp.equivFunOnFinite.symm (0 : {k : ZMod q // k ≠ 0} → ℕ)) = 0 := by
    ext k; simp
  rw [h0]; change MvPolynomial.constantCoeff _ = 1
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [map_pow, map_add, map_one, map_sum, Finset.sum_eq_zero fun k _ ↦ by simp, add_zero, one_pow]

private lemma prod_ite_zero_pow {q : ℕ} [NeZero q] {M : Type*} [CommMonoid M]
    (f : {k : ZMod q // k ≠ 0} → M) (m : ZMod q → ℕ) :
    (∏ j : ZMod q, (if hj : j = 0 then (1 : M) else f ⟨j, hj⟩) ^ (m j)) =
      ∏ k : {k : ZMod q // k ≠ 0}, f k ^ (restrictNonzero m k) := by
  rw [prod_zmod_ne_zero]
  simp only [↓reduceDIte, one_pow, one_mul]
  exact Finset.prod_congr rfl fun k _ ↦ by simp [k.2]

lemma scale_mul_inv_self (q d : ℕ) [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) :
    (mvKrawtchoukScale q d l : ℂ) * (mvKrawtchoukScale q d l : ℂ)⁻¹ = 1 :=
  mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (mvKrawtchoukScale_ne_zero q d l))

lemma scale_inv_mul_self (q d : ℕ) [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) :
    (mvKrawtchoukScale q d l : ℂ)⁻¹ * (mvKrawtchoukScale q d l : ℂ) = 1 :=
  inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (mvKrawtchoukScale_ne_zero q d l))

lemma mvKrawtchouk_single_zero {q d : ℕ} [NeZero q]
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    mvKrawtchouk q l (Pi.single 0 d) = (mvKrawtchoukScale q d l : ℂ)⁻¹ := by
  rw [mvKrawtchouk_def, krawtchoukGenFun_def]
  have hgen : ∏ j : ZMod q,
      (1 + ∑ k : {k : ZMod q // k ≠ 0},
        MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * j))) ^
        ((Pi.single 0 d : ZMod q → ℕ) j) =
      (1 + ∑ k : {k : ZMod q // k ≠ 0}, MvPolynomial.X k) ^ d := by
    rw [Finset.prod_eq_single (0 : ZMod q) (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hsum1 : (1 + ∑ k : {k : ZMod q // k ≠ 0},
      (MvPolynomial.X k : MvPolynomial {k : ZMod q // k ≠ 0} ℂ)) =
      ∑ j : ZMod q, if hj : j = 0 then (1 : MvPolynomial {k : ZMod q // k ≠ 0} ℂ)
        else MvPolynomial.X ⟨j, hj⟩ := by
    rw [sum_zmod_ne_zero]; simp only [↓reduceDIte]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    split_ifs with h
    · exact absurd h k.2
    · rfl
  rw [hgen, hsum1, Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  have hterm : ∀ m ∈ Finset.piAntidiag Finset.univ d,
      ((Nat.multinomial Finset.univ m : MvPolynomial {k : ZMod q // k ≠ 0} ℂ) *
        ∏ j : ZMod q, (if hj : j = 0 then (1 : MvPolynomial {k : ZMod q // k ≠ 0} ℂ)
          else MvPolynomial.X (⟨j, hj⟩ : {k : ZMod q // k ≠ 0})) ^ (m j)).coeff
          (Finsupp.equivFunOnFinite.symm l) =
      if restrictNonzero m = l then (Nat.multinomial Finset.univ m : ℂ) else 0 := by
    intro m _
    rw [prod_ite_zero_pow (fun k : {k : ZMod q // k ≠ 0} ↦
        (MvPolynomial.X k : MvPolynomial {k : ZMod q // k ≠ 0} ℂ)) m,
      prod_X_pow_eq_monomial, ← MvPolynomial.C_eq_natCast,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    simp_rw [finsupp_symm_eq_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (extendZero d l)]
  · simp only [restrictNonzero_extendZero, ↓reduceIte]
    exact multinomial_extendZero_eq_scale_inv hl
  · intro m hm hne
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (by
      rw [← extendZero_restrictNonzero ((mem_piAntidiag_univ_iff m d).mp hm), heq]) hne
  · intro hnot; exact absurd (extendZero_mem_piAntidiag hl) hnot

private lemma finsupp_inl_add_inr_eq_iff {σ₁ σ₂ : Type*} (a s : σ₁ →₀ ℕ) (b t : σ₂ →₀ ℕ) :
    a.mapDomain Sum.inl + b.mapDomain Sum.inr =
      s.mapDomain Sum.inl + t.mapDomain Sum.inr ↔ a = s ∧ b = t := by
  classical
  refine ⟨fun h ↦ ⟨Finsupp.ext fun x ↦ ?_, Finsupp.ext fun y ↦ ?_⟩, ?_⟩
  · have hx := DFunLike.congr_fun h (Sum.inl x)
    have h1 : ∀ (u : σ₁ →₀ ℕ) (v : σ₂ →₀ ℕ),
        (u.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) +
          v.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂)) (Sum.inl x) = u x := by
      intro u v
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    rw [h1 a b, h1 s t] at hx
    exact hx
  · have hy := DFunLike.congr_fun h (Sum.inr y)
    have h2 : ∀ (u : σ₁ →₀ ℕ) (v : σ₂ →₀ ℕ),
        (u.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) +
          v.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂)) (Sum.inr y) = v y := by
      intro u v
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]
    rw [h2 a b, h2 s t] at hy
    exact hy
  · rintro ⟨rfl, rfl⟩; rfl

private lemma coeff_rename_inl_mul_rename_inr {σ₁ σ₂ R : Type*} [CommSemiring R]
    (p₁ : MvPolynomial σ₁ R) (p₂ : MvPolynomial σ₂ R) (s : σ₁ →₀ ℕ) (t : σ₂ →₀ ℕ) :
    (MvPolynomial.rename Sum.inl p₁ * MvPolynomial.rename Sum.inr p₂).coeff
      (s.mapDomain Sum.inl + t.mapDomain Sum.inr) = p₁.coeff s * p₂.coeff t := by
  classical
  induction p₁ using MvPolynomial.induction_on' with
  | monomial a c =>
      induction p₂ using MvPolynomial.induction_on' with
      | monomial b c' =>
          rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          by_cases ha : a = s <;> by_cases hb : b = t
          · simp [ha, hb]
          · have hne : a.mapDomain Sum.inl + b.mapDomain Sum.inr ≠
                s.mapDomain Sum.inl + t.mapDomain Sum.inr :=
              fun h ↦ hb ((finsupp_inl_add_inr_eq_iff a s b t).mp h).2
            simp [hb, hne]
          · have hne : a.mapDomain Sum.inl + b.mapDomain Sum.inr ≠
                s.mapDomain Sum.inl + t.mapDomain Sum.inr :=
              fun h ↦ ha ((finsupp_inl_add_inr_eq_iff a s b t).mp h).1
            simp [ha, hne]
          · have hne : a.mapDomain Sum.inl + b.mapDomain Sum.inr ≠
                s.mapDomain Sum.inl + t.mapDomain Sum.inr :=
              fun h ↦ ha ((finsupp_inl_add_inr_eq_iff a s b t).mp h).1
            simp [ha, hne]
      | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add (MvPolynomial.rename Sum.inr), mul_add, AddMonoidAlgebra.coeff_add,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂, mul_add]
  | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add (MvPolynomial.rename Sum.inl), add_mul, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂, add_mul]

/-- **Orthogonality of multivariate Krawtchouk polynomials
(`GaussianCircle21SPARevision.tex:313-318`)**:
under the uniform multinomial distribution $\mathfrak{p}(m; d) = \binom{d}{m} q^{-d}$,
$\sum_{m \in \mathcal{P}_{d,q}} \mathfrak{p}(m; d) Q_l(m) \overline{Q_{l'}(m)} =
\delta_{l,l'} h_l^{-1}$. -/
theorem mvKrawtchouk_orthog {q d : ℕ} [NeZero q]
    {l l' : {k : ZMod q // k ≠ 0} → ℕ}
    (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d)
    (hl' : ∑ k : {k : ZMod q // k ≠ 0}, l' k ≤ d) :
    ∑ m ∈ Finset.piAntidiag Finset.univ d,
      (uniformMultinomialProb q d m : ℂ) *
        mvKrawtchouk q l m * star (mvKrawtchouk q l' m) =
      if l = l' then (mvKrawtchoukScale q d l : ℂ)⁻¹ else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let σ := {k : ZMod q // k ≠ 0}
  let L : ZMod q → MvPolynomial (σ ⊕ σ) ℂ := fun j ↦
    1 + ∑ k : σ, MvPolynomial.X (Sum.inl k) * MvPolynomial.C (rootOfUnityPow q (k.1 * j))
  let R : ZMod q → MvPolynomial (σ ⊕ σ) ℂ := fun j ↦
    1 + ∑ k : σ, MvPolynomial.X (Sum.inr k) * MvPolynomial.C (star (rootOfUnityPow q (k.1 * j)))
  have hR_eq : ∀ m : ZMod q → ℕ, (∏ j : ZMod q, R j ^ (m j)) =
      MvPolynomial.rename Sum.inr (MvPolynomial.map (starRingEnd ℂ) (krawtchoukGenFun q m)) := by
    intro m; rw [krawtchoukGenFun_def, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [R, ne_eq, map_pow, map_add, map_one, map_sum, map_mul, MvPolynomial.map_X,
      MvPolynomial.map_C, MvPolynomial.rename_X, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
    rfl
  have hL_eq : ∀ m : ZMod q → ℕ, (∏ j : ZMod q, L j ^ (m j)) =
      MvPolynomial.rename Sum.inl (krawtchoukGenFun q m) := by
    intro m; exact (rename_krawtchoukGenFun Sum.inl m).symm
  have hsum_gen :
      ∑ m ∈ Finset.piAntidiag Finset.univ d,
        MvPolynomial.C (uniformMultinomialProb q d m : ℂ) *
          (MvPolynomial.rename Sum.inl (krawtchoukGenFun q m) *
            MvPolynomial.rename Sum.inr
              (MvPolynomial.map (starRingEnd ℂ) (krawtchoukGenFun q m))) =
      (MvPolynomial.C ((q : ℂ)⁻¹) * ∑ j : ZMod q, L j * R j) ^ d := by
    rw [Finset.sum_congr rfl fun m hm ↦ ?_, ← Finset.sum_pow_eq_sum_piAntidiag, ← Finset.mul_sum]
    rw [← hL_eq m, ← hR_eq m, ← Finset.prod_mul_distrib, uniformMultinomialProb_def]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      (mem_piAntidiag_univ_iff m d).mp hm, Complex.ofReal_mul, Complex.ofReal_natCast,
      div_eq_mul_inv, MvPolynomial.C_mul, MvPolynomial.C_eq_natCast]
    have hqpow : ((q : ℝ) ^ d)⁻¹ = ((q : ℝ)⁻¹) ^ d := by rw [inv_pow]
    push_cast [hqpow]
    rw [← map_pow]
    ring
  have hinner_sum : (MvPolynomial.C ((q : ℂ)⁻¹) * ∑ j : ZMod q, L j * R j) =
      1 + ∑ k : σ, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) := by
    have hexp : ∀ j : ZMod q, L j * R j =
        1 + (∑ k : σ, MvPolynomial.X (Sum.inl k) * MvPolynomial.C (rootOfUnityPow q (k.1 * j))) +
          (∑ k : σ, MvPolynomial.X (Sum.inr k) *
            MvPolynomial.C (star (rootOfUnityPow q (k.1 * j)))) +
          ∑ k : σ, ∑ k' : σ, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k') *
            MvPolynomial.C (rootOfUnityPow q ((k.1 - k'.1) * j)) := by
      intro j; dsimp only [L, R]
      rw [add_mul, one_mul, mul_add, mul_one, Finset.sum_mul]
      have hcross : ∑ k : σ,
          (MvPolynomial.X (Sum.inl k) * MvPolynomial.C (rootOfUnityPow q (k.1 * j))) *
            ∑ k' : σ, MvPolynomial.X (Sum.inr k') *
              MvPolynomial.C (star (rootOfUnityPow q (k'.1 * j))) =
          ∑ k : σ, ∑ k' : σ, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k') *
            MvPolynomial.C (rootOfUnityPow q ((k.1 - k'.1) * j)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        have hroot : rootOfUnityPow q (k.1 * j) * star (rootOfUnityPow q (k'.1 * j)) =
            rootOfUnityPow q ((k.1 - k'.1) * j) := by
          rw [← rootOfUnityPow_neg, ← rootOfUnityPow_add]; congr 1; ring
        rw [← hroot, MvPolynomial.C_mul]; ring
      rw [hcross]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have h1 : (∑ _j : ZMod q, (1 : MvPolynomial (σ ⊕ σ) ℂ)) = MvPolynomial.C (q : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        MvPolynomial.C_eq_natCast]
    have h2 : (∑ j : ZMod q, ∑ k : σ,
        (MvPolynomial.X (Sum.inl k) : MvPolynomial (σ ⊕ σ) ℂ) *
          MvPolynomial.C (rootOfUnityPow q (k.1 * j))) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [← Finset.mul_sum, ← map_sum, sum_rootOfUnityPow_mul_eq_ite]; simp [k.2]
    have h3 : (∑ j : ZMod q, ∑ k : σ,
        (MvPolynomial.X (Sum.inr k) : MvPolynomial (σ ⊕ σ) ℂ) *
          MvPolynomial.C (star (rootOfUnityPow q (k.1 * j)))) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [← Finset.mul_sum, ← map_sum, ← star_sum, sum_rootOfUnityPow_mul_eq_ite]; simp [k.2]
    have h4 : (∑ j : ZMod q, ∑ k : σ, ∑ k' : σ,
        (MvPolynomial.X (Sum.inl k) : MvPolynomial (σ ⊕ σ) ℂ) * MvPolynomial.X (Sum.inr k') *
          MvPolynomial.C (rootOfUnityPow q ((k.1 - k'.1) * j))) =
        MvPolynomial.C (q : ℂ) *
          ∑ k : σ, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← map_sum, sum_rootOfUnityPow_mul_eq_ite]
      rw [Finset.sum_eq_single k (fun k' _ hne ↦ by
          simp [sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [sub_self, ↓reduceIte]; ring
    rw [h1, h2, h3, h4, add_zero, add_zero, mul_add, ← MvPolynomial.C_mul,
      inv_mul_cancel₀ hq0, MvPolynomial.C_1, ← mul_assoc, ← MvPolynomial.C_mul,
      inv_mul_cancel₀ hq0, MvPolynomial.C_1, one_mul]
  rw [hinner_sum] at hsum_gen
  let s := Finsupp.equivFunOnFinite.symm l
  let t := Finsupp.equivFunOnFinite.symm l'
  have hcoeff := congrArg (fun p : MvPolynomial (σ ⊕ σ) ℂ ↦
    p.coeff (s.mapDomain Sum.inl + t.mapDomain Sum.inr)) hsum_gen
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hLHS : ∑ m ∈ Finset.piAntidiag Finset.univ d,
      (MvPolynomial.C (uniformMultinomialProb q d m : ℂ) *
        (MvPolynomial.rename Sum.inl (krawtchoukGenFun q m) *
          MvPolynomial.rename Sum.inr
            (MvPolynomial.map (starRingEnd ℂ) (krawtchoukGenFun q m)))).coeff
        (s.mapDomain Sum.inl + t.mapDomain Sum.inr) =
      ∑ m ∈ Finset.piAntidiag Finset.univ d,
        (uniformMultinomialProb q d m : ℂ) *
          mvKrawtchouk q l m * star (mvKrawtchouk q l' m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, coeff_rename_inl_mul_rename_inr, MvPolynomial.coeff_map,
      Complex.star_def, ← mvKrawtchouk_def, ← mvKrawtchouk_def, mul_assoc]
  rw [hLHS] at hcoeff; rw [hcoeff]
  have hsum1 : (1 + ∑ k : σ, (MvPolynomial.X (Sum.inl k) : MvPolynomial (σ ⊕ σ) ℂ) *
      MvPolynomial.X (Sum.inr k)) =
      ∑ j : ZMod q, if hj : j = 0 then 1
        else MvPolynomial.X (Sum.inl ⟨j, hj⟩) * MvPolynomial.X (Sum.inr ⟨j, hj⟩) := by
    rw [sum_zmod_ne_zero]; simp only [↓reduceDIte]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  rw [hsum1, Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  have hrhs_term : ∀ m ∈ Finset.piAntidiag Finset.univ d,
      ((Nat.multinomial Finset.univ m : MvPolynomial (σ ⊕ σ) ℂ) *
        ∏ j : ZMod q, (if hj : j = 0 then (1 : MvPolynomial (σ ⊕ σ) ℂ)
          else MvPolynomial.X (Sum.inl ⟨j, hj⟩) * MvPolynomial.X (Sum.inr ⟨j, hj⟩)) ^ (m j)).coeff
        (s.mapDomain Sum.inl + t.mapDomain Sum.inr) =
      if restrictNonzero m = l ∧ restrictNonzero m = l' then
        (Nat.multinomial Finset.univ m : ℂ) else 0 := by
    intro m _
    rw [prod_ite_zero_pow (fun k : σ ↦ MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k)) m]
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    rw [rename_prod_X_pow_eq_monomial Sum.inl, rename_prod_X_pow_eq_monomial Sum.inr,
      MvPolynomial.monomial_mul_monomial, mul_one, ← MvPolynomial.C_eq_natCast,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    congr 1
    exact propext ⟨fun h ↦
      ⟨Finsupp.equivFunOnFinite.symm.injective ((finsupp_inl_add_inr_eq_iff _ _ _ _).mp h).1,
       Finsupp.equivFunOnFinite.symm.injective ((finsupp_inl_add_inr_eq_iff _ _ _ _).mp h).2⟩,
      fun ⟨h1, h2⟩ ↦ (finsupp_inl_add_inr_eq_iff _ _ _ _).mpr ⟨congrArg _ h1, congrArg _ h2⟩⟩
  rw [Finset.sum_congr rfl hrhs_term]
  by_cases hll' : l = l'
  · subst hll'
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single (extendZero d l)]
    · simp only [restrictNonzero_extendZero, and_self, ↓reduceIte]
      exact multinomial_extendZero_eq_scale_inv hl
    · intro m hm hne
      exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd (by
        rw [← extendZero_restrictNonzero ((mem_piAntidiag_univ_iff m d).mp hm), h1]) hne
    · intro hnot; exact absurd (extendZero_mem_piAntidiag hl) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hll')]
    exact Finset.sum_eq_zero fun m _ ↦
      ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hll'

/-! ### 3. Two-Variable Generating Function Identity, Fiber Character Sums, and Duality -/

private lemma twoVarGenFun_expand_left (q d : ℕ) [NeZero q] :
    (∑ j : ZMod q, (MvPolynomial.X (Sum.inl j) :
      MvPolynomial (ZMod q ⊕ {k : ZMod q // k ≠ 0}) ℂ) *
      (1 + ∑ k : {k : ZMod q // k ≠ 0},
        MvPolynomial.X (Sum.inr k) * MvPolynomial.C (rootOfUnityPow q (k.1 * j)))) ^ d =
    ∑ m ∈ Finset.piAntidiag Finset.univ d,
      MvPolynomial.C (Nat.multinomial Finset.univ m : ℂ) *
        (MvPolynomial.rename Sum.inl
          (∏ j : ZMod q, (MvPolynomial.X j : MvPolynomial (ZMod q) ℂ) ^ (m j)) *
          MvPolynomial.rename Sum.inr (krawtchoukGenFun q m)) := by
  let σ := {k : ZMod q // k ≠ 0}
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  have hleft : (∏ j : ZMod q, (MvPolynomial.X (Sum.inl j) : MvPolynomial (ZMod q ⊕ σ) ℂ) ^ (m j)) =
      MvPolynomial.rename (Sum.inl : ZMod q → ZMod q ⊕ σ)
        (∏ j : ZMod q, (MvPolynomial.X j : MvPolynomial (ZMod q) ℂ) ^ (m j)) := by
    simp [map_prod, MvPolynomial.rename_X]
  rw [hleft, rename_krawtchoukGenFun Sum.inr m, MvPolynomial.C_eq_natCast]

private noncomputable def zmodLinearForm (q : ℕ) [NeZero q] (k : ZMod q) :
    MvPolynomial (ZMod q) ℂ :=
  ∑ j : ZMod q, MvPolynomial.X j * MvPolynomial.C (rootOfUnityPow q (k * j))

private lemma twoVarGenFun_expand_right (q d : ℕ) [NeZero q] :
    (∑ j : ZMod q, (MvPolynomial.X (Sum.inl j) :
      MvPolynomial (ZMod q ⊕ {k : ZMod q // k ≠ 0}) ℂ) *
      (1 + ∑ k : {k : ZMod q // k ≠ 0},
        MvPolynomial.X (Sum.inr k) * MvPolynomial.C (rootOfUnityPow q (k.1 * j)))) ^ d =
    ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
      MvPolynomial.C (Nat.multinomial Finset.univ lPlus : ℂ) *
        (MvPolynomial.rename Sum.inl (∏ k : ZMod q, zmodLinearForm q k ^ (lPlus k)) *
          MvPolynomial.rename Sum.inr
            (∏ k : {k : ZMod q // k ≠ 0},
              (MvPolynomial.X k : MvPolynomial {k : ZMod q // k ≠ 0} ℂ) ^
                (restrictNonzero lPlus k))) := by
  let σ := {k : ZMod q // k ≠ 0}
  have hbase : (∑ j : ZMod q, (MvPolynomial.X (Sum.inl j) : MvPolynomial (ZMod q ⊕ σ) ℂ) *
      (1 + ∑ k : σ, MvPolynomial.X (Sum.inr k) * MvPolynomial.C (rootOfUnityPow q (k.1 * j)))) =
      ∑ k : ZMod q, MvPolynomial.rename (Sum.inl : ZMod q → ZMod q ⊕ σ) (zmodLinearForm q k) *
        if hj : k = 0 then 1 else MvPolynomial.X (Sum.inr ⟨k, hj⟩) := by
    have hsplit : ∑ j : ZMod q, (MvPolynomial.X (Sum.inl j) : MvPolynomial (ZMod q ⊕ σ) ℂ) *
        (1 + ∑ k : σ, MvPolynomial.X (Sum.inr k) * MvPolynomial.C (rootOfUnityPow q (k.1 * j))) =
        (∑ j : ZMod q, (MvPolynomial.X (Sum.inl j) : MvPolynomial (ZMod q ⊕ σ) ℂ)) +
          ∑ k : σ, MvPolynomial.X (Sum.inr k) * ∑ j : ZMod q,
            MvPolynomial.X (Sum.inl j) * MvPolynomial.C (rootOfUnityPow q (k.1 * j)) := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]; conv_rhs => rw [sum_zmod_ne_zero]
    simp only [↓reduceDIte, mul_one]; congr 1
    · simp [zmodLinearForm, map_sum, MvPolynomial.rename_X]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · exact absurd h k.2
      · rw [mul_comm]; simp [zmodLinearForm, map_sum, MvPolynomial.rename_X]
  rw [hbase, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun lPlus _ ↦ ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  have hleft : (∏ k : ZMod q,
      (MvPolynomial.rename (Sum.inl : ZMod q → ZMod q ⊕ σ) (zmodLinearForm q k)) ^ (lPlus k)) =
      MvPolynomial.rename (Sum.inl : ZMod q → ZMod q ⊕ σ)
        (∏ k : ZMod q, zmodLinearForm q k ^ (lPlus k)) := by simp [map_prod, map_pow]
  have hright : (∏ k : ZMod q,
      (if hj : k = 0 then (1 : MvPolynomial (ZMod q ⊕ σ) ℂ)
        else MvPolynomial.X (Sum.inr ⟨k, hj⟩)) ^ (lPlus k)) =
      MvPolynomial.rename (Sum.inr : σ → ZMod q ⊕ σ)
        (∏ k : σ, (MvPolynomial.X k : MvPolynomial σ ℂ) ^ (restrictNonzero lPlus k)) := by
    rw [prod_ite_zero_pow (fun k : σ ↦ (MvPolynomial.X (Sum.inr k) : MvPolynomial (ZMod q ⊕ σ) ℂ))
      lPlus]
    simp [map_prod, map_pow, MvPolynomial.rename_X]; rfl
  rw [hleft, hright, MvPolynomial.C_eq_natCast]

private lemma coeff_twoVarGenFun_pair {q d : ℕ} [NeZero q]
    {m : ZMod q → ℕ} (hm : ∑ j : ZMod q, m j = d)
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    (Nat.multinomial Finset.univ m : ℂ) * mvKrawtchouk q l m =
      (Nat.multinomial Finset.univ (extendZero d l) : ℂ) *
        (∏ k : ZMod q, zmodLinearForm q k ^ (extendZero d l k)).coeff
          (Finsupp.equivFunOnFinite.symm m) := by
  let σ := {k : ZMod q // k ≠ 0}
  have heq := (twoVarGenFun_expand_left q d).symm.trans (twoVarGenFun_expand_right q d)
  let s := Finsupp.equivFunOnFinite.symm m
  let t := Finsupp.equivFunOnFinite.symm l
  have hcoeff := congrArg (fun p : MvPolynomial (ZMod q ⊕ σ) ℂ ↦
    p.coeff (s.mapDomain Sum.inl + t.mapDomain Sum.inr)) heq
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
  have hL : ∑ m' ∈ Finset.piAntidiag Finset.univ d,
      (MvPolynomial.C (Nat.multinomial Finset.univ m' : ℂ) *
        (MvPolynomial.rename Sum.inl
          (∏ j : ZMod q, (MvPolynomial.X j : MvPolynomial (ZMod q) ℂ) ^ (m' j)) *
          MvPolynomial.rename Sum.inr (krawtchoukGenFun q m'))).coeff
        (s.mapDomain Sum.inl + t.mapDomain Sum.inr) =
      (Nat.multinomial Finset.univ m : ℂ) * mvKrawtchouk q l m := by
    rw [Finset.sum_eq_single m]
    · rw [MvPolynomial.coeff_C_mul, coeff_rename_inl_mul_rename_inr,
        prod_X_pow_eq_monomial (R := ℂ) m, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, ← mvKrawtchouk_def]
    · intro m' _ hne
      rw [MvPolynomial.coeff_C_mul, coeff_rename_inl_mul_rename_inr,
        prod_X_pow_eq_monomial (R := ℂ) m', MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr (fun h ↦ absurd ((finsupp_symm_eq_iff m' m).mp h) hne)]
      simp only [zero_mul, mul_zero]
    · intro hnot; exact absurd ((mem_piAntidiag_univ_iff m d).mpr hm) hnot
  have hR : ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
      (MvPolynomial.C (Nat.multinomial Finset.univ lPlus : ℂ) *
        (MvPolynomial.rename Sum.inl (∏ k : ZMod q, zmodLinearForm q k ^ (lPlus k)) *
          MvPolynomial.rename Sum.inr
            (∏ k : σ, (MvPolynomial.X k : MvPolynomial σ ℂ) ^ (restrictNonzero lPlus k)))).coeff
        (s.mapDomain Sum.inl + t.mapDomain Sum.inr) =
      (Nat.multinomial Finset.univ (extendZero d l) : ℂ) *
        (∏ k : ZMod q, zmodLinearForm q k ^ (extendZero d l k)).coeff s := by
    rw [Finset.sum_eq_single (extendZero d l)]
    · rw [MvPolynomial.coeff_C_mul, coeff_rename_inl_mul_rename_inr, restrictNonzero_extendZero,
        prod_X_pow_eq_monomial (R := ℂ) l, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    · intro lPlus hlPlus hne
      rw [MvPolynomial.coeff_C_mul, coeff_rename_inl_mul_rename_inr,
        prod_X_pow_eq_monomial (R := ℂ) (restrictNonzero lPlus), MvPolynomial.coeff_monomial]
      have hne' : restrictNonzero lPlus ≠ l := fun heq' ↦ hne (by
        rw [← extendZero_restrictNonzero ((mem_piAntidiag_univ_iff lPlus d).mp hlPlus), heq'])
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((finsupp_symm_eq_iff _ _).mp h) hne')]
      simp only [mul_zero]
    · intro hnot; exact absurd (extendZero_mem_piAntidiag hl) hnot
  rw [hL, hR] at hcoeff; exact hcoeff

private lemma prod_zmodLinearForm_counts_eq {q d : ℕ} [NeZero q] (r : Fin d → ZMod q) :
    (∏ k : ZMod q, zmodLinearForm q k ^ (counts r k)) =
      ∑ x : Fin d → ZMod q,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (counts x))
          (rootOfUnityPow q (innerZMod x r)) := by
  rw [← prod_fiber_counts r (zmodLinearForm q)]
  simp only [zmodLinearForm]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm : (∏ i : Fin d,
      (MvPolynomial.X (x i) : MvPolynomial (ZMod q) ℂ) *
        MvPolynomial.C (rootOfUnityPow q (r i * x i))) =
      (∏ i : Fin d, (MvPolynomial.X (x i) : MvPolynomial (ZMod q) ℂ)) *
        MvPolynomial.C (rootOfUnityPow q (innerZMod x r)) := by
    rw [Finset.prod_mul_distrib, ← map_prod, rootOfUnityPow_innerZMod_eq_prod]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm (r i) (x i)]
  have hmonX : (∏ i : Fin d, (MvPolynomial.X (x i) : MvPolynomial (ZMod q) ℂ)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (counts x)) 1 := by
    have hnat := congrArg (MvPolynomial.map (Nat.castRingHom ℂ)) (prod_X_apply_eq_monomial x)
    simpa [map_prod, MvPolynomial.map_X, MvPolynomial.map_monomial] using hnat
  rw [hterm, hmonX, mul_comm, MvPolynomial.C_mul_monomial, mul_one]

/-- **Fiber character sum**: for any $r \in \mathbb{Z}_q^d$ and $m \in \mathcal{P}_{d,q}$,
$\sum_{x : \mathrm{counts}(x) = m} \theta_1^{x \cdot r} = \binom{d}{m} h_{r^-}
Q_{r^-}(m; (\theta_k))$ (`GaussianCircle21SPARevision.tex:304-322`). -/
theorem sum_fiber_counts_rootOfUnityPow_restrict {q d : ℕ} [NeZero q]
    (r : Fin d → ZMod q) {m : ZMod q → ℕ} (hm : ∑ j : ZMod q, m j = d) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
      rootOfUnityPow q (innerZMod x r) =
    (Nat.multinomial Finset.univ m : ℂ) *
      (mvKrawtchoukScale q d (restrictNonzero (counts r)) : ℂ) *
      mvKrawtchouk q (restrictNonzero (counts r)) m := by
  have hl : ∑ k : {k : ZMod q // k ≠ 0}, restrictNonzero (counts r) k ≤ d :=
    sum_restrictNonzero_le (sum_counts r)
  have hpair := coeff_twoVarGenFun_pair (q := q) (d := d) hm hl
  rw [extendZero_restrictNonzero (sum_counts r), prod_zmodLinearForm_counts_eq,
    MvPolynomial.coeff_sum] at hpair
  simp_rw [MvPolynomial.coeff_monomial, finsupp_symm_eq_iff] at hpair
  rw [← Finset.sum_filter, multinomial_eq_scale_inv_restrict (sum_counts r)] at hpair
  calc ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
        rootOfUnityPow q (innerZMod x r)
      = ((mvKrawtchoukScale q d (restrictNonzero (counts r)) : ℂ) *
          (mvKrawtchoukScale q d (restrictNonzero (counts r)) : ℂ)⁻¹) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
            rootOfUnityPow q (innerZMod x r) := by rw [scale_mul_inv_self, one_mul]
    _ = _ := by rw [mul_assoc, ← hpair]; ring

private lemma zmodLinearForm_isHomogeneous (q : ℕ) [NeZero q] (k : ZMod q) :
    MvPolynomial.IsHomogeneous (zmodLinearForm q k) 1 := by
  dsimp only [zmodLinearForm]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ ?_
  rw [mul_comm]; exact MvPolynomial.isHomogeneous_C_mul_X _ j

/-- **Multivariate Krawtchouk duality (`\label{MVKdual:00}`,
`GaussianCircle21SPARevision.tex:1748-1750`)**: for $m \in \mathcal{P}_{d,q}$ and $|l| \le d$ with
$l^+ = \mathrm{extendZero}\ d\ l$ and $m^- = \mathrm{restrictNonzero}\ m$,
$h_{m^-}^{-1} Q_l(m; (\theta_k)) = h_l^{-1} Q_{m^-}(l^+; (\theta_j))$. -/
theorem mvKrawtchouk_duality {q d : ℕ} [NeZero q]
    {m : ZMod q → ℕ} (hm : ∑ j : ZMod q, m j = d)
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    (mvKrawtchoukScale q d (restrictNonzero m) : ℂ)⁻¹ * mvKrawtchouk q l m =
      (mvKrawtchoukScale q d l : ℂ)⁻¹ *
        mvKrawtchouk q (restrictNonzero m) (extendZero d l) := by
  let σ := {k : ZMod q // k ≠ 0}
  have hpair := coeff_twoVarGenFun_pair (q := q) (d := d) hm hl
  let φ : MvPolynomial (ZMod q) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
    MvPolynomial.aeval fun j : ZMod q ↦
      if hj : j = 0 then (1 : MvPolynomial σ ℂ) else MvPolynomial.X ⟨j, hj⟩
  have hφ_prod : φ (∏ k : ZMod q, zmodLinearForm q k ^ (extendZero d l k)) =
      krawtchoukGenFun q (extendZero d l) := by
    rw [map_prod, krawtchoukGenFun_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_pow]; congr 1
    simp only [φ, zmodLinearForm, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rw [sum_zmod_ne_zero]; simp only [↓reduceDIte, mul_zero, rootOfUnityPow_zero, one_mul]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [j.2, mul_comm k j.1]
  have hhom : MvPolynomial.IsHomogeneous
      (∏ k : ZMod q, zmodLinearForm q k ^ (extendZero d l k)) d := by
    simpa [sum_extendZero hl] using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun k : ZMod q ↦ zmodLinearForm q k ^ (extendZero d l k))
      (fun k : ZMod q ↦ 1 * extendZero d l k)
      (fun k _ ↦ (zmodLinearForm_isHomogeneous q k).pow _)
  set P := ∏ k : ZMod q, zmodLinearForm q k ^ (extendZero d l k)
  have hmap_mon : ∀ a : ZMod q →₀ ℕ,
      φ (MvPolynomial.monomial a (P.coeff a)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (restrictNonzero a)) (P.coeff a) := by
    intro a
    have ha_eq : Finsupp.equivFunOnFinite.symm ⇑a = a := Finsupp.equivFunOnFinite.symm_apply_apply a
    have h1 : MvPolynomial.monomial a (P.coeff a) =
        MvPolynomial.C (P.coeff a) *
          ∏ j : ZMod q, (MvPolynomial.X j : MvPolynomial (ZMod q) ℂ) ^ (a j) := by
      rw [prod_X_pow_eq_monomial, ha_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [h1, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
    simp only [φ, map_pow, MvPolynomial.aeval_X]
    rw [prod_ite_zero_pow, prod_X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have hcoeff_eq : P.coeff (Finsupp.equivFunOnFinite.symm m) =
      mvKrawtchouk q (restrictNonzero m) (extendZero d l) := by
    rw [mvKrawtchouk_def, ← hφ_prod]
    conv_rhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm m)]
    · rw [hmap_mon, MvPolynomial.coeff_monomial]
      have hself : restrictNonzero ⇑(Finsupp.equivFunOnFinite.symm m) = restrictNonzero m :=
        funext fun _ ↦ rfl
      rw [hself, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro a ha hne
      have hdeg := hhom (MvPolynomial.mem_support_iff.mp ha)
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hdeg
      rw [Finsupp.sum_fintype a _ (fun _ ↦ by simp)] at hdeg
      rw [hmap_mon, MvPolynomial.coeff_monomial]
      have hne_res : Finsupp.equivFunOnFinite.symm (restrictNonzero a) ≠
          Finsupp.equivFunOnFinite.symm (restrictNonzero m) := fun heq ↦ hne (by
        have hres : restrictNonzero a = restrictNonzero m := (finsupp_symm_eq_iff _ _).mp heq
        exact DFunLike.coe_injective
          (by rw [← extendZero_restrictNonzero hdeg, hres, extendZero_restrictNonzero hm]; rfl))
      simp [hne_res]
    · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [hcoeff_eq, multinomial_eq_scale_inv_restrict hm,
    multinomial_extendZero_eq_scale_inv hl] at hpair
  exact hpair

end

end Papers.arxiv_2602_19469
