module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehrdad Nasernejad, Jonathan Toledo,
   "Asymptotic Properties of Filtrations of Ideals", arXiv:2601.13794,
   https://arxiv.org/abs/2601.13794. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Prod
public import Papers.arxiv_2601_13794.StrongPersistence

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Filtrations Under Operations, Splitting, and Product Persistence

This module formalizes the behavior of multiplicative ideal filtrations, colon ideals, symbolic
filtrations, strong persistence, and associated-prime persistence under finite direct products of
rings $R \times R'$ under standard Lean axioms.

For semirings $R$ and $R'$, ideals of the product ring $R \times R'$ are precisely the product
ideals `Ideal.prod I J` ($I \oplus J$), and multiplication, powers, inclusions, radicals, and colon
ideals split componentwise: $(I \oplus J)(I' \oplus J') = I I' \oplus J J'$,
$A \oplus B \subseteq A' \oplus B' \iff A \subseteq A' \land B \subseteq B'$, and
$((I \oplus J) : (I' \oplus J')) = (I : I') \oplus (J : J')$. Consequently, the componentwise
product family `prodFiltration F G` ($i \mapsto F(i) \oplus G(i)$) of two multiplicative filtrations
is a multiplicative filtration, and conversely every multiplicative filtration $H$ on $R \times R'$
splits uniquely into multiplicative filtrations `fstFiltration H` on $R$ and `sndFiltration H` on
$R'$, yielding an explicit equivalence `mulFiltrationProdEquiv`.

Over commutative semirings and rings, `prodFiltration F G` is strongly persistent if and only if
both `F` and `G` are strongly persistent, minimal primes and associated primes of `Ideal.prod I J`
decompose as the disjoint union of the embedded primes from each factor, `firstSymbolicPower`,
`symbolicPower`, and `symbolicFiltration` commute with `Ideal.prod` and `prodFiltration`, and
`IsPersistent (prodFiltration F G)` holds if and only if both `F` and `G` are persistent. Finally,
concrete joint witnesses on the bivariate polynomial ring $\mathbb{Q}[X, Y]$ and on
$\mathbb{Q}[X, Y] \times \mathbb{Z}$ via the monomial ideal $(X^2, X Y)$ demonstrate that
$(X^2, X Y)^n$ is strongly persistent while admitting an embedded primary component $(X^2, Y)$ so
that $(X^2, X Y)^n < (X^2, X Y)^{(n)}$ strictly for every $n \ge 1$.

## Main declarations

* `Papers.arxiv_2601_13794.prod_mul_prod`, `Papers.arxiv_2601_13794.prod_pow`,
  `Papers.arxiv_2601_13794.prod_le_prod_iff`, `Papers.arxiv_2601_13794.prod_colon_prod`,
  `Papers.arxiv_2601_13794.prod_colon_singleton`, `Papers.arxiv_2601_13794.radical_prod`:
  multiplicative, order-theoretic, radical, and colon calculus for ideals in product rings.
* `Papers.arxiv_2601_13794.prodFiltration`,
  `Papers.arxiv_2601_13794.prodFiltration_pow`,
  `Papers.arxiv_2601_13794.instIsMulFiltrationProd`,
  `Papers.arxiv_2601_13794.isMulFiltration_prodFiltration`: product (direct-sum) filtrations and
  their multiplicative filtration structure.
* `Papers.arxiv_2601_13794.fstFiltration`, `Papers.arxiv_2601_13794.sndFiltration`,
  `Papers.arxiv_2601_13794.prodFiltration_fstFiltration_sndFiltration`,
  `Papers.arxiv_2601_13794.instIsMulFiltrationFst`,
  `Papers.arxiv_2601_13794.instIsMulFiltrationSnd`,
  `Papers.arxiv_2601_13794.exists_prodFiltration_eq`,
  `Papers.arxiv_2601_13794.existsUnique_prodFiltration_eq`,
  `Papers.arxiv_2601_13794.mulFiltrationProdEquiv`: splitting of filtrations on $R \times R'$
  and canonical bijection with pairs of factor filtrations.
* `Papers.arxiv_2601_13794.isStronglyPersistent_prodFiltration_iff`,
  `Papers.arxiv_2601_13794.isStronglyPersistent_prodFiltration_same_iff`,
  `Papers.arxiv_2601_13794.isStronglyPersistent_iff_fstFiltration_and_sndFiltration`,
  `Papers.arxiv_2601_13794.minimalPrimes_prod`,
  `Papers.arxiv_2601_13794.firstSymbolicPower_prod`,
  `Papers.arxiv_2601_13794.symbolicPower_prod`,
  `Papers.arxiv_2601_13794.symbolicFiltration_prodFiltration`,
  `Papers.arxiv_2601_13794.associatedPrimes_prod`,
  `Papers.arxiv_2601_13794.associatedPrimes_quotient_prod`,
  `Papers.arxiv_2601_13794.isPersistent_prodFiltration_iff`: product permanence for strong
  persistence, minimal primes, symbolic powers, symbolic filtrations, associated primes, and
  persistence.
* `Papers.arxiv_2601_13794.embIdeal_eq_compIso_mul_origin`,
  `Papers.arxiv_2601_13794.isStronglyPersistent_pow_embIdeal`,
  `Papers.arxiv_2601_13794.symbolicPower_embIdeal_eq_pow_compIso`,
  `Papers.arxiv_2601_13794.pow_embIdeal_lt_symbolicPower_embIdeal`,
  `Papers.arxiv_2601_13794.joint_witness_embIdeal_mvPolynomial`,
  `Papers.arxiv_2601_13794.joint_witness_prodFiltration_mvPolynomial_int`,
  `Papers.arxiv_2601_13794.joint_witness_prodFiltration_same_mvPolynomial`,
  `Papers.arxiv_2601_13794.isPersistent_not_isStronglyPersistent_prodFiltration_witness`:
  joint intended-domain non-vacuity and sharpness witnesses on $\mathbb{Q}[X, Y]$ and
  $\mathbb{Q}[X, Y] \times \mathbb{Z}$.

## Source correspondence

Cites `ManuscriptNasernejadToledo.tex`, Section 4 ("Filtrations under
operations", lines 738–900):

* Proposition 4.1 (, lines 743–785): `prodFiltration`,
  `prodFiltration_def`, `prodFiltration_apply`, `mem_prodFiltration_iff`, `prodFiltration_pow`,
  `instIsMulFiltrationProd`, `isMulFiltration_prodFiltration`,
  `isProperFiltration_prodFiltration_iff`.
* Fact 4.2 (, lines 794–799): `prod_mul_prod`, `prod_pow`.
* Fact 4.3 (, lines 802–807): `prod_le_prod_iff`.
* Proposition 4.4 (, lines 811–857): `fstFiltration`, `sndFiltration`,
  `fstFiltration_def`, `sndFiltration_def`, `fstFiltration_apply`, `sndFiltration_apply`,
  `mem_fstFiltration_iff`, `mem_sndFiltration_iff`,
  `prodFiltration_fstFiltration_sndFiltration`, `fstFiltration_prodFiltration`,
  `sndFiltration_prodFiltration`, `prodFiltration_inj`, `instIsMulFiltrationFst`,
  `instIsMulFiltrationSnd`, `isMulFiltration_fstFiltration`, `isMulFiltration_sndFiltration`,
  `isMulFiltration_prodFiltration_iff`, `exists_prodFiltration_eq`,
  `existsUnique_prodFiltration_eq`, `mulFiltrationProdEquiv`.
* Proposition 4.5 (, lines 863–890):
  `isStronglyPersistent_prodFiltration_iff`, `isStronglyPersistent_prodFiltration_same_iff`,
  `isStronglyPersistent_iff_fstFiltration_and_sndFiltration`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13794

/-! ### Ideal calculus in product rings -/

section ProductIdealCalculus

/-- Multiplication of product ideals over semirings distributes componentwise:
`(Ideal.prod I J) * (Ideal.prod I' J') = Ideal.prod (I * I') (J * J')`. -/
theorem prod_mul_prod {R R' : Type*} [Semiring R] [Semiring R']
    (I I' : Ideal R) (J J' : Ideal R') :
    Ideal.prod I J * Ideal.prod I' J' = Ideal.prod (I * I') (J * J') := by
  refine le_antisymm ?_ ?_
  · refine Ideal.mul_le.mpr fun ⟨a, b⟩ hab ⟨c, d⟩ hcd ↦ ?_
    rw [Ideal.mem_prod] at hab hcd ⊢
    exact ⟨Ideal.mul_mem_mul hab.1 hcd.1, Ideal.mul_mem_mul hab.2 hcd.2⟩
  · rintro ⟨u, v⟩ huv
    rw [Ideal.mem_prod] at huv
    have hu_mem : ∀ x ∈ I * I', (x, (0 : R')) ∈ Ideal.prod I J * Ideal.prod I' J' := by
      intro x hx
      refine Submodule.mul_induction_on hx
        (fun a ha c hc ↦ ?_)
        (fun x y hx' hy' ↦ by
          convert add_mem hx' hy' using 1
          ext <;> simp)
      have ha0 : (a, (0 : R')) ∈ Ideal.prod I J :=
        (Ideal.mem_prod I J).mpr ⟨ha, J.zero_mem⟩
      have hc0 : (c, (0 : R')) ∈ Ideal.prod I' J' :=
        (Ideal.mem_prod I' J').mpr ⟨hc, J'.zero_mem⟩
      convert Ideal.mul_mem_mul ha0 hc0 using 1
      ext <;> simp
    have hv_mem : ∀ y ∈ J * J', ((0 : R), y) ∈ Ideal.prod I J * Ideal.prod I' J' := by
      intro y hy
      refine Submodule.mul_induction_on hy
        (fun b hb d hd ↦ ?_)
        (fun x y hx' hy' ↦ by
          convert add_mem hx' hy' using 1
          ext <;> simp)
      have hb0 : ((0 : R), b) ∈ Ideal.prod I J :=
        (Ideal.mem_prod I J).mpr ⟨I.zero_mem, hb⟩
      have hd0 : ((0 : R), d) ∈ Ideal.prod I' J' :=
        (Ideal.mem_prod I' J').mpr ⟨I'.zero_mem, hd⟩
      convert Ideal.mul_mem_mul hb0 hd0 using 1
      ext <;> simp
    have huv_eq : (u, v) = (u, (0 : R')) + ((0 : R), v) := by ext <;> simp
    rw [huv_eq]
    exact add_mem (hu_mem u huv.1) (hv_mem v huv.2)

/-- Natural-number powers of a product ideal distribute componentwise:
`(Ideal.prod I J) ^ n = Ideal.prod (I ^ n) (J ^ n)`. -/
theorem prod_pow {R R' : Type*} [Semiring R] [Semiring R']
    (I : Ideal R) (J : Ideal R') (n : ℕ) :
    (Ideal.prod I J) ^ n = Ideal.prod (I ^ n) (J ^ n) := by
  induction n with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.prod_top_top]
  | succ n ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_succ, ih, prod_mul_prod]

/-- Inclusion of product ideals holds if and only if both coordinate inclusions hold:
`Ideal.prod A B ≤ Ideal.prod A' B' ↔ A ≤ A' ∧ B ≤ B'`. -/
theorem prod_le_prod_iff {R R' : Type*} [Semiring R] [Semiring R']
    {A A' : Ideal R} {B B' : Ideal R'} :
    Ideal.prod A B ≤ Ideal.prod A' B' ↔ A ≤ A' ∧ B ≤ B' := by
  rw [← Ideal.idealProdEquiv_symm_apply, ← Ideal.idealProdEquiv_symm_apply,
    OrderIso.le_iff_le, Prod.mk_le_mk]

/-- Colon ideals distribute componentwise over product ideals in commutative semirings:
`(Ideal.prod I J).colon (Ideal.prod I' J' : Set (R × R')) =
Ideal.prod (I.colon (I' : Set R)) (J.colon (J' : Set R'))`. -/
theorem prod_colon_prod {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (I I' : Ideal R) (J J' : Ideal R') :
    (Ideal.prod I J).colon (Ideal.prod I' J' : Set (R × R')) =
      Ideal.prod (I.colon (I' : Set R)) (J.colon (J' : Set R')) := by
  ext ⟨x, y⟩
  simp only [Ideal.mem_colon_set_iff, Ideal.mem_prod, Prod.forall, Prod.fst_mul, Prod.snd_mul]
  refine ⟨fun h ↦ ⟨fun a ha ↦ (h a 0 ⟨ha, J'.zero_mem⟩).1,
    fun b hb ↦ (h 0 b ⟨I'.zero_mem, hb⟩).2⟩,
    fun ⟨hx, hy⟩ a b ⟨ha, hb⟩ ↦ ⟨hx a ha, hy b hb⟩⟩

/-- Singleton colon ideals of a product ideal split componentwise:
`(Ideal.prod I J).colon {(x, y)} = Ideal.prod (I.colon {x}) (J.colon {y})`. -/
theorem prod_colon_singleton {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (I : Ideal R) (J : Ideal R') (x : R) (y : R') :
    (Ideal.prod I J).colon {(x, y)} = Ideal.prod (I.colon {x}) (J.colon {y}) := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_colon_singleton, Ideal.mem_prod, smul_eq_mul, Prod.mk_mul_mk]

/-- The radical of a product ideal over commutative semirings splits componentwise:
`(Ideal.prod I J).radical = Ideal.prod I.radical J.radical`. -/
theorem radical_prod {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (I : Ideal R) (J : Ideal R') :
    (Ideal.prod I J).radical = Ideal.prod I.radical J.radical := by
  ext ⟨x, y⟩
  simp only [Ideal.mem_radical_iff, Ideal.mem_prod, Prod.pow_mk]
  refine ⟨fun ⟨n, hn1, hn2⟩ ↦ ⟨⟨n, hn1⟩, ⟨n, hn2⟩⟩, fun ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ ↦ ⟨n + m, ?_, ?_⟩⟩
  · rw [pow_add]
    exact I.mul_mem_right (x ^ m) hn
  · rw [pow_add]
    exact J.mul_mem_left (y ^ n) hm

end ProductIdealCalculus

/-! ### Product (direct-sum) filtrations -/

section ProductFiltrations

/-- The componentwise product (direct-sum) family `i ↦ Ideal.prod (F i) (G i)` associated with
two `ℕ`-indexed families of ideals `F : ℕ → Ideal R` and `G : ℕ → Ideal R'`. -/
def prodFiltration {R R' : Type*} [Semiring R] [Semiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') : ℕ → Ideal (R × R') :=
  fun i ↦ Ideal.prod (F i) (G i)

/-- Definitional expansion of `prodFiltration`. -/
theorem prodFiltration_def {R R' : Type*} [Semiring R] [Semiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') :
    prodFiltration F G = fun i ↦ Ideal.prod (F i) (G i) :=
  (rfl)

/-- Degree-`i` evaluation of `prodFiltration F G`. -/
@[simp, grind =]
theorem prodFiltration_apply {R R' : Type*} [Semiring R] [Semiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') (i : ℕ) :
    prodFiltration F G i = Ideal.prod (F i) (G i) :=
  (rfl)

/-- Membership criterion for `prodFiltration F G i`: `x ∈ prodFiltration F G i` if and only if
`x.1 ∈ F i` and `x.2 ∈ G i`. -/
@[grind =]
theorem mem_prodFiltration_iff {R R' : Type*} [Semiring R] [Semiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') (i : ℕ) (x : R × R') :
    x ∈ prodFiltration F G i ↔ x.1 ∈ F i ∧ x.2 ∈ G i :=
  Ideal.mem_prod (F i) (G i)

/-- The product of the `I`-adic and `J`-adic power filtrations equals the `(Ideal.prod I J)`-adic
power filtration. -/
theorem prodFiltration_pow {R R' : Type*} [Semiring R] [Semiring R']
    (I : Ideal R) (J : Ideal R') :
    prodFiltration (fun i : ℕ ↦ I ^ i) (fun i : ℕ ↦ J ^ i) =
      fun i : ℕ ↦ (Ideal.prod I J) ^ i := by
  funext i
  exact (prod_pow I J i).symm

/-- If `F` and `G` are multiplicative filtrations of `R` and `R'`, then `prodFiltration F G` is a
multiplicative filtration of `R × R'`. -/
instance instIsMulFiltrationProd {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R')
    [hF : Ideal.IsMulFiltration F] [hG : Ideal.IsMulFiltration G] :
    Ideal.IsMulFiltration (prodFiltration F G) where
  zero_eq_top := by rw [prodFiltration_apply, hF.zero_eq_top, hG.zero_eq_top, Ideal.prod_top_top]
  antitone _ _ hij := Ideal.prod_mono (hF.antitone hij) (hG.antitone hij)
  mul_le i j := by
    rw [prodFiltration_apply, prodFiltration_apply, prodFiltration_apply, prod_mul_prod]
    exact Ideal.prod_mono (hF.mul_le i j) (hG.mul_le i j)

/-- Explicit theorem form of `instIsMulFiltrationProd`: the componentwise product of two
multiplicative filtrations is a multiplicative filtration of `R × R'`. -/
theorem isMulFiltration_prodFiltration {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R')
    [Ideal.IsMulFiltration F] [Ideal.IsMulFiltration G] :
    Ideal.IsMulFiltration (prodFiltration F G) :=
  inferInstance

/-- A product filtration `prodFiltration F G` is proper if and only if at least one factor
`F` or `G` is proper. -/
theorem isProperFiltration_prodFiltration_iff {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') :
    Ideal.IsProperFiltration (prodFiltration F G) ↔
      Ideal.IsProperFiltration F ∨ Ideal.IsProperFiltration G := by
  simp only [Ideal.isProperFiltration_iff, prodFiltration_apply, ne_eq, Ideal.prod_eq_top_iff,
    not_and_or]

end ProductFiltrations

/-! ### Splitting of filtrations on a product ring -/

section SplittingFiltrations

/-- The first coordinate projection `i ↦ Ideal.map (RingHom.fst R R') (H i)` of an `ℕ`-indexed
family of ideals `H` on `R × R'`. -/
def fstFiltration {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) : ℕ → Ideal R :=
  fun i ↦ Ideal.map (RingHom.fst R R') (H i)

/-- The second coordinate projection `i ↦ Ideal.map (RingHom.snd R R') (H i)` of an `ℕ`-indexed
family of ideals `H` on `R × R'`. -/
def sndFiltration {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) : ℕ → Ideal R' :=
  fun i ↦ Ideal.map (RingHom.snd R R') (H i)

/-- Definitional expansion of `fstFiltration`. -/
theorem fstFiltration_def {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) :
    fstFiltration H = fun i ↦ Ideal.map (RingHom.fst R R') (H i) :=
  (rfl)

/-- Definitional expansion of `sndFiltration`. -/
theorem sndFiltration_def {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) :
    sndFiltration H = fun i ↦ Ideal.map (RingHom.snd R R') (H i) :=
  (rfl)

/-- Degree-`i` evaluation of `fstFiltration H`. -/
@[simp, grind =]
theorem fstFiltration_apply {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) (i : ℕ) :
    fstFiltration H i = Ideal.map (RingHom.fst R R') (H i) :=
  (rfl)

/-- Degree-`i` evaluation of `sndFiltration H`. -/
@[simp, grind =]
theorem sndFiltration_apply {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) (i : ℕ) :
    sndFiltration H i = Ideal.map (RingHom.snd R R') (H i) :=
  (rfl)

/-- Membership criterion for `fstFiltration H i`: `x ∈ fstFiltration H i ↔ (x, 0) ∈ H i`. -/
theorem mem_fstFiltration_iff {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) (i : ℕ) (x : R) :
    x ∈ fstFiltration H i ↔ (x, (0 : R')) ∈ H i := by
  conv_rhs => rw [Ideal.ideal_prod_eq (H i)]
  rw [Ideal.mem_prod]
  exact ⟨fun hx ↦ ⟨hx, Submodule.zero_mem _⟩, fun h ↦ h.1⟩

/-- Membership criterion for `sndFiltration H i`: `y ∈ sndFiltration H i ↔ (0, y) ∈ H i`. -/
theorem mem_sndFiltration_iff {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) (i : ℕ) (y : R') :
    y ∈ sndFiltration H i ↔ ((0 : R), y) ∈ H i := by
  conv_rhs => rw [Ideal.ideal_prod_eq (H i)]
  rw [Ideal.mem_prod]
  exact ⟨fun hy ↦ ⟨Submodule.zero_mem _, hy⟩, fun h ↦ h.2⟩

/-- Every `ℕ`-indexed ideal family `H` on `R × R'` equals the product of its coordinate projections
`fstFiltration H` and `sndFiltration H`. -/
@[simp, grind =]
theorem prodFiltration_fstFiltration_sndFiltration {R R' : Type*} [Semiring R] [Semiring R']
    (H : ℕ → Ideal (R × R')) :
    prodFiltration (fstFiltration H) (sndFiltration H) = H := by
  funext i
  exact (Ideal.ideal_prod_eq (H i)).symm

/-- Taking the first coordinate projection of `prodFiltration F G` recovers `F`. -/
@[simp, grind =]
theorem fstFiltration_prodFiltration {R R' : Type*} [Semiring R] [Semiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') :
    fstFiltration (prodFiltration F G) = F := by
  funext i
  exact Ideal.map_fst_prod (F i) (G i)

/-- Taking the second coordinate projection of `prodFiltration F G` recovers `G`. -/
@[simp, grind =]
theorem sndFiltration_prodFiltration {R R' : Type*} [Semiring R] [Semiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') :
    sndFiltration (prodFiltration F G) = G := by
  funext i
  exact Ideal.map_snd_prod (F i) (G i)

/-- Injectivity of `prodFiltration`: `prodFiltration F G = prodFiltration F' G'` if and only if
`F = F'` and `G = G'`. -/
@[simp, grind =]
theorem prodFiltration_inj {R R' : Type*} [Semiring R] [Semiring R']
    {F F' : ℕ → Ideal R} {G G' : ℕ → Ideal R'} :
    prodFiltration F G = prodFiltration F' G' ↔ F = F' ∧ G = G' := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  exact ⟨by simpa only [fstFiltration_prodFiltration] using congrArg fstFiltration h,
    by simpa only [sndFiltration_prodFiltration] using congrArg sndFiltration h⟩

/-- The first coordinate projection `fstFiltration H` of any multiplicative filtration `H` on
`R × R'` is a multiplicative filtration on `R`. -/
instance instIsMulFiltrationFst {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : ℕ → Ideal (R × R')) [hH : Ideal.IsMulFiltration H] :
    Ideal.IsMulFiltration (fstFiltration H) where
  zero_eq_top := by rw [fstFiltration_apply, hH.zero_eq_top, Ideal.map_top]
  antitone _ _ hij := Ideal.map_mono (hH.antitone hij)
  mul_le i j := by
    rw [fstFiltration_apply, fstFiltration_apply, fstFiltration_apply, ← Ideal.map_mul]
    exact Ideal.map_mono (hH.mul_le i j)

/-- The second coordinate projection `sndFiltration H` of any multiplicative filtration `H` on
`R × R'` is a multiplicative filtration on `R'`. -/
instance instIsMulFiltrationSnd {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : ℕ → Ideal (R × R')) [hH : Ideal.IsMulFiltration H] :
    Ideal.IsMulFiltration (sndFiltration H) where
  zero_eq_top := by rw [sndFiltration_apply, hH.zero_eq_top, Ideal.map_top]
  antitone _ _ hij := Ideal.map_mono (hH.antitone hij)
  mul_le i j := by
    rw [sndFiltration_apply, sndFiltration_apply, sndFiltration_apply, ← Ideal.map_mul]
    exact Ideal.map_mono (hH.mul_le i j)

/-- Explicit theorem form of `instIsMulFiltrationFst`. -/
theorem isMulFiltration_fstFiltration {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : ℕ → Ideal (R × R')) [Ideal.IsMulFiltration H] :
    Ideal.IsMulFiltration (fstFiltration H) :=
  inferInstance

/-- Explicit theorem form of `instIsMulFiltrationSnd`. -/
theorem isMulFiltration_sndFiltration {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : ℕ → Ideal (R × R')) [Ideal.IsMulFiltration H] :
    Ideal.IsMulFiltration (sndFiltration H) :=
  inferInstance

/-- A product family `prodFiltration F G` is a multiplicative filtration if and only if both `F`
and `G` are multiplicative filtrations. -/
theorem isMulFiltration_prodFiltration_iff {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') :
    Ideal.IsMulFiltration (prodFiltration F G) ↔
      Ideal.IsMulFiltration F ∧ Ideal.IsMulFiltration G := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  exact ⟨by simpa only [fstFiltration_prodFiltration] using
      isMulFiltration_fstFiltration (prodFiltration F G),
    by simpa only [sndFiltration_prodFiltration] using
      isMulFiltration_sndFiltration (prodFiltration F G)⟩

/-- Every multiplicative filtration `H` on a product ring `R × R'` splits as
`Ideal.prod (F i) (G i)` for multiplicative filtrations `F` on `R` and `G` on `R'`. -/
theorem exists_prodFiltration_eq {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : ℕ → Ideal (R × R')) [Ideal.IsMulFiltration H] :
    ∃ (F : ℕ → Ideal R) (G : ℕ → Ideal R'),
      Ideal.IsMulFiltration F ∧ Ideal.IsMulFiltration G ∧
        ∀ i : ℕ, H i = Ideal.prod (F i) (G i) :=
  ⟨fstFiltration H, sndFiltration H, inferInstance, inferInstance,
    fun i ↦ congrFun (prodFiltration_fstFiltration_sndFiltration H).symm i⟩

/-- Existence and uniqueness of the splitting of a multiplicative filtration `H` on `R × R'` into
a pair of multiplicative filtrations `(F, G)` on `R` and `R'`. -/
theorem existsUnique_prodFiltration_eq {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : ℕ → Ideal (R × R')) [Ideal.IsMulFiltration H] :
    ∃! FG : (ℕ → Ideal R) × (ℕ → Ideal R'),
      Ideal.IsMulFiltration FG.1 ∧ Ideal.IsMulFiltration FG.2 ∧
        H = prodFiltration FG.1 FG.2 := by
  refine ⟨(fstFiltration H, sndFiltration H),
    ⟨inferInstance, inferInstance, (prodFiltration_fstFiltration_sndFiltration H).symm⟩, ?_⟩
  rintro ⟨F, G⟩ ⟨_, _, hEq⟩
  have hinj := prodFiltration_inj.mp
    ((prodFiltration_fstFiltration_sndFiltration H).trans hEq)
  ext1 <;> [exact hinj.1.symm; exact hinj.2.symm]

/-- Canonical bijection between multiplicative filtrations on `R × R'` and pairs of multiplicative
filtrations on `R` and `R'`. -/
def mulFiltrationProdEquiv {R R' : Type*} [CommSemiring R] [CommSemiring R'] :
    {H : ℕ → Ideal (R × R') // Ideal.IsMulFiltration H} ≃
      {F : ℕ → Ideal R // Ideal.IsMulFiltration F} ×
        {G : ℕ → Ideal R' // Ideal.IsMulFiltration G} where
  toFun H :=
    (⟨fstFiltration H.1, @instIsMulFiltrationFst R R' _ _ H.1 H.2⟩,
     ⟨sndFiltration H.1, @instIsMulFiltrationSnd R R' _ _ H.1 H.2⟩)
  invFun FG :=
    ⟨prodFiltration FG.1.1 FG.2.1,
     @instIsMulFiltrationProd R R' _ _ FG.1.1 FG.2.1 FG.1.2 FG.2.2⟩
  left_inv H := Subtype.ext (prodFiltration_fstFiltration_sndFiltration H.1)
  right_inv FG := Prod.ext
    (Subtype.ext (fstFiltration_prodFiltration FG.1.1 FG.2.1))
    (Subtype.ext (sndFiltration_prodFiltration FG.1.1 FG.2.1))

/-- Forward first-coordinate formula for `mulFiltrationProdEquiv`. -/
@[simp]
theorem mulFiltrationProdEquiv_apply_fst {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : {H : ℕ → Ideal (R × R') // Ideal.IsMulFiltration H}) :
    (mulFiltrationProdEquiv H).1.1 = fstFiltration H.1 :=
  (rfl)

/-- Forward second-coordinate formula for `mulFiltrationProdEquiv`. -/
@[simp]
theorem mulFiltrationProdEquiv_apply_snd {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : {H : ℕ → Ideal (R × R') // Ideal.IsMulFiltration H}) :
    (mulFiltrationProdEquiv H).2.1 = sndFiltration H.1 :=
  (rfl)

/-- Forward application formula for `mulFiltrationProdEquiv`. -/
theorem mulFiltrationProdEquiv_apply {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (H : {H : ℕ → Ideal (R × R') // Ideal.IsMulFiltration H}) :
    (mulFiltrationProdEquiv H).1.1 = fstFiltration H.1 ∧
      (mulFiltrationProdEquiv H).2.1 = sndFiltration H.1 :=
  ⟨rfl, rfl⟩

/-- Inverse application formula for `mulFiltrationProdEquiv`. -/
@[simp]
theorem mulFiltrationProdEquiv_symm_apply {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (FG : {F : ℕ → Ideal R // Ideal.IsMulFiltration F} ×
      {G : ℕ → Ideal R' // Ideal.IsMulFiltration G}) :
    (mulFiltrationProdEquiv.symm FG).1 = prodFiltration FG.1.1 FG.2.1 :=
  (rfl)

end SplittingFiltrations

/-! ### Strong persistence, symbolic filtrations, and persistence under products -/

section ProductPersistence

/-- A product family `prodFiltration F G` over commutative semirings `R` and `R'` is strongly
persistent if and only if both `F` and `G` are strongly persistent. -/
theorem isStronglyPersistent_prodFiltration_iff {R R' : Type*}
    [CommSemiring R] [CommSemiring R'] (F : ℕ → Ideal R) (G : ℕ → Ideal R') :
    IsStronglyPersistent (prodFiltration F G) ↔
      IsStronglyPersistent F ∧ IsStronglyPersistent G := by
  simp only [isStronglyPersistent_iff, prodFiltration_apply, prod_colon_prod, Ideal.prod_inj,
    forall_and]

/-- Homogeneous specialization of `isStronglyPersistent_prodFiltration_iff` to two families `F`
and `G` on the same commutative semiring `R`. -/
theorem isStronglyPersistent_prodFiltration_same_iff {R : Type*} [CommSemiring R]
    (F G : ℕ → Ideal R) :
    IsStronglyPersistent (prodFiltration F G) ↔
      IsStronglyPersistent F ∧ IsStronglyPersistent G :=
  isStronglyPersistent_prodFiltration_iff F G

/-- A family `H : ℕ → Ideal (R × R')` is strongly persistent if and only if both coordinate
projections `fstFiltration H` and `sndFiltration H` are strongly persistent. -/
theorem isStronglyPersistent_iff_fstFiltration_and_sndFiltration {R R' : Type*}
    [CommSemiring R] [CommSemiring R'] (H : ℕ → Ideal (R × R')) :
    IsStronglyPersistent H ↔
      IsStronglyPersistent (fstFiltration H) ∧ IsStronglyPersistent (sndFiltration H) := by
  conv_lhs => rw [← prodFiltration_fstFiltration_sndFiltration H]
  exact isStronglyPersistent_prodFiltration_iff _ _

/-- Minimal primes of a product ideal `Ideal.prod I J` over commutative semirings decompose as the
union of `Ideal.prod p ⊤` for `p ∈ I.minimalPrimes` and `Ideal.prod ⊤ q` for
`q ∈ J.minimalPrimes`. -/
theorem minimalPrimes_prod {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (I : Ideal R) (J : Ideal R') :
    (Ideal.prod I J).minimalPrimes =
      (fun p ↦ Ideal.prod p (⊤ : Ideal R')) '' I.minimalPrimes ∪
        (fun q ↦ Ideal.prod (⊤ : Ideal R) q) '' J.minimalPrimes := by
  ext P
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hPprime : P.IsPrime := hP.isPrime
    rcases (Ideal.ideal_prod_prime P).mp hPprime with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · refine Or.inl ⟨p, ⟨⟨hp, (prod_le_prod_iff.mp hP.le).1⟩, fun K ⟨hK, hIK⟩ hKp ↦ ?_⟩, rfl⟩
      have hKprod : (Ideal.prod K (⊤ : Ideal R')).IsPrime :=
        @Ideal.isPrime_ideal_prod_top R R' _ _ K hK
      have hle : Ideal.prod p (⊤ : Ideal R') ≤ Ideal.prod K (⊤ : Ideal R') :=
        hP.2 ⟨hKprod, Ideal.prod_mono hIK le_top⟩ (Ideal.prod_mono hKp le_rfl)
      exact (prod_le_prod_iff.mp hle).1
    · refine Or.inr ⟨q, ⟨⟨hq, (prod_le_prod_iff.mp hP.le).2⟩, fun K ⟨hK, hJK⟩ hKq ↦ ?_⟩, rfl⟩
      have hKprod : (Ideal.prod (⊤ : Ideal R) K).IsPrime :=
        @Ideal.isPrime_ideal_prod_top' R R' _ _ K hK
      have hle : Ideal.prod (⊤ : Ideal R) q ≤ Ideal.prod (⊤ : Ideal R) K :=
        hP.2 ⟨hKprod, Ideal.prod_mono le_top hJK⟩ (Ideal.prod_mono le_rfl hKq)
      exact (prod_le_prod_iff.mp hle).2
  · rcases hP with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · have hp_prime : p.IsPrime := hp.isPrime
      refine ⟨⟨@Ideal.isPrime_ideal_prod_top R R' _ _ p hp_prime,
        Ideal.prod_mono hp.le le_top⟩, fun Q ⟨hQ, hIJQ⟩ hQp ↦ ?_⟩
      rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨p', hp', rfl⟩ | ⟨q', _, rfl⟩
      · exact Ideal.prod_mono (hp.2 ⟨hp', (prod_le_prod_iff.mp hIJQ).1⟩
          (prod_le_prod_iff.mp hQp).1) le_rfl
      · exfalso
        exact hp_prime.ne_top (top_unique (prod_le_prod_iff.mp hQp).1)
    · have hq_prime : q.IsPrime := hq.isPrime
      refine ⟨⟨@Ideal.isPrime_ideal_prod_top' R R' _ _ q hq_prime,
        Ideal.prod_mono le_top hq.le⟩, fun Q ⟨hQ, hIJQ⟩ hQq ↦ ?_⟩
      rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨p', _, rfl⟩ | ⟨q', hq', rfl⟩
      · exfalso
        exact hq_prime.ne_top (top_unique (prod_le_prod_iff.mp hQq).2)
      · exact Ideal.prod_mono le_rfl (hq.2 ⟨hq', (prod_le_prod_iff.mp hIJQ).2⟩
          (prod_le_prod_iff.mp hQq).2)

/-- First symbolic powers commute with product ideals:
`firstSymbolicPower (Ideal.prod I J) = Ideal.prod (firstSymbolicPower I) (firstSymbolicPower J)`. -/
@[simp, grind =]
theorem firstSymbolicPower_prod {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (I : Ideal R) (J : Ideal R') :
    firstSymbolicPower (Ideal.prod I J) =
      Ideal.prod (firstSymbolicPower I) (firstSymbolicPower J) := by
  ext ⟨x, y⟩
  rw [mem_firstSymbolicPower_iff, Ideal.mem_prod, mem_firstSymbolicPower_iff,
    mem_firstSymbolicPower_iff]
  refine ⟨fun h ↦ ⟨fun p ↦ ?_, fun q ↦ ?_⟩, fun ⟨hx, hy⟩ P ↦ ?_⟩
  · have hp_mem : Ideal.prod p.1 (⊤ : Ideal R') ∈ (Ideal.prod I J).minimalPrimes := by
      rw [minimalPrimes_prod]
      exact Or.inl ⟨p.1, p.2, rfl⟩
    obtain ⟨⟨s, t⟩, hst, hsxy⟩ := h ⟨Ideal.prod p.1 ⊤, hp_mem⟩
    have hs : s ∉ p.1 := fun hsp ↦ hst ((Ideal.mem_prod p.1 ⊤).mpr ⟨hsp, Submodule.mem_top⟩)
    exact ⟨s, hs, ((Ideal.mem_prod I J).mp hsxy).1⟩
  · have hq_mem : Ideal.prod (⊤ : Ideal R) q.1 ∈ (Ideal.prod I J).minimalPrimes := by
      rw [minimalPrimes_prod]
      exact Or.inr ⟨q.1, q.2, rfl⟩
    obtain ⟨⟨s, t⟩, hst, hsxy⟩ := h ⟨Ideal.prod ⊤ q.1, hq_mem⟩
    have ht : t ∉ q.1 := fun htq ↦ hst ((Ideal.mem_prod ⊤ q.1).mpr ⟨Submodule.mem_top, htq⟩)
    exact ⟨t, ht, ((Ideal.mem_prod I J).mp hsxy).2⟩
  · let P' : Ideal (R × R') := P.1
    have hP : P' ∈ (Ideal.prod I J).minimalPrimes := P.2
    rw [minimalPrimes_prod] at hP
    rcases hP with ⟨p, hp, hp_eq⟩ | ⟨q, hq, hq_eq⟩
    · obtain ⟨s, hs, hsx⟩ := hx ⟨p, hp⟩
      refine ⟨(s, 0), fun hmem ↦ hs ?_, (Ideal.mem_prod I J).mpr ⟨hsx, ?_⟩⟩
      · change (s, (0 : R')) ∈ P' at hmem
        rw [← hp_eq] at hmem
        exact ((Ideal.mem_prod p ⊤).mp hmem).1
      · change 0 * y ∈ J
        rw [zero_mul]
        exact J.zero_mem
    · obtain ⟨t, ht, hty⟩ := hy ⟨q, hq⟩
      refine ⟨(0, t), fun hmem ↦ ht ?_, (Ideal.mem_prod I J).mpr ⟨?_, hty⟩⟩
      · change ((0 : R), t) ∈ P' at hmem
        rw [← hq_eq] at hmem
        exact ((Ideal.mem_prod ⊤ q).mp hmem).2
      · change 0 * x ∈ I
        rw [zero_mul]
        exact I.zero_mem

/-- Minimal-prime symbolic powers commute with product ideals:
`symbolicPower (Ideal.prod I J) n = Ideal.prod (symbolicPower I n) (symbolicPower J n)`. -/
@[simp, grind =]
theorem symbolicPower_prod {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (I : Ideal R) (J : Ideal R') (n : ℕ) :
    symbolicPower (Ideal.prod I J) n = Ideal.prod (symbolicPower I n) (symbolicPower J n) := by
  ext ⟨x, y⟩
  rw [mem_symbolicPower_iff, Ideal.mem_prod, mem_symbolicPower_iff, mem_symbolicPower_iff]
  refine ⟨fun h ↦ ⟨fun p ↦ ?_, fun q ↦ ?_⟩, fun ⟨hx, hy⟩ P ↦ ?_⟩
  · have hp_mem : Ideal.prod p.1 (⊤ : Ideal R') ∈ (Ideal.prod I J).minimalPrimes := by
      rw [minimalPrimes_prod]
      exact Or.inl ⟨p.1, p.2, rfl⟩
    obtain ⟨⟨s, t⟩, hst, hsxy⟩ := h ⟨Ideal.prod p.1 ⊤, hp_mem⟩
    have hsxy' := (Ideal.mem_prod (I ^ n) (J ^ n)).mp (prod_pow I J n ▸ hsxy)
    exact ⟨s, fun hsp ↦ hst ((Ideal.mem_prod p.1 ⊤).mpr ⟨hsp, Submodule.mem_top⟩), hsxy'.1⟩
  · have hq_mem : Ideal.prod (⊤ : Ideal R) q.1 ∈ (Ideal.prod I J).minimalPrimes := by
      rw [minimalPrimes_prod]
      exact Or.inr ⟨q.1, q.2, rfl⟩
    obtain ⟨⟨s, t⟩, hst, hsxy⟩ := h ⟨Ideal.prod ⊤ q.1, hq_mem⟩
    have hsxy' := (Ideal.mem_prod (I ^ n) (J ^ n)).mp (prod_pow I J n ▸ hsxy)
    exact ⟨t, fun htq ↦ hst ((Ideal.mem_prod ⊤ q.1).mpr ⟨Submodule.mem_top, htq⟩), hsxy'.2⟩
  · let P' : Ideal (R × R') := P.1
    have hP : P' ∈ (Ideal.prod I J).minimalPrimes := P.2
    rw [minimalPrimes_prod] at hP
    rcases hP with ⟨p, hp, hp_eq⟩ | ⟨q, hq, hq_eq⟩
    · obtain ⟨s, hs, hsx⟩ := hx ⟨p, hp⟩
      refine ⟨(s, 0), fun hmem ↦ hs ?_,
        prod_pow I J n ▸ (Ideal.mem_prod (I ^ n) (J ^ n)).mpr ⟨hsx, ?_⟩⟩
      · change (s, (0 : R')) ∈ P' at hmem
        rw [← hp_eq] at hmem
        exact ((Ideal.mem_prod p ⊤).mp hmem).1
      · change 0 * y ∈ J ^ n
        rw [zero_mul]
        exact (J ^ n).zero_mem
    · obtain ⟨t, ht, hty⟩ := hy ⟨q, hq⟩
      refine ⟨(0, t), fun hmem ↦ ht ?_,
        prod_pow I J n ▸ (Ideal.mem_prod (I ^ n) (J ^ n)).mpr ⟨?_, hty⟩⟩
      · change ((0 : R), t) ∈ P' at hmem
        rw [← hq_eq] at hmem
        exact ((Ideal.mem_prod ⊤ q).mp hmem).2
      · change 0 * x ∈ I ^ n
        rw [zero_mul]
        exact (I ^ n).zero_mem

/-- The symbolic filtration operator commutes with `prodFiltration`:
`symbolicFiltration (prodFiltration F G) =
prodFiltration (symbolicFiltration F) (symbolicFiltration G)`. -/
@[simp, grind =]
theorem symbolicFiltration_prodFiltration {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') :
    symbolicFiltration (prodFiltration F G) =
      prodFiltration (symbolicFiltration F) (symbolicFiltration G) := by
  funext i
  rcases i with _ | n
  · rw [symbolicFiltration_zero, prodFiltration_apply, symbolicFiltration_zero,
      symbolicFiltration_zero, Ideal.prod_top_top]
  · rw [symbolicFiltration_succ, prodFiltration_apply, prodFiltration_apply,
      symbolicFiltration_succ, symbolicFiltration_succ, firstSymbolicPower_prod]

/-- Ideal-level associated primes of a product ideal `Ideal.prod I J` over commutative semirings
decompose as `(p ↦ Ideal.prod p ⊤) '' I.associatedPrimes ∪ (q ↦ Ideal.prod ⊤ q) ''
J.associatedPrimes`. -/
theorem associatedPrimes_prod {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (I : Ideal R) (J : Ideal R') :
    (Ideal.prod I J).associatedPrimes =
      (fun p ↦ Ideal.prod p (⊤ : Ideal R')) '' I.associatedPrimes ∪
        (fun q ↦ Ideal.prod (⊤ : Ideal R) q) '' J.associatedPrimes := by
  ext P
  change (Ideal.prod I J).IsAssociatedPrime P ↔ _
  rw [Submodule.isAssociatedPrime_def]
  refine ⟨fun ⟨hP, ⟨x, y⟩, hcol⟩ ↦ ?_, fun hP ↦ ?_⟩
  · rw [prod_colon_singleton, radical_prod] at hcol
    have hP' : (Ideal.prod (I.colon {x}).radical (J.colon {y}).radical).IsPrime := hcol ▸ hP
    rcases Ideal.ideal_prod_prime_aux hP' with hx | hy
    · refine Or.inr ⟨(J.colon {y}).radical, ?_, (hx ▸ hcol).symm⟩
      change J.IsAssociatedPrime (J.colon {y}).radical
      exact Submodule.isAssociatedPrime_def.mpr
        ⟨Ideal.isPrime_of_isPrime_prod_top' (hx ▸ hP'), y, rfl⟩
    · refine Or.inl ⟨(I.colon {x}).radical, ?_, (hy ▸ hcol).symm⟩
      change I.IsAssociatedPrime (I.colon {x}).radical
      exact Submodule.isAssociatedPrime_def.mpr
        ⟨Ideal.isPrime_of_isPrime_prod_top (hy ▸ hP'), x, rfl⟩
  · rcases hP with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · change I.IsAssociatedPrime p at hp
      obtain ⟨hp_prime, x, hx⟩ := Submodule.isAssociatedPrime_def.mp hp
      have hzero : (J.colon {(0 : R')}).radical = ⊤ := by
        rw [Ideal.radical_eq_top]
        exact (Ideal.eq_top_iff_one _).mpr (Submodule.mem_colon_singleton.mpr (by simp))
      refine ⟨@Ideal.isPrime_ideal_prod_top R R' _ _ p hp_prime, (x, 0), ?_⟩
      rw [prod_colon_singleton, radical_prod, hx, hzero]
    · change J.IsAssociatedPrime q at hq
      obtain ⟨hq_prime, y, hy⟩ := Submodule.isAssociatedPrime_def.mp hq
      have hzero : (I.colon {(0 : R)}).radical = ⊤ := by
        rw [Ideal.radical_eq_top]
        exact (Ideal.eq_top_iff_one _).mpr (Submodule.mem_colon_singleton.mpr (by simp))
      refine ⟨@Ideal.isPrime_ideal_prod_top' R R' _ _ q hq_prime, (0, y), ?_⟩
      rw [prod_colon_singleton, radical_prod, hzero, hy]

/-- Quotient-module associated primes of `(R × R') ⧸ Ideal.prod I J` decompose as the union of
the embedded associated primes of `R ⧸ I` and `R' ⧸ J`. -/
theorem associatedPrimes_quotient_prod {R R' : Type*} [CommRing R] [CommRing R']
    (I : Ideal R) (J : Ideal R') :
    associatedPrimes (R × R') ((R × R') ⧸ Ideal.prod I J) =
      (fun p ↦ Ideal.prod p (⊤ : Ideal R')) '' associatedPrimes R (R ⧸ I) ∪
        (fun q ↦ Ideal.prod (⊤ : Ideal R) q) '' associatedPrimes R' (R' ⧸ J) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, ← Ideal.ideal_associatedPrimes_eq_quotient I,
    ← Ideal.ideal_associatedPrimes_eq_quotient J]
  exact associatedPrimes_prod I J

/-- A product family `prodFiltration F G` over commutative rings `R` and `R'` is persistent if and
only if both `F` and `G` are persistent. -/
theorem isPersistent_prodFiltration_iff {R R' : Type*} [CommRing R] [CommRing R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R') :
    IsPersistent (prodFiltration F G) ↔ IsPersistent F ∧ IsPersistent G := by
  rw [isPersistent_iff, isPersistent_iff, isPersistent_iff]
  refine ⟨fun h ↦ ⟨fun i p hp ↦ ?_, fun i q hq ↦ ?_⟩, fun ⟨hF, hG⟩ i P hP ↦ ?_⟩
  · have hmem : Ideal.prod p (⊤ : Ideal R') ∈
        associatedPrimes (R × R') ((R × R') ⧸ prodFiltration F G i) := by
      rw [prodFiltration_apply, associatedPrimes_quotient_prod]
      exact Or.inl ⟨p, hp, rfl⟩
    have hsucc := h i hmem
    rw [prodFiltration_apply, associatedPrimes_quotient_prod] at hsucc
    rcases hsucc with ⟨p', hp', heq⟩ | ⟨q', _, heq⟩
    · exact (Ideal.prod_inj.mp heq).1 ▸ hp'
    · exfalso
      exact hp.isPrime.ne_top (Ideal.prod_inj.mp heq).1.symm
  · have hmem : Ideal.prod (⊤ : Ideal R) q ∈
        associatedPrimes (R × R') ((R × R') ⧸ prodFiltration F G i) := by
      rw [prodFiltration_apply, associatedPrimes_quotient_prod]
      exact Or.inr ⟨q, hq, rfl⟩
    have hsucc := h i hmem
    rw [prodFiltration_apply, associatedPrimes_quotient_prod] at hsucc
    rcases hsucc with ⟨p', _, heq⟩ | ⟨q', hq', heq⟩
    · exfalso
      exact hq.isPrime.ne_top (Ideal.prod_inj.mp heq).2.symm
    · exact (Ideal.prod_inj.mp heq).2 ▸ hq'
  · rw [prodFiltration_apply, associatedPrimes_quotient_prod] at hP ⊢
    rcases hP with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨p, hF i hp, rfl⟩
    · exact Or.inr ⟨q, hG i hq, rfl⟩

/-- Homogeneous specialization of `isPersistent_prodFiltration_iff` to two families `F` and `G` on
the same commutative ring `R`. -/
theorem isPersistent_prodFiltration_same_iff {R : Type*} [CommRing R] (F G : ℕ → Ideal R) :
    IsPersistent (prodFiltration F G) ↔ IsPersistent F ∧ IsPersistent G :=
  isPersistent_prodFiltration_iff F G

/-- A family `H : ℕ → Ideal (R × R')` is persistent if and only if both coordinate projections
`fstFiltration H` and `sndFiltration H` are persistent. -/
theorem isPersistent_iff_fstFiltration_and_sndFiltration {R R' : Type*}
    [CommRing R] [CommRing R'] (H : ℕ → Ideal (R × R')) :
    IsPersistent H ↔
      IsPersistent (fstFiltration H) ∧ IsPersistent (sndFiltration H) := by
  conv_lhs => rw [← prodFiltration_fstFiltration_sndFiltration H]
  exact isPersistent_prodFiltration_iff _ _

/-- Product permanence for strong persistence of symbolic filtrations: over Noetherian commutative
rings `R` and `R'`, if `F` and `G` are strongly persistent multiplicative filtrations, then
`symbolicFiltration (prodFiltration F G)` is strongly persistent. -/
theorem isStronglyPersistent_symbolicFiltration_prodFiltration {R R' : Type*}
    [CommRing R] [CommRing R'] [IsNoetherianRing R] [IsNoetherianRing R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R')
    [Ideal.IsMulFiltration F] [Ideal.IsMulFiltration G]
    (hF : IsStronglyPersistent F) (hG : IsStronglyPersistent G) :
    IsStronglyPersistent (symbolicFiltration (prodFiltration F G)) := by
  rw [symbolicFiltration_prodFiltration, isStronglyPersistent_prodFiltration_iff]
  exact ⟨hF.symbolicFiltration, hG.symbolicFiltration⟩

/-- Product permanence for persistence of symbolic filtrations: over Noetherian commutative rings
`R` and `R'`, if `F` and `G` are strongly persistent multiplicative filtrations, then
`symbolicFiltration (prodFiltration F G)` is persistent. -/
theorem isPersistent_symbolicFiltration_prodFiltration {R R' : Type*}
    [CommRing R] [CommRing R'] [IsNoetherianRing R] [IsNoetherianRing R']
    (F : ℕ → Ideal R) (G : ℕ → Ideal R')
    [Ideal.IsMulFiltration F] [Ideal.IsMulFiltration G]
    (hF : IsStronglyPersistent F) (hG : IsStronglyPersistent G) :
    IsPersistent (symbolicFiltration (prodFiltration F G)) := by
  rw [symbolicFiltration_prodFiltration, isPersistent_prodFiltration_iff]
  exact ⟨hF.symbolicFiltration.isPersistent, hG.symbolicFiltration.isPersistent⟩

/-- Product permanence for symbolic powers: over Noetherian commutative rings `R` and `R'`, if
the ordinary-power filtrations of `I` and `J` are strongly persistent, then
`symbolicPower (Ideal.prod I J)` is strongly persistent and persistent. -/
theorem isStronglyPersistent_symbolicPower_prod {R R' : Type*}
    [CommRing R] [CommRing R'] [IsNoetherianRing R] [IsNoetherianRing R']
    (I : Ideal R) (J : Ideal R')
    (hI : IsStronglyPersistent (fun i : ℕ ↦ I ^ i))
    (hJ : IsStronglyPersistent (fun i : ℕ ↦ J ^ i)) :
    IsStronglyPersistent (symbolicPower (Ideal.prod I J)) ∧
      IsPersistent (symbolicPower (Ideal.prod I J)) := by
  have hsym : symbolicPower (Ideal.prod I J) =
      prodFiltration (symbolicPower I) (symbolicPower J) := by
    funext n
    exact symbolicPower_prod I J n
  rw [hsym, isStronglyPersistent_prodFiltration_iff, isPersistent_prodFiltration_iff]
  exact ⟨⟨hI.symbolicPower_of_pow, hJ.symbolicPower_of_pow⟩,
    ⟨hI.isPersistent_symbolicPower_of_pow, hJ.isPersistent_symbolicPower_of_pow⟩⟩

end ProductPersistence

/-! ### Joint intended-domain non-vacuity and sharpness witnesses -/

section NonVacuityWitnesses

private lemma idealOfVars_fin2_eq_span :
    MvPolynomial.idealOfVars (Fin 2) ℚ =
      Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by
  rw [MvPolynomial.idealOfVars]
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- In `ℚ[X, Y]` (`MvPolynomial (Fin 2) ℚ`), the monomial ideal `Ideal.embIdeal = (X^2, X Y)`
factors as `Ideal.compIso * Ideal.span {X 0, X 1} = (X) * (X, Y)`. -/
theorem embIdeal_eq_compIso_mul_origin :
    Ideal.embIdeal = Ideal.compIso * Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by
  rw [Ideal.embIdeal_def, Ideal.compIso_def, Ideal.span_mul_span]
  congr 1
  ext p
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨MvPolynomial.X 0, rfl, MvPolynomial.X 0, Or.inl rfl, (sq _).symm⟩
    · exact ⟨MvPolynomial.X 0, rfl, MvPolynomial.X 1, Or.inr rfl, rfl⟩
  · rintro ⟨a, rfl, b, rfl | rfl, rfl⟩
    · exact Or.inl (sq _).symm
    · exact Or.inr rfl

private lemma embIdeal_eq_compIso_mul_idealOfVars :
    Ideal.embIdeal = Ideal.compIso * MvPolynomial.idealOfVars (Fin 2) ℚ := by
  rw [embIdeal_eq_compIso_mul_origin, idealOfVars_fin2_eq_span]

private lemma mem_span_X0_pow_mul_iff {n : ℕ} {J : Ideal (MvPolynomial (Fin 2) ℚ)}
    {f : MvPolynomial (Fin 2) ℚ} :
    f ∈ Ideal.span {MvPolynomial.X (0 : Fin 2) ^ n} * J ↔
      ∃ g ∈ J, f = g * MvPolynomial.X (0 : Fin 2) ^ n := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg, hfg⟩ ↦ ?_⟩
  · refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      refine ⟨c * b, J.mul_mem_left c hb, ?_⟩
      ring
    · obtain ⟨g₁, hg₁, rfl⟩ := hu
      obtain ⟨g₂, hg₂, rfl⟩ := hv
      exact ⟨g₁ + g₂, J.add_mem hg₁ hg₂, (add_mul g₁ g₂ _).symm⟩
  · rw [hfg, Ideal.mul_comm]
    exact Ideal.mul_mem_mul hg (Ideal.mem_span_singleton_self _)

private lemma pow_dvd_mul_of_prime_not_dvd {A : Type*} [CommRing A] [IsDomain A]
    {p a b : A} (hp : Prime p) (hb : ¬ p ∣ b) (n : ℕ) (hdvd : p ^ n ∣ a * b) :
    p ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp only [pow_zero, one_dvd]
  | succ n ih =>
    have hpab : p ∣ a * b := dvd_trans ⟨p ^ n, pow_succ' p n⟩ hdvd
    have hpa : p ∣ a := (hp.dvd_or_dvd hpab).resolve_right hb
    obtain ⟨c, rfl⟩ := hpa
    have hdvd' : p * p ^ n ∣ p * (c * b) := by
      simpa only [pow_succ', mul_assoc] using hdvd
    have hcb : p ^ n ∣ c * b := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd'
    obtain ⟨d, hd⟩ := ih hcb
    refine ⟨d, ?_⟩
    rw [hd]
    ring

private lemma mem_idealOfVars_pow_of_mul_X_one {n : ℕ} {h : MvPolynomial (Fin 2) ℚ}
    (hh : h * MvPolynomial.X (1 : Fin 2) ∈ MvPolynomial.idealOfVars (Fin 2) ℚ ^ (n + 1)) :
    h ∈ MvPolynomial.idealOfVars (Fin 2) ℚ ^ n := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff] at hh ⊢
  intro d hd
  have hcoeff : (h * MvPolynomial.X (1 : Fin 2)).coeff (d + Finsupp.single 1 1) = h.coeff d :=
    MvPolynomial.coeff_mul_X d 1 h
  have hsupp : d + Finsupp.single (1 : Fin 2) 1 ∈ (h * MvPolynomial.X (1 : Fin 2)).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact MvPolynomial.mem_support_iff.mp hd
  have hdeg := hh _ hsupp
  have hdeg_add : (d + Finsupp.single (1 : Fin 2) 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  omega

/-- The ordinary-power filtration `n ↦ Ideal.embIdeal ^ n` of `(X^2, X Y)` in `ℚ[X, Y]` is
strongly persistent. -/
theorem isStronglyPersistent_pow_embIdeal :
    IsStronglyPersistent (fun n : ℕ ↦ Ideal.embIdeal ^ n) := by
  refine (isStronglyPersistent_pow_iff Ideal.embIdeal).mpr fun n _ ↦ ?_
  refine le_antisymm (fun f hf ↦ ?_)
    (Ideal.le_colon_set_iff.mpr (pow_succ Ideal.embIdeal n).symm.le)
  have hmul_xy : f * (MvPolynomial.X 0 * MvPolynomial.X 1) ∈ Ideal.embIdeal ^ (n + 1) :=
    Ideal.mem_colon_set_iff.mp hf _
      (Ideal.embIdeal_def ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [embIdeal_eq_compIso_mul_idealOfVars, mul_pow, Ideal.compIso_def,
    Ideal.span_singleton_pow] at hmul_xy ⊢
  obtain ⟨g, hg, hfg⟩ := mem_span_X0_pow_mul_iff.mp hmul_xy
  have hp : Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) := MvPolynomial.prime_X
  have hnotdvd :
      ¬ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ MvPolynomial.X 1 := by
    rw [MvPolynomial.X_dvd_X]
    decide
  have hdvd : MvPolynomial.X (0 : Fin 2) ^ (n + 1) ∣ f * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    refine ⟨g, ?_⟩
    rw [mul_assoc, hfg, mul_comm]
  obtain ⟨h, hh_eq⟩ := pow_dvd_mul_of_prime_not_dvd hp hnotdvd (n + 1) hdvd
  have hf_eq : f = h * MvPolynomial.X (0 : Fin 2) ^ n := by
    refine mul_right_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2) (R := ℚ)) ?_
    calc
      f * MvPolynomial.X 0 = MvPolynomial.X 0 ^ (n + 1) * h := hh_eq
      _ = (h * MvPolynomial.X 0 ^ n) * MvPolynomial.X 0 := by rw [pow_succ]; ring
  have hg_eq : h * MvPolynomial.X 1 = g := by
    refine mul_right_cancel₀
      (pow_ne_zero (n + 1) (MvPolynomial.X_ne_zero (0 : Fin 2) (R := ℚ))) ?_
    calc
      h * MvPolynomial.X 1 * MvPolynomial.X 0 ^ (n + 1)
        = (h * MvPolynomial.X 0 ^ n) * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          rw [pow_succ]; ring
      _ = f * (MvPolynomial.X 0 * MvPolynomial.X 1) := by rw [hf_eq]
      _ = g * MvPolynomial.X 0 ^ (n + 1) := hfg
  have hh_mem : h ∈ MvPolynomial.idealOfVars (Fin 2) ℚ ^ n :=
    mem_idealOfVars_pow_of_mul_X_one (hg_eq ▸ hg)
  exact mem_span_X0_pow_mul_iff.mpr ⟨h, hh_mem, hf_eq⟩

private lemma isPrimary_pow_compIso {n : ℕ} (hn : n ≠ 0) :
    (Ideal.compIso ^ n).IsPrimary := by
  have hprimeX0 : Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.prime_X
  have hne : Ideal.compIso ^ n ≠ ⊤ := by
    rw [Ideal.compIso_def, Ideal.span_singleton_pow, ne_eq, Ideal.span_singleton_eq_top]
    intro hunit
    exact hprimeX0.not_isUnit ((isUnit_pow_iff hn).mp hunit)
  refine Ideal.isPrimary_iff.mpr ⟨hne, fun {a b} hab ↦ ?_⟩
  rw [or_iff_not_imp_right]
  intro hb_rad
  have hcomp_rad : (Ideal.compIso ^ n).radical = Ideal.compIso := by
    have hcomp_prime : Ideal.compIso.IsPrime := by
      rw [Ideal.compIso_def, ← Set.image_singleton]
      exact MvPolynomial.span_X_image_isPrime {0}
    rw [Ideal.radical_pow _ hn, hcomp_prime.radical]
  rw [hcomp_rad, Ideal.compIso_def, Ideal.mem_span_singleton] at hb_rad
  rw [Ideal.compIso_def, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hab ⊢
  exact pow_dvd_mul_of_prime_not_dvd hprimeX0 hb_rad n hab

private lemma minimalPrimes_embIdeal_eq : Ideal.embIdeal.minimalPrimes = {Ideal.compIso} := by
  have hcomp_prime : Ideal.compIso.IsPrime := by
    rw [Ideal.compIso_def, ← Set.image_singleton]
    exact MvPolynomial.span_X_image_isPrime {0}
  have hemb_rad : Ideal.embIdeal.radical = Ideal.compIso := by
    rw [← radical_firstSymbolicPower Ideal.embIdeal, firstSymbolicPower_embIdeal_eq_compIso,
      hcomp_prime.radical]
  rw [← Ideal.radical_minimalPrimes, hemb_rad, Ideal.minimalPrimes_eq_subsingleton_self]

/-- For every `n : ℕ`, the `n`-th minimal-prime symbolic power of `Ideal.embIdeal = (X^2, X Y)` in
`ℚ[X, Y]` equals `(X) ^ n` (`Ideal.compIso ^ n`). -/
theorem symbolicPower_embIdeal_eq_pow_compIso (n : ℕ) :
    symbolicPower Ideal.embIdeal n = Ideal.compIso ^ n := by
  have hcomp_prime : Ideal.compIso.IsPrime := by
    rw [Ideal.compIso_def, ← Set.image_singleton]
    exact MvPolynomial.span_X_image_isPrime {0}
  rcases eq_or_ne n 0 with rfl | hn
  · rw [symbolicPower_zero, pow_zero, Ideal.one_eq_top]
  · refine le_antisymm ?_ ?_
    · have hcomp_mem : Ideal.compIso ∈ Ideal.embIdeal.minimalPrimes := by
        rw [minimalPrimes_embIdeal_eq, Set.mem_singleton_iff]
      calc
        symbolicPower Ideal.embIdeal n
          ≤ (Ideal.embIdeal ^ n).saturationBy Ideal.compIso.primeCompl := by
            rw [symbolicPower_def]
            exact iInf_le (fun p : Ideal.embIdeal.minimalPrimes ↦
              (Ideal.embIdeal ^ n).saturationBy p.1.primeCompl) ⟨Ideal.compIso, hcomp_mem⟩
        _ ≤ (Ideal.compIso ^ n).saturationBy Ideal.compIso.primeCompl :=
            Submodule.saturationBy_mono (Ideal.pow_right_mono
              (Ideal.embIdeal_eq_compIso_inf_compEmb₁.trans_le inf_le_left) n)
        _ = Ideal.compIso ^ n := by
            have hp : (Ideal.compIso ^ n).IsPPrimary Ideal.compIso :=
              ⟨isPrimary_pow_compIso hn, by rw [Ideal.radical_pow _ hn, hcomp_prime.radical]⟩
            exact Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp hp.isSaturatedBy_primeCompl
    · intro f hf
      rw [Ideal.compIso_def, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      rw [mem_symbolicPower_iff]
      intro p
      have hp_eq : p.1 = Ideal.compIso :=
        Set.mem_singleton_iff.mp (minimalPrimes_embIdeal_eq ▸ p.2)
      have hs_not : MvPolynomial.X (1 : Fin 2) ^ n ∉ p.1 := by
        rw [hp_eq, Ideal.compIso_def, Ideal.mem_span_singleton,
          MvPolynomial.prime_X.dvd_pow_iff_dvd hn, MvPolynomial.X_dvd_X]
        decide
      refine ⟨MvPolynomial.X 1 ^ n, hs_not, ?_⟩
      have heq : MvPolynomial.X (1 : Fin 2) ^ n * (MvPolynomial.X 0 ^ n * g) =
          g * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ n := by
        rw [mul_pow]
        ring
      rw [heq]
      exact Ideal.mul_mem_left _ g (Ideal.pow_mem_pow
        (Ideal.embIdeal_def ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) n)

/-- For every `n : ℕ`, the `n`-th level of `symbolicFiltration (fun k ↦ Ideal.embIdeal ^ k)` equals
`Ideal.compIso ^ n`. -/
theorem symbolicFiltration_pow_embIdeal_eq_pow_compIso (n : ℕ) :
    symbolicFiltration (fun k : ℕ ↦ Ideal.embIdeal ^ k) n = Ideal.compIso ^ n := by
  rw [symbolicFiltration_pow_apply, symbolicPower_embIdeal_eq_pow_compIso]

/-- For every positive exponent `n ≥ 1`, `Ideal.embIdeal ^ n < symbolicPower Ideal.embIdeal n`
strictly in `ℚ[X, Y]`. -/
theorem pow_embIdeal_lt_symbolicPower_embIdeal {n : ℕ} (hn : 1 ≤ n) :
    Ideal.embIdeal ^ n < symbolicPower Ideal.embIdeal n := by
  refine lt_of_le_not_ge (pow_le_symbolicPower Ideal.embIdeal n) fun hle ↦ ?_
  have hx_mem : MvPolynomial.X (0 : Fin 2) ^ n ∈ Ideal.embIdeal ^ n := by
    refine hle ?_
    rw [symbolicPower_embIdeal_eq_pow_compIso, Ideal.compIso_def, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have hemb_le : Ideal.embIdeal ≤ MvPolynomial.idealOfVars (Fin 2) ℚ ^ 2 := by
    rw [embIdeal_eq_compIso_mul_idealOfVars, pow_two]
    exact Ideal.mul_mono_left (Ideal.compIso_def ▸ (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.subset_span (Set.mem_range_self 0)))
  have hpow_le : Ideal.embIdeal ^ n ≤ MvPolynomial.idealOfVars (Fin 2) ℚ ^ (2 * n) := by
    calc
      Ideal.embIdeal ^ n ≤ (MvPolynomial.idealOfVars (Fin 2) ℚ ^ 2) ^ n :=
        Ideal.pow_right_mono hemb_le n
      _ = MvPolynomial.idealOfVars (Fin 2) ℚ ^ (2 * n) := (pow_mul _ 2 n).symm
  have hx_vars : MvPolynomial.X (0 : Fin 2) ^ n ∈ MvPolynomial.idealOfVars (Fin 2) ℚ ^ (2 * n) :=
    hpow_le hx_mem
  have hx_supp : Finsupp.single (0 : Fin 2) n ∈
      (MvPolynomial.X (0 : Fin 2) ^ n : MvPolynomial (Fin 2) ℚ).support := by
    rw [MvPolynomial.support_X_pow]
    exact Finset.mem_singleton_self _
  have hdeg := (MvPolynomial.mem_pow_idealOfVars_iff (2 * n) _).mp hx_vars _ hx_supp
  rw [Finsupp.degree_single] at hdeg
  omega

/-- Joint non-vacuity and separation witness on `ℚ[X, Y]`: the filtration
`F n = Ideal.embIdeal ^ n` is proper, multiplicative, strongly persistent, and persistent over a
Noetherian non-PID infinite-dimensional polynomial ring; its symbolic filtration is also strongly
persistent and persistent, while `Ideal.embIdeal` carries an embedded primary component so that
`F n < symbolicFiltration F n` strictly for every `n ≥ 1`. -/
theorem joint_witness_embIdeal_mvPolynomial :
    let F : ℕ → Ideal (MvPolynomial (Fin 2) ℚ) := fun n ↦ Ideal.embIdeal ^ n
    Ideal.IsMulFiltration F ∧
      Ideal.IsProperFiltration F ∧
      Ideal.embIdeal ≠ ⊥ ∧
      IsStronglyPersistent F ∧
      IsStronglyPersistent (symbolicFiltration F) ∧
      IsPersistent F ∧
      IsPersistent (symbolicFiltration F) ∧
      Ideal.embIdeal.IsEmbeddedComponent Ideal.compEmb₁ ∧
      ∀ n ≥ 1, F n < symbolicFiltration F n := by
  intro F
  have hne_top : F 1 ≠ ⊤ := by
    simpa only [F, pow_one] using embIdeal_lt_firstSymbolicPower_lt_top.1.trans
      embIdeal_lt_firstSymbolicPower_lt_top.2 |>.ne
  have hne_bot : Ideal.embIdeal ≠ ⊥ := fun hbot ↦ by
    have hmem : MvPolynomial.X (0 : Fin 2) ^ 2 ∈ Ideal.embIdeal :=
      Ideal.embIdeal_def ▸ Ideal.subset_span (Set.mem_insert _ _)
    rw [hbot, Submodule.mem_bot] at hmem
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2) (R := ℚ)) hmem
  have hsp : IsStronglyPersistent F := isStronglyPersistent_pow_embIdeal
  refine ⟨inferInstance, (Ideal.isProperFiltration_iff F).mpr hne_top, hne_bot, hsp,
    hsp.symbolicFiltration, hsp.isPersistent, hsp.symbolicFiltration.isPersistent,
    Ideal.isEmbeddedComponent_embIdeal_compEmb₁, fun n hn ↦ ?_⟩
  rw [symbolicFiltration_pow_apply]
  exact pow_embIdeal_lt_symbolicPower_embIdeal hn

/-- Joint intended-domain witness on `ℚ[X, Y] × ℤ` linking Sections 2, 3, and 4: the product
filtration `H = prodFiltration (fun n ↦ Ideal.embIdeal ^ n) (fun n ↦ (Ideal.span {(2 : ℤ)}) ^ n)`
is proper, multiplicative, splits cleanly into its two coordinate filtrations, is both strongly
persistent and persistent along with `symbolicFiltration H`, and strictly separates `H n` from
`symbolicFiltration H n` at every positive degree `n ≥ 1`. -/
theorem joint_witness_prodFiltration_mvPolynomial_int :
    let F : ℕ → Ideal (MvPolynomial (Fin 2) ℚ) := fun n ↦ Ideal.embIdeal ^ n
    let G : ℕ → Ideal ℤ := fun n ↦ (Ideal.span {(2 : ℤ)}) ^ n
    let H : ℕ → Ideal (MvPolynomial (Fin 2) ℚ × ℤ) := prodFiltration F G
    Ideal.IsMulFiltration H ∧
      Ideal.IsProperFiltration H ∧
      fstFiltration H = F ∧
      sndFiltration H = G ∧
      IsStronglyPersistent H ∧
      IsStronglyPersistent (symbolicFiltration H) ∧
      IsPersistent H ∧
      IsPersistent (symbolicFiltration H) ∧
      ∀ n ≥ 1, H n < symbolicFiltration H n := by
  intro F G H
  have hF_prop : Ideal.IsProperFiltration F := (joint_witness_embIdeal_mvPolynomial).2.1
  have hH_prop : Ideal.IsProperFiltration H :=
    (isProperFiltration_prodFiltration_iff F G).mpr (Or.inl hF_prop)
  have hF_sp : IsStronglyPersistent F := isStronglyPersistent_pow_embIdeal
  have hG_sp : IsStronglyPersistent G := isStronglyPersistent_pow_span_two_int.1
  have hH_sp : IsStronglyPersistent H :=
    (isStronglyPersistent_prodFiltration_iff F G).mpr ⟨hF_sp, hG_sp⟩
  have hH_sym_sp : IsStronglyPersistent (symbolicFiltration H) :=
    isStronglyPersistent_symbolicFiltration_prodFiltration F G hF_sp hG_sp
  have hH_p : IsPersistent H :=
    (isPersistent_prodFiltration_iff F G).mpr
      ⟨hF_sp.isPersistent, isStronglyPersistent_pow_span_two_int.2.1⟩
  have hH_sym_p : IsPersistent (symbolicFiltration H) :=
    isPersistent_symbolicFiltration_prodFiltration F G hF_sp hG_sp
  refine ⟨inferInstance, hH_prop, fstFiltration_prodFiltration F G,
    sndFiltration_prodFiltration F G, hH_sp, hH_sym_sp, hH_p, hH_sym_p, fun n hn ↦ ?_⟩
  rw [lt_iff_le_not_ge]
  refine ⟨le_symbolicFiltration H n, fun hle ↦ ?_⟩
  have hle' : Ideal.prod (symbolicFiltration F n) (symbolicFiltration G n) ≤
      Ideal.prod (F n) (G n) := by
    simpa only [H, symbolicFiltration_prodFiltration, prodFiltration_apply] using hle
  have hF_le : symbolicFiltration F n ≤ F n := (prod_le_prod_iff.mp hle').1
  exact ((joint_witness_embIdeal_mvPolynomial).2.2.2.2.2.2.2.2 n hn).not_ge hF_le

/-- Homogeneous `R × R` witness on `ℚ[X, Y] × ℚ[X, Y]` inhabiting the direct-sum strong
persistence equivalence for `prodFiltration F F` with `F n = Ideal.embIdeal ^ n`. -/
theorem joint_witness_prodFiltration_same_mvPolynomial :
    let F : ℕ → Ideal (MvPolynomial (Fin 2) ℚ) := fun n ↦ Ideal.embIdeal ^ n
    IsStronglyPersistent (prodFiltration F F) ∧
      IsStronglyPersistent (symbolicFiltration (prodFiltration F F)) ∧
      IsPersistent (prodFiltration F F) ∧
      ∀ n ≥ 1, prodFiltration F F n < symbolicFiltration (prodFiltration F F) n := by
  intro F
  have hF_sp : IsStronglyPersistent F := isStronglyPersistent_pow_embIdeal
  refine ⟨(isStronglyPersistent_prodFiltration_same_iff F F).mpr ⟨hF_sp, hF_sp⟩,
    isStronglyPersistent_symbolicFiltration_prodFiltration F F hF_sp hF_sp,
    (isPersistent_prodFiltration_same_iff F F).mpr ⟨hF_sp.isPersistent, hF_sp.isPersistent⟩,
    fun n hn ↦ ?_⟩
  refine lt_of_le_not_ge (le_symbolicFiltration _ n) fun hle ↦ ?_
  have hle' : Ideal.prod (symbolicFiltration F n) (symbolicFiltration F n) ≤
      Ideal.prod (F n) (F n) := by
    simpa only [symbolicFiltration_prodFiltration, prodFiltration_apply] using hle
  exact ((joint_witness_embIdeal_mvPolynomial).2.2.2.2.2.2.2.2 n hn).not_ge
    (prod_le_prod_iff.mp hle').1

/-- Sharpness witness on `ℚ[X, Y] × ℤ`: the product filtration
`prodFiltration (fun n ↦ Ideal.embIdeal ^ n) shiftedTwoFiltrationInt` is multiplicative and
persistent, yet fails to be strongly persistent because its second factor fails strong
persistence. -/
theorem isPersistent_not_isStronglyPersistent_prodFiltration_witness :
    let F : ℕ → Ideal (MvPolynomial (Fin 2) ℚ) := fun n ↦ Ideal.embIdeal ^ n
    let H : ℕ → Ideal (MvPolynomial (Fin 2) ℚ × ℤ) :=
      prodFiltration F shiftedTwoFiltrationInt
    Ideal.IsMulFiltration H ∧ IsPersistent H ∧ ¬ IsStronglyPersistent H := by
  intro F H
  have hF_p : IsPersistent F := isStronglyPersistent_pow_embIdeal.isPersistent
  have hG_p : IsPersistent shiftedTwoFiltrationInt :=
    isPersistent_not_isStronglyPersistent_shiftedTwoFiltrationInt.1
  have hG_nsp : ¬ IsStronglyPersistent shiftedTwoFiltrationInt :=
    isPersistent_not_isStronglyPersistent_shiftedTwoFiltrationInt.2
  refine ⟨inferInstance, (isPersistent_prodFiltration_iff F shiftedTwoFiltrationInt).mpr
    ⟨hF_p, hG_p⟩, fun hsp ↦ ?_⟩
  exact hG_nsp ((isStronglyPersistent_prodFiltration_iff F shiftedTwoFiltrationInt).mp hsp).2

end NonVacuityWitnesses

end Papers.arxiv_2601_13794

end
