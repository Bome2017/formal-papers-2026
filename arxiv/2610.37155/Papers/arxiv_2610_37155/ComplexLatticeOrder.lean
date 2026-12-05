module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengmao He, "The existence of the
   compatible lattice order on the complex field $\mathbb{C}$", arXiv:2610.37155,
   https://arxiv.org/abs/2610.37155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2610_37155.ConeBasis
public import Papers.arxiv_2610_37155.CountableLatticeOrder
public import Papers.arxiv_2610_37155.ValuationDegree
public import TauCeti.FieldTheory.IsAlgClosed.Automorphism
public import TauCeti.Order.Filter.Germ

import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Tactic

/-!
# Compatible Lattice Orders on the Complex Field via Ultrapowers

This module formalizes Sections 7, 8, 9, and 1 of Zhengmao He, *The existence of the compatible
lattice order on the complex field $\mathbb{C}$* (`arXiv:2610.37155`), completing the construction
of compatible lattice orders on $\mathbb{C}$.

For a fixed real number $t > 1$ transcendental over $\mathbb{Q}$, let $K \subseteq \mathbb{C}$ be
the countable algebraically closed subfield `algSubfield t` equipped with its coordinate lattice
order `partialOrderK t ht` and `latticeK t ht`. Passing to the ultrapower
$E = K^{\mathbb{N}} / \mathcal{U}$ modulo a nonprincipal ultrafilter $\mathcal{U}$ on $\mathbb{N}$
produces an algebraically closed field of characteristic zero and cardinality $\mathfrak{c} =
2^{\aleph_0}$ carrying a compatible lattice order into which $K$ embeds diagonally preserving all
field operations, order comparisons, joins, and meets. Matching transcendence bases over $K$ yields
a ring isomorphism $\Phi : E \simeq+* \mathbb{C}$ fixing $K$ pointwise, along which the lattice
order transports to $\mathbb{C}$.

## Main declarations

* `nonprincipalUltrafilterNat`, `exists_nonprincipal_ultrafilter_nat`: a nonprincipal ultrafilter on
  $\mathbb{N}$ extending the cofinite filter.
* `ultrapowerField`, `diagEmb`, `diagEmb_injective`: the ultrapower $K^{\mathbb{N}} / \mathcal{U}$
  as an algebraically closed field of characteristic zero, together with the diagonal embedding.
* `partialOrderE`, `latticeE`, `isOrderedRingE`, `le_E_iff_eventually`, `sup_E_coe`, `inf_E_coe`,
  `diagEmb_le_iff`, `diagEmb_sup`, `diagEmb_inf`: the coordinatewise compatible lattice order on
  `ultrapowerField (algSubfield t) U` and order/lattice preservation of `diagEmb`.
* `cardinalMk_ultrapowerField`: proof that $|K^{\mathbb{N}} / \mathcal{U}| = 2^{\aleph_0}$ for any
  countable field $K$ of characteristic zero and nonprincipal ultrafilter $\mathcal{U}$.
* `trdeg_eq_cardinalMk_of_countable_of_uncountable`, `exists_ringHom_comp_eq_of_isAlgebraic`,
  `exists_ringEquiv_ultrapowerK_complex`: transcendence degree equality for uncountable extensions
  of countable fields, extension of embeddings from algebraic subfields into algebraically closed
  fields, and construction of $\Phi : E \simeq+* \mathbb{C}$ fixing $K$.
* `transportedPartialOrder`, `transportedLattice`, `transportedIsOrderedRing`,
  `exists_compatible_lattice_order_complex_extending_K`, `not_real_order_extension`,
  `exists_compatible_lattice_order_complex`: transport of the compatible lattice order to
  $\mathbb{C}$, verification of $0 < 1$, $0 \sqcup i = t$, $1 \sqcap t = 0$, restriction to $K$ and
  $\mathbb{Q}$, and failure to extend the standard real order.
* `transported_le_iff_ultrafilter_coord`, `transported_sup_eq_ultrafilter_coord`,
  `transported_inf_eq_ultrafilter_coord`, `ultrafilter_coord_le_congr`,
  `ultrafilter_coord_sup_congr`, `ultrafilter_coord_inf_congr`: explicit ultrafilter and rational
  basis coordinate formulas for order, join, and meet on $\mathbb{C}$ and representative
  independence.
* `IsCompatibleComplexOrder`, `continuum_le_cardinalMk_compatibleComplexOrders`: proof that
  $\mathbb{C}$ admits at least $2^{\aleph_0}$ distinct compatible lattice orders extending the
  usual order on $\mathbb{Q}$.

## Source correspondence

* `ordered_filed.tex`:
  - Section 7: Lemma 7.1 (`exists_nonprincipal_ultrafilter_nat`), Proposition 7.2
    (`instFieldUltrapower`, `instCharZeroUltrapower`, `instIsAlgClosedUltrapower`, `diagEmb`,
    `diagEmb_injective`), Proposition 7.3 (`partialOrderE`, `latticeE`, `isOrderedRingE`,
    `le_E_iff_eventually`, `sup_E_coe`, `inf_E_coe`, `diagEmb_le_iff`, `diagEmb_sup`,
    `diagEmb_inf`), Proposition 7.4 (`cardinalMk_ultrapowerField`).
  - Section 8: Lemma 8.1 (`trdeg_eq_cardinalMk_of_countable_of_uncountable`), Lemma 8.2
    (`exists_ringHom_comp_eq_of_isAlgebraic`), Proposition 8.3
    (`exists_ringEquiv_ultrapowerK_complex`).
  - Section 9: Theorem 9.1 (`exists_compatible_lattice_order_complex_extending_K`,
    `not_real_order_extension`), Proposition 9.2 (`transported_le_iff_ultrafilter_coord`,
    `transported_sup_eq_ultrafilter_coord`, `transported_inf_eq_ultrafilter_coord`,
    `ultrafilter_coord_le_congr`, `ultrafilter_coord_sup_congr`, `ultrafilter_coord_inf_congr`).
  - Section 1: Theorem 1.1 (`exists_compatible_lattice_order_complex`) and continuum cardinality
    lower bound (`IsCompatibleComplexOrder`, `continuum_le_cardinalMk_compatibleComplexOrders`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37155

section Ultrapower

/-- The canonical nonprincipal ultrafilter on `ℕ` extending the cofinite filter. -/
noncomputable def nonprincipalUltrafilterNat : Ultrafilter ℕ :=
  Filter.hyperfilter ℕ

/-- Definitional unfolding of `nonprincipalUltrafilterNat`. -/
theorem nonprincipalUltrafilterNat_def :
    nonprincipalUltrafilterNat = Filter.hyperfilter ℕ :=
  rfl

/-- Every cofinite subset of `ℕ` belongs to `nonprincipalUltrafilterNat`. -/
theorem mem_nonprincipalUltrafilterNat_of_finite_compl {s : Set ℕ} (hs : sᶜ.Finite) :
    s ∈ nonprincipalUltrafilterNat :=
  Filter.mem_hyperfilter_of_finite_compl hs

/-- No finite subset of `ℕ` belongs to `nonprincipalUltrafilterNat`. -/
theorem notMem_nonprincipalUltrafilterNat_of_finite {s : Set ℕ} (hs : s.Finite) :
    s ∉ nonprincipalUltrafilterNat :=
  Filter.notMem_hyperfilter_of_finite hs

/-- Existence of a nonprincipal ultrafilter on `ℕ` containing every cofinite subset and no finite
subset. -/
theorem exists_nonprincipal_ultrafilter_nat :
    ∃ U : Ultrafilter ℕ,
      (∀ s : Set ℕ, sᶜ.Finite → s ∈ U) ∧ (∀ s : Set ℕ, s.Finite → s ∉ U) :=
  ⟨nonprincipalUltrafilterNat,
    fun _ hs ↦ mem_nonprincipalUltrafilterNat_of_finite_compl hs,
    fun _ hs ↦ notMem_nonprincipalUltrafilterNat_of_finite hs⟩

/-- The ultrapower `K ^ ℕ / U` of a type `K` along an ultrafilter `U` on `ℕ`, realized as the
type of germs `Filter.Germ (U : Filter ℕ) K`. -/
def ultrapowerField (K : Type*) (U : Ultrafilter ℕ) : Type _ :=
  Filter.Germ (U : Filter ℕ) K

/-- Definitional unfolding of `ultrapowerField`. -/
theorem ultrapowerField_def (K : Type*) (U : Ultrafilter ℕ) :
    ultrapowerField K U = Filter.Germ (U : Filter ℕ) K :=
  rfl

/-- Equivalence class `[(x_n)]` in `ultrapowerField K U` of a sequence `x : ℕ → K`. -/
def ofSeq {K : Type*} (U : Ultrafilter ℕ) (x : ℕ → K) : ultrapowerField K U :=
  (x : Filter.Germ (U : Filter ℕ) K)

/-- Choice of representative sequence for an element of `ultrapowerField K U`. -/
noncomputable def repSeq {K : Type*} {U : Ultrafilter ℕ} (x : ultrapowerField K U) : ℕ → K :=
  Quotient.out x

@[simp]
theorem ofSeq_repSeq {K : Type*} {U : Ultrafilter ℕ} (x : ultrapowerField K U) :
    ofSeq U (repSeq x) = x :=
  Quotient.out_eq x

@[elab_as_elim]
private theorem ultrapowerInductionOn {K : Type*} {U : Ultrafilter ℕ} (x : ultrapowerField K U)
    {p : ultrapowerField K U → Prop} (h : ∀ f : ℕ → K, p (ofSeq U f)) : p x :=
  Filter.Germ.inductionOn x h

@[elab_as_elim]
private theorem ultrapowerInductionOn₂ {K₁ K₂ : Type*} {U : Ultrafilter ℕ}
    (x : ultrapowerField K₁ U) (y : ultrapowerField K₂ U)
    {p : ultrapowerField K₁ U → ultrapowerField K₂ U → Prop}
    (h : ∀ (f : ℕ → K₁) (g : ℕ → K₂), p (ofSeq U f) (ofSeq U g)) : p x y :=
  Filter.Germ.inductionOn₂ x y h

@[elab_as_elim]
private theorem ultrapowerInductionOn₃ {K₁ K₂ K₃ : Type*} {U : Ultrafilter ℕ}
    (x : ultrapowerField K₁ U) (y : ultrapowerField K₂ U) (z : ultrapowerField K₃ U)
    {p : ultrapowerField K₁ U → ultrapowerField K₂ U → ultrapowerField K₃ U → Prop}
    (h : ∀ (f : ℕ → K₁) (g : ℕ → K₂) (k : ℕ → K₃), p (ofSeq U f) (ofSeq U g) (ofSeq U k)) :
    p x y z :=
  Filter.Germ.inductionOn₃ x y z h

@[simp]
theorem ofSeq_eq_ofSeq {K : Type*} (U : Ultrafilter ℕ) (f g : ℕ → K) :
    ofSeq U f = ofSeq U g ↔ {n : ℕ | f n = g n} ∈ U :=
  Filter.Germ.coe_eq

/-- Commutative ring structure on the ultrapower `ultrapowerField K U`. -/
instance instCommRingUltrapower (K : Type*) [CommRing K] (U : Ultrafilter ℕ) :
    CommRing (ultrapowerField K U) :=
  Filter.Germ.instCommRing

@[simp]
theorem ofSeq_zero (K : Type*) [CommRing K] (U : Ultrafilter ℕ) :
    ofSeq U (fun _ ↦ (0 : K)) = 0 :=
  rfl

@[simp]
theorem ofSeq_one (K : Type*) [CommRing K] (U : Ultrafilter ℕ) :
    ofSeq U (fun _ ↦ (1 : K)) = 1 :=
  rfl

@[simp]
theorem ofSeq_add (K : Type*) [CommRing K] (U : Ultrafilter ℕ) (f g : ℕ → K) :
    ofSeq U (fun n ↦ f n + g n) = ofSeq U f + ofSeq U g :=
  rfl

@[simp]
theorem ofSeq_neg (K : Type*) [CommRing K] (U : Ultrafilter ℕ) (f : ℕ → K) :
    ofSeq U (fun n ↦ -f n) = -ofSeq U f :=
  rfl

@[simp]
theorem ofSeq_sub (K : Type*) [CommRing K] (U : Ultrafilter ℕ) (f g : ℕ → K) :
    ofSeq U (fun n ↦ f n - g n) = ofSeq U f - ofSeq U g :=
  rfl

@[simp]
theorem ofSeq_mul (K : Type*) [CommRing K] (U : Ultrafilter ℕ) (f g : ℕ → K) :
    ofSeq U (fun n ↦ f n * g n) = ofSeq U f * ofSeq U g :=
  rfl

@[simp]
theorem ofSeq_pow (K : Type*) [CommRing K] (U : Ultrafilter ℕ) (f : ℕ → K) (k : ℕ) :
    ofSeq U (fun n ↦ f n ^ k) = ofSeq U f ^ k :=
  rfl

@[simp]
theorem ofSeq_natCast (K : Type*) [CommRing K] (U : Ultrafilter ℕ) (m : ℕ) :
    ofSeq U (fun _ ↦ (m : K)) = (m : ultrapowerField K U) :=
  rfl

theorem ofSeq_finset_sum {ι K : Type*} [CommRing K] (U : Ultrafilter ℕ)
    (s : Finset ι) (f : ι → ℕ → K) :
    ofSeq U (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, ofSeq U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ← ih]
    rfl

/-- Diagonal ring homomorphism `j : K →+* ultrapowerField K U` sending `a` to the germ of the
constant sequence `fun _ ↦ a`. -/
def diagEmb (K : Type*) [CommRing K] (U : Ultrafilter ℕ) : K →+* ultrapowerField K U where
  toFun a := ofSeq U (fun _ ↦ a)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem diagEmb_apply (K : Type*) [CommRing K] (U : Ultrafilter ℕ) (a : K) :
    diagEmb K U a = ofSeq U (fun _ ↦ a) :=
  rfl

/-- Field structure on the ultrapower `ultrapowerField K U` when `K` is a field and `U` is an
ultrafilter on `ℕ`. -/
noncomputable instance instFieldUltrapower (K : Type*) [Field K] (U : Ultrafilter ℕ) :
    Field (ultrapowerField K U) :=
  { instCommRingUltrapower K U with
    inv := Filter.Germ.instInv.inv
    div := Filter.Germ.instDiv.div
    zpow := Filter.Germ.instDivInvMonoid.zpow
    zpow_zero' := Filter.Germ.instDivInvMonoid.zpow_zero'
    zpow_succ' := Filter.Germ.instDivInvMonoid.zpow_succ'
    zpow_neg' := Filter.Germ.instDivInvMonoid.zpow_neg'
    div_eq_mul_inv := Filter.Germ.instDivInvMonoid.div_eq_mul_inv
    exists_pair_ne := Filter.Germ.instNontrivial.exists_pair_ne
    mul_inv_cancel := fun a ha ↦ by
      induction a using ultrapowerInductionOn with | _ x =>
      have hne0 : ofSeq U x ≠ ofSeq U (fun _ ↦ (0 : K)) := ha
      simp only [ne_eq, ofSeq_eq_ofSeq] at hne0
      have hne : {n : ℕ | x n ≠ 0} ∈ U :=
        Ultrafilter.compl_mem_iff_notMem.mpr hne0
      change ofSeq U (fun n ↦ x n * (x n)⁻¹) = ofSeq U (fun _ ↦ (1 : K))
      rw [ofSeq_eq_ofSeq]
      exact U.sets_of_superset hne fun n hn ↦ mul_inv_cancel₀ hn
    inv_zero := by
      change ofSeq U (fun _ ↦ (0 : K)⁻¹) = ofSeq U (fun _ ↦ (0 : K))
      simp only [inv_zero]
    ratCast := fun q ↦ diagEmb K U (q : K)
    ratCast_def := fun q ↦ by
      change diagEmb K U (q : K) =
        ofSeq U (fun _ ↦ ((q.num : ℤ) : K) / ((q.den : ℕ) : K))
      rw [Rat.cast_def]
      rfl
    qsmul := fun q x ↦ diagEmb K U (q : K) * x
    qsmul_def := fun _ _ ↦ rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ ↦ rfl }

/-- Injectivity of the diagonal ring homomorphism `diagEmb K U`. -/
theorem diagEmb_injective (K : Type*) [Field K] (U : Ultrafilter ℕ) :
    Function.Injective (diagEmb K U) :=
  (diagEmb K U).injective

/-- Algebra structure on `ultrapowerField K U` over `K` induced by `diagEmb K U`. -/
noncomputable instance (priority := 50) instAlgebraUltrapower (K : Type*) [Field K]
    (U : Ultrafilter ℕ) : Algebra K (ultrapowerField K U) :=
  (diagEmb K U).toAlgebra

theorem algebraMap_ultrapower_eq (K : Type*) [Field K] (U : Ultrafilter ℕ) :
    algebraMap K (ultrapowerField K U) = diagEmb K U :=
  rfl

/-- Characteristic zero of `ultrapowerField K U` when `K` has characteristic zero. -/
instance instCharZeroUltrapower (K : Type*) [Field K] [CharZero K] (U : Ultrafilter ℕ) :
    CharZero (ultrapowerField K U) :=
  ⟨fun m n hmn ↦ by
    change ofSeq U (fun _ ↦ (m : K)) = ofSeq U (fun _ ↦ (n : K)) at hmn
    rw [ofSeq_eq_ofSeq] at hmn
    obtain ⟨_, hk⟩ := U.nonempty_of_mem hmn
    exact Nat.cast_injective hk⟩

/-- Algebraic closure of `ultrapowerField K U` when `K` is algebraically closed. -/
instance instIsAlgClosedUltrapower (K : Type*) [Field K] [IsAlgClosed K] (U : Ultrafilter ℕ) :
    IsAlgClosed (ultrapowerField K U) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun p hp_monic hp_irr ↦ ?_
  set d : ℕ := p.natDegree
  have hd_pos : 0 < d := hp_irr.natDegree_pos
  let c : ℕ → ℕ → K := fun k n ↦ repSeq (p.coeff k) n
  let pn : ℕ → Polynomial K := fun n ↦
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k n) * Polynomial.X ^ k
  have hlead : {n : ℕ | c d n = 1} ∈ U := by
    have hcoeff : ofSeq U (c d) = ofSeq U (fun _ ↦ (1 : K)) := by
      simpa [c, d] using hp_monic.leadingCoeff
    exact (ofSeq_eq_ofSeq U (c d) _).mp hcoeff
  have hdeg : ∀ n, c d n = 1 → (pn n).degree ≠ 0 := fun n hn ↦ by
    have hdeg_eq : (pn n).natDegree = d := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
        have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (Polynomial.natDegree_C_mul_X_pow_le (c k n) k).trans hk'
      · have hcoeff_d : (pn n).coeff d = c d n := by
          change (Polynomial.lcoeff K d)
            (∑ k ∈ Finset.range (d + 1), Polynomial.C (c k n) * Polynomial.X ^ k) = c d n
          rw [map_sum]
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single d]
          · simp
          · intro k _ hkd
            exact ite_eq_right (fun h ↦ hkd h.symm)
          · intro hd_not
            exact False.elim (hd_not (Finset.self_mem_range_succ d))
        rw [hcoeff_d, hn]
        exact one_ne_zero
    exact Polynomial.degree_ne_of_natDegree_ne (hdeg_eq ▸ hd_pos.ne')
  let r : ℕ → K := fun n ↦
    if h : (pn n).degree ≠ 0 then Classical.choose (IsAlgClosed.exists_root (pn n) h) else 0
  refine ⟨ofSeq U r, ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have hsum : (∑ k ∈ Finset.range (d + 1), p.coeff k * ofSeq U r ^ k) =
      ofSeq U (fun n ↦ (pn n).eval (r n)) := by
    have hterm : ∀ k ∈ Finset.range (d + 1),
        p.coeff k * ofSeq U r ^ k = ofSeq U (fun n ↦ c k n * r n ^ k) := by
      intro k _
      have hck : p.coeff k = ofSeq U (c k) := (ofSeq_repSeq (p.coeff k)).symm
      rw [hck, ← ofSeq_pow, ← ofSeq_mul]
    rw [Finset.sum_congr rfl hterm, ← ofSeq_finset_sum]
    refine congrArg (ofSeq U) (funext fun n ↦ ?_)
    change (∑ k ∈ Finset.range (d + 1), c k n * r n ^ k) =
      (Polynomial.evalRingHom (r n))
        (∑ k ∈ Finset.range (d + 1), Polynomial.C (c k n) * Polynomial.X ^ k)
    rw [map_sum]
    simp
  rw [hsum, ← ofSeq_zero K U, ofSeq_eq_ofSeq]
  refine U.sets_of_superset hlead fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn ⊢
  have hdn : (pn n).degree ≠ 0 := hdeg n hn
  have hrn : r n = Classical.choose (IsAlgClosed.exists_root (pn n) hdn) :=
    dite_eq_left fun h ↦ False.elim (hdn h)
  rw [hrn]
  exact Classical.choose_spec (IsAlgClosed.exists_root (pn n) hdn)

/-- Coordinatewise partial order on `ultrapowerField (algSubfield t) U` induced by
`partialOrderK t ht`. -/
@[instance_reducible]
noncomputable def partialOrderE (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ) :
    PartialOrder (ultrapowerField (algSubfield t) U) :=
  let _ := partialOrderK t ht
  Filter.Germ.instPartialOrder

/-- Coordinatewise lattice structure on `ultrapowerField (algSubfield t) U` induced by
`latticeK t ht`. -/
@[instance_reducible]
noncomputable def latticeE (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ) :
    Lattice (ultrapowerField (algSubfield t) U) :=
  let _ := latticeK t ht
  Filter.Germ.instLattice

/-- Ultrafilter comparison characterization on `E`: `[(x_n)] ≤ [(y_n)]` if and only if
`{n | x_n ≤_K y_n} ∈ U`. -/
theorem le_E_iff_eventually (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (x y : ℕ → algSubfield t) :
    (let _ := partialOrderE t ht U; ofSeq U x ≤ ofSeq U y) ↔
      {n : ℕ | (let _ := partialOrderK t ht; x n ≤ y n)} ∈ U :=
  Iff.rfl

/-- Coordinatewise join on `E`: `[(x_n)] ⊔ [(y_n)] = [(x_n ⊔_K y_n)]`. -/
theorem sup_E_coe (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (x y : ℕ → algSubfield t) :
    (let _ := latticeE t ht U; ofSeq U x ⊔ ofSeq U y) =
      ofSeq U (fun n ↦ let _ := latticeK t ht; x n ⊔ y n) :=
  rfl

/-- Coordinatewise meet on `E`: `[(x_n)] ⊓ [(y_n)] = [(x_n ⊓_K y_n)]`. -/
theorem inf_E_coe (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (x y : ℕ → algSubfield t) :
    (let _ := latticeE t ht U; ofSeq U x ⊓ ofSeq U y) =
      ofSeq U (fun n ↦ let _ := latticeK t ht; x n ⊓ y n) :=
  rfl

/-- Ring-order compatibility of `partialOrderE t ht U` on `ultrapowerField (algSubfield t) U`. -/
theorem isOrderedRingE (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ) :
    let _ := partialOrderE t ht U
    IsOrderedRing (ultrapowerField (algSubfield t) U) := by
  let _ := partialOrderE t ht U
  have hK : let _ := partialOrderK t ht; IsOrderedRing (algSubfield t) := isOrderedRingK t ht
  have hadd : IsOrderedAddMonoid (ultrapowerField (algSubfield t) U) :=
    { add_le_add_left := fun a b hab c ↦ by
        induction a using ultrapowerInductionOn with | _ x =>
        induction b using ultrapowerInductionOn with | _ y =>
        induction c using ultrapowerInductionOn with | _ z =>
        rw [le_E_iff_eventually] at hab
        change ofSeq U (fun n ↦ x n + z n) ≤ ofSeq U (fun n ↦ y n + z n)
        rw [le_E_iff_eventually]
        refine U.sets_of_superset hab fun n hn ↦ ?_
        rw [Set.mem_ofPred_eq] at hn
        let _ := partialOrderK t ht
        exact add_le_add_left hn (z n)
      add_le_add_right := fun a b hab c ↦ by
        induction a using ultrapowerInductionOn with | _ x =>
        induction b using ultrapowerInductionOn with | _ y =>
        induction c using ultrapowerInductionOn with | _ z =>
        rw [le_E_iff_eventually] at hab
        change ofSeq U (fun n ↦ z n + x n) ≤ ofSeq U (fun n ↦ z n + y n)
        rw [le_E_iff_eventually]
        refine U.sets_of_superset hab fun n hn ↦ ?_
        rw [Set.mem_ofPred_eq] at hn
        let _ := partialOrderK t ht
        exact add_le_add_right hn (z n) }
  have h01 : ZeroLEOneClass (ultrapowerField (algSubfield t) U) :=
    ⟨by
      change ofSeq U (fun _ ↦ (0 : algSubfield t)) ≤ ofSeq U (fun _ ↦ (1 : algSubfield t))
      rw [le_E_iff_eventually]
      have huniv : {n : ℕ | (let _ := partialOrderK t ht; (0 : algSubfield t) ≤ 1)} = Set.univ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        let _ := partialOrderK t ht
        exact zero_le_one
      rw [huniv]
      exact U.univ_mem⟩
  refine IsOrderedRing.of_mul_nonneg fun a b ha hb ↦ ?_
  induction a using ultrapowerInductionOn with | _ x =>
  induction b using ultrapowerInductionOn with | _ y =>
  change ofSeq U (fun _ ↦ (0 : algSubfield t)) ≤ ofSeq U x at ha
  change ofSeq U (fun _ ↦ (0 : algSubfield t)) ≤ ofSeq U y at hb
  rw [le_E_iff_eventually] at ha hb
  change ofSeq U (fun _ ↦ (0 : algSubfield t)) ≤ ofSeq U (fun n ↦ x n * y n)
  rw [le_E_iff_eventually]
  refine U.sets_of_superset (U.inter_mem ha hb) fun n ⟨hxn, hyn⟩ ↦ ?_
  rw [Set.mem_ofPred_eq] at hxn hyn
  let _ := partialOrderK t ht
  exact mul_nonneg hxn hyn

/-- Strict positivity of `1` in `partialOrderE t ht U`. -/
theorem zero_lt_one_E (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ) :
    let _ := partialOrderE t ht U
    (0 : ultrapowerField (algSubfield t) U) < 1 := by
  let _ := partialOrderE t ht U
  have _ : IsOrderedRing (ultrapowerField (algSubfield t) U) := isOrderedRingE t ht U
  exact zero_lt_one

/-- Order preservation and reflection of the diagonal embedding `diagEmb`. -/
theorem diagEmb_le_iff (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (a b : algSubfield t) :
    (let _ := partialOrderE t ht U; diagEmb (algSubfield t) U a ≤ diagEmb (algSubfield t) U b) ↔
      (let _ := partialOrderK t ht; a ≤ b) := by
  let _ := partialOrderK t ht
  exact Filter.Germ.const_le_iff

/-- Preservation of binary joins by the diagonal embedding `diagEmb`. -/
theorem diagEmb_sup (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (a b : algSubfield t) :
    (let _ := latticeE t ht U; diagEmb (algSubfield t) U a ⊔ diagEmb (algSubfield t) U b) =
      diagEmb (algSubfield t) U (let _ := latticeK t ht; a ⊔ b) :=
  rfl

/-- Preservation of binary meets by the diagonal embedding `diagEmb`. -/
theorem diagEmb_inf (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (a b : algSubfield t) :
    (let _ := latticeE t ht U; diagEmb (algSubfield t) U a ⊓ diagEmb (algSubfield t) U b) =
      diagEmb (algSubfield t) U (let _ := latticeK t ht; a ⊓ b) :=
  rfl

private def binNat (ε : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if ε j then 2 ^ j else 0

private theorem binNat_zmod_eq_of_le (ε : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    ((binNat ε n : ℕ) : ZMod (2 ^ m)) = ((binNat ε m : ℕ) : ZMod (2 ^ m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simp only [binNat, Finset.sum_range_add, Nat.cast_add]
  have hzero : ((∑ x ∈ Finset.range k, if ε (m + x) then 2 ^ (m + x) else 0 : ℕ) :
      ZMod (2 ^ m)) = 0 := by
    rw [Nat.cast_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs
    · rw [pow_add, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · simp
  rw [hzero, add_zero]

private theorem binSeq_injective (K : Type*) [Field K] [CharZero K] (U : Ultrafilter ℕ)
    (hU : ∀ s : Set ℕ, s.Finite → s ∉ U) :
    Function.Injective (fun ε : ℕ → Bool ↦
      ofSeq U (fun n ↦ (binNat ε n : K))) := by
  classical
  intro ε η hEq
  by_contra hne
  have hex : ∃ j : ℕ, ε j ≠ η j := Function.ne_iff.mp hne
  let r : ℕ := Nat.find hex
  have hr_ne : ε r ≠ η r := Nat.find_spec hex
  have hr_min : ∀ j < r, ε j = η j := fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
  have hsub : {n : ℕ | (binNat ε n : K) = (binNat η n : K)} ⊆
      (Finset.range (r + 1) : Set ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hn_ge
    rw [not_lt] at hn_ge
    have hn_nat : binNat ε n = binNat η n := Nat.cast_injective hn
    have hz := congrArg (fun x : ℕ ↦ (x : ZMod (2 ^ (r + 1)))) hn_nat
    rw [binNat_zmod_eq_of_le ε hn_ge, binNat_zmod_eq_of_le η hn_ge] at hz
    simp only [binNat, Finset.sum_range_succ, Nat.cast_add] at hz
    have hprefix : (∑ j ∈ Finset.range r, if ε j then 2 ^ j else 0) =
        ∑ j ∈ Finset.range r, if η j then 2 ^ j else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hr_min j (Finset.mem_range.mp hj)]
    rw [hprefix] at hz
    have hbit : ((if ε r then 2 ^ r else 0 : ℕ) : ZMod (2 ^ (r + 1))) =
        ((if η r then 2 ^ r else 0 : ℕ) : ZMod (2 ^ (r + 1))) :=
      add_left_cancel hz
    have hpow : ((2 ^ r : ℕ) : ZMod (2 ^ (r + 1))) = 0 := by
      cases hε : ε r <;> cases hη : η r
      · exact False.elim (hr_ne (hε.trans hη.symm))
      · simpa [hε, hη] using hbit.symm
      · simpa [hε, hη] using hbit
      · exact False.elim (hr_ne (hε.trans hη.symm))
    rw [ZMod.natCast_eq_zero_iff] at hpow
    have hle : 2 ^ (r + 1) ≤ 2 ^ r := Nat.le_of_dvd (by positivity) hpow
    have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self r)
    omega
  have hfin : {n : ℕ | (binNat ε n : K) = (binNat η n : K)}.Finite :=
    (Finset.finite_toSet (Finset.range (r + 1))).subset hsub
  exact hU _ hfin ((ofSeq_eq_ofSeq U _ _).mp hEq)

/-- For any countable field `K` of characteristic zero and any nonprincipal ultrafilter `U` on `ℕ`,
the ultrapower `ultrapowerField K U` has cardinality `2 ^ ℵ₀`. -/
theorem cardinalMk_ultrapowerField (K : Type*) [Field K] [Countable K] [CharZero K]
    (U : Ultrafilter ℕ) (hU : ∀ s : Set ℕ, s.Finite → s ∉ U) :
    Cardinal.mk (ultrapowerField K U) = 2 ^ Cardinal.aleph0 := by
  apply le_antisymm
  · have hsurj : Function.Surjective (ofSeq U : (ℕ → K) → ultrapowerField K U) :=
      Quot.mk_surjective
    have hle1 : Cardinal.mk (ultrapowerField K U) ≤ Cardinal.mk (ℕ → K) :=
      Cardinal.mk_le_of_surjective hsurj
    have hK : Cardinal.mk K ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    calc
      Cardinal.mk (ultrapowerField K U) ≤ Cardinal.mk (ℕ → K) := hle1
      _ = Cardinal.mk K ^ Cardinal.aleph0 := by simp
      _ ≤ Cardinal.aleph0 ^ Cardinal.aleph0 := Cardinal.power_le_power_right hK
      _ = 2 ^ Cardinal.aleph0 := Cardinal.aleph0_power_aleph0
  · have hinj := binSeq_injective K U hU
    have hle := Cardinal.lift_mk_le'.2 ⟨⟨_, hinj⟩⟩
    simpa using hle

end Ultrapower

section TranscendenceAndIsomorphism

universe u v

/-- If `L / k₀` is a field extension with `k₀` countable and `L` uncountable (`ℵ₀ < |L|`), then
`trdeg_{k₀} L = |L|`. -/
theorem trdeg_eq_cardinalMk_of_countable_of_uncountable
    (k₀ : Type u) (L : Type v) [Field k₀] [Field L] [Algebra k₀ L]
    [Countable k₀] (hL : Cardinal.aleph0 < Cardinal.mk L) :
    Algebra.trdeg k₀ L = Cardinal.mk L := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' k₀ L
  rw [← hv.cardinalMk_eq_trdeg]
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective hv.1.injective
  · let S := Algebra.adjoin k₀ (Set.range v)
    have _ : Algebra.IsAlgebraic S L := hv.isAlgebraic
    have hLS : Cardinal.mk L ≤ max (Cardinal.mk S) Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max S L
    have hS_eq : Cardinal.lift.{max u v} (Cardinal.mk S) =
        Cardinal.lift.{v} (Cardinal.mk (MvPolynomial ι k₀)) :=
      Cardinal.lift_mk_eq'.2 ⟨hv.1.aevalEquiv.symm.toEquiv⟩
    have hk₀ : Cardinal.mk k₀ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hMv : Cardinal.lift.{v} (Cardinal.mk (MvPolynomial ι k₀)) ≤
        max (max (Cardinal.lift.{v} (Cardinal.mk k₀)) (Cardinal.lift.{max u v} (Cardinal.mk ι)))
          Cardinal.aleph0 := by
      have h0 := Cardinal.lift_le.{v}.2 (MvPolynomial.cardinalMk_le_max_lift (σ := ι) (R := k₀))
      simpa using h0
    have hS_le : Cardinal.lift.{max u v} (Cardinal.mk S) ≤
        max (Cardinal.lift.{max u v} (Cardinal.mk ι)) Cardinal.aleph0 := by
      rw [hS_eq]
      refine hMv.trans (max_le (max_le ?_ (le_max_left _ _)) (le_max_right _ _))
      have hk₀' : Cardinal.lift.{v} (Cardinal.mk k₀) ≤ Cardinal.aleph0 := by
        simp [hk₀]
      exact le_trans hk₀' (le_max_right _ _)
    have hL_lift : Cardinal.lift.{max u v} (Cardinal.mk L) ≤
        max (Cardinal.lift.{max u v} (Cardinal.mk ι)) Cardinal.aleph0 := by
      have h1 : Cardinal.lift.{max u v} (Cardinal.mk L) ≤
          max (Cardinal.lift.{max u v} (Cardinal.mk S)) Cardinal.aleph0 := by
        simpa using Cardinal.lift_le.{max u v}.2 hLS
      exact h1.trans (max_le hS_le (le_max_right _ _))
    have h_aleph_lt : Cardinal.aleph0 < Cardinal.lift.{max u v} (Cardinal.mk L) := by
      simpa using (@Cardinal.lift_lt.{v, max u v} Cardinal.aleph0 (Cardinal.mk L)).2 hL
    have h_aleph_le : Cardinal.aleph0 ≤ Cardinal.lift.{max u v} (Cardinal.mk ι) := by
      by_contra hlt
      rw [not_le] at hlt
      have hle_a : max (Cardinal.lift.{max u v} (Cardinal.mk ι)) Cardinal.aleph0 ≤
          Cardinal.aleph0 :=
        max_le hlt.le le_rfl
      exact h_aleph_lt.not_ge (hL_lift.trans hle_a)
    rw [max_eq_left h_aleph_le] at hL_lift
    exact (@Cardinal.lift_le.{max u v, v} (Cardinal.mk L) (Cardinal.mk ι)).1 hL_lift

/-- Every field homomorphism `σ₀ : D₀ →+* Ω` from a subfield of an algebraic extension `L / D₀`
into an algebraically closed field `Ω` extends to a field homomorphism `σ : L →+* Ω`. -/
theorem exists_ringHom_comp_eq_of_isAlgebraic
    (D₀ L Ω : Type*) [Field D₀] [Field L] [Field Ω]
    [Algebra D₀ L] [Algebra.IsAlgebraic D₀ L] [IsAlgClosed Ω]
    (σ₀ : D₀ →+* Ω) :
    ∃ σ : L →+* Ω, σ.comp (algebraMap D₀ L) = σ₀ := by
  let _ : Algebra D₀ Ω := σ₀.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[D₀] Ω).toRingHom,
    RingHom.ext (IsAlgClosed.lift : L →ₐ[D₀] Ω).commutes⟩

/-- For any `t : ℝ` and any nonprincipal ultrafilter `U` on `ℕ`, there exists a field isomorphism
`Φ : ultrapowerField (algSubfield t) U ≃+* ℂ` such that `Φ (diagEmb (algSubfield t) U a) = (a : ℂ)`
for every `a : algSubfield t`. -/
theorem exists_ringEquiv_ultrapowerK_complex (t : ℝ)
    (U : Ultrafilter ℕ) (hU : ∀ s : Set ℕ, s.Finite → s ∉ U) :
    ∃ Φ : ultrapowerField (algSubfield t) U ≃+* ℂ,
      ∀ a : algSubfield t, Φ (diagEmb (algSubfield t) U a) = (a : ℂ) := by
  let K := algSubfield t
  let E := ultrapowerField K U
  have hE_card : Cardinal.mk E = 2 ^ Cardinal.aleph0 :=
    cardinalMk_ultrapowerField K U hU
  have hC_card : Cardinal.mk ℂ = 2 ^ Cardinal.aleph0 := by
    have h1 : Cardinal.mk ℂ = Cardinal.mk (ℝ × ℝ) :=
      Cardinal.mk_congr Complex.equivRealProd
    rw [h1, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real, Cardinal.continuum_mul_self,
      ← Cardinal.two_power_aleph0]
  have hE_unc : Cardinal.aleph0 < Cardinal.mk E := by
    rw [hE_card, Cardinal.two_power_aleph0]
    exact Cardinal.aleph0_lt_continuum
  have hC_unc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [hC_card, Cardinal.two_power_aleph0]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' K E
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' K ℂ
  have hι : Cardinal.mk ι = 2 ^ Cardinal.aleph0 := by
    rw [hv.cardinalMk_eq_trdeg, trdeg_eq_cardinalMk_of_countable_of_uncountable K E hE_unc,
      hE_card]
  have hκ : Cardinal.mk κ = 2 ^ Cardinal.aleph0 := by
    rw [hw.cardinalMk_eq_trdeg, trdeg_eq_cardinalMk_of_countable_of_uncountable K ℂ hC_unc,
      hC_card]
  obtain ⟨e⟩ := Cardinal.eq.1 (hι.trans hκ.symm)
  obtain ⟨Φ, hcomp, _⟩ := hv.exists_ringEquiv_comp_algebraMap hw (RingEquiv.refl K) e
  exact ⟨Φ, fun a ↦ RingHom.congr_fun hcomp a⟩

end TranscendenceAndIsomorphism

section TransportedComplexOrder

/-- Transport a partial order along a ring isomorphism. -/
@[instance_reducible]
def ringEquivPartialOrder {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (poR : PartialOrder R) : PartialOrder S :=
  let _ := poR
  PartialOrder.lift e.symm e.symm.injective

/-- Characterization of `≤` in `ringEquivPartialOrder`. -/
theorem ringEquivPartialOrder_le_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (poR : PartialOrder R) (a b : S) :
    (let _ := ringEquivPartialOrder e poR; a ≤ b) ↔
      (let _ := poR; e.symm a ≤ e.symm b) :=
  Iff.rfl

/-- Transport a lattice structure along a ring isomorphism. -/
@[instance_reducible]
def ringEquivLattice {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (poR : PartialOrder R) (latR : Lattice R) (hpo : latR.toPartialOrder = poR) :
    Lattice S :=
  let _ := ringEquivPartialOrder e poR
  { sup := fun a b ↦ e (let _ := latR; e.symm a ⊔ e.symm b)
    inf := fun a b ↦ e (let _ := latR; e.symm a ⊓ e.symm b)
    le_sup_left := fun a b ↦ by
      rw [ringEquivPartialOrder_le_iff, e.symm_apply_apply, ← hpo]
      exact latR.le_sup_left _ _
    le_sup_right := fun a b ↦ by
      rw [ringEquivPartialOrder_le_iff, e.symm_apply_apply, ← hpo]
      exact latR.le_sup_right _ _
    sup_le := fun a b c hac hbc ↦ by
      rw [ringEquivPartialOrder_le_iff] at hac hbc ⊢
      rw [e.symm_apply_apply, ← hpo]
      exact latR.sup_le _ _ _ (hpo ▸ hac) (hpo ▸ hbc)
    inf_le_left := fun a b ↦ by
      rw [ringEquivPartialOrder_le_iff, e.symm_apply_apply, ← hpo]
      exact latR.inf_le_left _ _
    inf_le_right := fun a b ↦ by
      rw [ringEquivPartialOrder_le_iff, e.symm_apply_apply, ← hpo]
      exact latR.inf_le_right _ _
    le_inf := fun a b c hca hcb ↦ by
      rw [ringEquivPartialOrder_le_iff] at hca hcb ⊢
      rw [e.symm_apply_apply, ← hpo]
      exact latR.le_inf _ _ _ (hpo ▸ hca) (hpo ▸ hcb) }

/-- Transport `IsOrderedRing` along a ring isomorphism. -/
theorem ringEquivIsOrderedRing {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (poR : PartialOrder R) (hOrd : let _ := poR; IsOrderedRing R) :
    let _ := ringEquivPartialOrder e poR
    IsOrderedRing S := by
  let _ := ringEquivPartialOrder e poR
  have hadd : IsOrderedAddMonoid S :=
    { add_le_add_left := fun a b hab c ↦ by
        rw [ringEquivPartialOrder_le_iff] at hab ⊢
        rw [map_add, map_add]
        let _ := poR
        exact add_le_add_left hab (e.symm c)
      add_le_add_right := fun a b hab c ↦ by
        rw [ringEquivPartialOrder_le_iff] at hab ⊢
        rw [map_add, map_add]
        let _ := poR
        exact add_le_add_right hab (e.symm c) }
  have h01 : ZeroLEOneClass S :=
    ⟨by
      rw [ringEquivPartialOrder_le_iff, map_zero, map_one]
      let _ := poR
      exact zero_le_one⟩
  refine IsOrderedRing.of_mul_nonneg fun a b ha hb ↦ ?_
  rw [ringEquivPartialOrder_le_iff, map_zero] at ha hb
  rw [ringEquivPartialOrder_le_iff, map_zero, map_mul]
  let _ := poR
  exact mul_nonneg ha hb

/-- Partial order on `ℂ` obtained by transporting `partialOrderE t ht U` along a ring
isomorphism `Φ : ultrapowerField (algSubfield t) U ≃+* ℂ`. -/
@[instance_reducible]
noncomputable def transportedPartialOrder (t : ℝ) (ht : Transcendental ℚ t)
    (U : Ultrafilter ℕ) (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ) : PartialOrder ℂ :=
  ringEquivPartialOrder Φ (partialOrderE t ht U)

/-- Definitional characterization of `≤` in `transportedPartialOrder`. -/
theorem transported_le_iff (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ) (z w : ℂ) :
    (let _ := transportedPartialOrder t ht U Φ; z ≤ w) ↔
      (let _ := partialOrderE t ht U; Φ.symm z ≤ Φ.symm w) :=
  Iff.rfl

/-- Lattice structure on `ℂ` obtained by transporting `latticeE t ht U` along a ring
isomorphism `Φ : ultrapowerField (algSubfield t) U ≃+* ℂ`. -/
@[instance_reducible]
noncomputable def transportedLattice (t : ℝ) (ht : Transcendental ℚ t)
    (U : Ultrafilter ℕ) (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ) : Lattice ℂ :=
  ringEquivLattice Φ (partialOrderE t ht U) (latticeE t ht U) rfl

private theorem transportedLattice_le_iff (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ) (z w : ℂ) :
    (let _ := transportedLattice t ht U Φ; z ≤ w) ↔
      (let _ := transportedPartialOrder t ht U Φ; z ≤ w) :=
  Iff.rfl

/-- Definitional characterization of binary joins in `transportedLattice`. -/
theorem transported_sup_eq (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ) (z w : ℂ) :
    (let _ := transportedLattice t ht U Φ; z ⊔ w) =
      Φ (let _ := latticeE t ht U; Φ.symm z ⊔ Φ.symm w) :=
  rfl

/-- Definitional characterization of binary meets in `transportedLattice`. -/
theorem transported_inf_eq (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ) (z w : ℂ) :
    (let _ := transportedLattice t ht U Φ; z ⊓ w) =
      Φ (let _ := latticeE t ht U; Φ.symm z ⊓ Φ.symm w) :=
  rfl

/-- Ring-order compatibility of `transportedPartialOrder`. -/
theorem transportedIsOrderedRing (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ) :
    let _ := transportedPartialOrder t ht U Φ
    IsOrderedRing ℂ :=
  ringEquivIsOrderedRing Φ (partialOrderE t ht U) (isOrderedRingE t ht U)

private theorem transported_le_K_iff (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (hfix : ∀ a : algSubfield t, Φ (diagEmb (algSubfield t) U a) = (a : ℂ))
    (a b : algSubfield t) :
    (let _ := transportedPartialOrder t ht U Φ; (a : ℂ) ≤ (b : ℂ)) ↔
      (let _ := partialOrderK t ht; a ≤ b) := by
  have ha : Φ.symm (a : ℂ) = diagEmb (algSubfield t) U a := Φ.symm_apply_eq.mpr (hfix a).symm
  have hb : Φ.symm (b : ℂ) = diagEmb (algSubfield t) U b := Φ.symm_apply_eq.mpr (hfix b).symm
  rw [transported_le_iff, ha, hb, diagEmb_le_iff]

private theorem transported_sup_K_eq (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (hfix : ∀ a : algSubfield t, Φ (diagEmb (algSubfield t) U a) = (a : ℂ))
    (a b : algSubfield t) :
    (let _ := transportedLattice t ht U Φ; (a : ℂ) ⊔ (b : ℂ)) =
      ((let _ := latticeK t ht; a ⊔ b : algSubfield t) : ℂ) := by
  have ha : Φ.symm (a : ℂ) = diagEmb (algSubfield t) U a := Φ.symm_apply_eq.mpr (hfix a).symm
  have hb : Φ.symm (b : ℂ) = diagEmb (algSubfield t) U b := Φ.symm_apply_eq.mpr (hfix b).symm
  rw [transported_sup_eq, ha, hb, diagEmb_sup, hfix]

private theorem transported_inf_K_eq (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (hfix : ∀ a : algSubfield t, Φ (diagEmb (algSubfield t) U a) = (a : ℂ))
    (a b : algSubfield t) :
    (let _ := transportedLattice t ht U Φ; (a : ℂ) ⊓ (b : ℂ)) =
      ((let _ := latticeK t ht; a ⊓ b : algSubfield t) : ℂ) := by
  have ha : Φ.symm (a : ℂ) = diagEmb (algSubfield t) U a := Φ.symm_apply_eq.mpr (hfix a).symm
  have hb : Φ.symm (b : ℂ) = diagEmb (algSubfield t) U b := Φ.symm_apply_eq.mpr (hfix b).symm
  rw [transported_inf_eq, ha, hb, diagEmb_inf, hfix]

private theorem transported_rat_le_iff (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (hfix : ∀ a : algSubfield t, Φ (diagEmb (algSubfield t) U a) = (a : ℂ))
    (p q : ℚ) :
    (let _ := transportedPartialOrder t ht U Φ; (p : ℂ) ≤ (q : ℂ)) ↔ p ≤ q := by
  rw [← ratCast_coe_eq t p, ← ratCast_coe_eq t q, transported_le_K_iff t ht U Φ hfix,
    rat_le_K_iff]

private theorem transported_zero_lt_one (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ) :
    let _ := transportedPartialOrder t ht U Φ
    (0 : ℂ) < 1 := by
  let _ := transportedPartialOrder t ht U Φ
  have _ : IsOrderedRing ℂ := transportedIsOrderedRing t ht U Φ
  exact zero_lt_one

private theorem transported_zero_sup_I (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (hfix : ∀ a : algSubfield t, Φ (diagEmb (algSubfield t) U a) = (a : ℂ)) :
    (let _ := transportedLattice t ht U Φ; (0 : ℂ) ⊔ Complex.I) = (t : ℂ) := by
  have h0 : (0 : ℂ) = ((0 : algSubfield t) : ℂ) := rfl
  have hi : Complex.I = ((iAlg t : algSubfield t) : ℂ) := (coe_iAlg t).symm
  rw [h0, hi, transported_sup_K_eq t ht U Φ hfix, zero_sup_iAlg_eq t ht, coe_tAlg]

private theorem transported_one_inf_t (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (hfix : ∀ a : algSubfield t, Φ (diagEmb (algSubfield t) U a) = (a : ℂ)) :
    (let _ := transportedLattice t ht U Φ; (1 : ℂ) ⊓ (t : ℂ)) = 0 := by
  have h1 : (1 : ℂ) = ((1 : algSubfield t) : ℂ) := rfl
  have ht' : (t : ℂ) = ((tAlg t : algSubfield t) : ℂ) := (coe_tAlg t).symm
  rw [h1, ht', transported_inf_K_eq t ht U Φ hfix, one_inf_tAlg_eq t ht, ZeroMemClass.coe_zero]

/-- Existence of a lattice order `L : Lattice ℂ` compatible with complex addition and
multiplication such that `0 < 1`, `0 ⊔ I = t`, `1 ⊓ t = 0`, and `L` restricts to the usual order
on `ℚ` and to `partialOrderK t ht` and `latticeK t ht` on `algSubfield t`. -/
theorem exists_compatible_lattice_order_complex_extending_K
    (t : ℝ) (ht : Transcendental ℚ t) :
    ∃ L : Lattice ℂ,
      (let _ := L; IsOrderedRing ℂ) ∧
      (∀ z w a : ℂ, (let _ := L; z ≤ w) → (let _ := L; z + a ≤ w + a)) ∧
      (∀ z w : ℂ, (let _ := L; 0 ≤ z) → (let _ := L; 0 ≤ w) → (let _ := L; 0 ≤ z * w)) ∧
      (let _ := L; (0 : ℂ) < 1) ∧
      (let _ := L; (0 : ℂ) ⊔ Complex.I = (t : ℂ)) ∧
      (let _ := L; (1 : ℂ) ⊓ (t : ℂ) = 0) ∧
      (∀ p q : ℚ, (let _ := L; (p : ℂ) ≤ (q : ℂ)) ↔ p ≤ q) ∧
      (∀ a b : algSubfield t,
        (let _ := L; (a : ℂ) ≤ (b : ℂ)) ↔ (partialOrderK t ht).le a b) ∧
      (∀ a b : algSubfield t,
        (let _ := L; (a : ℂ) ⊔ (b : ℂ)) =
          ((let _ := latticeK t ht; a ⊔ b : algSubfield t) : ℂ)) ∧
      (∀ a b : algSubfield t,
        (let _ := L; (a : ℂ) ⊓ (b : ℂ)) =
          ((let _ := latticeK t ht; a ⊓ b : algSubfield t) : ℂ)) := by
  obtain ⟨U, _, hU⟩ := exists_nonprincipal_ultrafilter_nat
  obtain ⟨Φ, hfix⟩ := exists_ringEquiv_ultrapowerK_complex t U hU
  have hOrd : let _ := transportedLattice t ht U Φ; IsOrderedRing ℂ :=
    transportedIsOrderedRing t ht U Φ
  refine ⟨transportedLattice t ht U Φ, hOrd, ?_, ?_, transported_zero_lt_one t ht U Φ,
    transported_zero_sup_I t ht U Φ hfix, transported_one_inf_t t ht U Φ hfix,
    fun p q ↦ transported_rat_le_iff t ht U Φ hfix p q,
    fun a b ↦ (transportedLattice_le_iff t ht U Φ _ _).trans
      (transported_le_K_iff t ht U Φ hfix a b),
    transported_sup_K_eq t ht U Φ hfix, transported_inf_K_eq t ht U Φ hfix⟩
  · intro z w a hzw
    let _ := transportedLattice t ht U Φ
    exact add_le_add_left hzw a
  · intro z w hz hw
    let _ := transportedLattice t ht U Φ
    exact mul_nonneg hz hw

/-- Non-extension of the standard real order: in any lattice `L` on `ℂ` satisfying `1 ⊓ t = 0`
for `t > 1`, `(1 : ℂ) ≤ (t : ℂ)` fails, so `L` does not restrict to the usual order on `ℝ`. -/
theorem not_real_order_extension (t : ℝ) (ht1 : 1 < t) (L : Lattice ℂ)
    (h1t : (let _ := L; (1 : ℂ) ⊓ (t : ℂ) = 0)) :
    (let _ := L; ¬ ((1 : ℂ) ≤ (t : ℂ))) ∧
      ¬ (∀ x y : ℝ, (let _ := L; (x : ℂ) ≤ (y : ℂ)) ↔ x ≤ y) := by
  have hnot : let _ := L; ¬ ((1 : ℂ) ≤ (t : ℂ)) := by
    intro _ hle
    have hinf : (let _ := L; (1 : ℂ) ⊓ (t : ℂ) = 1) :=
      L.le_antisymm _ _ (L.inf_le_left 1 t) (L.le_inf 1 1 t (L.le_refl 1) hle)
    exact one_ne_zero (hinf.symm.trans h1t)
  refine ⟨hnot, fun hR ↦ ?_⟩
  exact hnot ((hR 1 t).mpr ht1.le)

private noncomputable def algSubfieldRatEquiv (t : ℝ) :
    algSubfield t ≃+* (algSubfield t).restrictScalars ℚ :=
  RingEquiv.refl (algSubfield t)

/-- Existence of a compatible lattice order `L` on `ℂ` and a countable algebraically closed
intermediate field `K : IntermediateField ℚ ℂ` containing `t` and `Complex.I` such that `L`
restricts to the usual order on `ℚ`, satisfies `0 < 1`, `0 ⊔ Complex.I = t`, and `1 ⊓ t = 0`,
does not restrict to the standard order on `ℝ`, and preserves the order and binary lattice
operations of `K`. -/
theorem exists_compatible_lattice_order_complex
    (t : ℝ) (ht1 : 1 < t) (ht : Transcendental ℚ t) :
    ∃ (L : Lattice ℂ) (K : IntermediateField ℚ ℂ)
      (poK : PartialOrder K) (latK : Lattice K),
      latK.toPartialOrder = poK ∧
      (let _ := poK; IsOrderedRing K) ∧
      Countable K ∧
      IsAlgClosed K ∧
      (t : ℂ) ∈ K ∧
      Complex.I ∈ K ∧
      (let _ := L; IsOrderedRing ℂ) ∧
      (let _ := L; (0 : ℂ) < 1) ∧
      (let _ := L; (0 : ℂ) ⊔ Complex.I = (t : ℂ)) ∧
      (let _ := L; (1 : ℂ) ⊓ (t : ℂ) = 0) ∧
      ¬ (∀ x y : ℝ, (let _ := L; (x : ℂ) ≤ (y : ℂ)) ↔ x ≤ y) ∧
      (∀ p q : ℚ, (let _ := L; (p : ℂ) ≤ (q : ℂ)) ↔ p ≤ q) ∧
      (∀ a b : K, (let _ := L; (a : ℂ) ≤ (b : ℂ)) ↔ poK.le a b) ∧
      (∀ a b : K, (let _ := L; (a : ℂ) ⊔ (b : ℂ)) = (latK.sup a b : ℂ)) ∧
      (∀ a b : K, (let _ := L; (a : ℂ) ⊓ (b : ℂ)) = (latK.inf a b : ℂ)) := by
  obtain ⟨L, hOrd, _, _, h01, hsupI, hinft, hRat, hKle, hKsup, hKinf⟩ :=
    exists_compatible_lattice_order_complex_extending_K t ht
  let K : IntermediateField ℚ ℂ := (algSubfield t).restrictScalars ℚ
  let e : algSubfield t ≃+* K := algSubfieldRatEquiv t
  let poK : PartialOrder K := ringEquivPartialOrder e (partialOrderK t ht)
  let latK : Lattice K := ringEquivLattice e (partialOrderK t ht) (latticeK t ht) rfl
  have hpoOrd : let _ := poK; IsOrderedRing K :=
    ringEquivIsOrderedRing e (partialOrderK t ht) (isOrderedRingK t ht)
  have hKcnt : Countable K := algSubfield_countable t
  have hKalg : IsAlgClosed K := IsAlgClosed.of_ringEquiv (algSubfield t) K e
  have hnotR : ¬ (∀ x y : ℝ, (let _ := L; (x : ℂ) ≤ (y : ℂ)) ↔ x ≤ y) :=
    (not_real_order_extension t ht1 L hinft).2
  refine ⟨L, K, poK, latK, rfl, hpoOrd, hKcnt, hKalg, tAlg_mem t, iAlg_mem t,
    hOrd, h01, hsupI, hinft, hnotR, hRat,
    fun a b ↦ hKle (e.symm a) (e.symm b),
    fun a b ↦ hKsup (e.symm a) (e.symm b),
    fun a b ↦ hKinf (e.symm a) (e.symm b)⟩

/-- Ultrafilter coordinate comparison formula: given `z = Φ [(x_n)]` and `w = Φ [(y_n)]`, `z ≤ w`
in `transportedPartialOrder t ht U Φ` if and only if
`{n | ∀ b : posBasis t ht, coordK t ht (x_n) b ≤ coordK t ht (y_n) b} ∈ U`. -/
theorem transported_le_iff_ultrafilter_coord (t : ℝ) (ht : Transcendental ℚ t)
    (U : Ultrafilter ℕ) (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (z w : ℂ) (x y : ℕ → algSubfield t)
    (hz : Φ (ofSeq U x) = z) (hw : Φ (ofSeq U y) = w) :
    (let _ := transportedPartialOrder t ht U Φ; z ≤ w) ↔
      {n : ℕ | ∀ b : posBasis t ht, coordK t ht (x n) b ≤ coordK t ht (y n) b} ∈ U := by
  have hzx : Φ.symm z = ofSeq U x := Φ.symm_apply_eq.mpr hz.symm
  have hwy : Φ.symm w = ofSeq U y := Φ.symm_apply_eq.mpr hw.symm
  rw [transported_le_iff, hzx, hwy, le_E_iff_eventually]
  simp only [le_K_iff_coord]

/-- Ultrafilter coordinate join formula: given `z = Φ [(x_n)]` and `w = Φ [(y_n)]`, `z ⊔ w` in
`transportedLattice t ht U Φ` equals `Φ [(∑ b, max x_{n,b} y_{n,b} • b)]`. -/
theorem transported_sup_eq_ultrafilter_coord (t : ℝ) (ht : Transcendental ℚ t)
    (U : Ultrafilter ℕ) (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (z w : ℂ) (x y : ℕ → algSubfield t)
    (hz : Φ (ofSeq U x) = z) (hw : Φ (ofSeq U y) = w) :
    (let _ := transportedLattice t ht U Φ; z ⊔ w) =
      Φ (ofSeq U fun n ↦
        ∑ b ∈ (coordK t ht (x n) ⊔ coordK t ht (y n)).support,
          max (coordK t ht (x n) b) (coordK t ht (y n) b) • (b : algSubfield t)) := by
  have hzx : Φ.symm z = ofSeq U x := Φ.symm_apply_eq.mpr hz.symm
  have hwy : Φ.symm w = ofSeq U y := Φ.symm_apply_eq.mpr hw.symm
  rw [transported_sup_eq, hzx, hwy, sup_E_coe]
  simp only [sup_K_eq_sum]

/-- Ultrafilter coordinate meet formula: given `z = Φ [(x_n)]` and `w = Φ [(y_n)]`, `z ⊓ w` in
`transportedLattice t ht U Φ` equals `Φ [(∑ b, min x_{n,b} y_{n,b} • b)]`. -/
theorem transported_inf_eq_ultrafilter_coord (t : ℝ) (ht : Transcendental ℚ t)
    (U : Ultrafilter ℕ) (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    (z w : ℂ) (x y : ℕ → algSubfield t)
    (hz : Φ (ofSeq U x) = z) (hw : Φ (ofSeq U y) = w) :
    (let _ := transportedLattice t ht U Φ; z ⊓ w) =
      Φ (ofSeq U fun n ↦
        ∑ b ∈ (coordK t ht (x n) ⊓ coordK t ht (y n)).support,
          min (coordK t ht (x n) b) (coordK t ht (y n) b) • (b : algSubfield t)) := by
  have hzx : Φ.symm z = ofSeq U x := Φ.symm_apply_eq.mpr hz.symm
  have hwy : Φ.symm w = ofSeq U y := Φ.symm_apply_eq.mpr hw.symm
  rw [transported_inf_eq, hzx, hwy, inf_E_coe]
  simp only [inf_K_eq_sum]

/-- Representative independence of the ultrafilter comparison condition on `[(x_n)]` and
`[(y_n)]`. -/
theorem ultrafilter_coord_le_congr (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    {x x' y y' : ℕ → algSubfield t}
    (hx : ofSeq U x = ofSeq U x') (hy : ofSeq U y = ofSeq U y') :
    {n : ℕ | ∀ b : posBasis t ht, coordK t ht (x n) b ≤ coordK t ht (y n) b} ∈ U ↔
      {n : ℕ | ∀ b : posBasis t ht, coordK t ht (x' n) b ≤ coordK t ht (y' n) b} ∈ U := by
  rw [ofSeq_eq_ofSeq] at hx hy
  have hxy : {n : ℕ | x n = x' n ∧ y n = y' n} ∈ U := U.inter_mem hx hy
  constructor
  · intro h
    refine U.sets_of_superset (U.inter_mem h hxy) fun n ⟨hn, hxn, hyn⟩ ↦ ?_
    simpa [hxn, hyn] using hn
  · intro h
    refine U.sets_of_superset (U.inter_mem h hxy) fun n ⟨hn, hxn, hyn⟩ ↦ ?_
    simpa [← hxn, ← hyn] using hn

/-- Representative independence of the ultrafilter join formula on `[(x_n)]` and `[(y_n)]`. -/
theorem ultrafilter_coord_sup_congr (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    {x x' y y' : ℕ → algSubfield t}
    (hx : ofSeq U x = ofSeq U x') (hy : ofSeq U y = ofSeq U y') :
    Φ (ofSeq U fun n ↦
        ∑ b ∈ (coordK t ht (x n) ⊔ coordK t ht (y n)).support,
          max (coordK t ht (x n) b) (coordK t ht (y n) b) • (b : algSubfield t)) =
      Φ (ofSeq U fun n ↦
        ∑ b ∈ (coordK t ht (x' n) ⊔ coordK t ht (y' n)).support,
          max (coordK t ht (x' n) b) (coordK t ht (y' n) b) • (b : algSubfield t)) := by
  rw [ofSeq_eq_ofSeq] at hx hy
  congr 1
  rw [ofSeq_eq_ofSeq]
  refine U.sets_of_superset (U.inter_mem hx hy) fun n ⟨hxn, hyn⟩ ↦ ?_
  rw [Set.mem_ofPred_eq] at hxn hyn ⊢
  rw [hxn, hyn]

/-- Representative independence of the ultrafilter meet formula on `[(x_n)]` and `[(y_n)]`. -/
theorem ultrafilter_coord_inf_congr (t : ℝ) (ht : Transcendental ℚ t) (U : Ultrafilter ℕ)
    (Φ : ultrapowerField (algSubfield t) U ≃+* ℂ)
    {x x' y y' : ℕ → algSubfield t}
    (hx : ofSeq U x = ofSeq U x') (hy : ofSeq U y = ofSeq U y') :
    Φ (ofSeq U fun n ↦
        ∑ b ∈ (coordK t ht (x n) ⊓ coordK t ht (y n)).support,
          min (coordK t ht (x n) b) (coordK t ht (y n) b) • (b : algSubfield t)) =
      Φ (ofSeq U fun n ↦
        ∑ b ∈ (coordK t ht (x' n) ⊓ coordK t ht (y' n)).support,
          min (coordK t ht (x' n) b) (coordK t ht (y' n) b) • (b : algSubfield t)) := by
  rw [ofSeq_eq_ofSeq] at hx hy
  congr 1
  rw [ofSeq_eq_ofSeq]
  refine U.sets_of_superset (U.inter_mem hx hy) fun n ⟨hxn, hyn⟩ ↦ ?_
  rw [Set.mem_ofPred_eq] at hxn hyn ⊢
  rw [hxn, hyn]

/-- Predicate expressing that a partial order `po : PartialOrder ℂ` is compatible with complex
addition and multiplication, extends to a lattice order on `ℂ`, and restricts to the usual order
on `ℚ`. -/
def IsCompatibleComplexOrder (po : PartialOrder ℂ) : Prop :=
  (let _ := po; IsOrderedRing ℂ) ∧
    (∃ L : Lattice ℂ, L.toPartialOrder = po) ∧
    (∀ p q : ℚ, (let _ := po; (p : ℂ) ≤ (q : ℂ)) ↔ p ≤ q)

/-- Definitional unfolding of `IsCompatibleComplexOrder`. -/
theorem IsCompatibleComplexOrder_def (po : PartialOrder ℂ) :
    IsCompatibleComplexOrder po ↔
      (let _ := po; IsOrderedRing ℂ) ∧
        (∃ L : Lattice ℂ, L.toPartialOrder = po) ∧
        (∀ p q : ℚ, (let _ := po; (p : ℂ) ≤ (q : ℂ)) ↔ p ≤ q) :=
  Iff.rfl

/-- Characterization of `IsCompatibleComplexOrder` in terms of explicit ring-order, lattice, and
rational-restriction conditions. -/
theorem IsCompatibleComplexOrder_iff (po : PartialOrder ℂ) :
    IsCompatibleComplexOrder po ↔
      (∀ z w a : ℂ, (let _ := po; z ≤ w) → (let _ := po; z + a ≤ w + a)) ∧
      (∀ z w : ℂ, (let _ := po; 0 ≤ z) → (let _ := po; 0 ≤ w) → (let _ := po; 0 ≤ z * w)) ∧
      (∃ L : Lattice ℂ, L.toPartialOrder = po) ∧
      (∀ p q : ℚ, (let _ := po; (p : ℂ) ≤ (q : ℂ)) ↔ p ≤ q) := by
  rw [IsCompatibleComplexOrder_def]
  constructor
  · rintro ⟨hOrd, hLat, hRat⟩
    let _ := po
    exact ⟨fun z w a hzw ↦ add_le_add_left hzw a, fun z w hz hw ↦ mul_nonneg hz hw, hLat, hRat⟩
  · rintro ⟨hadd, hmul, hLat, hRat⟩
    refine ⟨?_, hLat, hRat⟩
    let _ := po
    have hadd_inst : IsOrderedAddMonoid ℂ :=
      { add_le_add_left := fun a b hab c ↦ hadd a b c hab
        add_le_add_right := fun a b hab c ↦ by
          rw [add_comm c a, add_comm c b]
          exact hadd a b c hab }
    have h01 : ZeroLEOneClass ℂ := ⟨by simpa using (hRat 0 1).mpr zero_le_one⟩
    exact IsOrderedRing.of_mul_nonneg hmul

/-- **Continuum Cardinality Corollary**: The complex field `ℂ` admits at least `2 ^ ℵ₀` distinct
compatible lattice orders extending the usual order on `ℚ`. -/
theorem continuum_le_cardinalMk_compatibleComplexOrders :
    (2 ^ Cardinal.aleph0 : Cardinal.{0}) ≤
      Cardinal.mk {po : PartialOrder ℂ // IsCompatibleComplexOrder po} := by
  classical
  let T := {t : ℝ // 1 < t ∧ Transcendental ℚ t}
  let witness : (t : T) → {L : Lattice ℂ //
      (let _ := L; IsOrderedRing ℂ) ∧
      (let _ := L; (0 : ℂ) ⊔ Complex.I = (t.1 : ℂ)) ∧
      (∀ p q : ℚ, (let _ := L; (p : ℂ) ≤ (q : ℂ)) ↔ p ≤ q)} := fun t ↦
    let h := exists_compatible_lattice_order_complex_extending_K t.1 t.2.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2.2.2.1, h.choose_spec.2.2.2.2.2.2.1⟩
  let f : T → {po : PartialOrder ℂ // IsCompatibleComplexOrder po} := fun t ↦
    ⟨(witness t).1.toPartialOrder, ⟨(witness t).2.1, ⟨(witness t).1, rfl⟩, (witness t).2.2.2⟩⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hEq
    have hpo : (witness t₁).1.toPartialOrder = (witness t₂).1.toPartialOrder :=
      congrArg Subtype.val hEq
    have hsup₁ : (let _ := (witness t₁).1; (0 : ℂ) ⊔ Complex.I = (t₁.1 : ℂ)) :=
      (witness t₁).2.2.1
    have hsup₂ : (let _ := (witness t₂).1; (0 : ℂ) ⊔ Complex.I = (t₂.1 : ℂ)) :=
      (witness t₂).2.2.1
    have hle12 : (let _ := (witness t₁).1.toPartialOrder; (t₁.1 : ℂ) ≤ (t₂.1 : ℂ)) := by
      have h0 : (let _ := (witness t₁).1.toPartialOrder; (0 : ℂ) ≤ (t₂.1 : ℂ)) := by
        rw [hpo]
        exact (witness t₂).1.toPartialOrder.le_trans _ _ _
          ((witness t₂).1.le_sup_left 0 Complex.I)
          (@le_of_eq ℂ (witness t₂).1.toPartialOrder.toPreorder _ _ hsup₂)
      have hi : (let _ := (witness t₁).1.toPartialOrder; Complex.I ≤ (t₂.1 : ℂ)) := by
        rw [hpo]
        exact (witness t₂).1.toPartialOrder.le_trans _ _ _
          ((witness t₂).1.le_sup_right 0 Complex.I)
          (@le_of_eq ℂ (witness t₂).1.toPartialOrder.toPreorder _ _ hsup₂)
      exact (witness t₁).1.toPartialOrder.le_trans _ _ _
        (@le_of_eq ℂ (witness t₁).1.toPartialOrder.toPreorder _ _ hsup₁.symm)
        ((witness t₁).1.sup_le 0 Complex.I (t₂.1 : ℂ) h0 hi)
    have hle21 : (let _ := (witness t₁).1.toPartialOrder; (t₂.1 : ℂ) ≤ (t₁.1 : ℂ)) := by
      rw [hpo]
      have h0 : (let _ := (witness t₂).1.toPartialOrder; (0 : ℂ) ≤ (t₁.1 : ℂ)) := by
        rw [← hpo]
        exact (witness t₁).1.toPartialOrder.le_trans _ _ _
          ((witness t₁).1.le_sup_left 0 Complex.I)
          (@le_of_eq ℂ (witness t₁).1.toPartialOrder.toPreorder _ _ hsup₁)
      have hi : (let _ := (witness t₂).1.toPartialOrder; Complex.I ≤ (t₁.1 : ℂ)) := by
        rw [← hpo]
        exact (witness t₁).1.toPartialOrder.le_trans _ _ _
          ((witness t₁).1.le_sup_right 0 Complex.I)
          (@le_of_eq ℂ (witness t₁).1.toPartialOrder.toPreorder _ _ hsup₁)
      exact (witness t₂).1.toPartialOrder.le_trans _ _ _
        (@le_of_eq ℂ (witness t₂).1.toPartialOrder.toPreorder _ _ hsup₂.symm)
        ((witness t₂).1.sup_le 0 Complex.I (t₁.1 : ℂ) h0 hi)
    have ht_eq : (t₁.1 : ℂ) = (t₂.1 : ℂ) :=
      (witness t₁).1.toPartialOrder.le_antisymm _ _ hle12 hle21
    exact Subtype.ext (Complex.ofReal_injective ht_eq)
  have hT_eq : Cardinal.mk T =
      Cardinal.mk ↥(Set.Ioi (1 : ℝ) \ {x : ℝ | IsAlgebraic ℚ x}) := by
    refine Cardinal.mk_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    rfl
  have h_diff : (2 ^ Cardinal.aleph0 : Cardinal.{0}) ≤
      Cardinal.mk ↥(Set.Ioi (1 : ℝ) \ {x : ℝ | IsAlgebraic ℚ x}) := by
    let A : Set ℝ := Set.Ioi (1 : ℝ)
    let B : Set ℝ := {x : ℝ | IsAlgebraic ℚ x}
    have hA : Cardinal.mk A = 2 ^ Cardinal.aleph0 := by
      rw [Cardinal.mk_Ioi_real, ← Cardinal.two_power_aleph0]
    have hB : Cardinal.mk B ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr (Algebraic.countable ℚ ℝ)
    have hAB : Cardinal.mk A ≤ Cardinal.mk ↥(A \ B) + Cardinal.mk B := by
      calc
        Cardinal.mk A ≤ Cardinal.mk ↥((A \ B) ∪ B) :=
          Cardinal.mk_le_mk_of_subset (Set.subset_sdiff_union A B)
        _ ≤ Cardinal.mk ↥(A \ B) + Cardinal.mk B := Cardinal.mk_union_le _ _
    rw [hA] at hAB
    rcases le_total (Cardinal.mk ↥(A \ B)) Cardinal.aleph0 with hle | hle
    · have hle' : (2 ^ Cardinal.aleph0 : Cardinal.{0}) ≤ Cardinal.aleph0 := by
        calc
          (2 ^ Cardinal.aleph0 : Cardinal.{0}) ≤ Cardinal.mk ↥(A \ B) + Cardinal.mk B := hAB
          _ ≤ Cardinal.aleph0 + Cardinal.aleph0 := add_le_add hle hB
          _ = Cardinal.aleph0 := Cardinal.aleph0_add_aleph0
      rw [Cardinal.two_power_aleph0] at hle'
      exact False.elim (Cardinal.aleph0_lt_continuum.not_ge hle')
    · rwa [Cardinal.add_eq_left hle (hB.trans hle)] at hAB
  exact (h_diff.trans_eq hT_eq.symm).trans (Cardinal.mk_le_of_injective hf_inj)

end TransportedComplexOrder

end Papers.arxiv_2610_37155
